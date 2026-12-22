import PopeTF.Appendix.Supplement
import PopeTF.Appendix.DeltaFourier
import PopeTF.Appendix.Analysis
import PopeTF.Prob.Density

/-!
# Power-law spectra and the Gaussian characteristic function (Pope, Appendices G and I)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The structure function at small lags, the power-law spectrum (G.14) with its autocorrelation
(G.17), the exponents of the spectrum and of the structure function, and the coefficient of the
structure function for `ν = 3/2` (Appendix G); the characteristic function of a Gaussian random
variable, the transform of `d(Vf)/dV`, and conditional means (Appendix I).

## Main results

* `small_lag_structure` — Eq. (G.13): for differentiable `u` the structure function behaves as
  `⟨(du/dt)²⟩s²` for small lags `s`.
* `besselSpectrum`, `besselSpectrum_zero`, `integral_scale_from_spectrum` — Eqs. (G.14)–(G.15):
  the spectrum `E(ω) = (2/π)[α²/(α² + ω²)]^{(1+2ν)/2}`, with `E(0) = 2/π`, and the integral
  timescale `∫₀^∞ R(s) ds = (π/2)E(0)`.
* `besselSpectrum_tail` — Eq. (G.16): `E(ω)ω^{1+2ν} → (2/π)α^{1+2ν}` for large `ω`.
* `besselAutocorr`, `besselAlpha`, `besselAutocorr_normalized` — Eqs. (G.17)–(G.19), with the
  modified Bessel function `K_ν` entering as a parameter: the normalized autocorrelation
  `R(s) = (2/Γ(ν))(½sα)^ν K_ν(sα)`.
* `structureExponent`, `spectral_structure_exponents` — Eqs. (G.16), (G.21): `p = 1 + q` when
  `ν < 1`, and `q = 2 < p − 1` when `ν > 1`.
* `structure_function_three_halves` — Eq. (G.20) for `ν = 3/2`: with the closed form of
  `K_{3/2}`, `α = 2`, `R(s) = (1 + αs)e^{−αs}` and `D(s)/(½αs)² → 4 = 2/(ν − 1)`; the printed
  coefficient `2(ν − 1)` would give `1`.
* `gaussian_charfun` — Eqs. (I.11)–(I.12): the standardized Gaussian has `Ψ(s) = e^{−s²/2}`.
* `normal_charfun` — Eq. (I.13): `Ψ_U(s) = e^{iμs − σ²s²/2}` for `U = μ + σY`.
* `charfun_derivative_moment` — Exercise I.1, Eq. (I.18): `F⁻¹{d(Vf)/dV} = −s dΨ/ds`.
* `conditional_charfun` — Eqs. (I.15)–(I.16): `⟨Q|V⟩f(V)` and `⟨Qe^{iUs}⟩` form a
  Fourier-transform pair.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix G: power-law spectra -/

/-- Eq. (G.13): if `u(t)` is differentiable, then for small lags `s` the increment is
`u(t + s) − u(t) ≈ s du/dt`, so the structure function `D(s) = ⟨[u(t + s) − u(t)]²⟩` behaves as
`⟨(du/dt)²⟩s²` (q = 2): on each realization `[(u(t + s) − u(t))/s]² → (du/dt)²`. -/
theorem small_lag_structure (u : ℝ → ℝ) (u' t : ℝ) (h : HasDerivAt u u' t) :
    Tendsto (fun s => (s⁻¹ * (u (t + s) - u t)) ^ 2) (𝓝[≠] 0) (𝓝 (u' ^ 2)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp h).pow 2
  simpa only [smul_eq_mul] using h1

/-- Eq. (G.14): the nondimensional power-law spectrum
`E(ω) = (2/π)[α²/(α² + ω²)]^{(1+2ν)/2}`. -/
def besselSpectrum (ν α ω : ℝ) : ℝ := 2 / π * (α ^ 2 / (α ^ 2 + ω ^ 2)) ^ ((1 + 2 * ν) / 2)

/-- Eq. (G.15): `E(0) = 2/π`, so `(π/2)E(0) = 1`. -/
theorem besselSpectrum_zero (ν α : ℝ) (hα : α ≠ 0) :
    besselSpectrum ν α 0 = 2 / π ∧ π / 2 * besselSpectrum ν α 0 = 1 := by
  have hπ := Real.pi_ne_zero
  have h : besselSpectrum ν α 0 = 2 / π := by
    simp only [besselSpectrum]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, div_self (pow_ne_zero 2 hα), Real.one_rpow,
      mul_one]
  refine ⟨h, ?_⟩
  rw [h]
  field_ring

/-- Eq. (G.15): with `E(ω) = (2/π)∫₀^∞ R(s)cos(ωs) ds` (Eq. (G.3)), the integral timescale is
`∫₀^∞ R(s) ds = (π/2)E(0)`. -/
theorem integral_scale_from_spectrum (R : ℝ → ℝ) :
    π / 2 * cosTransform2 R 0 = ∫ t in Set.Ioi (0 : ℝ), R t := by
  simp only [cosTransform2, zero_mul, Real.cos_zero, mul_one]
  have hπ := Real.pi_ne_zero
  field_ring

/-- Eq. (G.16): for large `ω` the spectrum (G.14) is a power law with exponent
`p = 1 + 2ν`: `E(ω)ω^{1+2ν} → (2/π)α^{1+2ν}`. -/
theorem besselSpectrum_tail (ν α : ℝ) (hα : 0 < α) :
    Tendsto (fun ω => besselSpectrum ν α ω * ω ^ (1 + 2 * ν)) atTop
      (𝓝 (2 / π * α ^ (1 + 2 * ν))) := by
  have h0 : Tendsto (fun ω : ℝ => ω ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h1 : Tendsto (fun ω : ℝ => α ^ 2 + ω ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun ω => le_add_of_nonneg_left (sq_nonneg α)) h0
  have h1' : Tendsto (fun ω : ℝ => α ^ 4 / (α ^ 2 + ω ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h2 : Tendsto (fun ω : ℝ => α ^ 2 - α ^ 4 / (α ^ 2 + ω ^ 2)) atTop (𝓝 (α ^ 2)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => α ^ 2) atTop (𝓝 (α ^ 2))).sub h1'
    rwa [sub_zero] at h
  have h3 := (h2.rpow_const (p := (1 + 2 * ν) / 2) (Or.inl (pow_pos hα 2).ne')).const_mul (2 / π)
  have hlim : (α ^ 2) ^ ((1 + 2 * ν) / 2) = α ^ (1 + 2 * ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]
    congr 1
    push_cast
    ring
  rw [hlim] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  have hω2 : 0 < ω ^ 2 := pow_pos hω 2
  have hs : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hA : 0 ≤ α ^ 2 / (α ^ 2 + ω ^ 2) := by positivity
  have e1 : α ^ 2 / (α ^ 2 + ω ^ 2) * ω ^ 2 = α ^ 2 - α ^ 4 / (α ^ 2 + ω ^ 2) := by
    rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, div_add_div_same, div_eq_iff hs]
    ring
  have e2 : ω ^ (1 + 2 * ν) = (ω ^ 2) ^ ((1 + 2 * ν) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω.le]
    congr 1
    push_cast
    ring
  simp only [besselSpectrum]
  rw [e2, mul_assoc, ← Real.mul_rpow hA hω2.le, e1]

/-- Eq. (G.17): the autocorrelation corresponding to the spectrum (G.14),
`R(s) = (2α/(√π Γ(ν + ½)))(½sα)^ν K_ν(sα)`, with `K` the modified Bessel function of the second
kind `K_ν`. -/
def besselAutocorr (ν α : ℝ) (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * α / (Real.sqrt π * Real.Gamma (ν + 1 / 2)) * (1 / 2 * s * α) ^ ν * K (s * α)

/-- Eq. (G.18): the value `α = √π Γ(ν + ½)/Γ(ν)` that normalizes `R(0) = 1`. -/
def besselAlpha (ν : ℝ) : ℝ := Real.sqrt π * Real.Gamma (ν + 1 / 2) / Real.Gamma ν

/-- Eq. (G.19): with `α` from Eq. (G.18), `R(s) = (2/Γ(ν))(½sα)^ν K_ν(sα)`. -/
theorem besselAutocorr_normalized (ν : ℝ) (hν : 0 < ν) (K : ℝ → ℝ) (s : ℝ) :
    besselAutocorr ν (besselAlpha ν) K s
      = 2 / Real.Gamma ν * (1 / 2 * s * besselAlpha ν) ^ ν * K (s * besselAlpha ν) := by
  have hπ : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  simp only [besselAutocorr]
  have e : 2 * besselAlpha ν / (Real.sqrt π * Real.Gamma (ν + 1 / 2)) = 2 / Real.Gamma ν := by
    simp only [besselAlpha]
    field_ring
  rw [e]

/-- Eq. (G.21): the exponent of the structure function `D(s) ∼ s^q` for small `s`, from the
small-`s` expansion (G.20) of `D(s)` (obtained from the small-argument expansion of `K_ν`):
`q = 2ν` for `ν < 1`, `q = 2` for `ν > 1`. Only the exponents of (G.20) are formalized here; its
printed `ν > 1` coefficient `2(ν − 1)` should be `2/(ν − 1)` (see
`structure_function_three_halves` and the corrigendum in the README). -/
def structureExponent (ν : ℝ) : ℝ := if ν < 1 then 2 * ν else 2

/-- Eqs. (G.16), (G.21): the spectral exponent `p = 1 + 2ν` and the structure-function exponent
are related by `p = 1 + q` when `ν < 1`; when `ν > 1` the process is differentiable, `q = 2`,
and `q < p − 1`. -/
theorem spectral_structure_exponents (ν : ℝ) :
    (ν < 1 → 1 + 2 * ν = 1 + structureExponent ν)
      ∧ (1 < ν → structureExponent ν = 2 ∧ structureExponent ν < 1 + 2 * ν - 1) := by
  constructor
  · intro h
    rw [structureExponent, if_pos h]
  · intro h
    rw [structureExponent, if_neg (not_lt.mpr h.le)]
    exact ⟨rfl, by linarith⟩

/-- Eq. (G.20) for `ν = 3/2`, where `K_{3/2}(z) = (π/(2z))^{1/2}e^{−z}(1 + 1/z)`: Eq. (G.18)
gives `α = 2`, Eq. (G.19) gives `R(s) = (1 + αs)e^{−αs}` for `s > 0`, and the structure function
`D(s) = 2[1 − R(s)]` satisfies `D(s)/(½αs)² → 4 = 2/(ν − 1)` as `s ↓ 0`. So for `ν = 3/2` the
coefficient of `(½αs)²` in (G.20) is `2/(ν − 1) = 4`; the printed `2(ν − 1)` would give `1`. -/
theorem structure_function_three_halves (K : ℝ → ℝ)
    (hK : ∀ z, 0 < z → K z = Real.sqrt (π / (2 * z)) * Real.exp (-z) * (1 + 1 / z)) :
    besselAlpha (3 / 2) = 2 ∧
      (∀ s, 0 < s → besselAutocorr (3 / 2) (besselAlpha (3 / 2)) K s
        = (1 + 2 * s) * Real.exp (-(2 * s))) ∧
      Tendsto (fun s => 2 * (1 - (1 + 2 * s) * Real.exp (-(2 * s)))
        / (1 / 2 * besselAlpha (3 / 2) * s) ^ 2) (𝓝[>] 0) (𝓝 4) := by
  have hπ : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hα : besselAlpha (3 / 2) = 2 := by
    simp only [besselAlpha]
    rw [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.Gamma_two, hc]
    field_ring
  refine ⟨hα, fun s hs => ?_, ?_⟩
  · rw [hα]
    simp only [besselAutocorr]
    rw [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.Gamma_two,
      show 1 / 2 * s * 2 = s by ring, show s * 2 = 2 * s by ring, hK (2 * s) (by positivity)]
    have hsq : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hk : Real.sqrt (π / (2 * (2 * s))) = Real.sqrt π / (2 * Real.sqrt s) := by
      rw [Real.sqrt_div' π (by positivity : (0 : ℝ) ≤ 2 * (2 * s)),
        show 2 * (2 * s) = 2 ^ 2 * s by ring, Real.sqrt_mul (by positivity) s,
        Real.sqrt_sq (by norm_num)]
    rw [hsq, hk]
    have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring
  · rw [hα]
    have hf : ∀ x : ℝ, HasDerivAt (fun s => 2 * (1 - (1 + 2 * s) * Real.exp (-(2 * s))))
        (8 * x * Real.exp (-(2 * x))) x := by
      intro x
      have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) (2 * 1) x :=
        ((hasDerivAt_id' x).const_mul 2).const_add 1
      have h2 := ((hasDerivAt_id' x).const_mul 2).neg.exp
      refine (((h1.mul h2).const_sub 1).const_mul 2).congr_deriv ?_
      ring
    have hg : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (1 / 2 * 2 * s) ^ 2) (2 * x) x := by
      intro x
      have h := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      have e : (fun s : ℝ => (1 / 2 * 2 * s) ^ 2) = fun s => s * s := by
        funext s
        ring
      rw [e]
      refine h.congr_deriv ?_
      ring
    have hL : Tendsto (fun s => 2 * (1 - (1 + 2 * s) * Real.exp (-(2 * s)))
        / (1 / 2 * 2 * s) ^ 2) (𝓝[≠] 0) (𝓝 4) := by
      refine HasDerivAt.lhopital_zero_nhds' (Eventually.of_forall hf)
        (Eventually.of_forall hg) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_ne_zero two_ne_zero (Set.mem_compl_singleton_iff.mp hx)
      · have hc : Continuous fun s : ℝ => 2 * (1 - (1 + 2 * s) * Real.exp (-(2 * s))) := by
          fun_prop
        have h := hc.tendsto 0
        simp only [mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one, sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · have hc : Continuous fun s : ℝ => (1 / 2 * 2 * s) ^ 2 := by fun_prop
        have h := hc.tendsto 0
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
        exact h.mono_left nhdsWithin_le_nhds
      · have hc : Continuous fun x : ℝ => 4 * Real.exp (-(2 * x)) := by fun_prop
        have h := hc.tendsto 0
        simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
        refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
        field_simp
        ring
    exact hL.mono_left (nhdsWithin_mono _ fun s (hs : 0 < s) =>
      Set.mem_compl_singleton_iff.mpr hs.ne')

/-! ### Appendix I: the Gaussian characteristic function -/

/-- Eqs. (I.11)–(I.12): for the standardized Gaussian PDF `f(V) = (2π)^{−1/2}e^{−V²/2}`,
`∫ e^{isV}e^{−V²/2} dV = (π/(1/2))^{1/2}e^{−s²/2} = (2π)^{1/2}e^{−s²/2}`, i.e. the
characteristic function is `Ψ(s) = e^{−s²/2}`. -/
theorem gaussian_charfun (s : ℝ) :
    ∫ V : ℝ, Complex.exp (Complex.I * s * V) * Complex.exp (-((1 / 2 : ℝ) : ℂ) * V ^ 2)
      = ((π : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(s : ℂ) ^ 2 / 2) := by
  rw [fourierIntegral_gaussian (by norm_num) (s : ℂ)]
  congr 2
  push_cast
  ring

/-- Eq. (I.13): if `Y` is standardized Gaussian (law `ν`, with `Ψ_Y(s) = e^{−s²/2}`,
Eq. (I.12)), then `U = μ + σY` is normal with mean `μ` and variance `σ²`, and by Eq. (I.9)
`Ψ_U(s) = e^{iμs − σ²s²/2}`. -/
theorem normal_charfun (ν : Measure ℝ)
    (hY : ∀ s : ℝ, ∫ y, Complex.exp (Complex.I * s * y) ∂ν = Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))
    (μm σ s : ℝ) :
    ∫ y, Complex.exp (Complex.I * s * ((μm + σ * y : ℝ) : ℂ)) ∂ν
      = Complex.exp (Complex.I * μm * s - ((σ ^ 2 * s ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [charfun_affine, hY, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exercise I.1, Eq. (I.18): with `f′` the derivative of `Vf(V)`, integration by parts gives
`F⁻¹{d(Vf)/dV} = −is∫ e^{isV}Vf dV = −s dΨ/ds`, where `dΨ/ds = ∫ iVe^{isV}f dV` (Eq. (I.6)). -/
theorem charfun_derivative_moment (f f' : ℝ → ℂ) (s : ℝ)
    (hg : ∀ V, HasDerivAt (fun V : ℝ => (V : ℂ) * f V) (f' V) V)
    (h1 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * f' V)
    (h2 : Integrable fun V : ℝ =>
      Complex.I * s * Complex.exp (Complex.I * s * V) * ((V : ℂ) * f V))
    (h3 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * ((V : ℂ) * f V)) :
    ∫ V : ℝ, Complex.exp (Complex.I * s * V) * f' V
      = -(s : ℂ) * ∫ V : ℝ, Complex.I * V * Complex.exp (Complex.I * s * V) * f V := by
  rw [charfun_derivative (fun V : ℝ => (V : ℂ) * f V) f' s hg h1 h2 h3, ← integral_mul_left,
    ← integral_mul_left]
  congr 1
  funext V
  try dsimp only
  ring

/-- Eqs. (I.15)–(I.16): for random variables `U` and `Q` with joint PDF `f(V, q)`,
`⟨Qδ(U − V)⟩ = ⟨Q|V⟩f(V)` (Eq. (H.5)), so that `⟨Qe^{iUs}⟩ = ∫ ⟨Q|V⟩f(V)e^{isV} dV`: the
functions `⟨Q|V⟩f(V)` and `⟨Qe^{iUs}⟩` form a Fourier-transform pair. -/
theorem conditional_charfun (f Q : ℝ → ℝ → ℝ) (s : ℝ) (hpos : ∀ V1, Prob.marginal f V1 ≠ 0)
    (hint : Integrable (fun z : ℝ × ℝ => ((Q z.1 z.2 * f z.1 z.2 : ℝ) : ℂ)
      * Complex.exp (Complex.I * s * z.1)) (volume.prod volume)) :
    ∫ z : ℝ × ℝ, ((Q z.1 z.2 * f z.1 z.2 : ℝ) : ℂ) * Complex.exp (Complex.I * s * z.1)
        ∂(volume.prod volume)
      = ∫ V1, ((Prob.condMean f Q V1 * Prob.marginal f V1 : ℝ) : ℂ)
          * Complex.exp (Complex.I * s * V1) := by
  rw [integral_prod _ hint]
  congr 1
  funext V1
  try dsimp only
  have hc : ∫ a, ((Q V1 a * f V1 a : ℝ) : ℂ) = ((∫ a, Q V1 a * f V1 a : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun a => Q V1 a * f V1 a)
  rw [Prob.condMean_mul_marginal f Q V1 (hpos V1), integral_mul_right, hc]

end PopeTF.Appendix
