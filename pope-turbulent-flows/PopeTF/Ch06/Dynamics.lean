import PopeTF.Ch06.Fourier
import PopeTF.Ch06.Isotropic

/-!
# Two-point dynamics and spectral relations (Pope, Chapter 6)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Navier–Stokes equations in conservative form and the evolution of two-point correlations,
the integrated Kármán–Howarth equation, energy conservation in triad interactions of Fourier
modes, the spectrum of velocity gradients, and one-dimensional spectra in isotropic turbulence.

## Main results

* `ns_conservative`, `two_point_dt` — the Navier–Stokes equations in conservative form and the
  time derivative of a two-point correlation, Eqs. (6.70)–(6.71).
* `kh_integrated`, `loitsyanskii_balance` — the Kármán–Howarth equation multiplied by `r⁴` and
  integrated, Eqs. (6.82)–(6.83), (6.91).
* `kronecker_sift` — the Kronecker delta sifts the sum over wavenumbers, Eq. (6.115).
* `triadRate`, `triad_energy` — energy conservation in a triad interaction, Exercise 6.17,
  Eqs. (6.147), (6.149)–(6.150).
* `gradient_spectrum` — the spectrum of velocity gradients, Eqs. (6.176)–(6.177), (6.186).
* `E11iso`, `E22iso`, `one_dim_spectra`, `E11iso_zero` — the one-dimensional spectra of
  isotropic turbulence in terms of `E(κ)`, Eqs. (6.216), (6.221)–(6.226).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory

/-! ### The Navier–Stokes equations in conservative form and two-point correlations -/

/-- Eq. (6.71): with the continuity equation, the Navier–Stokes equations are
`∂Uⱼ/∂t = −∂(UᵢUⱼ)/∂xᵢ − ρ⁻¹∂p/∂xⱼ + ν∂²Uⱼ/∂xᵢ∂xᵢ`. -/
theorem ns_conservative {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (ν ρ : ℝ) (U : Fin 3 → F) (p : F) (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.dt (U j) = -∑ i, K.dx i (U i * U j) - cst ρ⁻¹ * K.dx j p
      + cst ν * ∑ i, K.dx i (K.dx i (U j)) := by
  have hm := h.mom j
  simp only [FieldCalculus.matD, K.adv_conservative U h.cont, FieldCalculus.lap] at hm
  linear_combination hm

/-- Eq. (6.70): the time derivative of the two-point correlation
`⟨uᵢ(x + r)uⱼ(x)⟩` is `⟨uⱼ ∂uᵢ(x + r)/∂t⟩ + ⟨uᵢ(x + r) ∂uⱼ/∂t⟩` (here `ui'` denotes the field
`uᵢ(x + r, t)`). -/
theorem two_point_dt {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F}
    (A : ReynoldsAvg K) (ui' uj : F) :
    K.dt (A.avg (ui' * uj)) = A.avg (uj * K.dt ui') + A.avg (ui' * K.dt uj) := by
  rw [← A.avg_dt, FieldCalculus.dt_mul, map_add]
  ring

/-! ### The Kármán–Howarth equation integrated -/

/-- Eqs. (6.82)–(6.83): writing the Kármán–Howarth equation for the structure functions as
`r⁴∂D_LL/∂t + ⅓ ∂(r⁴D_LLL)/∂r = 2ν ∂(r⁴∂D_LL/∂r)/∂r − (4/3)εr⁴` (Eq. (6.82) multiplied by
`r⁴`; here `A = ∂D_LL/∂t`, `B = D_LLL`, `C = ∂D_LL/∂r`, and `B'`, `C'` are the derivatives of
`r⁴B`, `r⁴C`), integration from `0` to `r` gives
`(3/r⁴)∫₀ʳ s⁴ ∂D_LL/∂t ds = 6ν ∂D_LL/∂r − D_LLL − (4/5)εr` (Eq. (6.83)). -/
theorem kh_integrated (A B C B' C' : ℝ → ℝ) (ν ε r : ℝ) (hr : r ≠ 0)
    (hB : ∀ s, HasDerivAt (fun s => s ^ 4 * B s) (B' s) s)
    (hC : ∀ s, HasDerivAt (fun s => s ^ 4 * C s) (C' s) s)
    (hBc : Continuous B') (hCc : Continuous C')
    (hkh : ∀ s, s ^ 4 * A s + 1 / 3 * B' s = 2 * ν * C' s - 4 / 3 * ε * s ^ 4) :
    3 / r ^ 4 * (∫ s in (0 : ℝ)..r, s ^ 4 * A s) = 6 * ν * C r - B r - 4 / 5 * ε * r := by
  have hint : ∫ s in (0 : ℝ)..r, s ^ 4 * A s
      = ∫ s in (0 : ℝ)..r, (2 * ν * C' s - 4 / 3 * ε * s ^ 4 - 1 / 3 * B' s) := by
    congr 1
    funext s
    linear_combination hkh s
  have h1 : ∫ s in (0 : ℝ)..r, B' s = r ^ 4 * B r - 0 ^ 4 * B 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hB s) (hBc.intervalIntegrable _ _)
  have h2 : ∫ s in (0 : ℝ)..r, C' s = r ^ 4 * C r - 0 ^ 4 * C 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hC s) (hCc.intervalIntegrable _ _)
  have h3 : ∫ s in (0 : ℝ)..r, s ^ 4 = r ^ 5 / 5 := by
    rw [integral_pow]
    norm_num
  have iC : IntervalIntegrable (fun s => 2 * ν * C' s) volume 0 r :=
    (hCc.intervalIntegrable 0 r).const_mul _
  have iP : IntervalIntegrable (fun s : ℝ => 4 / 3 * ε * s ^ 4) volume 0 r :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 r
  have iB : IntervalIntegrable (fun s => 1 / 3 * B' s) volume 0 r :=
    (hBc.intervalIntegrable 0 r).const_mul _
  have iCP : IntervalIntegrable (fun s => 2 * ν * C' s - 4 / 3 * ε * s ^ 4) volume 0 r :=
    iC.sub iP
  rw [hint, intervalIntegral.integral_sub iCP iB, intervalIntegral.integral_sub iC iP,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, h2, h3]
  have h0 : (0 : ℝ) ^ 4 = 0 := by norm_num
  simp only [h0, zero_mul, sub_zero]
  field_ring

/-- Eq. (6.91): the Kármán–Howarth equation (6.75) multiplied by `r⁴`,
`r⁴∂(u′²f)/∂t − u′³∂(r⁴k̄)/∂r = 2νu′²∂(r⁴∂f/∂r)/∂r` (here `A = ∂(u′²f)/∂t`, and `K'`, `G'` are
the derivatives of `r⁴k̄` and `r⁴∂f/∂r`, `fr = ∂f/∂r`), integrated from `0` to `R`:
`∫₀ᴿ r⁴ ∂(u′²f)/∂t dr − u′³R⁴k̄(R) = 2νu′²R⁴ ∂f/∂r(R)`. -/
theorem loitsyanskii_balance (A kb fr K' G' : ℝ → ℝ) (ν u2 u3 R : ℝ)
    (hK : ∀ s, HasDerivAt (fun s => s ^ 4 * kb s) (K' s) s)
    (hG : ∀ s, HasDerivAt (fun s => s ^ 4 * fr s) (G' s) s)
    (hKc : Continuous K') (hGc : Continuous G')
    (hkh : ∀ s, s ^ 4 * A s - u3 * K' s = 2 * ν * u2 * G' s) :
    (∫ s in (0 : ℝ)..R, s ^ 4 * A s) - u3 * (R ^ 4 * kb R) = 2 * ν * u2 * (R ^ 4 * fr R) := by
  have hint : ∫ s in (0 : ℝ)..R, s ^ 4 * A s
      = ∫ s in (0 : ℝ)..R, (u3 * K' s + 2 * ν * u2 * G' s) := by
    congr 1
    funext s
    linear_combination hkh s
  have h1 : ∫ s in (0 : ℝ)..R, K' s = R ^ 4 * kb R - 0 ^ 4 * kb 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hK s) (hKc.intervalIntegrable _ _)
  have h2 : ∫ s in (0 : ℝ)..R, G' s = R ^ 4 * fr R - 0 ^ 4 * fr 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (hGc.intervalIntegrable _ _)
  rw [hint, intervalIntegral.integral_add ((hKc.intervalIntegrable 0 R).const_mul _)
      ((hGc.intervalIntegrable 0 R).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
  have h0 : (0 : ℝ) ^ 4 = 0 := by norm_num
  simp only [h0, zero_mul, sub_zero]
  ring

/-! ### Fourier modes -/

/-- Eq. (6.115): the Kronecker delta sifts the sum over wavenumbers,
`∑_{κ′} ĝ(κ′)δ_{κ,κ′} = ĝ(κ)`. -/
theorem kronecker_sift {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℂ) (κ : ι)
    (hκ : κ ∈ S) : ∑ κ' ∈ S, g κ' * (if κ = κ' then 1 else 0) = g κ := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hκ, ↓reduceIte]

/-- The bilinear (unconjugated) product of complex vectors. -/
def dotC (a b : Fin 3 → ℂ) : ℂ := ∑ j, a j * b j

/-- `κ · a` for a real wavevector and a complex vector. -/
def kdotC (κ : Vec) (a : Fin 3 → ℂ) : ℂ := ∑ j, (κ j : ℂ) * a j

/-- Eq. (6.149): the rate of change of the energy `½a·a*` of the mode `a = û(κᵃ)` in a triad,
`−ℑ{(a·b)(κᵃ·c) + (a·c)(κᵃ·b)}`. -/
def triadRate (κa : Vec) (a b c : Fin 3 → ℂ) : ℝ :=
  -(dotC a b * kdotC κa c + dotC a c * kdotC κa b).im

/-- Exercise 6.17, Eqs. (6.147), (6.150): for a triad `κᵃ + κᵇ + κᶜ = 0` of solenoidal modes
(`κᵃ·a = κᵇ·b = κᶜ·c = 0`), the energy-transfer rates (6.149) sum to zero:
`d(a·a* + b·b* + c·c*)/dt = 0`; the nonlinear interaction only redistributes energy. -/
theorem triad_energy (κa κb κc : Vec) (a b c : Fin 3 → ℂ)
    (hsum : ∀ j, κa j + κb j + κc j = 0) (ha : kdotC κa a = 0) (hb : kdotC κb b = 0)
    (hc : kdotC κc c = 0) :
    triadRate κa a b c + triadRate κb b c a + triadRate κc c a b = 0 := by
  have hs : ∀ j, (κa j : ℂ) + κb j + κc j = 0 := fun j => by
    have := congrArg (fun x : ℝ => (x : ℂ)) (hsum j)
    push_cast at this
    exact this
  have hZ : dotC a b * kdotC κa c + dotC a c * kdotC κa b
      + (dotC b c * kdotC κb a + dotC b a * kdotC κb c)
      + (dotC c a * kdotC κc b + dotC c b * kdotC κc a) = 0 := by
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    simp only [dotC, kdotC, Fin.sum_univ_three] at ha hb hc ⊢
    linear_combination
      ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * c 0 + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * b 0
        + (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * a 0) * h0
      + ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * c 1 + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * b 1
        + (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * a 1) * h1
      + ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * c 2 + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * b 2
        + (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * a 2) * h2
      - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * hc - (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * hb
      - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * ha
  have him := congrArg Complex.im hZ
  simp only [triadRate, Complex.add_im, Complex.zero_im] at him ⊢
  linarith

/-- Eqs. (6.176)–(6.177), (6.186): the Fourier coefficient of `∂uᵢ/∂xₖ` is `iκₖûᵢ`, so the
covariance of velocity gradients over an ensemble of modes is
`⟨(iκₖûᵢ)*(iκₗûⱼ)⟩ = ⟨κₖκₗ û*ᵢûⱼ⟩`, i.e. `⟨∂uᵢ/∂xₖ ∂uⱼ/∂xₗ⟩ = ∑ κₖκₗ R̂ᵢⱼ`. -/
theorem gradient_spectrum {N : ℕ} (w : Fin N → ℝ) (κ : Fin N → Vec) (uh : Fin N → Fin 3 → ℂ)
    (i j k l : Fin 3) :
    ∑ n, (w n : ℂ) * (starRingEnd ℂ (Complex.I * κ n k * uh n i) * (Complex.I * κ n l * uh n j))
      = ∑ n, (w n : ℂ) * ((κ n k : ℂ) * κ n l * (starRingEnd ℂ (uh n i) * uh n j)) := by
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination
    (-((w n : ℂ) * κ n k * κ n l * (starRingEnd ℂ (uh n i) * uh n j))) * Complex.I_sq

/-! ### One-dimensional spectra in isotropic turbulence -/

/-- Eq. (6.216): `E₁₁(κ₁) = ∫_{κ₁}^∞ (E/κ)(1 − κ₁²/κ²) dκ = I₁(κ₁) − κ₁²I₃(κ₁)`, where
`Iₙ(κ₁) = ∫_{κ₁}^∞ E(κ)κ^{−n} dκ`. -/
def E11iso (I1 I3 : ℝ → ℝ) (κ1 : ℝ) : ℝ := I1 κ1 - κ1 ^ 2 * I3 κ1

/-- Eq. (6.226): `E₂₂(κ₁) = ½∫_{κ₁}^∞ (E/κ)(1 + κ₁²/κ²) dκ = ½(I₁(κ₁) + κ₁²I₃(κ₁))`. -/
def E22iso (I1 I3 : ℝ → ℝ) (κ1 : ℝ) : ℝ := 1 / 2 * (I1 κ1 + κ1 ^ 2 * I3 κ1)

/-- Exercises 6.28–6.29, Eqs. (6.221)–(6.224): with `dI₁/dκ₁ = −E(κ₁)/κ₁` and
`dI₃/dκ₁ = −E(κ₁)/κ₁³` (the fundamental theorem of calculus),
`dE₁₁/dκ₁ = −2κ₁ ∫_{κ₁}^∞ Eκ^{−3} dκ` (Eq. (6.221)),
`d²E₁₁/dκ₁² = 2E(κ₁)/κ₁² − 2∫_{κ₁}^∞ Eκ^{−3} dκ` (Eq. (6.222)), and
`d(½E₁₁ + E₂₂)/dκ = −E(κ)/κ`, i.e. `E(κ) = −κ d(½E₁₁ + E₂₂)/dκ = −κ d(½Eᵢᵢ)/dκ`
(Eqs. (6.223)–(6.224)). -/
theorem one_dim_spectra (E I1 I3 : ℝ → ℝ) (κ1 : ℝ) (hκ : κ1 ≠ 0)
    (hI1 : HasDerivAt I1 (-(E κ1 / κ1)) κ1) (hI3 : HasDerivAt I3 (-(E κ1 / κ1 ^ 3)) κ1) :
    HasDerivAt (E11iso I1 I3) (-2 * κ1 * I3 κ1) κ1
      ∧ HasDerivAt (fun x => -2 * x * I3 x) (2 * E κ1 / κ1 ^ 2 - 2 * I3 κ1) κ1
      ∧ HasDerivAt (fun x => 1 / 2 * E11iso I1 I3 x + E22iso I1 I3 x) (-(E κ1 / κ1)) κ1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (hI1.sub ((hasDerivAt_pow 2 κ1).mul hI3)).congr_deriv ?_
    field_ring
  · refine (((hasDerivAt_id' κ1).const_mul (-2)).mul hI3).congr_deriv ?_
    field_ring
  · have e : (fun x => 1 / 2 * E11iso I1 I3 x + E22iso I1 I3 x) = I1 := by
      funext x
      unfold E11iso E22iso
      ring
    rw [e]
    exact hI1

/-- Eq. (6.225): at `κ₁ = 0`, `E₁₁(0) = ∫₀^∞ E(κ)/κ dκ`, so `L₁₁ = πE₁₁(0)/(2u′²)` gives
`L₁₁ = (π/(2u′²))∫₀^∞ E(κ)/κ dκ`. -/
theorem E11iso_zero (I1 I3 : ℝ → ℝ) (u2 : ℝ) :
    E11iso I1 I3 0 = I1 0 ∧ π / (2 * u2) * E11iso I1 I3 0 = π / (2 * u2) * I1 0 := by
  have h : E11iso I1 I3 0 = I1 0 := by
    unfold E11iso
    ring
  exact ⟨h, by rw [h]⟩

end PopeTF.Ch06
