import PopeTF.Ch13.Supplement
import PopeTF.Ch03.Moments
import PopeTF.Ch06.Kolmogorov
import PopeTF.Ch06.Fourier
import PopeTF.Appendix.Stochastic

/-!
# Large-eddy simulation: filtering analysis, Smagorinsky model and spectral LES (Pope, Chapter 13)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

This file collects the derivations of Chapter 13 that need integrals over wavenumber (with the
Gamma function), moments of three-dimensional filters, finite triad sums in wavenumber space,
and the algebra of the Smagorinsky and dynamic models. It covers:

* projection filters and filtered spectra — Eqs. (13.33)–(13.34), (13.39)–(13.42),
  (13.47)–(13.48), (13.54);
* resolution estimates — Eqs. (13.68)–(13.72), (13.97);
* the filtered rate of strain — Eqs. (13.79)–(13.86), (13.124)–(13.126);
* the Smagorinsky model and its filter — Eqs. (13.134)–(13.151);
* limiting behaviors — Eqs. (13.152)–(13.165), (13.173)–(13.176), (13.183)–(13.188);
* LES in wavenumber space — Eqs. (13.191)–(13.207), (13.213), (13.225), (13.230)–(13.241);
* test filters and further models — Eqs. (13.242)–(13.246), (13.262)–(13.267), (13.284),
  (13.287), (13.291), (13.299).

## Main results

* `projection_filter` — Eqs. (13.30)–(13.34): the projection onto basis functions on `[0, L]` is
  a filter.
* `filtered_spectrum_full` — Exercise 13.7, Eqs. (13.40)–(13.42): the spectrum of the filtered
  field is `Ē₁₁(κ) = |Ĝ(κ)|²E₁₁(κ)`.
* `residual_energy_gaussian` — Exercise 13.10, Eq. (13.69): the residual kinetic energy for the
  Gaussian filter, `k_r = A(Δ²/12)^{1/3}I₀/2`.
* `planar_filter_fraction` — Exercise 13.13, Eq. (13.72): the filtered spectrum when the filter
  acts in the 1–2 plane only.
* `af_pao` — Exercise 13.16, Eq. (13.86): `a_f = 18π^{−2/3}` for the Pao filter.
* `strain_pao_pao` — Exercise 13.16, Eqs. (13.83)–(13.85): `⟨S̄²⟩` for the Pao spectrum and the
  Pao filter.
* `filtered_dissipation_fraction` — Exercise 13.23, Eq. (13.126): the dissipation from the
  filtered motions, `ε_f/ε = (1 + Δ/(8η))^{−4/3}`.
* `lilly_pao` — Exercise 13.25, Eq. (13.134): with the Pao value of `a_f`, the Lilly analysis
  gives `C_S = π^{1/2}(18C)^{−3/4}`.
* `smagorinsky_filter_pao` — Eq. (13.141): the transfer function of the Smagorinsky filter.
* `smagorinsky_coefficient_effective` — Exercise 13.26, Eqs. (13.146)–(13.148): the Smagorinsky
  coefficient `C_S² = γ[γ + (η/Δ)^{4/3}]^{1/2}`.
* `implied_smagorinsky_constant` — Exercise 13.27, Eq. (13.151): the Smagorinsky constant
  implied by the model-spectrum filter (13.150).
* `filter_residual_stress_linear` — Exercise 13.28, Eqs. (13.152) and (13.157): for a velocity
  field linear over the filter width, `τᴿᵢⱼ = (Δ²/12)(∂Uᵢ/∂x_k)(∂Uⱼ/∂x_k)`.
* `reynolds_stress_from_LES` — Exercise 13.32, Eqs. (13.185)–(13.187): if filtering does not
  change means, `⟨uᵢuⱼ⟩ = R^f_ij + ⟨Cᵢⱼ⟩ + ⟨Rᵢⱼ⟩` (resolved, cross and SGS Reynolds stresses).
* `triad_split` — Eqs. (13.201)–(13.207), (13.236)–(13.237): the split of the triad sums
  according to whether both wavenumbers are resolved.
* `residual_nonlinear_exact` — Eq. (13.235): the exact residual term for an invertible filter.
* `gaussian_filter_composition` — Eqs. (13.245)–(13.246), in one dimension: successive Gaussian
  filters of widths `Δa` and `Δb` make the Gaussian filter of width `(Δa² + Δb²)^{1/2}`.
* `dynamic_laminar_cS` — Exercise 13.42, Eq. (13.264): the dynamic coefficient for a velocity
  field that varies linearly over the filter widths.
-/

noncomputable section

namespace PopeTF.Ch13

open Real MeasureTheory Filter Topology

/-! ### Integration helpers -/

/-- Integrals over `(a, ∞)` only see the integrand on `(a, ∞)`. -/
theorem Ioi_congr {f g : ℝ → ℝ} (a : ℝ) (h : ∀ x, a < x → f x = g x) :
    ∫ x in Set.Ioi a, f x = ∫ x in Set.Ioi a, g x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h x hx

/-- `∫₀^∞ x^q e^{−bx^p} dx = b^{−(q+1)/p}(1/p)Γ((q + 1)/p)`. -/
theorem gamma_rpow_integral {p q b : ℝ} (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-b * x ^ p)
      = b ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) := by
  exact integral_rpow_mul_exp_neg_mul_rpow hp hq hb

/-- Linearity of the integral over a finite sum with constant coefficients. -/
theorem integral_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Vec → ℝ)
    (hf : ∀ k, Integrable (f k)) :
    ∫ r, ∑ k ∈ s, c k * f k r = ∑ k ∈ s, c k * ∫ r, f k r := by
  rw [integral_finset_sum s (fun k _ => (hf k).const_mul (c k))]
  exact Finset.sum_congr rfl fun k _ => integral_mul_left (c k) (f k)

/-- Linearity of the integral over a finite double sum with constant coefficients. -/
theorem integral_sum_sum_mul {ι : Type*} (s t : Finset ι) (c : ι → ι → ℝ)
    (f : ι → ι → Vec → ℝ) (hf : ∀ k l, Integrable (f k l)) :
    ∫ r, ∑ k ∈ s, ∑ l ∈ t, c k l * f k l r = ∑ k ∈ s, ∑ l ∈ t, c k l * ∫ r, f k l r := by
  rw [integral_finset_sum s
    (fun k _ => integrable_finset_sum t (fun l _ => (hf k l).const_mul (c k l)))]
  exact Finset.sum_congr rfl fun k _ => integral_sum_mul t (c k) (f k) (hf k)

/-! ### Projections and filtered spectra -/

/-- Eqs. (13.30)–(13.34): the projection onto basis functions `φₙ` on `[0, L]` is a filter. With
`vₘ = (1/L)∫₀^L φₘU dx` and coefficients `aₙ = ∑ₘ (B⁻¹)ₙₘvₘ` (here `Binv` is any matrix; for the
projection it is the inverse of the symmetric matrix `B`), the projection `Ū(x) = ∑ₙ aₙφₙ(x)` is
`Ū(x) = ∫_{x−L}^{x} G(r, x)U(x − r) dr` with `G(r, x) = (1/L)∑ₙ∑ₘ (B⁻¹)ₙₘφₙ(x)φₘ(x − r)`. -/
theorem projection_filter {N : ℕ} (L : ℝ) (φ : Fin N → ℝ → ℝ) (U : ℝ → ℝ)
    (Binv : Fin N → Fin N → ℝ)
    (hint : ∀ m, IntervalIntegrable (fun y => φ m y * U y) volume 0 L) (x : ℝ) :
    ∑ n, (∑ m, Binv n m * (1 / L * ∫ y in (0 : ℝ)..L, φ m y * U y)) * φ n x
      = ∫ r in (x - L)..x, (1 / L * ∑ n, ∑ m, Binv n m * φ n x * φ m (x - r)) * U (x - r) := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := x - L) (b := x)
    (fun y => (1 / L * ∑ n, ∑ m, Binv n m * φ n x * φ m y) * U y) x
  simp only [sub_self, sub_sub_cancel] at hsub
  rw [hsub]
  have e : (fun y => (1 / L * ∑ n, ∑ m, Binv n m * φ n x * φ m y) * U y)
      = fun y => ∑ n, ∑ m, (1 / L * Binv n m * φ n x) * (φ m y * U y) := by
    funext y
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hi : ∀ n, IntervalIntegrable
      (fun y => ∑ m, (1 / L * Binv n m * φ n x) * (φ m y * U y)) volume 0 L := by
    intro n
    have h := IntervalIntegrable.sum Finset.univ
      (fun m _ => (hint m).const_mul (1 / L * Binv n m * φ n x))
    simpa only [Finset.sum_fn] using h
  rw [e, intervalIntegral.integral_finset_sum (fun n _ => hi n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finset_sum
    (fun m _ => (hint m).const_mul (1 / L * Binv n m * φ n x)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Exercise 13.7, Eq. (13.39): if the mean of the product of filtered fields is the double
filter integral of the two-point correlation `C(x, x′) = ⟨u(x)u(x′)⟩`, and the field is
homogeneous, `C(x, x′) = R(x − x′)`, then the autocovariance of the filtered field is
`R̄(r) = ∫∫ G(y)G(z)R(r + z − y) dy dz`. -/
theorem filtered_autocov (G R : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (hhom : ∀ a b, C a b = R (a - b))
    (Rbar : ℝ → ℝ) (x : ℝ)
    (hmean : ∀ r, Rbar r = ∫ y, ∫ z, G y * G z * C (x + r - y) (x - z)) (r : ℝ) :
    Rbar r = ∫ y, ∫ z, G y * G z * R (r + z - y) := by
  rw [hmean]
  congr 1
  funext y
  congr 1
  funext z
  rw [hhom, show x + r - y - (x - z) = r + z - y by ring]

/-- Eq. (13.36): the one-dimensional spectrum `E₁₁(κ) = (1/π)∫ R(r)e^{−iκr} dr`. -/
def spec11 (R : ℝ → ℝ) (κ : ℝ) : ℂ := 1 / π * ∫ r, (R r : ℂ) * Complex.exp (-(κ * r) * Complex.I)

/-- Eq. (13.41): for fixed `y` and `z` the shifted transform is again the spectrum,
`(1/π)∫ R(r + s)e^{−iκ(r+s)} dr = E₁₁(κ)` (`s = z − y`). -/
theorem spec11_shift (R : ℝ → ℝ) (κ s : ℝ) :
    1 / π * ∫ r, (R (r + s) : ℂ) * Complex.exp (-(κ * ((r + s : ℝ) : ℂ)) * Complex.I)
      = spec11 R κ := by
  rw [spec11, integral_add_right_eq_self (μ := volume)
    (fun r : ℝ => (R r : ℂ) * Complex.exp (-(κ * r) * Complex.I)) s]

/-- Eqs. (13.40)–(13.42) (Exercise 13.7): the spectrum of the filtered field. Writing
`e^{−iκr} = e^{−iκy}e^{iκz}e^{−iκ(r+z−y)}` (13.40) and using (13.41), the transform of
`R̄(r) = ∫∫ G(y)G(z)R(r + z − y) dy dz` is `Ē₁₁(κ) = Ĝ(κ)Ĝ*(κ)E₁₁(κ) = |Ĝ(κ)|²E₁₁(κ)` (assuming
the triple integral converges absolutely). -/
theorem filtered_spectrum_full (G R : ℝ → ℝ) (κ : ℝ)
    (hint1 : Integrable (Function.uncurry fun (r y : ℝ) => ∫ z : ℝ,
      (G y : ℂ) * G z * R (r + z - y) * Complex.exp (-(κ * r) * Complex.I)) (volume.prod volume))
    (hint2 : ∀ y : ℝ, Integrable (Function.uncurry fun (r z : ℝ) =>
      (G y : ℂ) * G z * R (r + z - y) * Complex.exp (-(κ * r) * Complex.I)) (volume.prod volume)) :
    1 / π * ∫ r : ℝ, ∫ y : ℝ, ∫ z : ℝ,
        (G y : ℂ) * G z * R (r + z - y) * Complex.exp (-(κ * r) * Complex.I)
      = transfer G κ * starRingEnd ℂ (transfer G κ) * spec11 R κ := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : ∀ r y z : ℝ, Complex.exp (-(κ * r) * Complex.I)
      = Complex.exp (-(κ * y) * Complex.I) * Complex.exp ((κ * z) * Complex.I)
        * Complex.exp (-(κ * ((r + (z - y) : ℝ) : ℂ)) * Complex.I) := by
    intro r y z
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hb : ∫ z : ℝ, (G z : ℂ) * Complex.exp ((κ * z) * Complex.I)
      = starRingEnd ℂ (transfer G κ) := by
    rw [transfer, ← integral_conj]
    congr 1
    funext z
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 2
    ring
  have step : ∀ y : ℝ, ∫ r : ℝ, ∫ z : ℝ,
        (G y : ℂ) * G z * R (r + z - y) * Complex.exp (-(κ * r) * Complex.I)
      = ∫ z : ℝ, ((G y : ℂ) * Complex.exp (-(κ * y) * Complex.I))
          * (((G z : ℂ) * Complex.exp ((κ * z) * Complex.I)) * (π * spec11 R κ)) := by
    intro y
    rw [integral_integral_swap (hint2 y)]
    congr 1
    funext z
    have e : (fun r : ℝ => (G y : ℂ) * G z * R (r + z - y) * Complex.exp (-(κ * r) * Complex.I))
        = fun r : ℝ => ((G y : ℂ) * Complex.exp (-(κ * y) * Complex.I))
          * ((G z : ℂ) * Complex.exp ((κ * z) * Complex.I))
          * ((R (r + (z - y)) : ℂ) * Complex.exp (-(κ * ((r + (z - y) : ℝ) : ℂ)) * Complex.I)) := by
      funext r
      rw [hexp r y z, show r + z - y = r + (z - y) by ring]
      ring
    have hs : ∫ r : ℝ, (R (r + (z - y)) : ℂ) * Complex.exp (-(κ * ((r + (z - y) : ℝ) : ℂ))
        * Complex.I) = π * spec11 R κ := by
      rw [← spec11_shift R κ (z - y)]
      field_ring
    rw [e, integral_mul_left, hs]
    ring
  rw [integral_integral_swap hint1]
  simp only [step]
  have hz : ∀ y : ℝ, ∫ z : ℝ, ((G y : ℂ) * Complex.exp (-(κ * y) * Complex.I))
        * (((G z : ℂ) * Complex.exp ((κ * z) * Complex.I)) * (π * spec11 R κ))
      = ((G y : ℂ) * Complex.exp (-(κ * y) * Complex.I))
        * (starRingEnd ℂ (transfer G κ) * (π * spec11 R κ)) := by
    intro y
    rw [integral_mul_left, integral_mul_right, hb]
  simp only [hz]
  rw [integral_mul_right]
  rw [show (∫ y : ℝ, (G y : ℂ) * Complex.exp (-(κ * y) * Complex.I)) = transfer G κ from rfl]
  field_ring

/-- Eqs. (13.10)–(13.11) and (13.47)–(13.48): filtering a Fourier mode multiplies it by the
transfer function, `∫ G(r)e^{iκ(x−r)} dr = Ĝ(κ)e^{iκx}`. -/
theorem filter_mode (G : ℝ → ℝ) (κ x : ℝ) :
    ∫ r, (G r : ℂ) * Complex.exp ((κ * ((x - r : ℝ) : ℂ)) * Complex.I)
      = transfer G κ * Complex.exp ((κ * x) * Complex.I) := by
  rw [transfer, ← integral_mul_right]
  congr 1
  funext r
  rw [mul_assoc (G r : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Eqs. (13.43)–(13.48): the filtered Fourier series. Filtering the series
`u(x) = ∑ₙ cₙe^{iκₙx}` mode by mode gives `ū(x) = ∑ₙ c̄ₙe^{iκₙx}` with `c̄ₙ = Ĝ(κₙ)cₙ`. -/
theorem filter_series {ι : Type*} (s : Finset ι) (G : ℝ → ℝ) (κ : ι → ℝ) (c : ι → ℂ) (x : ℝ) :
    ∑ n ∈ s, c n * ∫ r, (G r : ℂ) * Complex.exp ((κ n * ((x - r : ℝ) : ℂ)) * Complex.I)
      = ∑ n ∈ s, transfer G (κ n) * c n * Complex.exp ((κ n * x) * Complex.I) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [filter_mode]
  ring

/-- Eq. (13.54): the series `ũ(x) = ∑_{n=1−N/2}^{N/2} c̃ₙe^{iκₙx}` with `N` modes
(`κₙ = 2πn/L`, Eq. (13.44)). -/
def truncSeries (N : ℕ) (L : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 - (N : ℤ) / 2) ((N : ℤ) / 2),
    c n * Complex.exp (((2 * π * n / L * x : ℝ) : ℂ) * Complex.I)

/-! ### Resolution estimates -/

/-- Eq. (13.68): with `Δ = π/κc`, `ℓ_EI = L₁₁/6` and `L₁₁ = 0.43L`, the filter width is
`Δ/ℓ_EI = 6π/(0.43κcL)`. -/
theorem filter_width_EI (κc L : ℝ) (hκ : κc ≠ 0) (hL : L ≠ 0) :
    (π / κc) / (0.43 * L / 6) = 6 * π / (0.43 * (κc * L)) := by
  field_ring

/-- Eq. (13.68): for `κcL = (15C/2)^{3/2}` with `C = 1.5` (Eq. (13.67)) the ratio
`6π/(0.43κcL)` is about 1.16. -/
theorem filter_width_EI_value :
    1.16 < 6 * π / (0.43 * ((11.25 : ℝ) * Real.sqrt 11.25)) ∧
      6 * π / (0.43 * ((11.25 : ℝ) * Real.sqrt 11.25)) < 1.17 := by
  have h1 : (3.3538 : ℝ) < Real.sqrt 11.25 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 11.25 < 3.3547 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hpos : 0 < 0.43 * ((11.25 : ℝ) * Real.sqrt 11.25) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

/-- The scaled integral `∫₀^∞ (1 − e^{−by})y^{−4/3} dy = b^{1/3}I₀`. -/
theorem scaled_I0 (b : ℝ) (hb : 0 < b) :
    ∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-(b * y))) * y ^ (-(4 / 3) : ℝ)
      = b ^ (1 / 3 : ℝ) * I0 := by
  have hb0 := hb.ne'
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => (1 - Real.exp (-t)) * (t / b) ^ (-(4 / 3) : ℝ)) 0 hb
  rw [mul_zero, smul_eq_mul] at h
  have e1 : ∀ y : ℝ, (1 - Real.exp (-(b * y))) * (b * y / b) ^ (-(4 / 3) : ℝ)
      = (1 - Real.exp (-(b * y))) * y ^ (-(4 / 3) : ℝ) := by
    intro y
    rw [mul_div_cancel_left₀ y hb0]
  simp only [e1] at h
  rw [h]
  have e2 : ∀ t : ℝ, 0 < t → (1 - Real.exp (-t)) * (t / b) ^ (-(4 / 3) : ℝ)
      = b ^ (4 / 3 : ℝ) * ((1 - Real.exp (-t)) * t ^ (-(4 / 3) : ℝ)) := by
    intro t ht
    have hb43 : b ^ (4 / 3 : ℝ) ≠ 0 := by positivity
    rw [Real.div_rpow ht.le hb.le, Real.rpow_neg hb.le]
    field_ring
  rw [Ioi_congr 0 e2, integral_mul_left, ← I0]
  have e3 : b⁻¹ * b ^ (4 / 3 : ℝ) = b ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hb, Real.rpow_one]
    field_ring
  rw [← mul_assoc, e3]

/-- Exercise 13.10, Eq. (13.69): for the Gaussian filter (`|Ĝ|² = e^{−κ²Δ²/12}`) and the
inertial-range spectrum `E = Aκ^{−5/3}` (`A = Cε^{2/3}`), the residual kinetic energy is
`k_r = ∫₀^∞ (1 − |Ĝ|²)E dκ = A(Δ²/12)^{1/3}I₀/2` (substitute `y = κ²`, then scale). -/
theorem residual_energy_gaussian (A Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ κ in Set.Ioi (0 : ℝ), (1 - Real.exp (-(κ ^ 2 * Δ ^ 2 / 12))) * (A * κ ^ (-(5 / 3) : ℝ))
      = A * (Δ ^ 2 / 12) ^ (1 / 3 : ℝ) / 2 * I0 := by
  have hb : 0 < Δ ^ 2 / 12 := by positivity
  have h1 := integral_comp_rpow_Ioi
    (fun y : ℝ => A / 2 * ((1 - Real.exp (-(Δ ^ 2 / 12 * y))) * y ^ (-(4 / 3) : ℝ)))
    (show (2 : ℝ) ≠ 0 by norm_num)
  have e1 : ∀ κ : ℝ, 0 < κ → (1 - Real.exp (-(κ ^ 2 * Δ ^ 2 / 12))) * (A * κ ^ (-(5 / 3) : ℝ))
      = (|(2 : ℝ)| * κ ^ ((2 : ℝ) - 1)) • (A / 2 * ((1 - Real.exp (-(Δ ^ 2 / 12 * κ ^ (2 : ℝ))))
          * (κ ^ (2 : ℝ)) ^ (-(4 / 3) : ℝ))) := by
    intro κ hκ
    have hp : (κ ^ (2 : ℝ)) ^ (-(4 / 3) : ℝ) = κ ^ (-(8 / 3) : ℝ) := by
      rw [← Real.rpow_mul hκ.le]
      norm_num
    have hq : κ ^ ((2 : ℝ) - 1) * κ ^ (-(8 / 3) : ℝ) = κ ^ (-(5 / 3) : ℝ) := by
      rw [← Real.rpow_add hκ]
      norm_num
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, hp, Real.rpow_two,
      show Δ ^ 2 / 12 * κ ^ 2 = κ ^ 2 * Δ ^ 2 / 12 by ring, ← hq]
    ring
  rw [Ioi_congr 0 e1, h1, integral_mul_left, scaled_I0 _ hb]
  ring

/-- Eq. (13.69): the constant `(Δ²/12)^{1/3}/2 = 96^{−1/3}Δ^{2/3}`. -/
theorem gaussian_kr_factor (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    (Δ ^ 2 / 12) ^ (1 / 3 : ℝ) / 2 = ((96 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * Δ ^ (2 / 3 : ℝ) := by
  have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = 2 ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h12 : (12 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast Δ 2,
    ← Real.rpow_mul hΔ, show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num,
    show (96 : ℝ) = 8 * 12 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h8]
  field_ring

/-- Eq. (13.69): with `k = (εL)^{2/3}` (`L = k^{3/2}/ε`), the fraction of the energy in the
residual motions for the Gaussian filter is `k_r/k = CI₀96^{−1/3}(Δ/L)^{2/3}`. -/
theorem gaussian_kr_ratio (C ε Δ L I : ℝ) (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hL : 0 < L) :
    C * ε ^ (2 / 3 : ℝ) * (((96 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * Δ ^ (2 / 3 : ℝ)) * I
        / (ε * L) ^ (2 / 3 : ℝ)
      = C * I * ((96 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (Δ / L) ^ (2 / 3 : ℝ) := by
  rw [Real.mul_rpow hε.le hL.le, Real.div_rpow hΔ hL.le]
  have h1 : ε ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  have h2 : L ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  have h3 : (96 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  field_ring

/-- Eq. (13.71): if `k_r/k = CI₀96^{−1/3}(Δ/L)^{2/3} = 1/5` (80% of the energy resolved), then
`κcL = πL/Δ = π(5CI₀/96^{1/3})^{3/2}`. -/
theorem gaussian_cutoff_80 (C I Δ L : ℝ) (hC : 0 < C) (hI : 0 < I) (hΔ : 0 < Δ) (hL : 0 < L)
    (h : C * I * ((96 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (Δ / L) ^ (2 / 3 : ℝ) = 1 / 5) :
    π / Δ * L = π * (5 * C * I / (96 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  have h96 : (0 : ℝ) < (96 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h96' := h96.ne'
  have hq : 0 < Δ / L := div_pos hΔ hL
  have hb : (Δ / L) ^ (2 / 3 : ℝ) = (96 : ℝ) ^ (1 / 3 : ℝ) / (5 * C * I) := by
    rw [eq_div_iff (by positivity)]
    calc (Δ / L) ^ (2 / 3 : ℝ) * (5 * C * I)
        = 5 * (C * I * ((96 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (Δ / L) ^ (2 / 3 : ℝ))
          * (96 : ℝ) ^ (1 / 3 : ℝ) := by field_ring
      _ = (96 : ℝ) ^ (1 / 3 : ℝ) := by rw [h]; ring
  have hq' : Δ / L = ((96 : ℝ) ^ (1 / 3 : ℝ) / (5 * C * I)) ^ (3 / 2 : ℝ) := by
    rw [← hb, ← Real.rpow_mul hq.le]
    norm_num
  have hinv : (5 * C * I / (96 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = L / Δ := by
    rw [← inv_div, Real.inv_rpow (by positivity), ← hq', inv_div]
  rw [hinv]
  ring

/-- Exercise 13.17, Eq. (13.97): with the sharp spectral filter at `κc = π/Δ` in the inertial
subrange, `k_r = ∫_{κc}^∞ Cε^{2/3}κ^{−5/3} dκ = (3/2)C(εΔ/π)^{2/3}`. -/
theorem residual_energy_sharp_width (C ε Δ : ℝ) (hε : 0 < ε) (hΔ : 0 < Δ) :
    ∫ κ in Set.Ioi (π / Δ), C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
      = 3 / 2 * C * (ε * Δ / π) ^ (2 / 3 : ℝ) := by
  have hκ : 0 < π / Δ := div_pos Real.pi_pos hΔ
  rw [residual_energy_sharp _ _ hκ, Real.rpow_neg hκ.le, ← Real.inv_rpow hκ.le, inv_div,
    mul_div_assoc, Real.mul_rpow hε.le (by positivity)]
  ring

/-- Archimedes: on a sphere, `u = κ₃/κ` is uniformly distributed on `[−1, 1]`; the two caps
`|u| > c` (`0 ≤ c ≤ 1`) carry the fraction `1 − c` of the area. -/
theorem cap_fraction (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (volume ({u : ℝ | c < |u|} ∩ Set.Icc (-1) 1)).toReal / 2 = 1 - c := by
  have hset : {u : ℝ | c < |u|} ∩ Set.Icc (-1) 1 = Set.Ico (-1) (-c) ∪ Set.Ioc c 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_union, Set.mem_Ico,
      Set.mem_Ioc]
    constructor
    · rintro ⟨hu, h1u, h2u⟩
      rcases lt_abs.mp hu with h | h
      · exact Or.inr ⟨h, h2u⟩
      · exact Or.inl ⟨h1u, by linarith⟩
    · rintro (⟨h1u, h2u⟩ | ⟨h1u, h2u⟩)
      · exact ⟨lt_abs.mpr (Or.inr (by linarith)), h1u, by linarith⟩
      · exact ⟨lt_abs.mpr (Or.inl h1u), by linarith, h2u⟩
  have hd : Disjoint (Set.Ico (-1 : ℝ) (-c)) (Set.Ioc c 1) := by
    refine Set.disjoint_left.mpr fun u hu hu' => ?_
    simp only [Set.mem_Ico, Set.mem_Ioc] at hu hu'
    linarith
  rw [hset, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exercise 13.13, Eq. (13.72): filtering in the 1–2 plane only (annihilating the modes with
`κ₁² + κ₂² ≥ κc²`). On the shell `|κ| = κ` the retained modes have `κ²(1 − u²) < κc²`
(`u = κ₃/κ`), i.e. `|u| > (1 − (κc/κ)²)^{1/2}`; so for `κ ≥ κc` the filtered spectrum is
`Ē(κ) = [1 − (1 − (κc/κ)²)^{1/2}]E(κ)` (and `Ē = E` for `κ < κc`). -/
theorem planar_filter_fraction (κ κc : ℝ) (hc : 0 < κc) (h : κc ≤ κ) :
    (volume ({u : ℝ | κ ^ 2 * (1 - u ^ 2) < κc ^ 2} ∩ Set.Icc (-1) 1)).toReal / 2
      = 1 - Real.sqrt (1 - (κc / κ) ^ 2) := by
  have hκ : 0 < κ := lt_of_lt_of_le hc h
  have hq : (κc / κ) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  have hk2 : (κc / κ) ^ 2 * κ ^ 2 = κc ^ 2 := by
    have := hκ.ne'
    field_ring
  have hset : {u : ℝ | κ ^ 2 * (1 - u ^ 2) < κc ^ 2}
      = {u : ℝ | Real.sqrt (1 - (κc / κ) ^ 2) < |u|} := by
    ext u
    simp only [Set.mem_setOf_eq]
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by linarith)]
    constructor
    · intro hu
      nlinarith [hk2, pow_pos hκ 2]
    · intro hu
      nlinarith [hk2, pow_pos hκ 2]
  have hc1 : Real.sqrt (1 - (κc / κ) ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (show 1 - (κc / κ) ^ 2 ≤ 1 by nlinarith [sq_nonneg (κc / κ)])).trans_eq
      Real.sqrt_one
  rw [hset, cap_fraction _ (Real.sqrt_nonneg _) hc1]

/-- Exercise 13.13: if the filter acts in one direction only (annihilating `|κ₁| ≥ κc`), the
retained fraction of the shell `|κ| = κ ≥ κc` is `κc/κ`. -/
theorem axial_filter_fraction (κ κc : ℝ) (hc : 0 < κc) (h : κc ≤ κ) :
    (volume ({u : ℝ | |κ * u| < κc} ∩ Set.Icc (-1) 1)).toReal / 2 = κc / κ := by
  have hκ : 0 < κ := lt_of_lt_of_le hc h
  have ha : κc / κ ≤ 1 := (div_le_one hκ).mpr h
  have ha0 : 0 < κc / κ := div_pos hc hκ
  have key : ∀ u : ℝ, |κ * u| < κc ↔ |u| < κc / κ := by
    intro u
    rw [abs_mul, abs_of_pos hκ, lt_div_iff₀ hκ, mul_comm]
  have hset : {u : ℝ | |κ * u| < κc} ∩ Set.Icc (-1) 1 = Set.Ioo (-(κc / κ)) (κc / κ) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioo, key, abs_lt]
    constructor
    · rintro ⟨h1, -⟩
      exact h1
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exercise 13.13: the attenuation factor `1 − (1 − x²)^{1/2}` (`x = κc/κ`) has the
high-wavenumber asymptote `½x²`. -/
theorem planar_attenuation_asymptote :
    Tendsto (fun x : ℝ => (1 - Real.sqrt (1 - x ^ 2)) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun x : ℝ => 1 / (1 + Real.sqrt (1 - x ^ 2))) (𝓝 0) (𝓝 (1 / 2)) := by
    have hc : Continuous (fun x : ℝ => 1 / (1 + Real.sqrt (1 - x ^ 2))) :=
      continuous_const.div
        (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
        (fun x => (by positivity : (0 : ℝ) < 1 + Real.sqrt (1 - x ^ 2)).ne')
    convert hc.tendsto 0 using 2
    norm_num
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 ∧ x ≠ 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    exact (eventually_nhdsWithin_of_eventually_nhds h1).and self_mem_nhdsWithin
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with x hx
  have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (by nlinarith [hx.1.1, hx.1.2])
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.2
  have hd : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by positivity
  rw [div_eq_div_iff hd hx2]
  linear_combination hs

/-! ### The filtered rate of strain (Exercises 13.14–13.16 and 13.23) -/

/-- Exercise 13.14, Eq. (13.79): for the Gaussian filter (`|Ĝ|² = e^{−(κΔ)²/12}`), substituting
`x = κΔ` in Eq. (13.77) gives `a_f = 2∫₀^∞ x^{1/3}e^{−x²/12} dx = 12^{2/3}Γ(2/3)`. -/
theorem af_gaussian :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (1 / 3 : ℝ) * Real.exp (-(1 / 12) * x ^ (2 : ℝ))
      = (12 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
  rw [gamma_rpow_integral (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 12)]
  rw [show -((1 / 3 : ℝ) + 1) / 2 = -(2 / 3) by norm_num,
    show ((1 / 3 : ℝ) + 1) / 2 = 2 / 3 by norm_num, Real.rpow_neg (by norm_num), one_div (12 : ℝ),
    Real.inv_rpow (by norm_num), inv_inv]
  ring

/-- Exercise 13.15, Eq. (13.82): for the Cauchy filter (`|Ĝ|² = e^{−πκΔ/12}`, Table 13.2),
`a_f = 2∫₀^∞ x^{1/3}e^{−πx/12} dx = 2(12/π)^{4/3}Γ(4/3)`. -/
theorem af_cauchy :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ ((4 / 3 : ℝ) - 1) * Real.exp (-(π / 12 * x))
      = 2 * (12 / π) ^ (4 / 3 : ℝ) * Real.Gamma (4 / 3) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity), one_div_div]
  ring

/-- Exercise 13.16, Eq. (13.86): for the Pao filter (`|Ĝ|² = e^{−(π^{2/3}/12)(κΔ)^{4/3}}`),
`a_f = 2∫₀^∞ x^{1/3}e^{−(π^{2/3}/12)x^{4/3}} dx = 18π^{−2/3}`. -/
theorem af_pao :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (1 / 3 : ℝ)
        * Real.exp (-(π ^ (2 / 3 : ℝ) / 12) * x ^ (4 / 3 : ℝ))
      = 18 * π ^ (-(2 / 3) : ℝ) := by
  have hp : π ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  rw [gamma_rpow_integral (by norm_num) (by norm_num) (by positivity)]
  rw [show -((1 / 3 : ℝ) + 1) / (4 / 3) = -1 by norm_num,
    show ((1 / 3 : ℝ) + 1) / (4 / 3) = 1 by norm_num, Real.Gamma_one, Real.rpow_neg_one,
    Real.rpow_neg Real.pi_pos.le]
  field_ring

/-- Exercise 13.15, Eqs. (13.80)–(13.81): with the exponential dissipation-range spectrum
`E = Cε^{2/3}κ^{−5/3}e^{−β₀κη}` (13.80) and the Cauchy filter, Eq. (13.75) gives
`⟨S̄²⟩ = 2∫₀^∞ κ²|Ĝ|²E dκ = 2Γ(4/3)(πΔ/12 + β₀η)^{−4/3}Cε^{2/3}`, that is,
`2Γ(4/3)(π/12 + β₀η/Δ)^{−4/3}Cε^{2/3}Δ^{−4/3}`. The printed first line of (13.81) ends in
`Δ^{−3/4}`, a misprint for `Δ^{−4/3}` (by dimensions and by the second line of (13.81)); the
form stated here is the corrected one. The misprint is not on Pope's list (see the corrigendum
in the README). -/
theorem strain_cauchy_exponential (C ε Δ β0 η : ℝ) (hΔ : 0 < Δ) (hβ : 0 ≤ β0) (hη : 0 ≤ η) :
    2 * ∫ κ in Set.Ioi (0 : ℝ), κ ^ 2 * Real.exp (-(π * Δ / 12 * κ))
        * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ) * Real.exp (-(β0 * κ * η)))
      = 2 * Real.Gamma (4 / 3) * (1 / (π * Δ / 12 + β0 * η)) ^ (4 / 3 : ℝ)
        * C * ε ^ (2 / 3 : ℝ) := by
  have hr : 0 < π * Δ / 12 + β0 * η := by positivity
  have e : ∀ κ : ℝ, 0 < κ → κ ^ 2 * Real.exp (-(π * Δ / 12 * κ))
        * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ) * Real.exp (-(β0 * κ * η)))
      = C * ε ^ (2 / 3 : ℝ)
        * (κ ^ ((4 / 3 : ℝ) - 1) * Real.exp (-((π * Δ / 12 + β0 * η) * κ))) := by
    intro κ hκ
    have h1 : κ ^ ((4 / 3 : ℝ) - 1) = κ ^ 2 * κ ^ (-(5 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hκ]
      norm_num
    have h2 : Real.exp (-((π * Δ / 12 + β0 * η) * κ))
        = Real.exp (-(π * Δ / 12 * κ)) * Real.exp (-(β0 * κ * η)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [Ioi_congr 0 e, integral_mul_left, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
  ring

/-- Exercise 13.16, Eqs. (13.83)–(13.85): with the Pao spectrum
`E = Cε^{2/3}κ^{−5/3}exp[−(3/2)C(κη)^{4/3}]` (13.83) and the Pao filter (13.84), Eq. (13.75)
gives `⟨S̄²⟩ = ε^{2/3}/(η^{4/3} + π^{2/3}Δ^{4/3}/(18C))`. -/
theorem strain_pao_pao (C ε Δ η : ℝ) (hC : 0 < C) (hΔ : 0 < Δ) (hη : 0 ≤ η) :
    2 * ∫ κ in Set.Ioi (0 : ℝ), κ ^ 2
        * Real.exp (-(π ^ (2 / 3 : ℝ) / 12) * (κ * Δ) ^ (4 / 3 : ℝ))
        * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
          * Real.exp (-(3 / 2 * C) * (κ * η) ^ (4 / 3 : ℝ)))
      = ε ^ (2 / 3 : ℝ) / (η ^ (4 / 3 : ℝ) + π ^ (2 / 3 : ℝ) * Δ ^ (4 / 3 : ℝ) / (18 * C)) := by
  have hb : 0 < π ^ (2 / 3 : ℝ) / 12 * Δ ^ (4 / 3 : ℝ) + 3 / 2 * C * η ^ (4 / 3 : ℝ) := by
    positivity
  have e : ∀ κ : ℝ, 0 < κ → κ ^ 2
        * Real.exp (-(π ^ (2 / 3 : ℝ) / 12) * (κ * Δ) ^ (4 / 3 : ℝ))
        * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
          * Real.exp (-(3 / 2 * C) * (κ * η) ^ (4 / 3 : ℝ)))
      = C * ε ^ (2 / 3 : ℝ) * (κ ^ (1 / 3 : ℝ) * Real.exp (-(π ^ (2 / 3 : ℝ) / 12
          * Δ ^ (4 / 3 : ℝ) + 3 / 2 * C * η ^ (4 / 3 : ℝ)) * κ ^ (4 / 3 : ℝ))) := by
    intro κ hκ
    have h1 : κ ^ (1 / 3 : ℝ) = κ ^ 2 * κ ^ (-(5 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hκ]
      norm_num
    have h2 : Real.exp (-(π ^ (2 / 3 : ℝ) / 12 * Δ ^ (4 / 3 : ℝ) + 3 / 2 * C * η ^ (4 / 3 : ℝ))
          * κ ^ (4 / 3 : ℝ))
        = Real.exp (-(π ^ (2 / 3 : ℝ) / 12) * (κ * Δ) ^ (4 / 3 : ℝ))
          * Real.exp (-(3 / 2 * C) * (κ * η) ^ (4 / 3 : ℝ)) := by
      rw [← Real.exp_add, Real.mul_rpow hκ.le hΔ.le, Real.mul_rpow hκ.le hη]
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [Ioi_congr 0 e, integral_mul_left, gamma_rpow_integral (by norm_num) (by norm_num) hb]
  rw [show -((1 / 3 : ℝ) + 1) / (4 / 3) = -1 by norm_num,
    show ((1 / 3 : ℝ) + 1) / (4 / 3) = 1 by norm_num, Real.Gamma_one, Real.rpow_neg_one]
  have hb0 := hb.ne'
  have hC0 := hC.ne'
  have hd : η ^ (4 / 3 : ℝ) + π ^ (2 / 3 : ℝ) * Δ ^ (4 / 3 : ℝ) / (18 * C) ≠ 0 := by positivity
  field_ring

/-- Eqs. (13.122)–(13.125): the energy budgets `dE/dt = S − ε` and `dE_f/dt = S_f − ε_f − P_r`.
At high Reynolds number with the filter in the inertial subrange the filtered motions hold
(nearly) all the energy, `E_f ≈ E` (13.124), with the same sources and negligible direct
dissipation; then the transfer to the residual motions balances the dissipation, `P_r ≈ ε`
(13.125). -/
theorem transfer_equals_dissipation (dE dEf S Sf ε εf Pr : ℝ) (hE : dE = S - ε)
    (hEf : dEf = Sf - εf - Pr) (h1 : dEf = dE) (h2 : Sf = S) (h3 : εf = 0) : Pr = ε := by
  linarith

/-- Exercise 13.23, Eq. (13.126): with `⟨S̄²⟩ ≈ ε^{2/3}/(η + Δ/8)^{4/3}` (Eq. (13.81)) and
`ν = ε^{1/3}η^{4/3}` (the definition of `η`), the dissipation from the filtered motions is
`ε_f/ε = ν⟨S̄²⟩/ε = (1 + Δ/(8η))^{−4/3}`. -/
theorem filtered_dissipation_fraction (ν ε η Δ : ℝ) (hε : 0 < ε) (hη : 0 < η) (hΔ : 0 ≤ Δ)
    (hK : ν = ε ^ (1 / 3 : ℝ) * η ^ (4 / 3 : ℝ)) :
    ν * (ε ^ (2 / 3 : ℝ) / (η + Δ / 8) ^ (4 / 3 : ℝ)) / ε
      = (1 + Δ / (8 * η)) ^ (-(4 / 3) : ℝ) := by
  have hη0 := hη.ne'
  have hε0 := hε.ne'
  have h1 : 1 + Δ / (8 * η) = (η + Δ / 8) / η := by field_ring
  have hpos : 0 < η + Δ / 8 := by positivity
  have hp : (η + Δ / 8) ^ (4 / 3 : ℝ) ≠ 0 := by positivity
  have he : ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) = ε := by
    rw [← Real.rpow_add hε]
    norm_num
  rw [h1, Real.rpow_neg (by positivity), Real.div_rpow hpos.le hη.le, inv_div, hK]
  calc ε ^ (1 / 3 : ℝ) * η ^ (4 / 3 : ℝ) * (ε ^ (2 / 3 : ℝ) / (η + Δ / 8) ^ (4 / 3 : ℝ)) / ε
      = (ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ)) * η ^ (4 / 3 : ℝ) / (η + Δ / 8) ^ (4 / 3 : ℝ)
          / ε := by ring
    _ = η ^ (4 / 3 : ℝ) / (η + Δ / 8) ^ (4 / 3 : ℝ) := by
        rw [he]
        field_ring

/-! ### The Smagorinsky model and the Smagorinsky filter -/

/-- Exercise 13.25, Eq. (13.134): the Lilly analysis `C_S = (Ca_f)^{−3/4}` with the Pao value
`a_f = 18π^{−2/3}` (Eq. (13.86)) gives `C_S = π^{1/2}(18C)^{−3/4}`. -/
theorem lilly_pao (C : ℝ) (hC : 0 < C) :
    (C * (18 * π ^ (-(2 / 3) : ℝ))) ^ (-(3 / 4) : ℝ)
      = π ^ (1 / 2 : ℝ) * (18 * C) ^ (-(3 / 4) : ℝ) := by
  rw [show C * (18 * π ^ (-(2 / 3) : ℝ)) = (18 * C) * π ^ (-(2 / 3) : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul Real.pi_pos.le,
    show -(2 / 3 : ℝ) * -(3 / 4) = 1 / 2 by norm_num]
  ring

/-- Eq. (13.135): the Smagorinsky filter. If the filtered spectrum is `Ē = Ĝ²E` (Eq. (13.62))
with `Ĝ ≥ 0` and `E > 0`, then `Ĝ = (Ē/E)^{1/2}`. -/
theorem smagorinsky_filter_transfer (G E Ebar : ℝ) (hG : 0 ≤ G) (hE : 0 < E)
    (h : Ebar = G ^ 2 * E) : G = Real.sqrt (Ebar / E) := by
  rw [h, mul_div_assoc, div_self hE.ne', mul_one, Real.sqrt_sq hG]

/-- Eqs. (13.136) and (13.140): the model spectrum with Pao's dissipation range,
`E(κ) = f_L(κL)Cε^{2/3}κ^{−5/3}exp[−(3/2)C(κη)^{4/3}]` (with `η̄` in place of `η` for the
LES). -/
def paoSpectrum (fL : ℝ → ℝ) (C ε L η κ : ℝ) : ℝ :=
  fL (κ * L) * C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
    * Real.exp (-(3 / 2 * C) * (κ * η) ^ (4 / 3 : ℝ))

/-- `√(e^{2c}) = e^c`. -/
theorem sqrt_exp_two_mul (c : ℝ) : Real.sqrt (Real.exp (2 * c)) = Real.exp c := by
  rw [show 2 * c = c + c by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos c).le]

/-- Eq. (13.141): with the spectra (13.136) (Kolmogorov scale `η`) and (13.140) (effective scale
`η̄`), the transfer function of the Smagorinsky filter (13.135) is
`Ĝ(κ) = exp[−(3/4)Cκ^{4/3}(η̄^{4/3} − η^{4/3})]`. -/
theorem smagorinsky_filter_pao (fL : ℝ → ℝ) (C ε L η ηb κ : ℝ)
    (hA : 0 < fL (κ * L) * C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)) (hκ : 0 ≤ κ)
    (hη : 0 ≤ η) (hηb : 0 ≤ ηb) :
    Real.sqrt (paoSpectrum fL C ε L ηb κ / paoSpectrum fL C ε L η κ)
      = Real.exp (-(3 / 4 * C) * κ ^ (4 / 3 : ℝ) * (ηb ^ (4 / 3 : ℝ) - η ^ (4 / 3 : ℝ))) := by
  have e : -(3 / 2 * C) * (κ * ηb) ^ (4 / 3 : ℝ) - -(3 / 2 * C) * (κ * η) ^ (4 / 3 : ℝ)
      = 2 * (-(3 / 4 * C) * κ ^ (4 / 3 : ℝ) * (ηb ^ (4 / 3 : ℝ) - η ^ (4 / 3 : ℝ))) := by
    rw [Real.mul_rpow hκ hηb, Real.mul_rpow hκ hη]
    ring
  rw [paoSpectrum, paoSpectrum, mul_div_mul_left _ _ hA.ne', ← Real.exp_sub, e,
    sqrt_exp_two_mul]

/-- Exercise 13.26, Eq. (13.143): the transfer function (13.141) is that of the Pao filter
(Table 13.2) with `Δ^{4/3} = 18Cπ^{−2/3}(η̄^{4/3} − η^{4/3})`. -/
theorem smagorinsky_filter_is_pao (C κ Δ η ηb : ℝ) (hκ : 0 ≤ κ) (hΔ : 0 ≤ Δ)
    (hw : Δ ^ (4 / 3 : ℝ) = 18 * C * π ^ (-(2 / 3) : ℝ) * (ηb ^ (4 / 3 : ℝ) - η ^ (4 / 3 : ℝ))) :
    paoFilter κ Δ
      = Real.exp (-(3 / 4 * C) * κ ^ (4 / 3 : ℝ) * (ηb ^ (4 / 3 : ℝ) - η ^ (4 / 3 : ℝ))) := by
  have hp : π ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  rw [paoFilter, Real.mul_rpow hκ hΔ, hw, Real.rpow_neg Real.pi_pos.le]
  congr 1
  field_ring

/-- Eq. (13.143): with `η̄^{4/3} = (ν + ν_r)/ε^{1/3}` and `η^{4/3} = ν/ε^{1/3}` (definitions
(13.139) and of `η`), the Pao width is `Δ^{4/3} = 18Cν_r/(π^{2/3}ε^{1/3})`, i.e.
`ν_r = γε^{1/3}Δ^{4/3}` with `γ = π^{2/3}/(18C)` (13.148). (The source prints the numerator of
`18Cν_r/(π^{2/3}ε^{1/3})` as `18ν_r`; corrected per Pope's list, see the corrigendum in the
README.) -/
theorem pao_width_viscosity (C ν νr e : ℝ) (he : 0 < e) :
    18 * C * π ^ (-(2 / 3) : ℝ) * ((ν + νr) / e - ν / e) = 18 * C * νr / (π ^ (2 / 3 : ℝ) * e) := by
  have hp : π ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  have he0 := he.ne'
  rw [Real.rpow_neg Real.pi_pos.le]
  field_ring

/-- Eq. (13.137): with `S̄` approximated by `⟨S̄²⟩^{1/2}`, the residual viscosity
`ν_r = ℓ_S²⟨S̄²⟩^{1/2}` is non-random and uniform. -/
def uniformResidualViscosity (ℓS S2 : ℝ) : ℝ := ℓS ^ 2 * Real.sqrt S2

/-- Eq. (13.138): with a uniform residual viscosity the residual stress `−2ν_rS̄ᵢⱼ` contributes
`−∂τʳᵢⱼ/∂xᵢ = ν_r∇²Ūⱼ` (by continuity), so the LES momentum equation is the Navier–Stokes
equation with the effective viscosity `ν + ν_r`. -/
theorem eddy_viscous_divergence {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (νr : ℝ) (U : Fin 3 → F) (hU : K.div U = 0) (j : Fin 3) :
    -∑ i, K.dx i (-(cst νr * (K.dx j (U i) + K.dx i (U j)))) = cst νr * K.lap (U j) := by
  have h : ∑ i, K.dx i (K.dx j (U i)) = 0 := by
    have h0 : K.dx j (K.div U) = 0 := by rw [hU, map_zero]
    rw [FieldCalculus.div, map_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => K.dx_comm i j (U i)
  simp only [map_neg, K.dx_cst_mul, map_add, Finset.sum_neg_distrib, neg_neg, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, zero_add, FieldCalculus.lap]

/-- Exercise 13.26, Eqs. (13.139) and (13.149): the effective Kolmogorov scale
`η̄ ≡ ((ν + ν_r)³/ε)^{1/4}`. With `ε = (ν + ν_r)⟨S̄²⟩` (13.145) and `ν_r = ℓ_S²⟨S̄²⟩^{1/2}`,
`η̄ = ℓ_S(1 + ν/ν_r)^{1/2}`. -/
theorem effective_kolmogorov (ν νr ε ℓS Sb ηb : ℝ) (hν : 0 ≤ ν) (hνr : 0 < νr)
    (hℓ : 0 < ℓS) (hηb : 0 < ηb) (hdef : ηb ^ 4 = (ν + νr) ^ 3 / ε)
    (hdiss : ε = (ν + νr) * Sb ^ 2) (hsm : νr = ℓS ^ 2 * Sb) :
    ηb = ℓS * Real.sqrt (1 + ν / νr) := by
  have hℓ0 := hℓ.ne'
  have hνr0 := hνr.ne'
  have hs0 : ν + νr ≠ 0 := by positivity
  have hSb : Sb = νr / ℓS ^ 2 := by
    rw [hsm]
    field_ring
  have hpos : 0 < ℓS * Real.sqrt (1 + ν / νr) := by positivity
  refine Ch06.eq_of_pow4_eq hηb hpos ?_
  have hs : Real.sqrt (1 + ν / νr) ^ 2 = 1 + ν / νr := Real.sq_sqrt (by positivity)
  rw [hdef, hdiss, hSb,
    show (ℓS * Real.sqrt (1 + ν / νr)) ^ 4 = ℓS ^ 4 * (Real.sqrt (1 + ν / νr) ^ 2) ^ 2 by ring,
    hs]
  field_ring

/-- Exercise 13.26, Eq. (13.144): for the LES spectrum (13.140) (with `f_L = 1`),
`⟨S̄²⟩ = 2∫₀^∞ κ²Ē dκ = ε^{2/3}/η̄^{4/3}`. -/
theorem strain_pao_effective (C ε ηb : ℝ) (hC : 0 < C) (hηb : 0 < ηb) :
    2 * ∫ κ in Set.Ioi (0 : ℝ), κ ^ 2 * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
        * Real.exp (-(3 / 2 * C) * (κ * ηb) ^ (4 / 3 : ℝ)))
      = ε ^ (2 / 3 : ℝ) / ηb ^ (4 / 3 : ℝ) := by
  have hb : 0 < 3 / 2 * C * ηb ^ (4 / 3 : ℝ) := by positivity
  have e : ∀ κ : ℝ, 0 < κ → κ ^ 2 * (C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)
        * Real.exp (-(3 / 2 * C) * (κ * ηb) ^ (4 / 3 : ℝ)))
      = C * ε ^ (2 / 3 : ℝ) * (κ ^ (1 / 3 : ℝ)
        * Real.exp (-(3 / 2 * C * ηb ^ (4 / 3 : ℝ)) * κ ^ (4 / 3 : ℝ))) := by
    intro κ hκ
    have h1 : κ ^ (1 / 3 : ℝ) = κ ^ 2 * κ ^ (-(5 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hκ]
      norm_num
    have h2 : Real.exp (-(3 / 2 * C * ηb ^ (4 / 3 : ℝ)) * κ ^ (4 / 3 : ℝ))
        = Real.exp (-(3 / 2 * C) * (κ * ηb) ^ (4 / 3 : ℝ)) := by
      rw [Real.mul_rpow hκ.le hηb.le]
      congr 1
      ring
    rw [h1, h2]
    ring
  rw [Ioi_congr 0 e, integral_mul_left, gamma_rpow_integral (by norm_num) (by norm_num) hb]
  rw [show -((1 / 3 : ℝ) + 1) / (4 / 3) = -1 by norm_num,
    show ((1 / 3 : ℝ) + 1) / (4 / 3) = 1 by norm_num, Real.Gamma_one, Real.rpow_neg_one]
  have hC0 := hC.ne'
  have hη0 : ηb ^ (4 / 3 : ℝ) ≠ 0 := by positivity
  field_ring

/-- Exercise 13.26, Eq. (13.145): with `η̄^{4/3} = (ν + ν_r)/ε^{1/3}`, Eq. (13.144) gives
`ε = (ν + ν_r)⟨S̄²⟩`. -/
theorem dissipation_effective (ν νr ε ηb : ℝ) (hε : 0 < ε) (hs : 0 < ν + νr)
    (h : ηb ^ (4 / 3 : ℝ) = (ν + νr) / ε ^ (1 / 3 : ℝ)) :
    ε = (ν + νr) * (ε ^ (2 / 3 : ℝ) / ηb ^ (4 / 3 : ℝ)) := by
  have he : ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) = ε := by
    rw [← Real.rpow_add hε]
    norm_num
  have h3 : ε ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  have hs0 := hs.ne'
  rw [h]
  calc ε = ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) := he.symm
    _ = (ν + νr) * (ε ^ (2 / 3 : ℝ) / ((ν + νr) / ε ^ (1 / 3 : ℝ))) := by field_ring

/-- Exercise 13.26, Eqs. (13.146)–(13.148): with `ν_r = (C_SΔ)²⟨S̄²⟩^{1/2}` (13.146),
`ε = (ν + ν_r)⟨S̄²⟩` (13.145), `ν = ε^{1/3}η^{4/3}` and `ν_r = γε^{1/3}Δ^{4/3}` (13.143), the
Smagorinsky coefficient is `C_S² = γ[γ + (η/Δ)^{4/3}]^{1/2}`. Here `e = ε^{1/3}`,
`a = η^{4/3}` and `d = Δ^{4/3}` (so `d³ = Δ⁴`). -/
theorem smagorinsky_coefficient_effective (ν νr ε S2 CS Δ γ a d e : ℝ)
    (ha : 0 ≤ a) (hd : 0 < d) (he : 0 < e) (hγ : 0 < γ) (hΔ : 0 < Δ)
    (hd3 : d ^ 3 = Δ ^ 4) (hε : ε = e ^ 3) (hν : ν = e * a) (hνr : νr = γ * e * d)
    (hdiss : ε = (ν + νr) * S2) (hsm : νr = (CS * Δ) ^ 2 * Real.sqrt S2) :
    CS ^ 2 = γ * Real.sqrt (γ + a / d) := by
  have hd0 := hd.ne'
  have he0 := he.ne'
  have hpos : 0 < a + γ * d := by positivity
  have hS2 : S2 = e ^ 2 / (a + γ * d) := by
    rw [eq_div_iff hpos.ne']
    have h1 : e * (S2 * (a + γ * d)) = e * e ^ 2 := by
      rw [hε, hν, hνr] at hdiss
      linear_combination -hdiss
    exact mul_left_cancel₀ he0 h1
  have hq : 0 < Real.sqrt (a + γ * d) := Real.sqrt_pos.mpr hpos
  have hq0 := hq.ne'
  have hs : Real.sqrt S2 = e / Real.sqrt (a + γ * d) := by
    rw [hS2, Real.sqrt_div (by positivity), Real.sqrt_sq he.le]
  rw [hνr, hs] at hsm
  have h2 : (CS * Δ) ^ 2 = γ * d * Real.sqrt (a + γ * d) := by
    calc (CS * Δ) ^ 2 = (CS * Δ) ^ 2 * (e / Real.sqrt (a + γ * d))
          * (Real.sqrt (a + γ * d) / e) := by field_ring
      _ = γ * e * d * (Real.sqrt (a + γ * d) / e) := by rw [← hsm]
      _ = γ * d * Real.sqrt (a + γ * d) := by field_ring
  have key : d * Real.sqrt (a + γ * d) = Δ ^ 2 * Real.sqrt (γ + a / d) := by
    have h1 : Real.sqrt (d ^ 2 * (a + γ * d)) = Real.sqrt ((Δ ^ 2) ^ 2 * (γ + a / d)) := by
      congr 1
      rw [show (Δ ^ 2) ^ 2 = Δ ^ 4 by ring, ← hd3]
      field_ring
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le,
      Real.sqrt_sq (by positivity)] at h1
  have hΔ2 : Δ ^ 2 ≠ 0 := by positivity
  calc CS ^ 2 = (CS * Δ) ^ 2 / Δ ^ 2 := by field_ring
    _ = γ * (d * Real.sqrt (a + γ * d)) / Δ ^ 2 := by rw [h2]; ring
    _ = γ * Real.sqrt (γ + a / d) := by rw [key]; field_ring

/-- Eq. (13.142): with `γ = π^{2/3}/(18C)` (13.148) and `x = (η/Δ)^{4/3}`, the relation
`C_S² = γ(γ + x)^{1/2}` gives `C_S = π^{1/2}[1 + (18C/π^{2/3})x]^{1/4}/(18C)^{3/4}`. -/
theorem smagorinsky_coefficient_pao (C CS x : ℝ) (hC : 0 < C) (hx : 0 ≤ x) (hCS : 0 < CS)
    (h : CS ^ 2 = π ^ (2 / 3 : ℝ) / (18 * C) * Real.sqrt (π ^ (2 / 3 : ℝ) / (18 * C) + x)) :
    CS = π ^ (1 / 2 : ℝ) * (1 + 18 * C / π ^ (2 / 3 : ℝ) * x) ^ (1 / 4 : ℝ)
      / (18 * C) ^ (3 / 4 : ℝ) := by
  have hp : 0 < π ^ (2 / 3 : ℝ) := by positivity
  have hp0 := hp.ne'
  have hC0 := hC.ne'
  have hrhs : 0 < π ^ (1 / 2 : ℝ) * (1 + 18 * C / π ^ (2 / 3 : ℝ) * x) ^ (1 / 4 : ℝ)
      / (18 * C) ^ (3 / 4 : ℝ) := by positivity
  refine Ch06.eq_of_pow4_eq hCS hrhs ?_
  have h4 : CS ^ 4 = (π ^ (2 / 3 : ℝ) / (18 * C)) ^ 2 * (π ^ (2 / 3 : ℝ) / (18 * C) + x) := by
    rw [show CS ^ 4 = (CS ^ 2) ^ 2 by ring, h, mul_pow, Real.sq_sqrt (by positivity)]
  have e1 : (π ^ (1 / 2 : ℝ)) ^ 4 = (π ^ (2 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast (π ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast (π ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have e2 : ((18 * C) ^ (3 / 4 : ℝ)) ^ 4 = (18 * C) ^ 3 := by
    rw [← Real.rpow_natCast ((18 * C) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (18 * C) 3]
    norm_num
  have e3 : ((1 + 18 * C / π ^ (2 / 3 : ℝ) * x) ^ (1 / 4 : ℝ)) ^ 4
      = 1 + 18 * C / π ^ (2 / 3 : ℝ) * x := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h4, div_pow (π ^ (1 / 2 : ℝ) * (1 + 18 * C / π ^ (2 / 3 : ℝ) * x) ^ (1 / 4 : ℝ)),
    mul_pow (π ^ (1 / 2 : ℝ)), e1, e2, e3]
  field_ring

/-- Exercise 13.27, Eq. (13.150): the Smagorinsky filter implied by the model spectrum,
`Ĝ(κ) = exp{−½β[((κℓ_S)⁴ + c_η⁴)^{1/4} − c_η]}`. -/
def modelSpectrumFilter (β cη ℓS κ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 * β * (((κ * ℓS) ^ 4 + cη ^ 4) ^ (1 / 4 : ℝ) - cη)))

/-- Exercise 13.27, Eq. (13.151): if the filter (13.150) is scaled so that
`Ĝ(κc) = exp(−π²/24)` (`κc = π/Δ`), the Smagorinsky constant is
`C_S = ℓ_S/Δ = (c_η/π)[(1 + π²/(12βc_η))⁴ − 1]^{1/4}`. -/
theorem implied_smagorinsky_constant (β cη ℓS Δ : ℝ) (hβ : 0 < β) (hc : 0 < cη) (hℓ : 0 < ℓS)
    (hΔ : 0 < Δ) (h : modelSpectrumFilter β cη ℓS (π / Δ) = Real.exp (-(π ^ 2 / 24))) :
    ℓS / Δ = cη / π * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) ^ (1 / 4 : ℝ) := by
  have hroot : ∀ Q : ℝ, 0 ≤ Q → (Q ^ (1 / 4 : ℝ)) ^ 4 = Q := by
    intro Q hQ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ]
    norm_num
  have h1 := Real.exp_injective h
  have h3 : β * ((((π / Δ) * ℓS) ^ 4 + cη ^ 4) ^ (1 / 4 : ℝ) - cη) = π ^ 2 / 12 := by
    linear_combination (-2 : ℝ) * h1
  have h4 : (((π / Δ) * ℓS) ^ 4 + cη ^ 4) ^ (1 / 4 : ℝ) - cη = π ^ 2 / (12 * β) := by
    rw [eq_div_iff (by positivity)]
    linear_combination 12 * h3
  have h2 : (((π / Δ) * ℓS) ^ 4 + cη ^ 4) ^ (1 / 4 : ℝ) = cη + π ^ 2 / (12 * β) := by
    linarith
  have hX : 0 ≤ ((π / Δ) * ℓS) ^ 4 + cη ^ 4 := by positivity
  have h5 : ((π / Δ) * ℓS) ^ 4 + cη ^ 4 = (cη + π ^ 2 / (12 * β)) ^ 4 := by
    rw [← h2, hroot _ hX]
  have ht : 0 < π ^ 2 / (12 * β * cη) := by positivity
  have hQ : 0 < (1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1 := by
    nlinarith [ht, pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]
  have hm : cη * (1 + π ^ 2 / (12 * β * cη)) = cη + π ^ 2 / (12 * β) := by
    have := hc.ne'
    have := hβ.ne'
    field_ring
  have hk : 0 < (π / Δ) * ℓS := by positivity
  have hpos : 0 < cη * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) ^ (1 / 4 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos hQ _)
  have h6 : ((π / Δ) * ℓS) ^ 4
      = (cη * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow cη, hroot _ hQ.le]
    calc ((π / Δ) * ℓS) ^ 4 = (cη + π ^ 2 / (12 * β)) ^ 4 - cη ^ 4 := by linarith
      _ = cη ^ 4 * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) := by rw [← hm]; ring
  have h7 := Ch06.eq_of_pow4_eq hk hpos h6
  have hπ0 := Real.pi_pos.ne'
  have hΔ0 := hΔ.ne'
  calc ℓS / Δ = (π / Δ) * ℓS / π := by field_ring
    _ = cη * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) ^ (1 / 4 : ℝ) / π := by rw [h7]
    _ = cη / π * ((1 + π ^ 2 / (12 * β * cη)) ^ 4 - 1) ^ (1 / 4 : ℝ) := by ring

/-! ### Limiting behaviors of the Smagorinsky model -/

/-- Eq. (13.155): the second-order Taylor expansion
`Uᵢ(x + r) ≈ Uᵢ + (∂Uᵢ/∂x_k)r_k + ½(∂²Uᵢ/∂x_k∂x_ℓ)r_kr_ℓ`. -/
def taylor2 (U0 : Vec) (A : Ten) (H : Fin 3 → Ten) (r : Vec) (i : Fin 3) : ℝ :=
  U0 i + ∑ k, A i k * r k + 1 / 2 * ∑ k, ∑ l, H i k l * r k * r l

/-- Eq. (13.154): an isotropic filter with moments `∫G = 1`, `∫r_kG = 0` and
`∫r_kr_ℓG = (Δ²/12)δ_kℓ`. -/
structure FilterMoments (G : Vec → ℝ) (Δ : ℝ) : Prop where
  int0 : Integrable G
  int1 : ∀ k, Integrable fun r : Vec => r k * G r
  int2 : ∀ k l, Integrable fun r : Vec => r k * r l * G r
  norm : ∫ r, G r = 1
  first : ∀ k, ∫ r, r k * G r = 0
  second : ∀ k l, ∫ r, r k * r l * G r = Δ ^ 2 / 12 * kd k l

/-- Exercise 13.28, Eqs. (13.155)–(13.156): filtering the Taylor expansion gives
`Ūᵢ = Uᵢ + (Δ²/24)∂²Uᵢ/∂x_k∂x_k` (exact for a quadratic field). -/
theorem filter_taylor_mean (G : Vec → ℝ) (Δ : ℝ) (hG : FilterMoments G Δ) (U0 : Vec) (A : Ten)
    (H : Fin 3 → Ten) (i : Fin 3) :
    ∫ r, G r * taylor2 U0 A H (-r) i = U0 i + Δ ^ 2 / 24 * ∑ k, H i k k := by
  have e : (fun r => G r * taylor2 U0 A H (-r) i)
      = fun r => (U0 i * G r + ∑ k, (-A i k) * (r k * G r))
        + ∑ k, ∑ l, (1 / 2 * H i k l) * (r k * r l * G r) := by
    funext r
    simp only [taylor2, Pi.neg_apply, Fin.sum_univ_three]
    ring
  have hi1 : Integrable fun r : Vec => ∑ k, (-A i k) * (r k * G r) :=
    integrable_finset_sum _ fun k _ => (hG.int1 k).const_mul _
  have hi2 : Integrable fun r : Vec => ∑ k, ∑ l, (1 / 2 * H i k l) * (r k * r l * G r) :=
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
      (hG.int2 k l).const_mul _
  have hi0 : Integrable fun r : Vec => U0 i * G r := hG.int0.const_mul _
  have hi01 : Integrable fun r : Vec => U0 i * G r + ∑ k, (-A i k) * (r k * G r) := hi0.add hi1
  rw [e, integral_add hi01 hi2, integral_add hi0 hi1, integral_mul_left, hG.norm,
    integral_sum_mul _ (fun k => -A i k) (fun k r => r k * G r) hG.int1,
    integral_sum_sum_mul _ _ (fun k l => 1 / 2 * H i k l) (fun k l r => r k * r l * G r) hG.int2]
  simp only [hG.first, hG.second, Fin.sum_univ_three, pope_idx]
  ring

/-- Exercise 13.28, Eqs. (13.152) and (13.157): for a velocity field that is linear over the
filter width, `U(x − r) = U − Ar`, the residual stress is exactly
`τᴿᵢⱼ = \overline{UᵢUⱼ} − ŪᵢŪⱼ = (Δ²/12)(∂Uᵢ/∂x_k)(∂Uⱼ/∂x_k)`. -/
theorem filter_residual_stress_linear (G : Vec → ℝ) (Δ : ℝ) (hG : FilterMoments G Δ)
    (U0 : Vec) (A : Ten) (i j : Fin 3) :
    (∫ r, G r * ((U0 i - ∑ k, A i k * r k) * (U0 j - ∑ l, A j l * r l)))
      - (∫ r, G r * (U0 i - ∑ k, A i k * r k)) * (∫ r, G r * (U0 j - ∑ l, A j l * r l))
      = Δ ^ 2 / 12 * ∑ k, A i k * A j k := by
  have hi0 : ∀ c : ℝ, Integrable fun r : Vec => c * G r := fun c => hG.int0.const_mul c
  have hi1 : ∀ c : Fin 3 → ℝ, Integrable fun r : Vec => ∑ k, c k * (r k * G r) :=
    fun c => integrable_finset_sum _ fun k _ => (hG.int1 k).const_mul _
  have hi2 : ∀ c : Fin 3 → Fin 3 → ℝ,
      Integrable fun r : Vec => ∑ k, ∑ l, c k l * (r k * r l * G r) :=
    fun c => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
      (hG.int2 k l).const_mul _
  have mean : ∀ m : Fin 3, ∫ r, G r * (U0 m - ∑ k, A m k * r k) = U0 m := by
    intro m
    have e : (fun r => G r * (U0 m - ∑ k, A m k * r k))
        = fun r => U0 m * G r + ∑ k, (-A m k) * (r k * G r) := by
      funext r
      simp only [Fin.sum_univ_three]
      ring
    rw [e, integral_add (hi0 _) (hi1 _), integral_mul_left, hG.norm,
      integral_sum_mul _ (fun k => -A m k) (fun k r => r k * G r) hG.int1]
    simp only [hG.first, Fin.sum_univ_three]
    ring
  have prod : ∫ r, G r * ((U0 i - ∑ k, A i k * r k) * (U0 j - ∑ l, A j l * r l))
      = U0 i * U0 j + Δ ^ 2 / 12 * ∑ k, A i k * A j k := by
    have e : (fun r => G r * ((U0 i - ∑ k, A i k * r k) * (U0 j - ∑ l, A j l * r l)))
        = fun r => (U0 i * U0 j * G r + ∑ k, (-(U0 j * A i k) - U0 i * A j k) * (r k * G r))
          + ∑ k, ∑ l, (A i k * A j l) * (r k * r l * G r) := by
      funext r
      simp only [Fin.sum_univ_three]
      ring
    have hA : Integrable fun r : Vec => U0 i * U0 j * G r
        + ∑ k, (-(U0 j * A i k) - U0 i * A j k) * (r k * G r) := (hi0 _).add (hi1 _)
    rw [e, integral_add hA (hi2 _), integral_add (hi0 _) (hi1 _),
      integral_mul_left, hG.norm,
      integral_sum_mul _ (fun k => -(U0 j * A i k) - U0 i * A j k) (fun k r => r k * G r)
        hG.int1,
      integral_sum_sum_mul _ _ (fun k l => A i k * A j l) (fun k l r => r k * r l * G r)
        hG.int2]
    simp only [hG.first, hG.second, Fin.sum_univ_three, pope_idx]
    ring
  rw [prod, mean i, mean j]
  ring

/-- Exercise 13.28, Eq. (13.158): with `τᴿᵢⱼ = (Δ²/12)(∂Uᵢ/∂x_k)(∂Uⱼ/∂x_k)` the rate of transfer
of energy to the residual motions is `P_r = −(∂Uᵢ/∂xⱼ)τᴿᵢⱼ
= −(Δ²/12)(∂Uᵢ/∂xⱼ)(∂Uᵢ/∂x_k)(∂Uⱼ/∂x_k)`. -/
theorem residual_production_taylor (Δ : ℝ) (A τ : Ten)
    (hτ : ∀ i j, τ i j = Δ ^ 2 / 12 * ∑ k, A i k * A j k) :
    -∑ i, ∑ j, A i j * τ i j = -(Δ ^ 2 / 12) * ∑ i, ∑ j, ∑ k, A i j * A i k * A j k := by
  simp only [hτ, Fin.sum_univ_three]
  ring

/-- Eq. (13.153): in the far dissipation range `⟨S̄²⟩ → ε/ν`, so with `η⁴ = ν³/ε` the
Smagorinsky model gives `ν_r/ν = C_S²(Δ/η)²`. -/
theorem smagorinsky_far_dissipation (CS Δ ν ε η νr : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hη : 0 < η)
    (hη4 : η ^ 4 = ν ^ 3 / ε) (hνr : νr = (CS * Δ) ^ 2 * Real.sqrt (ε / ν)) :
    νr / ν = CS ^ 2 * (Δ / η) ^ 2 := by
  have hν0 := hν.ne'
  have hε0 := hε.ne'
  have hη0 := hη.ne'
  have hsq : ε / ν = (ν / η ^ 2) ^ 2 := by
    rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hη4]
    field_ring
  have hs : Real.sqrt (ε / ν) = ν / η ^ 2 := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hνr, hs]
  field_ring

/-- Exercise 13.28, Eq. (13.159): in locally isotropic turbulence
`⟨(∂uᵢ/∂x_k)(∂uᵢ/∂x_q)(∂u_k/∂x_q)⟩ = (35/2)⟨(∂u₁/∂x₁)³⟩` (Eq. (6.101)) and
`⟨(∂u₁/∂x₁)³⟩ = S⟨(∂u₁/∂x₁)²⟩^{3/2}` with `⟨(∂u₁/∂x₁)²⟩ = ε/(15ν)`, so Eq. (13.158) gives
`P_r = (7/(72√15))Δ²(−S)(ε/ν)^{3/2}`. -/
theorem transfer_far_dissipation (Δ S ε ν a1 X : ℝ) (hε : 0 < ε) (hν : 0 < ν)
    (hX : X = 35 / 2 * a1) (ha1 : a1 = S * (ε / (15 * ν)) * Real.sqrt (ε / (15 * ν))) :
    -(Δ ^ 2 / 12) * X
      = 7 / (72 * Real.sqrt 15) * Δ ^ 2 * (-S) * (ε / ν * Real.sqrt (ε / ν)) := by
  have hν0 := hν.ne'
  have h15 : Real.sqrt 15 ≠ 0 := by positivity
  have hs : Real.sqrt (ε / (15 * ν)) = Real.sqrt (ε / ν) / Real.sqrt 15 := by
    rw [show ε / (15 * ν) = ε / ν / 15 by field_ring, Real.sqrt_div (by positivity)]
  rw [hX, ha1, hs]
  field_ring

/-- Exercise 13.28, Eq. (13.160): comparing `ε = P_r = (C_SΔ)²⟨S̄³⟩` (Eq. (13.130)) with
Eq. (13.159) (where `⟨S̄²⟩ = ε/ν`) gives `C_S² = (7/(72√15))(−S)⟨S̄²⟩^{3/2}/⟨S̄³⟩`. -/
theorem smagorinsky_far_dissipation_coeff (CS Δ S S2 S3 : ℝ) (hΔ : Δ ≠ 0) (hS3 : S3 ≠ 0)
    (h : (CS * Δ) ^ 2 * S3 = 7 / (72 * Real.sqrt 15) * Δ ^ 2 * (-S) * (S2 * Real.sqrt S2)) :
    CS ^ 2 = 7 / (72 * Real.sqrt 15) * (-S) * (S2 * Real.sqrt S2) / S3 := by
  rw [eq_div_iff hS3]
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  apply mul_right_cancel₀ hΔ2
  linear_combination h

/-- Exercise 13.28, Eq. (13.161): with `⟨S̄³⟩ ≈ ⟨S̄²⟩^{3/2}` and `S ≈ −0.7`,
`C_S² = 0.7·7/(72√15)`, so `C_S ≈ 0.13`. -/
theorem smagorinsky_far_dissipation_value (CS : ℝ) (hCS : 0 < CS)
    (h : CS ^ 2 = 7 / (72 * Real.sqrt 15) * 0.7) : 0.13 < CS ∧ CS < 0.14 := by
  have h1 : (3.87 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 15 < 3.88 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlo : (0.13 : ℝ) ^ 2 < CS ^ 2 := by
    rw [h, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hhi : CS ^ 2 < (0.14 : ℝ) ^ 2 := by
    rw [h, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- A simple shear `∂U₁/∂x₂ = s`. -/
def shearGrad (s : ℝ) : Ten := fun i j => s * kd i 0 * kd j 1

/-- Eq. (13.162): in simple shear the characteristic filtered rate of strain is
`S̄ = (2S̄ᵢⱼS̄ᵢⱼ)^{1/2} = |∂U₁/∂x₂|`. -/
theorem shear_strainMag (s : ℝ) : Ch11.strainMag (shearGrad s) = |s| := by
  have h : 2 * ∑ i, ∑ j, symPart (shearGrad s) i j ^ 2 = s ^ 2 := by
    simp only [symPart, shearGrad, Fin.sum_univ_three, pope_idx]
    ring
  rw [Ch11.strainMag, h, Real.sqrt_sq_eq_abs]

/-- Eqs. (13.162)–(13.163): in homogeneous shear the Smagorinsky residual shear stress is
`τʳ₁₂ = −ν_r∂U₁/∂x₂ = −ℓ_S²|∂U₁/∂x₂|∂U₁/∂x₂` (and likewise the mixing-length Reynolds stress with
`ℓ_m`). -/
theorem shear_residual_stress (ℓS s : ℝ) :
    -(ℓS ^ 2 * Ch11.strainMag (shearGrad s)) * s = -(ℓS ^ 2 * |s| * s) := by
  rw [shear_strainMag]
  ring

/-- Eq. (13.164): from `⟨u₁u₂⟩ = −ℓ_m²|∂U₁/∂x₂|∂U₁/∂x₂` the mixing length is
`ℓ_m = |⟨u₁u₂⟩|^{1/2}/|∂U₁/∂x₂|`. -/
theorem mixing_length_from_stress (uv s ℓm : ℝ) (hs : s ≠ 0) (hℓ : 0 ≤ ℓm)
    (h : uv = -(ℓm ^ 2 * |s| * s)) : ℓm = Real.sqrt |uv| / |s| := by
  have hs' : |s| ≠ 0 := abs_ne_zero.mpr hs
  have habs : |uv| = (ℓm * |s|) ^ 2 := by
    rw [h, abs_neg, abs_mul, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg ℓm)]
    ring
  rw [habs, Real.sqrt_sq (by positivity)]
  field_ring

/-- Eq. (13.165): as `Δ/L → ∞` the residual viscosity is the turbulent viscosity, `ℓ_S = ℓ_m`,
so `C_S = ℓ_m/Δ` tends to zero. -/
theorem smagorinsky_large_filter (CS Δ ℓm : ℝ) (hΔ : Δ ≠ 0) (h : CS * Δ = ℓm) :
    CS = ℓm / Δ := by
  rw [← h]
  field_ring

/-- Exercise 13.29, Eqs. (13.173)–(13.176): with `Re_τ ≈ 0.09Re^{0.88}`, `Re_τ² ∝ Re^{1.76}` and
`ln Re_τ = ln 0.09 + 0.88 ln Re`; so `N_A ∼ Re_τ² ln Re_τ ∼ Re^{1.76} ln Re`,
`N_B ∼ Re_τ² ∼ Re^{1.76}`, `N_C ∼ ln Re_τ ∼ ln Re`, and `N_D` is independent of `Re`. -/
theorem grid_scalings (Re : ℝ) (hRe : 0 < Re) :
    (0.09 * Re ^ (0.88 : ℝ)) ^ 2 = 0.0081 * Re ^ (1.76 : ℝ) ∧
      Real.log (0.09 * Re ^ (0.88 : ℝ)) = Real.log 0.09 + 0.88 * Real.log Re := by
  constructor
  · rw [mul_pow, ← Real.rpow_natCast (Re ^ (0.88 : ℝ)) 2, ← Real.rpow_mul hRe.le]
    norm_num
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hRe]

/-- Eqs. (13.173) and (13.175): `ln Re_τ/ln Re → 0.88` as `Re → ∞`, i.e. `ln Re_τ ∼ ln Re`. -/
theorem log_friction_reynolds :
    Tendsto (fun Re : ℝ => Real.log (0.09 * Re ^ (0.88 : ℝ)) / Real.log Re) atTop (𝓝 0.88) := by
  have h : Tendsto (fun Re : ℝ => Real.log 0.09 * (Real.log Re)⁻¹ + 0.88) atTop
      (𝓝 (Real.log 0.09 * 0 + 0.88)) :=
    ((Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul _).add_const _
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Re hRe
  have hR0 : 0 < Re := by linarith
  have hl : Real.log Re ≠ 0 := (Real.log_pos hRe).ne'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hR0]
  field_ring

/-- Exercise 13.31, Eq. (13.183): near the wall `S̄ ≈ |∂U₁/∂x₂| = u_τ²/ν`, so with
`ℓ_S = C_SΔ` the residual viscosity is `ν_r/ν = (C_SΔ)²(u_τ²/ν)/ν = (C_SΔ/δ_ν)²`
(`δ_ν = ν/u_τ`). The printed Eq. (13.183) reads `ν_r/ν ≈ C_SΔ/δ_ν`; with `ν_r = ℓ_S²S̄` the
ratio is the square, so the printed form lacks the exponent 2. This is not on Pope's list (see
the corrigendum in the README). -/
theorem smagorinsky_near_wall (CS Δ ν uτ : ℝ) (hν : 0 < ν) (hu : 0 < uτ) :
    (CS * Δ) ^ 2 * (uτ ^ 2 / ν) / ν = (CS * Δ / (ν / uτ)) ^ 2 := by
  have hν0 := hν.ne'
  have hu0 := hu.ne'
  field_ring

/-- Eq. (13.184): `Ūᵢ∂τʳᵢⱼ/∂xⱼ = −(∂Ūᵢ/∂xⱼ)τʳᵢⱼ + ∂(Ūᵢτʳᵢⱼ)/∂xⱼ`. -/
theorem filtered_energy_flux {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (U : Fin 3 → F) (τ : Fin 3 → Fin 3 → F) (i : Fin 3) :
    U i * ∑ j, K.dx j (τ i j) = -∑ j, K.dx j (U i) * τ i j + ∑ j, K.dx j (U i * τ i j) := by
  simp only [K.dx_mul, Fin.sum_univ_three]
  ring

/-- `cov(X, Y) = ⟨XY⟩ − ⟨X⟩⟨Y⟩`. -/
theorem cov_eq' {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R) (X Y : R) :
    P.cov X Y = P.E (X * Y) - P.E X * P.E Y := by
  simp only [Ch03.Expectation.cov, Ch03.Expectation.fl]
  rw [show (X - Ch03.Expectation.k (P.E X)) * (Y - Ch03.Expectation.k (P.E Y))
      = X * Y - Ch03.Expectation.k (P.E X) * Y - Ch03.Expectation.k (P.E Y) * X
        + Ch03.Expectation.k (P.E X * P.E Y) by
      simp only [Ch03.Expectation.k, map_mul]
      ring]
  rw [map_add, map_sub, map_sub, P.E_cst_mul, P.E_cst_mul, P.E_cst]
  ring

/-- Exercise 13.32, Eqs. (13.185)–(13.187): if means are unaffected by filtering,
`⟨Q̄⟩ = ⟨Q⟩` (13.186), then the Reynolds stresses are exactly
`⟨uᵢuⱼ⟩ = R^f_ij + ⟨Cᵢⱼ⟩ + ⟨Rᵢⱼ⟩`, where `R^f_ij = ⟨(Ūᵢ − ⟨Ūᵢ⟩)(Ūⱼ − ⟨Ūⱼ⟩)⟩` are the resolved
Reynolds stresses (13.185), `Cᵢⱼ = \overline{Ūᵢu′ⱼ + u′ᵢŪⱼ}` the cross stresses and
`Rᵢⱼ = \overline{u′ᵢu′ⱼ}` the SGS Reynolds stresses (Eqs. (13.107)–(13.108)). -/
theorem reynolds_stress_from_LES {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ch03.Expectation R) (Φ : R →ₗ[ℝ] R) (hcomm : ∀ X, P.E (Φ X) = P.E X) (Ui Uj : R) :
    P.cov Ui Uj = P.cov (Φ Ui) (Φ Uj)
      + P.E (Φ (Φ Ui * (Uj - Φ Uj) + (Ui - Φ Ui) * Φ Uj))
      + P.E (Φ ((Ui - Φ Ui) * (Uj - Φ Uj))) := by
  have key : Ui * Uj = Φ Ui * Φ Uj + (Φ Ui * (Uj - Φ Uj) + (Ui - Φ Ui) * Φ Uj)
      + (Ui - Φ Ui) * (Uj - Φ Uj) := by ring
  have hE : P.E (Ui * Uj) = P.E (Φ Ui * Φ Uj)
      + P.E (Φ (Φ Ui * (Uj - Φ Uj) + (Ui - Φ Ui) * Φ Uj))
      + P.E (Φ ((Ui - Φ Ui) * (Uj - Φ Uj))) := by
    rw [hcomm, hcomm, ← map_add, ← map_add, ← key]
  rw [cov_eq' P, cov_eq' P, hE, ← hcomm Ui, ← hcomm Uj]
  ring

/-- Exercise 13.33, Eq. (13.188): the correlation coefficient between the residual stresses
and the filtered rate of strain,
`ρ_r ≡ ⟨τʳᵢⱼS̄ᵢⱼ⟩/(⟨τʳ_kℓτʳ_kℓ⟩⟨S̄ₘₙS̄ₘₙ⟩)^{1/2}`. -/
def residualStrainCorrelation {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (τ S : Fin 3 → Fin 3 → R) : ℝ :=
  P.E (∑ i, ∑ j, τ i j * S i j)
    / Real.sqrt (P.E (∑ k, ∑ l, τ k l * τ k l) * P.E (∑ m, ∑ n, S m n * S m n))

/-! ### LES in wavenumber space -/

/-- Eq. (13.191): the Fourier series `u(x) = ∑_κ e^{iκ·x}û(κ)` over integer multiples
`κ = κ₀n` of `κ₀ = 2π/L`. -/
def fourierSeries3 (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → ℂ) (x : Vec) : ℂ :=
  Ch06.fourierSum3 S L u x

/-- Eqs. (13.195)–(13.196): the triad sum `∑_{κ′,κ″} δ_{κ,κ′+κ″}f(κ′)g(κ″)` over the modes in
`S` (the Kronecker delta selects the triads `κ = κ′ + κ″`). -/
def triadSum (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ) (f g : (Fin 3 → ℤ) → ℂ) : ℂ :=
  ∑ p ∈ S, ∑ q ∈ S, if n = p + q then f p * g q else 0

/-- Eq. (13.195): the projection tensor `Pⱼₖ(κ) = δⱼₖ − κⱼκₖ/κ²` for `κ = κ₀n`. -/
def projZ (n : Fin 3 → ℤ) (j k : Fin 3) : ℝ :=
  kd j k - (n j : ℝ) * n k / ∑ i, ((n i : ℝ)) ^ 2

/-- Eqs. (13.195) and (13.197): the nonlinear term of the Navier–Stokes equations in
wavenumber space, `−iκ_ℓPⱼₖ(κ)∑_{κ′,κ″} δ_{κ,κ′+κ″}ûₖ(κ′)û_ℓ(κ″)`, with the triad sum over the
modes in `S`. For (13.195), `S` is the set of retained modes. The filtered equation (13.197) is
(13.195) for the target modes `|κ| < κc`, with the triad sum still over all the modes; taking
`S = {|κ| < κc}` instead keeps only the resolved triads and gives `F<` of Eq. (13.206). -/
def nonlinearTerm (S : Finset (Fin 3 → ℤ)) (κ0 : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (n : Fin 3 → ℤ) (j : Fin 3) : ℂ :=
  -Complex.I * ∑ l, ∑ k, ((κ0 * n l : ℝ) : ℂ) * (projZ n j k : ℂ)
    * triadSum S n (fun p => u p k) (fun q => u q l)

/-- Eqs. (13.195) and (13.197): the Navier–Stokes equations in wavenumber space,
`(d/dt + νκ²)ûⱼ(κ) = N̂ⱼ(κ)` for the target modes `κ` in `T`, where the triad sum of `N̂ⱼ` runs
over the modes in `S`. For (13.195), `T = S` is the set of retained modes. For the filtered
equation (13.197) with the sharp spectral filter, `T` is the set of modes `|κ| < κc` of `S`
(where `ū̂ = û`; for `|κ| ≥ κc` both sides of (13.197) vanish), while the triad sum still runs
over all of `S`. -/
def IsSpectralNS (S T : Finset (Fin 3 → ℤ)) (κ0 ν : ℝ) (u : ℝ → (Fin 3 → ℤ) → Fin 3 → ℂ) :
    Prop :=
  ∀ t, ∀ n ∈ T, ∀ j, HasDerivAt (fun t => u t n j)
    (-((ν * κ0 ^ 2 * ∑ i, ((n i : ℝ)) ^ 2 : ℝ) : ℂ) * u t n j + nonlinearTerm S κ0 (u t) n j) t

/-- Eq. (13.199): the product of two Fourier series is the series of the triad sums,
`(∑_{κ′} e(κ′)f(κ′))(∑_{κ″} e(κ″)g(κ″)) = ∑_κ e(κ)∑_{κ′,κ″} δ_{κ,κ′+κ″}f(κ′)g(κ″)`, for any
character `e` (e.g. `e(κ) = e^{iκ·x}`), provided `T` contains all the sums `κ′ + κ″`. -/
theorem product_fourier (S T : Finset (Fin 3 → ℤ)) (hST : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ T)
    (e : (Fin 3 → ℤ) → ℂ) (he : ∀ p q, e (p + q) = e p * e q) (f g : (Fin 3 → ℤ) → ℂ) :
    (∑ p ∈ S, e p * f p) * (∑ q ∈ S, e q * g q) = ∑ n ∈ T, e n * triadSum S n f g := by
  rw [Finset.sum_mul_sum]
  simp only [triadSum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' T (p + q), if_pos (hST p hp q hq), he]
  ring

/-- Eq. (13.200): the resolved (type (a)) triads, with all three wavenumbers inside the cutoff,
involve only the filtered coefficients `ū = Hû`:
`∑ δ H(κ)H(κ′)H(κ″)ûₖ(κ′)û_ℓ(κ″) = H(κ)∑ δ ūₖ(κ′)ū_ℓ(κ″)`. -/
theorem resolved_triads (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ) (H : (Fin 3 → ℤ) → ℂ)
    (f g : (Fin 3 → ℤ) → ℂ) :
    ∑ p ∈ S, ∑ q ∈ S, (if n = p + q then H n * H p * H q * f p * g q else 0)
      = H n * triadSum S n (fun p => H p * f p) (fun q => H q * g q) := by
  simp only [triadSum, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

/-- Eqs. (13.201)–(13.207) (and (13.236)–(13.237)): splitting the triads according to whether
both `κ′` and `κ″` are resolved. For the sharp filter (`res κ ↔ |κ| < κc`) the first sum gives
`F<` (13.206), built from resolved modes only, and the second, over `max(|κ′|, |κ″|) ≥ κc`,
gives `F>` (13.207), so that `(d/dt + νκ²)ûⱼ = F<ⱼ + F>ⱼ` (13.205). With `res κ ↔ |κ| < κ_LES`
the same split gives `F> = Fᶠ + F>>` (13.236) and `τᴿ = τᶠ + τ>>` (13.237). -/
theorem triad_split (S : Finset (Fin 3 → ℤ)) (res : (Fin 3 → ℤ) → Prop) [DecidablePred res]
    (n : Fin 3 → ℤ) (f g : (Fin 3 → ℤ) → ℂ) :
    triadSum S n f g
      = (∑ p ∈ S, ∑ q ∈ S, if res p ∧ res q then (if n = p + q then f p * g q else 0) else 0)
        + ∑ p ∈ S, ∑ q ∈ S,
            if ¬(res p ∧ res q) then (if n = p + q then f p * g q else 0) else 0 := by
  simp only [triadSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp_all

/-- Eq. (13.213): the expected rate of transfer of energy to the residual motions
`P_r = −⟨∑_κ T_r(κ)⟩`. -/
def residualTransferRate {ι : Type*} (s : Finset ι) (meanTr : ι → ℝ) : ℝ := -∑ n ∈ s, meanTr n

/-- Eq. (13.225): the ideal (statistically optimal) model replaces the residual term `F>` by its
conditional expectation given the resolved field, `⟨F>(κ, t) | û(κ′, t)⟩`. -/
def idealResidualModel {R : Type*} [CommRing R] [Algebra ℝ R] (cond : R →ₗ[ℝ] R)
    (Fgt : R) : R := cond Fgt

/-- Eq. (13.230): the Gaussian transfer function in terms of the cutoff `κc = π/Δ`,
`exp[−(1/24)(πκ/κc)²] = exp(−κ²Δ²/24)`. -/
theorem gaussian_transfer_cutoff (κ κc : ℝ) (hκ : κc ≠ 0) :
    Real.exp (-(1 / 24) * (π * κ / κc) ^ 2) = Real.exp (-(κ ^ 2 * (π / κc) ^ 2 / 24)) := by
  congr 1
  field_ring

/-- Eqs. (13.232)–(13.234): with an invertible filter (`Ĝ ≠ 0`) and `ū = Ĝû`, multiplying the
Navier–Stokes nonlinear term by `Ĝ(κ)` expresses it through the filtered coefficients,
`Ĝ(κ)∑ δ ûₖû_ℓ = ∑ δ [Ĝ(κ)/(Ĝ(κ′)Ĝ(κ″))]ūₖ(κ′)ū_ℓ(κ″)`. -/
theorem invertible_filter_nonlinear (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ)
    (G : (Fin 3 → ℤ) → ℂ) (hG : ∀ p, G p ≠ 0) (f g : (Fin 3 → ℤ) → ℂ) :
    G n * triadSum S n f g
      = ∑ p ∈ S, ∑ q ∈ S,
          if n = p + q then G n / (G p * G q) * (G p * f p) * (G q * g q) else 0 := by
  simp only [triadSum, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · have hp := hG p
    have hq := hG q
    field_ring
  · rfl

/-- Eq. (13.235): subtracting the LES nonlinear term (13.231) (the same form in the filtered
coefficients) leaves the exact residual term
`F> = ∑ δ [Ĝ(κ)/(Ĝ(κ′)Ĝ(κ″)) − 1]ūₖ(κ′)ū_ℓ(κ″)`. -/
theorem residual_nonlinear_exact (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ)
    (G : (Fin 3 → ℤ) → ℂ) (hG : ∀ p, G p ≠ 0) (f g : (Fin 3 → ℤ) → ℂ) :
    G n * triadSum S n f g - triadSum S n (fun p => G p * f p) (fun q => G q * g q)
      = ∑ p ∈ S, ∑ q ∈ S,
          if n = p + q then (G n / (G p * G q) - 1) * (G p * f p) * (G q * g q) else 0 := by
  rw [invertible_filter_nonlinear S n G hG f g, triadSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

/-- Exercise 13.37, Eq. (13.238): for the Gaussian filter `Ĝ(κ) = exp(−π²|κ|²/(24κc²))` and a
triad `κ = κ′ + κ″`, `Ĝ(κ)/(Ĝ(κ′)Ĝ(κ″)) = exp[−π²κ′·κ″/(12κc²)]`. -/
theorem gaussian_triad_ratio (κc : ℝ) (hκ : κc ≠ 0) (p q : Vec) :
    Real.exp (-(π ^ 2 * nsq (p + q) / (24 * κc ^ 2)))
        / (Real.exp (-(π ^ 2 * nsq p / (24 * κc ^ 2)))
          * Real.exp (-(π ^ 2 * nsq q / (24 * κc ^ 2))))
      = Real.exp (-(π ^ 2 * dot p q / (12 * κc ^ 2))) := by
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  simp only [nsq, dot, Pi.add_apply, Fin.sum_univ_three]
  field_ring

/-- Exercise 13.37: if `κ′` and `κ″` lie in the sphere of radius `Rκc` then `κ′·κ″ ≤ R²κc²`, so
the factor (13.238) is at least `exp(−π²R²/12)` (`R = 2`: `e^{−π²/3} ≈ 0.037`; `R = 4`:
`e^{−4π²/3} ≈ 1.9 × 10⁻⁶`). -/
theorem gaussian_triad_bound (κc R : ℝ) (hκ : 0 < κc) (p q : Vec)
    (hp : nsq p ≤ R ^ 2 * κc ^ 2) (hq : nsq q ≤ R ^ 2 * κc ^ 2) :
    Real.exp (-(π ^ 2 * R ^ 2 / 12)) ≤ Real.exp (-(π ^ 2 * dot p q / (12 * κc ^ 2))) := by
  apply Real.exp_le_exp.mpr
  have h2 : 2 * dot p q ≤ nsq p + nsq q := by
    simp only [nsq, dot, Fin.sum_univ_three]
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
  have hdq : dot p q ≤ R ^ 2 * κc ^ 2 := by linarith
  rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hdq (sq_nonneg π)]

/-- Exercise 13.39, Eqs. (13.239)–(13.241): with an invertible filter `Φ = F⁻¹ĜF` (inverse
`Ψ = F⁻¹Ĝ⁻¹F`), the residual stress is recovered from the filtered field as
`τᴿᵢⱼ = Φ(Ψ(Ūᵢ)Ψ(Ūⱼ)) − ŪᵢŪⱼ`; truncating the transforms at `κ_LES` (`H(κ_LES − |κ|)`,
Eq. (13.240)) in the same expression gives `τᶠ` (13.241). -/
theorem residual_from_filtered {R : Type*} [CommRing R] [Algebra ℝ R] (Φ Ψ : R →ₗ[ℝ] R)
    (hΨ : ∀ X, Ψ (Φ X) = X) (Ui Uj : R) :
    Φ (Ui * Uj) - Φ Ui * Φ Uj = Φ (Ψ (Φ Ui) * Ψ (Φ Uj)) - Φ Ui * Φ Uj := by
  rw [hΨ, hΨ]

/-- Eq. (13.240): the cutoff `H(κ_LES − |κ|)`. -/
def cutoffLES (κLES : ℝ) (κ : Vec) : ℝ := if Real.sqrt (nsq κ) < κLES then 1 else 0

/-! ### Test filters and further residual-stress models -/

/-- Eqs. (13.242)–(13.243): filtering in three dimensions with an isotropic kernel,
`Ū(x) = ∫ U(x − r)G(|r|; Δ) dr` (with `Δ̄` for the grid filter, `Δ̃` for the test filter). -/
def filter3 (G : ℝ → ℝ) (U : Vec → ℝ) (x : Vec) : ℝ := ∫ r, U (x - r) * G (Real.sqrt (nsq r))

/-- The Gaussian filter of width `Δ` is the normal density with variance `Δ²/12`. -/
theorem gaussianKernel_eq_nd (Δ r : ℝ) (hΔ : Δ ≠ 0) :
    gaussianKernel Δ r = Appendix.nd (Δ ^ 2 / 12) r := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h1 : Real.sqrt (6 / (π * Δ ^ 2)) = (Real.sqrt (2 * π * (Δ ^ 2 / 12)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_ring
  have h2 : -(6 * r ^ 2 / Δ ^ 2) = -r ^ 2 / (2 * (Δ ^ 2 / 12)) := by field_ring
  rw [gaussianKernel, Appendix.nd, h1, h2]
  ring

/-- Eq. (13.244): for the sharp spectral filter the double filter is the test filter,
`Ĝ(κ; Δ̃)Ĝ(κ; Δ̄) = H(π/Δ̃ − |κ|)H(π/Δ̄ − |κ|) = H(π/Δ̃ − |κ|) = Ĝ(κ; Δ̃)` for `Δ̃ ≥ Δ̄`; here
`a = π/Δ̃ ≤ b = π/Δ̄`. -/
theorem sharp_transfer_compose (κ a b : ℝ) (h : a ≤ b) :
    (if |κ| < a then (1 : ℝ) else 0) * (if |κ| < b then 1 else 0) = if |κ| < a then 1 else 0 := by
  by_cases h1 : |κ| < a
  · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 h), mul_one]
  · rw [if_neg h1, zero_mul]

/-- Eqs. (13.245)–(13.246) (in one dimension): applying the Gaussian filters of widths `Δa` and
`Δb` in succession is the Gaussian filter of width `(Δa² + Δb²)^{1/2}`. -/
theorem gaussian_filter_composition (Δa Δb x : ℝ) (ha : 0 < Δa) (hb : 0 < Δb) :
    ∫ s, gaussianKernel Δa (x - s) * gaussianKernel Δb s
      = gaussianKernel (Real.sqrt (Δa ^ 2 + Δb ^ 2)) x := by
  have hc : Real.sqrt (Δa ^ 2 + Δb ^ 2) ≠ 0 := by positivity
  simp only [gaussianKernel_eq_nd _ _ ha.ne', gaussianKernel_eq_nd _ _ hb.ne',
    gaussianKernel_eq_nd _ _ hc]
  rw [Appendix.nd_conv _ _ (by positivity) (by positivity), Real.sq_sqrt (by positivity)]
  congr 1
  ring

/-- Exercise 13.42, Eq. (13.262): for a velocity field that varies linearly over the filter
widths, `τᴿ = (Δ̄²/12)AA` and `T = (Δ̄̃²/12)AA` with `Δ̄̃ = αΔ̄`, where `Δ̄̃` is the double-filter
width, `(Δ̃² + Δ̄²)^{1/2}` for the Gaussian (13.247), so that `τᴿ = T/α² = L/(α² − 1)`
(`L = T − τᴿ`). -/
theorem dynamic_laminar (Δ α AA τ T L : ℝ) (hα : α ≠ 0) (hα1 : α ^ 2 - 1 ≠ 0)
    (hτ : τ = Δ ^ 2 / 12 * AA) (hT : T = (α * Δ) ^ 2 / 12 * AA) (hL : L = T - τ) :
    τ = T / α ^ 2 ∧ τ = L / (α ^ 2 - 1) := by
  subst hτ hT hL
  constructor <;> field_ring

/-- Exercise 13.42, Eq. (13.263): for such a field the test-filtered strain equals the filtered
one, so `Mᵢⱼ = 2Δ̄²S̄S̄ᵢⱼ − 2Δ̄̃²S̄S̄ᵢⱼ = −2Δ̄²(α² − 1)S̄S̄ᵢⱼ` (`Δ̄̃ = αΔ̄`). -/
theorem dynamic_laminar_M (Δ α S Sij : ℝ) :
    2 * Δ ^ 2 * (S * Sij) - 2 * (α * Δ) ^ 2 * S * Sij = -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij := by
  ring

/-- Exercise 13.42, Eq. (13.264): with `Lᵢⱼ = (α² − 1)(Δ̄²/12)(AA)ᵢⱼ` and Eq. (13.263), the
dynamic procedure `c_S = MᵢⱼLᵢⱼ/(M_kℓM_kℓ)` (with `S̄ᵢⱼS̄ᵢⱼ = S̄²/2`) gives
`c_S = −S̄ᵢⱼ(AA)ᵢⱼ/(12S̄³)`, where `(AA)ᵢⱼ = (∂Ūᵢ/∂x_k)(∂Ūⱼ/∂x_k)`. -/
theorem dynamic_laminar_cS (Δ α S : ℝ) (Sij AA : Ten) (hΔ : Δ ≠ 0) (hα : α ^ 2 - 1 ≠ 0)
    (hS : S ≠ 0) (hSS : ddot Sij Sij = S ^ 2 / 2) :
    ddot (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
        (fun i j => (α ^ 2 - 1) * (Δ ^ 2 / 12) * AA i j)
        / ddot (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
          (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
      = -ddot Sij AA / (12 * S ^ 3) := by
  have e1 : ddot (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
        (fun i j => (α ^ 2 - 1) * (Δ ^ 2 / 12) * AA i j)
      = (-2 * Δ ^ 2 * (α ^ 2 - 1) * S) * ((α ^ 2 - 1) * (Δ ^ 2 / 12)) * ddot Sij AA := by
    simp only [ddot, Fin.sum_univ_three]
    ring
  have e2 : ddot (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
        (fun i j => -2 * Δ ^ 2 * (α ^ 2 - 1) * S * Sij i j)
      = (-2 * Δ ^ 2 * (α ^ 2 - 1) * S) ^ 2 * ddot Sij Sij := by
    simp only [ddot, Fin.sum_univ_three]
    ring
  rw [e1, e2, hSS]
  field_ring

/-- Exercise 13.43, Eqs. (13.266)–(13.267): near the wall `Ū₁ = ay`, `Ū₂ = by²`; a test filter
`Ψ` acting in `x–z` planes treats `y` as a constant, so the resolved stress (13.252) is
`L₁₂ = Ψ(Ū₁Ū₂) − Ψ(Ū₁)Ψ(Ū₂) = (Ψ(ab) − Ψ(a)Ψ(b))y³`. -/
theorem near_wall_leonard {R : Type*} [CommRing R] [Algebra ℝ R] (Ψ : R →ₗ[ℝ] R) (a b : R)
    (y : ℝ) :
    Ψ ((y • a) * (y ^ 2 • b)) - Ψ (y • a) * Ψ (y ^ 2 • b) = y ^ 3 • (Ψ (a * b) - Ψ a * Ψ b) := by
  have e : (y • a) * (y ^ 2 • b) = y ^ 3 • (a * b) := by
    simp only [Algebra.smul_def, map_pow]
    ring
  rw [e, _root_.map_smul, _root_.map_smul, _root_.map_smul]
  simp only [Algebra.smul_def, map_pow]
  ring

/-- Eqs. (13.3)–(13.4): the residual velocity `u′ = U − Ū`, so that `U = Ū + u′`. -/
theorem residual_velocity_identity (U Ub : ℝ) : U = Ub + (U - Ub) := by ring

/-- Exercise 13.44, Eq. (13.283), first part: let the measure `σ` be the area average over the
sphere `|r| = Δ`, `∮ (·) dS(Δ)/(4πΔ²)`, given here through its second moments
`∮ r_jr_k dS/(4πΔ²) = (Δ²/3)δⱼₖ`. For the first-order Taylor series `Ū(x + r) − Ū(x) = Ar`
(`Aᵢⱼ = ∂Ūᵢ/∂xⱼ`), the structure function (13.281) is
`F̄₂ = ∮ |Ar|² dS/(4πΔ²) = ⅓Δ²AᵢⱼAᵢⱼ`. -/
theorem structure_function_linear (σ : Measure Vec) (Δ : ℝ) (A : Ten)
    (hint : ∀ j k, Integrable (fun r : Vec => r j * r k) σ)
    (hmom : ∀ j k, ∫ r, r j * r k ∂σ = Δ ^ 2 / 3 * kd j k) :
    ∫ r, ∑ i, (∑ j, A i j * r j) ^ 2 ∂σ = Δ ^ 2 / 3 * ddot A A := by
  have e : (fun r : Vec => ∑ i, (∑ j, A i j * r j) ^ 2)
      = fun r => ∑ j, ∑ k, (∑ i, A i j * A i k) * (r j * r k) := by
    funext r
    simp only [Fin.sum_univ_three]
    ring
  have hi : ∀ j k, Integrable (fun r : Vec => (∑ i, A i j * A i k) * (r j * r k)) σ :=
    fun j k => (hint j k).const_mul _
  have hj : ∀ j, Integrable (fun r : Vec => ∑ k, (∑ i, A i j * A i k) * (r j * r k)) σ :=
    fun j => integrable_finset_sum _ fun k _ => hi j k
  have hk : ∀ j, ∫ r, ∑ k, (∑ i, A i j * A i k) * (r j * r k) ∂σ
      = ∑ k, (∑ i, A i j * A i k) * (Δ ^ 2 / 3 * kd j k) := by
    intro j
    rw [integral_finset_sum _ fun k _ => hi j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_left, hmom]
  rw [e, integral_finset_sum _ fun j _ => hj j]
  simp only [hk]
  simp only [ddot, Fin.sum_univ_three, pope_idx]
  ring

/-- Exercise 13.44, Eq. (13.283): with equal strain and rotation invariants,
`F₂ ≈ (1/3)Δ²(S̄ᵢⱼS̄ᵢⱼ + Ω̄ᵢⱼΩ̄ᵢⱼ) = (1/3)Δ²S̄²`, whose square root is `ΔS̄/√3`. -/
theorem structure_function_estimate (Δ Sb : ℝ) (hΔ : 0 ≤ Δ) (hS : 0 ≤ Sb) :
    Real.sqrt (1 / 3 * Δ ^ 2 * Sb ^ 2) = Δ * Sb / Real.sqrt 3 := by
  rw [show 1 / 3 * Δ ^ 2 * Sb ^ 2 = (Δ * Sb) ^ 2 / 3 by ring, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-- Exercise 13.44, Eq. (13.284): the structure-function model `ν_r = Δc_qF₂^{1/2}` with
`F₂^{1/2} = ΔS̄/√3` coincides with the Smagorinsky model `ν_r = (C_SΔ)²S̄` for
`C_S = 3^{−1/4}c_q^{1/2}`. -/
theorem structure_function_smagorinsky (cq Δ Sb CS : ℝ) (hΔ : 0 < Δ) (hS : 0 < Sb)
    (hCS : 0 ≤ CS) (hcq : 0 ≤ cq)
    (h : (CS * Δ) ^ 2 * Sb = Δ * (cq * (Δ * Sb / Real.sqrt 3))) :
    CS = (3 : ℝ) ^ (-(1 / 4) : ℝ) * Real.sqrt cq := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hΔS : Δ ^ 2 * Sb ≠ 0 := by positivity
  have h2 : CS ^ 2 = cq / Real.sqrt 3 := by
    apply mul_right_cancel₀ hΔS
    rw [show CS ^ 2 * (Δ ^ 2 * Sb) = (CS * Δ) ^ 2 * Sb by ring, h]
    field_ring
  have hCS' : CS = Real.sqrt (cq / Real.sqrt 3) := by
    rw [← h2, Real.sqrt_sq hCS]
  have h4 : Real.sqrt (Real.sqrt 3) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hCS', Real.sqrt_div hcq, h4, Real.rpow_neg (by norm_num)]
  ring

/-- Eq. (13.287): the filtered density function `f̄(V; x) = ∫ G(r)δ(U(x − r) − V) dr`,
characterized by its action on bounded continuous test functions,
`∫ Q(V)f̄(V) dV = ∫ G(r)Q(U(x − r)) dr`. -/
def IsFDF (G : Vec → ℝ) (U : Vec → Vec) (x : Vec) (f : Vec → ℝ) : Prop :=
  ∀ Q : Vec → ℝ, Continuous Q → (∃ C, ∀ V, |Q V| ≤ C) →
    ∫ V, Q V * f V = ∫ r, G r * Q (U (x - r))

/-- Eq. (13.287): for a normalized filter the FDF is normalized. -/
theorem fdf_normalized (G : Vec → ℝ) (U : Vec → Vec) (x : Vec) (f : Vec → ℝ)
    (hf : IsFDF G U x f) (hG : ∫ r, G r = 1) : ∫ V, f V = 1 := by
  have h := hf (fun _ => 1) continuous_const ⟨1, fun _ => by norm_num⟩
  simp only [one_mul, mul_one] at h
  rw [h, hG]

/-- Eq. (13.291): the modified equation of the numerical LES solution, in which the
spatial-truncation error appears as a numerical stress `τʰᵢⱼ`:
`DŪⱼ/Dt = ν∇²Ūⱼ − ∂(τʳᵢⱼ + τʰᵢⱼ)/∂xᵢ − (1/ρ)∂p̄/∂xⱼ`. -/
def IsModifiedLES {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (ν ρ : ℝ)
    (U : Fin 3 → F) (p : F) (τr τh : Fin 3 → Fin 3 → F) : Prop :=
  ∀ j, K.matD U (U j)
    = cst ν * K.lap (U j) - ∑ i, K.dx i (τr i j + τh i j) - cst ρ⁻¹ * K.dx j p

/-- Eq. (13.299): the wall-model boundary condition `τʳᵢ₂(x, 0, z) = u_*(x, z)Ūᵢ(x, y_p, z)`
(`i = 1, 3`), with the velocity scale `u_*` from the log law or a power law. -/
def wallModelStress (ustar Ui : ℝ) : ℝ := ustar * Ui

end PopeTF.Ch13
