import PopeTF.Ch06.Kolmogorov
import PopeTF.Ch03.Distributions

/-!
# One-dimensional spectra, the spectral cascade, and intermittency (Pope, Sections 6.5–6.7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

One-dimensional spectra as cosine transforms of the correlations, the Kolmogorov spectrum
functions and the model spectrum, spectra in homogeneous shear flow, the spectral energy budget
and Pao's model of the energy transfer, and intermittency: the velocity-derivative moments,
refined similarity and the log-normal model.

## Main results

* `spec1D`, `IsCosinePair`, `cosinePair_origin`, `spec1D_scaled`, `radial_wavenumber` — the
  one-dimensional spectrum and the cosine-transform pair it forms with the correlation,
  Eqs. (6.204)–(6.209), (6.211), (6.215).
* `kolmogorov_spectrum_forms` — the forms `(εν⁵)^{1/4} φ(κη)` and `ε^{2/3}κ^{−5/3}Ψ(κη)` of the
  spectrum agree when `Ψ(κη) = (κη)^{5/3}φ(κη)`, Eqs. (6.233)–(6.235).
* `DLLinertial` — `D_LL(r) = C₂(εr)^{2/3}` in the inertial subrange, Eq. (6.244).
* `fηExp`, `fηPao`, `beta0_from_normalization` — the exponential and Pao dissipation-range
  functions, and `β₀ = [2CΓ(4/3)]^{3/4}` from the normalization of the model spectrum,
  Eqs. (6.253)–(6.258).
* `spectrum_L11`, `log_wavenumber_integral`, `inertial_energy_above`, `inertial_energy_L11` —
  the relation `∫₀^∞ E/κ dκ = (4/(3π))kL₁₁`, the area under `κE(κ)` on logarithmic axes as
  energy, the energy `(3/2)Cε^{2/3}κ^{−2/3}` above `κ` in the inertial subrange, and its fraction
  `≈ 1.28(κL₁₁)^{−2/3}`, Eqs. (6.259)–(6.263), (6.267)–(6.268).
* `shearStressFromSpectrum`, `shear_parameter`, `cross_spectrum_scaling`,
  `shear_flow_scales` — the shear stress from the cross spectrum and the shear-flow scales
  `L_S` and `u_S`, Eqs. (6.269)–(6.283).
* `spectral_balance_range`, `transfer_speed`, `transit_time`, `paoTransfer`,
  `pao_transfer_form`, `pao_balance`, `pao_dissipation` — the spectral energy budget over a
  wavenumber range, the speed and time of the transfer through the inertial subrange, and Pao's
  spectrum, Eqs. (6.284)–(6.302).
* `derivMoment`, `velIncrement`, `kolmogorovDn`, `ballDissip`, `flatness_exponent`,
  `refined_D6`, `intermittency_exponents`, `skewness_flatness`, `lognormal_dissipation_moment`,
  `lognormal_ratio`, `lognormal_sigma` — intermittency and refined similarity,
  Eqs. (6.303)–(6.336).

## Implementation notes

Some relations between fractional powers (`kolmogorov_spectrum_forms`, `shear_parameter`,
`cross_spectrum_scaling`, `shear_flow_scales`) are stated after substituting powers of new
variables, for example `ε = e¹²`, `ν = n¹²`, `κ = c³`, so that all exponents are integers.
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory

/-! ### One-dimensional spectra -/

/-- Eqs. (6.206)–(6.207) and (6.211): the one-dimensional spectrum of an even correlation
`R(r₁)`, `E(κ₁) = (2/π) ∫₀^∞ R(r₁) cos(κ₁r₁) dr₁`. -/
def spec1D (R : ℝ → ℝ) (κ1 : ℝ) : ℝ := 2 / π * ∫ r in Set.Ioi 0, R r * Real.cos (κ1 * r)

/-- Eq. (6.208): `R` and `E` form a cosine-transform pair, `R(r₁) = ∫₀^∞ E(κ₁) cos(κ₁r₁) dκ₁`. -/
def IsCosinePair (R E : ℝ → ℝ) : Prop := ∀ r, R r = ∫ κ in Set.Ioi 0, E κ * Real.cos (κ * r)

/-- Eq. (6.209): at zero separation the inversion formula gives `⟨u₂²⟩ = R₂₂(0) = ∫₀^∞ E₂₂ dκ₁`. -/
theorem cosinePair_origin {R E : ℝ → ℝ} (h : IsCosinePair R E) :
    R 0 = ∫ κ in Set.Ioi 0, E κ := by
  rw [h 0]
  simp only [mul_zero, Real.cos_zero, mul_one]

/-- Eqs. (6.204)–(6.205), (6.207) and (6.211): with `R₁₁ = ⟨u₁²⟩f` and `R₂₂ = ⟨u₂²⟩g`, the
one-dimensional spectra are `E₁₁ = (2/π)⟨u₁²⟩∫₀^∞ f cos(κ₁r₁) dr₁` and
`E₂₂ = (2/π)⟨u₂²⟩∫₀^∞ g cos(κ₁r₁) dr₁`. -/
theorem spec1D_scaled (u2 : ℝ) (g : ℝ → ℝ) (κ1 : ℝ) :
    spec1D (fun r => u2 * g r) κ1 = 2 / π * u2 * ∫ r in Set.Ioi 0, g r * Real.cos (κ1 * r) := by
  simp only [spec1D, mul_assoc, integral_mul_left]

/-- Eq. (6.215): the radial wavenumber in the plane normal to `e₁`, `κ_r² = κ₂² + κ₃² = κ² − κ₁²`. -/
theorem radial_wavenumber (κ : Vec) : κ 1 ^ 2 + κ 2 ^ 2 = nsq κ - κ 0 ^ 2 := by
  simp only [nsq, dot, Fin.sum_univ_three]
  ring

/-! ### Kolmogorov spectrum functions -/

/-- Eqs. (6.233)–(6.235): with Kolmogorov scale `η = (ν³/ε)^{1/4}` the forms
`E = (εν⁵)^{1/4} φ(κη)` (6.233) and `E = ε^{2/3}κ^{−5/3}Ψ(κη)` (6.234) agree when
`Ψ(κη) = (κη)^{5/3}φ(κη)` (6.235). Written with `ε = e¹²`, `ν = n¹²`, `κ = c³` (so that all
fractional powers are integral): `η = n⁹/e³`, `(εν⁵)^{1/4} = e³n¹⁵`, `ε^{2/3} = e⁸`,
`κ^{−5/3} = c⁻⁵` and `(κη)^{5/3} = (cn³/e)⁵`. -/
theorem kolmogorov_spectrum_forms (e n c φ : ℝ) (he : e ≠ 0) (hc : c ≠ 0) :
    e ^ 3 * n ^ 15 * φ = e ^ 8 * (c ^ 5)⁻¹ * ((c * n ^ 3 / e) ^ 5 * φ) ∧
      (c ^ 3 * (n ^ 9 / e ^ 3)) = (c * n ^ 3 / e) ^ 3 := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eq. (6.244): the second-order structure function in the inertial subrange,
`D_LL(r) = C₂(εr)^{2/3}`. -/
def DLLinertial (C2 ε r : ℝ) : ℝ := C2 * (ε * r) ^ ((2 : ℝ) / 3)

/-! ### Model spectrum -/

/-- Eq. (6.253): the exponential dissipation-range function `f_η(κη) = exp(−β₀κη)`. -/
def fηExp (β0 x : ℝ) : ℝ := exp (-(β0 * x))

/-- Eq. (6.254): Pao's dissipation-range function `f_η(κη) = exp[−(3/2)C(κη)^{4/3}]`. -/
def fηPao (C x : ℝ) : ℝ := exp (-(3 / 2 * C * x ^ ((4 : ℝ) / 3)))

/-- Eq. (6.255): the dissipation in `(0, κ)`, `ε(0, κ) ≡ ∫₀^κ D(κ′) dκ′` with
`D = 2νκ²E`. -/
def dissipUpTo (ν : ℝ) (E : ℝ → ℝ) (κ : ℝ) : ℝ := ∫ s in (0 : ℝ)..κ, 2 * ν * s ^ 2 * E s

/-- Eqs. (6.256)–(6.258): at high Reynolds number the model spectrum must satisfy
`1 = 2C ∫₀^∞ (κη)^{1/3} f_η(κη) d(κη)` (6.256); for `f_η = exp(−β₀κη)` the integral is
`β₀^{−4/3}Γ(4/3)` (6.257), so `β₀^{4/3} = 2CΓ(4/3)`, i.e. `β₀ = [2CΓ(4/3)]^{3/4}` (6.258). -/
theorem beta0_from_normalization (C β : ℝ) (hβ : 0 < β)
    (hnorm : 2 * C * ((1 / β) ^ ((4 : ℝ) / 3) * Gamma (4 / 3)) = 1) :
    β = (2 * C * Gamma (4 / 3)) ^ ((3 : ℝ) / 4) := by
  have hp : 0 < β ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hβ _
  have hp0 : β ^ ((4 : ℝ) / 3) ≠ 0 := hp.ne'
  have h1 : (1 / β) ^ ((4 : ℝ) / 3) = (β ^ ((4 : ℝ) / 3))⁻¹ := by
    rw [one_div, Real.inv_rpow hβ.le]
  rw [h1] at hnorm
  have h2 : β ^ ((4 : ℝ) / 3) = 2 * C * Gamma (4 / 3) := by
    field_simp at hnorm
    linarith
  rw [← h2, ← Real.rpow_mul hβ.le]
  norm_num

/-- Eqs. (6.259)–(6.260): with `k = ∫₀^∞ E dκ = (3/2)u′²` and
`L₁₁ = (π/(2u′²)) ∫₀^∞ E/κ dκ`, the spectrum satisfies `∫₀^∞ E/κ dκ = (4/(3π)) kL₁₁`. -/
theorem spectrum_L11 (u2 k L11 J : ℝ) (hu : u2 ≠ 0) (hk : k = 3 / 2 * u2)
    (hL : L11 = π / (2 * u2) * J) : J = 4 / (3 * π) * k * L11 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hk, hL]
  field_ring

/-- Eq. (6.261): the energy in wavenumbers below `κ`, `k(0, κ) = ∫₀^κ E dκ′`; Eq. (6.263) defines
the overlap fraction `f₀ = k(κ_m, ∞)/k`. -/
def energyUpTo (E : ℝ → ℝ) (κ : ℝ) : ℝ := ∫ s in (0 : ℝ)..κ, E s

/-- Eq. (6.262): on logarithmic axes the area under `κE(κ)` is energy,
`∫_{κa}^{κb} E dκ = ∫ κE(κ) d ln κ` (substituting `κ = e^s`). -/
theorem log_wavenumber_integral (E : ℝ → ℝ) (hE : Continuous E) (κa κb : ℝ) (ha : 0 < κa)
    (hb : 0 < κb) :
    ∫ s in Real.log κa..Real.log κb, E (exp s) * exp s = ∫ κ in κa..κb, E κ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := Real.log κa) (b := Real.log κb)
    (f := exp) (f' := exp) (g := E) (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn hE
  simp only [Function.comp_apply, Real.exp_log ha, Real.exp_log hb] at h
  exact h

/-- Eq. (6.267) (Exercise 6.34): the energy above `κ` in the inertial subrange,
`k(κ, ∞) = ∫_κ^∞ Cε^{2/3}κ′^{−5/3} dκ′ = (3/2)Cε^{2/3}κ^{−2/3}`. -/
theorem inertial_energy_above (C ε23 κ : ℝ) (hκ : 0 < κ) :
    ∫ s in Set.Ioi κ, C * ε23 * s ^ (-(5 : ℝ) / 3)
      = 3 / 2 * C * ε23 * κ ^ (-(2 : ℝ) / 3) := by
  rw [integral_mul_left, integral_Ioi_rpow_of_lt (by norm_num) hκ]
  rw [show -(5 : ℝ) / 3 + 1 = -(2 : ℝ) / 3 by norm_num]
  ring

/-- Eq. (6.267): with `ε = k^{3/2}/L` (so `ε^{2/3} = kL^{−2/3}`), `k(κ, ∞)/k = (3/2)C(κL)^{−2/3}`. -/
theorem inertial_energy_fraction (C k L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    3 / 2 * C * (k * L ^ (-(2 : ℝ) / 3)) * κ ^ (-(2 : ℝ) / 3)
      = 3 / 2 * C * k * (κ * L) ^ (-(2 : ℝ) / 3) := by
  rw [Real.mul_rpow hκ.le hL.le]
  ring

/-- Eq. (6.268) (Exercise 6.34): in terms of `L₁₁`,
`(3/2)C(κL)^{−2/3} = (3/2)C(L₁₁/L)^{2/3}(κL₁₁)^{−2/3}`; with `C = 1.5` and `L₁₁/L = 0.43` (the
high-Reynolds-number value of Fig. 6.24) the coefficient is `1.27 < (3/2)·1.5·0.43^{2/3} < 1.29`,
so that `k(κ, ∞)/k ≈ 1.28(κL₁₁)^{−2/3}`. -/
theorem inertial_energy_L11 (C κ L L11 : ℝ) (hκ : 0 < κ) (hL : 0 < L) (h11 : 0 < L11) :
    3 / 2 * C * (κ * L) ^ (-(2 : ℝ) / 3)
        = 3 / 2 * C * (L11 / L) ^ ((2 : ℝ) / 3) * (κ * L11) ^ (-(2 : ℝ) / 3) ∧
      1.27 < 3 / 2 * (1.5 : ℝ) * (0.43 : ℝ) ^ ((2 : ℝ) / 3) ∧
      3 / 2 * (1.5 : ℝ) * (0.43 : ℝ) ^ ((2 : ℝ) / 3) < 1.29 := by
  have hneg : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ) / 3) = (x ^ ((2 : ℝ) / 3))⁻¹ := fun x hx => by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hx.le]
  have ha := (Real.rpow_pos_of_pos hκ ((2 : ℝ) / 3)).ne'
  have hb := (Real.rpow_pos_of_pos hL ((2 : ℝ) / 3)).ne'
  have hc := (Real.rpow_pos_of_pos h11 ((2 : ℝ) / 3)).ne'
  have h43 : (0 : ℝ) < 0.43 := by norm_num
  have hx : 0 < (0.43 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h43 _
  have hx3 : ((0.43 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (0.43 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h43.le, ← Real.rpow_natCast]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hneg _ (mul_pos hκ hL), hneg _ (mul_pos hκ h11), Real.mul_rpow hκ.le hL.le,
      Real.mul_rpow hκ.le h11.le, Real.div_rpow h11.le hL.le]
    field_ring
  · -- `(0.43)^{2/3} > 0.5645`, since `0.5645³ < 0.43²`
    by_contra hcon
    push_neg at hcon
    have hle : (0.43 : ℝ) ^ ((2 : ℝ) / 3) ≤ 0.5645 := by linarith
    have h4 := pow_le_pow_left₀ hx.le hle 3
    rw [hx3] at h4
    norm_num at h4
  · -- `(0.43)^{2/3} < 0.5733`, since `0.43² < 0.5733³`
    by_contra hcon
    push_neg at hcon
    have hle : (0.5733 : ℝ) ≤ (0.43 : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    have h4 := pow_le_pow_left₀ (by norm_num) hle 3
    rw [hx3] at h4
    norm_num at h4

/-! ### Spectra in homogeneous shear flow -/

/-- Eq. (6.269): the shear stress from the cross spectrum, `⟨u₁u₂⟩ = ∫₀^∞ E₁₂(κ₁) dκ₁`. -/
def shearStressFromSpectrum (E12 : ℝ → ℝ) : ℝ := ∫ κ in Set.Ioi 0, E12 κ

/-- Eqs. (6.271)–(6.273): the shear parameter at wavenumber `κ`, `Sτ(κ) = Sκ^{−2/3}ε^{−1/3}`,
equals `(κL_S)^{−2/3}` with `L_S ≡ ε^{1/2}S^{−3/2}` (6.272), so `Sτ(κ) ≪ 1 ⟺ κL_S ≫ 1`.
Written with `ε = e⁶`, `S = s⁶`, `κ = c³`: `Sτ = s⁶/(c²e²)`, `L_S = e³/s⁹`. -/
theorem shear_parameter (e s c : ℝ) (he : e ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0) :
    s ^ 6 / (c ^ 2 * e ^ 2) = ((c * e / s ^ 3) ^ 2)⁻¹ ∧ c ^ 3 * (e ^ 3 / s ^ 9) = (c * e / s ^ 3) ^ 3 := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eqs. (6.275)–(6.278): with the velocity scale `u_S ≡ (ε/S)^{1/2}` (6.276) and `L_S`, the
scaled cross spectrum `E₁₂/(u_S²L_S) = −C₁₂(κ₁L_S)^{−7/3}` (6.277) is equivalent to
`E₁₂ = −C₁₂Sε^{1/3}κ₁^{−7/3}` (6.278). Written with `ε = e⁶`, `S = s⁶`, `κ₁ = c³`:
`u_S² = e⁶/s⁶`, `L_S = e³/s⁹`, `ε^{1/3} = e²`, `κ₁^{−7/3} = c⁻⁷`. -/
theorem cross_spectrum_scaling (C12 e s c : ℝ) (he : e ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0) :
    e ^ 6 / s ^ 6 * (e ^ 3 / s ^ 9) * (-C12 * ((c * e / s ^ 3) ^ 7)⁻¹)
      = -C12 * s ^ 6 * e ^ 2 * (c ^ 7)⁻¹ := by
  field_ring

/-- Eqs. (6.280)–(6.283) (Exercise 6.35): in a simple shear flow with `α ≡ −⟨u₁u₂⟩/k`,
`P = αkS`, so `Sk/ε = (1/α)(P/ε)` (6.280); with `τ_η = (ν/ε)^{1/2}` and `Re_L = k²/(εν)`,
`Sτ_η = (Sk/ε)Re_L^{−1/2}` (6.281); `L_S = (P/ε)^{−3/2}α^{3/2}L` (6.282) and
`u_S = α^{1/2}(P/ε)^{−1/2}k^{1/2}` (6.283). Written with `k = q²`, `α = a²`, `P/ε = m²`,
`ε = e²`, `ν = n²` (so `S = m²e²/(a²q²)`, `S^{1/2} = me/(aq)`). -/
theorem shear_flow_scales (q a m e n : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) :
    (m * e / (a * q)) ^ 2 * q ^ 2 / e ^ 2 = 1 / a ^ 2 * m ^ 2 ∧
      (m * e / (a * q)) ^ 2 * (n / e) = (m * e / (a * q)) ^ 2 * q ^ 2 / e ^ 2 * (e * n / q ^ 2) ∧
      e / (m * e / (a * q)) ^ 3 = (m ^ 3)⁻¹ * a ^ 3 * (q ^ 3 / e ^ 2) ∧
      e / (m * e / (a * q)) = a * m⁻¹ * q := by
  refine ⟨by field_ring, by field_ring, by field_ring, by field_ring⟩

/-! ### The spectral energy budget -/

/-- Eq. (6.285): the production in a wavenumber range, `P(κa, κb) = ∫ P_κ dκ`. -/
def prodBand (Pκ : ℝ → ℝ) (κa κb : ℝ) : ℝ := ∫ κ in κa..κb, Pκ κ

/-- Eq. (6.288): the rate of transfer from eddies larger than `ℓ` to those smaller,
`T(ℓ) = T_κ(2π/ℓ)`. -/
def transferAtScale (Tκ : ℝ → ℝ) (l : ℝ) : ℝ := Tκ (2 * π / l)

/-- Eqs. (6.284) and (6.289)–(6.292): integrating the spectral energy equation
`∂E/∂t = P_κ − ∂T_κ/∂κ − 2νκ²E` over `[κa, κb]` gives
`d/dt k(κa, κb) = P(κa, κb) − [T_κ(κb) − T_κ(κa)] − ε(κa, κb)`, using
`∫ −∂T_κ/∂κ dκ = T_κ(κa) − T_κ(κb)` (6.289). In the energy-containing range (no dissipation)
this is `dk/dt ≈ P − T_EI` (6.290); in the inertial range (steady, no production, no
dissipation) `0 ≈ T_EI − T_DI` (6.291); in the dissipation range `0 ≈ T_DI − ε` (6.292). -/
theorem spectral_balance_range (Et Pκ Tκ Tκ' D : ℝ → ℝ) (κa κb : ℝ)
    (hT : ∀ κ ∈ Set.uIcc κa κb, HasDerivAt Tκ (Tκ' κ) κ) (hT'i : IntervalIntegrable Tκ' volume κa κb)
    (hPi : IntervalIntegrable Pκ volume κa κb) (hDi : IntervalIntegrable D volume κa κb)
    (heq : ∀ κ, Et κ = Pκ κ - Tκ' κ - D κ) :
    ∫ κ in κa..κb, Et κ = prodBand Pκ κa κb - (Tκ κb - Tκ κa) - ∫ κ in κa..κb, D κ := by
  simp only [heq]
  rw [intervalIntegral.integral_sub (hPi.sub hT'i) hDi, intervalIntegral.integral_sub hPi hT'i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hT hT'i, prodBand]

/-- Eq. (6.293): in the inertial subrange, with `T = ε` and `E = Cε^{2/3}κ^{−5/3}`, the speed of
the energy transfer through wavenumber space is `κ̇ = T/E = κ^{5/3}ε^{1/3}/C`. -/
theorem transfer_speed (C ε κ : ℝ) (hC : C ≠ 0) (hε : 0 < ε) (hκ : 0 < κ) :
    ε / (C * ε ^ ((2 : ℝ) / 3) * κ ^ (-(5 : ℝ) / 3))
      = κ ^ ((5 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) / C := by
  have h1 : ε = ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hε]
    norm_num
  have h2 : κ ^ (-(5 : ℝ) / 3) = (κ ^ ((5 : ℝ) / 3))⁻¹ := by
    rw [show -(5 : ℝ) / 3 = -((5 : ℝ) / 3) by ring, Real.rpow_neg hκ.le]
  have hε23 : ε ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hκ53 : κ ^ ((5 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  rw [h2]
  nth_rw 1 [h1]
  field_ring

/-- Eq. (6.294): the time for energy to pass from `κa` to `κb` through the inertial subrange,
`t(κa, κb) = ∫ dκ/κ̇ = (C/ε^{1/3}) ∫_{κa}^{κb} κ^{−5/3} dκ = (3/2)(C/ε^{1/3})(κa^{−2/3} − κb^{−2/3})`. -/
theorem transit_time (Cε : ℝ) (κa κb : ℝ) (ha : 0 < κa) (hb : 0 < κb) :
    ∫ κ in κa..κb, Cε * κ ^ (-(5 : ℝ) / 3)
      = 3 / 2 * Cε * (κa ^ (-(2 : ℝ) / 3) - κb ^ (-(2 : ℝ) / 3)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc κa κb := by
    rw [Set.mem_uIcc]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, h0⟩), show -(5 : ℝ) / 3 + 1 = -(2 : ℝ) / 3 by norm_num]
  ring

/-- Eq. (6.297): the speed of energy transfer `κ̇(κ) ≡ T_κ(κ)/E(κ)`; Eq. (6.298): Pao's model
`T_κ = E α⁻¹ ε^{1/3} κ^{5/3}`. -/
def paoTransfer (α ε : ℝ) (E : ℝ → ℝ) (κ : ℝ) : ℝ :=
  E κ * α⁻¹ * ε ^ ((1 : ℝ) / 3) * κ ^ ((5 : ℝ) / 3)

/-- Eqs. (6.299)–(6.301): Pao's spectrum `E = βκ^{−5/3} exp(−cκ^{4/3})` with
`c = (3/2)ανε^{−1/3}` (and `β = Cε^{2/3}`, Eq. (6.301)) has transfer
`T_κ = α⁻¹ε^{1/3}β exp(−cκ^{4/3})`. -/
theorem pao_transfer_form (α ε ν β κ : ℝ) (hκ : 0 < κ) :
    paoTransfer α ε (fun κ => β * κ ^ (-(5 : ℝ) / 3)
        * exp (-(3 / 2 * α * ν * ε ^ (-(1 : ℝ) / 3) * κ ^ ((4 : ℝ) / 3)))) κ
      = α⁻¹ * ε ^ ((1 : ℝ) / 3) * β
        * exp (-(3 / 2 * α * ν * ε ^ (-(1 : ℝ) / 3) * κ ^ ((4 : ℝ) / 3))) := by
  have h : κ ^ (-(5 : ℝ) / 3) * κ ^ ((5 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hκ]
    norm_num
  simp only [paoTransfer]
  linear_combination (α⁻¹ * ε ^ ((1 : ℝ) / 3) * β
    * exp (-(3 / 2 * α * ν * ε ^ (-(1 : ℝ) / 3) * κ ^ ((4 : ℝ) / 3)))) * h

/-- Eqs. (6.296), (6.299)–(6.300): Pao's spectrum satisfies the steady spectral balance
`0 = −dT_κ/dκ − 2νκ²E` in the dissipation range: with `T_κ = A e^{−cκ^{4/3}}`
(`A = α⁻¹ε^{1/3}β`, `c = (3/2)ανε^{−1/3}`, so `Ac = (3/2)νβ`),
`−dT_κ/dκ = (4/3)Acκ^{1/3}e^{−cκ^{4/3}} = 2νβκ^{1/3}e^{−cκ^{4/3}} = 2νκ²E`, and
`d ln(Eκ^{5/3})/dκ = −(4/3)cκ^{1/3} = −2ανε^{−1/3}κ^{1/3}` (6.300). -/
theorem pao_balance (A c ν β κ : ℝ) (hκ : 0 < κ) (hAc : A * c = 3 / 2 * ν * β) :
    HasDerivAt (fun κ => A * exp (-(c * κ ^ ((4 : ℝ) / 3))))
        (-(4 / 3 * A * c * κ ^ ((1 : ℝ) / 3) * exp (-(c * κ ^ ((4 : ℝ) / 3))))) κ ∧
      4 / 3 * A * c * κ ^ ((1 : ℝ) / 3) * exp (-(c * κ ^ ((4 : ℝ) / 3)))
        = 2 * ν * κ ^ 2 * (β * κ ^ (-(5 : ℝ) / 3) * exp (-(c * κ ^ ((4 : ℝ) / 3)))) ∧
      HasDerivAt (fun κ => -(c * κ ^ ((4 : ℝ) / 3))) (-(4 / 3 * c * κ ^ ((1 : ℝ) / 3))) κ := by
  have hp : HasDerivAt (fun κ : ℝ => κ ^ ((4 : ℝ) / 3)) ((4 / 3) * κ ^ ((4 : ℝ) / 3 - 1)) κ :=
    Real.hasDerivAt_rpow_const (Or.inl hκ.ne')
  rw [show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num] at hp
  have hq : HasDerivAt (fun κ => -(c * κ ^ ((4 : ℝ) / 3))) (-(4 / 3 * c * κ ^ ((1 : ℝ) / 3))) κ := by
    refine (hp.const_mul c).neg.congr_deriv ?_
    ring
  refine ⟨?_, ?_, hq⟩
  · refine (hq.exp.const_mul A).congr_deriv ?_
    ring
  · have h2 : κ ^ 2 * κ ^ (-(5 : ℝ) / 3) = κ ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hκ]
      norm_num
    rw [show 2 * ν * κ ^ 2 * (β * κ ^ (-(5 : ℝ) / 3) * exp (-(c * κ ^ ((4 : ℝ) / 3))))
        = 2 * ν * β * (κ ^ 2 * κ ^ (-(5 : ℝ) / 3)) * exp (-(c * κ ^ ((4 : ℝ) / 3))) by ring, h2]
    linear_combination (4 / 3 * κ ^ ((1 : ℝ) / 3) * exp (-(c * κ ^ ((4 : ℝ) / 3)))) * hAc

/-- Eq. (6.302): if `∫₀^∞ κ^{1/3}e^{−cκ^{4/3}} dκ = 3/(4c)`, Pao's spectrum has dissipation
`∫₀^∞ 2νκ²E dκ = 2νβ · 3/(4c) = ε^{1/3}β/α`, so consistency (`= ε`) requires
`α = β/ε^{2/3} = C`. -/
theorem pao_dissipation (α ε ν β c : ℝ) (hα : α ≠ 0) (hν : ν ≠ 0) (hε : 0 < ε)
    (hc : c = 3 / 2 * α * ν * ε ^ (-(1 : ℝ) / 3)) :
    2 * ν * β * (3 / (4 * c)) = ε ^ ((1 : ℝ) / 3) * β / α := by
  have h1 : ε ^ (-(1 : ℝ) / 3) = (ε ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hε.le]
  have hε13 : ε ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  rw [hc, h1]
  field_ring

/-! ### Intermittency -/

/-- Eq. (6.303): the normalized velocity-derivative moments
`M_n ≡ ⟨(∂u₁/∂x₁)ⁿ⟩/⟨(∂u₁/∂x₁)²⟩^{n/2}`. -/
def derivMoment (mn m2 : ℝ) (n : ℕ) : ℝ := mn / m2 ^ ((n : ℝ) / 2)

/-- Eqs. (6.304)–(6.305): the velocity difference `Δ_r u ≡ U₁(x + e₁r) − U₁(x)` whose moments
are the structure functions `D_n(r) ≡ ⟨(Δ_r u)ⁿ⟩`. -/
def velIncrement (U1 : Vec → ℝ) (x : Vec) (r : ℝ) : ℝ :=
  U1 (x + fun i => if i = 0 then r else 0) - U1 x

/-- Eqs. (6.306)–(6.307): the Kolmogorov (1941) prediction `D_n = C_n(εr)^{n/3}`, a power law
`D_n ∼ r^{ζ_n}` with `ζ_n = n/3`. -/
def kolmogorovDn (Cn ε r : ℝ) (n : ℕ) : ℝ := Cn * (ε * r) ^ ((n : ℝ) / 3)

/-- Eq. (6.308): the standardized velocity derivative `Z = (∂u₁/∂x₁)/⟨(∂u₁/∂x₁)²⟩^{1/2}`. -/
def stdDerivative (du m2 : ℝ) : ℝ := du / Real.sqrt m2

/-- Eqs. (6.309)–(6.310): the exponential tails of the PDF of `Z`,
`f_Z(z) ≈ 0.2 exp(−1.1|z|)` for `z > 4` and `0.2 exp(−1.0|z|)` for `z < −4`. -/
def zTail (z : ℝ) : ℝ := if 0 < z then 0.2 * exp (-(1.1 * |z|)) else 0.2 * exp (-(1.0 * |z|))

/-- Eqs. (6.312)–(6.313): the dissipation averaged over a ball of radius `r`,
`ε_r ≡ (3/(4πr³)) ∫_{|r′|<r} ε₀(x + r′) dr′`. -/
def ballDissip (ε0 : Vec → ℝ) (x : Vec) (r : ℝ) : ℝ :=
  3 / (4 * π * r ^ 3) * ∫ y in Metric.ball x r, ε0 y

/-- Eq. (6.314): the dissipation surrogate `ε̂₀ = 15ν(∂u₁/∂x₁)²`; Eq. (6.315): its line average
`ε̂_r = r⁻¹ ∫₀^r ε̂₀(x + e₁r′) dr′`. -/
def surrogateLineAvg (ν : ℝ) (du : ℝ → ℝ) (r : ℝ) : ℝ := (∫ s in (0 : ℝ)..r, 15 * ν * du s ^ 2) / r

/-- Eqs. (6.316)–(6.318): if `⟨ε₀²⟩/⟨ε₀⟩² ∼ (L/η)^μ` with `L/η = Re_L^{3/4}` and
`R_λ² ∝ Re_L`, then the surrogate flatness scales as `R_λ^{3μ/2}` (`= R_λ^{3/8}` for
`μ = 1/4`). -/
theorem flatness_exponent (Rlam μ : ℝ) (hR : 0 < Rlam) :
    ((Rlam ^ 2) ^ ((3 : ℝ) / 4)) ^ μ = Rlam ^ (3 * μ / 2) ∧ 3 * (1 / 4 : ℝ) / 2 = 3 / 8 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  · norm_num

/-- Eqs. (6.319)–(6.321): refined similarity, `D_n = C_n⟨ε_r^{n/3}⟩r^{n/3}`; for `n = 6`,
with `⟨ε_r²⟩ ∼ ε²(L/r)^μ`, `D₆ ∼ ε²L^μ r^{2−μ}` (6.321). -/
theorem refined_D6 (ε L r μ : ℝ) (hL : 0 < L) (hr : 0 < r) :
    ε ^ 2 * (L / r) ^ μ * r ^ 2 = ε ^ 2 * L ^ μ * r ^ (2 - μ) := by
  rw [Real.div_rpow hL.le hr.le, Real.rpow_sub hr, Real.rpow_two]
  have h : r ^ μ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_ring

/-- Eqs. (6.322)–(6.325): with `⟨ε_r^m⟩/ε^m ∼ (L/r)^{m(m−1)μ/2}` (6.322) and refined
similarity, `D_n ∼ ⟨ε_r^{n/3}⟩r^{n/3}` scales as `r^{ζ_n}` with
`ζ_n = n/3 − (n/3)(n/3 − 1)μ/2 = (n/3)[1 − μ(n − 3)/6]` (6.323); hence `ζ₂ = 2/3 + μ/9` (6.324),
and the inertial spectrum `E ∼ κ^{−p}` has `p = 1 + ζ₂ = 5/3 + μ/9` (6.325). -/
theorem intermittency_exponents (n μ : ℝ) :
    n / 3 - n / 3 * (n / 3 - 1) * μ / 2 = n / 3 * (1 - μ * (n - 3) / 6) ∧
      2 / 3 * (1 - μ * (2 - 3) / 6) = 2 / 3 + μ / 9 ∧
      1 + (2 / 3 + μ / 9) = 5 / 3 + μ / 9 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Eqs. (6.326)–(6.330): the moments of `ε_r` give `−S ∼ (L/r)^{3μ/8}` (6.328, `m = 3/2`) and
`K ∼ (L/r)^μ` (6.329, `m = 2`), whence `−S ∼ K^{3/8}` (6.330) irrespective of `μ`. -/
theorem skewness_flatness (x μ : ℝ) (hx : 0 < x) :
    (3 / 2 : ℝ) * (3 / 2 - 1) * μ / 2 = 3 * μ / 8 ∧ (2 : ℝ) * (2 - 1) * μ / 2 = μ ∧
      (x ^ μ) ^ ((3 : ℝ) / 8) = x ^ (3 * μ / 8) := by
  refine ⟨by ring, by ring, ?_⟩
  rw [← Real.rpow_mul hx.le]
  congr 1
  ring

/-- Eqs. (6.331)–(6.332) (Exercise 6.37): if `φ ≡ ln(ε_r/ε_ref)` is normal with mean `μ_φ` and
variance `σ²`, then `⟨ε_rⁿ⟩ = ε_refⁿ exp(n⟨φ⟩ + ½n²σ²)`. -/
theorem lognormal_dissipation_moment (εref μ σ n : ℝ) (href : 0 < εref) (hσ : 0 < σ) :
    ∫ x, (εref * exp x) ^ n * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2))
      = εref ^ n * exp (n * μ + 1 / 2 * n ^ 2 * σ ^ 2) := by
  have e : (fun x => (εref * exp x) ^ n
      * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2)))
      = fun x => εref ^ n * (exp x ^ n
        * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2))) := by
    funext x
    rw [Real.mul_rpow href.le (exp_pos x).le]
    ring
  rw [e, integral_mul_left, Ch03.lognormal_moment μ σ hσ n]

/-- Eq. (6.333): the normalized moments of the log-normal `ε_r`,
`⟨ε_rⁿ⟩/⟨ε_r⟩ⁿ = exp[½σ²n(n − 1)]`. -/
theorem lognormal_ratio (εref μ σ2 n : ℝ) (href : 0 < εref) :
    εref ^ n * exp (n * μ + 1 / 2 * n ^ 2 * σ2) / (εref * exp (μ + 1 / 2 * σ2)) ^ n
      = exp (1 / 2 * σ2 * n * (n - 1)) := by
  rw [Real.mul_rpow href.le (exp_pos _).le, ← Real.exp_mul]
  have hn : εref ^ n ≠ 0 := (Real.rpow_pos_of_pos href _).ne'
  rw [mul_div_mul_left _ _ hn, ← Real.exp_sub]
  congr 1
  ring

/-- Eqs. (6.334)–(6.336): if `⟨ε_r²⟩/⟨ε_r⟩² = A(L/r)^μ` then (6.333 with `n = 2`)
`σ² = ln A + μ ln(L/r)` (6.335), and `⟨ε_rⁿ⟩/⟨ε_r⟩ⁿ = A^{n(n−1)/2}(L/r)^{μn(n−1)/2}` (6.336). -/
theorem lognormal_sigma (A x μ σ2 n : ℝ) (hA : 0 < A) (hx : 0 < x)
    (h : exp (1 / 2 * σ2 * 2 * (2 - 1)) = A * x ^ μ) :
    σ2 = Real.log A + μ * Real.log x ∧
      exp (1 / 2 * σ2 * n * (n - 1)) = A ^ (n * (n - 1) / 2) * x ^ (μ * n * (n - 1) / 2) := by
  have hσ : σ2 = Real.log A + μ * Real.log x := by
    have h' : exp σ2 = A * x ^ μ := by
      rw [← h]
      congr 1
      ring
    have := congrArg Real.log h'
    rw [Real.log_exp, Real.log_mul hA.ne' (Real.rpow_pos_of_pos hx _).ne',
      Real.log_rpow hx] at this
    exact this
  refine ⟨hσ, ?_⟩
  rw [hσ, Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hx, ← Real.exp_add]
  congr 1
  ring

end PopeTF.Ch06
