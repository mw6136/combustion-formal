import PopeTF.Fields

/-!
# Wall flows (Pope, Chapter 7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The basic relations of Chapter 7 for channel flow, pipe flow and boundary layers (laminar
solutions, wall units, the log law, friction factors, mixing lengths and van Driest damping),
the Reynolds-stress budgets of wall flows, and the energy of a proper orthogonal decomposition.
The pointwise identities behind the Reynolds-stress budgets are stated for a `FieldCalculus`; at
a wall the point is an evaluation homomorphism (`wall_dissipation`).

## Main results

Channel flow:

* `channel_stress` — the total shear stress is linear, `τ(y) = τw(1 − y/δ)`, with
  `−dpw/dx = τw/δ`, Eqs. (7.10)–(7.13).
* `laminarChannel`, `laminar_channel_ode`, `laminar_channel_bulk`, `laminar_channel_friction`,
  `laminar_channel_friction_velocity` — laminar channel flow: the profile, `Ū = (2/3)U₀`,
  `c_f = 16/(3Re)`, `C_f = 12/Re` and `(uτ/U₀)² = 8/(3Re)`, Exercise 7.1,
  Eqs. (7.16)–(7.20), and Exercise 7.2, Eq. (7.23).
* `cf_friction_velocity`, `wall_units` — `c_f = 2(uτ/U₀)²` with `uτ = (τw/ρ)^{1/2}`,
  `Reτ = uτδ/ν = δ/δν` and `y⁺ = y/δν = uτy/ν`, Exercise 7.2, Eqs. (7.21)–(7.22), and
  Eqs. (7.25)–(7.28).
* `log_law` — `du⁺/dy⁺ = 1/(κy⁺)` integrates to `u⁺ = κ⁻¹ ln y⁺ + B`, Eqs. (7.42)–(7.43).
* `centerline_log` — the log law and the velocity-defect law together give
  `U₀/uτ = κ⁻¹ ln(δ/δν) + B + B₁ = κ⁻¹ ln[Re₀(U₀/uτ)⁻¹] + B + B₁`, Eqs. (7.50), (7.53)–(7.55).
* `integral_neg_log_unit`, `centerline_defect` — the defect law gives `(U₀ − U₀,log)/uτ = B₁` on
  the centerline, and with `B₁ = 0` the bulk velocity `(U₀ − Ū)/uτ ≈ 1/κ ≈ 2.4`,
  Eqs. (7.51)–(7.52).
* `near_wall_stresses` — `⟨uv⟩ = ⟨b₁c₂⟩y³ + …` from the wall Taylor series,
  Eqs. (7.56)–(7.63).
* `mixing_length_log` — `ℓm = κy` in the log-law region, Eqs. (7.79), (7.86)–(7.90).
* `vanDriest_slope`, `vanDriest_near_wall` — `du⁺/dy⁺ = 2/(1 + [1 + 4ℓm⁺²]^{1/2})`, and the
  van Driest mixing length behaves as `ℓm⁺ ≈ (κ/A⁺) y⁺²` near the wall, Eqs. (7.140)–(7.147).

Pipe flow:

* `pipe_wall_stress`, `pipe_friction_factor` — `−dpw/dx = 2τw/R` and `f = 8(uτ/Ū)²`,
  Eqs. (7.97), (7.99)–(7.104).
* `hagenPoiseuille`, `hagen_poiseuille_ode`, `hagen_poiseuille_bulk`, `laminar_pipe_friction` —
  the Hagen–Poiseuille profile, with `f = 64/Re`, Exercise 7.13, Eq. (7.105).
* `pipe_powerLaw_bulk` — `Ū/U₀ = 2/((1 + α)(2 + α))` for the power-law profile,
  Eqs. (7.171)–(7.172).

Boundary layers:

* `powerLaw_thicknesses` — for `U/U₀ = (y/δ)^{1/n}`, `δ*/δ = 1/(n + 1)`,
  `θ/δ = n/((n + 1)(n + 2))`, `H = 1 + 2/n`, Exercise 7.22, Eqs. (7.173)–(7.176).
* `coles_wake` — Coles's wake function gives `U₀/uτ = κ⁻¹ ln(δ/δν) + B + 2Π/κ` at the edge of
  the layer, Eqs. (7.148)–(7.149), (7.151).
* `coles_defect_law` — the law of the wake as a velocity-defect law,
  `(U₀ − ⟨U⟩)/uτ = κ⁻¹{−ln(y/δ) + Π[2 − w(y/δ)]}`, Eq. (7.150).

Reynolds-stress budgets:

* `production_simple_shear` — in simple shear `½Pᵢᵢ = P`, `P₁₁ = 2P`, `P₂₂ = P₃₃ = 0`,
  Eqs. (7.182), (7.184)–(7.185).
* `pressure_strain_split` — `Πᵢⱼ = Rᵢⱼ − ∂T⁽ᵖ⁾ₖᵢⱼ/∂xₖ` pointwise, Eqs. (7.180), (7.186),
  (7.192)–(7.193).
* `pressure_strain_traceless` — `Rᵢᵢ = 0` for solenoidal `u`.
* `viscous_split` — `ν(uᵢ∇²uⱼ + uⱼ∇²uᵢ) = −2ν(∂uᵢ/∂xₖ)(∂uⱼ/∂xₖ) + ν∇²(uᵢuⱼ)` pointwise,
  Eq. (7.191).
* `wall_dissipation` — at a wall `εᵢⱼ = ν ∂²⟨uᵢuⱼ⟩/∂y²`, Exercise 7.30, Eq. (7.200).

Proper orthogonal decomposition (POD):

* `pod_energy` — for a finite expansion `u = Σ aₙφₙ` in functions orthonormal on `[0, L]` the
  energy `(1/L)∫₀ᴸ ½u² dx` is `Σ ½aₙ²`, Eqs. (7.203)–(7.204), (7.207)–(7.209).
* `fourierMode`, `fourierMode_orthonormal` — the Fourier modes on `[0, L]`, with the factor `√2`
  that the printed Eq. (7.206) lacks (see the corrigendum in the README), are orthonormal,
  Eqs. (7.204), (7.206).
-/

noncomputable section

namespace PopeTF.Ch07

open Real MeasureTheory

/-! ### Channel flow -/

/-- Eqs. (7.10)–(7.13): with the mean momentum balance `dτ/dy = dpw/dx` (a constant `c`) and
the symmetry condition `τ(δ) = 0`, the total shear stress is `τ(y) = τw(1 − y/δ)` with
`τw = τ(0) = −δ dpw/dx` (7.12). -/
theorem channel_stress (τ : ℝ → ℝ) (c δ : ℝ) (hδ : δ ≠ 0) (hτ : ∀ y, HasDerivAt τ c y)
    (hsym : τ δ = 0) (y : ℝ) : τ y = τ 0 * (1 - y / δ) ∧ τ 0 = -δ * c := by
  have hlin : ∀ y, τ y = τ 0 + c * y := by
    intro y
    have hd : ∀ x, HasDerivAt (fun x => τ x - c * x) 0 x := by
      intro x
      have h := (hτ x).sub ((hasDerivAt_id' x).const_mul c)
      refine h.congr_deriv ?_
      ring
    have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) y 0
    simp only [mul_zero, sub_zero] at hconst
    linarith
  have h0 : τ 0 = -δ * c := by
    have h := hlin δ
    rw [hsym] at h
    linarith
  refine ⟨?_, h0⟩
  rw [hlin y, h0]
  field_ring

/-- The laminar channel profile, Exercise 7.1, Eq. (7.16):
`U = (τwδ/(2ρν))(y/δ)(2 − y/δ)`. -/
noncomputable def laminarChannel (τw δ ρ ν y : ℝ) : ℝ :=
  τw * δ / (2 * ρ * ν) * (y / δ) * (2 - y / δ)

/-- Eq. (7.16) solves `ρν d²U/dy² = dpw/dx = −τw/δ` with `U(0) = 0`; its slope is
`dU/dy = (τw/(ρν))(1 − y/δ)`, which vanishes on the centerline and gives `ρν dU/dy(0) = τw`. -/
theorem laminar_channel_ode (τw δ ρ ν y : ℝ) (hδ : δ ≠ 0) (hρ : ρ ≠ 0) (hν : ν ≠ 0) :
    HasDerivAt (laminarChannel τw δ ρ ν) (τw / (ρ * ν) * (1 - y / δ)) y ∧
      HasDerivAt (fun y => τw / (ρ * ν) * (1 - y / δ)) (-(τw / δ) / (ρ * ν)) y ∧
      laminarChannel τw δ ρ ν 0 = 0 := by
  refine ⟨?_, ?_, by simp [laminarChannel]⟩
  · have h := (((hasDerivAt_id' y).div_const δ).const_mul (τw * δ / (2 * ρ * ν))).mul
      ((hasDerivAt_const y (2 : ℝ)).sub ((hasDerivAt_id' y).div_const δ))
    refine h.congr_deriv ?_
    field_ring
  · have h := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).div_const δ)).const_mul
      (τw / (ρ * ν))
    refine h.congr_deriv ?_
    field_ring

/-- Eq. (7.17): the centerline velocity is `U₀ = τwδ/(2ρν)` and the bulk velocity is
`Ū = (2/3)U₀` (the average over `0 ≤ y ≤ δ`). -/
theorem laminar_channel_bulk (τw δ ρ ν : ℝ) (hδ : 0 < δ) (hρ : ρ ≠ 0) (hν : ν ≠ 0) :
    laminarChannel τw δ ρ ν δ = τw * δ / (2 * ρ * ν) ∧
      1 / δ * (∫ y in (0 : ℝ)..δ, laminarChannel τw δ ρ ν y)
        = 2 / 3 * (τw * δ / (2 * ρ * ν)) := by
  have hδ' := hδ.ne'
  constructor
  · simp only [laminarChannel]
    field_ring
  · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt
        (fun y => τw * δ / (2 * ρ * ν) * (y ^ 2 / δ - y ^ 3 / (3 * δ ^ 2)))
        (laminarChannel τw δ ρ ν y) y := by
      intro y _
      have h := ((((hasDerivAt_id' y).pow 2).div_const δ).sub
        (((hasDerivAt_id' y).pow 3).div_const (3 * δ ^ 2))).const_mul (τw * δ / (2 * ρ * ν))
      refine h.congr_deriv ?_
      simp only [laminarChannel]
      field_ring
    have hc : Continuous fun y => laminarChannel τw δ ρ ν y := by
      simp only [laminarChannel]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_ring

/-- Eqs. (7.14)–(7.20): for laminar channel flow, with `U₀ = τwδ/(2ρν)`, `Ū = (2/3)U₀`,
`Re₀ = U₀δ/ν` and `Re = 2δŪ/ν = (4/3)Re₀` (7.18): `c_f = τw/(½ρU₀²) = 4/Re₀ = 16/(3Re)` (7.19)
and `C_f = τw/(½ρŪ²) = 9/Re₀ = 12/Re` (7.20). -/
theorem laminar_channel_friction (τw δ ρ ν U0 Ub : ℝ) (hτ : τw ≠ 0) (hδ : δ ≠ 0) (hρ : ρ ≠ 0)
    (hν : ν ≠ 0) (hU0 : U0 = τw * δ / (2 * ρ * ν)) (hUb : Ub = 2 / 3 * U0) :
    2 * δ * Ub / ν = 4 / 3 * (U0 * δ / ν) ∧
      τw / (1 / 2 * ρ * U0 ^ 2) = 4 / (U0 * δ / ν) ∧
      4 / (U0 * δ / ν) = 16 / (3 * (2 * δ * Ub / ν)) ∧
      τw / (1 / 2 * ρ * Ub ^ 2) = 9 / (U0 * δ / ν) ∧
      9 / (U0 * δ / ν) = 12 / (2 * δ * Ub / ν) := by
  subst hUb
  subst hU0
  refine ⟨by field_ring, by field_ring, by field_ring, by field_ring, by field_ring⟩

/-- Eq. (7.23): in laminar channel flow `(uτ/U₀)² = 2/Re₀ = 8/(3Re)`. -/
theorem laminar_channel_friction_velocity (τw δ ρ ν : ℝ) (hτ : τw ≠ 0) (hδ : δ ≠ 0)
    (hρ : ρ ≠ 0) :
    (τw / ρ) / (τw * δ / (2 * ρ * ν)) ^ 2 = 2 / (τw * δ / (2 * ρ * ν) * δ / ν) ∧
      2 / (τw * δ / (2 * ρ * ν) * δ / ν)
        = 8 / (3 * (2 * δ * (2 / 3 * (τw * δ / (2 * ρ * ν))) / ν)) := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eqs. (7.21)–(7.22): `c_f = τw/(½ρU₀²) = 2(uτ/U₀)²` with `uτ = (τw/ρ)^{1/2}`. -/
theorem cf_friction_velocity (τw ρ U0 : ℝ) (hτ : 0 ≤ τw) (hρ : 0 < ρ) (hU : U0 ≠ 0) :
    τw / (1 / 2 * ρ * U0 ^ 2) = 2 * (Real.sqrt (τw / ρ) / U0) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (div_nonneg hτ hρ.le)]
  have := hρ.ne'
  field_ring

/-- Eqs. (7.25)–(7.28): with `uτ = (τw/ρ)^{1/2}` and `δν = ν/uτ`, the friction Reynolds number
is `Reτ = uτδ/ν = δ/δν`, `y⁺ = y/δν = uτy/ν`, and `τw = ρuτ² = ρν uτ/δν`. -/
theorem wall_units (uτ ν δ y ρ : ℝ) (hν : ν ≠ 0) :
    uτ * δ / ν = δ / (ν / uτ) ∧ y / (ν / uτ) = uτ * y / ν ∧
      ρ * uτ ^ 2 = ρ * ν * uτ / (ν / uτ) := by
  refine ⟨by field_ring, by field_ring, by field_ring⟩

/-- Eqs. (7.42)–(7.43): `du⁺/dy⁺ = 1/(κy⁺)` integrates to the log law `u⁺ = κ⁻¹ ln y⁺ + B`. -/
theorem log_law (κ B yp : ℝ) (hy : 0 < yp) :
    HasDerivAt (fun y => 1 / κ * Real.log y + B) (1 / (κ * yp)) yp := by
  have h := ((Real.hasDerivAt_log hy.ne').const_mul (1 / κ)).add_const B
  refine h.congr_deriv ?_
  field_ring

/-- Eqs. (7.50), (7.53)–(7.55): adding the log law `⟨U⟩/uτ = κ⁻¹ ln(y/δν) + B` (7.53) (in inner
variables) and the velocity-defect law `(U₀ − ⟨U⟩)/uτ = −κ⁻¹ ln(y/δ) + B₁` (7.50), (7.54) (in
outer variables) in the overlap region eliminates `y`: `U₀/uτ = κ⁻¹ ln(δ/δν) + B + B₁`; with
`δν = ν/uτ` and `Re₀ = U₀δ/ν`, `δ/δν = Re₀(U₀/uτ)⁻¹`, which gives the second form of (7.55). -/
theorem centerline_log (κ B B1 y δ δν ν uτ U0 : ℝ) (hy : 0 < y) (hδ : 0 < δ) (hν : 0 < δν)
    (hδν : δν = ν / uτ) (hν0 : ν ≠ 0) (hU : U0 ≠ 0) :
    (1 / κ * Real.log (y / δν) + B) + (-(1 / κ) * Real.log (y / δ) + B1)
        = 1 / κ * Real.log (δ / δν) + B + B1 ∧
      δ / δν = U0 * δ / ν * (U0 / uτ)⁻¹ := by
  constructor
  · rw [Real.log_div hy.ne' hν.ne', Real.log_div hy.ne' hδ.ne', Real.log_div hδ.ne' hν.ne']
    ring
  · rw [hδν]
    field_ring

/-- `∫₀¹ (−ln η) dη = 1`: the integrand is the derivative of the continuous function
`η − η ln η`, and it is nonnegative on `(0, 1)`, hence integrable. -/
theorem integral_neg_log_unit : ∫ η in (0 : ℝ)..1, -Real.log η = 1 := by
  have hc : Continuous fun η : ℝ => η - η * Real.log η :=
    continuous_id'.sub Real.continuous_mul_log
  have hderiv : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun η : ℝ => η - η * Real.log η) (-Real.log η) η := by
    intro η hη
    have hη0 : η ≠ 0 := hη.1.ne'
    have h := (hasDerivAt_id' η).sub ((hasDerivAt_id' η).mul (Real.hasDerivAt_log hη0))
    refine h.congr_deriv ?_
    field_ring
  have hint : IntervalIntegrable (fun η : ℝ => -Real.log η) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn hderiv
        fun η hη => neg_nonneg.mpr (Real.log_nonpos hη.1.le hη.2.le))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hderiv
    hint]
  norm_num

/-- Eqs. (7.51)–(7.52): at `y = δ` the defect law (7.50) gives `(U₀ − U₀,log)/uτ = B₁` (7.51),
where `U₀,log` is the centerline value of the extrapolated log law; and, approximating the profile
by the defect law with `B₁ = 0` over the whole channel, the bulk velocity satisfies
`(U₀ − Ū)/uτ ≈ (1/δ)∫₀^δ −κ⁻¹ ln(y/δ) dy = 1/κ` (7.52), with `2.4 < 1/κ < 2.45` for `κ = 0.41`. -/
theorem centerline_defect (κ B1 δ : ℝ) (hδ : 0 < δ) :
    -(1 / κ) * Real.log (δ / δ) + B1 = B1 ∧
      1 / δ * ∫ y in (0 : ℝ)..δ, -(1 / κ) * Real.log (y / δ) = 1 / κ ∧
      2.4 < 1 / (0.41 : ℝ) ∧ 1 / (0.41 : ℝ) < 2.45 := by
  have h0 : ∫ y in (0 : ℝ)..δ, -Real.log (y / δ) = δ := by
    have h := intervalIntegral.integral_comp_div (fun η : ℝ => -Real.log η) hδ.ne'
      (a := 0) (b := δ)
    simp only [zero_div, div_self hδ.ne', integral_neg_log_unit, smul_eq_mul, mul_one] at h
    exact h
  have e : ∀ y : ℝ, -(1 / κ) * Real.log (y / δ) = 1 / κ * -Real.log (y / δ) := fun y => by ring
  refine ⟨by rw [div_self hδ.ne', Real.log_one]; ring, ?_, by norm_num, by norm_num⟩
  simp only [e]
  rw [intervalIntegral.integral_const_mul, h0, mul_comm (1 / κ) δ, ← mul_assoc,
    one_div_mul_cancel hδ.ne', one_mul]

/-- Eqs. (7.56)–(7.63): with the wall Taylor series `u = b₁y + c₁y²`, `v = c₂y² + d₂y³`
(no slip and continuity force `a = 0`, `b₂ = 0`, Eq. (7.59)), the products are
`uv = b₁c₂y³ + …` and `v² = c₂²y⁴ + …` (the remainders are shown exactly). -/
theorem near_wall_stresses (b1 c1 c2 d2 y : ℝ) :
    (b1 * y + c1 * y ^ 2) * (c2 * y ^ 2 + d2 * y ^ 3)
      = b1 * c2 * y ^ 3 + (b1 * d2 + c1 * c2) * y ^ 4 + c1 * d2 * y ^ 5 ∧
    (c2 * y ^ 2 + d2 * y ^ 3) ^ 2 = c2 ^ 2 * y ^ 4 + (2 * c2 * d2 + d2 ^ 2 * y) * y ^ 5 ∧
    (b1 * y + c1 * y ^ 2) ^ 2 = b1 ^ 2 * y ^ 2 + (2 * b1 * c1 + c1 ^ 2 * y) * y ^ 3 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Eqs. (7.79), (7.86)–(7.90): in the log-law region `−⟨uv⟩ = uτ²` and `dU/dy = uτ/(κy)`, so
the turbulent viscosity is `νT = −⟨uv⟩/(dU/dy) = κyuτ`, and with the velocity scale
`u* = |⟨uv⟩|^{1/2} = uτ` (7.88) the mixing length is `ℓm = νT/u* = κy` (7.90). -/
theorem mixing_length_log (uτ κ y : ℝ) (hu : 0 < uτ) :
    uτ ^ 2 / (uτ / (κ * y)) = κ * y * uτ ∧
      κ * y * uτ / Real.sqrt |(-uτ ^ 2)| = κ * y := by
  have hu' := hu.ne'
  constructor
  · field_ring
  · rw [abs_neg, abs_of_pos (pow_pos hu 2), Real.sqrt_sq hu.le]
    field_ring

/-- Eqs. (7.140)–(7.144): with `τ⁺ = du⁺/dy⁺ + ℓm⁺²(du⁺/dy⁺)² = 1`, the velocity gradient is
`du⁺/dy⁺ = 2/(1 + [1 + 4ℓm⁺²]^{1/2})`. -/
theorem vanDriest_slope (lm : ℝ) :
    2 / (1 + Real.sqrt (1 + 4 * lm ^ 2))
      + lm ^ 2 * (2 / (1 + Real.sqrt (1 + 4 * lm ^ 2))) ^ 2 = 1 := by
  have hsq : Real.sqrt (1 + 4 * lm ^ 2) ^ 2 = 1 + 4 * lm ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 1 + Real.sqrt (1 + 4 * lm ^ 2) ≠ 0 := by positivity
  have hg : 2 / (1 + Real.sqrt (1 + 4 * lm ^ 2)) * (1 + Real.sqrt (1 + 4 * lm ^ 2)) = 2 := by
    field_simp
  linear_combination
    (2 / (1 + Real.sqrt (1 + 4 * lm ^ 2)) * Real.sqrt (1 + 4 * lm ^ 2) + 2
      - 2 / (1 + Real.sqrt (1 + 4 * lm ^ 2))) / 4 * hg
    - (2 / (1 + Real.sqrt (1 + 4 * lm ^ 2))) ^ 2 / 4 * hsq

/-- Eq. (7.145): the van Driest mixing length `ℓm⁺ = κy⁺[1 − exp(−y⁺/A⁺)]`. -/
noncomputable def vanDriest (κ Ap yp : ℝ) : ℝ := κ * yp * (1 - Real.exp (-yp / Ap))

/-- Eqs. (7.146)–(7.147): near the wall the van Driest mixing length behaves as
`ℓm⁺ ≈ (κ/A⁺) y⁺²`: indeed `ℓm⁺/y⁺² → κ/A⁺` as `y⁺ → 0`. -/
theorem vanDriest_near_wall (κ Ap : ℝ) :
    Filter.Tendsto (fun yp => vanDriest κ Ap yp / yp ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (κ / Ap)) := by
  have hd : HasDerivAt (fun yp => 1 - Real.exp (-yp / Ap)) (1 / Ap) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id' (0 : ℝ)).neg.div_const Ap).exp)
    refine h.congr_deriv ?_
    simp only [neg_zero, zero_div, Real.exp_zero]
    ring
  have h2 := hd.tendsto_slope_zero.const_mul κ
  rw [show κ * (1 / Ap) = κ / Ap by ring] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with yp hyp
  have hy : yp ≠ 0 := Set.mem_compl_singleton_iff.mp hyp
  simp only [smul_eq_mul, zero_add, neg_zero, zero_div, Real.exp_zero, sub_self, sub_zero]
  simp only [vanDriest]
  field_ring

/-! ### Pipe flow -/

/-- Eqs. (7.99)–(7.102): the force balance on a cylinder of radius `r` gives
`τ(r) = ½ r dpw/dx` (7.100); with `τw = −τ(R)` (7.102) this is `−dpw/dx = 2τw/R` (7.101). -/
theorem pipe_wall_stress (R dpdx : ℝ) (hR : R ≠ 0) :
    -dpdx = 2 * (-(1 / 2 * R * dpdx)) / R := by
  field_ring

/-- Eqs. (7.97), (7.103)–(7.104): with `Δp/L = −dpw/dx = 2τw/R` and `D = 2R`, the friction
factor `f = ΔpD/(½ρŪ²L)` equals `8τw/(ρŪ²) = 8(uτ/Ū)²`, i.e. `uτ/Ū = (f/8)^{1/2}`. -/
theorem pipe_friction_factor (τw R ρ Ub : ℝ) (hτ : 0 ≤ τw) (hR : R ≠ 0) (hρ : 0 < ρ)
    (hU : 0 < Ub) :
    (2 * τw / R) * (2 * R) / (1 / 2 * ρ * Ub ^ 2) = 8 * (Real.sqrt (τw / ρ) / Ub) ^ 2 ∧
      Real.sqrt (τw / ρ) / Ub = Real.sqrt ((8 * (Real.sqrt (τw / ρ) / Ub) ^ 2) / 8) := by
  have hρ' := hρ.ne'
  have hU' := hU.ne'
  constructor
  · rw [div_pow, Real.sq_sqrt (div_nonneg hτ hρ.le)]
    field_ring
  · rw [show (8 * (Real.sqrt (τw / ρ) / Ub) ^ 2) / 8 = (Real.sqrt (τw / ρ) / Ub) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hU.le)]

/-- The Hagen–Poiseuille profile `U = U₀(1 − r²/R²)`. -/
noncomputable def hagenPoiseuille (U0 R r : ℝ) : ℝ := U0 * (1 - r ^ 2 / R ^ 2)

/-- The Hagen–Poiseuille profile solves the laminar momentum balance
`(μ/r) d/dr(r dU/dr) = dpw/dx` with `dpw/dx = −4μU₀/R²`: `r dU/dr = −2U₀r²/R²` and
`d/dr(r dU/dr) = r(−4U₀/R²)`. -/
theorem hagen_poiseuille_ode (U0 R r : ℝ) (hR : R ≠ 0) :
    HasDerivAt (hagenPoiseuille U0 R) (-2 * U0 * r / R ^ 2) r ∧
      HasDerivAt (fun r => r * (-2 * U0 * r / R ^ 2)) (r * (-4 * U0 / R ^ 2)) r := by
  constructor
  · have h := ((hasDerivAt_const r (1 : ℝ)).sub
      (((hasDerivAt_id' r).pow 2).div_const (R ^ 2))).const_mul U0
    refine h.congr_deriv ?_
    field_ring
  · have h := (hasDerivAt_id' r).mul
      (((hasDerivAt_id' r).const_mul (-2 * U0)).div_const (R ^ 2))
    refine h.congr_deriv ?_
    field_ring

/-- The bulk velocity of the Hagen–Poiseuille profile: `(2/R²)∫₀ᴿ U r dr = U₀/2`. -/
theorem hagen_poiseuille_bulk (U0 R : ℝ) (hR : R ≠ 0) :
    2 / R ^ 2 * (∫ r in (0 : ℝ)..R, hagenPoiseuille U0 R r * r) = U0 / 2 := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun r => U0 * (r ^ 2 / 2 - r ^ 4 / (4 * R ^ 2))) (hagenPoiseuille U0 R r * r) r := by
    intro r _
    have h := ((((hasDerivAt_id' r).pow 2).div_const 2).sub
      (((hasDerivAt_id' r).pow 4).div_const (4 * R ^ 2))).const_mul U0
    refine h.congr_deriv ?_
    simp only [hagenPoiseuille]
    field_ring
  have hc : Continuous fun r => hagenPoiseuille U0 R r * r := by
    simp only [hagenPoiseuille]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  field_ring

/-- Exercise 7.13, Eq. (7.105): for Hagen–Poiseuille flow, with `Ū = U₀/2`, the wall stress
`τw = −μ dU/dr(R) = 2μU₀/R`, `D = 2R` and `ν = μ/ρ`, the friction factor
`f = 8τw/(ρŪ²)` equals `64/Re` with `Re = ŪD/ν`. -/
theorem laminar_pipe_friction (U0 R μ ρ : ℝ) (hU : U0 ≠ 0) (hR : R ≠ 0)
    (hρ : ρ ≠ 0) :
    -μ * (-2 * U0 * R / R ^ 2) = 2 * μ * U0 / R ∧
      8 * (2 * μ * U0 / R) / (ρ * (U0 / 2) ^ 2) = 64 / ((U0 / 2) * (2 * R) / (μ / ρ)) := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eqs. (7.171)–(7.172): for the power-law pipe profile `U/U₀ = (1 − r/R)^α`, the bulk velocity
`Ū = (2/R²)∫₀ᴿ U r dr` is `Ū/U₀ = 2/((1 + α)(2 + α))`; with `t = 1 − r/R` this is
`2∫₀¹ t^α(1 − t) dt`. -/
theorem pipe_powerLaw_bulk (α : ℝ) (hα : 0 ≤ α) :
    2 * (∫ t in (0 : ℝ)..1, t ^ α * (1 - t)) = 2 / ((1 + α) * (2 + α)) := by
  have h1 : (1 : ℝ) + α ≠ 0 := by positivity
  have h2 : (2 : ℝ) + α ≠ 0 := by positivity
  have h1' : α + 1 ≠ 0 := by positivity
  have h2' : α + 1 + 1 ≠ 0 := by positivity
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => t ^ (α + 1) / (α + 1) - t ^ (α + 1 + 1) / (α + 1 + 1)) (t ^ α * (1 - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ha : HasDerivAt (fun t => t ^ (α + 1)) ((α + 1) * t ^ α) t := by
      have := Real.hasDerivAt_rpow_const (x := t) (p := α + 1) (Or.inr (by linarith))
      simpa using this
    have hb : HasDerivAt (fun t => t ^ (α + 1 + 1)) ((α + 1 + 1) * t ^ (α + 1)) t := by
      have := Real.hasDerivAt_rpow_const (x := t) (p := α + 1 + 1) (Or.inr (by linarith))
      simpa using this
    have h := (ha.div_const (α + 1)).sub (hb.div_const (α + 1 + 1))
    refine h.congr_deriv ?_
    rw [Real.rpow_add_one' ht.1 h1']
    field_ring
  have hc : Continuous fun t : ℝ => t ^ α * (1 - t) := by
    have : Continuous fun t : ℝ => t ^ α :=
      continuous_id.rpow_const (fun _ => Or.inr hα)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [Real.one_rpow, Real.zero_rpow h1', Real.zero_rpow h2']
  field_ring

/-! ### Boundary layers -/

/-- Exercise 7.22, Eqs. (7.173)–(7.176): for the power-law profile `U/U₀ = (y/δ)^{1/n}`, the
displacement thickness `δ* = ∫₀^δ (1 − U/U₀) dy = δ/(n + 1)`, the momentum thickness
`θ = ∫₀^δ (U/U₀)(1 − U/U₀) dy = δn/((n + 1)(n + 2))`, and the shape factor
`H = δ*/θ = 1 + 2/n` (here with `δ = 1`). -/
theorem powerLaw_thicknesses (n : ℝ) (hn : 0 < n) :
    (∫ η in (0 : ℝ)..1, (1 - η ^ (1 / n))) = 1 / (n + 1) ∧
      (∫ η in (0 : ℝ)..1, (η ^ (1 / n) - η ^ (2 / n))) = n / ((n + 1) * (n + 2)) ∧
      (1 / (n + 1)) / (n / ((n + 1) * (n + 2))) = 1 + 2 / n := by
  have hn' := hn.ne'
  have hp1 : (0 : ℝ) < 1 / n := by positivity
  have hp2 : (0 : ℝ) < 2 / n := by positivity
  have hA : n + 1 ≠ 0 := by positivity
  have hB : n + 2 ≠ 0 := by positivity
  have hA' : 1 + n ≠ 0 := by positivity
  have hB' : 2 + n ≠ 0 := by positivity
  have i1 : IntervalIntegrable (fun η : ℝ => η ^ (1 / n)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun η : ℝ => η ^ (2 / n)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have r1 : (∫ η in (0 : ℝ)..1, η ^ (1 / n)) = n / (n + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hz : (1 : ℝ) / n + 1 ≠ 0 := by positivity
    simp only [Real.one_rpow, Real.zero_rpow hz, sub_zero]
    rw [div_add_one hn', one_div_div, add_comm]
  have r2 : (∫ η in (0 : ℝ)..1, η ^ (2 / n)) = n / (n + 2) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hz : (2 : ℝ) / n + 1 ≠ 0 := by positivity
    simp only [Real.one_rpow, Real.zero_rpow hz, sub_zero]
    rw [div_add_one hn', one_div_div, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_sub intervalIntegrable_const i1, r1,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, mul_one]
    field_ring
  · rw [intervalIntegral.integral_sub i1 i2, r1, r2]
    field_ring
  · field_ring

/-- Eqs. (7.148)–(7.149), (7.151): Coles's wake function `w(η) = 2 sin²(πη/2)` has `w(0) = 0`
and `w(1) = 2`, so at the edge of the boundary layer the law of the wake gives
`U₀/uτ = κ⁻¹ ln(δ/δν) + B + 2Π/κ` (here `Pw` is the wake strength `Π`). -/
theorem coles_wake (κ B Pw lnδ : ℝ) :
    2 * Real.sin (π * 0 / 2) ^ 2 = 0 ∧ 2 * Real.sin (π * 1 / 2) ^ 2 = 2 ∧
      1 / κ * lnδ + B + Pw / κ * (2 * Real.sin (π * 1 / 2) ^ 2)
        = 1 / κ * lnδ + B + 2 * Pw / κ := by
  have h1 : Real.sin (π * 1 / 2) = 1 := by
    rw [mul_one]
    exact Real.sin_pi_div_two
  refine ⟨by simp, by rw [h1]; norm_num, by rw [h1]; ring⟩

/-- Eq. (7.150): with the log law for `f_w`, the law of the wake (7.148) reads
`⟨U⟩/uτ = κ⁻¹ ln(y/δν) + B + (Π/κ)w(y/δ)`; imposing `⟨U⟩(δ) = U₀`, with the normalization
`w(1) = 2`, gives the velocity-defect form `(U₀ − ⟨U⟩)/uτ = κ⁻¹{−ln(y/δ) + Π[2 − w(y/δ)]}`
(here `Pw` is the wake strength `Π`). -/
theorem coles_defect_law (κ B Pw δ δν uτ U0 y : ℝ) (w U : ℝ → ℝ) (hw1 : w 1 = 2)
    (hU : ∀ s, 0 < s → U s / uτ = 1 / κ * Real.log (s / δν) + B + Pw / κ * w (s / δ))
    (hU0 : U δ = U0) (hδ : 0 < δ) (hν : 0 < δν) (hy : 0 < y) :
    (U0 - U y) / uτ = 1 / κ * (-Real.log (y / δ) + Pw * (2 - w (y / δ))) := by
  have h1 := hU δ hδ
  rw [hU0, div_self hδ.ne', hw1] at h1
  rw [sub_div, h1, hU y hy, Real.log_div hδ.ne' hν.ne', Real.log_div hy.ne' hν.ne',
    Real.log_div hy.ne' hδ.ne']
  ring

/-! ### Reynolds-stress budgets -/

/-- The production tensor `Pᵢⱼ = −⟨uᵢuₖ⟩∂Uⱼ/∂xₖ − ⟨uⱼuₖ⟩∂Uᵢ/∂xₖ` (Eq. (7.179)), with
`G i j = ∂Uᵢ/∂xⱼ`. -/
def production (R G : Ten) (i j : Fin 3) : ℝ := -∑ k, (R i k * G j k + R j k * G i k)

/-- Eqs. (7.182), (7.184)–(7.185): in a simple shear flow (`∂U₁/∂x₂ = S` the only nonzero
gradient), with symmetric Reynolds stresses: `P₁₁ = −2⟨uv⟩S = 2P`, `P₂₂ = P₃₃ = 0`,
`P₁₂ = −⟨v²⟩S`, and `½Pᵢᵢ = P = −⟨uv⟩S`. -/
theorem production_simple_shear (R : Ten) (S : ℝ) (G : Ten)
    (hG : ∀ i j, G i j = if i = 0 ∧ j = 1 then S else 0) :
    production R G 0 0 = -2 * R 0 1 * S ∧ production R G 1 1 = 0 ∧ production R G 2 2 = 0 ∧
      production R G 0 1 = -R 1 1 * S ∧
      (production R G 0 0 + production R G 1 1 + production R G 2 2) / 2 = -R 0 1 * S := by
  simp only [production, Fin.sum_univ_three, hG]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  ring

/-! ### Pointwise identities for the Reynolds-stress equation -/

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

set_option maxHeartbeats 1000000 in
/-- Eqs. (7.180), (7.186), (7.192)–(7.193), pointwise: the velocity–pressure-gradient term
`−(uᵢ∂p/∂xⱼ + uⱼ∂p/∂xᵢ)` splits into the pressure–rate-of-strain term
`p(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ)` and the divergence of the pressure transport
`−∂/∂xₖ[p(uᵢδⱼₖ + uⱼδᵢₖ)]`. -/
theorem pressure_strain_split (u : Fin 3 → F) (p : F) (i j : Fin 3) :
    -(u i * K.dx j p + u j * K.dx i p)
      = p * (K.dx j (u i) + K.dx i (u j))
        - ∑ k, K.dx k (p * (u i * cst (kd j k) + u j * cst (kd i k))) := by
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;> (field_expand; ring)

/-- The pressure–rate-of-strain term is traceless for a solenoidal velocity field:
`p(∂uᵢ/∂xᵢ + ∂uᵢ/∂xᵢ) = 2p ∇ · u = 0`, so it only redistributes energy among the components. -/
theorem pressure_strain_traceless (u : Fin 3 → F) (p : F) (hu : K.div u = 0) :
    ∑ i, p * (K.dx i (u i) + K.dx i (u i)) = 0 := by
  have h : ∑ i, p * (K.dx i (u i) + K.dx i (u i)) = 2 * p * K.div u := by
    simp only [FieldCalculus.div, Fin.sum_univ_three]
    ring
  rw [h, hu, mul_zero]

/-- Eq. (7.191), pointwise: `ν(uᵢ∇²uⱼ + uⱼ∇²uᵢ) = −2ν(∂uᵢ/∂xₖ)(∂uⱼ/∂xₖ) + ν∇²(uᵢuⱼ)`. -/
theorem viscous_split (ν : ℝ) (u : Fin 3 → F) (i j : Fin 3) :
    cst ν * (u i * K.lap (u j) + u j * K.lap (u i))
      = -(2 * cst ν * ∑ k, K.dx k (u i) * K.dx k (u j)) + cst ν * K.lap (u i * u j) := by
  field_expand
  ring

/-- Exercise 7.30, Eq. (7.200): at a wall `y = 0` (index `1`), where `u` and its derivatives
along the wall vanish, `ν ∂²(uᵢuⱼ)/∂y² = 2ν (∂uᵢ/∂xₖ)(∂uⱼ/∂xₖ)` (the integrand of `εᵢⱼ`). The
point is an evaluation homomorphism `ev`. -/
theorem wall_dissipation (ev : F →ₐ[ℝ] ℝ) (u : Fin 3 → F) (hu : ∀ i, ev (u i) = 0)
    (h0 : ∀ i, ev (K.dx 0 (u i)) = 0) (h2 : ∀ i, ev (K.dx 2 (u i)) = 0) (i j : Fin 3) :
    ev (K.dx 1 (K.dx 1 (u i * u j))) = 2 * ∑ k, ev (K.dx k (u i)) * ev (K.dx k (u j)) := by
  simp only [K.dx_mul, map_add, map_mul, hu, Fin.sum_univ_three, h0, h2]
  ring

/-! ### Proper orthogonal decomposition -/

/-- Eqs. (7.203)–(7.204), (7.207)–(7.209): for a finite expansion `u(x) = Σₙ aₙφₙ(x)` (7.203) in
continuous functions orthonormal on `[0, L]`, `(1/L)∫₀ᴸ φₙφₘ dx = δₙₘ` (7.204), the energy
`E = (1/L)∫₀ᴸ ½u² dx` (7.207) is `(1/L)∫₀ᴸ ½ Σₙ Σₘ aₙaₘφₙφₘ dx = Σₙ ½aₙ²` (7.208), the sum of
the contributions `½aₙ²` of the modes (the partial sum `E_N` of Eq. (7.209) for `N` modes). The
coefficients are those of one realization; averaging, which is linear, replaces `aₙ²` by
`⟨aₙ²⟩`. -/
theorem pod_energy {N : ℕ} (L : ℝ) (a : Fin N → ℝ) (φ : Fin N → ℝ → ℝ)
    (hφ : ∀ n, Continuous (φ n))
    (horth : ∀ n m, 1 / L * ∫ x in (0 : ℝ)..L, φ n x * φ m x = if n = m then 1 else 0) :
    1 / L * ∫ x in (0 : ℝ)..L, 1 / 2 * (∑ n, a n * φ n x) ^ 2 = ∑ n, 1 / 2 * a n ^ 2 := by
  have hsq : ∀ x, 1 / 2 * (∑ n, a n * φ n x) ^ 2
      = ∑ n, ∑ m, 1 / 2 * (a n * a m) * (φ n x * φ m x) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hcont : ∀ n m, Continuous fun x => 1 / 2 * (a n * a m) * (φ n x * φ m x) := fun n m =>
    continuous_const.mul ((hφ n).mul (hφ m))
  have hint : ∀ n m, IntervalIntegrable (fun x => 1 / 2 * (a n * a m) * (φ n x * φ m x))
      volume 0 L := fun n m => (hcont n m).intervalIntegrable _ _
  have hint2 : ∀ n, IntervalIntegrable
      (fun x => ∑ m, 1 / 2 * (a n * a m) * (φ n x * φ m x)) volume 0 L := fun n =>
    (continuous_finset_sum _ fun m _ => hcont n m).intervalIntegrable _ _
  simp only [hsq]
  rw [intervalIntegral.integral_finset_sum (fun n _ => hint2 n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun m _ => hint n m), Finset.mul_sum,
    Finset.sum_eq_single n]
  · rw [intervalIntegral.integral_const_mul, mul_left_comm (1 / L), horth n n, if_pos rfl]
    ring
  · intro m _ hmn
    rw [intervalIntegral.integral_const_mul, mul_left_comm (1 / L), horth n m,
      if_neg (Ne.symm hmn)]
    ring
  · intro h
    exact absurd (Finset.mem_univ n) h

/-! #### Fourier modes -/

/-- `∫₀ᴸ cos(2πkx/L) dx` is `L` for `k = 0` and `0` for every other integer `k`. -/
theorem modeIntegral_cos (L : ℝ) (hL : L ≠ 0) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos (2 * π * k / L * x) = if k = 0 then L else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : 2 * π * k / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk') hL
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_zero,
      Real.sin_zero, sub_zero]
    have h1 : 2 * π * k / L * L = ((2 * k : ℤ) : ℝ) * π := by
      rw [div_mul_cancel₀ _ hL]
      push_cast
      ring
    rw [h1, Real.sin_int_mul_pi, smul_zero]

/-- `∫₀ᴸ sin(2πkx/L) dx = 0` for every integer `k`. -/
theorem modeIntegral_sin (L : ℝ) (hL : L ≠ 0) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.sin (2 * π * k / L * x) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : 2 * π * k / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk') hL
    rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin, mul_zero,
      Real.cos_zero]
    have h1 : 2 * π * k / L * L = (k : ℝ) * (2 * π) := by
      rw [div_mul_cancel₀ _ hL]
      ring
    rw [h1, Real.cos_int_mul_two_pi, sub_self, smul_zero]

/-- For natural `j` and `k`, `∫₀ᴸ cos(2πjx/L) cos(2πkx/L) dx` is `L/2` for `j = k ≠ 0`, `L` for
`j = k = 0`, and `0` for `j ≠ k`. -/
theorem modeIntegral_cos_cos (L : ℝ) (hL : L ≠ 0) (j k : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.cos (2 * π * j / L * x) * Real.cos (2 * π * k / L * x)
      = (if j = k then L / 2 else 0) + (if j + k = 0 then L / 2 else 0) := by
  have e : ∀ x : ℝ, Real.cos (2 * π * j / L * x) * Real.cos (2 * π * k / L * x)
      = 1 / 2 * Real.cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x)
        + 1 / 2 * Real.cos (2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x) := by
    intro x
    have h := Real.two_mul_cos_mul_cos (2 * π * j / L * x) (2 * π * k / L * x)
    have e1 : 2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x - 2 * π * k / L * x := by
      push_cast
      ring
    have e2 : 2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x + 2 * π * k / L * x := by
      push_cast
      ring
    rw [e1, e2]
    linear_combination h / 2
  simp_rw [e]
  have hi : ∀ c : ℝ, IntervalIntegrable (fun x => 1 / 2 * Real.cos (c * x)) volume 0 L :=
    fun c => (by fun_prop : Continuous fun x : ℝ => 1 / 2 * Real.cos (c * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _) (hi _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, modeIntegral_cos L hL, modeIntegral_cos L hL]
  have h1 : ((j : ℤ) - k = 0) ↔ j = k := by omega
  have h2 : ((j : ℤ) + k = 0) ↔ j + k = 0 := by omega
  simp only [h1, h2]
  split_ifs <;> ring

/-- For natural `j` and `k`, `∫₀ᴸ sin(2πjx/L) sin(2πkx/L) dx` is `L/2` for `j = k ≠ 0` and `0`
otherwise. -/
theorem modeIntegral_sin_sin (L : ℝ) (hL : L ≠ 0) (j k : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.sin (2 * π * j / L * x) * Real.sin (2 * π * k / L * x)
      = (if j = k then L / 2 else 0) - (if j + k = 0 then L / 2 else 0) := by
  have e : ∀ x : ℝ, Real.sin (2 * π * j / L * x) * Real.sin (2 * π * k / L * x)
      = 1 / 2 * Real.cos (2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x)
        - 1 / 2 * Real.cos (2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x) := by
    intro x
    have h := Real.two_mul_sin_mul_sin (2 * π * j / L * x) (2 * π * k / L * x)
    have e1 : 2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x - 2 * π * k / L * x := by
      push_cast
      ring
    have e2 : 2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x + 2 * π * k / L * x := by
      push_cast
      ring
    rw [e1, e2]
    linear_combination h / 2
  simp_rw [e]
  have hi : ∀ c : ℝ, IntervalIntegrable (fun x => 1 / 2 * Real.cos (c * x)) volume 0 L :=
    fun c => (by fun_prop : Continuous fun x : ℝ => 1 / 2 * Real.cos (c * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi _) (hi _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, modeIntegral_cos L hL, modeIntegral_cos L hL]
  have h1 : ((j : ℤ) - k = 0) ↔ j = k := by omega
  have h2 : ((j : ℤ) + k = 0) ↔ j + k = 0 := by omega
  simp only [h1, h2]
  split_ifs <;> ring

/-- For natural `j` and `k`, `∫₀ᴸ sin(2πjx/L) cos(2πkx/L) dx = 0`. -/
theorem modeIntegral_sin_cos (L : ℝ) (hL : L ≠ 0) (j k : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.sin (2 * π * j / L * x) * Real.cos (2 * π * k / L * x) = 0 := by
  have e : ∀ x : ℝ, Real.sin (2 * π * j / L * x) * Real.cos (2 * π * k / L * x)
      = 1 / 2 * Real.sin (2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x)
        + 1 / 2 * Real.sin (2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x) := by
    intro x
    have h := Real.two_mul_sin_mul_cos (2 * π * j / L * x) (2 * π * k / L * x)
    have e1 : 2 * π * (((j : ℤ) - k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x - 2 * π * k / L * x := by
      push_cast
      ring
    have e2 : 2 * π * (((j : ℤ) + k : ℤ) : ℝ) / L * x
        = 2 * π * j / L * x + 2 * π * k / L * x := by
      push_cast
      ring
    rw [e1, e2]
    linear_combination h / 2
  simp_rw [e]
  have hi : ∀ c : ℝ, IntervalIntegrable (fun x => 1 / 2 * Real.sin (c * x)) volume 0 L :=
    fun c => (by fun_prop : Continuous fun x : ℝ => 1 / 2 * Real.sin (c * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _) (hi _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, modeIntegral_sin L hL, modeIntegral_sin L hL]
  ring

/-- Eq. (7.206), corrected: the Fourier modes on `[0, L]`, indexed from `n = 1`: `φ₁ = 1`,
`φₙ = √2 cos[π(n − 1)x/L]` for odd `n ≥ 3`, and `φₙ = √2 sin(πnx/L)` for even `n`. The printed
modes lack the factor `√2`, without which `(1/L)∫₀ᴸ φₙ² dx = ½` for `n ≥ 2`: they are orthogonal
but not normalized (see `fourierMode_orthonormal` and the corrigendum in the README). -/
def fourierMode (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 1 then 1
  else if Even n then Real.sqrt 2 * Real.sin (π * n * x / L)
  else Real.sqrt 2 * Real.cos (π * ((n : ℝ) - 1) * x / L)

/-- The even modes: `φ₂ₐ = √2 sin(2πax/L)`. -/
theorem fourierMode_even (L : ℝ) (a : ℕ) (x : ℝ) :
    fourierMode L (2 * a) x = Real.sqrt 2 * Real.sin (2 * π * a / L * x) := by
  rw [fourierMode, if_neg (show 2 * a ≠ 1 by omega), if_pos (even_two_mul a)]
  congr 2
  push_cast
  ring

/-- The odd modes: `φ₂ₐ₊₁ = cₐ cos(2πax/L)` with `c₀ = 1` and `cₐ = √2` for `a ≥ 1`. -/
theorem fourierMode_odd (L : ℝ) (a : ℕ) (x : ℝ) :
    fourierMode L (2 * a + 1) x
      = (if a = 0 then 1 else Real.sqrt 2) * Real.cos (2 * π * a / L * x) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [fourierMode]
  · rw [fourierMode, if_neg (show 2 * a + 1 ≠ 1 by omega),
      if_neg (Nat.not_even_two_mul_add_one a), if_neg (show a ≠ 0 by omega)]
    congr 2
    push_cast
    ring

/-- Eqs. (7.204) and (7.206), corrected: the Fourier modes `fourierMode`, with the factor `√2`,
are orthonormal on `[0, L]`, `(1/L)∫₀ᴸ φₙφₘ dx = δₙₘ` for `n, m ≥ 1`, as `pod_energy` requires
(see the corrigendum in the README). -/
theorem fourierMode_orthonormal (L : ℝ) (hL : L ≠ 0) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 / L * ∫ x in (0 : ℝ)..L, fourierMode L n x * fourierMode L m x
      = if n = m then 1 else 0 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `n = 2a`, `m = 2b`: sine against sine
    have e : ∀ x, fourierMode L (2 * a) x * fourierMode L (2 * b) x
        = 2 * (Real.sin (2 * π * a / L * x) * Real.sin (2 * π * b / L * x)) := by
      intro x
      rw [fourierMode_even L a, fourierMode_even L b]
      linear_combination (Real.sin (2 * π * a / L * x) * Real.sin (2 * π * b / L * x)) * h2
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, modeIntegral_sin_sin L hL a b,
      if_neg (show a + b ≠ 0 by omega)]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, show (2 : ℝ) * (L / 2 - 0) = L by ring, one_div_mul_cancel hL]
    · rw [if_neg hab, if_neg (show 2 * a ≠ 2 * b by omega)]
      ring
  · -- `n = 2a`, `m = 2b + 1`: sine against cosine
    have e : ∀ x, fourierMode L (2 * a) x * fourierMode L (2 * b + 1) x
        = (Real.sqrt 2 * (if b = 0 then 1 else Real.sqrt 2))
          * (Real.sin (2 * π * a / L * x) * Real.cos (2 * π * b / L * x)) := by
      intro x
      rw [fourierMode_even L a, fourierMode_odd L b]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, modeIntegral_sin_cos L hL a b,
      if_neg (show 2 * a ≠ 2 * b + 1 by omega)]
    ring
  · -- `n = 2a + 1`, `m = 2b`: cosine against sine
    have e : ∀ x, fourierMode L (2 * a + 1) x * fourierMode L (2 * b) x
        = ((if a = 0 then 1 else Real.sqrt 2) * Real.sqrt 2)
          * (Real.sin (2 * π * b / L * x) * Real.cos (2 * π * a / L * x)) := by
      intro x
      rw [fourierMode_even L b, fourierMode_odd L a]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, modeIntegral_sin_cos L hL b a,
      if_neg (show 2 * a + 1 ≠ 2 * b by omega)]
    ring
  · -- `n = 2a + 1`, `m = 2b + 1`: cosine against cosine
    have e : ∀ x, fourierMode L (2 * a + 1) x * fourierMode L (2 * b + 1) x
        = ((if a = 0 then 1 else Real.sqrt 2) * (if b = 0 then 1 else Real.sqrt 2))
          * (Real.cos (2 * π * a / L * x) * Real.cos (2 * π * b / L * x)) := by
      intro x
      rw [fourierMode_odd L a, fourierMode_odd L b]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, modeIntegral_cos_cos L hL a b]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      by_cases ha0 : a = 0
      · subst ha0
        rw [if_pos rfl, if_pos rfl,
          show (1 : ℝ) * 1 * (L / 2 + L / 2) = L by ring, one_div_mul_cancel hL]
      · rw [if_neg ha0, if_neg (show a + a ≠ 0 by omega), h2,
          show (2 : ℝ) * (L / 2 + 0) = L by ring, one_div_mul_cancel hL]
    · rw [if_neg hab, if_neg (show a + b ≠ 0 by omega),
        if_neg (show 2 * a + 1 ≠ 2 * b + 1 by omega)]
      ring

end PopeTF.Ch07
