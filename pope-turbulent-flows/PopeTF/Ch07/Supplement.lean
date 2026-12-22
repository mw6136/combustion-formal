import PopeTF.Ch07.WallFlows
import PopeTF.Ch03.Moments

/-!
# Wall flows: channel, pipe and boundary-layer relations (Pope, Chapter 7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Further relations of Chapter 7, complementing `WallFlows`, by topic:

* channel flow — Eqs. (7.1)–(7.9), (7.24), (7.29)–(7.49), (7.64)–(7.67);
* the viscous wall region — Eqs. (7.40), (7.65), (7.72)–(7.78);
* mixing length and the log-law region — Eqs. (7.80)–(7.85), (7.87)–(7.89), (7.91)–(7.92);
* pipe flow and roughness — Eqs. (7.93)–(7.98), (7.106)–(7.108), (7.111)–(7.124);
* boundary layers — Eqs. (7.125)–(7.139), (7.152)–(7.153), (7.158);
* inner–outer matching — Eqs. (7.154)–(7.170);
* Reynolds-stress budgets — Eqs. (7.177), (7.179)–(7.183), (7.187)–(7.189), (7.194)–(7.199),
  (7.201);
* quadrant analysis and the proper orthogonal decomposition — Eqs. (7.202), (7.205),
  (7.210)–(7.216).

## Main results

* `channel_pressure`, `channel_total_stress` — in fully developed channel flow the axial pressure
  gradient is uniform across the channel, and `dτ/dy = dp_w/dx` with the total shear stress
  `τ = ρν d⟨U⟩/dy − ρ⟨uv⟩`, Eqs. (7.5)–(7.10).
* `lawOfWall`, `lawOfWall_taylor` — the law of the wall `f_w(y⁺) = ∫₀^{y⁺} Φ_I(y)/y dy`
  (Eqs. (7.37)–(7.38)), with `f_w(y⁺) = y⁺ + o(y⁺)` (Eqs. (7.39)–(7.40)).
* `defectFn_log`, `overlap_log` — in the overlap region `F_D(η) = −(1/κ) ln η`, and the log law
  satisfies `(y/u_τ) d⟨U⟩/dy = 1/κ`, Eqs. (7.47)–(7.50).
* `channel_tke_forms` — the kinetic-energy balance of channel flow as
  `(T + Π − ν k′)′ = P − ε̃` or `(T + Π − ν(k + ⟨v²⟩)′)′ = P − ε`, Eqs. (7.64), (7.66)–(7.67).
* `near_wall_profile`, `near_wall_profile_limit` — `u⁺ = y⁺ − y⁺²/(2Re_τ) − ¼σy⁺⁴` near the
  wall, which tends to `f_w(y⁺) = y⁺ − ¼σy⁺⁴ + …` as `Re_τ → ∞`, Eqs. (7.76)–(7.78).
* `mixing_length_relations` — `u* = ℓ_m|d⟨U⟩/dy|` and `ν_T = ℓ_m²|d⟨U⟩/dy|`,
  Eqs. (7.86)–(7.91).
* `integral_neg_log_mul_one_sub`, `pipe_defect_value` — with the logarithmic defect law, the
  bulk velocity of pipe flow satisfies `(U₀ − Ū)/u_τ = 2∫₀¹ −κ⁻¹ ln η (1 − η) dη = 3/(2κ) ≈ 3.66`,
  Eq. (7.107).
* `rough_friction` — with the fully rough log law on the pipe axis,
  `f = 8[(1/κ) ln(R/s) + B₂ − 3/(2κ)]^{−2}`, independent of `Re`, Eqs. (7.119), (7.123)–(7.124).
* `karman_integrand`, `momentum_integral_pressure` — the integrand of the momentum-integral
  equation, and the skin-friction coefficient with a pressure gradient,
  `c_f = 2 dθ/dx + (4θ + 2δ*)(1/U₀)dU₀/dx`, Eqs. (7.137)–(7.138).
* `matching_condition`, `inner_log_law`, `outer_log_law` — matching the inner and outer laws in
  the overlap region gives the log law and the logarithmic velocity-defect law,
  Eqs. (7.154)–(7.155), (7.159)–(7.164).
* `universal_power_friction` — a universal power law gives the friction law
  `u_τ/U₀ = b₂ Re₀^{−α/(1+α)}`, Eq. (7.169).
* `production_anisotropy`, `stress_material_derivative` — the production tensor in terms of the
  anisotropy (Eq. (7.199)), and `⟨uᵢ Duⱼ/Dt + uⱼ Duᵢ/Dt⟩ = D̄⟨uᵢuⱼ⟩/D̄t + ∂⟨uᵢuⱼuₖ⟩/∂xₖ`
  (Eq. (7.189)).
* `quadrant_values` — for `ρ_uv = −½` the quadrant probabilities are `P₁ = 1/6` and
  `P₂ = 1/3`, Eq. (7.202).
* `pod_uncorrelated`, `pod_two_point` — in a proper orthogonal decomposition into eigenfunctions
  of the two-point correlation the coefficients are uncorrelated, `⟨aₗaₙ⟩ = λ⁽ⁿ⁾δₗₙ`, and
  `⟨u(x)u(y)⟩ = Σₙ λ⁽ⁿ⁾φₙ(x)φₙ(y)`, Eqs. (7.211), (7.214)–(7.216).

## Implementation notes

Empirical laws (the log law, Coles' law, the friction laws) enter as hypotheses or definitions.
The proper orthogonal decomposition is stated in finite-dimensional form, on `N` points, for
random variables with an abstract mean (`Ch03.Expectation`).
-/

noncomputable section

namespace PopeTF.Ch07

open Real FieldCalculus Filter Asymptotics

/-! ### Fully developed channel flow -/

/-- Eq. (7.3): the bulk velocity `Ū ≡ δ⁻¹ ∫₀^δ ⟨U⟩ dy`. -/
def bulkVelocity (U : ℝ → ℝ) (δ : ℝ) : ℝ := (∫ y in (0 : ℝ)..δ, U y) / δ

/-- Eq. (7.1): the bulk Reynolds number `Re ≡ (2δ)Ū/ν`. -/
def channelRe (Ub δ ν : ℝ) : ℝ := 2 * δ * Ub / ν

/-- Eq. (7.2): the centerline Reynolds number `Re₀ ≡ U₀δ/ν`. -/
def channelRe0 (U0 δ ν : ℝ) : ℝ := U0 * δ / ν

/-- Eq. (7.3): a uniform profile has bulk velocity equal to its value. -/
theorem bulkVelocity_const (c δ : ℝ) (hδ : δ ≠ 0) : bulkVelocity (fun _ => c) δ = c := by
  rw [bulkVelocity, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_ring

section Channel

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (7.4): in fully developed channel flow (`W = 0` and `⟨U⟩` independent of `x`), mean
continuity reduces to `d⟨V⟩/dy = 0`. -/
theorem channel_V (U V W : F) (hc : K.dx 0 U + K.dx 1 V + K.dx 2 W = 0) (hx : K.dx 0 U = 0)
    (hz : K.dx 2 W = 0) : K.dx 1 V = 0 := by
  linear_combination hc - hx - hz

/-- Eqs. (7.5)–(7.7): the lateral momentum equation integrates to `⟨v²⟩ + ⟨p⟩/ρ = p_w(x)/ρ`
(7.6); since `⟨v²⟩` is independent of `x`, the axial pressure gradient is uniform across the
channel, `∂⟨p⟩/∂x = dp_w/dx` (7.7). -/
theorem channel_pressure {ρ : ℝ} (hρ : ρ ≠ 0) (vv p pw : F) (h6 : vv + cst ρ⁻¹ * p = cst ρ⁻¹ * pw)
    (hvv : K.dx 0 vv = 0) : K.dx 0 p = K.dx 0 pw := by
  have h : K.dx 0 (vv + cst ρ⁻¹ * p) = K.dx 0 (cst ρ⁻¹ * pw) := by rw [h6]
  rw [map_add, hvv, zero_add, K.dx_cst_mul, K.dx_cst_mul] at h
  have hk : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  linear_combination cst ρ * h - (K.dx 0 p - K.dx 0 pw) * hk

/-- Eqs. (7.8)–(7.10): the axial mean momentum equation
`0 = ν d²⟨U⟩/dy² − d⟨uv⟩/dy − (1/ρ)∂⟨p⟩/∂x` (7.8) is `dτ/dy = dp_w/dx` (7.9) with the total
shear stress `τ = ρν d⟨U⟩/dy − ρ⟨uv⟩`. -/
theorem channel_total_stress {ρ ν : ℝ} (hρ : ρ ≠ 0) (U uv p pw τ : F)
    (h8 : 0 = cst ν * K.dx 1 (K.dx 1 U) - K.dx 1 uv - cst ρ⁻¹ * K.dx 0 p)
    (h7 : K.dx 0 p = K.dx 0 pw) (hτ : τ = cst ρ * cst ν * K.dx 1 U - cst ρ * uv) :
    K.dx 1 τ = K.dx 0 pw := by
  have hk : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  rw [hτ]
  field_expand
  linear_combination (-(cst ρ)) * h8 + h7 + K.dx 0 p * hk

end Channel

/-- Eq. (7.24): the wall shear stress `τ_w ≡ ρν (d⟨U⟩/dy)_{y=0}`. -/
def wallStress (ρ ν dUdy0 : ℝ) : ℝ := ρ * ν * dUdy0

/-- Eqs. (7.24) and (7.39): since `τ_w = ρu_τ²`, the law of the wall has unit slope at the wall,
`f_w′(0) = (δ_ν/u_τ)(d⟨U⟩/dy)_{y=0} = 1`. -/
theorem wall_unit_slope (ρ ν uτ dUdy0 : ℝ) (hρ : ρ ≠ 0) (hu : uτ ≠ 0)
    (h : wallStress ρ ν dUdy0 = ρ * uτ ^ 2) : ν / uτ / uτ * dUdy0 = 1 := by
  rw [wallStress] at h
  have h2 : ν * dUdy0 = uτ ^ 2 := mul_left_cancel₀ hρ (by linear_combination h)
  rw [show ν / uτ / uτ * dUdy0 = ν * dUdy0 / uτ ^ 2 by ring, h2]
  field_ring

/-- Eq. (7.29): with `τ_w = −δ dp_w/dx`, the friction velocity is
`u_τ = (τ_w/ρ)^{1/2} = (−(δ/ρ) dp_w/dx)^{1/2}`. -/
theorem friction_velocity_pressure (τw ρ δ dpdx : ℝ) (h : τw = -δ * dpdx) :
    Real.sqrt (τw / ρ) = Real.sqrt (-(δ / ρ) * dpdx) := by
  rw [h]
  congr 1
  ring

/-- Eqs. (7.30)–(7.32): the two nondimensional groups `y/δ_ν` and `y/δ` carry the same
information as `y/δ` and `Re_τ = δ/δ_ν`: `(y/δ_ν)/(y/δ) = Re_τ`. -/
theorem two_groups (y δ δν : ℝ) (hy : y ≠ 0) (hν : δν ≠ 0) :
    (y / δν) / (y / δ) = δ / δν := by
  field_ring

/-- Eqs. (7.31) and (7.33)–(7.34): the velocity gradient in wall form,
`d⟨U⟩/dy = (u_τ/y) Φ`, with `Φ = Φ_I(y/δ_ν)` in the inner layer. -/
def wallGradient (uτ y Φ : ℝ) : ℝ := uτ / y * Φ

/-- Eq. (7.35): `u⁺ ≡ ⟨U⟩/u_τ`. -/
def uPlus (U uτ : ℝ) : ℝ := U / uτ

/-- Eq. (7.36): with `⟨U⟩ = u_τ u⁺(y/δ_ν)`, the inner-layer form (7.33) of the velocity gradient
is `du⁺/dy⁺ = Φ_I(y⁺)/y⁺`: if `(u_τ/δ_ν) du⁺/dy⁺ = (u_τ/y)Φ_I` then `du⁺/dy⁺ = Φ_I/(y/δ_ν)`. -/
theorem inner_gradient (uτ δν y d Φ : ℝ) (hu : uτ ≠ 0) (hν : δν ≠ 0)
    (h : uτ / δν * d = uτ / y * Φ) : d = Φ / (y / δν) := by
  rw [div_div_eq_mul_div]
  linear_combination (δν * uτ⁻¹) * h - (d - δν * y⁻¹ * Φ) * mul_inv_cancel₀ hu
    - d * (uτ * uτ⁻¹) * mul_inv_cancel₀ hν

/-- Eqs. (7.37)–(7.38): the law of the wall `u⁺ = f_w(y⁺)` with
`f_w(y⁺) = ∫₀^{y⁺} Φ_I(y)/y dy`. -/
def lawOfWall (ΦI : ℝ → ℝ) (yp : ℝ) : ℝ := ∫ y in (0 : ℝ)..yp, ΦI y / y

/-- The no-slip condition `f_w(0) = 0` (stated before Eq. (7.39)). -/
theorem lawOfWall_zero (ΦI : ℝ → ℝ) : lawOfWall ΦI 0 = 0 :=
  intervalIntegral.integral_same

/-- Eqs. (7.39)–(7.40): with `f_w(0) = 0` and `f_w′(0) = 1`, `f_w(y⁺) = y⁺ + o(y⁺)` (the
first-order content of the expansion `f_w(y⁺) = y⁺ + O(y⁺²)`). -/
theorem lawOfWall_taylor {fw : ℝ → ℝ} (h0 : fw 0 = 0) (h1 : HasDerivAt fw 1 0) :
    (fun y => fw y - y) =o[nhds 0] fun y => y := by
  have h := hasDerivAt_iff_isLittleO.mp h1
  simp only [h0, sub_zero, smul_eq_mul, mul_one] at h
  exact h

/-- Eqs. (7.41)–(7.43): in the log-law region `Φ_I = 1/κ`, so between two such points the law
of the wall increases by `(1/κ) ln(y₂⁺/y₁⁺)`. -/
theorem lawOfWall_log_increment (κ y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) :
    ∫ y in y1..y2, (1 / κ) / y = 1 / κ * Real.log (y2 / y1) := by
  have e : ∀ y : ℝ, 1 / κ / y = 1 / κ * y⁻¹ := fun y => div_eq_mul_inv _ _
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1 h2]

/-- Eq. (7.44): the log-law constants `κ = 0.41`, `B = 5.2`. -/
def kappaLog : ℝ := 0.41

/-- Eq. (7.44): `B = 5.2`. -/
def BLog : ℝ := 5.2

/-- Eqs. (7.45)–(7.46): the velocity-defect law `(U₀ − ⟨U⟩)/u_τ = F_D(y/δ)`. -/
def defect (U0 U uτ : ℝ) : ℝ := (U0 - U) / uτ

/-- Eq. (7.47): `F_D(η) = ∫_η^1 Φ₀(y)/y dy`. -/
def defectFn (Φ0 : ℝ → ℝ) (η : ℝ) : ℝ := ∫ y in η..1, Φ0 y / y

/-- Eqs. (7.47) and (7.49)–(7.50): with `Φ₀ = 1/κ` in the overlap region,
`F_D(η) = −(1/κ) ln η`. -/
theorem defectFn_log (κ η : ℝ) (hη : 0 < η) : defectFn (fun _ => 1 / κ) η = -(1 / κ * Real.log η) := by
  have e : ∀ y : ℝ, 1 / κ / y = 1 / κ * y⁻¹ := fun y => div_eq_mul_inv _ _
  simp only [defectFn, e]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hη one_pos,
    Real.log_div one_ne_zero hη.ne', Real.log_one]
  ring

/-- Eqs. (7.48)–(7.49): in the overlap region `Φ_I = Φ₀ = 1/κ`, i.e. `(y/u_τ) d⟨U⟩/dy = 1/κ`,
which the log law `⟨U⟩ = u_τ[(1/κ) ln(y/δ_ν) + B]` satisfies. -/
theorem overlap_log (uτ κ δν B y : ℝ) (hy : 0 < y) (hδ : 0 < δν) (hu : uτ ≠ 0) :
    HasDerivAt (fun y => uτ * (1 / κ * Real.log (y / δν) + B)) (uτ / (κ * y)) y ∧
      y / uτ * (uτ / (κ * y)) = 1 / κ := by
  have hy0 := hy.ne'
  have hδ0 := hδ.ne'
  have hd : HasDerivAt (fun y => y / δν) (1 / δν) y := (hasDerivAt_id' y).div_const δν
  have hl := hd.log (div_pos hy hδ).ne'
  constructor
  · refine ((hl.const_mul (1 / κ)).add_const B |>.const_mul uτ).congr_deriv ?_
    rcases eq_or_ne κ 0 with hκ | hκ
    · rw [hκ]
      simp
    · field_ring
  · rcases eq_or_ne κ 0 with hκ | hκ
    · rw [hκ]
      simp
    · field_ring

/-! ### The viscous wall region -/

/-- Eqs. (7.64) and (7.66)–(7.67): for fully developed channel flow the kinetic-energy balance
`0 = P − ε̃ + ν k″ − T′ − Π′` (7.64), with `T = ½⟨v u·u⟩` and `Π = ⟨vp⟩/ρ`, can be written
`(T + Π − ν k′)′ = P − ε̃` (7.67), or `(T + Π − ν(k + ⟨v²⟩)′)′ = P − ε` (7.66), since
`ε = ε̃ + ν d²⟨v²⟩/dy²` for this flow. -/
theorem channel_tke_forms (P εt ε ν k2 vv2 T1 Pi1 : ℝ) (h64 : 0 = P - εt + ν * k2 - T1 - Pi1)
    (hε : ε = εt + ν * vv2) :
    T1 + Pi1 - ν * (k2 + vv2) = P - ε ∧ T1 + Pi1 - ν * k2 = P - εt := by
  constructor
  · linear_combination h64 + hε
  · linear_combination h64

/-- Eqs. (7.65) and (7.73): near the wall `u ≈ b₁y`, `w ≈ b₃y`, `v = O(y²)`, so
`k = ½(⟨b₁²⟩ + ⟨b₃²⟩)y² + E₃y³ + …`; hence `ν d²k/dy²` at the wall equals
`ν(⟨b₁²⟩ + ⟨b₃²⟩) = ε = ε̃` (7.65), which is also `2ν(∂k^{1/2}/∂y)²` (7.73). -/
theorem wall_dissipation_curvature (B E3 ν : ℝ) (hB : 0 ≤ B) :
    ν * deriv (deriv fun y => 1 / 2 * B * y ^ 2 + E3 * y ^ 3) 0 = ν * B ∧
      2 * ν * Real.sqrt (B / 2) ^ 2 = ν * B := by
  have h1 : deriv (fun y : ℝ => 1 / 2 * B * y ^ 2 + E3 * y ^ 3)
      = fun y => B * y + 3 * E3 * y ^ 2 := by
    funext y
    refine (((hasDerivAt_pow 2 y).const_mul (1 / 2 * B)).add
      ((hasDerivAt_pow 3 y).const_mul E3)).deriv.trans ?_
    field_ring
  have h2 : deriv (fun y : ℝ => B * y + 3 * E3 * y ^ 2) 0 = B := by
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul B).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * E3))).deriv.trans ?_
    field_ring
  refine ⟨by rw [h1, h2], ?_⟩
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- Eqs. (7.72)–(7.73): at a stationary wall all tangential derivatives of the fluctuating
velocity vanish and continuity gives `∂v/∂y = 0`, so with `Aᵢⱼ = ∂uᵢ/∂xⱼ` the only nonzero
gradients are `b₁ = ∂u/∂y = A₀₁` and `b₃ = ∂w/∂y = A₂₁`; the strain rate is
`sᵢⱼ = ½[[0, b₁, 0], [b₁, 0, b₃], [0, b₃, 0]]` and `2sᵢⱼsᵢⱼ = b₁² + b₃²`. -/
theorem wall_strain (A : Ten) (h00 : A 0 0 = 0) (h02 : A 0 2 = 0) (h10 : A 1 0 = 0)
    (h11 : A 1 1 = 0) (h12 : A 1 2 = 0) (h20 : A 2 0 = 0) (h22 : A 2 2 = 0) :
    2 * ∑ i, ∑ j, ((A i j + A j i) / 2) ^ 2 = A 0 1 ^ 2 + A 2 1 ^ 2 := by
  simp only [Fin.sum_univ_three, h00, h02, h10, h11, h12, h20, h22]
  ring

/-- Eqs. (7.74)–(7.75): with `η = (ν³/ε)^{1/4}` and `ε₀⁺ ≡ ε_{y=0} δ_ν/u_τ³`, the Kolmogorov
scale at the wall satisfies `(η/δ_ν)⁴ = (ε₀⁺)⁻¹`. -/
theorem wall_kolmogorov (ν uτ ε η : ℝ) (hν : ν ≠ 0) (hε : ε ≠ 0)
    (hη : η ^ 4 = ν ^ 3 / ε) : (η / (ν / uτ)) ^ 4 = (ε * (ν / uτ) / uτ ^ 3)⁻¹ := by
  rw [div_pow, hη]
  field_ring

/-- Eqs. (7.76)–(7.77): near the wall `⟨uv⟩⁺ = −σy⁺³ + …` (7.76), and the total stress
`du⁺/dy⁺ − ⟨uv⟩⁺ = 1 − y⁺/Re_τ` gives `du⁺/dy⁺ = 1 − y⁺/Re_τ − σy⁺³`, which is the derivative of
`u⁺ = y⁺ − y⁺²/(2Re_τ) − ¼σy⁺⁴` (7.77). -/
theorem near_wall_profile (σ Reτ yp : ℝ) (hR : Reτ ≠ 0) :
    HasDerivAt (fun y => y - y ^ 2 / (2 * Reτ) - 1 / 4 * σ * y ^ 4)
      (1 - yp / Reτ - σ * yp ^ 3) yp := by
  have h := (((hasDerivAt_id' yp).sub ((hasDerivAt_pow 2 yp).div_const (2 * Reτ))).sub
    ((hasDerivAt_pow 4 yp).const_mul (1 / 4 * σ)))
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (7.78): as `Re_τ → ∞` the expansion (7.77) tends to `f_w(y⁺) = y⁺ − ¼σy⁺⁴ + …`. -/
theorem near_wall_profile_limit (σ yp : ℝ) :
    Tendsto (fun R : ℝ => yp - yp ^ 2 / (2 * R) - 1 / 4 * σ * yp ^ 4) atTop
      (nhds (yp - 1 / 4 * σ * yp ^ 4)) := by
  have h : Tendsto (fun R : ℝ => yp ^ 2 / (2 * R)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => yp) atTop (nhds yp)).sub h).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => 1 / 4 * σ * yp ^ 4) atTop _)
  rw [sub_zero] at h2
  exact h2

/-! ### The log-law region and the mixing length -/

/-- Eqs. (7.80)–(7.82): with production `P = −⟨uv⟩S`, `Sk/ε = (P/ε)|k/⟨uv⟩|`. -/
theorem log_layer_shear_parameter (S k ε uv : ℝ) (hε : ε ≠ 0) (huv : uv ≠ 0) :
    S * k / ε = (-uv * S / ε) * (-uv / k)⁻¹ := by
  rw [inv_div, div_mul_div_comm, div_eq_div_iff hε (mul_ne_zero hε (neg_ne_zero.mpr huv))]
  ring

/-- Eq. (7.82): with `P/ε ≈ 1` (7.80) and `−⟨uv⟩/k ≈ 0.3` (7.81), `Sk/ε ≈ 1/0.3 ≈ 3.3`. -/
theorem log_layer_shear_value : 3.3 < (1 : ℝ) / 0.3 ∧ (1 : ℝ) / 0.3 < 3.4 := by
  constructor <;> norm_num

/-- Eqs. (7.79) and (7.83): with `S = u_τ/(κy)` (7.79), `P = −⟨uv⟩S`, `−⟨uv⟩ = a²` and `k = b²`,
the lengthscale `L = k^{3/2}/ε = b³/ε` equals `κy(|⟨uv⟩|^{1/2}/u_τ)(P/ε)|⟨uv⟩/k|^{−3/2}`. -/
theorem lengthscale_formula (uτ κ y a b ε S : ℝ) (hu : uτ ≠ 0) (hκ : κ ≠ 0) (hy : y ≠ 0)
    (ha : a ≠ 0) (hε : ε ≠ 0) (hS : S = uτ / (κ * y)) :
    b ^ 3 / ε = κ * y * (a / uτ) * (a ^ 2 * S / ε) * (b / a) ^ 3 := by
  rw [hS]
  field_ring

/-- Eq. (7.84): in the overlap region (`−⟨uv⟩ = u_τ²` and `P = ε`), `L = κ(k^{1/2}/u_τ)³ y`
varies linearly with `y`. -/
theorem lengthscale_overlap (uτ κ y b ε S : ℝ) (hu : uτ ≠ 0)
    (hS : S = uτ / (κ * y)) (hP : uτ ^ 2 * S = ε) : b ^ 3 / ε = κ * (b / uτ) ^ 3 * y := by
  rw [← hP, hS]
  field_ring

/-- Eq. (7.85): with `κ = 0.41` and `α = −⟨uv⟩/k = 0.3` (`a² = 0.3`), `C_L = κα^{−3/2} ≈ 2.5`. -/
theorem log_layer_CL (a : ℝ) (ha : 0 < a) (h : a ^ 2 = 0.3) :
    2.4 < 0.41 / a ^ 3 ∧ 0.41 / a ^ 3 < 2.6 := by
  have ha3 : a ^ 3 = 0.3 * a := by rw [pow_succ, h]
  have h1 : 0.53 < a := by nlinarith
  have h2 : a < 0.56 := by nlinarith
  have hpos : 0 < 0.3 * a := mul_pos (by norm_num) ha
  rw [ha3]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

/-- Eqs. (7.86)–(7.91): with `−⟨uv⟩ = ν_T d⟨U⟩/dy` (7.86), `ν_T = u*ℓ_m` (7.87) and
`u* = |⟨uv⟩|^{1/2}` (7.88), one has `u* = ℓ_m|d⟨U⟩/dy|` (7.89) and `ν_T = ℓ_m²|d⟨U⟩/dy|` (7.91). -/
theorem mixing_length_relations (uv S νT us lm : ℝ) (h86 : -uv = νT * S) (h87 : νT = us * lm)
    (h88 : us = Real.sqrt |uv|) (hus : us ≠ 0) (hlm : 0 ≤ lm) :
    us = lm * |S| ∧ νT = lm ^ 2 * |S| := by
  have hus0 : 0 ≤ us := by
    rw [h88]
    exact Real.sqrt_nonneg _
  have h1 : us ^ 2 = |uv| := by rw [h88, Real.sq_sqrt (abs_nonneg _)]
  have h2 : |uv| = us * lm * |S| := by
    rw [← abs_neg, h86, h87, abs_mul, abs_mul, abs_of_nonneg hus0, abs_of_nonneg hlm]
  have h3 : us = lm * |S| := by
    have h4 : us * (us - lm * |S|) = 0 := by linear_combination h1 + h2
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h hus
    · linarith
  exact ⟨h3, by rw [h87, h3]; ring⟩

/-- Eq. (7.92): in the log-law region (`ε = u_τ³/(κy)`, `L = C_L y`) the Kolmogorov scale
`η = (ν³/ε)^{1/4}` satisfies `(η/δ_ν)⁴ = κy⁺` and `(η/L)⁴ = C_L^{−4} κ/y⁺³`. -/
theorem kolmogorov_log_layer (ν uτ κ y CL η : ℝ) (hν : ν ≠ 0) (hu : uτ ≠ 0)
    (hy : y ≠ 0) (hC : CL ≠ 0) (hη : η ^ 4 = ν ^ 3 / (uτ ^ 3 / (κ * y))) :
    (η / (ν / uτ)) ^ 4 = κ * (y * uτ / ν) ∧
      (η / (CL * y)) ^ 4 = (1 / CL) ^ 4 * (κ / (y * uτ / ν) ^ 3) := by
  constructor
  · rw [div_pow, hη]
    field_ring
  · rw [div_pow, hη]
    field_ring

/-! ### Pipe flow -/

/-- Eqs. (7.93)–(7.94): the bulk velocity of pipe flow, `Ū = (πR²)⁻¹ ∫₀^R ⟨U⟩ 2πr dr`. -/
def pipeBulk (U : ℝ → ℝ) (R : ℝ) : ℝ := (∫ r in (0 : ℝ)..R, U r * (2 * π * r)) / (π * R ^ 2)

/-- Eqs. (7.95)–(7.96): `Re = ŪD/ν = 2Ūδ/ν` with `D = 2δ`, `δ = R`, and the wall distance
`y ≡ R − r`. -/
theorem pipe_Re (Ub δ ν : ℝ) : Ub * (2 * δ) / ν = 2 * Ub * δ / ν := by
  ring

/-- Eq. (7.94): uniform flow has bulk velocity equal to its value. -/
theorem pipeBulk_const (c R : ℝ) (hR : R ≠ 0) : pipeBulk (fun _ => c) R = c := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp only [pipeBulk]
  have e : (fun r : ℝ => c * (2 * π * r)) = fun r => (2 * π * c) * r := by
    funext r
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_id]
  field_ring

/-- Eq. (7.98): Prandtl's friction law for smooth pipes, `1/√f = 2.0 log₁₀(f^{1/2}Re) − 0.8`
(a relation between `f` and `Re`). -/
def PrandtlFriction (f Re : ℝ) : Prop :=
  1 / Real.sqrt f = 2.0 * Real.logb 10 (Real.sqrt f * Re) - 0.8

/-- Eq. (7.106): the logarithmic defect law with `B₁ = 0`, `(U₀ − ⟨U⟩)/u_τ = −(1/κ) ln(y/R)`. -/
def logDefectProfile (U0 uτ κ R y : ℝ) : ℝ := U0 + uτ / κ * Real.log (y / R)

/-- `∫₀¹ (−ln η)(1 − η) dη = 3/4`: the integrand is the derivative of the continuous function
`η − η ln η + ½η² ln η − ¼η²`, and it is nonnegative on `(0, 1)`, hence integrable. -/
theorem integral_neg_log_mul_one_sub : ∫ η in (0 : ℝ)..1, -Real.log η * (1 - η) = 3 / 4 := by
  have hml : Continuous fun η : ℝ => η * Real.log η := Real.continuous_mul_log
  have hc : Continuous fun η : ℝ => η - η * Real.log η + η / 2 * (η * Real.log η) - η ^ 2 / 4 :=
    ((continuous_id'.sub hml).add ((continuous_id'.div_const 2).mul hml)).sub
      ((continuous_id'.pow 2).div_const 4)
  have hderiv : ∀ η ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun η : ℝ => η - η * Real.log η + η / 2 * (η * Real.log η) - η ^ 2 / 4)
      (-Real.log η * (1 - η)) η := by
    intro η hη
    have hη0 : η ≠ 0 := hη.1.ne'
    have hl : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log η + η * η⁻¹) η :=
      (hasDerivAt_id' η).mul (Real.hasDerivAt_log hη0)
    have h := (((hasDerivAt_id' η).sub hl).add (((hasDerivAt_id' η).div_const 2).mul hl)).sub
      ((hasDerivAt_pow 2 η).div_const 4)
    refine h.congr_deriv ?_
    field_ring
  have hint : IntervalIntegrable (fun η : ℝ => -Real.log η * (1 - η)) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn hderiv
        fun η hη => mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hη.1.le hη.2.le))
          (by linarith [hη.2]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hderiv
    hint]
  norm_num

/-- Eq. (7.107) (Exercise 7.14): with the logarithmic defect law (7.106) and `η = y/R = 1 − r/R`,
`(U₀ − Ū)/u_τ = (2/R²)∫₀ᴿ ((U₀ − ⟨U⟩)/u_τ) r dr = 2∫₀¹ −κ⁻¹ ln η (1 − η) dη = 3/(2κ)`, which is
between `3.65` and `3.67` (`≈ 3.66`) for `κ = 0.41`. -/
theorem pipe_defect_value (κ : ℝ) :
    2 * ∫ η in (0 : ℝ)..1, -(1 / κ) * Real.log η * (1 - η) = 3 / (2 * κ) ∧
      3.65 < 3 / (2 * (0.41 : ℝ)) ∧ 3 / (2 * (0.41 : ℝ)) < 3.67 := by
  have e : ∀ η : ℝ, -(1 / κ) * Real.log η * (1 - η) = 1 / κ * (-Real.log η * (1 - η)) :=
    fun η => by ring
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_neg_log_mul_one_sub]
  ring

/-- Eq. (7.108): the log law in pipe flow, `u⁺ = (1/κ) ln(yu_τ/ν) + B` with `y = R − r`. -/
def pipeLogLaw (κ B uτ ν R r : ℝ) : ℝ := 1 / κ * Real.log ((R - r) * uτ / ν) + B

/-- Eqs. (7.111)–(7.112): if the gradient `u_τ/(κȳ)` of the log law equals `Ū/δ` at `ȳ`, then
`ȳ/δ = (1/κ)(u_τ/Ū) = (1/κ)(f/8)^{1/2}` and `ȳ⁺ = Re f/(16κ)` (using `(u_τ/Ū)² = f/8`, (7.104)). -/
theorem ybar_location (uτ κ yb δ Ub ν f Re : ℝ) (hκ : κ ≠ 0) (hy : yb ≠ 0) (hδ : δ ≠ 0)
    (hU : Ub ≠ 0) (hν : ν ≠ 0) (h : uτ / (κ * yb) = Ub / δ) (hf : (uτ / Ub) ^ 2 = f / 8)
    (hRe : Re = Ub * (2 * δ) / ν) :
    yb / δ = uτ / (κ * Ub) ∧ yb / (ν / uτ) = Re * f / (16 * κ) := by
  rw [div_eq_div_iff (mul_ne_zero hκ hy) hδ] at h
  have hyb : yb = uτ * δ / (κ * Ub) := by
    rw [eq_div_iff (mul_ne_zero hκ hU)]
    linear_combination -h
  have hf' : f = 8 * (uτ / Ub) ^ 2 := by linarith
  constructor
  · rw [hyb]
    field_ring
  · rw [hyb, hRe, hf']
    field_ring

/-- Eqs. (7.113)–(7.115) and (7.118): for a rough wall the mean velocity gradient is
`d⟨U⟩/dy = (u_τ/y) Φ̄(y/δ_ν, y/δ, s/δ_ν)`; in the inner layer the smooth-wall limit is
`(u_τ/y)Φ_I(y/δ_ν)` and the fully rough limit is `(u_τ/y)Φ_R(y/s)`. -/
def roughGradient (uτ y δν δ s : ℝ) (Φbar : ℝ → ℝ → ℝ → ℝ) : ℝ := uτ / y * Φbar (y / δν) (y / δ) (s / δν)

/-- Eqs. (7.116)–(7.117): the additive constant of the log law is
`B ≡ lim_{y*→∞} [f_w(y*) − (1/κ) ln y*]`, with `f_w` from Eq. (7.38). -/
def IsLogLawConstant (ΦI : ℝ → ℝ) (κ B : ℝ) : Prop :=
  Tendsto (fun ys => lawOfWall ΦI ys - 1 / κ * Real.log ys) atTop (nhds B)

/-- Eqs. (7.119)–(7.120): the fully rough constant `B₂ ≡ lim_{y*→∞}[∫₀^{y*} Φ_R(y)/y dy − (1/κ) ln y*]`
(in the variable `y/s`). -/
def IsRoughLogConstant (ΦR : ℝ → ℝ) (κ B2 : ℝ) : Prop :=
  Tendsto (fun ys => (∫ y in (0 : ℝ)..ys, ΦR y / y) - 1 / κ * Real.log ys) atTop (nhds B2)

/-- Eqs. (7.116) and (7.121)–(7.122): the rough-wall log law `u⁺ = (1/κ) ln(y/s) + B̃(s/δ_ν)` reduces
to the smooth-wall law `u⁺ = (1/κ) ln(y/δ_ν) + B` when `B̃ = B + (1/κ) ln(s/δ_ν)`. -/
theorem rough_smooth_limit (κ B y s δν : ℝ) (hy : 0 < y) (hs : 0 < s) (hν : 0 < δν) :
    1 / κ * Real.log (y / s) + (B + 1 / κ * Real.log (s / δν))
      = 1 / κ * Real.log (y / δν) + B := by
  rw [Real.log_div hy.ne' hs.ne', Real.log_div hs.ne' hν.ne', Real.log_div hy.ne' hν.ne']
  ring

/-- Eqs. (7.119), (7.123) and (7.124): with the fully rough log law on the axis,
`U₀/u_τ = (1/κ) ln(R/s) + B₂` (so `B̃ = B₂`), the bulk relation (7.107) and `f = 8(u_τ/Ū)²`,
the friction factor is `f = 8[(1/κ) ln(R/s) + B₂ − 3/(2κ)]^{−2}`, independent of `Re`. -/
theorem rough_friction (κ B2 R s U0 Ub uτ f : ℝ) (hu : uτ ≠ 0)
    (h0 : U0 / uτ = 1 / κ * Real.log (R / s) + B2) (hd : (U0 - Ub) / uτ = 3 / (2 * κ))
    (hf : f = 8 * (uτ / Ub) ^ 2) :
    f = 8 * ((1 / κ * Real.log (R / s) + B2 - 3 / (2 * κ)) ^ 2)⁻¹ := by
  have hUb : Ub / uτ = 1 / κ * Real.log (R / s) + B2 - 3 / (2 * κ) := by
    rw [← h0, ← hd]
    field_ring
  rw [hf, ← hUb, ← inv_pow, inv_div]

/-! ### Boundary layers -/

/-- Eq. (7.125): in the free stream, Bernoulli `p₀ + ½ρU₀² = const` gives
`−dp₀/dx = ρU₀ dU₀/dx`. -/
theorem freestream_bernoulli {p0 U0 : ℝ → ℝ} {p0' U0' x ρ : ℝ} (hp : HasDerivAt p0 p0' x)
    (hU : HasDerivAt U0 U0' x) (hB : HasDerivAt (fun x => p0 x + 1 / 2 * ρ * U0 x ^ 2) 0 x) :
    -p0' = ρ * U0 x * U0' := by
  have h := hp.add ((hU.pow 2).const_mul (1 / 2 * ρ))
  have e := h.unique hB
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at e
  linear_combination -e

/-- Eq. (7.126): the displacement thickness `δ* ≡ ∫₀^∞ (1 − ⟨U⟩/U₀) dy` (over `[0, Y]`). -/
def displacementThickness (U : ℝ → ℝ) (U0 Y : ℝ) : ℝ := ∫ y in (0 : ℝ)..Y, (1 - U y / U0)

/-- Eq. (7.127): the momentum thickness `θ ≡ ∫₀^∞ (⟨U⟩/U₀)(1 − ⟨U⟩/U₀) dy` (over `[0, Y]`). -/
def momentumThickness (U : ℝ → ℝ) (U0 Y : ℝ) : ℝ := ∫ y in (0 : ℝ)..Y, U y / U0 * (1 - U y / U0)

/-- Eq. (7.128): the boundary-layer Reynolds numbers `Re_x`, `Re_δ`, `Re_δ*`, `Re_θ` all have the
form `U₀ℓ/ν`. -/
def lengthRe (U0 l ν : ℝ) : ℝ := U0 * l / ν

/-- Eq. (7.139): the shape factor `H ≡ δ*/θ`. -/
def shapeFactor (δstar θ : ℝ) : ℝ := δstar / θ

/-- Eqs. (7.126)–(7.127): a uniform-velocity profile has zero displacement and momentum
thickness. -/
theorem thicknesses_uniform (U0 Y : ℝ) (hU : U0 ≠ 0) :
    displacementThickness (fun _ => U0) U0 Y = 0 ∧ momentumThickness (fun _ => U0) U0 Y = 0 := by
  simp only [displacementThickness, momentumThickness, div_self hU, sub_self, mul_zero,
    intervalIntegral.integral_zero, and_self]

/-- Eqs. (7.129) and (7.132): at the wall `⟨v²⟩ = 0`, so `⟨p⟩ + ρ⟨v²⟩ = p₀` (7.129) gives
`p_w = p₀`; and since the convective terms vanish there (`⟨U⟩ = ⟨V⟩ = 0`), Eq. (7.130) with zero
pressure gradient gives `(1/ρ)∂τ/∂y = 0` at `y = 0` (7.132). -/
theorem bl_wall_relations (ρ pw p0 vv Uw Vw Ux Uy τy : ℝ) (h129 : pw + ρ * vv = p0) (hvv : vv = 0)
    (h130 : Uw * Ux + Vw * Uy = τy / ρ + 0) (hU : Uw = 0) (hV : Vw = 0) :
    pw = p0 ∧ τy / ρ = 0 := by
  subst hvv hU hV
  constructor <;> linarith

section BL

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (7.130)–(7.131): with the total shear stress `τ = ρν ∂⟨U⟩/∂y − ρ⟨uv⟩` (7.131) and the
free-stream pressure gradient `−(1/ρ)dp₀/dx = U₀ dU₀/dx` (7.125), the boundary-layer momentum
equation `U ∂U/∂x + V ∂U/∂y = ν ∂²U/∂y² − ∂⟨uv⟩/∂y − (1/ρ)dp₀/dx` becomes
`U ∂U/∂x + V ∂U/∂y = (1/ρ)∂τ/∂y + U₀ dU₀/dx` (7.130). -/
theorem bl_total_stress {ρ ν : ℝ} (hρ : ρ ≠ 0) (U V uv τ dp0 U0dU0 : F)
    (hm : U * K.dx 0 U + V * K.dx 1 U = cst ν * K.dx 1 (K.dx 1 U) - K.dx 1 uv - cst ρ⁻¹ * dp0)
    (hb : -(cst ρ⁻¹ * dp0) = U0dU0) (hτ : τ = cst ρ * cst ν * K.dx 1 U - cst ρ * uv) :
    U * K.dx 0 U + V * K.dx 1 U = cst ρ⁻¹ * K.dx 1 τ + U0dU0 := by
  have hk : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  rw [hτ]
  field_expand
  linear_combination hm + hb - (cst ν * K.dx 1 (K.dx 1 U) - K.dx 1 uv) * hk

/-- Eq. (7.137): from mean continuity and the boundary-layer momentum equation (7.130)
(with `U₀` a function of `x` only),
`∂[U(U₀ − U)]/∂x + ∂[V(U₀ − U)]/∂y + (U₀ − U) dU₀/dx = −(1/ρ)∂τ/∂y`. -/
theorem karman_integrand {ρ : ℝ} (U V U0 τ : F) (hc : K.dx 0 U + K.dx 1 V = 0)
    (hy : K.dx 1 U0 = 0)
    (hm : U * K.dx 0 U + V * K.dx 1 U = cst ρ⁻¹ * K.dx 1 τ + U0 * K.dx 0 U0) :
    K.dx 0 (U * (U0 - U)) + K.dx 1 (V * (U0 - U)) + (U0 - U) * K.dx 0 U0
      = -(cst ρ⁻¹ * K.dx 1 τ) := by
  field_expand
  linear_combination (U0 - U) * hc + V * hy - hm

end BL

/-- Eqs. (7.133)–(7.134): the momentum-integral equation for a zero-pressure-gradient boundary
layer, `τ_w = ρU₀² dθ/dx`, gives the skin-friction coefficient `c_f ≡ τ_w/(½ρU₀²) = 2 dθ/dx`. -/
theorem skin_friction_momentum (ρ U0 dθdx : ℝ) (hρ : ρ ≠ 0) (hU : U0 ≠ 0) :
    ρ * U0 ^ 2 * dθdx / (1 / 2 * ρ * U0 ^ 2) = 2 * dθdx := by
  field_ring

/-- Eq. (7.135): the Blasius thicknesses `δ/x ≈ 4.9Re_x^{−1/2}`, `δ*/δ ≈ 0.35`, `θ/δ ≈ 0.14`. -/
def blasiusThicknesses (x Rex : ℝ) : ℝ × ℝ × ℝ :=
  (4.9 * x / Real.sqrt Rex, 0.35 * (4.9 * x / Real.sqrt Rex), 0.14 * (4.9 * x / Real.sqrt Rex))

/-- Eqs. (7.134)–(7.136): if `θ = C(νx/U₀)^{1/2}` (Blasius: `C ≈ 0.664`; cf. (7.135),
`θ/x ≈ 0.14 × 4.9 Re_x^{−1/2}`), then `c_f = 2 dθ/dx = C(ν/(U₀x))^{1/2} = C Re_x^{−1/2}` (7.136);
here `a = ν/U₀`. -/
theorem blasius_skin_friction (C a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun x => C * Real.sqrt (a * x)) (C * (a / (2 * Real.sqrt (a * x)))) x ∧
      2 * (C * (a / (2 * Real.sqrt (a * x)))) = C * Real.sqrt (a / x) := by
  have hax : a * x ≠ 0 := (mul_pos ha hx).ne'
  constructor
  · have h := (((hasDerivAt_id' x).const_mul a).sqrt hax).const_mul C
    refine h.congr_deriv ?_
    simp only [mul_one]
  · have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hs1 : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 := mul_inv_cancel₀ hsa.ne'
    have hsa2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    linear_combination (C * (Real.sqrt x)⁻¹ * Real.sqrt a) * hs1
      - (C * (Real.sqrt x)⁻¹ * (Real.sqrt a)⁻¹) * hsa2

/-- Eq. (7.138): with pressure gradient the momentum-integral equation
`τ_w/ρ = d(U₀²θ)/dx + δ*U₀ dU₀/dx` gives `c_f = 2 dθ/dx + (4θ + 2δ*)(1/U₀)dU₀/dx`. -/
theorem momentum_integral_pressure (θ δs U0 θ' U0' : ℝ) (hU : U0 ≠ 0) :
    (2 * U0 * U0' * θ + U0 ^ 2 * θ' + δs * U0 * U0') / (1 / 2 * U0 ^ 2)
      = 2 * θ' + (4 * θ + 2 * δs) * (U0' / U0) := by
  field_ring

/-- Eqs. (7.151)–(7.152): Coles' friction law `U₀/u_τ = (1/κ) ln(δu_τ/ν) + B + 2Π/κ` written with
`Re_δ = U₀δ/ν`, using `δu_τ/ν = Re_δ (u_τ/U₀)`. -/
theorem coles_friction_law (κ B Pw U0 uτ δ ν : ℝ) (hU : U0 ≠ 0) (hν : ν ≠ 0) :
    1 / κ * Real.log (δ * uτ / ν) + B + 2 * Pw / κ
      = 1 / κ * Real.log ((U0 * δ / ν) * (uτ / U0)) + B + 2 * Pw / κ := by
  rw [show (U0 * δ / ν) * (uτ / U0) = δ * uτ / ν by field_ring]

/-- Eq. (7.153): the Schultz-Grunow formula `c_f = 0.370(log₁₀ Re_x)^{−2.584}`. -/
def schultzGrunow (Rex : ℝ) : ℝ := 0.370 * Real.logb 10 Rex ^ (-2.584 : ℝ)

/-- Eq. (7.158): the Zagarola–Perry–Smits fit `α = 1.085/ln Re + 6.535/(ln Re)²` for the
power-law exponent. -/
def zpsAlpha (Re : ℝ) : ℝ := 1.085 / Real.log Re + 6.535 / Real.log Re ^ 2

/-! ### Matching the inner and outer layers -/

/-- Functions with equal derivatives on `(0, ∞)` differ by a constant there (proved through
`t ↦ f(eᵗ)` and `is_const_of_deriv_eq_zero`). -/
theorem eq_of_hasDerivAt_pos {f φ f' : ℝ → ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hφ : ∀ y, 0 < y → HasDerivAt φ (f' y) y) {y : ℝ} (hy : 0 < y) :
    f y - φ y = f 1 - φ 1 := by
  have hd : ∀ t, HasDerivAt (fun t => f (Real.exp t) - φ (Real.exp t)) 0 t := fun t => by
    have h1 := (hf _ (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
    have h2 := (hφ _ (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  have e : f (Real.exp (Real.log y)) - φ (Real.exp (Real.log y))
      = f (Real.exp 0) - φ (Real.exp 0) := hc (Real.log y) 0
  rw [Real.exp_log hy, Real.exp_zero] at e
  exact e

/-- Eqs. (7.161) and (7.163): a solution of `y f′(y) = c` on `y > 0` is `f(y) = c ln y + f(1)`. -/
theorem log_solution {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (h : ∀ y, 0 < y → y * f' y = c) {y : ℝ} (hy : 0 < y) : f y = c * Real.log y + f 1 := by
  have hφ : ∀ s, 0 < s → HasDerivAt (fun s => c * Real.log s) (f' s) s := fun s hs =>
    ((Real.hasDerivAt_log hs.ne').const_mul c).congr_deriv (by
      linear_combination (-s⁻¹) * h s hs + f' s * mul_inv_cancel₀ hs.ne')
  have e : f y - c * Real.log y = f 1 - c * Real.log 1 := eq_of_hasDerivAt_pos hf hφ hy
  rw [Real.log_one, mul_zero, sub_zero] at e
  linear_combination e

/-- Eqs. (7.162) and (7.165): a solution of `y f′(y) = αCy^α` on `y > 0` is
`f(y) = Cy^α + b` with `b = f(1) − C`. -/
theorem power_solution {f f' : ℝ → ℝ} {α C : ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (h : ∀ y, 0 < y → y * f' y = α * C * y ^ α) {y : ℝ} (hy : 0 < y) :
    f y = C * y ^ α + (f 1 - C) := by
  have hφ : ∀ s, 0 < s → HasDerivAt (fun s => C * s ^ α) (f' s) s := fun s hs => by
    have hs1 : s * s ^ (α - 1) = s ^ α := by
      have e := Real.rpow_add hs 1 (α - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (α - 1) = α by ring] at e
      exact e.symm
    exact ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul C).congr_deriv (by
      linear_combination (-s⁻¹) * h s hs + (α * C * s⁻¹) * hs1
        + (f' s - α * C * s ^ (α - 1)) * mul_inv_cancel₀ hs.ne')
  have e : f y - C * y ^ α = f 1 - C * (1 : ℝ) ^ α := eq_of_hasDerivAt_pos hf hφ hy
  rw [Real.one_rpow, mul_one] at e
  linear_combination e

/-- Eqs. (7.154)–(7.155) and (7.159)–(7.160): if the inner law `⟨U⟩ = u_τ f_I(y/δ_ν)` and the
outer law `⟨U⟩ = U₀ − u_o F_o(y/δ)` hold simultaneously, then
`f_I(y⁺) = U₀/u_τ − (u_o/u_τ)F_o(η)` (7.159) and, differentiating,
`y⁺ df_I/dy⁺ = −(u_o/u_τ) η dF_o/dη` (7.160). -/
theorem matching_condition {fI Fo : ℝ → ℝ} {uτ uo U0 δν δ y dfI dFo : ℝ} (hu : uτ ≠ 0)
    (heq : ∀ s, uτ * fI (s / δν) = U0 - uo * Fo (s / δ))
    (hfI : HasDerivAt fI dfI (y / δν)) (hFo : HasDerivAt Fo dFo (y / δ)) :
    fI (y / δν) = U0 / uτ - uo / uτ * Fo (y / δ) ∧
      y / δν * dfI = -(uo / uτ) * (y / δ) * dFo := by
  constructor
  · linear_combination uτ⁻¹ * heq y - fI (y / δν) * mul_inv_cancel₀ hu
  · have hL : HasDerivAt (fun s => uτ * fI (s / δν)) (uτ * (dfI * (1 / δν))) y :=
      (hfI.comp y ((hasDerivAt_id' y).div_const δν)).const_mul uτ
    have hR : HasDerivAt (fun s => uτ * fI (s / δν)) (-(uo * (dFo * (1 / δ)))) y := by
      have h := ((hFo.comp y ((hasDerivAt_id' y).div_const δ)).const_mul uo).const_sub U0
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => heq s)
    have hd := hL.unique hR
    linear_combination (y * uτ⁻¹) * hd - y * δν⁻¹ * dfI * mul_inv_cancel₀ hu

/-- Eqs. (7.161) and (7.163): `y⁺ df_I/dy⁺ = 1/κ` gives the log law `f_I = (1/κ) ln y⁺ + B`
with `B = f_I(1)`. -/
theorem inner_log_law {fI fI' : ℝ → ℝ} {κ : ℝ} (hf : ∀ y, 0 < y → HasDerivAt fI (fI' y) y)
    (h161 : ∀ y, 0 < y → y * fI' y = 1 / κ) {yp : ℝ} (hy : 0 < yp) :
    fI yp = 1 / κ * Real.log yp + fI 1 :=
  log_solution hf h161 hy

/-- Eqs. (7.160)–(7.161) and (7.164): combined with (7.160), `y⁺ f_I′ = 1/κ` gives
`η F_o′ = −u_τ/(u_oκ)`, so `F_o(η) = −(u_τ/(u_oκ)) ln η + F_o(1)`, i.e.
`F_o = (u_τ/u_o)[−(1/κ) ln η + B₁]` with `B₁ = (u_o/u_τ)F_o(1)`. -/
theorem outer_log_law {Fo Fo' : ℝ → ℝ} {κ uτ uo : ℝ} (hu : uτ ≠ 0) (huo : uo ≠ 0)
    (hF : ∀ η, 0 < η → HasDerivAt Fo (Fo' η) η)
    (h160 : ∀ η, 0 < η → -(uo / uτ) * (η * Fo' η) = 1 / κ) {η : ℝ} (hη : 0 < η) :
    Fo η = -(uτ / (uo * κ)) * Real.log η + Fo 1 := by
  have h' : ∀ s, 0 < s → s * Fo' s = -(uτ / (uo * κ)) := fun s hs => by
    linear_combination (-(uτ * uo⁻¹)) * h160 s hs - s * Fo' s * (uo * uo⁻¹) * mul_inv_cancel₀ hu
      - s * Fo' s * mul_inv_cancel₀ huo
  exact log_solution hF h' hη

/-- Eqs. (7.162) and (7.165): `y⁺ df_I/dy⁺ = αC(y⁺)^α` gives `f_I = C(y⁺)^α + b`. -/
theorem inner_power_law {fI fI' : ℝ → ℝ} {α C : ℝ} (hf : ∀ y, 0 < y → HasDerivAt fI (fI' y) y)
    (h162 : ∀ y, 0 < y → y * fI' y = α * C * y ^ α) {yp : ℝ} (hy : 0 < yp) :
    fI yp = C * yp ^ α + (fI 1 - C) :=
  power_solution hf h162 hy

/-- Eqs. (7.160), (7.162) and (7.167): with `y⁺ = (δ/δ_ν)η`, the matching condition gives
`η F_o′ = −αC_Fη^α` with `C_F ≡ C(u_τ/u_o)(δ/δ_ν)^α`. -/
theorem outer_power_rate (uτ uo C α δ δν η X : ℝ) (hu : uτ ≠ 0) (huo : uo ≠ 0) (hη : 0 < η)
    (hd : 0 < δ / δν) (h : -(uo / uτ) * X = α * C * (δ / δν * η) ^ α) :
    X = -(α * (C * (uτ / uo) * (δ / δν) ^ α) * η ^ α) := by
  rw [Real.mul_rpow hd.le hη.le] at h
  linear_combination (-(uτ * uo⁻¹)) * h - X * (uo * uo⁻¹) * mul_inv_cancel₀ hu
    - X * mul_inv_cancel₀ huo

/-- Eq. (7.166): `η F_o′ = −αC_Fη^α` gives `F_o(η) = b₁ − C_Fη^α` with `b₁ = F_o(1) + C_F`. -/
theorem outer_power_law {Fo Fo' : ℝ → ℝ} {α CF : ℝ} (hF : ∀ η, 0 < η → HasDerivAt Fo (Fo' η) η)
    (h : ∀ η, 0 < η → η * Fo' η = -(α * CF * η ^ α)) {η : ℝ} (hη : 0 < η) :
    Fo η = (Fo 1 + CF) - CF * η ^ α := by
  have h' : ∀ s, 0 < s → s * Fo' s = α * (-CF) * s ^ α := fun s hs => by
    rw [h s hs]
    ring
  have e := power_solution hF h' hη
  linear_combination e

/-- Eqs. (7.167)–(7.168): the power laws match identically, `u_τ[C(y⁺)^α + b] =
U₀ − u_o[b₁ − C_Fη^α]` with `y⁺ = (δ/δ_ν)η`, when `C_F = C(u_τ/u_o)(δ/δ_ν)^α` and
`b₁ = (U₀ − bu_τ)/u_o`. -/
theorem matching_power_constants (uτ uo U0 C b α δ δν η : ℝ) (hη : 0 < η) (hd : 0 < δ / δν)
    (huo : uo ≠ 0) :
    uτ * (C * (δ / δν * η) ^ α + b)
      = U0 - uo * ((U0 - b * uτ) / uo - C * (uτ / uo) * (δ / δν) ^ α * η ^ α) := by
  rw [Real.mul_rpow hd.le hη.le]
  linear_combination (U0 - b * uτ - C * uτ * ((δ / δν) ^ α * η ^ α)) * mul_inv_cancel₀ huo

/-- Eq. (7.169): a universal power law with `b = 0` evaluated on the axis,
`U₀/u_τ = C(δu_τ/ν)^α`, i.e. `X = C(Re₀/X)^α` with `X = U₀/u_τ` and `Re₀ = U₀δ/ν`, gives the
friction law `u_τ/U₀ = b₂ Re₀^{−α/(1+α)}` with `b₂ = C^{−1/(1+α)}`. -/
theorem universal_power_friction (C α X Rd : ℝ) (hC : 0 < C) (hX : 0 < X) (hR : 0 < Rd)
    (hα : 0 < 1 + α) (h : X = C * (Rd / X) ^ α) :
    X⁻¹ = C ^ (-(1 / (1 + α))) * Rd ^ (-(α / (1 + α))) := by
  have hXa : 0 < X ^ α := Real.rpow_pos_of_pos hX α
  have hXa0 := hXa.ne'
  rw [Real.div_rpow hR.le hX.le] at h
  have h1 : X ^ (1 + α) = C * Rd ^ α := by
    rw [Real.rpow_add hX, Real.rpow_one]
    nth_rw 1 [h]
    field_ring
  have h2 : X = (C * Rd ^ α) ^ (1 + α)⁻¹ := by
    rw [← h1, Real.rpow_rpow_inv hX.le hα.ne']
  have hpos : 0 ≤ C * Rd ^ α := (mul_pos hC (Real.rpow_pos_of_pos hR α)).le
  rw [h2, ← Real.rpow_neg hpos, Real.mul_rpow hC.le (Real.rpow_pos_of_pos hR α).le,
    ← Real.rpow_mul hR.le]
  congr 2 <;> ring

/-- Eq. (7.170): with `α = 1/7` the exponent in (7.169) is `−1/8`, so (neglecting the variation of
`U₀/Ū`) `f = 8(u_τ/Ū)² ∝ Re^{−1/4}` — the Blasius resistance formula `f = b₃Re^{−1/4}`. -/
theorem blasius_resistance_exponent (Rd : ℝ) (hR : 0 < Rd) :
    -((1 / 7 : ℝ) / (1 + 1 / 7)) = -(1 / 8) ∧
      (Rd ^ (-(1 / 8 : ℝ))) ^ 2 = Rd ^ (-(1 / 4 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  congr 1
  norm_num

/-! ### Reynolds-stress budgets -/

/-- Eq. (7.177): in the boundary-layer approximation the kinetic-energy balance is (7.64) plus
mean-flow convection `−(⟨U⟩∂k/∂x + ⟨V⟩∂k/∂y)`; it reduces to (7.64) when the flow is fully
developed (`∂k/∂x = 0`, `⟨V⟩ = 0`). -/
theorem bl_tke_reduces (U V kx ky P εt ν k2 T1 Pi1 : ℝ) (hx : kx = 0) (hV : V = 0) :
    -(U * kx + V * ky) + P - εt + ν * k2 - T1 - Pi1 = P - εt + ν * k2 - T1 - Pi1 := by
  subst hx hV
  ring

/-- Eqs. (7.179), (7.182) and (7.197): the half trace of the production tensor is the production,
`½Pᵢᵢ = P = −⟨uᵢuⱼ⟩∂⟨Uᵢ⟩/∂xⱼ` (with `Gᵢⱼ = ∂⟨Uᵢ⟩/∂xⱼ`). -/
theorem production_trace (R G : Ten) :
    (production R G 0 0 + production R G 1 1 + production R G 2 2) / 2
      = -∑ i, ∑ j, R i j * G i j := by
  simp only [production, Fin.sum_univ_three]
  ring

/-- Eq. (7.198): in simple shear (`∂U₁/∂x₂ = S` the only gradient) with `⟨vw⟩ = 0`, the
remaining entries of the production tensor are `P₁₃ = P₂₃ = 0` and `P₂₁ = −⟨v²⟩S`. -/
theorem production_shear_matrix (R : Ten) (S : ℝ) (G : Ten)
    (hG : ∀ i j, G i j = if i = 0 ∧ j = 1 then S else 0) (hvw : R 2 1 = 0) :
    production R G 0 2 = 0 ∧ production R G 1 2 = 0 ∧ production R G 1 0 = -R 1 1 * S := by
  simp only [production, Fin.sum_univ_three, hG]
  refine ⟨?_, ?_, ?_⟩ <;> simp [hvw]

set_option maxHeartbeats 1000000 in
/-- Eq. (7.199): in terms of the anisotropy `aᵢⱼ = ⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ`, the production tensor is
`Pᵢⱼ = −⅔k(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ) − aᵢₖ∂⟨Uⱼ⟩/∂xₖ − aⱼₖ∂⟨Uᵢ⟩/∂xₖ`. -/
theorem production_anisotropy (a G : Ten) (k : ℝ) (i j : Fin 3) :
    production (fun p q => a p q + 2 / 3 * k * kd p q) G i j
      = -(2 / 3) * k * (G i j + G j i) - ∑ m, (a i m * G j m + a j m * G i m) := by
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [production, Fin.sum_univ_three, pope_idx] <;>
    ring

section StressFields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (7.181), before averaging: `2ν(∂uᵢ/∂xₖ)(∂uⱼ/∂xₖ)`, whose mean is the dissipation tensor. -/
def dissipTensor (ν : ℝ) (u : Fin 3 → F) (i j : Fin 3) : F :=
  2 * cst ν * ∑ k, K.dx k (u i) * K.dx k (u j)

/-- Eq. (7.180), before averaging: `−(1/ρ)(uᵢ ∂p′/∂xⱼ + uⱼ ∂p′/∂xᵢ)`. -/
def velPressGrad (ρ : ℝ) (u : Fin 3 → F) (p : F) (i j : Fin 3) : F :=
  -(cst ρ⁻¹ * (u i * K.dx j p + u j * K.dx i p))

/-- Eq. (7.183): for a solenoidal fluctuation `½Πᵢᵢ = −(1/ρ)∂(uᵢp′)/∂xᵢ`. -/
theorem velPressGrad_trace (ρ : ℝ) (u : Fin 3 → F) (p : F) (hu : K.div u = 0) :
    (velPressGrad K ρ u p 0 0 + velPressGrad K ρ u p 1 1 + velPressGrad K ρ u p 2 2) * cst (1 / 2)
      = -(cst ρ⁻¹ * ∑ i, K.dx i (u i * p)) := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have h := adv_conservative K u hu p
  simp only [FieldCalculus.adv] at h
  rw [← h]
  simp only [velPressGrad, Fin.sum_univ_three]
  linear_combination (-(cst ρ⁻¹ * (u 0 * K.dx 0 p + u 1 * K.dx 1 p + u 2 * K.dx 2 p))) * hh

/-- Eq. (7.187), before averaging: the pressure–rate-of-strain `(p′/ρ)(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ)`; it is
traceless for a solenoidal fluctuation. -/
def pressStrain (ρ : ℝ) (u : Fin 3 → F) (p : F) (i j : Fin 3) : F :=
  cst ρ⁻¹ * p * (K.dx j (u i) + K.dx i (u j))

/-- Eq. (7.187): `Rᵢᵢ = 0` for `∇·u = 0`. -/
theorem pressStrain_trace (ρ : ℝ) (u : Fin 3 → F) (p : F) (hu : K.div u = 0) :
    pressStrain K ρ u p 0 0 + pressStrain K ρ u p 1 1 + pressStrain K ρ u p 2 2 = 0 := by
  simp only [pressStrain]
  simp only [FieldCalculus.div, Fin.sum_univ_three] at hu
  linear_combination (2 * (cst ρ⁻¹ * p)) * hu

end StressFields

section StressAvg

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F}

/-- Eq. (7.189): with `U = ⟨U⟩ + u`, `D/Dt = ∂/∂t + U·∇` and `D̄/D̄t = ∂/∂t + ⟨U⟩·∇`, for a
solenoidal fluctuation `⟨uᵢ Duⱼ/Dt + uⱼ Duᵢ/Dt⟩ = D̄⟨uᵢuⱼ⟩/D̄t + ∂⟨uᵢuⱼuₖ⟩/∂xₖ`. -/
theorem stress_material_derivative (A : ReynoldsAvg K) (Ub u : Fin 3 → F)
    (hUb : ∀ k, A.avg (Ub k) = Ub k) (hu : K.div u = 0) (i j : Fin 3) :
    A.avg (u i * K.matD (fun k => Ub k + u k) (u j) + u j * K.matD (fun k => Ub k + u k) (u i))
      = K.matD Ub (A.avg (u i * u j)) + ∑ k, K.dx k (A.avg (u i * u j * u k)) := by
  have hpt : u i * K.matD (fun k => Ub k + u k) (u j) + u j * K.matD (fun k => Ub k + u k) (u i)
      = K.dt (u i * u j) + ∑ k, Ub k * K.dx k (u i * u j) + ∑ k, K.dx k (u i * u j * u k) := by
    field_expand at hu ⊢
    linear_combination (-(u i * u j)) * hu
  have hmean : ∀ k X, A.avg (Ub k * X) = Ub k * A.avg X := fun k X => by
    have h := A.avg_mul_avg (Ub k) X
    rwa [hUb k] at h
  rw [hpt, map_add, map_add, A.avg_dt, map_sum, map_sum]
  simp only [hmean, A.avg_dx, FieldCalculus.matD, FieldCalculus.adv]

end StressAvg

/-- Eq. (7.188): in locally isotropic turbulence `εᵢⱼ = ⅔ε̃δᵢⱼ`, whose half trace is `ε̃`. -/
theorem isotropic_dissipation_trace (ε : ℝ) :
    (2 / 3 * ε * kd 0 0 + 2 / 3 * ε * kd 1 1 + 2 / 3 * ε * kd 2 2) / 2 = ε := by
  simp only [pope_idx]
  ring

/-- Eqs. (7.194)–(7.196): the Reynolds-stress flux `T_kij = T⁽ᵘ⁾ + T⁽ᵖ⁾ + T⁽ᵛ⁾` with
`T⁽ᵘ⁾_kij ≡ ⟨uᵢuⱼuₖ⟩`, `T⁽ᵖ⁾_kij ≡ (1/ρ)⟨uᵢp′⟩δⱼₖ + (1/ρ)⟨uⱼp′⟩δᵢₖ` (7.193),
`T⁽ᵛ⁾_kij ≡ −ν∂⟨uᵢuⱼ⟩/∂xₖ`. -/
def stressFlux (ρ ν : ℝ) (uuu : Fin 3 → Fin 3 → Fin 3 → ℝ) (up : Fin 3 → ℝ)
    (dR : Fin 3 → Fin 3 → Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  uuu i j k + (up i * kd j k + up j * kd i k) / ρ - ν * dR k i j

/-- Eqs. (7.194)–(7.197): the half trace of the Reynolds-stress flux is the kinetic-energy flux,
`½T_kii = ½⟨uᵢuᵢuₖ⟩ + ⟨uₖp′⟩/ρ − ν ∂k/∂xₖ` (as in Eq. (5.164)). -/
theorem stressFlux_trace (ρ ν : ℝ) (uuu : Fin 3 → Fin 3 → Fin 3 → ℝ) (up : Fin 3 → ℝ)
    (dR : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    (stressFlux ρ ν uuu up dR k 0 0 + stressFlux ρ ν uuu up dR k 1 1
        + stressFlux ρ ν uuu up dR k 2 2) / 2
      = (uuu 0 0 k + uuu 1 1 k + uuu 2 2 k) / 2 + up k / ρ
        - ν * ((dR k 0 0 + dR k 1 1 + dR k 2 2) / 2) := by
  revert k
  refine fin3_ind ?_ ?_ ?_ <;> simp only [stressFlux, pope_idx]
  all_goals ring

/-- Eq. (7.201): the mean shear rate on a mildly curved surface, `S̄₁₂ = ½(∂U₁/∂x₂ − U₁/R_c)`. -/
def curvedShear (dU1dx2 U1 Rc : ℝ) : ℝ := 1 / 2 * (dU1dx2 - U1 / Rc)

/-- Eq. (7.202): for joint-normal `u, v` with correlation `ρ_uv`, the quadrant-1 probability is
`P₁ = ¼ + (1/2π) sin⁻¹ ρ_uv` (Sheppard's formula, taken here as the definition). -/
def quadrantOne (ρ : ℝ) : ℝ := 1 / 4 + 1 / (2 * π) * Real.arcsin ρ

/-- Eq. (7.202): for `ρ_uv = −½`, `P₁ = 1/6` and `P₂ = ½ − P₁ = 1/3`. -/
theorem quadrant_values : quadrantOne (-1 / 2) = 1 / 6 ∧ 1 / 2 - quadrantOne (-1 / 2) = 1 / 3 := by
  have h : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have h2 : Real.arcsin (-1 / 2) = -(π / 6) := by
    rw [neg_div, Real.arcsin_neg, h]
  have hπ := Real.pi_pos.ne'
  simp only [quadrantOne, h2]
  constructor <;> field_ring

/-! ### Proper orthogonal decomposition (finite-dimensional form) -/

section POD

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)
variable {N : ℕ} (φ : Fin N → Fin N → ℝ) (u a : Fin N → R)

/-- Eqs. (7.203)–(7.205) and (7.212): if `u(x) = Σₙ aₙφₙ(x)` (7.203) with `φₙ` orthonormal on the
`N` points (7.204), then `aₙ = Σₓ φₙ(x)u(x)` (7.205). The points may index the components of a
vector field at the grid points, so the expansion also covers the form (7.212) of the decomposition
of the velocity field at a given time. -/
theorem pod_coeff (hexp : ∀ x, u x = ∑ m, φ m x • a m)
    (horth : ∀ n m, ∑ x, φ n x * φ m x = if n = m then 1 else 0) (n : Fin N) :
    ∑ x, φ n x • u x = a n := by
  simp only [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, horth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Eq. (7.210): the mean square POD coefficient is the projection of the two-point correlation,
`⟨aₙ²⟩ = Σₓ Σ_y ⟨u(x)u(y)⟩φₙ(x)φₙ(y)`. -/
theorem pod_mean_square (hexp : ∀ x, u x = ∑ m, φ m x • a m)
    (horth : ∀ n m, ∑ x, φ n x * φ m x = if n = m then 1 else 0) (n : Fin N) :
    P.E (a n * a n) = ∑ x, ∑ y, P.E (u x * u y) * φ n x * φ n y := by
  rw [← pod_coeff φ u a hexp horth n, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  ring

/-- Eq. (7.213): `Σ_y ⟨u(x)u(y)⟩φₙ(y) = ⟨u(x)aₙ⟩ = Σₘ ⟨aₘaₙ⟩φₘ(x)`. -/
theorem pod_correlation_projection (hexp : ∀ x, u x = ∑ m, φ m x • a m)
    (horth : ∀ n m, ∑ x, φ n x * φ m x = if n = m then 1 else 0) (x n : Fin N) :
    ∑ y, P.E (u x * u y) * φ n y = ∑ m, P.E (a m * a n) * φ m x := by
  have h1 : ∑ y, P.E (u x * u y) * φ n y = P.E (u x * ∑ y, φ n y • u y) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    ring
  rw [h1, pod_coeff φ u a hexp horth n, hexp x, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- Eqs. (7.211) and (7.214)–(7.215): if the `φₙ` are eigenvectors of the two-point correlation,
`Σ_y ⟨u(x)u(y)⟩φₙ(y) = λ⁽ⁿ⁾φₙ(x)` (7.211), the POD coefficients are uncorrelated with
`⟨aₗaₙ⟩ = λ⁽ⁿ⁾δₗₙ` (7.214), so that `λ⁽ⁿ⁾ = ⟨aₙ²⟩` (7.215). -/
theorem pod_uncorrelated (hexp : ∀ x, u x = ∑ m, φ m x • a m)
    (horth : ∀ n m, ∑ x, φ n x * φ m x = if n = m then 1 else 0) (lam : Fin N → ℝ)
    (heig : ∀ x n, ∑ y, P.E (u x * u y) * φ n y = lam n * φ n x) (l n : Fin N) :
    P.E (a l * a n) = if l = n then lam n else 0 := by
  have h : ∀ x, ∑ m, P.E (a m * a n) * φ m x = lam n * φ n x := fun x =>
    (pod_correlation_projection P φ u a hexp horth x n).symm.trans (heig x n)
  have h2 : ∑ x, φ l x * ∑ m, P.E (a m * a n) * φ m x = ∑ x, φ l x * (lam n * φ n x) :=
    Finset.sum_congr rfl fun x _ => by rw [h x]
  have lhs : ∑ x, φ l x * ∑ m, P.E (a m * a n) * φ m x = P.E (a l * a n) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ m, ∑ x, φ l x * (P.E (a m * a n) * φ m x)
        = P.E (a m * a n) * (if l = m then 1 else 0) := fun m => by
      rw [← horth l m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have rhs : ∑ x, φ l x * (lam n * φ n x) = if l = n then lam n else 0 := by
    have e : ∑ x, φ l x * (lam n * φ n x) = lam n * ∑ x, φ l x * φ n x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e, horth l n, mul_ite, mul_one, mul_zero]
  rw [← lhs, h2, rhs]

/-- Eq. (7.216): the two-point correlation in terms of the POD eigenvalues and eigenfunctions,
`⟨u(x)u(y)⟩ = Σₙ λ⁽ⁿ⁾φₙ(x)φₙ(y)`. -/
theorem pod_two_point (hexp : ∀ x, u x = ∑ m, φ m x • a m)
    (horth : ∀ n m, ∑ x, φ n x * φ m x = if n = m then 1 else 0) (lam : Fin N → ℝ)
    (heig : ∀ x n, ∑ y, P.E (u x * u y) * φ n y = lam n * φ n x) (x y : Fin N) :
    P.E (u x * u y) = ∑ n, lam n * φ n x * φ n y := by
  have hu := pod_uncorrelated P φ u a hexp horth lam heig
  rw [hexp x, hexp y, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum]
  have e : ∀ n, P.E (φ m x • a m * φ n y • a n)
      = if m = n then lam m * φ m x * φ m y else 0 := fun n => by
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul, hu]
    split_ifs with h
    · subst h
      ring
    · ring
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end POD

end PopeTF.Ch07
