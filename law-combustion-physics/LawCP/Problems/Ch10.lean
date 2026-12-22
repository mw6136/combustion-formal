import LawCP.Ch10.FlameAerodynamics

/-!
# Aerodynamics of laminar flames (Law, Problems of Chapter 10)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 10.1–10.6.

## Main results

* `p1_sawtooth` — Problem 10.1: the saw-tooth flame, `s_T/s_u° = [1 + (4A/T)²]^{1/2}`.
* `p2_weak_wrinkling`, `p2_curvature_factor`, `p2_curvature_cancels` — Problem 10.2: the
  sinusoidal flame: rigorous weak-wrinkling bounds `1 + A²/4 − A⁴/8 ≤ s_T/s_u° ≤ 1 + A²/4`, and
  the cancellation of the curvature correction over a period.
* `p3_slot_stretch`, `p3_tube_stretch` — Problem 10.3: the stretch of slot and tube Bunsen
  flames with parabolic exit velocity (see the corrigendum in the README for the printed sign of
  the slot flame); the tube flame is unstretched at `r_f = a/√3`.
* `p4_bunsen_tip` — Problem 10.4: the radius of a circular Bunsen tip and the flame height.
* `p5_expanding_flame` — Problem 10.5: the expanding flame, `r + 2L_b ln r − s_b°t = const`.
* `p6_first_integral`, `p6_coupling`, `p6_damkohler`, `p6_log_derivative`,
  `p6_extinction_state` — Problem 10.6: the stagnation flame against an adiabatic wall: the
  wall-attached, incomplete-reaction analysis (first integral, coupling, Damköhler relation and
  extinction condition), in which the reactant leaks through the wall flame in an amount of
  order `T̃_f²/T̃_a`.
-/

namespace LawCP.Problems.Ch10

open Real Filter Topology Set LawCP.Aerodynamics

/-! ### Problem 10.1 -/

/-- Problem 10.1, Eqs. (10.S.1.1)–(10.S.1.2): the saw-tooth flame `f̂ = (4A/T)(x̂ − T/4)` on `[0, T/2]` and
`f̂ = −(4A/T)(x̂ − 3T/4)` on `[T/2, T]` (amplitude `A`, period `T`) has slope `±4A/T`; averaging
`(1 + f̂'²)^{1/2}` over a period gives `s_T/s_u° = [1 + (4A/T)²]^{1/2}`. -/
theorem p1_sawtooth {A T : ℝ} (hT : 0 < T) :
    (∀ x, HasDerivAt (fun x => 4 * A / T * (x - T / 4)) (4 * A / T) x) ∧
      (∀ x, HasDerivAt (fun x => -(4 * A / T) * (x - 3 * T / 4)) (-(4 * A / T)) x) ∧
      4 * A / T * (0 - T / 4) = -A ∧ 4 * A / T * (T / 2 - T / 4) = A ∧
      -(4 * A / T) * (T / 2 - 3 * T / 4) = A ∧ -(4 * A / T) * (T - 3 * T / 4) = -A ∧
      1 / T * ((∫ _ in (0 : ℝ)..T / 2, Real.sqrt (1 + (4 * A / T) ^ 2))
        + ∫ _ in (T / 2)..T, Real.sqrt (1 + (-(4 * A / T)) ^ 2))
        = Real.sqrt (1 + (4 * A / T) ^ 2) := by
  have hT' : T ≠ 0 := hT.ne'
  refine ⟨fun x => (((hasDerivAt_id' x).sub_const (T / 4)).const_mul (4 * A / T)).congr_deriv
      (by ring),
    fun x => (((hasDerivAt_id' x).sub_const (3 * T / 4)).const_mul (-(4 * A / T))).congr_deriv
      (by ring),
    by linear_combination (-A) * inv_mul_cancel₀ hT', by linear_combination A * inv_mul_cancel₀ hT',
    by linear_combination A * inv_mul_cancel₀ hT', by linear_combination (-A) * inv_mul_cancel₀ hT',
    ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, neg_sq]
  linear_combination Real.sqrt (1 + (4 * A / T) ^ 2) * inv_mul_cancel₀ hT'

/-! ### Problem 10.2 -/

/-- `1 + u/2 − u²/8 ≤ (1 + u)^{1/2} ≤ 1 + u/2` for `u ≥ 0`. -/
theorem sqrt_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 + u / 2 - u ^ 2 / 8 ≤ Real.sqrt (1 + u) ∧ Real.sqrt (1 + u) ≤ 1 + u / 2 := by
  constructor
  · by_cases hL : 1 + u / 2 - u ^ 2 / 8 ≤ 0
    · exact le_trans hL (Real.sqrt_nonneg _)
    · push_neg at hL
      have hu8 : u < 8 := by nlinarith
      have h3 : 0 ≤ u ^ 3 * (8 - u) := mul_nonneg (pow_nonneg hu 3) (by linarith)
      have h4 : (1 + u / 2 - u ^ 2 / 8) ^ 2 ≤ 1 + u := by nlinarith
      have h5 := Real.sqrt_le_sqrt h4
      rwa [Real.sqrt_sq hL.le] at h5
  · have h4 : 1 + u ≤ (1 + u / 2) ^ 2 := by nlinarith [sq_nonneg u]
    have h5 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by linarith)] at h5

/-- `∫₀^{2π} cos²x dx = π`. -/
theorem integral_cos_sq_period : ∫ x in (0 : ℝ)..2 * π, Real.cos x ^ 2 = π := by
  rw [integral_cos_sq]
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  ring

/-- Problem 10.2(a), Eqs. (10.S.2.1)–(10.S.2.4): for `f̂ = A sin x̂` in the Landau limit,
`s_T/s_u° = (1/2π)∫₀^{2π}(1 + A²cos²x̂)^{1/2}dx̂`, and `1 + A²/4 − A⁴/8 ≤ s_T/s_u° ≤ 1 + A²/4`; in the limit of
weak wrinkling `s_T ≈ s_u°(1 + A²/4)`. -/
theorem p2_weak_wrinkling (A : ℝ) :
    1 + A ^ 2 / 4 - A ^ 4 / 8
        ≤ 1 / (2 * π) * ∫ x in (0 : ℝ)..2 * π, Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) ∧
      1 / (2 * π) * ∫ x in (0 : ℝ)..2 * π, Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2)
        ≤ 1 + A ^ 2 / 4 := by
  have hπ : 0 < π := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 2 * π := by linarith
  have hcs : Continuous fun x : ℝ => Real.cos x ^ 2 := Real.continuous_cos.pow 2
  have hsq : Continuous fun x : ℝ => Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul hcs))
  have hup : Continuous fun x : ℝ => 1 + A ^ 2 / 2 * Real.cos x ^ 2 :=
    continuous_const.add (continuous_const.mul hcs)
  have hlo : Continuous fun x : ℝ => 1 + A ^ 2 / 2 * Real.cos x ^ 2 - A ^ 4 / 8 :=
    hup.sub continuous_const
  have Iup : ∫ x in (0 : ℝ)..2 * π, (1 + A ^ 2 / 2 * Real.cos x ^ 2) = 2 * π + A ^ 2 / 2 * π := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul hcs).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_cos_sq_period, smul_eq_mul]
    ring
  have Ilo : ∫ x in (0 : ℝ)..2 * π, (1 + A ^ 2 / 2 * Real.cos x ^ 2 - A ^ 4 / 8)
      = 2 * π + A ^ 2 / 2 * π - A ^ 4 / 8 * (2 * π) := by
    rw [intervalIntegral.integral_sub (hup.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), Iup,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpt : ∀ x ∈ Icc (0 : ℝ) (2 * π),
      1 + A ^ 2 / 2 * Real.cos x ^ 2 - A ^ 4 / 8 ≤ Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) ∧
        Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) ≤ 1 + A ^ 2 / 2 * Real.cos x ^ 2 := by
    intro x _
    have hu : 0 ≤ A ^ 2 * Real.cos x ^ 2 := by positivity
    obtain ⟨b1, b2⟩ := sqrt_one_add_bounds hu
    have hc4 : Real.cos x ^ 2 ≤ 1 := by
      have := Real.cos_sq_le_one x
      linarith
    have hc2 : 0 ≤ Real.cos x ^ 2 := by positivity
    have hA4 : (A ^ 2 * Real.cos x ^ 2) ^ 2 ≤ A ^ 4 := by
      have h1 : (Real.cos x ^ 2) ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ A ^ 4 := by positivity
      calc (A ^ 2 * Real.cos x ^ 2) ^ 2 = A ^ 4 * (Real.cos x ^ 2) ^ 2 := by ring
        _ ≤ A ^ 4 * 1 := mul_le_mul_of_nonneg_left h1 h2
        _ = A ^ 4 := mul_one _
    constructor
    · linarith
    · linarith
  have hI1 := intervalIntegral.integral_mono_on h2π
    (hlo.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hsq.intervalIntegrable _ _) (fun x hx => (hpt x hx).1)
  have hI2 := intervalIntegral.integral_mono_on h2π
    (hsq.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hup.intervalIntegrable _ _) (fun x hx => (hpt x hx).2)
  rw [Ilo] at hI1
  rw [Iup] at hI2
  have hc : 0 < 1 / (2 * π) := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left hI1 hc.le
    have e : 1 / (2 * π) * (2 * π + A ^ 2 / 2 * π - A ^ 4 / 8 * (2 * π))
        = 1 + A ^ 2 / 4 - A ^ 4 / 8 := by
      linear_combination (1 + A ^ 2 / 4 - A ^ 4 / 8) * mul_inv_cancel₀ hπ.ne'
    linarith
  · have h := mul_le_mul_of_nonneg_left hI2 hc.le
    have e : 1 / (2 * π) * (2 * π + A ^ 2 / 2 * π) = 1 + A ^ 2 / 4 := by
      linear_combination (1 + A ^ 2 / 4) * mul_inv_cancel₀ hπ.ne'
    linarith

/-- Problem 10.2(b), Eq. (10.S.2.5): with curvature, `s̃_u = 1 − ℓ̂_T°∇·n̂` and `∇·n̂ = f̂''/(1 + f̂'²)^{3/2}
= −A sin x̂/(1 + A²cos²x̂)^{3/2}`, so `s̃_u(1 + f̂'²)^{1/2} = (1 + A²cos²x̂)^{1/2} + ℓ̂_T°A sin x̂/(1 + A²cos²x̂)`. -/
theorem p2_curvature_factor (A l x : ℝ) :
    (1 - l * (-(A * Real.sin x) / ((1 + A ^ 2 * Real.cos x ^ 2)
        * Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2)))) * Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2)
      = Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) + l * (A * Real.sin x / (1 + A ^ 2 * Real.cos x ^ 2)) := by
  have hpos : 0 < 1 + A ^ 2 * Real.cos x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + A ^ 2 * Real.cos x ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 := hpos.ne'
  have h2 := hs.ne'
  field_simp_ring

/-- Problem 10.2(b), Eq. (10.S.2.7): the curvature correction integrates to zero over a period,
`∫₀^{2π} ℓ̂A sin x̂/(1 + A²cos²x̂) dx̂ = [−ℓ̂ arctan(A cos x̂)]₀^{2π} = 0`, so the effective speed is the same as in
the Landau limit: the positive and negative curvature effects cancel. -/
theorem p2_curvature_cancels (A l : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, l * (A * Real.sin x / (1 + A ^ 2 * Real.cos x ^ 2)) = 0 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun x => -(l * Real.arctan (A * Real.cos x)))
      (l * (A * Real.sin x / (1 + A ^ 2 * Real.cos x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => A * Real.cos x) (A * -Real.sin x) x :=
      (Real.hasDerivAt_cos x).const_mul A
    refine ((h1.arctan.const_mul l).neg).congr_deriv ?_
    have hpos : 0 < 1 + A ^ 2 * Real.cos x ^ 2 := by positivity
    have hpos' : 0 < 1 + (A * Real.cos x) ^ 2 := by positivity
    have := hpos.ne'
    have := hpos'.ne'
    field_simp_ring
  have hden : ∀ x, 1 + A ^ 2 * Real.cos x ^ 2 ≠ 0 := fun x => by positivity
  have hcont : Continuous fun x => l * (A * Real.sin x / (1 + A ^ 2 * Real.cos x ^ 2)) :=
    continuous_const.mul ((continuous_const.mul Real.continuous_sin).div
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))) hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _),
    Real.cos_two_pi, Real.cos_zero]
  ring

/-! ### Problem 10.3 -/

/-- Problem 10.3(a): for the slot flame with exit velocity `w = u_o(1 − x²/a²)` and half-angle
`α/2`, the planar form of (10.2.39) with the normal `(−cos(α/2), −sin(α/2))` of the `x_f > 0` side,
`κ = −sin(α/2) d(w cos(α/2))/dx`, gives `κ = (x_f/a²)u_o sin α`; the mirrored normal of the
`x_f < 0` side gives `−(x_f/a²)u_o sin α`, so `κ = (|x_f|/a²)u_o sin α > 0` on both sides; see the
corrigendum in the README for the printed sign. -/
theorem p3_slot_stretch {u0 a α x : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun x => u0 * (1 - x ^ 2 / a ^ 2) * Real.cos (α / 2))
        (-(2 * u0 * x / a ^ 2) * Real.cos (α / 2)) x ∧
      -Real.sin (α / 2) * (-(2 * u0 * x / a ^ 2) * Real.cos (α / 2)) = x / a ^ 2 * u0 * Real.sin α := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  constructor
  · refine ((((hq.div_const (a ^ 2)).const_sub 1).const_mul u0).mul_const
      (Real.cos (α / 2))).congr_deriv ?_
    field_simp_ring
  · have h := Real.sin_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    rw [h]
    field_simp_ring

/-- Problem 10.3(b): for the tube flame, `κ = −[sin(α/2)/r] d[rw cos(α/2)]/dr` with `w = u_o(1 − r²/a²)` gives
`d[r(1 − r²/a²)]/dr = 1 − 3r²/a²` and `κ = −[u_o sin α/(2r)](1 − 3r²/a²)`, which vanishes at `r_f = a/√3`: the
positive stretch of the parabolic profile cancels the negative stretch of the curvature. -/
theorem p3_tube_stretch {u0 a α r : ℝ} (ha : 0 < a) (hr : r ≠ 0) :
    HasDerivAt (fun r => r * (u0 * (1 - r ^ 2 / a ^ 2)) * Real.cos (α / 2))
        (u0 * (1 - 3 * r ^ 2 / a ^ 2) * Real.cos (α / 2)) r ∧
      -(Real.sin (α / 2) / r) * (u0 * (1 - 3 * r ^ 2 / a ^ 2) * Real.cos (α / 2))
        = -(u0 * Real.sin α / (2 * r)) * (1 - 3 * r ^ 2 / a ^ 2) ∧
      1 - 3 * (a / Real.sqrt 3) ^ 2 / a ^ 2 = 0 := by
  have ha' : a ≠ 0 := ha.ne'
  have hq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' r).mul (((hq.div_const (a ^ 2)).const_sub 1).const_mul u0)).mul_const
      (Real.cos (α / 2)))
    refine h.congr_deriv ?_
    field_simp_ring
  · have h := Real.sin_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    rw [h]
    field_simp_ring
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    rw [div_pow, h3]
    field_simp_ring

/-! ### Problem 10.4 -/

/-- Problem 10.4: at the circular tip of a 2D Bunsen flame (radius `R`) the flow is normal to the flame, so
`u_o = s_u`, and with `s_u = s_u°(1 − ℓ_T°∇·n)` and `∇·n = −1/R` this gives `R = s_u°ℓ_T°/(u_o − s_u°)`. If the
sides make the half-angle `α` with the axis and meet at the apex height `H`, the tip circle is tangent to them
when its center is `R/sin α` below the apex, so the flame height is
`h = H − R(1 − sin α)/sin α = H − [s_u°ℓ_T°/(u_o − s_u°)](1 − sin α)/sin α`. For sides passing through the burner
rim `x = ±a`, `H = a/tan α`. -/
theorem p4_bunsen_tip {u0 su0 lT R H α c h : ℝ} (hR : R ≠ 0) (hu : u0 - su0 ≠ 0)
    (hsin : Real.sin α ≠ 0) (htip : u0 = su0 * (1 - lT * (-1 / R)))
    (hc : (H - c) * Real.sin α = R) (hh : h = c + R) :
    R = su0 * lT / (u0 - su0) ∧ h = H - su0 * lT / (u0 - su0) * (1 - Real.sin α) / Real.sin α := by
  have hR' : R = su0 * lT / (u0 - su0) := by
    rw [eq_div_iff hu]
    have key : R * (u0 - su0 * (1 - lT * (-1 / R))) = R * (u0 - su0) - su0 * lT := by
      field_simp_ring
    rw [← htip, sub_self, mul_zero] at key
    linear_combination -key
  refine ⟨hR', ?_⟩
  rw [hh, ← hR']
  have hcR : c = H - R / Real.sin α := by
    rw [← hc]
    field_simp_ring
  rw [hcR]
  field_simp_ring

/-! ### Problem 10.5 -/

/-- Problem 10.5, Eq. (10.S.5.1): for the expanding spherical flame `s_b = dr/dt`, `κ = (2/r)dr/dt` and
`s_b = s_b° − L_bκ`; then `d[r + 2L_b ln r − s_b°t]/dt = 0`, so `r(t) + 2L_b ln r(t) = s_b°t + const`. (Here
`L_b` is defined by `s_b = s_b° − L_bκ`, the opposite sign convention from (10.6.1).) -/
theorem p5_expanding_flame {r r' : ℝ → ℝ} {sb0 Lb : ℝ} (hr : ∀ t, 0 < r t)
    (hd : ∀ t, HasDerivAt r (r' t) t) (hs : ∀ t, r' t = sb0 - Lb * (2 / r t * r' t)) (t : ℝ) :
    r t + 2 * Lb * Real.log (r t) - sb0 * t = r 0 + 2 * Lb * Real.log (r 0) - sb0 * 0 := by
  have hF : ∀ t, HasDerivAt (fun t => r t + 2 * Lb * Real.log (r t) - sb0 * t) 0 t := by
    intro t
    have h3 : HasDerivAt (fun t => r t + 2 * Lb * Real.log (r t) - sb0 * t)
        (r' t + 2 * Lb * (r' t / r t) - sb0 * 1) t :=
      ((hd t).add (((hd t).log (hr t).ne').const_mul (2 * Lb))).sub
        ((hasDerivAt_id' t).const_mul sb0)
    refine h3.congr_deriv ?_
    linear_combination hs t
  exact eq_of_hasDerivAt_zero' hF t 0

/-! ### Problem 10.6 -/

/-- Problem 10.6(b), Eqs. (10.S.6.24)–(10.S.6.26): with the flame at the wall and incomplete reaction, the
reaction-zone equation is `θ'' = Γe^{−θ}`, `Γ = εDa_CỸ_B e^{−T̃_a/T̃_f}`, on the gas side `χ ≥ 0` of the wall,
with `θ = θ' = 0` at the wall `χ = ỹ/ε = 0` (the manual's (10.S.6.23) imposes them as `χ → −∞`, which
`θ'' = Γe^{−θ}` allows only for `Γ = 0`). The first integral is `θ'² = 2Γ(1 − e^{−θ})`, so where `θ → ∞` the
slope satisfies `θ'_∞² = 2Γ`. -/
theorem p6_first_integral {θ θ' : ℝ → ℝ} {Γ s : ℝ}
    (hθ : ∀ χ, 0 ≤ χ → HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, 0 ≤ χ → HasDerivAt θ' (Γ * Real.exp (-θ χ)) χ)
    (h0 : θ 0 = 0) (h1 : θ' 0 = 0)
    (hp0 : Tendsto θ atTop atTop) (hp1 : Tendsto θ' atTop (𝓝 s)) :
    (∀ χ, 0 ≤ χ → θ' χ ^ 2 = 2 * Γ * (1 - Real.exp (-θ χ))) ∧ s ^ 2 = 2 * Γ := by
  have hE : ∀ χ, 0 ≤ χ → HasDerivAt (fun χ => θ' χ * θ' χ + 2 * Γ * Real.exp (-θ χ)) 0 χ := by
    intro χ hχ
    have d1 := (hθ' χ hχ).mul (hθ' χ hχ)
    have d2 := (((hθ χ hχ).neg).exp).const_mul (2 * Γ)
    exact (d1.add d2).congr_deriv (by ring)
  have e0 : θ' 0 * θ' 0 + 2 * Γ * Real.exp (-θ 0) = 2 * Γ := by
    rw [h0, h1]
    simp
  have hc : ∀ χ, 0 ≤ χ → θ' χ * θ' χ + 2 * Γ * Real.exp (-θ χ) = 2 * Γ := fun χ hχ =>
    (eq_of_hasDerivAt_zero (f := fun χ => θ' χ * θ' χ + 2 * Γ * Real.exp (-θ χ)) hχ
      fun x hx => hE x hx.1).symm.trans e0
  have hlimp : Tendsto (fun χ => θ' χ * θ' χ + 2 * Γ * Real.exp (-θ χ)) atTop
      (𝓝 (s * s + 2 * Γ * 0)) :=
    (hp1.mul hp1).add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hp0).const_mul (2 * Γ))
  have hconst : Tendsto (fun χ => θ' χ * θ' χ + 2 * Γ * Real.exp (-θ χ)) atTop (𝓝 (2 * Γ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with χ hχ
    exact (hc χ hχ).symm
  have e1 := tendsto_nhds_unique hlimp hconst
  exact ⟨fun χ hχ => by linear_combination hc χ hχ, by linear_combination e1⟩

/-- Problem 10.6(b), Eqs. (10.S.6.20), (10.S.6.22), (10.S.6.25) and (10.S.6.27): the outer gradients at the wall
give `θ'_∞ = (T̃_f − T̃_u)(2/π)^{1/2}` and `φ'_∞ = (1 − Ỹ_B)(2Le/π)^{1/2}`, and the coupling `θ' = φ'/Le` gives
`T̃_f − T̃_u = (1 − Ỹ_B)/Le^{1/2}`. -/
theorem p6_coupling {Tf Tu YB Le θi φi : ℝ} (hLe : 0 < Le)
    (h20 : θi = (Tf - Tu) * Real.sqrt (2 / π)) (h22 : φi = (1 - YB) * Real.sqrt (2 * Le / π))
    (hc : θi = φi / Le) : Tf - Tu = (1 - YB) / Real.sqrt Le := by
  have hπ : 0 < π := Real.pi_pos
  have hs : Real.sqrt (2 * Le / π) = Real.sqrt Le * Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hLe.le]
    congr 1
    ring
  have h2 : 0 < Real.sqrt (2 / π) := Real.sqrt_pos.mpr (by positivity)
  have h2' := h2.ne'
  rw [h20, h22, hs] at hc
  obtain ⟨sL, hsLdef⟩ : ∃ sL, sL = Real.sqrt Le := ⟨_, rfl⟩
  have hsL : 0 < sL := by
    rw [hsLdef]
    exact Real.sqrt_pos.mpr hLe
  have hsL' := hsL.ne'
  have hsLe : sL * sL = Le := by
    rw [hsLdef]
    exact Real.mul_self_sqrt hLe.le
  rw [← hsLdef] at hc ⊢
  rw [← hsLe] at hc
  have key : Real.sqrt (2 / π) * (Tf - Tu - (1 - YB) / sL)
      = (Tf - Tu) * Real.sqrt (2 / π) - (1 - YB) * (sL * Real.sqrt (2 / π)) / (sL * sL) := by
    field_simp_ring
  rw [hc, sub_self] at key
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h2')

/-- Problem 10.6(b), Eqs. (10.S.6.26) and (10.S.6.28): `θ'_∞² = 2Γ` with `θ'_∞ = (T̃_f − T̃_u)(2/π)^{1/2}`,
`Γ = εDa_CỸ_Be^{−T̃_a/T̃_f}` and `ε = T̃_f²/T̃_a` gives `(T̃_f − T̃_u)² = πεDa_CỸ_Be^{−T̃_a/T̃_f}`; with
`Ỹ_B = 1 − Le^{1/2}(T̃_f − T̃_u)` from (10.S.6.27),
`Da_C = (T̃_f − T̃_u)²T̃_a e^{T̃_a/T̃_f}/{πT̃_f²[1 − Le^{1/2}(T̃_f − T̃_u)]}`. -/
theorem p6_damkohler {Tf Tu Ta Da YB Le : ℝ} (hTf : Tf ≠ 0) (hTa : Ta ≠ 0) (hYB : YB ≠ 0)
    (hs : ((Tf - Tu) * Real.sqrt (2 / π)) ^ 2
      = 2 * (Tf ^ 2 / Ta * Da * YB * Real.exp (-(Ta / Tf))))
    (hY : YB = 1 - Real.sqrt Le * (Tf - Tu)) :
    (Tf - Tu) ^ 2 = π * (Tf ^ 2 / Ta) * Da * YB * Real.exp (-(Ta / Tf)) ∧
      Da = (Tf - Tu) ^ 2 * Ta * Real.exp (Ta / Tf)
        / (π * Tf ^ 2 * (1 - Real.sqrt Le * (Tf - Tu))) := by
  have hπ : 0 < π := Real.pi_pos
  have hπ' := hπ.ne'
  have h2π : Real.sqrt (2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  rw [mul_pow, h2π] at hs
  have hpp : (Tf - Tu) ^ 2 * (2 / π) * (π / 2) = (Tf - Tu) ^ 2 := by field_simp_ring
  have h1 : (Tf - Tu) ^ 2 = π * (Tf ^ 2 / Ta) * Da * YB * Real.exp (-(Ta / Tf)) := by
    linear_combination (π / 2) * hs - hpp
  refine ⟨h1, ?_⟩
  have hE : Real.exp (-(Ta / Tf)) * Real.exp (Ta / Tf) = 1 := by
    rw [← Real.exp_add]
    simp
  have e2 : Tf ^ 2 / Ta * Ta = Tf ^ 2 := by field_simp_ring
  rw [← hY, eq_div_iff (mul_ne_zero (mul_ne_zero hπ' (pow_ne_zero 2 hTf)) hYB), h1]
  linear_combination (-(π * Da * YB)) * e2 - (π * Da * YB * (Tf ^ 2 / Ta) * Ta) * hE

/-- Problem 10.6(b), Eq. (10.S.6.29): `d ln Da_C/dT̃_f = 2/(T̃_f − T̃_u) − T̃_a/T̃_f² − 2/T̃_f
+ Le^{1/2}/[1 − Le^{1/2}(T̃_f − T̃_u)]`, the derivative of
`2 ln(T̃_f − T̃_u) + T̃_a/T̃_f − 2 ln T̃_f − ln[1 − Le^{1/2}(T̃_f − T̃_u)]` (the remaining terms of `ln Da_C` are
constant). -/
theorem p6_log_derivative {Tu Ta Le Tf : ℝ} (h1 : 0 < Tf - Tu) (h2 : 0 < Tf)
    (h3 : 0 < 1 - Real.sqrt Le * (Tf - Tu)) :
    HasDerivAt (fun T => 2 * Real.log (T - Tu) + Ta / T - 2 * Real.log T
        - Real.log (1 - Real.sqrt Le * (T - Tu)))
      (2 / (Tf - Tu) - Ta / Tf ^ 2 - 2 / Tf + Real.sqrt Le / (1 - Real.sqrt Le * (Tf - Tu))) Tf := by
  have d1 := (((hasDerivAt_id' Tf).sub_const Tu).log h1.ne').const_mul 2
  have d2 := (hasDerivAt_const Tf Ta).div (hasDerivAt_id' Tf) h2.ne'
  have d3 := ((hasDerivAt_id' Tf).log h2.ne').const_mul 2
  have d4 := ((((hasDerivAt_id' Tf).sub_const Tu).const_mul (Real.sqrt Le)).const_sub 1).log h3.ne'
  refine (((d1.add d2).sub d3).sub d4).congr_deriv ?_
  have := h1.ne'
  have := h2.ne'
  have := h3.ne'
  field_simp_ring

/-- Problem 10.6(b), Eqs. (10.S.6.30)–(10.S.6.31): keeping only the dominant terms of (10.S.6.29),
`T̃_a/T̃_f² = Le^{1/2}/[1 − Le^{1/2}(T̃_f − T̃_u)]`, the extinction state has `Ỹ_B = Le^{1/2}T̃_f²/T̃_a` and
`T̃_f − T̃_u = Le^{−1/2} − T̃_f²/T̃_a`: the reactant leaks through the wall flame in an amount of order
`T̃_f²/T̃_a`. -/
theorem p6_extinction_state {Tu Ta Le Tf YB : ℝ} (hTf : Tf ≠ 0) (hTa : Ta ≠ 0) (hLe : 0 < Le)
    (hY : YB = 1 - Real.sqrt Le * (Tf - Tu)) (hYB : YB ≠ 0)
    (hbal : Ta / Tf ^ 2 = Real.sqrt Le / (1 - Real.sqrt Le * (Tf - Tu))) :
    YB = Real.sqrt Le * Tf ^ 2 / Ta ∧ Tf - Tu = 1 / Real.sqrt Le - Tf ^ 2 / Ta := by
  have hsL : 0 < Real.sqrt Le := Real.sqrt_pos.mpr hLe
  have hsL' := hsL.ne'
  rw [← hY] at hbal
  have h1 : YB = Real.sqrt Le * Tf ^ 2 / Ta := by
    rw [div_eq_div_iff (pow_ne_zero 2 hTf) hYB] at hbal
    rw [eq_div_iff hTa]
    linear_combination hbal
  refine ⟨h1, ?_⟩
  have h2 : Real.sqrt Le * (Tf - Tu) = 1 - YB := by linear_combination hY
  rw [h1] at h2
  have key : Real.sqrt Le * (Tf - Tu - (1 / Real.sqrt Le - Tf ^ 2 / Ta))
      = Real.sqrt Le * (Tf - Tu) - (1 - Real.sqrt Le * Tf ^ 2 / Ta) := by
    field_simp_ring
  rw [h2, sub_self] at key
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hsL')

end LawCP.Problems.Ch10
