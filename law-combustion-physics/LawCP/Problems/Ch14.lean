import LawCP.Ch14.SupersonicFlows

/-!
# Combustion in supersonic flows (Law, Problems of Chapter 14)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 14.1–14.9, following the solution manual. Problem 14.2 also asks for the entropy
increase referenced to a fixed upstream stagnation state, which the solution manual does not
treat; the section "Problem 14.2 for a fixed stagnation state" formalizes it.

## Main results

* `p1_characteristic_form` — Problem 14.1: the characteristic form
  `D±J±/Dt = (a/(γR))D±s/Dt + ((γ − 1)/(γR))a Ds/Dt` of the equations of a perfect gas with
  variable entropy.
* `p2_entropy_slope`, `p2_cj_extremum`, `p2_cj_second_derivative`, `p2_cj_classification` —
  Problem 14.2: the entropy slope along the Hugoniot, its zeros at the CJ points, and the sign of
  the second derivative there (a minimum at the CJ detonation, a maximum at the CJ deflagration).
* `p2_stagnation_cj_entropy`, `p2_stagnation_summary`, `p2_min_entropy` — Problem 14.2 for a
  fixed upstream stagnation state: the CJ detonation has a higher entropy than the CJ
  deflagration with the same heat release, and constant-pressure combustion has the minimum
  entropy increase.
* `p3_reflected_shock_mach`, `p3_mach_root`, `p3_reflected_pressure` — Problem 14.3: the shock
  reflected from a rigid wall by a strong detonation: its Mach number
  `(γ + 1 + √(17γ² + 2γ + 1))/(4γ)` and the pressure
  `(5γ + 1 + √(17γ² + 2γ + 1))/(2γ) (γ − 1)ρ_uq_c` (`ρ_u` the reactant density, `ρ₁` in the
  problem statement).
* `p4_head_ode`, `p4_head_solution`, `p4_time_B`, `p4_time_C`, `p4_total_time_strong` —
  Problem 14.4: the head of the expansion reflected from the open end of a tube: its ordinary
  differential equation, its solution, the arrival times `t_B` and `t_C = 2t_B`, and, for a
  strong detonation, `t_C = (2L/D_CJ)[(γ + 1)/(2γ)]^{−(γ+1)/(2(γ−1))} > 2L/D_CJ` (the book
  prints the exponent with the wrong sign; see the corrigendum in the README).
* `p5_shock_change`, `p5_steady_balance`, `p5_steady_master`, `p5_nonreactive_decay` —
  Problem 14.5: the shock-change equation, the balance between thermicity and the pressure
  gradient behind a steady shock, the master equation, Eq. (14.5.25), and the decay of a
  nonreactive shock.
* `p6_sonic_density` — Problem 14.6: the sonic density `ρ*/ρ_u = (γ + 1)/γ` of a strong
  detonation.
* `p7_energy_volume`, `p7_energy_density`, `p7_sonic_state`, `p7_sonic_lambda`,
  `p7_velocity_deficit`, `p7_heat_necessity`, `p7_heat_existence`, `p7_runaway_solution` —
  Problem 14.7: the strong detonation with volumetric heat loss: the energy equation in terms of
  the specific volume and of the density, the sonic state, the incomplete reaction `λ*` at the
  sonic plane (the book misprints its exponent; see the corrigendum in the README), the
  velocity deficit, the maximum heat loss `θA ≤ e⁻¹` for the deficit relation `δ = A e^{θδ}`,
  and the thermal runaway `θ′ = Ae^θ − B` of the induction zone.
* `p8_post_shock`, `p8_period`, `p8_period_book_form` — Problem 14.8: the pulsation period
  `a/(a − w) t_ig` of a square-wave strong detonation, with the book's form
  `(2 + √(2(γ − 1)))/(3 − γ) t_ig` traced to a sound speed missing a factor `√γ` (see the
  corrigendum in the README).
* `p9_planar`, `p9_cylindrical`, `p9_shock_velocity` — Problem 14.9: the strong blast for planar
  and cylindrical symmetry, `R_s ∝ t^{2/3}` and `R_s ∝ t^{1/2}`.
-/

open Real Filter Topology Set LawCP.Supersonic

namespace LawCP.Problems.Ch14

/-! ### Problem 14.1 -/

/-- Problem 14.1: with continuity `(∂ρ/∂t + v∂ρ/∂x)/ρ + ∂v/∂x = 0`, momentum
`∂v/∂t + v∂v/∂x + (1/ρ)∂p/∂x = 0`, `a² = γp/ρ`, and the perfect-gas relations
`d ln ρ = 2/(γ − 1) d ln a − ds/R` and `d ln p = 2γ/(γ − 1) d ln a − ds/R`, the Riemann variables
`J± = 2a/(γ − 1) ± v` of (14.4.24) obey
`D±J±/Dt = (a/(γR)) D±s/Dt + ((γ − 1)/(γR)) a Ds/Dt`, with `D/Dt = ∂/∂t + v∂/∂x` and
`D±/Dt = ∂/∂t + (v ± a)∂/∂x`. The sign `±` is `σ = ±1`; subscripts `t` and `x` denote the partial
derivatives at a point. -/
theorem p1_characteristic_form {ρ p a v γ R σ a_t a_x v_t v_x s_t s_x ρ_t ρ_x p_x : ℝ}
    (hρ : ρ ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hR : R ≠ 0)
    (hσ : σ ^ 2 = 1) (hcont : (ρ_t + v * ρ_x) / ρ + v_x = 0)
    (hmom : v_t + v * v_x + p_x / ρ = 0)
    (hρt : ρ_t / ρ = 2 / (γ - 1) * (a_t / a) - s_t / R)
    (hρx : ρ_x / ρ = 2 / (γ - 1) * (a_x / a) - s_x / R)
    (hpx : p_x / p = 2 * γ / (γ - 1) * (a_x / a) - s_x / R) (hsound : a ^ 2 = γ * p / ρ) :
    2 / (γ - 1) * (a_t + (v + σ * a) * a_x) + σ * (v_t + (v + σ * a) * v_x)
      = a / (γ * R) * (s_t + (v + σ * a) * s_x) + (γ - 1) / (γ * R) * a * (s_t + v * s_x) := by
  linear_combination (norm := field_simp_ring) a * hcont - a * hρt - a * v * hρx + σ * hmom
    - σ * a ^ 2 / γ * hpx + σ * p_x / (γ * p) * hsound + a * v_x * hσ

/-! ### Problem 14.2 -/

/-- Problem 14.2, Eqs. (14.S.2.2)–(14.S.2.4): along the Hugoniot
`e − e₁ = (1/2)(p + p₁)(v₁ − v)` (`v` the specific volume), the Gibbs relation `T ds = de + p dv`
gives `T (ds/dv)_H = (1/2)(v₁ − v)[(dp/dv)_H − (p − p₁)/(v − v₁)]`. -/
theorem p2_entropy_slope {e P : ℝ → ℝ} {e' P' T s' e1 p1 v1 v : ℝ} (hv : v ≠ v1)
    (he : HasDerivAt e e' v) (hP : HasDerivAt P P' v)
    (hHug : ∀ w, e w - e1 = 1 / 2 * (P w + p1) * (v1 - w)) (hgibbs : T * s' = e' + P v) :
    T * s' = 1 / 2 * (v1 - v) * (P' - (P v - p1) / (v - v1)) := by
  have h1 : HasDerivAt (fun w => 1 / 2 * (P w + p1) * (v1 - w))
      (1 / 2 * P' * (v1 - v) + 1 / 2 * (P v + p1) * (0 - 1)) v :=
    ((hP.add_const p1).const_mul (1 / 2)).mul ((hasDerivAt_const v v1).sub (hasDerivAt_id' v))
  have h2 : HasDerivAt (fun w => e w - e1) e' v := he.sub_const e1
  have hfun : (fun w => e w - e1) = fun w => 1 / 2 * (P w + p1) * (v1 - w) := funext hHug
  rw [hfun] at h2
  have h3 := h2.unique h1
  have hv' : v - v1 ≠ 0 := sub_ne_zero.mpr hv
  linear_combination (norm := field_simp_ring) hgibbs + h3

/-- Problem 14.2, Eq. (14.S.2.5): at a finite temperature the entropy is stationary along the
Hugoniot exactly where the Rayleigh line through the initial state is tangent to it, i.e. at the
Chapman–Jouguet points. -/
theorem p2_cj_extremum {T s' P' Pv p1 v v1 : ℝ} (hT : T ≠ 0) (hv : v ≠ v1)
    (h : T * s' = 1 / 2 * (v1 - v) * (P' - (Pv - p1) / (v - v1))) :
    s' = 0 ↔ P' = (Pv - p1) / (v - v1) := by
  have hv' : v1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  constructor
  · intro hs
    rw [hs, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd h1 (mul_ne_zero (by norm_num) hv')
    · linarith
  · intro hp
    rw [hp, sub_self, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hT

/-- Problem 14.2, Eq. (14.S.2.6): writing the entropy slope as
`T s′ = (1/2)(v₁ − v)p′ + (1/2)(p − p₁)` (the form of (14.S.2.4) for `v ≠ v₁`), at a CJ point
(`s′ = 0`) the second derivative satisfies `T s″ = (1/2)(v₁ − v) p″`. -/
theorem p2_cj_second_derivative {T s' P P' : ℝ → ℝ} {T₁ s'' P'' p1 v1 v : ℝ}
    (hT : HasDerivAt T T₁ v) (hs : HasDerivAt s' s'' v) (hP : HasDerivAt P (P' v) v)
    (hP' : HasDerivAt P' P'' v)
    (hslope : ∀ w, T w * s' w = 1 / 2 * (v1 - w) * P' w + 1 / 2 * (P w - p1))
    (hcj : s' v = 0) : T v * s'' = 1 / 2 * (v1 - v) * P'' := by
  have h1 : HasDerivAt (fun w => T w * s' w) (T₁ * s' v + T v * s'') v := hT.mul hs
  have h2 : HasDerivAt (fun w => 1 / 2 * (v1 - w) * P' w + 1 / 2 * (P w - p1))
      (1 / 2 * (0 - 1) * P' v + 1 / 2 * (v1 - v) * P'' + 1 / 2 * P' v) v :=
    ((((hasDerivAt_const v v1).sub (hasDerivAt_id' v)).const_mul (1 / 2)).mul hP').add
      ((hP.sub_const p1).const_mul (1 / 2))
  have hfun : (fun w => T w * s' w) = fun w => 1 / 2 * (v1 - w) * P' w + 1 / 2 * (P w - p1) :=
    funext hslope
  rw [hfun] at h1
  have h3 := h1.unique h2
  rw [hcj] at h3
  linear_combination h3

/-- Problem 14.2: for a convex Hugoniot (`p″ > 0`) the entropy has a local minimum at the CJ
detonation point (`v < v₁`) and a local maximum at the CJ deflagration point (`v > v₁`). -/
theorem p2_cj_classification {T s'' P'' v v1 : ℝ} (hT : 0 < T) (hP : 0 < P'')
    (h : T * s'' = 1 / 2 * (v1 - v) * P'') : (v < v1 → 0 < s'') ∧ (v1 < v → s'' < 0) := by
  constructor
  · intro hv
    have h1 : 0 < T * s'' := by
      rw [h]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hv)) hP
    exact right_pos_of_mul_pos hT h1
  · intro hv
    have h1 : T * s'' < 0 := by
      rw [h]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hv)) hP
    by_contra hc
    push_neg at hc
    have h2 : 0 ≤ T * s'' := mul_nonneg hT.le hc
    linarith

/-! ### Problem 14.2 for a fixed stagnation state

The problem asks for the entropy increase referenced to a fixed upstream stagnation state, which
the solution manual does not treat. The entropy `c_p ln T − R ln p` is the same at a state and at
its stagnation state (`stagnation_entropy`), so the increase across a wave is
`Δs/R = (γ/(γ − 1))ln(T_t2/T_t1) − ln(p_t2/p_t1)`. For a perfect gas with `x = M²` relative to the
wave, mass and momentum conservation give the Rayleigh-line relations of `p2_rayleigh_stagnation`,
and `ln(p_t2/p_t1) = ln P(x₂) − ln P(x₁)` with `ln P = (γ/(γ − 1))ln(2 + (γ − 1)x) − ln(1 + γx)`
(`p2_stagnation_pressure_ratio`, `stagEntropy`). At a CJ state (`x₂ = 1`) the
stagnation-temperature ratio is `F(x₁) = (1 + γx₁)²/((γ + 1)x₁(2 + (γ − 1)x₁))` (`stagF`,
`stagF_rayleigh`), with `F(1) = 1`. Every ratio `1 < F < γ²/(γ² − 1)` is reached by a CJ
deflagration (`x₁ < 1`) and by a CJ detonation (`x₁ > 1`) (`p2_cj_pair_exists`), and no CJ
detonation reaches `γ²/(γ² − 1)` (`p2_cj_detonation_bound`). Both CJ states have the same static
temperature, so their entropies differ only through the pressure, and `p2_stagnation_cj_entropy`
shows that the detonation has the higher entropy (`p2_stagnation_summary` assembles these). Heat
addition on either branch lowers the stagnation pressure (`p2_stagnation_pressure_loss`,
`p2_stagnation_pressure_loss_supersonic`, `p2_cj_pressure_loss`), so every such wave generates
more entropy than constant-pressure combustion, the limit `M → 0`, for which
`Δs/R = (γ/(γ − 1))ln(T_t2/T_t1)` (`p2_min_entropy`). -/

/-- Problem 14.2: the entropy `c_p ln T − R ln p` takes the same value at a state and at its
stagnation state `T_t = T(2 + (γ − 1)x)/2`, `p_t = p((2 + (γ − 1)x)/2)^{γ/(γ−1)}` (`x = M²`,
`c_p = γR/(γ − 1)`). Hence the entropy increase across a wave is
`c_p ln(T_t2/T_t1) − R ln(p_t2/p_t1)`. -/
theorem stagnation_entropy {γ Rg cp T p x : ℝ} (hγ : 1 < γ) (hT : 0 < T) (hp : 0 < p)
    (hx : 0 ≤ x) (hcp : cp = γ * Rg / (γ - 1)) :
    cp * Real.log (T * ((2 + (γ - 1) * x) / 2))
        - Rg * Real.log (p * ((2 + (γ - 1) * x) / 2) ^ (γ / (γ - 1)))
      = cp * Real.log T - Rg * Real.log p := by
  have hq : 0 < (2 + (γ - 1) * x) / 2 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 1) hx
    linarith
  rw [Real.log_mul hT.ne' hq.ne', Real.log_mul hp.ne' (Real.rpow_pos_of_pos hq _).ne',
    Real.log_rpow hq, hcp]
  ring

/-- Problem 14.2: the Rayleigh-line relations for a perfect gas (`p = ρR_gT`, `u² = γxR_gT`,
`c_p = γR_g/(γ − 1)`): momentum gives `p₂(1 + γx₂) = p₁(1 + γx₁)`, the square of the mass flux
gives `p₁²x₁T₂ = p₂²x₂T₁`, and the stagnation temperatures `T_t = T + u²/(2c_p)` satisfy
`T_t2/T_t1 = x₂(2 + (γ − 1)x₂)(1 + γx₁)²/(x₁(2 + (γ − 1)x₁)(1 + γx₂)²)`. -/
theorem p2_rayleigh_stagnation {γ Rg cp T1 T2 p1 p2 ρ1 ρ2 u1 u2 x1 x2 Tt1 Tt2 : ℝ}
    (hγ : 1 < γ) (hR : 0 < Rg) (hT1 : 0 < T1) (hT2 : 0 < T2) (hp2 : 0 < p2) (hx1 : 0 < x1)
    (hx2 : 0 < x2) (hg1 : p1 = ρ1 * Rg * T1) (hg2 : p2 = ρ2 * Rg * T2)
    (hu1 : u1 ^ 2 = γ * x1 * Rg * T1) (hu2 : u2 ^ 2 = γ * x2 * Rg * T2)
    (hmass : ρ1 * u1 = ρ2 * u2) (hmom : p1 + ρ1 * u1 ^ 2 = p2 + ρ2 * u2 ^ 2)
    (hcp : cp = γ * Rg / (γ - 1)) (hTt1 : Tt1 = T1 + u1 ^ 2 / (2 * cp))
    (hTt2 : Tt2 = T2 + u2 ^ 2 / (2 * cp)) :
    p2 * (1 + γ * x2) = p1 * (1 + γ * x1) ∧ p1 ^ 2 * x1 * T2 = p2 ^ 2 * x2 * T1 ∧
      Tt2 / Tt1 = x2 * (2 + (γ - 1) * x2) * (1 + γ * x1) ^ 2
        / (x1 * (2 + (γ - 1) * x1) * (1 + γ * x2) ^ 2) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hR0 := hR.ne'
  have hT10 := hT1.ne'
  have hT20 := hT2.ne'
  have hp20 := hp2.ne'
  have hx10 := hx1.ne'
  have hP : p2 * (1 + γ * x2) = p1 * (1 + γ * x1) := by
    linear_combination -hmom + ρ1 * hu1 - ρ2 * hu2 - γ * x1 * hg1 + γ * x2 * hg2
  have hM : p1 ^ 2 * x1 * T2 = p2 ^ 2 * x2 * T1 := by
    apply mul_left_cancel₀ hγ0
    linear_combination γ * x1 * T2 * (p1 + ρ1 * Rg * T1) * hg1
      - γ * x2 * T1 * (p2 + ρ2 * Rg * T2) * hg2 - Rg * T1 * T2 * ρ1 ^ 2 * hu1
      + Rg * T1 * T2 * ρ2 ^ 2 * hu2 + Rg * T1 * T2 * (ρ1 * u1 + ρ2 * u2) * hmass
  have hTt1' : Tt1 = T1 * (2 + (γ - 1) * x1) / 2 := by
    rw [hTt1, hu1, hcp]
    linear_combination (x1 * T1 * (Rg * Rg⁻¹) * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hγ0
      + (x1 * T1 * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hR0
      - (x1 * T1 * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hγm
      + (x1 * T1 * (γ - 1) / 2) * mul_inv_cancel₀ (inv_ne_zero hγm)
  have hTt2' : Tt2 = T2 * (2 + (γ - 1) * x2) / 2 := by
    rw [hTt2, hu2, hcp]
    linear_combination (x2 * T2 * (Rg * Rg⁻¹) * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hγ0
      + (x2 * T2 * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hR0
      - (x2 * T2 * (γ - 1)⁻¹⁻¹ / 2) * mul_inv_cancel₀ hγm
      + (x2 * T2 * (γ - 1) / 2) * mul_inv_cancel₀ (inv_ne_zero hγm)
  have hB1 : 2 + (γ - 1) * x1 ≠ 0 := (by nlinarith : (0 : ℝ) < 2 + (γ - 1) * x1).ne'
  have hD2 : 1 + γ * x2 ≠ 0 := (by nlinarith : (0 : ℝ) < 1 + γ * x2).ne'
  refine ⟨hP, hM, ?_⟩
  rw [hTt1', hTt2']
  have hden1 : T1 * (2 + (γ - 1) * x1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hT10 hB1) two_ne_zero
  have hden2 : x1 * (2 + (γ - 1) * x1) * (1 + γ * x2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx10 hB1) (pow_ne_zero 2 hD2)
  rw [div_eq_div_iff hden1 hden2]
  apply mul_left_cancel₀ (pow_ne_zero 2 hp20)
  linear_combination ((2 + (γ - 1) * x1) * (2 + (γ - 1) * x2) / 2
      * (x1 * T2 * (p2 * (1 + γ * x2) + p1 * (1 + γ * x1)))) * hP
    + ((2 + (γ - 1) * x1) * (2 + (γ - 1) * x2) / 2 * (1 + γ * x1) ^ 2) * hM

/-- The function `K(x) = (1 + γ)ln(1 + γx) − (γ/2)ln x − (γ/(γ − 1) + γ/2)ln(2 + (γ − 1)x)`,
which is `ln G(x) + (γ/2)ln F(x)` up to a constant, with `G(x) = (1 + γx)(2 + (γ − 1)x)^{−γ/(γ−1)}`
(the CJ pressure as a function of the upstream state) and `F` the CJ stagnation-temperature ratio. -/
noncomputable def stagK (γ x : ℝ) : ℝ :=
  (1 + γ) * Real.log (1 + γ * x) - γ / 2 * Real.log x
    - (γ / (γ - 1) + γ / 2) * Real.log (2 + (γ - 1) * x)

/-- `K′(x) = −γ(x − 1)²/(x(1 + γx)(2 + (γ − 1)x)) ≤ 0`. -/
theorem stagK_hasDerivAt {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    HasDerivAt (stagK γ) (-(γ * (x - 1) ^ 2 / (x * (1 + γ * x) * (2 + (γ - 1) * x)))) x := by
  have h1 : 0 < 1 + γ * x := by nlinarith
  have h2 : 0 < 2 + (γ - 1) * x := by nlinarith
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hx0 := hx.ne'
  have h10 := h1.ne'
  have h20 := h2.ne'
  have d1 := (((hasDerivAt_id' x).const_mul γ).const_add 1).log h10
  have d2 := (hasDerivAt_id' x).log hx0
  have d3 := (((hasDerivAt_id' x).const_mul (γ - 1)).const_add 2).log h20
  have h := ((d1.const_mul (1 + γ)).sub (d2.const_mul (γ / 2))).sub
    (d3.const_mul (γ / (γ - 1) + γ / 2))
  show HasDerivAt (fun x => (1 + γ) * Real.log (1 + γ * x) - γ / 2 * Real.log x
    - (γ / (γ - 1) + γ / 2) * Real.log (2 + (γ - 1) * x)) _ x
  refine h.congr_deriv ?_
  field_simp_ring

/-- `K(x_b) < K(x_a)` for `0 < x_a < 1 < x_b`. -/
theorem stagK_strict {γ xa xb : ℝ} (hγ : 1 < γ) (ha : 0 < xa) (ha1 : xa < 1) (hb1 : 1 < xb) :
    stagK γ xb < stagK γ xa := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun y => -stagK γ y)
      (γ * (x - 1) ^ 2 / (x * (1 + γ * x) * (2 + (γ - 1) * x))) x :=
    fun x hx => (stagK_hasDerivAt hγ hx).neg.congr_deriv (neg_neg _)
  have hpos : ∀ x, 0 < x → x ≠ 1 →
      0 < γ * (x - 1) ^ 2 / (x * (1 + γ * x) * (2 + (γ - 1) * x)) := by
    intro x hx hx1
    have hsq : 0 < (x - 1) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hx1)))
    exact div_pos (mul_pos (by linarith) hsq)
      (mul_pos (mul_pos hx (by nlinarith)) (by nlinarith))
  have h1 : -stagK γ xa < -stagK γ 1 :=
    LawCP.lt_of_hasDerivAt_pos (f := fun y => -stagK γ y) ha1
      (fun x hx => hd x (lt_of_lt_of_le ha hx.1))
      (fun x hx => hpos x (lt_trans ha hx.1) hx.2.ne)
  have h2 : -stagK γ 1 < -stagK γ xb :=
    LawCP.lt_of_hasDerivAt_pos (f := fun y => -stagK γ y) hb1
      (fun x hx => hd x (lt_of_lt_of_le one_pos hx.1))
      (fun x hx => hpos x (lt_trans one_pos hx.1) hx.1.ne')
  linarith

/-- Problem 14.2: of two CJ states with the same upstream stagnation state and heat release,
`F(x_a) = F(x_b)` with `x_a < 1 < x_b` (deflagration and detonation), the detonation has the lower
value of `ln G = ln(1 + γx) − (γ/(γ − 1))ln(2 + (γ − 1)x)`, which is the logarithm of its pressure
up to a common constant. -/
theorem p2_stagnation_cj_pressure {γ xa xb : ℝ} (hγ : 1 < γ) (ha : 0 < xa) (ha1 : xa < 1)
    (hb1 : 1 < xb)
    (hF : (1 + γ * xa) ^ 2 / (xa * (2 + (γ - 1) * xa))
      = (1 + γ * xb) ^ 2 / (xb * (2 + (γ - 1) * xb))) :
    Real.log (1 + γ * xb) - γ / (γ - 1) * Real.log (2 + (γ - 1) * xb)
      < Real.log (1 + γ * xa) - γ / (γ - 1) * Real.log (2 + (γ - 1) * xa) := by
  have hK := stagK_strict hγ ha ha1 hb1
  have hb : 0 < xb := by linarith
  have hA1 : 0 < 1 + γ * xa := by nlinarith
  have hA2 : 0 < 2 + (γ - 1) * xa := by nlinarith
  have hB1 : 0 < 1 + γ * xb := by nlinarith
  have hB2 : 0 < 2 + (γ - 1) * xb := by nlinarith
  have hlogF := congrArg Real.log hF
  rw [Real.log_div (pow_ne_zero 2 hA1.ne') (mul_ne_zero ha.ne' hA2.ne'),
    Real.log_div (pow_ne_zero 2 hB1.ne') (mul_ne_zero hb.ne' hB2.ne'),
    Real.log_pow, Real.log_pow, Real.log_mul ha.ne' hA2.ne', Real.log_mul hb.ne' hB2.ne']
    at hlogF
  have hlogF' : γ / 2 * (2 * Real.log (1 + γ * xa) - (Real.log xa + Real.log (2 + (γ - 1) * xa)))
      = γ / 2 * (2 * Real.log (1 + γ * xb) - (Real.log xb + Real.log (2 + (γ - 1) * xb))) := by
    linear_combination (γ / 2) * hlogF
  unfold stagK at hK
  linarith

/-- Problem 14.2 (the statement asked for): for a fixed upstream stagnation state and heat release,
the entropy at the CJ detonation state exceeds that at the CJ deflagration state. Both CJ states
have the same static temperature `T₂`; with `p₂(1 + γ) = p₁(1 + γx₁)` (sonic downstream state) and
`p₁ = p_t1((2 + (γ − 1)x₁)/2)^{−γ/(γ−1)}`, the entropy `c_p ln T₂ − R ln p₂` is larger for the
detonation. -/
theorem p2_stagnation_cj_entropy {γ Rg cp T2 pt1 xa xb pa pb : ℝ} (hγ : 1 < γ) (hR : 0 < Rg)
    (hpt : 0 < pt1) (ha : 0 < xa) (ha1 : xa < 1) (hb1 : 1 < xb)
    (hF : (1 + γ * xa) ^ 2 / (xa * (2 + (γ - 1) * xa))
      = (1 + γ * xb) ^ 2 / (xb * (2 + (γ - 1) * xb)))
    (hpa : pa * (1 + γ) = pt1 * ((2 + (γ - 1) * xa) / 2) ^ (-(γ / (γ - 1))) * (1 + γ * xa))
    (hpb : pb * (1 + γ) = pt1 * ((2 + (γ - 1) * xb) / 2) ^ (-(γ / (γ - 1))) * (1 + γ * xb)) :
    cp * Real.log T2 - Rg * Real.log pa < cp * Real.log T2 - Rg * Real.log pb := by
  have hmain := p2_stagnation_cj_pressure hγ ha ha1 hb1 hF
  have hlog : ∀ {x p : ℝ}, 0 < x →
      p * (1 + γ) = pt1 * ((2 + (γ - 1) * x) / 2) ^ (-(γ / (γ - 1))) * (1 + γ * x) →
      Real.log p = Real.log pt1 - γ / (γ - 1) * (Real.log (2 + (γ - 1) * x) - Real.log 2)
        + Real.log (1 + γ * x) - Real.log (1 + γ) := by
    intro x p hx hp
    have h1 : 0 < 1 + γ * x := by nlinarith
    have h2 : 0 < 2 + (γ - 1) * x := by nlinarith
    have hγ1 : 0 < 1 + γ := by linarith
    have hq : 0 < (2 + (γ - 1) * x) / 2 := by linarith
    have hr : 0 < ((2 + (γ - 1) * x) / 2) ^ (-(γ / (γ - 1))) := Real.rpow_pos_of_pos hq _
    have hp' : p = pt1 * ((2 + (γ - 1) * x) / 2) ^ (-(γ / (γ - 1))) * (1 + γ * x) / (1 + γ) := by
      rw [eq_div_iff hγ1.ne']
      exact hp
    rw [hp', Real.log_div (mul_pos (mul_pos hpt hr) h1).ne' hγ1.ne',
      Real.log_mul (mul_pos hpt hr).ne' h1.ne', Real.log_mul hpt.ne' hr.ne', Real.log_rpow hq,
      Real.log_div h2.ne' two_ne_zero]
    ring
  have hlt : Real.log pb < Real.log pa := by
    rw [hlog ha hpa, hlog (by linarith) hpb]
    linarith
  have := mul_lt_mul_of_pos_left hlt hR
  linarith

/-- The CJ stagnation-temperature ratio `F(x) = (1 + γx)²/((γ + 1)x(2 + (γ − 1)x))` as a function
of the upstream `x = M²`. -/
noncomputable def stagF (γ x : ℝ) : ℝ := (1 + γ * x) ^ 2 / ((γ + 1) * x * (2 + (γ - 1) * x))

/-- The stagnation-temperature ratio of `p2_rayleigh_stagnation` at a CJ state (`x₂ = 1`) is
`F(x₁)`. -/
theorem stagF_rayleigh {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    1 * (2 + (γ - 1) * 1) * (1 + γ * x) ^ 2 / (x * (2 + (γ - 1) * x) * (1 + γ * 1) ^ 2)
      = stagF γ x := by
  have h1 : γ + 1 ≠ 0 := (show (0 : ℝ) < γ + 1 by linarith).ne'
  have h1' : 1 + γ ≠ 0 := (show (0 : ℝ) < 1 + γ by linarith).ne'
  have h1'' : 1 + γ * 1 ≠ 0 := (show (0 : ℝ) < 1 + γ * 1 by linarith).ne'
  have h2 : 2 + (γ - 1) * x ≠ 0 := (show (0 : ℝ) < 2 + (γ - 1) * x by nlinarith).ne'
  have hx0 := hx.ne'
  unfold stagF
  field_simp_ring

theorem stagF_one {γ : ℝ} (hγ : 1 < γ) : stagF γ 1 = 1 := by
  unfold stagF
  rw [show (γ + 1) * 1 * (2 + (γ - 1) * 1) = (1 + γ * 1) ^ 2 by ring]
  exact div_self (pow_ne_zero 2 (show (0 : ℝ) < 1 + γ * 1 by linarith).ne')

theorem stagF_mul {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    (γ + 1) * stagF γ x = (1 + γ * x) ^ 2 / (x * (2 + (γ - 1) * x)) := by
  have h1 : γ + 1 ≠ 0 := (show (0 : ℝ) < γ + 1 by linarith).ne'
  have h2 : 2 + (γ - 1) * x ≠ 0 := (show (0 : ℝ) < 2 + (γ - 1) * x by nlinarith).ne'
  have hx0 := hx.ne'
  unfold stagF
  field_simp_ring

/-- `F(x) − γ²/(γ² − 1) = −(2γx − γ + 1)/((γ² − 1)x(2 + (γ − 1)x))`. -/
theorem stagF_sub_limit {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    stagF γ x - γ ^ 2 / (γ ^ 2 - 1)
      = -((2 * γ * x - γ + 1) / ((γ ^ 2 - 1) * x * (2 + (γ - 1) * x))) := by
  have h1 : γ + 1 ≠ 0 := (show (0 : ℝ) < γ + 1 by linarith).ne'
  have h2 : 2 + (γ - 1) * x ≠ 0 := (show (0 : ℝ) < 2 + (γ - 1) * x by nlinarith).ne'
  have h3 : γ ^ 2 - 1 ≠ 0 := (show (0 : ℝ) < γ ^ 2 - 1 by nlinarith).ne'
  have hx0 := hx.ne'
  unfold stagF
  field_simp_ring

theorem stagF_continuousOn {γ : ℝ} (hγ : 1 < γ) : ContinuousOn (stagF γ) (Ioi 0) := by
  show ContinuousOn (fun x => (1 + γ * x) ^ 2 / ((γ + 1) * x * (2 + (γ - 1) * x))) (Ioi 0)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  exact (mul_pos (mul_pos (by linarith) hx') (by nlinarith)).ne'

/-- Problem 14.2: a CJ state with `2γx > γ − 1` has `T_t2/T_t1 = F(x) < γ²/(γ² − 1)`. -/
theorem p2_cj_heat_bound {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) (hx' : γ - 1 < 2 * γ * x) :
    stagF γ x < γ ^ 2 / (γ ^ 2 - 1) := by
  have h := stagF_sub_limit hγ hx
  have hD : 0 < (γ ^ 2 - 1) * x * (2 + (γ - 1) * x) :=
    mul_pos (mul_pos (by nlinarith) hx) (by nlinarith)
  have hq : 0 < (2 * γ * x - γ + 1) / ((γ ^ 2 - 1) * x * (2 + (γ - 1) * x)) :=
    div_pos (by linarith) hD
  linarith

/-- Problem 14.2: referenced to a fixed upstream stagnation state, a CJ detonation adds less heat
than `T_t2/T_t1 = γ²/(γ² − 1)`. -/
theorem p2_cj_detonation_bound {γ x : ℝ} (hγ : 1 < γ) (hx : 1 < x) :
    stagF γ x < γ ^ 2 / (γ ^ 2 - 1) :=
  p2_cj_heat_bound hγ (by linarith) (by nlinarith)

/-- Problem 14.2: every stagnation-temperature ratio `1 < T_t2/T_t1 < γ²/(γ² − 1)` is reached by a
CJ deflagration (`0 < x_a < 1`) and by a CJ detonation (`x_b > 1`). -/
theorem p2_cj_pair_exists {γ Fr : ℝ} (hγ : 1 < γ) (h1 : 1 < Fr)
    (h2 : Fr < γ ^ 2 / (γ ^ 2 - 1)) :
    (∃ xa ∈ Ioo (0 : ℝ) 1, stagF γ xa = Fr) ∧ ∃ xb ∈ Ioi (1 : ℝ), stagF γ xb = Fr := by
  have hc := stagF_continuousOn hγ
  have hF1 := stagF_one hγ
  have hg1 : 0 < γ - 1 := by linarith
  have hg2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hγ1 : (0 : ℝ) < γ + 1 := by linarith
  constructor
  · -- a point near `x = 0`, where `F` is large
    have hk : 0 < (γ + 1) ^ 2 * Fr := mul_pos (pow_pos hγ1 2) (by linarith)
    have hk1 : 1 < (γ + 1) ^ 2 * Fr := by
      nlinarith [mul_pos hg2 (by linarith : (0 : ℝ) < Fr - 1),
        mul_pos hg1 (by linarith : (0 : ℝ) < Fr - 1)]
    obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = 1 / ((γ + 1) ^ 2 * Fr) := ⟨_, rfl⟩
    have hx0pos : 0 < x0 := by
      rw [hx0]
      exact div_pos one_pos hk
    have hx0e : (γ + 1) ^ 2 * Fr * x0 = 1 := by
      have hkne := hk.ne'
      have hγne := hγ1.ne'
      have hFrne : Fr ≠ 0 := (show (0 : ℝ) < Fr by linarith).ne'
      rw [hx0]
      field_simp_ring
    have hx0lt : x0 < 1 := by
      by_contra hcon
      push_neg at hcon
      have := mul_le_mul_of_nonneg_left hcon hk.le
      linarith
    have hB0 : 0 < 2 + (γ - 1) * x0 := by nlinarith
    have hD0 : 0 < (γ + 1) * x0 * (2 + (γ - 1) * x0) := mul_pos (mul_pos hγ1 hx0pos) hB0
    have hnum : 0 < (1 + γ * x0) ^ 2 - Fr * ((γ + 1) * x0 * (2 + (γ - 1) * x0)) := by
      have hp : 0 < (γ - 1) + (2 * γ ^ 2 + γ + 1) * x0 + γ ^ 2 * (γ + 1) * x0 ^ 2 := by
        have t1 : 0 < (2 * γ ^ 2 + γ + 1) * x0 := mul_pos (by nlinarith) hx0pos
        have t2 : 0 ≤ γ ^ 2 * (γ + 1) * x0 ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg γ) hγ1.le) (sq_nonneg x0)
        linarith
      have hN : (1 + γ * x0) ^ 2 - Fr * ((γ + 1) * x0 * (2 + (γ - 1) * x0))
          = ((γ - 1) + (2 * γ ^ 2 + γ + 1) * x0 + γ ^ 2 * (γ + 1) * x0 ^ 2) / (γ + 1) := by
        rw [eq_div_iff hγ1.ne']
        linear_combination (-(2 + (γ - 1) * x0)) * hx0e
      rw [hN]
      exact div_pos hp hγ1
    have hsub : stagF γ x0 - Fr
        = ((1 + γ * x0) ^ 2 - Fr * ((γ + 1) * x0 * (2 + (γ - 1) * x0)))
          / ((γ + 1) * x0 * (2 + (γ - 1) * x0)) := by
      have h1' := hγ1.ne'
      have h2' := hB0.ne'
      have h3' := hx0pos.ne'
      unfold stagF
      field_simp_ring
    have hFx0 : Fr < stagF γ x0 := by
      have hq := div_pos hnum hD0
      rw [← hsub] at hq
      linarith
    have hcont : ContinuousOn (stagF γ) (Icc x0 1) :=
      hc.mono fun x hx => lt_of_lt_of_le hx0pos hx.1
    obtain ⟨xa, hxa, hFxa⟩ :=
      intermediate_value_Ioo' hx0lt.le hcont ⟨by rw [hF1]; exact h1, hFx0⟩
    exact ⟨xa, ⟨lt_trans hx0pos hxa.1, hxa.2⟩, hFxa⟩
  · -- a point far out on the detonation branch, where `F` is close to `γ²/(γ² − 1)`
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = γ ^ 2 / (γ ^ 2 - 1) - Fr := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]
      linarith
    have hK : 0 < (γ ^ 2 - 1) * (γ - 1) * ε := mul_pos (mul_pos hg2 hg1) hεpos
    obtain ⟨c, hc1⟩ : ∃ c : ℝ, c = 2 * γ / ((γ ^ 2 - 1) * (γ - 1) * ε) := ⟨_, rfl⟩
    have hcpos : 0 < c := by
      rw [hc1]
      exact div_pos (by linarith) hK
    have hce : c * ((γ ^ 2 - 1) * (γ - 1) * ε) = 2 * γ := by
      have h1' := hg2.ne'
      have h2' := hg1.ne'
      have h3' := hεpos.ne'
      rw [hc1]
      field_simp_ring
    obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = 1 + c := ⟨_, rfl⟩
    have hx1gt : 1 < x1 := by
      rw [hx1]
      linarith
    have hx1pos : 0 < x1 := by linarith
    have hB1 : 0 < 2 + (γ - 1) * x1 := by nlinarith
    have hD1 : 0 < (γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1) := mul_pos (mul_pos hg2 hx1pos) hB1
    have key : ε * ((γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1)) - (2 * γ * x1 - γ + 1)
        = 2 * ε * (γ ^ 2 - 1) * x1 + ε * (γ ^ 2 - 1) * (γ - 1) * x1 + (γ - 1) := by
      rw [hx1]
      linear_combination (1 + c) * hce
    have hpos : 0 < ε * ((γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1)) - (2 * γ * x1 - γ + 1) := by
      rw [key]
      have t1 : 0 < 2 * ε * (γ ^ 2 - 1) * x1 :=
        mul_pos (mul_pos (mul_pos two_pos hεpos) hg2) hx1pos
      have t2 : 0 < ε * (γ ^ 2 - 1) * (γ - 1) * x1 :=
        mul_pos (mul_pos (mul_pos hεpos hg2) hg1) hx1pos
      linarith
    have hlim := stagF_sub_limit hγ hx1pos
    have hFx1 : Fr < stagF γ x1 := by
      have hq := div_pos hpos hD1
      have e : (ε * ((γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1)) - (2 * γ * x1 - γ + 1))
            / ((γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1))
          = ε - (2 * γ * x1 - γ + 1) / ((γ ^ 2 - 1) * x1 * (2 + (γ - 1) * x1)) := by
        rw [sub_div, mul_div_assoc, div_self hD1.ne', mul_one]
      rw [e] at hq
      linarith
    have hcont : ContinuousOn (stagF γ) (Icc 1 x1) :=
      hc.mono fun x hx => lt_of_lt_of_le one_pos hx.1
    obtain ⟨xb, hxb, hFxb⟩ :=
      intermediate_value_Ioo hx1gt.le hcont ⟨by rw [hF1]; exact h1, hFx1⟩
    exact ⟨xb, hxb.1, hFxb⟩

/-- Problem 14.2 for a fixed upstream stagnation state, assembled: for every admissible heat
release `1 < T_t2/T_t1 < γ²/(γ² − 1)` there are a CJ deflagration and a CJ detonation with that
release, and the detonation reaches the lower pressure, hence (at the common static temperature,
`p2_stagnation_cj_entropy`) the higher entropy. -/
theorem p2_stagnation_summary {γ Fr : ℝ} (hγ : 1 < γ) (h1 : 1 < Fr)
    (h2 : Fr < γ ^ 2 / (γ ^ 2 - 1)) :
    ∃ xa xb, 0 < xa ∧ xa < 1 ∧ 1 < xb ∧ stagF γ xa = Fr ∧ stagF γ xb = Fr ∧
      Real.log (1 + γ * xb) - γ / (γ - 1) * Real.log (2 + (γ - 1) * xb)
        < Real.log (1 + γ * xa) - γ / (γ - 1) * Real.log (2 + (γ - 1) * xa) := by
  obtain ⟨⟨xa, hxa, hFa⟩, ⟨xb, hxb, hFb⟩⟩ := p2_cj_pair_exists hγ h1 h2
  have hxb' : 1 < xb := hxb
  refine ⟨xa, xb, hxa.1, hxa.2, hxb', hFa, hFb,
    p2_stagnation_cj_pressure hγ hxa.1 hxa.2 hxb' ?_⟩
  rw [← stagF_mul hγ hxa.1, ← stagF_mul hγ (lt_trans one_pos hxb'), hFa, hFb]

/-- The stagnation pressure along a Rayleigh line, `ln P(x) = (γ/(γ − 1))ln(2 + (γ − 1)x) − ln(1 + γx)`
(`p_t2/p_t1 = P(x₂)/P(x₁)`). -/
noncomputable def stagLogP (γ x : ℝ) : ℝ :=
  γ / (γ - 1) * Real.log (2 + (γ - 1) * x) - Real.log (1 + γ * x)

theorem stagLogP_hasDerivAt {γ x : ℝ} (hγ : 1 < γ) (hx : 0 < x) :
    HasDerivAt (stagLogP γ) (γ * (x - 1) / ((1 + γ * x) * (2 + (γ - 1) * x))) x := by
  have h1 : 0 < 1 + γ * x := by nlinarith
  have h2 : 0 < 2 + (γ - 1) * x := by nlinarith
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h10 := h1.ne'
  have h20 := h2.ne'
  have d1 := (((hasDerivAt_id' x).const_mul γ).const_add 1).log h10
  have d3 := (((hasDerivAt_id' x).const_mul (γ - 1)).const_add 2).log h20
  have h := (d3.const_mul (γ / (γ - 1))).sub d1
  show HasDerivAt (fun x => γ / (γ - 1) * Real.log (2 + (γ - 1) * x) - Real.log (1 + γ * x)) _ x
  refine h.congr_deriv ?_
  field_simp_ring

/-- Problem 14.2: heating along the subsonic branch (`x₁ < x₂ ≤ 1`) lowers the stagnation
pressure. -/
theorem p2_stagnation_pressure_loss {γ x1 x2 : ℝ} (hγ : 1 < γ) (h1 : 0 < x1) (h12 : x1 < x2)
    (h2 : x2 ≤ 1) : stagLogP γ x2 < stagLogP γ x1 := by
  have hd : ∀ x ∈ Icc x1 x2, HasDerivAt (fun y => -stagLogP γ y)
      (-(γ * (x - 1) / ((1 + γ * x) * (2 + (γ - 1) * x)))) x :=
    fun x hx => (stagLogP_hasDerivAt hγ (lt_of_lt_of_le h1 hx.1)).neg
  have h : -stagLogP γ x1 < -stagLogP γ x2 :=
    LawCP.lt_of_hasDerivAt_pos (f := fun y => -stagLogP γ y) h12 hd (fun x hx => by
    have hx0 : 0 < x := lt_trans h1 hx.1
    have hx1 : x - 1 < 0 := by linarith [hx.2]
    have : γ * (x - 1) / ((1 + γ * x) * (2 + (γ - 1) * x)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hx1)
        (mul_pos (by nlinarith) (by nlinarith))
    linarith)
  linarith

/-- Problem 14.2: reaching a CJ state (`x₂ = 1`) from any `x₁ ≠ 1` lowers the stagnation
pressure. -/
theorem p2_cj_pressure_loss {γ x1 : ℝ} (hγ : 1 < γ) (h1 : 0 < x1) (hx : x1 ≠ 1) :
    stagLogP γ 1 < stagLogP γ x1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact p2_stagnation_pressure_loss hγ h1 hlt le_rfl
  · have hd : ∀ x ∈ Icc (1 : ℝ) x1, HasDerivAt (stagLogP γ)
        (γ * (x - 1) / ((1 + γ * x) * (2 + (γ - 1) * x))) x :=
      fun x hx => stagLogP_hasDerivAt hγ (lt_of_lt_of_le one_pos hx.1)
    exact LawCP.lt_of_hasDerivAt_pos hgt hd (fun x hx => by
      have hx1 : 0 < x - 1 := by linarith [hx.1]
      exact div_pos (mul_pos (by linarith) hx1) (mul_pos (by nlinarith) (by nlinarith)))

theorem stagLogP_zero (γ : ℝ) : stagLogP γ 0 = γ / (γ - 1) * Real.log 2 := by
  unfold stagLogP
  simp

/-- Problem 14.2: heating along the supersonic branch (`1 ≤ x₂ < x₁`) also lowers the stagnation
pressure. -/
theorem p2_stagnation_pressure_loss_supersonic {γ x1 x2 : ℝ} (hγ : 1 < γ) (h2 : 1 ≤ x2)
    (h21 : x2 < x1) : stagLogP γ x2 < stagLogP γ x1 := by
  have hd : ∀ x ∈ Icc x2 x1, HasDerivAt (stagLogP γ)
      (γ * (x - 1) / ((1 + γ * x) * (2 + (γ - 1) * x))) x :=
    fun x hx => stagLogP_hasDerivAt hγ (lt_of_lt_of_le one_pos (le_trans h2 hx.1))
  exact LawCP.lt_of_hasDerivAt_pos h21 hd (fun x hx => by
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    exact div_pos (mul_pos (by linarith) hx1) (mul_pos (by nlinarith) (by nlinarith)))

/-- Problem 14.2: on a Rayleigh line (`p₂(1 + γx₂) = p₁(1 + γx₁)`) the stagnation pressures
`p_t = p((2 + (γ − 1)x)/2)^{γ/(γ−1)}` satisfy `ln(p_t2/p_t1) = ln P(x₂) − ln P(x₁)`. -/
theorem p2_stagnation_pressure_ratio {γ p1 p2 x1 x2 pt1 pt2 : ℝ} (hγ : 1 < γ) (hp1 : 0 < p1)
    (hp2 : 0 < p2) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hP : p2 * (1 + γ * x2) = p1 * (1 + γ * x1))
    (ht1 : pt1 = p1 * ((2 + (γ - 1) * x1) / 2) ^ (γ / (γ - 1)))
    (ht2 : pt2 = p2 * ((2 + (γ - 1) * x2) / 2) ^ (γ / (γ - 1))) :
    Real.log pt2 - Real.log pt1 = stagLogP γ x2 - stagLogP γ x1 := by
  have hA1 : 0 < 1 + γ * x1 := by nlinarith
  have hA2 : 0 < 1 + γ * x2 := by nlinarith
  have hB1 : 0 < 2 + (γ - 1) * x1 := by nlinarith
  have hB2 : 0 < 2 + (γ - 1) * x2 := by nlinarith
  have hq1 : 0 < (2 + (γ - 1) * x1) / 2 := by linarith
  have hq2 : 0 < (2 + (γ - 1) * x2) / 2 := by linarith
  have hlogP := congrArg Real.log hP
  rw [Real.log_mul hp2.ne' hA2.ne', Real.log_mul hp1.ne' hA1.ne'] at hlogP
  rw [ht1, ht2, Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hq1 _).ne',
    Real.log_mul hp2.ne' (Real.rpow_pos_of_pos hq2 _).ne', Real.log_rpow hq1, Real.log_rpow hq2,
    Real.log_div hB1.ne' two_ne_zero, Real.log_div hB2.ne' two_ne_zero]
  unfold stagLogP
  linear_combination hlogP

/-- The entropy increase `Δs/R = (γ/(γ − 1))ln(T_t2/T_t1) − ln(p_t2/p_t1)` across a wave on a
Rayleigh line from `x₁` to `x₂` with `T_t2/T_t1 = T_r` (`stagnation_entropy`,
`p2_stagnation_pressure_ratio`). -/
noncomputable def stagEntropy (γ Tr x1 x2 : ℝ) : ℝ :=
  γ / (γ - 1) * Real.log Tr - (stagLogP γ x2 - stagLogP γ x1)

/-- Constant-pressure combustion, the limit `x₁, x₂ → 0`, keeps the stagnation pressure:
`Δs/R = (γ/(γ − 1))ln(T_t2/T_t1)`. -/
theorem stagEntropy_constant_pressure (γ Tr : ℝ) :
    stagEntropy γ Tr 0 0 = γ / (γ - 1) * Real.log Tr := by
  unfold stagEntropy
  ring

/-- Problem 14.2: constant-pressure combustion has the minimum entropy increase. For the same
`T_t2/T_t1`, a wave that lowers the stagnation pressure (every heat addition on a Rayleigh line:
`p2_stagnation_pressure_loss`, `p2_stagnation_pressure_loss_supersonic`, `p2_cj_pressure_loss`)
produces more entropy than constant-pressure combustion. -/
theorem p2_min_entropy {γ x1 x2 Tr : ℝ} (h : stagLogP γ x2 < stagLogP γ x1) :
    stagEntropy γ Tr 0 0 < stagEntropy γ Tr x1 x2 := by
  unfold stagEntropy
  linarith

/-! ### Problem 14.3 -/

/-- Problem 14.3: the shock reflected from the wall moves at `D_R = Ma₁ − u₁` into the CJ gas,
which flows toward the wall at `u₁`, and leaves the gas at rest. Mass conservation
`ρ₂/ρ₁ = (u₁ + D_R)/D_R` and the normal-shock density ratio (14.5.11) with `M = (u₁ + D_R)/a₁` give
`M² − ((γ + 1)/2)(u₁/a₁)M − 1 = 0`. -/
theorem p3_reflected_shock_mach {γ a1 u1 M : ℝ} (ha1 : a1 ≠ 0) (hM : M ≠ 0)
    (hD : M * a1 - u1 ≠ 0) (hB : (γ - 1) * M ^ 2 + 2 ≠ 0)
    (hρ : (u1 + (M * a1 - u1)) / (M * a1 - u1) = (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2)) :
    M ^ 2 - (γ + 1) / 2 * (u1 / a1) * M - 1 = 0 := by
  linear_combination (norm := field_simp_ring)
    (-((M * a1 - u1) * ((γ - 1) * M ^ 2 + 2)) / (2 * a1 * M)) * hρ

/-- Problem 14.3: behind a strong detonation `u₁/a₁ = 1/γ` ((14.5.1)), and the positive root of
the quadratic is `M = (γ + 1 + S)/(4γ)` with `S = √(17γ² + 2γ + 1)`. -/
theorem p3_mach_root {γ S M : ℝ} (hγ : 0 < γ) (hS0 : 0 ≤ S)
    (hS : S ^ 2 = 17 * γ ^ 2 + 2 * γ + 1) (hM0 : 0 < M)
    (hq : M ^ 2 - (γ + 1) / 2 * (1 / γ) * M - 1 = 0) : M = (γ + 1 + S) / (4 * γ) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hfac : (M - (γ + 1 + S) / (4 * γ)) * (M - (γ + 1 - S) / (4 * γ)) = 0 := by
    linear_combination (norm := field_simp_ring) hq - (1 / (16 * γ ^ 2)) * hS
  have hS1 : γ + 1 < S := by nlinarith [mul_pos hγ hγ]
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · have h1 : (γ + 1 - S) / (4 * γ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

/-- Problem 14.3: with `D_CJ² = 2(γ² − 1)q_c` and `p_CJ = ρ_uD_CJ²/(γ + 1)` ((14.5.1)) and the
normal-shock pressure ratio (14.5.12), the pressure behind the reflected shock is
`p = (5γ + 1 + √(17γ² + 2γ + 1))/(2γ) · (γ − 1)ρ_uq_c`, where `ρ_u` is the reactant density, written
`ρ₁` in the problem statement. -/
theorem p3_reflected_pressure {γ ρu qc S DCJ2 pCJ M p : ℝ} (hγ : 0 < γ)
    (hS : S ^ 2 = 17 * γ ^ 2 + 2 * γ + 1) (hD : DCJ2 = 2 * (γ ^ 2 - 1) * qc)
    (hpCJ : pCJ = ρu * DCJ2 / (γ + 1)) (hM : M = (γ + 1 + S) / (4 * γ))
    (hp : p = pCJ * (1 + 2 * γ / (γ + 1) * (M ^ 2 - 1))) :
    p = (5 * γ + 1 + S) / (2 * γ) * ((γ - 1) * ρu * qc) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  subst hp hpCJ hM hD
  linear_combination (norm := field_simp_ring) ((γ - 1) * ρu * qc / (4 * γ * (γ + 1))) * hS

/-! ### Problem 14.4 -/

/-- Problem 14.4: the head `AB` of the reflected expansion is a `ζ⁻` characteristic,
`dx/dt = v − a`, through the Taylor wave, where (14.5.5) gives `v` and `a` in terms of
`ξ = x/(ta_CJ)` and `R = D_CJ/a_CJ`. With `dx/dt = a_CJ(ξ + tξ′)`,
`tξ′ + 2(γ − 1)/(γ + 1) · (ξ − R + (γ + 1)/(γ − 1)) = 0`. -/
theorem p4_head_ode {γ ξ ξ' t R aCJ v a : ℝ} (hγ1 : γ - 1 ≠ 0) (hγ : γ + 1 ≠ 0)
    (haCJ : aCJ ≠ 0) (hv : v = aCJ * ((γ - 1) / (γ + 1) * R - 1 + 2 / (γ + 1) * ξ))
    (ha : a = aCJ * (1 + (γ - 1) / (γ + 1) * (ξ - R))) (hchar : (ξ' * t + ξ) * aCJ = v - a) :
    t * ξ' + 2 * (γ - 1) / (γ + 1) * (ξ - R + (γ + 1) / (γ - 1)) = 0 := by
  subst hv ha
  linear_combination (norm := field_simp_ring) (1 / aCJ) * hchar

/-- Problem 14.4: `ξ(t) = R + c[(L/(Dt))^k − 1]` solves `tξ′ + k(ξ − R + c) = 0`; with
`k = 2(γ − 1)/(γ + 1)` and `c = (γ + 1)/(γ − 1)` this is the equation of `p4_head_ode`. -/
theorem p4_head_solution (R c k : ℝ) {L D t : ℝ} (hL : 0 < L) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun t => R + c * ((L / (D * t)) ^ k - 1)) (-(c * k * (L / (D * t)) ^ k / t)) t ∧
      t * (-(c * k * (L / (D * t)) ^ k / t)) + k * (R + c * ((L / (D * t)) ^ k - 1) - R + c)
        = 0 := by
  have hL0 := hL.ne'
  have hD0 := hD.ne'
  have ht0 := ht.ne'
  have hDt : D * t ≠ 0 := mul_ne_zero hD0 ht0
  have hX : L / (D * t) ≠ 0 := div_ne_zero hL0 hDt
  constructor
  · have h1 : HasDerivAt (fun t => D * t) (D * 1) t := (hasDerivAt_id' t).const_mul D
    have h2 : HasDerivAt (fun t => L / (D * t)) ((0 * (D * t) - L * (D * 1)) / (D * t) ^ 2) t :=
      (hasDerivAt_const t L).div h1 hDt
    have h3 := ((h2.rpow_const (p := k) (Or.inl hX)).sub_const 1).const_mul c
    refine (h3.const_add R).congr_deriv ?_
    rw [Real.rpow_sub_one hX]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (L / (D * t)) ^ k := ⟨_, rfl⟩
    rw [← hY]
    field_simp_ring
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = (L / (D * t)) ^ k := ⟨_, rfl⟩
    rw [← hY]
    field_simp_ring

/-- Problem 14.4: the head leaves `A` (`x = L` at `t_A = L/D_CJ`) with `ξ_A = R`. -/
theorem p4_head_initial (R c k : ℝ) {L D : ℝ} (hL : L ≠ 0) (hD : D ≠ 0) :
    R + c * ((L / (D * (L / D))) ^ k - 1) = R := by
  rw [show L / (D * (L / D)) = 1 by field_simp_ring, Real.one_rpow, sub_self, mul_zero, add_zero]

/-- Problem 14.4: the head reaches the tail of the Taylor wave at `B`, where (14.5.6) with `v = 0`
gives `ξ_B = X_B = (γ + 1)/2 − (γ − 1)R/2`; the solution then gives `(L/(D t_B))^k = X_B`, so
`t_B = (L/D) X_B^{−1/k}`. -/
theorem p4_time_B {k X L D tB : ℝ} (hk : k ≠ 0) (hX : 0 < X) (hL : 0 < L) (hD : 0 < D)
    (htB : 0 < tB) (h : (L / (D * tB)) ^ k = X) : tB = L / D * X ^ (-k⁻¹) := by
  have hL0 := hL.ne'
  have hD0 := hD.ne'
  have htB0 := htB.ne'
  have h1 : X ^ k⁻¹ = L / (D * tB) := by
    rw [← h, Real.rpow_rpow_inv (div_pos hL (mul_pos hD htB)).le hk]
  rw [Real.rpow_neg hX.le, h1]
  field_simp_ring

/-- Problem 14.4: the tail of the Taylor wave is the ray `x = a₃t` of the quiescent region, so
`x_B = a₃t_B`, and the head then crosses the quiescent gas at speed `a₃`, reaching the wall at
`t_C = t_B + x_B/a₃ = 2t_B`. -/
theorem p4_time_C {a3 tB xB tC : ℝ} (ha3 : a3 ≠ 0) (hxB : xB = a3 * tB)
    (htC : tC = tB + xB / a3) : tC = 2 * tB := by
  subst hxB htC
  field_simp_ring

/-- Problem 14.4 for a strong detonation (`R = D_CJ/a_CJ = (γ + 1)/γ`): `X_B = (γ + 1)/(2γ)`,
`1/k = (γ + 1)/(2(γ − 1))`, and `2(L/D)X_B^{−1/k} > 2L/D` because `X_B < 1`. -/
theorem p4_strong_wave {γ L D : ℝ} (hγ : 1 < γ) (hL : 0 < L) (hD : 0 < D) :
    (γ + 1) / 2 - (γ - 1) / 2 * ((γ + 1) / γ) = (γ + 1) / (2 * γ) ∧
      (2 * (γ - 1) / (γ + 1))⁻¹ = (γ + 1) / (2 * (γ - 1)) ∧
      2 * L / D < 2 * (L / D * ((γ + 1) / (2 * γ)) ^ (-((γ + 1) / (2 * (γ - 1))))) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  refine ⟨by field_simp_ring, by field_simp_ring, ?_⟩
  have hb0 : 0 < (γ + 1) / (2 * γ) := by apply div_pos <;> linarith
  have hb1 : (γ + 1) / (2 * γ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hz : -((γ + 1) / (2 * (γ - 1))) < 0 := by
    have : 0 < (γ + 1) / (2 * (γ - 1)) := by apply div_pos <;> linarith
    linarith
  have hP := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hb0 hb1 hz
  have hLD : 0 < L / D := div_pos hL hD
  have h1 := mul_lt_mul_of_pos_left hP hLD
  rw [show 2 * L / D = 2 * (L / D * 1) by ring]
  linarith

/-- Problem 14.4: the total time from initiation to the return of the reflected expansion to the
closed end is `t_C = (2L/D_CJ)[(γ + 1)/(2γ)]^{−(γ+1)/(2(γ−1))}`, and `t_C > 2L/D_CJ`. -/
theorem p4_total_time_strong {γ L D tB tC : ℝ} (hγ : 1 < γ) (hL : 0 < L) (hD : 0 < D)
    (htB : 0 < tB) (hB : (L / (D * tB)) ^ (2 * (γ - 1) / (γ + 1)) = (γ + 1) / (2 * γ))
    (hC : tC = 2 * tB) :
    tC = 2 * (L / D * ((γ + 1) / (2 * γ)) ^ (-((γ + 1) / (2 * (γ - 1))))) ∧ 2 * L / D < tC := by
  obtain ⟨_, h2, h3⟩ := p4_strong_wave hγ hL hD
  have hk : 2 * (γ - 1) / (γ + 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hX : 0 < (γ + 1) / (2 * γ) := div_pos (by linarith) (by linarith)
  have htB' := p4_time_B hk hX hL hD htB hB
  rw [h2] at htB'
  rw [hC, htB']
  exact ⟨rfl, h3⟩

/-! ### Problem 14.5 -/

/-- Problem 14.5: the shock-change equation. Following the shock (`d/dt = ∂/∂t + D∂/∂x`), the
energy and momentum equations give `dp/dt = −ρa²u_x + Φ + (D − u)p_x` and
`du/dt = (D − u)u_x − p_x/ρ`; along the Hugoniot `du = μ dp` with `μ = (du/dp)_H`. Eliminating
`u_x` with `m = ρ(D − u)` and the sonic parameter `η = 1 − (D − u)²/a²` gives
`(dp/dt)[1 + m(1 − η)⁻¹μ] = Φ − (ρa²/m)η p_x`. -/
theorem p5_shock_change {ρ a2 u D px ux Φ dpdt dudt μ m η : ℝ} (hρ : ρ ≠ 0) (ha2 : a2 ≠ 0)
    (hDu : D - u ≠ 0) (hm : m = ρ * (D - u)) (hη : η = 1 - (D - u) ^ 2 / a2)
    (hp : dpdt = -(ρ * a2 * ux) + Φ + (D - u) * px) (hu : dudt = (D - u) * ux - px / ρ)
    (hH : dudt = μ * dpdt) :
    dpdt * (1 + m * (1 - η)⁻¹ * μ) = Φ - ρ * a2 / m * η * px := by
  have hη1 : 1 - η = (D - u) ^ 2 / a2 := by rw [hη]; ring
  rw [hη1, hm, hη]
  linear_combination (norm := field_simp_ring) hp + (ρ * a2 / (D - u)) * hu
    - (ρ * a2 / (D - u)) * hH

/-- Problem 14.5: for a steadily moving shock the thermicity balances the pressure gradient,
`Φ = (ρa²/m)η p_x`. -/
theorem p5_steady_balance {ρ a2 u D px ux Φ dudt μ m η : ℝ} (hρ : ρ ≠ 0) (ha2 : a2 ≠ 0)
    (hDu : D - u ≠ 0) (hm : m = ρ * (D - u)) (hη : η = 1 - (D - u) ^ 2 / a2)
    (hp : (0 : ℝ) = -(ρ * a2 * ux) + Φ + (D - u) * px) (hu : dudt = (D - u) * ux - px / ρ)
    (hH : dudt = μ * 0) : Φ = ρ * a2 / m * η * px := by
  have h := p5_shock_change hρ ha2 hDu hm hη hp hu hH
  linear_combination -h

/-- Problem 14.5: in a steady wave the momentum equation gives `p_x = m u_x`, and the balance
becomes the master equation (14.5.25): `u_x(1 − (D − u)²/a²) = Φ/(ρa²)`. -/
theorem p5_steady_master {ρ a2 u D px ux Φ m η : ℝ} (hρ : ρ ≠ 0) (ha2 : a2 ≠ 0)
    (hDu : D - u ≠ 0) (hm : m = ρ * (D - u)) (hη : η = 1 - (D - u) ^ 2 / a2)
    (hpx : px = m * ux) (hbal : Φ = ρ * a2 / m * η * px) :
    ux * (1 - (D - u) ^ 2 / a2) = Φ / (ρ * a2) := by
  subst hpx hm hη
  linear_combination (norm := field_simp_ring) (-1 / (ρ * a2)) * hbal

/-- Problem 14.5: for a nonreactive gas (`Φ = 0`) behind a shock with subsonic relative flow
(`η > 0`), a positive pressure gradient makes the shock pressure decay, provided the coefficient
`1 + m(1 − η)⁻¹μ` is positive. -/
theorem p5_nonreactive_decay {dpdt K A η px : ℝ} (hK : 0 < K) (hA : 0 < A) (hη : 0 < η)
    (hpx : 0 < px) (h : dpdt * K = 0 - A * η * px) : dpdt < 0 := by
  have h1 : 0 < A * η * px := mul_pos (mul_pos hA hη) hpx
  by_contra hc
  push_neg at hc
  have h2 : 0 ≤ dpdt * K := mul_nonneg hc hK.le
  linarith

/-! ### Problem 14.6 -/

/-- Problem 14.6: for a strong detonation (`p_u = 0`) the Rayleigh line is
`p = −ρ_u²D²(1/ρ − 1/ρ_u)`; with mass conservation `ρ(D − u) = ρ_uD` the sonic condition
`(D − u)² = γp/ρ` fixes the density uniquely: `ρ*/ρ_u = (γ + 1)/γ`. -/
theorem p6_sonic_density {γ ρ ρu D u p : ℝ} (hγ : γ ≠ 0) (hρ : ρ ≠ 0) (hρu : ρu ≠ 0)
    (hD : D ≠ 0) (hsonic : (D - u) ^ 2 = γ * p / ρ)
    (hray : p = ρu ^ 2 * D ^ 2 * (1 / ρu - 1 / ρ)) (hmass : ρ * (D - u) = ρu * D) :
    ρ / ρu = (γ + 1) / γ := by
  linear_combination (norm := field_simp_ring) (-(ρ ^ 2 / (γ * ρu ^ 2 * D ^ 2))) * hsonic
    + ((ρ * (D - u) + ρu * D) / (γ * ρu ^ 2 * D ^ 2)) * hmass - (ρ / (ρu ^ 2 * D ^ 2)) * hray

/-! ### Problem 14.7 -/

/-- Problem 14.7: in the wave frame of a strong detonation, `u = ρ₀Dν` and `p = ρ₀D²(1 − ρ₀ν)`
(`ν = 1/ρ`), so the energy equation `ρ₀D d(c_pT + λq_c + u²/2)/dx = −q_L` reads
`ν′ ρ₀D²(γ − (γ + 1)ρ₀ν) = (γ − 1)(−q_cλ′ − q_L/(ρ₀D))`. -/
theorem p7_energy_volume {ν lam : ℝ → ℝ} {ν' lam' γ ρ0 D qc qL x : ℝ} (hγ : γ - 1 ≠ 0)
    (hρ0 : ρ0 ≠ 0) (hD : D ≠ 0) (hν : HasDerivAt ν ν' x) (hl : HasDerivAt lam lam' x)
    (hE : HasDerivAt (fun x => γ / (γ - 1) * (ρ0 * D ^ 2 * ν x - ρ0 ^ 2 * D ^ 2 * ν x ^ 2)
      + qc * lam x + ρ0 ^ 2 * D ^ 2 * ν x ^ 2 / 2) (-(qL / (ρ0 * D))) x) :
    ν' * (ρ0 * D ^ 2 * (γ - (γ + 1) * ρ0 * ν x)) = (γ - 1) * (-(qc * lam') - qL / (ρ0 * D)) := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * ν x) (ν x) := by
    simpa using hasDerivAt_pow 2 (ν x)
  have hν2 : HasDerivAt (fun x => ν x ^ 2) (2 * ν x * ν') x := hsq.comp x hν
  have hE' : HasDerivAt (fun x => γ / (γ - 1) * (ρ0 * D ^ 2 * ν x - ρ0 ^ 2 * D ^ 2 * ν x ^ 2)
      + qc * lam x + ρ0 ^ 2 * D ^ 2 * ν x ^ 2 / 2)
      (γ / (γ - 1) * (ρ0 * D ^ 2 * ν' - ρ0 ^ 2 * D ^ 2 * (2 * ν x * ν')) + qc * lam'
        + ρ0 ^ 2 * D ^ 2 * (2 * ν x * ν') / 2) x :=
    ((((hν.const_mul (ρ0 * D ^ 2)).sub (hν2.const_mul (ρ0 ^ 2 * D ^ 2))).const_mul
      (γ / (γ - 1))).add (hl.const_mul qc)).add ((hν2.const_mul (ρ0 ^ 2 * D ^ 2)).div_const 2)
  have h := hE.unique hE'
  linear_combination (norm := field_simp_ring) (-(γ - 1)) * h

/-- Problem 14.7: `ρ = 1/ν` has `ρ′ = −ρ²ν′`. -/
theorem p7_density_derivative {ν : ℝ → ℝ} {ν' x : ℝ} (hν : HasDerivAt ν ν' x) (h0 : ν x ≠ 0) :
    HasDerivAt (fun x => 1 / ν x) (-((1 / ν x) ^ 2 * ν')) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).div hν h0).congr_deriv ?_
  field_simp_ring

/-- Problem 14.7: in terms of the density,
`(ρ′/ρ)((γ + 1)/γ − ρ/ρ₀) = ((γ − 1)/γ)(ρ²/ρ₀²)(1/D²)(−q_cλ′ − q_L/(ρ₀D))`, i.e. the book's
expression for `ρ′/ρ` once the factor `(γ + 1)/γ − ρ/ρ₀` is nonzero. -/
theorem p7_energy_density {γ ρ0 D qc qL ρ ρ' ν' lam' : ℝ} (hγ : γ ≠ 0) (hρ : ρ ≠ 0)
    (hρ0 : ρ0 ≠ 0) (hD : D ≠ 0)
    (hν : ν' * (ρ0 * D ^ 2 * (γ - (γ + 1) * ρ0 * (1 / ρ)))
      = (γ - 1) * (-(qc * lam') - qL / (ρ0 * D)))
    (hρ' : ρ' = -(ρ ^ 2 * ν')) :
    ρ' / ρ * ((γ + 1) / γ - ρ / ρ0)
      = (γ - 1) / γ * (ρ ^ 2 / ρ0 ^ 2) * (1 / D ^ 2) * (-(qc * lam') - qL / (ρ0 * D)) := by
  linear_combination (norm := field_simp_ring) (ρ ^ 2 / (γ * ρ0 ^ 2 * D ^ 2)) * hν
    + (1 / ρ * ((γ + 1) / γ - ρ / ρ0)) * hρ'

/-- Problem 14.7: at the sonic plane `(γ + 1)/γ − ρ/ρ₀ = 0` (Problem 14.6), so a regular solution
needs `−q_cλ′ − q_L/(ρ₀D) = 0`: the reaction is not complete there,
`λ′ = −q_L/(ρ₀Dq_c) ≠ 0`. -/
theorem p7_sonic_numerator {γ ρ0 D qc qL ρ ρ' lam' : ℝ} (hγ : 1 < γ) (hρ : ρ ≠ 0)
    (hρ0 : ρ0 ≠ 0) (hD : D ≠ 0) (hqc : qc ≠ 0) (hs : (γ + 1) / γ - ρ / ρ0 = 0)
    (h : ρ' / ρ * ((γ + 1) / γ - ρ / ρ0)
      = (γ - 1) / γ * (ρ ^ 2 / ρ0 ^ 2) * (1 / D ^ 2) * (-(qc * lam') - qL / (ρ0 * D))) :
    lam' = -(qL / (ρ0 * D)) / qc := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  rw [hs, mul_zero] at h
  have hc : (γ - 1) / γ * (ρ ^ 2 / ρ0 ^ 2) * (1 / D ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hγm hγ0)
      (div_ne_zero (pow_ne_zero 2 hρ) (pow_ne_zero 2 hρ0))) (one_div_ne_zero (pow_ne_zero 2 hD))
  have h2 := (mul_eq_zero.mp h.symm).resolve_left hc
  linear_combination (norm := field_simp_ring) (-1 / qc) * h2

/-- Problem 14.7: the sonic state of a strong detonation. With `ρ*/ρ₀ = (γ + 1)/γ`, mass
`ρ*u* = ρ₀D` (14.S.7.1), momentum `p* + ρ*u*² = ρ₀D²` (14.S.7.2), and `p* = ρ*RT*`:
`u* = γD/(γ + 1)` and `RT* = γD²/(γ + 1)²`. -/
theorem p7_sonic_state {γ ρ0 ρs us ps RTs D : ℝ} (hγ : 0 < γ) (hρ0 : ρ0 ≠ 0)
    (hρs : ρs = ρ0 * (γ + 1) / γ) (hmass : ρs * us = ρ0 * D)
    (hmom : ps + ρs * us ^ 2 = ρ0 * D ^ 2) (hgas : ps = ρs * RTs) :
    us = γ * D / (γ + 1) ∧ RTs = γ * D ^ 2 / (γ + 1) ^ 2 := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hρs0 : ρs ≠ 0 := by
    rw [hρs]
    exact div_ne_zero (mul_ne_zero hρ0 hγ1) hγ0
  have hus : us = γ * D / (γ + 1) := by
    linear_combination (norm := field_simp_ring) (γ / (ρ0 * (γ + 1))) * hmass
      - (us * γ / (ρ0 * (γ + 1))) * hρs
  refine ⟨hus, ?_⟩
  linear_combination (norm := field_simp_ring) (1 / ρs) * hmom - (1 / ρs) * hgas
    - (γ * D ^ 2 / (ρs * (γ + 1))) * hρs - (us + γ * D / (γ + 1)) * hus

/-- Problem 14.7: the thermal and kinetic energy at the sonic plane,
`γ/(γ − 1) RT* + u*²/2 = γ²D²/(2(γ² − 1))`. -/
theorem p7_sonic_energy {γ D : ℝ} (hγ : 1 < γ) :
    γ / (γ - 1) * (γ * D ^ 2 / (γ + 1) ^ 2) + (γ * D / (γ + 1)) ^ 2 / 2
      = γ ^ 2 * D ^ 2 / (2 * (γ ^ 2 - 1)) := by
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  field_simp_ring

/-- Problem 14.7: with the rate `u dλ/dx = −kλⁿe^{−E_a/(RT)}` (`E_a` per unit mass) at the sonic
plane, where `u* = γD/(γ + 1)`, `RT* = γD²/(γ + 1)²` and `λ′ = −q_L/(ρ₀Dq_c)`,
`λ* = [γq_L/((γ + 1)ρ₀q_ck)]^{1/n} · exp(E_a(γ + 1)²/(nγD²))`. The book prints the exponent as
`−E_a(γ + 1)²/(nγD)` (see the corrigendum in the README). -/
theorem p7_sonic_lambda {γ qL qc k ρ0 D Ea lam n : ℝ} (hγ : 0 < γ) (hqL : 0 ≤ qL)
    (hρ0 : 0 < ρ0) (hqc : 0 < qc) (hk : 0 < k) (hD : D ≠ 0) (hn : n ≠ 0) (hlam : 0 ≤ lam)
    (hrate : γ * D / (γ + 1) * (-(qL / (ρ0 * D)) / qc)
      = -(k * lam ^ n * Real.exp (-(Ea / (γ * D ^ 2 / (γ + 1) ^ 2))))) :
    lam = (γ * qL / ((γ + 1) * ρ0 * qc * k)) ^ n⁻¹
      * Real.exp (Ea * (γ + 1) ^ 2 / (n * γ * D ^ 2)) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hρ00 := hρ0.ne'
  have hqc0 := hqc.ne'
  have hk0 := hk.ne'
  have hA : 0 ≤ γ * qL / ((γ + 1) * ρ0 * qc * k) :=
    div_nonneg (mul_nonneg hγ.le hqL)
      (mul_pos (mul_pos (mul_pos (by linarith) hρ0) hqc) hk).le
  obtain ⟨X, hX⟩ : ∃ X, X = Ea / (γ * D ^ 2 / (γ + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam ^ n := ⟨_, rfl⟩
  rw [← hX, ← hΛ] at hrate
  have hE : Real.exp (-X) * Real.exp X = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨Em, hEm⟩ : ∃ Em, Em = Real.exp (-X) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = Real.exp X := ⟨_, rfl⟩
  have hEp0 : 0 ≤ Ep := by rw [hEp]; exact (Real.exp_pos X).le
  rw [← hEm] at hrate hE
  rw [← hEp] at hE
  have h1 : Λ = γ * qL / ((γ + 1) * ρ0 * qc * k) * Ep := by
    linear_combination (norm := field_simp_ring) (Ep / k) * hrate - Λ * hE
  have h2 : lam = Λ ^ n⁻¹ := by rw [hΛ, Real.rpow_rpow_inv hlam hn]
  rw [h2, h1, Real.mul_rpow hA hEp0, hEp, ← Real.exp_mul, hX]
  congr 2
  rw [div_div_eq_mul_div]
  ring

/-- Problem 14.7, Eqs. (14.S.7.3) and (14.S.7.11)–(14.S.7.12): the total energy
`E = c_pT + λq_c + u²/2` decreases at the rate `E′ = −q_L/(ρ₀D)`; from `E = q_c + D²/2` behind the
shock to the sonic plane `x*`, where `E = γ²D²/(2(γ² − 1)) + λ*q_c`, this gives, with
`D_CJ² = 2(γ² − 1)q_c`, `(D_CJ² − D²)/D_CJ² = q_Lx*/(ρ₀Dq_c) + λ*`. -/
theorem p7_velocity_deficit {E : ℝ → ℝ} {γ D qc qL ρ0 xs ls : ℝ} (hγ : 1 < γ) (hqc : qc ≠ 0)
    (hD : D ≠ 0) (hρ0 : ρ0 ≠ 0) (hxs : 0 ≤ xs)
    (hE : ∀ x ∈ Icc 0 xs, HasDerivAt E (-(qL / (ρ0 * D))) x) (hE0 : E 0 = qc + D ^ 2 / 2)
    (hEs : E xs = γ ^ 2 * D ^ 2 / (2 * (γ ^ 2 - 1)) + ls * qc) :
    (2 * (γ ^ 2 - 1) * qc - D ^ 2) / (2 * (γ ^ 2 - 1) * qc) = qL * xs / (ρ0 * D * qc) + ls := by
  have h := LawCP.linear_ode_unique_zero hxs hE
  rw [hE0, hEs] at h
  have hg : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  linear_combination (norm := field_simp_ring) (-1 / qc) * h

/-- Problem 14.7, Eqs. (14.S.7.25)–(14.S.7.26): the deficit relation `δ = A e^{θδ}` (with
`A = q_Lx*ν_u/(D_CJq_c)` and `θ` the reduced activation energy) has a solution only if
`θA ≤ e⁻¹`, since `θA = θδe^{−θδ} ≤ e⁻¹`. -/
theorem p7_heat_necessity {θ A δ : ℝ} (h : δ = A * Real.exp (θ * δ)) :
    θ * A ≤ Real.exp (-1) := by
  have he : Real.exp (-(θ * δ)) * Real.exp (θ * δ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : θ * A = θ * δ * Real.exp (-(θ * δ)) := by
    linear_combination (-(θ * Real.exp (-(θ * δ)))) * h - (θ * A) * he
  rw [h1]
  exact LawCP.Limit.mul_exp_neg_le (θ * δ)

/-- Problem 14.7: conversely, for `0 ≤ θA ≤ e⁻¹` the deficit relation `δ = A e^{θδ}` has a
solution with `0 ≤ δ ≤ 1/θ`, so the maximum heat loss is `θA = e⁻¹`. -/
theorem p7_heat_existence {θ A : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hmax : θ * A ≤ Real.exp (-1)) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / θ ∧ δ = A * Real.exp (θ * δ) := by
  have hc : ContinuousOn (fun x : ℝ => x * Real.exp (-x)) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x)).continuousOn
  have h0 : 0 * Real.exp (-0) ≤ θ * A := by
    rw [zero_mul]
    exact mul_nonneg hθ.le hA
  have h1 : θ * A ≤ 1 * Real.exp (-1) := by
    rw [one_mul]
    exact hmax
  have hmem : θ * A ∈ Icc ((fun x : ℝ => x * Real.exp (-x)) 0)
      ((fun x : ℝ => x * Real.exp (-x)) 1) := Set.mem_Icc.mpr ⟨h0, h1⟩
  obtain ⟨x, ⟨hx0, hx1⟩, hfx⟩ := intermediate_value_Icc zero_le_one hc hmem
  have hfx' : x * Real.exp (-x) = θ * A := hfx
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hθ0 := hθ.ne'
  refine ⟨x / θ, div_nonneg hx0 hθ.le, ?_, ?_⟩
  · calc x / θ = x * θ⁻¹ := div_eq_mul_inv _ _
      _ ≤ 1 * θ⁻¹ := mul_le_mul_of_nonneg_right hx1 (inv_nonneg.mpr hθ.le)
      _ = 1 / θ := by rw [one_mul, one_div]
  · rw [show θ * (x / θ) = x by field_simp_ring]
    obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = Real.exp x := ⟨_, rfl⟩
    obtain ⟨Em, hEm⟩ : ∃ Em, Em = Real.exp (-x) := ⟨_, rfl⟩
    rw [← hEp]
    rw [← hEm, ← hEp] at he
    rw [← hEm] at hfx'
    linear_combination (norm := field_simp_ring) (Ep / θ) * hfx' - (x / θ) * he

/-- Problem 14.7, large activation energy: the induction-zone temperature perturbation with heat
loss obeys `θ′ = Ae^θ − B`; the solution with `θ(0) = 0` is
`θ = −ln[A/B + (1 − A/B)e^{Bx}]`. -/
theorem p7_runaway_solution {A B x : ℝ} (hB : B ≠ 0)
    (hw : 0 < A / B + (1 - A / B) * Real.exp (B * x)) :
    HasDerivAt (fun x => -Real.log (A / B + (1 - A / B) * Real.exp (B * x)))
      (A * Real.exp (-Real.log (A / B + (1 - A / B) * Real.exp (B * x))) - B) x := by
  have hd : HasDerivAt (fun x => A / B + (1 - A / B) * Real.exp (B * x))
      ((1 - A / B) * (Real.exp (B * x) * (B * 1))) x :=
    ((((hasDerivAt_id' x).const_mul B).exp).const_mul (1 - A / B)).const_add (A / B)
  refine ((hd.log hw.ne').neg).congr_deriv ?_
  rw [Real.exp_neg, Real.exp_log hw]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (B * x) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = A / B + (1 - A / B) * E := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by
    rw [hW, hE]
    exact hw.ne'
  rw [← hE, ← hW]
  linear_combination (norm := field_simp_ring) (B / W) * hW

theorem p7_runaway_initial (A B : ℝ) :
    -Real.log (A / B + (1 - A / B) * Real.exp (B * 0)) = 0 := by
  have h : A / B + (1 - A / B) * Real.exp (B * 0) = 1 := by
    rw [mul_zero, Real.exp_zero]
    ring
  rw [h, Real.log_one, neg_zero]

/-- Problem 14.7: for `0 < B < A` the temperature runs away (`e^{−θ} = 0`) at
`x* = (ln A − ln(A − B))/B`. -/
theorem p7_runaway_point {A B : ℝ} (hB : 0 < B) (hAB : B < A) :
    A / B + (1 - A / B) * Real.exp (B * ((Real.log A - Real.log (A - B)) / B)) = 0 := by
  have hA : 0 < A := hB.trans hAB
  have hAB' : 0 < A - B := sub_pos.mpr hAB
  have hB0 := hB.ne'
  have hA0 := hA.ne'
  have hAB0 := hAB'.ne'
  have h1 : B * ((Real.log A - Real.log (A - B)) / B) = Real.log (A / (A - B)) := by
    rw [Real.log_div hA0 hAB0]
    field_simp_ring
  rw [h1, Real.exp_log (div_pos hA hAB')]
  field_simp_ring

/-- Problem 14.7: without heat loss the runaway distance tends to the adiabatic induction length,
`x* → 1/A` as `B → 0⁺`. -/
theorem p7_runaway_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun B => (Real.log A - Real.log (A - B)) / B) (𝓝[>] 0) (𝓝 (1 / A)) := by
  have hf : HasDerivAt (fun B => -Real.log (A - B)) (-((0 - 1) / (A - 0))) 0 :=
    (((hasDerivAt_const (0 : ℝ) A).sub (hasDerivAt_id' 0)).log (by simpa using hA.ne')).neg
  have h := hf.tendsto_slope_zero_right
  rw [show -((0 - 1) / (A - 0)) = 1 / A by ring] at h
  refine h.congr fun B => ?_
  simp only [smul_eq_mul, zero_add, sub_zero]
  ring

/-! ### Problem 14.8 -/

/-- Problem 14.8: behind a strong shock (14.5.14), `γp_N/ρ_N = 2γ(γ − 1)D²/(γ + 1)²` and the flow
leaves the shock at `w = ρ_uD/ρ_N = (γ − 1)D/(γ + 1)`. -/
theorem p8_post_shock {γ ρu D pN ρN : ℝ} (hγ : 1 < γ) (hρu : ρu ≠ 0)
    (hp : pN = 2 * ρu * D ^ 2 / (γ + 1)) (hρ : ρN = ρu * (γ + 1) / (γ - 1)) :
    γ * pN / ρN = (Real.sqrt (2 * γ * (γ - 1)) * D / (γ + 1)) ^ 2 ∧
      ρu * D / ρN = (γ - 1) * D / (γ + 1) := by
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hsq : Real.sqrt (2 * γ * (γ - 1)) ^ 2 = 2 * γ * (γ - 1) := Real.sq_sqrt (by nlinarith)
  subst hp hρ
  constructor
  · rw [div_pow, mul_pow, hsq]
    field_simp_ring
  · field_simp_ring

/-- Problem 14.8: in a square-wave detonation the reaction front trails the shock by
`Δ = w t_ig`; a pulse spends `t_ig` in the induction zone and `Δ/(a − w)` returning to the shock,
so the period is `t_ig + wt_ig/(a − w) = a/(a − w) t_ig`. With the strong-shock values
(`p8_post_shock`) it is `(2γ + √(2γ(γ − 1)))/(γ + 1) · t_ig` (about `1.61 t_ig` for `γ = 1.4`). -/
theorem p8_period {γ D tig w a S : ℝ} (hγ : 1 < γ) (hD : 0 < D)
    (hS : S = Real.sqrt (2 * γ * (γ - 1))) (hw : w = (γ - 1) * D / (γ + 1))
    (ha : a = S * D / (γ + 1)) :
    tig + w * tig / (a - w) = (2 * γ + S) / (γ + 1) * tig := by
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hD0 := hD.ne'
  have hS2 : S ^ 2 = 2 * γ * (γ - 1) := by
    rw [hS, Real.sq_sqrt (by nlinarith)]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Real.sqrt_nonneg _
  have hSg : γ - 1 < S := by nlinarith [mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hγ)]
  obtain ⟨T, hT⟩ : ∃ T, T = S - (γ - 1) := ⟨_, rfl⟩
  have hT0 : T ≠ 0 := by
    rw [hT]
    exact (sub_pos.mpr hSg).ne'
  have haw : a - w = T * D / (γ + 1) := by
    rw [ha, hw, hT]
    ring
  rw [haw, hw]
  linear_combination (norm := field_simp_ring) (-tig / (T * (γ + 1))) * hS2
    + (tig * (1 - γ - S) / (T * (γ + 1))) * hT

/-- Problem 14.8: the book's period `(2 + √(2(γ − 1)))/(3 − γ) · t_ig` is what the same model
gives with the sound speed `√(2(γ − 1))D/(γ + 1)`, which lacks the factor `√γ` of the strong-shock
value (see the corrigendum in the README). -/
theorem p8_period_book_form {γ D tig w a S : ℝ} (hγ : 1 < γ) (hγ3 : γ < 3) (hD : 0 < D)
    (hS : S = Real.sqrt (2 * (γ - 1))) (hw : w = (γ - 1) * D / (γ + 1))
    (ha : a = S * D / (γ + 1)) :
    tig + w * tig / (a - w) = (2 + S) / (3 - γ) * tig := by
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have h3 : 3 - γ ≠ 0 := (by linarith : (0 : ℝ) < 3 - γ).ne'
  have hD0 := hD.ne'
  have hS2 : S ^ 2 = 2 * (γ - 1) := by
    rw [hS, Real.sq_sqrt (by linarith)]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Real.sqrt_nonneg _
  have hSg : γ - 1 < S := by
    nlinarith [mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hγ3)]
  obtain ⟨T, hT⟩ : ∃ T, T = S - (γ - 1) := ⟨_, rfl⟩
  have hT0 : T ≠ 0 := by
    rw [hT]
    exact (sub_pos.mpr hSg).ne'
  have haw : a - w = T * D / (γ + 1) := by
    rw [ha, hw, hT]
    ring
  rw [haw, hw]
  linear_combination (norm := field_simp_ring) (-tig / (T * (3 - γ))) * hS2
    + (tig * (1 - γ - S) / (T * (3 - γ))) * hT

/-! ### Problem 14.9 -/

/-- Problem 14.9: for a planar blast (`[E] = MT⁻²`, energy per unit area), the dimensionless group
`rE^bρ₁^ct^d` of (14.7.1) has `b = −1/3`, `c = 1/3`, `d = −2/3`: `R_s ∝ (E/ρ₁)^{1/3}t^{2/3}`. -/
theorem p9_planar {b c d : ℝ} (hmass : b + c = 0) (hlength : 1 - 3 * c = 0)
    (htime : -2 * b + d = 0) : b = -1 / 3 ∧ c = 1 / 3 ∧ d = -2 / 3 := by
  obtain ⟨h1, h2, h3⟩ := blast_similarity_exponents (j := 0) (by norm_num) hmass
    (by linear_combination hlength) htime
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-- Problem 14.9: for a cylindrical blast (`[E] = MLT⁻²`, energy per unit length), `b = −1/4`,
`c = 1/4`, `d = −1/2`: `R_s ∝ (E/ρ₁)^{1/4}t^{1/2}`. -/
theorem p9_cylindrical {b c d : ℝ} (hmass : b + c = 0) (hlength : 1 + b - 3 * c = 0)
    (htime : -2 * b + d = 0) : b = -1 / 4 ∧ c = 1 / 4 ∧ d = -1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := blast_similarity_exponents (j := 1) (by norm_num) hmass
    (by linear_combination hlength) htime
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-- Problem 14.9: for `R_s = Kt^n` the shock velocity is `D = dR_s/dt = nR_s/t`
(`n = 2/3, 1/2, 2/5` for planar, cylindrical, and spherical blasts). -/
theorem p9_shock_velocity (K n : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => K * t ^ n) (n * (K * t ^ n) / t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := n) (Or.inl ht.ne')).const_mul K).congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne']
  ring

end LawCP.Problems.Ch14
