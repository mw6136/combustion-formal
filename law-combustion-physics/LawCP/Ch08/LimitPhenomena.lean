import LawCP.Ch07.FlameStructure

/-!
# Limit phenomena (Law, Chapter 8)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes:

* Section 8.1: quenching distance and minimum ignition energy, the adiabatic thermal explosion
  (`θ = −ln(1 − t̃)` and runaway at `t̃ = 1`), the Semenov criterion, and the S-curve turning
  points of the well-stirred reactor, including the criterion (8.1.30) for a folded S-curve;
* Section 8.2: ignition by a hot surface — the first integral of the inner equation, the
  ignition criterion `Δ ≥ Δ_I = 1` (the weakly reacting inner solution exists only for
  `Δ ≤ 1`), the explicit inner solution, the confined plate, the similarity solution of the
  unconfined plate (with the heat equation), and the convection-free transformation;
* Section 8.4: extinction through volumetric heat loss — `f̃² ln f̃² = −L̃_v`, `θe^{−θ} = L̃_v`, the
  extinction state `L̃_{v,E} = e^{−1}`, `f̃_E = e^{−1/2}`, and the two branches;
* Section 8.5: Le Chatelier's rule and the flammability exponent;
* Section 8.6: the flat-burner flame.

Section 8.3 (hydrogen ignition) is computational and has no equations to formalize. The exact
turning-point conditions (8.1.24) and (8.1.29) are formalized here; their large-activation-energy
limits (8.1.25)–(8.1.28) are derived from the exact roots (8.1.29) in `LawCP.Ch08.Governing`.

## Main results

* `explosion_unique` — every solution of `dθ/dt̃ = e^θ`, `θ(0) = 0`, on `[0, t₁]` is
  `θ = −ln(1 − t̃)`, and `t₁ < 1`: thermal runaway occurs at `t̃_I = 1`, Eqs. (8.1.11)–(8.1.13).
* `semenov_criterion` — the loss line `h̃θ` is tangent to `e^θ` exactly at `θ_ig = 1`,
  `h̃_ig = e`, Eqs. (8.1.18)–(8.1.19).
* `semenov_runaway` — for `0 ≤ h̃ < e`, a solution of `dθ/dt̃ = e^θ − h̃θ`, `θ(0) = 0`, on
  `[0, t₁]` has `t₁ < e/(e − h̃)`: thermal runaway occurs in finite time, Eq. (8.1.16).
* `scurve_critical_roots` — the ignition (lower) and extinction (upper) temperatures `T̃_{f,cr}`
  solve the turning-point quadratic of `scurve_critical_quadratic`, Eq. (8.1.29).
* `folded_scurve_criterion` — a turning point exists only if `T̃_a ≥ 4T̃_o(1 + T̃_o)`,
  Eq. (8.1.30).
* `hot_surface_ignition_criterion` — `θ'(0)² = 1 − Δ`, so the inner problem has a solution only
  for `Δ ≤ Δ_I = 1`, Eqs. (8.2.15) and (8.2.18).
* `hot_surface_solution` — for `K, Δ > 0`, `θ(χ) = ln(4K/Δ) + χ − 2 ln(Ke^χ + 1)` solves
  `θ'' = −(Δ/2)e^θ`, Eq. (8.2.13).
* `similarity_heat_equation` — if `F'' = −(π/2)ηF'`, then `T̃₀(x̃, t̃) = F(x̃/√(πt̃))` solves the
  heat equation, Eqs. (8.2.27)–(8.2.29).
* `extinction_relation` — `f̃² = e^{−L̃_v/f̃²}` is `f̃² ln f̃² = −L̃_v`, and `θe^{−θ} = L̃_v` with
  `θ = L̃_v/f̃²`, Eqs. (8.4.9)–(8.4.10).
* `extinction_turning_point` — steady propagation requires `L̃_v ≤ L̃_{v,E} = e^{−1}`; at the
  extinction state `θ = 1` and `f̃_E = e^{−1/2}`, Eq. (8.4.10) and Fig. 8.4.2.
* `extinction_two_branches` — for `0 < L̃_v < e^{−1}`, `θe^{−θ} = L̃_v` has a stable solution with
  `θ < 1` and an unstable one with `θ > 1` (Fig. 8.4.2).
* `le_chatelier` — Le Chatelier's rule `(LFL)_mix = (Σ X_i/(LFL)_i)⁻¹`, Eqs. (8.5.1)–(8.5.4).
* `flat_burner_energy` — the energy balance `f̃[T̃_ad + (T̃_s − T̃_u)] − L̃_s = f̃T̃_f` of the
  flat-burner flame, Eqs. (8.6.1)–(8.6.4).
-/

namespace LawCP.Limit

open Real Filter Topology Set

/-! ### Section 8.1.1: quenching distance and minimum ignition energy -/

/-- Eqs. (8.1.1)–(8.1.3): with `d_q = ℓ_D°` and `E_{I,min} = ρ_u(ℓ_D°)³c_p(T_ad − T_u)`,
`E_{I,min} = ρ_u c_p (T_ad − T_u) d_q³`. -/
theorem ignition_energy_quenching {E ρu lD cp ΔT dq : ℝ} (hq : dq = lD)
    (hE : E = ρu * lD ^ 3 * cp * ΔT) : E = ρu * cp * ΔT * dq ^ 3 := by
  rw [hE, hq]
  ring

/-- Eq. (8.1.4): with `ℓ_D° = a p^{−n/2}` and `ρ_u = b p`, `E_{I,min} = c ρ_u (ℓ_D°)³ ∝ p^{1 − 3n/2}`. -/
theorem ignition_energy_pressure {a b c n p : ℝ} (hp : 0 < p) :
    b * p * (a * p ^ (-n / 2)) ^ 3 * c = a ^ 3 * b * c * p ^ (1 - 3 * n / 2) := by
  have h1 : (a * p ^ (-n / 2)) ^ 3 = a ^ 3 * p ^ (-(3 * n) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast (p ^ (-n / 2)) 3, ← Real.rpow_mul hp.le]
    congr 2
    push_cast
    ring
  have h2 : p ^ (1 - 3 * n / 2) = p ^ (-(3 * n) / 2) * p := by
    rw [show (1 : ℝ) - 3 * n / 2 = -(3 * n) / 2 + 1 by ring, Real.rpow_add_one hp.ne']
  rw [h1, h2]
  ring

/-- After Eq. (8.1.4): `E_{I,min}` increases with pressure exactly when `n < 2/3`. -/
theorem ignition_energy_exponent_pos {n : ℝ} : 0 < 1 - 3 * n / 2 ↔ n < 2 / 3 := by
  constructor <;> intro h <;> linarith

/-! ### Section 8.1.2: adiabatic thermal explosion -/

/-- Eqs. (8.1.6)–(8.1.8): `dT̃/dt = −dc̃_F/dt` with `T̃(0) = T̃_o`, `c̃_F(0) = 1` gives
`T̃ − T̃_o = 1 − c̃_F`. -/
theorem explosion_coupling {T c dc : ℝ → ℝ} {To : ℝ} (hT : ∀ t, HasDerivAt T (-dc t) t)
    (hc : ∀ t, HasDerivAt c (dc t) t) (hT0 : T 0 = To) (hc0 : c 0 = 1) :
    ∀ t, T t - To = 1 - c t := by
  have hz : ∀ t, HasDerivAt (fun t => T t + c t) 0 t := fun t =>
    ((hT t).add (hc t)).congr_deriv (by ring)
  intro t
  have h : T t + c t = T 0 + c 0 := eq_of_hasDerivAt_zero' (f := fun t => T t + c t) hz t 0
  rw [hT0, hc0] at h
  linarith

/-- Eq. (8.1.12): `θ = −ln(1 − t̃)` solves `dθ/dt̃ = e^θ` (8.1.11) for `t̃ < 1`, with `θ(0) = 0`. -/
theorem explosion_solution {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => -Real.log (1 - t)) (Real.exp (-Real.log (1 - t))) t := by
  have h1 : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht).ne'
  refine ((((hasDerivAt_id' t).const_sub 1).log h1).neg).congr_deriv ?_
  rw [Real.exp_neg, Real.exp_log (sub_pos.mpr ht)]
  ring

/-- Eqs. (8.1.11)–(8.1.13): every solution of `dθ/dt̃ = e^θ`, `θ(0) = 0`, on `[0, t₁]` is
`θ = −ln(1 − t̃)`, and necessarily `t₁ < 1`: thermal runaway occurs at `t̃_I = 1`. -/
theorem explosion_unique {θ : ℝ → ℝ} {t1 : ℝ} (h01 : 0 ≤ t1)
    (hθ : ∀ t ∈ Icc 0 t1, HasDerivAt θ (Real.exp (θ t)) t) (hθ0 : θ 0 = 0) :
    t1 < 1 ∧ ∀ t ∈ Icc 0 t1, θ t = -Real.log (1 - t) := by
  have hu : ∀ t ∈ Icc 0 t1, HasDerivAt (fun t => Real.exp (-θ t)) (-1) t := by
    intro t ht
    refine ((hθ t ht).neg.exp).congr_deriv ?_
    have := Real.exp_pos (θ t)
    rw [Real.exp_neg]
    field_simp
  have hsol : ∀ t ∈ Icc 0 t1, Real.exp (-θ t) = 1 - t := by
    intro t ht
    have h : Real.exp (-θ t) = Real.exp (-θ 0) + -1 * (t - 0) :=
      linear_ode_unique_zero (f := fun t => Real.exp (-θ t)) ht.1
        (fun s hs => hu s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [h, hθ0, neg_zero, Real.exp_zero]
    ring
  refine ⟨?_, fun t ht => ?_⟩
  · have h := hsol t1 ⟨h01, le_rfl⟩
    have := Real.exp_pos (-θ t1)
    linarith
  · rw [← hsol t ht, Real.log_exp, neg_neg]

/-- Eq. (8.1.12): `θ = −ln(1 − t̃) → ∞` as `t̃ → 1⁻`. -/
theorem explosion_blowup : Tendsto (fun t : ℝ => -Real.log (1 - t)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · have h : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have ht' : t < 1 := ht
      show 1 - t ∈ Set.Ioi (0 : ℝ)
      exact Set.mem_Ioi.mpr (by linarith)
  exact tendsto_neg_atBot_atTop.comp (LawCP.log_tendsto_atBot_zero_right.comp h1)

/-- Eq. (8.1.14): with `T̃ = (c_v/q_cY_{F,o})T`, `ε = T̃_o²/T̃_a` and `τ_c = ε/(Be^{−T̃_a/T̃_o})`, the ignition
delay `t_I = τ_c` is `c_v(T_o²/T_a)/(q_cY_{F,o}B e^{−T_a/T_o})`. -/
theorem ignition_delay {cv qY To Ta B : ℝ} (hcv : cv ≠ 0) (hqY : qY ≠ 0) (hTa : Ta ≠ 0) :
    (cv / qY * To) ^ 2 / (cv / qY * Ta) / (B * Real.exp (-(cv / qY * Ta) / (cv / qY * To)))
      = cv * (To ^ 2 / Ta) / (qY * B * Real.exp (-Ta / To)) := by
  have e : -(cv / qY * Ta) / (cv / qY * To) = -Ta / To := by
    rcases eq_or_ne To 0 with h | h
    · simp [h]
    · field_simp_ring
  rw [e]
  rcases eq_or_ne B 0 with hB | hB
  · simp [hB]
  · have := (Real.exp_pos (-Ta / To)).ne'
    field_simp_ring

/-! ### Section 8.1.3: nonadiabatic explosion and the Semenov criterion -/

/-- Eqs. (8.1.18)–(8.1.19), the Semenov criterion: the loss line `h̃θ` is tangent to `e^θ` exactly at
`θ_ig = 1`, `h̃_ig = e`. -/
theorem semenov_criterion {θ k : ℝ} :
    (Real.exp θ = k * θ ∧ Real.exp θ = k) ↔ (θ = 1 ∧ k = Real.exp 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hk : k ≠ 0 := by
      rw [← h2]
      exact (Real.exp_pos θ).ne'
    have hθ : θ = 1 := by
      have h3 : k * θ = k * 1 := by rw [← h1, h2, mul_one]
      exact mul_left_cancel₀ hk h3
    refine ⟨hθ, ?_⟩
    rw [← h2, hθ]
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, rfl⟩

/-- For `0 ≤ h̃ < e` the loss line lies strictly below `e^θ`: no steady state exists. -/
theorem semenov_no_steady {k : ℝ} (hk0 : 0 ≤ k) (hk : k < Real.exp 1) (θ : ℝ) :
    k * θ < Real.exp θ := by
  rcases le_or_lt θ 0 with hθ | hθ
  · nlinarith [Real.exp_pos θ]
  · have h1 : θ ≤ Real.exp (θ - 1) := by linarith [Real.add_one_le_exp (θ - 1)]
    have h2 : Real.exp 1 * Real.exp (θ - 1) = Real.exp θ := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : k * θ < Real.exp 1 * θ := mul_lt_mul_of_pos_right hk hθ
    have h4 : Real.exp 1 * θ ≤ Real.exp 1 * Real.exp (θ - 1) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    linarith

/-- The key inequality `θe^{−θ} ≤ e^{−1}`, for every real `θ`. -/
theorem mul_exp_neg_le (θ : ℝ) : θ * Real.exp (-θ) ≤ Real.exp (-1) := by
  have h1 : θ ≤ Real.exp (θ - 1) := by linarith [Real.add_one_le_exp (θ - 1)]
  have h2 : Real.exp (θ - 1) * Real.exp (-θ) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc θ * Real.exp (-θ) ≤ Real.exp (θ - 1) * Real.exp (-θ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := h2

/-- `θe^{−θ} = e^{−1}` only at `θ = 1`. -/
theorem mul_exp_neg_eq_iff {θ : ℝ} : θ * Real.exp (-θ) = Real.exp (-1) ↔ θ = 1 := by
  constructor
  · intro h
    by_contra hne
    have h1 : θ < Real.exp (θ - 1) := by
      have := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      linarith
    have h2 : θ * Real.exp (-θ) < Real.exp (θ - 1) * Real.exp (-θ) :=
      mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    have h3 : Real.exp (θ - 1) * Real.exp (-θ) = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  · rintro rfl
    ring

/-- Eq. (8.1.16) with `0 ≤ h̃ < e`: thermal runaway in finite time. Any solution of
`dθ/dt̃ = e^θ − h̃θ`, `θ(0) = 0`, on `[0, t₁]` satisfies `e^{−θ} ≤ 1 − (1 − h̃/e)t̃`, so
`t₁ < e/(e − h̃)`. -/
theorem semenov_runaway {θ : ℝ → ℝ} {k t1 : ℝ} (hk0 : 0 ≤ k) (hk : k < Real.exp 1) (h01 : 0 ≤ t1)
    (hθ : ∀ t ∈ Icc 0 t1, HasDerivAt θ (Real.exp (θ t) - k * θ t) t) (hθ0 : θ 0 = 0) :
    t1 < Real.exp 1 / (Real.exp 1 - k) := by
  have he : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hg : ∀ t ∈ Icc 0 t1, HasDerivAt
      (fun t => 1 - (1 - k * Real.exp (-1)) * t - Real.exp (-θ t))
      (k * (Real.exp (-1) - θ t * Real.exp (-θ t))) t := by
    intro t ht
    have h1 := (hθ t ht).neg.exp
    refine ((((hasDerivAt_id' t).const_mul (1 - k * Real.exp (-1))).const_sub 1).sub
      h1).congr_deriv ?_
    have e2 : Real.exp (-θ t) * Real.exp (θ t) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination e2
  have key : (1 : ℝ) - (1 - k * Real.exp (-1)) * 0 - Real.exp (-θ 0)
      ≤ 1 - (1 - k * Real.exp (-1)) * t1 - Real.exp (-θ t1) :=
    le_of_hasDerivAt_nonneg (f := fun t => 1 - (1 - k * Real.exp (-1)) * t - Real.exp (-θ t))
      (f' := fun t => k * (Real.exp (-1) - θ t * Real.exp (-θ t))) h01 hg
      (fun t _ => mul_nonneg hk0 (by linarith [mul_exp_neg_le (θ t)]))
  rw [hθ0, neg_zero, Real.exp_zero] at key
  have hpos := Real.exp_pos (-θ t1)
  have ht1 : (1 - k * Real.exp (-1)) * t1 < 1 := by linarith
  have hek : 0 < Real.exp 1 - k := by linarith
  rw [lt_div_iff₀ hek]
  have key2 : t1 * (Real.exp 1 - k) = Real.exp 1 * ((1 - k * Real.exp (-1)) * t1) := by
    linear_combination (k * t1) * he
  have := mul_lt_mul_of_pos_left ht1 (Real.exp_pos 1)
  linarith

/-- For `h̃ > e` the loss line crosses `e^θ` at some `θ_S ∈ (0, 1)` (the stable state `S` of
Figure 8.1.3). -/
theorem semenov_steady_exists {k : ℝ} (hk : Real.exp 1 < k) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, Real.exp θ = k * θ := by
  have hcont : ContinuousOn (fun θ => Real.exp θ - k * θ) (Icc 0 1) :=
    (Real.continuous_exp.sub (continuous_const.mul continuous_id)).continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((fun θ => Real.exp θ - k * θ) 1) ((fun θ => Real.exp θ - k * θ) 0) := by
    constructor
    · show Real.exp 1 - k * 1 ≤ 0
      linarith
    · show (0 : ℝ) ≤ Real.exp 0 - k * 0
      simp
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hc0' : Real.exp c - k * c = 0 := hc0
  refine ⟨c, ⟨?_, ?_⟩, by linarith⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hc0'
      simp at hc0'
    · exact h
  · rcases eq_or_lt_of_le hc.2 with h | h
    · rw [h] at hc0'
      linarith
    · exact h

/-! ### Sections 8.1.4–8.1.5: the well-stirred reactor and the S-curve -/

/-- Eq. (8.1.21) solved for the collision Damköhler number:
`Da_C = (T̃_f − T̃_o)e^{T̃_a/T̃_f}/(T̃_ad − T̃_f)`. -/
theorem wsr_damkohler {Da To Tad Ta Tf : ℝ} (h2 : Tf < Tad)
    (h : Tf - To = Da * (Tad - Tf) * Real.exp (-Ta / Tf)) :
    Da = (Tf - To) * Real.exp (Ta / Tf) / (Tad - Tf) := by
  have hB : Tad - Tf ≠ 0 := (sub_pos.mpr h2).ne'
  rw [eq_div_iff hB, h]
  have e : Real.exp (-Ta / Tf) * Real.exp (Ta / Tf) = 1 := by
    rw [← Real.exp_add, show -Ta / Tf + Ta / Tf = 0 by ring, Real.exp_zero]
  linear_combination (-(Da * (Tad - Tf))) * e

/-- Eqs. (8.1.23)–(8.1.24): `d ln Da_C/dT̃_f = 1/(T̃_f − T̃_o) + 1/(T̃_ad − T̃_f) − T̃_a/T̃_f²`, so the turning
points (vertical tangents of the S-curve) satisfy (8.1.24). -/
theorem scurve_log_deriv {To Tad Ta T : ℝ} (h1 : To < T) (h2 : T < Tad) (hT : T ≠ 0) :
    HasDerivAt (fun T => Real.log ((T - To) * Real.exp (Ta / T) / (Tad - T)))
      (1 / (T - To) + 1 / (Tad - T) - Ta / T ^ 2) T := by
  have hA : T - To ≠ 0 := (sub_pos.mpr h1).ne'
  have hB : Tad - T ≠ 0 := (sub_pos.mpr h2).ne'
  have hd : HasDerivAt (fun x => Real.log (x - To) + Ta / x - Real.log (Tad - x))
      (1 / (T - To) + 1 / (Tad - T) - Ta / T ^ 2) T := by
    have d1 := ((hasDerivAt_id' T).sub_const To).log hA
    have d2 := (hasDerivAt_const T Ta).div (hasDerivAt_id' T) hT
    have d3 := ((hasDerivAt_id' T).const_sub Tad).log hB
    exact ((d1.add d2).sub d3).congr_deriv (by field_simp_ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with x hx
  have hx1 : 0 < x - To := sub_pos.mpr hx.1
  have hx2 : 0 < Tad - x := sub_pos.mpr hx.2
  show Real.log ((x - To) * Real.exp (Ta / x) / (Tad - x))
    = Real.log (x - To) + Ta / x - Real.log (Tad - x)
  rw [Real.log_div (mul_pos hx1 (Real.exp_pos _)).ne' hx2.ne',
    Real.log_mul hx1.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Eqs. (8.1.24) and (8.1.29): with `T̃_ad = 1 + T̃_o`, the turning-point condition
`1/(T̃_f − T̃_o) + 1/(T̃_ad − T̃_f) = T̃_a/T̃_f²` is the quadratic
`(1 + 1/T̃_a)T̃_f² − (T̃_ad + T̃_o)T̃_f + T̃_oT̃_ad = 0`. -/
theorem scurve_critical_quadratic {To Tad Ta T : ℝ} (hTad : Tad = 1 + To) (hTa : Ta ≠ 0)
    (h1 : T - To ≠ 0) (h2 : Tad - T ≠ 0) (hT : T ≠ 0) :
    1 / (T - To) + 1 / (Tad - T) = Ta / T ^ 2 ↔
      (1 + 1 / Ta) * T ^ 2 - (Tad + To) * T + To * Tad = 0 := by
  have e1 : (1 / (T - To) + 1 / (Tad - T) - Ta / T ^ 2) * (Ta * (T - To) * (Tad - T) * T ^ 2)
      = Ta * ((Tad - To) * T ^ 2 - Ta * (T - To) * (Tad - T)) := by field_simp_ring
  have e2 : Ta * ((Tad - To) * T ^ 2 - Ta * (T - To) * (Tad - T))
      = Ta * Ta * ((1 + 1 / Ta) * T ^ 2 - (Tad + To) * T + To * Tad) := by
    rw [hTad]
    field_simp_ring
  rw [e2] at e1
  have hD : Ta * (T - To) * (Tad - T) * T ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hTa h1) h2) (pow_ne_zero 2 hT)
  constructor
  · intro h
    rw [h, sub_self, zero_mul] at e1
    exact (mul_eq_zero.mp e1.symm).resolve_left (mul_ne_zero hTa hTa)
  · intro h
    rw [h, mul_zero] at e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hD)

/-- Eq. (8.1.29): the two turning-point temperatures
`T̃_{f,cr} = [(T̃_ad + T̃_o) ± (1 − 4T̃_oT̃_ad/T̃_a)^{1/2}]/(2(1 + 1/T̃_a))` solve the quadratic of
`scurve_critical_quadratic` (the lower root is ignition, the upper root extinction). -/
theorem scurve_critical_roots {To Tad Ta : ℝ} (hTad : Tad = 1 + To) (hTa : 0 < Ta)
    (hdisc : 0 ≤ 1 - 4 * To * Tad / Ta) :
    (1 + 1 / Ta) * ((Tad + To + Real.sqrt (1 - 4 * To * Tad / Ta)) / (2 * (1 + 1 / Ta))) ^ 2
        - (Tad + To) * ((Tad + To + Real.sqrt (1 - 4 * To * Tad / Ta)) / (2 * (1 + 1 / Ta)))
        + To * Tad = 0 ∧
      (1 + 1 / Ta) * ((Tad + To - Real.sqrt (1 - 4 * To * Tad / Ta)) / (2 * (1 + 1 / Ta))) ^ 2
        - (Tad + To) * ((Tad + To - Real.sqrt (1 - 4 * To * Tad / Ta)) / (2 * (1 + 1 / Ta)))
        + To * Tad = 0 := by
  have ha : 1 + 1 / Ta ≠ 0 := (by linarith [one_div_pos.mpr hTa] : (0 : ℝ) < 1 + 1 / Ta).ne'
  have hd : (-(Tad + To)) ^ 2 - 4 * (1 + 1 / Ta) * (To * Tad) = 1 - 4 * To * Tad / Ta := by
    rw [hTad]
    ring
  have hd' : 0 ≤ (-(Tad + To)) ^ 2 - 4 * (1 + 1 / Ta) * (To * Tad) := by
    rw [hd]
    exact hdisc
  have hp := quadratic_root_plus (a := 1 + 1 / Ta) (b := -(Tad + To)) (c := To * Tad) ha hd'
  have hm := quadratic_root_minus (a := 1 + 1 / Ta) (b := -(Tad + To)) (c := To * Tad) ha hd'
  rw [hd, neg_neg] at hp hm
  exact ⟨by linear_combination hp, by linear_combination hm⟩

/-- Eq. (8.1.30): a turning point exists only if `1 − 4T̃_oT̃_ad/T̃_a ≥ 0`, that is
`T̃_a ≥ 4T̃_o(1 + T̃_o)`; for smaller `T̃_a` the S-curve is stretched, without ignition or extinction
states. -/
theorem folded_scurve_criterion {To Tad Ta T : ℝ} (hTad : Tad = 1 + To) (hTa : 0 < Ta)
    (hQ : (1 + 1 / Ta) * T ^ 2 - (Tad + To) * T + To * Tad = 0) : 4 * To * (1 + To) ≤ Ta := by
  have h := quadratic_root_sq (a := 1 + 1 / Ta) (b := -(Tad + To)) (c := To * Tad) (x := T)
    (by linear_combination hQ)
  have hd : (-(Tad + To)) ^ 2 - 4 * (1 + 1 / Ta) * (To * Tad) = 1 - 4 * To * (1 + To) / Ta := by
    rw [hTad]
    ring
  rw [hd] at h
  have h3 : 4 * To * (1 + To) / Ta ≤ 1 := by
    nlinarith [sq_nonneg (2 * (1 + 1 / Ta) * T + -(Tad + To))]
  rwa [div_le_one hTa] at h3

/-! ### Section 8.2: ignition by a hot surface -/

/-- Eq. (8.2.12): the first integral of the inner equation `θ'' = −(Δ/2)e^θ` (8.2.5) with the
matching `θ' → −1` (8.2.11) and `e^θ → 0` as `χ → ∞`: `(θ')² = 1 − Δe^θ`. -/
theorem hot_surface_first_integral {θ θ' : ℝ → ℝ} {Δ : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (-(Δ / 2) * Real.exp (θ χ)) χ)
    (h1 : Tendsto θ' atTop (𝓝 (-1))) (h0 : Tendsto (fun χ => Real.exp (θ χ)) atTop (𝓝 0)) :
    ∀ χ, θ' χ ^ 2 = 1 - Δ * Real.exp (θ χ) := by
  have hE : ∀ χ, HasDerivAt (fun χ => θ' χ * θ' χ + Δ * Real.exp (θ χ)) 0 χ := by
    intro χ
    have hexp : HasDerivAt (fun χ => Real.exp (θ χ)) (Real.exp (θ χ) * θ' χ) χ := (hθ χ).exp
    refine (((hθ' χ).mul (hθ' χ)).add (hexp.const_mul Δ)).congr_deriv ?_
    ring
  have hc : ∀ χ, θ' χ * θ' χ + Δ * Real.exp (θ χ) = θ' 0 * θ' 0 + Δ * Real.exp (θ 0) := fun χ =>
    eq_of_hasDerivAt_zero' (f := fun χ => θ' χ * θ' χ + Δ * Real.exp (θ χ)) hE χ 0
  have htop : Tendsto (fun χ => θ' χ * θ' χ + Δ * Real.exp (θ χ)) atTop
      (𝓝 (-1 * -1 + Δ * 0)) := (h1.mul h1).add (h0.const_mul Δ)
  have e1 := tendsto_nhds_unique tendsto_const_nhds (htop.congr fun χ => hc χ)
  intro χ
  linear_combination hc χ + e1

/-- Eqs. (8.2.15) and (8.2.18): with `θ(0) = 0` (8.2.6), the wall gradient satisfies
`θ'(0)² = 1 − Δ`. Hence the inner problem has a solution only for `Δ ≤ Δ_I = 1`, and the heat
flux from the wall, `−β θ'(0) = β(1 − Δ)^{1/2}`, vanishes exactly at ignition. -/
theorem hot_surface_ignition_criterion {θ θ' : ℝ → ℝ} {Δ : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (-(Δ / 2) * Real.exp (θ χ)) χ)
    (h1 : Tendsto θ' atTop (𝓝 (-1))) (h0 : Tendsto (fun χ => Real.exp (θ χ)) atTop (𝓝 0))
    (hθ0 : θ 0 = 0) : Δ ≤ 1 ∧ θ' 0 ^ 2 = 1 - Δ := by
  have h := hot_surface_first_integral hθ hθ' h1 h0 0
  rw [hθ0, Real.exp_zero, mul_one] at h
  exact ⟨by nlinarith [sq_nonneg (θ' 0)], h⟩

/-- Eq. (8.2.13): for `K, Δ > 0`, `θ(χ) = ln(4K/Δ) + χ − 2 ln(Ke^χ + 1)` has
`θ' = (1 − Ke^χ)/(1 + Ke^χ)` and `θ'' = −(Δ/2)e^θ`. With `K = Γ` this is the book's solution with
`e^{+χ}`, and with `K = 1/Γ` the one with `e^{−χ}`. -/
theorem hot_surface_solution {K Δ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ) (χ : ℝ) :
    HasDerivAt (fun χ => Real.log (4 * K / Δ) + χ - 2 * Real.log (K * Real.exp χ + 1))
        ((1 - K * Real.exp χ) / (1 + K * Real.exp χ)) χ ∧
      HasDerivAt (fun χ => (1 - K * Real.exp χ) / (1 + K * Real.exp χ))
        (-(Δ / 2) * Real.exp (Real.log (4 * K / Δ) + χ - 2 * Real.log (K * Real.exp χ + 1))) χ := by
  have hE := Real.exp_pos χ
  have hpos : 0 < K * Real.exp χ + 1 := add_pos (mul_pos hK hE) one_pos
  have hpos' : 0 < 1 + K * Real.exp χ := add_pos one_pos (mul_pos hK hE)
  have hpos0 := hpos.ne'
  have hpos0' := hpos'.ne'
  have hΔ0 := hΔ.ne'
  have hd : HasDerivAt (fun χ => K * Real.exp χ + 1) (K * Real.exp χ) χ :=
    ((Real.hasDerivAt_exp χ).const_mul K).add_const 1
  constructor
  · refine (((hasDerivAt_const χ (Real.log (4 * K / Δ))).add (hasDerivAt_id' χ)).sub
      ((hd.log hpos0).const_mul 2)).congr_deriv ?_
    field_simp_ring
  · have hnum : HasDerivAt (fun χ => 1 - K * Real.exp χ) (-(K * Real.exp χ)) χ :=
      ((Real.hasDerivAt_exp χ).const_mul K).const_sub 1
    have hden : HasDerivAt (fun χ => 1 + K * Real.exp χ) (K * Real.exp χ) χ :=
      ((Real.hasDerivAt_exp χ).const_mul K).const_add 1
    refine (hnum.div hden hpos0').congr_deriv ?_
    have e2 : Real.exp (2 * Real.log (K * Real.exp χ + 1)) = (K * Real.exp χ + 1) ^ 2 := by
      rw [show 2 * Real.log (K * Real.exp χ + 1)
          = Real.log (K * Real.exp χ + 1) + Real.log (K * Real.exp χ + 1) by ring,
        Real.exp_add, Real.exp_log hpos]
      ring
    have e1 : Real.exp (Real.log (4 * K / Δ) + χ - 2 * Real.log (K * Real.exp χ + 1))
        = 4 * K / Δ * Real.exp χ / (K * Real.exp χ + 1) ^ 2 := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (div_pos (by linarith) hΔ), e2]
    rw [e1]
    field_simp_ring

/-- The boundary condition (8.2.6): for the solution of `hot_surface_solution`, `θ(0) = 0` holds
exactly when `Δ(K + 1)² = 4K`. -/
theorem hot_surface_bc {K Δ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ) :
    Real.log (4 * K / Δ) + 0 - 2 * Real.log (K * Real.exp 0 + 1) = 0 ↔
      Δ * (K + 1) ^ 2 = 4 * K := by
  rw [Real.exp_zero, mul_one, add_zero]
  have hK1 : 0 < K + 1 := by linarith
  have e2 : 2 * Real.log (K + 1) = Real.log ((K + 1) ^ 2) := by
    rw [show (K + 1) ^ 2 = (K + 1) * (K + 1) by ring, Real.log_mul hK1.ne' hK1.ne']
    ring
  rw [e2, sub_eq_zero]
  have h4 : 0 < 4 * K / Δ := div_pos (by linarith) hΔ
  constructor
  · intro h
    have h' := Real.log_injOn_pos (Set.mem_Ioi.mpr h4) (Set.mem_Ioi.mpr (pow_pos hK1 2)) h
    rw [div_eq_iff hΔ.ne'] at h'
    linear_combination -h'
  · intro h
    congr 1
    rw [div_eq_iff hΔ.ne']
    linear_combination -h

/-- After Eq. (8.2.13): for `0 < Δ < 1` and `s = (1 − Δ)^{1/2}`, both `K = Γ = (1 + s)/(1 − s)` and
`K = 1/Γ` satisfy `Δ(K + 1)² = 4K`: two solutions exist for each `Δ < 1`. -/
theorem hot_surface_gamma {Δ s : ℝ} (hs2 : s ^ 2 = 1 - Δ) (hs1 : s < 1) (hs0 : 0 ≤ s) :
    Δ * ((1 + s) / (1 - s) + 1) ^ 2 = 4 * ((1 + s) / (1 - s)) ∧
      Δ * ((1 - s) / (1 + s) + 1) ^ 2 = 4 * ((1 - s) / (1 + s)) := by
  have h1 : 1 - s ≠ 0 := (by linarith : (0 : ℝ) < 1 - s).ne'
  have h2 : 1 + s ≠ 0 := (by linarith : (0 : ℝ) < 1 + s).ne'
  have hΔ : Δ = 1 - s ^ 2 := by linarith
  subst hΔ
  constructor <;> field_simp_ring

/-- Matching (8.2.10)–(8.2.11) and Eq. (8.2.14): as `χ → ∞`, `θ' → −1` and `θ + χ → ln(4/(ΔK))`. -/
theorem hot_surface_limits {K Δ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ) :
    Tendsto (fun χ => (1 - K * Real.exp χ) / (1 + K * Real.exp χ)) atTop (𝓝 (-1)) ∧
      Tendsto (fun χ => Real.log (4 * K / Δ) + χ - 2 * Real.log (K * Real.exp χ + 1) + χ) atTop
        (𝓝 (Real.log (4 / (Δ * K)))) := by
  have ht : Tendsto (fun χ => Real.exp (-χ)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hK0 := hK.ne'
  constructor
  · have hq : Tendsto (fun χ => (Real.exp (-χ) - K) * (Real.exp (-χ) + K)⁻¹) atTop
        (𝓝 ((0 - K) * (0 + K)⁻¹)) :=
      (ht.sub_const K).mul ((ht.add_const K).inv₀ (by rw [zero_add]; exact hK0))
    have hv : (0 - K) * (0 + K)⁻¹ = -1 := by field_simp
    rw [hv] at hq
    refine hq.congr fun χ => ?_
    have hE := Real.exp_pos χ
    have hEn := Real.exp_pos (-χ)
    have e : Real.exp (-χ) * Real.exp χ = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : Real.exp (-χ) + K ≠ 0 := (add_pos hEn hK).ne'
    have h2 : 1 + K * Real.exp χ ≠ 0 := (add_pos one_pos (mul_pos hK hE)).ne'
    rw [← div_eq_mul_inv, div_eq_div_iff h1 h2]
    linear_combination (2 * K) * e
  · have hl : Tendsto (fun χ => Real.log (4 * K / Δ) - 2 * Real.log (K + Real.exp (-χ))) atTop
        (𝓝 (Real.log (4 * K / Δ) - 2 * Real.log (K + 0))) :=
      (((Real.continuousAt_log (by rw [add_zero]; exact hK0)).tendsto.comp
        (tendsto_const_nhds.add ht)).const_mul 2).const_sub _
    have hv : Real.log (4 * K / Δ) - 2 * Real.log (K + 0) = Real.log (4 / (Δ * K)) := by
      rw [add_zero, Real.log_div (mul_pos (by norm_num : (0 : ℝ) < 4) hK).ne' hΔ.ne',
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hK0,
        Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (mul_pos hΔ hK).ne', Real.log_mul hΔ.ne' hK0]
      ring
    rw [hv] at hl
    refine hl.congr fun χ => ?_
    have e : K * Real.exp χ + 1 = Real.exp χ * (K + Real.exp (-χ)) := by
      rw [mul_add, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos χ).ne']
      ring
    show Real.log (4 * K / Δ) - 2 * Real.log (K + Real.exp (-χ))
      = Real.log (4 * K / Δ) + χ - 2 * Real.log (K * Real.exp χ + 1) + χ
    rw [e, Real.log_mul (Real.exp_pos χ).ne' (add_pos hK (Real.exp_pos (-χ))).ne', Real.log_exp]
    ring

/-- Eq. (8.2.14) on the two branches: with `K = Γ = (1 + s)/(1 − s)`, `4/(ΔK) = (2/(1 + s))²` (the
lower branch, `→ 1` as `Δ → 0`); with `K = 1/Γ`, `4/(ΔK) = (2/(1 − s))²`. At `Δ = 1` (`s = 0`) both give
`(θ + χ)_∞ = ln 4`. -/
theorem hot_surface_branches {Δ s : ℝ} (hs2 : s ^ 2 = 1 - Δ) (hs1 : s < 1) (hs0 : 0 ≤ s)
    (hΔ : Δ ≠ 0) :
    4 / (Δ * ((1 + s) / (1 - s))) = (2 / (1 + s)) ^ 2 ∧
      4 / (Δ * ((1 - s) / (1 + s))) = (2 / (1 - s)) ^ 2 := by
  have h1 : 1 - s ≠ 0 := (by linarith : (0 : ℝ) < 1 - s).ne'
  have h2 : 1 + s ≠ 0 := (by linarith : (0 : ℝ) < 1 + s).ne'
  have hΔ' : Δ = 1 - s ^ 2 := by linarith
  subst hΔ'
  constructor <;> field_simp_ring

/-- Eqs. (8.2.19)–(8.2.22): between the hot plate (`x̃ = 0`, `T̃_s`) and the cold plate (`x̃ = 1`, `T̃_ℓ`)
the frozen outer solution of `T̃'' = 0` is `T̃₀ = T̃_s + (T̃_ℓ − T̃_s)x̃`, so `β = −T̃₀'(0) = T̃_s − T̃_ℓ` and the
criterion (8.2.16) becomes (8.2.21). The same argument gives `T̃₁ = (θ + χ)_∞(1 − x̃)` (8.2.22). -/
theorem confined_outer {T dT : ℝ → ℝ} {Ts Tl : ℝ}
    (hT : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt T (dT x) x)
    (hdT : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dT 0 x) (h0 : T 0 = Ts) (h1 : T 1 = Tl) :
    (∀ x ∈ Icc (0 : ℝ) 1, T x = Ts + (Tl - Ts) * x) ∧ -dT 0 = Ts - Tl := by
  constructor
  · intro x hx
    have h := affine_interp_of_deriv2_zero (u := T) (u' := dT) zero_lt_one hT hdT x hx
    rw [h, h0, h1]
    ring
  · have h := affine_of_deriv2_zero (u := T) (u' := dT) hT hdT 1 ⟨zero_le_one, le_rfl⟩
    rw [h0, h1] at h
    linarith

/-- The similarity profile (8.2.30): `F(η) = T̃_s − (T̃_s − T̃_∞)∫₀^η e^{−(π/4)s²} ds`. -/
noncomputable def simProfile (Ts Tinf η : ℝ) : ℝ :=
  Ts - (Ts - Tinf) * ∫ s in (0 : ℝ)..η, Real.exp (-(π / 4) * s ^ 2)

/-- Eqs. (8.2.29)–(8.2.30): `F' = −(T̃_s − T̃_∞)e^{−(π/4)η²}` and `F'' = −(π/2)ηF'`, that is
`F'' + (π/2)ηF' = 0`; also `F(0) = T̃_s`. -/
theorem simProfile_deriv (Ts Tinf η : ℝ) :
    HasDerivAt (simProfile Ts Tinf) (-(Ts - Tinf) * Real.exp (-(π / 4) * η ^ 2)) η ∧
      HasDerivAt (fun η => -(Ts - Tinf) * Real.exp (-(π / 4) * η ^ 2))
        (-(π / 2) * η * (-(Ts - Tinf) * Real.exp (-(π / 4) * η ^ 2))) η ∧
      simProfile Ts Tinf 0 = Ts := by
  refine ⟨?_, ?_, by simp [simProfile]⟩
  · have hc : Continuous fun s : ℝ => Real.exp (-(π / 4) * s ^ 2) := by fun_prop
    have h := (hc.integral_hasStrictDerivAt 0 η).hasDerivAt
    exact ((h.const_mul (Ts - Tinf)).const_sub Ts).congr_deriv (by ring)
  · have h2 : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
    exact (((h2.const_mul (-(π / 4))).exp).const_mul (-(Ts - Tinf))).congr_deriv (by ring)

/-- `∫₀^∞ e^{−(π/4)s²} ds = 1`: the stretched coordinate `ξ` of (8.2.36) runs over `[0, 1]`. -/
theorem gauss_quarter_pi_limit :
    Tendsto (fun η => ∫ s in (0 : ℝ)..η, Real.exp (-(π / 4) * s ^ 2)) atTop (𝓝 1) := by
  have hb : (0 : ℝ) < π / 4 := by positivity
  have hI := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := MeasureTheory.volume) 0
    (integrable_exp_neg_mul_sq hb).integrableOn tendsto_id
  rw [integral_gaussian_Ioi] at hI
  have h4 : Real.sqrt (π / (π / 4)) / 2 = 1 := by
    have hπ := Real.pi_pos.ne'
    rw [show π / (π / 4) = (2 : ℝ) ^ 2 by field_simp_ring, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h4] at hI
  exact hI

/-- The boundary condition at infinity in (8.2.28): `F(η) → T̃_∞`. -/
theorem simProfile_limit (Ts Tinf : ℝ) : Tendsto (simProfile Ts Tinf) atTop (𝓝 Tinf) := by
  have h := (gauss_quarter_pi_limit.const_mul (Ts - Tinf)).const_sub Ts
  rw [mul_one, sub_sub_cancel] at h
  exact h

/-- Eqs. (8.2.27)–(8.2.29): if `F'' = −(π/2)ηF'`, then `T̃₀(x̃, t̃) = F(x̃/√(πt̃))` solves the heat equation:
`∂T̃₀/∂t̃` and `∂²T̃₀/∂x̃²` both equal `F'(η)(−η/(2t̃))`. At the surface,
`β = −∂T̃₀/∂x̃ = −F'(0)/√(πt̃)`. -/
theorem similarity_heat_equation {F F' : ℝ → ℝ} (hF : ∀ η, HasDerivAt F (F' η) η)
    (hF' : ∀ η, HasDerivAt F' (-(π / 2) * η * F' η) η) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) * (-(x / Real.sqrt (π * t)) / (2 * t))) t ∧
      HasDerivAt (fun x => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) / Real.sqrt (π * t)) x ∧
      HasDerivAt (fun x => F' (x / Real.sqrt (π * t)) / Real.sqrt (π * t))
        (F' (x / Real.sqrt (π * t)) * (-(x / Real.sqrt (π * t)) / (2 * t))) x := by
  have hπt : 0 < π * t := mul_pos Real.pi_pos ht
  have hS : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr hπt
  have hS0 := hS.ne'
  have ht0 := ht.ne'
  have hπ := Real.pi_pos.ne'
  have hS2 : Real.sqrt (π * t) ^ 2 = π * t := Real.sq_sqrt hπt.le
  have hηx : ∀ y, HasDerivAt (fun x => x / Real.sqrt (π * t)) (1 / Real.sqrt (π * t)) y :=
    fun y => (hasDerivAt_id' y).div_const _
  refine ⟨?_, ?_, ?_⟩
  · have hSd : HasDerivAt (fun t => Real.sqrt (π * t)) (π * 1 / (2 * Real.sqrt (π * t))) t :=
      ((hasDerivAt_id' t).const_mul π).sqrt hπt.ne'
    have hη : HasDerivAt (fun t => x / Real.sqrt (π * t))
        ((0 * Real.sqrt (π * t) - x * (π * 1 / (2 * Real.sqrt (π * t)))) / Real.sqrt (π * t) ^ 2) t :=
      (hasDerivAt_const t x).div hSd hS0
    have hc : HasDerivAt (fun t => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) * ((0 * Real.sqrt (π * t) - x * (π * 1 / (2 * Real.sqrt (π * t))))
          / Real.sqrt (π * t) ^ 2)) t := (hF _).comp t hη
    refine hc.congr_deriv ?_
    rw [hS2]
    field_simp_ring
  · have hc : HasDerivAt (fun x => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) * (1 / Real.sqrt (π * t))) x := (hF _).comp x (hηx x)
    exact hc.congr_deriv (by ring)
  · have hc : HasDerivAt (fun x => F' (x / Real.sqrt (π * t)))
        (-(π / 2) * (x / Real.sqrt (π * t)) * F' (x / Real.sqrt (π * t)) * (1 / Real.sqrt (π * t))) x :=
      (hF' _).comp x (hηx x)
    refine (hc.div_const (Real.sqrt (π * t))).congr_deriv ?_
    obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (π * t) := ⟨_, rfl⟩
    rw [← hq] at hS0 hS2 ⊢
    linear_combination (norm := field_simp_ring) (x * F' (x / q) / (2 * t * q ^ 3)) * hS2

/-- Eqs. (8.2.36)–(8.2.37), the convection-free formulation: with `ξ' = e^{−(π/4)η²}` and
`T̃(η) = U(ξ(η))`, `T̃' = U'(ξ)e^{−(π/4)η²}` and `T̃'' = e^{−(π/2)η²}U''(ξ) − (π/2)ηT̃'`, so that
`T̃'' + (π/2)ηT̃' = e^{−(π/2)η²}U''(ξ)`. With (8.2.33) this gives
`d²T̃/dξ² = −e^{(π/2)η²}Da_{C,t}Ỹ_{O,∞}e^{−T̃_a/T̃}`; the printed (8.2.37) lacks the minus sign (see
the corrigendum in the README). -/
theorem convection_free {U U' U'' ξ : ℝ → ℝ} {η : ℝ}
    (hξ : ∀ η, HasDerivAt ξ (Real.exp (-(π / 4) * η ^ 2)) η)
    (hU : ∀ z, HasDerivAt U (U' z) z) (hU' : ∀ z, HasDerivAt U' (U'' z) z) :
    HasDerivAt (fun η => U (ξ η)) (U' (ξ η) * Real.exp (-(π / 4) * η ^ 2)) η ∧
      HasDerivAt (fun η => U' (ξ η) * Real.exp (-(π / 4) * η ^ 2))
        (Real.exp (-(π / 2) * η ^ 2) * U'' (ξ η)
          - π / 2 * η * (U' (ξ η) * Real.exp (-(π / 4) * η ^ 2))) η := by
  refine ⟨(hU (ξ η)).comp η (hξ η), ?_⟩
  have h1 : HasDerivAt (fun η => U' (ξ η)) (U'' (ξ η) * Real.exp (-(π / 4) * η ^ 2)) η :=
    (hU' (ξ η)).comp η (hξ η)
  have h2 : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
  have h3 := (h2.const_mul (-(π / 4))).exp
  have e : Real.exp (-(π / 4) * η ^ 2) * Real.exp (-(π / 4) * η ^ 2)
      = Real.exp (-(π / 2) * η ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine (h1.mul h3).congr_deriv ?_
  linear_combination U'' (ξ η) * e

/-! ### Section 8.4: premixed flame extinction through volumetric heat loss -/

/-- Eqs. (8.4.4)–(8.4.5): the overall energy balance
`f c_p(T_ad − T_u) = f c_p(T_f − T_u) + (λ/c_p)(L₋ + L₊)/f` gives
`T_f = T_ad − (λ/c_p)(L₋ + L₊)/(f²c_p)`; here `k = λ/c_p` and `L = L₋ + L₊`. -/
theorem loss_flame_temperature {f cp Tad Tu Tf k L : ℝ} (hf : f ≠ 0) (hcp : cp ≠ 0)
    (h : f * cp * (Tad - Tu) = f * cp * (Tf - Tu) + k / f * L) :
    Tf = Tad - k * L / (f ^ 2 * cp) := by
  have key : f ^ 2 * cp * (Tf - (Tad - k * L / (f ^ 2 * cp)))
      = f * (f * cp * (Tf - Tu) + k / f * L - f * cp * (Tad - Tu)) := by field_simp_ring
  rw [← h, sub_self, mul_zero] at key
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero (pow_ne_zero 2 hf) hcp))

/-- Eqs. (8.4.7)–(8.4.8), exact form: with `T̃_f = T̃_ad(1 − δ)` and `T̃_aδ = T̃_adθ` (that is,
`T̃_f = T̃_ad − εθ` with `ε = T̃_ad²/T̃_a`), the burning-flux ratio (7.5.54) is
`(T̃_f/T̃_ad)⁴ exp[−T̃_a(1/T̃_f − 1/T̃_ad)] = (1 − δ)⁴ e^{−θ/(1 − δ)}`. -/
theorem loss_flux_exact {Ta Tad Tf θ δ : ℝ} (hTad : Tad ≠ 0) (hδ1 : 1 - δ ≠ 0)
    (hδ : Ta * δ = Tad * θ) (hTf : Tf = Tad * (1 - δ)) :
    (Tf / Tad) ^ 4 * Real.exp (-Ta * (1 / Tf - 1 / Tad))
      = (1 - δ) ^ 4 * Real.exp (-θ / (1 - δ)) := by
  subst hTf
  congr 1
  · congr 1
    field_simp_ring
  · congr 1
    have key : -Ta * (1 / (Tad * (1 - δ)) - 1 / Tad) = -(Ta * δ) / (Tad * (1 - δ)) := by
      field_simp_ring
    rw [key, hδ]
    field_simp_ring

/-- Eq. (8.4.8): as `δ = εθ/T̃_ad → 0`, the factor tends to `e^{−θ}`, giving `f̃² = e^{−θ}`. -/
theorem loss_flux_limit (θ : ℝ) :
    Tendsto (fun δ : ℝ => (1 - δ) ^ 4 * Real.exp (-θ / (1 - δ))) (𝓝 0) (𝓝 (Real.exp (-θ))) := by
  have h1 : Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
  have h3 : Tendsto (fun δ : ℝ => Real.exp (-θ * (1 - δ)⁻¹)) (𝓝 0)
      (𝓝 (Real.exp (-θ * (1 - 0)⁻¹))) :=
    (Real.continuous_exp.tendsto _).comp ((h1.inv₀ (by norm_num)).const_mul (-θ))
  have h5 := (h1.pow 4).mul h3
  have hv : (1 - 0 : ℝ) ^ 4 * Real.exp (-θ * (1 - 0)⁻¹) = Real.exp (-θ) := by norm_num
  rw [hv] at h5
  exact h5.congr fun δ => by rw [div_eq_mul_inv]

/-- Eqs. (8.4.9)–(8.4.10): `f̃² = e^{−L̃_v/f̃²}` is `f̃² ln f̃² = −L̃_v`, and with `θ = L̃_v/f̃²` it is
`θe^{−θ} = L̃_v`. -/
theorem extinction_relation {f L : ℝ} (hf : 0 < f) (h : f ^ 2 = Real.exp (-L / f ^ 2)) :
    f ^ 2 * Real.log (f ^ 2) = -L ∧ L / f ^ 2 * Real.exp (-(L / f ^ 2)) = L := by
  have hf2 : f ^ 2 ≠ 0 := (pow_pos hf 2).ne'
  have hl : Real.log (f ^ 2) = -L / f ^ 2 := by
    have h' := congrArg Real.log h
    rwa [Real.log_exp] at h'
  constructor
  · rw [hl]
    linear_combination (-L) * mul_inv_cancel₀ hf2
  · rw [show -(L / f ^ 2) = -L / f ^ 2 by ring, ← h]
    linear_combination L * mul_inv_cancel₀ hf2

/-- Eq. (8.4.10) and Figure 8.4.2: since `θe^{−θ} ≤ e^{−1}` with equality only at `θ = 1`, steady
propagation requires `L̃_v ≤ L̃_{v,E} = e^{−1}`; at the extinction state `θ = 1` and
`f̃_E = e^{−1/2} ≈ 0.61`. -/
theorem extinction_turning_point {θ L f : ℝ} (hf : 0 < f) (hθ : θ * Real.exp (-θ) = L)
    (hfθ : f ^ 2 = Real.exp (-θ)) :
    L ≤ Real.exp (-1) ∧ (L = Real.exp (-1) → θ = 1 ∧ f = Real.exp (-1 / 2)) := by
  refine ⟨by rw [← hθ]; exact mul_exp_neg_le θ, fun hL => ?_⟩
  have hθ1 : θ = 1 := mul_exp_neg_eq_iff.mp (hθ.trans hL)
  refine ⟨hθ1, ?_⟩
  rw [hθ1] at hfθ
  have h4 : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]
    norm_num
  exact eq_of_sq_eq_sq_of_nonneg hf.le (Real.exp_pos _).le (hfθ.trans h4.symm)

/-- Figure 8.4.2: for `0 < L̃_v < e^{−1}` there are two solutions of `θe^{−θ} = L̃_v`, one with `θ < 1`
(the stable, fast-burning branch) and one with `θ > 1` (the unstable branch). -/
theorem extinction_two_branches {L : ℝ} (hL0 : 0 < L) (hL : L < Real.exp (-1)) :
    (∃ θ ∈ Ioo (0 : ℝ) 1, θ * Real.exp (-θ) = L) ∧ (∃ θ, 1 < θ ∧ θ * Real.exp (-θ) = L) := by
  have hcont : Continuous fun θ : ℝ => θ * Real.exp (-θ) := by fun_prop
  constructor
  · have hmem : L ∈ Icc ((fun θ : ℝ => θ * Real.exp (-θ)) 0) ((fun θ : ℝ => θ * Real.exp (-θ)) 1) := by
      constructor
      · show (0 : ℝ) * Real.exp (-0) ≤ L
        rw [zero_mul]
        exact hL0.le
      · show L ≤ (1 : ℝ) * Real.exp (-1)
        rw [one_mul]
        exact hL.le
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    have hc0' : c * Real.exp (-c) = L := hc0
    refine ⟨c, ⟨?_, ?_⟩, hc0'⟩
    · rcases eq_or_lt_of_le hc.1 with h | h
      · rw [← h, zero_mul] at hc0'
        linarith
      · exact h
    · rcases eq_or_lt_of_le hc.2 with h | h
      · rw [h, one_mul] at hc0'
        linarith
      · exact h
  · have hlim : Tendsto (fun θ : ℝ => θ * Real.exp (-θ)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hL0))
    have hM1 : (1 : ℝ) ≤ max N 2 := le_trans (by norm_num) (le_max_right N 2)
    have hfM : max N 2 * Real.exp (-(max N 2)) < L := hN (max N 2) (le_max_left N 2)
    have hmem : L ∈ Icc ((fun θ : ℝ => θ * Real.exp (-θ)) (max N 2))
        ((fun θ : ℝ => θ * Real.exp (-θ)) 1) := by
      constructor
      · exact hfM.le
      · show L ≤ (1 : ℝ) * Real.exp (-1)
        rw [one_mul]
        exact hL.le
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hM1 hcont.continuousOn hmem
    have hc0' : c * Real.exp (-c) = L := hc0
    refine ⟨c, ?_, hc0'⟩
    rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h, one_mul] at hc0'
      linarith
    · exact h

/-! ### Section 8.5: flammability limits -/

/-- Eqs. (8.5.1)–(8.5.4), Le Chatelier's rule: if every component obeys `(LFL)_i q_{c,i} = C` and the
mixture obeys `(LFL)_mix q_{c,mix} = C` with `q_{c,mix} = Σ X_i q_{c,i}`, then
`(LFL)_mix = (Σ X_i/(LFL)_i)⁻¹`. -/
theorem le_chatelier {ι : Type*} (s : Finset ι) {X q L : ι → ℝ} {C Lmix qmix : ℝ} (hC : C ≠ 0)
    (hL : ∀ i ∈ s, L i ≠ 0) (hi : ∀ i ∈ s, L i * q i = C) (hq : qmix = ∑ i ∈ s, X i * q i)
    (hmix : Lmix * qmix = C) : Lmix = (∑ i ∈ s, X i / L i)⁻¹ := by
  have hq' : qmix = C * ∑ i ∈ s, X i / L i := by
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i his => ?_
    have h2 := hL i his
    rw [← hi i his]
    field_simp_ring
  rw [hq'] at hmix
  have hS : Lmix * ∑ i ∈ s, X i / L i = 1 := by
    have h1 : C * (Lmix * ∑ i ∈ s, X i / L i - 1) = 0 := by linear_combination hmix
    have h2 := (mul_eq_zero.mp h1).resolve_left hC
    linarith
  exact eq_inv_of_mul_eq_one_left hS

/-- Eq. (8.5.5): dilution by an inert, treated as a fuel with `(LFL)_I → ∞`:
`(X_F/(LFL)_F + X_I/(LFL)_I)⁻¹ → (LFL)_F/X_F`. -/
theorem le_chatelier_dilution {XF XI LF : ℝ} (hXF : 0 < XF) (hLF : 0 < LF) :
    Tendsto (fun LI => (XF / LF + XI / LI)⁻¹) atTop (𝓝 (LF / XF)) := by
  have h1 : Tendsto (fun LI : ℝ => XI / LI) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => XI) atTop (𝓝 XI)).div_atTop tendsto_id
  have h2 : Tendsto (fun LI => XF / LF + XI / LI) atTop (𝓝 (XF / LF + 0)) :=
    tendsto_const_nhds.add h1
  have h3 := h2.inv₀ (by rw [add_zero]; exact (div_pos hXF hLF).ne')
  rw [add_zero, inv_div] at h3
  exact h3

/-- Eqs. (8.5.6)–(8.5.7): the flammability exponent. If `ln w_T = α ln w_B + c`, then `w_T = e^c w_B^α`. -/
theorem flammability_exponent {wT wB α c : ℝ} (hT : 0 < wT) (hB : 0 < wB)
    (h : Real.log wT = α * Real.log wB + c) : wT = Real.exp c * wB ^ α := by
  rw [Real.rpow_def_of_pos hB, ← Real.exp_add,
    show c + Real.log wB * α = Real.log wT by rw [h]; ring, Real.exp_log hT]

/-! ### Section 8.6: the flat-burner flame -/

/-- Eqs. (8.6.1)–(8.6.4): the total-enthalpy flux `f̃(T̃ + Ỹ) − (T̃ + Ỹ)'` is constant; evaluated at the
burner surface (`T̃ = T̃_s`, `f̃Ỹ − Ỹ' = f̃`, `T̃' = L̃_s`) and downstream (`T̃ → T̃_f`, `Ỹ → 0`, zero
gradients), it gives `f̃[T̃_ad + (T̃_s − T̃_u)] − L̃_s = f̃T̃_f`, where `T̃_ad = T̃_u + 1`. -/
theorem flat_burner_energy {T Y dT dY : ℝ → ℝ} {f Ts Ls Tf Tu Tad : ℝ} (hTad : Tad = Tu + 1)
    (hH : ∀ x ≥ 0, HasDerivAt (fun x => f * (T x + Y x) - (dT x + dY x)) 0 x)
    (hT0 : T 0 = Ts) (hY0 : f * Y 0 - dY 0 = f) (hdT0 : dT 0 = Ls)
    (hT : Tendsto T atTop (𝓝 Tf)) (hY : Tendsto Y atTop (𝓝 0))
    (hdT : Tendsto dT atTop (𝓝 0)) (hdY : Tendsto dY atTop (𝓝 0)) :
    f * (Tad + (Ts - Tu)) - Ls = f * Tf := by
  have hc : ∀ x ≥ 0, f * (T x + Y x) - (dT x + dY x) = f * (T 0 + Y 0) - (dT 0 + dY 0) :=
    fun x hx => (eq_of_hasDerivAt_zero (f := fun x => f * (T x + Y x) - (dT x + dY x)) hx
      (fun y hy => hH y hy.1)).symm
  have hlim : Tendsto (fun x => f * (T x + Y x) - (dT x + dY x)) atTop
      (𝓝 (f * (Tf + 0) - (0 + 0))) := ((hT.add hY).const_mul f).sub (hdT.add hdY)
  have hconst : Tendsto (fun _ : ℝ => f * (T 0 + Y 0) - (dT 0 + dY 0)) atTop
      (𝓝 (f * (Tf + 0) - (0 + 0))) :=
    hlim.congr' (Filter.eventually_atTop.mpr ⟨0, fun x hx => hc x hx⟩)
  have e := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [hT0, hdT0] at e
  rw [hTad]
  linear_combination e - hY0

/-- Eqs. (8.6.5)–(8.6.6): `T̃ = T̃_s + (T̃_f − T̃_s)(e^{f̃x̃} − 1)/(e^{f̃x̃_f} − 1)` solves `f̃T̃' − T̃'' = 0` (its
second derivative is `f̃` times its first), with `T̃(0) = T̃_s`, `T̃(x̃_f) = T̃_f`; the burner heat loss is
`L̃_s = T̃'(0) = f̃(T̃_f − T̃_s)/(e^{f̃x̃_f} − 1)`. The burning flux then follows from (8.6.7), which is
`burning_flux_ratio`. -/
theorem flat_burner_profile {f Ts Tf xf : ℝ} (hden : Real.exp (f * xf) - 1 ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Ts + (Tf - Ts) * ((Real.exp (f * x) - 1) / (Real.exp (f * xf) - 1)))
        ((Tf - Ts) * (f * Real.exp (f * x) / (Real.exp (f * xf) - 1))) x ∧
      HasDerivAt (fun x => (Tf - Ts) * (f * Real.exp (f * x) / (Real.exp (f * xf) - 1)))
        (f * ((Tf - Ts) * (f * Real.exp (f * x) / (Real.exp (f * xf) - 1)))) x ∧
      Ts + (Tf - Ts) * ((Real.exp (f * 0) - 1) / (Real.exp (f * xf) - 1)) = Ts ∧
      Ts + (Tf - Ts) * ((Real.exp (f * xf) - 1) / (Real.exp (f * xf) - 1)) = Tf ∧
      (Tf - Ts) * (f * Real.exp (f * 0) / (Real.exp (f * xf) - 1))
        = f * (Tf - Ts) / (Real.exp (f * xf) - 1) := by
  refine ⟨?_, ?_, by simp, by rw [div_self hden]; ring, by rw [mul_zero, Real.exp_zero]; ring⟩
  · exact ((((hasDerivAt_exp_mul f x).sub_const 1).div_const _).const_mul (Tf - Ts)).const_add Ts
  · exact ((((hasDerivAt_exp_mul f x).const_mul f).div_const _).const_mul (Tf - Ts)).congr_deriv
      (by ring)

end LawCP.Limit
