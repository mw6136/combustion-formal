import LawCP.Ch06.Nonpremixed
import LawCP.Ch08.LimitPhenomena

/-!
# Limit phenomena (Law, Problems of Chapter 8)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 8.1–8.7.

## Main results

* `p1_qgen_deriv`, `p1_tangency_iff` — Problem 8.1: the Semenov tangency of the generation and
  loss curves is the S-curve turning-point condition, Eq. (8.1.24).
* `p2_neumann_temperature`, `p2_strong_shock` — Problem 8.2: the Neumann state behind the ZND
  shock, Eq. (8.S.2), and its strong-shock limits.
* `p3_sphere_outer` — Problem 8.3: the frozen outer solution around a hot sphere; ignition
  again requires `Δ ≥ Δ_I = 1`.
* `p4_coupling`, `p4_inner` — Problem 8.4: the coupling function for a porous hot plate and the
  inner relation, Eq. (8.S.8).
* `p5_profile`, `p5_surface` — Problem 8.5: the stagnation-flow coupling function and the
  surface concentration, Eq. (8.S.11).
* `p6_oxygen_flux`, `p6_burning_rate`, `p6_sensitivity` — Problem 8.6: the burning rate of a
  metal particle with surface reaction and its sensitivity to `Y_{O,∞}`, Eq. (8.S.6.3).
* `p7_eigenvalue`, `p7_critical_radius` — Problem 8.7: the flame ball with upstream radiative
  loss: the eigenvalue `Δ = e^{L̃_v}`, the existence condition `L̃_v° ≤ e^{−1}`, and the
  critical radius `r_f = e^{1/2}r_{f,ad}`.
-/

namespace LawCP.Problems.Ch08

open Real Filter Topology Set LawCP.Limit LawCP.PremixedFlame

/-! ### Problem 8.1 -/

/-- Problem 8.1: the heat-generation curve `q_gen = Da_C(T̃_ad − T̃_f)e^{−T̃_a/T̃_f}` has slope
`Da_C[−e^{−T̃_a/T̃_f} + (T̃_ad − T̃_f)(T̃_a/T̃_f²)e^{−T̃_a/T̃_f}]`. -/
theorem p1_qgen_deriv {Da Tad Ta T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => Da * ((Tad - T) * Real.exp (-Ta / T)))
      (Da * (-Real.exp (-Ta / T) + (Tad - T) * (Ta / T ^ 2 * Real.exp (-Ta / T)))) T :=
  ((((hasDerivAt_id' T).const_sub Tad).mul (hasDerivAt_exp_neg_div Ta hT)).const_mul
    Da).congr_deriv (by ring)

/-- Problem 8.1: on the generation curve (`q_loss = T̃_f − T̃_o = q_gen`), the tangency
`dq_loss/dT̃_f = 1 = dq_gen/dT̃_f` holds exactly when `1/(T̃_f − T̃_o) + 1/(T̃_ad − T̃_f) = T̃_a/T̃_f²`, the
vertical-tangent condition (8.1.24) of `scurve_log_deriv`. -/
theorem p1_tangency_iff {Da To Tad Ta T : ℝ} (h1 : To < T) (h2 : T < Tad) (hT : T ≠ 0)
    (hgen : T - To = Da * ((Tad - T) * Real.exp (-Ta / T))) :
    1 = Da * (-Real.exp (-Ta / T) + (Tad - T) * (Ta / T ^ 2 * Real.exp (-Ta / T))) ↔
      1 / (T - To) + 1 / (Tad - T) = Ta / T ^ 2 := by
  have hA : T - To ≠ 0 := (sub_pos.mpr h1).ne'
  have hB : Tad - T ≠ 0 := (sub_pos.mpr h2).ne'
  have key : (T - To) * (Tad - T) * (1 / (T - To) + 1 / (Tad - T) - Ta / T ^ 2)
      = (Tad - T) * (1 - Da * (-Real.exp (-Ta / T) + (Tad - T) * (Ta / T ^ 2 * Real.exp (-Ta / T)))) := by
    have e : (T - To) * (Tad - T) * (1 / (T - To) + 1 / (Tad - T) - Ta / T ^ 2)
        = (Tad - T) + (T - To) - (T - To) * (Tad - T) * (Ta / T ^ 2) := by field_simp_ring
    rw [e]
    linear_combination (1 - (Tad - T) * (Ta / T ^ 2)) * hgen
  constructor
  · intro h
    rw [← h, sub_self, mul_zero] at key
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hA hB)
    linarith
  · intro h
    rw [h, sub_self, mul_zero] at key
    have := (mul_eq_zero.mp key.symm).resolve_left hB
    linarith

/-! ### Problem 8.2 -/

/-- Problem 8.2, Eq. (8.S.2): behind a normal shock (`q̂ = 0`, `p2_shock_relations`), the Neumann state
has `T_N/T_u = p̂v̂ = [2γM_u² − (γ − 1)][(γ − 1)M_u² + 2]/((γ + 1)²M_u²)`, with `u_N/u_u = v̂`. -/
theorem p2_neumann_temperature {γ M2 : ℝ} (hγ : γ + 1 ≠ 0) (hM : M2 ≠ 0) :
    (1 + 2 * γ * (M2 - 1) / (γ + 1)) * ((2 + (γ - 1) * M2) / ((γ + 1) * M2))
      = (2 * γ * M2 - (γ - 1)) * ((γ - 1) * M2 + 2) / ((γ + 1) ^ 2 * M2) := by
  field_simp_ring

/-- Problem 8.2: in the strong-shock limit `M_u → ∞`, `T_N/(T_uM_u²) → 2γ(γ − 1)/(γ + 1)²` and
`u_N/u_u → (γ − 1)/(γ + 1)`. The ignition distance (8.S.3) is then `u_N t_I` with `t_I` from
Eq. (8.1.14) evaluated at `T_N` (`ignition_delay`). -/
theorem p2_strong_shock {γ : ℝ} (hγ : 0 < γ + 1) :
    Tendsto (fun M2 => (2 * γ * M2 - (γ - 1)) * ((γ - 1) * M2 + 2) / ((γ + 1) ^ 2 * M2) / M2)
        atTop (𝓝 (2 * γ * (γ - 1) / (γ + 1) ^ 2)) ∧
      Tendsto (fun M2 => (2 + (γ - 1) * M2) / ((γ + 1) * M2)) atTop
        (𝓝 ((γ - 1) / (γ + 1))) := by
  have hγ0 := hγ.ne'
  have hev : ∀ᶠ M2 : ℝ in atTop, M2 ≠ 0 := (eventually_gt_atTop 0).mono fun x hx => hx.ne'
  constructor
  · have hg : Continuous fun s : ℝ => (2 * γ - (γ - 1) * s) * ((γ - 1) + 2 * s) / (γ + 1) ^ 2 := by
      fun_prop
    have h0 : Tendsto (fun s : ℝ => (2 * γ - (γ - 1) * s) * ((γ - 1) + 2 * s) / (γ + 1) ^ 2)
        (𝓝 0) (𝓝 ((2 * γ - (γ - 1) * 0) * ((γ - 1) + 2 * 0) / (γ + 1) ^ 2)) := hg.tendsto 0
    have hv : (2 * γ - (γ - 1) * 0) * ((γ - 1) + 2 * 0) / (γ + 1) ^ 2
        = 2 * γ * (γ - 1) / (γ + 1) ^ 2 := by ring
    rw [hv] at h0
    refine (h0.comp tendsto_inv_atTop_zero).congr' (hev.mono fun M2 hM2 => ?_)
    show (2 * γ - (γ - 1) * M2⁻¹) * ((γ - 1) + 2 * M2⁻¹) / (γ + 1) ^ 2
      = (2 * γ * M2 - (γ - 1)) * ((γ - 1) * M2 + 2) / ((γ + 1) ^ 2 * M2) / M2
    rw [div_div, div_eq_div_iff (pow_ne_zero 2 hγ0)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hγ0) hM2) hM2)]
    linear_combination
      ((γ + 1) ^ 2 * (4 * γ * M2 - (γ - 1) ^ 2 * M2 - 2 * (γ - 1) * (M2 * M2⁻¹ + 1)))
        * mul_inv_cancel₀ hM2
  · have hg : Continuous fun s : ℝ => (2 * s + (γ - 1)) / (γ + 1) := by fun_prop
    have h0 : Tendsto (fun s : ℝ => (2 * s + (γ - 1)) / (γ + 1)) (𝓝 0)
        (𝓝 ((2 * 0 + (γ - 1)) / (γ + 1))) := hg.tendsto 0
    have hv : (2 * 0 + (γ - 1)) / (γ + 1) = (γ - 1) / (γ + 1) := by ring
    rw [hv] at h0
    refine (h0.comp tendsto_inv_atTop_zero).congr' (hev.mono fun M2 hM2 => ?_)
    show (2 * M2⁻¹ + (γ - 1)) / (γ + 1) = (2 + (γ - 1) * M2) / ((γ + 1) * M2)
    rw [div_eq_div_iff hγ0 (mul_ne_zero hγ0 hM2)]
    linear_combination (2 * (γ + 1)) * mul_inv_cancel₀ hM2

/-! ### Problem 8.3 -/

/-- Problem 8.3: around a hot sphere (`r̃ = r/r_s`) the frozen outer solution is
`T̃₀ = T̃_∞ + (T̃_s − T̃_∞)/r̃`: it has constant flux `r̃²T̃₀' = −(T̃_s − T̃_∞)`, `T̃₀(1) = T̃_s`, and
`β = −T̃₀'(1) = T̃_s − T̃_∞`. The inner problem is (8.2.5)–(8.2.7) again, so ignition requires
`Δ ≥ Δ_I = 1` (`hot_surface_ignition_criterion`). -/
theorem p3_sphere_outer (Ts Tinf : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => Tinf + (Ts - Tinf) / r) (-(Ts - Tinf) / r ^ 2) r ∧
      r ^ 2 * (-(Ts - Tinf) / r ^ 2) = -(Ts - Tinf) ∧ Tinf + (Ts - Tinf) / 1 = Ts := by
  refine ⟨(((hasDerivAt_const r (Ts - Tinf)).div (hasDerivAt_id' r) hr).const_add
    Tinf).congr_deriv (by field_simp_ring), by field_simp_ring, by ring⟩

/-! ### Problem 8.4 -/

/-- Problem 8.4, Eqs. (8.S.5)–(8.S.8): for `Le = 1`, `(T̃ + Ỹ_i)'' = 0` between the porous hot plate
(`T̃ = T̃_s`, `Ỹ_i = 0`) and `x̃ = 1` (`T̃_ℓ`, `Ỹ_{i,ℓ}`) gives `T̃ + Ỹ_i = T̃_s + (T̃_ℓ + Ỹ_{i,ℓ} − T̃_s)x̃`. -/
theorem p4_coupling {b db : ℝ → ℝ} {Ts Tl Yl : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt b (db x) x)
    (hdb : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt db 0 x) (h0 : b 0 = Ts) (h1 : b 1 = Tl + Yl) :
    ∀ x ∈ Icc (0 : ℝ) 1, b x = Ts + (Tl + Yl - Ts) * x :=
  (confined_outer hb hdb h0 h1).1

/-- Problem 8.4, Eq. (8.S.8): with the inner variables `T̃ = T̃_s + εθ`, `Ỹ_i = εφ_i`, `x̃ = εχ/β`, the
coupling relation becomes `θ + φ_i = (Ỹ_{i,ℓ} + T̃_ℓ − T̃_s)χ/β`, which closes the reaction term of the
structure equation. -/
theorem p4_inner {Ts Tl Yl ε β θ φ χ : ℝ} (hε : ε ≠ 0)
    (h : Ts + ε * θ + ε * φ = Ts + (Tl + Yl - Ts) * (ε * χ / β)) :
    θ + φ = (Yl + Tl - Ts) * χ / β := by
  have key : ε * (θ + φ - (Yl + Tl - Ts) * χ / β)
      = (Ts + ε * θ + ε * φ) - (Ts + (Tl + Yl - Ts) * (ε * χ / β)) := by ring
  rw [h, sub_self] at key
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hε)

/-! ### Problem 8.5 -/

/-- Problem 8.5: in the stagnation flow the coupling functions obey `β'' + yβ' = 0`, solved by
`J(y) = ∫₀^y e^{−s²/2} ds` (`J'' = −yJ'`), with `J(∞) = √(π/2)`. -/
theorem p5_profile (y : ℝ) :
    HasDerivAt LawCP.Nonpremixed.cfJ (Real.exp (-(1 / 2) * y ^ 2)) y ∧
      HasDerivAt (fun y => Real.exp (-(1 / 2) * y ^ 2)) (-y * Real.exp (-(1 / 2) * y ^ 2)) y ∧
      Tendsto LawCP.Nonpremixed.cfJ atTop (𝓝 (Real.sqrt (π / 2))) := by
  refine ⟨LawCP.Nonpremixed.hasDerivAt_cfJ y, ?_, ?_⟩
  · have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact ((h2.const_mul (-(1 / 2))).exp).congr_deriv (by ring)
  · have h := LawCP.Nonpremixed.cfJ_tendsto
    have hv : Real.sqrt (2 * π) / 2 = Real.sqrt (π / 2) := by
      rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [hv] at h

/-- Problem 8.5, Eq. (8.S.11): the surface concentrations `Ỹ_{i,s} = Ỹ_{i,∞} − √(π/2)w̃_s` are lowered by
the catalytic reaction (`w̃_s > 0`). Since the inner Damköhler number `Δ` is proportional to
`Ỹ_{F,s}^{α_F}Ỹ_{O,s}^{α_O}`, ignition becomes more difficult. -/
theorem p5_surface {Yinf ws Ys : ℝ} (hws : 0 < ws) (h : Ys = Yinf - Real.sqrt (π / 2) * ws) :
    Ys < Yinf := by
  have : 0 < Real.sqrt (π / 2) := Real.sqrt_pos.mpr (by positivity)
  have := mul_pos this hws
  linarith

/-! ### Problem 8.6 -/

/-- Problem 8.6(a), Eq. (8.S.6.1): quasi-steady oxygen transport to the particle,
`dY_O/dr̃ = (m̃_O/r̃²)(1 − Y_O)` for `r̃ = r/r_s ≥ 1`, integrates to `m̃_O = ln[(1 − Y_{O,s})/(1 − Y_{O,∞})]`. -/
theorem p6_oxygen_flux {Y dY : ℝ → ℝ} {m Ys Yinf : ℝ}
    (hY : ∀ r ≥ 1, HasDerivAt Y (dY r) r) (hode : ∀ r ≥ 1, dY r = m / r ^ 2 * (1 - Y r))
    (hlt : ∀ r ≥ 1, Y r < 1) (hY1 : Y 1 = Ys) (hlim : Tendsto Y atTop (𝓝 Yinf))
    (hinf : Yinf < 1) :
    m = Real.log ((1 - Ys) / (1 - Yinf)) := by
  have hg : ∀ r ≥ 1, HasDerivAt (fun r => Real.log (1 - Y r) - m / r) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr).ne'
    have hYr : 1 - Y r ≠ 0 := (sub_pos.mpr (hlt r hr)).ne'
    have h1 := ((hY r hr).const_sub 1).log hYr
    have h2 := (hasDerivAt_const r m).div (hasDerivAt_id' r) hr0
    refine (h1.sub h2).congr_deriv ?_
    rw [hode r hr]
    field_simp_ring
  have hc : ∀ r ≥ 1, Real.log (1 - Y r) - m / r = Real.log (1 - Ys) - m := by
    intro r hr
    have h' : Real.log (1 - Y 1) - m / 1 = Real.log (1 - Y r) - m / r :=
      eq_of_hasDerivAt_zero (f := fun r => Real.log (1 - Y r) - m / r) hr (fun y hy => hg y hy.1)
    rw [hY1, div_one] at h'
    linarith
  have hl : Tendsto (fun r => Real.log (1 - Y r) - m / r) atTop
      (𝓝 (Real.log (1 - Yinf) - 0)) := by
    have h1 : Tendsto (fun r => Real.log (1 - Y r)) atTop (𝓝 (Real.log (1 - Yinf))) :=
      (Real.continuousAt_log (sub_pos.mpr hinf).ne').tendsto.comp (tendsto_const_nhds.sub hlim)
    have h2 : Tendsto (fun r : ℝ => m / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact h1.sub h2
  have hconst : Tendsto (fun _ : ℝ => Real.log (1 - Ys) - m) atTop
      (𝓝 (Real.log (1 - Yinf) - 0)) :=
    hl.congr' (Filter.eventually_atTop.mpr ⟨1, fun r hr => hc r hr⟩)
  have e := tendsto_nhds_unique tendsto_const_nhds hconst
  have hYs : 0 < 1 - Ys := by
    rw [← hY1]
    exact sub_pos.mpr (hlt 1 le_rfl)
  rw [Real.log_div hYs.ne' (sub_pos.mpr hinf).ne']
  linarith

/-- Problem 8.6(a): with `m̃_O = σ_O m̃_F` and the surface rate `Y_{O,s} = σ_O m̃_F/k̃_s`,
`m̃_F = (1/σ_O) ln[(1 − σ_O m̃_F/k̃_s)/(1 − Y_{O,∞})]`. -/
theorem p6_burning_rate {mO mF σ k Ys Yinf : ℝ} (hσ : σ ≠ 0)
    (hmO : mO = Real.log ((1 - Ys) / (1 - Yinf))) (hO : mO = σ * mF) (hs : Ys = σ * mF / k) :
    mF = 1 / σ * Real.log ((1 - σ * mF / k) / (1 - Yinf)) := by
  rw [← hs, ← hmO, hO]
  field_simp_ring

/-- Problem 8.6(b), Eq. (8.S.6.3): differentiating the relation of (a) with respect to `Y_{O,∞}` gives
`dm̃_F/dY_{O,∞} = 1/(σ_O(1 − Y_{O,∞})[1 + 1/(k̃_s − σ_O m̃_F)])`. For `k̃_s ≫ 1` this is
`1/(σ_O(1 − Y_{O,∞}))`, which diverges as `Y_{O,∞} → 1`. -/
theorem p6_sensitivity {m : ℝ → ℝ} {m' σ k Y : ℝ} (hσ : 0 < σ) (hk0 : 0 < k) (hY : Y < 1)
    (hk : σ * m Y < k)
    (hrel : ∀ᶠ y in 𝓝 Y, σ * m y = Real.log (1 - σ * m y / k) - Real.log (1 - y))
    (hm : HasDerivAt m m' Y) :
    m' = 1 / (σ * (1 - Y) * (1 + 1 / (k - σ * m Y))) := by
  have hk0' := hk0.ne'
  have hD : k - σ * m Y ≠ 0 := (sub_pos.mpr hk).ne'
  have h1Y : 1 - Y ≠ 0 := (sub_pos.mpr hY).ne'
  have hks : 1 - σ * m Y / k ≠ 0 := by
    have : σ * m Y / k < 1 := by rw [div_lt_one hk0]; exact hk
    linarith
  have hG : HasDerivAt (fun y => Real.log (1 - σ * m y / k) - Real.log (1 - y))
      (-(σ * m' / k) / (1 - σ * m Y / k) - -1 / (1 - Y)) Y :=
    ((((hm.const_mul σ).div_const k).const_sub 1).log hks).sub
      (((hasDerivAt_id' Y).const_sub 1).log h1Y)
  have hu : σ * m' = -(σ * m' / k) / (1 - σ * m Y / k) - -1 / (1 - Y) :=
    (hm.const_mul σ).unique (hG.congr_of_eventuallyEq hrel)
  have hD1 : 1 + 1 / (k - σ * m Y) ≠ 0 := by
    have : 0 < 1 / (k - σ * m Y) := one_div_pos.mpr (sub_pos.mpr hk)
    linarith
  have key : m' * (σ * (1 - Y) * (1 + 1 / (k - σ * m Y))) - 1
      = (1 - Y) * (σ * m' - (-(σ * m' / k) / (1 - σ * m Y / k) - -1 / (1 - Y))) := by
    field_simp_ring
  have h0 : m' * (σ * (1 - Y) * (1 + 1 / (k - σ * m Y))) - 1 = 0 := by
    rw [key]
    linear_combination (1 - Y) * hu
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hσ.ne' h1Y) hD1)]
  linarith

/-! ### Problem 8.7 -/

/-- Problem 8.7, Eq. (8.S.23): with radiative loss upstream, the reaction-zone equation is
`θ'' = (Δ/2)(θ − L̃_v)e^{−θ}` with `θ(∞) = L̃_v` and `θ' → −1` upstream. Shifting `φ = θ − L̃_v` gives the
adiabatic problem with eigenvalue `Δe^{−L̃_v} = 1`, so `Δ = e^{L̃_v}`. -/
theorem p7_eigenvalue {θ θ' : ℝ → ℝ} {Δ Lv : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * ((θ χ - Lv) * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 Lv)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-1))) : Δ = Real.exp Lv := by
  have hφ : ∀ χ, HasDerivAt (fun χ => θ χ - Lv) (θ' χ) χ := fun χ => (hθ χ).sub_const Lv
  have hφ' : ∀ χ, HasDerivAt θ'
      (Δ * Real.exp (-Lv) / 2 * ((θ χ - Lv) * Real.exp (-(θ χ - Lv)))) χ := by
    intro χ
    refine (hθ' χ).congr_deriv ?_
    have e : Real.exp (-θ χ) = Real.exp (-Lv) * Real.exp (-(θ χ - Lv)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hp0' : Tendsto (fun χ => θ χ - Lv) atTop (𝓝 0) := by
    have h := hp0.sub_const Lv
    rwa [sub_self] at h
  have hm0' : Tendsto (fun χ => θ χ - Lv) atBot atTop :=
    (tendsto_atTop_add_const_right _ (-Lv) hm0).congr fun χ => by ring
  have h := laminar_flame_eigenvalue (θ := fun χ => θ χ - Lv) hφ hφ' hp0' hp1 hm0' hm1
  have e2 : Real.exp (-Lv) * Real.exp Lv = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination Real.exp Lv * h - Δ * e2

/-- Problem 8.7, Eqs. (8.S.20) and (8.S.25): with `L̃_v = (r_f/r_{f,ad})²L̃_v°`, the flame radius obeys
`y = e^{yL̃_v°}` for `y = (r_f/r_{f,ad})²`. Steady flame balls exist only for `L̃_v° ≤ e^{−1}`; at the critical
state `y = e`, that is `r_f = e^{1/2}r_{f,ad}`. In the form of Eq. (8.4.9), `r̂²ln r̂² = −L̃_v°` holds for
`r̂ = r_{f,ad}/r_f` (`r̂² = 1/y`). -/
theorem p7_critical_radius {y L : ℝ} (hy : 0 < y) (h : y = Real.exp (y * L)) :
    L ≤ Real.exp (-1) ∧ (L = Real.exp (-1) → y = Real.exp 1) ∧ 1 / y * Real.log (1 / y) = -L := by
  have hy0 := hy.ne'
  have hlog : Real.log y = y * L := by
    have h' := congrArg Real.log h
    rwa [Real.log_exp] at h'
  have hL : Real.log y * Real.exp (-Real.log y) = L := by
    rw [Real.exp_neg, Real.exp_log hy, hlog]
    field_simp_ring
  refine ⟨by rw [← hL]; exact mul_exp_neg_le _, fun hLe => ?_, ?_⟩
  · have h1 : Real.log y = 1 := mul_exp_neg_eq_iff.mp (hL.trans hLe)
    rw [← Real.exp_log hy, h1]
  · rw [one_div, Real.log_inv, hlog]
    field_simp_ring

end LawCP.Problems.Ch08
