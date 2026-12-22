import LawCP.Ch08.LimitPhenomena

/-!
# Formulations, asymptotic turning points, and heat-loss balances (Law, Chapter 8)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch08.LimitPhenomena` with:

* the nondimensional forms of the explosion (8.1.5), Semenov (8.1.15)–(8.1.17), and
  well-stirred-reactor (8.1.20)–(8.1.22) balances, and the perturbation (8.1.9)–(8.1.10);
* the large-activation-energy limits of the S-curve turning points (8.1.25)–(8.1.28), derived
  from the exact roots (8.1.29);
* hot-surface ignition: the transport operator (8.2.1), the inner problem (8.2.2)–(8.2.4), the
  outer expansion (8.2.8)–(8.2.9), the wall gradient (8.2.17), the composite solution
  (8.2.23)–(8.2.26), the unconfined case (8.2.31)–(8.2.33), and the Nusselt-number form
  (8.2.34)–(8.2.35);
* extinction by volumetric heat loss: (8.4.1)–(8.4.3), (8.4.6), and the Frank-Kamenetskii
  analysis (8.4.11)–(8.4.24);
* the flame-base stability condition (8.6.8).

## Main results

* `explosion_scaling` — in scaled variables the explosion equations read
  `dT̃/dt = B c̃_F e^{−T̃_a/T̃}` and `−dc̃_F/dt = B c̃_F e^{−T̃_a/T̃}`, Eqs. (8.1.5)–(8.1.6).
* `semenov_scaling` — the Semenov balance in the form `dθ/dt̃ = τ_cG/(ρ_oc_vε_d) − h̃θ` with
  `h̃ = τ_c/τ_L`, Eqs. (8.1.15)–(8.1.17).
* `wsr_scaling` — the reactor balance in the form `T̃_f − T̃_o = Da_C c̃_F e^{−T̃_a/T̃_f}`,
  Eqs. (8.1.20)–(8.1.22).
* `turning_points_asymptotic` — for the exact roots of (8.1.29), `T̃_{f,I} ≈ T̃_o + T̃_o²/T̃_a`,
  `Da_{C,I} ≈ e^{−1}(T̃_o²/T̃_a)e^{T̃_a/T̃_o}`, `T̃_{f,E} ≈ T̃_ad − T̃_ad²/T̃_a`, and
  `Da_{C,E} ≈ e(T̃_a/T̃_ad²)e^{T̃_a/T̃_ad}`, each with a ratio of exact to approximate that tends
  to `1` as `T̃_a → ∞`, Eqs. (8.1.25)–(8.1.28).
* `hot_surface_inner_equation` — with `T̃_in = T̃_s + εθ(χ)` the inner problem is
  `θ″ = −(Δ/2)e^{θ/(1 + εθ/T̃_s)}`, `θ(0) = 0`, Eqs. (8.2.2)–(8.2.7).
* `hot_surface_wall_gradient` — `(∂T̃_in/∂ñ)₀ = −β(1 − Δ)^{1/2}`, Eqs. (8.2.17)–(8.2.18), with
  the sign of the printed (8.2.17) corrected (see the corrigendum in the README).
* `composite_solution` — the composite solution `T̃_s − βx̃ + ε[θ(χ) − (θ + χ)_∞x̃]`,
  Eqs. (8.2.23)–(8.2.26); the printed exponent of (8.2.26) is the case `T̃_s = 1`.
* `similarity_transform` — for `T̃ = F(η)`, `η = x̃/√(πt̃)`, the equation
  `∂T̃/∂t̃ − ∂²T̃/∂x̃² = S` becomes `F″ + (π/2)ηF′ = −πt̃ S`, Eqs. (8.2.32)–(8.2.33).
* `nusselt_criterion` — the ignition criterion (8.2.16) in terms of the Nusselt number,
  Eqs. (8.2.34)–(8.2.35).
* `loss_energy_balance` — `T̃_f = T̃_ad − ε[(1/f̃)∫_a^b L̃ dx̃ + L̃₊/f̃²]`, Eqs. (8.4.13)–(8.4.19).
* `reaction_integral_limit` — `∫₀^τ t e^{−Ze t} dt → 1/Ze² = ε²` as `τ → ∞`, Eq. (8.4.23).
* `linear_loss_parameter` — for the linear loss `L = h(T − T_u)`, `L̃_v = h̃₊ + h̃₋`, Eq. (8.4.24).
* `flame_base_stability` — where `s_u = v` and `∂s_u/∂y > ∂v/∂y`, a displaced flame base returns,
  Eq. (8.6.8).
-/

namespace LawCP.Limit

open Real Filter Topology Set

/-! ### Section 8.1 -/

/-- Eqs. (8.1.5)–(8.1.6): with `T = (Q_c c_{F,o}/(c_vρ_o)) T̃` and `c_F = c_{F,o} c̃_F`, the energy
equation `ρ_oc_v dT/dt = BQ_c c_F e^{−T_a/T}` (8.1.5) becomes `dT̃/dt = B c̃_F e^{−T̃_a/T̃}` (8.1.6) with
`T̃_a = (c_vρ_o/(Q_c c_{F,o})) T_a`, and `−Q_c dc_F/dt = BQ_c c_F e^{−T_a/T}` becomes
`−dc̃_F/dt = B c̃_F e^{−T̃_a/T̃}`. -/
theorem explosion_scaling {ρo cv Qc cFo B Ta Tt dTt cFt dcFt : ℝ} (hρ : ρo ≠ 0) (hcv : cv ≠ 0)
    (hQ : Qc ≠ 0) (hc : cFo ≠ 0) :
    (ρo * cv * (Qc * cFo / (cv * ρo) * dTt)
        = B * Qc * (cFo * cFt) * Real.exp (-Ta / (Qc * cFo / (cv * ρo) * Tt)) ↔
      dTt = B * cFt * Real.exp (-(cv * ρo / (Qc * cFo) * Ta) / Tt)) ∧
    (-Qc * (cFo * dcFt) = B * Qc * (cFo * cFt) * Real.exp (-Ta / (Qc * cFo / (cv * ρo) * Tt)) ↔
      -dcFt = B * cFt * Real.exp (-(cv * ρo / (Qc * cFo) * Ta) / Tt)) := by
  have e : Real.exp (-Ta / (Qc * cFo / (cv * ρo) * Tt))
      = Real.exp (-(cv * ρo / (Qc * cFo) * Ta) / Tt) := by
    congr 1
    rw [show Qc * cFo / (cv * ρo) * Tt = Qc * cFo * Tt / (cv * ρo) by ring, div_div_eq_mul_div]
    ring
  rw [e]
  generalize Real.exp (-(cv * ρo / (Qc * cFo) * Ta) / Tt) = E
  have hQc : Qc * cFo ≠ 0 := mul_ne_zero hQ hc
  have l1 : ρo * cv * (Qc * cFo / (cv * ρo) * dTt) = Qc * cFo * dTt := by field_simp_ring
  constructor
  · constructor
    · intro h
      apply mul_left_cancel₀ hQc
      rw [← l1, h]
      ring
    · intro h
      rw [l1, h]
      ring
  · constructor
    · intro h
      apply mul_left_cancel₀ hQc
      linear_combination h
    · intro h
      linear_combination Qc * cFo * h

/-- The exact Arrhenius perturbation used in Eqs. (8.1.9) and (8.2.4): if `εT̃_a = T̃₀²`, then
`exp(−T̃_a/(T̃₀ + εθ)) = exp(−T̃_a/T̃₀) exp(θ/(1 + εθ/T̃₀))`, whose second factor tends to `e^θ` as
`ε → 0`. -/
theorem arrhenius_perturbation {T0 Ta ε θ : ℝ} (hT0 : T0 ≠ 0) (hε : ε * Ta = T0 ^ 2)
    (h : T0 + ε * θ ≠ 0) :
    Real.exp (-Ta / (T0 + ε * θ)) = Real.exp (-Ta / T0) * Real.exp (θ / (1 + ε * θ / T0)) := by
  rw [← Real.exp_add]
  congr 1
  have e1 : 1 + ε * θ / T0 = (T0 + ε * θ) / T0 := by field_simp_ring
  rw [e1, div_div_eq_mul_div, div_add_div _ _ hT0 h, div_eq_div_iff h (mul_ne_zero hT0 h)]
  linear_combination (T0 + ε * θ) * θ * hε

/-- Eqs. (8.1.9)–(8.1.11): with `T̃ = T̃_o + εθ` (8.1.9), the coupling (8.1.8) gives `c̃_F = 1 − εθ`,
which tends to `1` (8.1.10), and the rate `c̃_F e^{θ/(1 + εθ/T̃_o)}` tends to `e^θ` as `ε → 0`, which is
the right side of Eq. (8.1.11). -/
theorem explosion_leading_order (To θ : ℝ) :
    Tendsto (fun ε : ℝ => 1 - ε * θ) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ => (1 - ε * θ) * Real.exp (θ / (1 + ε * θ / To))) (𝓝 0)
        (𝓝 (Real.exp θ)) := by
  have h0 : Tendsto (fun ε : ℝ => ε * θ) (𝓝 0) (𝓝 (0 * θ)) := tendsto_id.mul_const θ
  have h1 : Tendsto (fun ε : ℝ => 1 - ε * θ) (𝓝 0) (𝓝 (1 - 0 * θ)) := tendsto_const_nhds.sub h0
  have h2 : Tendsto (fun ε : ℝ => 1 + ε * θ / To) (𝓝 0) (𝓝 (1 + 0 * θ / To)) :=
    tendsto_const_nhds.add (h0.div_const To)
  have hne : (1 : ℝ) + 0 * θ / To ≠ 0 := by simp
  have h3 : Tendsto (fun ε : ℝ => θ / (1 + ε * θ / To)) (𝓝 0) (𝓝 (θ / (1 + 0 * θ / To))) :=
    tendsto_const_nhds.div h2 hne
  have h4 := (Real.continuous_exp.tendsto _).comp h3
  have h5 := h1.mul h4
  have v1 : (1 : ℝ) - 0 * θ = 1 := by ring
  have v2 : θ / (1 + 0 * θ / To) = θ := by simp
  rw [v1] at h1 h5
  rw [v2, one_mul] at h5
  exact ⟨h1, h5⟩

/-- Eqs. (8.1.15)–(8.1.17): dividing `Vρ_oc_v dT/dt = VG − Sh(T − T_o)` by `Vρ_oc_v` and writing
`T − T_o = ε_d θ`, `t = τ_c t̃`, gives `dθ/dt̃ = τ_cG/(ρ_oc_vε_d) − h̃θ` with `h̃ = τ_c/τ_L` and
`τ_L = c_vρ_o/((S/V)h)` (8.1.17). (With `G = Q_cBc_Fe^{−T_a/T}` the first term is `e^θ`, Eq. (8.1.16).) -/
theorem semenov_scaling {V S h ρo cv G εd τc θ dθ : ℝ} (hV : V ≠ 0)
    (hρ : ρo ≠ 0) (hcv : cv ≠ 0) (hεd : εd ≠ 0) (hτc : τc ≠ 0) :
    V * ρo * cv * (εd * dθ / τc) - (V * G - S * h * (εd * θ))
      = V * ρo * cv * εd / τc *
        (dθ - (τc * G / (ρo * cv * εd) - τc / (cv * ρo / (S / V * h)) * θ)) := by
  field_simp_ring

/-- Eqs. (8.1.20)–(8.1.22): with `T̃ = c_pT/(q_cY_{F,o})`, `c_F = c_{F,o}c̃_F`, and
`Q_cc_{F,o} = ρ_oq_cY_{F,o}`, the reactor balance `V̇ρ_oc_p(T_f − T_o) = VQ_cBc_Fe^{−T_a/T_f}` (8.1.20) is
`T̃_f − T̃_o = Da_C c̃_F e^{−T̃_a/T̃_f}` with `Da_C = B/(V̇/V)` (8.1.22), Eq. (8.1.21). Here `E` is the
Arrhenius factor. -/
theorem wsr_scaling {Vd V ρo cp Tf To Qc B cFo cFt E qc YFo : ℝ} (hVd : Vd ≠ 0)
    (hρ : ρo ≠ 0) (hq : qc ≠ 0) (hY : YFo ≠ 0) (hQ : Qc * cFo = ρo * qc * YFo) :
    Vd * ρo * cp * (Tf - To) = V * Qc * B * (cFo * cFt) * E ↔
      cp * Tf / (qc * YFo) - cp * To / (qc * YFo) = B / (Vd / V) * cFt * E := by
  have hden : Vd * ρo * qc * YFo ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hVd hρ) hq) hY
  have key : cp * Tf / (qc * YFo) - cp * To / (qc * YFo) - B / (Vd / V) * cFt * E
      = (Vd * ρo * cp * (Tf - To) - V * Qc * B * (cFo * cFt) * E) / (Vd * ρo * qc * YFo) := by
    have hQ' : V * Qc * B * (cFo * cFt) * E = V * (Qc * cFo) * B * cFt * E := by ring
    rw [hQ', hQ]
    field_simp_ring
  constructor
  · intro h
    have h0 : cp * Tf / (qc * YFo) - cp * To / (qc * YFo) - B / (Vd / V) * cFt * E = 0 := by
      rw [key, h, sub_self, zero_div]
    linarith
  · intro h
    have h0 : (Vd * ρo * cp * (Tf - To) - V * Qc * B * (cFo * cFt) * E)
        / (Vd * ρo * qc * YFo) = 0 := by
      rw [← key, h, sub_self]
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 hden

/-! ### Section 8.1.5: the turning points for large activation energy -/

/-- The ignition (lower) root of Eq. (8.1.29) with `T̃_ad = 1 + T̃_o`. -/
noncomputable def ignitionRoot (To Ta : ℝ) : ℝ :=
  (1 + To + To - Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)) / (2 * (1 + 1 / Ta))

/-- The extinction (upper) root of Eq. (8.1.29) with `T̃_ad = 1 + T̃_o`. -/
noncomputable def extinctionRoot (To Ta : ℝ) : ℝ :=
  (1 + To + To + Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)) / (2 * (1 + 1 / Ta))

/-- `T̃_a(1 − s) = 4c/(1 + s)` for `s = (1 − 4c/T̃_a)^{1/2}`. -/
theorem sqrt_defect {Ta c : ℝ} (hTa : 0 < Ta) (hd : 0 ≤ 1 - 4 * c / Ta) :
    Ta * (1 - Real.sqrt (1 - 4 * c / Ta)) = 4 * c / (1 + Real.sqrt (1 - 4 * c / Ta)) := by
  have hs0 := Real.sqrt_nonneg (1 - 4 * c / Ta)
  have hs2 := Real.sq_sqrt hd
  have h1s : 1 + Real.sqrt (1 - 4 * c / Ta) ≠ 0 :=
    (by linarith : (0 : ℝ) < 1 + Real.sqrt (1 - 4 * c / Ta)).ne'
  have hTa0 : Ta ≠ 0 := hTa.ne'
  rw [eq_div_iff h1s]
  have key : Ta * (1 - Real.sqrt (1 - 4 * c / Ta) ^ 2) = 4 * c := by
    rw [hs2]
    field_simp_ring
  linear_combination key

theorem one_add_inv_ne_zero {Ta : ℝ} (hTa : 0 < Ta) : 1 + 1 / Ta ≠ 0 := by
  have := one_div_pos.mpr hTa
  exact (by linarith : (0 : ℝ) < 1 + 1 / Ta).ne'

theorem ignitionRoot_identity {Ta To : ℝ} (hTa : 0 < Ta)
    (hd : 0 ≤ 1 - 4 * (To * (1 + To)) / Ta) :
    Ta * (ignitionRoot To Ta - To)
      = (4 * (To * (1 + To)) / (1 + Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)) - 2 * To)
        / (2 * (1 + 1 / Ta)) := by
  unfold ignitionRoot
  rw [← sqrt_defect hTa hd]
  have hTa0 : Ta ≠ 0 := hTa.ne'
  have h1 := one_add_inv_ne_zero hTa
  field_simp_ring

theorem extinctionRoot_identity {Ta To : ℝ} (hTa : 0 < Ta)
    (hd : 0 ≤ 1 - 4 * (To * (1 + To)) / Ta) :
    Ta * ((1 + To) - extinctionRoot To Ta)
      = (4 * (To * (1 + To)) / (1 + Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)) + 2 * (1 + To))
        / (2 * (1 + 1 / Ta)) := by
  unfold extinctionRoot
  rw [← sqrt_defect hTa hd]
  have hTa0 : Ta ≠ 0 := hTa.ne'
  have h1 := one_add_inv_ne_zero hTa
  field_simp_ring

/-- Eqs. (8.1.25) and (8.1.27): as `T̃_a → ∞`, the exact roots (8.1.29) satisfy
`T̃_a(T̃_{f,I} − T̃_o) → T̃_o²` and `T̃_a(T̃_ad − T̃_{f,E}) → T̃_ad²`, that is
`T̃_{f,I} ≈ T̃_o + T̃_o²/T̃_a` and `T̃_{f,E} ≈ T̃_ad − T̃_ad²/T̃_a`. -/
theorem critical_roots_asymptotic (To : ℝ) :
    Tendsto (fun Ta => Ta * (ignitionRoot To Ta - To)) atTop (𝓝 (To ^ 2)) ∧
      Tendsto (fun Ta => Ta * ((1 + To) - extinctionRoot To Ta)) atTop (𝓝 ((1 + To) ^ 2)) := by
  have hinv : Tendsto (fun Ta : ℝ => 1 / Ta) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hd : Tendsto (fun Ta : ℝ => 1 - 4 * (To * (1 + To)) / Ta) atTop (𝓝 1) := by
    have h0 : Tendsto (fun Ta : ℝ => 4 * (To * (1 + To)) / Ta) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h : Tendsto (fun Ta : ℝ => 1 - 4 * (To * (1 + To)) / Ta) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rwa [sub_zero] at h
  have hs : Tendsto (fun Ta : ℝ => Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hd
    rwa [Real.sqrt_one] at h
  have hden : Tendsto (fun Ta : ℝ => 2 * (1 + 1 / Ta)) atTop (𝓝 2) := by
    have h : Tendsto (fun Ta : ℝ => 2 * (1 + 1 / Ta)) atTop (𝓝 (2 * (1 + 0))) :=
      (tendsto_const_nhds.add hinv).const_mul 2
    rwa [add_zero, mul_one] at h
  have hq : Tendsto (fun Ta : ℝ => 4 * (To * (1 + To)) / (1 + Real.sqrt (1 - 4 * (To * (1 + To)) / Ta)))
      atTop (𝓝 (2 * (To * (1 + To)))) := by
    have h : Tendsto (fun Ta : ℝ => 4 * (To * (1 + To))
        / (1 + Real.sqrt (1 - 4 * (To * (1 + To)) / Ta))) atTop (𝓝 (4 * (To * (1 + To)) / (1 + 1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hs) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rwa [show 4 * (To * (1 + To)) / (1 + 1) = 2 * (To * (1 + To)) by ring] at h
  have hev : ∀ᶠ Ta in atTop, 0 < Ta ∧ 0 ≤ 1 - 4 * (To * (1 + To)) / Ta := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (4 * (To * (1 + To)))]
      with Ta h1 h2
    refine ⟨h1, ?_⟩
    have : 4 * (To * (1 + To)) / Ta ≤ 1 := by rw [div_le_one h1]; exact h2
    linarith
  constructor
  · have hlim := (hq.sub_const (2 * To)).div hden two_ne_zero
    rw [show (2 * (To * (1 + To)) - 2 * To) / 2 = To ^ 2 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with Ta hTa
    exact (ignitionRoot_identity hTa.1 hTa.2).symm
  · have hlim := (hq.add_const (2 * (1 + To))).div hden two_ne_zero
    rw [show (2 * (To * (1 + To)) + 2 * (1 + To)) / 2 = (1 + To) ^ 2 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with Ta hTa
    exact (extinctionRoot_identity hTa.1 hTa.2).symm

theorem ignition_ratio_identity {Ta T To : ℝ} (hT : T ≠ 0) (hTo : To ≠ 0)
    (hB : (1 + To) - T ≠ 0) :
    Ta * (T - To) / To ^ 2 * (1 / ((1 + To) - T)) * Real.exp (-(Ta * (T - To)) / (T * To) + 1)
      = (T - To) * Real.exp (Ta / T) / ((1 + To) - T)
        / (Real.exp (-1) * (To ^ 2 / Ta) * Real.exp (Ta / To)) := by
  have e1 : -(Ta * (T - To)) / (T * To) + 1 = (Ta / T + 1) - Ta / To := by field_simp_ring
  rw [e1, Real.exp_sub, Real.exp_add, Real.exp_neg]
  have h1 : Real.exp (Ta / T) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have h3 : Real.exp (Ta / To) ≠ 0 := (Real.exp_pos _).ne'
  field_simp_ring

theorem extinction_ratio_identity {Ta T Tad To : ℝ} (hTa : Ta ≠ 0) (hT : T ≠ 0) (hTad : Tad ≠ 0)
    (hB : Tad - T ≠ 0) :
    (T - To) * (Tad ^ 2 / (Ta * (Tad - T))) * Real.exp (Ta * (Tad - T) / (T * Tad) - 1)
      = (T - To) * Real.exp (Ta / T) / (Tad - T)
        / (Real.exp 1 * (Ta / Tad ^ 2) * Real.exp (Ta / Tad)) := by
  have e1 : Ta * (Tad - T) / (T * Tad) - 1 = (Ta / T - 1) - Ta / Tad := by field_simp_ring
  rw [e1, Real.exp_sub, Real.exp_sub]
  have h1 : Real.exp (Ta / T) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have h3 : Real.exp (Ta / Tad) ≠ 0 := (Real.exp_pos _).ne'
  field_simp_ring

/-- Eq. (8.1.26): if `T̃_a(T̃_f − T̃_o) → T̃_o²` (Eq. (8.1.25)), the Damköhler number
`Da_C = (T̃_f − T̃_o)e^{T̃_a/T̃_f}/(T̃_ad − T̃_f)` of the state (Eq. (8.1.21), `wsr_damkohler`) satisfies
`Da_C/[e^{−1}(T̃_o²/T̃_a)e^{T̃_a/T̃_o}] → 1`. -/
theorem ignition_damkohler_asymptotic {Tf : ℝ → ℝ} {To : ℝ} (hTo : To ≠ 0)
    (h : Tendsto (fun Ta => Ta * (Tf Ta - To)) atTop (𝓝 (To ^ 2))) :
    Tendsto (fun Ta => (Tf Ta - To) * Real.exp (Ta / Tf Ta) / ((1 + To) - Tf Ta)
      / (Real.exp (-1) * (To ^ 2 / Ta) * Real.exp (Ta / To))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun Ta : ℝ => Ta⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hdiff : Tendsto (fun Ta => Tf Ta - To) atTop (𝓝 0) := by
    have h1 := h.mul hinv
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with Ta hTa
    show Ta * (Tf Ta - To) * Ta⁻¹ = Tf Ta - To
    field_simp_ring
  have hTf : Tendsto Tf atTop (𝓝 To) := by
    have h1 := hdiff.add_const To
    rw [zero_add] at h1
    exact h1.congr fun Ta => sub_add_cancel (Tf Ta) To
  have hA : Tendsto (fun Ta => Ta * (Tf Ta - To) / To ^ 2) atTop (𝓝 1) := by
    have h1 := h.div_const (To ^ 2)
    rwa [div_self (pow_ne_zero 2 hTo)] at h1
  have hB0 : Tendsto (fun Ta => (1 + To) - Tf Ta) atTop (𝓝 ((1 + To) - To)) :=
    tendsto_const_nhds.sub hTf
  rw [show (1 + To) - To = (1 : ℝ) by ring] at hB0
  have hB : Tendsto (fun Ta => 1 / ((1 + To) - Tf Ta)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hB0 one_ne_zero
  rw [div_one] at hB
  have hE : Tendsto (fun Ta => -(Ta * (Tf Ta - To)) / (Tf Ta * To) + 1) atTop
      (𝓝 (-(To ^ 2) / (To * To) + 1)) :=
    (h.neg.div (hTf.mul_const To) (mul_ne_zero hTo hTo)).add_const 1
  rw [show -(To ^ 2) / (To * To) + 1 = (0 : ℝ) by field_simp_ring] at hE
  have hexp := (Real.continuous_exp.tendsto 0).comp hE
  rw [Real.exp_zero] at hexp
  have hprod := (hA.mul hB).mul hexp
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hTf.eventually_ne hTo, hB0.eventually_ne one_ne_zero] with Ta hT hB'
  exact ignition_ratio_identity hT hTo hB'

/-- Eq. (8.1.28): if `T̃_a(T̃_ad − T̃_f) → T̃_ad²` (Eq. (8.1.27)), with `T̃_ad = 1 + T̃_o`, then
`Da_C/[e(T̃_a/T̃_ad²)e^{T̃_a/T̃_ad}] → 1`. -/
theorem extinction_damkohler_asymptotic {Tf : ℝ → ℝ} {To : ℝ} (hTad : 1 + To ≠ 0)
    (h : Tendsto (fun Ta => Ta * ((1 + To) - Tf Ta)) atTop (𝓝 ((1 + To) ^ 2))) :
    Tendsto (fun Ta => (Tf Ta - To) * Real.exp (Ta / Tf Ta) / ((1 + To) - Tf Ta)
      / (Real.exp 1 * (Ta / (1 + To) ^ 2) * Real.exp (Ta / (1 + To)))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun Ta : ℝ => Ta⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hdiff : Tendsto (fun Ta => (1 + To) - Tf Ta) atTop (𝓝 0) := by
    have h1 := h.mul hinv
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with Ta hTa
    show Ta * ((1 + To) - Tf Ta) * Ta⁻¹ = (1 + To) - Tf Ta
    field_simp_ring
  have hTf : Tendsto Tf atTop (𝓝 (1 + To)) := by
    have h1 : Tendsto (fun Ta => (1 + To) - ((1 + To) - Tf Ta)) atTop (𝓝 ((1 + To) - 0)) :=
      tendsto_const_nhds.sub hdiff
    rw [sub_zero] at h1
    exact h1.congr fun Ta => sub_sub_cancel (1 + To) (Tf Ta)
  have hA : Tendsto (fun Ta => Tf Ta - To) atTop (𝓝 ((1 + To) - To)) := hTf.sub_const To
  rw [show (1 + To) - To = (1 : ℝ) by ring] at hA
  have hB : Tendsto (fun Ta => (1 + To) ^ 2 / (Ta * ((1 + To) - Tf Ta))) atTop
      (𝓝 ((1 + To) ^ 2 / (1 + To) ^ 2)) := tendsto_const_nhds.div h (pow_ne_zero 2 hTad)
  rw [div_self (pow_ne_zero 2 hTad)] at hB
  have hE : Tendsto (fun Ta => Ta * ((1 + To) - Tf Ta) / (Tf Ta * (1 + To)) - 1) atTop
      (𝓝 ((1 + To) ^ 2 / ((1 + To) * (1 + To)) - 1)) :=
    (h.div (hTf.mul_const (1 + To)) (mul_ne_zero hTad hTad)).sub_const 1
  rw [show (1 + To) ^ 2 / ((1 + To) * (1 + To)) - 1 = (0 : ℝ) by field_simp_ring] at hE
  have hexp := (Real.continuous_exp.tendsto 0).comp hE
  rw [Real.exp_zero] at hexp
  have hprod := (hA.mul hB).mul hexp
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ), hTf.eventually_ne hTad,
    h.eventually_ne (pow_ne_zero 2 hTad)] with Ta hTa hT hB'
  have hB'' : (1 + To) - Tf Ta ≠ 0 := right_ne_zero_of_mul hB'
  exact extinction_ratio_identity hTa hT hTad hB''

/-- Eqs. (8.1.25)–(8.1.28) for the exact roots of Eq. (8.1.29): with `T̃_ad = 1 + T̃_o`, the ignition
state satisfies `T̃_{f,I} ≈ T̃_o + T̃_o²/T̃_a` and `Da_{C,I} ≈ e^{−1}(T̃_o²/T̃_a)e^{T̃_a/T̃_o}`, and the extinction
state `T̃_{f,E} ≈ T̃_ad − T̃_ad²/T̃_a` and `Da_{C,E} ≈ e(T̃_a/T̃_ad²)e^{T̃_a/T̃_ad}`, each in the sense that the
ratio of exact to approximate tends to `1` as `T̃_a → ∞`. -/
theorem turning_points_asymptotic {To : ℝ} (hTo : To ≠ 0) (hTad : 1 + To ≠ 0) :
    Tendsto (fun Ta => Ta * (ignitionRoot To Ta - To)) atTop (𝓝 (To ^ 2)) ∧
      Tendsto (fun Ta => (ignitionRoot To Ta - To) * Real.exp (Ta / ignitionRoot To Ta)
        / ((1 + To) - ignitionRoot To Ta)
        / (Real.exp (-1) * (To ^ 2 / Ta) * Real.exp (Ta / To))) atTop (𝓝 1) ∧
      Tendsto (fun Ta => Ta * ((1 + To) - extinctionRoot To Ta)) atTop (𝓝 ((1 + To) ^ 2)) ∧
      Tendsto (fun Ta => (extinctionRoot To Ta - To) * Real.exp (Ta / extinctionRoot To Ta)
        / ((1 + To) - extinctionRoot To Ta)
        / (Real.exp 1 * (Ta / (1 + To) ^ 2) * Real.exp (Ta / (1 + To)))) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := critical_roots_asymptotic To
  exact ⟨h1, ignition_damkohler_asymptotic (Tf := ignitionRoot To) hTo h1, h2,
    extinction_damkohler_asymptotic (Tf := extinctionRoot To) hTad h2⟩

/-! ### Section 8.2: ignition by a hot surface -/

/-- Eqs. (8.2.1) and (8.2.32): by the product rule the transport operator of (8.2.1) is
`(ρ̃_tT̃ + ρ̃T̃_t) + ((ρ̃ṽ)_xT̃ + ρ̃ṽT̃_x) − T̃_xx`, which by continuity `ρ̃_t + (ρ̃ṽ)_x = 0` equals
`ρ̃T̃_t + ρ̃ṽT̃_x − T̃_xx`; for a quiescent gas of constant density (`ρ̃ = 1`, `ṽ = 0`) it is the heat
operator `T̃_t − T̃_xx` of (8.2.32). Here `m = ρ̃ṽ`. -/
theorem transport_operator_forms {ρ T ρt Tt m mx Tx Txx : ℝ} (hcont : ρt + mx = 0) :
    (ρt * T + ρ * Tt) + (mx * T + m * Tx) - Txx = ρ * Tt + m * Tx - Txx ∧
      (ρ = 1 → m = 0 → (ρt * T + ρ * Tt) + (mx * T + m * Tx) - Txx = Tt - Txx) := by
  refine ⟨by linear_combination T * hcont, fun h1 h2 => ?_⟩
  subst h1 h2
  linear_combination T * hcont

/-- Eqs. (8.2.2)–(8.2.7): with `T̃_in = T̃_s + εθ(χ)` (8.2.4), `χ = βñ/ε`, and `εT̃_a = T̃_s²`, the wall
condition `T̃_in(0) = T̃_s` (8.2.3) is `θ(0) = 0` (8.2.6), and the inner equation (8.2.2),
`(β²/ε)θ″ = −Da_C Ỹ_{O,B} e^{−T̃_a/T̃_in}` (using `d²T̃_in/dñ² = (β²/ε)θ″`), is exactly
`θ″ = −(Δ/2)e^{θ/(1 + εθ/T̃_s)}` with `Δ = 2εDa_C Ỹ_{O,B} e^{−T̃_a/T̃_s}/β²` (8.2.7); to leading order this
is (8.2.5). -/
theorem hot_surface_inner_equation {ε β Da Y Ta Ts θ θ0 d2θ : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (hTs : Ts ≠ 0) (hεTa : ε * Ta = Ts ^ 2) (hden : Ts + ε * θ ≠ 0) :
    (Ts + ε * θ0 = Ts ↔ θ0 = 0) ∧
      (β ^ 2 / ε * d2θ = -Da * Y * Real.exp (-Ta / (Ts + ε * θ)) ↔
        d2θ = -((2 * ε * Da * Y * Real.exp (-Ta / Ts) / β ^ 2) / 2)
          * Real.exp (θ / (1 + ε * θ / Ts))) := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h, mul_zero, add_zero]⟩, ?_⟩
  · have h' : ε * θ0 = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hε
  rw [arrhenius_perturbation hTs hεTa hden]
  generalize Real.exp (-Ta / Ts) = A
  generalize Real.exp (θ / (1 + ε * θ / Ts)) = B
  have hk : β ^ 2 / ε ≠ 0 := div_ne_zero (pow_ne_zero 2 hβ) hε
  constructor
  · intro h
    have e : d2θ = (β ^ 2 / ε * d2θ) / (β ^ 2 / ε) := by field_simp_ring
    rw [e, h]
    field_simp_ring
  · intro h
    rw [h]
    field_simp_ring

/-- Eqs. (8.2.8)–(8.2.9): if the frozen outer solution has `T̃₀(0) = T̃_s` and `∂T̃₀/∂ñ = −β` at the
surface, then along `ñ = εχ/β` it is `T̃_s − εχ + o(ε)`: `(T̃₀(εχ/β) − T̃_s)/ε → −χ` as `ε → 0`. -/
theorem outer_near_surface {T0 : ℝ → ℝ} {β Ts χ : ℝ} (hβ : β ≠ 0) (hχ : χ ≠ 0)
    (hT : HasDerivAt T0 (-β) 0) (h0 : T0 0 = Ts) :
    Tendsto (fun ε => (T0 (ε * χ / β) - Ts) / ε) (𝓝[≠] 0) (𝓝 (-χ)) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hT
  have hmap : Tendsto (fun ε : ℝ => ε * χ / β) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun ε : ℝ => ε * χ / β) (𝓝 0) (𝓝 (0 * χ / β)) :=
        (tendsto_id.mul_const χ).div_const β
      rw [zero_mul, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := hε
      exact div_ne_zero (mul_ne_zero hε' hχ) hβ
  have hcomp := (hslope.comp hmap).const_mul (χ / β)
  rw [show χ / β * -β = -χ by field_simp_ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  show χ / β * ((ε * χ / β)⁻¹ • (T0 (0 + ε * χ / β) - T0 0)) = (T0 (ε * χ / β) - Ts) / ε
  rw [smul_eq_mul, zero_add, h0]
  field_simp_ring

/-- Eqs. (8.2.17)–(8.2.18): by the chain rule, `T̃_in(ñ) = T̃_s + εθ(βñ/ε)` has
`∂T̃_in/∂ñ = βθ′(χ)`; at the wall, with the negative root `θ′(0) = −(1 − Δ)^{1/2}` of (8.2.12),
`(∂T̃_in/∂ñ)₀ = −β(1 − Δ)^{1/2}` (8.2.18). The book prints Eq. (8.2.17) with `−β`; the sign is
inconsistent with (8.2.18). -/
theorem hot_surface_wall_gradient {θ θ' : ℝ → ℝ} {Ts ε β Δ n : ℝ} (hε : ε ≠ 0)
    (hθ : HasDerivAt θ (θ' (β * n / ε)) (β * n / ε)) (hroot : θ' 0 = -Real.sqrt (1 - Δ)) :
    HasDerivAt (fun n => Ts + ε * θ (β * n / ε)) (β * θ' (β * n / ε)) n ∧
      β * θ' (β * 0 / ε) = -(β * Real.sqrt (1 - Δ)) := by
  refine ⟨?_, by rw [mul_zero, zero_div, hroot]; ring⟩
  have h2 : HasDerivAt (fun n : ℝ => β * n / ε) (β * 1 / ε) n :=
    ((hasDerivAt_id' n).const_mul β).div_const ε
  have h : HasDerivAt (fun n => θ (β * n / ε)) (θ' (β * n / ε) * (β * 1 / ε)) n := hθ.comp n h2
  exact ((h.const_mul ε).const_add Ts).congr_deriv (by field_simp_ring)

/-- Eqs. (8.2.23)–(8.2.26): the composite solution `T̃ = T̃_in + T̃_out − (common part)` with
`T̃_in = T̃_s + εθ(χ)`, `T̃_out = T̃_s − βx̃ + ε(θ + χ)_∞(1 − x̃)` (Eqs. (8.2.19), (8.2.22)) and the common
part `T̃_s + ε(θ + χ)_∞` (8.2.24), the inner limit of `T̃_out`, is
`T̃_s − βx̃ + ε[θ(χ) − (θ + χ)_∞x̃]` (8.2.25); with `β = T̃_s − T̃_ℓ = T̃_s(1 − α)`, `α = T̃_ℓ/T̃_s`, this is
Eq. (8.2.26), where `χ = βx̃/ε = T̃_s(1 − α)x̃/ε`. (The book's exponent `±(1 − α)x̃/ε` in (8.2.26)
corresponds to `T̃_s = 1`, the value of Fig. 8.2.5.) Here `S = (θ + χ)_∞`. -/
theorem composite_solution {Ts Tl β ε S : ℝ} {θ : ℝ → ℝ} (hTs : Ts ≠ 0) (hβ : β = Ts - Tl)
    (x : ℝ) :
    (Ts + ε * θ (β * x / ε)) + (Ts - β * x + ε * (S * (1 - x))) - (Ts + ε * S)
        = Ts - β * x + ε * (θ (β * x / ε) - S * x) ∧
      (Ts - β * x + ε * (θ (β * x / ε) - S * x)) / Ts
        = 1 - (1 - Tl / Ts) * x + ε / Ts * (θ (Ts * (1 - Tl / Ts) * x / ε) - S * x) ∧
      Tendsto (fun x => Ts - β * x + ε * (S * (1 - x))) (𝓝 0) (𝓝 (Ts + ε * S)) := by
  refine ⟨by ring, ?_, ?_⟩
  · have e : Ts * (1 - Tl / Ts) = β := by rw [hβ]; field_simp_ring
    rw [e]
    have e2 : 1 - Tl / Ts = β / Ts := by rw [hβ]; field_simp_ring
    rw [e2]
    field_simp_ring
  · have hc : Continuous (fun x => Ts - β * x + ε * (S * (1 - x))) := by fun_prop
    have h := hc.tendsto 0
    simp only [mul_zero, sub_zero, mul_one] at h
    exact h

/-- Eq. (8.2.31): for the unconfined plate, `β = (T̃_s − T̃_∞)/√(πt̃)` with `t̃ = (λ/(c_pρ))t/ℓ_o²`, so in
`Δ = 2εDa_C Ỹ e^{−T̃_a/T̃_s}/β²` the combination `Da_C/β²`, with `Da_C = ℓ_o²B_C/(λ/c_p)`, equals
`Da_{C,t}/(T̃_s − T̃_∞)²` with the transient Damköhler number `Da_{C,t} = π(B_C/ρ)t`. Here `k = λ/c_p`. -/
theorem unconfined_damkohler {ℓ BC k ρ t Ts Tinf : ℝ} (hℓ : ℓ ≠ 0) (hk : 0 < k) (hρ : 0 < ρ)
    (ht : 0 < t) (hT : Ts - Tinf ≠ 0) :
    (ℓ ^ 2 * BC / k) / ((Ts - Tinf) / Real.sqrt (π * (k / ρ * t / ℓ ^ 2))) ^ 2
      = π * (BC / ρ) * t / (Ts - Tinf) ^ 2 := by
  have hpos : 0 ≤ π * (k / ρ * t / ℓ ^ 2) :=
    mul_nonneg Real.pi_pos.le (div_nonneg (mul_nonneg (div_nonneg hk.le hρ.le) ht.le) (sq_nonneg ℓ))
  rw [div_pow, Real.sq_sqrt hpos]
  have hk0 : k ≠ 0 := hk.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp_ring

/-- Eqs. (8.2.32)–(8.2.33): for `T̃(x̃, t̃) = F(η)`, `η = x̃/√(πt̃)`, the derivatives are
`∂T̃/∂t̃ = F′(η)(−η/(2t̃))`, `∂T̃/∂x̃ = F′(η)/√(πt̃)` and `∂²T̃/∂x̃² = F″(η)/(πt̃)`; so
`∂T̃/∂t̃ − ∂²T̃/∂x̃² = S` is `F″ + (π/2)ηF′ = −πt̃ S`. With `S = Da_C Ỹ_{O,∞}e^{−T̃_a/T̃}` this is
Eq. (8.2.33) with `Da_{C,t} = πt̃ Da_C`. -/
theorem similarity_transform {F F' F'' : ℝ → ℝ} (hF : ∀ η, HasDerivAt F (F' η) η)
    (hF' : ∀ η, HasDerivAt F' (F'' η) η) {x t S : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) * (-(x / Real.sqrt (π * t)) / (2 * t))) t ∧
      HasDerivAt (fun x => F (x / Real.sqrt (π * t)))
        (F' (x / Real.sqrt (π * t)) / Real.sqrt (π * t)) x ∧
      HasDerivAt (fun x => F' (x / Real.sqrt (π * t)) / Real.sqrt (π * t))
        (F'' (x / Real.sqrt (π * t)) / (π * t)) x ∧
      (F' (x / Real.sqrt (π * t)) * (-(x / Real.sqrt (π * t)) / (2 * t))
          - F'' (x / Real.sqrt (π * t)) / (π * t) = S ↔
        F'' (x / Real.sqrt (π * t)) + π / 2 * (x / Real.sqrt (π * t)) * F' (x / Real.sqrt (π * t))
          = -(π * t) * S) := by
  have hπt : 0 < π * t := mul_pos Real.pi_pos ht
  have hS : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr hπt
  have hS0 := hS.ne'
  have ht0 := ht.ne'
  have hπ := Real.pi_pos.ne'
  have hS2 : Real.sqrt (π * t) ^ 2 = π * t := Real.sq_sqrt hπt.le
  have hηx : ∀ y, HasDerivAt (fun x => x / Real.sqrt (π * t)) (1 / Real.sqrt (π * t)) y :=
    fun y => (hasDerivAt_id' y).div_const _
  refine ⟨?_, ?_, ?_, ?_⟩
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
        (F'' (x / Real.sqrt (π * t)) * (1 / Real.sqrt (π * t))) x := (hF' _).comp x (hηx x)
    refine (hc.div_const (Real.sqrt (π * t))).congr_deriv ?_
    rw [mul_one_div, div_div, ← pow_two, hS2]
  · generalize F' (x / Real.sqrt (π * t)) = A
    generalize F'' (x / Real.sqrt (π * t)) = B
    generalize x / Real.sqrt (π * t) = η
    have hπt0 : π * t ≠ 0 := hπt.ne'
    have key : B + π / 2 * η * A - -(π * t) * S
        = -(π * t) * (A * (-η / (2 * t)) - B / (π * t) - S) := by field_simp_ring
    constructor
    · intro h
      have h0 : A * (-η / (2 * t)) - B / (π * t) - S = 0 := by rw [h, sub_self]
      rw [h0, mul_zero] at key
      exact sub_eq_zero.mp key
    · intro h
      rw [h, sub_self] at key
      have := (mul_eq_zero.mp key.symm).resolve_left (neg_ne_zero.mpr hπt0)
      exact sub_eq_zero.mp this

/-- Eqs. (8.2.34)–(8.2.35): with the Nusselt number `Nu = ℓ_o(∂T̃₀/∂ñ)₀/(T̃_B − T̃_s)` (8.2.34),
`β = −(∂T̃₀/∂ñ)₀ = Nu(T̃_s − T̃_B)/ℓ_o`, and the criterion `2εDaỸ_{O,B}/β² ≥ 1` (8.2.16) becomes
`2εℓ_o²DaỸ_{O,B}/(Nu²(T̃_s − T̃_B)²) ≥ 1` (8.2.35). -/
theorem nusselt_criterion {Nu ℓo dT0 TB Ts ε Da Y : ℝ} (hℓ : ℓo ≠ 0) (hT : TB - Ts ≠ 0)
    (hNu : Nu = ℓo * dT0 / (TB - Ts)) :
    -dT0 = Nu * (Ts - TB) / ℓo ∧
      2 * ε * Da * Y / (-dT0) ^ 2 = 2 * ε * ℓo ^ 2 * Da * Y / (Nu ^ 2 * (Ts - TB) ^ 2) := by
  have h1 : -dT0 = Nu * (Ts - TB) / ℓo := by
    rw [hNu]
    have hT' : Ts - TB ≠ 0 := by
      intro h
      apply hT
      linarith
    field_simp_ring
  refine ⟨h1, ?_⟩
  rw [h1, div_pow, div_div_eq_mul_div, mul_pow]
  ring

/-! ### Section 8.4: extinction through volumetric heat loss -/

/-- Eq. (8.4.1): with an average loss `L₋` over the preheat zone of thickness `ℓ_D = (λ/c_p)/f`,
`q₋ = ∫₀^{ℓ_D} L₋ dx = ℓ_D L₋ = ((λ/c_p)/f) L₋`. Here `k = λ/c_p`. -/
theorem preheat_loss_flux {k f L : ℝ} :
    ∫ _ in (0 : ℝ)..(k / f), L = k / f * L := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Eqs. (8.4.2)–(8.4.3): in the cooling zone `L₊ = f c_p dT/dx`, so the conductive flux at the
reaction zone is `q₊ = λ dT/dx = ((λ/c_p)/f) L₊`. -/
theorem cooling_loss_flux {L f cp dT lam : ℝ} (hf : f ≠ 0) (hcp : cp ≠ 0)
    (h : L = f * cp * dT) : lam * dT = lam / cp / f * L := by
  rw [h]
  field_simp_ring

/-- Eq. (8.4.6): with `T̃ = c_pT/(q_cY_u)`, `f̃ = f/f°`, and `L̃ = (λ/c_p)L/(ε(f°)²q_cY_u)`, the
flame-temperature reduction `(λ/c_p)L/(f²c_p)` of Eq. (8.4.4) is `ε L̃/f̃²` in nondimensional form,
which is Eq. (8.4.5) with `θ = L̃_v/f̃²`. Here `k = λ/c_p`. -/
theorem loss_parameter_scaling {k L f fo cp qc Yu ε : ℝ} (hf : f ≠ 0) (hfo : fo ≠ 0)
    (hcp : cp ≠ 0) (hq : qc ≠ 0) (hY : Yu ≠ 0) (hε : ε ≠ 0) :
    k * L / (f ^ 2 * cp) * (cp / (qc * Yu)) = ε * (k / (ε * fo ^ 2 * qc * Yu) * L) / (f / fo) ^ 2 := by
  field_simp_ring

/-- Eqs. (8.4.11)–(8.4.12): adding the energy equation `f̃T̃′ − T̃″ = −w̃_F − εL̃` and the reactant
equation `f̃Ỹ′ − Ỹ″ = w̃_F` eliminates the reaction: `f̃(T̃ + Ỹ)′ − (T̃ + Ỹ)″ = −εL̃`. -/
theorem loss_source_elimination {f dT d2T dY d2Y w ε L : ℝ}
    (hT : f * dT - d2T = -w - ε * L) (hY : f * dY - d2Y = w) :
    f * (dT + dY) - (d2T + d2Y) = -(ε * L) := by
  linear_combination hT + hY

/-- Eqs. (8.4.13)–(8.4.19): if `H = f̃(T̃ + Ỹ) − (T̃ + Ỹ)′` has `H′ = −εL̃` on `[a, b]` (from
`loss_source_elimination`), with the upstream state `T̃ = T̃_u`, `Ỹ = 1`, zero gradients at `a`
(Eq. (8.4.13)), and at the end `b` of the reaction zone `Ỹ = Ỹ′ = 0`, `T̃ = T̃_f`, and
`T̃′ = −εL̃₊/f̃` (Eq. (8.4.18)), then
`T̃_f = T̃_ad − ε[(1/f̃)∫_a^b L̃ dx̃ + L̃₊/f̃²]` with `T̃_ad = T̃_u + 1`, which is Eq. (8.4.19). -/
theorem loss_energy_balance {T Y dT dY Ls : ℝ → ℝ} {f ε a b Tu Tf Lp : ℝ} (hf : f ≠ 0)
    (hH : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => f * (T x + Y x) - (dT x + dY x)) (-(ε * Ls x)) x)
    (hL : IntervalIntegrable Ls MeasureTheory.volume a b)
    (hTa : T a = Tu) (hYa : Y a = 1) (hdTa : dT a = 0) (hdYa : dY a = 0)
    (hTb : T b = Tf) (hYb : Y b = 0) (hdYb : dY b = 0) (hdTb : dT b = -(ε * Lp / f)) :
    Tf = (Tu + 1) - ε * (1 / f * (∫ x in a..b, Ls x) + Lp / f ^ 2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hL.const_mul ε).neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hTa, hYa, hdTa, hdYa,
    hTb, hYb, hdYb, hdTb] at h
  have key : f * (Tf - ((Tu + 1) - ε * (1 / f * (∫ x in a..b, Ls x) + Lp / f ^ 2)))
      = f * (Tf + 0) - (-(ε * Lp / f) + 0) - (f * (Tu + 1) - (0 + 0))
        + ε * ∫ x in a..b, Ls x := by field_simp_ring
  rw [← h] at key
  have key' : f * (Tf - ((Tu + 1) - ε * (1 / f * (∫ x in a..b, Ls x) + Lp / f ^ 2))) = 0 := by
    rw [key]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp key').resolve_left hf)

/-- Eqs. (8.4.15)–(8.4.16): in the preheat zone `f̃T̃′ − T̃″ = −εL̃₋`; integrating from an upstream
point `a` where `T̃ = T̃_u` and `T̃′ = 0` gives `T̃′ = f̃(T̃ − T̃_u) + ε∫_a^x L̃₋ dx̃`. -/
theorem preheat_loss_gradient {T dT Ls : ℝ → ℝ} {f ε a x Tu : ℝ}
    (hH : ∀ y ∈ Set.uIcc a x, HasDerivAt (fun y => f * T y - dT y) (-(ε * Ls y)) y)
    (hL : IntervalIntegrable Ls MeasureTheory.volume a x) (hTa : T a = Tu) (hdTa : dT a = 0) :
    dT x = f * (T x - Tu) + ε * ∫ y in a..x, Ls y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hL.const_mul ε).neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hTa, hdTa] at h
  linarith

/-- Eqs. (8.4.17)–(8.4.18): in the cooling zone, with the compressed variable `η = εx̃`
(`T̃′ = εU′`, `T̃″ = ε²U″`), `f̃T̃′ − T̃″ = −εL̃₊` is `f̃U′ − εU″ = −L̃₊`; diffusion is of higher order
and `f̃ dT̃/dη = −L̃₊` to leading order. -/
theorem cooling_zone_scaling {f ε U1 U2 L : ℝ} (hε : ε ≠ 0) :
    f * (ε * U1) - ε ^ 2 * U2 = -(ε * L) ↔ f * U1 - ε * U2 = -L := by
  constructor
  · intro h
    have h' : ε * (f * U1 - ε * U2 + L) = 0 := by linear_combination h
    have := (mul_eq_zero.mp h').resolve_left hε
    linarith
  · intro h
    linear_combination ε * h

/-- Eq. (8.4.20): the leading-order preheat profile `T̃′ = f̃(T̃ − T̃_u)` (Eq. (8.4.16)) turns the
spatial integral of the loss into a temperature integral,
`∫_a^b L̃₋(T̃(x̃)) dx̃ = ∫_{T̃(a)}^{T̃(b)} L̃₋(T̃)/(f̃(T̃ − T̃_u)) dT̃`, which gives the first term of L̃_v as
`a → −∞`. -/
theorem loss_change_of_variable {T L : ℝ → ℝ} {f Tu a b : ℝ}
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (f * (T x - Tu)) x)
    (hcont : ContinuousOn (fun x => f * (T x - Tu)) (Set.uIcc a b))
    (hg : ContinuousOn (fun u => L u / (f * (u - Tu))) (T '' Set.uIcc a b))
    (hne : ∀ x ∈ Set.uIcc a b, f * (T x - Tu) ≠ 0) :
    ∫ x in a..b, L (T x) = ∫ u in T a..T b, L u / (f * (u - Tu)) := by
  rw [← intervalIntegral.integral_comp_mul_deriv' hT hcont hg]
  apply intervalIntegral.integral_congr
  intro x hx
  show L (T x) = L (T x) / (f * (T x - Tu)) * (f * (T x - Tu))
  have h := hne x hx
  field_simp

/-- Eqs. (8.4.21)–(8.4.22): in the reaction zone `T̃″ = −Da_C°Ỹe^{−T̃_a/T̃}` with `T̃ + Ỹ = T̃_f`; if
`H′(u) = (T̃_f − u)e^{−T̃_a/u}` at every temperature `u = T̃(x)` reached in the reaction zone, then
`(T̃′)² + 2Da_C°H(T̃)` is constant, so between two points
`(T̃′(x₂))² − (T̃′(x₁))² = −2Da_C°[H(T̃(x₂)) − H(T̃(x₁))]`, the exact form of Eq. (8.4.23). -/
theorem loss_reaction_zone {T Y dT d2T H : ℝ → ℝ} {Da Ta Tf : ℝ}
    (hT : ∀ x, HasDerivAt T (dT x) x) (hdT : ∀ x, HasDerivAt dT (d2T x) x)
    (h821 : ∀ x, d2T x = -Da * Y x * Real.exp (-Ta / T x)) (h822 : ∀ x, T x + Y x = Tf)
    (hH : ∀ x, HasDerivAt H ((Tf - T x) * Real.exp (-Ta / T x)) (T x)) (x1 x2 : ℝ) :
    dT x2 ^ 2 - dT x1 ^ 2 = -2 * Da * (H (T x2) - H (T x1)) := by
  have hE : ∀ x, HasDerivAt (fun x => dT x * dT x + 2 * Da * H (T x)) 0 x := by
    intro x
    have h1 := (hdT x).mul (hdT x)
    have h2 := ((hH x).comp x (hT x)).const_mul (2 * Da)
    refine (h1.add h2).congr_deriv ?_
    rw [h821 x, show Y x = Tf - T x by linarith [h822 x]]
    ring
  have hc := eq_of_hasDerivAt_zero' (f := fun x => dT x * dT x + 2 * Da * H (T x)) hE x1 x2
  have hc' : dT x1 * dT x1 + 2 * Da * H (T x1) = dT x2 * dT x2 + 2 * Da * H (T x2) := hc
  linear_combination -hc'

/-- Eq. (8.4.23): with `T̃_f − T̃ = τ` and the reaction-rate expansion
`(T̃_f − T̃)e^{−T̃_a/T̃} ≈ e^{−T̃_a/T̃_f}τe^{−Zeτ}` (`Ze = T̃_a/T̃_f²`), the reaction-zone integral
`∫₀^τ t e^{−Ze t} dt` tends to `1/Ze² = ε²` as the upstream boundary recedes, which gives the right
side `−2Da_C°(ε)²e^{−T̃_a/T̃_f}`. -/
theorem reaction_integral_limit {Ze : ℝ} (hZe : 0 < Ze) :
    Tendsto (fun τ => ∫ t in (0 : ℝ)..τ, t * Real.exp (-Ze * t)) atTop (𝓝 (1 / Ze ^ 2)) := by
  have hZe0 : Ze ≠ 0 := hZe.ne'
  have hG := PremixedFlame.G1_props.2.2.comp (tendsto_id.const_mul_atTop hZe)
  have h1 : Tendsto (fun τ : ℝ => (1 - (1 + Ze * τ) * Real.exp (-(Ze * τ))) / Ze ^ 2) atTop
      (𝓝 ((1 - 0) / Ze ^ 2)) := (tendsto_const_nhds.sub hG).div_const _
  rw [sub_zero] at h1
  refine h1.congr fun τ => ?_
  show (1 - (1 + Ze * τ) * Real.exp (-(Ze * τ))) / Ze ^ 2
    = ∫ t in (0 : ℝ)..τ, t * Real.exp (-Ze * t)
  rw [PremixedFlame.integral_t_exp hZe0 τ, neg_mul]

/-- Eq. (8.4.24): for the linear loss `L = h(T − T_u)`, `L̃₊(T̃_ad) = h̃₊` and
`∫_{T̃_u}^{T̃_ad} L̃₋/(T̃ − T̃_u) dT̃ = h̃₋` because `T̃_ad − T̃_u = 1`, so `L̃_v = h̃₊ + h̃₋`. -/
theorem linear_loss_parameter {hm hp Tu Tad : ℝ} (hTad : Tad - Tu = 1) (hlt : Tu < Tad) :
    (∫ u in Tu..Tad, hm * (u - Tu) / (u - Tu)) + hp * (Tad - Tu) = hp + hm := by
  have h1 : ∫ u in Tu..Tad, hm * (u - Tu) / (u - Tu) = ∫ _ in Tu..Tad, hm := by
    apply intervalIntegral.integral_congr_ae
    refine MeasureTheory.ae_of_all _ fun u hu => ?_
    rw [Set.uIoc_of_le hlt.le] at hu
    have hne : u - Tu ≠ 0 := (sub_pos.mpr hu.1).ne'
    rw [mul_div_assoc, div_self hne, mul_one]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, hTad]
  ring

/-! ### Section 8.6: flame stabilization -/

/-- Eq. (8.6.8): the flame base at height `y` moves with `dy/dt = v(y) − s_u(y)`. At a point where
`s_u = v` and `∂s_u/∂y > ∂v/∂y`, the motion is restoring: near `y₀`, `v − s_u` has the sign opposite to
`y − y₀`, so a displaced base returns. -/
theorem flame_base_stability {v s : ℝ → ℝ} {v' s' y0 : ℝ} (hv : HasDerivAt v v' y0)
    (hs : HasDerivAt s s' y0) (heq : s y0 = v y0) (hstab : v' < s') :
    ∀ᶠ y in 𝓝[≠] y0, (y - y0) * (v y - s y) < 0 := by
  have hg : HasDerivAt (fun y => v y - s y) (v' - s') y0 := hv.sub hs
  have ht := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ y in 𝓝[≠] y0, slope (fun y => v y - s y) y0 y < 0 :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with y hy hne
  have hne' : y - y0 ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field] at hy
  have e : (y - y0) * (v y - s y)
      = (y - y0) ^ 2 * ((v y - s y - (v y0 - s y0)) / (y - y0)) := by
    rw [heq, sub_self, sub_zero]
    field_simp_ring
  rw [e]
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne').symm) hy

end LawCP.Limit
