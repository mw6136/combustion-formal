import LawCP.Ch13.TwoPhase

/-!
# Combustion in two-phase flows (Law, Problems of Chapter 13)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 13.1–13.7, following the solution manual. In Problem 13.7 `σ_P` is the positive mass
ratio of product to fuel (the book's `σ_P` of (5.4.21) is negative for a product), so the
source-free product coupling function is `T̃ − Ỹ_P`, the manual's `T̃ + Ỹ_P`, and the results are
the manual's (13.S.7.16)–(13.S.7.19) with `σ_P` replaced by `−σ_P` (see the corrigendum in the
README).

## Main results

* `p1_variable_property` — Problem 13.1: droplet combustion with distinct inner and outer
  transport properties: the burning rate, flame standoff, and flame relation,
  Eqs. (13.2.6)–(13.2.8), from the first integrals.
* `p2_interface_continuity`, `p2_unsteady_coefficient` — Problem 13.2: the interface continuity
  relation in the scaled variables, and the factor `δ²` on the unsteady terms.
* `p3_d3_law` — Problem 13.3: the d³-law of the vapor bubble in a slurry droplet.
* `p4_preheat`, `p4_standoff`, `p4_fast_reaction`, `p4_d_law`, `p4_slow_reaction` —
  Problem 13.4: the monopropellant droplet: the standoff ratio and burning rate, the d-law for
  fast reactions, and the d²-law for slow ones.
* `p5_metal_burning_rate`, `p5_burning_constant` — Problem 13.5: the burning-rate constant,
  Eq. (13.9.31), of a metal particle with an infinitely fast surface reaction.
* `p6_glassman`, `p6_vaporized_fraction` — Problem 13.6: Glassman's model of metal droplet
  combustion, with the flame held at the oxide boiling point.
* `p7_oxidizer_coupling`, `p7_product_coupling`, `p7_condensation`, `p7_flame` — Problem 13.7:
  droplet combustion with complete condensation of the product at the surface: the oxidizer and
  product coupling functions, the condensation rate, the burning rate, which increases with the
  condensation heat `q̃_{v,P}`, and the flame radius and temperature.
-/

open Real Filter Topology Set LawCP.Nonpremixed LawCP.TwoPhase

namespace LawCP.Problems.Ch13

/-! ### Problem 13.1 -/

/-- Problem 13.1: from the first integrals of the inner temperature equation (13.S.1.4) on
`[r_s, r_f]`, the outer oxidizer equation (13.S.1.9), and the outer temperature equation
(13.S.1.10) on `[r_f, ∞)`, the burning rate, standoff ratio, and flame relation are
(13.2.6)–(13.2.8):
`m_c/(4πr_s) = (λ₁/c_{p,1})ln[1 + c_{p,1}(T_f − T_s)/q_v] + (ρD)₂ln(1 + Y_{O,∞}/σ_O)`,
`r_f/r_s = 1 + (λ₁/c_{p,1})ln[⋯]/((ρD)₂ln(1 + Y_{O,∞}/σ_O))`, and
`q_c = (c_{p,2}T_f − c_{p,1}T_s + q_v) + c_{p,2}(T_f − T_∞)/[(1 + Y_{O,∞}/σ_O)^{1/Le₂} − 1]` with
`1/Le₂ = (ρD)₂/(λ₂/c_{p,2})`. The temperature is `T₁` on `[r_s, r_f]` and `T₂` on `[r_f, ∞)`, two
profiles that agree at the sheet, `T₁(r_f) = T₂(r_f) = T_f`; a single profile with one derivative
would force equal inner and outer gradients at `r_f`, where the jump relations make them differ. -/
theorem p1_variable_property {T1 dT1 T2 dT2 YO dYO : ℝ → ℝ}
    {m cp1 cp2 lam1 lam2 ρD2 qv qc σ rs rf Ts Tf Tinf YOinf : ℝ}
    (hrs : 0 < rs) (hrf : rs ≤ rf) (hcp1 : 0 < cp1) (hcp2 : 0 < cp2) (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (hρD : 0 < ρD2) (hqv : 0 < qv) (hσ : 0 < σ) (hY : 0 < YOinf)
    (hT1 : ∀ r ∈ Icc rs rf, HasDerivAt T1 (dT1 r) r)
    (hin : ∀ r ∈ Icc rs rf, m * cp1 * (T1 r - Ts) - 4 * π * r ^ 2 * lam1 * dT1 r = -(m * qv))
    (hT2 : ∀ r, rf ≤ r → HasDerivAt T2 (dT2 r) r)
    (hout : ∀ r, rf ≤ r → m * cp2 * (T2 r - Ts) - 4 * π * r ^ 2 * lam2 * dT2 r =
      -(m * ((qv - qc) - (cp1 - cp2) * Ts)))
    (hYO : ∀ r, rf ≤ r → HasDerivAt YO (dYO r) r)
    (hoxid : ∀ r, rf ≤ r → m * YO r - 4 * π * r ^ 2 * ρD2 * dYO r = -(σ * m))
    (hTs : T1 rs = Ts) (hTf : T1 rf = Tf) (hTf2 : T2 rf = Tf) (hYf : YO rf = 0)
    (hTlim : Tendsto T2 atTop (𝓝 Tinf)) (hYlim : Tendsto YO atTop (𝓝 YOinf))
    (hD : qc - qv + cp1 * Ts - cp2 * Tf ≠ 0)
    (hpos : 0 < 1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf)) :
    m / (4 * π * rs) = lam1 / cp1 * Real.log (1 + cp1 * (Tf - Ts) / qv) +
        ρD2 * Real.log (1 + YOinf / σ) ∧
      rf / rs = 1 + lam1 / cp1 * Real.log (1 + cp1 * (Tf - Ts) / qv) /
        (ρD2 * Real.log (1 + YOinf / σ)) ∧
      qc = (cp2 * Tf - cp1 * Ts + qv) +
        cp2 * (Tf - Tinf) / ((1 + YOinf / σ) ^ (ρD2 / (lam2 / cp2)) - 1) := by
  have hrf0 : 0 < rf := lt_of_lt_of_le hrs hrf
  have hπ := Real.pi_pos
  have hcp1' := hcp1.ne'
  have hcp2' := hcp2.ne'
  have hlam1' := hlam1.ne'
  have hlam2' := hlam2.ne'
  have h1 := inner_region_temperature hrs hrf hcp1 hlam1 hqv hT1 hin hTs hTf
  have h2 := outer_region_oxidizer hrf0 hρD hσ hYO hoxid hYf hYlim
  have h3 := outer_region_temperature hrf0 hcp2 hlam2 hT2 hout hTf2 hTlim hD
  have h1' : m / (4 * π * (lam1 / cp1)) * (rs⁻¹ - rf⁻¹) =
      Real.log (1 + cp1 * (Tf - Ts) / qv) := by
    rw [← h1]
    field_simp_ring
  have h3' : m / (4 * π * (lam2 / cp2)) * rf⁻¹ =
      Real.log (1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf)) := by
    rw [← h3]
    field_simp_ring
  exact variable_property_droplet hrs hrf0 (div_pos hlam1 hcp1) (div_pos hlam2 hcp2) hρD
    (div_pos hY hσ) h1' h2 h3' hpos hD

/-! ### Problem 13.2 -/

/-- Problem 13.2(c): the interface mass balance `(1 − ρ/ρ_ℓ)dr_s/dt = −(ρ/ρ_ℓ)u`, written with
`ρ = ρ_∞ρ̃`, `u = (λ/(c_pρ_∞r_{s,o}))ũ`, and `dr_s/dt = (λ/(ρ_ℓc_pr_{s,o}))dr̃_s/dt̃` (the time scale
`r_{s,o}²ρ_ℓc_p/λ`), is `(1 − δ²ρ̃)dr̃_s/dt̃ = −ρ̃ũ` with `δ² = ρ_∞/ρ_ℓ`. -/
theorem p2_interface_continuity {ρl ρinf ρt ut drdt lam cp ro : ℝ} (hρl : 0 < ρl)
    (hρ : 0 < ρinf) (hlam : 0 < lam) (hcp : 0 < cp) (hro : 0 < ro)
    (h : (1 - ρinf * ρt / ρl) * (lam / (ρl * cp * ro) * drdt) =
      -(ρinf * ρt / ρl) * (lam / (cp * ρinf * ro) * ut)) :
    (1 - ρinf / ρl * ρt) * drdt = -(ρt * ut) := by
  have hρl' := hρl.ne'
  have hρ' := hρ.ne'
  have hlam' := hlam.ne'
  have hcp' := hcp.ne'
  have hro' := hro.ne'
  have key : ρl * cp * ro / lam * ((1 - ρinf * ρt / ρl) * (lam / (ρl * cp * ro) * drdt)) =
      ρl * cp * ro / lam * (-(ρinf * ρt / ρl) * (lam / (cp * ρinf * ro) * ut)) := by
    rw [h]
  have e1 : ρl * cp * ro / lam * ((1 - ρinf * ρt / ρl) * (lam / (ρl * cp * ro) * drdt)) =
      (1 - ρinf / ρl * ρt) * drdt := by
    field_simp_ring
  have e2 : ρl * cp * ro / lam * (-(ρinf * ρt / ρl) * (lam / (cp * ρinf * ro) * ut)) =
      -(ρt * ut) := by
    field_simp_ring
  rw [e1, e2] at key
  exact key

/-- Problem 13.2(b): with the time scale `r_{s,o}²ρ_ℓc_p/λ` and the velocity scale
`λ/(c_pρ_∞r_{s,o})`, the ratio of the unsteady term `ρ_∞/t_s` to the convective term
`ρ_∞u_s/r_{s,o}` in the continuity equation is `δ² = ρ_∞/ρ_ℓ`; the gas phase is quasi-steady when
`δ ≪ 1`. -/
theorem p2_unsteady_coefficient {ρinf ρl cp lam ro : ℝ} (hρ : ρinf ≠ 0) (hρl : ρl ≠ 0)
    (hcp : cp ≠ 0) (hlam : lam ≠ 0) (hro : ro ≠ 0) :
    ρinf / (ro ^ 2 * ρl * cp / lam) / (ρinf * (lam / (cp * ρinf * ro)) / ro) = ρinf / ρl := by
  field_simp_ring

/-! ### Problem 13.3 -/

/-- Problem 13.3, Eqs. (13.S.3.1)–(13.S.3.3): a droplet of radius `R_s` gasifying by the d²-law
(`2R_s dR_s/dt = −K_c`) loses mass at the rate `(4/3)πρ_ℓ d(R_s³)/dt = −2πρ_ℓR_sK_c`; equating
this rate with the growth `(4/3)πρ_ℓd(r_g³)/dt` of the vapor bubble gives `d(r_g³)/dt = (3/2)R_sK_c`.
`slurry_d3_law` integrates it. -/
theorem p3_d3_law {ρl Rs dRs Kc drg3 : ℝ} (hρl : 0 < ρl) (hd2 : 2 * Rs * dRs = -Kc)
    (h : 4 / 3 * π * ρl * drg3 = -(4 / 3 * π * ρl * (3 * Rs ^ 2 * dRs))) :
    4 / 3 * π * ρl * (3 * Rs ^ 2 * dRs) = -(2 * π * ρl * Rs * Kc) ∧ drg3 = 3 / 2 * Rs * Kc := by
  have hm : 4 / 3 * π * ρl * (3 * Rs ^ 2 * dRs) = -(2 * π * ρl * Rs * Kc) := by
    linear_combination (2 * π * ρl * Rs) * hd2
  refine ⟨hm, ?_⟩
  have hπ := Real.pi_pos
  have hc : 0 < 4 / 3 * π * ρl := by positivity
  apply mul_left_cancel₀ hc.ne'
  rw [h, hm]
  ring

/-! ### Problem 13.4 -/

/-- Problem 13.4, Eqs. (13.S.4.1)–(13.S.4.3): in the preheat zone `1 ≤ r̃ ≤ r̃_f` the temperature
obeys `dT̃/dr̃ = (m̃/r̃²)(T̃ − (T̃_s − q̃_v))`, with `T̃(1) = T̃_s` and `T̃(r̃_f) = T̃_ad`, so
`m̃(1 − 1/r̃_f) = ln[1 + (T̃_ad − T̃_s)/q̃_v]`. -/
theorem p4_preheat {T : ℝ → ℝ} {m Ts qv Tad rf : ℝ} (hqv : 0 < qv) (hrf : 1 ≤ rf)
    (hT : ∀ r ∈ Icc 1 rf, HasDerivAt T (m / r ^ 2 * (T r - (Ts - qv))) r)
    (hTs : T 1 = Ts) (hTf : T rf = Tad) :
    m * (1 - rf⁻¹) = Real.log (1 + (Tad - Ts) / qv) := by
  have h := sphere_profile hrf hT
  rw [hTs, hTf, show Ts - (Ts - qv) = qv by ring] at h
  have key : 1 + (Tad - Ts) / qv = exp (m * (1 - rf⁻¹)) := by
    calc 1 + (Tad - Ts) / qv = (Tad - (Ts - qv)) / qv := by
          have := hqv.ne'
          field_simp_ring
      _ = exp (m * (1 - rf⁻¹)) := by
          rw [h]
          exact mul_div_cancel_left₀ _ hqv.ne'
  rw [key, Real.log_exp]

/-- Problem 13.4, Eqs. (13.S.4.4)–(13.S.4.5): the flame is held where the outward mass flux equals the
laminar burning flux, `m̃ = f̃°r̃_f²`. With `L = ln[1 + (T̃_ad − T̃_s)/q̃_v]`, `p4_preheat` then gives
`f̃°r̃_f²(1 − 1/r̃_f) = L`, whose root with `r̃_f ≥ 1` is `r̃_f = [1 + (1 + 4L/f̃°)^{1/2}]/2`, and
`m̃ = (f̃°/4)[1 + (1 + 4L/f̃°)^{1/2}]²`. -/
theorem p4_standoff {F L rf : ℝ} (hF : 0 < F) (hrf : 1 ≤ rf) (h : F * rf ^ 2 * (1 - rf⁻¹) = L) :
    rf = (1 + Real.sqrt (1 + 4 * L / F)) / 2 ∧
      F * rf ^ 2 = F / 4 * (1 + Real.sqrt (1 + 4 * L / F)) ^ 2 := by
  have hF' := hF.ne'
  have hrf0 : rf ≠ 0 := (by linarith : (0 : ℝ) < rf).ne'
  have h1 : F * (rf ^ 2 - rf) = L := by
    rw [← h]
    field_simp_ring
  have h2 : (2 * rf - 1) ^ 2 = 1 + 4 * L / F := by
    rw [← h1]
    field_simp_ring
  have h3 : 2 * rf - 1 = Real.sqrt (1 + 4 * L / F) := eq_sqrt_of_sq_eq (by linarith) h2
  constructor
  · linarith
  · rw [← h3]
    ring

/-- Problem 13.4, Eqs. (13.S.4.6)–(13.S.4.7), fast reaction: as `f̃° → ∞`, the standoff ratio
`r̃_f → 1` and `m̃/f̃° → 1`, so the flame sits on the surface and `m = 4πr_s²f°`. -/
theorem p4_fast_reaction {L : ℝ} :
    Tendsto (fun F : ℝ => (1 + Real.sqrt (1 + 4 * L / F)) / 2) atTop (𝓝 1) ∧
      Tendsto (fun F : ℝ => F / 4 * (1 + Real.sqrt (1 + 4 * L / F)) ^ 2 / F) atTop (𝓝 1) := by
  have h0 : Tendsto (fun F : ℝ => 4 * L / F) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hs : Tendsto (fun F : ℝ => Real.sqrt (1 + 4 * L / F)) atTop (𝓝 (Real.sqrt (1 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h0)
  rw [add_zero, Real.sqrt_one] at hs
  constructor
  · have h1 := (hs.const_add 1).div_const 2
    rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h1
  · have h2 : Tendsto (fun F : ℝ => (1 + Real.sqrt (1 + 4 * L / F)) ^ 2 / 4) atTop
        (𝓝 ((1 + 1) ^ 2 / 4)) := ((hs.const_add 1).pow 2).div_const 4
    rw [show ((1 : ℝ) + 1) ^ 2 / 4 = 1 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with F hF
    have hF' := hF.ne'
    field_simp_ring

/-- Problem 13.4, Eq. (13.S.4.7), the d-law: when the flame sits on the surface,
`m = 4πr_s²f°` and `−4πr_s²ρ_ℓ dr_s/dt = m` give the constant regression rate
`dr_s/dt = −f°/ρ_ℓ`. -/
theorem p4_d_law {ρl f rs drs : ℝ} (hρ : 0 < ρl) (hrs : 0 < rs)
    (h : -(4 * π * rs ^ 2 * ρl * drs) = 4 * π * rs ^ 2 * f) : drs = -(f / ρl) := by
  have hπ := Real.pi_pos
  have hc : 0 < 4 * π * rs ^ 2 := by positivity
  rw [← neg_div, eq_div_iff hρ.ne']
  apply mul_left_cancel₀ hc.ne'
  linear_combination -h

/-- Problem 13.4, Eq. (13.S.4.8), slow reaction: as `f̃° → 0`, `m̃ → L = ln[1 + (T̃_ad − T̃_s)/q̃_v]`
(the d²-law of a droplet vaporizing in a hot ambience) and `r̃_f → ∞`. -/
theorem p4_slow_reaction {L : ℝ} (hL : 0 < L) :
    Tendsto (fun F : ℝ => F / 4 * (1 + Real.sqrt (1 + 4 * L / F)) ^ 2) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun F : ℝ => (1 + Real.sqrt (1 + 4 * L / F)) / 2) (𝓝[>] 0) atTop := by
  constructor
  · have hcont : Continuous (fun F : ℝ => F / 2 + L + Real.sqrt (F ^ 2 + 4 * L * F) / 2) :=
      ((continuous_id.div_const 2).add continuous_const).add
        ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add
          (continuous_const.mul continuous_id))).div_const 2)
    have hc : Tendsto (fun F : ℝ => F / 2 + L + Real.sqrt (F ^ 2 + 4 * L * F) / 2) (𝓝[>] 0)
        (𝓝 (0 / 2 + L + Real.sqrt (0 ^ 2 + 4 * L * 0) / 2)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hv : (0 : ℝ) / 2 + L + Real.sqrt (0 ^ 2 + 4 * L * 0) / 2 = L := by simp
    rw [hv] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with F hF
    have hF' : 0 < F := hF
    have hF0 := hF'.ne'
    have hA : 0 ≤ 1 + 4 * L / F := by positivity
    have hs2 : F * Real.sqrt (1 + 4 * L / F) ^ 2 = F + 4 * L := by
      rw [Real.sq_sqrt hA]
      field_simp_ring
    have hFs : Real.sqrt (F ^ 2 + 4 * L * F) = F * Real.sqrt (1 + 4 * L / F) := by
      rw [show F ^ 2 + 4 * L * F = F ^ 2 * (1 + 4 * L / F) by field_simp_ring,
        Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF'.le]
    show F / 2 + L + Real.sqrt (F ^ 2 + 4 * L * F) / 2 =
      F / 4 * (1 + Real.sqrt (1 + 4 * L / F)) ^ 2
    rw [hFs]
    linear_combination (-(1 / 4 : ℝ)) * hs2
  · have h4L : (0 : ℝ) < 4 * L := by positivity
    have h1 : Tendsto (fun F : ℝ => 4 * L / F) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop h4L).congr fun F => (div_eq_mul_inv _ _).symm
    have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x =>
        (Real.sqrt_eq_rpow x).symm
    have h2 : Tendsto (fun F : ℝ => Real.sqrt (1 + 4 * L / F)) (𝓝[>] 0) atTop :=
      hsqrt.comp (tendsto_atTop_add_const_left _ 1 h1)
    exact (tendsto_atTop_add_const_left _ 1 h2).atTop_div_const (by norm_num)

/-! ### Problem 13.5 -/

/-- Problem 13.5: the coupling function `β = Ỹ_F − Ỹ_O` carries the flux `m̃β − r̃²dβ/dr̃ = m̃`, tends
to `−Ỹ_{O,∞}` far away, and vanishes at the surface (infinitely fast reaction), so
`m̃ = ln(1 + Ỹ_{O,∞})` with `m̃ = m/(4πρ_gDr_s)`. -/
theorem p5_metal_burning_rate {β dβ : ℝ → ℝ} {m Y : ℝ}
    (hd : ∀ r, 1 ≤ r → HasDerivAt β (dβ r) r)
    (hflux : ∀ r, 1 ≤ r → m * β r - r ^ 2 * dβ r = m) (hlim : Tendsto β atTop (𝓝 (-Y)))
    (hs : β 1 = 0) : m = Real.log (1 + Y) := by
  have h := droplet_vaporization_mass hd hflux hlim (by rw [hs]; norm_num)
  rw [hs] at h
  simpa using h

/-- Problem 13.5 and Eq. (13.9.31): with `m = 4πρ_gDr_s ln(1 + Y_{O,∞}/σ_O) = −d(4πr_s³ρ_p/3)/dt`,
the particle follows the d²-law `r_s² = r_{s,0}² − K_ct` with
`K_c = 2(ρ_gD/ρ_p)ln(1 + Y_{O,∞}/σ_O)`. -/
theorem p5_burning_constant {rs drs : ℝ → ℝ} {ρp ρD Y t : ℝ} (hρ : 0 < ρp) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt rs (drs s) s) (hpos : ∀ s ∈ Icc 0 t, 0 < rs s)
    (hmass : ∀ s ∈ Icc 0 t,
      -(4 * π * rs s ^ 2 * drs s * ρp) = 4 * π * ρD * rs s * Real.log (1 + Y)) :
    rs t ^ 2 = rs 0 ^ 2 - 2 * ρD / ρp * Real.log (1 + Y) * t :=
  d2_law hρ ht hr hpos hmass

/-! ### Problem 13.6 -/

/-- Problem 13.6, Eqs. (13.S.6.5)–(13.S.6.9): with the flame temperature fixed at the oxide boiling
point `T̃_f°`, the inner temperature, outer oxidizer, and outer temperature profiles evaluated at the
flame give `m̃ = ln{(1 + Ỹ_{O,∞})[1 + (T̃_f° − T̃_s)/q̃_v]}`,
`r̃_f = 1 + ln[1 + (T̃_f° − T̃_s)/q̃_v]/ln(1 + Ỹ_{O,∞})`, and the heat balance
`1 = (T̃_f° − T̃_s) + q̃_v + (T̃_f° − T̃_∞)/Ỹ_{O,∞}` (in units of the total heat release `q_c`). -/
theorem p6_glassman {m rf Tf Ts qv Tinf Y : ℝ} (hqv : 0 < qv) (hY : 0 < Y) (hrf : 0 < rf)
    (hpos : 0 < 1 + (Tf - Ts) / qv)
    (h5 : Tf - Ts + qv = qv * exp (m * (1 - rf⁻¹)))
    (h6 : 1 + Y = exp (m / rf))
    (h7 : Tf - Ts + qv - 1 = (Tinf - Ts + qv - 1) * exp (-(m / rf))) :
    m = Real.log ((1 + Y) * (1 + (Tf - Ts) / qv)) ∧
      rf = 1 + Real.log (1 + (Tf - Ts) / qv) / Real.log (1 + Y) ∧
      1 = (Tf - Ts) + qv + (Tf - Tinf) / Y := by
  have hqv' := hqv.ne'
  have hY' := hY.ne'
  have hrf' := hrf.ne'
  have e5 : 1 + (Tf - Ts) / qv = exp (m * (1 - rf⁻¹)) := by
    rw [eq_comm, ← mul_right_inj' hqv', ← h5]
    field_simp_ring
  have hL : 0 < Real.log (1 + Y) := Real.log_pos (by linarith)
  have l6 : m / rf = Real.log (1 + Y) := by rw [h6, Real.log_exp]
  have l5 : m * (1 - rf⁻¹) = Real.log (1 + (Tf - Ts) / qv) := by rw [e5, Real.log_exp]
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, zero_div] at l6
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_mul (by positivity) hpos.ne', ← l6, ← l5]
    ring
  · rw [← l6, ← l5]
    field_simp_ring
  · have hee : exp (m / rf) * exp (-(m / rf)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h7' : (1 + Y) * (Tf - Ts + qv - 1) = Tinf - Ts + qv - 1 := by
      linear_combination (Tf - Ts + qv - 1) * h6 + exp (m / rf) * h7 + (Tinf - Ts + qv - 1) * hee
    have h8 : (Tf - Tinf) / Y = 1 - (Tf - Ts) - qv := by
      rw [div_eq_iff hY']
      linear_combination h7'
    rw [h8]
    ring

/-- Problem 13.6: with `q_c = q_{c,1} + (1 − θ)(ν_PW_P/(ν_FW_F))q_{c,2}`,
`ν_PW_P/(ν_FW_F) = 1 + σ_O`, and the dimensional heat balance
`q_c = c_p(T_f° − T_s) + q_v + c_p(T_f° − T_∞)σ_O/Y_{O,∞}` of `p6_glassman`, the vaporized fraction
of the product is `θ = 1 − [c_p(T_f° − T_s) + q_v + c_p(T_f° − T_∞)σ_O/Y_{O,∞} − q_{c,1}]/
((1 + σ_O)q_{c,2})`. -/
theorem p6_vaporized_fraction {qc qc1 qc2 σO θ cp Tf Ts Tinf qv YO : ℝ}
    (hne : (1 + σO) * qc2 ≠ 0) (hθ : qc = qc1 + (1 - θ) * ((1 + σO) * qc2))
    (hqc : qc = cp * (Tf - Ts) + qv + cp * (Tf - Tinf) * σO / YO) :
    θ = 1 - (cp * (Tf - Ts) + qv + cp * (Tf - Tinf) * σO / YO - qc1) / ((1 + σO) * qc2) := by
  rw [← hqc]
  have h : 1 - θ = (qc - qc1) / ((1 + σO) * qc2) := by
    rw [eq_div_iff hne]
    linear_combination -hθ
  linarith

/-! ### Problem 13.7 -/

/-- Problem 13.7, the oxidizer coupling function `T̃ + Ỹ_O`: its flux is `m̃_c(T̃_s − q̃_v)` throughout,
so `d(T̃ + Ỹ_O)/dr̃ = (m̃_c/r̃²)(T̃ + Ỹ_O − (T̃_s − q̃_v))`; with the surface value `T̃_s` (no oxidizer
reaches the surface) and the far value `T̃_∞ + Ỹ_{O,∞}`, `e^{m̃_c}q̃_v = T̃_∞ − T̃_s + q̃_v + Ỹ_{O,∞}`
(13.S.7.15). Here `q̃_v m̃_c = m̃_Fq̃_{v,F} − m̃_Pq̃_{v,P}` is the net heat drawn at the surface. -/
theorem p7_oxidizer_coupling {β : ℝ → ℝ} {m Ts qv Tinf Y : ℝ}
    (hβ : ∀ r, 1 ≤ r → HasDerivAt β (m / r ^ 2 * (β r - (Ts - qv))) r)
    (h1 : β 1 = Ts) (hlim : Tendsto β atTop (𝓝 (Tinf + Y))) :
    exp m * qv = Tinf - Ts + qv + Y := by
  have h := sphere_profile_limit hβ hlim
  rw [h1] at h
  linear_combination -h

/-- Problem 13.7, the product coupling function `T̃ − Ỹ_P` (with `σ_P` the positive mass ratio of
product to fuel, the negative of the book's `σ_P`, this combination has no source; it is the
manual's `T̃ + Ỹ_P`). With `x = m̃_P/m̃_c` the condensation rate and `Ỹ_P = Y_P/σ_P`, its flux is
`m̃_c(T̃_s − q̃_v + x/σ_P)`; with the surface value `T̃_s` (complete condensation, `Ỹ_{P,s} = 0`)
and the far value `T̃_∞`, `e^{m̃_c}(σ_Pq̃_v − x) = σ_P(T̃_∞ − T̃_s + q̃_v) − x`. -/
theorem p7_product_coupling {β : ℝ → ℝ} {m Ts qv x σP Tinf : ℝ} (hσ : σP ≠ 0)
    (hβ : ∀ r, 1 ≤ r → HasDerivAt β (m / r ^ 2 * (β r - (Ts - qv + x / σP))) r)
    (h1 : β 1 = Ts) (hlim : Tendsto β atTop (𝓝 Tinf)) :
    exp m * (σP * qv - x) = σP * (Tinf - Ts + qv) - x := by
  have h := sphere_profile_limit hβ hlim
  rw [h1] at h
  have e : σP * (Tinf - (Ts - qv + x / σP)) = σP * (Tinf - Ts + qv) - x := by field_simp_ring
  have e' : σP * ((Ts - (Ts - qv + x / σP)) * exp m) = exp m * (σP * qv - x) := by
    field_simp_ring
  rw [← e', ← h, e]

/-- Problem 13.7, the rates: combining the two coupling functions with the surface heat balance
`q̃_v = q̃_{v,F} + x(q̃_{v,F} − q̃_{v,P})` (from `m̃_c = m̃_F − m̃_P`), and writing
`A = T̃_∞ − T̃_s + Ỹ_{O,∞}` and `D = A − σ_PỸ_{O,∞}(q̃_{v,F} − q̃_{v,P})`, the condensation rate is
`m̃_P/m̃_c = σ_PỸ_{O,∞}q̃_{v,F}/D` (positive when `D > 0`), `q̃_v = q̃_{v,F}A/D`, and
`e^{m̃_c} = 1 + D/q̃_{v,F}`, so `m̃_c = ln{1 + [A − σ_PỸ_{O,∞}(q̃_{v,F} − q̃_{v,P})]/q̃_{v,F}}`, which
increases with the condensation heat `q̃_{v,P}`. -/
theorem p7_condensation {E qv Tinf Ts Y σP qvF qvP x : ℝ}
    (hO : E * qv = Tinf - Ts + qv + Y)
    (hP : E * (σP * qv - x) = σP * (Tinf - Ts + qv) - x)
    (hq : qv = qvF + x * (qvF - qvP))
    (hA : Tinf - Ts + Y ≠ 0) (hD : Tinf - Ts + Y - σP * Y * (qvF - qvP) ≠ 0) (hqvF : qvF ≠ 0) :
    x = σP * Y * qvF / (Tinf - Ts + Y - σP * Y * (qvF - qvP)) ∧
      qv = qvF * (Tinf - Ts + Y) / (Tinf - Ts + Y - σP * Y * (qvF - qvP)) ∧
      E = 1 + (Tinf - Ts + Y - σP * Y * (qvF - qvP)) / qvF := by
  have k1 : x * (Tinf - Ts + Y) = σP * Y * qv := by
    linear_combination (qv * σP - x) * hO - qv * hP
  have k2 : x * (Tinf - Ts + Y - σP * Y * (qvF - qvP)) = σP * Y * qvF := by
    linear_combination k1 + σP * Y * hq
  have k3 : qv * (Tinf - Ts + Y - σP * Y * (qvF - qvP)) = qvF * (Tinf - Ts + Y) := by
    linear_combination (Tinf - Ts + Y - σP * Y * (qvF - qvP)) * hq + (qvF - qvP) * k2
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hD]
    linear_combination k2
  · rw [eq_div_iff hD]
    linear_combination k3
  · have k4 : E * qvF = 1 * qvF + (Tinf - Ts + Y - σP * Y * (qvF - qvP)) := by
      apply mul_left_cancel₀ hA
      linear_combination (Tinf - Ts + Y - σP * Y * (qvF - qvP)) * hO + (1 - E) * k3
    rw [add_div' _ _ _ hqvF, eq_div_iff hqvF]
    exact k4

/-- Problem 13.7, the flame: the oxidizer profile vanishes at the flame, so
`e^{m̃_c/r̃_f} = 1 + Ỹ_{O,∞}/(1 + x)` (the fuel flux is `m̃_F = (1 + x)m̃_c`), giving
`r̃_f = m̃_c/ln[1 + Ỹ_{O,∞}/(1 + x)]`; the inner temperature profile
`T̃ = T̃_s − q̃_v + q̃_ve^{m̃_c(1 − 1/r̃)}` then gives
`T̃_f = T̃_s − q̃_v + (A + q̃_v)/[1 + Ỹ_{O,∞}/(1 + x)]`, with `e^{m̃_c}q̃_v = A + q̃_v`. -/
theorem p7_flame {m rf x Y Tf Ts qv A : ℝ} (hm : 0 < m) (hrf : 0 < rf)
    (hO : exp m * qv = A + qv) (hf : exp (m / rf) = 1 + Y / (1 + x))
    (hT : Tf = Ts - qv + qv * exp (m * (1 - rf⁻¹))) :
    rf = m / Real.log (1 + Y / (1 + x)) ∧ Tf = Ts - qv + (A + qv) / (1 + Y / (1 + x)) := by
  have l : m / rf = Real.log (1 + Y / (1 + x)) := by rw [← hf, Real.log_exp]
  constructor
  · rw [← l]
    have := hm.ne'
    have := hrf.ne'
    field_simp_ring
  · have he : exp (m * (1 - rf⁻¹)) = exp m / exp (m / rf) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hT, he, hf, ← hO]
    ring

end LawCP.Problems.Ch13
