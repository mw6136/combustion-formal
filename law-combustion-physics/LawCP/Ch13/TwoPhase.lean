import LawCP.Ch06.Nonpremixed

/-!
# Combustion in Two-Phase Flows (Law, Sections 13.2–13.9)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Exact results of Sections 13.2–13.9:

* Section 13.2.1, droplet heating: the heat absorbed by the droplet interior equals the surface
  conduction term of (13.2.1), and its uniform-temperature (distillation) limit (13.2.4);
* Section 13.2.2, fuel-vapor accumulation (13.2.5): the fuel reacted never exceeds the fuel
  gasified;
* Section 13.2.3 and Problem 13.1, variable properties: the region-by-region profiles and the
  burning rate, flame standoff, and heat of combustion (13.2.6)–(13.2.8);
* Sections 13.2.4–13.2.5: the quasi-steady radius (13.2.11)–(13.2.12) and the limits of the
  convection correlations (13.2.13)–(13.2.14);
* Section 13.2.6, droplet interaction through a velocity potential (13.2.15)–(13.2.19);
* Section 13.2.8, droplet ignition and extinction: the coordinate `ξ = 1 − e^{−m̃/r̃}`
  (13.2.20)–(13.2.27), the blow-up of the ignition Damköhler number (13.2.32), and `γ` (13.2.34);
* Section 13.3, multicomponent and slurry droplets: (13.3.1), (13.3.5), heat addition to the
  liquid, and the d³-law;
* Section 13.4, carbon particles: the coupling functions (13.4.10)–(13.4.13) and the frozen,
  detached-flame, attached-flame, and diffusion-limited burning rates (13.4.14)–(13.4.28);
* Sections 13.6–13.7: the minimum droplet size (13.6.1)–(13.6.3), the inter-droplet spacing
  (13.6.4), the Sauter mean diameter (13.7.2), the moments of the chi-square size distribution
  (13.7.3), and the drag acceleration (13.7.7);
* Section 13.8, adiabatic spray vaporization (13.8.4)–(13.8.24);
* Section 13.9, heterogeneous flames (13.9.1)–(13.9.27).

`LawCP.Ch13.Equations` completes this file with the remaining equations of two-phase combustion.

## Main results

* `droplet_heat_budget` — the heat absorbed by the droplet interior is the conduction at its
  surface, Eqs. (13.2.1)–(13.2.3).
* `vapor_accumulation` — the fuel consumed is the fuel gasified minus the vapor accumulated, so
  the fuel reacted never exceeds the fuel gasified, Eq. (13.2.5).
* `variable_property_droplet` — the burning rate, flame standoff, and heat of combustion with
  variable properties, Eqs. (13.2.6)–(13.2.8) (Problem 13.1).
* `forced_convection_limits` — the Stokes-flow and boundary-layer limits of the forced-convection
  correlation, Eq. (13.2.13).
* `potential_coupling` — droplet interaction through a velocity potential: the coupling function
  `β = c₁ + c₂exp(φ/k)` satisfies (13.2.16), Eqs. (13.2.15)–(13.2.19).
* `ignition_damkohler_blowup` — the reduced ignition Damköhler number grows without bound as
  `β_v → 1⁻`, Eq. (13.2.32).
* `slurry_d3_law` — the d³-law `r_g³(t) = r_g³(0) + (3/2)R_sK_ct` of a slurry droplet,
  Section 13.3.3 and Problem 13.3.
* `carbon_detached_radius` — the detached-flame standoff `r̃_f = m̃/ln(1 + Ỹ_{O2,∞}/2)`,
  Eq. (13.4.16).
* `carbon_resistances` — the diffusion and kinetic resistances in series,
  Eqs. (13.4.27)–(13.4.28).
* `min_droplet_size` — the minimum droplet size `d²_{min} = 8(ρ_g/ρ_ℓ)((λ/c_p)/f°)²ln(1 + B_v)`,
  Eqs. (13.6.1)–(13.6.3); with the book's values it lies between `12` [μm] and `16` [μm],
  consistent with the stated `≃ 10` [μm] (`min_droplet_size_book_values`).
* `chi_square_moments` — the moments of the chi-square size distribution (with `s = 1`), its mean
  radius, and its Sauter mean diameter, Eq. (13.7.3).
* `spray_equilibrium` — at the equilibrium droplet temperature the surface vapor fraction is
  independent of `η`, so this temperature exists, Eqs. (13.8.10)–(13.8.12).
* `heterogeneous_flux` — the burning flux of a monodisperse spray, `f ∝ (λ/c_p)/r_s` at fixed
  liquid loading, Eqs. (13.9.1)–(13.9.5).
* `spray_flame_temperature` — the adiabatic flame temperature of the heterogeneous flame,
  Eq. (13.9.26).

## Notation

As in Chapter 6, `T`, `Y_F`, and `Y_O` denote the scaled variables `T̃`, `Ỹ_F`, and `Ỹ_O` of the
book wherever the book works with scaled variables. Equation numbers of the form (13.S.1.15) are
those of the book's solution manual.
-/

open Real Filter Topology MeasureTheory Set LawCP.Nonpremixed

namespace LawCP.TwoPhase

/-! ### Section 13.2.1: droplet heating -/

/-- Eqs. (13.2.1)–(13.2.3): the heat absorbed by the droplet interior is the conduction at its
surface. If `F(r) = r²∂T/∂r` has derivative `G`, the heat equation (13.2.2) reads `r²∂T/∂t = α_h G`,
and the symmetry condition (13.2.3) gives `F(0) = 0`, then
`∫₀^{r_s}ρc_p(∂T/∂t)4πr² dr = 4πρc_pα_h F(r_s) = 4πr_s²λ_ℓ(∂T/∂r)_{r_s⁻}` with `λ_ℓ = ρc_pα_h`, the
term added to `m_v q_v` in (13.2.1). Here `ρc` is `ρ_ℓc_{p,ℓ}`. -/
theorem droplet_heat_budget {F G Tt : ℝ → ℝ} {α ρc rs : ℝ} (hrs : 0 ≤ rs)
    (hF : ∀ r ∈ Icc 0 rs, HasDerivAt F (G r) r) (hG : IntervalIntegrable G volume 0 rs)
    (hheat : ∀ r ∈ Icc 0 rs, r ^ 2 * Tt r = α * G r) (hF0 : F 0 = 0) :
    ∫ r in (0 : ℝ)..rs, 4 * π * r ^ 2 * ρc * Tt r = 4 * π * ρc * α * F rs := by
  have e : EqOn (fun r => 4 * π * r ^ 2 * ρc * Tt r) (fun r => 4 * π * ρc * α * G r)
      (uIcc 0 rs) := by
    intro r hr
    rw [uIcc_of_le hrs] at hr
    have h := hheat r hr
    show 4 * π * r ^ 2 * ρc * Tt r = 4 * π * ρc * α * G r
    linear_combination (4 * π * ρc) * h
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hF r (by rwa [uIcc_of_le hrs] at hr)) hG, hF0, sub_zero]

/-- Eq. (13.2.4), the distillation (uniform-temperature) limit: if `∂T/∂t = dT_s/dt` throughout the
droplet, the heat absorbed is `∫₀^{r_s}ρc_p(dT_s/dt)4πr² dr = (4/3)πr_s³ρc_p dT_s/dt`. -/
theorem distillation_heat (ρc rs dTs : ℝ) :
    ∫ r in (0 : ℝ)..rs, 4 * π * r ^ 2 * ρc * dTs = 4 / 3 * π * rs ^ 3 * ρc * dTs := by
  have e : (fun r : ℝ => 4 * π * r ^ 2 * ρc * dTs) = fun r => 4 * π * ρc * dTs * r ^ 2 := by
    funext r
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-! ### Section 13.2.2: fuel-vapor accumulation -/

/-- Eq. (13.2.5): if the fuel vapor `A(t)` stored between the droplet and the flame changes at the
rate `dA/dt = m_v − m_c`, then the fuel consumed up to `t` is the fuel gasified minus the vapor
accumulated, `∫₀ᵗm_c = ∫₀ᵗm_v − (A(t) − A(0))`. Starting from no vapor, the amount reacted never
exceeds the amount gasified (Figure 13.2.7). -/
theorem vapor_accumulation {A mv mc : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ s ∈ Icc 0 t, HasDerivAt A (mv s - mc s) s)
    (hv : IntervalIntegrable mv volume 0 t) (hc : IntervalIntegrable mc volume 0 t) :
    ∫ s in (0 : ℝ)..t, mc s = (∫ s in (0 : ℝ)..t, mv s) - (A t - A 0) ∧
      (A 0 = 0 → 0 ≤ A t → ∫ s in (0 : ℝ)..t, mc s ≤ ∫ s in (0 : ℝ)..t, mv s) := by
  have hint : ∫ s in (0 : ℝ)..t, (mv s - mc s) = A t - A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hA s (by rwa [uIcc_of_le ht] at hs)) (hv.sub hc)
  rw [intervalIntegral.integral_sub hv hc] at hint
  have h1 : ∫ s in (0 : ℝ)..t, mc s = (∫ s in (0 : ℝ)..t, mv s) - (A t - A 0) := by linarith
  refine ⟨h1, fun h0 hpos => ?_⟩
  rw [h1, h0]
  linarith

/-! ### Section 13.2.3 and Problem 13.1: variable properties -/

/-- The spherical convective–diffusive profile on `[a, b]` with `0 < a`: if `dY/dr = (M/r²)(Y − c)`,
then `Y(b) − c = (Y(a) − c)e^{M(1/a − 1/b)}`. With `a = 1` this is `sphere_profile` of Chapter 6;
here both ends are arbitrary, as the inner region `r_s ≤ r ≤ r_f` requires. -/
theorem radial_profile {Y : ℝ → ℝ} {M c a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hY : ∀ r ∈ Icc a b, HasDerivAt Y (M / r ^ 2 * (Y r - c)) r) :
    Y b - c = (Y a - c) * exp (M * (a⁻¹ - b⁻¹)) := by
  have hg : ∀ r ∈ Icc a b, HasDerivAt (fun r => (Y r - c) * exp (M * r⁻¹)) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    have he := ((hasDerivAt_inv hr0).const_mul M).exp
    refine (((hY r hr).sub_const c).mul he).congr_deriv ?_
    field_simp_ring
  have h : (Y a - c) * exp (M * a⁻¹) = (Y b - c) * exp (M * b⁻¹) :=
    eq_of_hasDerivAt_zero (f := fun r => (Y r - c) * exp (M * r⁻¹)) hab hg
  have e : exp (M * (a⁻¹ - b⁻¹)) * exp (M * b⁻¹) = exp (M * a⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb : exp (M * b⁻¹) ≠ 0 := (Real.exp_pos _).ne'
  apply mul_right_cancel₀ hb
  linear_combination -h - (Y a - c) * e

/-- The far-field form of `radial_profile`: if moreover `Y → Y_∞` as `r → ∞`, then
`Y_∞ − c = (Y(a) − c)e^{M/a}`. -/
theorem radial_profile_limit {Y : ℝ → ℝ} {M c a Yinf : ℝ} (ha : 0 < a)
    (hY : ∀ r, a ≤ r → HasDerivAt Y (M / r ^ 2 * (Y r - c)) r)
    (hlim : Tendsto Y atTop (𝓝 Yinf)) :
    Yinf - c = (Y a - c) * exp (M * a⁻¹) := by
  have hprof : ∀ R, a ≤ R → Y R = c + (Y a - c) * exp (M * (a⁻¹ - R⁻¹)) := by
    intro R hR
    have := radial_profile ha hR fun r hr => hY r hr.1
    linear_combination this
  have h0 : Tendsto (fun R : ℝ => M * (a⁻¹ - R⁻¹)) atTop (𝓝 (M * (a⁻¹ - 0))) :=
    (tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul M
  have h2 : Tendsto (fun R : ℝ => exp (M * (a⁻¹ - R⁻¹))) atTop (𝓝 (exp (M * (a⁻¹ - 0)))) :=
    (Real.continuous_exp.tendsto _).comp h0
  have h1 : Tendsto (fun R : ℝ => c + (Y a - c) * exp (M * (a⁻¹ - R⁻¹))) atTop
      (𝓝 (c + (Y a - c) * exp (M * (a⁻¹ - 0)))) := (h2.const_mul (Y a - c)).const_add c
  have h3 : Tendsto Y atTop (𝓝 (c + (Y a - c) * exp (M * (a⁻¹ - 0)))) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop a] with R hR
    exact (hprof R hR).symm
  rw [tendsto_nhds_unique hlim h3, sub_zero]
  ring

/-- Problem 13.1 and Eqs. (13.2.6)–(13.2.7), the inner region `r_s ≤ r ≤ r_f`: the first integral
`m_c c_{p,1}(T − T_s) − 4πr²λ₁dT/dr = −m_c q_v`, with `T(r_s) = T_s` and `T(r_f) = T_f`, gives
`(m_c c_{p,1}/(4πλ₁))(1/r_s − 1/r_f) = ln[1 + c_{p,1}(T_f − T_s)/q_v]` (13.S.1.15). -/
theorem inner_region_temperature {T dT : ℝ → ℝ} {m cp lam qv rs rf Ts Tf : ℝ}
    (hrs : 0 < rs) (hrf : rs ≤ rf) (hcp : 0 < cp) (hlam : 0 < lam) (hqv : 0 < qv)
    (hT : ∀ r ∈ Icc rs rf, HasDerivAt T (dT r) r)
    (hflux : ∀ r ∈ Icc rs rf, m * cp * (T r - Ts) - 4 * π * r ^ 2 * lam * dT r = -(m * qv))
    (hTs : T rs = Ts) (hTf : T rf = Tf) :
    m * cp / (4 * π * lam) * (rs⁻¹ - rf⁻¹) = Real.log (1 + cp * (Tf - Ts) / qv) := by
  have hcp0 := hcp.ne'
  have hqv0 := hqv.ne'
  have hlam0 := hlam.ne'
  have hπ := Real.pi_pos
  have hY : ∀ r ∈ Icc rs rf, HasDerivAt T (m * cp / (4 * π * lam) / r ^ 2 *
      (T r - (Ts - qv / cp))) r := by
    intro r hr
    have hr' : 0 < r := lt_of_lt_of_le hrs hr.1
    have hr0 := hr'.ne'
    refine (hT r hr).congr_deriv ?_
    have h := hflux r hr
    have hden : 4 * π * lam * r ^ 2 ≠ 0 := by positivity
    have e : m * cp / (4 * π * lam) / r ^ 2 * (T r - (Ts - qv / cp)) =
        (m * cp * (T r - Ts) + m * qv) / (4 * π * lam * r ^ 2) := by field_simp_ring
    rw [e, eq_div_iff hden]
    linear_combination -h
  have h := radial_profile hrs hrf hY
  rw [hTs, hTf, show Ts - (Ts - qv / cp) = qv / cp by ring] at h
  have hq : qv / cp ≠ 0 := div_ne_zero hqv0 hcp0
  have key : 1 + cp * (Tf - Ts) / qv = exp (m * cp / (4 * π * lam) * (rs⁻¹ - rf⁻¹)) := by
    calc 1 + cp * (Tf - Ts) / qv = (Tf - (Ts - qv / cp)) / (qv / cp) := by field_simp_ring
      _ = exp (m * cp / (4 * π * lam) * (rs⁻¹ - rf⁻¹)) := by
        rw [h]
        exact mul_div_cancel_left₀ _ hq
  rw [key, Real.log_exp]

/-- Problem 13.1 and Eq. (13.2.6), the outer region `r ≥ r_f`: the first integral
`m_cY_O − 4πr²(ρD)₂dY_O/dr = −σ_Om_c`, with `Y_O(r_f) = 0` and `Y_O → Y_{O,∞}`, gives
`m_c/(4π(ρD)₂r_f) = ln(1 + Y_{O,∞}/σ_O)` (13.S.1.16). -/
theorem outer_region_oxidizer {Y dY : ℝ → ℝ} {m ρD σ rf Yinf : ℝ} (hrf : 0 < rf)
    (hρD : 0 < ρD) (hσ : 0 < σ) (hY : ∀ r, rf ≤ r → HasDerivAt Y (dY r) r)
    (hflux : ∀ r, rf ≤ r → m * Y r - 4 * π * r ^ 2 * ρD * dY r = -(σ * m))
    (hYf : Y rf = 0) (hlim : Tendsto Y atTop (𝓝 Yinf)) :
    m / (4 * π * ρD) * rf⁻¹ = Real.log (1 + Yinf / σ) := by
  have hσ0 := hσ.ne'
  have hρD0 := hρD.ne'
  have hπ := Real.pi_pos
  have hY' : ∀ r, rf ≤ r → HasDerivAt Y (m / (4 * π * ρD) / r ^ 2 * (Y r - -σ)) r := by
    intro r hr
    have hr' : 0 < r := lt_of_lt_of_le hrf hr
    have hr0 := hr'.ne'
    refine (hY r hr).congr_deriv ?_
    have h := hflux r hr
    have hden : 4 * π * ρD * r ^ 2 ≠ 0 := by positivity
    have e : m / (4 * π * ρD) / r ^ 2 * (Y r - -σ) = (m * Y r + σ * m) / (4 * π * ρD * r ^ 2) := by
      field_simp_ring
    rw [e, eq_div_iff hden]
    linear_combination -h
  have h := radial_profile_limit hrf hY' hlim
  rw [hYf] at h
  have hs : (0 : ℝ) - -σ ≠ 0 := by rw [zero_sub, neg_neg]; exact hσ0
  have key : 1 + Yinf / σ = exp (m / (4 * π * ρD) * rf⁻¹) := by
    calc 1 + Yinf / σ = (Yinf - -σ) / (0 - -σ) := by field_simp_ring
      _ = exp (m / (4 * π * ρD) * rf⁻¹) := by
        rw [h]
        exact mul_div_cancel_left₀ _ hs
  rw [key, Real.log_exp]

/-- Problem 13.1 and Eq. (13.2.8), the outer region `r ≥ r_f`: the first integral
`m_c c_{p,2}(T − T_s) − 4πr²λ₂dT/dr = −m_c[(q_v − q_c) − (c_{p,1} − c_{p,2})T_s]`, with
`T(r_f) = T_f` and `T → T_∞`, gives
`(m_c c_{p,2}/(4πλ₂))/r_f = ln[1 + c_{p,2}(T_f − T_∞)/(q_c − q_v + c_{p,1}T_s − c_{p,2}T_f)]`
(13.S.1.17). -/
theorem outer_region_temperature {T dT : ℝ → ℝ} {m cp1 cp2 lam qv qc rf Ts Tf Tinf : ℝ}
    (hrf : 0 < rf) (hcp : 0 < cp2) (hlam : 0 < lam)
    (hT : ∀ r, rf ≤ r → HasDerivAt T (dT r) r)
    (hflux : ∀ r, rf ≤ r → m * cp2 * (T r - Ts) - 4 * π * r ^ 2 * lam * dT r =
      -(m * ((qv - qc) - (cp1 - cp2) * Ts)))
    (hTf : T rf = Tf) (hlim : Tendsto T atTop (𝓝 Tinf))
    (hD : qc - qv + cp1 * Ts - cp2 * Tf ≠ 0) :
    m * cp2 / (4 * π * lam) * rf⁻¹ =
      Real.log (1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf)) := by
  have hcp0 := hcp.ne'
  have hlam0 := hlam.ne'
  have hπ := Real.pi_pos
  have hT' : ∀ r, rf ≤ r → HasDerivAt T (m * cp2 / (4 * π * lam) / r ^ 2 *
      (T r - (qc - qv + cp1 * Ts) / cp2)) r := by
    intro r hr
    have hr' : 0 < r := lt_of_lt_of_le hrf hr
    have hr0 := hr'.ne'
    refine (hT r hr).congr_deriv ?_
    have h := hflux r hr
    have hden : 4 * π * lam * r ^ 2 ≠ 0 := by positivity
    have e : m * cp2 / (4 * π * lam) / r ^ 2 * (T r - (qc - qv + cp1 * Ts) / cp2) =
        (m * cp2 * T r - m * (qc - qv + cp1 * Ts)) / (4 * π * lam * r ^ 2) := by
      field_simp_ring
    rw [e, eq_div_iff hden]
    linear_combination -h
  have h := radial_profile_limit hrf hT' hlim
  rw [hTf] at h
  have hX : (cp2 * Tf - (qc - qv + cp1 * Ts)) * exp (m * cp2 / (4 * π * lam) * rf⁻¹)
      = cp2 * Tinf - (qc - qv + cp1 * Ts) := by
    linear_combination (-cp2) * h
      + (-(qc - qv + cp1 * Ts) * (1 - exp (m * cp2 / (4 * π * lam) * rf⁻¹)))
        * mul_inv_cancel₀ hcp0
  have key : 1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf) =
      exp (m * cp2 / (4 * π * lam) * rf⁻¹) := by
    linear_combination (qc - qv + cp1 * Ts - cp2 * Tf)⁻¹ * hX
      + (exp (m * cp2 / (4 * π * lam) * rf⁻¹) - 1) * mul_inv_cancel₀ hD
  rw [key, Real.log_exp]

/-- Eqs. (13.2.6)–(13.2.8), combining the three regions (Problem 13.1). Write `k₁ = λ₁/c_{p,1}`,
`k₂ = λ₂/c_{p,2}`, `Ỹ = Y_{O,∞}/σ_O`, and `L_T = ln[1 + c_{p,1}(T_f − T_s)/q_v]`. Then
`m_c/(4πr_s) = k₁L_T + (ρD)₂ln(1 + Ỹ)` (13.2.6),
`r̃_f = 1 + k₁L_T/((ρD)₂ln(1 + Ỹ))` (13.2.7), and, with `1/Le₂ = (ρD)₂/k₂`,
`q_c = (c_{p,2}T_f − c_{p,1}T_s + q_v) + c_{p,2}(T_f − T_∞)/[(1 + Ỹ)^{1/Le₂} − 1]` (13.2.8). -/
theorem variable_property_droplet {m rs rf k1 k2 ρD2 Y LT cp1 cp2 qv qc Ts Tf Tinf : ℝ}
    (hrs : 0 < rs) (hrf : 0 < rf) (hk1 : 0 < k1) (hk2 : 0 < k2) (hρD : 0 < ρD2) (hY : 0 < Y)
    (hin : m / (4 * π * k1) * (rs⁻¹ - rf⁻¹) = LT)
    (hout : m / (4 * π * ρD2) * rf⁻¹ = Real.log (1 + Y))
    (hT : m / (4 * π * k2) * rf⁻¹ =
      Real.log (1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf)))
    (hpos : 0 < 1 + cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf))
    (hD : qc - qv + cp1 * Ts - cp2 * Tf ≠ 0) :
    m / (4 * π * rs) = k1 * LT + ρD2 * Real.log (1 + Y) ∧
      rf / rs = 1 + k1 * LT / (ρD2 * Real.log (1 + Y)) ∧
      qc = (cp2 * Tf - cp1 * Ts + qv) + cp2 * (Tf - Tinf) / ((1 + Y) ^ (ρD2 / k2) - 1) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hk1' := hk1.ne'
  have hk2' := hk2.ne'
  have hρD' := hρD.ne'
  have hrs' := hrs.ne'
  have hrf' := hrf.ne'
  have hL : 0 < Real.log (1 + Y) := Real.log_pos (by linarith)
  have h1 : m / (4 * π) * (rs⁻¹ - rf⁻¹) = k1 * LT := by
    rw [← hin]
    field_simp_ring
  have h2 : m / (4 * π) * rf⁻¹ = ρD2 * Real.log (1 + Y) := by
    rw [← hout]
    field_simp_ring
  have hm : m ≠ 0 := by
    intro h0
    have h00 : m / (4 * π) * rf⁻¹ = 0 := by
      rw [h0]
      ring
    rw [h00] at h2
    linarith [mul_pos hρD hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← h2]
    field_simp_ring
  · rw [← h1, ← h2]
    field_simp_ring
  · set X := cp2 * (Tf - Tinf) / (qc - qv + cp1 * Ts - cp2 * Tf) with hXdef
    have h3 : Real.log (1 + X) = ρD2 / k2 * Real.log (1 + Y) := by
      rw [← hT, ← hout]
      field_simp_ring
    have hX : 1 + X = (1 + Y) ^ (ρD2 / k2) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm, ← h3, Real.exp_log hpos]
    have hXpos : 0 < X := by
      have h4 := Real.one_lt_rpow (show (1 : ℝ) < 1 + Y by linarith) (div_pos hρD hk2)
      linarith
    have e : cp2 * (Tf - Tinf) / X = qc - qv + cp1 * Ts - cp2 * Tf := by
      rw [div_eq_iff hXpos.ne', hXdef]
      field_simp_ring
    rw [← hX, show (1 : ℝ) + X - 1 = X by ring, e]
    ring

/-- After Eq. (13.2.8): for small `Ỹ_{O,∞}`, `(1 + Ỹ_{O,∞})^{1/Le₂} − 1 ≈ Ỹ_{O,∞}/Le₂`, since the
derivative of `Y ↦ (1 + Y)^{1/Le}` at `Y = 0` is `1/Le`. -/
theorem lewis_power_linearization (Le : ℝ) :
    HasDerivAt (fun Y : ℝ => (1 + Y) ^ (1 / Le)) (1 / Le) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := 1 / Le)
    (Or.inl (by norm_num))
  simpa using h

/-! ### Sections 13.2.4–13.2.5: transient and convective effects -/

/-- Eqs. (13.2.11)–(13.2.12): equating the diffusion time `r_∞²/D_g` with the surface regression
time `r_s²/K`, and using `K/D_g = ρ_g/ρ_ℓ`, gives `r_∞/r_s = (ρ_ℓ/ρ_g)^{1/2}`, about 30 at
atmospheric pressure. -/
theorem quasi_steady_radius {rinf rs Dg K ρg ρl : ℝ} (hrinf : 0 < rinf) (hrs : 0 < rs)
    (hDg : 0 < Dg) (hK : 0 < K) (hρg : 0 < ρg) (hρl : 0 < ρl)
    (htime : rinf ^ 2 / Dg = rs ^ 2 / K) (hratio : K / Dg = ρg / ρl) :
    rinf / rs = Real.sqrt (ρl / ρg) := by
  refine eq_sqrt_of_sq_eq (by positivity) ?_
  rw [div_eq_div_iff hDg.ne' hK.ne'] at htime
  rw [div_eq_div_iff hDg.ne' hρl.ne'] at hratio
  rw [div_pow, div_eq_div_iff (by positivity) hρg.ne']
  apply mul_left_cancel₀ hK.ne'
  linear_combination ρg * htime - rs ^ 2 * hratio

/-- Eq. (13.2.13), the limits of the forced-convection correlation. With `q = Pr^{1/3}`, the
correction `C(Re) = aRe^{1/2}q/(1 + b/(Re q⁴))^{1/2}` (`a = 0.276`, `b = 1.232`) satisfies
`C/Re → aq³/b^{1/2}` as `Re → 0` (proportional to `Re Pr`, the Stokes-flow limit) and
`C/Re^{1/2} → aq` as `Re → ∞` (proportional to `Re^{1/2}Pr^{1/3}`, the boundary-layer limit). -/
theorem forced_convection_limits {a b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    Tendsto (fun Re : ℝ => a * Real.sqrt Re * q / Real.sqrt (1 + b / (Re * q ^ 4)) / Re)
        (𝓝[>] 0) (𝓝 (a * q ^ 3 / Real.sqrt b)) ∧
      Tendsto (fun Re : ℝ => a * Real.sqrt Re * q / Real.sqrt (1 + b / (Re * q ^ 4)) /
        Real.sqrt Re) atTop (𝓝 (a * q)) := by
  have hq4 : 0 < q ^ 4 := by positivity
  have hq0 := hq.ne'
  constructor
  · have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    have hsb0 := hsb.ne'
    have hden : Real.sqrt (0 + b / q ^ 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have h1 : Tendsto (fun Re : ℝ => a * q / Real.sqrt (Re + b / q ^ 4)) (𝓝[>] 0)
        (𝓝 (a * q / Real.sqrt (0 + b / q ^ 4))) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)) hden
    have hval : a * q / Real.sqrt (0 + b / q ^ 4) = a * q ^ 3 / Real.sqrt b := by
      have hsq : Real.sqrt (q ^ 4) = q ^ 2 := by
        rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      rw [zero_add, Real.sqrt_div hb.le, hsq]
      field_simp_ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Re hRe
    have hRe' : 0 < Re := hRe
    have hs1 : 0 < Real.sqrt Re := Real.sqrt_pos.2 hRe'
    have hS1 : 0 < Real.sqrt (1 + b / (Re * q ^ 4)) := Real.sqrt_pos.2 (by positivity)
    have hRe2 : Real.sqrt Re ^ 2 = Re := Real.sq_sqrt hRe'.le
    have hmul : Real.sqrt (Re + b / q ^ 4) = Real.sqrt (1 + b / (Re * q ^ 4)) * Real.sqrt Re := by
      have hRe0 := hRe'.ne'
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp_ring
    rw [hmul, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(a * q * Real.sqrt (1 + b / (Re * q ^ 4)))) * hRe2
  · have h0 : Tendsto (fun Re : ℝ => b / (Re * q ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hq4)
    have h1 : Tendsto (fun Re : ℝ => a * q / Real.sqrt (1 + b / (Re * q ^ 4))) atTop
        (𝓝 (a * q / Real.sqrt (1 + 0))) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.add h0)) (by simp)
    rw [add_zero, Real.sqrt_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with Re hRe
    have hs1 : 0 < Real.sqrt Re := Real.sqrt_pos.2 hRe
    have hS1 : 0 < Real.sqrt (1 + b / (Re * q ^ 4)) := Real.sqrt_pos.2 (by positivity)
    have hs1' := hs1.ne'
    have hS1' := hS1.ne'
    field_simp_ring

/-- Eq. (13.2.14), parts a and b: the low- and high-Grashof correlations `1 + 0.52Gr^{1/2}` and
`1 + 0.85Gr^{1/4}` agree exactly where `g = Gr^{1/4} = 0.85/0.52 = 85/52`, that is, at
`Gr = (85/52)⁴ ≈ 7.1`, between the ranges `Gr < O(1)` and `Gr > O(10)` that they describe. -/
theorem grashof_crossover {g : ℝ} (hg : 0 < g) :
    (1 + 13 / 25 * g ^ 2 = 1 + 17 / 20 * g ↔ g = 85 / 52) ∧
      1 < (85 / 52 : ℝ) ^ 4 ∧ (85 / 52 : ℝ) ^ 4 < 10 := by
  refine ⟨⟨fun h => ?_, fun h => by subst h; norm_num⟩, by norm_num, by norm_num⟩
  have h' : g * (13 / 25 * g - 17 / 20) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h0 | h0
  · linarith
  · linarith

/-! ### Section 13.2.6: droplet interaction -/

/-- Eqs. (13.2.15)–(13.2.19), interaction through a velocity potential, in any normed space of
positions. Let `ρv = ∇φ`, so that continuity (13.2.15) is Laplace's equation (13.2.18), and let
`β = c₁ + c₂exp(φ/k)` with `k = λ/c_p`. Then the coupling-function flux `ρvβ − k∇β` equals `c₁ρv`,
whose divergence `c₁∇²φ` vanishes, so `β` satisfies (13.2.16). Gradients are written as derivative
functionals: `φ'` is the derivative of `φ` at `x`. -/
theorem potential_coupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x : E} {k c1 c2 : ℝ} (hk : k ≠ 0)
    (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (fun y => c1 + c2 * exp (k⁻¹ * φ y)) ((c2 * exp (k⁻¹ * φ x) * k⁻¹) • φ') x ∧
      (c1 + c2 * exp (k⁻¹ * φ x)) • φ' - k • ((c2 * exp (k⁻¹ * φ x) * k⁻¹) • φ') = c1 • φ' := by
  constructor
  · have h := ((hφ.const_mul k⁻¹).exp.const_mul c2).const_add c1
    exact h.congr_fderiv (by rw [smul_smul, smul_smul])
  · have e2 : c1 + c2 * exp (k⁻¹ * φ x) - k * (c2 * exp (k⁻¹ * φ x) * k⁻¹) = c1 := by
      field_simp_ring
    rw [smul_smul, ← sub_smul, e2]

/-! ### Section 13.2.8: droplet ignition and extinction -/

/-- Eqs. (13.2.20)–(13.2.21): with `ξ = 1 − e^{−m̃/r̃}`, a profile `T(r̃) = Θ(ξ(r̃))` has
`dξ/dr̃ = −(m̃/r̃²)e^{−m̃/r̃}`, `r̃²dT/dr̃ = −m̃e^{−m̃/r̃}Θ′`, and the spherical convective–diffusive
operator becomes `(m̃/r̃²)T′ − (1/r̃²)(r̃²T′)′ = −(m̃²/r̃⁴)(1 − ξ)²Θ″`. -/
theorem droplet_xi_operator {Θ Θ1 Θ2 : ℝ → ℝ} {m r : ℝ} (hr : r ≠ 0)
    (hΘ : HasDerivAt Θ (Θ1 (1 - exp (-m / r))) (1 - exp (-m / r)))
    (hΘ1 : HasDerivAt Θ1 (Θ2 (1 - exp (-m / r))) (1 - exp (-m / r))) :
    HasDerivAt (fun r => 1 - exp (-m / r)) (-(m / r ^ 2 * exp (-m / r))) r ∧
      HasDerivAt (fun r => Θ (1 - exp (-m / r)))
        (-(m / r ^ 2 * exp (-m / r)) * Θ1 (1 - exp (-m / r))) r ∧
      r ^ 2 * (-(m / r ^ 2 * exp (-m / r)) * Θ1 (1 - exp (-m / r))) =
        -(m * exp (-m / r) * Θ1 (1 - exp (-m / r))) ∧
      HasDerivAt (fun r => -(m * exp (-m / r) * Θ1 (1 - exp (-m / r))))
        (m ^ 2 / r ^ 2 * exp (-m / r) *
          (exp (-m / r) * Θ2 (1 - exp (-m / r)) - Θ1 (1 - exp (-m / r)))) r ∧
      m / r ^ 2 * (-(m / r ^ 2 * exp (-m / r)) * Θ1 (1 - exp (-m / r))) -
          m ^ 2 / r ^ 2 * exp (-m / r) *
            (exp (-m / r) * Θ2 (1 - exp (-m / r)) - Θ1 (1 - exp (-m / r))) / r ^ 2 =
        -(m ^ 2 / r ^ 4) * (1 - (1 - exp (-m / r))) ^ 2 * Θ2 (1 - exp (-m / r)) := by
  have h1 : HasDerivAt (fun r => -m / r) (m / r ^ 2) r :=
    ((hasDerivAt_const r (-m)).div (hasDerivAt_id' r) hr).congr_deriv (by ring)
  have hE : HasDerivAt (fun r => exp (-m / r)) (exp (-m / r) * (m / r ^ 2)) r := h1.exp
  have hξ : HasDerivAt (fun r => 1 - exp (-m / r)) (-(m / r ^ 2 * exp (-m / r))) r :=
    (hE.const_sub 1).congr_deriv (by ring)
  have hT : HasDerivAt (fun r => Θ (1 - exp (-m / r)))
      (Θ1 (1 - exp (-m / r)) * -(m / r ^ 2 * exp (-m / r))) r := hΘ.comp r hξ
  have hc : HasDerivAt (fun r => Θ1 (1 - exp (-m / r)))
      (Θ2 (1 - exp (-m / r)) * -(m / r ^ 2 * exp (-m / r))) r := hΘ1.comp r hξ
  refine ⟨hξ, hT.congr_deriv (by ring), by field_simp_ring, ?_, by ring⟩
  exact (((hE.const_mul m).mul hc).neg).congr_deriv (by ring)

/-- Eq. (13.2.22): since `1 − ξ = e^{−m̃/r̃}`, `ln(1 − ξ) = −m̃/r̃` and `m̃²/r̃⁴ = [ln(1 − ξ)]⁴/m̃²`, so
`−(m̃²/r̃⁴)(1 − ξ)²d²T/dξ² = Da·W` becomes
`d²T/dξ² = −Da m̃²W/((1 − ξ)²[ln(1 − ξ)]⁴)`, with `W = Ỹ_OỸ_Fe^{−T̃_a/T̃}`. -/
theorem droplet_xi_reaction {m r ξ Θ2 Da W : ℝ} (hm : m ≠ 0) (hr : r ≠ 0)
    (hξ : 1 - ξ = exp (-m / r)) (h : -(m ^ 2 / r ^ 4) * (1 - ξ) ^ 2 * Θ2 = Da * W) :
    Θ2 = -(Da * m ^ 2 / ((1 - ξ) ^ 2 * Real.log (1 - ξ) ^ 4)) * W := by
  have hl : Real.log (1 - ξ) = -m / r := by rw [hξ, Real.log_exp]
  have hE : 1 - ξ ≠ 0 := by
    rw [hξ]
    exact (Real.exp_pos _).ne'
  rw [hl]
  have hD : (1 - ξ) ^ 2 * (-m / r) ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hE) (pow_ne_zero 4 (div_ne_zero (neg_ne_zero.mpr hm) hr))
  rw [show -(Da * m ^ 2 / ((1 - ξ) ^ 2 * (-m / r) ^ 4)) * W
      = -(Da * m ^ 2 * W) / ((1 - ξ) ^ 2 * (-m / r) ^ 4) by ring, eq_div_iff hD]
  linear_combination (-m ^ 2) * h

/-- Eqs. (13.2.23)–(13.2.24): the droplet coupling functions of Chapter 6,
`T̃ + Ỹ_O = (T̃_s − q̃_v) + (T̃_∞ − T̃_s + q̃_v + Ỹ_{O,∞})e^{−m̃/r̃}` and
`T̃ + Ỹ_F = (1 + T̃_s − q̃_v) + (T̃_∞ − 1 − T̃_s + q̃_v)e^{−m̃/r̃}`, are linear in `ξ = 1 − e^{−m̃/r̃}`:
`T̃ + Ỹ_O = Ỹ_{O,∞}(1 − ξ) − β_vξ + T̃_∞` and `T̃ + Ỹ_F = (1 − β_v)ξ + T̃_∞`, with
`β_v = (T̃_∞ − T̃_s) + q̃_v`. Here `E = e^{−m̃/r̃} = 1 − ξ`. -/
theorem droplet_xi_coupling (Ts qv Tinf YOinf E : ℝ) :
    (Ts - qv) + (Tinf - Ts + qv + YOinf) * E =
        YOinf * (1 - (1 - E)) - ((Tinf - Ts) + qv) * (1 - E) + Tinf ∧
      (1 + Ts - qv) + (Tinf - 1 - Ts + qv) * E = (1 - ((Tinf - Ts) + qv)) * (1 - E) + Tinf := by
  constructor <;> ring

/-- Eq. (13.2.27): at the surface, `r̃²dT̃/dr̃ = m̃q̃_v` and `dξ/dr̃ = −m̃e^{−m̃}`, so
`dT̃/dξ = −q̃_ve^{m̃}` at `ξ = ξ_s`. Here `G` is `dT̃/dξ` at `ξ_s`. -/
theorem droplet_xi_surface_gradient {m qv G : ℝ} (hm : m ≠ 0)
    (h : G * (-m * exp (-m)) = m * qv) : G = -(qv * exp m) := by
  have he : exp (-m) * exp m = 1 := by
    rw [← Real.exp_add]
    simp
  have key : m * (G + qv * exp m) = 0 := by
    linear_combination (-exp m) * h - (m * G) * he
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 hm
  · linarith

/-- Eq. (13.2.32): the reduced ignition Damköhler number
`Δ_I(β_v) = 0.5[4/(e(1 − β_v))]⁴ − 0.6[4/(e(1 − β_v))]²` grows without bound as `β_v → 1⁻`, so
ignition is not possible there. -/
theorem ignition_damkohler_blowup :
    Tendsto (fun bv : ℝ => 1 / 2 * (4 / (exp 1 * (1 - bv))) ^ 4 -
      3 / 5 * (4 / (exp 1 * (1 - bv))) ^ 2) (𝓝[<] 1) atTop := by
  have he : 0 < exp 1 := Real.exp_pos 1
  have h1 : Tendsto (fun bv : ℝ => exp 1 * (1 - bv)) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun bv : ℝ => exp 1 * (1 - bv)) (𝓝 1) (𝓝 (exp 1 * (1 - 1))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
      rw [sub_self, mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with bv hbv
      have hb : bv < 1 := hbv
      exact mul_pos he (by linarith)
  have hx : Tendsto (fun bv : ℝ => 4 / (exp 1 * (1 - bv))) (𝓝[<] 1) atTop := by
    have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    refine h2.congr (fun bv => ?_)
    show 4 * (exp 1 * (1 - bv))⁻¹ = 4 / (exp 1 * (1 - bv))
    rw [div_eq_mul_inv]
  have hp : Tendsto (fun x : ℝ => 1 / 2 * x ^ 4 - 3 / 5 * x ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hx2 : 4 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)]
  exact hp.comp hx

/-- After Eq. (13.2.32): `β_v > 1` exactly when `c_p(T_∞ − T_s) > q_c − q_v`, that is, when the
ambient temperature exceeds the adiabatic flame temperature `T_s + (q_c − q_v)/c_p` (the book's
superadiabatic case, in which ignition is irrelevant). -/
theorem superadiabatic_iff {cp Tinf Ts qv qc : ℝ} (hqc : 0 < qc) :
    1 < cp * (Tinf - Ts) / qc + qv / qc ↔ qc - qv < cp * (Tinf - Ts) := by
  rw [← add_div, one_lt_div hqc]
  constructor <;> intro h <;> linarith

/-- Eq. (13.2.34): in the coordinate `ξ`, the temperature slopes on the two sides of the flame are
`g = 1 − β_v` (oxidizer side, from (13.2.24) with `Ỹ_F = 0`) and `G = −(Ỹ_{O,∞} + β_v)` (fuel side,
from (13.2.23) with `Ỹ_O = 0`). Their difference is `1 + Ỹ_{O,∞}`, and the asymmetry parameter
`γ = −(g + G)/(g − G)` of Section 9.3.4 is `γ = 1 − 2(1 − β_v)/(1 + Ỹ_{O,∞})`. -/
theorem droplet_extinction_gamma {bv Y : ℝ} (hY : 1 + Y ≠ 0) :
    (1 - bv) - -(Y + bv) = 1 + Y ∧
      -((1 - bv) + -(Y + bv)) / ((1 - bv) - -(Y + bv)) = 1 - 2 * (1 - bv) / (1 + Y) := by
  have h1 : (1 - bv) - -(Y + bv) = 1 + Y := by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp_ring

/-! ### Section 13.3: multicomponent and slurry droplets -/

/-- Eq. (13.3.1), one fuel vapor: in the inner region species `i` carries the flux `ε_im̃`, so
`dY_i/dr̃ = (m̃/r̃²)(Y_i − ε_i)`; with `Y_i(r̃_f) = 0` this gives `ε_i(E − 1) = Y_{i,s}E`, with the same
`E = e^{m̃(1 − 1/r̃_f)}` for every species. -/
theorem fuel_fraction_profile {Y : ℝ → ℝ} {m ε rf : ℝ} (hrf : 1 ≤ rf)
    (hY : ∀ r ∈ Icc 1 rf, HasDerivAt Y (m / r ^ 2 * (Y r - ε)) r) (hf : Y rf = 0) :
    ε * (exp (m * (1 - rf⁻¹)) - 1) = Y 1 * exp (m * (1 - rf⁻¹)) := by
  have h := sphere_profile hrf hY
  rw [hf] at h
  linear_combination h

/-- Eq. (13.3.1): if every fuel species satisfies `ε_i(E − 1) = Y_{i,s}E` with a common `E`
(`fuel_fraction_profile`), and the fractional burning rates sum to one, then
`ε_i = Y_{i,s}/Σ_jY_{j,s}`. -/
theorem fractional_burning_rate {ι : Type*} (s : Finset ι) {ε Ys : ι → ℝ} {E : ℝ}
    (h : ∀ i ∈ s, ε i * (E - 1) = Ys i * E) (hsum : ∑ i ∈ s, ε i = 1)
    (hY : ∑ i ∈ s, Ys i ≠ 0) :
    ∀ i ∈ s, ε i = Ys i / ∑ j ∈ s, Ys j := by
  have htot : E - 1 = (∑ j ∈ s, Ys j) * E := by
    have h2 : ∑ i ∈ s, ε i * (E - 1) = ∑ i ∈ s, Ys i * E := Finset.sum_congr rfl h
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul] at h2
    exact h2
  have hE0 : E ≠ 0 := by
    intro h0
    rw [h0] at htot
    simp at htot
  intro i hi
  rw [eq_div_iff hY]
  have hi' := h i hi
  apply mul_right_cancel₀ hE0
  linear_combination hi' - ε i * htot

/-- Eq. (13.3.5) summed over the liquid components: since `Σ_iY_{ℓ,i} = 1`, so that
`Σ_i∂Y_{ℓ,i}/∂r = 0`, the component gasification rates add up to the total, `Σ_im_{v,i} = m_v`.
Here `A = 4πr_s²ρ_ℓD_ℓ`. -/
theorem liquid_flux_sum {ι : Type*} (s : Finset ι) {Y dY mvi : ι → ℝ} {mv A : ℝ}
    (h : ∀ i ∈ s, mv * Y i - A * dY i = mvi i) (hY : ∑ i ∈ s, Y i = 1)
    (hdY : ∑ i ∈ s, dY i = 0) :
    ∑ i ∈ s, mvi i = mv := by
  rw [← Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hY,
    hdY]
  ring

/-- The gasification Péclet numbers `Pe_h = K/α_{h,ℓ}` (Section 13.2.1) and `Pe_m = K/D_ℓ`
(Section 13.3.1) are related by `Pe_m/Pe_h = (K/D_ℓ)/(K/α_{h,ℓ}) = α_{h,ℓ}/D_ℓ = Le_ℓ`. -/
theorem peclet_ratio {K α D : ℝ} (hK : K ≠ 0) (hD : D ≠ 0) :
    K / D / (K / α) = α / D := by
  field_simp_ring

/-- Section 13.3.4: heat `Q` (per unit mass gasified) supplied to the liquid lowers the effective
latent heat, giving `B = h/(q_v − Q)`, while the same heat supplied to the gas gives
`B = (h + Q)/q_v`. For `0 < Q < q_v`, the liquid-side addition gives the larger transfer number
exactly when `h + Q > q_v`, that is, whenever the gas-side `B` exceeds one. -/
theorem liquid_heat_addition {h qv Q : ℝ} (hqv : 0 < qv) (hQ : 0 < Q) (hQv : Q < qv) :
    (h + Q) / qv < h / (qv - Q) ↔ qv < h + Q := by
  have h1 : 0 < qv - Q := by linarith
  rw [div_lt_div_iff₀ hqv h1]
  constructor
  · intro hlt
    nlinarith
  · intro hlt
    nlinarith

/-- Section 13.3.4: as the heat supplied to the liquid approaches the latent heat, the transfer
number `h/(q_v − Q)` grows without bound. -/
theorem liquid_heat_limit {h qv : ℝ} (hh : 0 < h) :
    Tendsto (fun Q : ℝ => h / (qv - Q)) (𝓝[<] qv) atTop := by
  have h1 : Tendsto (fun Q : ℝ => qv - Q) (𝓝[<] qv) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun Q : ℝ => qv - Q) (𝓝 qv) (𝓝 (qv - qv)) :=
        (continuous_const.sub continuous_id).tendsto qv
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Q hQ
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hQ))
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hh
  refine h2.congr (fun Q => ?_)
  show h * (qv - Q)⁻¹ = h / (qv - Q)
  rw [div_eq_mul_inv]

/-- Section 13.3.3 and Problem 13.3, the d³-law: once the shell of outer radius `R_s` is rigid, the
slurry droplet gasifies at the constant rate `2πρ_ℓR_sK_c` of a droplet of radius `R_s`, and this
liquid is replaced by the vapor bubble, `(4π/3)ρ_ℓd(r_g³)/dt`. Hence `d(r_g³)/dt = (3/2)R_sK_c` and
`r_g³(t) = r_g³(0) + (3/2)R_sK_ct`. -/
theorem slurry_d3_law {rg drg : ℝ → ℝ} {ρl Rs Kc t : ℝ} (hρl : 0 < ρl) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt rg (drg s) s)
    (hmass : ∀ s ∈ Icc 0 t, 4 / 3 * π * ρl * (3 * rg s ^ 2 * drg s) = 2 * π * ρl * Rs * Kc) :
    rg t ^ 3 = rg 0 ^ 3 + 3 / 2 * Rs * Kc * t := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => rg s ^ 3) (3 / 2 * Rs * Kc) s := by
    intro s hs
    have h3 : HasDerivAt (fun s => rg s ^ 3) (3 * rg s ^ 2 * drg s) s := by
      simpa using (hr s hs).pow 3
    refine h3.congr_deriv ?_
    have hm := hmass s hs
    have hπ := Real.pi_pos
    have hc : 0 < 4 / 3 * π * ρl := by positivity
    apply mul_left_cancel₀ hc.ne'
    linear_combination hm
  have h : rg t ^ 3 = rg 0 ^ 3 + 3 / 2 * Rs * Kc * (t - 0) := linear_ode_unique_zero ht hd
  rw [h]
  ring

/-! ### Section 13.4: carbon particle combustion -/

/-- Eqs. (13.4.10)–(13.4.13): the coordinate `ξ = (e^{−m̃/r̃} − e^{−m̃})/(1 − e^{−m̃})`, a solution of
`L̃(ξ) = 0`, vanishes at the surface, tends to one far away, and has surface slope
`dξ/dr̃(1) = m̃e^{−m̃}/(1 − e^{−m̃}) = m̃/β` with `β = e^{m̃} − 1`. -/
theorem carbon_xi {m : ℝ} (hm : 0 < m) :
    (exp (-m / 1) - exp (-m)) / (1 - exp (-m)) = 0 ∧
      Tendsto (fun r : ℝ => (exp (-m / r) - exp (-m)) / (1 - exp (-m))) atTop (𝓝 1) ∧
      (∀ r, r ≠ 0 → HasDerivAt (fun r => (exp (-m / r) - exp (-m)) / (1 - exp (-m)))
        (exp (-m / r) * (m / r ^ 2) / (1 - exp (-m))) r) ∧
      exp (-m) * m / (1 - exp (-m)) * (exp m - 1) = m := by
  have hlt : exp (-m) < 1 := LawCP.exp_lt_one_of_lt_zero (by linarith)
  have hne : 1 - exp (-m) ≠ 0 := (sub_pos.mpr hlt).ne'
  refine ⟨by rw [div_one, sub_self, zero_div], ?_, ?_, ?_⟩
  · have h0 : Tendsto (fun r : ℝ => -m / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun r : ℝ => (exp (-m / r) - exp (-m)) / (1 - exp (-m))) atTop
        (𝓝 ((exp 0 - exp (-m)) / (1 - exp (-m)))) :=
      (((Real.continuous_exp.tendsto 0).comp h0).sub_const _).div_const _
    rwa [Real.exp_zero, div_self hne] at h1
  · intro r hr
    have h1 : HasDerivAt (fun r => -m / r) (m / r ^ 2) r :=
      ((hasDerivAt_const r (-m)).div (hasDerivAt_id' r) hr).congr_deriv (by ring)
    exact (h1.exp.sub_const _).div_const _
  · have he : exp (-m) * exp m = 1 := by
      rw [← Real.exp_add]
      simp
    rw [div_mul_eq_mul_div, div_eq_iff hne]
    linear_combination m * he

/-- Eqs. (13.4.5)–(13.4.11): a coupling function `a + bξ` has far value `a + b` and surface flux
`m̃a − b·m̃/β` (by `carbon_xi`). For `Ỹ_CO + Ỹ_CO2` the flux is `m̃_{C,1} + 2m̃_{C,2} − m̃_{C,2} = m̃`
by (13.4.5), (13.4.7), and (13.4.9), and the far value is `Ỹ_{CO2,∞}`: (13.4.10) satisfies both. For
`Ỹ_O2 + Ỹ_CO2` the flux is `−m̃` by (13.4.6)–(13.4.7) and the far value is `Ỹ_{O2,∞} + Ỹ_{CO2,∞}`:
(13.4.11) satisfies both. -/
theorem carbon_coupling {m β YCO2 YO2 : ℝ} (hβ : β ≠ 0) (h1 : 1 + β ≠ 0) :
    ((YCO2 + β) / (1 + β) + (YCO2 - 1) * β / (1 + β) = YCO2 ∧
      m * ((YCO2 + β) / (1 + β)) - (YCO2 - 1) * β / (1 + β) * (m / β) = m) ∧
    ((YO2 + YCO2 - β) / (1 + β) + (YO2 + YCO2 + 1) * β / (1 + β) = YO2 + YCO2 ∧
      m * ((YO2 + YCO2 - β) / (1 + β)) - (YO2 + YCO2 + 1) * β / (1 + β) * (m / β) = -m) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp_ring

/-- Eq. (13.4.12): `Ỹ_CO2 − T̃ = −T̃_s + (Ỹ_{CO2,∞} − T̃_∞ + T̃_s)ξ + (1 − ξ)[(Ỹ_{O2,∞} + Ỹ_{CO2,∞} −
β)/(1 + β) − Ỹ_{O2,s}]` takes the value `Ỹ_{CO2,s} − T̃_s` at the surface (`ξ = 0`), by (13.4.11)
there, and `Ỹ_{CO2,∞} − T̃_∞` far away (`ξ = 1`). -/
theorem carbon_coupling_CO2_T {Ts Tinf YCO2 YO2 β YO2s YCO2s : ℝ}
    (hs : YO2s + YCO2s = (YO2 + YCO2 - β) / (1 + β)) :
    -Ts + (YCO2 - Tinf + Ts) * 0 + (1 - 0) * ((YO2 + YCO2 - β) / (1 + β) - YO2s) = YCO2s - Ts ∧
      -Ts + (YCO2 - Tinf + Ts) * 1 + (1 - 1) * ((YO2 + YCO2 - β) / (1 + β) - YO2s) =
        YCO2 - Tinf := by
  constructor
  · rw [← hs]
    ring
  · ring

/-- Eqs. (13.4.13)–(13.4.14), the frozen limit: each species is `a + bξ` on its own. For O₂, the far
value gives `a + b = Ỹ_{O2,∞}` and the surface flux (13.4.6) with (13.4.8),
`m̃a − b·m̃/β = −k₁a`, times `β`, is `β(m̃a + k₁a) = bm̃`. Hence
`a(m̃(1 + β) + k₁β) = Ỹ_{O2,∞}m̃`, that is, `Ỹ_{O2,s} = Ỹ_{O2,∞}/(1 + β + k₁β/m̃)`; likewise for CO₂. -/
theorem carbon_frozen_surface {m β k Yinf a b : ℝ} (hfar : a + b = Yinf)
    (hflux : β * (m * a + k * a) = b * m) :
    a * (m * (1 + β) + k * β) = Yinf * m := by
  linear_combination hflux + m * hfar

/-- Eq. (13.4.14), the frozen burning rate: with the surface values of `carbon_frozen_surface` and
`m̃ = Ỹ_{O2,s}k₁ + Ỹ_{CO2,s}k₂` from (13.4.8)–(13.4.9),
`m̃ = Ỹ_{O2,∞}k₁/(1 + β + k₁β/m̃) + Ỹ_{CO2,∞}k₂/(1 + β + k₂β/m̃)`. -/
theorem carbon_frozen_rate {m β k1 k2 YO2 YCO2 aO aC : ℝ} (hm : 0 < m) (hβ : 0 ≤ β)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hO : aO * (m * (1 + β) + k1 * β) = YO2 * m) (hC : aC * (m * (1 + β) + k2 * β) = YCO2 * m)
    (hrate : m = aO * k1 + aC * k2) :
    m = YO2 / (1 + β + k1 * β / m) * k1 + YCO2 / (1 + β + k2 * β / m) * k2 := by
  have hm0 := hm.ne'
  have hd1 : 0 < m * (1 + β) + k1 * β := by positivity
  have hd2 : 0 < m * (1 + β) + k2 * β := by positivity
  have hd1' : 0 < 1 + β + k1 * β / m := by positivity
  have hd2' : 0 < 1 + β + k2 * β / m := by positivity
  have hd1'' := hd1'.ne'
  have hd2'' := hd2'.ne'
  have hd1n := hd1.ne'
  have hd2n := hd2.ne'
  have e1 : aO = YO2 / (1 + β + k1 * β / m) := by
    rw [eq_div_iff hd1'']
    linear_combination m⁻¹ * hO - (aO * (1 + β) - YO2) * mul_inv_cancel₀ hm0
  have e2 : aC = YCO2 / (1 + β + k2 * β / m) := by
    rw [eq_div_iff hd2'']
    linear_combination m⁻¹ * hC - (aC * (1 + β) - YCO2) * mul_inv_cancel₀ hm0
  rw [← e1, ← e2]
  exact hrate

/-- Eq. (13.4.16) and the flame location behind (13.4.17), the detached flame: at the flame
`Ỹ_O2 = Ỹ_CO = 0`, so (13.4.10) and (13.4.11) give the same `Ỹ_CO2`, which fixes
`ξ_f = (2β − Ỹ_{O2,∞})/((2 + Ỹ_{O2,∞})β)`. -/
theorem carbon_detached_flame {β YO2 YCO2 ξ : ℝ} (h1 : 1 + β ≠ 0) (hβ : β ≠ 0)
    (h2 : 2 + YO2 ≠ 0)
    (heq : ((YCO2 + β) + (YCO2 - 1) * β * ξ) / (1 + β) =
      ((YO2 + YCO2 - β) + (YO2 + YCO2 + 1) * β * ξ) / (1 + β)) :
    ξ = (2 * β - YO2) / ((2 + YO2) * β) := by
  rw [div_left_inj' h1] at heq
  rw [eq_div_iff (mul_ne_zero h2 hβ)]
  linear_combination -heq

/-- Eq. (13.4.17), the detached-flame temperature: subtracting (13.4.12) (with `Ỹ_{O2,s} = 0`) from
(13.4.10) at `ξ_f` gives `T̃_f = T̃_s + (Ỹ_{O2,∞} + T̃_∞ − T̃_s)ξ_f`, with `ξ_f` from
`carbon_detached_flame`. -/
theorem carbon_detached_temperature {Ts Tinf YO2 YCO2 β ξ Tf : ℝ} (h1 : 1 + β ≠ 0)
    (hξ : ξ * ((2 + YO2) * β) = 2 * β - YO2)
    (hTf : Tf = ((YCO2 + β) + (YCO2 - 1) * β * ξ) / (1 + β) -
      (-Ts + (YCO2 - Tinf + Ts) * ξ + (1 - ξ) * ((YO2 + YCO2 - β) / (1 + β) - 0))) :
    Tf = Ts + (YO2 + Tinf - Ts) * ξ := by
  have key : ((YCO2 + β) + (YCO2 - 1) * β * ξ) / (1 + β) -
      (1 - ξ) * ((YO2 + YCO2 - β) / (1 + β)) = ξ * (YO2 + YCO2) := by
    rw [← mul_div_assoc, div_sub_div_same, div_eq_iff h1]
    linear_combination -hξ
  rw [hTf, sub_zero]
  linear_combination key

/-- Eq. (13.4.16), the detached-flame standoff: with `β = e^{m̃} − 1`, the location
`ξ_f(2 + Ỹ_{O2,∞})β = 2β − Ỹ_{O2,∞}` of `carbon_detached_flame` means
`e^{−m̃/r̃_f} = 2/(2 + Ỹ_{O2,∞})`, so `r̃_f = m̃/ln(1 + Ỹ_{O2,∞}/2)`. -/
theorem carbon_detached_radius {m rf YO2 : ℝ} (hm : 0 < m) (hrf : 0 < rf) (hY : 0 < YO2)
    (hξ : (exp (-m / rf) - exp (-m)) / (1 - exp (-m)) * ((2 + YO2) * (exp m - 1)) =
      2 * (exp m - 1) - YO2) :
    rf = m / Real.log (1 + YO2 / 2) := by
  have hE1 : 1 < exp m := LawCP.one_lt_exp_of_zero_lt hm
  have hE0 : exp m ≠ 0 := (Real.exp_pos m).ne'
  have hEm1 : exp m - 1 ≠ 0 := (sub_pos.mpr hE1).ne'
  have hinv : exp (-m) = (exp m)⁻¹ := Real.exp_neg m
  have hne : 1 - (exp m)⁻¹ ≠ 0 := by
    rw [← hinv]
    exact (sub_pos.mpr (LawCP.exp_lt_one_of_lt_zero (by linarith))).ne'
  have e1 : (exp (-m / rf) - (exp m)⁻¹) / (1 - (exp m)⁻¹) * ((2 + YO2) * (exp m - 1)) =
      (exp (-m / rf) * exp m - 1) * (2 + YO2) := by
    linear_combination ((2 + YO2) * (exp (-m / rf) * exp m - 1)) * mul_inv_cancel₀ hne
      + ((2 + YO2) * (exp (-m / rf) - 1) * (1 - (exp m)⁻¹)⁻¹) * mul_inv_cancel₀ hE0
  rw [hinv, e1] at hξ
  have h3 : exp (-m / rf) * (2 + YO2) = 2 := by
    apply mul_left_cancel₀ hE0
    linear_combination hξ
  have h2Y : (0 : ℝ) < 2 + YO2 := by linarith
  have h2Y' := h2Y.ne'
  have h4 : exp (-m / rf) = (1 + YO2 / 2)⁻¹ := by
    have hA0 : 1 + YO2 / 2 ≠ 0 := by positivity
    rw [← one_div, eq_div_iff hA0]
    linear_combination h3 / 2
  have h5 : m / rf = Real.log (1 + YO2 / 2) := by
    have h6 := congrArg Real.log h4
    rw [Real.log_exp, Real.log_inv] at h6
    linear_combination -h6
  have hm0 := hm.ne'
  have hrf0 := hrf.ne'
  rw [← h5, div_div_eq_mul_div, mul_div_cancel_left₀ _ hm0]

/-- Eq. (13.4.18), the attached flame: `Ỹ_CO = 0` throughout, so (13.4.10) at the surface gives
`Ỹ_{CO2,s} = (Ỹ_{CO2,∞} + β)/(1 + β)` and (13.4.11) then gives
`Ỹ_{O2,s} = (Ỹ_{O2,∞} − 2β)/(1 + β)`; with (13.4.8)–(13.4.9),
`m̃ = [(Ỹ_{O2,∞} − 2β)/(1 + β)]k₁ + [(Ỹ_{CO2,∞} + β)/(1 + β)]k₂`. -/
theorem carbon_attached {m β k1 k2 YO2 YCO2 YO2s YCO2s : ℝ}
    (hCO : YCO2s = (YCO2 + β) / (1 + β))
    (hsum : YO2s + YCO2s = (YO2 + YCO2 - β) / (1 + β))
    (hrate : m = YO2s * k1 + YCO2s * k2) :
    YO2s = (YO2 - 2 * β) / (1 + β) ∧
      m = (YO2 - 2 * β) / (1 + β) * k1 + (YCO2 + β) / (1 + β) * k2 := by
  have hO : YO2s = (YO2 - 2 * β) / (1 + β) := by
    have h : YO2s = (YO2 + YCO2 - β) / (1 + β) - (YCO2 + β) / (1 + β) := by
      rw [← hCO]
      linarith
    rw [h, div_sub_div_same]
    congr 1
    ring
  refine ⟨hO, ?_⟩
  rw [hrate, hO, hCO]

/-- Eqs. (13.4.19)–(13.4.20), the diffusion limit: when `Ỹ_{O2,s} = Ỹ_{CO2,s} = 0`, (13.4.11) at the
surface forces `β_max = Ỹ_{O2,∞} + Ỹ_{CO2,∞}`, and `β = e^{m̃} − 1` gives
`m̃_max = ln(1 + β_max)`. -/
theorem carbon_diffusion_limit {m β YO2 YCO2 : ℝ} (hβ : β = exp m - 1) (h1 : 1 + β ≠ 0)
    (hsurf : (0 : ℝ) + 0 = (YO2 + YCO2 - β) / (1 + β)) :
    β = YO2 + YCO2 ∧ m = Real.log (1 + (YO2 + YCO2)) := by
  rw [zero_add, eq_comm, div_eq_zero_iff] at hsurf
  have hb : β = YO2 + YCO2 := by
    rcases hsurf with h | h
    · linarith
    · exact absurd h h1
  refine ⟨hb, ?_⟩
  have he : exp m = 1 + (YO2 + YCO2) := by linarith
  rw [← he, Real.log_exp]

/-- Eq. (13.4.23), the d-law: when the burning rate is proportional to the surface area,
`−4πr_s²ρ_s dr_s/dt = Cr_s²`, the radius decreases linearly, `r_s(t) = r_s(0) − Ct/(4πρ_s)`. -/
theorem carbon_d_law {rs drs : ℝ → ℝ} {ρs C t : ℝ} (hρ : 0 < ρs) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt rs (drs s) s) (hpos : ∀ s ∈ Icc 0 t, 0 < rs s)
    (hmass : ∀ s ∈ Icc 0 t, -(4 * π * rs s ^ 2 * ρs * drs s) = C * rs s ^ 2) :
    rs t = rs 0 - C / (4 * π * ρs) * t := by
  have hπ := Real.pi_pos
  have hden : 4 * π * ρs ≠ 0 := by positivity
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt rs (-(C / (4 * π * ρs))) s := by
    intro s hs
    refine (hr s hs).congr_deriv ?_
    have h := hmass s hs
    have hr2 : 0 < rs s ^ 2 := by
      have := hpos s hs
      positivity
    rw [← neg_div, eq_div_iff hden]
    apply mul_left_cancel₀ hr2.ne'
    linear_combination -h
  have h : rs t = rs 0 + -(C / (4 * π * ρs)) * (t - 0) := linear_ode_unique_zero ht hd
  rw [h]
  ring

/-- Eq. (13.4.24), the frozen burning rate for slow kinetics: with `β ≈ m̃` (so `k₁β/m̃ ≈ k₁`), the
frozen rate `Ỹ_{O2,∞}k₁/(1 + m̃ + k₁) + Ỹ_{CO2,∞}k₂/(1 + m̃ + k₂)` differs from
`Ỹ_{O2,∞}k₁/(1 + k₁) + Ỹ_{CO2,∞}k₂/(1 + k₂)` by the explicit `O(m̃)` term below. -/
theorem carbon_small_rate_frozen {m k1 k2 YO2 YCO2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hm : 0 ≤ m) :
    YO2 / (1 + m + k1) * k1 + YCO2 / (1 + m + k2) * k2 =
      YO2 * (k1 / (1 + k1)) + YCO2 * (k2 / (1 + k2)) -
        m * (YO2 * k1 / ((1 + k1) * (1 + m + k1)) + YCO2 * k2 / ((1 + k2) * (1 + m + k2))) := by
  have h1 : 0 < 1 + k1 := by linarith
  have h2 : 0 < 1 + k2 := by linarith
  have h3 : 0 < 1 + m + k1 := by linarith
  have h4 : 0 < 1 + m + k2 := by linarith
  have h1' := h1.ne'
  have h2' := h2.ne'
  have h3' := h3.ne'
  have h4' := h4.ne'
  field_simp_ring

/-- Eq. (13.4.25), the detached flame for slow kinetics: with `β ≈ m̃`, (13.4.15) reads
`m̃(1 + m̃) = (S − m̃)k₂` with `S = Ỹ_{O2,∞} + Ỹ_{CO2,∞}`, so `m̃ = Sk₂/(1 + k₂) + O(m̃²)`; the
remainder is exactly `−m̃²/(1 + k₂)`. -/
theorem carbon_small_rate_detached {m k2 S : ℝ} (hk : 1 + k2 ≠ 0)
    (h : m * (1 + m) = (S - m) * k2) :
    m = S * k2 / (1 + k2) - m ^ 2 / (1 + k2) := by
  rw [← sub_div, eq_div_iff hk]
  linear_combination h

/-- Eq. (13.4.26), the attached flame for slow kinetics: with `β ≈ m̃`, (13.4.18) reads
`m̃(1 + m̃) = (Ỹ_{O2,∞} − 2m̃)k₁ + (Ỹ_{CO2,∞} + m̃)k₂`, so
`m̃ = (Ỹ_{O2,∞}k₁ + Ỹ_{CO2,∞}k₂)/(1 + 2k₁ − k₂) + O(m̃²)`. -/
theorem carbon_small_rate_attached {m k1 k2 YO2 YCO2 : ℝ} (hk : 1 + 2 * k1 - k2 ≠ 0)
    (h : m * (1 + m) = (YO2 - 2 * m) * k1 + (YCO2 + m) * k2) :
    m = (YO2 * k1 + YCO2 * k2) / (1 + 2 * k1 - k2) - m ^ 2 / (1 + 2 * k1 - k2) := by
  rw [← sub_div, eq_div_iff hk]
  linear_combination h

/-- Eqs. (13.4.27)–(13.4.28), the two resistances in series: with
`m = 4πρDr_s m̃`, `m̃ = β_max k₂/(1 + k₂)` (13.4.25), and `k₂ = (B₂r_s/ρD)e^{−T_a/T_s}`,
`1/m = 1/(4πρDr_sβ_max) + 1/(4πr_s²β_maxB₂e^{−T_a/T_s})`: a diffusion resistance and a kinetic
resistance. -/
theorem carbon_resistances {ρD rs B Ta Ts S mt m : ℝ} (hρD : 0 < ρD) (hrs : 0 < rs)
    (hB : 0 < B) (hS : 0 < S) (hm : m = 4 * π * ρD * rs * mt)
    (hmt : mt = S * (B * rs / ρD * exp (-Ta / Ts) / (1 + B * rs / ρD * exp (-Ta / Ts)))) :
    1 / m = 1 / (4 * π * ρD * rs * S) + 1 / (4 * π * rs ^ 2 * S * B * exp (-Ta / Ts)) := by
  have he := Real.exp_pos (-Ta / Ts)
  have hπ := Real.pi_pos
  have hk : 0 < 1 + B * rs / ρD * exp (-Ta / Ts) := by positivity
  have hk' := hk.ne'
  have he' := he.ne'
  have hρD' := hρD.ne'
  have hrs' := hrs.ne'
  have hB' := hB.ne'
  have hS' := hS.ne'
  have hπ' := hπ.ne'
  rw [hm, hmt]
  field_simp_ring

/-! ### Section 13.6: phenomenology of spray combustion -/

/-- Eqs. (13.6.1)–(13.6.3): equating the time `τ_D = (λ/c_p)ρ_g/(f°)²` to cross the preheat zone
(that is, `ℓ_D/s_u°` with `f° = ρ_gs_u°`) with the vaporization time
`τ_v = d²ρ_ℓ/(8(λ/c_p)ln(1 + B_v))` gives the minimum droplet size
`d²_{min} = 8(ρ_g/ρ_ℓ)((λ/c_p)/f°)²ln(1 + B_v)`. Here `k = λ/c_p` and `L = ln(1 + B_v)`. -/
theorem min_droplet_size {ρg ρl k f L d : ℝ} (hρl : 0 < ρl) (hk : 0 < k)
    (hf : 0 < f) (hL : 0 < L) (htime : k * ρg / f ^ 2 = d ^ 2 * ρl / (8 * k * L)) :
    d ^ 2 = 8 * (ρg / ρl) * (k / f) ^ 2 * L := by
  have hρl' := hρl.ne'
  have hf' := hf.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)] at htime
  rw [show 8 * (ρg / ρl) * (k / f) ^ 2 * L = 8 * ρg * k ^ 2 * L / (ρl * f ^ 2) by
    field_simp_ring, eq_div_iff (by positivity)]
  linear_combination -htime

/-- Section 13.6.1, the book's numbers in Eq. (13.6.3), in [cm] and [s]: with `B_v = 0.5`,
`ρ_g/ρ_ℓ = 10⁻³`, `λ/(c_pρ_g) = 10⁰ = 1` [cm²/s], and `s_u° = 40` [cm/s],
`d² = 8·10⁻³(1/40)²ln 1.5`, so `12 < d < 16` [μm], consistent with the book's
`d_{s,o,min} ≃ 10` [μm]. -/
theorem min_droplet_size_book_values {d : ℝ} (hd : 0 < d)
    (h : d ^ 2 = 8 * (1 / 1000) * (1 / 40) ^ 2 * Real.log (1 + 1 / 2)) :
    12 / 10000 < d ∧ d < 16 / 10000 := by
  obtain ⟨hl, hu⟩ := log_one_add_bounds (B := 1 / 2) (by norm_num)
  constructor <;> nlinarith

/-- After Eq. (13.6.3): with `ρ_g = ap` and `(f°)² = bp^n`, the minimum size scales as
`d²_{min} ∝ ρ_g/(f°)² ∝ p^{1−n}`. -/
theorem min_droplet_pressure_scaling {a b c n p : ℝ} (hp : 0 < p) (hb : b ≠ 0) :
    c * (a * p) / (b * p ^ n) = c * a / b * p ^ (1 - n) := by
  have hpn : p ^ n ≠ 0 := (Real.rpow_pos_of_pos hp n).ne'
  rw [Real.rpow_sub hp, Real.rpow_one]
  field_simp_ring

/-- Eq. (13.6.4): for equal droplets of diameter `d_s` at spacing `d_g`, the fuel–air ratio
`F/A = (πd_s³ρ_ℓ/6)/(πd_g³ρ_g/6)` gives `(d_g/d_s)³ = (ρ_ℓ/ρ_g)/(F/A)`. -/
theorem interdroplet_spacing {ds dg ρl ρg FA : ℝ} (hds : ds ≠ 0) (hρl : ρl ≠ 0)
    (hρg : ρg ≠ 0) (h : FA = 1 / 6 * π * ds ^ 3 * ρl / (1 / 6 * π * dg ^ 3 * ρg)) :
    (dg / ds) ^ 3 = ρl / ρg / FA := by
  have hπ := Real.pi_ne_zero
  rw [h]
  field_simp_ring

/-- Section 13.6.1, the numbers after Eq. (13.6.4): with `ρ_ℓ/ρ_g = 10³` and `F/A = 0.05`,
`(d_g/d_s)³ = 2·10⁴` and `27 < d_g/d_s < 28` (the book's `≈ 25`); with the gas density raised
15-fold, `(d_g/d_s)³ = 4000/3` and `11 < d_g/d_s < 12`, rather than the stated `≈ 15`. -/
theorem interdroplet_spacing_values {x : ℝ} (hx : 0 < x) :
    (x ^ 3 = 20000 → 27 < x ∧ x < 28) ∧ (x ^ 3 = 4000 / 3 → 11 < x ∧ x < 12) := by
  constructor
  · intro h
    have h1 : 0 ≤ x ^ 2 + 27 * x + 729 := by positivity
    have h2 : 0 ≤ x ^ 2 + 28 * x + 784 := by positivity
    constructor <;> nlinarith
  · intro h
    have h1 : 0 ≤ x ^ 2 + 11 * x + 121 := by positivity
    have h2 : 0 ≤ x ^ 2 + 12 * x + 144 := by positivity
    constructor <;> nlinarith

/-! ### Section 13.7: formulation of spray combustion -/

/-- Eq. (13.7.2), the Sauter mean diameter: six times the total droplet volume over the total
surface area is `2Σn_ir_{s,i}³/Σn_ir_{s,i}²`. -/
theorem sauter_mean_diameter {ι : Type*} (s : Finset ι) (n r : ι → ℝ)
    (hA : ∑ i ∈ s, n i * r i ^ 2 ≠ 0) :
    6 * (∑ i ∈ s, n i * (4 / 3 * π * r i ^ 3)) / ∑ i ∈ s, n i * (4 * π * r i ^ 2) =
      2 * (∑ i ∈ s, n i * r i ^ 3) / ∑ i ∈ s, n i * r i ^ 2 := by
  have h1 : ∑ i ∈ s, n i * (4 / 3 * π * r i ^ 3) = 4 / 3 * π * ∑ i ∈ s, n i * r i ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ s, n i * (4 * π * r i ^ 2) = 4 * π * ∑ i ∈ s, n i * r i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hπ := Real.pi_ne_zero
  rw [h1, h2]
  field_simp_ring

/-- Eq. (13.7.2) for a monodisperse spray: the Sauter mean diameter is the droplet diameter. -/
theorem sauter_monodisperse {ι : Type*} (s : Finset ι) (n : ι → ℝ) (r : ℝ)
    (hn : ∑ i ∈ s, n i ≠ 0) (hr : r ≠ 0) :
    2 * (∑ i ∈ s, n i * r ^ 3) / ∑ i ∈ s, n i * r ^ 2 = 2 * r := by
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  field_simp_ring

/-- Eq. (13.7.3) with `s = 1`, the chi-square distribution `G = b r^t e^{−ar}`: its moments are Gamma
functions, `∫₀^∞r^{t+k}e^{−ar}dr = Γ(t + k + 1)/a^{t+k+1}`, so the mean radius is
`⟨r_s⟩ = (t + 1)/a` and the Sauter mean diameter (13.7.2) is `2(t + 3)/a`. -/
theorem chi_square_moments {a t : ℝ} (ha : 0 < a) (ht : -1 < t) :
    (∫ r in Ioi (0 : ℝ), r ^ (t + 1) * exp (-(a * r))) /
        (∫ r in Ioi (0 : ℝ), r ^ t * exp (-(a * r))) = (t + 1) / a ∧
      2 * (∫ r in Ioi (0 : ℝ), r ^ (t + 3) * exp (-(a * r))) /
        (∫ r in Ioi (0 : ℝ), r ^ (t + 2) * exp (-(a * r))) = 2 * (t + 3) / a := by
  have I : ∀ k : ℝ, 0 < t + k + 1 →
      ∫ r in Ioi (0 : ℝ), r ^ (t + k) * exp (-(a * r)) =
        (1 / a) ^ (t + k + 1) * Real.Gamma (t + k + 1) := by
    intro k hk
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk ha
    rwa [show t + k + 1 - 1 = t + k by ring] at h
  have I0 := I 0 (by linarith)
  have I1 := I 1 (by linarith)
  have I2 := I 2 (by linarith)
  have I3 := I 3 (by linarith)
  rw [add_zero] at I0
  rw [show t + 2 + 1 = t + 3 by ring] at I2
  have ha' : (1 : ℝ) / a ≠ 0 := by positivity
  have hG1 : Real.Gamma (t + 1 + 1) = (t + 1) * Real.Gamma (t + 1) :=
    Real.Gamma_add_one (ne_of_gt (by linarith))
  have hG3 : Real.Gamma (t + 3 + 1) = (t + 3) * Real.Gamma (t + 3) :=
    Real.Gamma_add_one (ne_of_gt (by linarith))
  have hp1 : (1 / a) ^ (t + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hp3 : (1 / a) ^ (t + 3) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hg1 : Real.Gamma (t + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg3 : Real.Gamma (t + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha0 := ha.ne'
  constructor
  · rw [I1, I0, hG1, Real.rpow_add_one ha']
    obtain ⟨P, hP⟩ : ∃ P, P = (1 / a) ^ (t + 1) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = Real.Gamma (t + 1) := ⟨_, rfl⟩
    have hP0 : P ≠ 0 := by rw [hP]; exact hp1
    have hG0 : G ≠ 0 := by rw [hG]; exact hg1
    rw [← hP, ← hG]
    field_simp_ring
  · rw [I3, I2, hG3, Real.rpow_add_one ha']
    obtain ⟨P, hP⟩ : ∃ P, P = (1 / a) ^ (t + 3) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = Real.Gamma (t + 3) := ⟨_, rfl⟩
    have hP0 : P ≠ 0 := by rw [hP]; exact hp3
    have hG0 : G ≠ 0 := by rw [hG]; exact hg3
    rw [← hP, ← hG]
    field_simp_ring

/-- Eq. (13.7.7): the drag force `C_D(ρ_g|v − u|(v − u)/2)πr_s²` on a droplet of mass
`(4/3)πr_s³ρ_ℓ` gives the acceleration `(3/8)(ρ_g/ρ_ℓ)|v − u|(v − u)C_D/r_s`. Here `w = v − u`. -/
theorem drag_acceleration {CD ρg ρl rs w : ℝ} (hρl : ρl ≠ 0) (hrs : rs ≠ 0) :
    CD * (1 / 2 * ρg * |w| * w) * (π * rs ^ 2) / (4 / 3 * π * rs ^ 3 * ρl) =
      3 / 8 * (ρg / ρl) * |w| * w / rs * CD := by
  have hπ := Real.pi_ne_zero
  field_simp_ring

/-! ### Section 13.8: adiabatic spray vaporization -/

/-- Eqs. (13.8.4)–(13.8.7) at complete vaporization (`η = 1`): energy and vapor conservation give
`T_g* = [T_{g,o} + Y_{ℓ,o}(T_{s,o} − q_v/c_p)]/(1 + Y_{ℓ,o})` and
`Y_g* = (Y_{g,o} + Y_{ℓ,o})/(1 + Y_{ℓ,o})`. -/
theorem spray_complete_state {Tg Tgo Tso Ts Yl Yg Ygo qv cp : ℝ} (hcp : cp ≠ 0)
    (hY : 1 + Yl ≠ 0)
    (hE : (1 + 1 * Yl) * cp * Tg + (1 - 1) * Yl * (cp * Ts - qv) =
      cp * Tgo + Yl * (cp * Tso - qv))
    (hV : Yg = (Ygo + 1 * Yl) / (1 + 1 * Yl)) :
    Tg = (Tgo + Yl * (Tso - qv / cp)) / (1 + Yl) ∧ Yg = (Ygo + Yl) / (1 + Yl) := by
  constructor
  · rw [eq_div_iff hY]
    have h : (1 + Yl) * Tg * cp = cp * Tgo + Yl * (cp * Tso - qv) := by linear_combination hE
    have e : Tgo + Yl * (Tso - qv / cp) = (cp * Tgo + Yl * (cp * Tso - qv)) / cp := by
      field_simp_ring
    rw [e, ← h]
    field_simp_ring
  · rw [hV]
    simp only [one_mul]

/-- Eqs. (13.8.10)–(13.8.12): with the droplet at an equilibrium temperature `T̃_{s,e}`
(`T̃ = c_pT/q_v`), energy conservation (13.8.4) gives `1 + B_v = (1 + B_{v,e})/(1 + ηY_{ℓ,o})`, with
`B_v = T̃_g − T̃_{s,e}` and `B_{v,e} = (T̃_{g,o} − T̃_{s,e}) + (T̃_{s,o} − T̃_{s,e})Y_{ℓ,o}`, and then
(13.8.2) with (13.8.5) gives the constant surface vapor fraction `Y_{s,e} = (Y_{g,o} + B_{v,e})/
(1 + B_{v,e})`, independent of `η`; so the equilibrium temperature exists. -/
theorem spray_equilibrium {η Yl Tg Tgo Tse Tso Yg Ygo Bv Bve Ys : ℝ} (h1 : 1 + η * Yl ≠ 0)
    (h2 : 1 + Bv ≠ 0)
    (hE : (1 + η * Yl) * Tg + (1 - η) * Yl * (Tse - 1) = Tgo + Yl * (Tso - 1))
    (hV : Yg = (Ygo + η * Yl) / (1 + η * Yl)) (hB : Bv = Tg - Tse)
    (hBe : Bve = (Tgo - Tse) + (Tso - Tse) * Yl) (hYs : Ys = (Bv + Yg) / (1 + Bv)) :
    1 + Bv = (1 + Bve) / (1 + η * Yl) ∧ Ys = (Ygo + Bve) / (1 + Bve) := by
  have k1 : (1 + η * Yl) * (1 + Bv) = 1 + Bve := by
    rw [hB, hBe]
    linear_combination hE
  have h3 : 1 + Bve ≠ 0 := by
    rw [← k1]
    exact mul_ne_zero h1 h2
  constructor
  · rw [eq_div_iff h1]
    linear_combination k1
  · rw [hYs, hV, div_eq_div_iff h2 h3, add_div' _ _ _ h1, div_mul_eq_mul_div, div_eq_iff h1]
    linear_combination (1 - Ygo) * k1

/-- Eqs. (13.8.11) and (13.8.13)–(13.8.14): vaporization stops when `B_v = 0`, at
`η_e = B_{v,e}/Y_{ℓ,o}`. -/
theorem spray_termination {η Yl Bve : ℝ} (hY : Yl ≠ 0) (h1 : 1 + η * Yl ≠ 0)
    (h : 1 + 0 = (1 + Bve) / (1 + η * Yl)) : η = Bve / Yl := by
  rw [eq_div_iff hY]
  rw [add_zero, eq_div_iff h1] at h
  linear_combination h

/-- Eq. (13.8.13): `B_v` stays positive for every evaporation efficiency `0 ≤ η ≤ 1`, so the spray
can vaporize completely, exactly when `B_{v,e} > Y_{ℓ,o}`. -/
theorem spray_complete_criterion {Bve Yl : ℝ} (hY : 0 < Yl) :
    (∀ η ∈ Icc (0 : ℝ) 1, 1 < (1 + Bve) / (1 + η * Yl)) ↔ Yl < Bve := by
  constructor
  · intro h
    have h1 := h 1 ⟨zero_le_one, le_refl 1⟩
    rw [one_mul, one_lt_div (by linarith)] at h1
    linarith
  · intro h η hη
    have h0 := mul_nonneg hη.1 hY.le
    have h1 := mul_nonneg (sub_nonneg.2 hη.2) hY.le
    rw [one_lt_div (by linarith)]
    nlinarith

/-- Eq. (13.8.15): when vaporization stops at `η_e = 1 − R_{s,e}³ = B_{v,e}/Y_{ℓ,o}`, the final
droplet size is `R_{s,e} = (1 − B_{v,e}/Y_{ℓ,o})^{1/3}`. -/
theorem spray_final_size {Rs Bve Yl : ℝ} (hRs : 0 ≤ Rs) (h : 1 - Rs ^ 3 = Bve / Yl) :
    Rs = (1 - Bve / Yl) ^ ((1 : ℝ) / 3) := by
  have h1 : 1 - Bve / Yl = Rs ^ 3 := by linarith
  rw [h1, show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hRs (by norm_num)]

/-- Eqs. (13.8.16)–(13.8.17): with no velocity lag, `d/dt = u d/dx`; with `R_s = r_s/r_{s,o}`,
`ũ = u/u_o`, and `x̃ = (λ/c_p)x/(u_or_{s,o}²ρ_ℓ)`, the d²-law `dr_s²/dt = −2(λ/c_p)ln(1 + B_v)/ρ_ℓ`
becomes `ũR_s dR_s/dx̃ = −ln(1 + B_v)`. Here `k = λ/c_p`, `L = ln(1 + B_v)`, and `drdx = dr_s/dx`. -/
theorem spray_transport {k ρl uo ro u r drdx L : ℝ} (hk : k ≠ 0) (hρl : ρl ≠ 0) (huo : uo ≠ 0)
    (hro : ro ≠ 0) (hd2 : 2 * r * (u * drdx) = -(2 * k / ρl * L)) :
    u / uo * (r / ro) * (drdx / ro * (uo * ro ^ 2 * ρl / k)) = -L := by
  have e : u / uo * (r / ro) * (drdx / ro * (uo * ro ^ 2 * ρl / k)) = u * r * drdx * ρl / k := by
    field_simp_ring
  have hd2' : 2 * r * (u * drdx) * ρl = -(2 * k * L) := by
    rw [hd2]
    field_simp_ring
  rw [e, div_eq_iff hk]
  linear_combination (1 / 2 : ℝ) * hd2'

/-- Eq. (13.8.22): for a dilute spray, `ln[(1 + B_{v,e})/(1 + ηY_{ℓ,o})] ≈ m̃_e(1 − γη)` with
`γ = Y_{ℓ,o}/m̃_e` and `η = 1 − R³`, so the integrand of the chamber function (13.8.21) is
`R(1 + γ(1 − R³))/m̃_e` to first order in `γ`, and
`C(x̃) = ∫_{R_s}^1R(1 + γ(1 − R³))/m̃_e dR = [(1 + γ)(1 − R_s²) − 0.4γ(1 − R_s⁵)]/(2m̃_e)`. -/
theorem spray_chamber_integral (R m γ : ℝ) (hm : m ≠ 0) :
    ∫ x in R..1, x * (1 + γ * (1 - x ^ 3)) / m =
      ((1 + γ) * (1 - R ^ 2) - 2 / 5 * γ * (1 - R ^ 5)) / (2 * m) := by
  have hF : ∀ x ∈ uIcc R 1, HasDerivAt (fun x => ((1 + γ) * x ^ 2 / 2 - γ * x ^ 5 / 5) / m)
      (x * (1 + γ * (1 - x ^ 3)) / m) x := by
    intro x _
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
    exact ((((h2.const_mul (1 + γ)).div_const 2).sub ((h5.const_mul γ).div_const 5)).div_const
      m).congr_deriv (by ring)
  have hc : Continuous (fun x : ℝ => x * (1 + γ * (1 - x ^ 3)) / m) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable R 1)]
  field_simp_ring

/-- Eqs. (13.8.23)–(13.8.24): complete vaporization (`R_s = 0`) needs the chamber function
`C(x̃*) = (1 + 0.6γ)/(2m̃_e)`. -/
theorem spray_chamber_minimum (m γ : ℝ) :
    ((1 + γ) * (1 - 0 ^ 2) - 2 / 5 * γ * (1 - 0 ^ 5)) / (2 * m) = (1 + 3 / 5 * γ) / (2 * m) := by
  ring

/-! ### Section 13.9: heterogeneous laminar flames -/

/-- Eqs. (13.9.1)–(13.9.5): with `ṙ_s = −K_c/(2r_s)` and `K_c = 2(λ/c_p)ln(1 + B)/ρ_ℓ`, a monodisperse
spray of `n` droplets per volume reacts at `w = (1 + σ)ρ_ℓ4πr_s²(K_c/(2r_s))n`, so
`f² = (λ/c_p)w = 4π(1 + σ)nr_s(λ/c_p)²ln(1 + B)` (13.9.4b). With the liquid loading
`M = nρ_ℓ(4/3)πr_s³` fixed, `f²r_s² = 3(1 + σ)(λ/c_p)²ln(1 + B)M/ρ_ℓ`, so `f ∝ (λ/c_p)/r_s`
(13.9.5). Here `k = λ/c_p` and `L = ln(1 + B)`. -/
theorem heterogeneous_flux {σ n rs ρl k L f2 M : ℝ} (hrs : 0 < rs) (hρl : 0 < ρl)
    (hf : f2 = k * ((1 + σ) * (ρl * (4 * π * rs ^ 2) * (2 * k / ρl * L / (2 * rs))) * n))
    (hM : M = n * ρl * (4 / 3 * π * rs ^ 3)) :
    f2 = 4 * π * (1 + σ) * n * rs * k ^ 2 * L ∧
      f2 * rs ^ 2 = 3 * (1 + σ) * k ^ 2 * L * M / ρl := by
  have hrs' := hrs.ne'
  have hρl' := hρl.ne'
  have p1 : f2 = 4 * π * (1 + σ) * n * rs * k ^ 2 * L := by
    rw [hf]
    field_simp_ring
  refine ⟨p1, ?_⟩
  rw [p1, hM]
  field_simp_ring

/-- Eqs. (13.9.8)–(13.9.10): with `n/ρ = n_o/ρ_o` conserved, the gas mass fraction `Z = ρ_f/ρ`
obeys `(1 − Z)/(1 − Z_o) = (r_s/r_{s,o})³ = R_s³`. -/
theorem gas_mass_fraction {Z Zo n no ρ ρo ρl rs ro : ℝ} (hro : ro ≠ 0)
    (h : 1 = Z + n * ρl * (4 / 3 * π * rs ^ 3) / ρ)
    (ho : 1 = Zo + no * ρl * (4 / 3 * π * ro ^ 3) / ρo)
    (hcons : n / ρ = no / ρo) (hZo : 1 - Zo ≠ 0) :
    (1 - Z) / (1 - Zo) = (rs / ro) ^ 3 := by
  have e1 : 1 - Z = no / ρo * (ρl * (4 / 3 * π * rs ^ 3)) := by
    rw [← hcons]
    linear_combination h
  have e2 : 1 - Zo = no / ρo * (ρl * (4 / 3 * π * ro ^ 3)) := by linear_combination ho
  have hne : no / ρo * (ρl * (4 / 3 * π * ro ^ 3)) ≠ 0 := by
    rw [← e2]
    exact hZo
  rw [e1, e2, div_pow, div_eq_div_iff hne (pow_ne_zero 3 hro)]
  ring

/-- Eqs. (13.9.11)–(13.9.12), corrected: differentiating `Z = 1 − (1 − Z_o)R_s³` along the flow,
with the d²-law `dR_s/dx = −K_c/(2ur_{s,o}²R_s)`, `(1 − Z_o)ρ_o = n_oρ_ℓ(4/3)πr_{s,o}³`, and
`f = ρ_ou_o`, gives `dZ/dx = [2πρ_ℓu_on_or_{s,o}/(fu)]K_cR_s` with
`R_s = [(1 − Z)/(1 − Z_o)]^{1/3}`. (The book prints `1/f` for `1/(fu)` in (13.9.11), and
`−u(K_c/2)/r_s` for the d²-law value `−(K_c/2)/r_s` as the last member of (13.9.12); see the
corrigendum in the README.) -/
theorem gas_fraction_rate {Zo R dRdx dZdx Kc u uo f no ρl ρo ro : ℝ} (hR : R ≠ 0) (hu : u ≠ 0)
    (hro : ro ≠ 0) (hρo : ρo ≠ 0) (huo : uo ≠ 0)
    (hZ : dZdx = -(3 * (1 - Zo) * R ^ 2 * dRdx))
    (hR' : dRdx = -(Kc / (2 * u * ro ^ 2 * R)))
    (hZo : (1 - Zo) * ρo = no * ρl * (4 / 3 * π * ro ^ 3)) (hf : f = ρo * uo) :
    dZdx = 2 * π * ρl * uo * no * ro / (f * u) * Kc * R := by
  have hZo' : 1 - Zo = no * ρl * (4 / 3 * π * ro ^ 3) / ρo := by
    rw [eq_div_iff hρo]
    exact hZo
  rw [hZ, hR', hf, hZo']
  field_simp_ring

/-- Eqs. (13.9.15)–(13.9.16): integrating the species equation from the upstream state, where the
gradients vanish, with `ρ_fu = fZ` and `ρ_ℓu = f(1 − Z)`, gives
`(ρ_fD/f)dY_{g,i}/dx = Z(Y_{g,i} − Ω_i) − Z_o(Y_{g,i,o} − Ω_i)`, where `Ω_i` is the radial mass
flux of species `i` per unit mass gasified (`Ω_F = 0`, `Ω_O = −σ`). Here `J = ρ_fD dY_{g,i}/dx`. -/
theorem spray_species_integral {f Z Zo Y Yo Ω J : ℝ} (hf : f ≠ 0)
    (hcons : f * Z * Y - J + Ω * f * (1 - Z) = f * Zo * Yo + Ω * f * (1 - Zo)) :
    J / f = Z * (Y - Ω) - Zo * (Yo - Ω) := by
  rw [div_eq_iff hf]
  linear_combination -hcons

/-- Eq. (13.9.26): evaluating (13.9.24) downstream, where `dT_g/dx = 0` and `Z = 1`, with
`q′ = q_c − q_v + c_pT_o` and `T_{ℓ,o} = T_{g,o} = T_o`, gives the adiabatic flame temperature
`T_{g,∞} = T_o + (1 − Z_o)(q_c − q_v)/c_p = Z_oT_o + (1 − Z_o)q′/c_p`. -/
theorem spray_flame_temperature {cp Tginf To Zo qc qv : ℝ} (hcp : cp ≠ 0)
    (h : 0 = 1 * (cp * Tginf - (qc - qv + cp * To)) - Zo * (cp * To - (qc - qv + cp * To)) +
      cp * (To - To)) :
    Tginf = To + (1 - Zo) * (qc - qv) / cp ∧
      To + (1 - Zo) * (qc - qv) / cp = Zo * To + (1 - Zo) * (qc - qv + cp * To) / cp := by
  constructor
  · have h1 : Tginf = (cp * To + (1 - Zo) * (qc - qv)) / cp := by
      rw [eq_div_iff hcp]
      linear_combination -h
    rw [h1]
    field_simp_ring
  · field_simp_ring

/-- Eq. (13.9.27): for unity Lewis number, with `q′` constant, (13.9.24) reads
`A dT_g/dx = Z(T_g − Q) − Z_o(T_o − Q)` with `Q = q′/c_p` and `A = (λ/c_p)/f = ρ_fD/f`. Then
`Y_{g,i} = Ω_i + (Y_{g,i,o} − Ω_i)(Q − T_g)/(Q − T_o)` satisfies the species relation (13.9.16),
`A dY_{g,i}/dx = Z(Y_{g,i} − Ω_i) − Z_o(Y_{g,i,o} − Ω_i)`. -/
theorem spray_linear_relation {T : ℝ → ℝ} {dT x A Zx Zo To Q Yo Ω : ℝ} (hQ : Q - To ≠ 0)
    (hT : HasDerivAt T dT x) (heq : A * dT = Zx * (T x - Q) - Zo * (To - Q)) :
    HasDerivAt (fun x => Ω + (Yo - Ω) * ((Q - T x) / (Q - To))) (-(Yo - Ω) * dT / (Q - To)) x ∧
      A * (-(Yo - Ω) * dT / (Q - To)) =
        Zx * (Ω + (Yo - Ω) * ((Q - T x) / (Q - To)) - Ω) - Zo * (Yo - Ω) := by
  constructor
  · exact ((((hT.const_sub Q).div_const (Q - To)).const_mul (Yo - Ω)).const_add Ω).congr_deriv
      (by ring)
  · rw [show A * (-(Yo - Ω) * dT / (Q - To)) = -(Yo - Ω) * (A * dT) / (Q - To) by ring, heq]
    field_simp_ring

end LawCP.TwoPhase
