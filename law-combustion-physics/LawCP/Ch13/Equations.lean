import LawCP.Ch13.TwoPhase
import LawCP.Ch08.Governing

/-!
# The remaining equations of two-phase combustion (Law, Sections 13.2–13.9)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch13.TwoPhase` with:

* the reference temperatures (13.2.9)–(13.2.10), and the droplet ignition and extinction problems in
  the coordinate `ξ`: the boundary conditions (13.2.25)–(13.2.26), the frozen solution, the inner
  structure (13.2.28)–(13.2.31), and the extinction Damköhler number (13.2.33);
* liquid-phase diffusion (13.3.2)–(13.3.4), Raoult's law (13.3.6), and the transfer number of a
  mixture that gasifies like a single component (13.3.7)–(13.3.8);
* the carbon-particle formulation (13.4.1)–(13.4.4) and the surface-reaction limit
  (13.4.21)–(13.4.22);
* the spray equation and the gas-phase conservation equations (13.7.1), (13.7.4)–(13.7.6), and
  (13.7.8)–(13.7.9), through the balances of number, mass, momentum, energy, and species between the
  droplets and the gas;
* adiabatic spray vaporization (13.8.1), (13.8.3), (13.8.8)–(13.8.9), and the chamber function
  (13.8.18)–(13.8.20);
* heterogeneous flames (13.9.6)–(13.9.7), (13.9.13)–(13.9.14), the energy equation
  (13.9.17)–(13.9.25), the temperature–gas-fraction equation (13.9.28), and the burning-flux
  scalings (13.9.29)–(13.9.33).

## Main results

* `reference_temperatures` — the arithmetic-mean and modified 1/3-rule reference temperatures
  lie between the boundary temperatures of their regions, Eqs. (13.2.9)–(13.2.10).
* `droplet_ignition_inner` — the inner equation of droplet ignition,
  `θ″ = −Δ(χ − θ)χ⁻⁴e^{θ−β_vχ}`, with its Damköhler number `Δ`, Eqs. (13.2.24), (13.2.25),
  (13.2.28)–(13.2.29), and (13.2.31).
* `droplet_extinction_damkohler` — the extinction Damköhler number `δ` of Liñán's analysis at the
  droplet flame, Eq. (13.2.33).
* `liquid_diffusion_polynomial` — `Y = a + b(r² + 6Dt)` solves the liquid-phase diffusion problem,
  Eqs. (13.3.2)–(13.3.4).
* `raoult_bounds` — by Raoult's law the surface vapor pressure lies between the smallest and the
  largest pure-component vapor pressures, Eq. (13.3.6).
* `multicomponent_transfer_number` — the transfer number of a mixture that gasifies like a single
  component, Eqs. (13.3.7)–(13.3.8).
* `carbon_gas_coupling` — the coupling functions `Ỹ_CO + Ỹ_CO2`, `Ỹ_O2 + Ỹ_CO2`, and `Ỹ_CO2 − T̃`
  of the gas-phase reaction, Eqs. (13.4.1)–(13.4.2).
* `carbon_surface_limit_flames` — the attached- and detached-flame burning rates as `β → 0`,
  Eqs. (13.4.21)–(13.4.22).
* `spray_mass_exchange` — the gas gains the mass that the droplets lose, so the total mass is
  conserved, Eqs. (13.7.4)–(13.7.5).
* `spray_momentum_balance` — the total momentum is conserved for the sign `c = −1`, not the
  `c = +1` printed in (13.7.6) (see the corrigendum in the README), Eqs. (13.7.5)–(13.7.6).
* `spray_energy_balance` — the total energy of gas and droplets is conserved,
  Eqs. (13.7.5) and (13.7.8).
* `chamber_function` — the droplet size history and the chamber function,
  Eqs. (13.8.17)–(13.8.20).
* `spray_energy_reduction` — the energy equation of the heterogeneous flame with
  `q′ = q_c − q_v + c_pT_ℓ`, Eqs. (13.9.24)–(13.9.25).
* `shs_flux_scaling` — the gaseous and heterogeneous burning fluxes have the same Arrhenius form,
  with `T_d` in place of `T_a`, Eqs. (13.9.29)–(13.9.33).
-/

open Real Filter Topology MeasureTheory Set

namespace LawCP.TwoPhase

/-! ### Section 13.2: single-component droplets -/

/-- A weighted mean `a + w(b − a)` with `0 ≤ w ≤ 1` lies between `a` and `b`. -/
theorem weighted_between {a b w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    min a b ≤ a + w * (b - a) ∧ a + w * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- Eqs. (13.2.9)–(13.2.10): the arithmetic-mean rule takes the reference temperature of each region
halfway between its boundary temperatures, and the modified 1/3-rule two thirds of the way from the
inner boundary to the outer one; every such reference temperature lies between the two boundary
temperatures of its region. -/
theorem reference_temperatures (Ts Tf Tinf : ℝ) :
    ((Ts + Tf) / 2 = Ts + 1 / 2 * (Tf - Ts) ∧ (Tf + Tinf) / 2 = Tf + 1 / 2 * (Tinf - Tf)) ∧
      ((Ts + 2 * Tf) / 3 = Ts + 2 / 3 * (Tf - Ts) ∧
        (Tf + 2 * Tinf) / 3 = Tf + 2 / 3 * (Tinf - Tf)) ∧
      (min Ts Tf ≤ (Ts + Tf) / 2 ∧ (Ts + Tf) / 2 ≤ max Ts Tf) ∧
      (min Ts Tf ≤ (Ts + 2 * Tf) / 3 ∧ (Ts + 2 * Tf) / 3 ≤ max Ts Tf) ∧
      (min Tf Tinf ≤ (Tf + Tinf) / 2 ∧ (Tf + Tinf) / 2 ≤ max Tf Tinf) ∧
      (min Tf Tinf ≤ (Tf + 2 * Tinf) / 3 ∧ (Tf + 2 * Tinf) / 3 ≤ max Tf Tinf) := by
  have e1 : (Ts + Tf) / 2 = Ts + 1 / 2 * (Tf - Ts) := by ring
  have e2 : (Tf + Tinf) / 2 = Tf + 1 / 2 * (Tinf - Tf) := by ring
  have e3 : (Ts + 2 * Tf) / 3 = Ts + 2 / 3 * (Tf - Ts) := by ring
  have e4 : (Tf + 2 * Tinf) / 3 = Tf + 2 / 3 * (Tinf - Tf) := by ring
  refine ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact weighted_between (by norm_num) (by norm_num)
  · rw [e3]
    exact weighted_between (by norm_num) (by norm_num)
  · rw [e2]
    exact weighted_between (by norm_num) (by norm_num)
  · rw [e4]
    exact weighted_between (by norm_num) (by norm_num)

/-- Eqs. (13.2.21) and (13.2.25)–(13.2.26): `ξ = 1 − e^{−m̃/r̃}` tends to `0` as `r̃ → ∞` and equals
`ξ_s = 1 − e^{−m̃}` at the surface, so for `T̃(r̃) = Θ(ξ(r̃))` with `Θ` continuous at `0`, the conditions
`T̃ → T̃∞` and `T̃(1) = T̃_s` become `Θ(0) = T̃∞` (13.2.25) and `Θ(ξ_s) = T̃_s` (13.2.26). -/
theorem droplet_xi_boundary {Θ : ℝ → ℝ} {m Tinf Ts : ℝ} (hc : ContinuousAt Θ 0)
    (hinf : Tendsto (fun r => Θ (1 - exp (-m / r))) atTop (𝓝 Tinf))
    (hs : Θ (1 - exp (-m / 1)) = Ts) :
    Tendsto (fun r : ℝ => 1 - exp (-m / r)) atTop (𝓝 0) ∧ Θ 0 = Tinf ∧ Θ (1 - exp (-m)) = Ts := by
  have h0 : Tendsto (fun r : ℝ => -m / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hξ : Tendsto (fun r : ℝ => 1 - exp (-m / r)) atTop (𝓝 (1 - exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp h0).const_sub 1
  rw [Real.exp_zero, sub_self] at hξ
  have hΘ : Tendsto (fun r => Θ (1 - exp (-m / r))) atTop (𝓝 (Θ 0)) := hc.tendsto.comp hξ
  refine ⟨hξ, tendsto_nhds_unique hΘ hinf, ?_⟩
  rw [div_one] at hs
  exact hs

/-- The frozen droplet solution behind (13.2.26)–(13.2.27): with the frozen vaporization rate
`m̃_{v,0} = ln[1 + (T̃∞ − T̃_s)/q̃_v]` and `ξ_s = 1 − e^{−m̃_{v,0}}`, the frozen profile `T̃ = T̃∞ − β_vξ`,
`β_v = (T̃∞ − T̃_s) + q̃_v`, reaches `T̃_s` at the surface, `β_vξ_s = T̃∞ − T̃_s` (13.2.26), and its slope
`−β_v` is the surface gradient `−q̃_ve^{m̃_{v,0}}` of (13.2.27). -/
theorem droplet_frozen_solution {Tinf Ts qv : ℝ} (hqv : 0 < qv) (hT : Ts ≤ Tinf) :
    ((Tinf - Ts) + qv) * (1 - exp (-Real.log (1 + (Tinf - Ts) / qv))) = Tinf - Ts ∧
      -((Tinf - Ts) + qv) = -(qv * exp (Real.log (1 + (Tinf - Ts) / qv))) := by
  have hq := hqv.ne'
  have hpos : 0 < qv + (Tinf - Ts) := by linarith
  have hD := hpos.ne'
  have hB : 0 < 1 + (Tinf - Ts) / qv := by
    have := div_nonneg (sub_nonneg.mpr hT) hqv.le
    linarith
  have e3 : 1 + (Tinf - Ts) / qv = (qv + (Tinf - Ts)) / qv := by field_simp_ring
  have e1 : exp (Real.log (1 + (Tinf - Ts) / qv)) = (qv + (Tinf - Ts)) / qv := by
    rw [Real.exp_log hB, e3]
  have e2 : exp (-Real.log (1 + (Tinf - Ts) / qv)) = qv / (qv + (Tinf - Ts)) := by
    rw [Real.exp_neg, Real.exp_log hB, e3, inv_div]
  constructor
  · rw [e2]
    field_simp_ring
  · rw [e1]
    field_simp_ring

/-- Eqs. (13.2.24), (13.2.25), (13.2.28)–(13.2.29), and (13.2.31): near the hot ambience, `ξ = εχ` with
`ε = T̃∞²/T̃_a`, and `T̃ = T̃∞ + ε(θ − β_vχ)`; then `T̃(0) = T̃∞` (13.2.25) is `θ(0) = 0` (13.2.29), the coupling
function (13.2.24) gives the fuel fraction `Ỹ_F = ε(χ − θ)`, and with `Ỹ_O = Ỹ_{O,∞}`, the Arrhenius factor
`e^{−T̃_a/T̃∞}e^{θ−β_vχ}` (`droplet_ignition_arrhenius`), and the geometric factor
`(1 − ξ)²[ln(1 − ξ)]⁴ ≈ ξ⁴` (`droplet_ignition_geometry`), the equation (13.2.22),
`(1/ε)θ″ = −Da m̃²Ỹ_OỸ_F e^{−T̃_a/T̃}/ξ⁴`, is `θ″ = −Δ(χ − θ)χ⁻⁴e^{θ−β_vχ}` (13.2.28) with
`Δ = [m̃/(T̃∞²/T̃_a)]²Da Ỹ_{O,∞}e^{−T̃_a/T̃∞}` (13.2.31). Here `A = e^{−T̃_a/T̃∞}` and `Eθ = e^{θ−β_vχ}`. -/
theorem droplet_ignition_inner {ε χ θ θ0 θ2 Da m YO A Eθ Tinf Ta bv T YF : ℝ} (hε : ε ≠ 0)
    (hχ : χ ≠ 0) (hεT : ε = Tinf ^ 2 / Ta)
    (hT : T = Tinf + ε * (θ - bv * χ)) (hF : T + YF = (1 - bv) * (ε * χ) + Tinf) :
    (Tinf + ε * (θ0 - bv * 0) = Tinf ↔ θ0 = 0) ∧ YF = ε * (χ - θ) ∧
      (1 / ε * θ2 = -(Da * m ^ 2 * (YO * YF) * (A * Eθ) / (ε * χ) ^ 4) ↔
        θ2 = -((m / (Tinf ^ 2 / Ta)) ^ 2 * Da * YO * A) * (χ - θ) / χ ^ 4 * Eθ) := by
  have hYF : YF = ε * (χ - θ) := by linear_combination hF - hT
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; ring⟩, hYF, ?_⟩
  · have h' : ε * θ0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hε
  · rw [hYF, ← hεT]
    exact iff_of_sub_eq_mul (one_div_ne_zero hε) (by field_simp_ring)

/-- Eq. (13.2.28): the Arrhenius factor of the inner region. With `εT̃_a = T̃∞²`,
`e^{−T̃_a/[T̃∞ + ε(θ − β_vχ)]} = e^{−T̃_a/T̃∞}e^{(θ − β_vχ)/(1 + ε(θ − β_vχ)/T̃∞)}`
(`Limit.arrhenius_perturbation`), and the exponent of the second factor tends to `θ − β_vχ` as `ε → 0`. -/
theorem droplet_ignition_arrhenius {Tinf Ta ε θ bv χ : ℝ} (hT : Tinf ≠ 0) (hε : ε * Ta = Tinf ^ 2)
    (h : Tinf + ε * (θ - bv * χ) ≠ 0) :
    exp (-Ta / (Tinf + ε * (θ - bv * χ)))
        = exp (-Ta / Tinf) * exp ((θ - bv * χ) / (1 + ε * (θ - bv * χ) / Tinf)) ∧
      Tendsto (fun ε : ℝ => (θ - bv * χ) / (1 + ε * (θ - bv * χ) / Tinf)) (𝓝 0)
        (𝓝 (θ - bv * χ)) := by
  refine ⟨Limit.arrhenius_perturbation hT hε h, ?_⟩
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  have h1 : Tendsto (fun ε : ℝ => (θ - bv * χ) / (1 + ε * (θ - bv * χ) / Tinf)) (𝓝 0)
      (𝓝 ((θ - bv * χ) / (1 + 0 * (θ - bv * χ) / Tinf))) :=
    tendsto_const_nhds.div (((hid.mul_const (θ - bv * χ)).div_const Tinf).const_add 1)
      (by simp)
  rwa [show (θ - bv * χ) / (1 + 0 * (θ - bv * χ) / Tinf) = θ - bv * χ by simp] at h1

/-- Eqs. (13.2.22) and (13.2.28): the geometric factor of the spherical geometry. For fixed `χ ≠ 0`,
`(1 − εχ)²[ln(1 − εχ)/(εχ)]⁴ → 1` as `ε → 0`, so near the ambience `(1 − ξ)²[ln(1 − ξ)]⁴ ∼ ξ⁴`, which
gives the factor `χ⁻⁴` of (13.2.28). -/
theorem droplet_ignition_geometry {χ : ℝ} (hχ : χ ≠ 0) :
    Tendsto (fun ε : ℝ => (1 - ε * χ) ^ 2 * (Real.log (1 - ε * χ) / (ε * χ)) ^ 4) (𝓝[≠] 0)
      (𝓝 1) := by
  have hlog : Tendsto (fun t : ℝ => t⁻¹ * Real.log (1 + t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
  have hmap : Tendsto (fun ε : ℝ => -(ε * χ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun ε : ℝ => -(ε * χ)) (𝓝 0) (𝓝 (-(0 * χ))) :=
        (tendsto_id.mul_const χ).neg
      rw [zero_mul, neg_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      show -(ε * χ) ≠ 0
      exact neg_ne_zero.mpr (mul_ne_zero hε0 hχ)
  have h2 : Tendsto (fun ε : ℝ => Real.log (1 - ε * χ) / (ε * χ)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have h3 := (hlog.comp hmap).neg
    refine h3.congr fun ε => ?_
    show -((-(ε * χ))⁻¹ * Real.log (1 + -(ε * χ))) = Real.log (1 - ε * χ) / (ε * χ)
    rw [← sub_eq_add_neg]
    ring
  have hc : Tendsto (fun ε : ℝ => 1 - ε * χ) (𝓝[≠] 0) (𝓝 (1 - 0 * χ)) :=
    ((tendsto_id.mul_const χ).const_sub 1).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun ε : ℝ => (1 - ε * χ) ^ 2 * (Real.log (1 - ε * χ) / (ε * χ)) ^ 4) (𝓝[≠] 0)
      (𝓝 ((1 - 0 * χ) ^ 2 * (-1) ^ 4)) := (hc.pow 2).mul (h2.pow 4)
  rwa [show (1 - 0 * χ) ^ 2 * (-1 : ℝ) ^ 4 = 1 by ring] at h4

/-- Eqs. (13.2.29)–(13.2.30), matching: the outer solution `T̃ = T̃∞ − β_vξ + εc₁(1 − ξ/ξ_s)` has the
constant slope `−β_v − εc₁/ξ_s`, keeps `T̃(ξ_s) = T̃∞ − β_vξ_s = T̃_s`, and, written in `χ`, differs from the
inner solution `T̃∞ + ε(θ − β_vχ)` by `ε(θ − c₁) + ε²c₁χ/ξ_s`, so matching gives `θ(∞) = c₁` and
`(dθ/dχ)_∞ = 0` (13.2.30). -/
theorem droplet_ignition_matching {Tinf bv ε c1 θ χ ξs : ℝ} (hξs : ξs ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun ξ => Tinf - bv * ξ + ε * c1 * (1 - ξ / ξs)) (-bv - ε * c1 / ξs) ξ ∧
      Tinf - bv * ξs + ε * c1 * (1 - ξs / ξs) = Tinf - bv * ξs ∧
      (Tinf + ε * (θ - bv * χ)) - (Tinf - bv * (ε * χ) + ε * c1 * (1 - ε * χ / ξs))
        = ε * (θ - c1) + ε ^ 2 * c1 * χ / ξs := by
  refine ⟨?_, by rw [div_self hξs]; ring, by ring⟩
  have h := (((hasDerivAt_id' ξ).const_mul bv).const_sub Tinf).add
    ((((hasDerivAt_id' ξ).div_const ξs).const_sub 1).const_mul (ε * c1))
  exact h.congr_deriv (by ring)

/-- Eq. (13.2.33): at the flame sheet, (13.2.23)–(13.2.24) with `Ỹ_O = Ỹ_F = 0` give
`Ỹ_{O,∞}(1 − ξ_f) = ξ_f`, that is, `1 − ξ_f = 1/(1 + Ỹ_{O,∞})` and `ln(1 − ξ_f) = −ln(1 + Ỹ_{O,∞})`. The
effective Damköhler number of (13.2.22) at the flame, `Da m̃²/[(1 − ξ_f)²ln⁴(1 − ξ_f)]`, in Liñán's
`δ = 4Δ/(1 + Ỹ_{O,∞})²` with `Δ = ε³Da_{eff}e^{−T̃_a/T̃_f}` (Section 9.3.4, `ε = T̃_f²/T̃_a`), gives
`δ = 4ε³m̃²[ln(1 + Ỹ_{O,∞})]⁻⁴Da e^{−T̃_a/T̃_f}`, which is (13.2.33). Here `E = e^{−T̃_a/T̃_f}`. -/
theorem droplet_extinction_damkohler {Y ε Da m E : ℝ} (hY : 0 < Y) :
    Y * (1 - Y / (1 + Y)) = Y / (1 + Y) ∧ 1 - Y / (1 + Y) = 1 / (1 + Y) ∧
      Real.log (1 - Y / (1 + Y)) = -Real.log (1 + Y) ∧
      4 * (ε ^ 3 * (Da * m ^ 2 / ((1 - Y / (1 + Y)) ^ 2 * Real.log (1 - Y / (1 + Y)) ^ 4)) * E)
          / (1 + Y) ^ 2
        = 4 * ε ^ 3 * m ^ 2 / Real.log (1 + Y) ^ 4 * Da * E := by
  have h1 : (1 : ℝ) + Y ≠ 0 := by linarith
  have hL : Real.log (1 + Y) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have e1 : 1 - Y / (1 + Y) = 1 / (1 + Y) := by field_simp_ring
  have e2 : Real.log (1 / (1 + Y)) = -Real.log (1 + Y) := by rw [one_div, Real.log_inv]
  refine ⟨by field_simp_ring, e1, by rw [e1, e2], ?_⟩
  have key : ∀ P L : ℝ, P ≠ 0 →
      4 * (ε ^ 3 * (Da * m ^ 2 / ((1 / P) ^ 2 * (-L) ^ 4)) * E) / P ^ 2
        = 4 * ε ^ 3 * m ^ 2 / L ^ 4 * Da * E := by
    intro P L hP
    linear_combination (4 * ε ^ 3 * Da * m ^ 2 * E * (L ^ 4)⁻¹ * (P⁻¹⁻¹ * P⁻¹ + 1))
      * mul_inv_cancel₀ (inv_ne_zero hP)
  rw [e1, e2]
  exact key _ _ h1

/-! ### Section 13.3: multicomponent droplets -/

/-- Eqs. (13.3.2)–(13.3.4): the profile `Y = a + b(r² + 6Dt)` solves the liquid-phase diffusion equation
`∂Y/∂t = r⁻²∂(Dr²∂Y/∂r)/∂r` (13.3.2): `∂Y/∂t = 6Db`, `∂Y/∂r = 2br`, and `∂(Dr² · 2br)/∂r = 6Dbr²`; it takes
the initial profile `a + br²` (13.3.3) and has `∂Y/∂r = 0` at the center (13.3.4). -/
theorem liquid_diffusion_polynomial {D a b r t : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t => a + b * (r ^ 2 + 6 * D * t)) (6 * D * b) t ∧
      HasDerivAt (fun r => a + b * (r ^ 2 + 6 * D * t)) (2 * b * r) r ∧
      HasDerivAt (fun r => D * r ^ 2 * (2 * b * r)) (6 * D * b * r ^ 2) r ∧
      1 / r ^ 2 * (6 * D * b * r ^ 2) = 6 * D * b ∧
      2 * b * 0 = 0 ∧ a + b * (r ^ 2 + 6 * D * 0) = a + b * r ^ 2 := by
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h3 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  refine ⟨?_, ?_, ?_, by field_simp_ring, by ring, by ring⟩
  · have h := ((((hasDerivAt_id' t).const_mul (6 * D)).const_add (r ^ 2)).const_mul b).const_add a
    exact h.congr_deriv (by ring)
  · have h := ((h2.add_const (6 * D * t)).const_mul b).const_add a
    exact h.congr_deriv (by ring)
  · have e : (fun r : ℝ => D * r ^ 2 * (2 * b * r)) = fun r => 2 * D * b * r ^ 3 := by
      funext y
      ring
    rw [e]
    exact (h3.const_mul (2 * D * b)).congr_deriv (by ring)

/-- Eqs. (13.3.2) and (13.3.4), integrated over the droplet: the diffusive flux `F = Dr²∂Y/∂r` vanishes at
the center (13.3.4), so `∫₀^{r_s}r²∂Y/∂t dr = ∫₀^{r_s}∂F/∂r dr = F(r_s)`: the content of species `i` changes
only through the flux at the surface. -/
theorem liquid_species_balance {F F' : ℝ → ℝ} {rs : ℝ} (hrs : 0 ≤ rs)
    (hF : ∀ r ∈ Icc 0 rs, HasDerivAt F (F' r) r) (hint : IntervalIntegrable F' volume 0 rs)
    (h0 : F 0 = 0) : ∫ r in (0 : ℝ)..rs, F' r = F rs := by
  have hF' : ∀ x ∈ uIcc 0 rs, HasDerivAt F (F' x) x := by
    rw [Set.uIcc_of_le hrs]
    exact hF
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF' hint, h0, sub_zero]

/-- Eq. (13.3.6), Raoult's law: with `p_{i,s} = X_{ℓ,i,s}p_{i,s,pure}` and `Σ_iX_{ℓ,i,s} = 1`, the surface
vapor pressure `p_s = Σ_ip_{i,s}` is a mean of the pure-component vapor pressures, between the smallest
and the largest of them. -/
theorem raoult_bounds {ι : Type*} (s : Finset ι) (X P : ι → ℝ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (hsum : ∑ i ∈ s, X i = 1) {Pmin Pmax : ℝ} (hmin : ∀ i ∈ s, Pmin ≤ P i)
    (hmax : ∀ i ∈ s, P i ≤ Pmax) :
    Pmin ≤ ∑ i ∈ s, X i * P i ∧ ∑ i ∈ s, X i * P i ≤ Pmax := by
  constructor
  · calc Pmin = ∑ i ∈ s, X i * Pmin := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i ∈ s, X i * P i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hX i hi)
  · calc ∑ i ∈ s, X i * P i ≤ ∑ i ∈ s, X i * Pmax :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hX i hi)
      _ = Pmax := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Eq. (13.3.7): if the droplet keeps its initial composition, the liquid mass of species `i` is
`Y_{ℓ,i,o}M(t)`, so its gasification rate is `Y_{ℓ,i,o}dM/dt` and the fractional rate is
`ε_i = Y_{ℓ,i,o}`; equivalently, a constant `ε_i` that gasifies all of species `i` together with the
droplet satisfies `Y_{ℓ,i,o}M_o − ε_iM_o = 0`, so `ε_i = Y_{ℓ,i,o}`. -/
theorem fractional_rate_initial {M : ℝ → ℝ} {M' t Yio ε M0 : ℝ} (hM : HasDerivAt M M' t)
    (hM' : M' ≠ 0) (hM0 : M0 ≠ 0) :
    HasDerivAt (fun t => Yio * M t) (Yio * M') t ∧ Yio * M' / M' = Yio ∧
      (Yio * M0 - ε * (M0 - 0) = 0 → ε = Yio) := by
  refine ⟨hM.const_mul Yio, by field_simp_ring, fun h => ?_⟩
  have h2 : (Yio - ε) * M0 = 0 := by linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_right hM0
  linarith

/-- Eqs. (13.3.7)–(13.3.8): with `q_v = Σε_iq_{v,i}`, `q_c = Σε_iq_{c,i}`, `σ_O = Σε_iσ_{O,i}` in the
single-component transfer number (6.4.31), `B_{h,c} = [c_p(T∞ − T_s) + (Y_{O,∞}/σ_O)q_c]/q_v`, and
`ε_i = Y_{ℓ,i,o}` (13.3.7), the transfer number is (13.3.8). -/
theorem multicomponent_transfer_number {ι : Type*} (s : Finset ι) (ε Yo qv qc σ : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = Yo i) (cp Tinf Ts YOinf : ℝ) :
    (cp * (Tinf - Ts) + YOinf / (∑ i ∈ s, ε i * σ i) * ∑ i ∈ s, ε i * qc i) /
        ∑ i ∈ s, ε i * qv i
      = (cp * (Tinf - Ts) + YOinf / (∑ i ∈ s, Yo i * σ i) * ∑ i ∈ s, Yo i * qc i) /
        ∑ i ∈ s, Yo i * qv i := by
  have h1 : ∀ f : ι → ℝ, ∑ i ∈ s, ε i * f i = ∑ i ∈ s, Yo i * f i := fun f =>
    Finset.sum_congr rfl fun i hi => by rw [hε i hi]
  rw [h1 σ, h1 qc, h1 qv]

/-! ### Section 13.4: carbon particles -/

/-- The spherical convective–diffusive operator of (13.4.1)–(13.4.2) at a point,
`L̃(φ) = (m̃/r̃²)dφ/dr̃ − r̃⁻²d(r̃²dφ/dr̃)/dr̃`, from `dφ = dφ/dr̃` and `dflux = d(r̃²dφ/dr̃)/dr̃`. -/
noncomputable def carbonOp (m r dφ dflux : ℝ) : ℝ := m / r ^ 2 * dφ - dflux / r ^ 2

/-- Eqs. (13.4.1)–(13.4.2): with the scaled gas-phase rate `w̃_g` of CO + ½O₂ → CO₂,
`L̃(Ỹ_CO) = L̃(Ỹ_O2) = −w̃_g`, `L̃(Ỹ_CO2) = w̃_g`, and `L̃(T̃) = w̃_g` (13.4.2); `L̃` is linear, so the coupling
functions `Ỹ_CO + Ỹ_CO2`, `Ỹ_O2 + Ỹ_CO2`, and `Ỹ_CO2 − T̃` satisfy `L̃ = 0` (13.4.1). -/
theorem carbon_gas_coupling {m r a1 b1 a2 b2 a3 b3 a4 b4 w : ℝ}
    (hCO : carbonOp m r a1 b1 = -w) (hO2 : carbonOp m r a2 b2 = -w)
    (hCO2 : carbonOp m r a3 b3 = w) (hT : carbonOp m r a4 b4 = w) :
    carbonOp m r (a1 + a3) (b1 + b3) = 0 ∧ carbonOp m r (a2 + a3) (b2 + b3) = 0 ∧
      carbonOp m r (a3 - a4) (b3 - b4) = 0 := by
  unfold carbonOp at *
  exact ⟨by linear_combination hCO + hCO2, by linear_combination hO2 + hCO2,
    by linear_combination hCO2 - hT⟩

/-- Eqs. (13.4.1) and (13.4.10)–(13.4.12): the coordinate `ξ = (e^{−m̃/r̃} − e^{−m̃})/(1 − e^{−m̃})` solves
`L̃(ξ) = 0`: its flux `r̃²dξ/dr̃ = m̃e^{−m̃/r̃}/(1 − e^{−m̃})` (`carbon_xi`) has the derivative
`(m̃/r̃²)r̃²dξ/dr̃`. Hence every `a + bξ` solves (13.4.1). -/
theorem carbon_xi_solves {m r : ℝ} (hr : r ≠ 0) (hD : 1 - exp (-m) ≠ 0) :
    r ^ 2 * (exp (-m / r) * (m / r ^ 2) / (1 - exp (-m))) = m * exp (-m / r) / (1 - exp (-m)) ∧
      HasDerivAt (fun r => m * exp (-m / r) / (1 - exp (-m)))
        (m * (exp (-m / r) * (m / r ^ 2)) / (1 - exp (-m))) r ∧
      carbonOp m r (exp (-m / r) * (m / r ^ 2) / (1 - exp (-m)))
        (m * (exp (-m / r) * (m / r ^ 2)) / (1 - exp (-m))) = 0 := by
  have h1 : HasDerivAt (fun r => -m / r) (m / r ^ 2) r :=
    ((hasDerivAt_const r (-m)).div (hasDerivAt_id' r) hr).congr_deriv (by field_simp_ring)
  refine ⟨by field_simp_ring, (h1.exp.const_mul m).div_const _, ?_⟩
  unfold carbonOp
  ring

/-- Eq. (13.4.3): a coupling function `a + bξ` takes the surface value `a` at `r̃ = 1` and tends to
`a + b` as `r̃ → ∞`, so the surface values and the ambient values `Ỹ_{CO,∞} = 0`, `Ỹ_{O2,∞}`, `Ỹ_{CO2,∞}`,
`T̃∞` of (13.4.3) fix `a` and `b` (`carbon_coupling`). -/
theorem carbon_coupling_bc {m a b : ℝ} (hm : 0 < m) :
    a + b * ((exp (-m / 1) - exp (-m)) / (1 - exp (-m))) = a ∧
      Tendsto (fun r : ℝ => a + b * ((exp (-m / r) - exp (-m)) / (1 - exp (-m)))) atTop
        (𝓝 (a + b)) := by
  obtain ⟨h0, hlim, -, -⟩ := carbon_xi hm
  refine ⟨by rw [h0, mul_zero, add_zero], ?_⟩
  have h := (hlim.const_mul b).const_add a
  rwa [mul_one] at h

/-- Eqs. (13.4.4)–(13.4.5): surface conservation of CO, `mY_{CO,s} − 4πr_s²ρD(dY_CO/dr)_s = m_CO` (13.4.4)
with `m_CO = (W_CO/W_C)(m_{C,1} + 2m_{C,2})`, divided by `4πρDr_s(W_CO/W_C)`, is
`m̃Ỹ_{CO,s} − (dỸ_CO/dr̃)₁ = m̃_{C,1} + 2m̃_{C,2}` (13.4.5), with `m̃ = m/(4πρDr_s)`, `Ỹ_CO = Y_CO/δ`, and
`δ = W_CO/W_C`. -/
theorem carbon_surface_CO {m Ys dYdr rs ρD δ mC1 mC2 : ℝ} (hrs : rs ≠ 0) (hρD : ρD ≠ 0)
    (hδ : δ ≠ 0) :
    m * Ys - 4 * π * rs ^ 2 * ρD * dYdr = δ * (mC1 + 2 * mC2) ↔
      m / (4 * π * ρD * rs) * (Ys / δ) - rs * dYdr / δ
        = mC1 / (4 * π * ρD * rs) + 2 * (mC2 / (4 * π * ρD * rs)) := by
  have hπ := Real.pi_ne_zero
  have hK : 4 * π * ρD * rs * δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hπ) hρD) hrs) hδ
  exact iff_of_sub_eq_mul hK (by field_simp_ring)

/-- Eq. (13.4.21), the frozen limit: for slow kinetics (`β ≈ m̃`, `k₁, k₂ ≪ 1`), the frozen rate
`Ỹ_{O2,∞}k₁/(1 + m̃ + k₁) + Ỹ_{CO2,∞}k₂/(1 + m̃ + k₂)` differs from its leading term
`Ỹ_{O2,∞}k₁ + Ỹ_{CO2,∞}k₂` by a nonnegative amount of at most `(m̃ + k₁)Ỹ_{O2,∞}k₁ + (m̃ + k₂)Ỹ_{CO2,∞}k₂`. -/
theorem carbon_surface_limit_frozen {m k1 k2 YO2 YCO2 : ℝ} (hm : 0 ≤ m) (hk1 : 0 ≤ k1)
    (hk2 : 0 ≤ k2) (hY1 : 0 ≤ YO2) (hY2 : 0 ≤ YCO2) :
    0 ≤ (YO2 * k1 + YCO2 * k2) - (YO2 / (1 + m + k1) * k1 + YCO2 / (1 + m + k2) * k2) ∧
      (YO2 * k1 + YCO2 * k2) - (YO2 / (1 + m + k1) * k1 + YCO2 / (1 + m + k2) * k2)
        ≤ (m + k1) * (YO2 * k1) + (m + k2) * (YCO2 * k2) := by
  have hd1 : 0 < 1 + m + k1 := by linarith
  have hd2 : 0 < 1 + m + k2 := by linarith
  have hd1' := hd1.ne'
  have hd2' := hd2.ne'
  have e : (YO2 * k1 + YCO2 * k2) - (YO2 / (1 + m + k1) * k1 + YCO2 / (1 + m + k2) * k2)
      = YO2 * k1 * (m + k1) / (1 + m + k1) + YCO2 * k2 * (m + k2) / (1 + m + k2) := by
    field_simp_ring
  have a1 : 0 ≤ YO2 * k1 * (m + k1) := mul_nonneg (mul_nonneg hY1 hk1) (by linarith)
  have a2 : 0 ≤ YCO2 * k2 * (m + k2) := mul_nonneg (mul_nonneg hY2 hk2) (by linarith)
  rw [e]
  constructor
  · exact add_nonneg (div_nonneg a1 hd1.le) (div_nonneg a2 hd2.le)
  · have b1 : YO2 * k1 * (m + k1) / (1 + m + k1) ≤ YO2 * k1 * (m + k1) :=
      div_le_self a1 (by linarith)
    have b2 : YCO2 * k2 * (m + k2) / (1 + m + k2) ≤ YCO2 * k2 * (m + k2) :=
      div_le_self a2 (by linarith)
    linarith

/-- Eqs. (13.4.21)–(13.4.22), the attached and detached flames: exactly,
`[(Ỹ_{O2,∞} − 2β)/(1 + β)]k₁ + [(Ỹ_{CO2,∞} + β)/(1 + β)]k₂ = Ỹ_{O2,∞}k₁ + Ỹ_{CO2,∞}k₂ − β(…)/(1 + β)` and
`[(Ỹ_{O2,∞} + Ỹ_{CO2,∞} − β)/(1 + β)]k₂ = (Ỹ_{O2,∞} + Ỹ_{CO2,∞})k₂ − β(…)/(1 + β)`, so as `β → 0` the rates
(13.4.18) and (13.4.15) tend to `Ỹ_{O2,∞}k₁ + Ỹ_{CO2,∞}k₂` (13.4.21) and `(Ỹ_{O2,∞} + Ỹ_{CO2,∞})k₂`
(13.4.22). -/
theorem carbon_surface_limit_flames {β k1 k2 YO2 YCO2 : ℝ} (h1 : 1 + β ≠ 0) :
    (YO2 - 2 * β) / (1 + β) * k1 + (YCO2 + β) / (1 + β) * k2
        = YO2 * k1 + YCO2 * k2 - β * (YO2 * k1 + YCO2 * k2 + 2 * k1 - k2) / (1 + β) ∧
      (YO2 + YCO2 - β) / (1 + β) * k2
        = (YO2 + YCO2) * k2 - β * (YO2 + YCO2 + 1) * k2 / (1 + β) ∧
      Tendsto (fun b : ℝ => (YO2 - 2 * b) / (1 + b) * k1 + (YCO2 + b) / (1 + b) * k2) (𝓝 0)
        (𝓝 (YO2 * k1 + YCO2 * k2)) ∧
      Tendsto (fun b : ℝ => (YO2 + YCO2 - b) / (1 + b) * k2) (𝓝 0) (𝓝 ((YO2 + YCO2) * k2)) := by
  refine ⟨by field_simp_ring, by field_simp_ring, ?_, ?_⟩
  · have hb : Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0) := tendsto_id
    have hden : Tendsto (fun b : ℝ => 1 + b) (𝓝 0) (𝓝 (1 + 0)) := hb.const_add 1
    have t1 : Tendsto (fun b : ℝ => (YO2 - 2 * b) / (1 + b) * k1 + (YCO2 + b) / (1 + b) * k2)
        (𝓝 0) (𝓝 ((YO2 - 2 * 0) / (1 + 0) * k1 + (YCO2 + 0) / (1 + 0) * k2)) :=
      ((((hb.const_mul 2).const_sub YO2).div hden (by norm_num)).mul_const k1).add
        (((hb.const_add YCO2).div hden (by norm_num)).mul_const k2)
    rwa [show (YO2 - 2 * 0) / (1 + 0) * k1 + (YCO2 + 0) / (1 + 0) * k2 = YO2 * k1 + YCO2 * k2 by
      ring] at t1
  · have hb : Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0) := tendsto_id
    have hden : Tendsto (fun b : ℝ => 1 + b) (𝓝 0) (𝓝 (1 + 0)) := hb.const_add 1
    have t2 : Tendsto (fun b : ℝ => (YO2 + YCO2 - b) / (1 + b) * k2) (𝓝 0)
        (𝓝 ((YO2 + YCO2 - 0) / (1 + 0) * k2)) :=
      ((hb.const_sub (YO2 + YCO2)).div hden (by norm_num)).mul_const k2
    rwa [show (YO2 + YCO2 - 0) / (1 + 0) * k2 = (YO2 + YCO2) * k2 by ring] at t2

/-! ### Section 13.7: formulation of spray combustion -/

/-- Eq. (13.7.1), integrated over droplet size: in a spatially uniform spray without forces, the spray
equation is `∂f/∂t + ∂(ṙ_sf)/∂r_s = S`; if the size flux `F = ṙ_sf` vanishes at `r_s = 0` and as
`r_s → ∞`, then `∫₀^∞∂f/∂t dr_s = ∫₀^∞S dr_s`: droplets are created or destroyed only by the source. -/
theorem spray_number_balance {ft F F' S : ℝ → ℝ} (hc : ContinuousWithinAt F (Ici 0) 0)
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (F' r) r) (hF'i : IntegrableOn F' (Ioi 0))
    (hSi : IntegrableOn S (Ioi 0)) (h0 : F 0 = 0) (hinf : Tendsto F atTop (𝓝 0))
    (heq : ∀ r, ft r + F' r = S r) :
    ∫ r in Ioi (0 : ℝ), ft r = ∫ r in Ioi (0 : ℝ), S r := by
  have hft : ∀ r, ft r = S r - F' r := fun r => by linear_combination heq r
  simp only [hft]
  rw [integral_sub hSi hF'i, integral_Ioi_of_hasDerivAt_of_tendsto hc hd hF'i hinf, h0, sub_zero,
    sub_zero]

/-- Eq. (13.7.4): with the liquid volume fraction `φ = ∫(4/3)πr_s³f dr_s du`, `0 ≤ φ < 1`, the fluid density
is `ρ_f = ρ_g(1 − φ)`, so `ρ_f/ρ_g = 1 − φ`; the gas mass fraction `Z = ρ_f/(ρ_f + ρ_ℓφ)` of Section 13.9 then
lies in `(0, 1]`. -/
theorem void_fraction {ρg ρl φ ρf : ℝ} (hg : 0 < ρg) (hl : 0 < ρl) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hf : ρf = ρg * (1 - φ)) :
    ρf / ρg = 1 - φ ∧ 0 < ρf / (ρf + ρl * φ) ∧ ρf / (ρf + ρl * φ) ≤ 1 := by
  have hg' := hg.ne'
  have hρf : 0 < ρf := by rw [hf]; exact mul_pos hg (by linarith)
  have hlφ : 0 ≤ ρl * φ := mul_nonneg hl.le hφ0
  have hden : 0 < ρf + ρl * φ := by linarith
  have e1 : ρf / ρg = 1 - φ := by
    rw [hf]
    field_simp_ring
  refine ⟨e1, div_pos hρf hden, ?_⟩
  rw [div_le_one hden]
  linarith

/-- Eqs. (13.7.4)–(13.7.5) for a spatially uniform spray of size classes `k` with `n_k` droplets per volume
and radii `r_k(t)`: the gas gains mass at the rate `dρ_f/dt = −Σ_kn_kρ_ℓ4πr_k²ṙ_k` (13.7.5) at which the
liquid loses it, so the total mass `ρ_f + Σ_kn_kρ_ℓ(4/3)πr_k³` is conserved. -/
theorem spray_mass_exchange {ι : Type*} (s : Finset ι) {ρf : ℝ → ℝ} {r : ι → ℝ → ℝ}
    {ρf' t ρl : ℝ} {R n : ι → ℝ} (hρf : HasDerivAt ρf ρf' t)
    (hr : ∀ k ∈ s, HasDerivAt (r k) (R k) t)
    (hmass : ρf' = -∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k)) :
    HasDerivAt (fun t => ρf t + ∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3))) 0 t := by
  have hd : ∀ k ∈ s, HasDerivAt (fun t => n k * (ρl * (4 / 3 * π * r k t ^ 3)))
      (n k * (ρl * (4 * π * r k t ^ 2) * R k)) t := by
    intro k hk
    have h3 : HasDerivAt (fun t => r k t ^ 3) (3 * r k t ^ 2 * R k) t := by
      simpa using (hr k hk).pow 3
    exact (((h3.const_mul (4 / 3 * π)).const_mul ρl).const_mul (n k)).congr_deriv (by ring)
  refine (hρf.add (HasDerivAt.sum hd)).congr_deriv ?_
  rw [hmass]
  ring

/-- Eqs. (13.7.5)–(13.7.6) for a uniform spray (no pressure gradient or body force), in one velocity
component: droplets of class `k` have velocity `u_k` and acceleration `g_k`, and the gas momentum equation
is `ρ_f dv/dt = −Σ_kn_km_kg_k + cΣ_kn_kṁ_k(u_k − v)`, with `m_k = ρ_ℓ(4/3)πr_k³` and `ṁ_k = ρ_ℓ4πr_k²ṙ_k`.
The total momentum `ρ_fv + Σ_kn_km_ku_k` changes at the rate `(1 + c)Σ_kn_kṁ_k(u_k − v)`. It is conserved
for `c = −1`, the sign required by the mass that the gas receives with the droplet velocity; with the
sign `c = +1` printed in (13.7.6) it would change at twice that rate. -/
theorem spray_momentum_balance {ι : Type*} (s : Finset ι) {ρf v : ℝ → ℝ} {r u : ι → ℝ → ℝ}
    {ρf' v' t ρl c : ℝ} {R g n : ι → ℝ} (hρf : HasDerivAt ρf ρf' t) (hv : HasDerivAt v v' t)
    (hr : ∀ k ∈ s, HasDerivAt (r k) (R k) t) (hu : ∀ k ∈ s, HasDerivAt (u k) (g k) t)
    (hmass : ρf' = -∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k))
    (hmom : ρf t * v' = -∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3)) * g k
      + c * ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * (u k t - v t)) :
    HasDerivAt (fun t => ρf t * v t + ∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3)) * u k t)
      ((1 + c) * ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * (u k t - v t)) t := by
  have hd : ∀ k ∈ s, HasDerivAt (fun t => n k * (ρl * (4 / 3 * π * r k t ^ 3)) * u k t)
      (n k * (ρl * (4 * π * r k t ^ 2) * R k) * u k t
        + n k * (ρl * (4 / 3 * π * r k t ^ 3)) * g k) t := by
    intro k hk
    have h3 : HasDerivAt (fun t => r k t ^ 3) (3 * r k t ^ 2 * R k) t := by
      simpa using (hr k hk).pow 3
    exact ((((h3.const_mul (4 / 3 * π)).const_mul ρl).const_mul (n k)).mul (hu k hk)).congr_deriv
      (by ring)
  have e1 : ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * (u k t - v t)
      = ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * u k t
        - (∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k)) * v t := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ s, (n k * (ρl * (4 * π * r k t ^ 2) * R k) * u k t
        + n k * (ρl * (4 / 3 * π * r k t ^ 3)) * g k)
      = ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * u k t
        + ∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3)) * g k := Finset.sum_add_distrib
  refine ((hρf.mul hv).add (HasDerivAt.sum hd)).congr_deriv ?_
  rw [e2, hmass, hmom, e1]
  ring

/-- Eqs. (13.7.5) and (13.7.8) for a uniform spray without heat flux or pressure work: with droplets at a
fixed enthalpy `h_ℓ`, the gas energy `E_g` changes at the rate `−Σ_kn_km_kg_ku_k − Σ_kn_kṁ_k(h_ℓ + u_k²/2)` of
(13.7.8), so the total energy `E_g + Σ_kn_km_k(h_ℓ + u_k²/2)` is conserved. -/
theorem spray_energy_balance {ι : Type*} (s : Finset ι) {Eg : ℝ → ℝ} {r u : ι → ℝ → ℝ}
    {Eg' t ρl hl : ℝ} {R g n : ι → ℝ} (hE : HasDerivAt Eg Eg' t)
    (hr : ∀ k ∈ s, HasDerivAt (r k) (R k) t) (hu : ∀ k ∈ s, HasDerivAt (u k) (g k) t)
    (henergy : Eg' = -∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3)) * (g k * u k t)
      - ∑ k ∈ s, n k * (ρl * (4 * π * r k t ^ 2) * R k) * (hl + u k t ^ 2 / 2)) :
    HasDerivAt
      (fun t => Eg t + ∑ k ∈ s, n k * (ρl * (4 / 3 * π * r k t ^ 3)) * (hl + u k t ^ 2 / 2)) 0 t := by
  have hd : ∀ k ∈ s,
      HasDerivAt (fun t => n k * (ρl * (4 / 3 * π * r k t ^ 3)) * (hl + u k t ^ 2 / 2))
        (n k * (ρl * (4 * π * r k t ^ 2) * R k) * (hl + u k t ^ 2 / 2)
          + n k * (ρl * (4 / 3 * π * r k t ^ 3)) * (g k * u k t)) t := by
    intro k hk
    have h3 : HasDerivAt (fun t => r k t ^ 3) (3 * r k t ^ 2 * R k) t := by
      simpa using (hr k hk).pow 3
    have h2 : HasDerivAt (fun t => u k t ^ 2) (2 * u k t * g k) t := by
      simpa using (hu k hk).pow 2
    exact ((((h3.const_mul (4 / 3 * π)).const_mul ρl).const_mul (n k)).mul
      ((h2.div_const 2).const_add hl)).congr_deriv (by ring)
  refine (hE.add (HasDerivAt.sum hd)).congr_deriv ?_
  rw [Finset.sum_add_distrib, henergy]
  ring

/-- Eqs. (13.7.5) and (13.7.9): summed over species, with `Σ_iw_i = 0` and `Σ_iΩ_i = 1`, the
species sources `w_i − Ω_iM` of (13.7.9), `M = ∫ρ_ℓ4πr_s²ṙ_sf dr_s du`, add up to the mass source
`−M` of (13.7.5). Here `Ω_i` is the radial mass flux of species `i` per unit mass gasified. -/
theorem spray_species_sum {ι : Type*} (s : Finset ι) (w Ω : ι → ℝ) (M : ℝ)
    (hw : ∑ i ∈ s, w i = 0) (hΩ : ∑ i ∈ s, Ω i = 1) : ∑ i ∈ s, (w i - M * Ω i) = -M := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hΩ]
  ring

/-! ### Section 13.8: adiabatic spray vaporization -/

/-- Eqs. (13.8.1)–(13.8.3): with `m̃ = ln(1 + B_v)` (13.8.1) and `Y_s = (B_v + Y_g)/(1 + B_v)` (13.8.2), the
mass-transfer number `(Y_s − Y_g)/(1 − Y_s)` equals `B_v` and `e^{m̃} = 1 + B_v`; and without droplet heating
(`q_ℓ = 0`) the heat-transfer number (13.8.3) is `c_p(T_g − T_s)/q_v = T̃_g − T̃_s` with `T̃ = c_pT/q_v`. -/
theorem spray_transfer_numbers {B Ys Yg cp Tg Ts qv m : ℝ} (h1 : 0 < 1 + B) (hY : 1 - Ys ≠ 0)
    (hqv : qv ≠ 0) (hm : m = Real.log (1 + B)) (hYs : Ys = (B + Yg) / (1 + B)) :
    B = (Ys - Yg) / (1 - Ys) ∧ exp m = 1 + B ∧
      cp * (Tg - Ts) / (qv + 0) = cp * Tg / qv - cp * Ts / qv := by
  have h1' := h1.ne'
  refine ⟨?_, by rw [hm, Real.exp_log h1], by field_simp_ring⟩
  rw [eq_div_iff hY]
  rw [hYs]
  field_simp_ring

/-- Eq. (13.8.8): a Clausius–Clapeyron relation `Y_s = Ae^{−B/T_s}` (`A, B > 0`) increases strictly with the
droplet temperature. -/
theorem clausius_clapeyron_mono {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (fun T => A * exp (-B / T)) (Ioi 0) := by
  intro T1 hT1 T2 hT2 h12
  have hT1' : 0 < T1 := hT1
  have hT2' : 0 < T2 := hT2
  have h : -B / T1 < -B / T2 := by
    rw [div_lt_div_iff₀ hT1' hT2']
    nlinarith
  show A * exp (-B / T1) < A * exp (-B / T2)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hA

/-- Eqs. (13.8.6)–(13.8.9): complete vaporization needs `T_g* > T_s*` (13.8.6) and `Y_g* < Y_s* = Y_s(T_s*)`
(13.8.7); since `Y_s(T)` increases with `T` (13.8.8), it then also needs `Y_g* < Y_s(T_g*)` (13.8.9). -/
theorem spray_saturation_criterion {Ysat : ℝ → ℝ} {Tg Ts Yg : ℝ} (hmono : MonotoneOn Ysat (Ioi 0))
    (hTs : 0 < Ts) (hT : Ts < Tg) (hY : Yg < Ysat Ts) : Yg < Ysat Tg :=
  lt_of_lt_of_le hY (hmono hTs (lt_trans hTs hT) hT.le)

/-- Eq. (13.8.18): for a mixture of constant density in a channel of area `A`, continuity `ρuA = ρu_oA_o`
gives `ũÃ = 1` with `ũ = u/u_o` and `Ã = A/A_o`. -/
theorem quasi1d_continuity {ρ u A uo Ao : ℝ} (hρ : ρ ≠ 0) (huo : uo ≠ 0) (hAo : Ao ≠ 0)
    (h : ρ * u * A = ρ * uo * Ao) : u / uo * (A / Ao) = 1 := by
  have h2 : u * A = uo * Ao := by
    apply mul_left_cancel₀ hρ
    linear_combination h
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero huo hAo)]
  exact h2

/-- Eqs. (13.8.17)–(13.8.20): with `ũ = 1/Ã` (13.8.18), (13.8.17) is `R_s dR_s/dx̃ = −ln(1 + B_v)Ã`. Writing
`L(R_s) = ln(1 + B_v)` and the chamber function `C(x̃) = ∫₀^x̃Ã dx̃` (13.8.20), a size history with
`R_s(0) = 1` satisfies `∫_{R_s(x̃)}^1R/L(R) dR = C(x̃)`, which is (13.8.19). -/
theorem chamber_function {R R' A L : ℝ → ℝ} (hL : Continuous L) (hA : Continuous A)
    (hL0 : ∀ y, L y ≠ 0) (hR : ∀ x, HasDerivAt R (R' x) x)
    (hode : ∀ x, R x * R' x = -(L (R x) * A x)) (h0 : R 0 = 1) (x : ℝ) :
    ∫ y in (R x)..1, y / L y = ∫ z in (0 : ℝ)..x, A z := by
  have hg : Continuous fun y => y / L y := continuous_id.div hL hL0
  have hG : ∀ y, HasDerivAt (fun y => ∫ s in (1 : ℝ)..y, s / L s) (y / L y) y := fun y =>
    (hg.integral_hasStrictDerivAt 1 y).hasDerivAt
  have hC : ∀ x, HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, A z) (A x) x := fun x =>
    (hA.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF : ∀ x, HasDerivAt
      (fun x => -(∫ s in (1 : ℝ)..(R x), s / L s) - ∫ z in (0 : ℝ)..x, A z) 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => ∫ s in (1 : ℝ)..(R x), s / L s) (R x / L (R x) * R' x) x :=
      (hG (R x)).comp x (hR x)
    refine (h1.neg.sub (hC x)).congr_deriv ?_
    have hLx := hL0 (R x)
    have e : R x / L (R x) * R' x = R x * R' x / L (R x) := by ring
    rw [e, hode x]
    field_simp_ring
  have hc : (fun x => -(∫ s in (1 : ℝ)..(R x), s / L s) - ∫ z in (0 : ℝ)..x, A z) x
      = (fun x => -(∫ s in (1 : ℝ)..(R x), s / L s) - ∫ z in (0 : ℝ)..x, A z) 0 :=
    eq_of_hasDerivAt_zero' hF x 0
  simp only [h0, intervalIntegral.integral_same, neg_zero, sub_zero] at hc
  rw [intervalIntegral.integral_symm 1 (R x)]
  linarith

/-! ### Section 13.9: heterogeneous flames -/

/-- Eqs. (13.9.6)–(13.9.7): with `ρu = ρ_ou_o` and `nu = n_ou_o`, the ratio `n/ρ = n_o/ρ_o` is conserved. -/
theorem spray_conserved_ratio {ρ u n ρo uo no : ℝ} (hρ : ρ ≠ 0) (hρo : ρo ≠ 0) (huo : uo ≠ 0)
    (hf : ρ * u = ρo * uo) (hn : n * u = no * uo) : n / ρ = no / ρo := by
  rw [div_eq_div_iff hρ hρo]
  apply mul_right_cancel₀ huo
  linear_combination ρ * hn - n * hf

/-- Eq. (13.9.13): `K_c = [2(λ/c_p)/ρ_ℓ]ln{1 + [c_p(T_g − T_s) + q_cY_{O,g}/σ]/q_v}` increases strictly with
the numerator `N = c_p(T_g − T_s) + q_cY_{O,g}/σ`, hence with the gas temperature `T_g` and the oxygen
fraction `Y_{O,g}` of the spray interior. -/
theorem spray_burning_constant_mono {k ρl qv N1 N2 : ℝ} (hk : 0 < k) (hρl : 0 < ρl) (hqv : 0 < qv)
    (h12 : N1 < N2) (hB : 0 < 1 + N1 / qv) :
    2 * k / ρl * Real.log (1 + N1 / qv) < 2 * k / ρl * Real.log (1 + N2 / qv) := by
  have h : 1 + N1 / qv < 1 + N2 / qv := by
    have hd : 0 < (N2 - N1) / qv := div_pos (sub_pos.mpr h12) hqv
    have e : (N2 - N1) / qv = N2 / qv - N1 / qv := sub_div N2 N1 qv
    linarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hB h) (div_pos (by linarith) hρl)

/-- Eq. (13.9.14): `u/u_o = ρ_o/ρ` by `ρu = ρ_ou_o`; with `Z = ρ_f/ρ`, `ρ_o/ρ = (ρ_{f,o}/ρ_f)(Z/Z_o)`; and for an
ideal gas at fixed pressure and molecular weight (`ρ_gT_g = ρ_{g,o}T_{g,o}`), `ρ_{g,o}/ρ_g = T_g/T_{g,o}`. -/
theorem spray_velocity_ratio {u uo ρ ρo ρf ρfo ρg ρgo Tg Tgo : ℝ} (hρ : ρ ≠ 0)
    (huo : uo ≠ 0) (hρf : ρf ≠ 0) (hρfo : ρfo ≠ 0) (hρg : ρg ≠ 0) (hTgo : Tgo ≠ 0)
    (hf : ρ * u = ρo * uo) (hgas : ρg * Tg = ρgo * Tgo) :
    u / uo = ρo / ρ ∧ ρo / ρ = ρfo / ρf * ((ρf / ρ) / (ρfo / ρo)) ∧ ρgo / ρg = Tg / Tgo := by
  refine ⟨?_, by field_simp_ring, ?_⟩
  · rw [div_eq_div_iff huo hρ]
    linear_combination hf
  · rw [div_eq_div_iff hρg hTgo]
    linear_combination -hgas

/-- Eq. (13.9.17): the energy flux `ρ_fuh_g + ρ_ℓuh_ℓ + q_x`, with zero derivative, keeps its upstream
value; with `ρ_fu = fZ` and `ρ_ℓu = f(1 − Z)` it is `f[Zh_g + (1 − Z)h_ℓ + q_x/f]`. -/
theorem spray_energy_constant {E : ℝ → ℝ} (hE : ∀ x, HasDerivAt E 0 x) (x x0 : ℝ)
    {f Z hg hl qx : ℝ} (hf : f ≠ 0) :
    E x = E x0 ∧ f * Z * hg + f * (1 - Z) * hl + qx = f * (Z * hg + (1 - Z) * hl + qx / f) :=
  ⟨eq_of_hasDerivAt_zero' hE x x0, by field_simp_ring⟩

/-- Eqs. (13.9.18)–(13.9.21): with `h_{g,i} = h°_{g,i} + c_p(T_g − T°)` (13.9.20) and `Σ_iY_{g,i} = 1`, the gas
enthalpy (13.9.18) is `h_g = Σ_iY_{g,i}h°_{g,i} + c_p(T_g − T°)`; and the liquid enthalpy (13.9.19) with
`h°_ℓ = h°_{g,F} − q_v` (13.9.21) is `h_ℓ = h°_{g,F} − q_v + c_p(T_ℓ − T°)`. -/
theorem spray_enthalpies {ι : Type*} (s : Finset ι) (Y h0 : ι → ℝ) {cp Tg T0 hF qv Tl hl0 : ℝ}
    (hY : ∑ i ∈ s, Y i = 1) (hl : hl0 = hF - qv) :
    ∑ i ∈ s, Y i * (h0 i + cp * (Tg - T0)) = ∑ i ∈ s, Y i * h0 i + cp * (Tg - T0) ∧
      hl0 + cp * (Tl - T0) = hF - qv + cp * (Tl - T0) := by
  refine ⟨?_, by rw [hl]⟩
  rw [Finset.sum_congr rfl fun i _ => mul_add (Y i) (h0 i) (cp * (Tg - T0)),
    Finset.sum_add_distrib, ← Finset.sum_mul, hY, one_mul]

/-- Eq. (13.9.22): with Fick's law the heat flux is `q_x = −λ dT_g/dx − ρ_fDΣ_ih_{g,i}dY_{g,i}/dx`; since
`Σ_idY_{g,i}/dx = 0`, the sensible parts `c_p(T_g − T°)` of `h_{g,i}` drop out, leaving the heats of formation
`h°_{g,i}`. -/
theorem spray_heat_flux {ι : Type*} (s : Finset ι) (dY h0 : ι → ℝ) {lam dTg ρfD cp Tg T0 : ℝ}
    (hdY : ∑ i ∈ s, dY i = 0) :
    -(lam * dTg) - ρfD * ∑ i ∈ s, (h0 i + cp * (Tg - T0)) * dY i
      = -(lam * dTg) - ρfD * ∑ i ∈ s, h0 i * dY i := by
  rw [Finset.sum_congr rfl fun i _ => add_mul (h0 i) (cp * (Tg - T0)) (dY i),
    Finset.sum_add_distrib, ← Finset.mul_sum, hdY, mul_zero, add_zero]

/-- Eq. (13.9.23): the integrated energy balance `Zh_g + (1 − Z)h_ℓ + q_x/f = Z_oh_{g,o} + (1 − Z_o)h_{ℓ,o}`
(the upstream gradients vanish), with the enthalpies of `spray_enthalpies` and the flux of
`spray_heat_flux`, is (13.9.23). Here `SY = Σ_ih°_{g,i}Y_{g,i}` and `SdY = Σ_ih°_{g,i}dY_{g,i}/dx`. -/
theorem spray_energy_integrated {SY SYo SdY Z Zo cp Tg Tgo Tl Tlo T0 hF qv lam dTg ρfD f : ℝ}
    (h : Z * (SY + cp * (Tg - T0)) + (1 - Z) * (hF - qv + cp * (Tl - T0))
        + (-(lam * dTg) - ρfD * SdY) / f
      = Zo * (SYo + cp * (Tgo - T0)) + (1 - Zo) * (hF - qv + cp * (Tlo - T0))) :
    SY * Z - Z * (hF - qv) + cp * (Tl - Tlo) + Z * cp * (Tg - Tl) - lam / f * dTg - ρfD / f * SdY
      = SYo * Zo - Zo * (hF - qv) + Zo * cp * (Tgo - Tlo) := by
  linear_combination h

/-- Eqs. (13.9.24)–(13.9.25): substituting the species relation (13.9.16),
`(ρ_fD/f)dY_{g,i}/dx = Z(Y_{g,i} − Ω_i) − Z_o(Y_{g,i,o} − Ω_i)`, into (13.9.23), with the heat of reaction
`q_c = h°_{g,F} − Σ_ih°_{g,i}Ω_i`, gives
`(λ/f)dT_g/dx = Z(c_pT_g − q′) − Z_o(c_pT_{g,o} − q′_o) + c_p(T_ℓ − T_{ℓ,o})` with
`q′ = q_c − q_v + c_pT_ℓ` (13.9.25). -/
theorem spray_energy_reduction {ι : Type*} (s : Finset ι) (h0 Y Yo Ω dY : ι → ℝ)
    {Z Zo cp Tg Tgo Tl Tlo lam f ρfD dTg hF qv qc : ℝ}
    (hsp : ∀ i ∈ s, ρfD / f * dY i = Z * (Y i - Ω i) - Zo * (Yo i - Ω i))
    (hqc : qc = hF - ∑ i ∈ s, h0 i * Ω i)
    (h23 : (∑ i ∈ s, h0 i * Y i) * Z - Z * (hF - qv) + cp * (Tl - Tlo) + Z * cp * (Tg - Tl)
        - lam / f * dTg - ρfD / f * ∑ i ∈ s, h0 i * dY i
      = (∑ i ∈ s, h0 i * Yo i) * Zo - Zo * (hF - qv) + Zo * cp * (Tgo - Tlo)) :
    lam / f * dTg = Z * (cp * Tg - (qc - qv + cp * Tl)) - Zo * (cp * Tgo - (qc - qv + cp * Tlo))
      + cp * (Tl - Tlo) := by
  have hterm : ∀ i ∈ s, ρfD / f * (h0 i * dY i)
      = Z * (h0 i * Y i) - Z * (h0 i * Ω i) - Zo * (h0 i * Yo i) + Zo * (h0 i * Ω i) := by
    intro i hi
    have h := hsp i hi
    linear_combination h0 i * h
  have e1 : ρfD / f * ∑ i ∈ s, h0 i * dY i
      = Z * ∑ i ∈ s, h0 i * Y i - Z * ∑ i ∈ s, h0 i * Ω i - Zo * ∑ i ∈ s, h0 i * Yo i
        + Zo * ∑ i ∈ s, h0 i * Ω i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e1] at h23
  rw [hqc]
  linear_combination -h23

/-- Eq. (13.9.28): along the flame, `T_g = Θ(Z(x))`; dividing (13.9.24), `(λ/f)dT_g/dx = N`, by
`(λ/f)dZ/dx = F` gives `dT_g/dZ = N/F`, with `F = F(T_g, Z)` from `spray_F_function`. -/
theorem spray_temperature_slope {Θ Z Tg : ℝ → ℝ} {Θ' Z' T' x lam f N F : ℝ}
    (hΘ : HasDerivAt Θ Θ' (Z x)) (hZ : HasDerivAt Z Z' x) (hTg : HasDerivAt Tg T' x)
    (hT : ∀ x, Tg x = Θ (Z x)) (h24 : lam / f * T' = N) (h11 : lam / f * Z' = F) (hF : F ≠ 0) :
    Θ' = N / F := by
  have hc : HasDerivAt Tg (Θ' * Z') x := by
    have e : Tg = fun x => Θ (Z x) := funext hT
    rw [e]
    exact hΘ.comp x hZ
  have hT' : T' = Θ' * Z' := hTg.unique hc
  rw [eq_div_iff hF, ← h11, ← h24, hT']
  ring

/-- Eqs. (13.9.11), (13.9.13)–(13.9.14), and (13.9.28): with `u = u_o(T_g/T_o)(Z/Z_o)` (13.9.14) and
`K_c = 2(λ/c_p)L/ρ_ℓ`, `L = ln(1 + B)` (13.9.13), the rate (13.9.11) in its corrected form,
`dZ/dx = [2πρ_ℓu_on_or_{s,o}/(fu)]K_cR_s`, gives `(λ/f)dZ/dx = [4πλ²n_or_{s,o}/(c_pf²)](Z_o/Z)(T_o/T_g)R_sL`,
the function `F(T_g, Z)` of (13.9.28) with `R_s = [(1 − Z)/(1 − Z_o)]^{1/3}`. -/
theorem spray_F_function {ρl uo no ro f u Kc Rs lam cp L To Tg Z Zo dZdx : ℝ} (hρl : ρl ≠ 0)
    (huo : uo ≠ 0) (hf : f ≠ 0) (hTg : Tg ≠ 0) (hZ : Z ≠ 0)
    (hcp : cp ≠ 0) (hu : u = uo * (Tg / To) * (Z / Zo)) (hK : Kc = 2 * (lam / cp) * L / ρl)
    (h11 : dZdx = 2 * π * ρl * uo * no * ro / (f * u) * Kc * Rs) :
    lam / f * dZdx = 4 * π * lam ^ 2 * no * ro / (cp * f ^ 2) * (Zo / Z) * (To / Tg) * Rs * L := by
  rw [h11, hu, hK]
  field_simp_ring

/-- Eqs. (13.9.29)–(13.9.33): the gaseous flux `f²_gas ∼ (λ/c_p)w ∼ (λ/c_p)e^{−T_a/T_ad}` (13.9.29) and the
heterogeneous flux `f²_SHS ∼ (λ/c_p)K_c` (13.9.30) with `K_c = (2ρ_BD/ρ_A)ln(1 + Y_B/σ_O)` (13.9.31) and
`D = D_oe^{−T_d/T}` (13.9.32) are both of the form `Ce^{−E/T_ad}`: `f²_SHS = C_SHSe^{−T_d/T_ad}` (13.9.33), and
`ln(Ce^{−Ey})` has derivative `−E` with respect to `y = 1/T_ad`, so `T_d` plays the part of `T_a`. -/
theorem shs_flux_scaling {k ρB ρA D0 Td Tad L C E y : ℝ} (hC : 0 < C) :
    k * (2 * ρB * (D0 * exp (-Td / Tad)) / ρA * L) = k * (2 * ρB * D0 / ρA * L) * exp (-Td / Tad) ∧
      HasDerivAt (fun y => Real.log (C * exp (-E * y))) (-E) y := by
  refine ⟨by ring, ?_⟩
  have e : (fun y => Real.log (C * exp (-E * y))) = fun y => Real.log C + -E * y := by
    funext y
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [e]
  exact ((hasDerivAt_id' y).const_mul (-E)).const_add (Real.log C) |>.congr_deriv (by ring)

end LawCP.TwoPhase
