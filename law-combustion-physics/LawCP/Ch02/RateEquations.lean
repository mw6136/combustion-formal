import LawCP.Ch02.Kinetics
import LawCP.Ch02.Mechanisms

/-!
# Rate equations (Law, Sections 2.1–2.4)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Further relations of Sections 2.1–2.4, alongside `LawCP.Ch02.Kinetics` and
`LawCP.Ch02.Mechanisms` (which this file imports): the reversible and global rates, the
steady-state and partial-equilibrium relations, collision theory, transition-state theory, the
high-pressure rate of chemically activated reactions, and the hydrogen–halogen chain.

## Main results

* `netRate`, `netRate_no_products` — the net rate, Eq. (2.1.6), of the forward and backward
  reactions (2.1.1) and (2.1.5), and its forward limit, Eq. (2.1.10).
* `methane_global_balance` — the global reaction `CH₄ + 2O₂ → CO₂ + 2H₂O` conserves C, H, and O,
  Eq. (2.1.11).
* `multistep_element_conservation` — the multistep scheme, Eqs. (2.1.12)–(2.1.13), conserves
  every element that each of its reactions conserves.
* `steady_state_balance`, `partial_equilibrium_iff` — the steady-state approximation and partial
  equilibrium, Eqs. (2.1.15)–(2.1.18).
* `global_rate_pressure` — the one-step overall rate, Eqs. (2.1.22)–(2.1.23), and its pressure
  scaling.
* `collisionFrequency`, `collision_rate_constant`, `steric_factor_le` — the collision frequency,
  the collision-theory rate constant, and the steric factor, Eqs. (2.2.8)–(2.2.12) and (2.2.16).
* `transition_state_steady` — the transition-state scheme, Eqs. (2.2.17)–(2.2.21), with the
  activated complex in steady state.
* `activated_high_pressure_value` — the high-pressure rate constant of a chemically activated
  reaction with single-collision stabilization, Eqs. (2.3.27)–(2.3.29).
* `direct_HX_rate`, `halogen_atom_conservation` — the direct path `H₂ + X₂ → 2HX` and the
  conservation of H and X atoms in the hydrogen–halogen chain, Eqs. (2.4.1)–(2.4.6).
-/

open Real

noncomputable section

namespace LawCP
namespace RateEqs

variable {ι : Type*} [Fintype ι]

/-! ### Section 2.1 -/

/-- Eqs. (2.1.5)–(2.1.6): the net rate of the forward reaction (2.1.1) and its backward reaction
(2.1.5), `ω = k_f ∏cᵢ^{ν′ᵢ} − k_b ∏cᵢ^{ν″ᵢ}`. -/
def netRate (kf kb : ℝ) (c ν1 ν2 : ι → ℝ) : ℝ := kf * ∏ i, c i ^ ν1 i - kb * ∏ i, c i ^ ν2 i

/-- Eq. (2.1.10): if some product with `ν″ⱼ > 0` is absent (`cⱼ = 0`), the backward rate vanishes
and the net rate is the forward rate `k_f ∏cᵢ^{ν′ᵢ}`. -/
theorem netRate_no_products {kf kb : ℝ} {c ν1 ν2 : ι → ℝ} {j : ι} (hc : c j = 0)
    (hν : 0 < ν2 j) : netRate kf kb c ν1 ν2 = Kinetics.massActionRate kf c ν1 := by
  have h0 : ∏ i, c i ^ ν2 i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hc]; exact Real.zero_rpow hν.ne')
  unfold netRate Kinetics.massActionRate
  rw [h0]
  ring

/-- Eq. (2.1.11): the global reaction `CH₄ + 2O₂ → CO₂ + 2H₂O` conserves C, H, and O (rows C, H,
O; columns CH₄, O₂, CO₂, H₂O; the second vector is `ν″ − ν′`). -/
theorem methane_global_balance :
    ∀ j : Fin 3, ∑ i : Fin 4,
      (![![1, 0, 1, 0], ![4, 0, 0, 2], ![0, 2, 2, 1]] : Fin 3 → Fin 4 → ℤ) j i
        * (![-1, -2, 1, 2] : Fin 4 → ℤ) i = 0 := by
  decide

/-- Eqs. (2.1.12)–(2.1.14): for `K` reactions (2.1.12) with the rates (2.1.13), the species
production rates `ω̂ᵢ = Σₖ (ν″ᵢₖ − ν′ᵢₖ)ωₖ` conserve every element that each reaction conserves. -/
theorem multistep_element_conservation {κ ε : Type*} [Fintype κ] (η : ι → ε → ℝ)
    (ν1 ν2 : ι → κ → ℝ) (hcons : ∀ j k, ∑ i, η i j * (ν2 i k - ν1 i k) = 0)
    (kf kb : κ → ℝ) (c : ι → ℝ) (j : ε) :
    ∑ i, η i j * (∑ k, (ν2 i k - ν1 i k)
      * netRate (kf k) (kb k) c (fun i => ν1 i k) (fun i => ν2 i k)) = 0 :=
  Kinetics.element_production_zero η (fun i k => ν2 i k - ν1 i k) hcons
    (fun k => netRate (kf k) (kb k) c (fun i => ν1 i k) (fun i => ν2 i k)) j

/-- Eqs. (2.1.15)–(2.1.17): the steady-state approximation. If `dcᵢ/dt = ω̂⁺ᵢ − ω̂⁻ᵢ` (2.1.15) is
small compared with the production rate, `|dcᵢ/dt| ≤ ε ω̂⁺ᵢ` (2.1.16), then production and
consumption balance to relative order `ε`; for `ε = 0`, `ω̂⁺ᵢ = ω̂⁻ᵢ` (2.1.17). -/
theorem steady_state_balance {dc wp wm ε : ℝ} (h15 : dc = wp - wm) (h16 : |dc| ≤ ε * wp) :
    |wp - wm| ≤ ε * wp ∧ (ε = 0 → wp = wm) := by
  rw [← h15]
  refine ⟨h16, fun hε => ?_⟩
  rw [hε, zero_mul] at h16
  have h0 : dc = 0 := abs_nonpos_iff.mp h16
  linarith

/-- Eq. (2.1.18): a reaction in partial equilibrium, `k_f ∏cᵢ^{ν′ᵢ} = k_b ∏cᵢ^{ν″ᵢ}`, has zero net
rate and, for positive concentrations, `∏cᵢ^{ν″ᵢ}/∏cᵢ^{ν′ᵢ} = k_f/k_b`. -/
theorem partial_equilibrium_iff {kf kb : ℝ} {c ν1 ν2 : ι → ℝ} (hkb : kb ≠ 0)
    (hc : ∀ i, 0 < c i) :
    kf * ∏ i, c i ^ ν1 i = kb * ∏ i, c i ^ ν2 i ↔
      netRate kf kb c ν1 ν2 = 0 ∧ (∏ i, c i ^ ν2 i) / (∏ i, c i ^ ν1 i) = kf / kb := by
  have hP : 0 < ∏ i, c i ^ ν1 i := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) _
  unfold netRate
  constructor
  · intro h
    refine ⟨by linarith, ?_⟩
    rw [div_eq_div_iff hP.ne' hkb]
    linarith
  · rintro ⟨h, -⟩
    linarith

/-- Eqs. (2.1.22)–(2.1.23): the one-step overall reaction `Fuel + Oxidizer → Products` with the
empirical rate `ω = k ∏cᵢ^{nᵢ}`. With `cᵢ = Xᵢ a`, `a = p/(R°T)`, the rate scales with the
pressure as `p^{Σnᵢ}`: `ω = k ∏Xᵢ^{nᵢ} a^{Σnᵢ}`. -/
theorem global_rate_pressure {k a : ℝ} {X n : ι → ℝ} (ha : 0 < a) (hX : ∀ i, 0 ≤ X i) :
    Kinetics.massActionRate k (fun i => X i * a) n = k * (∏ i, X i ^ n i) * a ^ (∑ i, n i) := by
  unfold Kinetics.massActionRate
  rw [Real.rpow_sum_of_pos ha, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (hX i) ha.le

/-! ### Section 2.2 -/

/-- Eq. (2.2.8): the collision frequency `Zᵢⱼ = πσᵢⱼ² nᵢnⱼ (8k°T/(πmᵢⱼ))^{1/2}`. -/
def collisionFrequency (σ ni nj kB T m : ℝ) : ℝ :=
  π * σ ^ 2 * ni * nj * Real.sqrt (8 * kB * T / (π * m))

/-- Eqs. (2.2.9)–(2.2.12): with the Boltzmann fractions `nᵢ* = nᵢ e^{−Eᵢ*/(R°T)}` (2.2.9), the
frequency (2.2.10) of collisions between energetic molecules is `Z*ᵢⱼ = Zᵢⱼ e^{−E_a/(R°T)}` with
`E_a = Eᵢ* + Eⱼ*` (2.2.11). Identifying `Z*ᵢⱼ` with `−dnᵢ/dt = k nᵢnⱼ` (2.2.12) gives the
collision-theory rate constant `k = πσ²(8k°T/(πm))^{1/2} e^{−E_a/(R°T)}`. -/
theorem collision_rate_constant {σ ni nj kB T m R Ei Ej Ea kr : ℝ} (hEa : Ea = Ei + Ej)
    (hni : ni ≠ 0) (hnj : nj ≠ 0)
    (h12 : collisionFrequency σ (ni * exp (-Ei / (R * T))) (nj * exp (-Ej / (R * T))) kB T m
      = kr * ni * nj) :
    collisionFrequency σ (ni * exp (-Ei / (R * T))) (nj * exp (-Ej / (R * T))) kB T m
        = collisionFrequency σ ni nj kB T m * exp (-Ea / (R * T)) ∧
      kr = π * σ ^ 2 * Real.sqrt (8 * kB * T / (π * m)) * exp (-Ea / (R * T)) := by
  have hexp : exp (-Ei / (R * T)) * exp (-Ej / (R * T)) = exp (-Ea / (R * T)) := by
    rw [← Real.exp_add, hEa]
    congr 1
    ring
  have h1 : collisionFrequency σ (ni * exp (-Ei / (R * T))) (nj * exp (-Ej / (R * T))) kB T m
      = collisionFrequency σ ni nj kB T m * exp (-Ea / (R * T)) := by
    unfold collisionFrequency
    rw [← hexp]
    ring
  refine ⟨h1, ?_⟩
  rw [h1] at h12
  unfold collisionFrequency at h12
  have hz : (kr - π * σ ^ 2 * Real.sqrt (8 * kB * T / (π * m)) * exp (-Ea / (R * T)))
      * (ni * nj) = 0 := by
    linear_combination -h12
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero hni hnj))

/-- Eq. (2.2.16): the steric factor `ψ ≤ 1` reduces the frequency factor, `A = Zψ ≤ Z`, and hence
the rate. -/
theorem steric_factor_le {Z ψ E : ℝ} (hZ : 0 ≤ Z) (hψ : ψ ≤ 1) (hE : 0 ≤ E) :
    Z * ψ * E ≤ Z * E := by
  nlinarith [mul_le_mul_of_nonneg_left hψ (mul_nonneg hZ hE)]

/-- Eqs. (2.2.17)–(2.2.21): in the transition-state scheme `Σν′ᵢRᵢ ⇌ R‡ → products` (2.2.17)–(2.2.18),
the steady state of (2.2.20) gives `c‡ = k₁f P/(k₁b + k₂)` (`P = ∏cⱼ^{ν′ⱼ}`), and (2.2.19) becomes
`dc_{Rᵢ}/dt = −ν′ᵢ k₂(k₁f/(k₁b + k₂)) P`. This is the partial-equilibrium rate `−ν′ᵢ k₂K‡P`,
`K‡ = k₁f/k₁b` (2.2.21), reduced by the factor `1 − k₂/(k₁b + k₂)`, which tends to one for
`k₂ ≪ k₁b`. -/
theorem transition_state_steady {ν k1f k1b k2 P cdag : ℝ} (hk1b : k1b ≠ 0)
    (hd : k1b + k2 ≠ 0) (h20 : k1f * P - k1b * cdag - k2 * cdag = 0) :
    -ν * k1f * P + ν * k1b * cdag = -ν * (k2 * k1f / (k1b + k2)) * P ∧
      k2 * k1f / (k1b + k2) = k2 * (k1f / k1b) * (1 - k2 / (k1b + k2)) := by
  have hc : cdag = k1f * P / (k1b + k2) := by
    rw [eq_div_iff hd]
    linear_combination -h20
  constructor
  · rw [hc]
    field_simp_ring
  · field_simp_ring

/-! ### Section 2.3 -/

/-- Eqs. (2.3.27)–(2.3.29): with single-collision stabilization, `k₃ = πσ²(8k°T/(πm))^{1/2}` (2.3.27),
and breakup within one vibration, `k₂ = k°T/h°` (2.3.28), the high-pressure rate constant (2.3.29)
`k = k₂k₁f/(k₃c_M)` is `k°T k₁f/(h° πσ²(8k°T/(πm))^{1/2} c_M)`. -/
theorem activated_high_pressure_value {kB T h σ m k1f cM k2 k3 : ℝ}
    (h27 : k3 = π * σ ^ 2 * Real.sqrt (8 * kB * T / (π * m))) (h28 : k2 = kB * T / h) :
    k2 * k1f / (k3 * cM)
      = kB * T * k1f / (h * (π * σ ^ 2 * Real.sqrt (8 * kB * T / (π * m))) * cM) := by
  rw [h27, h28]
  ring

/-! ### Section 2.4 -/

/-- Eq. (2.4.1): the direct path `H₂ + X₂ → 2HX` with `ω = k₀[H₂][X₂]` produces HX at
`d[HX]/dt = 2k₀[H₂][X₂]` (`ν″ − ν′ = 2` for HX, as in (2.1.2)). -/
theorem direct_HX_rate (k0 H2 X2 : ℝ) :
    (2 - 0) * Kinetics.massActionRate k0 ![H2, X2] ![1, 1] = 2 * k0 * H2 * X2 := by
  simp only [Kinetics.massActionRate, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Real.rpow_one]
  ring

/-- Eqs. (2.4.2)–(2.4.6): the five rate equations of the hydrogen–halogen chain conserve the H and
X atoms, `2d[H₂]/dt + d[H]/dt + d[HX]/dt = 0` and `2d[X₂]/dt + d[X]/dt + d[HX]/dt = 0`. -/
theorem halogen_atom_conservation {k1f k1b k2f k2b k3f H X H2 X2 HX M dH2 dX2 dH dX dHX : ℝ}
    (e2 : dH2 = -k2f * X * H2 + k2b * H * HX)
    (e3 : dX2 = -k1f * X2 * M - k3f * H * X2 + k1b * X ^ 2 * M)
    (e4 : dH = k2f * X * H2 - k3f * H * X2 - k2b * H * HX)
    (e5 : dX = 2 * k1f * X2 * M - k2f * X * H2 + k3f * H * X2 + k2b * H * HX
      - 2 * k1b * X ^ 2 * M)
    (e6 : dHX = k2f * X * H2 + k3f * H * X2 - k2b * H * HX) :
    2 * dH2 + dH + dHX = 0 ∧ 2 * dX2 + dX + dHX = 0 := by
  constructor
  · rw [e2, e4, e6]
    ring
  · rw [e3, e5, e6]
    ring

end RateEqs
end LawCP
