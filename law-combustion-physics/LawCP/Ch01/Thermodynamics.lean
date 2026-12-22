import LawCP.Ch01.Equilibrium
import LawCP.Ch01.Energy
import LawCP.Ch01.Stoichiometry

/-!
# Thermodynamic relations (Law, Sections 1.2–1.4)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Further relations of Sections 1.2–1.4, alongside `LawCP.Ch01.Equilibrium`, `LawCP.Ch01.Energy`,
and `LawCP.Ch01.Stoichiometry` (which this file imports): the total differential, the partial
molar derivatives, the Euler and Gibbs–Duhem relations, phase and multiple-reaction equilibria,
the CHON system, and the sensible energy and enthalpy as integrals of the heat capacities.

## Main results

* `total_differential` — the total differential of `E(S, V, Nᵢ)` as a chain rule, Eq. (1.2.5).
* `partial_molar_equal` — the equal partial molar derivatives, Eq. (1.2.10).
* `sum_mu_dN_nonpos`, `sum_mu_dN_eq_zero`, `phase_equilibrium` — `Σ μᵢ dNᵢ ≤ 0` for a closed
  system, with equality in equilibrium, and `μ̄_ℓ = μ̄_g` at phase equilibrium,
  Eqs. (1.2.11)–(1.2.12) and (1.2.18).
* `gibbs_euler`, `gibbs_duhem` — Euler's relation from homogeneity, Eq. (1.2.20), and the
  Gibbs–Duhem equation, Eq. (1.2.21).
* `multiple_equilibria_iff` — the multiple-reaction equilibria, Eqs. (1.2.42)–(1.2.43).
* `chonBalance`, `chonEquilibrium` — the element balances and equilibrium relations of the CHON
  system, Eqs. (1.3.1)–(1.3.3).
* `shift_from_dissociation`, `rich_NO_partialPressure` — the water–gas constant from the two
  dissociation constants, and NO in rich mixtures, Eqs. (1.3.10)–(1.3.11) and (1.3.14).
* `heat_capacity_modes`, `sensible_eq_integral` — the heat capacity as the sum over the modes,
  and the sensible energy or enthalpy as an integral, Eqs. (1.4.7)–(1.4.10) and (1.4.12)–(1.4.14).
* `acetylene_decomposition` — the heat of the decomposition `C₂H₂ → 2C(gr) + H₂`, Eq. (1.4.21),
  from Table 1.3; the book's `−54.2` [kcal/mol] is the JANAF value (see the corrigendum in the
  README).
-/

open Real

noncomputable section

namespace LawCP
namespace ChemThermo

/-! ### Section 1.2 -/

/-- Eq. (1.2.5): the total differential. Take the state coordinates `z = (S, V, N₁, …, N_k)` as a
vector `z : Fin m → ℝ`. If `E` has the Fréchet derivative `L` at `z(τ)` along a path with
`z′(τ) = dz`, then `dE/dτ = Σⱼ (∂E/∂zⱼ) dzⱼ`, where `∂E/∂zⱼ = L eⱼ` is the partial derivative with
the other coordinates fixed. -/
theorem total_differential {m : ℕ} {E : (Fin m → ℝ) → ℝ} {L : (Fin m → ℝ) →L[ℝ] ℝ}
    {z : ℝ → Fin m → ℝ} {dz : Fin m → ℝ} {τ : ℝ} (hE : HasFDerivAt E L (z τ))
    (hz : HasDerivAt z dz τ) :
    HasDerivAt (fun t => E (z t)) (∑ j, dz j * L (fun i => if j = i then 1 else 0)) τ := by
  have h := hE.comp_hasDerivAt τ hz
  have e : L dz = ∑ j, dz j * L (fun i => if j = i then 1 else 0) :=
    LinearMap.pi_apply_eq_sum_univ (L : (Fin m → ℝ) →ₗ[ℝ] ℝ) dz
  rw [e] at h
  exact h

/-- Eq. (1.2.10): along a path on which only `Nᵢ` changes (`dNⱼ = 0` for `j ≠ i`, `dNᵢ = 1`) and
`dE = T dS − p dV + Σ μⱼ dNⱼ` (1.2.6), the rates of change of `E` at fixed `S, V`, of
`H = E + pV` at fixed `S, p`, of `A = E − TS` at fixed `T, V`, and of `G = E + pV − TS` at fixed
`T, p` all equal `μᵢ`: `(∂E/∂Nᵢ)_{S,V} = (∂H/∂Nᵢ)_{S,p} = (∂A/∂Nᵢ)_{T,V} = (∂G/∂Nᵢ)_{T,p} = μᵢ`. -/
theorem partial_molar_equal {k : ℕ} {E S V p T : ℝ → ℝ} {μ dN : Fin k → ℝ}
    {τ dS dV dp dT : ℝ} (i : Fin k) (hdN : ∀ j, dN j = if j = i then 1 else 0)
    (hE : HasDerivAt E (T τ * dS - p τ * dV + ∑ j, μ j * dN j) τ)
    (hp : HasDerivAt p dp τ) (hV : HasDerivAt V dV τ) (hT : HasDerivAt T dT τ)
    (hS : HasDerivAt S dS τ) :
    (dS = 0 → dV = 0 → HasDerivAt E (μ i) τ) ∧
      (dS = 0 → dp = 0 → HasDerivAt (fun t => E t + p t * V t) (μ i) τ) ∧
      (dT = 0 → dV = 0 → HasDerivAt (fun t => E t - T t * S t) (μ i) τ) ∧
      (dT = 0 → dp = 0 → HasDerivAt (fun t => E t + p t * V t - T t * S t) (μ i) τ) := by
  have hsum : ∑ j, μ j * dN j = μ i := by simp [hdN]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact hE.congr_deriv (by rw [h1, h2, hsum]; ring)
  · exact (Equilibrium.enthalpy_differential hE hp hV).congr_deriv (by rw [h1, h2, hsum]; ring)
  · exact (Equilibrium.helmholtz_differential hE hT hS).congr_deriv (by rw [h1, h2, hsum]; ring)
  · exact (Equilibrium.gibbs_differential hE hp hV hT hS).congr_deriv
      (by rw [h1, h2, hsum]; ring)

/-- Eq. (1.2.11): the first law `δQ = dE + p dV`, the second law `δQ ≤ T dS`, and (1.2.6) give
`Σ μᵢ dNᵢ ≤ 0` for a closed system. -/
theorem sum_mu_dN_nonpos {k : ℕ} {δQ dE p dV T dS : ℝ} {μ dN : Fin k → ℝ}
    (h1 : δQ = dE + p * dV) (h2 : δQ ≤ T * dS)
    (h6 : dE = T * dS - p * dV + ∑ i, μ i * dN i) : ∑ i, μ i * dN i ≤ 0 := by
  linarith

/-- Eq. (1.2.12): in equilibrium (a reversible change, `δQ = T dS`), `Σ μᵢ dNᵢ = 0`. -/
theorem sum_mu_dN_eq_zero {k : ℕ} {δQ dE p dV T dS : ℝ} {μ dN : Fin k → ℝ}
    (h1 : δQ = dE + p * dV) (h2 : δQ = T * dS)
    (h6 : dE = T * dS - p * dV + ∑ i, μ i * dN i) : ∑ i, μ i * dN i = 0 := by
  linarith

/-- Eq. (1.2.18): for the phase change `M_ℓ ⇌ M_g` (`ν′ = (1, 0)`, `ν″ = (0, 1)`), the criterion
`Σ μᵢ dNᵢ = 0` with `dN = (−dξ, dξ)`, `dξ ≠ 0`, gives `μ̄_ℓ = μ̄_g`. This is also the equilibrium of
the phase change `M(liquid) ⇌ M(gas)` of Eq. (6.3.18). -/
theorem phase_equilibrium {μl μg dξ : ℝ} (hξ : dξ ≠ 0)
    (h : μl * (-1 * dξ) + μg * (1 * dξ) = 0) : μl = μg := by
  have h' : (μg - μl) * dξ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h'' | h''
  · linarith
  · exact absurd h'' hξ

/-- Eq. (1.2.20): Euler's relation. At fixed `T` and `p`, `G` is homogeneous of degree one in the
mole numbers, `G(cN) = cG(N)`; if it has the Fréchet derivative `L` at `N`, then
`G = Σ Nᵢ μ̄ᵢ` with `μ̄ᵢ = (∂G/∂Nᵢ)_{T,p} = L eᵢ`. -/
theorem gibbs_euler {k : ℕ} {G : (Fin k → ℝ) → ℝ} {L : (Fin k → ℝ) →L[ℝ] ℝ} {N : Fin k → ℝ}
    (hG : HasFDerivAt G L N) (hhom : ∀ c : ℝ, G (c • N) = c * G N) :
    G N = ∑ i, N i * L (fun j => if i = j then 1 else 0) := by
  have hc : HasDerivAt (fun c : ℝ => c • N) N 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const N
  have hG1 : HasFDerivAt G L ((1 : ℝ) • N) := by rwa [one_smul]
  have h1 : HasDerivAt (fun c : ℝ => G (c • N)) (L N) 1 := hG1.comp_hasDerivAt 1 hc
  have h2 : HasDerivAt (fun c : ℝ => G (c • N)) (G N) 1 := by
    have e : (fun c : ℝ => G (c • N)) = fun c => c * G N := funext hhom
    rw [e]
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (G N)
  rw [← h1.unique h2]
  exact LinearMap.pi_apply_eq_sum_univ (L : (Fin k → ℝ) →ₗ[ℝ] ℝ) N

/-- Eq. (1.2.21), the Gibbs–Duhem equation: along a path with `dG = −S dT + V dp + Σ μᵢ dNᵢ`
(1.2.9) and `G = Σ μᵢNᵢ` (1.2.20) at every point, `Σ Nᵢ dμᵢ = −S dT + V dp`. -/
theorem gibbs_duhem {k : ℕ} {G S V : ℝ → ℝ} {μ N : Fin k → ℝ → ℝ} {dμ dN : Fin k → ℝ}
    {τ dT dp : ℝ} (hG : HasDerivAt G (-S τ * dT + V τ * dp + ∑ i, μ i τ * dN i) τ)
    (hμ : ∀ i, HasDerivAt (μ i) (dμ i) τ) (hN : ∀ i, HasDerivAt (N i) (dN i) τ)
    (heuler : ∀ t, G t = ∑ i, μ i t * N i t) :
    ∑ i, N i τ * dμ i = -S τ * dT + V τ * dp := by
  have hsum : HasDerivAt (fun t => ∑ i, μ i t * N i t) (∑ i, (dμ i * N i τ + μ i τ * dN i)) τ :=
    HasDerivAt.sum fun i _ => (hμ i).mul (hN i)
  have e : G = fun t => ∑ i, μ i t * N i t := funext heuler
  rw [e] at hG
  have h := hG.unique hsum
  rw [Finset.sum_add_distrib] at h
  have hc : ∑ i, dμ i * N i τ = ∑ i, N i τ * dμ i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-- Eqs. (1.2.42)–(1.2.43): for `K` reactions with coefficients `dν_k = ν″_k − ν′_k`, each reaction
is in equilibrium exactly when its own relation `∏ pᵢ^(dν_{k,i}) = K_{p,k}(T)` holds. -/
theorem multiple_equilibria_iff {ι κ : Type*} [Fintype ι] {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {dν : κ → ι → ℝ} {μ0 p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (∀ k, ∑ i, dν k i * (μ0 i + R * T * Real.log (p i)) = 0) ↔
      ∀ k, ∏ i, p i ^ dν k i = Equilibrium.Kp R T (dν k) μ0 :=
  forall_congr' fun _ => Equilibrium.equilibrium_iff_prod_eq_Kp hR hT hp

/-! ### Section 1.3 -/

/-- Eq. (1.3.2): conservation of C, H, O, and N for `φC₃H₈ + 5(O₂ + 3.76N₂)` producing the thirteen
species of (1.3.1) (moles of CO₂, CO, C(g), C(gr), H₂O, H₂, H, OH, O₂, O, NO, N₂, N). -/
def chonBalance (φ CO2 CO Cg Cgr H2O H2 H OH O2 O NO N2 N : ℝ) : Prop :=
  3 * φ = CO2 + CO + Cg + Cgr ∧ 8 * φ = 2 * H2 + 2 * H2O + OH + H ∧
    10 = 2 * O2 + H2O + 2 * CO2 + CO + OH + O + NO ∧ 188 / 5 = 2 * N2 + N + NO

/-- Eqs. (1.3.1)–(1.3.2): the complete-combustion products of a lean mixture,
`3φCO₂ + 4φH₂O + 5(1 − φ)O₂ + 18.8N₂` (1.3.7), satisfy the element balance with all minor
species absent. -/
theorem lean_products_balance (φ : ℝ) :
    chonBalance φ (3 * φ) 0 0 0 (4 * φ) 0 0 0 (5 * (1 - φ)) 0 0 (94 / 5) 0 := by
  unfold chonBalance
  refine ⟨by ring, by ring, by ring, by norm_num⟩

/-- Eq. (1.3.3): the nine equilibrium relations of the CHON system, one for the formation of each
product from C(gr), H₂, O₂, and N₂ (solid carbon enters only through `K_p`, as in (1.2.41)). With the
four balances (1.3.2) they are thirteen equations for the thirteen unknowns. -/
def chonEquilibrium (K : Fin 9 → ℝ) (pCO2 pCO pCg pH2O pH2 pH pOH pO2 pO pNO pN2 pN : ℝ) :
    Prop :=
  pCO2 = K 0 * pO2 ∧ pCO = K 1 * Real.sqrt pO2 ∧ pCg = K 2 ∧ pH2O = K 3 * pH2 * Real.sqrt pO2 ∧
    pH = K 4 * Real.sqrt pH2 ∧ pOH = K 5 * Real.sqrt pH2 * Real.sqrt pO2 ∧
    pO = K 6 * Real.sqrt pO2 ∧ pNO = K 7 * Real.sqrt pN2 * Real.sqrt pO2 ∧
    pN = K 8 * Real.sqrt pN2

/-- Eq. (1.3.3): a relation with one half-order reactant is the product form (1.2.30) (with a
condensed reactant such as C(gr), the form (1.2.40)), `p · q^(−1/2) = K ⟺ p = K√q` (for example
`C(gr) + ½O₂ ⇌ CO` or `½O₂ ⇌ O`). -/
theorem half_order_form {p q K : ℝ} (hq : 0 < q) :
    p * q ^ (-(1 / 2 : ℝ)) = K ↔ p = K * Real.sqrt q := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
  constructor
  · intro h
    rw [← h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- Eqs. (1.3.9)–(1.3.11): the dissociation constants `K₁₀ = p_CO√p_O₂/p_CO₂` (1.3.10) and
`K₁₁ = p_H₂√p_O₂/p_H₂O` (1.3.11) give the water–gas constant (1.3.9),
`K₁₀/K₁₁ = p_CO p_H₂O/(p_CO₂ p_H₂)`; any two of the three relations imply the third. -/
theorem shift_from_dissociation {pCO pO2 pCO2 pH2 pH2O K10 K11 : ℝ} (hO2 : 0 < pO2)
    (hCO2 : pCO2 ≠ 0) (hH2 : pH2 ≠ 0)
    (h10 : K10 = pCO * Real.sqrt pO2 / pCO2) (h11 : K11 = pH2 * Real.sqrt pO2 / pH2O) :
    K10 / K11 = pCO * pH2O / (pCO2 * pH2) := by
  have hs : Real.sqrt pO2 ≠ 0 := (Real.sqrt_pos.mpr hO2).ne'
  rw [h10, h11]
  field_simp_ring

/-- Eq. (1.3.14): in a rich mixture NO is found from `H₂O + ½N₂ ⇌ H₂ + NO`,
`K_p = p_H₂ p_NO/(p_H₂O√p_N₂)`, that is, `p_NO = K_p p_H₂O √p_N₂/p_H₂`. -/
theorem rich_NO_partialPressure {K pH2 pNO pH2O pN2 : ℝ} (hH2 : pH2 ≠ 0) (hH2O : pH2O ≠ 0)
    (hN2 : 0 < pN2) :
    K = pH2 * pNO / (pH2O * Real.sqrt pN2) ↔ pNO = K * pH2O * Real.sqrt pN2 / pH2 := by
  have hs : Real.sqrt pN2 ≠ 0 := (Real.sqrt_pos.mpr hN2).ne'
  constructor
  · intro h
    rw [h]
    field_simp_ring
  · intro h
    rw [h]
    field_simp_ring

/-! ### Section 1.4 -/

/-- Eqs. (1.4.7)–(1.4.8): with `ēˢ = ē_trans + ē_rot + ē_vib + ē_elec`, the heat capacity
`c̄_v = ∂ēˢ/∂T` is the sum of the heat capacities of the four modes. -/
theorem heat_capacity_modes {et er ev ee : ℝ → ℝ} {ct cr cv ce T : ℝ} (ht : HasDerivAt et ct T)
    (hr : HasDerivAt er cr T) (hv : HasDerivAt ev cv T) (he : HasDerivAt ee ce T) :
    HasDerivAt (fun T => et T + er T + ev T + ee T) (ct + cr + cv + ce) T :=
  ((ht.add hr).add hv).add he

/-- Eqs. (1.4.9)–(1.4.10) and (1.4.12)–(1.4.14): if the sensible energy (or enthalpy)
referenced to 0 [K], `f(T)`, has the continuous derivative `c(T)` (`c̄_v` or `c̄_p`), then the
value referenced to `T°`, `f(T) − f(T°)`, is `∫_{T°}^{T} c dT`. -/
theorem sensible_eq_integral {f c : ℝ → ℝ} {T0 T : ℝ} (hd : ∀ t, HasDerivAt f (c t) t)
    (hc : Continuous c) : f T - f T0 = ∫ t in T0..T, c t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]

/-- Eq. (1.4.21): the decomposition `C₂H₂ → 2C(gr) + H₂` has `q̄_p = −h̄°(C₂H₂)`; with
`h̄°(C₂H₂) = 54.5` [kcal/mol] from Table 1.3 this is `−54.5` [kcal/mol]. The book's
`−54.2` [kcal/mol] is the JANAF value 54.19 (see the corrigendum in the README). -/
theorem acetylene_decomposition :
    Energy.heatOfReaction (ι := Fin 3) ![-1, 2, 1] ![545 / 10, 0, 0] = -(545 / 10) := by
  norm_num [Energy.heatOfReaction, Fin.sum_univ_three]

end ChemThermo
end LawCP
