import LawCP.Ch01.Stoichiometry
import LawCP.Ch01.Equilibrium

/-!
# Chemical thermodynamics (Law, Problems of Chapter 1)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problem 1.1 is `Stoichiometry.equivalenceRatio_mass_eq_molar` and
`Stoichiometry.equivalenceRatio_air_eq_oxygen`; Problem 1.3 is the `carbonThreshold` family in
`LawCP.Ch01.Stoichiometry`; Problem 1.9 is `Energy.heatOfReaction_at`. This file collects the
remaining exact content of the solutions.

## Main results

* `alcohol_lean_oxygen_balance` — Problem 1.2: the lean reaction of the alcohol `CₘHₙOH` with
  air balances oxygen for every `φ`.
* `prod_rpow_two_mul` — Problem 1.4: doubling the stoichiometric coefficients squares `K_p`
  and `K_c`.
* `ethanol_oxidation_Kp` — Problem 1.5: `K_p = K₂² K₃³/K₁`.
* `methane_rich_quadratic`, `methane_rich_root_bracket`, `total_concentration_1000K` —
  Problem 1.6: the water–gas shift quadratic of rich methane, its root `d = 0.5820` at
  `φ = 1.2`, and the total concentration `c_t ≈ 12.18` [mol/m³] at 1 [atm] and 1000 [K].
* `fuel_oxygen_ratios`, `heptanol_bond_estimate`, `alkane_heat_per_mass_tendsto` — Problem 1.7:
  the fuel–oxygen mass ratios, the bond-energy estimate for heptanol, and the correct large-`m`
  limit `(h̄_CO₂ + h̄_H₂O − β)/14` of the heat of combustion per unit mass of the alkanes.
* `metal_heats` — Problem 1.8: the heats of combustion of aluminum and boron per mole, per gram,
  and per unit volume.
* `CO_oxidation_heat_1000K` — Problem 1.9: `q̄_p = −67.512` [kcal/mol] for `CO + ½O₂ → CO₂`
  at 1000 [K].
* `CO_dissociation_Kp_sq` — Problem 1.10(a): `K_p² = (1 − ε)²(2N_t)/(ε³ p)` for
  `CO + ½O₂ ⇌ (1 − ε)CO₂ + εCO + (ε/2)O₂` at pressure `p`.
* `methane_lean_phi_of_Tad`, `methane_phi_table`, `methane_Tad_interpolation` — Problem 1.11:
  `φ` of lean methane–air from the energy balance, Eq. (1.S.4), its values at 1600–2100 [K],
  and the interpolated flame temperatures, including the corrected temperature labels of the
  solution manual's table.
-/

noncomputable section

namespace LawCP
namespace Problems.Ch01

/-- Problem 1.2: the lean reaction
`φ CₘHₙOH + s(O₂ + 3.76N₂) → mφ CO₂ + ((n + 1)φ/2) H₂O + s(1 − φ) O₂ + 3.76 s N₂` with
`s = m + (n − 1)/4` balances oxygen for every `φ` (and so reduces to the stoichiometric
reaction at `φ = 1`). -/
theorem alcohol_lean_oxygen_balance (m n φ : ℝ) :
    φ + 2 * (m + (n - 1) / 4)
      = 2 * (m * φ) + (n + 1) * φ / 2 + 2 * ((m + (n - 1) / 4) * (1 - φ)) := by
  ring

/-- Problem 1.4: for positive partial pressures, doubling every stoichiometric coefficient squares
the product `∏ pᵢ^(ν″ᵢ − ν′ᵢ)`, so `K_{p,II} = K_{p,I}²` for `2H₂ + O₂ ⇌ 2H₂O` versus
`H₂ + ½O₂ ⇌ H₂O`; the same holds for `K_c`. -/
theorem prod_rpow_two_mul {ι : Type*} [Fintype ι] (p ν : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∏ i, p i ^ (2 * ν i) = (∏ i, p i ^ ν i) ^ 2 := by
  rw [prod_rpow_eq_exp_sum Finset.univ (fun i _ => hp i),
    prod_rpow_eq_exp_sum Finset.univ (fun i _ => hp i), sq, ← Real.exp_add]
  congr 1
  rw [← two_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Problem 1.5: write the formation equilibria with `s = √p_O₂`:
`p_{C₂H₅OH} = K₁ p_H₂³ s` (`2C(s) + 3H₂ + ½O₂ ⇌ C₂H₅OH`), `p_CO₂ = K₂ p_O₂`
(`C(s) + O₂ ⇌ CO₂`), `p_H₂O = K₃ p_H₂ s` (`H₂ + ½O₂ ⇌ H₂O`). Then the oxidation
`C₂H₅OH + 3O₂ ⇌ 2CO₂ + 3H₂O` has `K_p = p_CO₂² p_H₂O³/(p_{C₂H₅OH} p_O₂³) = K₂² K₃³/K₁`.
The same computation with concentrations gives `K_c`. -/
theorem ethanol_oxidation_Kp {K1 K2 K3 pE pO2 pCO2 pH2O pH2 s : ℝ} (hs : s ^ 2 = pO2)
    (hs0 : 0 < s) (hH2 : 0 < pH2) (hK1 : 0 < K1)
    (h1 : pE = K1 * pH2 ^ 3 * s) (h2 : pCO2 = K2 * pO2) (h3 : pH2O = K3 * pH2 * s) :
    pCO2 ^ 2 * pH2O ^ 3 / (pE * pO2 ^ 3) = K2 ^ 2 * K3 ^ 3 / K1 := by
  subst hs h1 h2 h3
  have := hs0.ne'
  have := hH2.ne'
  have := hK1.ne'
  field_simp_ring

/-- Problem 1.6: methane is the case `m = 1`, `n = 4` of the rich major-species model:
`a = 4 − 3φ + d`, `b = 4φ − 4 − d`, `c = 2φ − d`. -/
theorem methane_rich_species (φ d : ℝ) :
    Stoichiometry.richA 1 4 φ d = 4 - 3 * φ + d ∧ Stoichiometry.richB 1 4 φ d = 4 * φ - 4 - d ∧
      Stoichiometry.richC 4 φ d = 2 * φ - d := by
  unfold Stoichiometry.richA Stoichiometry.richB Stoichiometry.richC
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Problem 1.6: the water–gas shift relation `K_p a d = b c` for methane is the quadratic
`(1 − K_p) d² + ((4 − 3φ)(1 − K_p) − 3φ) d + 8φ(φ − 1) = 0` of the solution manual. -/
theorem methane_rich_quadratic (φ d Kp : ℝ) :
    Kp * ((4 - 3 * φ + d) * d) = (4 * φ - 4 - d) * (2 * φ - d) ↔
      (1 - Kp) * d ^ 2 + ((4 - 3 * φ) * (1 - Kp) - 3 * φ) * d + 8 * φ * (φ - 1) = 0 := by
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Problem 1.6 with `φ = 1.2` and `K_p = 0.6934` (the value at 1000 [K] from Table 1.2): the
quadratic changes sign between `d = 0.5819` and `d = 0.5821`, so the physical root is
`d = 0.5820` as stated, giving `a = 0.9820`, `b = 0.2180`, `c = 1.8180`. -/
theorem methane_rich_root_bracket :
    0 < (1 - 6934 / 10000 : ℝ) * (5819 / 10000) ^ 2
        + ((4 - 3 * (12 / 10)) * (1 - 6934 / 10000) - 3 * (12 / 10)) * (5819 / 10000)
        + 8 * (12 / 10) * (12 / 10 - 1) ∧
      (1 - 6934 / 10000 : ℝ) * (5821 / 10000) ^ 2
        + ((4 - 3 * (12 / 10)) * (1 - 6934 / 10000) - 3 * (12 / 10)) * (5821 / 10000)
        + 8 * (12 / 10) * (12 / 10 - 1) < 0 := by
  constructor <;> norm_num

/-- Problem 1.6: the total molar concentration at 1 [atm] and 1000 [K],
`c_t = p/(R° T) = 101300/(8.314 × 1000) ≈ 12.18` [mol/m³]. -/
theorem total_concentration_1000K :
    (1218 : ℝ) / 100 < 101300 / (8314 / 1000 * 1000) ∧
      (101300 : ℝ) / (8314 / 1000 * 1000) < 1219 / 100 := by
  constructor <;> norm_num

/-- Problem 1.6, lean methane: the products `φCO₂ + 2φH₂O + 2(1 − φ)O₂ + 7.52N₂` number
`9.52 + φ` moles, so `X_CO₂ = φ/(9.52 + φ)`; at `φ = 0.6` this is `0.05929`. -/
theorem methane_lean_total (φ : ℝ) :
    φ + 2 * φ + 2 * (1 - φ) + 752 / 100 = 952 / 100 + φ := by
  ring

theorem methane_lean_XCO2_06 :
    (5928 : ℝ) / 100000 < (6 / 10) / (952 / 100 + 6 / 10) ∧
      (6 / 10 : ℝ) / (952 / 100 + 6 / 10) < 5930 / 100000 := by
  constructor <;> norm_num

/-- Problem 1.7: fuel–oxygen mass ratios `(F/O)_st` for CO (`28/(0.5·32) = 1.75`), H₂ (`0.125`),
and CH₄ (`0.25`), and the oxygen mass fraction of air `32/(32 + 3.76·28) ≈ 0.2331`, so that
`(F/A)_st(CO) ≈ 0.408`. -/
theorem fuel_oxygen_ratios :
    (28 : ℝ) / (1 / 2 * 32) = 175 / 100 ∧ (2 : ℝ) / (1 / 2 * 32) = 125 / 1000 ∧
      (16 : ℝ) / (2 * 32) = 25 / 100 ∧
      2330 / 10000 < (32 : ℝ) / (32 + 376 / 100 * 28) ∧
      (32 : ℝ) / (32 + 376 / 100 * 28) < 2332 / 10000 ∧
      407 / 1000 < (175 : ℝ) / 100 * (32 / (32 + 376 / 100 * 28)) ∧
      (175 : ℝ) / 100 * (32 / (32 + 376 / 100 * 28)) < 409 / 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Problem 1.7: the bond-energy estimate for `C₇H₁₅OH + H₂ → C₇H₁₆ + H₂O` (break C–O and H–H,
form C–H and O–H) gives `86.0 + 104.2 − 98.1 − 102.4 = −10.3` [kcal/mol], and the heat of
combustion of heptanol is then `57.8 − 1075.5 − 10.3 = −1028.0` [kcal/mol]. The extra energy
needed to burn an alcohol, `(C–O) + (O–H) − (C–H) − ½(O=O)`, is
`86.0 + 102.4 − 98.1 − 59.5 = 30.8` [kcal/mol]. -/
theorem heptanol_bond_estimate :
    (860 : ℝ) / 10 + 1042 / 10 - 981 / 10 - 1024 / 10 = -103 / 10 ∧
    (578 : ℝ) / 10 - 10755 / 10 - 103 / 10 = -10280 / 10 ∧
    (860 : ℝ) / 10 + 1024 / 10 - 981 / 10 - 1 / 2 * (1190 / 10) = 308 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Problem 1.7(a): heat of combustion per unit mass of the alkanes `CₘH₂ₘ₊₂`,
`q(m) = (m h̄_CO₂ + (m + 1) h̄_H₂O − h̄_f(m))/(14m + 2)`. -/
def alkaneHeatPerMass (hC hW : ℝ) (hf : ℝ → ℝ) (m : ℝ) : ℝ :=
  (m * hC + (m + 1) * hW - hf m) / (14 * m + 2)

/-- Problem 1.7(a): the heat of combustion per unit mass of the alkanes does tend to a constant
for large `m`, but because the heat of formation grows linearly along the series,
`h̄_f(m) = α + βm`, the limit is `(h̄_CO₂ + h̄_H₂O − β)/14`, not
`(h̄_CO₂ + h̄_H₂O)/14 = −10.84` [kcal/g] as the solution manual states. With
`β ≈ −4.97` [kcal/mol] per CH₂ group (from n-heptane and n-hexadecane in Table 1.3) the limit is
about −10.49 [kcal/g], consistent with Table 1.4 (n-hexadecane: −10.59 [kcal/g]). -/
theorem alkane_heat_per_mass_tendsto (hC hW α β : ℝ) :
    Filter.Tendsto (alkaneHeatPerMass hC hW (fun m => α + β * m)) Filter.atTop
      (nhds ((hC + hW - β) / 14)) := by
  have hnum : Filter.Tendsto (fun m : ℝ => (hC + hW - β) + (hW - α) * m⁻¹) Filter.atTop
      (nhds ((hC + hW - β) + (hW - α) * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (hW - α))
  have hden : Filter.Tendsto (fun m : ℝ => (14 : ℝ) + 2 * m⁻¹) Filter.atTop
      (nhds (14 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul 2)
  rw [mul_zero, add_zero] at hnum hden
  have hq : Filter.Tendsto
      (fun m : ℝ => ((hC + hW - β) + (hW - α) * m⁻¹) / ((14 : ℝ) + 2 * m⁻¹)) Filter.atTop
      (nhds ((hC + hW - β) / 14)) :=
    hnum.div hden (by norm_num)
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
  unfold alkaneHeatPerMass
  have hm' : m ≠ 0 := hm.ne'
  have h14 : 14 * m + 2 ≠ 0 := by positivity
  have h14' : 14 + 2 * m⁻¹ ≠ 0 := by positivity
  field_simp_ring

/-- The two limits differ by `β/14`; with the Table 1.3 values (`h̄_CO₂ = −94.0`,
`h̄_H₂O = −57.8`, `β = −(89.6 − 44.9)/9`) they are −10.84 and about −10.49 [kcal/g]. -/
theorem alkane_limits_numeric :
    (-(940 : ℝ) / 10 - 578 / 10) / 14 < -1084 / 100 ∧
      -1085 / 100 < (-(940 : ℝ) / 10 - 578 / 10) / 14 ∧
      -1050 / 100 < (-(940 : ℝ) / 10 - 578 / 10 - (-(896 : ℝ) / 10 + 449 / 10) / 9) / 14 ∧
      (-(940 : ℝ) / 10 - 578 / 10 - (-(896 : ℝ) / 10 + 449 / 10) / 9) / 14 < -1048 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Problem 1.8: heats of combustion of aluminum and boron, `Al + ¾O₂ → ½Al₂O₃` and
`B + ¾O₂ → ½B₂O₃`: `400.5/2 = 200.25` and `304.4/2 = 152.2` [kcal/mol]; per gram
`200.25/26.98 ≈ 7.42` and `152.2/10.8 ≈ 14.1`; per cm³ (densities 2.70 and 2.34 [g/cm³])
about 20.0 and 33.0 [kcal/cm³]. -/
theorem metal_heats :
    (4005 : ℝ) / 10 / 2 = 20025 / 100 ∧ (3044 : ℝ) / 10 / 2 = 1522 / 10 ∧
      742 / 100 < (20025 : ℝ) / 100 / (2698 / 100) ∧
      (20025 : ℝ) / 100 / (2698 / 100) < 743 / 100 ∧
      1409 / 100 < (1522 : ℝ) / 10 / (108 / 10) ∧ (1522 : ℝ) / 10 / (108 / 10) < 1410 / 100 ∧
      2000 / 100 < (20025 : ℝ) / 100 / (2698 / 100) * (270 / 100) ∧
      3297 / 100 < (1522 : ℝ) / 10 / (108 / 10) * (234 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Problem 1.9: for `CO + ½O₂ → CO₂` at 1000 [K],
`q̄_p = −67.6 + 7.984 − 5.183 − 0.5 × 5.426 = −67.512` [kcal/mol] (Table 1.6 sensible
enthalpies), essentially the 298 [K] value. -/
theorem CO_oxidation_heat_1000K :
    -(676 : ℝ) / 10 + 7984 / 1000 - 5183 / 1000 - 1 / 2 * (5426 / 1000) = -67512 / 1000 := by
  norm_num

/-- Problem 1.10(a): `CO + ½O₂ ⇌ (1 − ε)CO₂ + εCO + (ε/2)O₂` at pressure `p`. The products
number `N_t = (2 + ε)/2` (or `(5.76 + ε)/2` with `1.88 N₂` when air is the oxidizer), and
`K_p = p_CO₂/(p_CO √p_O₂)` satisfies `K_p² = (1 − ε)² (2N_t)/(ε³ p)`, i.e.
`K_p² = (1 − ε)²(2 + ε)/(ε³ p)` for oxygen and `(1 − ε)²(5.76 + ε)/(ε³ p)` for air. -/
theorem CO_dissociation_Kp_sq {ε p Nt : ℝ} (hε0 : 0 < ε) (hp : 0 < p) (hNt : 0 < Nt) :
    ((1 - ε) / Nt * p / (ε / Nt * p * Real.sqrt (ε / 2 / Nt * p))) ^ 2
      = (1 - ε) ^ 2 * (2 * Nt) / (ε ^ 3 * p) := by
  have hO2 : 0 < ε / 2 / Nt * p := by positivity
  simp only [div_pow, mul_pow]
  rw [Real.sq_sqrt hO2.le]
  have := hε0.ne'
  have := hp.ne'
  have := hNt.ne'
  field_simp_ring

theorem CO_dissociation_Nt_oxygen (ε : ℝ) : 1 - ε + ε + ε / 2 = (2 + ε) / 2 := by ring

theorem CO_dissociation_Nt_air (ε : ℝ) : 1 - ε + ε + ε / 2 + 188 / 100 = (576 / 100 + ε) / 2 := by
  ring

/-- Problem 1.11: the energy balance (1.S.4) for lean methane–air with reactants at
`T₀ = 298.15` [K],
`φ h̄°_CH₄ = φ(h̄°_CO₂ + h̄ˢ_CO₂) + 2φ(h̄°_H₂O + h̄ˢ_H₂O) + 2(1 − φ)h̄ˢ_O₂ + 7.52 h̄ˢ_N₂`,
determines `φ` from the flame temperature through the sensible enthalpies `h̄ˢᵢ(T_ad)`:
`φ = (2h̄ˢ_O₂ + 7.52h̄ˢ_N₂)/(Q − h̄ˢ_CO₂ − 2h̄ˢ_H₂O + 2h̄ˢ_O₂)`, `Q = h̄°_CH₄ − h̄°_CO₂ − 2h̄°_H₂O`. -/
theorem methane_lean_phi_of_Tad {φ hCH4 hCO2 hH2O sCO2 sH2O sO2 sN2 : ℝ}
    (hden : hCH4 - hCO2 - 2 * hH2O - sCO2 - 2 * sH2O + 2 * sO2 ≠ 0)
    (h : φ * hCH4 = φ * (hCO2 + sCO2) + 2 * φ * (hH2O + sH2O) + 2 * (1 - φ) * sO2
      + 752 / 100 * sN2) :
    φ = (2 * sO2 + 752 / 100 * sN2) / (hCH4 - hCO2 - 2 * hH2O - sCO2 - 2 * sH2O + 2 * sO2) := by
  rw [eq_div_iff hden]
  linear_combination h

/-- Problem 1.11: with Table 1.3, `Q = −17.8 + 94.0 + 2(57.8) = 191.8` [kcal/mol]. -/
theorem methane_Q : -(178 : ℝ) / 10 - (-(940 : ℝ) / 10) - 2 * (-(578 : ℝ) / 10) = 1918 / 10 := by
  norm_num

/-- Problem 1.11: `φ(T_ad)` with `Q = 191.8` [kcal/mol] and the sensible enthalpies of
O₂, H₂O, N₂, and CO₂ (in that order). -/
def methanePhi (sO2 sH2O sN2 sCO2 : ℝ) : ℝ :=
  (2 * sO2 + 752 / 100 * sN2) / (1918 / 10 - sCO2 - 2 * sH2O + 2 * sO2)

/-- Problem 1.11 with the Table 1.6 sensible enthalpies: `φ = 0.5624, 0.6167, 0.6727, 0.7305,
0.7902, 0.8518` at `T_ad = 1600, …, 2100 [K]`. The solution manual lists 0.7902 and 0.8518
against 1800 [K] and 1900 [K]; they are the values for 2000 [K] and 2100 [K]. -/
theorem methane_phi_table :
    5623 / 10000 < methanePhi (10580 / 1000) (12630 / 1000) (10015 / 1000) (16157 / 1000) ∧
    methanePhi (10580 / 1000) (12630 / 1000) (10015 / 1000) (16157 / 1000) < 5625 / 10000 ∧
    6166 / 10000 < methanePhi (11462 / 1000) (13787 / 1000) (10858 / 1000) (17565 / 1000) ∧
    methanePhi (11462 / 1000) (13787 / 1000) (10858 / 1000) (17565 / 1000) < 6167 / 10000 ∧
    6726 / 10000 < methanePhi (12350 / 1000) (14964 / 1000) (11706 / 1000) (18987 / 1000) ∧
    methanePhi (12350 / 1000) (14964 / 1000) (11706 / 1000) (18987 / 1000) < 6727 / 10000 ∧
    7304 / 10000 < methanePhi (13244 / 1000) (16160 / 1000) (12559 / 1000) (20418 / 1000) ∧
    methanePhi (13244 / 1000) (16160 / 1000) (12559 / 1000) (20418 / 1000) < 7305 / 10000 ∧
    7901 / 10000 < methanePhi (14143 / 1000) (17373 / 1000) (13417 / 1000) (21857 / 1000) ∧
    methanePhi (14143 / 1000) (17373 / 1000) (13417 / 1000) (21857 / 1000) < 7902 / 10000 ∧
    8518 / 10000 < methanePhi (15048 / 1000) (18602 / 1000) (14279 / 1000) (23303 / 1000) ∧
    methanePhi (15048 / 1000) (18602 / 1000) (14279 / 1000) (23303 / 1000) < 8519 / 10000 := by
  unfold methanePhi
  norm_num

/-- Problem 1.11: linear interpolation. At `φ = 0.6`, between 1600 [K] and 1700 [K],
`T_ad ≈ 1669` [K] as stated. At `φ = 0.8`, between 2000 [K] (`φ = 0.7902`) and 2100 [K]
(`φ = 0.8518`), `T_ad ≈ 2016` [K]; the solution manual states 2035 [K]. -/
theorem methane_Tad_interpolation :
    1669 < (1600 : ℝ) + 100 * (6 / 10 - 5624 / 10000) / (6167 / 10000 - 5624 / 10000) ∧
      (1600 : ℝ) + 100 * (6 / 10 - 5624 / 10000) / (6167 / 10000 - 5624 / 10000) < 1670 ∧
      2015 < (2000 : ℝ) + 100 * (8 / 10 - 7902 / 10000) / (8518 / 10000 - 7902 / 10000) ∧
      (2000 : ℝ) + 100 * (8 / 10 - 7902 / 10000) / (8518 / 10000 - 7902 / 10000) < 2017 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Problems.Ch01
end LawCP
