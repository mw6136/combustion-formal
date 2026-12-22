import LawCP.Basic

/-!
# Stoichiometry and the major–minor species model (Law, Sections 1.1 and 1.3)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Equivalence ratios (Section 1.1), the composition of air, the carbon-formation threshold, and
the major–minor species model of Section 1.3: the major products of lean and rich hydrocarbon
mixtures, the minor species NO, and dissociation.

## Main results

* `equivalenceRatio_mass_eq_molar`, `equivalenceRatio_air_eq_oxygen` — `φ` is basis-independent
  and the same for air and for oxygen, Eq. (1.1.1) and Problem 1.1.
* `normalizedRatio_lt_half_iff`, `normalizedRatio_inv`, `eq_div_one_sub_normalizedRatio` —
  `Φ = φ/(1 + φ)` maps lean, stoichiometric, and rich mixtures to `Φ < ½`, `Φ = ½`, `Φ > ½`, and
  is symmetric under fuel–oxidizer exchange, `Φ(1/φ) = 1 − Φ(φ)`, Eq. (1.1.2).
* `carbonThreshold_eq` and its special cases — the carbon-formation threshold `φ_C`,
  Eqs. (1.3.5)–(1.3.6) and Problem 1.3.
* `alcoholCarbonThreshold_eq`, `alkane_threshold_lt_alcohol` — the threshold of the alcohols
  `CₘHₙOH`, which for `m > 1` exceeds that of the alkane with the same `m` (Problem 1.3(b)–(d)).
* `lean_oxygen_balance`, `propane_lean_moleFractions`, `propane_NO_partialPressure` — the lean
  products and the minor species NO, Eqs. (1.3.7) and (1.3.13).
* `rich_element_balance_iff` — the element balances of rich mixtures, Eq. (1.3.8), and their
  solution in terms of `d`.
* `shift_equilibrium_quadratic` — the water–gas shift equilibrium as a quadratic in `d`,
  Eq. (1.3.9).
* `rich_major_species_exists_unique` — for `1 < φ < φ_C` and any `K_p > 0`, the rich
  major-species model of Eqs. (1.3.8)–(1.3.9) has exactly one composition with all four product
  species positive; at `φ = φ_C` the CO₂-free limit is reached, which is where carbon forms.
* `propane_dissociation_balance` — the element balances of propane with O₂ among the products,
  Eq. (1.3.12).

## Implementation notes

Decimal coefficients of the book are written as fractions where tactics need them (for example
`3.76 = 376/100`, `18.8 = 94/5`, and `23.8 = 119/5`).
-/

noncomputable section

namespace LawCP
namespace Stoichiometry

/-! ### Equivalence ratios, Eqs. (1.1.1)–(1.1.2) -/

/-- Eq. (1.1.1): the equivalence ratio `φ = (F/O)/(F/O)_st`. -/
def equivalenceRatio (FO FOst : ℝ) : ℝ := FO / FOst

/-- Problem 1.1: `φ` is the same whether `F/O` is a mole ratio `n_F/n_O` or a mass ratio
`n_F W_F/(n_O W_O)`, because the factor `W_F/W_O` cancels. -/
theorem equivalenceRatio_mass_eq_molar {nF nO nFst nOst WF WO : ℝ} (hWF : WF ≠ 0)
    (hWO : WO ≠ 0) (hnO : nO ≠ 0) (hnFst : nFst ≠ 0) :
    equivalenceRatio (nF * WF / (nO * WO)) (nFst * WF / (nOst * WO))
      = equivalenceRatio (nF / nO) (nFst / nOst) := by
  unfold equivalenceRatio
  field_simp_ring

/-- Problem 1.1: the fuel–air and fuel–oxygen equivalence ratios are equal, because
`F/A = (F/O)(O/A)` with the same factor `O/A` for the mixture and at stoichiometry. -/
theorem equivalenceRatio_air_eq_oxygen {FO FOst OA : ℝ} (hOA : OA ≠ 0) :
    equivalenceRatio (FO * OA) (FOst * OA) = equivalenceRatio FO FOst := by
  unfold equivalenceRatio
  rw [mul_div_mul_right _ _ hOA]

/-- Eq. (1.1.2): the normalized equivalence ratio `Φ = φ/(1 + φ)`. -/
def normalizedRatio (φ : ℝ) : ℝ := φ / (1 + φ)

theorem normalizedRatio_one : normalizedRatio 1 = 1 / 2 := by
  unfold normalizedRatio
  norm_num

theorem normalizedRatio_sub_half {φ : ℝ} (hφ : 0 < φ) :
    normalizedRatio φ - 1 / 2 = (φ - 1) / (2 * (1 + φ)) := by
  unfold normalizedRatio
  have h1 : (1 + φ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + φ).ne'
  field_simp_ring

theorem normalizedRatio_pos {φ : ℝ} (hφ : 0 < φ) : 0 < normalizedRatio φ := by
  unfold normalizedRatio
  positivity

theorem normalizedRatio_lt_one {φ : ℝ} (hφ : 0 < φ) : normalizedRatio φ < 1 := by
  unfold normalizedRatio
  rw [div_lt_one (by linarith)]
  linarith

/-- Lean mixtures (`φ < 1`) are exactly those with `Φ < ½`. -/
theorem normalizedRatio_lt_half_iff {φ : ℝ} (hφ : 0 < φ) :
    normalizedRatio φ < 1 / 2 ↔ φ < 1 := by
  have h := normalizedRatio_sub_half hφ
  have hpos : 0 < 2 * (1 + φ) := by linarith
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have : 0 ≤ (φ - 1) / (2 * (1 + φ)) := div_nonneg (by linarith) hpos.le
    linarith
  · intro hlt
    have : (φ - 1) / (2 * (1 + φ)) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
    linarith

/-- Rich mixtures (`φ > 1`) are exactly those with `Φ > ½`. -/
theorem half_lt_normalizedRatio_iff {φ : ℝ} (hφ : 0 < φ) :
    1 / 2 < normalizedRatio φ ↔ 1 < φ := by
  have h := normalizedRatio_sub_half hφ
  have hpos : 0 < 2 * (1 + φ) := by linarith
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have : (φ - 1) / (2 * (1 + φ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith
  · intro hlt
    have : 0 < (φ - 1) / (2 * (1 + φ)) := div_pos (by linarith) hpos
    linarith

/-- `Φ` is strictly increasing in `φ ≥ 0`. -/
theorem normalizedRatio_strictMonoOn : StrictMonoOn normalizedRatio (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold normalizedRatio
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `φ` is recovered from `Φ` as `φ = Φ/(1 − Φ)`. -/
theorem eq_div_one_sub_normalizedRatio {φ : ℝ} (hφ : 0 ≤ φ) :
    φ = normalizedRatio φ / (1 - normalizedRatio φ) := by
  unfold normalizedRatio
  have h1 : (1 + φ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + φ).ne'
  have h2 : 1 - φ / (1 + φ) = 1 / (1 + φ) := by field_simp_ring
  rw [h2]
  field_simp_ring

/-- Symmetry of the normalized ratio: replacing `φ` by the oxidizer-to-fuel ratio `1/φ`
reflects `Φ` about `½`, `Φ(1/φ) = 1 − Φ(φ)`. This is the symmetry that the definition (1.1.2)
is designed to have and `φ` lacks. -/
theorem normalizedRatio_inv {φ : ℝ} (hφ : 0 < φ) :
    normalizedRatio φ⁻¹ = 1 - normalizedRatio φ := by
  unfold normalizedRatio
  have h1 : φ ≠ 0 := hφ.ne'
  have h2 : φ + 1 ≠ 0 := (by linarith : (0 : ℝ) < φ + 1).ne'
  have h3 : 1 + φ ≠ 0 := (by linarith : (0 : ℝ) < 1 + φ).ne'
  have e : φ⁻¹ / (1 + φ⁻¹) = 1 / (φ + 1) := by
    rw [inv_eq_one_div]
    field_simp_ring
  rw [e]
  field_simp_ring

/-! ### Air -/

/-- Air as 21 % O₂ and 79 % N₂ by mole: `0.79/0.21 = 79/21`, which the book rounds to 3.76
moles of N₂ per mole of O₂ (`|79/21 − 3.76| < 0.002`). -/
theorem air_nitrogen_ratio : |(79 : ℝ) / 21 - 376 / 100| < 2 / 1000 := by
  rw [abs_lt]
  constructor <;> norm_num

/-! ### Hydrocarbon stoichiometry and the carbon-formation threshold -/

/-- Moles of O₂ per mole of `CₘHₙ` for complete combustion to CO₂ and H₂O. -/
def stoichO2 (m n : ℝ) : ℝ := m + n / 4

/-- The complete-combustion reaction `CₘHₙ + (m + n/4) O₂ → m CO₂ + (n/2) H₂O` balances
oxygen atoms. -/
theorem stoich_oxygen_balance (m n : ℝ) : 2 * stoichO2 m n = 2 * m + n / 2 := by
  unfold stoichO2
  ring

/-- Moles of O₂ per mole of `CₘHₙ` that just convert all carbon to CO, the threshold reaction
(1.3.6). -/
def thresholdO2 (m : ℝ) : ℝ := m / 2

/-- The threshold equivalence ratio for carbon formation, `φ_C = (O₂)_st/(O₂)_threshold`
(Section 1.3.1). -/
def carbonThreshold (m n : ℝ) : ℝ := stoichO2 m n / thresholdO2 m

/-- Problem 1.3(a): `φ_C = 2 + n/(2m)` for a hydrocarbon `CₘHₙ`. -/
theorem carbonThreshold_eq {m : ℝ} (hm : m ≠ 0) (n : ℝ) :
    carbonThreshold m n = 2 + n / (2 * m) := by
  unfold carbonThreshold stoichO2 thresholdO2
  field_simp_ring

/-- Eqs. (1.3.5)–(1.3.6): for acetylene, `φ_C = 2.5`. -/
theorem carbonThreshold_acetylene : carbonThreshold 2 2 = 5 / 2 := by
  unfold carbonThreshold stoichO2 thresholdO2
  norm_num

/-- Problem 1.3(c): for the alkanes `CₘH₂ₘ₊₂`, `φ_C = 3 + 1/m`. -/
theorem carbonThreshold_alkane {m : ℝ} (hm : m ≠ 0) :
    carbonThreshold m (2 * m + 2) = 3 + 1 / m := by
  rw [carbonThreshold_eq hm]
  field_simp_ring

/-- Moles of O₂ per mole of the alcohol `CₘHₙOH` for complete combustion. -/
def alcoholStoichO2 (m n : ℝ) : ℝ := m + (n + 1) / 4 - 1 / 2

/-- Moles of O₂ per mole of `CₘHₙOH` at the carbon threshold: the hydroxyl oxygen converts one
carbon atom to CO, so `(m − 1)/2` moles of O₂ are needed. -/
def alcoholThresholdO2 (m : ℝ) : ℝ := (m - 1) / 2

/-- The carbon-formation threshold of the alcohol `CₘHₙOH`. -/
def alcoholCarbonThreshold (m n : ℝ) : ℝ := alcoholStoichO2 m n / alcoholThresholdO2 m

/-- The threshold reaction `CₘHₙOH + ((m − 1)/2) O₂ → m CO + ((n + 1)/2) H₂` balances oxygen. -/
theorem alcohol_threshold_oxygen_balance (m : ℝ) : 1 + 2 * alcoholThresholdO2 m = m := by
  unfold alcoholThresholdO2
  ring

/-- Problem 1.3(b): `φ_C = 2 + (n + 3)/(2(m − 1))` for `CₘHₙOH`. -/
theorem alcoholCarbonThreshold_eq {m : ℝ} (hm : m - 1 ≠ 0) (n : ℝ) :
    alcoholCarbonThreshold m n = 2 + (n + 3) / (2 * (m - 1)) := by
  unfold alcoholCarbonThreshold alcoholStoichO2 alcoholThresholdO2
  field_simp_ring

/-- Problem 1.3(c): for the alkane-based alcohols `CₘH₂ₘ₊₁OH`, `φ_C = 3 + 3/(m − 1)`. -/
theorem alcoholCarbonThreshold_alkanol {m : ℝ} (hm : m - 1 ≠ 0) :
    alcoholCarbonThreshold m (2 * m + 1) = 3 + 3 / (m - 1) := by
  rw [alcoholCarbonThreshold_eq hm]
  field_simp_ring

/-- Problem 1.3(d): for `m > 1` the alcohol has the larger threshold, because its extra oxygen
atom converts one more carbon atom to CO. -/
theorem alkane_threshold_lt_alcohol {m : ℝ} (hm : 1 < m) :
    3 + 1 / m < 3 + 3 / (m - 1) := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  have : 1 / m < 3 / (m - 1) := by
    rw [div_lt_div_iff₀ h0 h1]
    linarith
  linarith

/-- Problem 1.3(d): the alkane threshold `3 + 1/m` decreases with the carbon number... -/
theorem alkane_threshold_strictAntiOn :
    StrictAntiOn (fun m : ℝ => 3 + 1 / m) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  show 3 + 1 / b < 3 + 1 / a
  linarith

/-- ...and tends to 3 for large molecules. -/
theorem alkane_threshold_tendsto :
    Filter.Tendsto (fun m : ℝ => 3 + 1 / m) Filter.atTop (nhds 3) := by
  have h : Filter.Tendsto (fun m : ℝ => 3 + m⁻¹) Filter.atTop (nhds (3 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at h
  simpa only [one_div] using h

/-- The alkane-alcohol threshold `3 + 3/(m − 1)` also tends to 3. -/
theorem alkanol_threshold_tendsto :
    Filter.Tendsto (fun m : ℝ => 3 + 3 / (m - 1)) Filter.atTop (nhds 3) := by
  have h1 : Filter.Tendsto (fun m : ℝ => m - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun a ha => by show b ≤ a - 1; linarith⟩
  have h2 : Filter.Tendsto (fun m : ℝ => (m - 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h3 : Filter.Tendsto (fun m : ℝ => 3 + 3 * (m - 1)⁻¹) Filter.atTop (nhds (3 + 3 * 0)) :=
    tendsto_const_nhds.add (h2.const_mul 3)
  rw [mul_zero, add_zero] at h3
  simpa only [div_eq_mul_inv] using h3

/-! ### Lean mixtures: Eqs. (1.3.7) and (1.3.13) -/

/-- Eq. (1.3.7) generalized to `CₘHₙ`: the lean products `mφ CO₂ + (nφ/2) H₂O + s(1 − φ) O₂`
(with `s = m + n/4`) balance the oxygen of `s O₂` for every `φ`. -/
theorem lean_oxygen_balance (m n φ : ℝ) :
    2 * stoichO2 m n = 2 * (m * φ) + n * φ / 2 + 2 * (stoichO2 m n * (1 - φ)) := by
  unfold stoichO2
  ring

/-- Eq. (1.3.7) for propane: the total product moles are
`3φ + 4φ + 5(1 − φ) + 18.8 = 23.8 + 2φ`. -/
theorem propane_lean_total (φ : ℝ) :
    3 * φ + 4 * φ + 5 * (1 - φ) + 94 / 5 = 119 / 5 + 2 * φ := by
  ring

/-- The O₂ and N₂ mole fractions of the lean propane products, used below (1.3.13):
`X_O₂ = 5(1 − φ)/(23.8 + 2φ)` and `X_N₂ = 18.8/(23.8 + 2φ)`. -/
theorem propane_lean_moleFractions (φ : ℝ) :
    5 * (1 - φ) / (3 * φ + 4 * φ + 5 * (1 - φ) + 94 / 5) = 5 * (1 - φ) / (119 / 5 + 2 * φ) ∧
      (94 / 5) / (3 * φ + 4 * φ + 5 * (1 - φ) + 94 / 5) = (94 / 5) / (119 / 5 + 2 * φ) := by
  rw [propane_lean_total]
  exact ⟨rfl, rfl⟩

/-- Eq. (1.3.13): the minor species NO from `½N₂ + ½O₂ ⇌ NO` in lean propane combustion,
`p_NO = K_p √(p_N₂ p_O₂) = K_p p_t √(94(1 − φ))/(23.8 + 2φ)`. -/
theorem propane_NO_partialPressure {Kp pt φ : ℝ} (hpt : 0 ≤ pt) (hφ0 : 0 ≤ φ) :
    Kp * Real.sqrt ((94 / 5) / (119 / 5 + 2 * φ) * pt * (5 * (1 - φ) / (119 / 5 + 2 * φ) * pt))
      = Kp * pt * Real.sqrt (94 * (1 - φ)) / (119 / 5 + 2 * φ) := by
  have hD : 0 < 119 / 5 + 2 * φ := by linarith
  have hD' : 119 / 5 + 2 * φ ≠ 0 := hD.ne'
  have e : (94 / 5) / (119 / 5 + 2 * φ) * pt * (5 * (1 - φ) / (119 / 5 + 2 * φ) * pt)
      = (pt / (119 / 5 + 2 * φ)) ^ 2 * (94 * (1 - φ)) := by
    field_simp_ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hpt hD.le)]
  ring

/-! ### Rich mixtures: Eqs. (1.3.8)–(1.3.9) -/

/-- CO₂ moles in the rich products `a CO₂ + b CO + c H₂O + d H₂` of `φ CₘHₙ + s(O₂ + 3.76N₂)`,
as a function of `d`: `a = d + 2s − (m + n/2)φ`. -/
def richA (m n φ d : ℝ) : ℝ := d + (2 * m + n / 2) - (m + n / 2) * φ

/-- CO moles: `b = 2s(φ − 1) − d`. -/
def richB (m n φ d : ℝ) : ℝ := (2 * m + n / 2) * (φ - 1) - d

/-- H₂O moles: `c = nφ/2 − d`. -/
def richC (n φ d : ℝ) : ℝ := n * φ / 2 - d

/-- Eq. (1.3.8): the C, H, and O balances hold iff `a`, `b`, `c` are the functions of `d`
above. For propane (`m = 3`, `n = 8`) these are `a = −7φ + 10 + d`, `b = 10φ − 10 − d`,
`c = 4φ − d` (Section 1.3.2); for methane they are those of Problem 1.6. -/
theorem rich_element_balance_iff (m n φ a b c d : ℝ) :
    (m * φ = a + b ∧ n * φ = 2 * c + 2 * d ∧ 2 * stoichO2 m n = 2 * a + b + c) ↔
      (a = richA m n φ d ∧ b = richB m n φ d ∧ c = richC n φ d) := by
  unfold stoichO2 richA richB richC
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 + (1 / 2 : ℝ) * h2 - h3
    · linear_combination (-2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 + h3
    · linear_combination (-1 / 2 : ℝ) * h2
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem richA_propane (φ d : ℝ) : richA 3 8 φ d = -7 * φ + 10 + d := by
  unfold richA
  ring

theorem richB_propane (φ d : ℝ) : richB 3 8 φ d = 10 * φ - 10 - d := by
  unfold richB
  ring

theorem richC_propane (φ d : ℝ) : richC 8 φ d = 4 * φ - d := by
  unfold richC
  ring

/-- Eq. (1.3.9): the water–gas shift equilibrium `K_p = p_CO p_H₂O/(p_CO₂ p_H₂) = bc/(ad)`
is a quadratic in `d`:
`(1 − K_p) d² − (2s(φ − 1) + nφ/2 + K_p(2s − (m + n/2)φ)) d + 2s(φ − 1)(nφ/2) = 0`. -/
theorem shift_equilibrium_quadratic (m n φ d Kp : ℝ) :
    Kp * (richA m n φ d * d) = richB m n φ d * richC n φ d ↔
      (1 - Kp) * d ^ 2
        - ((2 * m + n / 2) * (φ - 1) + n * φ / 2 + Kp * ((2 * m + n / 2) - (m + n / 2) * φ)) * d
        + (2 * m + n / 2) * (φ - 1) * (n * φ / 2) = 0 := by
  unfold richA richB richC
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- The function whose zero gives the rich composition, `g(d) = bc − K_p a d`. -/
def richResidual (m n φ Kp d : ℝ) : ℝ :=
  richB m n φ d * richC n φ d - Kp * (richA m n φ d * d)

theorem continuous_richResidual (m n φ Kp : ℝ) : Continuous (richResidual m n φ Kp) := by
  unfold richResidual richA richB richC
  fun_prop

/-- Uniqueness part of `rich_major_species_exists_unique`: on the set where `a, b, c, d > 0`
the residual `bc − K_p a d` is strictly decreasing in `d`. -/
theorem richResidual_lt_of_lt {m n φ Kp d₁ d₂ : ℝ} (hK : 0 < Kp) (h : d₁ < d₂)
    (ha₁ : 0 < richA m n φ d₁) (hd₁ : 0 < d₁)
    (hb₂ : 0 < richB m n φ d₂) (hc₂ : 0 < richC n φ d₂) :
    richResidual m n φ Kp d₂ < richResidual m n φ Kp d₁ := by
  unfold richResidual
  have hb : richB m n φ d₂ < richB m n φ d₁ := by unfold richB; linarith
  have hc : richC n φ d₂ < richC n φ d₁ := by unfold richC; linarith
  have ha : richA m n φ d₁ < richA m n φ d₂ := by unfold richA; linarith
  have hbc : richB m n φ d₂ * richC n φ d₂ < richB m n φ d₁ * richC n φ d₁ :=
    mul_lt_mul'' hb hc hb₂.le hc₂.le
  have had : richA m n φ d₁ * d₁ < richA m n φ d₂ * d₂ :=
    mul_lt_mul'' ha h ha₁.le hd₁.le
  have hKad : Kp * (richA m n φ d₁ * d₁) < Kp * (richA m n φ d₂ * d₂) :=
    mul_lt_mul_of_pos_left had hK
  linarith

/-- Section 1.3.2, rich mixtures: for `1 < φ < φ_C = 2 + n/(2m)` and any `K_p > 0`, there is
exactly one `d` for which all four products `a CO₂ + b CO + c H₂O + d H₂` are positive and the
water–gas shift is in equilibrium, `K_p a d = b c`. At `φ = φ_C` the lower end of the admissible
range has `a = 0` and `c = 0` simultaneously (carbon is just fully converted to CO), so the
model ceases to apply where solid carbon starts to form. -/
theorem rich_major_species_exists_unique {m n φ Kp : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hφ1 : 1 < φ) (hφC : φ < 2 + n / (2 * m)) (hK : 0 < Kp) :
    ∃! d, 0 < richA m n φ d ∧ 0 < richB m n φ d ∧ 0 < richC n φ d ∧ 0 < d ∧
      Kp * (richA m n φ d * d) = richB m n φ d * richC n φ d := by
  -- the admissible interval `(dlo, dhi)`
  set X := (m + n / 2) * φ - (2 * m + n / 2) with hX
  set dlo := max 0 X with hdlo
  set dhi := min ((2 * m + n / 2) * (φ - 1)) (n * φ / 2) with hdhi
  have hφ0 : 0 < φ := by linarith
  have hmφ : m * φ < 2 * m + n / 2 := by
    have h2m : 0 < 2 * m := by linarith
    have : φ * (2 * m) < (2 + n / (2 * m)) * (2 * m) := mul_lt_mul_of_pos_right hφC h2m
    have hm' : m ≠ 0 := hm.ne'
    have e : (2 + n / (2 * m)) * (2 * m) = 4 * m + n := by field_simp_ring
    linarith
  have hB0 : 0 < (2 * m + n / 2) * (φ - 1) := by
    apply mul_pos <;> linarith
  have hC0 : 0 < n * φ / 2 := by positivity
  have hXB : X < (2 * m + n / 2) * (φ - 1) := by
    rw [hX]
    nlinarith [mul_pos hm hφ0]
  have hXC : X < n * φ / 2 := by
    rw [hX]
    linarith
  have hlo_le : 0 ≤ dlo := le_max_left _ _
  have hX_le : X ≤ dlo := le_max_right _ _
  have hlo_lt_B : dlo < (2 * m + n / 2) * (φ - 1) := max_lt hB0 hXB
  have hlo_lt_C : dlo < n * φ / 2 := max_lt hC0 hXC
  have hlo_lt_hi : dlo < dhi := lt_min hlo_lt_B hlo_lt_C
  have hhi_le_B : dhi ≤ (2 * m + n / 2) * (φ - 1) := min_le_left _ _
  have hhi_le_C : dhi ≤ n * φ / 2 := min_le_right _ _
  -- values of a, b, c at the ends
  have hA_eq : ∀ d, richA m n φ d = d - X := by
    intro d
    rw [hX]
    unfold richA
    ring
  have hB_eq : ∀ d, richB m n φ d = (2 * m + n / 2) * (φ - 1) - d := fun d => rfl
  have hC_eq : ∀ d, richC n φ d = n * φ / 2 - d := fun d => rfl
  -- the residual is positive at `dlo`
  have hglo : 0 < richResidual m n φ Kp dlo := by
    unfold richResidual
    have hAd : richA m n φ dlo * dlo = 0 := by
      rw [hA_eq]
      rcases le_total 0 X with h0X | hX0
      · have : dlo = X := max_eq_right h0X
        rw [this, sub_self, zero_mul]
      · have : dlo = 0 := max_eq_left hX0
        rw [this, mul_zero]
    rw [hAd, mul_zero, sub_zero, hB_eq, hC_eq]
    apply mul_pos <;> linarith
  -- the residual is negative at `dhi`
  have hghi : richResidual m n φ Kp dhi < 0 := by
    unfold richResidual
    have hBC : richB m n φ dhi * richC n φ dhi = 0 := by
      rw [hB_eq, hC_eq]
      rcases le_total ((2 * m + n / 2) * (φ - 1)) (n * φ / 2) with hle | hle
      · have : dhi = (2 * m + n / 2) * (φ - 1) := min_eq_left hle
        rw [this, sub_self, zero_mul]
      · have : dhi = n * φ / 2 := min_eq_right hle
        rw [this, sub_self, mul_zero]
    have hApos : 0 < richA m n φ dhi := by rw [hA_eq]; linarith
    have hdpos : 0 < dhi := by linarith
    have : 0 < Kp * (richA m n φ dhi * dhi) := by positivity
    rw [hBC]
    linarith
  -- existence by the intermediate value theorem
  have hmem : (0 : ℝ) ∈ Set.Icc (richResidual m n φ Kp dhi) (richResidual m n φ Kp dlo) :=
    ⟨hghi.le, hglo.le⟩
  obtain ⟨d, hd, hgd⟩ := intermediate_value_Icc' hlo_lt_hi.le
    (continuous_richResidual m n φ Kp).continuousOn hmem
  have hd_ne_lo : d ≠ dlo := by
    rintro rfl
    linarith
  have hd_ne_hi : d ≠ dhi := by
    rintro rfl
    linarith
  have hd_lo : dlo < d := lt_of_le_of_ne hd.1 (Ne.symm hd_ne_lo)
  have hd_hi : d < dhi := lt_of_le_of_ne hd.2 hd_ne_hi
  have hpos : ∀ d', dlo < d' → d' < dhi →
      0 < richA m n φ d' ∧ 0 < richB m n φ d' ∧ 0 < richC n φ d' ∧ 0 < d' := by
    intro d' h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA_eq]; linarith
    · rw [hB_eq]; linarith
    · rw [hC_eq]; linarith
    · linarith
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨ha, hb, hc, hd0⟩ := hpos d hd_lo hd_hi
    refine ⟨ha, hb, hc, hd0, ?_⟩
    unfold richResidual at hgd
    linarith
  · rintro d' ⟨ha', hb', hc', hd', heq'⟩
    have hg' : richResidual m n φ Kp d' = 0 := by
      unfold richResidual
      linarith
    obtain ⟨ha, hb, hc, hd0⟩ := hpos d hd_lo hd_hi
    rcases lt_trichotomy d' d with hlt | heq | hgt
    · have := richResidual_lt_of_lt hK hlt ha' hd' hb hc
      linarith
    · exact heq
    · have := richResidual_lt_of_lt hK hgt ha hd0 hb' hc'
      linarith

/-! ### Dissociation: Eq. (1.3.12) -/

/-- Eq. (1.3.12) for propane: with O₂ among the products, the C, H, and O balances
`3φ = a + b`, `8φ = 2c + 2d`, `10 = 2a + b + c + 2e` leave two of the five unknowns free;
in terms of `d` and `e`, `a = 10 − 7φ + d − 2e`, `b = 10φ − 10 − d + 2e`, `c = 4φ − d`. -/
theorem propane_dissociation_balance (φ a b c d e : ℝ) :
    (3 * φ = a + b ∧ 8 * φ = 2 * c + 2 * d ∧ 10 = 2 * a + b + c + 2 * e) ↔
      (a = 10 - 7 * φ + d - 2 * e ∧ b = 10 * φ - 10 - d + 2 * e ∧ c = 4 * φ - d) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 + (1 / 2 : ℝ) * h2 - h3
    · linear_combination (-2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 + h3
    · linear_combination (-1 / 2 : ℝ) * h2
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> ring

end Stoichiometry
end LawCP
