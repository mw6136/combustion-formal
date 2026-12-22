import LawCP.Basic

/-!
# Mixture composition: mole fractions, mass fractions, and partial pressures (Law, Sections 1.2–1.3)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Relations used throughout the book: Section 1.2.5 (`Xᵢ = pᵢ/p`, `Yᵢ = XᵢWᵢ/∑XⱼWⱼ`),
Eq. (1.3.4) (`Nᵢ = N_t pᵢ/p_t`), and later Eqs. (5.2.x).

## Main results

* `moleFrac`, `meanW`, `massFrac` — the mole fraction `Xᵢ = Nᵢ/∑Nⱼ`, the mean molecular weight
  `W̄ = ∑XⱼWⱼ`, and the mass fraction `Yᵢ = XᵢWᵢ/W̄`.
* `sum_moleFrac`, `sum_massFrac` — the fractions sum to one.
* `moleFrac_eq_of_massFrac` — the inverse relation `Xᵢ = (Yᵢ/Wᵢ)/∑(Yⱼ/Wⱼ)`.
* `meanW_eq_inv_sum` — `W̄ = ∑XⱼWⱼ = 1/∑(Yⱼ/Wⱼ)`.
* `partialPressure_ratio_eq_mole_ratio`, `shift_ratio_eq_mole_ratio` — ratios of partial
  pressures equal ratios of mole numbers, Eq. (1.3.4), which is why reactions with
  `∑(ν″ − ν′) = 0` (such as the water–gas shift, Eq. (1.3.9)) have equilibrium relations free of
  pressure and total moles.
-/

noncomputable section

namespace LawCP
namespace Mixture

variable {ι : Type*} [Fintype ι]

/-- Mole fraction from mole numbers (or partial pressures), `Xᵢ = Nᵢ / ∑ Nⱼ`. -/
def moleFrac (N : ι → ℝ) (i : ι) : ℝ := N i / ∑ j, N j

/-- Mean molecular weight, `W̄ = ∑ Xⱼ Wⱼ`. -/
def meanW (X W : ι → ℝ) : ℝ := ∑ j, X j * W j

/-- Mass fraction from mole fractions, `Yᵢ = Xᵢ Wᵢ / W̄`. -/
def massFrac (X W : ι → ℝ) (i : ι) : ℝ := X i * W i / meanW X W

theorem sum_moleFrac (N : ι → ℝ) (h : ∑ j, N j ≠ 0) : ∑ i, moleFrac N i = 1 := by
  unfold moleFrac
  rw [← Finset.sum_div, div_self h]

theorem sum_massFrac (X W : ι → ℝ) (h : meanW X W ≠ 0) : ∑ i, massFrac X W i = 1 := by
  unfold massFrac
  rw [← Finset.sum_div]
  exact div_self h

theorem massFrac_div_W (X W : ι → ℝ) (hW : ∀ j, W j ≠ 0) (hm : meanW X W ≠ 0) (j : ι) :
    massFrac X W j / W j = X j / meanW X W := by
  unfold massFrac
  have := hW j
  field_simp_ring

/-- The inverse relation `Xᵢ = (Yᵢ/Wᵢ) / ∑ⱼ (Yⱼ/Wⱼ)`. -/
theorem moleFrac_eq_of_massFrac (X W : ι → ℝ) (hW : ∀ j, W j ≠ 0) (hX : ∑ j, X j = 1)
    (hm : meanW X W ≠ 0) (i : ι) :
    X i = (massFrac X W i / W i) / ∑ j, massFrac X W j / W j := by
  rw [Finset.sum_congr rfl fun j _ => massFrac_div_W X W hW hm j, ← Finset.sum_div, hX,
    massFrac_div_W X W hW hm i]
  field_simp_ring

/-- `W̄ = 1 / ∑ⱼ (Yⱼ/Wⱼ)`. -/
theorem meanW_eq_inv_sum (X W : ι → ℝ) (hW : ∀ j, W j ≠ 0) (hX : ∑ j, X j = 1)
    (hm : meanW X W ≠ 0) :
    meanW X W = 1 / ∑ j, massFrac X W j / W j := by
  rw [Finset.sum_congr rfl fun j _ => massFrac_div_W X W hW hm j, ← Finset.sum_div, hX]
  field_simp_ring

/-- Eq. (1.3.4): with `pᵢ = (Nᵢ/N_t) p_t`, ratios of partial pressures equal ratios of mole
numbers. -/
theorem partialPressure_ratio_eq_mole_ratio {Na Nb Nt pt : ℝ} (hNt : Nt ≠ 0) (hpt : pt ≠ 0)
    (hNb : Nb ≠ 0) : (Na / Nt * pt) / (Nb / Nt * pt) = Na / Nb := by
  field_simp_ring

/-- For a reaction `A + B ⇌ C + D` with no change in mole number (e.g. the water–gas shift
`CO₂ + H₂ ⇌ CO + H₂O`, Eq. (1.3.9)), the partial-pressure ratio `p_C p_D/(p_A p_B)` equals the
mole-number ratio `N_C N_D/(N_A N_B)`, independent of `p_t` and `N_t`. -/
theorem shift_ratio_eq_mole_ratio {Na Nb Nc Nd Nt pt : ℝ} (hNt : Nt ≠ 0) (hpt : pt ≠ 0)
    (hNa : Na ≠ 0) (hNb : Nb ≠ 0) :
    (Nc / Nt * pt) * (Nd / Nt * pt) / ((Na / Nt * pt) * (Nb / Nt * pt)) = Nc * Nd / (Na * Nb) := by
  field_simp_ring

/-- Mole fractions of a mixture whose total is fixed: if `∑ Nⱼ = Nt`, then
`Xᵢ = Nᵢ/Nt`. -/
theorem moleFrac_eq_div_total (N : ι → ℝ) {Nt : ℝ} (h : ∑ j, N j = Nt) (i : ι) :
    moleFrac N i = N i / Nt := by
  unfold moleFrac
  rw [h]

end Mixture
end LawCP
