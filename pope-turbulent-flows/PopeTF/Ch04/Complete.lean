import PopeTF.Ch04.Supplement
import PopeTF.Ch02.Complete

/-!
# The momentum flux through a control surface and Exercise 4.5 (Pope, Section 4.2)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The mean momentum flux through a fixed surface element, in which `−ρ⟨uᵢuⱼ⟩` acts as a stress,
and Exercise 4.5 on the Reynolds stresses measured in homogeneous turbulent shear flow.

## Main results

* `mean_momentum_flux` — the mean momentum flux through a fixed surface contains the Reynolds
  stress, Eqs. (4.22)–(4.23).
* `shearFlowStress`, `shearFlow_tke`, `shearFlow_b`, `shearFlow_corr` — the measured stresses,
  normalized by `k`, satisfy `½⟨uᵢuᵢ⟩/k = 1` and give the normalized anisotropy `bᵢⱼ` and the
  correlation coefficient `ρ₁₂ ≈ −0.487`, Exercise 4.5, Eq. (4.35).
-/

noncomputable section

namespace PopeTF.Ch04

open FieldCalculus ReynoldsAvg

section Flux

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F} (A : ReynoldsAvg K)

/-- Eqs. (4.22)–(4.23): through a fixed surface element with (deterministic) unit normal `n`,
momentum enters at the rate `ρUⱼ(−U · n)` per unit area (4.22). Its mean is
`−ρ(⟨Uᵢ⟩⟨Uⱼ⟩ + ⟨uᵢuⱼ⟩)nᵢ` (4.23): besides the mean convective flux, the fluctuations transport
momentum at the rate `−ρ⟨uᵢuⱼ⟩nᵢ`, so `−ρ⟨uᵢuⱼ⟩` acts as a stress. (Integrated over the bounding
surface, the divergence theorem gives the volume form of (4.23); see
`Ch02.box_flux_eq_dilatation`.) -/
theorem mean_momentum_flux (ρ : ℝ) (U : Fin 3 → F) (n : Fin 3 → ℝ) (j : Fin 3) :
    A.avg (cst ρ * U j * -(∑ i, U i * cst (n i)))
      = -(cst ρ * ∑ i, (A.avg (U i) * A.avg (U j) + A.avg (A.fl (U i) * A.fl (U j)))
          * cst (n i)) := by
  have e : cst ρ * U j * -(∑ i, U i * cst (n i))
      = -(∑ i, cst (ρ * n i) * (U i * U j)) := by
    simp only [Fin.sum_univ_three, cst_mul]
    ring
  rw [e, map_neg, map_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.avg_cst_mul, avg_UU K A U i j, cst_mul]
  ring

end Flux

/-! ### Exercise 4.5 -/

/-- Exercise 4.5, Eq. (4.35): the Reynolds stresses, normalized by `k`, measured in homogeneous
turbulent shear flow (`∂⟨U₁⟩/∂x₂` the only nonzero mean velocity gradient). -/
def shearFlowStress : Ten := !![1.08, -0.32, 0; -0.32, 0.40, 0; 0, 0, 0.52]

/-- Eq. (4.35): the entries of the measured stress tensor. -/
theorem shearFlowStress_entries :
    shearFlowStress 0 0 = 1.08 ∧ shearFlowStress 0 1 = -0.32 ∧ shearFlowStress 0 2 = 0 ∧
      shearFlowStress 1 1 = 0.40 ∧ shearFlowStress 1 2 = 0 ∧ shearFlowStress 2 2 = 0.52 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [shearFlowStress]

/-- Exercise 4.5, Eq. (4.35): the data are consistent with the normalization — since the stresses
are given in units of `k`, `½⟨uᵢuᵢ⟩/k = ½(1.08 + 0.40 + 0.52) = 1`. -/
theorem shearFlow_tke : tke shearFlowStress = 1 := by
  obtain ⟨e00, -, -, e11, -, e22⟩ := shearFlowStress_entries
  rw [tke, tr_expand, e00, e11, e22]
  norm_num

/-- Exercise 4.5(a), Eq. (4.35): the normalized anisotropy `bᵢⱼ = ⟨uᵢuⱼ⟩/(2k) − ⅓δᵢⱼ` has
`b₁₁ = 31/150`, `b₁₂ = −0.16`, `b₁₃ = 0`, `b₂₂ = −2/15`, `b₂₃ = 0`, `b₃₃ = −11/150` (and
`aᵢⱼ/k = 2bᵢⱼ`). -/
theorem shearFlow_b :
    bAniso shearFlowStress 0 0 = 31 / 150 ∧ bAniso shearFlowStress 0 1 = -0.16 ∧
      bAniso shearFlowStress 0 2 = 0 ∧ bAniso shearFlowStress 1 1 = -2 / 15 ∧
      bAniso shearFlowStress 1 2 = 0 ∧ bAniso shearFlowStress 2 2 = -11 / 150 := by
  obtain ⟨e00, e01, e02, e11, e12, e22⟩ := shearFlowStress_entries
  have hk := shearFlow_tke
  simp only [bAniso, aniso, hk, e00, e01, e02, e11, e12, e22, pope_idx]
  norm_num

/-- Exercise 4.5(b), Eq. (4.35): the correlation coefficient between `u₁` and `u₂` is
`ρ₁₂ = ⟨u₁u₂⟩/(⟨u₁²⟩⟨u₂²⟩)^{1/2} = −0.32/(1.08 × 0.40)^{1/2}`, negative with `ρ₁₂² = 32/135`
(`ρ₁₂ ≈ −0.487`). -/
theorem shearFlow_corr :
    (shearFlowStress 0 1 / Real.sqrt (shearFlowStress 0 0 * shearFlowStress 1 1)) ^ 2
        = 32 / 135 ∧
      shearFlowStress 0 1 / Real.sqrt (shearFlowStress 0 0 * shearFlowStress 1 1) < 0 := by
  obtain ⟨e00, e01, -, e11, -, -⟩ := shearFlowStress_entries
  rw [e00, e01, e11]
  constructor
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

end PopeTF.Ch04
