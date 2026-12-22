import PopeTF.Basic

/-!
# Rates of strain and rotation (Pope, Section 2.8)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The decomposition of the velocity gradient into isotropic, symmetric-deviatoric, and
antisymmetric parts, Newton's stress law in terms of the rate of strain, the relations between
rotation and vorticity, and simple shear. Here `A i j = ∂Uᵢ/∂xⱼ` is the velocity-gradient
tensor at a point.

## Main results

* `velGrad_decomp` — Eq. (2.69): `∂Uᵢ/∂xⱼ = ⅓Δδᵢⱼ + S̃ᵢⱼ + Ωᵢⱼ` with the deviatoric strain
  `S̃ = S − ⅓Δδ` (which is `S`, Eq. (2.70), when `Δ = 0`), and `Ω` from Eq. (2.71).
* `newton_stress_strain` — Eq. (2.72): `τᵢⱼ = −Pδᵢⱼ + 2μSᵢⱼ`.
* `vortOfGrad`, `vorticity_rotation`, `rotation_vorticity` — Eqs. (2.73)–(2.74), (A.61),
  (A.71)–(A.73): `ωᵢ = εᵢⱼₖ∂Uₖ/∂xⱼ = −εᵢⱼₖΩⱼₖ` and `Ωᵢⱼ = −½εᵢⱼₖωₖ`.
* `rotation_vorticity_zero` — `Ωᵢⱼωⱼ = 0` (so vortex stretching involves only the strain,
  Eq. (2.75)).
* `simpleShear_strain`, `simpleShear_rotation`, `simpleShear_vorticity` — Exercise 2.13: the rate
  of strain, the rate of rotation, and the vorticity of simple shear.
-/

noncomputable section

namespace PopeTF.Ch02

/-- The dilatation `Δ = ∂Uᵢ/∂xᵢ`. -/
def dilatation (A : Ten) : ℝ := tr A

/-- Eq. (2.69): decomposition of the velocity gradient into isotropic, symmetric-deviatoric, and
antisymmetric parts. -/
theorem velGrad_decomp (A : Ten) (i j : Fin 3) :
    A i j = dilatation A / 3 * kd i j + devPart (symPart A) i j + antiPart A i j := by
  have htr : tr (symPart A) = tr A := by
    simp only [tr_expand, symPart]; ring
  have hd : devPart (symPart A) i j = symPart A i j - tr A / 3 * kd i j := by
    simp only [devPart]
    rw [htr]
  rw [hd]
  simp only [dilatation, symPart, antiPart]
  ring

/-- For a solenoidal velocity field the symmetric part is already deviatoric, so Eq. (2.69)
reads `∂Uᵢ/∂xⱼ = Sᵢⱼ + Ωᵢⱼ` with `S` from Eq. (2.70). -/
theorem velGrad_decomp_solenoidal (A : Ten) (h : dilatation A = 0) (i j : Fin 3) :
    devPart (symPart A) i j = symPart A i j ∧ A i j = symPart A i j + antiPart A i j := by
  refine ⟨?_, sym_add_anti A i j⟩
  have htr : tr (symPart A) = 0 := by
    have e : tr (symPart A) = tr A := by simp only [tr_expand, symPart]; ring
    rw [e]
    exact h
  simp only [devPart, htr, zero_div, zero_mul, sub_zero]

/-- Eq. (2.72): the Newtonian stress law (2.32) in terms of the rate of strain. -/
theorem newton_stress_strain (P mu : ℝ) (A : Ten) (i j : Fin 3) :
    -P * kd i j + mu * (A i j + A j i) = -P * kd i j + 2 * mu * symPart A i j := by
  simp only [symPart]; ring

/-- The vorticity from the velocity gradient, Eq. (A.61): `ωᵢ = εᵢⱼₖ ∂Uₖ/∂xⱼ`. -/
def vortOfGrad (A : Ten) : Vec := fun i => ∑ j, ∑ k, eps i j k * A k j

/-- Eq. (2.73) (and Exercise A.12, Eq. (A.71)): `ωᵢ = −εᵢⱼₖΩⱼₖ`. -/
theorem vorticity_rotation (A : Ten) : vortOfGrad A = axial (antiPart A) := by
  funext i
  fin_cases i <;> simp [vortOfGrad, axial, antiPart, Fin.sum_univ_three] <;> ring

/-- Eq. (2.74) (Exercise A.13, Eq. (A.73)): `Ωᵢⱼ = −½εᵢⱼₖωₖ`. -/
theorem rotation_vorticity (A : Ten) : antiPart A = spin (vortOfGrad A) := by
  rw [vorticity_rotation]
  exact (spin_axial _ (antiPart_anti A)).symm

/-- The rate of rotation annihilates the vorticity: `Ωᵢⱼωⱼ = 0` (so vortex stretching involves
only the strain, Eq. (2.75)). -/
theorem rotation_vorticity_zero (A : Ten) (i : Fin 3) :
    ∑ j, antiPart A i j * vortOfGrad A j = 0 := by
  fin_cases i <;> simp [vortOfGrad, antiPart, Fin.sum_univ_three] <;> ring

/-- Simple shear with shear rate `γ = ∂U₁/∂x₂` (Exercise 2.13). -/
def simpleShear (γ : ℝ) : Ten := fun i j => if i = 0 ∧ j = 1 then γ else 0

/-- Exercise 2.13: in simple shear `S₁₂ = S₂₁ = γ/2` and all other components vanish. -/
theorem simpleShear_strain (γ : ℝ) (i j : Fin 3) :
    symPart (simpleShear γ) i j
      = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then γ / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [symPart, simpleShear]

/-- Exercise 2.13: in simple shear `Ω₁₂ = −Ω₂₁ = γ/2` and all other components vanish. -/
theorem simpleShear_rotation (γ : ℝ) (i j : Fin 3) :
    antiPart (simpleShear γ) i j
      = if i = 0 ∧ j = 1 then γ / 2 else if i = 1 ∧ j = 0 then -(γ / 2) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [antiPart, simpleShear]
  ring

/-- Exercise 2.13: in simple shear the vorticity is `ω = (0, 0, −γ)`. -/
theorem simpleShear_vorticity (γ : ℝ) :
    vortOfGrad (simpleShear γ) 0 = 0 ∧ vortOfGrad (simpleShear γ) 1 = 0
      ∧ vortOfGrad (simpleShear γ) 2 = -γ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [vortOfGrad, simpleShear, Fin.sum_univ_three]

end PopeTF.Ch02
