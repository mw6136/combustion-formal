import PopeTF.Ch02.Continuum

/-!
# The Lorenz equations (Pope, Section 3.1)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Lorenz system, Eq. (3.1), is the book's example of deterministic chaos. This file states
its vector field and proves basic properties of it: a constant divergence, the equilibria, and
a reflection symmetry.

## Main results

* `lorenz`, `lorenzParams` — the vector field of Eq. (3.1) and the coefficients stated with it.
* `lorenz_div` — its divergence is the constant `−(σ + 1 + β)`, negative for `σ + 1 + β > 0`,
  so volumes in phase space contract.
* `lorenz_fixed_origin`, `lorenz_fixed_C` — the equilibria `0` and, for `ρ ≥ 1` and `β ≥ 0`,
  `(±√(β(ρ−1)), ±√(β(ρ−1)), ρ − 1)`.
* `lorenz_symmetry` — the symmetry `(x, y, z) ↦ (−x, −y, z)`.
-/

noncomputable section

namespace PopeTF.Ch03

/-- The Lorenz vector field, Eq. (3.1): `ẋ = σ(y − x)`, `ẏ = ρx − y − xz`, `ż = −βz + xy`. -/
def lorenz (σ ρ β : ℝ) (v : Vec) : Vec :=
  ![σ * (v 1 - v 0), ρ * v 0 - v 1 - v 0 * v 2, -β * v 2 + v 0 * v 1]

/-- The coefficients stated with Eq. (3.1): `σ = 10`, `β = 8/3`, `ρ = 28`, stored as the triple
`(σ, ρ, β)` (the argument order of `lorenz`). -/
noncomputable def lorenzParams : ℝ × ℝ × ℝ := (10, 28, 8 / 3)

/-- The divergence of the Lorenz vector field is the constant `−(σ + 1 + β)`, so (for
`σ + 1 + β > 0`) volumes in phase space contract. -/
theorem lorenz_div (σ ρ β : ℝ) (x : Vec) :
    ∑ i, Ch02.pderiv (fun v => lorenz σ ρ β v i) i x = -(σ + 1 + β) := by
  have h0 : Ch02.pderiv (fun v => lorenz σ ρ β v 0) 0 x = -σ := by
    have e : (fun s => lorenz σ ρ β (Function.update x 0 s) 0) = fun s => σ * (x 1 - s) := by
      funext s; simp [lorenz, Function.update_apply]
    unfold Ch02.pderiv; rw [e]
    exact (((hasDerivAt_const (x 0) (x 1)).sub (hasDerivAt_id' (x 0))).const_mul σ).deriv.trans
      (by ring)
  have h1 : Ch02.pderiv (fun v => lorenz σ ρ β v 1) 1 x = -1 := by
    have e : (fun s => lorenz σ ρ β (Function.update x 1 s) 1)
        = fun s => ρ * x 0 - s - x 0 * x 2 := by
      funext s; simp [lorenz, Function.update_apply]
    unfold Ch02.pderiv; rw [e]
    exact (((hasDerivAt_const (x 1) (ρ * x 0)).sub (hasDerivAt_id' (x 1))).sub_const
      (x 0 * x 2)).deriv.trans (by ring)
  have h2 : Ch02.pderiv (fun v => lorenz σ ρ β v 2) 2 x = -β := by
    have e : (fun s => lorenz σ ρ β (Function.update x 2 s) 2) = fun s => -β * s + x 0 * x 1 := by
      funext s; simp [lorenz, Function.update_apply]
    unfold Ch02.pderiv; rw [e]
    exact (((hasDerivAt_id' (x 2)).const_mul (-β)).add_const (x 0 * x 1)).deriv.trans (by ring)
  rw [Fin.sum_univ_three, h0, h1, h2]; ring

/-- The origin is an equilibrium of the Lorenz system. -/
theorem lorenz_fixed_origin (σ ρ β : ℝ) : lorenz σ ρ β 0 = 0 := by
  funext i; fin_cases i <;> simp [lorenz]

/-- For `ρ > 1` the points `(±√(β(ρ−1)), ±√(β(ρ−1)), ρ − 1)` are equilibria. -/
theorem lorenz_fixed_C (σ ρ β : ℝ) (hρ : 1 ≤ ρ) (hβ : 0 ≤ β) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    lorenz σ ρ β ![s * Real.sqrt (β * (ρ - 1)), s * Real.sqrt (β * (ρ - 1)), ρ - 1] = 0 := by
  have hq : Real.sqrt (β * (ρ - 1)) ^ 2 = β * (ρ - 1) :=
    Real.sq_sqrt (mul_nonneg hβ (by linarith))
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  funext i
  fin_cases i
  · simp [lorenz]
  · simp [lorenz]; ring
  · simp [lorenz]
    have : s * Real.sqrt (β * (ρ - 1)) * (s * Real.sqrt (β * (ρ - 1)))
        = s ^ 2 * Real.sqrt (β * (ρ - 1)) ^ 2 := by ring
    rw [this, hs2, hq]; ring

/-- The Lorenz equations are invariant under `(x, y, z) ↦ (−x, −y, z)`. -/
theorem lorenz_symmetry (σ ρ β : ℝ) (v : Vec) :
    lorenz σ ρ β ![-v 0, -v 1, v 2] = ![-(lorenz σ ρ β v 0), -(lorenz σ ρ β v 1),
      lorenz σ ρ β v 2] := by
  funext i; fin_cases i <;> simp [lorenz] <;> ring

end PopeTF.Ch03
