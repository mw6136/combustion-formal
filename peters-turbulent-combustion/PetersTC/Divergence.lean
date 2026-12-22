import Mathlib

/-!
# The divergence of a vector field

The divergence of `F : E → E` at `x` is the trace of its Fréchet derivative `fderiv 𝕜 F x`.
The definition uses no basis and no inner product. It is stated for any normed space over a
nontrivially normed field and is meaningful when `E` is finite-dimensional (`LinearMap.trace`
returns `0` on spaces without a finite basis). Coordinate formulas are theorems, not the
definition.

This file depends only on Mathlib and is written to be upstreamed. The signature
`divergence 𝕜 F x` is the one used by Physlib (`Physlib.Mathematics.Calculus.Divergence`), so
code written against either definition transfers directly.

## Main results

* `divergence` — the divergence `div F x`, the trace of `fderiv 𝕜 F x : E →L[𝕜] E`.
* `divergence_eq_sum_basis` — in a finite basis `b`, `div F x = ∑ i, b.repr (DF(x) (b i)) i`.
* `divergence_eq_sum_inner` — in an orthonormal basis, `div F x = ∑ i, ⟪b i, DF(x) (b i)⟫`.
* `divergence_pi` — on `ι → 𝕜`, `div F x = ∑ i, DF(x) (Pi.single i 1) i`, the sum of the diagonal
  partial derivatives. This is the integrand of Mathlib's divergence theorem on boxes,
  `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
* `divergence_add`, `divergence_sub`, `divergence_neg`, `divergence_const_smul`, `divergence_sum` —
  linearity.
* `divergence_const`, `divergence_id` — a constant field has zero divergence, and the position field
  `y ↦ y` has divergence equal to the dimension.
* `trace_smulRight` — the trace of the rank-one map `v ↦ φ v • w` is `φ w`.
* `divergence_smul` — the product rule `div (f • F) x = f x * div F x + Df(x) (F x)`.
-/

noncomputable section

open scoped TensorProduct

namespace PetersTC

section NormedSpace

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The divergence of a vector field `F : E → E` at `x`: the trace of the derivative
`fderiv 𝕜 F x : E →L[𝕜] E`. -/
def divergence (F : E → E) (x : E) : 𝕜 :=
  LinearMap.trace 𝕜 E (fderiv 𝕜 F x : E →ₗ[𝕜] E)

variable {𝕜}

/-- The trace of the rank-one map `v ↦ φ v • w` is `φ w`. -/
theorem trace_smulRight [FiniteDimensional 𝕜 E] (φ : E →L[𝕜] 𝕜) (w : E) :
    LinearMap.trace 𝕜 E (φ.smulRight w : E →ₗ[𝕜] E) = φ w := by
  have h : (φ.smulRight w : E →ₗ[𝕜] E) = dualTensorHom 𝕜 E E ((φ : E →ₗ[𝕜] 𝕜) ⊗ₜ[𝕜] w) := by
    ext v
    simp [dualTensorHom_apply]
  rw [h, LinearMap.trace_eq_contract_apply, contractLeft_apply, ContinuousLinearMap.coe_coe]

/-- The divergence in a finite basis `b`: `div F x = ∑ i, b.repr (DF(x) (b i)) i`. -/
theorem divergence_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι 𝕜 E)
    (F : E → E) (x : E) :
    divergence 𝕜 F x = ∑ i, b.repr (fderiv 𝕜 F x (b i)) i := by
  rw [divergence, LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]

/-- On `ι → 𝕜` the divergence is the sum of the diagonal partial derivatives,
`∑ i, ∂Fᵢ/∂xᵢ`. -/
theorem divergence_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → 𝕜) → ι → 𝕜)
    (x : ι → 𝕜) :
    divergence 𝕜 F x = ∑ i, fderiv 𝕜 F x (Pi.single i 1) i := by
  rw [divergence_eq_sum_basis (Pi.basisFun 𝕜 ι)]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr]

variable {F G : E → E} {x : E}

theorem divergence_add (hF : DifferentiableAt 𝕜 F x) (hG : DifferentiableAt 𝕜 G x) :
    divergence 𝕜 (fun y => F y + G y) x = divergence 𝕜 F x + divergence 𝕜 G x := by
  simp only [divergence, fderiv_add hF hG, ContinuousLinearMap.coe_add, map_add]

theorem divergence_sub (hF : DifferentiableAt 𝕜 F x) (hG : DifferentiableAt 𝕜 G x) :
    divergence 𝕜 (fun y => F y - G y) x = divergence 𝕜 F x - divergence 𝕜 G x := by
  simp only [divergence, fderiv_sub hF hG, ContinuousLinearMap.coe_sub, map_sub]

theorem divergence_neg (F : E → E) (x : E) :
    divergence 𝕜 (fun y => -F y) x = -divergence 𝕜 F x := by
  simp only [divergence, fderiv_neg, ContinuousLinearMap.coe_neg, map_neg]

theorem divergence_const_smul (c : 𝕜) (hF : DifferentiableAt 𝕜 F x) :
    divergence 𝕜 (fun y => c • F y) x = c * divergence 𝕜 F x := by
  simp only [divergence, fderiv_const_smul hF c, ContinuousLinearMap.coe_smul, map_smul,
    smul_eq_mul]

theorem divergence_sum {ι : Type*} (s : Finset ι) {F : ι → E → E}
    (hF : ∀ i ∈ s, DifferentiableAt 𝕜 (F i) x) :
    divergence 𝕜 (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, divergence 𝕜 (F i) x := by
  simp only [divergence, fderiv_sum hF, ContinuousLinearMap.coe_sum, map_sum]

/-- A constant field has zero divergence. -/
theorem divergence_const (c : E) (x : E) : divergence 𝕜 (fun _ : E => c) x = 0 := by
  simp [divergence]

/-- The position field `y ↦ y` has divergence equal to the dimension. -/
theorem divergence_id [FiniteDimensional 𝕜 E] (x : E) :
    divergence 𝕜 (fun y : E => y) x = Module.finrank 𝕜 E := by
  simp [divergence, LinearMap.trace_id]

/-- Product rule: `div (f • F) x = f x * div F x + Df(x) (F x)`. In an inner product space
`Df(x) (F x) = ⟪∇f(x), F x⟫`. -/
theorem divergence_smul [FiniteDimensional 𝕜 E] {f : E → 𝕜} (hf : DifferentiableAt 𝕜 f x)
    (hF : DifferentiableAt 𝕜 F x) :
    divergence 𝕜 (fun y => f y • F y) x = f x * divergence 𝕜 F x + fderiv 𝕜 f x (F x) := by
  simp only [divergence]
  rw [fderiv_smul hf hF, ContinuousLinearMap.coe_add, map_add, ContinuousLinearMap.coe_smul,
    map_smul, smul_eq_mul, trace_smulRight]

end NormedSpace

section InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The divergence in an orthonormal basis: `div F x = ∑ i, ⟪b i, DF(x) (b i)⟫`. -/
theorem divergence_eq_sum_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (F : E → E) (x : E) :
    divergence 𝕜 F x = ∑ i, @inner 𝕜 _ _ (b i) (fderiv 𝕜 F x (b i)) := by
  rw [divergence_eq_sum_basis b.toBasis]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

end InnerProductSpace

end PetersTC
