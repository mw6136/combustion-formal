import PopeTF.Ch04.MeanFlow
import PopeTF.Ch03.Moments

/-!
# Reynolds decomposition, symmetry, and closure hypotheses (Pope, Chapter 4)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

A supplement to `PopeTF.Ch04.MeanFlow`: the Reynolds decomposition, the mean substantial
derivative, the velocity-gradient identities of Exercise 4.3, the Corrsin–Kistler equation,
the vanishing of shear stresses under statistical reflection symmetry (also used in
Chapter 5), and the turbulent-viscosity and gradient-diffusion hypotheses in thin shear flows.

## Main results

* `reynolds_decomp`, `div_decomp` — the Reynolds decomposition `U = ⟨U⟩ + u` (for a scalar,
  `φ = ⟨φ⟩ + φ′`) and `∇ · U = ∇ · ⟨U⟩ + ∇ · u`, Eqs. (4.2)–(4.3) and (4.36)–(4.37).
* `avg_matD` — the mean substantial derivative, `⟨Dφ/Dt⟩ = D̄⟨φ⟩/D̄t + ∇ · ⟨uφ′⟩` for
  solenoidal `U`, Exercise 4.2, Eqs. (4.14)–(4.15).
* `velgrad_strain_rot`, `div_strain` — `(∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ) = SᵢⱼSᵢⱼ − ΩᵢⱼΩᵢⱼ` and, for
  solenoidal `U`, `∂Sᵢⱼ/∂xᵢ = ½ ∂²Uⱼ/∂xᵢ∂xᵢ`, Exercise 4.3, Eqs. (4.19)–(4.20).
* `corrsin_kistler_pointwise`, `corrsin_kistler` — the Corrsin–Kistler equation
  `∂⟨uᵢuⱼ⟩/∂xᵢ = ∂k/∂xⱼ` for an irrotational solenoidal fluctuation field, Eqs. (4.29)–(4.30).
* `reflection_cov_zero`, `reflection_stress` — statistical symmetry forces shear stresses to
  vanish, Eqs. (4.31)–(4.34) and (5.28)–(5.31).
* `IsTurbViscosity`, `turbViscosity_shear`, `IsGradDiffusion`, `gradDiffusion_shear`,
  `turbPrandtl` — the turbulent-viscosity and gradient-diffusion hypotheses, their forms
  `⟨u₁u₂⟩ = −νT ∂⟨U₁⟩/∂x₂` and `⟨u₂φ′⟩ = −ΓT ∂⟨φ⟩/∂x₂` in a thin shear flow, and the turbulent
  Prandtl number `σT ≡ νT/ΓT`, Eqs. (4.48)–(4.51).

## Implementation notes

A statistical symmetry is an algebra map `σ : R →ₐ[ℝ] R` of the random variables that
preserves every mean, `P.E (σ X) = P.E X`, for an `Expectation` `P` (`PopeTF.Ch03.Moments`).
-/

noncomputable section

namespace PopeTF.Ch04

open FieldCalculus ReynoldsAvg

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (A : ReynoldsAvg K)

/-- Eqs. (4.2), (4.36)–(4.37): the Reynolds decomposition `U = ⟨U⟩ + u` of any field into its
mean and fluctuation (for the scalar, `φ = ⟨φ⟩ + φ′`). -/
theorem reynolds_decomp (f : F) : f = A.avg f + A.fl f := by
  simp only [ReynoldsAvg.fl]
  ring

/-- Eq. (4.3): `∇ · U = ∇ · ⟨U⟩ + ∇ · u`, so a solenoidal velocity has solenoidal mean and
fluctuation. -/
theorem div_decomp (U : Fin 3 → F) :
    K.div U = K.div (fun i => A.avg (U i)) + K.div (fun i => A.fl (U i)) := by
  simp only [FieldCalculus.div, ReynoldsAvg.fl, map_sub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Eqs. (4.14)–(4.15) (Exercise 4.2): for solenoidal `U`, the mean of the substantial derivative
of a field `φ` is `⟨Dφ/Dt⟩ = D̄⟨φ⟩/D̄t + ∇ · ⟨uφ′⟩`. -/
theorem avg_matD {U : Fin 3 → F} (hU : K.div U = 0) (φ : F) :
    A.avg (K.matD U φ) = K.matD (fun i => A.avg (U i)) (A.avg φ)
      + ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl φ)) := by
  have hc := adv_conservative K U hU φ
  have hm := mean_cont K A hU
  have e : ∀ i, A.avg (U i * φ) = A.avg (U i) * A.avg φ + A.avg (A.fl (U i) * A.fl φ) :=
    fun i => A.avg_mul (U i) φ
  simp only [FieldCalculus.matD, map_add, A.avg_dt, hc, map_sum, A.avg_dx, e]
  field_expand at hm ⊢
  linear_combination A.avg φ * hm

/-- Eq. (4.19) (Exercise 4.3): `(∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ) = SᵢⱼSᵢⱼ − ΩᵢⱼΩᵢⱼ` for any velocity field (in
particular for the mean, `S̄`, `Ω̄`, Eq. (4.18)). -/
theorem velgrad_strain_rot (U : Fin 3 → F) :
    ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j)
      = ∑ i, ∑ j, K.strain U i j * K.strain U i j - ∑ i, ∑ j, K.rot U i j * K.rot U i j := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have hp : ∀ i j, K.strain U i j * K.strain U i j - K.rot U i j * K.rot U i j
      = K.dx j (U i) * K.dx i (U j) := by
    intro i j
    simp only [FieldCalculus.strain, FieldCalculus.rot]
    linear_combination (K.dx j (U i) * K.dx i (U j) * (2 * cst (1 / 2) + 1)) * hh
  have h2 : ∀ i, ∑ j, K.dx j (U i) * K.dx i (U j)
      = ∑ j, K.strain U i j * K.strain U i j - ∑ j, K.rot U i j * K.rot U i j := fun i => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (hp i j).symm
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib]

/-- Eq. (4.20) (Exercise 4.3): for a solenoidal velocity field,
`∂Sᵢⱼ/∂xᵢ = ½ ∂²Uⱼ/∂xᵢ∂xᵢ`. -/
theorem div_strain {U : Fin 3 → F} (hU : K.div U = 0) (j : Fin 3) :
    ∑ i, K.dx i (K.strain U i j) = cst (1 / 2) * ∑ i, K.dx i (K.dx i (U j)) := by
  have h0 := congrArg (K.dx 0) hU
  have h1 := congrArg (K.dx 1) hU
  have h2 := congrArg (K.dx 2) hU
  field_expand at h0 h1 h2
  revert j
  refine fin3_ind ?_ ?_ ?_
  · field_expand
    linear_combination cst (1 / 2) * h0
  · field_expand
    linear_combination cst (1 / 2) * h1
  · field_expand
    linear_combination cst (1 / 2) * h2

/-- Eq. (4.29): for an irrotational (`∂uᵢ/∂xⱼ = ∂uⱼ/∂xᵢ`), solenoidal fluctuation field,
`uᵢ(∂uᵢ/∂xⱼ − ∂uⱼ/∂xᵢ) = ∂(½uᵢuᵢ)/∂xⱼ − ∂(uᵢuⱼ)/∂xᵢ = 0`. -/
theorem corrsin_kistler_pointwise {u : Fin 3 → F} (hu : K.div u = 0)
    (hirr : ∀ i j, K.dx j (u i) = K.dx i (u j)) (j : Fin 3) :
    K.dx j (cst (1 / 2) * ∑ i, u i * u i) - ∑ i, K.dx i (u i * u j) = 0 := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have hc := hu
  field_expand at hc
  revert j
  refine fin3_ind ?_ ?_ ?_
  · have a1 := hirr 1 0
    have a2 := hirr 2 0
    field_expand
    linear_combination (-(u 0)) * hc + u 1 * a1 + u 2 * a2
      + (u 0 * K.dx 0 (u 0) + u 1 * K.dx 0 (u 1) + u 2 * K.dx 0 (u 2)) * hh
  · have a0 := hirr 0 1
    have a2 := hirr 2 1
    field_expand
    linear_combination (-(u 1)) * hc + u 0 * a0 + u 2 * a2
      + (u 0 * K.dx 1 (u 0) + u 1 * K.dx 1 (u 1) + u 2 * K.dx 1 (u 2)) * hh
  · have a0 := hirr 0 2
    have a1 := hirr 1 2
    field_expand
    linear_combination (-(u 2)) * hc + u 0 * a0 + u 1 * a1
      + (u 0 * K.dx 2 (u 0) + u 1 * K.dx 2 (u 1) + u 2 * K.dx 2 (u 2)) * hh

/-- Eq. (4.30), the Corrsin–Kistler equation: averaging Eq. (4.29), for an irrotational
solenoidal velocity-fluctuation field `∂⟨uᵢuⱼ⟩/∂xᵢ = ∂k/∂xⱼ`, with `k = ½⟨uᵢuᵢ⟩`. -/
theorem corrsin_kistler {u : Fin 3 → F} (hu : K.div u = 0)
    (hirr : ∀ i j, K.dx j (u i) = K.dx i (u j)) (j : Fin 3) :
    ∑ i, K.dx i (A.avg (u i * u j)) = K.dx j (A.avg (cst (1 / 2) * ∑ i, u i * u i)) := by
  have h := congrArg A.avg (corrsin_kistler_pointwise K hu hirr j)
  rw [map_sub, A.avg_dx, map_sum, map_zero] at h
  simp only [A.avg_dx] at h
  linear_combination -h

/-! ### Statistical symmetry -/

section Symmetry

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)

open PopeTF.Ch03.Expectation

/-- Eqs. (4.31)–(4.34) and (5.28)–(5.31): if the statistics are invariant under a reflection
`σ` (an algebra automorphism of the random variables preserving all means, e.g. `x₃ → −x₃` with
`u₃ → −u₃`, Eq. (4.32)), then a variable `w` that changes sign under `σ` is uncorrelated with any
variable `u` that is unchanged: `⟨uw⟩ = 0`. -/
theorem reflection_cov_zero (σ : R →ₐ[ℝ] R) (hσ : ∀ X, P.E (σ X) = P.E X) {u w : R}
    (hu : σ u = u) (hw : σ w = -w) : P.cov u w = 0 := by
  have hEw : P.E w = 0 := by
    have h := hσ w
    rw [hw, map_neg] at h
    linarith
  have hk : ∀ c : ℝ, σ (k c) = k c := fun c => AlgHom.commutes σ c
  have hfu : σ (P.fl u) = P.fl u := by
    simp only [PopeTF.Ch03.Expectation.fl, map_sub, hu, hk]
  have hfw : P.fl w = w := by
    simp only [PopeTF.Ch03.Expectation.fl, hEw, PopeTF.Ch03.Expectation.k, map_zero, sub_zero]
  have h := hσ (P.fl u * P.fl w)
  rw [map_mul, hfu, hfw, hw, mul_neg, map_neg] at h
  rw [PopeTF.Ch03.Expectation.cov, hfw]
  linarith

/-- Eqs. (4.32)–(4.33) and (5.31): in a statistically two-dimensional flow (statistics
invariant under `x₃ → −x₃`, which reverses `u₃` only) the Reynolds-stress tensor has
`⟨u₁u₃⟩ = ⟨u₂u₃⟩ = 0`; reflection about the plane `x₂ = 0` (4.34) similarly gives
`⟨u₁u₂⟩ = 0` there. -/
theorem reflection_stress (σ : R →ₐ[ℝ] R) (hσ : ∀ X, P.E (σ X) = P.E X) (u : Fin 3 → R)
    (h0 : σ (u 0) = u 0) (h1 : σ (u 1) = u 1) (h2 : σ (u 2) = -u 2) :
    P.cov (u 0) (u 2) = 0 ∧ P.cov (u 1) (u 2) = 0 :=
  ⟨reflection_cov_zero P σ hσ h0 h2, reflection_cov_zero P σ hσ h1 h2⟩

end Symmetry

/-! ### Turbulent viscosity and gradient diffusion -/

/-- Eq. (4.48): the turbulent-viscosity hypothesis, `aᵢⱼ ≡ ⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ = −2νT S̄ᵢⱼ`. -/
def IsTurbViscosity (R : Fin 3 → Fin 3 → F) (kk νT : F) (Ub : Fin 3 → F) : Prop :=
  ∀ i j, R i j - cst (2 / 3) * kk * cst (kd i j) = -(2 * νT * K.strain Ub i j)

/-- Eq. (4.50): in a thin shear flow with mean velocity `⟨U₁⟩(x₂)` (so `∂⟨U₂⟩/∂x₁ = 0`), the
turbulent-viscosity hypothesis reduces to `⟨u₁u₂⟩ = −νT ∂⟨U₁⟩/∂x₂`. -/
theorem turbViscosity_shear {R : Fin 3 → Fin 3 → F} {kk νT : F} {Ub : Fin 3 → F}
    (h : IsTurbViscosity K R kk νT Ub) (hU : K.dx 0 (Ub 1) = 0) :
    R 0 1 = -(νT * K.dx 1 (Ub 0)) := by
  have e := h 0 1
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  simp only [FieldCalculus.strain, hU, pope_idx, cst_zero] at e
  linear_combination e - νT * K.dx 1 (Ub 0) * hh

/-- Eqs. (4.42) and (4.49): the gradient-diffusion hypothesis `⟨uφ′⟩ = −ΓT ∇⟨φ⟩`. -/
def IsGradDiffusion (uφ : Fin 3 → F) (ΓT φb : F) : Prop := ∀ i, uφ i = -(ΓT * K.dx i φb)

/-- Eq. (4.49): in a thin shear flow only the cross-stream flux appears,
`⟨u₂φ′⟩ = −ΓT ∂⟨φ⟩/∂x₂`. -/
theorem gradDiffusion_shear {uφ : Fin 3 → F} {ΓT φb : F} (h : IsGradDiffusion K uφ ΓT φb) :
    uφ 1 = -(ΓT * K.dx 1 φb) :=
  h 1

/-- Eq. (4.51): the turbulent Prandtl number `σT ≡ νT/ΓT`. -/
def turbPrandtl (νT ΓT : ℝ) : ℝ := νT / ΓT

/-- Eq. (4.51): `ΓT = νT/σT`. -/
theorem turbPrandtl_diffusivity (νT ΓT : ℝ) (hν : νT ≠ 0) :
    ΓT = νT / turbPrandtl νT ΓT := by
  rw [turbPrandtl]
  field_ring

end PopeTF.Ch04
