import PetersTC.Divergence
import PetersTC.Ch1.Scalars
import PetersTC.Ch2.LevelSet

/-!
# Vector-calculus identities (Peters, Sections 1.5, 2.5–2.6, 3.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The divergence is defined in `PetersTC.Divergence` as the trace of the derivative, with its
linearity, product rule, and coordinate formulas. This file works on a finite-dimensional real
inner product space and proves the gradient form of the derivative and the chain-rule form of
the product rule. With these, steps that earlier files took as pointwise hypotheses become
theorems: the expansion of the heat-flux divergence behind the temperature equation, the
curvature of a level set, and the splitting of the diffusion term.

## Main results

* `inner_gradient` — `∇f·v` is the directional derivative `Df(x) v`.
* `divergence_smul_comp` — the chain-rule form `∇·(h(T) j) = h(T) ∇·j + h'(T) j·∇T`.
* `divergence_heatFlux`, `temperature_equation_fields` — the expansion of `∇·j_q` behind the
  temperature equation (1.76).
* `normalField` — the unit normal field `n = -∇G/|∇G|` of the level sets of `G`, Eq. (2.54).
* `divergence_normalField` — the curvature of a level set, `κ = ∇·n = -(∇²G - n·∇(n·∇G))/|∇G|`,
  Eq. (2.64).
* `divergence_diffusion` — `∇·(ρD∇Z) = -ρD|∇Z|κ + n·∇(ρD n·∇Z)`, Eqs. (2.111) and (3.141).
-/

noncomputable section

namespace PetersTC

namespace VectorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {F G : E → E} {x : E}

/-- The gradient represents the derivative: `∇f(x)·v = Df(x) v`. -/
theorem inner_gradient (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]

/-- Product rule in gradient form, `∇·(f F) = f ∇·F + ∇f·F`. -/
theorem divergence_smul_eq_inner_gradient {f : E → ℝ} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    divergence ℝ (fun y => f y • F y) x = f x * divergence ℝ F x + ⟪gradient f x, F x⟫ := by
  rw [divergence_smul hf hF, inner_gradient]

/-- Product rule with a function of a scalar field: if `dh/dT = c` at `T(x)`, then
`∇·(h(T) j) = h(T) ∇·j + c j·∇T`. -/
theorem divergence_smul_comp {h : ℝ → ℝ} {c : ℝ} {T : E → ℝ} {j : E → E}
    (hh : HasDerivAt h c (T x)) (hT : DifferentiableAt ℝ T x) (hj : DifferentiableAt ℝ j x) :
    divergence ℝ (fun y => h (T y) • j y) x
      = h (T x) * divergence ℝ j x + c * fderiv ℝ T x (j x) := by
  have hc : HasFDerivAt (fun y => h (T y)) (c • fderiv ℝ T x) x :=
    hh.comp_hasFDerivAt x hT.hasFDerivAt
  rw [divergence_smul hc.differentiableAt hj, hc.fderiv, ContinuousLinearMap.smul_apply,
    smul_eq_mul]

/-- The divergence of the heat flux `j_q = -λ∇T + ∑ hᵢ(T) jᵢ` of Eq. (1.70), with
`dhᵢ/dT = c_{p_i}`: `∇·j_q = -∇·(λ∇T) + ∑ (hᵢ ∇·jᵢ + c_{p_i} jᵢ·∇T)`. -/
theorem divergence_heatFlux {n : ℕ} {lam T : E → ℝ} {h : Fin n → ℝ → ℝ} {cp : Fin n → ℝ}
    {j : Fin n → E → E}
    (hlam : DifferentiableAt ℝ (fun y => lam y • gradient T y) x)
    (hh : ∀ i, HasDerivAt (h i) (cp i) (T x)) (hT : DifferentiableAt ℝ T x)
    (hj : ∀ i, DifferentiableAt ℝ (j i) x) :
    divergence ℝ (fun y => -(lam y • gradient T y) + ∑ i, h i (T y) • j i y) x
      = -divergence ℝ (fun y => lam y • gradient T y) x
        + ∑ i, (h i (T x) * divergence ℝ (j i) x + cp i * fderiv ℝ T x (j i x)) := by
  have hterm : ∀ i, DifferentiableAt ℝ (fun y => h i (T y) • j i y) x := fun i =>
    ((hh i).comp_hasFDerivAt x hT.hasFDerivAt).differentiableAt.smul (hj i)
  have hsum : DifferentiableAt ℝ (fun y => ∑ i, h i (T y) • j i y) x :=
    DifferentiableAt.sum fun i _ => hterm i
  rw [divergence_add hlam.neg hsum, divergence_neg,
    divergence_sum Finset.univ fun i _ => hterm i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => divergence_smul_comp (hh i) hT (hj i)

/-- Eq. (1.76) for fields. The heat-flux divergence is expanded by `divergence_heatFlux`, so the
temperature equation follows from the chain rule (1.74), the species equations (1.62), and the
enthalpy equation (1.69) with no further hypothesis. Here `fderiv ℝ T x (j i x) = jᵢ·∇T`. -/
theorem temperature_equation_fields {n : ℕ} {lam T : E → ℝ} {h : Fin n → ℝ → ℝ}
    {cpi : Fin n → ℝ} {j : Fin n → E → E} {ρ cp pt qR Dh DT : ℝ} {DY w : Fin n → ℝ}
    (hlam : DifferentiableAt ℝ (fun y => lam y • gradient T y) x)
    (hh : ∀ i, HasDerivAt (h i) (cpi i) (T x)) (hT : DifferentiableAt ℝ T x)
    (hj : ∀ i, DifferentiableAt ℝ (j i) x)
    (hchain : Dh = cp * DT + ∑ i, h i (T x) * DY i)
    (hspecies : ∀ i, ρ * DY i = -divergence ℝ (j i) x + w i)
    (henth : ρ * Dh
      = pt - divergence ℝ (fun y => -(lam y • gradient T y) + ∑ i, h i (T y) • j i y) x + qR) :
    ρ * cp * DT = pt + divergence ℝ (fun y => lam y • gradient T y) x
      - ∑ i, cpi i * fderiv ℝ T x (j i x) - ∑ i, h i (T x) * w i + qR :=
  Scalars.temperature_equation hchain hspecies henth (divergence_heatFlux hlam hh hT hj)

/-- Unit normal field `n = -∇G/|∇G|` of the level sets of `G`, Eq. (2.54). -/
def normalField (G : E → ℝ) (y : E) : E := (-‖gradient G y‖⁻¹) • gradient G y

/-- At each point, `normalField` is the unit normal of `LevelSet`. -/
theorem normalField_eq (G : E → ℝ) (y : E) :
    normalField G y = LevelSet.normal (gradient G y) := rfl

/-- `n·∇G = -|∇G|` everywhere (both sides vanish where `∇G = 0`). -/
theorem inner_normalField (G : E → ℝ) (y : E) :
    ⟪normalField G y, gradient G y⟫ = -‖gradient G y‖ := by
  rw [normalField, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖gradient G y‖ 0 with h | h
  · rw [h]
    simp
  · field_simp_ring

/-- `(n·∇G) n = ∇G` everywhere. -/
theorem inner_normalField_smul (G : E → ℝ) (y : E) :
    ⟪normalField G y, gradient G y⟫ • normalField G y = gradient G y := by
  rw [inner_normalField, normalField, smul_smul]
  rcases eq_or_ne ‖gradient G y‖ 0 with h | h
  · rw [norm_eq_zero.mp h, smul_zero]
  · rw [neg_mul_neg, mul_inv_cancel₀ h, one_smul]

/-- Eq. (2.64): the curvature of the level sets of `G` is
`κ = ∇·n = -(∇²G - n·∇(n·∇G))/|∇G|`, with `∇²G = ∇·∇G`, wherever `∇G ≠ 0` and `∇G` is
differentiable. -/
theorem divergence_normalField {G : E → ℝ} (hg : DifferentiableAt ℝ (gradient G) x)
    (hg0 : gradient G x ≠ 0) :
    divergence ℝ (normalField G) x
      = -(divergence ℝ (gradient G) x
          - fderiv ℝ (fun y => ⟪normalField G y, gradient G y⟫) x (normalField G x))
        / ‖gradient G x‖ := by
  have hn0 : ‖gradient G x‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
  have ha : HasFDerivAt (fun y => ‖gradient G y‖) (fderiv ℝ (fun y => ‖gradient G y‖) x) x :=
    (hg.norm ℝ hg0).hasFDerivAt
  have hf : HasFDerivAt (fun y => -‖gradient G y‖⁻¹)
      (-(-(‖gradient G x‖ ^ 2)⁻¹ • fderiv ℝ (fun y => ‖gradient G y‖) x)) x :=
    ((hasDerivAt_inv hn0).comp_hasFDerivAt x ha).neg
  have hsplit : divergence ℝ (normalField G) x
      = -‖gradient G x‖⁻¹ * divergence ℝ (gradient G) x
        + fderiv ℝ (fun y => -‖gradient G y‖⁻¹) x (gradient G x) :=
    divergence_smul hf.differentiableAt hg
  have hinner : (fun y => ⟪normalField G y, gradient G y⟫) = fun y => -‖gradient G y‖ :=
    funext fun y => inner_normalField G y
  have hneg : HasFDerivAt (fun y => -‖gradient G y‖)
      (-fderiv ℝ (fun y => ‖gradient G y‖) x) x := ha.neg
  rw [hsplit, hf.fderiv, hinner, hneg.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    normalField, map_smul]
  field_simp_ring

/-- Eqs. (2.111) and (3.141): for a diffusion coefficient field `k = ρD`,
`∇·(k∇Z) = -k|∇Z|κ + n·∇(k n·∇Z)`, with `n` the unit normal and `κ = ∇·n` the curvature of the
iso-surfaces of `Z`. -/
theorem divergence_diffusion {k Z : E → ℝ}
    (hf : DifferentiableAt ℝ (fun y => k y * ⟪normalField Z y, gradient Z y⟫) x)
    (hn : DifferentiableAt ℝ (normalField Z) x) :
    divergence ℝ (fun y => k y • gradient Z y) x
      = -k x * ‖gradient Z x‖ * divergence ℝ (normalField Z) x
        + fderiv ℝ (fun y => k y * ⟪normalField Z y, gradient Z y⟫) x (normalField Z x) := by
  have hfield : (fun y => k y • gradient Z y)
      = fun y => (k y * ⟪normalField Z y, gradient Z y⟫) • normalField Z y := by
    funext y
    rw [mul_smul, inner_normalField_smul]
  rw [hfield, divergence_smul hf hn, inner_normalField]
  ring

end VectorCalculus

end PetersTC
