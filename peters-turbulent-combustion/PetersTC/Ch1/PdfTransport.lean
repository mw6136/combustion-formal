import PetersTC.VectorCalculus
import PetersTC.Ch1.Mixing

/-!
# The pdf transport equation: weak and strong forms (Peters, Sections 1.10–1.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Two steps lead from the mixture-fraction equation to the transport equation of its pdf,
Eqs. (1.146)–(1.147).

1. **Mixing term, pointwise in physical space.** For a test function `Q`, the molecular term of
   `Q(Z)` splits into a divergence and a dissipation term (`mixing_term`, `mixing_term_chi`):
   `Q'(Z) ∇·(ρD∇Z) = ∇·(Q'(Z) ρD∇Z) - (ρχ/2) Q''(Z)` with `χ = 2D|∇Z|²`. Averaging this identity
   and writing the averages in sample space, with the pdf and the conditional means, gives one
   identity per test function: the weak form.
2. **Weak form to strong form, in sample space.** Suppose
   `∫₀¹ Q A dψ = -(1/2) ∫₀¹ Q'' G dψ` for every smooth `Q` supported in `(0, 1)`, where `A`
   collects the transport terms and `G = ρ̄ χ̃_ψ P̃`. Integrating by parts twice (Eq. (1.149))
   and applying Mathlib's fundamental lemma of the calculus of variations
   (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) gives `A = -(1/2) G''` at every
   interior point (`strong_form_of_weak`). The converse is `weak_form_of_strong`.

## Main results

* `scalarDissipation` — the scalar dissipation rate `χ = 2D|∇Z|²`.
* `mixing_term`, `mixing_term_chi` — the mixing term of step 1,
  `Q'(Z) ∇·(ρD∇Z) = ∇·(Q'(Z) ρD∇Z) - (ρχ/2) Q''(Z)`.
* `integral_deriv_deriv_test` — Eq. (1.149) against a test function, `∫₀¹ Q'' G dψ = ∫₀¹ Q G'' dψ`.
* `strong_form_of_weak` — the strong form `A = -(1/2) G''` on `(0, 1)` from the weak form,
  Eqs. (1.146)–(1.147).
* `weak_form_of_strong` — the converse: the strong form implies the weak form for every smooth test
  function supported in `(0, 1)`.

## Implementation notes

The passage from step 1 to the weak form is the definition of the pdf and of the conditional
means. It is a modeling step, not a theorem; here it enters as the hypothesis `hweak`.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace PetersTC

namespace PdfTransport

/-! ### Physical space: the mixing term -/

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scalar dissipation rate `χ = 2D|∇Z|²`. -/
def scalarDissipation (D Z : E → ℝ) (x : E) : ℝ := 2 * D x * ‖gradient Z x‖ ^ 2

/-- The mixing term: `Q'(Z) ∇·(k∇Z) = ∇·(Q'(Z) k∇Z) - Q''(Z) k|∇Z|²`, for a diffusivity
field `k`. -/
theorem mixing_term {Q' Q'' : ℝ → ℝ} {Z k : E → ℝ} {x : E}
    (hQ' : HasDerivAt Q' (Q'' (Z x)) (Z x)) (hZ : DifferentiableAt ℝ Z x)
    (hj : DifferentiableAt ℝ (fun y => k y • gradient Z y) x) :
    Q' (Z x) * divergence ℝ (fun y => k y • gradient Z y) x
      = divergence ℝ (fun y => Q' (Z y) • (k y • gradient Z y)) x
        - Q'' (Z x) * (k x * ‖gradient Z x‖ ^ 2) := by
  have hc : HasFDerivAt (fun y => Q' (Z y)) (Q'' (Z x) • fderiv ℝ Z x) x :=
    hQ'.comp_hasFDerivAt x hZ.hasFDerivAt
  rw [divergence_smul hc.differentiableAt hj, hc.fderiv, ContinuousLinearMap.smul_apply,
    smul_eq_mul, _root_.map_smul, smul_eq_mul, ← VectorCalculus.inner_gradient,
    real_inner_self_eq_norm_sq]
  ring

/-- The mixing term with `k = ρD` and `χ = 2D|∇Z|²`:
`Q'(Z) ∇·(ρD∇Z) = ∇·(Q'(Z) ρD∇Z) - (ρχ/2) Q''(Z)`. -/
theorem mixing_term_chi {Q' Q'' : ℝ → ℝ} {Z ρ D : E → ℝ} {x : E}
    (hQ' : HasDerivAt Q' (Q'' (Z x)) (Z x)) (hZ : DifferentiableAt ℝ Z x)
    (hj : DifferentiableAt ℝ (fun y => (ρ y * D y) • gradient Z y) x) :
    Q' (Z x) * divergence ℝ (fun y => (ρ y * D y) • gradient Z y) x
      = divergence ℝ (fun y => Q' (Z y) • ((ρ y * D y) • gradient Z y)) x
        - ρ x * scalarDissipation D Z x / 2 * Q'' (Z x) := by
  rw [mixing_term hQ' hZ hj, scalarDissipation]
  ring

end Physical

/-! ### Sample space: weak and strong forms -/

/-- A continuous function that vanishes almost everywhere on an open set vanishes at every
point of it. -/
theorem eq_zero_of_ae_of_continuous {R : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hR : Continuous R) (h : ∀ᵐ x, x ∈ U → R x = 0) {p : ℝ} (hp : p ∈ U) : R p = 0 := by
  by_contra hne
  have hS : IsOpen (U ∩ {x | R x ≠ 0}) := hU.inter (isOpen_ne_fun hR continuous_const)
  have hpos : 0 < volume (U ∩ {x | R x ≠ 0}) := hS.measure_pos volume ⟨p, hp, hne⟩
  have hset : {x | ¬(x ∈ U → R x = 0)} = U ∩ {x | R x ≠ 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, _root_.not_imp, ne_eq]
  rw [ae_iff, hset] at h
  exact hpos.ne' h

/-- A test function supported in `(0, 1)` vanishes, with its derivative, at `0` and at `1`. -/
theorem test_boundary {Q : ℝ → ℝ} (hsupp : tsupport Q ⊆ Ioo 0 1) {p : ℝ}
    (hp : p = 0 ∨ p = 1) : Q p = 0 ∧ deriv Q p = 0 := by
  have hp' : p ∉ tsupport Q := fun h => by
    have hm := hsupp h
    rcases hp with rfl | rfl
    · exact lt_irrefl _ hm.1
    · exact lt_irrefl _ hm.2
  have hd : deriv Q p = 0 := by
    by_contra hne
    exact hp' (support_deriv_subset (Function.mem_support.mpr hne))
  exact ⟨image_eq_zero_of_nmem_tsupport hp', hd⟩

variable {A G G' G'' : ℝ → ℝ}

/-- Eq. (1.149) against a test function: `∫₀¹ Q'' G dψ = ∫₀¹ Q G'' dψ`. -/
theorem integral_deriv_deriv_test {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hQs : tsupport Q ⊆ Ioo 0 1) (hG : ∀ ψ, HasDerivAt G (G' ψ) ψ)
    (hG' : ∀ ψ, HasDerivAt G' (G'' ψ) ψ) (hG''c : Continuous G'') :
    ∫ ψ in (0 : ℝ)..1, deriv (deriv Q) ψ * G ψ = ∫ ψ in (0 : ℝ)..1, Q ψ * G'' ψ := by
  obtain ⟨hQ1, hQ2⟩ := contDiff_infty_iff_deriv.mp hQ
  obtain ⟨hQ3, hQ4⟩ := contDiff_infty_iff_deriv.mp hQ2
  have hG'c : Continuous G' := continuous_iff_continuousAt.mpr fun ψ => (hG' ψ).continuousAt
  have h := integral_mul_deriv_deriv (ψ := G) (ψ' := G') (ψ'' := G'') (g := Q) (g' := deriv Q)
    (g'' := deriv (deriv Q)) (fun ψ _ => hG ψ) (fun ψ _ => hG' ψ)
    (fun ψ _ => (hQ1 ψ).hasDerivAt) (fun ψ _ => (hQ3 ψ).hasDerivAt)
    (hG'c.intervalIntegrable 0 1) (hG''c.intervalIntegrable 0 1)
    (hQ3.continuous.intervalIntegrable 0 1) (hQ4.continuous.intervalIntegrable 0 1)
    (test_boundary hQs (Or.inl rfl)).1 (test_boundary hQs (Or.inr rfl)).1
    (test_boundary hQs (Or.inl rfl)).2 (test_boundary hQs (Or.inr rfl)).2
  calc ∫ ψ in (0 : ℝ)..1, deriv (deriv Q) ψ * G ψ
      = ∫ ψ in (0 : ℝ)..1, G ψ * deriv (deriv Q) ψ := by
        congr 1; ext ψ; ring
    _ = ∫ ψ in (0 : ℝ)..1, G'' ψ * Q ψ := h
    _ = ∫ ψ in (0 : ℝ)..1, Q ψ * G'' ψ := by
        congr 1; ext ψ; ring

/-- The strong form of the pdf equation from its weak form. If, for every smooth `Q` supported
in `(0, 1)`, `∫₀¹ Q A dψ = -(1/2) ∫₀¹ Q'' G dψ`, then `A = -(1/2) G''` on `(0, 1)`. Here `A`
collects the transport terms and `G = ρ̄ χ̃_ψ P̃`; the conclusion is Eqs. (1.146)–(1.147). -/
theorem strong_form_of_weak (hA : Continuous A) (hG : ∀ ψ, HasDerivAt G (G' ψ) ψ)
    (hG' : ∀ ψ, HasDerivAt G' (G'' ψ) ψ) (hG''c : Continuous G'')
    (hweak : ∀ Q : ℝ → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q → tsupport Q ⊆ Ioo 0 1 →
      ∫ ψ in (0 : ℝ)..1, Q ψ * A ψ = -(1 / 2) * ∫ ψ in (0 : ℝ)..1, deriv (deriv Q) ψ * G ψ)
    {ψ : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) 1) : A ψ = -(1 / 2) * G'' ψ := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ → ℝ, R = fun ψ => A ψ + G'' ψ / 2 := ⟨_, rfl⟩
  have hRc : Continuous R := by
    rw [hRdef]
    exact hA.add (hG''c.div_const 2)
  have hR0 : ∀ Q : ℝ → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q → tsupport Q ⊆ Ioo 0 1 →
      ∫ x, Q x • R x = 0 := by
    intro Q hQ hQc hQs
    have hQcont : Continuous Q := hQ.continuous
    have hint : ∫ x in (0 : ℝ)..1, Q x * R x = 0 := by
      have e1 : ∫ x in (0 : ℝ)..1, Q x * R x
          = ∫ x in (0 : ℝ)..1, (Q x * A x + 1 / 2 * (Q x * G'' x)) := by
        congr 1
        ext x
        simp only [hRdef]
        ring
      have hi1 : IntervalIntegrable (fun x => Q x * A x) volume 0 1 :=
        (hQcont.mul hA).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x => 1 / 2 * (Q x * G'' x)) volume 0 1 :=
        (continuous_const.mul (hQcont.mul hG''c)).intervalIntegrable 0 1
      rw [e1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        hweak Q hQ hQc hQs,
        integral_deriv_deriv_test hQ hQs hG hG' hG''c]
      ring
    have hzero : ∀ x, x ∉ Ioc (0 : ℝ) 1 → Q x * R x = 0 := by
      intro x hx
      have hx' : x ∉ tsupport Q := fun h => hx (Ioo_subset_Ioc_self (hQs h))
      rw [image_eq_zero_of_nmem_tsupport hx', zero_mul]
    simp only [smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact hint
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hRc.locallyIntegrable.locallyIntegrableOn _) hR0
  have hRψ : R ψ = 0 := eq_zero_of_ae_of_continuous isOpen_Ioo hRc hae hψ
  simp only [hRdef] at hRψ
  linarith

/-- The converse: the strong form on `[0, 1]` implies the weak form for every smooth test
function supported in `(0, 1)`. -/
theorem weak_form_of_strong (hG : ∀ ψ, HasDerivAt G (G' ψ) ψ)
    (hG' : ∀ ψ, HasDerivAt G' (G'' ψ) ψ) (hG''c : Continuous G'')
    (hstrong : ∀ ψ ∈ Icc (0 : ℝ) 1, A ψ = -(1 / 2) * G'' ψ) {Q : ℝ → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hQs : tsupport Q ⊆ Ioo 0 1) :
    ∫ ψ in (0 : ℝ)..1, Q ψ * A ψ = -(1 / 2) * ∫ ψ in (0 : ℝ)..1, deriv (deriv Q) ψ * G ψ := by
  rw [integral_deriv_deriv_test hQ hQs hG hG' hG''c, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ψ hψ => ?_
  rw [Set.uIcc_of_le zero_le_one] at hψ
  simp only [hstrong ψ hψ]
  ring

end PdfTransport

end PetersTC
