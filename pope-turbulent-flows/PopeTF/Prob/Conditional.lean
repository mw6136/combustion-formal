import PopeTF.Ch03.Moments

/-!
# Conditional expectations and the PDF transport equation (Pope, Sections 3.4–3.5, 12.1 and 12.7, Appendix H)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

`PopeTF.Prob.Density` defines conditional PDFs and conditional means through densities. Many
derivations in Chapter 12 and Appendix H use only the algebraic properties of the conditional
mean `⟨Q|U = V⟩`, and these are collected here in `CondExpectation`: a linear operator on the
algebra of random variables (with mean `P`) that fixes functions of the conditioning variable,
lets them be taken out of products, and preserves the mean. From these follow, for example, the
orthogonality of the conditional fluctuation and the law of total variance.

The PDF transport equation is derived in the book from fine-grained PDFs (Appendix H). Its
content is proved here in weak form (`pdf_transport_weak`): if the means of test functions of
`U` evolve by `d⟨g(U)⟩/dt = ⟨g′(U)Q⟩`, then the PDF `f` and the probability flux
`J = f⟨Q|V⟩` satisfy `∫ g(∂f/∂t + ∂J/∂V) dV = 0` for every test function `g`.

## Main results

* `CondExpectation` — a conditional expectation `Q ↦ ⟨Q|U₁⟩` for the mean `P`, Eqs. (3.97),
  (3.106)–(3.107), (12.6)–(12.7), (H.3) and (H.5).
* `E_mul` — for a function `b` of the conditioning variable, `⟨bQ⟩ = ⟨b⟨Q|U₁⟩⟩`,
  Eqs. (H.3), (H.5) and (12.7).
* `E_mul_condFl` — the conditional fluctuation `Q − ⟨Q|U₁⟩` is uncorrelated with every function
  of the conditioning variable.
* `condVar`, `total_variance` — the conditional variance `var(Q|U₁)` and the law of total
  variance `var(Q) = ⟨var(Q|U₁)⟩ + var(⟨Q|U₁⟩)` (cf. Eq. (3.120)).
* `var_condMean_le` — conditioning reduces the variance, `var(⟨Q|U₁⟩) ≤ var(Q)`.
* `mean_fineGrained` — the mean of the fine-grained PDF is the PDF, Eqs. (H.2) and (H.4), in
  measure form.
* `fineGrainedScalar`, `fineGrainedScalar_hasDerivAt` — the fine-grained PDF of a scalar
  process, Eq. (H.6), and its evolution, Eq. (H.8), in weak form; for a scalar field they give
  the fine-grained PDF of composition and its derivatives, Exercise 12.54, Eqs. (12.328)–(12.331).
* `pdf_transport_weak` — the PDF transport equation in weak form, Eq. (12.8) for one random
  variable, from the mean of Eq. (H.8).
-/

noncomputable section

namespace PopeTF.Prob

open MeasureTheory PopeTF.Ch03 PopeTF.Ch03.Expectation

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A conditional expectation `Q ↦ ⟨Q|U₁⟩` for the mean `P` (Eqs. (3.97), (3.106)–(3.107),
(12.6)–(12.7), (H.3), (H.5)). `B` is the subalgebra of functions of the conditioning variable
`U₁`; the operator `C` maps into `B`, fixes `B` (Eq. (3.106)), takes elements of `B` out of
products, and preserves the mean, `⟨⟨Q|U₁⟩⟩ = ⟨Q⟩` (Eqs. (3.107), (12.7)). -/
structure CondExpectation (P : Expectation R) where
  /-- The conditional mean `⟨Q|U₁⟩`. -/
  C : R →ₗ[ℝ] R
  /-- The functions of the conditioning variable. -/
  B : Subalgebra ℝ R
  mem : ∀ X, C X ∈ B
  fix : ∀ b ∈ B, C b = b
  pull : ∀ b ∈ B, ∀ X, C (b * X) = b * C X
  mean : ∀ X, P.E (C X) = P.E X

namespace CondExpectation

variable {P : Expectation R} (Cx : CondExpectation P)

/-- Conditioning twice is the same as conditioning once. -/
theorem idem (X : R) : Cx.C (Cx.C X) = Cx.C X := Cx.fix _ (Cx.mem X)

/-- Constants are unaffected by conditioning: `⟨c|U₁⟩ = c`. -/
theorem const (c : ℝ) : Cx.C (k c) = k c := Cx.fix _ (Cx.B.algebraMap_mem c)

/-- Eqs. (H.3), (H.5) and (12.7): for a function `b` of the conditioning variable,
`⟨bQ⟩ = ⟨b⟨Q|U₁⟩⟩`. -/
theorem E_mul (b : R) (hb : b ∈ Cx.B) (X : R) : P.E (b * X) = P.E (b * Cx.C X) := by
  rw [← Cx.mean (b * X), Cx.pull b hb X]

/-- The conditional fluctuation `Q − ⟨Q|U₁⟩` is uncorrelated with every function of the
conditioning variable. -/
theorem E_mul_condFl (b : R) (hb : b ∈ Cx.B) (X : R) : P.E (b * (X - Cx.C X)) = 0 := by
  rw [mul_sub, map_sub, Cx.E_mul b hb X, sub_self]

/-- The mean of the conditional fluctuation is zero. -/
theorem E_condFl (X : R) : P.E (X - Cx.C X) = 0 := by
  rw [map_sub, Cx.mean, sub_self]

/-- The conditional variance `var(Q|U₁) = ⟨(Q − ⟨Q|U₁⟩)²|U₁⟩`. -/
def condVar (X : R) : R := Cx.C ((X - Cx.C X) * (X - Cx.C X))

/-- The law of total variance: `var(Q) = ⟨var(Q|U₁)⟩ + var(⟨Q|U₁⟩)` — the variance splits into
the mean conditional variance and the variance of the conditional mean (cf. Eq. (3.120)). -/
theorem total_variance (X : R) : P.var X = P.E (Cx.condVar X) + P.var (Cx.C X) := by
  have h1 : P.E (X * Cx.C X) = P.E (Cx.C X * Cx.C X) := by
    rw [mul_comm X, Cx.E_mul _ (Cx.mem X) X]
  have e : (X - Cx.C X) * (X - Cx.C X)
      = X * X - (X * Cx.C X + X * Cx.C X) + Cx.C X * Cx.C X := by ring
  have h2 : P.E (Cx.condVar X)
      = P.E (X * X) - (P.E (X * Cx.C X) + P.E (X * Cx.C X)) + P.E (Cx.C X * Cx.C X) := by
    rw [condVar, Cx.mean, e, map_add, map_sub, map_add]
  rw [h2, P.var_eq, P.var_eq, Cx.mean X, h1]
  ring

/-- The conditional variance has nonnegative mean. -/
theorem E_condVar_nonneg (X : R) : 0 ≤ P.E (Cx.condVar X) := by
  rw [condVar, Cx.mean]
  exact P.E_sq_nonneg _

/-- Conditioning reduces the variance: `var(⟨Q|U₁⟩) ≤ var(Q)`. -/
theorem var_condMean_le (X : R) : P.var (Cx.C X) ≤ P.var X := by
  rw [Cx.total_variance X]
  linarith [Cx.E_condVar_nonneg X]

end CondExpectation

/-! ### The mean of the fine-grained PDF -/

/-- Eqs. (H.2) and (H.4), in measure form: the mean of the fine-grained PDF is the PDF. The
fine-grained PDF `f′(V) = δ(U − V)` is represented, as in `PopeTF.Appendix.fineGrained`, by the
Dirac measure at `U(ω)`. If `U` has the PDF `f` with respect to `μ` (its distribution under the
probability measure `P` is `f dμ`), then the mean of `f′` gives every measurable set `A` of
sample space the mass `⟨∫_A f′ dV⟩ = P{U ∈ A} = ∫_A f dV`, so that `⟨f′⟩ = f`. -/
theorem mean_fineGrained {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] (P : Measure Ω)
    (μ : Measure V) {U : Ω → V} (hU : Measurable U) {f : V → ENNReal}
    (hf : P.map U = μ.withDensity f) {A : Set V} (hA : MeasurableSet A) :
    ∫⁻ ω, Measure.dirac (U ω) A ∂P = ∫⁻ v in A, f v ∂μ := by
  have e : (fun ω => Measure.dirac (U ω) A) = (U ⁻¹' A).indicator 1 := by
    funext ω
    rw [Measure.dirac_apply' _ hA]
    rfl
  rw [e, lintegral_indicator_one (hU hA), ← Measure.map_apply hU hA, hf,
    withDensity_apply _ hA]

/-! ### The fine-grained PDF of a scalar process -/

/-- Eq. (H.6): the fine-grained PDF `f′ᵤ(v; t) = δ(u(t) − v)` of a scalar process `u(t)`,
represented by the Dirac measure at `u(t)`, as `PopeTF.Appendix.fineGrained` represents the
fine-grained PDF of a velocity. For a scalar field `φ(x, t)` and `u = φ(x, ·)` it is the
fine-grained PDF of composition `f′_φ(ψ; x, t) ≡ δ(φ(x, t) − ψ)`, Eq. (12.328). -/
def fineGrainedScalar (u : ℝ → ℝ) (t : ℝ) : Measure ℝ := Measure.dirac (u t)

/-- Eq. (H.8) in weak form: against a test function `g`, `∫ g f′ᵤ dv = g(u(t))`, so that
`d/dt ∫ g f′ᵤ dv = g′(u(t)) du/dt = ∫ g′ f′ᵤ (du/dt) dv`; integrating by parts in `v`, this is
`∂f′ᵤ/∂t = −∂(f′ᵤ du/dt)/∂v`. For the fine-grained PDF of composition `f′_φ` of a scalar field
`φ(x, t)` (see `fineGrainedScalar`), the same statement with `u = φ(x, ·)`, with `u` the
restriction of `φ` to a line along `xᵢ`, and with `u` the value of `φ` following a fluid particle
is Exercise 12.54, Eqs. (12.329)–(12.331), in weak form. -/
theorem fineGrainedScalar_hasDerivAt (u g g' : ℝ → ℝ) (u' t : ℝ) (hu : HasDerivAt u u' t)
    (hg : HasDerivAt g (g' (u t)) (u t)) :
    HasDerivAt (fun s => ∫ v, g v ∂(fineGrainedScalar u s))
      (∫ v, g' v * u' ∂(fineGrainedScalar u t)) t := by
  simp only [fineGrainedScalar, integral_dirac]
  exact hg.comp t hu

/-! ### The PDF transport equation in weak form -/

/-- Eq. (12.8) for one random variable, with the mean of Eq. (H.8) in weak form as the
hypothesis `hmean`: the PDF transport equation in weak form. Let `ft = ∂f/∂t` and let
`J(V) = f(V)⟨Q|U = V⟩` be the probability flux in sample space `[a, b]`, with derivative `J′`.
If, for a test function `g` that vanishes at `a` and `b`, the mean of `g(U)` evolves by
`d⟨g(U)⟩/dt = ⟨g′(U)Q⟩`, i.e. `∫ g ft dV = ∫ g′ J dV`, then `∫ g (∂f/∂t + ∂J/∂V) dV = 0`:
integrating by parts moves the derivative from `g` onto the flux, which is the weak form of
`∂f/∂t + ∂(f⟨Q|V⟩)/∂V = 0`. -/
theorem pdf_transport_weak (a b : ℝ) (g g' ft J J' : ℝ → ℝ)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (hJ : ∀ x ∈ Set.uIcc a b, HasDerivAt J (J' x) x)
    (hg' : IntervalIntegrable g' volume a b) (hJ' : IntervalIntegrable J' volume a b)
    (hgft : IntervalIntegrable (fun V => g V * ft V) volume a b)
    (hgJ' : IntervalIntegrable (fun V => g V * J' V) volume a b)
    (ha : g a = 0) (hb : g b = 0)
    (hmean : ∫ V in a..b, g V * ft V = ∫ V in a..b, g' V * J V) :
    ∫ V in a..b, g V * (ft V + J' V) = 0 := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hJ hg' hJ'
  rw [ha, hb, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
  have e : (fun V => g V * (ft V + J' V)) = fun V => g V * ft V + g V * J' V := by
    funext V
    ring
  rw [e, intervalIntegral.integral_add hgft hgJ', hparts, hmean]
  ring

end PopeTF.Prob
