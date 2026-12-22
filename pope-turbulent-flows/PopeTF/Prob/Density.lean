import PopeTF.Ch03.Distributions

/-!
# CDFs, PDFs, joint and conditional PDFs (Pope, Sections 3.2–3.5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The probability theory of Chapter 3 is built here from densities. A single random variable is
described by a CDF–PDF pair (`IsCdfPdf`): a CDF `F` with `F′ = f`, `F(−∞) = 0`, `F(∞) = 1`
and a continuous, nonnegative, integrable PDF `f`. Probabilities of intervals, the
normalization of `f`, monotonicity and the range of `F` are then theorems. Two random variables
are described by a joint PDF `f V₁ V₂`; marginal PDFs, conditional PDFs and conditional means
are defined from it, and their basic properties (normalization, the law of total expectation,
the effect of independence) are proved with Fubini's theorem. The joint-normal case is worked
out explicitly: its conditional PDF is again normal, with the conditional mean and variance of
Eqs. (3.119)–(3.120).

Means of random variables given abstractly (without densities) are in `PopeTF.Ch03.Moments`.

## Main results

* `IsCdfPdf` — a CDF–PDF pair, Eqs. (3.7), (3.10)–(3.11), (3.14)–(3.15).
* `prob_interval` — `P{Vₐ ≤ U < V_b} = F(V_b) − F(Vₐ) = ∫_{Vₐ}^{V_b} f(V) dV`, Eqs. (3.9) and
  (3.17).
* `integral_eq_one`, `cdf_mem_Icc` — the PDF is normalized, Eq. (3.16), and the CDF takes values
  in `[0, 1]`, Eqs. (3.10)–(3.12).
* `mean`, `centralMoment`, `charFun` — the mean of `Q(U)`, Eq. (3.20), the central moments,
  Eq. (3.25), and the characteristic function, Eq. (3.38).
* `pdf_transform_incr`, `pdf_transform_decr` — the PDF of `Y = Q(U)` for `Q` increasing or
  decreasing, `|f_Y dy| = f dV`, Exercise 3.9, Eqs. (3.57)–(3.64).
* `marginal`, `condPdf`, `condMean` — the marginal PDF (Eq. (3.89) with the indices exchanged),
  the conditional PDF, Eq. (3.95), and the conditional mean, Eq. (3.97).
* `total_expectation` — the law of total expectation, Eq. (3.107).
* `independent_cond` — for independent random variables conditioning has no effect,
  Eqs. (3.98)–(3.99).
* `symmetric_uncorrelated` — uncorrelated random variables need not be independent,
  Exercise 3.19.
* `binormal_factor`, `binormal_marginal_cond` — the joint-normal PDF, Eq. (3.116), has a normal
  marginal and a normal conditional PDF, with the conditional mean and variance of
  Eqs. (3.119)–(3.120).
-/

noncomputable section

namespace PopeTF.Prob

open MeasureTheory Set Filter Topology Real

/-! ### One random variable -/

/-- A CDF–PDF pair, Eqs. (3.7), (3.10)–(3.11), (3.14)–(3.15): the PDF is the derivative of the
CDF (3.14), it is continuous, nonnegative (3.15) and integrable, and the CDF tends to `0` at
`−∞` (3.10) and to `1` at `+∞` (3.11). (For a CDF with a density, `P{U < V} = P{U ≤ V}`.) -/
structure IsCdfPdf (F f : ℝ → ℝ) : Prop where
  hasDeriv : ∀ V, HasDerivAt F (f V) V
  cont : Continuous f
  nonneg : ∀ V, 0 ≤ f V
  integrable : Integrable f
  tendsto_bot : Tendsto F atBot (𝓝 0)
  tendsto_top : Tendsto F atTop (𝓝 1)

namespace IsCdfPdf

/-- Eqs. (3.9) and (3.17): `P{Vₐ ≤ U < V_b} = F(V_b) − F(Vₐ) = ∫_{Vₐ}^{V_b} f(V) dV`. -/
theorem prob_interval {F f : ℝ → ℝ} (h : IsCdfPdf F f) (a b : ℝ) :
    F b - F a = ∫ x in a..b, f x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDeriv x)
    (h.cont.intervalIntegrable a b)).symm

/-- Eqs. (3.12)–(3.13): the CDF is nondecreasing, because `F(V_b) − F(Vₐ)` is a probability. -/
theorem mono {F f : ℝ → ℝ} (h : IsCdfPdf F f) : Monotone F := by
  intro a b hab
  have e := h.prob_interval a b
  have hnn : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg hab (fun x _ => h.nonneg x)
  linarith

/-- Eq. (3.16): the PDF is normalized, `∫ f(V) dV = 1`. -/
theorem integral_eq_one {F f : ℝ → ℝ} (h : IsCdfPdf F f) : ∫ x, f x = 1 := by
  have e := integral_of_hasDerivAt_of_tendsto h.hasDeriv h.integrable h.tendsto_bot h.tendsto_top
  rw [e, sub_zero]

/-- Eqs. (3.10)–(3.12): the CDF takes values in `[0, 1]`. -/
theorem cdf_mem_Icc {F f : ℝ → ℝ} (h : IsCdfPdf F f) (V : ℝ) : 0 ≤ F V ∧ F V ≤ 1 :=
  ⟨h.mono.le_of_tendsto h.tendsto_bot V, h.mono.ge_of_tendsto h.tendsto_top V⟩

/-- Eq. (3.18): for an infinitesimal interval, `P{V ≤ U < V + dV} = F(V + dV) − F(V) ≈ f(V) dV`:
the difference quotient of `F` tends to `f(V)`. -/
theorem prob_small_interval {F f : ℝ → ℝ} (h : IsCdfPdf F f) (V : ℝ) :
    Tendsto (fun t => t⁻¹ • (F (V + t) - F V)) (𝓝[≠] 0) (𝓝 (f V)) :=
  (h.hasDeriv V).tendsto_slope_zero

end IsCdfPdf

/-- The mean of `Q(U)` for a random variable with PDF `f`, Eq. (3.20) (Eq. (3.19) is the case
`Q(V) = V`). -/
def mean (f Q : ℝ → ℝ) : ℝ := ∫ V, Q V * f V

/-- Eq. (3.21) and Exercise 3.1, Eqs. (3.26)–(3.27): taking the mean is a linear operation. -/
theorem mean_linear (f Q R : ℝ → ℝ) (a b : ℝ) (hQ : Integrable fun V => Q V * f V)
    (hR : Integrable fun V => R V * f V) :
    mean f (fun V => a * Q V + b * R V) = a * mean f Q + b * mean f R := by
  simp only [mean]
  have e : (fun V => (a * Q V + b * R V) * f V) = fun V => a * (Q V * f V) + b * (R V * f V) := by
    funext V; ring
  rw [e, integral_add (hQ.const_mul a) (hR.const_mul b), integral_mul_left, integral_mul_left]

/-- Eq. (3.26): the mean of a constant is the constant. -/
theorem mean_const {F f : ℝ → ℝ} (h : IsCdfPdf F f) (a : ℝ) : mean f (fun _ => a) = a := by
  simp only [mean]
  rw [integral_mul_left, h.integral_eq_one, mul_one]

/-- The `n`th central moment `⟨(U − ⟨U⟩)ⁿ⟩ = ∫ (V − ⟨U⟩)ⁿ f(V) dV`, Eq. (3.25). -/
def centralMoment (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ V, (V - mean f id) ^ n * f V

/-- Eq. (3.36): the standardized PDF `f̂(V̂) = σf(⟨U⟩ + σV̂)` has the same normalization as `f`
(for `σ > 0`). -/
theorem standardized_norm (f : ℝ → ℝ) (μ σ : ℝ) (hσ : 0 < σ) :
    ∫ v, σ * f (μ + σ * v) = ∫ V, f V := by
  rw [integral_mul_left]
  have h1 : ∫ v, f (μ + σ * v) = |σ⁻¹| * ∫ x, f (μ + x) := by
    have h := Measure.integral_comp_mul_left (fun x => f (μ + x)) σ
    simp only [smul_eq_mul] at h
    exact h
  rw [h1, integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hσ), ← mul_assoc,
    mul_inv_cancel₀ hσ.ne', one_mul]

/-- The characteristic function `Ψ(s) = ⟨e^{iUs}⟩ = ∫ f(V)e^{iVs} dV`, Eq. (3.38). -/
def charFun (f : ℝ → ℝ) (s : ℝ) : ℂ := ∫ V, (f V : ℂ) * Complex.exp (Complex.I * V * s)

/-- Eq. (3.38): `Ψ(0) = 1`. -/
theorem charFun_zero {F f : ℝ → ℝ} (h : IsCdfPdf F f) : charFun f 0 = 1 := by
  simp only [charFun, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have h1 : ∫ V, (f V : ℂ) = ((∫ V, f V : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ) (f := f)
  rw [h1, h.integral_eq_one, Complex.ofReal_one]

/-! ### Functions of a random variable -/

/-- Exercise 3.9, Eqs. (3.57)–(3.60) and (3.63): for `Y = Q(U)` with `Q` increasing, the CDFs
satisfy `F_Y(Q(V)) = F(V)` (3.58); differentiating, `f_Y(Q(V)) Q′(V) = f(V)` (3.59), i.e.
`f_Y dy = f dV` (3.63) with `dy ≡ |dQ/dV| dV` (3.64). -/
theorem pdf_transform_incr {F f FY fY Q Q' : ℝ → ℝ} (V : ℝ) (hF : HasDerivAt F (f V) V)
    (hFY : HasDerivAt FY (fY (Q V)) (Q V)) (hQ : HasDerivAt Q (Q' V) V)
    (hcomp : ∀ W, FY (Q W) = F W) : fY (Q V) * Q' V = f V := by
  have h1 : HasDerivAt (fun W => FY (Q W)) (fY (Q V) * Q' V) V := hFY.comp V hQ
  have h2 : HasDerivAt (fun W => FY (Q W)) (f V) V := by
    have e : (fun W => FY (Q W)) = F := funext hcomp
    rw [e]
    exact hF
  exact h1.unique h2

/-- Exercise 3.9, Eqs. (3.61)–(3.63): for `Q` decreasing, `F_Y(Q(V)) = 1 − F(V)` (3.61), and
so `f_Y(Q(V)) Q′(V) = −f(V)` (3.62); again `|f_Y dy| = f dV` (3.63). -/
theorem pdf_transform_decr {F f FY fY Q Q' : ℝ → ℝ} (V : ℝ) (hF : HasDerivAt F (f V) V)
    (hFY : HasDerivAt FY (fY (Q V)) (Q V)) (hQ : HasDerivAt Q (Q' V) V)
    (hcomp : ∀ W, FY (Q W) = 1 - F W) : fY (Q V) * Q' V = -f V := by
  have h1 : HasDerivAt (fun W => FY (Q W)) (fY (Q V) * Q' V) V := hFY.comp V hQ
  have h2 : HasDerivAt (fun W => FY (Q W)) (0 - f V) V := by
    have e : (fun W => FY (Q W)) = fun W => 1 - F W := funext hcomp
    rw [e]
    exact (hasDerivAt_const V (1 : ℝ)).sub hF
  rw [h1.unique h2, zero_sub]

/-- Eqs. (3.49)–(3.51): for `Y = e^U`, `F_Y(y) = F(ln y)` (3.50) and hence
`f_Y(y) = f(ln y)/y` for `y > 0` (3.51), as in the log-normal distribution. -/
theorem pdf_exp_transform {F f FY fY : ℝ → ℝ} (y : ℝ) (hy : 0 < y)
    (hF : HasDerivAt F (f (Real.log y)) (Real.log y)) (hFY : HasDerivAt FY (fY y) y)
    (hcomp : ∀ W, FY (Real.exp W) = F W) : fY y = f (Real.log y) / y := by
  have hy' : Real.exp (Real.log y) = y := Real.exp_log hy
  have hFY' : HasDerivAt FY (fY (Real.exp (Real.log y))) (Real.exp (Real.log y)) := by
    rw [hy']; exact hFY
  have h := pdf_transform_incr (Q := Real.exp) (Q' := Real.exp) (Real.log y) hF hFY'
    (Real.hasDerivAt_exp _) hcomp
  rw [hy'] at h
  rw [eq_div_iff hy.ne', h]

/-! ### Two random variables: joint, marginal and conditional PDFs -/

/-- The marginal PDF `f₁(V₁) = ∫ f₁₂(V₁, V₂) dV₂` (Eq. (3.89) with the roles of `U₁` and `U₂`
exchanged). -/
def marginal (f : ℝ → ℝ → ℝ) (V1 : ℝ) : ℝ := ∫ V2, f V1 V2

/-- The conditional PDF of `U₂` given `U₁ = V₁`, `f₂|₁(V₂|V₁) = f₁₂(V₁, V₂)/f₁(V₁)`,
Eq. (3.95). -/
def condPdf (f : ℝ → ℝ → ℝ) (V1 V2 : ℝ) : ℝ := f V1 V2 / marginal f V1

/-- The conditional mean `⟨Q(U₁, U₂)|U₁ = V₁⟩ = ∫ Q(V₁, V₂) f₂|₁(V₂|V₁) dV₂`, Eq. (3.97). -/
def condMean (f Q : ℝ → ℝ → ℝ) (V1 : ℝ) : ℝ := ∫ V2, Q V1 V2 * condPdf f V1 V2

/-- The mean `⟨Q(U₁, U₂)⟩ = ∬ Q(V₁, V₂) f₁₂(V₁, V₂) dV₁ dV₂`, Eq. (3.91). -/
def jointMean (f Q : ℝ → ℝ → ℝ) : ℝ := ∫ z : ℝ × ℝ, Q z.1 z.2 * f z.1 z.2 ∂(volume.prod volume)

/-- Eqs. (3.89)–(3.90): integrating the joint PDF over `V₂` and then `V₁` (Fubini) gives its
total integral, so a normalized joint PDF has a normalized marginal (Eq. (3.89) with the roles of
`U₁` and `U₂` exchanged). -/
theorem joint_integral_eq (f : ℝ → ℝ → ℝ)
    (hint : Integrable (fun z : ℝ × ℝ => f z.1 z.2) (volume.prod volume)) :
    ∫ z : ℝ × ℝ, f z.1 z.2 ∂(volume.prod volume) = ∫ V1, marginal f V1 := by
  rw [integral_prod _ hint]
  rfl

/-- Eq. (3.96): the conditional PDF is normalized wherever `f₁(V₁) ≠ 0`. -/
theorem condPdf_norm (f : ℝ → ℝ → ℝ) (V1 : ℝ) (h : marginal f V1 ≠ 0) :
    ∫ V2, condPdf f V1 V2 = 1 := by
  simp only [condPdf]
  rw [integral_div]
  exact div_self h

/-- Exercise 3.20, Eq. (3.106): a function of the conditioning variable is unaffected by the
conditioning, `⟨R(U₁)|U₁ = V₁⟩ = R(V₁)`. -/
theorem condMean_fun_fst (f : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (V1 : ℝ) (h : marginal f V1 ≠ 0) :
    condMean f (fun a _ => R a) V1 = R V1 := by
  simp only [condMean]
  rw [integral_mul_left, condPdf_norm f V1 h, mul_one]

/-- `⟨Q|V₁⟩ f₁(V₁) = ∫ Q(V₁, V₂) f₁₂(V₁, V₂) dV₂` wherever `f₁(V₁) ≠ 0`. -/
theorem condMean_mul_marginal (f Q : ℝ → ℝ → ℝ) (V1 : ℝ) (h : marginal f V1 ≠ 0) :
    condMean f Q V1 * marginal f V1 = ∫ V2, Q V1 V2 * f V1 V2 := by
  simp only [condMean, condPdf]
  have e : (fun V2 => Q V1 V2 * (f V1 V2 / marginal f V1))
      = fun V2 => Q V1 V2 * f V1 V2 / marginal f V1 := by
    funext V2; rw [mul_div_assoc]
  rw [e, integral_div, div_mul_cancel₀ _ h]

/-- Eq. (3.107), the law of total expectation: `⟨Q(U₁, U₂)⟩ = ∫ ⟨Q|V₁⟩ f₁(V₁) dV₁`, for a
joint PDF with a non-vanishing marginal. -/
theorem total_expectation (f Q : ℝ → ℝ → ℝ) (hpos : ∀ V1, marginal f V1 ≠ 0)
    (hint : Integrable (fun z : ℝ × ℝ => Q z.1 z.2 * f z.1 z.2) (volume.prod volume)) :
    ∫ V1, condMean f Q V1 * marginal f V1 = jointMean f Q := by
  unfold jointMean
  rw [integral_prod _ hint]
  congr 1
  funext V1
  exact condMean_mul_marginal f Q V1 (hpos V1)

/-- Eqs. (3.98)–(3.99): if the joint PDF is the product `f₁(V₁)f₂(V₂)` of the PDFs of
independent random variables (with `f₂` normalized), then the marginal of `U₁` is `f₁` and
conditioning on `U₁` has no effect: `f₂|₁(V₂|V₁) = f₂(V₂)`. -/
theorem independent_cond (f1 f2 : ℝ → ℝ) (h2 : ∫ V, f2 V = 1) (V1 V2 : ℝ) (h1 : f1 V1 ≠ 0) :
    marginal (fun a b => f1 a * f2 b) V1 = f1 V1 ∧
      condPdf (fun a b => f1 a * f2 b) V1 V2 = f2 V2 := by
  have hm : marginal (fun a b => f1 a * f2 b) V1 = f1 V1 := by
    simp only [marginal]
    rw [integral_mul_left, h2, mul_one]
  refine ⟨hm, ?_⟩
  simp only [condPdf]
  rw [hm, mul_comm, mul_div_assoc, div_self h1, mul_one]

/-- For independent random variables the mean of a product is the product of the means,
`⟨Q(U₁)R(U₂)⟩ = ⟨Q(U₁)⟩⟨R(U₂)⟩` (so independent random variables are uncorrelated,
Section 3.4). -/
theorem independent_mean_mul (f1 f2 Q R : ℝ → ℝ) :
    ∫ z : ℝ × ℝ, Q z.1 * R z.2 * (f1 z.1 * f2 z.2) ∂(volume.prod volume)
      = (∫ V, Q V * f1 V) * ∫ V, R V * f2 V := by
  rw [← integral_prod_mul]
  congr 1
  funext z
  ring

/-- Exercise 3.19: uncorrelated random variables need not be independent. For a symmetric PDF
(`f(−V) = f(V)`) and `U₂ = |U₁|`, the mixed moment `⟨U₁|U₁|⟩` vanishes, as does `⟨U₁⟩`, so `U₁`
and `U₂` are uncorrelated although `U₂` is a function of `U₁`. -/
theorem symmetric_uncorrelated (f : ℝ → ℝ) (hf : ∀ V, f (-V) = f V) :
    ∫ V, V * |V| * f V = 0 ∧ ∫ V, V * f V = 0 := by
  constructor
  · have h := integral_neg_eq_self (fun V => V * |V| * f V) volume
    simp only [abs_neg, hf, neg_mul] at h
    rw [integral_neg] at h
    linarith
  · have h := integral_neg_eq_self (fun V => V * f V) volume
    simp only [hf, neg_mul] at h
    rw [integral_neg] at h
    linarith

/-! ### The joint-normal distribution of two random variables -/

/-- The normal PDF with mean `μ` and standard deviation `s`, Eq. (3.41). -/
def normalPdf (μ s V : ℝ) : ℝ := exp (-(1 / 2) * (V - μ) ^ 2 / s ^ 2) / sqrt (2 * π * s ^ 2)

/-- Eq. (3.41): the normal PDF is normalized. -/
theorem normalPdf_norm (μ s : ℝ) (hs : 0 < s) : ∫ V, normalPdf μ s V = 1 :=
  PopeTF.Ch03.normal_norm μ s hs

theorem normalPdf_pos (μ s V : ℝ) (hs : 0 < s) : 0 < normalPdf μ s V := by
  unfold normalPdf
  exact div_pos (exp_pos _) (sqrt_pos.mpr (by positivity))

/-- The bivariate joint-normal PDF, Eq. (3.116) with `D = 2`: means `μ₁, μ₂`, standard
deviations `s₁, s₂` and correlation coefficient `r` (Eq. (3.118)). -/
def binormalPdf (μ1 μ2 s1 s2 r V1 V2 : ℝ) : ℝ :=
  exp (-(((V1 - μ1) / s1) ^ 2 - 2 * r * ((V1 - μ1) / s1) * ((V2 - μ2) / s2)
      + ((V2 - μ2) / s2) ^ 2) / (2 * (1 - r ^ 2)))
    / (2 * π * s1 * s2 * sqrt (1 - r ^ 2))

theorem sqrt_two_pi_mul_sq (s : ℝ) (hs : 0 < s) : sqrt (2 * π * s ^ 2) = sqrt (2 * π) * s := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]

/-- Eqs. (3.116)–(3.120): the joint-normal PDF factors as `f₂(V₂) N(V₁; m, s²)`, with
`m = μ₁ + r(s₁/s₂)(V₂ − μ₂)` and `s = s₁(1 − r²)^{1/2}`. Hence the conditional PDF of `U₁`
given `U₂ = V₂` is normal, with conditional mean `m` (Eq. (3.119)) and conditional variance
`s₁²(1 − r²)` (Eq. (3.120)). -/
theorem binormal_factor (μ1 μ2 s1 s2 r V1 V2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2)
    (hr : r ^ 2 < 1) :
    binormalPdf μ1 μ2 s1 s2 r V1 V2
      = normalPdf μ2 s2 V2 * normalPdf (μ1 + r * s1 / s2 * (V2 - μ2)) (s1 * sqrt (1 - r ^ 2)) V1 := by
  have hq : 0 < 1 - r ^ 2 := by linarith
  have hq' : 1 - r ^ 2 ≠ 0 := hq.ne'
  have hsq : sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt hq.le
  have hs : 0 < sqrt (1 - r ^ 2) := sqrt_pos.mpr hq
  have hpi : sqrt (2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
  have hs1 := h1.ne'
  have hs2 := h2.ne'
  have hsv : 0 < s1 * sqrt (1 - r ^ 2) := mul_pos h1 hs
  unfold binormalPdf normalPdf
  rw [sqrt_two_pi_mul_sq s2 h2, sqrt_two_pi_mul_sq _ hsv]
  have hexp : exp (-(((V1 - μ1) / s1) ^ 2 - 2 * r * ((V1 - μ1) / s1) * ((V2 - μ2) / s2)
      + ((V2 - μ2) / s2) ^ 2) / (2 * (1 - r ^ 2)))
      = exp (-(1 / 2) * (V2 - μ2) ^ 2 / s2 ^ 2)
        * exp (-(1 / 2) * (V1 - (μ1 + r * s1 / s2 * (V2 - μ2))) ^ 2
          / (s1 * sqrt (1 - r ^ 2)) ^ 2) := by
    rw [← exp_add]
    congr 1
    rw [mul_pow, hsq]
    field_simp
    ring
  rw [hexp, div_mul_div_comm]
  congr 1
  linear_combination (-(s1 * s2 * sqrt (1 - r ^ 2))) * hpi

/-- Eqs. (3.118)–(3.120): the marginal PDF of `U₂` is `N(μ₂, s₂²)` and the conditional PDF of `U₁`
given `U₂ = V₂` is `N(μ₁ + r(s₁/s₂)(V₂ − μ₂), s₁²(1 − r²))`. -/
theorem binormal_marginal_cond (μ1 μ2 s1 s2 r V1 V2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2)
    (hr : r ^ 2 < 1) :
    marginal (fun a b => binormalPdf μ1 μ2 s1 s2 r b a) V2 = normalPdf μ2 s2 V2 ∧
      condPdf (fun a b => binormalPdf μ1 μ2 s1 s2 r b a) V2 V1
        = normalPdf (μ1 + r * s1 / s2 * (V2 - μ2)) (s1 * sqrt (1 - r ^ 2)) V1 := by
  have hq : 0 < 1 - r ^ 2 := by linarith
  have hsv : 0 < s1 * sqrt (1 - r ^ 2) := mul_pos h1 (sqrt_pos.mpr hq)
  have hm : marginal (fun a b => binormalPdf μ1 μ2 s1 s2 r b a) V2 = normalPdf μ2 s2 V2 := by
    simp only [marginal]
    simp only [binormal_factor μ1 μ2 s1 s2 r _ V2 h1 h2 hr]
    rw [integral_mul_left, normalPdf_norm _ _ hsv, mul_one]
  refine ⟨hm, ?_⟩
  simp only [condPdf]
  rw [hm, binormal_factor μ1 μ2 s1 s2 r V1 V2 h1 h2 hr, mul_comm, mul_div_assoc,
    div_self (normalPdf_pos μ2 s2 V2 h2).ne', mul_one]

end PopeTF.Prob
