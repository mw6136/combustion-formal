import PopeTF.Basic

/-!
# Examples of probability distributions (Pope, Section 3.3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The uniform, normal, log-normal, gamma and Cauchy distributions: normalization, moments, and
the Cauchy CDF. The exponential distribution, the standardization of the normal distribution,
the gamma function and the distributions with atoms are in `PopeTF.Ch03.Supplement`, and the
error function is in `PopeTF.Ch03.Complete`. The transformation rule of Exercise 3.9,
Eqs. (3.57)–(3.64), `f_Y(y) dy = f(V) dV`, is proved in `PopeTF.Prob.Density` as
`Prob.pdf_transform_incr` and `Prob.pdf_transform_decr`.

## Main results

* `uniform_norm`, `uniform_mean`, `uniform_var` — the uniform distribution on `[a, b)`: its PDF
  `1/(b − a)` integrates to one, its mean is `(a + b)/2` and its variance `(b − a)²/12`,
  Eq. (3.39).
* `gaussPdf`, `gaussian_norm`, `normal_norm` — normalization of the standardized Gaussian,
  Eq. (3.44), and of `N(μ, σ²)`, Eq. (3.41).
* `gauss_odd_moment` — the odd moments of the standardized Gaussian vanish, Exercise 3.6.
* `gauss_moment_succ_succ`, `gauss_kurtosis`, `gauss_superskewness` — the recursion
  `μ̂ₙ₊₂ = (n + 1)μ̂ₙ`, obtained from the integral of Eq. (3.46), giving `μ̂₄ = 3`, Eq. (3.47),
  and `μ̂₆ = 15`, Eq. (3.48), Exercise 3.6.
* `gauss_mgf`, `lognormal_moment`, `lognormal_mean_one`, `lognormal_var` — the log-normal
  distribution: `Y = e^U` with `U ~ N(μ, σ²)` has `⟨Yⁿ⟩ = exp(nμ + ½n²σ²)`, unit mean for
  `μ = −½σ²`, and variance `⟨Y⟩²(e^{σ²} − 1)`, Exercise 3.7, Eqs. (3.49)–(3.54).
* `gammaPdf`, `gamma_moment`, `gamma_norm`, `gamma_mean`, `gamma_var` — the gamma distribution,
  with moments `⟨Uⁿ⟩ = (μ/α)ⁿ Γ(n + α)/Γ(α)`, mean `μ` and variance `μ²/α`, Eqs. (3.65)–(3.66)
  and Exercise 3.10, Eq. (3.68).
* `cauchyCdf`, `cauchyCdf_deriv`, `cauchyCdf_atTop` — the Cauchy distribution (Section 3.3):
  the CDF `F(V) = ½ + (1/π) arctan((V − c)/w)` has the PDF `(w/π)/((V − c)² + w²)` as its
  derivative and tends to `1` as `V → ∞`, Eqs. (3.79)–(3.80).
-/

noncomputable section

namespace PopeTF.Ch03

open MeasureTheory Filter Topology Real

/-! ### The uniform distribution -/

/-- Eq. (3.39): the uniform distribution on `[a, b)` has PDF `1/(b − a)` there. Its integral
over `[a, b]` is one. -/
theorem uniform_norm {a b : ℝ} (hab : a < b) : ∫ _ in a..b, 1 / (b - a) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_ring

/-- The mean of the uniform distribution is `(a + b)/2`. -/
theorem uniform_mean {a b : ℝ} (hab : a < b) : ∫ x in a..b, x / (b - a) = (a + b) / 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => x ^ 2 / (2 * (b - a))) (x / (b - a)) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).div_const (2 * (b - a)))
    refine this.congr_deriv ?_
    push_cast; field_ring
  have hc : Continuous fun x : ℝ => x / (b - a) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  field_ring

/-- The variance of the uniform distribution is `(b − a)²/12`. -/
theorem uniform_var {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (x - (a + b) / 2) ^ 2 / (b - a) = (b - a) ^ 2 / 12 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => (x - (a + b) / 2) ^ 3 / (3 * (b - a)))
      ((x - (a + b) / 2) ^ 2 / (b - a)) x := by
    intro x _
    have := (((hasDerivAt_id' x).sub_const ((a + b) / 2)).pow 3).div_const (3 * (b - a))
    refine this.congr_deriv ?_
    push_cast; field_ring
  have hc : Continuous fun x : ℝ => (x - (a + b) / 2) ^ 2 / (b - a) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  field_ring

/-! ### The normal distribution -/

/-- The standardized Gaussian PDF, Eq. (3.44). -/
noncomputable def gaussPdf (x : ℝ) : ℝ := exp (-(1 / 2) * x ^ 2) / sqrt (2 * π)

/-- Eq. (3.44): the standardized Gaussian PDF integrates to one. -/
theorem gaussian_norm : ∫ x, gaussPdf x = 1 := by
  unfold gaussPdf
  rw [integral_div, integral_gaussian]
  have h : π / (1 / 2) = 2 * π := by ring
  rw [h, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Eq. (3.41): the normal PDF with mean `μ` and variance `σ²` integrates to one. -/
theorem normal_norm (μ σ : ℝ) (hσ : 0 < σ) :
    ∫ x, exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2) = 1 := by
  have hσ' : σ ≠ 0 := hσ.ne'
  rw [integral_div]
  have h1 : ∫ x, exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) = ∫ x, exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
    have h := integral_sub_right_eq_self (μ := volume)
      (fun x => exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) μ
    simp only at h
    rw [← h]
    congr 1; funext x; congr 1; field_ring
  rw [h1, integral_gaussian]
  have h2 : π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 := by field_ring
  rw [h2, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

/-- The functions `xⁿ e^{−x²/2}` are integrable. -/
theorem integrable_gauss_pow (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * exp (-(1 / 2) * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (n : ℝ)) (by have := n.cast_nonneg (α := ℝ); linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]

/-- Exercise 3.6: the odd moments of the standardized Gaussian vanish. -/
theorem gauss_odd_moment (k : ℕ) : ∫ x, x ^ (2 * k + 1) * exp (-(1 / 2) * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * exp (-(1 / 2) * x ^ 2)) volume
  have hneg : (fun x : ℝ => (-x) ^ (2 * k + 1) * exp (-(1 / 2) * (-x) ^ 2))
      = fun x => -(x ^ (2 * k + 1) * exp (-(1 / 2) * x ^ 2)) := by
    funext x; rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq, neg_mul]
  simp only [hneg, integral_neg] at h
  linarith

/-- `xⁿ e^{−x²/2} → 0` as `x → ∞`. -/
theorem tendsto_gauss_pow_atTop (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * exp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg (pow_nonneg hx n) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 ≤ x := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 n)
    rw [exp_le_exp]
    nlinarith

/-- `xⁿ e^{−x²/2} → 0` as `x → −∞`. -/
theorem tendsto_gauss_pow_atBot (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * exp (-(1 / 2) * x ^ 2)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_gauss_pow_atTop n).comp tendsto_abs_atBot_atTop
  refine h.congr (fun x => ?_)
  simp only [Function.comp, Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp, sq_abs]

/-- Exercise 3.6, Eq. (3.46): the moment recursion of the standardized Gaussian. The integral of
`d(xⁿ⁺¹e^{−x²/2})/dx` vanishes, so (integration by parts)
`∫ xⁿ⁺² e^{−x²/2} dx = (n + 1) ∫ xⁿ e^{−x²/2} dx`. -/
theorem gauss_moment_succ_succ (n : ℕ) :
    ∫ x, x ^ (n + 2) * exp (-(1 / 2) * x ^ 2)
      = (n + 1) * ∫ x, x ^ n * exp (-(1 / 2) * x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x ^ (n + 1) * exp (-(1 / 2) * x ^ 2))
      ((n + 1) * (x ^ n * exp (-(1 / 2) * x ^ 2)) - x ^ (n + 2) * exp (-(1 / 2) * x ^ 2)) x := by
    intro x
    have h := (hasDerivAt_pow (n + 1) x).mul (((hasDerivAt_pow 2 x).const_mul (-(1 / 2))).exp)
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hint : Integrable fun x : ℝ =>
      (n + 1) * (x ^ n * exp (-(1 / 2) * x ^ 2)) - x ^ (n + 2) * exp (-(1 / 2) * x ^ 2) :=
    ((integrable_gauss_pow n).const_mul _).sub (integrable_gauss_pow (n + 2))
  have h := integral_of_hasDerivAt_of_tendsto hd hint (tendsto_gauss_pow_atBot (n + 1))
    (tendsto_gauss_pow_atTop (n + 1))
  rw [integral_sub ((integrable_gauss_pow n).const_mul _) (integrable_gauss_pow (n + 2)),
    integral_mul_left, sub_self] at h
  linarith

/-- `∫ e^{−x²/2} dx = √(2π)`. -/
theorem gauss_moment_zero : ∫ x, x ^ 0 * exp (-(1 / 2) * x ^ 2) = sqrt (2 * π) := by
  simp only [pow_zero, one_mul]
  rw [integral_gaussian]; congr 1; ring

/-- Eq. (3.47): the kurtosis of the Gaussian is `μ̂₄ = 3`. -/
theorem gauss_kurtosis : ∫ x, x ^ 4 * gaussPdf x = 3 := by
  have h4 : ∫ x, x ^ 4 * exp (-(1 / 2) * x ^ 2)
      = (((2 : ℕ) : ℝ) + 1) * ∫ x, x ^ 2 * exp (-(1 / 2) * x ^ 2) := gauss_moment_succ_succ 2
  have h2 : ∫ x, x ^ 2 * exp (-(1 / 2) * x ^ 2)
      = (((0 : ℕ) : ℝ) + 1) * ∫ x, x ^ 0 * exp (-(1 / 2) * x ^ 2) := gauss_moment_succ_succ 0
  rw [gauss_moment_zero] at h2
  have hs : sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [gaussPdf, mul_div_assoc', integral_div]
  rw [h4, h2]; push_cast; field_ring

/-- Eq. (3.48): the superskewness of the Gaussian is `μ̂₆ = 15`. -/
theorem gauss_superskewness : ∫ x, x ^ 6 * gaussPdf x = 15 := by
  have h6 : ∫ x, x ^ 6 * exp (-(1 / 2) * x ^ 2)
      = (((4 : ℕ) : ℝ) + 1) * ∫ x, x ^ 4 * exp (-(1 / 2) * x ^ 2) := gauss_moment_succ_succ 4
  have h4 : ∫ x, x ^ 4 * exp (-(1 / 2) * x ^ 2)
      = (((2 : ℕ) : ℝ) + 1) * ∫ x, x ^ 2 * exp (-(1 / 2) * x ^ 2) := gauss_moment_succ_succ 2
  have h2 : ∫ x, x ^ 2 * exp (-(1 / 2) * x ^ 2)
      = (((0 : ℕ) : ℝ) + 1) * ∫ x, x ^ 0 * exp (-(1 / 2) * x ^ 2) := gauss_moment_succ_succ 0
  rw [gauss_moment_zero] at h2
  have hs : sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [gaussPdf, mul_div_assoc', integral_div]
  rw [h6, h4, h2]; push_cast; field_ring

/-! ### The log-normal distribution -/

/-- The moment-generating function of `N(μ, σ²)`:
`∫ e^{sV} f(V) dV = exp(sμ + ½s²σ²)` (the integral quoted in Exercise 3.7). -/
theorem gauss_mgf (μ σ s : ℝ) (hσ : 0 < σ) :
    ∫ x, exp (s * x) * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2))
      = exp (s * μ + 1 / 2 * s ^ 2 * σ ^ 2) := by
  have hσ' : σ ≠ 0 := hσ.ne'
  have hcs : ∀ x : ℝ, exp (s * x) * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2))
      = exp (s * μ + 1 / 2 * s ^ 2 * σ ^ 2)
        * (exp (-(1 / 2) * (x - (μ + s * σ ^ 2)) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2)) := by
    intro x
    rw [← mul_div_assoc, ← mul_div_assoc, ← exp_add, ← exp_add]
    congr 2
    field_ring
  simp only [hcs]
  rw [integral_mul_left, normal_norm (μ + s * σ ^ 2) σ hσ, mul_one]

/-- Eq. (3.52): if `U ~ N(μ, σ²)` then `Y = e^U` has `⟨Yⁿ⟩ = exp(nμ + ½n²σ²)`. -/
theorem lognormal_moment (μ σ : ℝ) (hσ : 0 < σ) (n : ℝ) :
    ∫ x, exp x ^ n * (exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2) / sqrt (2 * π * σ ^ 2))
      = exp (n * μ + 1 / 2 * n ^ 2 * σ ^ 2) := by
  have h : ∀ x : ℝ, exp x ^ n = exp (n * x) := by
    intro x; rw [← Real.exp_mul, mul_comm]
  simp only [h]
  exact gauss_mgf μ σ n hσ

/-- Eq. (3.53): with `μ = −½σ²` the log-normal variable has unit mean. -/
theorem lognormal_mean_one (σ : ℝ) :
    exp (1 * (-(1 / 2) * σ ^ 2) + 1 / 2 * 1 ^ 2 * σ ^ 2) = 1 := by
  rw [show 1 * (-(1 / 2) * σ ^ 2) + 1 / 2 * 1 ^ 2 * σ ^ 2 = 0 by ring, exp_zero]

/-- Eq. (3.54): the variance of the log-normal variable is `⟨Y⟩²(e^{σ²} − 1)`, from its first
two moments (3.52). -/
theorem lognormal_var (μ σ : ℝ) :
    exp (2 * μ + 1 / 2 * 2 ^ 2 * σ ^ 2) - exp (1 * μ + 1 / 2 * 1 ^ 2 * σ ^ 2) ^ 2
      = exp (1 * μ + 1 / 2 * 1 ^ 2 * σ ^ 2) ^ 2 * (exp (σ ^ 2) - 1) := by
  have e1 : exp (1 * μ + 1 / 2 * 1 ^ 2 * σ ^ 2) ^ 2 = exp (2 * μ + σ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : exp (2 * μ + 1 / 2 * 2 ^ 2 * σ ^ 2) = exp (2 * μ + σ ^ 2) * exp (σ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

/-! ### The gamma distribution -/

/-- The gamma PDF, Eq. (3.65): `f(V) = (α/μ)^α V^{α−1} e^{−αV/μ}/Γ(α)` for `V > 0`. -/
noncomputable def gammaPdf (α μ V : ℝ) : ℝ :=
  (α / μ) ^ α * V ^ (α - 1) * exp (-(α / μ * V)) / Gamma α

/-- Eq. (3.68): the moments of the gamma distribution, `⟨Uⁿ⟩ = (μ/α)ⁿ Γ(n + α)/Γ(α)`. -/
theorem gamma_moment (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) (n : ℝ) (hn : 0 ≤ n) :
    ∫ V in Set.Ioi (0 : ℝ), V ^ n * gammaPdf α μ V = (μ / α) ^ n * Gamma (n + α) / Gamma α := by
  have hr : 0 < α / μ := div_pos hα hμ
  have hna : 0 < n + α := by linarith
  have hfun : Set.EqOn (fun V => V ^ n * gammaPdf α μ V)
      (fun V => (α / μ) ^ α / Gamma α * (V ^ (n + α - 1) * exp (-(α / μ * V))))
      (Set.Ioi 0) := by
    intro V hV
    simp only [gammaPdf]
    have hV' : 0 < V := hV
    rw [show n + α - 1 = n + (α - 1) by ring, Real.rpow_add hV']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_mul_left,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hna hr]
  have hma : 0 < μ / α := div_pos hμ hα
  rw [show 1 / (α / μ) = μ / α by rw [one_div_div], Real.rpow_add hma]
  have e2 : (α / μ) ^ α * (μ / α) ^ α = 1 := by
    rw [← Real.mul_rpow hr.le hma.le, show α / μ * (μ / α) = 1 by field_ring, Real.one_rpow]
  linear_combination ((μ / α) ^ n * Gamma (n + α) / Gamma α) * e2

/-- Eq. (3.65): the gamma PDF is normalized. -/
theorem gamma_norm (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∫ V in Set.Ioi (0 : ℝ), gammaPdf α μ V = 1 := by
  have h := gamma_moment α μ hα hμ 0 le_rfl
  simp only [Real.rpow_zero, one_mul, zero_add] at h
  rw [h, div_self (Real.Gamma_pos_of_pos hα).ne']

/-- Eq. (3.66): the mean of the gamma distribution is `μ`. -/
theorem gamma_mean (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∫ V in Set.Ioi (0 : ℝ), V ^ (1 : ℝ) * gammaPdf α μ V = μ := by
  rw [gamma_moment α μ hα hμ 1 zero_le_one, add_comm, Real.Gamma_add_one hα.ne', Real.rpow_one]
  have h3 : 0 < Gamma α := Real.Gamma_pos_of_pos hα
  have hα' : α ≠ 0 := hα.ne'
  have h3' : Gamma α ≠ 0 := h3.ne'
  field_ring

/-- Eq. (3.66): the second moment of the gamma distribution is `μ²(1 + 1/α)`, so its variance
is `μ²/α`. -/
theorem gamma_var (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    (∫ V in Set.Ioi (0 : ℝ), V ^ (2 : ℝ) * gammaPdf α μ V) - μ ^ 2 = μ ^ 2 / α := by
  rw [gamma_moment α μ hα hμ 2 zero_le_two]
  rw [show (2 : ℝ) + α = (α + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith : (0 : ℝ) < α + 1).ne', Real.Gamma_add_one hα.ne',
    Real.rpow_two]
  have h3 : 0 < Gamma α := Real.Gamma_pos_of_pos hα
  have hα' : α ≠ 0 := hα.ne'
  have h3' : Gamma α ≠ 0 := h3.ne'
  field_ring

/-! ### The Cauchy distribution -/

/-- The Cauchy CDF, Eq. (3.80): `F(V) = ½ + (1/π) arctan((V − c)/w)`. -/
noncomputable def cauchyCdf (c w V : ℝ) : ℝ := 1 / 2 + 1 / π * arctan ((V - c) / w)

/-- Eqs. (3.79)–(3.80): the derivative of the Cauchy CDF is the Cauchy PDF
`f(V) = (w/π)/((V − c)² + w²)`. -/
theorem cauchyCdf_deriv (c w V : ℝ) (hw : w ≠ 0) :
    HasDerivAt (cauchyCdf c w) (w / π / ((V - c) ^ 2 + w ^ 2)) V := by
  have h := ((((hasDerivAt_id' V).sub_const c).div_const w).arctan.const_mul (1 / π)).const_add
    (1 / 2)
  refine h.congr_deriv ?_
  have hpos : 0 < (V - c) ^ 2 + w ^ 2 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_ring

/-- Eq. (3.11) for the Cauchy distribution: `F(V) → 1` as `V → ∞` (for `w > 0`). -/
theorem cauchyCdf_atTop (c w : ℝ) (hw : 0 < w) : Tendsto (cauchyCdf c w) atTop (𝓝 1) := by
  have h1 : Tendsto (fun V : ℝ => (V - c) / w) atTop atTop := by
    have h0 := (tendsto_atTop_add_const_right atTop (-c) tendsto_id).atTop_div_const hw
    exact h0.congr (fun V => by simp [sub_eq_add_neg])
  have h2 := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have h3 := (h2.const_mul (1 / π)).const_add (1 / 2)
  have hval : 1 / 2 + 1 / π * (π / 2) = (1 : ℝ) := by
    have := Real.pi_ne_zero; field_ring
  rw [hval] at h3
  exact h3

end PopeTF.Ch03
