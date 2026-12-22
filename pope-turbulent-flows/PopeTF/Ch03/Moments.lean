import PopeTF.Basic

/-!
# Means, variances, and correlations (Pope, Sections 3.2–3.5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The mean `⟨·⟩` is modeled by an `Expectation` on a commutative `ℝ`-algebra `R` of random
variables (with all moments finite): a linear functional with `⟨1⟩ = 1` and `⟨X²⟩ ≥ 0`. Every
probability measure gives one on the algebra of its random variables with finite moments of all
orders (for example the bounded ones). All identities below hold for any such mean.

## Main results

* `Expectation`, `fl`, `var`, `cov`, `sdev`, `corr` — the mean, the fluctuation `u = U − ⟨U⟩`,
  the variance, covariance, standard deviation and correlation coefficient, Eqs. (3.22)–(3.24)
  and (3.92)–(3.93).
* `E_cst`, `E_cst_mul`, `E_fl`, `E_fl_mul_cst` — the mean of a constant is the constant,
  constants factor out of means, and fluctuations have zero mean, Eqs. (3.21)–(3.22) and
  (3.26)–(3.29).
* `var_eq` — `var(U) = ⟨U²⟩ − ⟨U⟩²`, Eq. (3.34).
* `mean_affine`, `var_affine`, `sdev_affine` — for `Q = a + bU`, `⟨Q⟩ = a + b⟨U⟩`,
  `var(Q) = b² var(U)` and `sdev(Q) = |b| sdev(U)`, Exercise 3.2, Eqs. (3.30)–(3.33).
* `mean_std`, `var_std` — the standardized variable `Û = (U − ⟨U⟩)/σᵤ` has mean 0 and
  variance 1, Eq. (3.35).
* `quad_disc`, `cov_sq_le`, `abs_corr_le_one` — the Cauchy–Schwarz inequality
  `⟨u₁u₂⟩² ≤ ⟨u₁²⟩⟨u₂²⟩`, so the correlation coefficient lies in `[−1, 1]`, Eqs. (3.93)–(3.94)
  and (3.100).
* `corr_linear` — for `U₂ = a + bU₁ + cU₃` with `U₁` and `U₃` uncorrelated,
  `cov(U₁, U₂) = b var U₁` and `var U₂ = b² var U₁ + c² var U₃`, Exercise 3.17,
  Eqs. (3.101)–(3.102).
* `var_add`, `var_sum` — `var(U₁ + U₂) = var U₁ + var U₂ + 2 cov(U₁, U₂)`, and the variance of
  a sum of uncorrelated variables is the sum of the variances, Exercise 3.18,
  Eqs. (3.103)–(3.104).
* `sample_mean_mean`, `sample_mean_var`, `sample_mean_sq` — the sample mean `⟨U⟩_N` of `N`
  uncorrelated samples has mean `⟨U⟩` and variance `σ²/N`, and `⟨⟨U⟩_N²⟩ = ⟨U⟩² + var(U)/N`,
  Eqs. (3.108)–(3.110) and (3.127).
* `doubleDelta_prob`, `doubleDelta_var` — the double-delta distribution has
  `p = (⟨φ⟩ − φmin)/(φmax − φmin)` and `⟨φ′²⟩ = (φmax − ⟨φ⟩)(⟨φ⟩ − φmin)`, Exercise 3.12,
  Eqs. (3.76)–(3.78).
* `quadForm_nonneg` — the covariance matrix is positive semidefinite, so its eigenvalues are
  nonnegative, Eqs. (3.115) and (3.126).
* `lognormal_power` — if `Z ≡ aY^b`, then `var(ln Z) = b² var(ln Y)`, Exercise 3.8,
  Eqs. (3.55)–(3.56).

## Notation

The results are stated in the namespace `Expectation`. `k c` is the constant random variable
`c` (`algebraMap ℝ R c`), and `P.fl X` is the fluctuation `X − ⟨X⟩`.
-/

noncomputable section

namespace PopeTF.Ch03

/-- A mean (expectation) on a commutative `ℝ`-algebra of random variables. -/
structure Expectation (R : Type*) [CommRing R] [Algebra ℝ R] where
  /-- The mean `⟨X⟩`. -/
  E : R →ₗ[ℝ] ℝ
  E_one : E 1 = 1
  E_sq_nonneg : ∀ X, 0 ≤ E (X * X)

namespace Expectation

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : Expectation R)

/-- A constant random variable. -/
abbrev k (c : ℝ) : R := algebraMap ℝ R c

/-- The fluctuation `u = U − ⟨U⟩`, Eq. (3.22); for a random field it is
`u(x, t) ≡ U(x, t) − ⟨U(x, t)⟩`, Eq. (3.156). -/
def fl (X : R) : R := X - k (P.E X)

/-- The variance, Eq. (3.23). -/
def var (X : R) : ℝ := P.E (P.fl X * P.fl X)

/-- The covariance `⟨u₁u₂⟩`, Eq. (3.92). -/
def cov (X Y : R) : ℝ := P.E (P.fl X * P.fl Y)

/-- The standard deviation, Eq. (3.24). -/
noncomputable def sdev (X : R) : ℝ := Real.sqrt (P.var X)

/-- The correlation coefficient, Eq. (3.93). -/
noncomputable def corr (X Y : R) : ℝ := P.cov X Y / Real.sqrt (P.var X * P.var Y)

/-- Eq. (3.26): the mean of a constant is the constant. -/
theorem E_cst (c : ℝ) : P.E (k c) = c := by
  have h : (k c : R) = c • (1 : R) := Algebra.algebraMap_eq_smul_one c
  rw [h, map_smul, P.E_one, smul_eq_mul, mul_one]

/-- Eq. (3.26): constants factor out of means. -/
theorem E_cst_mul (c : ℝ) (X : R) : P.E (k c * X) = c * P.E X := by
  rw [show (k c : R) * X = c • X from (Algebra.smul_def c X).symm, map_smul, smul_eq_mul]

/-- Eqs. (3.22) and (3.29): the mean fluctuation is zero. -/
theorem E_fl (X : R) : P.E (P.fl X) = 0 := by
  rw [fl, map_sub, E_cst, sub_self]

/-- Eq. (3.29): `⟨q⟨R⟩⟩ = 0`. -/
theorem E_fl_mul_cst (X : R) (c : ℝ) : P.E (P.fl X * k c) = 0 := by
  rw [mul_comm, E_cst_mul, E_fl, mul_zero]

/-- The fluctuation of a sum is the sum of the fluctuations. -/
theorem fl_add (X Y : R) : P.fl (X + Y) = P.fl X + P.fl Y := by
  simp only [fl, map_add]; ring

theorem fl_cst (c : ℝ) : P.fl (k c) = 0 := by
  rw [fl, E_cst, sub_self]

theorem fl_cst_mul (c : ℝ) (X : R) : P.fl (k c * X) = k c * P.fl X := by
  simp only [fl, E_cst_mul, map_mul]; ring

/-- Eq. (3.34): `var(U) = ⟨U²⟩ − ⟨U⟩²`. -/
theorem var_eq (X : R) : P.var X = P.E (X * X) - P.E X ^ 2 := by
  have e : P.fl X * P.fl X = X * X - k (2 * P.E X) * X + k (P.E X ^ 2) := by
    simp only [fl, map_mul, map_pow, map_ofNat]; ring
  rw [var, e, map_add, map_sub, E_cst_mul, E_cst]; ring

theorem var_nonneg (X : R) : 0 ≤ P.var X := P.E_sq_nonneg _

/-- Exercise 3.2, Eqs. (3.30)–(3.31): for `Q = a + bU` (3.30), `⟨Q⟩ = ⟨a + bU⟩ = a + b⟨U⟩`. -/
theorem mean_affine (a b : ℝ) (X : R) : P.E (k a + k b * X) = a + b * P.E X := by
  rw [map_add, E_cst, E_cst_mul]

/-- Eq. (3.32): `var(a + bU) = b² var(U)`. -/
theorem var_affine (a b : ℝ) (X : R) : P.var (k a + k b * X) = b ^ 2 * P.var X := by
  rw [var, fl_add, fl_cst, zero_add, fl_cst_mul]
  rw [show (k b : R) * P.fl X * (k b * P.fl X) = k (b ^ 2) * (P.fl X * P.fl X) by
    simp only [map_pow]; ring]
  rw [E_cst_mul, var]

/-- Eq. (3.33): `sdev(a + bU) = |b| sdev(U)`. (The book prints `sdev(Q) = b sdev(U)`, which holds
only for `b ≥ 0`; since `sdev ≥ 0` the absolute value is needed; see the corrigendum in the
README.) -/
theorem sdev_affine (a b : ℝ) (X : R) : P.sdev (k a + k b * X) = |b| * P.sdev X := by
  rw [sdev, sdev, var_affine, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs]

/-- Eq. (3.35): the standardized random variable `Û = (U − ⟨U⟩)/σᵤ` has zero mean. -/
theorem mean_std (X : R) : P.E (k (P.sdev X)⁻¹ * P.fl X) = 0 := by
  rw [E_cst_mul, E_fl, mul_zero]

/-- Eq. (3.35): the standardized random variable has unit variance (if `var U > 0`). -/
theorem var_std (X : R) (h : 0 < P.var X) : P.var (k (P.sdev X)⁻¹ * P.fl X) = 1 := by
  have e : k (P.sdev X)⁻¹ * P.fl X = k (-(P.sdev X)⁻¹ * P.E X) + k (P.sdev X)⁻¹ * X := by
    simp only [fl, map_mul, map_neg]; ring
  rw [e, var_affine, inv_pow, sdev, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The discriminant of a nonnegative quadratic: if `a + 2bt + ct² ≥ 0` for every `t` (with
`c ≥ 0`), then `b² ≤ ac`. -/
theorem quad_disc {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) :
    b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have hc' : c ≠ 0 := hc.ne'
    have h1 := h (-b / c)
    have e : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by field_ring
    rw [e] at h1
    have h2 : b ^ 2 / c ≤ a := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at h3
  · subst hc
    have hb : b = 0 := by
      by_contra hb
      have h1 := h (-(a + 1) / (2 * b))
      have e : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
        field_ring
      rw [e] at h1
      linarith
    rw [hb]; simp

/-- The mean square of `u + tv` expands as `⟨(u + tv)²⟩ = var U + 2t cov(U, V) + t² var V`. -/
theorem var_add_smul (X Y : R) (t : ℝ) :
    P.E ((P.fl X + k t * P.fl Y) * (P.fl X + k t * P.fl Y))
      = P.var X + 2 * P.cov X Y * t + P.var Y * t ^ 2 := by
  rw [show (P.fl X + k t * P.fl Y) * (P.fl X + k t * P.fl Y)
      = P.fl X * P.fl X + k (2 * t) * (P.fl X * P.fl Y) + k (t ^ 2) * (P.fl Y * P.fl Y) by
    simp only [map_mul, map_pow, map_ofNat]; ring]
  rw [map_add, map_add, E_cst_mul, E_cst_mul, var, var, cov]; ring

/-- The Cauchy–Schwarz inequality, Eq. (3.100): `⟨u₁u₂⟩² ≤ ⟨u₁²⟩⟨u₂²⟩`. -/
theorem cov_sq_le (X Y : R) : P.cov X Y ^ 2 ≤ P.var X * P.var Y := by
  refine quad_disc (P.var_nonneg Y) (fun t => ?_)
  rw [← var_add_smul]
  exact P.E_sq_nonneg _

/-- Eq. (3.94): the correlation coefficient lies in `[−1, 1]`. -/
theorem abs_corr_le_one (X Y : R) (hX : 0 < P.var X) (hY : 0 < P.var Y) :
    |P.corr X Y| ≤ 1 := by
  have hpos : 0 < Real.sqrt (P.var X * P.var Y) := Real.sqrt_pos.mpr (mul_pos hX hY)
  rw [corr, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact Real.abs_le_sqrt (P.cov_sq_le X Y)

/-- Exercise 3.18, Eq. (3.103): `var(U₁ + U₂) = var U₁ + var U₂ + 2 cov(U₁, U₂)`. -/
theorem var_add (X Y : R) : P.var (X + Y) = P.var X + P.var Y + 2 * P.cov X Y := by
  have e : P.fl (X + Y) * P.fl (X + Y)
      = P.fl X * P.fl X + P.fl Y * P.fl Y + k 2 * (P.fl X * P.fl Y) := by
    rw [fl_add]; simp only [map_ofNat]; ring
  rw [var, e, map_add, map_add, E_cst_mul, var, var, cov]

theorem cov_comm (X Y : R) : P.cov X Y = P.cov Y X := by
  rw [cov, cov, mul_comm]

/-- Covariance is bilinear: `cov(X, a + bY + cZ) = b cov(X, Y) + c cov(X, Z)`. -/
theorem cov_affine (X Y Z : R) (a b c : ℝ) :
    P.cov X (k a + k b * Y + k c * Z) = b * P.cov X Y + c * P.cov X Z := by
  rw [cov, fl_add, fl_add, fl_cst, zero_add, fl_cst_mul, fl_cst_mul]
  rw [show P.fl X * (k b * P.fl Y + k c * P.fl Z)
      = k b * (P.fl X * P.fl Y) + k c * (P.fl X * P.fl Z) by ring]
  rw [map_add, E_cst_mul, E_cst_mul, cov, cov]

/-- Eqs. (3.101)–(3.102) (Exercise 3.17): if `U₁` and `U₃` are uncorrelated and
`U₂ = a + bU₁ + cU₃` (3.101),
then `cov(U₁, U₂) = b var U₁` and `var U₂ = b² var U₁ + c² var U₃`, so that
`ρ₁₂ = b / (b² + c² var U₃ / var U₁)^{1/2}` (for `var U₁ > 0` and `var U₂ > 0`; `b` may have
either sign). -/
theorem corr_linear (X Z : R) (a b c : ℝ) (h13 : P.cov X Z = 0) :
    P.cov X (k a + k b * X + k c * Z) = b * P.var X ∧
      P.var (k a + k b * X + k c * Z) = b ^ 2 * P.var X + c ^ 2 * P.var Z := by
  have hfl : P.fl (k a + k b * X + k c * Z) = k b * P.fl X + k c * P.fl Z := by
    rw [fl_add, fl_add, fl_cst, zero_add, fl_cst_mul, fl_cst_mul]
  constructor
  · rw [cov_affine, h13, mul_zero, add_zero]; rfl
  · rw [var, hfl]
    rw [show (k b * P.fl X + k c * P.fl Z) * (k b * P.fl X + k c * P.fl Z)
        = k (b ^ 2) * (P.fl X * P.fl X) + k (2 * b * c) * (P.fl X * P.fl Z)
          + k (c ^ 2) * (P.fl Z * P.fl Z) by
      simp only [map_mul, map_pow, map_ofNat]; ring]
    rw [map_add, map_add, E_cst_mul, E_cst_mul, E_cst_mul]
    rw [show P.E (P.fl X * P.fl Z) = P.cov X Z from rfl, h13]
    simp only [var]; ring

/-- Eq. (3.104): the variance of a sum of uncorrelated random variables is the sum of the
variances. -/
theorem var_sum {n : ℕ} (X : Fin n → R) (h : ∀ i j, i ≠ j → P.cov (X i) (X j) = 0) :
    P.var (∑ i, X i) = ∑ i, P.var (X i) := by
  have hfl : P.fl (∑ i, X i) = ∑ i, P.fl (X i) := by
    simp only [fl, map_sum, Finset.sum_sub_distrib]
  rw [var, hfl, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum, Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    exact h i j (Ne.symm hji)
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Eq. (3.109): the sample mean `⟨U⟩_N = N⁻¹ Σ U⁽ⁿ⁾` of `N` samples with the same mean has that
mean. -/
theorem sample_mean_mean {N : ℕ} (hN : 0 < N) (X : Fin N → R) (μ : ℝ) (hμ : ∀ n, P.E (X n) = μ) :
    P.E (k (N : ℝ)⁻¹ * ∑ n, X n) = μ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [E_cst_mul, map_sum]
  simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_ring

/-- Eq. (3.110): for uncorrelated samples with common variance `σ²`,
`var(⟨U⟩_N) = σ²/N`. -/
theorem sample_mean_var {N : ℕ} (hN : 0 < N) (X : Fin N → R) (σ2 : ℝ)
    (hv : ∀ n, P.var (X n) = σ2) (h : ∀ i j, i ≠ j → P.cov (X i) (X j) = 0) :
    P.var (k (N : ℝ)⁻¹ * ∑ n, X n) = σ2 / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have e : (k (N : ℝ)⁻¹ * ∑ n, X n : R) = k 0 + k (N : ℝ)⁻¹ * ∑ n, X n := by
    simp only [map_zero, zero_add]
  rw [e, var_affine, P.var_sum X h]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_ring

/-- Eq. (3.127): `⟨⟨U⟩_N²⟩ = ⟨U⟩² + var(U)/N` for uncorrelated samples. -/
theorem sample_mean_sq {N : ℕ} (hN : 0 < N) (X : Fin N → R) (μ σ2 : ℝ)
    (hμ : ∀ n, P.E (X n) = μ) (hv : ∀ n, P.var (X n) = σ2)
    (h : ∀ i j, i ≠ j → P.cov (X i) (X j) = 0) :
    P.E ((k (N : ℝ)⁻¹ * ∑ n, X n) * (k (N : ℝ)⁻¹ * ∑ n, X n)) = μ ^ 2 + σ2 / N := by
  have h1 := P.var_eq (k (N : ℝ)⁻¹ * ∑ n, X n)
  rw [sample_mean_var P hN X σ2 hv h, sample_mean_mean P hN X μ hμ] at h1
  linarith

/-- Exercise 3.12, Eq. (3.77): for a double-delta distribution taking the value `φmax` with
probability `p` and `φmin` with probability `1 − p`, `p = (⟨φ⟩ − φmin)/(φmax − φmin)`. -/
theorem doubleDelta_prob (p φmin φmax : ℝ) (h : φmin ≠ φmax) :
    p = (p * φmax + (1 - p) * φmin - φmin) / (φmax - φmin) := by
  have : φmax - φmin ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_ring

/-- Exercise 3.12, Eq. (3.78): the variance of the double-delta distribution is
`⟨φ′²⟩ = (φmax − ⟨φ⟩)(⟨φ⟩ − φmin)`. -/
theorem doubleDelta_var (p φmin φmax : ℝ) :
    p * (φmax - (p * φmax + (1 - p) * φmin)) ^ 2
        + (1 - p) * (φmin - (p * φmax + (1 - p) * φmin)) ^ 2
      = (φmax - (p * φmax + (1 - p) * φmin)) * ((p * φmax + (1 - p) * φmin) - φmin) := by
  ring

/-- Eqs. (3.115) and (3.126): the covariance matrix `Cᵢⱼ = ⟨uᵢuⱼ⟩` is positive semidefinite:
`aᵀCa = var(aᵢUᵢ) ≥ 0` for every vector `a`; hence its eigenvalues are nonnegative. -/
theorem quadForm_nonneg {D : ℕ} (X : Fin D → R) (a : Fin D → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * P.cov (X i) (X j) := by
  have e : ∑ i, ∑ j, a i * a j * P.cov (X i) (X j)
      = P.E ((∑ i, k (a i) * P.fl (X i)) * (∑ j, k (a j) * P.fl (X j))) := by
    rw [Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show (k (a i) * P.fl (X i) * (k (a j) * P.fl (X j)) : R)
        = k (a i * a j) * (P.fl (X i) * P.fl (X j)) by simp only [map_mul]; ring]
    rw [E_cst_mul, cov]
  rw [e]
  exact P.E_sq_nonneg _

/-- Exercise 3.8, Eqs. (3.55)–(3.56): if `Z ≡ aY^b` (3.55), so that `ln Z = ln a + b ln Y`,
then `var(ln Z) = b² var(ln Y)`. -/
theorem lognormal_power (lnY : R) (a b : ℝ) :
    P.var (k (Real.log a) + k b * lnY) = b ^ 2 * P.var lnY := P.var_affine _ _ _

end Expectation

end PopeTF.Ch03
