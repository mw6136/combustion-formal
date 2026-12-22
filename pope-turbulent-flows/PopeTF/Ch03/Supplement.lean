import PopeTF.Ch03.Moments
import PopeTF.Ch03.Distributions
import PopeTF.Ch03.Processes
import PopeTF.Ch03.Lorenz
import PopeTF.Prob.Density

/-!
# Events, distributions with atoms, random vectors and processes (Pope, Chapter 3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

A supplement to the other Chapter 3 files: the initial conditions of the Lorenz equations;
events and the CDF of a random variable on a probability space; the exponential
distribution, the gamma function and the normal distribution; distributions with atoms, whose
CDFs are built from Heaviside functions and whose PDFs are delta functions (Dirac measures);
standardized moments; covariance matrices of random vectors; the standardized sample mean;
stationary processes with a time derivative; and the definitions for random processes, random
fields and averages.

## Main results

* `lorenzIC`, `lorenzPerturbedIC` — the initial condition of the Lorenz equations, Eq. (3.2),
  and the perturbed one, which differs from it by `10⁻⁶` in `x(0)`, Eq. (3.3).
* `cdfOf`, `prob_Ico` — events and the CDF `F(V) ≡ P{U < V}` of a random variable on a
  probability space, with `P{V_a ≤ U < V_b} = F(V_b) − F(V_a)`, Eqs. (3.4)–(3.9).
* `expPdf`, `expPdf_norm`, `expPdf_mean`, `expPdf_second` — the exponential distribution, with
  mean `λ` and second moment `2λ²`, Eq. (3.40).
* `gamma_integral` — the gamma function `Γ(α) ≡ ∫₀^∞ x^{α−1} e^{−x} dx`, Eq. (3.67).
* `standardize_normal`, `stdNormalCdf`, `stdNormalPdf` — the standardized variable
  `Û ≡ (U − μ)/σ` of a normal variable is standardized Gaussian, Eqs. (3.42)–(3.43); the
  standardized Gaussian CDF `Φ`, Eq. (3.45), and PDF `φ`, Eqs. (3.44) and (3.112).
* `heav`, `cdfOfMeasure`, `twoPoint`, `integral_twoPoint`, `twoPoint_cdf`, `twoPoint_cdf_cases`,
  `sure_cdf`, `die`, `die_cdf`, `doubleDelta_moments` — two-point distributions, sure
  variables, a fair die and the double-delta distribution, with Heaviside CDFs and
  delta-function PDFs, Eqs. (3.69)–(3.76).
* `E_mean_mul` — a mean is a non-random factor, `⟨⟨Q⟩R⟩ = ⟨Q⟩⟨R⟩`, Eq. (3.28).
* `stdMoment` — the standardized moments `μ̂ₙ = ⟨(u/σ)ⁿ⟩ = μₙ/σⁿ`, Eq. (3.37).
* `covMat`, `transformVec`, `covMat_transform`, `covMat_diag` — the covariance matrix `C` of a
  random vector, the covariance `AᵀCA` of `Û = AᵀU`, and uncorrelated components when `AᵀCA`
  is diagonal, Eqs. (3.113)–(3.115) and (3.121)–(3.125).
* `sample_mean_standardized` — the standardized sample mean of `N` uncorrelated samples has
  mean zero and unit variance, Eqs. (3.108)–(3.111).
* `StationaryAlg`, `stationary_deriv_uncorr`, `stationary_third` — stationary processes with a
  time derivative: `⟨uu̇⟩ = 0` and `⟨u² d³u/dt³⟩ = −2⟨uu̇ü⟩ = ⟨u̇³⟩`, Eqs. (3.145)–(3.148).
* `processCdf`, `processPdf`, `processCdfN`, `autocorrelation`, `stationary_two_times`,
  `bandEnergy`, `diffQuotient`, `velocityCdf`, `velocityPdf`, `velocityMean`, `twoPointCov`,
  `longitudinalLength`, `fourier_mode_euler`, `processMean`, `ensembleAvgN`, `timeAverage`,
  `spatialAverage` — random-process and random-field definitions, Eqs. (3.130)–(3.135), (3.142),
  (3.146)–(3.147), (3.152)–(3.155), (3.160)–(3.162), (3.172)–(3.175).
-/

noncomputable section

namespace PopeTF.Ch03

open MeasureTheory Real

/-! ### The Lorenz equations: sensitivity to initial conditions -/

/-- Eq. (3.2): the initial condition `[x(0), y(0), z(0)] = [0.1, 0.1, 0.1]`. -/
def lorenzIC : ℝ × ℝ × ℝ := (0.1, 0.1, 0.1)

/-- Eq. (3.3): the perturbed initial condition `[x(0), y(0), z(0)] = [0.100001, 0.1, 0.1]`,
which differs from that of Eq. (3.2) by `10⁻⁶` in `x(0)`. -/
def lorenzPerturbedIC : ℝ × ℝ × ℝ := (0.100001, 0.1, 0.1)

/-- Eq. (3.3): the perturbation is `10⁻⁶` in `x(0)` only. -/
theorem lorenzPerturbedIC_diff :
    lorenzPerturbedIC.1 - 0.1 = 0.000001 ∧ lorenzPerturbedIC.2.1 = 0.1 ∧
      lorenzPerturbedIC.2.2 = 0.1 := by
  norm_num [lorenzPerturbedIC]

/-! ### Events, probability and the CDF -/

section Events

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Eqs. (3.4) and (3.6)–(3.8): the CDF of a random variable `U` on a probability space,
`F(V) ≡ P{U < V}`; the event `B ≡ {U < V_b}` (3.4) has probability `p = P(B) = F(V_b)`. -/
def cdfOf (U : Ω → ℝ) (V : ℝ) : ℝ := (P {ω | U ω < V}).toReal

/-- Eqs. (3.5) and (3.9): the event `C ≡ {V_a ≤ U < V_b}` has probability `F(V_b) − F(V_a)`. -/
theorem prob_Ico (U : Ω → ℝ) (hU : Measurable U) {Va Vb : ℝ} (hab : Va ≤ Vb) :
    (P {ω | Va ≤ U ω ∧ U ω < Vb}).toReal = cdfOf P U Vb - cdfOf P U Va := by
  have hsub : {ω | U ω < Va} ⊆ {ω | U ω < Vb} := fun ω h => lt_of_lt_of_le h hab
  have hset : {ω | Va ≤ U ω ∧ U ω < Vb} = {ω | U ω < Vb} \ {ω | U ω < Va} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff, not_lt]
    exact and_comm
  have hmeas : MeasurableSet {ω | U ω < Va} := measurableSet_lt hU measurable_const
  simp only [cdfOf]
  rw [hset, measure_diff hsub hmeas.nullMeasurableSet (measure_ne_top P _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top P _)]

/-- Eq. (3.12): the CDF is nondecreasing, `F(V_a) ≤ F(V_b)` for `V_a ≤ V_b`. -/
theorem cdfOf_mono (U : Ω → ℝ) {Va Vb : ℝ} (hab : Va ≤ Vb) : cdfOf P U Va ≤ cdfOf P U Vb := by
  have hsub : {ω | U ω < Va} ⊆ {ω | U ω < Vb} := fun ω h => lt_of_lt_of_le h hab
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)

end Events

/-! ### The exponential and gamma distributions -/

/-- Eq. (3.40): the exponential PDF `f(V) = λ⁻¹ exp(−V/λ)` for `V ≥ 0` (zero for `V < 0`; we
integrate it over `V > 0`). -/
def expPdf (lam V : ℝ) : ℝ := lam⁻¹ * exp (-(lam⁻¹ * V))

/-- `∫₀^∞ e^{−V/λ} dV = λ`, from the gamma-function integral. -/
theorem integral_exp_scale (lam : ℝ) (hl : 0 < lam) :
    ∫ V in Set.Ioi 0, exp (-(lam⁻¹ * V)) = lam := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam⁻¹) one_pos (inv_pos.mpr hl)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one, one_div,
    inv_inv] at h
  exact h

/-- Eq. (3.40): the exponential PDF is normalized. -/
theorem expPdf_norm (lam : ℝ) (hl : 0 < lam) : ∫ V in Set.Ioi 0, expPdf lam V = 1 := by
  simp only [expPdf]
  rw [integral_mul_left, integral_exp_scale lam hl, inv_mul_cancel₀ hl.ne']

/-- Eq. (3.40): the exponential distribution has mean `λ`. -/
theorem expPdf_mean (lam : ℝ) (hl : 0 < lam) : ∫ V in Set.Ioi 0, V * expPdf lam V = lam := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := lam⁻¹) two_pos (inv_pos.mpr hl)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  simp only [Real.rpow_one, Real.Gamma_two, mul_one, one_div, inv_inv, Real.rpow_two] at h
  have e : (fun V => V * expPdf lam V) = fun V => lam⁻¹ * (V * exp (-(lam⁻¹ * V))) := by
    funext V
    simp only [expPdf]
    ring
  rw [e, integral_mul_left, h]
  have hl0 := hl.ne'
  field_ring

/-- Eq. (3.40): the second moment of the exponential distribution is `2λ²`, so its variance
is `λ²`. -/
theorem expPdf_second (lam : ℝ) (hl : 0 < lam) :
    ∫ V in Set.Ioi 0, V ^ 2 * expPdf lam V = 2 * lam ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := lam⁻¹) (by norm_num)
    (inv_pos.mpr hl)
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  rw [show (3 : ℝ) - 1 = 2 by norm_num, hG] at h
  simp only [Real.rpow_two, one_div, inv_inv] at h
  have h3 : lam ^ (3 : ℝ) = lam ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h
  have e : (fun V => V ^ 2 * expPdf lam V) = fun V => lam⁻¹ * (V ^ 2 * exp (-(lam⁻¹ * V))) := by
    funext V
    simp only [expPdf]
    ring
  rw [e, integral_mul_left, h]
  have hl0 := hl.ne'
  field_ring

/-- Eq. (3.67): the gamma function `Γ(α) ≡ ∫₀^∞ x^{α−1} e^{−x} dx` (for `α > 0`). -/
theorem gamma_integral (α : ℝ) (hα : 0 < α) :
    Real.Gamma α = ∫ x in Set.Ioi 0, x ^ (α - 1) * exp (-x) := by
  rw [Real.Gamma_eq_integral hα]
  congr 1
  funext x
  ring

/-! ### The normal distribution -/

/-- Eqs. (3.44) and (3.112): the standardized Gaussian PDF `φ(V) = (2π)^{−1/2} e^{−V²/2}`. -/
def stdNormalPdf (V : ℝ) : ℝ := gaussPdf V

/-- Eq. (3.45): the standardized Gaussian CDF `Φ(V) = ∫_{−∞}^V φ(V′) dV′`. -/
def stdNormalCdf (V : ℝ) : ℝ := ∫ V' in Set.Iic V, gaussPdf V'

/-- Eqs. (3.42)–(3.43): if `U` has the normal PDF `N(μ, σ²)`, the standardized variable
`Û ≡ (U − μ)/σ` has the PDF `σ f(μ + σV̂)`, which is the standardized Gaussian `N(0, 1)`. -/
theorem standardize_normal (μ σ V : ℝ) (hσ : 0 < σ) :
    σ * Prob.normalPdf μ σ (μ + σ * V) = gaussPdf V := by
  simp only [Prob.normalPdf, gaussPdf]
  have hσ0 := hσ.ne'
  have hs : sqrt (2 * π * σ ^ 2) = sqrt (2 * π) * σ := by
    rw [sqrt_mul (by positivity), sqrt_sq hσ.le]
  have hsp : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  have hsp0 := hsp.ne'
  rw [hs]
  have e : -(1 / 2) * (μ + σ * V - μ) ^ 2 / σ ^ 2 = -(1 / 2) * V ^ 2 := by field_ring
  rw [e]
  field_ring

/-! ### Distributions with atoms: Heaviside CDFs and delta-function PDFs -/

/-- The Heaviside function `H(y) = 1` for `y > 0` and `0` otherwise (Appendix C). -/
def heav (y : ℝ) : ℝ := if 0 < y then 1 else 0

/-- The CDF of a distribution `μ` of `U`: `F(V) = P{U < V} = ⟨H(V − U)⟩`. -/
def cdfOfMeasure (μ : Measure ℝ) (V : ℝ) : ℝ := ∫ u, heav (V - u) ∂μ

/-- Eq. (3.71): the distribution with PDF `f(V) = pδ(V − a) + (1 − p)δ(V − b)`. -/
def twoPoint (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

/-- Every function is integrable with respect to a Dirac measure. -/
theorem integrable_dirac' (g : ℝ → ℝ) (a : ℝ) : Integrable g (Measure.dirac a) :=
  (integrable_const (g a)).congr (ae_eq_dirac g).symm

/-- Eq. (3.71) and the sifting property: `∫ g(V) f(V) dV = p g(a) + (1 − p) g(b)`. -/
theorem integral_twoPoint (p a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) :
    ∫ u, g u ∂(twoPoint p a b) = p * g a + (1 - p) * g b := by
  have hq : 0 ≤ 1 - p := by linarith
  rw [twoPoint, integral_add_measure ((integrable_dirac' g a).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac' g b).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]

/-- Eq. (3.70): the CDF of the two-point distribution is `F(V) = pH(V − a) + (1 − p)H(V − b)`. -/
theorem twoPoint_cdf (p a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (V : ℝ) :
    cdfOfMeasure (twoPoint p a b) V = p * heav (V - a) + (1 - p) * heav (V - b) :=
  integral_twoPoint p a b hp0 hp1 (fun u => heav (V - u))

/-- Eq. (3.69): for `a < b` the CDF is `0` for `V ≤ a`, `p` for `a < V ≤ b`, and `1` for
`V > b`. -/
theorem twoPoint_cdf_cases (p a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hab : a < b) (V : ℝ) :
    cdfOfMeasure (twoPoint p a b) V = if V ≤ a then 0 else if V ≤ b then p else 1 := by
  rw [twoPoint_cdf p a b hp0 hp1, heav, heav]
  by_cases h1 : V ≤ a
  · have hA : ¬ (0 < V - a) := not_lt.mpr (by linarith)
    have hB : ¬ (0 < V - b) := not_lt.mpr (by linarith)
    rw [if_neg hA, if_neg hB, if_pos h1]
    ring
  · by_cases h2 : V ≤ b
    · have hA : 0 < V - a := by linarith [not_le.mp h1]
      have hB : ¬ (0 < V - b) := not_lt.mpr (by linarith)
      rw [if_pos hA, if_neg hB, if_neg h1, if_pos h2]
      ring
    · have hA : 0 < V - a := by linarith [not_le.mp h1]
      have hB : 0 < V - b := by linarith [not_le.mp h2]
      rw [if_pos hA, if_pos hB, if_neg h1, if_neg h2]
      ring

/-- Eqs. (3.72)–(3.73): a sure variable equal to `a` has PDF `δ(V − a)` and CDF `H(V − a)`. -/
theorem sure_cdf (a V : ℝ) : cdfOfMeasure (Measure.dirac a) V = heav (V - a) :=
  integral_dirac (fun u => heav (V - u)) a

/-- Eq. (3.75): the outcome of a fair die has PDF `f(V) = ⅙ Σₙ₌₁⁶ δ(V − n)`. -/
def die : Measure ℝ := ∑ n ∈ Finset.range 6, ENNReal.ofReal (1 / 6) • Measure.dirac ((n : ℝ) + 1)

/-- Eqs. (3.74)–(3.75): `∫ g dF = ⅙ Σₙ₌₁⁶ g(n)` (written with `n + 1`, `n = 0, …, 5`). -/
theorem integral_die (g : ℝ → ℝ) :
    ∫ u, g u ∂die = ∑ n ∈ Finset.range 6, 1 / 6 * g ((n : ℝ) + 1) := by
  rw [die, integral_finset_sum_measure (fun n _ =>
    (integrable_dirac' g _).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

/-- Eq. (3.74): the CDF of the die, `F(V) = ⅙ Σₙ₌₁⁶ H(V − n)`. -/
theorem die_cdf (V : ℝ) :
    cdfOfMeasure die V = ∑ n ∈ Finset.range 6, 1 / 6 * heav (V - ((n : ℝ) + 1)) :=
  integral_die (fun u => heav (V - u))

/-- Eq. (3.76): the double-delta-function distribution of a scalar,
`f_φ(ψ) = pδ(φ_max − ψ) + (1 − p)δ(φ_min − ψ)`, has mean `pφ_max + (1 − p)φ_min` and variance
`p(1 − p)(φ_max − φ_min)²` (the maximum possible variance). -/
theorem doubleDelta_moments (p φmin φmax : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ψ, ψ ∂(twoPoint p φmax φmin) = p * φmax + (1 - p) * φmin ∧
      ∫ ψ, (ψ - (p * φmax + (1 - p) * φmin)) ^ 2 ∂(twoPoint p φmax φmin)
        = p * (1 - p) * (φmax - φmin) ^ 2 := by
  constructor
  · exact integral_twoPoint p φmax φmin hp0 hp1 (fun ψ => ψ)
  · simp only [integral_twoPoint p φmax φmin hp0 hp1]
    ring

/-! ### Means and moments -/

section Moments

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : Expectation R)

open Expectation

/-- Eq. (3.28) (Exercise 3.1): a mean is a non-random factor, `⟨⟨Q⟩R⟩ = ⟨Q⟩⟨R⟩` and
`⟨⟨Q⟩⟨R⟩⟩ = ⟨Q⟩⟨R⟩`. -/
theorem E_mean_mul (Q S : R) :
    P.E (k (P.E Q) * S) = P.E Q * P.E S ∧ P.E (k (P.E Q) * k (P.E S)) = P.E Q * P.E S := by
  refine ⟨P.E_cst_mul _ _, ?_⟩
  rw [P.E_cst_mul, P.E_cst]

/-- Eq. (3.37): the standardized moments `μ̂ₙ = ⟨(u/σ)ⁿ⟩ = μₙ/σⁿ`. -/
def stdMoment (X : R) (n : ℕ) : ℝ := P.E (P.fl X ^ n) / P.sdev X ^ n

/-- Eq. (3.37): the second standardized moment is one (for `var X > 0`). -/
theorem stdMoment_two (X : R) (h : 0 < P.var X) : stdMoment P X 2 = 1 := by
  have hs : P.sdev X ^ 2 = P.var X := by
    rw [Expectation.sdev, sq_sqrt (P.var_nonneg X)]
  rw [stdMoment, hs, pow_two]
  exact div_self h.ne'

/-! ### Random vectors -/

/-- Covariance is additive in its first argument. -/
theorem cov_add_left (X Y Z : R) : P.cov (X + Y) Z = P.cov X Z + P.cov Y Z := by
  simp only [Expectation.cov, P.fl_add, add_mul, map_add]

/-- Covariance is homogeneous in its first argument. -/
theorem cov_cst_mul_left (c : ℝ) (X Z : R) : P.cov (k c * X) Z = c * P.cov X Z := by
  simp only [Expectation.cov, P.fl_cst_mul, mul_assoc, P.E_cst_mul]

/-- Eqs. (3.113)–(3.115): the covariance matrix `Cᵢⱼ = ⟨uᵢuⱼ⟩` of a random vector, with
fluctuation `u = U − ⟨U⟩` (3.114) about the mean `μ = ⟨U⟩` (3.113). -/
def covMat (U : Fin 3 → R) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => P.cov (U i) (U j)

/-- Eq. (3.124): the transformed random vector `Û = AᵀU`. -/
def transformVec (A : Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 3 → R) : Fin 3 → R :=
  fun i => ∑ j, k (A j i) * U j

/-- Eq. (3.125): the covariance of `Û = AᵀU` is `Ĉ = AᵀCA`. -/
theorem covMat_transform (A : Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 3 → R) :
    covMat P (transformVec A U) = A.transpose * covMat P U * A := by
  have hr : ∀ X Y Z : R, P.cov X (Y + Z) = P.cov X Y + P.cov X Z := fun X Y Z => by
    rw [P.cov_comm, cov_add_left, P.cov_comm Y, P.cov_comm Z]
  have hs : ∀ (c : ℝ) (X Y : R), P.cov X (k c * Y) = c * P.cov X Y := fun c X Y => by
    rw [P.cov_comm, cov_cst_mul_left, P.cov_comm]
  ext i j
  simp only [covMat, transformVec, Fin.sum_univ_three, cov_add_left, cov_cst_mul_left, hr, hs,
    Matrix.mul_apply, Matrix.transpose_apply]
  ring

/-- Eqs. (3.121)–(3.125): if `AᵀCA = Λ` is diagonal (with `A` orthogonal, `AᵀA = AAᵀ = I`,
Eq. (3.121)), the components of `Û = AᵀU` are uncorrelated, with variances the eigenvalues. -/
theorem covMat_diag (A : Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 3 → R) (lam : Fin 3 → ℝ)
    (hdiag : A.transpose * covMat P U * A = Matrix.diagonal lam) (i j : Fin 3) (hij : i ≠ j) :
    P.cov (transformVec A U i) (transformVec A U j) = 0 ∧
      P.cov (transformVec A U i) (transformVec A U i) = lam i := by
  have h := covMat_transform P A U
  rw [hdiag] at h
  constructor
  · have e := congrFun (congrFun h i) j
    simp only [covMat, Matrix.diagonal_apply_ne _ hij] at e
    exact e
  · have e := congrFun (congrFun h i) i
    simp only [covMat, Matrix.diagonal_apply_eq] at e
    exact e

/-- Eqs. (3.108)–(3.111): the standardized sample mean `Û = (⟨U⟩_N − ⟨U⟩)N^{1/2}/σ` of `N`
uncorrelated samples with common mean and variance `σ²` has mean zero and unit variance. -/
theorem sample_mean_standardized {N : ℕ} (hN : 0 < N) (X : Fin N → R) (μ σ2 : ℝ) (hσ : 0 < σ2)
    (hμ : ∀ n, P.E (X n) = μ) (hv : ∀ n, P.var (X n) = σ2)
    (hc : ∀ i j, i ≠ j → P.cov (X i) (X j) = 0) :
    P.E (k (-(μ * sqrt (N / σ2))) + k (sqrt (N / σ2)) * (k (N : ℝ)⁻¹ * ∑ n, X n)) = 0 ∧
      P.var (k (-(μ * sqrt (N / σ2))) + k (sqrt (N / σ2)) * (k (N : ℝ)⁻¹ * ∑ n, X n)) = 1 := by
  have hm := P.sample_mean_mean hN X μ hμ
  have hvar := P.sample_mean_var hN X σ2 hv hc
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  have hσ0 : σ2 ≠ 0 := hσ.ne'
  have hsq : sqrt (N / σ2) ^ 2 = N / σ2 := sq_sqrt (div_pos hN' hσ).le
  constructor
  · rw [P.mean_affine, hm]
    ring
  · rw [P.var_affine, hvar, hsq]
    field_ring

/-! ### Stationary random processes -/

/-- A statistically stationary random process with a time derivative: an algebra `R` of random
variables with a derivation `D = d/dt` whose expectation vanishes, `⟨dQ/dt⟩ = d⟨Q⟩/dt = 0`, for
every `Q` (Eqs. (3.146)–(3.147): the mean of the derivative is the derivative of the mean). -/
structure StationaryAlg (P : Expectation R) where
  /-- The time derivative of random variables. -/
  D : Derivation ℝ R R
  /-- Stationarity: all means are independent of time. -/
  E_D : ∀ X, P.E (D X) = 0

variable {P}

/-- Exercise 3.29 and Eq. (3.145): in a stationary process `⟨u u̇⟩ = 0`, i.e. `dR/ds = 0` at the
origin. -/
theorem stationary_deriv_uncorr (S : StationaryAlg P) (u : R) : P.E (u * S.D u) = 0 := by
  have h := S.E_D (u * u)
  rw [Derivation.leibniz, smul_eq_mul, map_add] at h
  linarith

/-- Eq. (3.148): in a stationary process `⟨u² d³u/dt³⟩ = −2⟨u u̇ ü⟩ = ⟨u̇³⟩`. -/
theorem stationary_third (S : StationaryAlg P) (u : R) :
    P.E (u * u * S.D (S.D (S.D u))) = -2 * P.E (u * S.D u * S.D (S.D u)) ∧
      P.E (u * u * S.D (S.D (S.D u))) = P.E (S.D u * S.D u * S.D u) := by
  have hD1 : S.D (u * u * S.D (S.D u))
      = u * u * S.D (S.D (S.D u)) + (u * S.D u * S.D (S.D u) + u * S.D u * S.D (S.D u)) := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hD2 : S.D (u * S.D u * S.D u)
      = S.D u * S.D u * S.D u + (u * S.D u * S.D (S.D u) + u * S.D u * S.D (S.D u)) := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have h1 := S.E_D (u * u * S.D (S.D u))
  have h2 := S.E_D (u * S.D u * S.D u)
  rw [hD1, map_add, map_add] at h1
  rw [hD2, map_add, map_add] at h2
  constructor <;> linarith

end Moments

/-! ### Random processes and random fields -/

section Fields

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Eq. (3.130): the one-time CDF of a random process, `F(V, t) ≡ P{U(t) < V}`. -/
def processCdf (U : ℝ → Ω → ℝ) (V t : ℝ) : ℝ := cdfOf P (U t) V

/-- Eq. (3.131): the one-time PDF `f(V; t) ≡ ∂F(V, t)/∂V`. -/
def processPdf (U : ℝ → Ω → ℝ) (V t : ℝ) : ℝ := deriv (fun W => processCdf P U W t) V

/-- Eq. (3.132): the `N`-time joint CDF
`F_N(V₁, t₁; …; V_N, t_N) ≡ P{U(t₁) < V₁, …, U(t_N) < V_N}`. -/
def processCdfN {N : ℕ} (U : ℝ → Ω → ℝ) (V t : Fin N → ℝ) : ℝ :=
  (P {ω | ∀ n, U (t n) ω < V n}).toReal

omit [IsProbabilityMeasure P] in
/-- Eq. (3.132): with a single time the `N`-time CDF reduces to the one-time CDF (3.130). -/
theorem processCdfN_one (U : ℝ → Ω → ℝ) (V t : Fin 1 → ℝ) :
    processCdfN P U V t = processCdf P U (V 0) (t 0) := by
  simp only [processCdfN, processCdf, cdfOf, Fin.forall_fin_one]

/-- Eq. (3.152): the one-point, one-time joint CDF of velocity,
`F(V, x, t) = P{Uᵢ(x, t) < Vᵢ, i = 1, 2, 3}`. -/
def velocityCdf (U : Vec → ℝ → Ω → Vec) (V x : Vec) (t : ℝ) : ℝ :=
  (P {ω | ∀ i, U x t ω i < V i}).toReal

/-- Eq. (3.152): the joint CDF of velocity is at most one. -/
theorem velocityCdf_le_one (U : Vec → ℝ → Ω → Vec) (V x : Vec) (t : ℝ) :
    velocityCdf P U V x t ≤ 1 := by
  rw [velocityCdf]
  have h := ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := P) (s := {ω | ∀ i, U x t ω i < V i}))
  rwa [ENNReal.one_toReal] at h

/-- Eq. (3.153): the one-point, one-time joint PDF of velocity,
`f(V; x, t) = ∂³F(V, x, t)/∂V₁∂V₂∂V₃`, the mixed derivative of the joint CDF `velocityCdf`. -/
def velocityPdf (U : Vec → ℝ → Ω → Vec) (V x : Vec) (t : ℝ) : ℝ :=
  deriv (fun a => deriv (fun b => deriv (fun c => velocityCdf P U ![a, b, c] x t) (V 2)) (V 1))
    (V 0)

/-- Eq. (3.172): the mean of a random process from its one-time PDF `f(V; t)`,
`⟨U(t)⟩ ≡ ∫ V f(V; t) dV`. -/
def processMean (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ V, V * f V t

/-- Eq. (3.174): the ensemble average of `N` realizations `U⁽ⁿ⁾(t)`,
`⟨U(t)⟩_N ≡ N⁻¹ Σₙ U⁽ⁿ⁾(t)`. -/
def ensembleAvgN {N : ℕ} (U : Fin N → ℝ → ℝ) (t : ℝ) : ℝ := (∑ n, U n t) / N

end Fields

/-- Eqs. (3.154)–(3.155): the mean velocity `⟨U(x, t)⟩ = ∫ V f(V; x, t) dV` from the one-point
PDF `f`. -/
def velocityMean (f : Vec → ℝ) : Vec := fun i => ∫ V, V i * f V

/-- Eq. (3.135): the autocorrelation function `ρ(s) ≡ R(s)/R(0)`. -/
def autocorrelation (Rf : ℝ → ℝ) (s : ℝ) : ℝ := Rf s / Rf 0

/-- Eqs. (3.134)–(3.135) and (3.145): for a stationary process
`⟨u(tₙ)u(tₘ)⟩ = R(tₙ − tₘ) = ⟨u(t)²⟩ ρ(tₙ − tₘ)`. -/
theorem stationary_two_times {R : Type*} [CommRing R] [Algebra ℝ R] (P : Expectation R)
    {u : ℝ → R} {Rf : ℝ → ℝ} (h : Stationary P u Rf) (h0 : Rf 0 ≠ 0) (tn tm : ℝ) :
    P.cov (u tm) (u tn) = Rf (tn - tm) ∧ Rf (tn - tm) = Rf 0 * autocorrelation Rf (tn - tm) := by
  constructor
  · have e := h tm (tn - tm)
    rw [show tm + (tn - tm) = tn by ring] at e
    exact e
  · rw [autocorrelation]
    field_ring

/-- Eq. (3.142): the energy `∫_{ω_a}^{ω_b} E(ω) dω` in the frequency band `[ω_a, ω_b]`. -/
def bandEnergy (E : ℝ → ℝ) (ωa ωb : ℝ) : ℝ := ∫ ω in ωa..ωb, E ω

/-- Eq. (3.142): band energies are additive over adjacent bands. -/
theorem bandEnergy_add (E : ℝ → ℝ) (ωa ωb ωc : ℝ) (h1 : IntervalIntegrable E MeasureTheory.volume ωa ωb)
    (h2 : IntervalIntegrable E MeasureTheory.volume ωb ωc) :
    bandEnergy E ωa ωb + bandEnergy E ωb ωc = bandEnergy E ωa ωc :=
  intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- Eq. (3.146): the derivative of a random process as the limit of the difference quotient
`[U(t + Δt) − U(t)]/Δt` (sample by sample). -/
def diffQuotient (U : ℝ → ℝ) (t Δt : ℝ) : ℝ := (U (t + Δt) - U t) / Δt

/-- Eqs. (3.146)–(3.147): for a differentiable sample path the difference quotient tends to
`dU/dt`. -/
theorem diffQuotient_tendsto {U : ℝ → ℝ} {U' t : ℝ} (h : HasDerivAt U U' t) :
    Filter.Tendsto (diffQuotient U t) (nhdsWithin 0 {0}ᶜ) (nhds U') := by
  have := h.tendsto_slope_zero
  refine this.congr fun Δt => ?_
  simp only [diffQuotient, smul_eq_mul]
  ring

/-- Eqs. (3.160)–(3.161): the two-point autocovariance `Rᵢⱼ(r, x, t) ≡ ⟨uᵢ(x, t)uⱼ(x + r, t)⟩`
of a random velocity field. -/
def twoPointCov {R : Type*} [CommRing R] [Algebra ℝ R] (P : Expectation R) (u : Vec → Fin 3 → R)
    (i j : Fin 3) (r x : Vec) : ℝ :=
  P.cov (u x i) (u (x + r) j)

/-- Eq. (3.161): the longitudinal integral lengthscale `L₁₁ = R₁₁(0)⁻¹ ∫₀^∞ R₁₁(e₁r) dr`. -/
def longitudinalLength (R11 : ℝ → ℝ) : ℝ := (∫ r in Set.Ioi 0, R11 r) / R11 0

/-- Eq. (3.162): the Fourier mode `e^{iκ·x} = cos(κ · x) + i sin(κ · x)`. -/
theorem fourier_mode_euler (θ : ℝ) :
    Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Eq. (3.173): the time average `⟨U⟩_T ≡ T⁻¹ ∫_t^{t+T} U(t′) dt′`. -/
def timeAverage (U : ℝ → ℝ) (t T : ℝ) : ℝ := (∫ s in t..(t + T), U s) / T

/-- Eq. (3.173): the time average of a constant signal is that constant. -/
theorem timeAverage_const (c t T : ℝ) (hT : T ≠ 0) : timeAverage (fun _ => c) t T = c := by
  rw [timeAverage, intervalIntegral.integral_const, smul_eq_mul]
  field_ring

/-- Eq. (3.175): the spatial average over a box of side `L`,
`⟨U⟩_L ≡ L⁻³ ∫₀^L ∫₀^L ∫₀^L U dx₁ dx₂ dx₃`. -/
def spatialAverage (U : ℝ → ℝ → ℝ → ℝ) (L : ℝ) : ℝ :=
  (∫ x1 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, ∫ x3 in (0 : ℝ)..L, U x1 x2 x3) / L ^ 3

/-- Eq. (3.175): the spatial average of a uniform field is its value. -/
theorem spatialAverage_const (c L : ℝ) (hL : L ≠ 0) : spatialAverage (fun _ _ _ => c) L = c := by
  simp only [spatialAverage, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_ring

end PopeTF.Ch03
