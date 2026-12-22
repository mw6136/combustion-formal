import PopeTF.Ch03.Processes

/-!
# Delta functions, Fourier transforms, spectra, characteristic functions (Pope, Appendices C–G, I)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Results on the Dirac delta function (Appendix C), Fourier transforms (Appendix D), Fourier series
(Appendix E), the discrete Fourier transform (Appendix F), power spectra and structure functions
(Appendix G), and characteristic functions (Appendix I). The Dirac delta is represented by the
Dirac measure (its defining sifting property is then a theorem), and Fourier transforms by
explicit integrals.

## Main results

* `dirac_sift`, `dirac_sift_vec` — Eqs. (C.10)–(C.12), (C.38)–(C.39): the sifting property
  `∫ g(x)δ(x − a)dx = g(a)`, in one and in three dimensions.
* `delta_sequence_norm` — Eqs. (C.4)–(C.5): the Gaussian delta sequence is normalized.
* `heaviside_scaling` — Exercise C.2, Eq. (C.35): `H((x − a)/b)` is `H(x − a)` for `b > 0` and
  `1 − H(x − a)` for `b < 0` (away from `x = a`).
* `fourier_dirac` — Eqs. (D.10)–(D.11): the Fourier transform of `δ(t − a)` is `e^{−iωa}/(2π)`.
* `cosine_transform_exp` — Eq. (D.8) and Table D.1: twice the Fourier transform of `e^{−|t|/τ}`
  is `2τ/(π(1 + ω²τ²))`.
* `fourier_mode_average` — Eqs. (E.6)–(E.8): the Fourier modes are orthonormal on `[0, T]`.
* `nyquist_mode` — Exercise F.1, Eqs. (F.18)–(F.19): at the sampling times `tⱼ = jT/N` the
  Nyquist mode has `cos(ω_max tⱼ) = (−1)ʲ` and `sin(ω_max tⱼ) = 0`.
* `dft_orthogonality` — Eqs. (F.7)–(F.8): `Σₖ₌₀^{N−1} e^{2πijk/N}` is `N` if `j/N` is an integer
  and `0` otherwise.
* `structure_function_spectrum` — Eq. (G.4): `D(s) = 2[R(0) − R(s)] = 2∫(1 − cos ωs)E dω`.
* `charfun_affine`, `charfun_independent_sum` — Eqs. (I.8)–(I.10): `Ψ̂(s) = e^{ias}Ψ(bs)` for
  `Û = a + bU`, and the characteristic function of a sum of independent random variables is the
  product of their characteristic functions.
* `clt_limit` — Exercise I.3, Eqs. (I.19)–(I.22): `(1 − s²/(2N))^N → e^{−s²/2}`, the central
  limit theorem.
* `charfun_linear_transform` — Eqs. (I.26)–(I.27): `Ψ̂(s) = e^{iAᵀs}Ψ(Bᵀs)` for `Û = A + BU`.
* `charfun_independent_prod`, `charfun_standard_normal_vec` — Eqs. (I.28)–(I.29): the
  characteristic function of independent random variables is the product of theirs, and that of
  `D` independent standardized normal random variables is `e^{−sᵀs/2}`.
* `linear_transform_mean`, `linear_transform_covariance` — Eqs. (I.30)–(I.31): `Û = A + BU` has
  mean `A` and covariance `C = BBᵀ` when `U` is standardized and uncorrelated.
* `joint_normal_charfun`, `joint_normal_quadratic` — Eqs. (I.31)–(I.32): the joint-normal
  characteristic function `Ψ̂(s) = exp(iAᵀs − ½sᵀCs)`, and the identity `|Bᵀs|² = sᵀ(BBᵀ)s`
  behind its exponent.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory

/-! ### Appendix C: the Dirac delta function -/

/-- Eqs. (C.10)–(C.12): the sifting property `∫ g(x)δ(x − a)dx = g(a)`. -/
theorem dirac_sift (g : ℝ → ℝ) (a : ℝ) : ∫ x, g x ∂(Measure.dirac a) = g a :=
  integral_dirac g a

/-- Eqs. (C.38)–(C.39): the three-dimensional delta function sifts `g(y)`. -/
theorem dirac_sift_vec (g : Vec → ℝ) (y : Vec) : ∫ x, g x ∂(Measure.dirac y) = g y :=
  integral_dirac g y

/-- Eqs. (C.4)–(C.5): the Gaussian delta sequence `Dₙ(x) = n(2π)^{−1/2}exp(−½x²n²)` has unit
integral for every `n > 0`. -/
theorem delta_sequence_norm (n : ℝ) (hn : 0 < n) :
    ∫ x, n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2) = 1 := by
  have hn0 := hn.ne'
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hs0 := hs.ne'
  have hsq : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  rw [integral_mul_left, integral_gaussian]
  have e : π / (n ^ 2 / 2) = (Real.sqrt (2 * π) / n) ^ 2 := by
    rw [div_pow, hsq]
    field_ring
  rw [e, Real.sqrt_sq (by positivity)]
  field_ring

/-- Exercise C.2, Eq. (C.35): `H((x − a)/b) = H(x − a)` for `b > 0`, and `= 1 − H(x − a)` for
`b < 0` (away from `x = a`), with `H(y) = 1` for `y > 0` and `0` otherwise. -/
theorem heaviside_scaling (x a b : ℝ) (hx : x ≠ a) :
    (0 < b → (if 0 < (x - a) / b then (1 : ℝ) else 0) = if 0 < x - a then 1 else 0) ∧
      (b < 0 → (if 0 < (x - a) / b then (1 : ℝ) else 0) = 1 - if 0 < x - a then 1 else 0) := by
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
  constructor
  · intro hb
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg (not_lt.mpr (div_neg_of_neg_of_pos h hb).le), if_neg (not_lt.mpr h.le)]
    · rw [if_pos (div_pos h hb), if_pos h]
  · intro hb
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos (div_pos_of_neg_of_neg h hb), if_neg (not_lt.mpr h.le), sub_zero]
    · rw [if_neg (not_lt.mpr (div_neg_of_pos_of_neg h hb).le), if_pos h, sub_self]

/-! ### Appendix D: Fourier transforms -/

/-- Eqs. (D.10)–(D.11): `F{δ(t − a)} = (1/2π)∫e^{−iωt}δ(t − a)dt = e^{−iωa}/(2π)`. -/
theorem fourier_dirac (ω a : ℝ) :
    1 / (2 * π : ℂ) * ∫ t, Complex.exp (-(Complex.I * ω * t)) ∂(Measure.dirac a)
      = Complex.exp (-(Complex.I * ω * a)) / (2 * π) := by
  rw [integral_dirac]
  ring

/-- Eq. (D.8) and Table D.1: twice the Fourier transform of `e^{−|t|/τ}`,
`ḡ(ω) = (2/π)∫₀^∞ e^{−t/τ}cos(ωt)dt = 2τ/(π(1 + ω²τ²))` (Table D.1 with `b = 1/τ` gives
`g = τ/(π(1 + ω²τ²))`). -/
theorem cosine_transform_exp (τ ω : ℝ) (hτ : 0 < τ) :
    2 / π * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / τ) * s) * Real.cos (ω * s)
      = 2 * τ / (π * (1 + ω ^ 2 * τ ^ 2)) := by
  rw [PopeTF.Ch03.integral_exp_cos τ ω hτ]
  have hπ := Real.pi_pos.ne'
  have h1 : 1 + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
  field_ring

/-! ### Appendix E: Fourier series -/

/-- Eqs. (E.6)–(E.8): the Fourier modes `e^{iωₙt}` (`ωₙ = 2πn/T`) are orthonormal over the
period: `⟨e^{iωₙt}e^{−iωₘt}⟩_T = (1/T)∫₀ᵀe^{2πi(n−m)t/T}dt = δₙₘ`. -/
theorem fourier_mode_average (T : ℝ) (hT : 0 < T) (n m : ℤ) :
    1 / (T : ℂ) * ∫ t in (0 : ℝ)..T,
        Complex.exp (2 * π * Complex.I * ((n - m : ℤ) : ℂ) / T * t)
      = if n = m then 1 else 0 := by
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    field_simp
  · have hc : 2 * π * Complex.I * ((n - m : ℤ) : ℂ) / T ≠ 0 := by
      have h1 : ((n - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
      have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact div_ne_zero (mul_ne_zero h2 h1) hT0
    rw [integral_exp_mul_complex hc]
    have e1 : 2 * π * Complex.I * ((n - m : ℤ) : ℂ) / T * T
        = ((n - m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      field_ring
    rw [e1, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div, mul_zero]

/-! ### Appendix F: the discrete Fourier transform -/

/-- `cos(nπ) = (−1)ⁿ` for natural `n` (used for the Nyquist mode). -/
theorem cos_nat_mul_pi (n : ℕ) : Real.cos (n * π) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add_pi, ih, pow_succ]
    ring

/-- Exercise F.1, Eqs. (F.18)–(F.19): at the sampling times `tⱼ = jT/N`, the Nyquist mode
`ω_max = πN/T` has `cos(ω_max tⱼ) = (−1)ʲ` and `sin(ω_max tⱼ) = 0`. -/
theorem nyquist_mode (T : ℝ) (N j : ℕ) (hT : T ≠ 0) (hN : (N : ℝ) ≠ 0) :
    Real.cos (π * N / T * (j * T / N)) = (-1) ^ j ∧ Real.sin (π * N / T * (j * T / N)) = 0 := by
  have e : π * N / T * (j * T / N) = j * π := by field_ring
  rw [e]
  exact ⟨cos_nat_mul_pi j, Real.sin_nat_mul_pi j⟩

/-- Eqs. (F.7)–(F.8): `Σₖ₌₀^{N−1} e^{2πijk/N} = N` if `j/N` is an integer and `0` otherwise
(so that `I_{j,N} = (1/N)Σₖe^{2πijk/N}` is the indicator of `N ∣ j`). -/
theorem dft_orthogonality (N : ℕ) (hN : 0 < N) (j : ℤ) :
    ∑ k ∈ Finset.range N, Complex.exp (2 * π * Complex.I * j / N) ^ k
      = if (N : ℤ) ∣ j then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpow : Complex.exp (2 * π * Complex.I * j / N) ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have e : (N : ℂ) * (2 * π * Complex.I * j / N) = j * (2 * π * Complex.I) := by field_ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I j
  split_ifs with hdiv
  · obtain ⟨m, hm⟩ := hdiv
    have h1 : Complex.exp (2 * π * Complex.I * j / N) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      rw [hm]
      push_cast
      field_ring
    simp [h1]
  · have h1 : Complex.exp (2 * π * Complex.I * j / N) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      apply hdiv
      refine ⟨m, ?_⟩
      rw [div_eq_iff hN'] at hm
      have h2 : (2 * π * Complex.I) * ((j : ℂ) - N * m) = 0 := by linear_combination hm
      have h3 : (j : ℂ) - N * m = 0 := (mul_eq_zero.mp h2).resolve_left hpi
      have h4 : (j : ℂ) = ((N * m : ℤ) : ℂ) := by
        push_cast
        linear_combination h3
      exact_mod_cast h4
    rw [geom_sum_eq h1, hpow, sub_self, zero_div]

/-! ### Appendix G: power spectra and structure functions -/

/-- Eq. (G.4) (and Eq. (6.212) for `D₁₁` and `E₁₁`): with `R(s) = ∫₀^∞ E(ω)cos(ωs)dω`, the
structure function is
`D(s) = 2[R(0) − R(s)] = 2∫₀^∞[1 − cos(ωs)]E(ω)dω`. -/
theorem structure_function_spectrum (E : ℝ → ℝ) (s : ℝ)
    (hE : IntegrableOn E (Set.Ioi 0))
    (hEc : IntegrableOn (fun ω => Real.cos (ω * s) * E ω) (Set.Ioi 0)) :
    2 * ((∫ ω in Set.Ioi 0, Real.cos (ω * 0) * E ω) - ∫ ω in Set.Ioi 0, Real.cos (ω * s) * E ω)
      = 2 * ∫ ω in Set.Ioi 0, (1 - Real.cos (ω * s)) * E ω := by
  simp only [mul_zero, Real.cos_zero, one_mul]
  rw [← integral_sub hE hEc]
  congr 1
  congr 1
  funext ω
  ring

/-! ### Appendix I: characteristic functions -/

/-- Eqs. (I.8)–(I.9): for `Û = a + bU`, `Ψ̂(s) = e^{ias}Ψ(bs)`. -/
theorem charfun_affine (μ : Measure ℝ) (a b s : ℝ) :
    ∫ x, Complex.exp (Complex.I * s * ((a + b * x : ℝ) : ℂ)) ∂μ
      = Complex.exp (Complex.I * a * s) * ∫ x, Complex.exp (Complex.I * ((b * s : ℝ) : ℂ) * x) ∂μ := by
  rw [← integral_mul_left]
  congr 1
  funext x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Eq. (I.10): the characteristic function of the sum of independent random variables (joint
law `μ ⊗ ν`) is the product of their characteristic functions. -/
theorem charfun_independent_sum (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] (s : ℝ) :
    ∫ z, Complex.exp (Complex.I * s * ((z.1 + z.2 : ℝ) : ℂ)) ∂(μ.prod ν)
      = (∫ x, Complex.exp (Complex.I * s * x) ∂μ) * ∫ y, Complex.exp (Complex.I * s * y) ∂ν := by
  rw [← integral_prod_mul]
  congr 1
  funext z
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exercise I.3, Eqs. (I.19)–(I.22): to leading order the characteristic function of the
standardized sum of `N` independent standardized variables is `(1 − s²/(2N))^N`, which tends to
the Gaussian characteristic function `e^{−s²/2}` (the central limit theorem). -/
theorem clt_limit (s : ℝ) :
    Filter.Tendsto (fun N : ℕ => (1 + (-(s ^ 2 / 2)) / N) ^ N) Filter.atTop
      (nhds (Real.exp (-(s ^ 2 / 2)))) :=
  tendsto_one_plus_div_pow_exp _

/-- Eqs. (I.26)–(I.27): for the linear transformation `Û = A + BU` (I.26) of a random vector `U`
with distribution `μ`, the characteristic function of `Û` is
`Ψ̂(s) = ⟨e^{iÛⱼsⱼ}⟩ = e^{iAⱼsⱼ}⟨e^{iBⱼₖUₖsⱼ}⟩ = e^{iAᵀs}Ψ(Bᵀs)`, with `(Bᵀs)ₖ = Bⱼₖsⱼ`. -/
theorem charfun_linear_transform {D : ℕ} (μ : Measure (Fin D → ℝ)) (A : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ) (s : Fin D → ℝ) :
    ∫ V, Complex.exp (Complex.I * ((∑ j, (A j + ∑ k, B j k * V k) * s j : ℝ) : ℂ)) ∂μ
      = Complex.exp (Complex.I * ((∑ j, A j * s j : ℝ) : ℂ))
        * ∫ V, Complex.exp (Complex.I * ((∑ k, V k * ∑ j, B j k * s j : ℝ) : ℂ)) ∂μ := by
  have key : ∀ V : Fin D → ℝ, ∑ j, (A j + ∑ k, B j k * V k) * s j
      = ∑ j, A j * s j + ∑ k, V k * ∑ j, B j k * s j := by
    intro V
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← integral_mul_left]
  congr 1
  funext V
  rw [key V, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Eq. (I.28): if the `D` random variables are mutually independent, with PDFs `fⱼ` (so that
their joint PDF is `∏ⱼ fⱼ(Vⱼ)`), the characteristic function is the product of theirs:
`Ψ(s) = ⟨∏ⱼ e^{iUⱼsⱼ}⟩ = ∏ⱼ ⟨e^{iUⱼsⱼ}⟩` (no summation over `j`). -/
theorem charfun_independent_prod {D : ℕ} (f : Fin D → ℝ → ℝ) (s : Fin D → ℝ) :
    ∫ V : Fin D → ℝ, (∏ j, (f j (V j) : ℂ))
        * Complex.exp (Complex.I * ((∑ j, V j * s j : ℝ) : ℂ))
      = ∏ j, ∫ x : ℝ, (f j x : ℂ) * Complex.exp (Complex.I * ((x * s j : ℝ) : ℂ)) := by
  have e : ∀ V : Fin D → ℝ,
      (∏ j, (f j (V j) : ℂ)) * Complex.exp (Complex.I * ((∑ j, V j * s j : ℝ) : ℂ))
        = ∏ j, ((f j (V j) : ℂ) * Complex.exp (Complex.I * ((V j * s j : ℝ) : ℂ))) := by
    intro V
    rw [Finset.prod_mul_distrib, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp_rw [e]
  exact integral_fintype_prod_eq_prod (Fin D)
    (fun j (x : ℝ) => (f j x : ℂ) * Complex.exp (Complex.I * ((x * s j : ℝ) : ℂ)))

/-- Eq. (I.29), from Eqs. (I.12) and (I.28): `D` independent standardized normal random
variables, each with a PDF `f` whose characteristic function is `e^{−t²/2}`, have the joint
characteristic function `Ψ(s) = e^{−sⱼsⱼ/2} = e^{−sᵀs/2}`. -/
theorem charfun_standard_normal_vec {D : ℕ} (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, ∫ x : ℝ, (f x : ℂ) * Complex.exp (Complex.I * ((x * t : ℝ) : ℂ))
      = Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)))
    (s : Fin D → ℝ) :
    ∫ V : Fin D → ℝ, (∏ j, (f (V j) : ℂ))
        * Complex.exp (Complex.I * ((∑ j, V j * s j : ℝ) : ℂ))
      = Complex.exp (-(((∑ j, s j ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [charfun_independent_prod (fun _ => f) s]
  simp only [hf]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, Finset.sum_div]

/-- Eq. (I.30): if the components of `U` (distribution `μ`) have zero mean, then `Û = A + BU`
has mean `⟨Ûⱼ⟩ = Aⱼ + Bⱼₖ⟨Uₖ⟩ = Aⱼ`. -/
theorem linear_transform_mean {D : ℕ} (μ : Measure (Fin D → ℝ)) [IsProbabilityMeasure μ]
    (A : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℝ) (hint : ∀ k, Integrable (fun V => V k) μ)
    (hmean : ∀ k, ∫ V, V k ∂μ = 0) (j : Fin D) :
    ∫ V, (A j + ∑ k, B j k * V k) ∂μ = A j := by
  have hI : ∀ k ∈ Finset.univ, Integrable (fun V : Fin D → ℝ => B j k * V k) μ :=
    fun k _ => (hint k).const_mul (B j k)
  rw [integral_add (integrable_const _) (integrable_finset_sum _ hI), integral_finset_sum _ hI]
  simp [integral_mul_left, hmean]

/-- Eq. (I.31): if the components of `U` are standardized and uncorrelated, `⟨UₖUₘ⟩ = δₖₘ`, then
the covariance of `Û = A + BU` is `Cⱼₗ = ⟨(Ûⱼ − Aⱼ)(Ûₗ − Aₗ)⟩ = BⱼₖBₗₘ⟨UₖUₘ⟩ = BⱼₖBₗₖ`, that is,
`C = BBᵀ`. -/
theorem linear_transform_covariance {D : ℕ} (μ : Measure (Fin D → ℝ))
    (B : Matrix (Fin D) (Fin D) ℝ) (hint : ∀ k m, Integrable (fun V => V k * V m) μ)
    (hcov : ∀ k m, ∫ V, V k * V m ∂μ = if k = m then 1 else 0) (j l : Fin D) :
    ∫ V, (∑ k, B j k * V k) * (∑ m, B l m * V m) ∂μ = (B * B.transpose) j l := by
  have e : ∀ V : Fin D → ℝ, (∑ k, B j k * V k) * (∑ m, B l m * V m)
      = ∑ k, ∑ m, B j k * B l m * (V k * V m) := by
    intro V
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hk : ∀ k, ∫ V, ∑ m, B j k * B l m * (V k * V m) ∂μ = B j k * B l k := by
    intro k
    rw [integral_finset_sum _ fun m _ => (hint k m).const_mul _]
    simp only [integral_mul_left, hcov, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [e]
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun m _ => (hint k m).const_mul _]
  simp only [hk, Matrix.mul_apply, Matrix.transpose_apply]

/-- Eqs. (I.31)–(I.32), the algebra behind them: for `Û = A + BU` (I.26) with `U` standardized
jointly normal, the exponent of the characteristic function is `−½|Bᵀs|² = −½sᵀCs` with
covariance `C = BBᵀ`, since `|Bᵀs|² = Σₖ(Bⱼₖsⱼ)² = sⱼ(BⱼₖBₗₖ)sₗ` (here for `D = 3`; the general
statement is `joint_normal_charfun`). -/
theorem joint_normal_quadratic (B : Ten) (s : Vec) :
    ∑ k, (∑ j, B j k * s j) ^ 2 = ∑ j, ∑ l, s j * (∑ k, B j k * B l k) * s l := by
  simp only [Fin.sum_univ_three]
  ring

/-- Eq. (I.32), from Eqs. (I.27), (I.29) and (I.31): if `U` has the standardized joint-normal
characteristic function `Ψ(t) = e^{−tᵀt/2}`, then `Û = A + BU` has the characteristic function
`Ψ̂(s) = exp(iAⱼsⱼ − ½Cⱼₖsⱼsₖ) = exp(iAᵀs − ½sᵀCs)` with `C = BBᵀ`. -/
theorem joint_normal_charfun {D : ℕ} (μ : Measure (Fin D → ℝ)) (A : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ)
    (hΨ : ∀ t : Fin D → ℝ, ∫ V, Complex.exp (Complex.I * ((∑ k, V k * t k : ℝ) : ℂ)) ∂μ
      = Complex.exp (-(((∑ k, t k ^ 2) / 2 : ℝ) : ℂ))) (s : Fin D → ℝ) :
    ∫ V, Complex.exp (Complex.I * ((∑ j, (A j + ∑ k, B j k * V k) * s j : ℝ) : ℂ)) ∂μ
      = Complex.exp (Complex.I * ((∑ j, A j * s j : ℝ) : ℂ)
          - ((1 / 2 * ∑ j, ∑ l, (B * B.transpose) j l * s j * s l : ℝ) : ℂ)) := by
  have h1 : ∀ k, (∑ j, B j k * s j) ^ 2 = ∑ j, ∑ l, B j k * B l k * s j * s l := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∑ j, ∑ l, (B * B.transpose) j l * s j * s l
      = ∑ k, ∑ j, ∑ l, B j k * B l k * s j * s l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc ∑ j, ∑ l, ∑ k, B j k * B l k * s j * s l
        = ∑ j, ∑ k, ∑ l, B j k * B l k * s j * s l :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ l, B j k * B l k * s j * s l := Finset.sum_comm
  have hq : (∑ k, (∑ j, B j k * s j) ^ 2) / 2
      = 1 / 2 * ∑ j, ∑ l, (B * B.transpose) j l * s j * s l := by
    simp only [h1, h2]
    ring
  have hΨ' := hΨ (fun k => ∑ j, B j k * s j)
  simp only at hΨ'
  rw [charfun_linear_transform, hΨ', ← Complex.exp_add, hq, sub_eq_add_neg]

end PopeTF.Appendix
