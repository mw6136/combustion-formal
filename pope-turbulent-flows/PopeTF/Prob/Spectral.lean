import PopeTF.Appendix.Analysis

/-!
# Spectral representations (Pope, Sections 3.6–3.7, Appendices D–F)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Three spectral tools for random processes and fields: Fourier series of a periodic process
(Appendix E), the discrete Fourier transform (Appendix F), and Fourier-transform pairs
(Appendix D, Eqs. (3.140)–(3.141), (3.163)–(3.165)), for which the inversion theorem from
Mathlib is applied to autocovariances and spectra in one and three dimensions.

## Main results

* `freq` — the frequencies `ωₙ = 2πn/T`, Eqs. (E.4)–(E.5), (E.38).
* `fseries` — a (finite) Fourier series `u(t) = Σₙ cₙe^{iωₙt}`, Eq. (E.9).
* `fseries_coeff` — the coefficients of a Fourier series are recovered by projection onto the
  modes, Eqs. (E.16)–(E.18).
* `mean_fseries` — the mean of a Fourier series with random coefficients,
  `⟨u(t)⟩ = Σₙ⟨cₙ⟩e^{iωₙt}`, Eq. (E.21).
* `autocov_of_uncorrelated` — if the coefficients are uncorrelated, `⟨cₙcₘ*⟩ = δₙₘĚₙ`, the
  autocovariance is independent of `t` and is the Fourier series of the spectrum,
  Eqs. (E.23), (E.25)–(E.27).
* `hasDerivAt_fseries`, `autocov_second_deriv` — the derivative process and the relation
  `R₁(s) = −R″(s)`, Eqs. (E.41)–(E.47) with `k = 1`, and Eq. (3.149).
* `dft`, `dft_inversion` — the discrete Fourier transform, Eqs. (F.4), (F.20), and its
  inversion, Eqs. (F.6)–(F.9), (F.21).
* `alias_freq`, `alias_freq_abs`, `alias_mode` — aliasing of the frequencies:
  `ωₖ₊ₘN = ωₖ + 2mω_max` with `|ωₖ₊ₘN| ≥ ω_max` for `m ≠ 0`, and the modes `k + mN` and `k`
  coincide at the sampling times, Eqs. (F.11)–(F.14).
* `spectrum_inversion`, `spectrumTensor_inversion` — an autocovariance and its spectrum (in
  three dimensions, the two-point correlation and the velocity-spectrum tensor) form a
  Fourier-transform pair, Eqs. (D.1)–(D.2), (3.140)–(3.141), (E.31)–(E.32), (3.163)–(3.165).
* `fourierInv_zero`, `fourier_zero` — the values at the origin, Eqs. (3.143), (3.165),
  (D.21)–(D.22), (E.30).

## Implementation notes

Mathlib's Fourier transform is `𝓕f(ν) = ∫ f(t)e^{−2πiνt} dt`; Pope's
`F{f}(ω) = (1/2π)∫ f(t)e^{−iωt} dt` is `(1/2π)𝓕f(ω/2π)`, so the statements of this file differ
from the book's only by this change of frequency variable.
-/

noncomputable section

namespace PopeTF.Prob

open MeasureTheory Real

/-! ### Fourier series of periodic processes (Appendix E) -/

/-- The discrete frequencies `ωₙ = 2πn/T`, Eq. (E.4). -/
def freq (T : ℝ) (n : ℤ) : ℝ := 2 * π * n / T

/-- Eq. (E.5): `ω₋ₙ = −ωₙ`. -/
theorem freq_neg (T : ℝ) (n : ℤ) : freq T (-n) = -freq T n := by
  simp only [freq, Int.cast_neg]
  ring

/-- Eq. (E.38): adjacent frequencies are separated by `Δω = 2π/T`. -/
theorem freq_succ_sub (T : ℝ) (n : ℤ) : freq T (n + 1) - freq T n = 2 * π / T := by
  simp only [freq, Int.cast_add, Int.cast_one]
  ring

/-- A Fourier series with finitely many modes `n ∈ S`, `u(t) = Σₙ cₙe^{iωₙt}`, Eq. (E.9). -/
def fseries (T : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * Complex.exp (Complex.I * freq T n * t)

/-- Eqs. (E.16)–(E.18): the Fourier coefficients are the projections onto the modes,
`F_{ωₘ}{u} = (1/T)∫₀ᵀ u(t)e^{−iωₘt} dt = cₘ` (and `0` if the mode `m` is absent). -/
theorem fseries_coeff (T : ℝ) (hT : 0 < T) (S : Finset ℤ) (c : ℤ → ℂ) (m : ℤ) :
    1 / (T : ℂ) * ∫ t in (0 : ℝ)..T,
        fseries T S c t * Complex.exp (-(Complex.I * freq T m * t))
      = if m ∈ S then c m else 0 := by
  have hterm : ∀ n : ℤ, 1 / (T : ℂ) * ∫ t in (0 : ℝ)..T,
      c n * Complex.exp (Complex.I * freq T n * t) * Complex.exp (-(Complex.I * freq T m * t))
        = c n * (if n = m then 1 else 0) := by
    intro n
    have e : ∀ t : ℝ, c n * Complex.exp (Complex.I * freq T n * t)
        * Complex.exp (-(Complex.I * freq T m * t))
        = c n * Complex.exp (2 * π * Complex.I * ((n - m : ℤ) : ℂ) / T * t) := by
      intro t
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [freq]
      push_cast
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (T : ℂ)) (c n),
      mul_assoc, PopeTF.Appendix.fourier_mode_average T hT n m]
  have hc : ∀ n ∈ S, IntervalIntegrable (fun t : ℝ => c n * Complex.exp (Complex.I * freq T n * t)
      * Complex.exp (-(Complex.I * freq T m * t))) volume 0 T := by
    intro n _
    exact (by fun_prop : Continuous fun t : ℝ => c n * Complex.exp (Complex.I * freq T n * t)
      * Complex.exp (-(Complex.I * freq T m * t))).intervalIntegrable _ _
  simp only [fseries, Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum hc, Finset.mul_sum,
    Finset.sum_congr rfl (fun n _ => hterm n)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

/-- Eq. (E.21): the mean of a Fourier series whose coefficients `cₙ` are random (each
integrable for the measure `P` of the ensemble) is `⟨u(t)⟩ = Σₙ⟨cₙ⟩e^{iωₙt}`. -/
theorem mean_fseries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ) (S : Finset ℤ)
    (c : Ω → ℤ → ℂ) (hc : ∀ n ∈ S, Integrable (fun ω => c ω n) P) (t : ℝ) :
    ∫ ω, fseries T S (c ω) t ∂P
      = ∑ n ∈ S, (∫ ω, c ω n ∂P) * Complex.exp (Complex.I * freq T n * t) := by
  simp only [fseries]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl (fun n _ => integral_mul_right _ _)
  · intro n hn
    exact (hc n hn).mul_const _

/-- Eqs. (E.23), (E.25)–(E.27): if the Fourier coefficients are uncorrelated,
`⟨cₙcₘ*⟩ = δₙₘĚₙ` (which the book derives for a stationary process), then the autocovariance
`⟨u(t)u*(t + s)⟩ = Σₙₘ⟨cₙcₘ*⟩e^{iωₙt}e^{−iωₘ(t+s)}` equals `Σₙ Ěₙe^{−iωₙs}`: it does not depend
on `t`, and it is the Fourier series of the spectrum `Ěₙ = ⟨cₙcₙ*⟩` (Eqs. (E.26)–(E.27)). Here
`M n m` stands for `⟨cₙcₘ*⟩`. -/
theorem autocov_of_uncorrelated (T : ℝ) (S : Finset ℤ) (M : ℤ → ℤ → ℂ) (Ec : ℤ → ℂ)
    (hM : ∀ n m, M n m = if n = m then Ec n else 0) (t s : ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, M n m * (Complex.exp (Complex.I * freq T n * t)
        * Complex.exp (-(Complex.I * freq T m * (t + s))))
      = ∑ n ∈ S, Ec n * Complex.exp (-(Complex.I * freq T n * s)) := by
  refine Finset.sum_congr rfl (fun n hn => ?_)
  simp only [hM, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos hn, ← Complex.exp_add]
  congr 2
  ring

/-- The derivative of a single Fourier mode: `d/dt e^{kt} = ke^{kt}`. -/
theorem hasDerivAt_mode (k : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (k * y)) (k * Complex.exp (k * t)) t := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    have h := (hasDerivAt_id t).ofReal_comp
    simpa using h
  have h2 := (h1.const_mul k).cexp
  refine h2.congr_deriv ?_
  ring

/-- Eqs. (E.41)–(E.42) with `k = 1`: the derivative of the Fourier series is
`du/dt = Σₙ iωₙcₙe^{iωₙt}`. -/
theorem hasDerivAt_fseries (T : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (fseries T S c)
      (∑ n ∈ S, Complex.I * freq T n * c n * Complex.exp (Complex.I * freq T n * t)) t := by
  have h : ∀ n ∈ S, HasDerivAt (fun y : ℝ => c n * Complex.exp (Complex.I * freq T n * y))
      (Complex.I * freq T n * c n * Complex.exp (Complex.I * freq T n * t)) t := by
    intro n _
    have h1 := (hasDerivAt_mode (Complex.I * freq T n) t).const_mul (c n)
    refine h1.congr_deriv ?_
    ring
  exact HasDerivAt.sum h

/-- Eqs. (E.43)–(E.47) with `k = 1`, and Eq. (3.149): for `R(s) = Σₙ Ěₙe^{−iωₙs}`, the first
derivative is `Σₙ(−iωₙ)Ěₙe^{−iωₙs}` and the second derivative is `−Σₙ ωₙ²Ěₙe^{−iωₙs}`, which is
`−R₁(s)` where `R₁` is the autocovariance of `du/dt` (whose spectrum is `ωₙ²Ěₙ`). -/
theorem autocov_second_deriv (T : ℝ) (S : Finset ℤ) (Ec : ℤ → ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ n ∈ S, Ec n * Complex.exp (-(Complex.I * freq T n) * s))
      (∑ n ∈ S, -(Complex.I * freq T n) * Ec n * Complex.exp (-(Complex.I * freq T n) * s)) s ∧
    HasDerivAt
      (fun s : ℝ => ∑ n ∈ S, -(Complex.I * freq T n) * Ec n
        * Complex.exp (-(Complex.I * freq T n) * s))
      (-∑ n ∈ S, (freq T n : ℂ) ^ 2 * Ec n * Complex.exp (-(Complex.I * freq T n) * s)) s := by
  constructor
  · have h : ∀ n ∈ S, HasDerivAt (fun s : ℝ => Ec n * Complex.exp (-(Complex.I * freq T n) * s))
        (-(Complex.I * freq T n) * Ec n * Complex.exp (-(Complex.I * freq T n) * s)) s := by
      intro n _
      have h1 := (hasDerivAt_mode (-(Complex.I * freq T n)) s).const_mul (Ec n)
      refine h1.congr_deriv ?_
      ring
    exact HasDerivAt.sum h
  · have h : ∀ n ∈ S, HasDerivAt
        (fun s : ℝ => -(Complex.I * freq T n) * Ec n * Complex.exp (-(Complex.I * freq T n) * s))
        (-((freq T n : ℂ) ^ 2 * Ec n * Complex.exp (-(Complex.I * freq T n) * s))) s := by
      intro n _
      have h1 := (hasDerivAt_mode (-(Complex.I * freq T n)) s).const_mul
        (-(Complex.I * freq T n) * Ec n)
      refine h1.congr_deriv ?_
      linear_combination
        ((freq T n : ℂ) ^ 2 * Ec n * Complex.exp (-(Complex.I * freq T n) * s)) * Complex.I_mul_I
    have hs := HasDerivAt.sum h
    rw [Finset.sum_neg_distrib] at hs
    exact hs

/-! ### The discrete Fourier transform (Appendix F) -/

/-- The discrete Fourier transform of `N` samples `uⱼ`, Eq. (F.4): `c̃ₖ = (1/N)Σⱼ uⱼe^{−2πijk/N}`,
indexed (as in Eq. (F.20)) by `k = 0, …, N − 1`; Pope's alternative coefficients (F.20) are
`c̄ₖ = N c̃ₖ`. -/
def dft (N : ℕ) (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  1 / (N : ℂ) * ∑ j ∈ Finset.range N, u j * Complex.exp (-(2 * π * Complex.I * j * k / N))

/-- Eqs. (F.6)–(F.9) and (F.21): the inverse discrete Fourier transform recovers the samples,
`uⱼ = Σₖ c̃ₖe^{2πijk/N}` for `0 ≤ j < N`, by the orthogonality relation (F.7)–(F.8). -/
theorem dft_inversion (N : ℕ) (hN : 0 < N) (u : ℕ → ℂ) (j : ℕ) (hj : j < N) :
    ∑ k ∈ Finset.range N, dft N u k * Complex.exp (2 * π * Complex.I * j * k / N) = u j := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have horth : ∀ j' ∈ Finset.range N, ∑ k ∈ Finset.range N,
      Complex.exp (-(2 * π * Complex.I * j' * k / N)) * Complex.exp (2 * π * Complex.I * j * k / N)
        = if j' = j then (N : ℂ) else 0 := by
    intro j' hj'
    have e : ∀ k : ℕ, Complex.exp (-(2 * π * Complex.I * j' * k / N))
        * Complex.exp (2 * π * Complex.I * j * k / N)
        = Complex.exp (2 * π * Complex.I * (((j : ℤ) - j' : ℤ) : ℂ) / N) ^ k := by
      intro k
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    rw [PopeTF.Appendix.dft_orthogonality N hN]
    have hj'' : j' < N := Finset.mem_range.mp hj'
    by_cases h : j' = j
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro hd
      apply h
      obtain ⟨c, hc⟩ := hd
      have hj1 : (j : ℤ) < N := by exact_mod_cast hj
      have hj2 : (j' : ℤ) < N := by exact_mod_cast hj''
      have hj3 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
      have hj4 : (0 : ℤ) ≤ j' := Nat.cast_nonneg j'
      have hN1 : (0 : ℤ) < N := by exact_mod_cast hN
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hN1.le
          linarith
        · exact hc0
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hN1.le
          linarith
      rw [hc0, mul_zero] at hc
      omega
  simp only [dft, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ j' ∈ Finset.range N, ∑ k ∈ Finset.range N,
      1 / (N : ℂ) * (u j' * Complex.exp (-(2 * π * Complex.I * j' * k / N)))
        * Complex.exp (2 * π * Complex.I * j * k / N)
        = 1 / (N : ℂ) * u j' * (if j' = j then (N : ℂ) else 0) := by
    intro j' hj'
    rw [← horth j' hj', Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [Finset.sum_congr rfl e2]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) j, if_pos (Finset.mem_range.mpr hj), one_div,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]

/-- Eqs. (F.11)–(F.12): with `N` samples on `[0, T)`, the frequency of mode `k + mN` is
`ωₖ + 2mω_max`, where `ω_max = πN/T` is the highest represented frequency. -/
theorem alias_freq (T : ℝ) (N : ℕ) (k m : ℤ) :
    freq T (k + m * N) = freq T k + 2 * m * (π * N / T) := by
  simp only [freq]
  push_cast
  ring

/-- Eq. (F.13): for `−(N/2 − 1) ≤ k ≤ N/2` and `m ≠ 0` the mode `k + mN` lies outside the
represented range, `|ωₖ₊ₘN| ≥ ω_max = πN/T`. -/
theorem alias_freq_abs (T : ℝ) (hT : 0 < T) (N : ℕ) (k m : ℤ)
    (hk1 : -((N : ℝ) / 2 - 1) ≤ k) (hk2 : (k : ℝ) ≤ N / 2) (hm : m ≠ 0) :
    π * N / T ≤ |freq T (k + m * N)| := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hkm : (N : ℝ) / 2 ≤ |(k : ℝ) + m * N| := by
    rcases lt_or_gt_of_ne hm with h | h
    · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have h2 : (m : ℝ) * N ≤ -N := by nlinarith
      have h3 : (k : ℝ) + m * N ≤ 0 := by linarith
      rw [abs_of_nonpos h3]
      linarith
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have h2 : (N : ℝ) ≤ m * N := by nlinarith
      have h3 : 0 ≤ (k : ℝ) + m * N := by linarith
      rw [abs_of_nonneg h3]
      linarith
  have hc : (0 : ℝ) < 2 * π / T := div_pos (by positivity) hT
  have hf : freq T (k + m * N) = 2 * π / T * ((k : ℝ) + m * N) := by
    simp only [freq]
    push_cast
    ring
  rw [hf, abs_mul, abs_of_pos hc]
  calc π * N / T = 2 * π / T * (N / 2) := by ring
    _ ≤ 2 * π / T * |(k : ℝ) + m * N| := mul_le_mul_of_nonneg_left hkm hc.le

/-- Eq. (F.14): at the sampling times `tⱼ = jT/N` the modes `k + mN` and `k` coincide,
`e^{iωₖ₊ₘN tⱼ} = e^{iωₖtⱼ}`, so they cannot be distinguished (aliasing). -/
theorem alias_mode (T : ℝ) (hT : T ≠ 0) (N : ℕ) (hN : N ≠ 0) (k m : ℤ) (j : ℕ) :
    Complex.exp (Complex.I * freq T (k + m * N) * ((j * T / N : ℝ) : ℂ))
      = Complex.exp (Complex.I * freq T k * ((j * T / N : ℝ) : ℂ)) := by
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have e : Complex.I * (freq T (k + m * N) : ℂ) * ((j * T / N : ℝ) : ℂ)
      = Complex.I * (freq T k : ℂ) * ((j * T / N : ℝ) : ℂ)
        + ((m * j : ℤ) : ℂ) * (2 * π * Complex.I) := by
    simp only [freq]
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Fourier-transform pairs (Appendix D; Sections 3.6–3.7) -/

open scoped FourierTransform

/-- Eqs. (D.1)–(D.2), (3.140)–(3.141) and (E.31)–(E.32): an autocovariance `R(s)` and its
spectrum form a Fourier-transform pair. If `R` is continuous and integrable and its transform
`𝓕R` (the spectrum, up to the normalization explained in the module docstring) is integrable,
then the inverse transform of the spectrum is `R`. The variable (lag `s` or separation `r`)
ranges over a finite-dimensional inner product space, e.g. `EuclideanSpace ℝ (Fin 1)` for
processes and `EuclideanSpace ℝ (Fin 3)` for fields. -/
theorem spectrum_inversion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (R : V → ℂ) (hc : Continuous R)
    (hi : Integrable R) (hE : Integrable (𝓕 R)) : 𝓕⁻ (𝓕 R) = R :=
  hc.fourier_inversion hi hE

/-- Eqs. (3.163)–(3.165): in three dimensions, the velocity-spectrum tensor `Φᵢⱼ(κ)` is the
Fourier transform of the two-point correlation `Rᵢⱼ(r)`, and `Rᵢⱼ` is recovered from `Φᵢⱼ` by the
inverse transform (for a continuous, integrable correlation with integrable spectrum). -/
theorem spectrumTensor_inversion (Rij : EuclideanSpace ℝ (Fin 3) → ℂ) (hc : Continuous Rij)
    (hi : Integrable Rij) (hE : Integrable (𝓕 Rij)) : 𝓕⁻ (𝓕 Rij) = Rij :=
  hc.fourier_inversion hi hE

/-- Eqs. (3.143), (3.165), (D.21) and (E.30): the inverse transform at the origin is the
integral of the spectrum, `R(0) = ∫ Φ(κ) dκ` (so `½Rᵢᵢ(0) = ½⟨uᵢuᵢ⟩` is the integral of
`½Φᵢᵢ`, Eq. (3.167)). -/
theorem fourierInv_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (g : V → ℂ) :
    𝓕⁻ g 0 = ∫ w, g w := by
  simp [Real.fourierIntegralInv_eq]

/-- Eq. (D.22): the transform at zero frequency is the integral, `𝓕f(0) = ∫ f(t) dt`
(Pope's `∫ f dt = 2πg(0)`). -/
theorem fourier_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f : V → ℂ) :
    𝓕 f 0 = ∫ v, f v := by
  simp [Real.fourierIntegral_eq]

end PopeTF.Prob
