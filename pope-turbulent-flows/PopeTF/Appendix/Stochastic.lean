import PopeTF.Appendix.Diffusion
import PopeTF.Appendix.DeltaFourier
import PopeTF.Prob.Spectral
import PopeTF.Ch03.Distributions

/-!
# Fourier series, spectra, characteristic functions, and diffusion processes (Pope, Appendices D–J)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Definitions and identities for periodic processes and their Fourier series (Appendix E), sampling
and the discrete Fourier transform (Appendix F), autocovariances, spectra and power laws
(Appendix G), the fine-grained PDF (Appendix H), characteristic functions (Appendix I), Gaussian
kernels (Appendix D), and diffusion processes (Appendix J).

## Main results

Appendix E (periodic processes):

* `IsTPeriodic`, `timeAvg`, `timeAvg_fluct` — Eqs. (E.1)–(E.3): periodic continuation, the time
  average over the period, and the zero time average of the fluctuation.
* `mode_pair`, `mode_pair_real`, `fourier_sin_cos` — Eqs. (E.10)–(E.12): pairs of modes `±n` as
  cosines and sines, `2[aₙcos θ − bₙsin θ]` for a real process.
* `mode_modulus`, `amplitude_phase` — Eqs. (E.13)–(E.15): the amplitude
  `|cₙ| = (aₙ² + bₙ²)^{1/2}` and the phase `θₙ = tan⁻¹(bₙ/aₙ)`.
* `dirac_spectral_rep` — Eqs. (E.19)–(E.20): the spectral representation
  `u(t) = ∫ z(ω)e^{iωt} dω` with `z(ω) = Σₙ cₙδ(ω − ωₙ)`.
* `oneSided`, `discrete_cosine_autocov` — Eqs. (E.28)–(E.29): the frequency spectrum
  `E(ω) = 2Ě(ω)`, and the autocovariance of a discrete spectrum as a cosine series.
* `coefficient_moments`, `coefficient_moments_cross` — Eqs. (E.36)–(E.37): `⟨aₙ²⟩ = ⟨bₙ²⟩` and
  `⟨aₙbₙ⟩ = 0`, and `⟨aₙaₘ⟩ = ⟨aₙbₘ⟩ = ⟨bₙbₘ⟩ = 0` for `m ≠ ±n`.

Appendix F:

* `sampleStep`, `sampleTime`, `samples`, `dftFreq` — Eqs. (F.1)–(F.3), (F.5): the sampling
  interval `Δt = T/N`, the sampling times and samples, and the frequencies `ωₖ = 2πk/T`.
* `dft_conj_symm` — Eq. (F.17): for real samples the discrete Fourier coefficients have
  conjugate symmetry.

Appendix G:

* `autocov`, `cosPairSpectrum`, `cosPairAutocov` — Eqs. (G.1)–(G.3): the autocovariance `R(s)`
  and its cosine-transform pair with the spectrum `E(ω)`.
* `IsSpectrumPowerLaw`, `IsStructurePowerLaw` — Eqs. (G.5)–(G.6), (G.22)–(G.24): a power-law
  spectrum `E(ω) ≈ C₁ω^{−p}` and a power-law structure function `D(s) ≈ C₂sᵠ`.
* `derivative_spectrum_integrable` — Eq. (G.12): `∫ ω^{2n}E(ω) dω` converges at large `ω` if and
  only if `p > 2n + 1`.
* `gamma_identities` — Eqs. (G.27)–(G.29): `Γ(1 + ν) = νΓ(ν)`, the reflection formula, and the
  duplication formula.

Appendix H:

* `fineGrained` — Eq. (H.1): the fine-grained PDF `f′(V; x, t) = δ(U(x, t) − V)`, as the Dirac
  measure at `U(x, t)`.

Appendix I:

* `charFunV`, `charFunV_zero` — Eqs. (I.1)–(I.2), (I.5), (I.25): the characteristic function
  `Ψ(s) ≡ ⟨e^{iU·s}⟩` of a random vector, and `Ψ(0) = 1`.

Appendices D and J (Gaussian kernels and diffusion processes):

* `nd`, `nd_conv` — Exercise D.2, Eq. (D.24): `N(0, v₁) ∗ N(0, v₂) = N(0, v₁ + v₂)`.
* `IsMarkovChain`, `wiener_chapman_kolmogorov` — Eqs. (J.1)–(J.3): the Markov property, and the
  Chapman–Kolmogorov equation for the Wiener process.
* `increment`, `increment_telescope`, `increment_reexpress` — Eqs. (J.4)–(J.6): the increment
  `Δₕ U(t) ≡ U(t + h) − U(t)` and the sum of increments over a partition.
* `IsContinuousPath`, `kmCoeff`, `gaussian_km` — Eqs. (J.9)–(J.13): continuity of sample paths
  and the infinitesimal parameters `Bₙ`; for normal increments `B₁ = a`, `B₂ = b²`, and
  `B₃ = B₄ = 0`.
* `IsDeterministicDiffusion`, `IsFokkerPlanck`, `fokkerPlanck_initial` — Eqs. (J.14)–(J.18):
  a deterministic process as a degenerate diffusion, the Fokker–Planck equation, and its
  initial condition.
* `euler_increment` — Eqs. (J.25)–(J.30): the discretized stochastic differential equation
  `ΔU = a h + b ΔW`, with `ΔU` of mean `ah` and variance `b²h`.
* `ito_square_discrete`, `littleO_def` — Eqs. (J.32)–(J.34): `Δq = 2UΔU + (ΔU)²` for `q = U²`,
  and the definition of `o(h)`.
* `IsOU`, `ou_autocov` — Eqs. (J.38)–(J.39), (J.42)–(J.45): the Ornstein–Uhlenbeck (OU) process,
  and its autocovariance `R(s) = σ²e^{−|s|/T}`.
* `diffusion_tensor` — Eqs. (J.54)–(J.59): the diffusion tensor `Bᵢⱼ = bᵢₖbⱼₖ`.
* `markov_conditional` — Eqs. (J.60)–(J.62): `∫ f₃|₁₂ (f₁₂/f₁) dV₂ = f₃|₁`, hence Eq. (J.2),
  which holds for any process.
* `wiener_approx_variance`, `quadratic_variation` — Eqs. (J.63)–(J.64): `⟨W̃(nh)²⟩ = nh`, and the
  sum of `M` squared increments has mean `Mh = T` and variance `2Mh² = 2hT`.
* `ou_charfun_exponent` — Eqs. (J.67)–(J.70): the characteristic function of the OU process.
* `speed` — Eqs. (J.71)–(J.72): the speed `q = (UᵢUᵢ)^{1/2}` of a vector process.
* `maxwell_norm` — Eq. (J.74): the Maxwell distribution is normalized.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix E: Fourier series of a periodic process -/

/-- Eq. (E.1): the process is continued periodically, `U(t + NT) = U(t)` for every integer `N`. -/
def IsTPeriodic (U : ℝ → ℝ) (T : ℝ) : Prop := ∀ (t : ℝ) (N : ℤ), U (t + N * T) = U t

/-- Eq. (E.2): the time average over the period, `⟨U⟩_T ≡ (1/T)∫₀ᵀ U(t) dt`. -/
def timeAvg (T : ℝ) (U : ℝ → ℝ) : ℝ := 1 / T * ∫ t in (0 : ℝ)..T, U t

/-- Eq. (E.3): the fluctuation `u(t) = U(t) − ⟨U⟩_T` has zero time average. -/
theorem timeAvg_fluct (T : ℝ) (hT : T ≠ 0) (U : ℝ → ℝ) (hU : IntervalIntegrable U volume 0 T) :
    timeAvg T (fun t => U t - timeAvg T U) = 0 := by
  simp only [timeAvg]
  rw [intervalIntegral.integral_sub hU intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  field_ring

/-- Eq. (E.10): a pair of modes `±n` with coefficients `cₙ`, `c₋ₙ` combines into cosines and sines,
`cₙe^{iθ} + c₋ₙe^{−iθ} = (cₙ + c₋ₙ)cos θ + i(cₙ − c₋ₙ)sin θ`. -/
theorem mode_pair (cp cm : ℂ) (θ : ℝ) :
    cp * Complex.exp (Complex.I * θ) + cm * Complex.exp (-(Complex.I * θ))
      = (cp + cm) * Real.cos θ + Complex.I * (cp - cm) * Real.sin θ := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Eqs. (E.11)–(E.12): for a real process the coefficients have conjugate symmetry
`c₋ₙ = cₙ*` (`aₙ = a₋ₙ`, `bₙ = −b₋ₙ`), and the pair of modes is `2[aₙcos θ − bₙsin θ]`. -/
theorem mode_pair_real (a b θ : ℝ) :
    (a + b * Complex.I) * Complex.exp (Complex.I * θ)
        + starRingEnd ℂ (a + b * Complex.I) * Complex.exp (-(Complex.I * θ))
      = ((2 * (a * Real.cos θ - b * Real.sin θ) : ℝ) : ℂ) := by
  rw [mode_pair]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination (2 * (b : ℂ) * Complex.sin θ) * Complex.I_sq

/-- Eqs. (E.10)–(E.12): summing the mode pairs `n = 1, …, N` (with `c₀ = 0`) of a real process,
`Σₙ (cₙe^{iωₙt} + c₋ₙe^{−iωₙt}) = 2Σₙ[aₙcos(ωₙt) − bₙsin(ωₙt)]`. -/
theorem fourier_sin_cos (N : ℕ) (a b ω : ℕ → ℝ) (t : ℝ) :
    ∑ n ∈ Finset.range N, ((a n + b n * Complex.I) * Complex.exp (Complex.I * (ω n * t : ℝ))
        + starRingEnd ℂ (a n + b n * Complex.I) * Complex.exp (-(Complex.I * (ω n * t : ℝ))))
      = ((2 * ∑ n ∈ Finset.range N, (a n * Real.cos (ω n * t) - b n * Real.sin (ω n * t)) : ℝ)
          : ℂ) := by
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := mode_pair_real (a n) (b n) (ω n * t)
  push_cast at h
  rw [h]

/-- Eq. (E.14): the modulus of the Fourier coefficient `cₙ = aₙ + ibₙ` is
`|cₙ| = (cₙcₙ*)^{1/2} = (aₙ² + bₙ²)^{1/2}`. -/
theorem mode_modulus (a b : ℝ) :
    (a + b * Complex.I) * starRingEnd ℂ (a + b * Complex.I) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ∧
      Complex.abs (a + b * Complex.I) = Real.sqrt (a ^ 2 + b ^ 2) := by
  constructor
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
  · rw [Complex.abs_apply, Complex.normSq_add_mul_I]

/-- Eqs. (E.13)–(E.15): for `aₙ > 0`, `2[aₙcos θ − bₙsin θ] = 2|cₙ|cos(θ + θₙ)` with the amplitude
`|cₙ| = (aₙ² + bₙ²)^{1/2}` and the phase `θₙ = tan⁻¹(bₙ/aₙ)`. -/
theorem amplitude_phase (a b θ : ℝ) (ha : 0 < a) :
    2 * (a * Real.cos θ - b * Real.sin θ)
      = 2 * Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (θ + Real.arctan (b / a)) := by
  have ha0 := ha.ne'
  have hs : Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_ring,
      Real.sqrt_div' _ (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs0 := hpos.ne'
  rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hs]
  field_ring

/-- Eqs. (E.19)–(E.20): the spectral representation `u(t) = ∫ z(ω)e^{iωt} dω` with
`z(ω) = Σₙ cₙδ(ω − ωₙ)`: integrating `e^{iωt}` against the Dirac measures at the frequencies
`ωₙ = 2πn/T` recovers the Fourier series. -/
theorem dirac_spectral_rep (T : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    ∑ n ∈ S, c n * ∫ ω, Complex.exp (Complex.I * ω * t) ∂(Measure.dirac (PopeTF.Prob.freq T n))
      = ∑ n ∈ S, c n * Complex.exp (Complex.I * PopeTF.Prob.freq T n * t) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_dirac]

/-- Eq. (E.28): the frequency spectrum is twice the two-sided spectrum, `E(ω) = 2Ě(ω)` for
`ω ≥ 0`. -/
def oneSided (Ec : ℝ → ℝ) (ω : ℝ) : ℝ := 2 * Ec ω

/-- Eq. (E.29): for a discrete, even two-sided spectrum (`Ě₋ₙ = Ěₙ`, `Ě₀ = 0`) the
autocovariance `R(s) = Σₙ Ěₙe^{iωₙs}` (summed over `±n`) is the cosine series
`Σₙ₌₁ E(ωₙ)cos(ωₙs)` with `E = 2Ě`. -/
theorem discrete_cosine_autocov (N : ℕ) (Ec ω : ℕ → ℝ) (s : ℝ) :
    ∑ n ∈ Finset.range N, ((Ec n : ℂ) * Complex.exp (Complex.I * (ω n * s : ℝ))
        + (Ec n : ℂ) * Complex.exp (-(Complex.I * (ω n * s : ℝ))))
      = ((∑ n ∈ Finset.range N, 2 * Ec n * Real.cos (ω n * s) : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := mode_pair (Ec n) (Ec n) (ω n * s)
  push_cast at h
  rw [h]
  ring

/-- Eq. (E.36): if `⟨cₙcₘ⟩ = 0` (for `n + m ≠ 0`), then with `cₙ = aₙ + ibₙ` (taking `m = n`)
`⟨cₙ²⟩ = ⟨aₙ²⟩ − ⟨bₙ²⟩ + 2i⟨aₙbₙ⟩ = 0`, so `⟨aₙ²⟩ = ⟨bₙ²⟩` and `⟨aₙbₙ⟩ = 0`. The case `m ≠ ±n`
is `coefficient_moments_cross`. -/
theorem coefficient_moments (aa bb ab : ℝ)
    (h : ((aa - bb : ℝ) : ℂ) + 2 * (ab : ℂ) * Complex.I = 0) :
    aa = bb ∧ ab = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  constructor <;> linarith

/-- Eq. (E.37): for `m ≠ ±n`, applying `⟨cₙcₘ⟩ = 0` (for `n + m ≠ 0`) to `m` and to `−m`
(`c₋ₘ = cₘ*`) gives `⟨cₙcₘ⟩ = (⟨aₙaₘ⟩ − ⟨bₙbₘ⟩) + i(⟨aₙbₘ⟩ + ⟨bₙaₘ⟩) = 0` and
`⟨cₙcₘ*⟩ = (⟨aₙaₘ⟩ + ⟨bₙbₘ⟩) + i(⟨bₙaₘ⟩ − ⟨aₙbₘ⟩) = 0` (`aa`, `bb`, `ab`, `ba` stand for
`⟨aₙaₘ⟩`, `⟨bₙbₘ⟩`, `⟨aₙbₘ⟩`, `⟨bₙaₘ⟩`), hence `⟨aₙaₘ⟩ = ⟨aₙbₘ⟩ = ⟨bₙbₘ⟩ = ⟨bₙaₘ⟩ = 0`. Pope's
condition `n ≠ m` is read as `n ≠ ±m`: for `m = −n`, `a₋ₙ = aₙ` gives `⟨aₙa₋ₙ⟩ = ⟨aₙ²⟩`. -/
theorem coefficient_moments_cross (aa bb ab ba : ℝ)
    (h1 : ((aa - bb : ℝ) : ℂ) + ((ab + ba : ℝ) : ℂ) * Complex.I = 0)
    (h2 : ((aa + bb : ℝ) : ℂ) + ((ba - ab : ℝ) : ℂ) * Complex.I = 0) :
    aa = 0 ∧ bb = 0 ∧ ab = 0 ∧ ba = 0 := by
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp at r1 i1 r2 i2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Appendix F: sampling and the discrete Fourier transform -/

/-- Eq. (F.1): the sampling interval `Δt ≡ T/N`. -/
def sampleStep (T : ℝ) (N : ℕ) : ℝ := T / N

/-- Eq. (F.2): the sampling times `tⱼ ≡ jΔt`. -/
def sampleTime (T : ℝ) (N j : ℕ) : ℝ := j * sampleStep T N

/-- Eq. (F.3): the samples `uⱼ ≡ u(tⱼ)`. -/
def samples (u : ℝ → ℂ) (T : ℝ) (N : ℕ) (j : ℕ) : ℂ := u (sampleTime T N j)

/-- Eq. (F.5): the frequencies `ωₖ = 2πk/T` of the discrete Fourier modes. -/
def dftFreq (T : ℝ) (k : ℤ) : ℝ := 2 * π * k / T

/-- Eq. (F.17): for real samples the discrete Fourier coefficients have conjugate symmetry,
`c̃ₖ = c̃*₋ₖ`, i.e. `c̃ₖ* = (1/N)Σⱼuⱼe^{+2πijk/N}`. -/
theorem dft_conj_symm (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    starRingEnd ℂ (PopeTF.Prob.dft N (fun j => (u j : ℂ)) k)
      = 1 / (N : ℂ) * ∑ j ∈ Finset.range N,
          (u j : ℂ) * Complex.exp (2 * π * Complex.I * j * k / N) := by
  simp only [PopeTF.Prob.dft, map_mul, map_sum, map_div₀, map_one, map_natCast,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  ring

/-! ### Appendix G: autocovariances, spectra and power laws -/

/-- Eq. (G.1): the autocovariance `R(s) ≡ ⟨u(t)u(t + s)⟩` of a stationary process, as a
function of the joint second moments `M(t, t′) = ⟨u(t)u(t′)⟩`. -/
def autocov (M : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := M t (t + s)

/-- Eq. (G.2): `R(s) = ∫₀^∞ E(ω)cos(ωs) dω`. -/
def cosPairAutocov (E : ℝ → ℝ) (s : ℝ) : ℝ := ∫ ω in Set.Ioi (0 : ℝ), E ω * Real.cos (ω * s)

/-- Eq. (G.3): `E(ω) = (2/π)∫₀^∞ R(s)cos(ωs) ds`. -/
def cosPairSpectrum (R : ℝ → ℝ) (ω : ℝ) : ℝ :=
  2 / π * ∫ s in Set.Ioi (0 : ℝ), R s * Real.cos (ω * s)

/-- Eqs. (G.5), (G.23): a power-law spectrum `E(ω) ≈ C₁ω^{−p}` for large `ω` (with `p = 1 + q`,
Eq. (G.22)). -/
def IsSpectrumPowerLaw (E : ℝ → ℝ) (C1 p : ℝ) : Prop :=
  Tendsto (fun ω => E ω / ω ^ (-p)) atTop (𝓝 C1)

/-- Eqs. (G.6), (G.24): a power-law structure function `D(s) ≈ C₂sᵠ` for small `s`. -/
def IsStructurePowerLaw (D : ℝ → ℝ) (C2 q : ℝ) : Prop :=
  Tendsto (fun s => D s / s ^ q) (𝓝[>] 0) (𝓝 C2)

/-- Eq. (G.12): with a power-law tail `E(ω) ∝ ω^{−p}`, the integral `∫ ω^{2n}E(ω) dω` giving
`⟨(u⁽ⁿ⁾)²⟩` (Eq. (G.11)) converges at large `ω` if and only if `p > 2n + 1`. -/
theorem derivative_spectrum_integrable (n : ℕ) (p : ℝ) :
    IntegrableOn (fun ω : ℝ => ω ^ ((2 * n : ℝ) - p)) (Set.Ioi 1) ↔ 2 * n + 1 < p := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- Eqs. (G.27)–(G.29): properties of the Gamma function: `Γ(1 + ν) = νΓ(ν)`,
`Γ(ν)Γ(1 − ν) = π/sin(πν)`, and the duplication formula
`Γ(ν)Γ(ν + ½) = (2π)^{1/2}2^{(1/2 − 2ν)}Γ(2ν)`. -/
theorem gamma_identities (ν : ℝ) (hν : ν ≠ 0) :
    Real.Gamma (1 + ν) = ν * Real.Gamma ν ∧
      Real.Gamma ν * Real.Gamma (1 - ν) = π / Real.sin (π * ν) ∧
      Real.Gamma ν * Real.Gamma (ν + 1 / 2)
        = Real.sqrt (2 * π) * (2 : ℝ) ^ (1 / 2 - 2 * ν) * Real.Gamma (2 * ν) := by
  refine ⟨?_, Real.Gamma_mul_Gamma_one_sub ν, ?_⟩
  · rw [add_comm]
    exact Real.Gamma_add_one hν
  · rw [Real.Gamma_mul_Gamma_add_half]
    have h2 : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π :=
      Real.sqrt_mul (by norm_num) π
    have h3 : (2 : ℝ) ^ (1 - 2 * ν) = Real.sqrt 2 * (2 : ℝ) ^ (1 / 2 - 2 * ν) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [h2, h3]
    ring

/-! ### Appendices H and I: fine-grained PDF and characteristic functions -/

/-- Eq. (H.1): the fine-grained PDF `f′(V; x, t) = δ(U(x, t) − V)`, represented as the Dirac
measure at the sample value `U(x, t)` (its integral against a test function `Q(V)` is
`Q(U(x, t))`). -/
def fineGrained (U : Vec) : Measure Vec := Measure.dirac U

theorem fineGrained_sift (U : Vec) (Q : Vec → ℝ) : ∫ V, Q V ∂(fineGrained U) = Q U :=
  integral_dirac Q U

/-- Eqs. (I.1)–(I.2) and (I.25): the characteristic function `Ψ(s) ≡ ⟨e^{iU·s}⟩` of a random
vector with distribution `μ` (in one dimension, `⟨e^{iUs}⟩ = ∫ f(V)e^{iVs} dV`). -/
def charFunV {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : Fin n → ℝ) : ℂ :=
  ∫ V, Complex.exp (Complex.I * ∑ j, (V j * s j : ℝ)) ∂μ

/-- Eq. (I.5): `Ψ(0) = 1`. -/
theorem charFunV_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    charFunV μ 0 = 1 := by
  simp [charFunV]

/-! ### Gaussian kernels -/

/-- The normal density `N(x; 0, v) = (2πv)^{−1/2}e^{−x²/(2v)}`. -/
def nd (v x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (2 * v)) / Real.sqrt (2 * π * v)

/-- Exercise D.2, Eq. (D.24): the convolution of the normal densities `N(t; 0, v₁)` and
`N(t; 0, v₂)` is `N(t; 0, v₁ + v₂)`. -/
theorem nd_conv (v1 v2 : ℝ) (h1 : 0 < v1) (h2 : 0 < v2) (t : ℝ) :
    ∫ s, nd v1 (t - s) * nd v2 s = nd (v1 + v2) t := by
  have hv : 0 < v1 + v2 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  have hv' := hv.ne'
  have hp := Real.pi_pos
  have e : (fun s => nd v1 (t - s) * nd v2 s)
      = fun s => Real.exp (-(t ^ 2) / (2 * (v1 + v2)))
          / (Real.sqrt (2 * π * v1) * Real.sqrt (2 * π * v2))
          * Real.exp (-(1 / (2 * (v1 * v2 / (v1 + v2)))) * (s - t * v2 / (v1 + v2)) ^ 2) := by
    funext s
    simp only [nd]
    have hexp : Real.exp (-((t - s) ^ 2) / (2 * v1)) * Real.exp (-(s ^ 2) / (2 * v2))
        = Real.exp (-(t ^ 2) / (2 * (v1 + v2)))
          * Real.exp (-(1 / (2 * (v1 * v2 / (v1 + v2)))) * (s - t * v2 / (v1 + v2)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [div_mul_div_comm, hexp]
    ring
  rw [e, integral_mul_left]
  have h3 := integral_sub_right_eq_self (μ := volume)
    (fun s => Real.exp (-(1 / (2 * (v1 * v2 / (v1 + v2)))) * s ^ 2)) (t * v2 / (v1 + v2))
  simp only at h3
  rw [h3, integral_gaussian]
  have hsq : π / (1 / (2 * (v1 * v2 / (v1 + v2)))) = 2 * π * (v1 * v2 / (v1 + v2)) := by
    field_ring
  rw [hsq]
  have key : Real.sqrt (2 * π * (v1 * v2 / (v1 + v2))) * Real.sqrt (2 * π * (v1 + v2))
      = Real.sqrt (2 * π * v1) * Real.sqrt (2 * π * v2) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π * (v1 * v2 / (v1 + v2)) by positivity),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π * v1 by positivity)]
    congr 1
    field_simp
    ring
  simp only [nd]
  have hA : 0 < Real.sqrt (2 * π * v1) := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < Real.sqrt (2 * π * v2) := Real.sqrt_pos.mpr (by positivity)
  have hC : 0 < Real.sqrt (2 * π * (v1 + v2)) := Real.sqrt_pos.mpr (by positivity)
  generalize Real.sqrt (2 * π * (v1 * v2 / (v1 + v2))) = W at key ⊢
  generalize Real.sqrt (2 * π * v1) = A at key hA ⊢
  generalize Real.sqrt (2 * π * v2) = B at key hB ⊢
  generalize Real.sqrt (2 * π * (v1 + v2)) = Cc at key hC ⊢
  generalize Real.exp (-(t ^ 2) / (2 * (v1 + v2))) = X
  have hA0 := hA.ne'
  have hB0 := hB.ne'
  have hC0 := hC.ne'
  field_simp
  linear_combination X * key

/-! ### Appendix J: diffusion processes -/

/-- Eq. (J.1): the Markov property — the conditional PDF of `U(t_N)` given the whole past depends
only on the most recent value (`fpast` is the PDF conditioned on all earlier values, `f1` the
one-step transition PDF). -/
def IsMarkovChain {N : ℕ} (fpast : ℝ → (Fin (N + 1) → ℝ) → ℝ) (f1 : ℝ → ℝ → ℝ) : Prop :=
  ∀ V past, fpast V past = f1 V (past (Fin.last N))

/-- Eqs. (J.2)–(J.3): the Chapman–Kolmogorov equation
`f₁(V₃; t₃|V₁, t₁) = ∫ f₁(V₃; t₃|V₂, t₂)f₁(V₂; t₂|V₁, t₁) dV₂` for the Wiener process, whose
transition PDF is `N(V; V′, t − t′)`. -/
theorem wiener_chapman_kolmogorov (t1 t2 t3 V1 V3 : ℝ) (h12 : t1 < t2) (h23 : t2 < t3) :
    ∫ V2, nd (t3 - t2) (V3 - V2) * nd (t2 - t1) (V2 - V1) = nd (t3 - t1) (V3 - V1) := by
  have h := nd_conv (t3 - t2) (t2 - t1) (by linarith) (by linarith) (V3 - V1)
  have e : (fun V2 => nd (t3 - t2) (V3 - V2) * nd (t2 - t1) (V2 - V1))
      = fun V2 => (fun s => nd (t3 - t2) (V3 - V1 - s) * nd (t2 - t1) s) (V2 - V1) := by
    funext V2
    show nd (t3 - t2) (V3 - V2) * nd (t2 - t1) (V2 - V1)
      = nd (t3 - t2) (V3 - V1 - (V2 - V1)) * nd (t2 - t1) (V2 - V1)
    rw [show V3 - V1 - (V2 - V1) = V3 - V2 by ring]
  rw [e, integral_sub_right_eq_self (μ := volume)
    (fun s => nd (t3 - t2) (V3 - V1 - s) * nd (t2 - t1) s) V1, h,
    show t3 - t2 + (t2 - t1) = t3 - t1 by ring]

/-- Eq. (J.4): the increment `Δₕ U(t) ≡ U(t + h) − U(t)`. -/
def increment (U : ℝ → ℝ) (h t : ℝ) : ℝ := U (t + h) - U t

/-- Eq. (J.5): the value at the final time is the initial value plus the sum of the increments
over a partition `t₀ < t₁ < ⋯ < t_N`. -/
theorem increment_telescope (U : ℝ → ℝ) (N : ℕ) (ts : ℕ → ℝ) :
    U (ts N) = U (ts 0) + ∑ i ∈ Finset.range N, increment U (ts (i + 1) - ts i) (ts i) := by
  simp only [increment, show ∀ i, ts i + (ts (i + 1) - ts i) = ts (i + 1) from fun i => by ring]
  rw [Finset.sum_range_sub (fun i => U (ts i))]
  ring

/-- Eq. (J.6): `U(t₂) = U(t₃) − Δₕ U(t₂)` with `t₃ = t₂ + h`. -/
theorem increment_reexpress (U : ℝ → ℝ) (t2 h : ℝ) :
    U t2 = U (t2 + h) - increment U h t2 := by
  simp only [increment]
  ring

/-- Eq. (J.9): continuity of sample paths, `lim_{h↓0} (1/h) P{|Δₕ U| > ε | U(t) = V} = 0`, given
the conditional probabilities `P h` of a jump larger than `ε`. -/
def IsContinuousPath (P : ℝ → ℝ) : Prop := Tendsto (fun h => P h / h) (𝓝[>] 0) (𝓝 0)

/-- Eqs. (J.10)–(J.13): the infinitesimal parameters `Bₙ(V, t) = lim_{h↓0} (1/h)⟨(ΔₕU)ⁿ | U = V⟩`,
here as the limit of the conditional moments `M h` of the increment. -/
def kmCoeff (M : ℝ → ℝ) (B : ℝ) : Prop := Tendsto (fun h => M h / h) (𝓝[>] 0) (𝓝 B)

/-- Eqs. (J.11)–(J.13): for normal increments with mean `ah` and variance `b²h` (as given by the
stochastic differential equation (J.27)–(J.28)), the drift is `B₁ = a`, the diffusion
coefficient `B₂ = b²`, and the higher parameters vanish (`B₃ = B₄ = 0`). -/
theorem gaussian_km (a b : ℝ) :
    kmCoeff (fun h => a * h) a ∧ kmCoeff (fun h => b ^ 2 * h + (a * h) ^ 2) (b ^ 2) ∧
      kmCoeff (fun h => (a * h) ^ 3 + 3 * (a * h) * (b ^ 2 * h)) 0 ∧
      kmCoeff (fun h => (a * h) ^ 4 + 6 * (a * h) ^ 2 * (b ^ 2 * h) + 3 * (b ^ 2 * h) ^ 2) 0 := by
  have hcongr : ∀ (f g : ℝ → ℝ) (L : ℝ), (∀ h, 0 < h → f h / h = g h) →
      Tendsto g (𝓝[>] 0) (𝓝 L) → kmCoeff f L := by
    intro f g L hfg hg
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hfg h hh).symm
  have hlim : ∀ (p : ℝ → ℝ) (L : ℝ), Continuous p → p 0 = L → Tendsto p (𝓝[>] 0) (𝓝 L) := by
    intro p L hp hp0
    rw [← hp0]
    exact (hp.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hcongr _ (fun _ => a) a (fun h hh => ?_) tendsto_const_nhds
    show a * h / h = a
    rw [mul_div_assoc, div_self (ne_of_gt hh), mul_one]
  · refine hcongr _ (fun h => b ^ 2 + a ^ 2 * h) (b ^ 2) (fun h hh => ?_) ?_
    · show (b ^ 2 * h + (a * h) ^ 2) / h = b ^ 2 + a ^ 2 * h
      rw [div_eq_iff (ne_of_gt hh)]
      ring
    · exact hlim _ _ (by fun_prop) (by simp)
  · refine hcongr _ (fun h => a ^ 3 * h ^ 2 + 3 * a * b ^ 2 * h) 0 (fun h hh => ?_) ?_
    · show ((a * h) ^ 3 + 3 * (a * h) * (b ^ 2 * h)) / h = a ^ 3 * h ^ 2 + 3 * a * b ^ 2 * h
      rw [div_eq_iff (ne_of_gt hh)]
      ring
    · exact hlim _ _ (by fun_prop) (by simp)
  · refine hcongr _ (fun h => a ^ 4 * h ^ 3 + 6 * a ^ 2 * b ^ 2 * h ^ 2 + 3 * b ^ 4 * h) 0
      (fun h hh => ?_) ?_
    · show ((a * h) ^ 4 + 6 * (a * h) ^ 2 * (b ^ 2 * h) + 3 * (b ^ 2 * h) ^ 2) / h
        = a ^ 4 * h ^ 3 + 6 * a ^ 2 * b ^ 2 * h ^ 2 + 3 * b ^ 4 * h
      rw [div_eq_iff (ne_of_gt hh)]
      ring
    · exact hlim _ _ (by fun_prop) (by simp)

/-- Eq. (J.14): a deterministic process `dU/dt = a(U, t)` is a degenerate diffusion process
(drift `a`, diffusion coefficient `b² = 0`). -/
def IsDeterministicDiffusion (U : ℝ → ℝ) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt U (a (U t) t) t

/-- Eqs. (J.15)–(J.18): the Fokker–Planck equation (the Kramers–Moyal expansion (J.16) truncated
by (J.13)), `∂f/∂t = −∂(af)/∂V + ½∂²(b²f)/∂V²`, given the time derivative `ft`, the first
`V`-derivative `g1` of `af` and the second `V`-derivative `g2` of `b²f` at `(V, t)`. -/
def IsFokkerPlanck (ft g1 g2 : ℝ) : Prop := ft = -g1 + 1 / 2 * g2

/-- Eq. (J.17): the initial condition `f₁(V; t₁|V₁, t₁) = δ(V − V₁)`, as the Dirac measure. -/
theorem fokkerPlanck_initial (V1 : ℝ) (Q : ℝ → ℝ) :
    ∫ V, Q V ∂(Measure.dirac V1) = Q V1 :=
  integral_dirac Q V1

/-- Eqs. (J.25)–(J.30): a discretized stochastic differential equation
`ΔU = a h + b ΔW` with `ΔW = h^{1/2}ξ`, `⟨ξ⟩ = 0`, `⟨ξ²⟩ = 1`, so that `ΔW` has mean zero
and variance `h` (J.26) and `ΔU` has mean `ah` and variance `b²h` (J.28). -/
theorem euler_increment {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (ξ : R) (hξ : P.E ξ = 0) (hξ2 : P.E (ξ * ξ) = 1) (a b h : ℝ) (hh : 0 ≤ h) :
    P.E (Ch03.Expectation.k (Real.sqrt h) * ξ) = 0 ∧
      P.E ((Ch03.Expectation.k (Real.sqrt h) * ξ) * (Ch03.Expectation.k (Real.sqrt h) * ξ)) = h ∧
      P.E (Ch03.Expectation.k (a * h) + Ch03.Expectation.k (b * Real.sqrt h) * ξ) = a * h ∧
      P.var (Ch03.Expectation.k (a * h) + Ch03.Expectation.k (b * Real.sqrt h) * ξ)
        = b ^ 2 * h := by
  have hs : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh
  have hvar : P.var ξ = 1 := by rw [P.var_eq, hξ2, hξ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P.E_cst_mul, hξ, mul_zero]
  · rw [show (Ch03.Expectation.k (Real.sqrt h) * ξ) * (Ch03.Expectation.k (Real.sqrt h) * ξ)
        = Ch03.Expectation.k (Real.sqrt h * Real.sqrt h) * (ξ * ξ) by
        simp only [Ch03.Expectation.k, map_mul]; ring,
      P.E_cst_mul, hξ2, mul_one, hs]
  · rw [map_add, P.E_cst, P.E_cst_mul, hξ, mul_zero, add_zero]
  · rw [P.var_affine, hvar, mul_one, mul_pow, Real.sq_sqrt hh]

/-- Eqs. (J.32)–(J.33): for `q = U²`, `Δq = 2UΔU + (ΔU)²`, and for normal increments with mean
`ah` and variance `b²h` the mean of `(ΔU)²` is `b²h + o(h)`. -/
theorem ito_square_discrete (U dU a b : ℝ) :
    (U + dU) ^ 2 - U ^ 2 = 2 * U * dU + dU ^ 2 ∧
      Tendsto (fun h => (b ^ 2 * h + (a * h) ^ 2 - b ^ 2 * h) / h) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨by ring, ?_⟩
  have e : ∀ h, 0 < h → (b ^ 2 * h + (a * h) ^ 2 - b ^ 2 * h) / h = a ^ 2 * h := by
    intro h hh
    rw [div_eq_iff (ne_of_gt hh)]
    ring
  have hl : Tendsto (fun h : ℝ => a ^ 2 * h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ => a ^ 2 * h := by fun_prop
    have h0 := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (e h hh).symm

/-- Eq. (J.34): `o(h)` denotes a quantity with `lim_{h↓0} o(h)/h = 0`. -/
theorem littleO_def (g : ℝ → ℝ) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) g id ↔ Tendsto (fun h => g h / h) (𝓝[>] 0) (𝓝 0) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · rfl
  · filter_upwards [self_mem_nhdsWithin] with x hx hx0
    exact absurd hx0 (ne_of_gt hx)

/-- Eqs. (J.38)–(J.39): the Ornstein–Uhlenbeck process: `U(0) ~ N(0, σ²)` and
`dU = −U dt/T + (2σ²/T)^{1/2}dW`, i.e. drift `−V/T` and diffusion coefficient `b² = 2σ²/T`
(as parameters of the diffusion process). -/
structure IsOU (σ2 T : ℝ) (U0mean U0var : ℝ) (drift diff2 : ℝ → ℝ) : Prop where
  initial_mean : U0mean = 0
  initial_var : U0var = σ2
  drift_eq : ∀ V, drift V = -V / T
  diff_eq : ∀ V, diff2 V = 2 * σ2 / T

/-- Eqs. (J.42)–(J.45): the autocovariance of the stationary OU process. If the conditional mean
is `⟨U(t₁ + s)|U(t₁)⟩ = U(t₁)e^{−s/T}` (J.41) then
`R(s) = ⟨U(t₁ + s)U(t₁)⟩ = ⟨U(t₁)²⟩e^{−s/T} = σ²e^{−s/T}`; with `R(−s) = R(s)` this is
`R(s) = σ²e^{−|s|/T}` and `ρ(s) = e^{−|s|/T}`. -/
theorem ou_autocov {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (X Y : R) (σ2 T s : ℝ) (hs : 0 ≤ s) (hσ : 0 < σ2)
    (hcond : P.E (X * Y) = P.E (Ch03.Expectation.k (Real.exp (-s / T)) * Y * Y))
    (hY : P.E (Y * Y) = σ2) :
    P.E (X * Y) = σ2 * Real.exp (-|s| / T) ∧ P.E (X * Y) / σ2 = Real.exp (-|s| / T) := by
  have h1 : P.E (X * Y) = σ2 * Real.exp (-s / T) := by
    rw [hcond, mul_assoc, P.E_cst_mul, hY]
    ring
  rw [abs_of_nonneg hs]
  exact ⟨h1, by rw [h1]; exact mul_div_cancel_left₀ _ hσ.ne'⟩

/-- Eqs. (J.54)–(J.59): for the vector diffusion `dUᵢ = aᵢdt + bᵢⱼdWⱼ` with
`⟨dWᵢdWⱼ⟩ = dt δᵢⱼ` (J.57), the increments have covariance `⟨(bᵢₖdWₖ)(bⱼₗdWₗ)⟩ = bᵢₖbⱼₖ dt`,
so that the diffusion tensor is `Bᵢⱼ = bᵢₖbⱼₖ` (J.59). -/
theorem diffusion_tensor {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (dW : Fin 3 → R) (dt : ℝ) (hW : ∀ k l, P.E (dW k * dW l) = dt * kd k l) (b : Ten)
    (i j : Fin 3) :
    P.E ((∑ k, Ch03.Expectation.k (b i k) * dW k) * (∑ l, Ch03.Expectation.k (b j l) * dW l))
      = dt * ∑ k, b i k * b j k := by
  have e : (∑ k, Ch03.Expectation.k (b i k) * dW k) * (∑ l, Ch03.Expectation.k (b j l) * dW l)
      = ∑ k, ∑ l, Ch03.Expectation.k (b i k * b j l) * (dW k * dW l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Ch03.Expectation.k, map_mul]
    ring
  rw [e]
  simp only [map_sum, P.E_cst_mul, hW]
  simp only [Fin.sum_univ_three, pope_idx]
  ring

/-- Eqs. (J.60)–(J.62): with the conditional PDFs `f₃|₁ = f₁₃/f₁` and `f₃|₁₂ = f₁₂₃/f₁₂`, and the
marginal `∫ f₁₂₃ dV₂ = f₁₃`, one has `∫ f₃|₁₂ (f₁₂/f₁) dV₂ = f₃|₁` (hence Eq. (J.2), which holds
for any process; for a Markov process, where `f₃|₁₂` does not depend on `V₁`, it becomes the
Chapman–Kolmogorov equation). -/
theorem markov_conditional (f1 : ℝ) (f12 f123 : ℝ → ℝ) (f13 : ℝ) (h1 : f1 ≠ 0)
    (h12 : ∀ V2, f12 V2 ≠ 0) (hmarg : ∫ V2, f123 V2 = f13) :
    ∫ V2, f123 V2 / f12 V2 * (f12 V2 / f1) = f13 / f1 := by
  have e : (fun V2 => f123 V2 / f12 V2 * (f12 V2 / f1)) = fun V2 => f123 V2 / f1 := by
    funext V2
    have := h12 V2
    field_ring
  rw [e, integral_div, hmarg]

/-- Eqs. (J.63)–(J.64): the approximation `W̃(nh) = Σᵢ₌₁ⁿ h^{1/2}ξᵢ` with independent standardized
`ξᵢ` has `⟨W̃(nh)²⟩ = nh`, as the Wiener process (here `⟨ξᵢξⱼ⟩ = δᵢⱼ`). -/
theorem wiener_approx_variance {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (n : ℕ) (ξ : ℕ → R) (hξ : ∀ i j, P.E (ξ i * ξ j) = if i = j then 1 else 0) (h : ℝ)
    (hh : 0 ≤ h) :
    P.E ((∑ i ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ i)
        * (∑ j ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ j)) = n * h := by
  have e : (∑ i ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ i)
        * (∑ j ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ j)
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          Ch03.Expectation.k (Real.sqrt h * Real.sqrt h) * (ξ i * ξ j) := by
    simp only [Ch03.Expectation.k, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc P.E ((∑ i ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ i)
        * (∑ j ∈ Finset.range n, Ch03.Expectation.k (Real.sqrt h) * ξ j))
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, h * (if i = j then (1 : ℝ) else 0) := by
        rw [e]
        simp only [map_sum, P.E_cst_mul, hξ, Real.mul_self_sqrt hh]
    _ = ∑ i ∈ Finset.range n, h := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, if_pos hi]
    _ = n * h := by simp

/-- Eq. (J.64): the sum `S_M = Σₙ(ΔₕW)²` of `M` squared increments `ΔₕW = h^{1/2}ξₙ` (with
`⟨ξₙ²⟩ = 1`, `⟨ξₙ⁴⟩ = 3`, and `⟨ξₙ²ξₘ²⟩ = 1` for `n ≠ m`) has mean `Mh = T` and variance
`2Mh² = 2hT`. -/
theorem quadratic_variation {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (M : ℕ) (ξ : ℕ → R) (h : ℝ) (h2 : ∀ n, P.E (ξ n * ξ n) = 1)
    (h4 : ∀ n m, P.E ((ξ n * ξ n) * (ξ m * ξ m)) = if n = m then 3 else 1) :
    P.E (∑ n ∈ Finset.range M, Ch03.Expectation.k h * (ξ n * ξ n)) = M * h ∧
      P.E ((∑ n ∈ Finset.range M, Ch03.Expectation.k h * (ξ n * ξ n))
          * (∑ m ∈ Finset.range M, Ch03.Expectation.k h * (ξ m * ξ m)))
        - (M * h) ^ 2 = 2 * h * (M * h) := by
  have hS : P.E (∑ n ∈ Finset.range M, Ch03.Expectation.k h * (ξ n * ξ n)) = M * h := by
    simp only [map_sum, P.E_cst_mul, h2, mul_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have e : (∑ n ∈ Finset.range M, Ch03.Expectation.k h * (ξ n * ξ n))
        * (∑ m ∈ Finset.range M, Ch03.Expectation.k h * (ξ m * ξ m))
      = ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
          Ch03.Expectation.k (h * h) * ((ξ n * ξ n) * (ξ m * ξ m)) := by
    simp only [Ch03.Expectation.k, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hinner : ∀ n ∈ Finset.range M,
      ∑ m ∈ Finset.range M, h * h * (if n = m then (3 : ℝ) else 1) = h * h * (M + 2) := by
    intro n hn
    have e1 : ∀ m, (if n = m then (3 : ℝ) else 1) = 1 + if n = m then 2 else 0 := by
      intro m
      split_ifs <;> norm_num
    simp only [e1, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite_eq, if_pos hn, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine ⟨hS, ?_⟩
  rw [e]
  simp only [map_sum, P.E_cst_mul, h4]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Eqs. (J.67)–(J.70): for the OU process from `U(t₁) = V₁` the characteristic function is
`Ψ = exp(iμs − ½Σ²s²)` with `μ(t) = V₁e^{−(t−t₁)/T}` (J.70) and `Σ² = σ²(1 − e^{−2(t−t₁)/T})`
(J.69). Its exponent `φ = iμs − ½Σ²s²` satisfies `∂φ/∂t + (s/T)∂φ/∂s = −σ²s²/T`, so `Ψ = e^φ`
satisfies `(∂/∂t + (s/T)∂/∂s)Ψ = −(σ²s²/T)Ψ` (J.67); here `μ′ = −μ/T` and
`(Σ²)′ = (2σ²/T)e^{−2(t−t₁)/T}`. -/
theorem ou_charfun_exponent (V1 σ2 T t1 t s : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t => V1 * Real.exp (-(t - t1) / T))
        (-(V1 * Real.exp (-(t - t1) / T)) / T) t ∧
      HasDerivAt (fun t => σ2 * (1 - Real.exp (-(2 * (t - t1)) / T)))
        (2 * σ2 / T * Real.exp (-(2 * (t - t1)) / T)) t ∧
      (Complex.I * ((-(V1 * Real.exp (-(t - t1) / T)) / T : ℝ) : ℂ) * s
          - 1 / 2 * ((2 * σ2 / T * Real.exp (-(2 * (t - t1)) / T) : ℝ) : ℂ) * s ^ 2)
        + (s / T : ℝ) * (Complex.I * ((V1 * Real.exp (-(t - t1) / T) : ℝ) : ℂ)
          - ((σ2 * (1 - Real.exp (-(2 * (t - t1)) / T)) : ℝ) : ℂ) * s)
        = -((σ2 * s ^ 2 / T : ℝ) : ℂ) := by
  refine ⟨ou_mean V1 T t1 t hT, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).sub_const t1).const_mul 2).neg.div_const T
    have h2 := (h.exp.const_sub 1).const_mul σ2
    refine h2.congr_deriv ?_
    field_ring
  · have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
    push_cast
    field_simp
    ring

/-- Eqs. (J.71)–(J.72): the speed `q = (UᵢUᵢ)^{1/2}` of a vector process. -/
def speed (U : Vec) : ℝ := Real.sqrt (nsq U)

/-- Eq. (J.74): the stationary PDF of the speed of three independent OU components, the Maxwell
distribution `f(v) = (2/π)^{1/2}(v²/σ³)e^{−v²/(2σ²)}`, is normalized on `v > 0`. -/
theorem maxwell_norm (σ : ℝ) (hσ : 0 < σ) :
    ∫ v in Set.Ioi (0 : ℝ), Real.sqrt (2 / π) * (v ^ 2 / σ ^ 3) * Real.exp (-v ^ 2 / (2 * σ ^ 2))
      = 1 := by
  have hσ0 := hσ.ne'
  -- the half-line second moment of the standard Gaussian, by the fundamental theorem of calculus
  -- applied to `y e^{−y²/2}`
  have hhalf : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)
      = Real.sqrt (2 * π) / 2 := by
    have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y => y ^ 1 * Real.exp (-(1 / 2) * y ^ 2))
        (y ^ 0 * Real.exp (-(1 / 2) * y ^ 2) - y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)) y := by
      intro y _
      have h := (hasDerivAt_pow 1 y).mul (((hasDerivAt_pow 2 y).const_mul (-(1 / 2))).exp)
      refine h.congr_deriv ?_
      simp only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one]
      ring
    have hint : IntegrableOn (fun y : ℝ => y ^ 0 * Real.exp (-(1 / 2) * y ^ 2)
        - y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)) (Set.Ioi 0) :=
      ((Ch03.integrable_gauss_pow 0).sub (Ch03.integrable_gauss_pow 2)).integrableOn
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (Ch03.tendsto_gauss_pow_atTop 1)
    rw [integral_sub (Ch03.integrable_gauss_pow 0).integrableOn
      (Ch03.integrable_gauss_pow 2).integrableOn] at h
    simp only [pow_zero, one_mul, pow_one, zero_mul, sub_zero] at h
    rw [integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring] at h
    linarith
  -- the substitution `v = σy`
  have hsub := integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.sqrt (2 / π) * (v ^ 2 / σ ^ 3) * Real.exp (-v ^ 2 / (2 * σ ^ 2))) 0 hσ
  rw [mul_zero, smul_eq_mul] at hsub
  have e : ∀ y : ℝ, Real.sqrt (2 / π) * ((σ * y) ^ 2 / σ ^ 3)
        * Real.exp (-(σ * y) ^ 2 / (2 * σ ^ 2))
      = Real.sqrt (2 / π) / σ * (y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)) := by
    intro y
    rw [show -(σ * y) ^ 2 / (2 * σ ^ 2) = -(1 / 2) * y ^ 2 by field_ring]
    field_ring
  simp only [e] at hsub
  rw [integral_mul_left, hhalf] at hsub
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hp : (0 : ℝ) ≤ 2 / π := by positivity
  have hsq : Real.sqrt (2 / π) * Real.sqrt (2 * π) = 2 := by
    rw [← Real.sqrt_mul hp, show 2 / π * (2 * π) = (2 : ℝ) ^ 2 by field_ring,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc ∫ v in Set.Ioi (0 : ℝ), Real.sqrt (2 / π) * (v ^ 2 / σ ^ 3) * Real.exp (-v ^ 2 / (2 * σ ^ 2))
      = σ * (σ⁻¹ * ∫ v in Set.Ioi (0 : ℝ), Real.sqrt (2 / π) * (v ^ 2 / σ ^ 3)
          * Real.exp (-v ^ 2 / (2 * σ ^ 2))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hσ0, one_mul]
    _ = σ * (Real.sqrt (2 / π) / σ * (Real.sqrt (2 * π) / 2)) := by rw [← hsub]
    _ = Real.sqrt (2 / π) * Real.sqrt (2 * π) / 2 := by field_ring
    _ = 1 := by rw [hsq]; norm_num

end PopeTF.Appendix
