import PopeTF.Ch03.Moments

/-!
# Random processes and random fields (Pope, Sections 3.6–3.7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Second-order statistics of random processes and random fields, with the mean an `Expectation`
(`PopeTF.Ch03.Moments`): the autocorrelation of a statistically stationary process, the
integral timescale and frequency spectrum of the exponential autocorrelation, and the symmetry
of the two-point covariance of a homogeneous field.

## Main results

* `Stationary`, `autocov_symm`, `autocorr_zero`, `abs_autocorr_le_one` — for a statistically
  stationary process (Eq. (3.133)) the autocorrelation satisfies `ρ(0) = 1`, `|ρ(s)| ≤ 1`, and
  `ρ(s) = ρ(−s)`, Eqs. (3.134)–(3.138).
* `integral_exp_cos`, `exp_spectrum`, `exp_timescale` — the exponential autocorrelation
  `ρ(s) = e^{−|s|/τ}` has integral timescale `τ̄ = τ`, Eq. (3.139), and frequency spectrum
  `E(ω) = (2⟨u²⟩τ/π)/(1 + ω²τ²)`, Eq. (3.140), consistent with `τ̄ = πE(0)/(2⟨u²⟩)`,
  Eq. (3.144).
* `twoPoint_symm` — `Rᵢⱼ(r) = Rⱼᵢ(−r)` for a homogeneous field, Exercise 3.34,
  Eqs. (3.168)–(3.169).
-/

noncomputable section

namespace PopeTF.Ch03

open MeasureTheory Filter Topology Real Expectation

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : Expectation R)

/-- A random process `u(t)` is (second-order) statistically stationary, Eq. (3.133), if its
autocovariance `R(s) ≡ ⟨u(t)u(t + s)⟩` (Eq. (3.134)) depends only on the lag `s`: it equals
`Rf s`. -/
def Stationary (u : ℝ → R) (Rf : ℝ → ℝ) : Prop := ∀ t s, P.cov (u t) (u (t + s)) = Rf s

/-- Eq. (3.138): the autocovariance of a stationary process is even, `R(s) = R(−s)`. -/
theorem autocov_symm {u : ℝ → R} {Rf : ℝ → ℝ} (h : Stationary P u Rf) (s : ℝ) :
    Rf (-s) = Rf s := by
  rw [← h s (-s), ← h 0 s, P.cov_comm, zero_add, add_neg_cancel]

/-- Eq. (3.136): the autocorrelation `ρ(s) = R(s)/R(0)` equals one at zero lag. -/
theorem autocorr_zero {u : ℝ → R} {Rf : ℝ → ℝ} (h : Stationary P u Rf) (h0 : Rf 0 ≠ 0)
    (t : ℝ) : P.cov (u t) (u (t + 0)) / Rf 0 = 1 := by
  rw [h t 0, div_self h0]

/-- Eq. (3.137): `|ρ(s)| ≤ 1`, by the Cauchy–Schwarz inequality (3.100). -/
theorem abs_autocorr_le_one {u : ℝ → R} {Rf : ℝ → ℝ} (h : Stationary P u Rf) (h0 : 0 < Rf 0)
    (s : ℝ) : |Rf s / Rf 0| ≤ 1 := by
  have hcs := P.cov_sq_le (u 0) (u (0 + s))
  have hv0 : P.var (u 0) = Rf 0 := by
    have := h 0 0; rw [add_zero] at this; exact this
  have hvs : P.var (u (0 + s)) = Rf 0 := by
    have := h (0 + s) 0; rw [add_zero] at this; exact this
  rw [h 0 s, hv0, hvs] at hcs
  rw [abs_div, abs_of_pos h0, div_le_one h0]
  have : |Rf s| ≤ |Rf 0| := sq_le_sq.mp (by rw [sq (Rf 0)]; exact hcs)
  rwa [abs_of_pos h0] at this

/-- The Laplace-type integral `∫₀^∞ e^{−s/τ} cos(ωs) ds = τ/(1 + ω²τ²)`. -/
theorem integral_exp_cos (τ ω : ℝ) (hτ : 0 < τ) :
    ∫ s in Set.Ioi (0 : ℝ), exp (-(1 / τ) * s) * cos (ω * s) = τ / (1 + ω ^ 2 * τ ^ 2) := by
  set b := 1 / τ with hb
  have hτ' : τ ≠ 0 := hτ.ne'
  have hbpos : 0 < b := by positivity
  have hden : 0 < ω ^ 2 + b ^ 2 := by positivity
  have hden' : ω ^ 2 + b ^ 2 ≠ 0 := hden.ne'
  set Fa : ℝ → ℝ := fun s => exp (-b * s) * (ω * sin (ω * s) - b * cos (ω * s)) / (ω ^ 2 + b ^ 2)
    with hFa
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt Fa (exp (-b * s) * cos (ω * s)) s := by
    intro s _
    have h1 := ((hasDerivAt_id' s).const_mul (-b)).exp
    have h2 := (((hasDerivAt_id' s).const_mul ω).sin.const_mul ω).sub
      (((hasDerivAt_id' s).const_mul ω).cos.const_mul b)
    have h3 := (h1.mul h2).div_const (ω ^ 2 + b ^ 2)
    refine h3.congr_deriv ?_
    field_ring
  have hint : IntegrableOn (fun s => exp (-b * s) * cos (ω * s)) (Set.Ioi 0) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hbpos) ?_ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => exp (-b * s) * cos (ω * s)).aestronglyMeasurable
    · refine Eventually.of_forall (fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hlim : Tendsto Fa atTop (𝓝 0) := by
    have he : Tendsto (fun s => exp (-b * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hbpos)
      refine this.congr (fun s => ?_)
      simp [neg_mul]
    have hbd : ∀ s, |(ω * sin (ω * s) - b * cos (ω * s)) / (ω ^ 2 + b ^ 2)|
        ≤ (|ω| + b) / (ω ^ 2 + b ^ 2) := by
      intro s
      rw [abs_div, abs_of_pos hden]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hs1 : |ω * sin (ω * s)| ≤ |ω| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ω) (abs_sin_le_one _)
      have hc1 : |b * cos (ω * s)| ≤ b := by
        rw [abs_mul, abs_of_pos hbpos]; exact mul_le_of_le_one_right hbpos.le (abs_cos_le_one _)
      obtain ⟨hs1a, hs1b⟩ := abs_le.mp hs1
      obtain ⟨hc1a, hc1b⟩ := abs_le.mp hc1
      rw [abs_le]
      constructor <;> linarith
    have : Fa = fun s => exp (-b * s) * ((ω * sin (ω * s) - b * cos (ω * s)) / (ω ^ 2 + b ^ 2)) := by
      funext s; simp only [hFa]; ring
    rw [this]
    have h' : Tendsto (fun s => exp (-b * s) * ((|ω| + b) / (ω ^ 2 + b ^ 2))) atTop (𝓝 0) := by
      simpa using he.mul_const ((|ω| + b) / (ω ^ 2 + b ^ 2))
    refine squeeze_zero_norm (fun s => ?_) h'
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hbd s) (exp_pos _).le
  have hcalc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [hcalc]
  simp only [hFa, mul_zero, sin_zero, cos_zero, exp_zero, neg_mul, one_mul, mul_one, zero_sub]
  rw [hb]
  field_ring

/-- Eqs. (3.139)–(3.140) and (3.144) for the exponential autocovariance `R(s) = ⟨u²⟩e^{−s/τ}`:
the frequency spectrum `E(ω) = (2/π)∫₀^∞ R(s) cos(ωs) ds` is `(2⟨u²⟩τ/π)/(1 + ω²τ²)`. -/
theorem exp_spectrum (u2 τ ω : ℝ) (hτ : 0 < τ) :
    2 / π * ∫ s in Set.Ioi (0 : ℝ), u2 * exp (-(1 / τ) * s) * cos (ω * s)
      = 2 * u2 * τ / π / (1 + ω ^ 2 * τ ^ 2) := by
  have h : ∀ s : ℝ, u2 * exp (-(1 / τ) * s) * cos (ω * s)
      = u2 * (exp (-(1 / τ) * s) * cos (ω * s)) := fun s => by ring
  simp only [h]
  rw [integral_mul_left, integral_exp_cos τ ω hτ]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hd : 1 + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
  field_ring

/-- Eqs. (3.139) and (3.144): for the exponential autocorrelation the integral timescale
`τ̄ = ∫₀^∞ ρ(s) ds` equals `τ`, and it agrees with `πE(0)/(2⟨u²⟩)`. -/
theorem exp_timescale (u2 τ : ℝ) (hτ : 0 < τ) (hu : u2 ≠ 0) :
    (∫ s in Set.Ioi (0 : ℝ), exp (-(1 / τ) * s)) = τ ∧
      π * (2 * u2 * τ / π / (1 + 0 ^ 2 * τ ^ 2)) / (2 * u2) = τ := by
  constructor
  · have h := integral_exp_cos τ 0 hτ
    simpa using h
  · have hπ : π ≠ 0 := Real.pi_ne_zero
    field_ring

/-- Exercise 3.34, Eqs. (3.168)–(3.169): for a statistically homogeneous field, whose two-point
covariance `⟨uᵢ(x)uⱼ(x + r)⟩ = Rᵢⱼ(r)` does not depend on `x`, `Rᵢⱼ(r) = Rⱼᵢ(−r)`. -/
theorem twoPoint_symm (u : Fin 3 → Vec → R) (Rf : Fin 3 → Fin 3 → Vec → ℝ)
    (h : ∀ i j x r, P.cov (u i x) (u j (x + r)) = Rf i j r) (i j : Fin 3) (r : Vec) :
    Rf i j r = Rf j i (-r) := by
  rw [← h i j 0 r, ← h j i r (-r), P.cov_comm, zero_add, add_neg_cancel]

end PopeTF.Ch03
