import PetersTC.Basic

/-!
# Sivashinsky's integral and the linear stability of a front (Peters, Section 2.12)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Eqs. (2.213) and (2.218) define Sivashinsky's integral in one and two dimensions: the operator
that multiplies the Fourier transform of a front perturbation by the wavenumber `|k|`. Mathlib
uses the convention `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, so the wavenumber is `k = 2πξ`. A single
definition on a finite-dimensional real inner product space `V` covers both equations
(`V = ℝ` and `V = ℝ²`):

  `I(F) = 𝓕⁻ (ξ ↦ 2π‖ξ‖ • 𝓕 F ξ)`.

## Main results

* `sivashinskyIntegral` — Sivashinsky's integral `I`, Eqs. (2.213) and (2.218).
* `fourier_sivashinskyIntegral` — under the hypotheses of Fourier inversion,
  `𝓕 (I F) = 2π‖ξ‖ • 𝓕 F`; in one dimension `2π‖ξ‖ = |k|` (`norm_symbol_eq_abs`).
* `fourier_deriv_deriv` — in one dimension the second derivative has symbol `-k²`.
* `growthRate` — the dispersion relation `ω(k) = s_L (γ|k|/2 - ℒ k²)` of the linearized front
  equation (2.217), `∂F/∂t = s_L ℒ ∇²F + (s_L γ/2) I(F)`.
* `growthRate_pos_iff`, `growthRate_le`, `growthRate_max` — for `ℒ > 0`, the unstable band is
  `0 < |k| < γ/(2ℒ)`. The fastest mode is `|k| = γ/(4ℒ)`, with rate `s_L γ²/(16ℒ)`.
* `tendsto_growthRate_of_neg`, `not_bddAbove_growthRate` — for a negative Markstein length the rate
  grows without bound in `|k|`. The linear problem is then ill-posed: no bound `e^{Ct}` holds for
  all modes.
* `mode_solution`, `fourier_mode_evolution`, `norm_fourier_mode` — each Fourier mode of a solution
  evolves as `e^{ω t}`.
-/

noncomputable section

open scoped FourierTransform Real
open MeasureTheory Filter

namespace PetersTC

namespace Sivashinsky

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- Sivashinsky's integral, Eqs. (2.213) (`V = ℝ`) and (2.218) (`V = ℝ²`): the Fourier
multiplier by the wavenumber `|k| = 2π‖ξ‖`. -/
def sivashinskyIntegral (F : V → ℂ) : V → ℂ :=
  𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) • 𝓕 F ξ)

/-- On the Fourier side Sivashinsky's integral multiplies by `|k| = 2π‖ξ‖`. -/
theorem fourier_sivashinskyIntegral {F : V → ℂ}
    (hc : Continuous fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) • 𝓕 F ξ)
    (hi : Integrable fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) • 𝓕 F ξ)
    (hi' : Integrable (𝓕 fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) • 𝓕 F ξ)) :
    𝓕 (sivashinskyIntegral F) = fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) • 𝓕 F ξ :=
  Continuous.fourier_inversion_inv hc hi hi'

/-- In one dimension the symbol `2π‖ξ‖` is the absolute wavenumber `|k|`, `k = 2πξ`. -/
theorem norm_symbol_eq_abs (ξ : ℝ) : 2 * π * ‖ξ‖ = |2 * π * ξ| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- In one dimension the second derivative has symbol `-(2πξ)² = -k²`. -/
theorem fourier_deriv_deriv {F : ℝ → ℂ} (hF : Integrable F) (hd : Differentiable ℝ F)
    (hF' : Integrable (deriv F)) (hd' : Differentiable ℝ (deriv F))
    (hF'' : Integrable (deriv (deriv F))) (ξ : ℝ) :
    𝓕 (deriv (deriv F)) ξ = -((2 * π * ξ : ℂ) ^ 2) * 𝓕 F ξ := by
  rw [Real.fourierIntegral_deriv hF' hd' hF'', Real.fourierIntegral_deriv hF hd hF']
  simp only [smul_eq_mul]
  linear_combination (2 * (π : ℂ) * ξ) ^ 2 * 𝓕 F ξ * Complex.I_sq

/-! ### The dispersion relation -/

/-- Growth rate of a mode of wavenumber `k` in the linearized equation (2.217):
`ω(k) = s_L (γ|k|/2 - ℒ k²)`, from Sivashinsky's term `(s_L γ/2) I(F)` and the Markstein
term `s_L ℒ ∇²F`. -/
def growthRate (sL γ L k : ℝ) : ℝ := sL * (γ / 2 * |k| - L * k ^ 2)

theorem growthRate_eq (sL γ L k : ℝ) :
    growthRate sL γ L k = sL * |k| * (γ / 2 - L * |k|) := by
  rw [growthRate, ← sq_abs k]
  ring

/-- The unstable band: `ω(k) > 0` iff `0 < |k|` and `2ℒ|k| < γ`, i.e. `|k| < γ/(2ℒ)` when
`ℒ > 0`. -/
theorem growthRate_pos_iff {sL γ L k : ℝ} (hs : 0 < sL) :
    0 < growthRate sL γ L k ↔ 0 < |k| ∧ 2 * L * |k| < γ := by
  rw [growthRate_eq]
  constructor
  · intro h
    have hk : 0 < |k| := by
      rcases (abs_nonneg k).eq_or_lt with h0 | h0
      · rw [← h0] at h
        simp at h
      · exact h0
    refine ⟨hk, ?_⟩
    by_contra hc
    have h1 : γ / 2 - L * |k| ≤ 0 := by linarith [not_lt.mp hc]
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le hk.le) h1
    linarith
  · rintro ⟨hk, hlt⟩
    exact mul_pos (mul_pos hs hk) (by linarith)

/-- For `ℒ > 0` no mode grows faster than `s_L γ²/(16ℒ)`. -/
theorem growthRate_le {sL γ L : ℝ} (hs : 0 ≤ sL) (hL : 0 < L) (k : ℝ) :
    growthRate sL γ L k ≤ sL * γ ^ 2 / (16 * L) := by
  have hL' : L ≠ 0 := hL.ne'
  have key : sL * γ ^ 2 / (16 * L) - growthRate sL γ L k
      = sL * L * (|k| - γ / (4 * L)) ^ 2 := by
    rw [growthRate_eq]
    field_simp_ring
  have h := mul_nonneg (mul_nonneg hs hL.le) (sq_nonneg (|k| - γ / (4 * L)))
  linarith

/-- The fastest-growing mode, `|k| = γ/(4ℒ)`, attains the rate `s_L γ²/(16ℒ)`. -/
theorem growthRate_max {sL γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 < L) :
    growthRate sL γ L (γ / (4 * L)) = sL * γ ^ 2 / (16 * L) := by
  have hL' : L ≠ 0 := hL.ne'
  rw [growthRate, abs_of_nonneg (div_nonneg hγ (by linarith : (0 : ℝ) ≤ 4 * L))]
  field_simp_ring

/-- For a negative Markstein length the growth rate is unbounded in `k`. -/
theorem tendsto_growthRate_of_neg {sL γ L : ℝ} (hs : 0 < sL) (hγ : 0 ≤ γ) (hL : L < 0) :
    Tendsto (growthRate sL γ L) atTop atTop := by
  have h : Tendsto (fun k : ℝ => -(sL * L) * k ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (neg_pos.mpr (mul_neg_of_pos_of_neg hs hL))
  refine tendsto_atTop_mono (fun k => ?_) h
  show -(sL * L) * k ^ 2 ≤ growthRate sL γ L k
  rw [growthRate]
  nlinarith [mul_nonneg (mul_nonneg hs.le hγ) (abs_nonneg k)]

/-- Ill-posedness for `ℒ < 0`: no constant bounds the growth rate of every mode. -/
theorem not_bddAbove_growthRate {sL γ L : ℝ} (hs : 0 < sL) (hγ : 0 ≤ γ) (hL : L < 0) :
    ¬ ∃ C, ∀ k, growthRate sL γ L k ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := ((tendsto_growthRate_of_neg hs hγ hL).eventually_gt_atTop C).exists
  exact absurd (hC k) (not_le.mpr hk)

/-! ### Evolution of a mode -/

/-- A solution of `a' = ω a` is `a(t) = e^{ωt} a(0)`. -/
theorem mode_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E} {ω : ℝ}
    (hd : ∀ t, HasDerivAt a (ω • a t) t) (t : ℝ) : a t = Real.exp (ω * t) • a 0 := by
  have hb : ∀ s, HasDerivAt (fun s => Real.exp (-ω * s) • a s) 0 s := by
    intro s
    have h := (((hasDerivAt_id' (x := s)).const_mul (-ω)).exp).smul (hd s)
    convert h using 1
    have hc : Real.exp (-ω * s) * ω + Real.exp (-ω * s) * (-ω * 1) = 0 := by ring
    rw [smul_smul, ← add_smul, hc, zero_smul]
  have hconst : Real.exp (-ω * t) • a t = Real.exp (-ω * 0) • a 0 :=
    is_const_of_deriv_eq_zero (f := fun s => Real.exp (-ω * s) • a s)
      (fun s => (hb s).differentiableAt) (fun s => (hb s).deriv) t 0
  rw [mul_zero, Real.exp_zero, one_smul] at hconst
  calc a t = (Real.exp (ω * t) * Real.exp (-ω * t)) • a t := by
        rw [← Real.exp_add, show ω * t + -ω * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (ω * t) • a 0 := by rw [mul_smul, hconst]

/-- If each Fourier coefficient of the perturbation obeys the transformed linear equation
`∂ₜ F̂ = ω(2π‖ξ‖) F̂`, then `F̂(t, ξ) = e^{ω t} F̂(0, ξ)`. -/
theorem fourier_mode_evolution {sL γ L : ℝ} {F : ℝ → V → ℂ} (ξ : V)
    (hF : ∀ t, HasDerivAt (fun t => 𝓕 (F t) ξ) (growthRate sL γ L (2 * π * ‖ξ‖) • 𝓕 (F t) ξ) t)
    (t : ℝ) :
    𝓕 (F t) ξ = Real.exp (growthRate sL γ L (2 * π * ‖ξ‖) * t) • 𝓕 (F 0) ξ :=
  mode_solution hF t

/-- The amplitude of a mode grows or decays like `e^{ω t}`. -/
theorem norm_fourier_mode {sL γ L : ℝ} {F : ℝ → V → ℂ} (ξ : V)
    (hF : ∀ t, HasDerivAt (fun t => 𝓕 (F t) ξ) (growthRate sL γ L (2 * π * ‖ξ‖) • 𝓕 (F t) ξ) t)
    (t : ℝ) :
    ‖𝓕 (F t) ξ‖ = Real.exp (growthRate sL γ L (2 * π * ‖ξ‖) * t) * ‖𝓕 (F 0) ξ‖ := by
  rw [fourier_mode_evolution ξ hF t, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end Sivashinsky

end PetersTC
