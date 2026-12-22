import PetersTC.Basic

/-!
# Mixing models and the pdf equation (Peters, Sections 1.10–1.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The IEM and coalescence–dispersion mixing models for an ensemble of particles, and the double
integration by parts in mixture-fraction space behind the pdf transport equation.

## Main results

* `Mixing.iem_mean`, `Mixing.iem_variance`, `Mixing.iem_variance_exp` — the IEM model (1.133) keeps
  the mean and makes the variance decay exponentially.
* `Mixing.curlMix`, `Mixing.curlMix_sum`, `Mixing.curlMix_sum_sq` — pair mixing in the
  coalescence–dispersion model (1.134) keeps the mean and lowers the sum of squares by
  `(ψ_p - ψ_q)²/2`.
* `integral_mul_deriv_deriv` — the double integration by parts of Eq. (1.149).

## Implementation notes

An ensemble of particles is a finite nonempty index type `ι`; each particle carries a scalar
value, and means and variances are unweighted ensemble averages.
-/

noncomputable section

namespace PetersTC

namespace Mixing

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Unweighted ensemble mean of particle values. -/
def avg (a : ι → ℝ) : ℝ := (∑ i, a i) / Fintype.card ι

/-- Deviations from the ensemble mean sum to zero. -/
theorem sum_sub_avg (a : ι → ℝ) : ∑ j, (a j - avg a) = 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
  field_simp_ring

/-- Ensemble mean of time-dependent particle values. -/
def pmean (ψ : ι → ℝ → ℝ) (t : ℝ) : ℝ := avg fun j => ψ j t

/-- Ensemble variance of time-dependent particle values. -/
def pvar (ψ : ι → ℝ → ℝ) (t : ℝ) : ℝ := (∑ j, (ψ j t - pmean ψ t) ^ 2) / Fintype.card ι

theorem sum_sub_pmean (ψ : ι → ℝ → ℝ) (t : ℝ) : ∑ j, (ψ j t - pmean ψ t) = 0 :=
  sum_sub_avg fun j => ψ j t

variable {ψ : ι → ℝ → ℝ} {τ t : ℝ}

/-- Eq. (1.133): under IEM relaxation, `dψ⁽ʲ⁾/dt = -(ψ⁽ʲ⁾ - ψ̃)/τ`, the ensemble mean is
constant. -/
theorem iem_mean (hψ : ∀ j, HasDerivAt (ψ j) (-(ψ j t - pmean ψ t) / τ) t) :
    HasDerivAt (pmean ψ) 0 t := by
  have h := (HasDerivAt.sum (u := Finset.univ) fun j _ => hψ j).div_const
    (Fintype.card ι : ℝ)
  have hs : (∑ j, -(ψ j t - pmean ψ t) / τ) = 0 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, sum_sub_pmean, neg_zero, zero_div]
  refine h.congr_deriv ?_
  rw [hs, zero_div]

/-- Eq. (1.133): under IEM relaxation the variance obeys `dσ²/dt = -(2/τ) σ²`. -/
theorem iem_variance (hψ : ∀ j, HasDerivAt (ψ j) (-(ψ j t - pmean ψ t) / τ) t) :
    HasDerivAt (pvar ψ) (-(2 / τ) * pvar ψ t) t := by
  have hm := iem_mean hψ
  have hterm : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun s => (ψ j s - pmean ψ s) ^ 2)
      (-(2 / τ) * (ψ j t - pmean ψ t) ^ 2) t := by
    intro j _
    refine (((hψ j).sub hm).pow 2).congr_deriv ?_
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    ring
  have h := (HasDerivAt.sum hterm).div_const (Fintype.card ι : ℝ)
  have e : (∑ j, -(2 / τ) * (ψ j t - pmean ψ t) ^ 2) / (Fintype.card ι : ℝ)
      = -(2 / τ) * pvar ψ t := by
    rw [← Finset.mul_sum, pvar, mul_div_assoc]
  exact h.congr_deriv e

/-- Under IEM relaxation the variance decays as `σ²(t) = σ²(0) exp(-2t/τ)`. -/
theorem iem_variance_exp
    (hψ : ∀ s j, HasDerivAt (ψ j) (-(ψ j s - pmean ψ s) / τ) s) (t : ℝ) :
    pvar ψ t = pvar ψ 0 * Real.exp (-(2 / τ) * t) := by
  have hg : ∀ s, HasDerivAt (fun s => pvar ψ s * Real.exp (2 / τ * s)) 0 s := by
    intro s
    have he := ((hasDerivAt_id s).const_mul (2 / τ)).exp
    refine ((iem_variance (hψ s)).mul he).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  rw [neg_mul, Real.exp_neg, ← hconst, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne',
    mul_one]

variable [DecidableEq ι]

/-- Coalescence–dispersion pair mixing, Eq. (1.134): particles `p` and `q` both take the mean of
their two values; all other particles are unchanged. -/
def curlMix (ψ : ι → ℝ) (p q : ι) : ι → ℝ :=
  fun j => if j = p ∨ j = q then (ψ p + ψ q) / 2 else ψ j

omit [Nonempty ι] in
/-- Only the mixing pair changes. -/
theorem sum_curlMix_sub (ψ : ι → ℝ) {p q : ι} (hpq : p ≠ q) (f : ℝ → ℝ) :
    ∑ j, (f (curlMix ψ p q j) - f (ψ j))
      = (f ((ψ p + ψ q) / 2) - f (ψ p)) + (f ((ψ p + ψ q) / 2) - f (ψ q)) := by
  rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq]
  · simp [curlMix]
  · intro c _ hc
    simp [curlMix, hc.1, hc.2]

omit [Nonempty ι] in
/-- Eq. (1.134): pair mixing conserves the ensemble mean. -/
theorem curlMix_sum (ψ : ι → ℝ) {p q : ι} (hpq : p ≠ q) :
    ∑ j, curlMix ψ p q j = ∑ j, ψ j := by
  have h := sum_curlMix_sub ψ hpq (fun x => x)
  simp only [Finset.sum_sub_distrib] at h
  linarith

omit [Nonempty ι] in
/-- Eq. (1.134): pair mixing lowers the sum of squares by `(ψ_p - ψ_q)²/2`, so the variance
decreases by `(ψ_p - ψ_q)²/(2N)`. -/
theorem curlMix_sum_sq (ψ : ι → ℝ) {p q : ι} (hpq : p ≠ q) :
    ∑ j, curlMix ψ p q j ^ 2 = ∑ j, ψ j ^ 2 - (ψ p - ψ q) ^ 2 / 2 := by
  have h := sum_curlMix_sub ψ hpq (fun x => x ^ 2)
  simp only [Finset.sum_sub_distrib] at h
  linear_combination h

end Mixing

/-- Eq. (1.149): integrating by parts twice, `∫₀¹ ψ g'' dZ = ∫₀¹ ψ'' g dZ` when `g = χ_Z P̃` and
its derivative vanish at both ends. -/
theorem integral_mul_deriv_deriv {ψ ψ' ψ'' g g' g'' : ℝ → ℝ}
    (hψ : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' x) x)
    (hg : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (iψ' : IntervalIntegrable ψ' MeasureTheory.volume 0 1)
    (iψ'' : IntervalIntegrable ψ'' MeasureTheory.volume 0 1)
    (ig' : IntervalIntegrable g' MeasureTheory.volume 0 1)
    (ig'' : IntervalIntegrable g'' MeasureTheory.volume 0 1)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (h0' : g' 0 = 0) (h1' : g' 1 = 0) :
    ∫ x in (0 : ℝ)..1, ψ x * g'' x = ∫ x in (0 : ℝ)..1, ψ'' x * g x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ hg' iψ' ig'',
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ' hg iψ'' ig', h0, h1, h0', h1']
  ring

end PetersTC
