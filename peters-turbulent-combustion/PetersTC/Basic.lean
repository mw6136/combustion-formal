import Mathlib

/-!
# Basic helper lemmas and tactics

Small facts about nonnegative reals used throughout the development, and the tactic macro
`field_simp_ring`, which clears denominators with `field_simp` and then closes the goal by ring
normalization (`ring1`).

## Main results

* `eq_of_sq_eq_sq_of_nonneg` — two nonnegative reals with equal squares are equal.
* `eq_of_pow_four_eq_of_nonneg` — two nonnegative reals with equal fourth powers are equal.
* `eq_sqrt_of_sq_eq` — a nonnegative number whose square is `x` is `√x`.
-/

/-- Clear denominators with `field_simp`, then close the goal with `ring1` if a goal remains.
Falls back to `ring1` alone when there is nothing for `field_simp` to do. -/
macro "field_simp_ring" : tactic =>
  `(tactic| first | (field_simp; ring1) | (field_simp; done) | ring1)

namespace PetersTC

/-- Two nonnegative reals with equal squares are equal. -/
theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith

/-- Two nonnegative reals with equal fourth powers are equal. -/
theorem eq_of_pow_four_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 4 = b ^ 4) : a = b := by
  have h2 : a ^ 2 = b ^ 2 :=
    eq_of_sq_eq_sq_of_nonneg (by positivity) (by positivity) (by linear_combination h)
  exact eq_of_sq_eq_sq_of_nonneg ha hb h2

/-- A nonnegative number whose square is `x` is `√x`. -/
theorem eq_sqrt_of_sq_eq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = x) : a = Real.sqrt x := by
  rw [← h, Real.sqrt_sq ha]

end PetersTC
