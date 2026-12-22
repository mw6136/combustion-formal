import Mathlib

/-!
# Shared helper lemmas and tactics

Small facts used throughout the formalization of C. K. Law, *Combustion Physics*
(Cambridge University Press, 2006), and a tactic macro, `field_simp_ring`, that clears
denominators and closes the goal by ring normalization.

## Main results

* `eq_sqrt_of_sq_eq`, `quadratic_root_plus`, `quadratic_root_minus` — square-root and
  quadratic-root lemmas, among them the two roots `(-b ± √(b² - 4ac))/(2a)` of a quadratic with
  nonnegative discriminant.
* `prod_rpow_eq_exp_sum` — products of real powers as exponentials of sums,
  `∏ pᵢ ^ aᵢ = exp (∑ aᵢ ln pᵢ)` (used for equilibrium constants).
* `eq_of_hasDerivAt_zero` — the mean value theorem in the form "zero derivative on an interval
  implies equal values".
* `hasDerivAt_exp_mul`, `hasDerivAt_exp_neg_div` — derivatives of the exponential profiles that
  solve the book's convective–diffusive equations in planar and spherical geometry.
* `hasDerivAt_linear_ode_solution`, `linear_ode_unique`, `linear_ode_unique_zero`,
  `linear_ode_homog` — the solution `(f₀ + b/a) e^{a(t − t₀)} − b/a` of `f' = a f + b`
  (`a ≠ 0`), and the uniqueness of the solutions of the linear first-order equations
  `f' = a f + b`, `f' = b`, and `f' = a f` on an interval.
* `affine_of_deriv2_zero`, `affine_interp_of_deriv2_zero` — a solution of `d²u/dx² = 0` on
  `[a, b]` is affine, the linear interpolation of its end values.
* `lt_of_hasDerivAt_pos`, `le_of_hasDerivAt_nonneg` — monotonicity from the sign of the
  derivative: by the mean value theorem, a positive (nonnegative) derivative on `(a, b)` gives
  `f a < f b` (`f a ≤ f b`).
* `eq_zero_of_deriv_eq_self`, `rate_deriv_profile`, `eq_zero_of_deriv_eq_mul_self` — a growing
  exponential mode with a finite limit at `+∞` vanishes; for `H' = cH` this goes through
  `H(b)e^{−cb} = H(a)e^{−ca}`.
* `scaled_coordinate_deriv` — the chain rule for a scaled coordinate `x̃ = x/L`.
* `iff_of_sub_eq_mul` — a criterion for two equations to be equivalent.
* `right_pos_of_mul_pos`, `log_tendsto_atBot_zero_right`, `tendsto_div_atBot_zero`,
  `exp_lt_one_of_lt_zero`, `one_lt_exp_of_zero_lt` — the sign of a factor of a positive
  product, the limit of `log` at `0⁺`, a quotient with a denominator tending to `−∞`, and the
  comparison of `exp` with `1`.
-/

/-- Clear denominators with `field_simp`, then close the goal with `ring1` if a goal remains.
Falls back to `ring1` alone when there is nothing for `field_simp` to do. `field_simp` uses the
default simp set, whose lemmas `mul_eq_mul_left_iff` and `mul_eq_mul_right_iff` turn
`a * b = a * c` into `b = c ∨ a = 0` when both sides share a factor; the next alternatives leave
those lemmas out or take the left disjunct. If nothing works, the error shows the goal that
`field_simp` left. -/
macro "field_simp_ring" : tactic =>
  `(tactic| first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1
    | (field_simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring1)
    | (field_simp; (repeat' left); ring1)
    | (field_simp; fail "field_simp_ring: ring1 cannot close the goal left by field_simp")
    | fail "field_simp_ring: field_simp makes no progress and ring1 fails")

namespace LawCP

/-! ### Squares and square roots -/

/-- Two nonnegative reals with equal squares are equal. -/
theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith

/-- A nonnegative number whose square is `x` is `√x`. -/
theorem eq_sqrt_of_sq_eq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = x) : a = Real.sqrt x := by
  rw [← h, Real.sqrt_sq ha]

/-- `(√x)² = x` for `x ≥ 0`, stated with `^ 2`. -/
theorem sqrt_sq_eq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx

/-- `(-b + s)/(2a)` is a root of `a x² + b x + c` whenever `s² = b² - 4ac` (`a ≠ 0`). -/
theorem quadratic_root_of_sq {a b c s : ℝ} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c = 0 := by
  have ht : 2 * a * ((-b + s) / (2 * a)) = -b + s := by field_simp_ring
  have h4 : 4 * a * (a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c) = 0 := by
    linear_combination (2 * a * ((-b + s) / (2 * a)) + b + s) * ht + hs
  exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero four_ne_zero ha)

/-- The root `(-b + √(b² - 4ac))/(2a)` of a quadratic with nonnegative discriminant. -/
theorem quadratic_root_plus {a b c : ℝ} (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) ^ 2
      + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + c = 0 :=
  quadratic_root_of_sq ha (Real.sq_sqrt hd)

/-- The root `(-b - √(b² - 4ac))/(2a)` of a quadratic with nonnegative discriminant. -/
theorem quadratic_root_minus {a b c : ℝ} (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    a * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) ^ 2
      + b * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + c = 0 := by
  have hs : (-Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [neg_sq]
    exact Real.sq_sqrt hd
  have h := quadratic_root_of_sq ha hs
  rw [show -b + -Real.sqrt (b ^ 2 - 4 * a * c) = -b - Real.sqrt (b ^ 2 - 4 * a * c) by ring] at h
  exact h

/-- Every root of `a x² + b x + c = 0` (with `a ≠ 0`) satisfies `(2ax + b)² = b² - 4ac`. -/
theorem quadratic_root_sq {a b c x : ℝ} (h : a * x ^ 2 + b * x + c = 0) :
    (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
  linear_combination 4 * a * h

/-! ### Products of powers -/

/-- A finite product of real powers of positive numbers is the exponential of a sum:
`∏ pᵢ ^ aᵢ = exp (∑ aᵢ ln pᵢ)`. This is how products such as `∏ pᵢ^(ν″ᵢ-ν′ᵢ)` in the
equilibrium constants are handled. -/
theorem prod_rpow_eq_exp_sum {ι : Type*} (s : Finset ι) {p a : ι → ℝ}
    (hp : ∀ i ∈ s, 0 < p i) :
    ∏ i ∈ s, p i ^ a i = Real.exp (∑ i ∈ s, a i * Real.log (p i)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Real.rpow_def_of_pos (hp i hi), mul_comm]

/-- `ln (∏ pᵢ ^ aᵢ) = ∑ aᵢ ln pᵢ` for positive `pᵢ`. -/
theorem log_prod_rpow {ι : Type*} (s : Finset ι) {p a : ι → ℝ} (hp : ∀ i ∈ s, 0 < p i) :
    Real.log (∏ i ∈ s, p i ^ a i) = ∑ i ∈ s, a i * Real.log (p i) := by
  rw [prod_rpow_eq_exp_sum s hp, Real.log_exp]

/-! ### Constancy from a vanishing derivative -/

/-- Mean value theorem: a function with zero derivative at every point of `[a, b]` takes the
same value at both ends. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f 0 x) : f a = f b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) h
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
    have h2 : (f b - f a) / (b - a) = 0 := hc.symm
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hba

/-- A function whose derivative vanishes on all of `ℝ` is constant. -/
theorem eq_of_hasDerivAt_zero' {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (a b : ℝ) :
    f a = f b := by
  rcases le_total a b with h | h
  · exact eq_of_hasDerivAt_zero h fun x _ => hf x
  · exact (eq_of_hasDerivAt_zero h fun x _ => hf x).symm

/-! ### Exponential profiles -/

/-- `d/dx exp(m x) = m exp(m x)`. -/
theorem hasDerivAt_exp_mul (m x : ℝ) :
    HasDerivAt (fun y => Real.exp (m * y)) (m * Real.exp (m * x)) x := by
  have h := ((hasDerivAt_id x).const_mul m).exp
  simp only [id, mul_one] at h
  exact h.congr_deriv (mul_comm _ _)

/-- `d/dr exp(-m/r) = (m/r²) exp(-m/r)` for `r ≠ 0`. This profile solves the spherically
symmetric convective–diffusive equation `d/dr (r² dβ/dr) = m dβ/dr` of droplet problems. -/
theorem hasDerivAt_exp_neg_div (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => Real.exp (-m / s)) (m / r ^ 2 * Real.exp (-m / r)) r := by
  have h1 : HasDerivAt (fun s : ℝ => -m / s) (m / r ^ 2) r := by
    have h := (hasDerivAt_inv hr).const_mul (-m)
    have e : (fun s : ℝ => -m / s) = fun s => -m * s⁻¹ := by
      funext s
      rw [div_eq_mul_inv]
    rw [e]
    exact h.congr_deriv (by rw [neg_mul_neg, div_eq_mul_inv])
  exact h1.exp.congr_deriv (mul_comm _ _)

/-! ### Linear first-order equations `f' = a f + b` -/

/-- The solution `(f₀ + b/a) e^{a(t − t₀)} − b/a` of `f' = a f + b` (`a ≠ 0`). -/
theorem hasDerivAt_linear_ode_solution {a : ℝ} (ha : a ≠ 0) (b f0 t0 t : ℝ) :
    HasDerivAt (fun t => (f0 + b / a) * Real.exp (a * (t - t0)) - b / a)
      (a * ((f0 + b / a) * Real.exp (a * (t - t0)) - b / a) + b) t := by
  have h1 := (((hasDerivAt_id' t).sub_const t0).const_mul a).exp.const_mul (f0 + b / a)
  have h2 := h1.sub_const (b / a)
  refine h2.congr_deriv ?_
  field_simp_ring

/-- Uniqueness for `f' = a f + b` (`a ≠ 0`): on `[t₀, t₁]` the solution is
`f(t₁) = (f(t₀) + b/a) e^{a(t₁ − t₀)} − b/a`. -/
theorem linear_ode_unique {f : ℝ → ℝ} {a b t0 t1 : ℝ} (ha : a ≠ 0) (h01 : t0 ≤ t1)
    (hf : ∀ t ∈ Set.Icc t0 t1, HasDerivAt f (a * f t + b) t) :
    f t1 = (f t0 + b / a) * Real.exp (a * (t1 - t0)) - b / a := by
  have hg : ∀ t ∈ Set.Icc t0 t1,
      HasDerivAt (fun t => (f t + b / a) * Real.exp (-a * (t - t0))) 0 t := by
    intro t ht
    have he := (((hasDerivAt_id' t).sub_const t0).const_mul (-a)).exp
    refine (((hf t ht).add_const (b / a)).mul he).congr_deriv ?_
    field_simp_ring
  have h := eq_of_hasDerivAt_zero h01 hg
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  rw [h, mul_assoc, ← Real.exp_add]
  have e : -a * (t1 - t0) + a * (t1 - t0) = 0 := by ring
  rw [e, Real.exp_zero, mul_one]
  ring

/-- Uniqueness for `f' = b` (the case `a = 0`): `f(t₁) = f(t₀) + b(t₁ − t₀)`. -/
theorem linear_ode_unique_zero {f : ℝ → ℝ} {b t0 t1 : ℝ} (h01 : t0 ≤ t1)
    (hf : ∀ t ∈ Set.Icc t0 t1, HasDerivAt f b t) :
    f t1 = f t0 + b * (t1 - t0) := by
  have hg : ∀ t ∈ Set.Icc t0 t1, HasDerivAt (fun t => f t - b * t) 0 t := by
    intro t ht
    exact ((hf t ht).sub ((hasDerivAt_id' t).const_mul b)).congr_deriv (by ring)
  have h : f t0 - b * t0 = f t1 - b * t1 :=
    eq_of_hasDerivAt_zero (f := fun t => f t - b * t) h01 hg
  linarith

/-- Uniqueness for `f' = a f` (any `a`, including `a = 0`): on `[t₀, t₁]`,
`f(t₁) = f(t₀) e^{a(t₁ − t₀)}`. -/
theorem linear_ode_homog {f : ℝ → ℝ} {a t0 t1 : ℝ} (h01 : t0 ≤ t1)
    (hf : ∀ t ∈ Set.Icc t0 t1, HasDerivAt f (a * f t) t) :
    f t1 = f t0 * Real.exp (a * (t1 - t0)) := by
  have hg : ∀ t ∈ Set.Icc t0 t1,
      HasDerivAt (fun t => f t * Real.exp (-a * (t - t0))) 0 t := by
    intro t ht
    have he := (((hasDerivAt_id' t).sub_const t0).const_mul (-a)).exp
    refine ((hf t ht).mul he).congr_deriv ?_
    ring
  have h : f t0 * Real.exp (-a * (t0 - t0)) = f t1 * Real.exp (-a * (t1 - t0)) :=
    eq_of_hasDerivAt_zero (f := fun t => f t * Real.exp (-a * (t - t0))) h01 hg
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  rw [h, mul_assoc, ← Real.exp_add]
  have e : -a * (t1 - t0) + a * (t1 - t0) = 0 := by ring
  rw [e, Real.exp_zero, mul_one]

/-- A function whose derivative `u'` has zero derivative on `[a, b]` is affine there:
`u(x) = u(a) + u'(a)(x − a)`. This is the solution of `d²u/dx² = 0`, used for every purely
diffusive planar region (for example Eqs. (6.1.2) and (6.1.4)). -/
theorem affine_of_deriv2_zero {u u' : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' 0 x) :
    ∀ x ∈ Set.Icc a b, u x = u a + u' a * (x - a) := by
  intro x hx
  have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hx.2
  have hconst : ∀ t ∈ Set.Icc a x, u' t = u' a := by
    intro t ht
    have hsub' : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl (ht.2.trans hx.2)
    exact (eq_of_hasDerivAt_zero (f := u') ht.1 fun s hs => hu' s (hsub' hs)).symm
  exact linear_ode_unique_zero (f := u) hx.1 fun t ht =>
    (hu t (hsub ht)).congr_deriv (hconst t ht)

/-- On `[a, b]`, a solution of `d²u/dx² = 0` is the linear interpolation of its end values:
`u(x) = u(a) + (u(b) − u(a))(x − a)/(b − a)`. -/
theorem affine_interp_of_deriv2_zero {u u' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' 0 x) :
    ∀ x ∈ Set.Icc a b, u x = u a + (u b - u a) * ((x - a) / (b - a)) := by
  intro x hx
  have hb := affine_of_deriv2_zero hu hu' b ⟨hab.le, le_rfl⟩
  have hx' := affine_of_deriv2_zero hu hu' x hx
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [hx', hb]
  field_simp_ring

/-! ### Monotonicity from the sign of the derivative -/

/-- Mean value theorem, strict form: if `f' > 0` on `(a, b)` and `f` is differentiable on
`[a, b]`, then `f a < f b`. -/
theorem lt_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    f a < f b := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have key : f b - f a = f' c * (b - a) := by
    rw [hcd]
    field_simp_ring
  have := mul_pos (hpos c hc) (sub_pos.mpr hab)
  linarith

/-- Mean value theorem, weak form: if `f' ≥ 0` on `(a, b)` and `f` is differentiable on
`[a, b]`, then `f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  have key : f b - f a = f' c * (b - a) := by
    rw [hcd]
    field_simp_ring
  have := mul_nonneg (hnn c hc) (sub_pos.mpr h).le
  linarith

/-! ### Growing exponential modes -/

/-- A solution of `G' = G` on all of `ℝ` that has a finite limit at `+∞` vanishes identically:
`G(x) = G(0) eˣ`, and the growing mode must be absent. This is the boundedness argument used to
discard `eˣ` terms downstream of a flame (for example Eq. (7.3.12)). -/
theorem eq_zero_of_deriv_eq_self {G : ℝ → ℝ} {L : ℝ} (hG : ∀ x, HasDerivAt G (G x) x)
    (hlim : Filter.Tendsto G Filter.atTop (nhds L)) : ∀ x, G x = 0 := by
  have hprof : ∀ x, G x = G 0 * Real.exp x := by
    intro x
    rcases le_total 0 x with hx | hx
    · have h := linear_ode_homog (f := G) (a := 1) hx fun t _ => by simpa using hG t
      simpa using h
    · have h := linear_ode_homog (f := G) (a := 1) hx fun t _ => by simpa using hG t
      have e : Real.exp (1 * (0 - x)) * Real.exp x = 1 := by
        rw [← Real.exp_add]
        simp
      calc G x = G x * (Real.exp (1 * (0 - x)) * Real.exp x) := by rw [e, mul_one]
        _ = (G x * Real.exp (1 * (0 - x))) * Real.exp x := by ring
        _ = G 0 * Real.exp x := by rw [← h]
  have h0 : Filter.Tendsto (fun x => G x * Real.exp (-x)) Filter.atTop (nhds (L * 0)) :=
    hlim.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hc : ∀ x, G x * Real.exp (-x) = G 0 := by
    intro x
    rw [hprof x, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h1 : Filter.Tendsto (fun _ : ℝ => G 0) Filter.atTop (nhds (L * 0)) :=
    h0.congr fun x => hc x
  have hG0 : G 0 = L * 0 := tendsto_nhds_unique tendsto_const_nhds h1
  intro x
  rw [hprof x, hG0, mul_zero, zero_mul]

/-- If `H' = cH` on `[a, b]`, then `H(b)e^{−cb} = H(a)e^{−ca}`. -/
theorem rate_deriv_profile {H : ℝ → ℝ} {c a b : ℝ} (hab : a ≤ b)
    (hH : ∀ x ∈ Set.Icc a b, HasDerivAt H (c * H x) x) :
    H b * Real.exp (-(c * b)) = H a * Real.exp (-(c * a)) := by
  have hE : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => H x * Real.exp (-(c * x))) 0 x := by
    intro x hx
    have he : HasDerivAt (fun x => Real.exp (-(c * x))) (-(c * Real.exp (-(c * x)))) x :=
      (((hasDerivAt_id' x).const_mul c).neg.exp).congr_deriv (by ring)
    exact ((hH x hx).mul he).congr_deriv (by ring)
  exact (eq_of_hasDerivAt_zero hab hE).symm

/-- A solution of `H' = cH` (`c > 0`) on `[0, ∞)` with a finite limit at `+∞` vanishes there: the
growing mode `e^{cx}` must be absent. -/
theorem eq_zero_of_deriv_eq_mul_self {H : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hH : ∀ x, 0 ≤ x → HasDerivAt H (c * H x) x)
    (hlim : Filter.Tendsto H Filter.atTop (nhds L)) : ∀ x, 0 ≤ x → H x = 0 := by
  have hprof : ∀ x, 0 ≤ x → H x * Real.exp (-(c * x)) = H 0 := by
    intro x hx
    have h := rate_deriv_profile (H := H) (c := c) hx fun s hs => hH s hs.1
    rw [h, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hexp : Filter.Tendsto (fun x => Real.exp (-(c * x))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc)
  have h0 : Filter.Tendsto (fun x => H x * Real.exp (-(c * x))) Filter.atTop (nhds (L * 0)) :=
    hlim.mul hexp
  have hconst : Filter.Tendsto (fun _ : ℝ => H 0) Filter.atTop (nhds (L * 0)) := by
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact hprof x hx
  have hH0 : H 0 = L * 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [mul_zero] at hH0
  intro x hx
  have h := hprof x hx
  rw [hH0] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact absurd h1 (Real.exp_pos _).ne'

/-! ### Scaled coordinates -/

/-- The chain rule for a scaled coordinate: if `dB/dx̃ = B'` at `x̃ = x/L`, then
`d/dx B(x/L) = B'/L`. Used for every nondimensionalization `x̃ = x/L`. -/
theorem scaled_coordinate_deriv {B : ℝ → ℝ} {B' L x : ℝ} (hB : HasDerivAt B B' (x / L)) :
    HasDerivAt (fun x => B (x / L)) (B' / L) x := by
  have h2 : HasDerivAt (fun x : ℝ => x / L) (1 / L) x := (hasDerivAt_id' x).div_const L
  have h : HasDerivAt (fun x => B (x / L)) (B' * (1 / L)) x := hB.comp x h2
  exact h.congr_deriv (mul_one_div B' L)

/-! ### Equivalent equations -/

/-- Two equations are equivalent when the difference of the sides of the first is a nonzero
multiple of the difference of the sides of the second. -/
theorem iff_of_sub_eq_mul {A B C D K : ℝ} (hK : K ≠ 0) (h : A - B = K * (C - D)) :
    A = B ↔ C = D := by
  constructor
  · intro hAB
    have h2 : K * (C - D) = 0 := by rw [← h, hAB, sub_self]
    have h3 := (mul_eq_zero.mp h2).resolve_left hK
    linear_combination h3
  · intro hCD
    have h2 : A - B = 0 := by rw [h, hCD, sub_self, mul_zero]
    linear_combination h2

/-! ### Signs and limits -/

/-- If `0 < a` and `0 < a b`, then `0 < b`. -/
theorem right_pos_of_mul_pos {a b : ℝ} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  by_contra hb
  push_neg at hb
  nlinarith

/-- `log x → −∞` as `x → 0⁺`. -/
theorem log_tendsto_atBot_zero_right :
    Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  refine Real.tendsto_log_nhdsWithin_zero.mono_left (nhdsWithin_mono _ ?_)
  intro x hx
  rw [Set.mem_Ioi] at hx
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact hx.ne'

/-- If `f → a` and `g → −∞`, then `f/g → 0`. -/
theorem tendsto_div_atBot_zero {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Filter.Tendsto f l (nhds a)) (hg : Filter.Tendsto g l Filter.atBot) :
    Filter.Tendsto (fun x => f x / g x) l (nhds 0) := by
  have h := (hf.div_atTop (Filter.tendsto_neg_atBot_atTop.comp hg)).neg
  rw [neg_zero] at h
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply]
  ring

/-- `exp x < 1` for `x < 0`. -/
theorem exp_lt_one_of_lt_zero {x : ℝ} (h : x < 0) : Real.exp x < 1 :=
  (Real.exp_lt_exp.mpr h).trans_eq Real.exp_zero

/-- `1 < exp x` for `0 < x`. -/
theorem one_lt_exp_of_zero_lt {x : ℝ} (h : 0 < x) : 1 < Real.exp x :=
  Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr h)

end LawCP
