import PopeTF.Attr

/-!
# Cartesian tensors in three dimensions (Pope, Appendix A)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Shared definitions for the whole formalization: the Kronecker delta, the alternating symbol, and
the algebra of vectors and second-order tensors. Vectors are functions `Fin 3 → ℝ` (`Vec`) and
second-order tensors are `3 × 3` matrices (`Ten`). The book's suffixes 1, 2, 3 are the indices
`0`, `1`, `2` here, and every sum implied by the summation convention is written out with `∑`.

## Main results

* `kd` — the Kronecker delta `δᵢⱼ` (`kd i j`), Eq. (A.1).
* `eps` — the alternating symbol `εᵢⱼₖ` (`eps i j k`), Eq. (A.56).
* `dot`, `cross`, `nsq` — dot product, cross product (Eqs. (A.57)–(A.58)), and `|u|²`.
* `symPart`, `antiPart`, `devPart`, `ddot` — symmetric, antisymmetric, and deviatoric parts of
  a second-order tensor, and the double contraction `AᵢⱼBᵢⱼ`.
* `axial` — the vector `−εᵢⱼₖWⱼₖ` of an antisymmetric tensor (Eq. (2.73)).
* `spin`, `spin_axial`, `axial_spin` — the antisymmetric tensor `−½εᵢⱼₖvₖ` of a vector
  (Eq. (2.74)); for antisymmetric tensors Eqs. (2.73) and (2.74) invert each other.
* `sum_kd_mul`, `eps_eps`, `eps_eps_six` — the substitution rule `δᵢⱼxⱼ = xᵢ`, Eq. (A.6); the
  `ε–δ` identity `εᵢⱼₖεₗₘₖ = δᵢₗδⱼₘ − δᵢₘδⱼₗ`, Eq. (A.69); and `εᵢⱼₖεᵢⱼₖ = 6`, Eq. (A.70).
* `cross_cross`, `nsq_cross` — the vector triple product `u × (v × w) = v (u · w) − w (u · v)`
  and Lagrange's identity `|u × v|² = |u|²|v|² − (u · v)²`.

## Implementation notes

The values of `kd` and `eps` at numeral indices are `simp` lemmas (also in the simp set
`pope_idx`), so after `fin_cases` a `simp` call evaluates any component expression. Identities
with free indices are proved over `ℤ` by `decide` and then cast to `ℝ`. The tactic `field_ring`
clears denominators with `field_simp` and then closes the goal with `ring`.
-/

/-- Clear denominators with `field_simp`, then close the goal with `ring` if one remains. -/
macro "field_ring" : tactic => `(tactic|
  ((try simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
      show (4 : ℕ) - 1 = 3 from rfl, pow_one, Nat.cast_ofNat]);
    first
    | done
    | (field_simp; done)
    | (field_simp; ring1)
    | ring1
    | (field_simp; ring_nf; done)
    | (ring_nf; done)))

noncomputable section

namespace PopeTF

/-- Three-component vectors. -/
abbrev Vec := Fin 3 → ℝ

/-- Second-order tensors, stored as `3 × 3` matrices of components. -/
abbrev Ten := Matrix (Fin 3) (Fin 3) ℝ

/-! ### The Kronecker delta and the alternating symbol -/

/-- The Kronecker delta with integer values. -/
def kdZ (i j : Fin 3) : ℤ := if i = j then 1 else 0

/-- The Kronecker delta `δᵢⱼ`, Eq. (A.1). -/
def kd (i j : Fin 3) : ℝ := (kdZ i j : ℝ)

/-- The alternating symbol with integer values. -/
def epsZ (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- The alternating symbol `εᵢⱼₖ`, Eq. (A.56): `1` for cyclic, `−1` for anticyclic, and `0`
for other `(i, j, k)`. -/
def eps (i j k : Fin 3) : ℝ := (epsZ i j k : ℝ)

@[simp, pope_idx] theorem kd_0_0 : kd 0 0 = 1 := by
  simp [kd, show kdZ 0 0 = 1 by decide]

@[simp, pope_idx] theorem kd_0_1 : kd 0 1 = 0 := by
  simp [kd, show kdZ 0 1 = 0 by decide]

@[simp, pope_idx] theorem kd_0_2 : kd 0 2 = 0 := by
  simp [kd, show kdZ 0 2 = 0 by decide]

@[simp, pope_idx] theorem kd_1_0 : kd 1 0 = 0 := by
  simp [kd, show kdZ 1 0 = 0 by decide]

@[simp, pope_idx] theorem kd_1_1 : kd 1 1 = 1 := by
  simp [kd, show kdZ 1 1 = 1 by decide]

@[simp, pope_idx] theorem kd_1_2 : kd 1 2 = 0 := by
  simp [kd, show kdZ 1 2 = 0 by decide]

@[simp, pope_idx] theorem kd_2_0 : kd 2 0 = 0 := by
  simp [kd, show kdZ 2 0 = 0 by decide]

@[simp, pope_idx] theorem kd_2_1 : kd 2 1 = 0 := by
  simp [kd, show kdZ 2 1 = 0 by decide]

@[simp, pope_idx] theorem kd_2_2 : kd 2 2 = 1 := by
  simp [kd, show kdZ 2 2 = 1 by decide]

@[simp, pope_idx] theorem eps_0_0_0 : eps 0 0 0 = 0 := by
  simp [eps, show epsZ 0 0 0 = 0 by decide]

@[simp, pope_idx] theorem eps_0_0_1 : eps 0 0 1 = 0 := by
  simp [eps, show epsZ 0 0 1 = 0 by decide]

@[simp, pope_idx] theorem eps_0_0_2 : eps 0 0 2 = 0 := by
  simp [eps, show epsZ 0 0 2 = 0 by decide]

@[simp, pope_idx] theorem eps_0_1_0 : eps 0 1 0 = 0 := by
  simp [eps, show epsZ 0 1 0 = 0 by decide]

@[simp, pope_idx] theorem eps_0_1_1 : eps 0 1 1 = 0 := by
  simp [eps, show epsZ 0 1 1 = 0 by decide]

@[simp, pope_idx] theorem eps_0_1_2 : eps 0 1 2 = 1 := by
  simp [eps, show epsZ 0 1 2 = 1 by decide]

@[simp, pope_idx] theorem eps_0_2_0 : eps 0 2 0 = 0 := by
  simp [eps, show epsZ 0 2 0 = 0 by decide]

@[simp, pope_idx] theorem eps_0_2_1 : eps 0 2 1 = -1 := by
  simp [eps, show epsZ 0 2 1 = -1 by decide]

@[simp, pope_idx] theorem eps_0_2_2 : eps 0 2 2 = 0 := by
  simp [eps, show epsZ 0 2 2 = 0 by decide]

@[simp, pope_idx] theorem eps_1_0_0 : eps 1 0 0 = 0 := by
  simp [eps, show epsZ 1 0 0 = 0 by decide]

@[simp, pope_idx] theorem eps_1_0_1 : eps 1 0 1 = 0 := by
  simp [eps, show epsZ 1 0 1 = 0 by decide]

@[simp, pope_idx] theorem eps_1_0_2 : eps 1 0 2 = -1 := by
  simp [eps, show epsZ 1 0 2 = -1 by decide]

@[simp, pope_idx] theorem eps_1_1_0 : eps 1 1 0 = 0 := by
  simp [eps, show epsZ 1 1 0 = 0 by decide]

@[simp, pope_idx] theorem eps_1_1_1 : eps 1 1 1 = 0 := by
  simp [eps, show epsZ 1 1 1 = 0 by decide]

@[simp, pope_idx] theorem eps_1_1_2 : eps 1 1 2 = 0 := by
  simp [eps, show epsZ 1 1 2 = 0 by decide]

@[simp, pope_idx] theorem eps_1_2_0 : eps 1 2 0 = 1 := by
  simp [eps, show epsZ 1 2 0 = 1 by decide]

@[simp, pope_idx] theorem eps_1_2_1 : eps 1 2 1 = 0 := by
  simp [eps, show epsZ 1 2 1 = 0 by decide]

@[simp, pope_idx] theorem eps_1_2_2 : eps 1 2 2 = 0 := by
  simp [eps, show epsZ 1 2 2 = 0 by decide]

@[simp, pope_idx] theorem eps_2_0_0 : eps 2 0 0 = 0 := by
  simp [eps, show epsZ 2 0 0 = 0 by decide]

@[simp, pope_idx] theorem eps_2_0_1 : eps 2 0 1 = 1 := by
  simp [eps, show epsZ 2 0 1 = 1 by decide]

@[simp, pope_idx] theorem eps_2_0_2 : eps 2 0 2 = 0 := by
  simp [eps, show epsZ 2 0 2 = 0 by decide]

@[simp, pope_idx] theorem eps_2_1_0 : eps 2 1 0 = -1 := by
  simp [eps, show epsZ 2 1 0 = -1 by decide]

@[simp, pope_idx] theorem eps_2_1_1 : eps 2 1 1 = 0 := by
  simp [eps, show epsZ 2 1 1 = 0 by decide]

@[simp, pope_idx] theorem eps_2_1_2 : eps 2 1 2 = 0 := by
  simp [eps, show epsZ 2 1 2 = 0 by decide]

@[simp, pope_idx] theorem eps_2_2_0 : eps 2 2 0 = 0 := by
  simp [eps, show epsZ 2 2 0 = 0 by decide]

@[simp, pope_idx] theorem eps_2_2_1 : eps 2 2 1 = 0 := by
  simp [eps, show epsZ 2 2 1 = 0 by decide]

@[simp, pope_idx] theorem eps_2_2_2 : eps 2 2 2 = 0 := by
  simp [eps, show epsZ 2 2 2 = 0 by decide]

/-! ### Indices produced by `fin_cases`

`fin_cases i` on `i : Fin 3` produces the indices `⟨0, h⟩`, `⟨1, h⟩`, `⟨2, h⟩`. These lemmas
rewrite them to the numerals `0`, `1`, `2`, so that the values of `kd` and `eps` above apply.
They are in the simp set `pope_idx`, which `field_expand` uses. -/

@[simp, pope_idx] theorem fin3_mk_zero (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl

@[simp, pope_idx] theorem fin3_mk_one (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl

@[simp, pope_idx] theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- Case analysis on `Fin 3` with numeral cases: `refine fin3_ind ?_ ?_ ?_` turns a goal
`∀ i, P i` into `P 0`, `P 1`, `P 2`. -/
theorem fin3_ind {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- `δᵢᵢ` (no sum) is one. -/
@[simp] theorem kd_self (i : Fin 3) : kd i i = 1 := by
  simp [kd, kdZ]

theorem kd_of_ne {i j : Fin 3} (h : i ≠ j) : kd i j = 0 := by
  simp [kd, kdZ, h]

/-- The Kronecker delta is symmetric. -/
theorem kd_comm (i j : Fin 3) : kd i j = kd j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [kd_of_ne h, kd_of_ne (Ne.symm h)]

/-- The substitution rule, Eq. (A.6): `δᵢⱼxⱼ = xᵢ`. -/
theorem sum_kd_mul (i : Fin 3) (x : Fin 3 → ℝ) : ∑ j, kd i j * x j = x i := by
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- The substitution rule with the delta on the right: `xⱼδⱼᵢ = xᵢ`. -/
theorem sum_mul_kd (i : Fin 3) (x : Fin 3 → ℝ) : ∑ j, x j * kd j i = x i := by
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Eq. (A.7): `δᵢᵢ = 3`. -/
theorem sum_kd_self : ∑ i : Fin 3, kd i i = 3 := by
  simp only [Fin.sum_univ_three, kd_0_0, kd_1_1, kd_2_2]; norm_num

/-- Eq. (A.8): `δᵢⱼδⱼₖ = δᵢₖ`. -/
theorem sum_kd_kd (i k : Fin 3) : ∑ j, kd i j * kd j k = kd i k :=
  sum_kd_mul i (fun j => kd j k)

theorem epsZ_cyclic : ∀ i j k : Fin 3, epsZ i j k = epsZ j k i := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem epsZ_swap : ∀ i j k : Fin 3, epsZ j i k = -epsZ i j k := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem epsZ_swap23 : ∀ i j k : Fin 3, epsZ i k j = -epsZ i j k := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem epsZ_diag : ∀ i k : Fin 3, epsZ i i k = 0 := by
  intro i k; fin_cases i <;> fin_cases k <;> decide

theorem epsZ_diag23 : ∀ i j : Fin 3, epsZ i j j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem epsZ_diag13 : ∀ i j : Fin 3, epsZ i j i = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem epsZ_epsZ : ∀ i j l m : Fin 3,
    epsZ i j 0 * epsZ l m 0 + epsZ i j 1 * epsZ l m 1 + epsZ i j 2 * epsZ l m 2
      = kdZ i l * kdZ j m - kdZ i m * kdZ j l := by
  intro i j l m
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> decide

/-- Eq. (A.67): `εᵢⱼₖ = εⱼₖᵢ`. -/
theorem eps_cyclic (i j k : Fin 3) : eps i j k = eps j k i := by
  unfold eps; rw [epsZ_cyclic i j k]

/-- Eq. (A.67): `εᵢⱼₖ = εₖᵢⱼ`. -/
theorem eps_cyclic' (i j k : Fin 3) : eps i j k = eps k i j := by
  rw [eps_cyclic k i j]

/-- Eq. (A.67): `εⱼᵢₖ = −εᵢⱼₖ`. -/
theorem eps_swap (i j k : Fin 3) : eps j i k = -eps i j k := by
  unfold eps; rw [epsZ_swap i j k, Int.cast_neg]

/-- Exchanging the last two suffixes changes the sign. -/
theorem eps_swap23 (i j k : Fin 3) : eps i k j = -eps i j k := by
  unfold eps; rw [epsZ_swap23 i j k, Int.cast_neg]

/-- Eq. (A.68): `εᵢᵢₖ = 0` (for each `i`, hence also summed). -/
theorem eps_diag (i k : Fin 3) : eps i i k = 0 := by
  unfold eps; rw [epsZ_diag i k, Int.cast_zero]

theorem eps_diag23 (i j : Fin 3) : eps i j j = 0 := by
  unfold eps; rw [epsZ_diag23 i j, Int.cast_zero]

theorem eps_diag13 (i j : Fin 3) : eps i j i = 0 := by
  unfold eps; rw [epsZ_diag13 i j, Int.cast_zero]

/-- Eq. (A.68) with the implied sum: `εᵢᵢₖ = 0`. -/
theorem sum_eps_diag (k : Fin 3) : ∑ i, eps i i k = 0 := by
  simp [eps_diag]

/-- Eq. (A.69), the `ε–δ` identity: `εᵢⱼₖεₗₘₖ = δᵢₗδⱼₘ − δᵢₘδⱼₗ`. -/
theorem eps_eps (i j l m : Fin 3) :
    ∑ k, eps i j k * eps l m k = kd i l * kd j m - kd i m * kd j l := by
  simp only [Fin.sum_univ_three, eps, kd]
  exact_mod_cast epsZ_epsZ i j l m

/-- The `ε–δ` identity with the contracted suffix first: `εₖᵢⱼεₖₗₘ = δᵢₗδⱼₘ − δᵢₘδⱼₗ`. -/
theorem eps_eps' (i j l m : Fin 3) :
    ∑ k, eps k i j * eps k l m = kd i l * kd j m - kd i m * kd j l := by
  rw [← eps_eps i j l m]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eps_cyclic k i j, eps_cyclic k l m]

/-- Two contractions: `εᵢⱼₖεₗⱼₖ = 2δᵢₗ`. -/
theorem eps_eps_two (i l : Fin 3) : ∑ j, ∑ k, eps i j k * eps l j k = 2 * kd i l := by
  have h : ∀ j, ∑ k, eps i j k * eps l j k = kd i l * kd j j - kd i j * kd j l :=
    fun j => eps_eps i j l j
  simp only [h]
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Eq. (A.70): `εᵢⱼₖεᵢⱼₖ = 6`. -/
theorem eps_eps_six : ∑ i, ∑ j, ∑ k, eps i j k * eps i j k = 6 := by
  have h : ∀ i, ∑ j, ∑ k, eps i j k * eps i j k = 2 * kd i i := fun i => eps_eps_two i i
  simp only [h, kd_self, Fin.sum_univ_three]; norm_num

/-! ### Vectors -/

/-- The dot product `u · v = uᵢvᵢ`, Eq. (A.10). -/
def dot (u v : Vec) : ℝ := ∑ i, u i * v i

/-- The squared magnitude `|u|² = uᵢuᵢ`. -/
def nsq (u : Vec) : ℝ := dot u u

/-- The cross product, Eqs. (A.57)–(A.58): `(u × v)ᵢ = εᵢⱼₖuⱼvₖ`. -/
def cross (u v : Vec) : Vec := fun i => ∑ j, ∑ k, eps i j k * u j * v k

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem nsq_nonneg (u : Vec) : 0 ≤ nsq u := by
  unfold nsq dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

/-- Eq. (A.59): the first component of `u × v`. -/
theorem cross_zero (u v : Vec) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp only [cross, Fin.sum_univ_three, pope_idx]; ring

theorem cross_one (u v : Vec) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp only [cross, Fin.sum_univ_three, pope_idx]; ring

theorem cross_two (u v : Vec) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp only [cross, Fin.sum_univ_three, pope_idx]; ring

theorem dot_expand (u v : Vec) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [dot, Fin.sum_univ_three]

/-- The cross product is anticommutative. -/
theorem cross_anticomm (u v : Vec) : cross u v = -cross v u := by
  funext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two] <;> ring

/-- `u × u = 0`. -/
theorem cross_self (u : Vec) : cross u u = 0 := by
  funext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two] <;> ring

/-- `u · (u × v) = 0`: the cross product is normal to its factors. -/
theorem dot_cross_self (u v : Vec) : dot u (cross u v) = 0 := by
  rw [dot_expand, cross_zero, cross_one, cross_two]; ring

/-- The scalar triple product is cyclic: `u · (v × w) = v · (w × u)`. -/
theorem triple_cyclic (u v w : Vec) : dot u (cross v w) = dot v (cross w u) := by
  rw [dot_expand, dot_expand, cross_zero, cross_one, cross_two, cross_zero, cross_one,
    cross_two]; ring

/-- The vector triple product: `u × (v × w) = v (u · w) − w (u · v)`. -/
theorem cross_cross (u v w : Vec) (i : Fin 3) :
    cross u (cross v w) i = v i * dot u w - w i * dot u v := by
  fin_cases i <;>
    simp [cross_zero, cross_one, cross_two, dot_expand] <;> ring

/-- Lagrange's identity: `|u × v|² = |u|²|v|² − (u · v)²`. -/
theorem nsq_cross (u v : Vec) : nsq (cross u v) = nsq u * nsq v - dot u v ^ 2 := by
  unfold nsq
  rw [dot_expand, dot_expand, dot_expand, dot_expand, cross_zero, cross_one, cross_two]; ring

/-! ### Second-order tensors -/

/-- The symmetric part `½(Aᵢⱼ + Aⱼᵢ)`. -/
def symPart (A : Ten) : Ten := fun i j => (A i j + A j i) / 2

/-- The antisymmetric part `½(Aᵢⱼ − Aⱼᵢ)`. -/
def antiPart (A : Ten) : Ten := fun i j => (A i j - A j i) / 2

/-- The double contraction `A : B = AᵢⱼBᵢⱼ`. -/
def ddot (A B : Ten) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The trace `Aᵢᵢ`. -/
def tr (A : Ten) : ℝ := ∑ i, A i i

/-- The deviatoric part `Aᵢⱼ − ⅓Aₖₖδᵢⱼ`. -/
def devPart (A : Ten) : Ten := fun i j => A i j - tr A / 3 * kd i j

/-- The tensor product `uᵢvⱼ`. -/
def outer (u v : Vec) : Ten := fun i j => u i * v j

/-- The vector `vᵢ = −εᵢⱼₖWⱼₖ` of a second-order tensor (for `W = Ω` this is the vorticity,
Eq. (2.73)). -/
def axial (W : Ten) : Vec := fun i => -∑ j, ∑ k, eps i j k * W j k

/-- The antisymmetric tensor `−½εᵢⱼₖvₖ` of a vector (Eq. (2.74)). -/
def spin (v : Vec) : Ten := fun i j => -(∑ k, eps i j k * v k) / 2

theorem tr_expand (A : Ten) : tr A = A 0 0 + A 1 1 + A 2 2 := by
  simp only [tr, Fin.sum_univ_three]

theorem ddot_expand (A B : Ten) :
    ddot A B = A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 0 2 * B 0 2
      + A 1 0 * B 1 0 + A 1 1 * B 1 1 + A 1 2 * B 1 2
      + A 2 0 * B 2 0 + A 2 1 * B 2 1 + A 2 2 * B 2 2 := by
  simp only [ddot, Fin.sum_univ_three]; ring

/-- Every tensor is the sum of its symmetric and antisymmetric parts (cf. Eq. (2.69)). -/
theorem sym_add_anti (A : Ten) (i j : Fin 3) : A i j = symPart A i j + antiPart A i j := by
  simp only [symPart, antiPart]; ring

theorem symPart_symm (A : Ten) (i j : Fin 3) : symPart A i j = symPart A j i := by
  simp only [symPart]; ring

theorem antiPart_anti (A : Ten) (i j : Fin 3) : antiPart A i j = -antiPart A j i := by
  simp only [antiPart]; ring

/-- The double contraction of a symmetric and an antisymmetric tensor vanishes. -/
theorem ddot_sym_anti (S W : Ten) (hS : ∀ i j, S i j = S j i) (hW : ∀ i j, W i j = -W j i) :
    ddot S W = 0 := by
  have h00 : W 0 0 = 0 := by have := hW 0 0; linarith
  have h11 : W 1 1 = 0 := by have := hW 1 1; linarith
  have h22 : W 2 2 = 0 := by have := hW 2 2; linarith
  rw [ddot_expand, hS 1 0, hS 2 0, hS 2 1, hW 1 0, hW 2 0, hW 2 1, h00, h11, h22]
  ring

theorem tr_devPart (A : Ten) : tr (devPart A) = 0 := by
  simp only [tr_expand, devPart, kd_0_0, kd_1_1, kd_2_2]; ring

/-- Eq. (2.74) inverts Eq. (2.73): for antisymmetric `W`, `Wᵢⱼ = −½εᵢⱼₖ(−εₖₗₘWₗₘ)`. -/
theorem spin_axial (W : Ten) (hW : ∀ i j, W i j = -W j i) : spin (axial W) = W := by
  have h00 := hW 0 0; have h11 := hW 1 1; have h22 := hW 2 2
  have h10 := hW 1 0; have h20 := hW 2 0; have h21 := hW 2 1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [spin, axial, Fin.sum_univ_three] <;> linarith

/-- Eq. (2.73) inverts Eq. (2.74): `−εᵢⱼₖ(−½εⱼₖₗvₗ) = vᵢ`. -/
theorem axial_spin (v : Vec) : axial (spin v) = v := by
  funext i
  fin_cases i <;> simp [spin, axial, Fin.sum_univ_three] <;> ring

end PopeTF
