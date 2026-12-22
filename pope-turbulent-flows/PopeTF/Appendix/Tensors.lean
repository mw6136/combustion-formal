import PopeTF.Basic

/-!
# Cartesian tensors and second-order tensors (Pope, Appendices A and B)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Kronecker delta, the alternating symbol and the basic identities (A.6)–(A.8), (A.56)–(A.59)
and (A.67)–(A.70) are in `PopeTF.Basic`; this file adds the orthogonality of the direction
cosines, the frame invariance of the dot product and of the contraction, the reflection of `ε`,
and the decomposition, principal invariants and Cayley–Hamilton theorem of second-order tensors.

## Main results

Appendix A:

* `direction_cosines` — Eqs. (A.12)–(A.14): `aᵢⱼaᵢₖ = δⱼₖ` implies `aⱼᵢaₖᵢ = δⱼₖ`.
* `dot_invariant`, `trace_invariant` — Eq. (A.17), Section A.2 and rule 12 of Section A.5: the
  dot product and the contraction `bᵢᵢ` are the same in all Cartesian frames (they are
  zeroth-order tensors).
* `eps_reflection` — Eqs. (A.62)–(A.63): `ε` changes sign under a reflection (a pseudo-tensor).
* `epsZ_epsZ_det`, `eps_eps_det` — Exercise A.14, Eq. (A.74): `εᵢⱼₖεₗₘₙ` is the determinant of
  the Kronecker deltas.

Appendix B:

* `iso_dev_decomp`, `dev_sym_anti` — Eqs. (B.3)–(B.13): a second-order tensor is the sum of its
  isotropic, symmetric deviatoric, and antisymmetric parts.
* `inv1`, `inv2`, `inv3` — Eqs. (B.31)–(B.33): the principal invariants `I = tr S`,
  `II = ½[(tr S)² − tr S²]`, and `III = det S`.
* `invariants_det`, `principal_invariants` — Eqs. (B.31)–(B.36): `III` in terms of traces, and
  the invariants in principal axes.
* `characteristic_equation` — Eqs. (B.37)–(B.38): `det(λI − S) = λ³ − Iλ² + IIλ − III`.
* `cayley_hamilton`, `inverse_formula` — Eqs. (B.39)–(B.41): the Cayley–Hamilton theorem
  `S³ − IS² + IIS − III δ = 0`, and `S⁻¹ = (S² − IS + IIδ)/III` when `III ≠ 0`.
-/

noncomputable section

namespace PopeTF

/-! ### Appendix A -/

/-- Eqs. (A.12)–(A.14): if the direction cosines satisfy `aᵢⱼaᵢₖ = δⱼₖ` (i.e. `aᵀa = I`), then
also `aⱼᵢaₖᵢ = δⱼₖ` (`aaᵀ = I`). -/
theorem direction_cosines (a : Ten) (h : a.transpose * a = 1) : a * a.transpose = 1 :=
  Matrix.mul_eq_one_comm.mp h

/-- Eq. (A.17) and Section A.2 (dot products are zeroth-order tensors): under the change of frame
`x̄ₖ = aᵢₖxᵢ` with orthonormal direction cosines, the dot product is invariant: `ūⱼv̄ⱼ = uᵢvᵢ`. -/
theorem dot_invariant (a : Ten) (h : a * a.transpose = 1) (u v : Vec) :
    ∑ j, (∑ i, a i j * u i) * (∑ i, a i j * v i) = ∑ i, u i * v i := by
  have hh : ∀ i k, ∑ j, a i j * a k j = kd i k := by
    intro i k
    have := congrFun (congrFun h i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    rw [this]
    simp only [kd, kdZ]
    split_ifs <;> simp
  have e : ∑ j, (∑ i, a i j * u i) * (∑ i, a i j * v i)
      = ∑ i, ∑ k, u i * v k * ∑ j, a i j * a k j := by
    simp only [Fin.sum_univ_three]
    ring
  rw [e]
  simp only [hh]
  simp only [Fin.sum_univ_three, pope_idx]
  ring

/-- Rule 12 of Section A.5 for a second-order tensor: its contraction is invariant (a zeroth-order
tensor), `b'ₖₖ = aᵢₖaⱼₖbᵢⱼ = bᵢᵢ`. Pope's derivation of the rule for a third-order tensor, which
gives a first-order tensor, is `Cartesian.contract_third`. -/
theorem trace_invariant (a b : Ten) (h : a * a.transpose = 1) :
    Matrix.trace (a.transpose * b * a) = Matrix.trace b := by
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul]

/-- Eqs. (A.62)–(A.63): under the reflection `aᵢⱼ = −δᵢⱼ` the alternating symbol does not
transform as a third-order tensor: `aᵢₚaⱼ_qaₖᵣεᵢⱼₖ = −εₚqᵣ`. -/
theorem eps_reflection (p q r : Fin 3) :
    ∑ i, ∑ j, ∑ k, (-kd i p) * (-kd j q) * (-kd k r) * eps i j k = -eps p q r := by
  revert p q r
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx] <;> norm_num

/-- Exercise A.14, Eq. (A.74) over `ℤ`: `εᵢⱼₖεₗₘₙ` is the determinant of the Kronecker deltas. -/
theorem epsZ_epsZ_det : ∀ i j k l m n : Fin 3,
    epsZ i j k * epsZ l m n
      = kdZ i l * (kdZ j m * kdZ k n - kdZ j n * kdZ k m)
        - kdZ i m * (kdZ j l * kdZ k n - kdZ j n * kdZ k l)
        + kdZ i n * (kdZ j l * kdZ k m - kdZ j m * kdZ k l) := by
  intro i j k l m n
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    decide

/-- Exercise A.14, Eq. (A.74). -/
theorem eps_eps_det (i j k l m n : Fin 3) :
    eps i j k * eps l m n
      = kd i l * (kd j m * kd k n - kd j n * kd k m) - kd i m * (kd j l * kd k n - kd j n * kd k l)
        + kd i n * (kd j l * kd k m - kd j m * kd k l) := by
  simp only [eps, kd]
  exact_mod_cast epsZ_epsZ_det i j k l m n

/-! ### Appendix B -/

/-- Eqs. (B.3)–(B.8), (B.13): every second-order tensor is the sum of its isotropic part
`⅓bₗₗδᵢⱼ`, its symmetric deviatoric part and its antisymmetric part (their symmetries and the
tracelessness are `dev_sym_anti`). -/
theorem iso_dev_decomp (b : Ten) (i j : Fin 3) :
    b i j = tr b / 3 * kd i j + devPart (symPart b) i j + antiPart b i j := by
  have htr : tr (symPart b) = tr b := by
    simp only [tr_expand, symPart]
    ring
  have hd : devPart (symPart b) i j = symPart b i j - tr b / 3 * kd i j := by
    simp only [devPart]
    rw [htr]
  rw [hd]
  simp only [symPart, antiPart]
  ring

/-- Eqs. (B.9)–(B.12): the symmetric deviatoric part is symmetric and traceless, and the
antisymmetric part is antisymmetric. -/
theorem dev_sym_anti (b : Ten) (i j : Fin 3) :
    devPart (symPart b) i j = devPart (symPart b) j i ∧ tr (devPart (symPart b)) = 0 ∧
      antiPart b i j = -antiPart b j i := by
  refine ⟨?_, tr_devPart _, antiPart_anti b i j⟩
  simp only [devPart, symPart, kd_comm i j]
  ring

/-- The principal invariants of a second-order tensor, Eqs. (B.31)–(B.33). -/
noncomputable def inv1 (S : Ten) : ℝ := tr S

/-- The second principal invariant `II = ½[(tr S)² − tr S²]`. -/
noncomputable def inv2 (S : Ten) : ℝ := 1 / 2 * (tr S ^ 2 - tr (S * S))

/-- The third principal invariant `III = det S`. -/
noncomputable def inv3 (S : Ten) : ℝ := Matrix.det S

/-- Eq. (B.33): `III = det S = ⅓sᵢⱼsⱼₖsₖᵢ − ½sᵢᵢsⱼₖsₖⱼ + ⅙(sᵢᵢ)³`. -/
theorem invariants_det (S : Ten) :
    inv3 S = 1 / 3 * tr (S * S * S) - 1 / 2 * tr S * tr (S * S) + 1 / 6 * tr S ^ 3 := by
  simp only [inv3, Matrix.det_fin_three, tr_expand, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Eq. (B.36): in principal axes, `I = λ₁ + λ₂ + λ₃`, `II = λ₁λ₂ + λ₂λ₃ + λ₃λ₁`,
`III = λ₁λ₂λ₃`. -/
theorem principal_invariants (l : Fin 3 → ℝ) :
    inv1 (Matrix.diagonal l) = l 0 + l 1 + l 2 ∧
      inv2 (Matrix.diagonal l) = l 0 * l 1 + l 1 * l 2 + l 2 * l 0 ∧
      inv3 (Matrix.diagonal l) = l 0 * l 1 * l 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [inv1, tr_expand]
  · simp [inv2, tr_expand, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
    ring
  · rw [inv3, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Eqs. (B.37)–(B.38): the characteristic polynomial is
`det(λI − S) = λ³ − Iλ² + IIλ − III`. -/
theorem characteristic_equation (S : Ten) (x : ℝ) :
    Matrix.det (fun i j => x * kd i j - S i j : Ten)
      = x ^ 3 - inv1 S * x ^ 2 + inv2 S * x - inv3 S := by
  simp only [Matrix.det_fin_three, inv1, inv2, inv3, tr_expand, Matrix.mul_apply,
    Fin.sum_univ_three, pope_idx]
  ring

/-- Entries of `S²` and `S³` for a `3 × 3` tensor. -/
theorem sq_apply (S : Ten) (a b : Fin 3) :
    (S * S) a b = S a 0 * S 0 b + S a 1 * S 1 b + S a 2 * S 2 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

theorem cube_apply (S : Ten) (a b : Fin 3) :
    (S * S * S) a b = (S * S) a 0 * S 0 b + (S * S) a 1 * S 1 b + (S * S) a 2 * S 2 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
/-- Eq. (B.39), the Cayley–Hamilton theorem: `S³ − IS² + IIS − III δ = 0` (componentwise). -/
theorem cayley_hamilton (S : Ten) (i j : Fin 3) :
    (S * S * S) i j - inv1 S * (S * S) i j + inv2 S * S i j - inv3 S * kd i j = 0 := by
  have h1 : inv1 S = S 0 0 + S 1 1 + S 2 2 := tr_expand S
  have h2 : inv2 S = 1 / 2 * ((S 0 0 + S 1 1 + S 2 2) ^ 2
      - ((S * S) 0 0 + (S * S) 1 1 + (S * S) 2 2)) := by
    rw [inv2, tr_expand, tr_expand]
  have h3 : inv3 S = S 0 0 * S 1 1 * S 2 2 - S 0 0 * S 1 2 * S 2 1
      - S 0 1 * S 1 0 * S 2 2 + S 0 1 * S 1 2 * S 2 0
      + S 0 2 * S 1 0 * S 2 1 - S 0 2 * S 1 1 * S 2 0 := Matrix.det_fin_three S
  rw [h1, h2, h3]
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [cube_apply, sq_apply, pope_idx] <;> ring

/-- Eq. (B.41): hence `S·(S² − IS + IIδ) = III δ`, i.e. `S⁻¹ = (S² − IS + IIδ)/III` when
`III ≠ 0`. -/
theorem inverse_formula (S : Ten) (i j : Fin 3) :
    ∑ k, S i k * ((S * S) k j - inv1 S * S k j + inv2 S * kd k j) = inv3 S * kd i j := by
  have e1 : ∑ k, S i k * (S * S) k j = (S * S * S) i j := by
    rw [mul_assoc S S S, Matrix.mul_apply]
  have e2 : ∑ k, S i k * S k j = (S * S) i j := by
    rw [Matrix.mul_apply]
  have e3 : ∑ k, S i k * kd k j = S i j := sum_mul_kd j (fun k => S i k)
  have hsplit : ∑ k, S i k * ((S * S) k j - inv1 S * S k j + inv2 S * kd k j)
      = ∑ k, S i k * (S * S) k j - inv1 S * ∑ k, S i k * S k j
        + inv2 S * ∑ k, S i k * kd k j := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hsplit, e1, e2, e3]
  linear_combination cayley_hamilton S i j

end PopeTF
