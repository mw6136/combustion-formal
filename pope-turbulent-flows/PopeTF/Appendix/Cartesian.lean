import PopeTF.Appendix.Tensors
import PopeTF.Fields

/-!
# Cartesian tensors: frames, transformation rules, tensor fields (Pope, Appendices A and B)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

A second frame `E′` is given by an orthogonal matrix of direction cosines `a` (Eq. (A.11)):
`a i j` is the `i` component in `E` of the basis vector `e′ⱼ`, and `aᵀa = I`, `aaᵀ = I`
(Eqs. (A.13)–(A.14), (B.14)). Components of tensors transform by `tvec`, `tten`, `t3`, `tN`
(Eqs. (A.20), (A.23), (A.30), (A.32)); the theorems below show that tensor operations produce
tensors.

## Main results

Appendix A:

* `basis`, `basis_eq_one`, `basis_dot`, `vec_expansion`, `basis_dot_left` — Eqs. (A.1)–(A.5),
  (A.9): the basis vectors `eᵢ` are orthonormal, `x = eᵢxᵢ`, and `eⱼ · x = xⱼ`.
* `dirCos` — Eq. (A.11): the direction cosines `aᵢⱼ ≡ eᵢ · e′ⱼ`.
* `frame_vector`, `gradient_transform` — Eqs. (A.15)–(A.16), (A.19)–(A.21): a vector is the
  same in both frames, and the scalar gradient is a first-order tensor.
* `coordinate_derivatives` — Exercise A.3, Eq. (A.18): the derivatives of the coordinates, of
  `r = (x · x)^{1/2}`, and of the coordinates in one frame with respect to those in the other.
* `ten_expansion`, `frame_tensor`, `outer_transpose_sum`, `tten_transpose`, `tten_outer` —
  Eqs. (A.22)–(A.28): a second-order tensor `b = eᵢeⱼbᵢⱼ` is the same in both frames, and its
  transpose and the dyad `uᵢvⱼ` are second-order tensors.
* `t3`, `tN`, `tN_id`, `t3_outer`, `t3_outer_perm` — Eqs. (A.29)–(A.32), (A.35)–(A.36),
  (A.38)–(A.40): third- and `N`th-order tensors, and the tensor product of a first- and a
  second-order tensor (also with the suffixes in other orders) as a third-order tensor.
* `tten_add`, `tten_sub`, `tten_eq`, `tten_mul` — Eqs. (A.33)–(A.34), (A.37), and rule 13 of
  Section A.5: the sum, the difference, and the inner product of second-order tensors are
  second-order tensors.
* `contract_third`, `t3_inner` — Eqs. (A.41)–(A.47): contracting two suffixes of a third-order
  tensor gives a first-order tensor, and the inner product of a second- and a third-order tensor
  is a third-order tensor.
* `nabla`, `tgrad`, `tdiv`, `lap_kd` — Eqs. (A.48)–(A.53): tensor fields: the gradient operator
  `∇ ≡ eᵢ ∂/∂xᵢ`, the gradient and divergence of a second-order tensor field, and the Laplacian.
* `vorticity_vec`, `curl_rot` — Eqs. (A.60), (A.71)–(A.72): the vorticity vector
  `ωᵢ = εᵢⱼₖ ∂Uₖ/∂xⱼ = −εᵢⱼₖΩⱼₖ`.
* `biased_model` — Eqs. (A.64)–(A.66): the model `∂ω/∂t = u(ω · ω)` biases the helicity toward
  positive values and (for `u ≠ 0`, `ω ≠ 0`) is not invariant under reflection.
* `contract`, `t4`, `contract_tensor`, `tensor_equation_frame` — Eqs. (A.75)–(A.76): contracting
  two suffixes of a fourth-order tensor gives a second-order tensor, so a tensor equation that
  holds in one frame holds in every frame.
* `kd_def`, `substitution` — Eqs. (A.77)–(A.78): the Kronecker delta and the substitution rule
  `δᵢⱼcⱼₖ = cᵢₖ`.

Appendix B:

* `matrix_form`, `orthogonal_both`, `tvec_eq`, `tten_eq` — Eqs. (B.1)–(B.2), (B.14)–(B.16): the
  matrix forms `BU`, `AᵀA = AAᵀ = I`, `X′ = AᵀX`, and `B′ = AᵀBA`.
* `spectral_eigen`, `spectral_sq`, `spectral_sum`, `normalized`, `completeness` —
  Eqs. (B.17)–(B.27): the columns of `A` are eigenvectors of `S = AΛAᵀ`, `S² = AΛ²Aᵀ`, the
  spectral representation `sᵢⱼ = λ_α ẽ⁽α⁾ᵢ ẽ⁽α⁾ⱼ`, normalized eigenvectors, and completeness.
* `powers_apply` — Eqs. (B.28)–(B.30): the components of the powers `b²` and `b³`.
* `invariants_principal` — Eqs. (B.34)–(B.35): the principal invariants `I_S` and `II_S` in
  principal axes.
* `spectral_inverse` — Eq. (B.40): `S⁻¹ = AΛ⁻¹Aᵀ` when no eigenvalue is zero.
* `quadratic_form` — Eqs. (B.42)–(B.43): the quadratic form `sᵢⱼvᵢvⱼ` in principal axes, which
  is nonnegative when all eigenvalues are.
* `spectral_sqrt` — Eqs. (B.44)–(B.46): the square root `S^{1/2} = AΛ^{1/2}Aᵀ`.
* `ellipsoid_principal` — Eq. (B.47): the ellipsoid `s⁻¹ᵢⱼxᵢxⱼ = 1` in principal axes.
-/

noncomputable section

namespace PopeTF.Cartesian

open FieldCalculus

/-! ### Basis vectors and direction cosines -/

/-- Eq. (A.1): the basis vector `eᵢ` of the frame `E`, with components `(eᵢ)ⱼ = δᵢⱼ`. -/
def basis (i : Fin 3) : Vec := fun j => kd i j

/-- Eq. (A.2): the matrix of components of the basis vectors is the identity, `[δᵢⱼ] = I`. -/
theorem basis_eq_one (i j : Fin 3) : basis i j = (1 : Ten) i j := by
  simp only [basis, kd, kdZ, Matrix.one_apply]
  split_ifs <;> simp

/-- Eq. (A.3): the basis vectors are orthonormal, `eᵢ · eⱼ = δᵢⱼ`. -/
theorem basis_dot (i j : Fin 3) : dot (basis i) (basis j) = kd i j := by
  simp only [dot, basis]
  exact (sum_kd_mul i (fun k => kd j k)).trans (kd_comm j i)

/-- Eqs. (A.4)–(A.5): every vector is `x = eᵢxᵢ`. -/
theorem vec_expansion (x : Vec) : x = ∑ i, x i • basis i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis]
  exact (sum_mul_kd j x).symm

/-- Eq. (A.9): the components are `eⱼ · x = xⱼ`. -/
theorem basis_dot_left (x : Vec) (j : Fin 3) : dot (basis j) x = x j := by
  simp only [dot, basis]
  exact sum_kd_mul j x

/-- Eq. (A.11): the direction cosines `aᵢⱼ ≡ eᵢ · e′ⱼ` between the frame `E` and a frame with
basis vectors `e′ⱼ`; `aᵢⱼ` is the `i` component of `e′ⱼ`. -/
def dirCos (e' : Fin 3 → Vec) : Ten := fun i j => dot (basis i) (e' j)

theorem dirCos_apply (e' : Fin 3 → Vec) (i j : Fin 3) : dirCos e' i j = e' j i :=
  basis_dot_left (e' j) i

/-- `aᵢₖaⱼₖ = δᵢⱼ` from `aaᵀ = I`. -/
theorem rows_orthonormal (a : Ten) (h : a * a.transpose = 1) (i k : Fin 3) :
    ∑ j, a i j * a k j = kd i k := by
  have := congrFun (congrFun h i) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
  rw [this]
  simp only [kd, kdZ]
  split_ifs <;> simp

/-! ### Transformation rules -/

/-- Eq. (A.20) (and (A.17)): the components `u′ⱼ = aᵢⱼuᵢ` of a first-order tensor in `E′`. -/
def tvec (a : Ten) (u : Vec) : Vec := fun j => ∑ i, a i j * u i

/-- Eq. (A.23): the components `b′ₖₗ = aᵢₖaⱼₗbᵢⱼ` of a second-order tensor in `E′`. -/
def tten (a b : Ten) : Ten := fun k l => ∑ i, ∑ j, a i k * a j l * b i j

/-- Eqs. (A.29)–(A.30): the components `d′ₗₘₙ = aᵢₗaⱼₘaₖₙdᵢⱼₖ` of a third-order tensor. -/
def t3 (a : Ten) (d : Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun l m n => ∑ i, ∑ j, ∑ k, a i l * a j m * a k n * d i j k

/-- Eqs. (A.31)–(A.32): an `N`th-order tensor has `3ᴺ` components `f_{i₁…i_N}`, which transform
by `f′_{m₁…m_N} = a_{i₁m₁} ⋯ a_{i_N m_N} f_{i₁…i_N}`. -/
def tN (a : Ten) {N : ℕ} (f : (Fin N → Fin 3) → ℝ) : (Fin N → Fin 3) → ℝ :=
  fun m => ∑ i : Fin N → Fin 3, (∏ r, a (i r) (m r)) * f i

/-- Eq. (A.32): the identity frame change leaves every `N`th-order tensor unchanged. -/
theorem tN_id {N : ℕ} (f : (Fin N → Fin 3) → ℝ) : tN (1 : Ten) f = f := by
  funext m
  simp only [tN]
  rw [Finset.sum_eq_single m]
  · simp [Matrix.one_apply]
  · intro i _ hi
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ m r := by
      by_contra hc
      push_neg at hc
      exact hi (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Matrix.one_apply, hr]), zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Eqs. (A.15)–(A.16), (A.19)–(A.20): a vector is the same in both frames, `u = eᵢuᵢ = e′ⱼu′ⱼ`,
where `e′ⱼ` has `E` components `aₖⱼ`; in components, `uₖ = aₖⱼu′ⱼ`. -/
theorem frame_vector (a : Ten) (ha : a.transpose * a = 1) (u : Vec) :
    (∑ j, tvec a u j • fun k => a k j) = u := by
  have h := direction_cosines a ha
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tvec]
  have e : ∑ j, (∑ i, a i j * u i) * a k j = ∑ i, u i * ∑ j, a k j * a i j := by
    simp only [Fin.sum_univ_three]
    ring
  rw [e]
  simp only [rows_orthonormal a h]
  rw [show ∑ i, u i * kd k i = ∑ i, kd k i * u i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  exact sum_kd_mul k u

/-- Exercise A.3, Eq. (A.18): the derivatives of the coordinates. Along the line `x + t eᵢ` (the
partial derivative `∂/∂xᵢ` at `x`): `∂xⱼ/∂xᵢ = δᵢⱼ`, `∂x/∂xᵢ = eᵢ`, `∂r/∂xᵢ = xᵢ/r` with
`r ≡ (x · x)^{1/2}` (for `x ≠ 0`), and `∂x′ⱼ/∂xᵢ = aᵢⱼ` for `x′ⱼ = aₖⱼxₖ`; along `x′ + t eᵢ`,
`∂xⱼ/∂x′ᵢ = aⱼᵢ` for `xⱼ = aⱼₖx′ₖ`; and, since `aᵀa = I`, `(∂x′ᵢ/∂xⱼ)(∂xⱼ/∂x′ₖ) = aⱼᵢaⱼₖ = δᵢₖ`. -/
theorem coordinate_derivatives (a : Ten) (ha : a.transpose * a = 1) (x xb : Vec)
    (i j k : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • basis i) j) (kd i j) 0 ∧
      HasDerivAt (fun t : ℝ => x + t • basis i) (basis i) 0 ∧
      (x ≠ 0 → HasDerivAt (fun t : ℝ => Real.sqrt (nsq (x + t • basis i)))
        (x i / Real.sqrt (nsq x)) 0) ∧
      HasDerivAt (fun t : ℝ => tvec a (x + t • basis i) j) (a i j) 0 ∧
      HasDerivAt (fun t : ℝ => ∑ l, a j l * (xb + t • basis i) l) (a j i) 0 ∧
      ∑ l, a l i * a l k = kd i k := by
  have hlin : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add c).congr_deriv (one_mul d)
  refine ⟨?_, ?_, fun hx => ?_, ?_, ?_, ?_⟩
  · have e : (fun t : ℝ => (x + t • basis i) j) = fun t => x j + t * kd i j := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis]
    rw [e]
    exact hlin _ _
  · exact (((hasDerivAt_id' (0 : ℝ)).smul_const (basis i)).const_add x).congr_deriv (one_smul _ _)
  · have e : ∀ t : ℝ, nsq (x + t • basis i) = nsq x + 2 * t * x i + t ^ 2 := by
      intro t
      simp only [nsq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis, Fin.sum_univ_three]
      revert i
      refine fin3_ind ?_ ?_ ?_ <;> simp only [pope_idx] <;> ring
    have hpos : 0 < nsq x := by
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
      have hm2 : 0 < x m ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hm))
      simp only [nsq, dot, Fin.sum_univ_three]
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm2 <;>
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    have hd : HasDerivAt (fun t : ℝ => nsq x + 2 * t * x i + t ^ 2) (2 * x i) 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const (x i)).const_add
        (nsq x)).add (hasDerivAt_pow 2 (0 : ℝ))
      refine h.congr_deriv ?_
      simp
    have h0 : nsq x + 2 * 0 * x i + (0 : ℝ) ^ 2 ≠ 0 := by
      simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact hpos.ne'
    have h := hd.sqrt h0
    simp only [← e] at h
    refine h.congr_deriv ?_
    have hs : Real.sqrt (nsq x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [zero_smul, add_zero]
    field_ring
  · have e : (fun t : ℝ => tvec a (x + t • basis i) j) = fun t => tvec a x j + t * a i j := by
      funext t
      simp only [tvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis, mul_add,
        Finset.sum_add_distrib]
      congr 1
      rw [show ∑ l, a l j * (t * kd i l) = t * ∑ l, kd i l * a l j by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring]
      rw [sum_kd_mul i (fun l => a l j)]
    rw [e]
    exact hlin _ _
  · have e : (fun t : ℝ => ∑ l, a j l * (xb + t • basis i) l)
        = fun t => ∑ l, a j l * xb l + t * a j i := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis, mul_add,
        Finset.sum_add_distrib]
      congr 1
      rw [show ∑ l, a j l * (t * kd i l) = t * ∑ l, kd i l * a j l by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring]
      rw [sum_kd_mul i (fun l => a j l)]
    rw [e]
    exact hlin _ _
  · have h := congrFun (congrFun ha i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    rw [h]
    simp only [kd, kdZ]
    split_ifs <;> simp

/-- Exercise A.5, Eq. (A.21): if `φ′(x′) = φ(x)` with `x = ax′`, the chain rule gives the
derivative of `φ′` as that of `φ` composed with `x′ ↦ ax′`, so with `L` the derivative of `φ` the
components of the gradient in `E′` are `g′ⱼ = L(aeⱼ) = aᵢⱼgᵢ` (`gᵢ = L(eᵢ)`): the scalar gradient
is a first-order tensor. -/
theorem gradient_transform (L : Vec →ₗ[ℝ] ℝ) (a : Ten) (j : Fin 3) :
    L (fun i => a i j) = ∑ i, a i j * L (basis i) := by
  conv_lhs => rw [vec_expansion (fun i => a i j)]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Eqs. (A.22) and (A.49): a second-order tensor is `b = eᵢeⱼbᵢⱼ` (sum of dyads). -/
theorem ten_expansion (b : Ten) : b = ∑ i, ∑ j, b i j • outer (basis i) (basis j) := by
  ext m n
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outer, basis]
  revert m n
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx] <;> ring

/-- Eqs. (A.22)–(A.23): a second-order tensor is the same in both frames,
`eᵢeⱼbᵢⱼ = e′ₖe′ₗb′ₖₗ`, i.e. `aₘₖaₙₗb′ₖₗ = bₘₙ`. -/
theorem frame_tensor (a : Ten) (ha : a.transpose * a = 1) (b : Ten) (m n : Fin 3) :
    ∑ k, ∑ l, a m k * a n l * tten a b k l = b m n := by
  have h := direction_cosines a ha
  have e : ∑ k, ∑ l, a m k * a n l * tten a b k l
      = ∑ i, ∑ j, b i j * (∑ k, a m k * a i k) * (∑ l, a n l * a j l) := by
    simp only [tten, Fin.sum_univ_three]
    ring
  rw [e]
  simp only [rows_orthonormal a h]
  clear e h ha
  revert m n
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx] <;> ring

/-- Eqs. (A.24)–(A.26): the order of the basis vectors matters, `eⱼeᵢbᵢⱼ = bᵀ` (the transpose),
while the symbols for dummy suffixes do not. -/
theorem outer_transpose_sum (b : Ten) :
    ∑ i, ∑ j, b i j • outer (basis j) (basis i) = b.transpose := by
  ext m n
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outer, basis,
    Matrix.transpose_apply]
  revert m n
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx] <;> ring

/-- Eq. (A.26): the transpose of a second-order tensor is a second-order tensor. -/
theorem tten_transpose (a b : Ten) : tten a b.transpose = (tten a b).transpose := by
  ext k l
  simp only [tten, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Eqs. (A.27)–(A.28): the components `cᵢⱼ = uᵢvⱼ` of a dyad transform as a second-order
tensor: `c′ₖₗ = u′ₖv′ₗ = aᵢₖaⱼₗcᵢⱼ`. -/
theorem tten_outer (a : Ten) (u v : Vec) : tten a (outer u v) = outer (tvec a u) (tvec a v) := by
  ext k l
  simp only [tten, outer, tvec, Fin.sum_univ_three]
  ring

/-- Eqs. (A.33)–(A.34): the sum of second-order tensors is a second-order tensor. -/
theorem tten_add (a b c : Ten) : tten a (b + c) = tten a b + tten a c := by
  ext k l
  simp only [tten, Matrix.add_apply, Fin.sum_univ_three]
  ring

/-- Eq. (A.37): the difference of second-order tensors is a second-order tensor. -/
theorem tten_sub (a b c : Ten) : tten a (b - c) = tten a b - tten a c := by
  ext k l
  simp only [tten, Matrix.sub_apply, Fin.sum_univ_three]
  ring

/-- Eqs. (A.35)–(A.36): the tensor product `dᵢⱼₖ = uᵢbⱼₖ` of a first- and a second-order tensor is
a third-order tensor. -/
theorem t3_outer (a : Ten) (u : Vec) (b : Ten) :
    t3 a (fun i j k => u i * b j k) = fun l m n => tvec a u l * tten a b m n := by
  funext l m n
  simp only [t3, tvec, tten, Fin.sum_univ_three]
  ring

/-- Eqs. (A.38)–(A.40): with the suffixes in other orders, `d′ᵢⱼₖ = uⱼbᵢₖ` and `d″ᵢⱼₖ = uⱼbₖᵢ` are
also third-order tensors. -/
theorem t3_outer_perm (a : Ten) (u : Vec) (b : Ten) :
    t3 a (fun i j k => u j * b i k) = (fun l m n => tvec a u m * tten a b l n) ∧
      t3 a (fun i j k => u j * b k i) = fun l m n => tvec a u m * tten a b n l := by
  constructor <;> funext l m n <;> simp only [t3, tvec, tten, Fin.sum_univ_three] <;> ring

/-- Eqs. (A.41)–(A.45): contracting two suffixes of a third-order tensor gives a first-order
tensor. With `wₖ ≡ dᵢᵢₖ` and `d′ₗₘₙ = aᵢₗaⱼₘaₖₙdᵢⱼₖ`, setting `m` to `l` gives
`w′ₙ = d′ₗₗₙ = aᵢₗaⱼₗaₖₙdᵢⱼₖ = δᵢⱼaₖₙdᵢⱼₖ = aₖₙwₖ`, the transformation rule of a first-order
tensor. -/
theorem contract_third (a : Ten) (ha : a * a.transpose = 1) (d : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (n : Fin 3) : ∑ l, t3 a d l l n = ∑ k, a k n * ∑ i, d i i k := by
  have e : ∑ l, t3 a d l l n = ∑ i, ∑ j, ∑ k, a k n * d i j k * ∑ l, a i l * a j l := by
    simp only [t3, Fin.sum_univ_three]
    ring
  rw [e]
  simp only [rows_orthonormal a ha]
  simp only [Fin.sum_univ_three, pope_idx]
  ring

/-- Eqs. (B.15)–(B.16) (and (A.23)): in matrix form the transformation of a second-order tensor
is `B′ = AᵀBA`. -/
theorem tten_eq (a b : Ten) : tten a b = a.transpose * b * a := by
  ext k l
  simp only [tten, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Eqs. (B.15) (and (A.17), (A.20)): in matrix form the transformation of a vector is
`X′ = AᵀX`. -/
theorem tvec_eq (a : Ten) (u : Vec) (j : Fin 3) :
    tvec a u j = ∑ i, a.transpose j i * u i := by
  simp only [tvec, Matrix.transpose_apply]

/-- Rule 13 of Section A.5 (`fᵢₖ = cᵢⱼdⱼₖ`) and Table B.1: the inner product `dᵢₘ = bᵢⱼcⱼₘ` of
second-order tensors is a second-order tensor; in matrix form, `(BC)′ = B′C′`. -/
theorem tten_mul (a : Ten) (ha : a * a.transpose = 1) (b c : Ten) :
    tten a (b * c) = tten a b * tten a c := by
  rw [tten_eq, tten_eq, tten_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc a a.transpose (c * a), ha, Matrix.one_mul]

/-- Eqs. (A.46)–(A.47): the inner product `dᵢₗₘ = bᵢⱼcⱼₗₘ` of a second-order tensor `b` and a
third-order tensor `c` is a third-order tensor: its components in `E′` are
`d′_{pqr} = b′_{pj}c′_{jqr}`. -/
theorem t3_inner (a : Ten) (ha : a * a.transpose = 1) (b : Ten)
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    t3 a (fun i l m => ∑ j, b i j * c j l m) = fun p q r => ∑ j, tten a b p j * t3 a c j q r := by
  funext p q r
  obtain ⟨C, hC⟩ : ∃ C : Fin 3 → ℝ, ∀ u, C u = ∑ l, ∑ m, a l q * a m r * c u l m :=
    ⟨_, fun u => rfl⟩
  have hR : ∀ j, t3 a c j q r = ∑ u, a u j * C u := by
    intro j
    simp only [t3, hC, Fin.sum_univ_three]
    ring
  have hL : t3 a (fun i l m => ∑ j, b i j * c j l m) p q r = ∑ i, a i p * ∑ k, b i k * C k := by
    simp only [t3, hC, Fin.sum_univ_three]
    ring
  have e : ∑ j, (∑ i, ∑ k, a i p * a k j * b i k) * (∑ u, a u j * C u)
      = ∑ i, ∑ k, ∑ u, a i p * b i k * C u * ∑ j, a k j * a u j := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hL]
  simp only [hR, tten]
  refine Eq.trans ?_ e.symm
  simp only [rows_orthonormal a ha, Fin.sum_univ_three, pope_idx]
  ring

/-! ### Contraction and tensor equations -/

/-- Eq. (A.76): the summation convention, `dᵢⱼₖₖ = ∑ₖ dᵢⱼₖₖ` (contraction of the last two
suffixes of a fourth-order tensor). -/
def contract (d : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Ten := fun i j => ∑ k, d i j k k

/-- The transformation of a fourth-order tensor (Eq. (A.32) with `N = 4`). -/
def t4 (a : Ten) (d : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun p q r s => ∑ i, ∑ j, ∑ k, ∑ l, a i p * a j q * a k r * a l s * d i j k l

/-- Eq. (A.76) and rule 12 of Section A.5: contracting two suffixes of a fourth-order tensor
gives a second-order tensor. -/
theorem contract_tensor (a : Ten) (ha : a * a.transpose = 1)
    (d : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    contract (t4 a d) = tten a (contract d) := by
  ext p q
  have e : contract (t4 a d) p q
      = ∑ i, ∑ j, a i p * a j q * ∑ k, ∑ l, d i j k l * ∑ r, a k r * a l r := by
    simp only [contract, t4, Fin.sum_univ_three]
    ring
  rw [e]
  simp only [rows_orthonormal a ha]
  have e2 : ∀ i j k, ∑ l, d i j k l * kd k l = d i j k k := by
    intro i j k
    rw [show ∑ l, d i j k l * kd k l = ∑ l, d i j k l * kd l k from
      Finset.sum_congr rfl fun l _ => by rw [kd_comm]]
    exact sum_mul_kd k (d i j k)
  simp only [e2, contract, tten]

/-- Eq. (A.75): a tensor equation such as `bᵢⱼ + cᵢⱼ = fᵢⱼₖₖ` holds in every frame if it holds in
one, because each expression is a second-order tensor. -/
theorem tensor_equation_frame (a : Ten) (ha : a * a.transpose = 1) (b c : Ten)
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (h : b + c = contract f) :
    tten a b + tten a c = contract (t4 a f) := by
  rw [contract_tensor a ha, ← h, tten_add]

/-- Eq. (A.77): the Kronecker delta is `1` for `i = j` and `0` otherwise. -/
theorem kd_def (i j : Fin 3) : kd i j = if i = j then 1 else 0 := by
  simp only [kd, kdZ]
  split_ifs <;> simp

/-- Eq. (A.78): the substitution rule `δᵢⱼcⱼₖ = cᵢₖ`. -/
theorem substitution (c : Ten) (i k : Fin 3) : ∑ j, kd i j * c j k = c i k :=
  sum_kd_mul i (fun j => c j k)

/-! ### Tensor fields -/

section Fields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (A.48): the gradient operator `∇ ≡ eᵢ ∂/∂xᵢ` applied to a scalar field. -/
def nabla (f : F) : Fin 3 → F := fun i => K.dx i f

/-- Eqs. (A.49)–(A.51): the gradient of a second-order tensor field `b(x) = eᵢeⱼbᵢⱼ(x)` is the
third-order tensor `hₖᵢⱼ = ∂bᵢⱼ/∂xₖ`. -/
def tgrad (b : Fin 3 → Fin 3 → F) (k i j : Fin 3) : F := K.dx k (b i j)

/-- Eq. (A.52): the divergence of a second-order tensor field, `(∇ · b)ⱼ = ∂bᵢⱼ/∂xᵢ`. -/
def tdiv (b : Fin 3 → Fin 3 → F) (j : Fin 3) : F := ∑ i, K.dx i (b i j)

/-- Eq. (A.52): the divergence is the contraction of the gradient. -/
theorem tdiv_eq (b : Fin 3 → Fin 3 → F) (j : Fin 3) : tdiv K b j = ∑ i, tgrad K b i i j := rfl

/-- Eq. (A.53): the Laplacian `∇² = ∇ · ∇ = δᵢⱼ ∂²/∂xᵢ∂xⱼ = ∂²/∂xᵢ∂xᵢ`. -/
theorem lap_kd (f : F) : ∑ i, ∑ j, cst (kd i j) * K.dx i (K.dx j f) = K.lap f := by
  field_expand
  ring

/-- Eq. (A.60): the vorticity vector `ω = eᵢ εᵢⱼₖ ∂Uₖ/∂xⱼ` (components (A.61)). -/
theorem vorticity_vec (U : Fin 3 → F) :
    (fun i => K.curl U i) = fun i => ∑ j, ∑ k, cst (eps i j k) * K.dx j (U k) := rfl

/-- Exercise A.12, Eqs. (A.71)–(A.72): `ωᵢ = −εᵢⱼₖ ∂Uⱼ/∂xₖ = −εᵢⱼₖΩⱼₖ`, with the rate-of-rotation
tensor `Ωᵢⱼ ≡ ½(∂Uᵢ/∂xⱼ − ∂Uⱼ/∂xᵢ)`. -/
theorem curl_rot (U : Fin 3 → F) :
    ∀ i, K.curl U i = -∑ j, ∑ k, cst (eps i j k) * K.dx k (U j) ∧
      K.curl U i = -∑ j, ∑ k, cst (eps i j k) * K.rot U j k := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  refine fin3_ind ?_ ?_ ?_
  · constructor
    · field_expand
      ring
    · field_expand
      linear_combination -(K.dx 1 (U 2) - K.dx 2 (U 1)) * hh
  · constructor
    · field_expand
      ring
    · field_expand
      linear_combination -(K.dx 2 (U 0) - K.dx 0 (U 2)) * hh
  · constructor
    · field_expand
      ring
    · field_expand
      linear_combination -(K.dx 0 (U 1) - K.dx 1 (U 0)) * hh

end Fields

/-- Eqs. (A.64)–(A.66): the (deliberately bad) model `∂ω/∂t = u(ω · ω)`. In a frame with the
velocity along `e₁` (`u = |u|e₁`) it gives `∂ω₁/∂t = |u||ω|² ≥ 0` and `∂ω₂/∂t = ∂ω₃/∂t = 0`,
biasing the helicity `u · ω` toward positive values; and when `u ≠ 0` and `ω ≠ 0`, the model is
not invariant under the reflection `u ↦ −u` (with the pseudovector `ω` unchanged). -/
theorem biased_model (s : ℝ) (hs : 0 ≤ s) (ω : Vec) :
    let u : Vec := fun i => s * kd 0 i
    let rate : Vec := fun i => u i * nsq ω
    (rate 0 = |s| * nsq ω ∧ 0 ≤ rate 0 ∧ rate 1 = 0 ∧ rate 2 = 0) ∧
      (nsq ω ≠ 0 → s ≠ 0 → (fun i => -u i * nsq ω) ≠ rate) := by
  intro u rate
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h0 hs0 h => ?_⟩
  · simp only [rate, u, kd_0_0, mul_one, abs_of_nonneg hs]
  · simp only [rate, u, kd_0_0, mul_one]
    exact mul_nonneg hs (nsq_nonneg ω)
  · simp only [rate, u, kd_0_1, mul_zero, zero_mul]
  · simp only [rate, u, kd_0_2, mul_zero, zero_mul]
  · have h1 := congrFun h 0
    simp only [rate, u, kd_0_0, mul_one] at h1
    have : s * nsq ω = 0 := by linear_combination (-1 / 2 : ℝ) * h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact hs0 h2
    · exact h0 h2

/-! ### Appendix B: matrices, principal axes, and functions of a symmetric tensor -/

/-- Eqs. (B.1)–(B.2): the matrix of components `B = [bᵢⱼ]` and the column `[uᵢ]`; the inner
product `b · u` has components `(BU)ᵢ = bᵢⱼuⱼ`. -/
theorem matrix_form (b : Ten) (u : Vec) (i : Fin 3) :
    Matrix.mulVec b u i = ∑ j, b i j * u j :=
  rfl

/-- Eq. (B.14): for the matrix of direction cosines, `AᵀA = AAᵀ = I`. -/
theorem orthogonal_both (a : Ten) (ha : a.transpose * a = 1) :
    a.transpose * a = 1 ∧ a * a.transpose = 1 :=
  ⟨ha, direction_cosines a ha⟩

/-- Eqs. (B.17)–(B.21): if `S = AΛAᵀ` with `A` orthogonal and `Λ = diag(λ₁, λ₂, λ₃)`, the columns
`ẽ⁽ⁱ⁾` of `A` are eigenvectors: `Sẽ⁽ⁱ⁾ = λᵢẽ⁽ⁱ⁾`. -/
theorem spectral_eigen (A : Ten) (hA : A.transpose * A = 1) (l : Fin 3 → ℝ)
    (i k : Fin 3) :
    ∑ j, (A * Matrix.diagonal l * A.transpose) k j * A j i = l i * A k i := by
  have hSA : A * Matrix.diagonal l * A.transpose * A = A * Matrix.diagonal l := by
    rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  have h := congrFun (congrFun hSA k) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
  rw [h]
  ring

/-- Eqs. (B.22)–(B.24): `S² = AΛ²Aᵀ`. -/
theorem spectral_sq (A : Ten) (hA : A.transpose * A = 1) (l : Fin 3 → ℝ) :
    (A * Matrix.diagonal l * A.transpose) * (A * Matrix.diagonal l * A.transpose)
      = A * Matrix.diagonal (fun i => l i * l i) * A.transpose := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.transpose A, hA, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal l) (Matrix.diagonal l), Matrix.diagonal_mul_diagonal]

/-- Eq. (B.25): the spectral representation `sᵢⱼ = λ_α ẽ⁽α⁾ᵢ ẽ⁽α⁾ⱼ` (summed over `α`). -/
theorem spectral_sum (A : Ten) (l : Fin 3 → ℝ) (i j : Fin 3) :
    (A * Matrix.diagonal l * A.transpose) i j = ∑ α, l α * A i α * A j α := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Eq. (B.26): the normalized eigenvector `ẽ = v/(v · v)^{1/2}` is a unit vector. -/
theorem normalized (v : Vec) (hv : nsq v ≠ 0) :
    nsq (fun i => v i / Real.sqrt (nsq v)) = 1 := by
  have hpos : 0 < nsq v := lt_of_le_of_ne (nsq_nonneg v) (Ne.symm hv)
  have hs : Real.sqrt (nsq v) ^ 2 = nsq v := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (nsq v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have e : ∀ q : ℝ, q ≠ 0 → nsq (fun i => v i / q) = nsq v / q ^ 2 := by
    intro q hq
    simp only [nsq, dot, Fin.sum_univ_three]
    field_ring
  rw [e _ hne, hs, div_self hv]

/-- Exercise B.5, Eq. (B.27): if the columns `f`, `g`, `h` of `A` are orthonormal (`AᵀA = I`),
then `fᵢfⱼ + gᵢgⱼ + hᵢhⱼ = δᵢⱼ`. -/
theorem completeness (A : Ten) (hA : A.transpose * A = 1) (i j : Fin 3) :
    A i 0 * A j 0 + A i 1 * A j 1 + A i 2 * A j 2 = kd i j := by
  have := rows_orthonormal A (direction_cosines A hA) i j
  rwa [Fin.sum_univ_three] at this

/-- Eqs. (B.28)–(B.30): the powers `b² ≡ b · b`, `b³ ≡ b · b · b` have components
`b²ᵢⱼ = bᵢₖbₖⱼ` and `b³ᵢⱼ = bᵢₖbₖₗbₗⱼ`. -/
theorem powers_apply (b : Ten) (i j : Fin 3) :
    (b * b) i j = ∑ k, b i k * b k j ∧ (b * b * b) i j = ∑ k, ∑ l, b i k * b k l * b l j := by
  constructor
  · rw [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- Eqs. (B.34)–(B.35): the principal invariants of `S = AΛAᵀ` evaluated in principal axes:
`I_S = λ₁ + λ₂ + λ₃` and `II_S = λ₁λ₂ + λ₂λ₃ + λ₁λ₃`. -/
theorem invariants_principal (A : Ten) (hA : A.transpose * A = 1) (l : Fin 3 → ℝ) :
    inv1 (A * Matrix.diagonal l * A.transpose) = l 0 + l 1 + l 2 ∧
      inv2 (A * Matrix.diagonal l * A.transpose) = l 0 * l 1 + l 1 * l 2 + l 0 * l 2 := by
  have htr : ∀ D : Ten, tr (A * D * A.transpose) = tr D := by
    intro D
    show Matrix.trace (A * D * A.transpose) = Matrix.trace D
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hd : ∀ d : Fin 3 → ℝ, tr (Matrix.diagonal d) = d 0 + d 1 + d 2 := by
    intro d
    simp [tr, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [inv1, htr, hd]
  · rw [inv2, spectral_sq A hA l, htr, htr, hd, hd]
    ring

/-- Eq. (B.40): if no eigenvalue is zero, `S⁻¹ = AΛ⁻¹Aᵀ`. -/
theorem spectral_inverse (A : Ten) (hA : A.transpose * A = 1) (l : Fin 3 → ℝ)
    (hl : ∀ i, l i ≠ 0) :
    (A * Matrix.diagonal l * A.transpose) * (A * Matrix.diagonal (fun i => (l i)⁻¹) * A.transpose)
      = 1 := by
  have hAA := direction_cosines A hA
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.transpose A, hA, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal l), Matrix.diagonal_mul_diagonal]
  have e : (fun i => l i * (l i)⁻¹) = fun _ => (1 : ℝ) := by
    funext i
    exact mul_inv_cancel₀ (hl i)
  rw [e, Matrix.diagonal_one, Matrix.one_mul, hAA]

/-- Eqs. (B.42)–(B.43): the quadratic form `Q(v) ≡ sᵢⱼvᵢvⱼ` is, in principal axes,
`λ₁ṽ₁² + λ₂ṽ₂² + λ₃ṽ₃²` with `ṽ = Aᵀv`; hence `Q ≥ 0` when all `λᵢ ≥ 0`. -/
theorem quadratic_form (A : Ten) (l : Fin 3 → ℝ) (v : Vec) :
    ∑ i, ∑ j, (A * Matrix.diagonal l * A.transpose) i j * v i * v j
      = ∑ α, l α * (∑ i, A i α * v i) ^ 2 ∧
      ((∀ α, 0 ≤ l α) → 0 ≤ ∑ i, ∑ j, (A * Matrix.diagonal l * A.transpose) i j * v i * v j) := by
  have e : ∑ i, ∑ j, (A * Matrix.diagonal l * A.transpose) i j * v i * v j
      = ∑ α, l α * (∑ i, A i α * v i) ^ 2 := by
    simp only [spectral_sum, Fin.sum_univ_three]
    ring
  refine ⟨e, fun hl => ?_⟩
  rw [e]
  exact Finset.sum_nonneg fun α _ => mul_nonneg (hl α) (sq_nonneg _)

/-- Eqs. (B.44)–(B.46): for nonnegative eigenvalues the square root `S^{1/2} = AΛ^{1/2}Aᵀ`
satisfies `S^{1/2}S^{1/2} = S`. -/
theorem spectral_sqrt (A : Ten) (hA : A.transpose * A = 1) (l : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ l i) :
    (A * Matrix.diagonal (fun i => Real.sqrt (l i)) * A.transpose)
        * (A * Matrix.diagonal (fun i => Real.sqrt (l i)) * A.transpose)
      = A * Matrix.diagonal l * A.transpose := by
  rw [spectral_sq A hA, show (fun i => Real.sqrt (l i) * Real.sqrt (l i)) = l from
    funext fun i => Real.mul_self_sqrt (hl i)]

/-- Eq. (B.47): the ellipsoid `s⁻¹ᵢⱼxᵢxⱼ = 1` of a symmetric positive-definite `s = AΛAᵀ` is, in
principal axes, `x̃₁²/λ₁ + x̃₂²/λ₂ + x̃₃²/λ₃ = 1` (semi-axes `λᵢ^{1/2}` along the eigenvectors). -/
theorem ellipsoid_principal (A : Ten) (l : Fin 3 → ℝ) (x : Vec) :
    ∑ i, ∑ j, (A * Matrix.diagonal (fun i => (l i)⁻¹) * A.transpose) i j * x i * x j = 1 ↔
      ∑ α, (∑ i, A i α * x i) ^ 2 / l α = 1 := by
  rw [(quadratic_form A (fun i => (l i)⁻¹) x).1]
  simp only [div_eq_inv_mul]

end PopeTF.Cartesian
