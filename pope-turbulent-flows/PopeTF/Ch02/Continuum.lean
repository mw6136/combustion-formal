import PopeTF.Basic

/-!
# Continuum fluid properties (Pope, Section 2.1)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

From Section 2.1: the Knudsen number, partial derivatives as limits of difference quotients,
the smoothing kernels, and (Exercise 2.1) the kernel-weighted molecular velocity and its
gradient.

## Main results

* `knudsen` — the Knudsen number, Eq. (2.1).
* `pderiv`, `pderiv_tendsto` — Eq. (2.2): a partial derivative is the limit of difference
  quotients along a coordinate direction.
* `gaussKernel`, `hasDerivAt_gaussKernel` — the smooth kernel of Eq. (2.4) and its derivative.
* `boxKernel` — the piecewise-constant kernel of Eq. (2.6).
* `kernelVelocity`, `hasDerivAt_kernelVelocity` — Exercise 2.1: the kernel-weighted molecular
  velocity, Eq. (2.3), and its gradient, Eq. (2.5).
-/

noncomputable section

namespace PopeTF.Ch02

open Filter Topology

/-- The Knudsen number `Kn ≡ λ/ℓ`, Eq. (2.1), with `λ` the mean free path and `ℓ` the smallest
geometric length scale. -/
noncomputable def knudsen (lam ell : ℝ) : ℝ := lam / ell

/-- The partial derivative `∂f/∂xᵢ` at `x`: the derivative of `f` along the `i`-th coordinate
line through `x`. -/
noncomputable def pderiv (f : Vec → ℝ) (i : Fin 3) (x : Vec) : ℝ :=
  deriv (fun s => f (Function.update x i s)) (x i)

/-- Eq. (2.2): the partial derivative is the limit, as `h → 0`, of
`[f(…, xᵢ + h, …) − f(…, xᵢ, …)]/h`. -/
theorem pderiv_tendsto (f : Vec → ℝ) (i : Fin 3) (x : Vec)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x i s)) (x i)) :
    Tendsto (fun h => (f (Function.update x i (x i + h)) - f x) / h) (𝓝[≠] 0)
      (𝓝 (pderiv f i x)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  have hx : f (Function.update x i (x i)) = f x := by rw [Function.update_eq_self]
  rw [hx] at h
  simpa [div_eq_inv_mul, pderiv] using h

/-- The Gaussian kernel of Eq. (2.4), `K(r) = exp(−½ r²/ℓ*²)`. -/
noncomputable def gaussKernel (ell : ℝ) (r : ℝ) : ℝ := Real.exp (-(1 / 2) * r ^ 2 / ell ^ 2)

/-- The derivative of the kernel (2.4): `K′(r) = −(r/ℓ*²) K(r)`. -/
theorem hasDerivAt_gaussKernel (ell r : ℝ) :
    HasDerivAt (gaussKernel ell) (-(r / ell ^ 2) * gaussKernel ell r) r := by
  have h := (((hasDerivAt_id' r).pow 2).const_mul (-(1 / 2 : ℝ))).div_const (ell ^ 2)
  have h2 := h.exp
  unfold gaussKernel
  refine h2.congr_deriv ?_
  push_cast
  ring

/-- The piecewise-constant kernel of Eq. (2.6). -/
noncomputable def boxKernel (ell r : ℝ) : ℝ := if r ≤ ell then 1 else 0

/-! ### Exercise 2.1 -/

section Kernel

variable {ι : Type*} [Fintype ι]

/-- The Euclidean distance `|a − x|`. -/
noncomputable def edist3 (a x : Vec) : ℝ := Real.sqrt (∑ k, (a k - x k) ^ 2)

/-- Eq. (2.3): the kernel-weighted velocity `U(x) = Σᵢ m⁽ⁱ⁾u⁽ⁱ⁾K(|r⁽ⁱ⁾|) / Σⱼ m⁽ʲ⁾K(|r⁽ʲ⁾|)`
with `r⁽ⁱ⁾ = x⁽ⁱ⁾ − x`, for molecules of mass `m i`, position `X i`, and velocity `u i`. -/
noncomputable def kernelVelocity (K : ℝ → ℝ) (m : ι → ℝ) (X u : ι → Vec) (x : Vec)
    (k : Fin 3) : ℝ :=
  (∑ i, m i * u i k * K (edist3 (X i) x)) / ∑ j, m j * K (edist3 (X j) x)

/-- Moving `x` along the `ℓ`-th axis, the squared distance to `a` is `(aₗ − s)²` plus terms
that do not change. -/
theorem sq_dist_update (a x : Vec) (l : Fin 3) (s : ℝ) :
    ∑ k, (a k - Function.update x l s k) ^ 2
      = (a l - s) ^ 2 + (∑ k, (a k - x k) ^ 2 - (a l - x l) ^ 2) := by
  fin_cases l <;> simp [Fin.sum_univ_three, Function.update_apply] <;> ring

/-- The derivative of the distance `|x⁽ⁱ⁾ − x|` with respect to `xₗ` is `−rₗ/|r|`. -/
theorem hasDerivAt_edist3 (a x : Vec) (l : Fin 3) (h : edist3 a x ≠ 0) :
    HasDerivAt (fun s => edist3 a (Function.update x l s)) (-(a l - x l) / edist3 a x) (x l) := by
  set c := ∑ k, (a k - x k) ^ 2 - (a l - x l) ^ 2 with hc
  have hfun : (fun s => edist3 a (Function.update x l s))
      = fun s => Real.sqrt ((a l - s) ^ 2 + c) := by
    funext s; rw [edist3, sq_dist_update]
  have hval : (a l - x l) ^ 2 + c = ∑ k, (a k - x k) ^ 2 := by rw [hc]; ring
  have hsq : Real.sqrt ((a l - x l) ^ 2 + c) = edist3 a x := by rw [hval, edist3]
  have hne : (a l - x l) ^ 2 + c ≠ 0 := by
    intro h0; apply h; rw [← hsq, h0, Real.sqrt_zero]
  have hin : HasDerivAt (fun s => (a l - s) ^ 2 + c) (2 * (a l - x l) * (-1)) (x l) := by
    have h1 := ((hasDerivAt_const (x l) (a l)).sub (hasDerivAt_id' (x l))).pow 2
    have h2 := h1.add_const c
    refine h2.congr_deriv ?_
    push_cast; ring
  rw [hfun]
  refine (hin.sqrt hne).congr_deriv ?_
  rw [hsq]
  field_ring

/-- Exercise 2.1, Eq. (2.5): the gradient of the kernel-weighted velocity,
`∂Uₖ/∂xₗ = Σᵢ m⁽ⁱ⁾(Uₖ − u⁽ⁱ⁾ₖ)K′(|r⁽ⁱ⁾|) r⁽ⁱ⁾ₗ/|r⁽ⁱ⁾| / Σⱼ m⁽ʲ⁾K(|r⁽ʲ⁾|)`. The kernel is
differentiable with derivative `K'`, no molecule sits at `x`, and the denominator is nonzero. -/
theorem hasDerivAt_kernelVelocity (K K' : ℝ → ℝ) (hK : ∀ r, HasDerivAt K (K' r) r)
    (m : ι → ℝ) (X u : ι → Vec) (x : Vec) (k l : Fin 3)
    (hr : ∀ i, edist3 (X i) x ≠ 0) (hD : ∑ j, m j * K (edist3 (X j) x) ≠ 0) :
    HasDerivAt (fun s => kernelVelocity K m X u (Function.update x l s) k)
      ((∑ i, m i * (kernelVelocity K m X u x k - u i k) * K' (edist3 (X i) x)
          * (X i l - x l) / edist3 (X i) x) / ∑ j, m j * K (edist3 (X j) x)) (x l) := by
  have hKi : ∀ i, HasDerivAt (fun s => K (edist3 (X i) (Function.update x l s)))
      (K' (edist3 (X i) x) * (-(X i l - x l) / edist3 (X i) x)) (x l) := by
    intro i
    have h1 := hasDerivAt_edist3 (X i) x l (hr i)
    have h2 := hK (edist3 (X i) (Function.update x l (x l)))
    have h3 := h2.comp (x l) h1
    rw [Function.update_eq_self] at h3
    exact h3
  have hN : HasDerivAt (fun s => ∑ i, m i * u i k * K (edist3 (X i) (Function.update x l s)))
      (∑ i, m i * u i k * (K' (edist3 (X i) x) * (-(X i l - x l) / edist3 (X i) x))) (x l) :=
    HasDerivAt.sum (fun i _ => (hKi i).const_mul (m i * u i k))
  have hDd : HasDerivAt (fun s => ∑ j, m j * K (edist3 (X j) (Function.update x l s)))
      (∑ j, m j * (K' (edist3 (X j) x) * (-(X j l - x l) / edist3 (X j) x))) (x l) :=
    HasDerivAt.sum (fun j _ => (hKi j).const_mul (m j))
  have hD' : ∑ j, m j * K (edist3 (X j) (Function.update x l (x l))) ≠ 0 := by
    rw [Function.update_eq_self]; exact hD
  have hq := hN.div hDd hD'
  simp only [Function.update_eq_self] at hq
  unfold kernelVelocity
  refine hq.congr_deriv ?_
  set D := ∑ j, m j * K (edist3 (X j) x) with hDdef
  set N := ∑ i, m i * u i k * K (edist3 (X i) x) with hNdef
  have e1 : ∑ i, m i * u i k * (K' (edist3 (X i) x) * (-(X i l - x l) / edist3 (X i) x))
      = -∑ i, m i * u i k * (K' (edist3 (X i) x) * (X i l - x l) / edist3 (X i) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ j, m j * (K' (edist3 (X j) x) * (-(X j l - x l) / edist3 (X j) x))
      = -∑ j, m j * (K' (edist3 (X j) x) * (X j l - x l) / edist3 (X j) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : ∑ i, m i * (N / D - u i k) * K' (edist3 (X i) x) * (X i l - x l) / edist3 (X i) x
      = N / D * ∑ i, m i * (K' (edist3 (X i) x) * (X i l - x l) / edist3 (X i) x)
        - ∑ i, m i * u i k * (K' (edist3 (X i) x) * (X i l - x l) / edist3 (X i) x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1, e2, e3]
  field_ring

end Kernel

end PopeTF.Ch02
