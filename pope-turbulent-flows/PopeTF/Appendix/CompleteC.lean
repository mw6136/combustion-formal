import PopeTF.Appendix.Spectra
import PopeTF.Ch02.Complete

/-!
# The remaining results (Pope, Appendices A and C)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Taylor's formula along a segment and Gauss's theorem for a box (Appendix A); the Gaussian delta
sequence against polynomial test functions, the derivatives `δ⁽ᵐ⁾` of the delta function and
their scaling, the Taylor series of `δ(x − h)`, and the Heaviside function as the limit of step
sequences (Appendix C). Statements about generalized functions are proved as limits of integrals
against test functions, or as identities for the Dirac measure.

## Main results

* `taylor_segment` — Eq. (A.54): Taylor's formula with integral remainder along the segment
  `y + sr`, `0 ≤ s ≤ 1`.
* `gauss_box` — Eq. (A.55): Gauss's theorem `∫_V ∂bᵢⱼ/∂xₖ dV = ∮_A bᵢⱼnₖ dA` for a rectangular
  box.
* `delta_sequence_polynomial` — Eqs. (C.7)–(C.8): `∫ Dₙ(x)g(x) dx = Σₘ cₘn^{−m}μ̂ₘ` for a
  polynomial test function `g(x) = Σₘ cₘxᵐ`.
* `integral_iterated_ibp`, `delta_iterated_deriv_limit` — Eq. (C.23): repeated integration by
  parts, and `∫ δ⁽ᵐ⁾(x)g(x) dx = (−1)ᵐg⁽ᵐ⁾(0)` as the limit of the delta sequence.
* `integral_comp_affine`, `delta_deriv_scaling_limit`, `delta_deriv_scaling` —
  Eqs. (C.24)–(C.26): `δ⁽ᵐ⁾((x − a)/b) = bᵐ|b|δ⁽ᵐ⁾(x − a)`, as limits of the delta sequence.
* `polynomial_taylor`, `delta_shift_series` — Eqs. (C.27)–(C.30): `δ(x − h) = Σₘ (−h)ᵐδ⁽ᵐ⁾(x)/m!`
  in weak form, for polynomial test functions.
* `step_sequence_integral_limit` — Eqs. (C.33), (C.37): if `Sₙ(x) → H(x)` for `x ≠ 0` with
  `|Sₙ| ≤ 1`, then `∫ Sₙ(x)g(x) dx → ∫₀^∞ g(x) dx` for integrable `g`.
* `stdGauss`, `heavisideSeq_eq`, `heavisideSeq_tendsto`, `heavisideSeq_abs_le`,
  `heavisideSeq_monotone`, `heaviside_sequence_integral` — Eqs. (C.31)–(C.33): the Heaviside
  function as the limit of `S_{n+1}(x) = ∫_{−∞}^x D_{n+1}(y) dy` (the Lean index `n` of
  `heavisideSeq` is Pope's `n + 1`).
* `exp_step_integral_limit` — Exercise C.3, Eqs. (C.36)–(C.37): the sequence
  `S̄ₙ(x) = exp(−e^{−nx})` also defines the Heaviside function.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix A: Taylor series and Gauss's theorem -/

/-- Eq. (A.54) along the segment `y + sr`, `0 ≤ s ≤ 1`: with `φ(s) = bᵢⱼ(y + sr)`, whose
derivatives at `s = 0` are, by the chain rule, `φ′(0) = (∂bᵢⱼ/∂xₖ)rₖ`,
`φ″(0) = (∂²bᵢⱼ/∂xₖ∂xₗ)rₖrₗ` and `φ‴(0) = (∂³bᵢⱼ/∂xₖ∂xₗ∂xₘ)rₖrₗrₘ`, Taylor's formula with integral
remainder is `bᵢⱼ(y + r) = φ(0) + φ′(0) + φ″(0)/2! + φ‴(0)/3! + ∫₀¹ (1 − s)³/3! φ⁗(s) ds`. -/
theorem taylor_segment (φ φ1 φ2 φ3 φ4 : ℝ → ℝ)
    (h0 : ∀ s, HasDerivAt φ (φ1 s) s) (h1 : ∀ s, HasDerivAt φ1 (φ2 s) s)
    (h2 : ∀ s, HasDerivAt φ2 (φ3 s) s) (h3 : ∀ s, HasDerivAt φ3 (φ4 s) s) (h4 : Continuous φ4) :
    φ 1 = φ 0 + φ1 0 + φ2 0 / 2 + φ3 0 / 6 + ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 / 6 * φ4 s := by
  have c1 : Continuous φ1 := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have c2 : Continuous φ2 := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have c3 : Continuous φ3 := continuous_iff_continuousAt.2 fun s => (h3 s).continuousAt
  have eA : ∫ s in (0 : ℝ)..1, φ1 s = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h0 s) (c1.intervalIntegrable 0 1)
  have dv1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s - 1) 1 s :=
    fun s _ => (hasDerivAt_id' s).sub_const 1
  have dv2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / 2) (s - 1) s := by
    intro s _
    refine ((((hasDerivAt_id' s).sub_const 1).pow 2).div_const 2).congr_deriv ?_
    field_ring
  have dv3 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s - 1) ^ 3 / 6) ((s - 1) ^ 2 / 2) s := by
    intro s _
    refine ((((hasDerivAt_id' s).sub_const 1).pow 3).div_const 6).congr_deriv ?_
    field_ring
  have eB := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => h1 s) dv1
    (c2.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
  have eC := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => h2 s) dv2
    (c3.intervalIntegrable 0 1) ((continuous_id'.sub continuous_const).intervalIntegrable 0 1)
  have eD := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => h3 s) dv3
    (h4.intervalIntegrable 0 1)
    ((((continuous_id'.sub continuous_const).pow 2).div_const 2).intervalIntegrable 0 1)
  have eR : ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 / 6 * φ4 s
      = -∫ s in (0 : ℝ)..1, φ4 s * ((s - 1) ^ 3 / 6) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  simp only [mul_one] at eB
  linear_combination -eA + eB - eC + eD - eR

/-- Eq. (A.55) for a rectangular box `V = [a, b]`: Gauss's theorem
`∫_V ∂bᵢⱼ/∂xₖ dV = ∮_A bᵢⱼnₖ dA` for one component `B = bᵢⱼ`. On the faces normal to `eₖ` the
outward normal component is `nₖ = ±1`, and it vanishes on the other faces; the result follows from
the divergence theorem for the box (Eqs. (2.20)–(2.21)) with `Uᵢ = δᵢₖB`. -/
theorem gauss_box {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b) (k : Fin (n + 1))
    (B : (Fin (n + 1) → ℝ) → ℝ) (B' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hc : ContinuousOn B (Set.Icc a b))
    (hd : ∀ x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)), HasFDerivAt B (B' x) x)
    (hi : IntegrableOn (fun x => B' x (Pi.single k 1)) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, B' x (Pi.single k 1))
      = (∫ x in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), B (k.insertNth (b k) x))
        - ∫ x in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), B (k.insertNth (a k) x) := by
  have hc' : ∀ i, ContinuousOn (fun x => if i = k then B x else 0) (Set.Icc a b) := by
    intro i
    by_cases h : i = k
    · simp only [if_pos h]
      exact hc
    · simp only [if_neg h]
      exact continuousOn_const
  have hd' : ∀ x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (fun x => if i = k then B x else 0) (if i = k then B' x else 0) x := by
    intro x hx i
    by_cases h : i = k
    · simp only [if_pos h]
      exact hd x hx
    · simp only [if_neg h]
      exact hasFDerivAt_const 0 x
  have hsum : ∀ x, ∑ i, (if i = k then B' x else 0) (Pi.single i 1) = B' x (Pi.single k 1) := by
    intro x
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro i _ hik
      rw [if_neg hik, ContinuousLinearMap.zero_apply]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hi' : IntegrableOn (fun x => ∑ i, (if i = k then B' x else 0) (Pi.single i 1))
      (Set.Icc a b) := by
    simpa only [hsum] using hi
  have h := Ch02.box_flux_eq_dilatation a b hle (fun i x => if i = k then B x else 0)
    (fun i x => if i = k then B' x else 0) hc' hd' hi'
  simp only [hsum] at h
  rw [Finset.sum_eq_single k] at h
  · simp only [if_pos (rfl : k = k)] at h
    exact h
  · intro i _ hik
    simp only [if_neg hik, integral_zero, sub_self]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ### Appendix C: the delta function and its derivatives -/

/-- Eqs. (C.7)–(C.8) for a polynomial test function `g(x) = Σₘ cₘxᵐ` (so `cₘ = g⁽ᵐ⁾(0)/m!` and the
Taylor series (C.7) is exact): `∫ Dₙ(x)g(x) dx = Σₘ cₘn^{−m}μ̂ₘ`, with `μ̂ₘ` the standardized
moments of Eq. (C.6). -/
theorem delta_sequence_polynomial (n : ℝ) (hn : 0 < n) (N : ℕ) (c : ℕ → ℝ) :
    ∫ x, n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2)
        * ∑ m ∈ Finset.range (N + 1), c m * x ^ m
      = ∑ m ∈ Finset.range (N + 1), c m * (n⁻¹ ^ m
          * ∫ y, y ^ m * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2))) := by
  have hI : ∀ m : ℕ, Integrable fun x : ℝ =>
      x ^ m * (n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2)) := by
    intro m
    have hb : (0 : ℝ) < n ^ 2 / 2 := by positivity
    have hm : (-1 : ℝ) < (m : ℝ) := by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    refine ((integrable_rpow_mul_exp_neg_mul_sq hb hm).const_mul
      (n / Real.sqrt (2 * π))).congr (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_natCast]
    ring
  have e : ∀ x : ℝ, n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2)
      * ∑ m ∈ Finset.range (N + 1), c m * x ^ m
      = ∑ m ∈ Finset.range (N + 1),
          c m * (x ^ m * (n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2))) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [e]
  rw [integral_finset_sum _ fun m _ => (hI m).const_mul (c m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_mul_left, delta_sequence_moment n hn m]

/-- Repeated integration by parts: if `d k` are the successive derivatives of `d 0` and `G k`
those of `G 0`, and all the products `G j · d k` are integrable, then
`∫ G₀ dₘ = (−1)ᵐ∫ Gₘ d₀`. -/
theorem integral_iterated_ibp (d G : ℕ → ℝ → ℝ) (hd : ∀ k x, HasDerivAt (d k) (d (k + 1) x) x)
    (hG : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x)
    (hint : ∀ j k, Integrable fun x => G j x * d k x) (m : ℕ) :
    ∫ x, G 0 x * d m x = (-1) ^ m * ∫ x, G m x * d 0 x := by
  have step : ∀ j k, ∫ x, G j x * d (k + 1) x = -∫ x, G (j + 1) x * d k x := fun j k =>
    integral_mul_deriv_eq_deriv_mul_of_integrable (hG j) (hd k) (hint j (k + 1))
      (hint (j + 1) k) (hint j k)
  have key : ∀ m j, ∫ x, G j x * d m x = (-1) ^ m * ∫ x, G (j + m) x * d 0 x := by
    intro m
    induction m with
    | zero =>
      intro j
      simp
    | succ m ih =>
      intro j
      rw [step, ih (j + 1), pow_succ, show j + 1 + m = j + (m + 1) by ring]
      ring
  have h := key m 0
  rwa [zero_add] at h

/-- Eq. (C.23): `∫ δ⁽ᵐ⁾(x)g(x) dx = (−1)ᵐg⁽ᵐ⁾(0)`, as the limit of the delta sequence. With
`d n k` the `k`-th derivative of `D_{n+1}` and `G k` that of `g` (integrable products, and a
bounded continuous `g⁽ᵐ⁾`), `∫ g(x)D⁽ᵐ⁾_{n+1}(x) dx → (−1)ᵐg⁽ᵐ⁾(0)`. -/
theorem delta_iterated_deriv_limit (d : ℕ → ℕ → ℝ → ℝ) (hd0 : ∀ n, d n 0 = deltaSeq n)
    (hd : ∀ n k x, HasDerivAt (d n k) (d n (k + 1) x) x) (G : ℕ → ℝ → ℝ)
    (hG : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x)
    (hint : ∀ n j k, Integrable fun x => G j x * d n k x) (m : ℕ) (hc : Continuous (G m))
    (C : ℝ) (hC : ∀ x, |G m x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, G 0 x * d n m x) atTop (𝓝 ((-1) ^ m * G m 0)) := by
  have hl := (delta_sequence_limit (G m) hc C hC).const_mul ((-1) ^ m)
  refine hl.congr fun n => ?_
  beta_reduce
  rw [integral_iterated_ibp (d n) G (hd n) hG (hint n) m, hd0]
  congr 1
  congr 1
  funext x
  simp only [deltaSeq]
  ring

/-- The change of variables `x = a + by`: `∫ H(x)F((x − a)/b) dx = |b|∫ H(a + by)F(y) dy`. -/
theorem integral_comp_affine (H F : ℝ → ℝ) (a b : ℝ) (hb : b ≠ 0) :
    ∫ x, H x * F ((x - a) / b) = |b| * ∫ y, H (a + b * y) * F y := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun z => H (a + z) * F (z / b)) a
  simp only at h1
  have e1 : (fun x : ℝ => H x * F ((x - a) / b))
      = fun x => H (a + (x - a)) * F ((x - a) / b) := by
    funext x
    rw [show a + (x - a) = x by ring]
  have h2 := Measure.integral_comp_mul_left (fun y => H (a + b * y) * F y) b⁻¹
  simp only [smul_eq_mul, inv_inv] at h2
  have e2 : (fun z : ℝ => H (a + z) * F (z / b))
      = fun z => H (a + b * (b⁻¹ * z)) * F (b⁻¹ * z) := by
    funext z
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul, div_eq_inv_mul z b]
  rw [e1, h1, e2, h2]

/-- Eq. (C.25): `∫ δ⁽ᵐ⁾((x − a)/b)g(x) dx = (−b)ᵐ|b|g⁽ᵐ⁾(a)`, as the limit of the delta sequence:
with `x = a + by`, `∫ g(x)D⁽ᵐ⁾_{n+1}((x − a)/b) dx = |b|∫ g(a + by)D⁽ᵐ⁾_{n+1}(y) dy`, and the
`k`-th derivative of `y ↦ g(a + by)` is `bᵏg⁽ᵏ⁾(a + by)`. -/
theorem delta_deriv_scaling_limit (d : ℕ → ℕ → ℝ → ℝ) (hd0 : ∀ n, d n 0 = deltaSeq n)
    (hd : ∀ n k x, HasDerivAt (d n k) (d n (k + 1) x) x) (G : ℕ → ℝ → ℝ)
    (hG : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x) (a b : ℝ) (hb : b ≠ 0)
    (hint : ∀ n j k, Integrable fun y => b ^ j * G j (a + b * y) * d n k y) (m : ℕ)
    (hc : Continuous (G m)) (C : ℝ) (hC : ∀ x, |G m x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, G 0 x * d n m ((x - a) / b)) atTop
      (𝓝 ((-b) ^ m * |b| * G m a)) := by
  have hGb : ∀ k y, HasDerivAt (fun y => b ^ k * G k (a + b * y))
      (b ^ (k + 1) * G (k + 1) (a + b * y)) y := by
    intro k y
    have h1 : HasDerivAt (fun y : ℝ => a + b * y) b y := by
      simpa using ((hasDerivAt_id' y).const_mul b).const_add a
    have h2 := ((hG k (a + b * y)).comp y h1).const_mul (b ^ k)
    refine h2.congr_deriv ?_
    ring
  have hcG : Continuous fun y => b ^ m * G m (a + b * y) :=
    continuous_const.mul (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hbd : ∀ y, |b ^ m * G m (a + b * y)| ≤ |b| ^ m * C := by
    intro y
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have hl := (delta_sequence_limit (fun y => b ^ m * G m (a + b * y)) hcG (|b| ^ m * C)
    hbd).const_mul (|b| * (-1) ^ m)
  simp only [mul_zero, add_zero] at hl
  have e : |b| * (-1) ^ m * (b ^ m * G m a) = (-b) ^ m * |b| * G m a := by
    rw [neg_pow b m]
    ring
  rw [e] at hl
  refine hl.congr fun n => ?_
  beta_reduce
  have h := integral_iterated_ibp (d n) (fun k y => b ^ k * G k (a + b * y)) (hd n) hGb
    (hint n) m
  simp only [pow_zero, one_mul, hd0] at h
  rw [integral_comp_affine (G 0) (d n m) a b hb, h, mul_assoc]
  congr 2
  congr 1
  funext x
  simp only [deltaSeq]
  ring

/-- Eqs. (C.24)–(C.26): `δ⁽ᵐ⁾((x − a)/b) = bᵐ|b|δ⁽ᵐ⁾(x − a)`, as limits of the delta sequence
applied to a test function: both `∫ g(x)D⁽ᵐ⁾_{n+1}((x − a)/b) dx` and
`bᵐ|b|∫ g(x)D⁽ᵐ⁾_{n+1}(x − a) dx` tend to `(−b)ᵐ|b|g⁽ᵐ⁾(a)` (Eq. (C.25)); for `m = 1` this is
`δ⁽¹⁾((x − a)/b) = b|b|δ⁽¹⁾(x − a)` (C.26). -/
theorem delta_deriv_scaling (d : ℕ → ℕ → ℝ → ℝ) (hd0 : ∀ n, d n 0 = deltaSeq n)
    (hd : ∀ n k x, HasDerivAt (d n k) (d n (k + 1) x) x) (G : ℕ → ℝ → ℝ)
    (hG : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x) (a b : ℝ) (hb : b ≠ 0)
    (hint : ∀ n j k, Integrable fun y => b ^ j * G j (a + b * y) * d n k y)
    (hint1 : ∀ n j k, Integrable fun y => (1 : ℝ) ^ j * G j (a + 1 * y) * d n k y) (m : ℕ)
    (hc : Continuous (G m)) (C : ℝ) (hC : ∀ x, |G m x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, G 0 x * d n m ((x - a) / b)) atTop
        (𝓝 ((-b) ^ m * |b| * G m a)) ∧
      Tendsto (fun n : ℕ => b ^ m * |b| * ∫ x, G 0 x * d n m ((x - a) / 1)) atTop
        (𝓝 ((-b) ^ m * |b| * G m a)) := by
  refine ⟨delta_deriv_scaling_limit d hd0 hd G hG a b hb hint m hc C hC, ?_⟩
  have h1 := (delta_deriv_scaling_limit d hd0 hd G hG a 1 one_ne_zero hint1 m hc C
    hC).const_mul (b ^ m * |b|)
  have e : b ^ m * |b| * ((-1) ^ m * |(1 : ℝ)| * G m a) = (-b) ^ m * |b| * G m a := by
    rw [abs_one, neg_pow b m]
    ring
  rw [e] at h1
  exact h1

/-- Eq. (C.27) for a polynomial test function: the Taylor series
`g(h) = Σₘ hᵐg⁽ᵐ⁾(0)/m!` is exact (with `g⁽ᵐ⁾(0) = m!cₘ`). -/
theorem polynomial_taylor (p : Polynomial ℝ) (h : ℝ) :
    p.eval h = ∑ m ∈ Finset.range (p.natDegree + 1),
      h ^ m / (m.factorial : ℝ) * (Polynomial.derivative^[m] p).eval 0 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_ring

/-- Eqs. (C.28)–(C.30) in weak form: with `∫ δ(x − h)g(x) dx = g(h)` (C.28, the Dirac measure at
`h`) and `∫ δ⁽ᵐ⁾(x)g(x) dx = (−1)ᵐg⁽ᵐ⁾(0)` (C.23), the Taylor series (C.27) of a polynomial test
function reads `∫ δ(x − h)g(x) dx = Σₘ ((−h)ᵐ/m!)∫ δ⁽ᵐ⁾(x)g(x) dx` (C.29), i.e.
`δ(x − h) = Σₘ (−h)ᵐδ⁽ᵐ⁾(x)/m!` (C.30). -/
theorem delta_shift_series (p : Polynomial ℝ) (h : ℝ) :
    ∫ x, p.eval x ∂(Measure.dirac h)
      = ∑ m ∈ Finset.range (p.natDegree + 1),
          (-h) ^ m / (m.factorial : ℝ) * ((-1) ^ m * (Polynomial.derivative^[m] p).eval 0) := by
  rw [integral_dirac, polynomial_taylor p h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_pow h m]
  have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(h ^ m / (m.factorial : ℝ) * (Polynomial.derivative^[m] p).eval 0)) * h1

/-- Eqs. (C.33), (C.37): if `Sₙ(x) → H(x)` for `x ≠ 0` (`H(x) = 1` for `x > 0`, `0` for `x < 0`)
with `|Sₙ| ≤ 1`, then for integrable `g`, `∫ Sₙ(x)g(x) dx → ∫₀^∞ g(x) dx = ∫ H(x)g(x) dx`
(dominated convergence). -/
theorem step_sequence_integral_limit (S : ℕ → ℝ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (S n) volume) (hb : ∀ n x, |S n x| ≤ 1)
    (hl : ∀ x, x ≠ 0 → Tendsto (fun n => S n x) atTop (𝓝 (if 0 < x then 1 else 0)))
    (g : ℝ → ℝ) (hg : Integrable g) :
    Tendsto (fun n : ℕ => ∫ x, S n x * g x) atTop (𝓝 (∫ x in Set.Ioi 0, g x)) := by
  have hH : ∫ x in Set.Ioi 0, g x = ∫ x, (if 0 < x then 1 else 0) * g x := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : 0 < x
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), if_pos hx, one_mul]
    · simp only [Set.indicator_of_not_mem (fun h => hx (Set.mem_Ioi.mp h)), if_neg hx, zero_mul]
  rw [hH]
  refine tendsto_integral_of_dominated_convergence (fun x => |g x|)
    (fun n => (hm n).mul hg.aestronglyMeasurable) hg.abs (fun n => ae_of_all _ fun x => ?_) ?_
  · show ‖S n x * g x‖ ≤ |g x|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb n x)
  · have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [h0] with x hx
    exact (hl x hx).mul_const (g x)

/-- The standardized Gaussian density `φ(z) = (2π)^{−1/2}e^{−z²/2}`. -/
def stdGauss (z : ℝ) : ℝ := 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * z ^ 2)

theorem stdGauss_nonneg (z : ℝ) : 0 ≤ stdGauss z := by
  unfold stdGauss
  positivity

theorem stdGauss_integrable : Integrable stdGauss :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / Real.sqrt (2 * π))

theorem stdGauss_integral : ∫ z, stdGauss z = 1 := by
  have h := delta_sequence_norm 1 one_pos
  rw [one_pow] at h
  exact h

/-- Eq. (C.31): `S_{n+1}(x) = ∫_{−∞}^x D_{n+1}(y) dy = ∫_{−∞}^{(n+1)x} φ(z) dz` (substituting
`z = (n + 1)y`). -/
theorem heavisideSeq_eq (n : ℕ) (x : ℝ) :
    heavisideSeq n x = ∫ z, Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ y, Set.indicator (Set.Iic x) (deltaSeq n) y
      = ((n : ℝ) + 1)
        * Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss (((n : ℝ) + 1) * y) := by
    intro y
    by_cases hy : y ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy),
        Set.indicator_of_mem (Set.mem_Iic.mpr (mul_le_mul_of_nonneg_left hy ha.le))]
      simp only [deltaSeq, stdGauss]
      rw [show -(1 / 2) * (((n : ℝ) + 1) * y) ^ 2 = -(((n : ℝ) + 1) ^ 2 / 2) * y ^ 2 by ring]
      ring
    · rw [Set.indicator_of_not_mem (fun h' => hy (Set.mem_Iic.mp h')),
        Set.indicator_of_not_mem (fun h' => hy (le_of_mul_le_mul_left (Set.mem_Iic.mp h') ha)),
        mul_zero]
  calc heavisideSeq n x = ∫ y, Set.indicator (Set.Iic x) (deltaSeq n) y :=
        (integral_indicator measurableSet_Iic).symm
    _ = ∫ y, ((n : ℝ) + 1)
          * Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss (((n : ℝ) + 1) * y) :=
        integral_congr_ae (ae_of_all _ h1)
    _ = ((n : ℝ) + 1)
          * ∫ y, Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss (((n : ℝ) + 1) * y) :=
        integral_mul_left _ _
    _ = ∫ z, Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z := by
        rw [Measure.integral_comp_mul_left (Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss)
          ((n : ℝ) + 1), smul_eq_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc,
          mul_inv_cancel₀ ha.ne', one_mul]

/-- `0 ≤ S_{n+1}(x) ≤ 1`. -/
theorem heavisideSeq_abs_le (n : ℕ) (x : ℝ) : |heavisideSeq n x| ≤ 1 := by
  rw [heavisideSeq_eq, abs_le]
  have hint : Integrable (Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss) :=
    stdGauss_integrable.indicator measurableSet_Iic
  have h0 : 0 ≤ ∫ z, Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z :=
    integral_nonneg fun z => Set.indicator_nonneg (fun z _ => stdGauss_nonneg z) z
  constructor
  · linarith
  · calc ∫ z, Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z ≤ ∫ z, stdGauss z :=
          integral_mono hint stdGauss_integrable
            (Set.indicator_le_self' fun z _ => stdGauss_nonneg z)
      _ = 1 := stdGauss_integral

/-- `S_{n+1}` is nondecreasing (hence measurable). -/
theorem heavisideSeq_monotone (n : ℕ) : Monotone (heavisideSeq n) := by
  intro x y hxy
  rw [heavisideSeq_eq, heavisideSeq_eq]
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine integral_mono (stdGauss_integrable.indicator measurableSet_Iic)
    (stdGauss_integrable.indicator measurableSet_Iic) fun z => ?_
  exact Set.indicator_le_indicator_of_subset
    (Set.Iic_subset_Iic.mpr (mul_le_mul_of_nonneg_left hxy ha.le)) (fun z => stdGauss_nonneg z) z

/-- Eq. (C.32): `S_{n+1}(x) → H(x)` for `x ≠ 0` (dominated convergence in `z`, since
`(n + 1)x → ±∞`). -/
theorem heavisideSeq_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => heavisideSeq n x) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss) volume :=
    fun n => stdGauss_integrable.aestronglyMeasurable.indicator measurableSet_Iic
  have hbound : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure ℝ),
      ‖Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z‖ ≤ stdGauss z :=
    fun n => ae_of_all _ fun z => (norm_indicator_le_norm_self _ _).trans
      (le_of_eq (Real.norm_of_nonneg (stdGauss_nonneg z)))
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |x|) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))).atTop_mul_const
      (abs_pos.mpr hx)
  have hlim : ∀ z, Tendsto (fun n : ℕ => Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z)
      atTop (𝓝 (if 0 < x then stdGauss z else 0)) := by
    intro z
    by_cases hpos : 0 < x
    · rw [if_pos hpos]
      have hev : ∀ᶠ n : ℕ in atTop,
          Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z = stdGauss z := by
        filter_upwards [h1.eventually (eventually_ge_atTop z)] with n hn
        rw [abs_of_pos hpos] at hn
        exact Set.indicator_of_mem (Set.mem_Iic.mpr hn) _
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    · rw [if_neg hpos]
      have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
      have hev : ∀ᶠ n : ℕ in atTop,
          Set.indicator (Set.Iic (((n : ℝ) + 1) * x)) stdGauss z = 0 := by
        filter_upwards [h1.eventually (eventually_gt_atTop (-z))] with n hn
        rw [abs_of_neg hneg] at hn
        refine Set.indicator_of_not_mem (fun h' => ?_) _
        have h'' := Set.mem_Iic.mp h'
        nlinarith
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hfin := tendsto_integral_of_dominated_convergence stdGauss hmeas stdGauss_integrable
    hbound (ae_of_all _ hlim)
  have e : ∫ z, (if 0 < x then stdGauss z else 0) = if 0 < x then 1 else 0 := by
    by_cases hpos : 0 < x
    · simp only [if_pos hpos]
      exact stdGauss_integral
    · simp only [if_neg hpos, integral_zero]
  rw [e] at hfin
  exact hfin.congr fun n => (heavisideSeq_eq n x).symm

/-- Eq. (C.33): the Heaviside function as the limit of `S_{n+1}(x) = ∫_{−∞}^x D_{n+1}(y) dy`:
`∫ H(x)g(x) dx = lim ∫ S_{n+1}(x)g(x) dx = ∫₀^∞ g(x) dx` for integrable `g`. -/
theorem heaviside_sequence_integral (g : ℝ → ℝ) (hg : Integrable g) :
    Tendsto (fun n : ℕ => ∫ x, heavisideSeq n x * g x) atTop (𝓝 (∫ x in Set.Ioi 0, g x)) :=
  step_sequence_integral_limit heavisideSeq
    (fun n => (heavisideSeq_monotone n).measurable.aestronglyMeasurable)
    heavisideSeq_abs_le (fun x hx => heavisideSeq_tendsto x hx) g hg

/-- Exercise C.3, Eqs. (C.36)–(C.37): the sequence `S̄ₙ(x) = exp(−e^{−nx})` also defines the
Heaviside function: `∫ S̄ₙ(x)g(x) dx → ∫₀^∞ g(x) dx = ∫ H(x)g(x) dx`. -/
theorem exp_step_integral_limit (g : ℝ → ℝ) (hg : Integrable g) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-Real.exp (-((n : ℝ) * x))) * g x) atTop
      (𝓝 (∫ x in Set.Ioi 0, g x)) :=
  step_sequence_integral_limit (fun n x => Real.exp (-Real.exp (-((n : ℝ) * x))))
    (fun n => (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-Real.exp (-((n : ℝ) * x)))).aestronglyMeasurable)
    (fun n x => by
      show |Real.exp (-Real.exp (-((n : ℝ) * x)))| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.exp_pos _).le)).trans_eq Real.exp_zero)
    (fun x hx => step_sequence_limit x hx) g hg

end PopeTF.Appendix
