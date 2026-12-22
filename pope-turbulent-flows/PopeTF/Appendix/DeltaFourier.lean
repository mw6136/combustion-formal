import PopeTF.Appendix.Analysis

/-!
# Delta functions and Fourier transforms (Pope, Appendices C and D)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Dirac delta is the Dirac measure, or the limit of the Gaussian delta sequence
`Dₙ(x) = n(2π)^{−1/2}exp(−½n²x²)` of Eq. (C.4); generalized-function statements are proved as
limits of integrals against continuous bounded test functions. The Fourier transform has
Pope's normalization `F{f}(ω) = (1/2π)∫ f(t)e^{−iωt} dt`, Eq. (D.1).

## Main results

* `dirac_mass`, `dirac_integral` — Eqs. (C.1)–(C.3): the delta function as a measure, with unit
  mass at `x = 0` and `∫ δ(x)g(x) dx = g(0)`.
* `delta_sequence_moment` — Eq. (C.6): the moments `∫ xᵐDₙ(x) dx = n^{−m}μ̂ₘ` of the delta
  sequence.
* `delta_sequence_limit` — Eq. (C.9) (and (C.10)–(C.12) for the sequence):
  `∫ D_{n+1}(x)g(x) dx → g(0)`.
* `dirac_product` — Eqs. (C.13)–(C.15): `f(x)δ(x − a) = f(a)δ(x − a)`.
* `delta_scaling_limit` — Eqs. (C.16)–(C.18): `δ((x − a)/b) = |b|δ(x − a)`.
* `step_sequence_limit` — Eq. (C.36) (and (C.32)): `exp(−e^{−nx}) → H(x)`.
* `fourierT` — Eq. (D.1): the Fourier transform `F{f}(ω) = (1/2π)∫ f(t)e^{−iωt} dt`.
* `fourierT_conj` — Eq. (D.5): the Fourier transform of a real function has conjugate symmetry,
  `g(ω) = g*(−ω)`.
* `cosTransform2` — Eq. (D.8): twice the Fourier transform of a real even function,
  `ḡ(ω) = (2/π)∫₀^∞ f(t)cos(ωt) dt`.
* `convolution_fourier` — Eqs. (D.14)–(D.15): the convolution `h = f_a ∗ f_b` has
  `F{h} = 2πF{f_a}F{f_b}`.
* `parseval` — Eqs. (D.16)–(D.19): Parseval's theorems, `∫ f_a f_b dt = 2π∫ g_a(ω)g_b(−ω) dω`.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix C -/

/-- Eqs. (C.1)–(C.2): as a measure, the delta function `δ(x)` puts no mass at `x ≠ 0`, unit mass
at `x = 0`, and its integral over the line is one. -/
theorem dirac_mass (x : ℝ) (hx : x ≠ 0) :
    Measure.dirac (0 : ℝ) {x} = 0 ∧ Measure.dirac (0 : ℝ) {0} = 1 ∧
      Measure.dirac (0 : ℝ) Set.univ = 1 := by
  refine ⟨?_, ?_, measure_univ⟩
  · rw [Measure.dirac_apply]
    exact Set.indicator_of_not_mem (fun h => hx (Set.mem_singleton_iff.mp h).symm) _
  · rw [Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ))]
    rfl

/-- Eq. (C.3): the integral `∫ δ(x)g(x) dx = g(0)`. -/
theorem dirac_integral (g : ℝ → ℝ) : ∫ x, g x ∂(Measure.dirac (0 : ℝ)) = g 0 :=
  integral_dirac g 0

/-- Eq. (C.6): the moments of the Gaussian delta sequence are
`∫ xᵐDₙ(x) dx = n^{−m} μ̂ₘ`, with `μ̂ₘ = ∫ yᵐ (2π)^{−1/2}e^{−y²/2} dy` the standardized moments. -/
theorem delta_sequence_moment (n : ℝ) (hn : 0 < n) (m : ℕ) :
    ∫ x, x ^ m * (n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2))
      = n⁻¹ ^ m * ∫ y, y ^ m * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hs0 : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := Measure.integral_comp_mul_left
    (fun y => y ^ m * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2))) n
  simp only [smul_eq_mul] at h
  rw [abs_of_pos (inv_pos.mpr hn)] at h
  have e : (fun x : ℝ => x ^ m * (n / Real.sqrt (2 * π) * Real.exp (-(n ^ 2 / 2) * x ^ 2)))
      = fun x => n⁻¹ ^ m * n
          * ((n * x) ^ m * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * (n * x) ^ 2))) := by
    funext x
    rw [show -(1 / 2) * (n * x) ^ 2 = -(n ^ 2 / 2) * x ^ 2 by ring, mul_pow, inv_pow]
    field_ring
  rw [e, integral_mul_left, h]
  field_ring

/-- Eq. (C.9) (with Eqs. (C.10)–(C.12)): the Gaussian delta sequence `D_{n+1}` sifts every bounded
continuous test function in the limit, `∫ D_{n+1}(x)g(x) dx → g(0)`. -/
theorem delta_sequence_limit (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2) * g x) atTop (𝓝 (g 0)) := by
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hs0 : Real.sqrt (2 * π) ≠ 0 := hs.ne'
  have hcv : ∀ n : ℕ, ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2) * g x
      = ∫ y, 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2) * g (y / ((n : ℝ) + 1)) := by
    intro n
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha0 : (n : ℝ) + 1 ≠ 0 := ha.ne'
    have h := Measure.integral_comp_mul_left
      (fun y => 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2) * g (y / ((n : ℝ) + 1)))
      ((n : ℝ) + 1)
    simp only [smul_eq_mul] at h
    rw [abs_of_pos (inv_pos.mpr ha)] at h
    have e : (fun x : ℝ => ((n : ℝ) + 1) / Real.sqrt (2 * π)
          * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2) * g x)
        = fun x => ((n : ℝ) + 1) * (1 / Real.sqrt (2 * π)
          * Real.exp (-(1 / 2) * (((n : ℝ) + 1) * x) ^ 2)
          * g (((n : ℝ) + 1) * x / ((n : ℝ) + 1))) := by
      funext x
      rw [mul_div_cancel_left₀ x ha0,
        show -(1 / 2) * (((n : ℝ) + 1) * x) ^ 2 = -(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2 by ring]
      ring
    rw [e, integral_mul_left, h, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hlim : ∫ y, 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2) * g 0 = g 0 := by
    rw [integral_mul_right, integral_mul_left, integral_gaussian,
      show π / (1 / 2) = 2 * π by ring, one_div, inv_mul_cancel₀ hs0, one_mul]
  rw [show (fun n : ℕ => ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
      * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2) * g x)
      = fun n : ℕ => ∫ y, 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2)
          * g (y / ((n : ℝ) + 1)) from funext hcv, ← hlim]
  refine tendsto_integral_of_dominated_convergence
    (fun y => C * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2))) ?_ ?_ ?_ ?_
  · intro n
    have hc : Continuous fun y : ℝ => 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2)
        * g (y / ((n : ℝ) + 1)) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (1 / Real.sqrt (2 * π))).const_mul C
  · intro n
    refine ae_of_all _ fun y => ?_
    have hφ0 : 0 ≤ 1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2) := by positivity
    show ‖1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2) * g (y / ((n : ℝ) + 1))‖
      ≤ C * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * y ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ0, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) hφ0
  · refine ae_of_all _ fun y => ?_
    have h0 : Tendsto (fun n : ℕ => y / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul y
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [mul_one_div]
    exact ((hg.tendsto 0).comp h0).const_mul _

/-- Eqs. (C.13)–(C.15): `∫ g(x)[f(x)δ(x − a)] dx = g(a)f(a) = ∫ g(x)[f(a)δ(x − a)] dx`, i.e.
`f(x)δ(x − a) = f(a)δ(x − a)`. -/
theorem dirac_product (f g : ℝ → ℝ) (a : ℝ) :
    ∫ x, g x * f x ∂(Measure.dirac a) = g a * f a ∧
      ∫ x, g x * f a ∂(Measure.dirac a) = g a * f a :=
  ⟨integral_dirac (fun x => g x * f x) a, integral_dirac (fun x => g x * f a) a⟩

/-- Eqs. (C.16)–(C.18): `δ((x − a)/b) = |b|δ(x − a)`, as the limit of the delta sequence:
`∫ D_{n+1}((x − a)/b) g(x) dx → |b| g(a)`; for `b = −1` this is the symmetry
`δ(x − a) = δ(a − x)` (C.18). -/
theorem delta_scaling_limit (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C)
    (a b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ => ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * ((x - a) / b) ^ 2) * g x) atTop
      (𝓝 (|b| * g a)) := by
  have hcv : ∀ n : ℕ, ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * ((x - a) / b) ^ 2) * g x
      = |b| * ∫ y, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * y ^ 2) * g (a + b * y) := by
    intro n
    have h1 := integral_sub_right_eq_self (μ := volume)
      (fun z => ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * (z / b) ^ 2) * g (a + z)) a
    simp only at h1
    have e1 : (fun x : ℝ => ((n : ℝ) + 1) / Real.sqrt (2 * π)
          * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * ((x - a) / b) ^ 2) * g x)
        = fun x => ((n : ℝ) + 1) / Real.sqrt (2 * π)
          * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * ((x - a) / b) ^ 2) * g (a + (x - a)) := by
      funext x
      rw [show a + (x - a) = x by ring]
    have h2 := Measure.integral_comp_mul_left
      (fun y => ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * y ^ 2) * g (a + b * y)) b⁻¹
    simp only [smul_eq_mul, inv_inv] at h2
    have e2 : (fun z : ℝ => ((n : ℝ) + 1) / Real.sqrt (2 * π)
          * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * (z / b) ^ 2) * g (a + z))
        = fun z => ((n : ℝ) + 1) / Real.sqrt (2 * π)
          * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * (b⁻¹ * z) ^ 2) * g (a + b * (b⁻¹ * z)) := by
      funext z
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul, div_eq_inv_mul z b]
    rw [e1, h1, e2, h2]
  rw [show (fun n : ℕ => ∫ x, ((n : ℝ) + 1) / Real.sqrt (2 * π)
      * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * ((x - a) / b) ^ 2) * g x)
      = fun n : ℕ => |b| * ∫ y, ((n : ℝ) + 1) / Real.sqrt (2 * π)
        * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * y ^ 2) * g (a + b * y) from funext hcv]
  have hG : Continuous fun y => g (a + b * y) :=
    hg.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hlim := delta_sequence_limit (fun y => g (a + b * y)) hG C (fun y => hC _)
  simp only [mul_zero, add_zero] at hlim
  exact hlim.const_mul |b|

/-- Eq. (C.36) (cf. (C.32)): the sequence `S̄ₙ(x) = exp(−e^{−nx})` tends to the Heaviside function
`H(x)` for `x ≠ 0`. -/
theorem step_sequence_limit (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => Real.exp (-Real.exp (-((n : ℝ) * x)))) atTop
      (𝓝 (if 0 < x then 1 else 0)) := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * -x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (neg_pos.mpr h)
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * x))) atTop atTop := by
      refine (Real.tendsto_exp_atTop.comp h1).congr fun n => ?_
      simp only [Function.comp, mul_neg]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  · rw [if_pos h]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const h
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝 0) (𝓝 1) := by
      have h4 := (Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
      simpa using h4
    exact h3.comp h2

/-! ### Appendix D -/

/-- Eq. (D.1): the Fourier transform `F{f}(ω) = (1/2π)∫ f(t)e^{−iωt} dt`. -/
def fourierT (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  1 / (2 * π) * ∫ t, f t * Complex.exp (-(Complex.I * ω * t))

/-- Eq. (D.5): the Fourier transform of a real function has conjugate symmetry,
`g(ω) = g*(−ω)`. -/
theorem fourierT_conj (f : ℝ → ℝ) (ω : ℝ) :
    fourierT (fun t => (f t : ℂ)) (-ω) = starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω) := by
  simp only [fourierT, map_mul, ← integral_conj]
  congr 1
  · rw [map_div₀, map_one, map_mul, Complex.conj_ofReal, map_ofNat]
  · congr 1
    funext t
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]

/-- Eq. (D.8): twice the Fourier transform of a real even function (twice the cosine transform
(D.6)), `ḡ(ω) = (2/π)∫₀^∞ f(t)cos(ωt) dt`. -/
def cosTransform2 (f : ℝ → ℝ) (ω : ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (ω * t)

/-- Eqs. (D.14)–(D.15): the convolution `h(t) = ∫ f_a(t − s)f_b(s) ds` has Fourier transform
`F{h} = 2πF{f_a}F{f_b}` (assuming the double integral converges absolutely). -/
theorem convolution_fourier (fa fb : ℝ → ℂ) (ω : ℝ)
    (hint : Integrable (Function.uncurry fun t s =>
      fa (t - s) * fb s * Complex.exp (-(Complex.I * ω * t))) (volume.prod volume)) :
    fourierT (fun t => ∫ s, fa (t - s) * fb s) ω = 2 * π * fourierT fa ω * fourierT fb ω := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 : ∫ t, (∫ s, fa (t - s) * fb s) * Complex.exp (-(Complex.I * ω * t))
      = ∫ t, ∫ s, fa (t - s) * fb s * Complex.exp (-(Complex.I * ω * t)) := by
    congr 1
    funext t
    rw [← integral_mul_right]
  have e2 := integral_integral_swap hint
  have e3 : ∀ s, ∫ t, fa (t - s) * fb s * Complex.exp (-(Complex.I * ω * t))
      = fb s * Complex.exp (-(Complex.I * ω * s))
        * ∫ r, fa r * Complex.exp (-(Complex.I * ω * r)) := by
    intro s
    have h := integral_sub_right_eq_self (μ := volume)
      (fun r => fa r * Complex.exp (-(Complex.I * ω * r))) s
    simp only at h
    have e : (fun t : ℝ => fa (t - s) * fb s * Complex.exp (-(Complex.I * ω * t)))
        = fun t => fb s * Complex.exp (-(Complex.I * ω * s))
          * (fa (t - s) * Complex.exp (-(Complex.I * ω * ((t - s : ℝ) : ℂ)))) := by
      funext t
      rw [show -(Complex.I * (ω : ℂ) * (t : ℂ)) = -(Complex.I * ω * s)
        + -(Complex.I * ω * ((t - s : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add]
      ring
    rw [e, integral_mul_left, h]
  simp only [fourierT]
  rw [e1, e2]
  simp only [e3, integral_mul_right]
  field_ring

/-- Eqs. (D.16)–(D.19), Parseval's theorems: if `f_a(t) = ∫ g_a(ω)e^{iωt} dω` (Eq. (D.2)) and
`g_b = F{f_b}`, then `∫ f_a f_b dt = 2π∫ g_a(ω)g_b(−ω) dω` (assuming the double integral
converges absolutely); with `f_a = f_b = f` this is `∫ f² dt = 2π∫ g(ω)g(−ω) dω` (D.19). -/
theorem parseval (fa fb ga : ℝ → ℂ)
    (hinv : ∀ t, fa t = ∫ ω, ga ω * Complex.exp (Complex.I * ω * t))
    (hint : Integrable (Function.uncurry fun (t ω : ℝ) =>
      ga ω * Complex.exp (Complex.I * ω * t) * fb t) (volume.prod volume)) :
    ∫ t, fa t * fb t = 2 * π * ∫ ω, ga ω * fourierT fb (-ω) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 : ∫ t, fa t * fb t
      = ∫ t : ℝ, ∫ ω : ℝ, ga ω * Complex.exp (Complex.I * ω * t) * fb t := by
    congr 1
    funext t
    rw [hinv t, ← integral_mul_right]
  have e2 := integral_integral_swap hint
  have e3 : ∀ ω : ℝ, ∫ t : ℝ, ga ω * Complex.exp (Complex.I * ω * t) * fb t
      = ga ω * ∫ t : ℝ, fb t * Complex.exp (-(Complex.I * ((-ω : ℝ) : ℂ) * t)) := by
    intro ω
    rw [← integral_mul_left]
    congr 1
    funext t
    rw [show -(Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) = Complex.I * ω * t by push_cast; ring]
    ring
  rw [e1, e2]
  simp only [e3, fourierT]
  rw [← integral_mul_left]
  congr 1
  funext ω
  field_ring

end PopeTF.Appendix
