import PopeTF.Ch03.Supplement
import PopeTF.Ch06.Shells
import PopeTF.Ch12.Lagrangian

/-!
# The remaining results (Pope, Sections 3.3–3.8)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Chapter 3 results not stated in the other files: the error function, Exercise 3.13, the joint
CDF and joint PDF of two random variables, a conditional PDF that is a delta function, the
square of the sample mean, the standardized joint-normal PDF, conditional means in a Gaussian
process, the `N`-point laws of a random field, the energy spectrum function, and the long-time
limit behind the variance of a time average.

## Main results

* `errorFn`, `stdNormalCdf_zero`, `stdNormalCdf_erf` — the error function, and the standardized
  Gaussian CDF `Φ(V) = ½[1 + erf(V/√2)]`, with `Φ(0) = 1/2`, Eq. (3.45).
* `poly_integral`, `ex313_standardized` — the PDF sketched in Fig. 3.12 has zeroth, first and
  second moments `1`, `0` and `1` for `a² = (6/11)(1 + 2√3)`, `b = √3 a` and `h(a + b/2) = 1`,
  Exercise 3.13, Eq. (3.81).
* `jointCdf`, `jointCdf_mono`, `jointCdf_atBot`, `jointCdf_atTop`, `prob_rect`,
  `jointCdf_rect_nonneg` — the joint CDF `F₁₂(V₁, V₂) ≡ P{U₁ < V₁, U₂ < V₂}` is
  nondecreasing, tends to `0` as `V₁ → −∞` and to the marginal CDF as `V₁ → ∞`, and gives the
  probability of a rectangle as `F₁₂(V₁b, V₂b) − F₁₂(V₁ₐ, V₂b) − F₁₂(V₁b, V₂ₐ) + F₁₂(V₁ₐ, V₂ₐ)`,
  which is nonnegative, Eqs. (3.82)–(3.85), (3.87).
* `jointPdfOf`, `jointPdfOf_eq`, `rect_eq_integral`, `jointPdf_nonneg` — the joint PDF
  `f₁₂ ≡ ∂²F₁₂/∂V₁∂V₂`, whose integral over a rectangle is the rectangle's probability and
  which is nonnegative, Eqs. (3.86)–(3.88).
* `abs_conditional_delta` — for `U₂ = |U₁|` the conditional PDF of `U₂` given `U₁ = V₁` is
  `δ(V₂ − |V₁|)`, Exercise 3.19, Eq. (3.105).
* `sample_mean_sq_double` — `⟨U⟩_N² = N⁻² ΣₙΣₘ U⁽ⁿ⁾U⁽ᵐ⁾`, Eq. (3.128).
* `stdJointNormalPdf`, `stdJointNormalPdf_eq_prod` — the standardized joint-normal PDF is the
  product of `D` standardized Gaussian PDFs, Exercise 3.25, Eq. (3.129).
* `gaussian_process_conditional` — the conditional means `⟨u̇|u = v⟩ = 0` and
  `⟨ü|u = v⟩ = −v⟨u̇²⟩/⟨u²⟩` of a stationary Gaussian process, from the joint-normal
  conditional mean, Exercise 3.33, Eqs. (3.150)–(3.151).
* `nPointLaw`, `nPointLaw_prob` — the `N`-point, `N`-time joint distribution of a random
  velocity field, a probability distribution, Eq. (3.159).
* `IsEnergySpectrumOf`, `isotropic_energy_spectrum` — the energy spectrum function `E(κ)` of
  the velocity spectrum `Φᵢᵢ`, and `E(κ) = 2πκ²φ(κ)` when `Φᵢᵢ(κ) = φ(|κ|)`, Eq. (3.166).
* `square_autocorr_integral`, `time_average_variance` — the deterministic step of
  Exercise 3.37: for an even autocorrelation `ρ` with integral timescale `τ̄`,
  `T⁻¹∫₀ᵀ∫₀ᵀρ(t − s) ds dt → 2τ̄`, which gives `var(⟨U⟩_T) ∼ (2τ̄/T) var(U)`, Eq. (3.176), once
  the variance identity of the exercise (not formalized) is granted.

## Implementation notes

Delta functions are Dirac measures, and the delta-function integral of Eq. (3.166) is stated
in weak form, against test functions `g`.
-/

noncomputable section

namespace PopeTF.Ch03

open MeasureTheory Filter Topology Real

/-! ### The error function -/

/-- The error function `erf x = (2/√π) ∫₀ˣ e^{−t²} dt` (used in Eq. (3.45)). -/
def errorFn (x : ℝ) : ℝ := 2 / Real.sqrt π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- The standardized Gaussian PDF is integrable. -/
theorem integrable_gaussPdf : Integrable gaussPdf :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).div_const (Real.sqrt (2 * π))

/-- Eq. (3.45) at `V = 0`: `Φ(0) = 1/2`; half the probability lies below the mean. -/
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  have h := integral_add_compl (μ := volume) (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ)))
    integrable_gaussPdf
  rw [Set.compl_Iic, gaussian_norm] at h
  have h2 : ∫ x in Set.Ioi (0 : ℝ), gaussPdf x = 1 / 2 := by
    unfold gaussPdf
    rw [integral_div, integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring]
    have hs : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_ring
  unfold stdNormalCdf
  linarith

/-- Eq. (3.45): the standardized Gaussian CDF in terms of the error function,
`Φ(V) = ∫_{−∞}^V (2π)^{−1/2} e^{−x²/2} dx = ½[1 + erf(V/√2)]`. -/
theorem stdNormalCdf_erf (V : ℝ) :
    stdNormalCdf V = 1 / 2 * (1 + errorFn (V / Real.sqrt 2)) := by
  have hint : ∀ a : ℝ, IntegrableOn gaussPdf (Set.Iic a) :=
    fun a => integrable_gaussPdf.integrableOn
  have h1 := intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint V)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : ∫ x in (0 : ℝ)..V, (fun t => exp (-t ^ 2)) (x / Real.sqrt 2)
      = Real.sqrt 2 • ∫ x in ((0 : ℝ) / Real.sqrt 2)..(V / Real.sqrt 2),
          (fun t => exp (-t ^ 2)) x :=
    intervalIntegral.integral_comp_div (fun t => exp (-t ^ 2)) hs2.ne'
  simp only [zero_div, smul_eq_mul] at h2
  have e : ∀ x : ℝ, gaussPdf x = exp (-(x / Real.sqrt 2) ^ 2) / (Real.sqrt 2 * Real.sqrt π) := by
    intro x
    unfold gaussPdf
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  have h3 : ∫ x in (0 : ℝ)..V, gaussPdf x
      = (∫ x in (0 : ℝ)..V, exp (-(x / Real.sqrt 2) ^ 2)) / (Real.sqrt 2 * Real.sqrt π) := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun x _ => e x
  rw [h3, h2] at h1
  have h0 := stdNormalCdf_zero
  unfold stdNormalCdf at h0 ⊢
  unfold errorFn
  have key : ∫ x in Set.Iic V, gaussPdf x = 1 / 2 + Real.sqrt 2
      * (∫ x in (0 : ℝ)..V / Real.sqrt 2, exp (-x ^ 2)) / (Real.sqrt 2 * Real.sqrt π) := by
    linarith
  rw [key, mul_div_mul_left _ _ hs2.ne']
  ring

/-! ### Exercise 3.13 -/

/-- `∫ₗₒʰⁱ (c₀ + c₁V + c₂V² + c₃V³) dV` in closed form. -/
theorem poly_integral (c0 c1 c2 c3 lo hi : ℝ) (g : ℝ → ℝ)
    (hg : ∀ V, g V = c0 + c1 * V + c2 * V ^ 2 + c3 * V ^ 3) :
    ∫ V in lo..hi, g V = c0 * (hi - lo) + c1 * ((hi ^ 2 - lo ^ 2) / 2)
      + c2 * ((hi ^ 3 - lo ^ 3) / 3) + c3 * ((hi ^ 4 - lo ^ 4) / 4) := by
  have e : g = fun V => c0 + c1 * V + c2 * V ^ 2 + c3 * V ^ 3 := funext hg
  subst e
  have i0 : IntervalIntegrable (fun _ : ℝ => c0) volume lo hi :=
    continuous_const.intervalIntegrable lo hi
  have i1 : IntervalIntegrable (fun V : ℝ => c1 * V) volume lo hi :=
    (continuous_const.mul continuous_id').intervalIntegrable lo hi
  have i2 : IntervalIntegrable (fun V : ℝ => c2 * V ^ 2) volume lo hi :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable lo hi
  have i3 : IntervalIntegrable (fun V : ℝ => c3 * V ^ 3) volume lo hi :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable lo hi
  show ∫ V in lo..hi, (c0 + c1 * V + c2 * V ^ 2 + c3 * V ^ 3) = _
  -- `fun V => c1 * V` is an eta-redex, so `simp` cannot use `integral_const_mul` on it
  have hc1 : ∫ V in lo..hi, c1 * V = c1 * ((hi ^ 2 - lo ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  rw [intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1, hc1]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exercise 3.13, Eq. (3.81): the PDF sketched in Fig. 3.12 equals `h` on `[−a, 0]`, falls
linearly from `h` to zero on `[0, b]` (`f(V) = h − kV` there, with `kb = h`) and vanishes
elsewhere. It is standardized — its zeroth, first and second moments are `1`, `0` and `1` — for
`a² = (6/11)(1 + 2√3)`, `b = √3 a` and `h = 1/(a + b/2)` (stated as `h(a + b/2) = 1`). -/
theorem ex313_standardized (a b h k : ℝ) (ha2 : a ^ 2 = 6 / 11 * (1 + 2 * Real.sqrt 3))
    (hb : b = Real.sqrt 3 * a) (hh : h * (a + b / 2) = 1) (hk : k * b = h) :
    (∫ _ in (-a)..0, h) + (∫ V in (0 : ℝ)..b, (h - k * V)) = 1 ∧
      (∫ V in (-a)..0, V * h) + (∫ V in (0 : ℝ)..b, V * (h - k * V)) = 0 ∧
      (∫ V in (-a)..0, V ^ 2 * h) + (∫ V in (0 : ℝ)..b, V ^ 2 * (h - k * V)) = 1 := by
  set s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh' : h * (2 * a + b) = 2 := by linear_combination 2 * hh
  have ha2' : 11 * a ^ 2 = 6 * (1 + 2 * s) := by rw [ha2]; ring
  have e1 : ∫ _ in (-a)..0, h = h * a :=
    (poly_integral h 0 0 0 (-a) 0 (fun _ => h)
      (fun V => show h = h + 0 * V + 0 * V ^ 2 + 0 * V ^ 3 by ring)).trans (by ring)
  have e2 : ∫ V in (0 : ℝ)..b, (h - k * V) = h * b - k * b ^ 2 / 2 :=
    (poly_integral h (-k) 0 0 0 b (fun V => h - k * V)
      (fun V => show h - k * V = h + -k * V + 0 * V ^ 2 + 0 * V ^ 3 by ring)).trans (by ring)
  have e3 : ∫ V in (-a)..0, V * h = -(h * a ^ 2 / 2) :=
    (poly_integral 0 h 0 0 (-a) 0 (fun V => V * h)
      (fun V => show V * h = 0 + h * V + 0 * V ^ 2 + 0 * V ^ 3 by ring)).trans (by ring)
  have e4 : ∫ V in (0 : ℝ)..b, V * (h - k * V) = h * b ^ 2 / 2 - k * b ^ 3 / 3 :=
    (poly_integral 0 h (-k) 0 0 b (fun V => V * (h - k * V))
      (fun V => show V * (h - k * V) = 0 + h * V + -k * V ^ 2 + 0 * V ^ 3 by ring)).trans
      (by ring)
  have e5 : ∫ V in (-a)..0, V ^ 2 * h = h * a ^ 3 / 3 :=
    (poly_integral 0 0 h 0 (-a) 0 (fun V => V ^ 2 * h)
      (fun V => show V ^ 2 * h = 0 + 0 * V + h * V ^ 2 + 0 * V ^ 3 by ring)).trans (by ring)
  have e6 : ∫ V in (0 : ℝ)..b, V ^ 2 * (h - k * V) = h * b ^ 3 / 3 - k * b ^ 4 / 4 :=
    (poly_integral 0 0 h (-k) 0 b (fun V => V ^ 2 * (h - k * V))
      (fun V => show V ^ 2 * (h - k * V) = 0 + 0 * V + h * V ^ 2 + -k * V ^ 3 by ring)).trans
      (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    linear_combination (1 / 2 : ℝ) * hh' - b / 2 * hk
  · rw [e3, e4]
    linear_combination h / 6 * (b + s * a) * hb + h * a ^ 2 / 6 * hs - b ^ 2 / 3 * hk
  · rw [e5, e6]
    linear_combination
      (h / 12 * (b ^ 2 + b * s * a + s ^ 2 * a ^ 2) - h * (2 - s) * a ^ 2 * (4 + 3 * s) / 12) * hb
      + (2 - s) * a ^ 2 * (4 + 3 * s) / 12 * hh' + (2 * s - 1) / 66 * ha2'
      + (h * a ^ 3 * s / 12 + h * a ^ 3 * (4 + 3 * s) / 12 - a ^ 2 / 2 + 4 / 11) * hs
      - b ^ 3 / 4 * hk

/-! ### Joint random variables: the joint CDF -/

section Joint

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Eq. (3.82): the joint CDF `F₁₂(V₁, V₂) ≡ P{U₁ < V₁, U₂ < V₂}`. -/
def jointCdf (U1 U2 : Ω → ℝ) (V1 V2 : ℝ) : ℝ := (P {ω | U1 ω < V1 ∧ U2 ω < V2}).toReal

/-- Eq. (3.83): `F₁₂` is nondecreasing in each argument,
`F₁₂(V₁ + δV₁, V₂ + δV₂) ≥ F₁₂(V₁, V₂)` for `δV₁, δV₂ ≥ 0`. -/
theorem jointCdf_mono (U1 U2 : Ω → ℝ) {V1 V2 δ1 δ2 : ℝ} (h1 : 0 ≤ δ1) (h2 : 0 ≤ δ2) :
    jointCdf P U1 U2 V1 V2 ≤ jointCdf P U1 U2 (V1 + δ1) (V2 + δ2) := by
  unfold jointCdf
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono ?_)
  intro ω hω
  have hω' : U1 ω < V1 ∧ U2 ω < V2 := hω
  show U1 ω < V1 + δ1 ∧ U2 ω < V2 + δ2
  exact ⟨by linarith [hω'.1], by linarith [hω'.2]⟩

/-- Eq. (3.84): `F₁₂(−∞, V₂) = 0` — the event `{U₁ < −∞}` is impossible — i.e.
`F₁₂(V₁, V₂) → 0` as `V₁ → −∞`. -/
theorem jointCdf_atBot (U1 U2 : Ω → ℝ) (hU1 : Measurable U1) (V2 : ℝ) :
    Tendsto (fun V1 => jointCdf P U1 U2 V1 V2) atBot (𝓝 0) := by
  haveI : IsProbabilityMeasure (P.map U1) := isProbabilityMeasure_map hU1.aemeasurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ProbabilityTheory.tendsto_cdf_atBot (P.map U1)) (fun V1 => ENNReal.toReal_nonneg)
    (fun V1 => ?_)
  show jointCdf P U1 U2 V1 V2 ≤ ProbabilityTheory.cdf (P.map U1) V1
  rw [ProbabilityTheory.cdf_eq_toReal, Measure.map_apply hU1 measurableSet_Iic]
  unfold jointCdf
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono ?_)
  intro ω hω
  have hω' : U1 ω < V1 ∧ U2 ω < V2 := hω
  show U1 ω ≤ V1
  exact hω'.1.le

/-- Eq. (3.85): `F₁₂(∞, V₂) = P{U₂ < V₂} = F₂(V₂)` — the event `{U₁ < ∞}` is certain — i.e.
`F₁₂(V₁, V₂) → F₂(V₂)` as `V₁ → ∞`: the marginal CDF. -/
theorem jointCdf_atTop (U1 U2 : Ω → ℝ) (hU1 : Measurable U1) (V2 : ℝ) :
    Tendsto (fun V1 => jointCdf P U1 U2 V1 V2) atTop (𝓝 (cdfOf P U2 V2)) := by
  haveI : IsProbabilityMeasure (P.map U1) := isProbabilityMeasure_map hU1.aemeasurable
  have hlow : ∀ V1, cdfOf P U2 V2 - (1 - ProbabilityTheory.cdf (P.map U1) (V1 - 1))
      ≤ jointCdf P U1 U2 V1 V2 := by
    intro V1
    rw [ProbabilityTheory.cdf_eq_toReal, Measure.map_apply hU1 measurableSet_Iic]
    unfold cdfOf jointCdf
    have hm : MeasurableSet (U1 ⁻¹' Set.Iic (V1 - 1)) := hU1 measurableSet_Iic
    have hsub : {ω | U2 ω < V2}
        ⊆ {ω | U1 ω < V1 ∧ U2 ω < V2} ∪ (U1 ⁻¹' Set.Iic (V1 - 1))ᶜ := by
      intro ω hω
      have hω' : U2 ω < V2 := hω
      by_cases h : U1 ω < V1
      · exact Or.inl ⟨h, hω'⟩
      · refine Or.inr fun hc => h ?_
        have hc' : U1 ω ≤ V1 - 1 := hc
        linarith
    have hle := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
    rw [prob_compl_eq_one_sub hm] at hle
    have hA : P {ω | U1 ω < V1 ∧ U2 ω < V2} ≠ ⊤ := measure_ne_top P _
    have hB : P (U1 ⁻¹' Set.Iic (V1 - 1)) ≤ 1 := prob_le_one
    have hC : (1 : ENNReal) - P (U1 ⁻¹' Set.Iic (V1 - 1)) ≠ ⊤ :=
      ENNReal.sub_ne_top ENNReal.one_ne_top
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hC⟩) hle
    rw [ENNReal.toReal_add hA hC, ENNReal.toReal_sub_of_le hB ENNReal.one_ne_top,
      ENNReal.one_toReal] at hr
    linarith
  have hup : ∀ V1, jointCdf P U1 U2 V1 V2 ≤ cdfOf P U2 V2 := by
    intro V1
    unfold jointCdf cdfOf
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono ?_)
    intro ω hω
    have hω' : U1 ω < V1 ∧ U2 ω < V2 := hω
    exact hω'.2
  have h1 : Tendsto (fun V1 : ℝ => V1 - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by show b ≤ a - 1; linarith⟩
  have h2 := (ProbabilityTheory.tendsto_cdf_atTop (P.map U1)).comp h1
  have h3 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => cdfOf P U2 V2) atTop
    (𝓝 (cdfOf P U2 V2))).sub
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h2)
  rw [sub_self, sub_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds hlow hup

/-- Eq. (3.87) and Fig. 3.15: the probability of the rectangle
`{V₁ₐ ≤ U₁ < V₁b, V₂ₐ ≤ U₂ < V₂b}` is
`F₁₂(V₁b, V₂b) − F₁₂(V₁ₐ, V₂b) − F₁₂(V₁b, V₂ₐ) + F₁₂(V₁ₐ, V₂ₐ)`. -/
theorem prob_rect (U1 U2 : Ω → ℝ) (hU1 : Measurable U1) (hU2 : Measurable U2)
    {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    (P {ω | a1 ≤ U1 ω ∧ U1 ω < b1 ∧ a2 ≤ U2 ω ∧ U2 ω < b2}).toReal
      = jointCdf P U1 U2 b1 b2 - jointCdf P U1 U2 a1 b2 - jointCdf P U1 U2 b1 a2
        + jointCdf P U1 U2 a1 a2 := by
  have hm : ∀ x y : ℝ, MeasurableSet {ω | U1 ω < x ∧ U2 ω < y} := fun x y =>
    (measurableSet_lt hU1 measurable_const).inter (measurableSet_lt hU2 measurable_const)
  have hunion : {ω | a1 ≤ U1 ω ∧ U1 ω < b1 ∧ a2 ≤ U2 ω ∧ U2 ω < b2}
      ∪ ({ω | U1 ω < a1 ∧ U2 ω < b2} ∪ {ω | U1 ω < b1 ∧ U2 ω < a2})
      = {ω | U1 ω < b1 ∧ U2 ω < b2} := by
    ext ω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨_, h1', _, h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact ⟨h1', h2'⟩
      · exact ⟨by linarith, h2'⟩
      · exact ⟨h1', by linarith⟩
    · rintro ⟨h1', h2'⟩
      by_cases ha : a1 ≤ U1 ω
      · by_cases hb : a2 ≤ U2 ω
        · exact Or.inl ⟨ha, h1', hb, h2'⟩
        · exact Or.inr (Or.inr ⟨h1', lt_of_not_le hb⟩)
      · exact Or.inr (Or.inl ⟨lt_of_not_le ha, h2'⟩)
  have hdisj : Disjoint {ω | a1 ≤ U1 ω ∧ U1 ω < b1 ∧ a2 ≤ U2 ω ∧ U2 ω < b2}
      ({ω | U1 ω < a1 ∧ U2 ω < b2} ∪ {ω | U1 ω < b1 ∧ U2 ω < a2}) := by
    rw [Set.disjoint_left]
    rintro ω ⟨ha, -, hb, -⟩ (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  have hinter : {ω | U1 ω < a1 ∧ U2 ω < b2} ∩ {ω | U1 ω < b1 ∧ U2 ω < a2}
      = {ω | U1 ω < a1 ∧ U2 ω < a2} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1', -⟩, ⟨-, h2'⟩⟩
      exact ⟨h1', h2'⟩
    · rintro ⟨h1', h2'⟩
      exact ⟨⟨h1', by linarith⟩, ⟨by linarith, h2'⟩⟩
  have e1 := measure_union (μ := P) hdisj ((hm a1 b2).union (hm b1 a2))
  rw [hunion] at e1
  have e2 := measure_union_add_inter (μ := P) {ω | U1 ω < a1 ∧ U2 ω < b2} (hm b1 a2)
  rw [hinter] at e2
  have f1 := congrArg ENNReal.toReal e1
  have f2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at f1 f2
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at f2
  unfold jointCdf
  linarith

/-- Eqs. (3.87)–(3.88): rectangle probabilities are nonnegative,
`F₁₂(V₁b, V₂b) − F₁₂(V₁ₐ, V₂b) − F₁₂(V₁b, V₂ₐ) + F₁₂(V₁ₐ, V₂ₐ) ≥ 0`. -/
theorem jointCdf_rect_nonneg (U1 U2 : Ω → ℝ) (hU1 : Measurable U1) (hU2 : Measurable U2)
    {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    0 ≤ jointCdf P U1 U2 b1 b2 - jointCdf P U1 U2 a1 b2 - jointCdf P U1 U2 b1 a2
      + jointCdf P U1 U2 a1 a2 := by
  rw [← prob_rect P U1 U2 hU1 hU2 h1 h2]
  exact ENNReal.toReal_nonneg

end Joint

/-! ### Joint random variables: the joint PDF -/

/-- Eq. (3.86): the joint PDF `f₁₂(V₁, V₂) ≡ ∂²F₁₂/∂V₁∂V₂` of a joint CDF `F₁₂`. -/
def jointPdfOf (F : ℝ → ℝ → ℝ) (V1 V2 : ℝ) : ℝ :=
  deriv (fun b => deriv (fun a => F a b) V1) V2

/-- Eq. (3.86): if `∂F₁₂/∂V₁ = G` and `∂G/∂V₂ = f` everywhere, the joint PDF is `f`. -/
theorem jointPdfOf_eq (F G f : ℝ → ℝ → ℝ)
    (hF1 : ∀ V1 V2, HasDerivAt (fun a => F a V2) (G V1 V2) V1)
    (hG2 : ∀ V1 V2, HasDerivAt (fun b => G V1 b) (f V1 V2) V2) (V1 V2 : ℝ) :
    jointPdfOf F V1 V2 = f V1 V2 := by
  unfold jointPdfOf
  have e : (fun b => deriv (fun a => F a b) V1) = fun b => G V1 b :=
    funext fun b => (hF1 V1 b).deriv
  rw [e]
  exact (hG2 V1 V2).deriv

/-- Eq. (3.87): if `F₁₂` has the mixed derivative `f₁₂` (with `∂F₁₂/∂V₁ = G`, and `G(·, V₂)` and
`f₁₂(V₁, ·)` continuous), the probability of the rectangle `{V₁ₐ ≤ U₁ < V₁b, V₂ₐ ≤ U₂ < V₂b}`,
`F₁₂(V₁b, V₂b) − F₁₂(V₁ₐ, V₂b) − F₁₂(V₁b, V₂ₐ) + F₁₂(V₁ₐ, V₂ₐ)` (`prob_rect`), is
`∫_{V₁ₐ}^{V₁b} ∫_{V₂ₐ}^{V₂b} f₁₂(V₁, V₂) dV₂ dV₁`. -/
theorem rect_eq_integral (F G f : ℝ → ℝ → ℝ)
    (hF1 : ∀ V1 V2, HasDerivAt (fun a => F a V2) (G V1 V2) V1)
    (hG2 : ∀ V1 V2, HasDerivAt (fun b => G V1 b) (f V1 V2) V2)
    (hGc : ∀ V2, Continuous fun a => G a V2) (hfc : ∀ V1, Continuous fun b => f V1 b)
    (a1 b1 a2 b2 : ℝ) :
    F b1 b2 - F a1 b2 - F b1 a2 + F a1 a2 = ∫ V1 in a1..b1, ∫ V2 in a2..b2, f V1 V2 := by
  have hK : ∀ V2, ∫ V1 in a1..b1, G V1 V2 = F b1 V2 - F a1 V2 := fun V2 =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF1 x V2)
      ((hGc V2).intervalIntegrable a1 b1)
  have hI : ∀ V1, ∫ V2 in a2..b2, f V1 V2 = G V1 b2 - G V1 a2 := fun V1 =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG2 V1 x)
      ((hfc V1).intervalIntegrable a2 b2)
  have e : (∫ V1 in a1..b1, ∫ V2 in a2..b2, f V1 V2) = ∫ V1 in a1..b1, (G V1 b2 - G V1 a2) :=
    intervalIntegral.integral_congr fun V1 _ => hI V1
  rw [e, intervalIntegral.integral_sub ((hGc b2).intervalIntegrable a1 b1)
    ((hGc a2).intervalIntegrable a1 b1), hK, hK]
  ring

/-- The derivative of a nondecreasing function is nonnegative. -/
theorem hasDerivAt_nonneg_of_monotone {g : ℝ → ℝ} {g' x : ℝ} (hg : Monotone g)
    (h : HasDerivAt g g' x) : 0 ≤ g' := by
  have ht := hasDerivAt_iff_tendsto_slope.mp h
  refine ge_of_tendsto ht (Eventually.of_forall fun y => ?_)
  rw [slope_def_field]
  rcases le_total y x with hyx | hxy
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hg hyx)) (sub_nonpos.mpr hyx)
  · exact div_nonneg (sub_nonneg.mpr (hg hxy)) (sub_nonneg.mpr hxy)

/-- Eq. (3.88): the joint PDF is nonnegative, `f₁₂ ≥ 0`, because every rectangle probability
(`jointCdf_rect_nonneg`) is. -/
theorem jointPdf_nonneg (F G f : ℝ → ℝ → ℝ)
    (hrect : ∀ a1 b1 a2 b2, a1 ≤ b1 → a2 ≤ b2 → 0 ≤ F b1 b2 - F a1 b2 - F b1 a2 + F a1 a2)
    (hF1 : ∀ V1 V2, HasDerivAt (fun a => F a V2) (G V1 V2) V1)
    (hG2 : ∀ V1 V2, HasDerivAt (fun b => G V1 b) (f V1 V2) V2) (V1 V2 : ℝ) :
    0 ≤ f V1 V2 := by
  have hmono : Monotone fun b => G V1 b := by
    intro b b' hbb'
    have hm : Monotone fun a => F a b' - F a b := by
      intro a a' haa'
      have := hrect a a' b b' haa' hbb'
      show F a b' - F a b ≤ F a' b' - F a' b
      linarith
    have hd : HasDerivAt (fun a => F a b' - F a b) (G V1 b' - G V1 b) V1 :=
      (hF1 V1 b').sub (hF1 V1 b)
    have := hasDerivAt_nonneg_of_monotone hm hd
    show G V1 b ≤ G V1 b'
    linarith
  exact hasDerivAt_nonneg_of_monotone hmono (hG2 V1 V2)

/-- Exercise 3.19, Eq. (3.105): for `U₂ = |U₁|` the conditional PDF of `U₂` given `U₁ = V₁` is
`δ(V₂ − |V₁|)`: the joint law of `(U₁, U₂)` disintegrates over the law `μ₁` of `U₁` with the
Dirac kernel at `|V₁|`, i.e. `⟨Q(U₁, U₂)⟩ = ∫ (∫ Q(V₁, V₂) δ(V₂ − |V₁|) dV₂) μ₁(dV₁)`. -/
theorem abs_conditional_delta (μ1 : Measure ℝ) (Q : ℝ × ℝ → ℝ) (hQ : Measurable Q) :
    ∫ z, Q z ∂(μ1.map fun v => (v, |v|))
      = ∫ v, (∫ w, Q (v, w) ∂(Measure.dirac |v|)) ∂μ1 := by
  have hφ : AEMeasurable (fun v : ℝ => (v, |v|)) μ1 :=
    (measurable_id'.prod_mk continuous_abs.measurable).aemeasurable
  rw [integral_map hφ hQ.aestronglyMeasurable]
  simp only [integral_dirac]

/-! ### Sample means and joint-normal vectors -/

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℝ R]

open Expectation (k)

/-- Eq. (3.128): `⟨U⟩_N² = N⁻² ΣₙΣₘ U⁽ⁿ⁾U⁽ᵐ⁾`. -/
theorem sample_mean_sq_double {N : ℕ} (X : Fin N → R) :
    (k (N : ℝ)⁻¹ * ∑ n, X n) * (k (N : ℝ)⁻¹ * ∑ n, X n)
      = k ((N : ℝ)⁻¹ ^ 2) * ∑ n, ∑ m, X n * X m := by
  rw [← Finset.sum_mul_sum]
  simp only [Expectation.k, map_pow]
  ring

/-- Exercise 3.33, Eqs. (3.150)–(3.151): in a stationary process `⟨uu̇⟩ = 0` and
`⟨uü⟩ = −⟨u̇²⟩`. For a Gaussian process the pairs `(u, u̇)` and `(u, ü)` are joint normal, and
the joint-normal conditional mean is `⟨Y|X = v⟩ = v⟨XY⟩/⟨X²⟩` (Eq. (3.119),
`Prob.binormal_marginal_cond` with `ρ s_Y/s_X = ⟨XY⟩/⟨X²⟩`); hence `⟨u̇|u = v⟩ = 0` (3.150) and
`⟨ü|u = v⟩ = −v⟨u̇²⟩/⟨u²⟩` (3.151). -/
theorem gaussian_process_conditional {P : Expectation R} (S : StationaryAlg P) (u : R)
    (v : ℝ) :
    v * P.E (u * S.D u) / P.E (u * u) = 0 ∧
      v * P.E (u * S.D (S.D u)) / P.E (u * u) = -v * P.E (S.D u * S.D u) / P.E (u * u) := by
  have h1 := stationary_deriv_uncorr S u
  have h2 : P.E (u * S.D (S.D u)) = -P.E (S.D u * S.D u) := by
    have h := S.E_D (u * S.D u)
    simp only [Derivation.leibniz, smul_eq_mul, map_add] at h
    linarith
  exact ⟨by rw [h1, mul_zero, zero_div], by rw [h2]; ring⟩

end Algebraic

/-- Exercise 3.25, Eq. (3.129): the standardized joint-normal PDF
`f̂(V̂) = (2π)^{−D/2} exp(−½V̂ᵀV̂)`. -/
def stdJointNormalPdf {D : ℕ} (V : Fin D → ℝ) : ℝ :=
  (2 * π) ^ (-((D : ℝ) / 2)) * exp (-(1 / 2) * ∑ i, V i ^ 2)

/-- Exercise 3.25, Eq. (3.129): the standardized joint-normal PDF is the product of `D`
standardized Gaussian PDFs (3.44): its components are independent, with zero mean and unit
variance (identity covariance). -/
theorem stdJointNormalPdf_eq_prod {D : ℕ} (V : Fin D → ℝ) :
    stdJointNormalPdf V = ∏ i, gaussPdf (V i) := by
  have hpos : (0 : ℝ) ≤ 2 * π := by positivity
  have hsq : Real.sqrt (2 * π) ^ D = (2 * π) ^ ((D : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    congr 1
    ring
  unfold stdJointNormalPdf gaussPdf
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hsq, Real.rpow_neg hpos, Finset.mul_sum]
  ring

/-! ### Random fields -/

section Fields

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Eq. (3.159): the `N`-point, `N`-time joint distribution of a random velocity field
`U(x, t)` — the joint law of `U(x⁽¹⁾, t⁽¹⁾), …, U(x⁽ᴺ⁾, t⁽ᴺ⁾)`, whose density is the `N`-point PDF
`f_N(V⁽¹⁾, x⁽¹⁾, t⁽¹⁾; …; V⁽ᴺ⁾, x⁽ᴺ⁾, t⁽ᴺ⁾)`. -/
def nPointLaw {N : ℕ} (U : Vec → ℝ → Ω → Vec) (x : Fin N → Vec) (t : Fin N → ℝ) :
    Measure (Fin N → Vec) :=
  P.map fun ω n => U (x n) (t n) ω

/-- Eq. (3.159): the `N`-point law of a (measurable) random field is a probability
distribution. -/
theorem nPointLaw_prob {N : ℕ} (U : Vec → ℝ → Ω → Vec) (hU : ∀ x t, Measurable (U x t))
    (x : Fin N → Vec) (t : Fin N → ℝ) : IsProbabilityMeasure (nPointLaw P U x t) :=
  isProbabilityMeasure_map (measurable_pi_lambda _ fun n => hU (x n) (t n)).aemeasurable

end Fields

/-- Eq. (3.166): `E` is the energy spectrum function of the velocity spectrum `Φᵢᵢ`,
`E(κ) = ∫ ½Φᵢᵢ(κ)δ(|κ| − κ) dκ`: the delta function integrates over the sphere `|κ| = κ`, which in
weak form reads `∫₀^∞ E(κ)g(κ) dκ = ∫ ½Φᵢᵢ(κ) g(|κ|) dκ` for every test function `g`. -/
def IsEnergySpectrumOf (Phii : EuclideanSpace ℝ (Fin 3) → ℝ) (E : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ∫ r in Set.Ioi (0 : ℝ), E r * g r = ∫ κ, 1 / 2 * Phii κ * g ‖κ‖

/-- Eq. (3.166): for a spectrum that depends only on `|κ|`, `Φᵢᵢ(κ) = φ(|κ|)`, the shell
integral gives `E(κ) = 4πκ² · ½φ(κ) = 2πκ²φ(κ)`. -/
theorem isotropic_energy_spectrum (φ : ℝ → ℝ) :
    IsEnergySpectrumOf (fun κ => φ ‖κ‖) (fun r => 2 * π * r ^ 2 * φ r) := by
  intro g
  show ∫ r in Set.Ioi (0 : ℝ), 2 * π * r ^ 2 * φ r * g r = ∫ κ, 1 / 2 * φ ‖κ‖ * g ‖κ‖
  have h := Ch06.radial_integral (fun r => 1 / 2 * φ r * g r)
  simp only at h
  rw [h]
  congr 1
  funext r
  ring

/-! ### Time averages -/

/-- Exercise 3.37: for an even, continuous autocorrelation function `ρ`,
`∫₀ᵀ∫₀ᵀ ρ(t − s) ds dt = 2∫₀ᵀ(T − r)ρ(r) dr`. -/
theorem square_autocorr_integral (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hev : ∀ x, ρ (-x) = ρ x)
    (T : ℝ) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ρ (t - s) = 2 * ∫ r in (0 : ℝ)..T, (T - r) * ρ r := by
  have hGc : Continuous fun u => ∫ r in (0 : ℝ)..u, ρ r := by
    rw [continuous_iff_continuousAt]
    intro u
    exact (hρ.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have hA : ∀ t, ∫ s in (0 : ℝ)..T, ρ (t - s)
      = (∫ r in (0 : ℝ)..t, ρ r) + ∫ r in (0 : ℝ)..T - t, ρ r := by
    intro t
    have h1 : ∫ s in (0 : ℝ)..T, ρ (t - s) = ∫ x in t - T..t - 0, ρ x :=
      intervalIntegral.integral_comp_sub_left ρ t
    have h2 : ∫ x in t - T..(0 : ℝ), ρ x = ∫ x in (0 : ℝ)..T - t, ρ x := by
      have e : ∫ x in t - T..(0 : ℝ), ρ x = ∫ x in t - T..(0 : ℝ), ρ (-x) := by
        simp only [hev]
      rw [e, intervalIntegral.integral_comp_neg]
      simp only [neg_zero, neg_sub]
    rw [h1, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals
      (hρ.intervalIntegrable (t - T) 0) (hρ.intervalIntegrable 0 t), h2]
    ring
  have hB : ∫ t in (0 : ℝ)..T, (fun u => ∫ r in (0 : ℝ)..u, ρ r) (T - t)
      = ∫ t in T - T..T - 0, (fun u => ∫ r in (0 : ℝ)..u, ρ r) t :=
    intervalIntegral.integral_comp_sub_left (fun u => ∫ r in (0 : ℝ)..u, ρ r) T
  simp only [sub_self, sub_zero] at hB
  have i2 : IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..T - t, ρ r) volume 0 T :=
    ((hGc.comp (continuous_const.sub continuous_id') :
      Continuous fun t => ∫ r in (0 : ℝ)..T - t, ρ r)).intervalIntegrable 0 T
  have hC := Ch12.taylor_double_integral ρ hρ T
  rw [intervalIntegral.integral_congr fun t _ => hA t,
    intervalIntegral.integral_add (hGc.intervalIntegrable 0 T) i2, hB, ← hC.2, ← hC.1]
  ring

/-- Exercise 3.37, Eq. (3.176), the deterministic step. The first part of the exercise, the
identity `var(⟨U⟩_T) = (var U/T²)∫₀ᵀ∫₀ᵀρ(t − s) ds dt` for the time average
`⟨U(t)⟩_T = T⁻¹∫₀ᵀU dt` of a statistically stationary process, is not formalized here. Given it,
the long-time result follows from the limit proved here: for an even, continuous autocorrelation
`ρ` whose integral timescale `τ̄ = ∫₀^∞ ρ(s) ds` exists (and with `∫₀ᵀ sρ(s) ds` bounded),
`T⁻¹∫₀ᵀ∫₀ᵀρ(t − s) ds dt → 2τ̄`, so that `var(⟨U⟩_T) ∼ (2τ̄/T) var(U)`. -/
theorem time_average_variance (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hev : ∀ x, ρ (-x) = ρ x)
    (τ M : ℝ) (hτ : Tendsto (fun T => ∫ r in (0 : ℝ)..T, ρ r) atTop (𝓝 τ))
    (hM : ∀ T, |∫ r in (0 : ℝ)..T, r * ρ r| ≤ M) :
    Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ρ (t - s)) atTop
      (𝓝 (2 * τ)) := by
  have e : ∀ T, 0 < T → T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ρ (t - s)
      = 2 * (∫ r in (0 : ℝ)..T, ρ r) - 2 * (T⁻¹ * ∫ r in (0 : ℝ)..T, r * ρ r) := by
    intro T hT
    have hT0 := hT.ne'
    rw [square_autocorr_integral ρ hρ hev T, ← (Ch12.taylor_double_integral ρ hρ T).2]
    field_ring
  have hlim : Tendsto (fun T => T⁻¹ * ∫ r in (0 : ℝ)..T, r * ρ r) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => M * T⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.const_mul M
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hT, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM T) (inv_nonneg.mpr hT.le)
  have h2 := (hτ.const_mul 2).sub (hlim.const_mul 2)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (e T hT).symm

end PopeTF.Ch03
