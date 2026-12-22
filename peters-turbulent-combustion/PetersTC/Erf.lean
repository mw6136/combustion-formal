import PetersTC.Basic

/-!
# The error function (Peters, Section 3.4)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Mathlib (at the pinned version) has no error function. This file builds one from the Gaussian
integral and proves the properties used by the counterflow and mixing-layer solutions,
Eqs. (3.46), (3.47), (3.55), and (3.56).

## Main results

* `erf`, `erfc` — `erf x = (2/√π) ∫₀ˣ exp(-t²) dt` and `erfc x = 1 - erf x`.
* `hasDerivAt_erf`, `continuous_erf`, `erf_neg`, `erf_strictMono` — derivatives, continuity,
  oddness, and strict monotonicity, with the corresponding facts for `erfc` (`hasDerivAt_erfc`,
  `continuous_erfc`, `erfc_neg`, `erfc_strictAnti`).
* `tendsto_erf_atTop`, `tendsto_erf_atBot` — the limits `erf x → ±1` as `x → ±∞`, from
  `∫₀^∞ exp(-t²) dt = √π/2` (`integral_Ioi_exp_neg_sq`).
* `neg_one_lt_erf`, `erf_lt_one`, `erfc_pos`, `erfc_lt_two` — bounds `-1 < erf x < 1` and
  `0 < erfc x < 2`.
* `erfcInv`, `erfcInv_erfc`, `erfc_erfcInv` — the inverse of `erfc` that appears in (3.47) and
  (3.56): `erfcInv (erfc x) = x` for every `x`, and `erfc (erfcInv y) = y` for `0 < y < 2`.
* `erfInv`, `erfInv_erf`, `erf_erfInv`, `erfInv_neg`, `erfInv_strictMonoOn`, `continuousAt_erfInv`,
  `hasDerivAt_erfInv` — the inverse of `erf`: `erfInv (erf x) = x`, `erf (erfInv y) = y` for
  `-1 < y < 1`, oddness, strict monotonicity, continuity, and
  `d erfInv/dy = (√π/2) exp(erfInv(y)²)`.
* `erfcInv_eq_erfInv` — `erfc⁻¹(y) = erf⁻¹(1 - y)`, so the profiles (3.47) and (3.56) can be written
  with either.
* `integral_Ioi_gaussianPDFReal` — the Gaussian tail probability
  `∫_c^∞ gaussianPDFReal μ v = erfc((c - μ)/√(2v))/2`, which checks the definition against Mathlib's
  Gaussian distribution.
-/

noncomputable section

open Filter Topology MeasureTheory Set ProbabilityTheory NNReal

namespace PetersTC

/-- The error function `erf x = (2/√π) ∫₀ˣ exp(-t²) dt`. -/
def erf (x : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- The complementary error function `erfc x = 1 - erf x`. -/
def erfc (x : ℝ) : ℝ := 1 - erf x

/-- The inverse function of `erfc` (not its reciprocal). It is a genuine inverse on `(0, 2)`,
the range of `erfc`; see `erfcInv_erfc` and `erfc_erfcInv`. -/
def erfcInv (y : ℝ) : ℝ := Function.invFun erfc y

theorem sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

theorem continuous_exp_neg_sq : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by
  fun_prop

/-! ### The error function -/

theorem hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := by
  have h : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2)) (Real.exp (-x ^ 2)) x :=
    (continuous_exp_neg_sq.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact h.const_mul (2 / Real.sqrt Real.pi)

theorem continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt

theorem erf_zero : erf 0 = 0 := by
  unfold erf
  rw [intervalIntegral.integral_same, mul_zero]

/-- `erf` is odd. -/
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (fun t : ℝ => Real.exp (-t ^ 2))
  simp only [neg_sq, neg_zero] at h1
  have h : ∫ t in (0 : ℝ)..(-x), Real.exp (-t ^ 2)
      = -∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_symm, ← h1]
  unfold erf
  rw [h]
  ring

theorem erf_strictMono : StrictMono erf :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_erf x).deriv]
    have := sqrt_pi_pos
    positivity

theorem integrableOn_exp_neg_sq : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-1 * t ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  simpa only [neg_mul, one_mul] using h

/-- The half-line Gaussian integral `∫₀^∞ exp(-t²) dt = √π/2`. -/
theorem integral_Ioi_exp_neg_sq :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simpa only [neg_mul, one_mul, div_one] using h

theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_exp_neg_sq tendsto_id
  rw [integral_Ioi_exp_neg_sq] at hlim
  have h2 := hlim.const_mul (2 / Real.sqrt Real.pi)
  have hπ := sqrt_pi_pos.ne'
  rw [show 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 by field_simp_ring] at h2
  exact h2

theorem tendsto_erf_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have h := (tendsto_erf_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, erf_neg, neg_neg]

theorem erf_lt_one (x : ℝ) : erf x < 1 :=
  (erf_strictMono (lt_add_one x)).trans_le
    (erf_strictMono.monotone.ge_of_tendsto tendsto_erf_atTop (x + 1))

theorem neg_one_lt_erf (x : ℝ) : -1 < erf x :=
  (erf_strictMono.monotone.le_of_tendsto tendsto_erf_atBot (x - 1)).trans_lt
    (erf_strictMono (sub_one_lt x))

/-! ### The complementary error function -/

theorem hasDerivAt_erfc (x : ℝ) :
    HasDerivAt erfc (-(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))) x :=
  (hasDerivAt_erf x).const_sub 1

theorem continuous_erfc : Continuous erfc := by
  show Continuous fun x => 1 - erf x
  exact continuous_const.sub continuous_erf

theorem erfc_strictAnti : StrictAnti erfc := fun a b hab => by
  have := erf_strictMono hab
  show 1 - erf b < 1 - erf a
  linarith

theorem erfc_pos (x : ℝ) : 0 < erfc x := by
  have := erf_lt_one x
  show 0 < 1 - erf x
  linarith

theorem erfc_lt_two (x : ℝ) : erfc x < 2 := by
  have := neg_one_lt_erf x
  show 1 - erf x < 2
  linarith

theorem erfc_zero : erfc 0 = 1 := by
  show 1 - erf 0 = 1
  rw [erf_zero, sub_zero]

theorem erfc_neg (x : ℝ) : erfc (-x) = 2 - erfc x := by
  show 1 - erf (-x) = 2 - (1 - erf x)
  rw [erf_neg]
  ring

theorem tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have h := tendsto_erf_atTop.const_sub 1
  rw [sub_self] at h
  exact h

theorem tendsto_erfc_atBot : Tendsto erfc atBot (𝓝 2) := by
  have h := tendsto_erf_atBot.const_sub 1
  rw [show (1 : ℝ) - -1 = 2 by norm_num] at h
  exact h

/-! ### The inverse of `erfc` -/

theorem erfc_injective : Function.Injective erfc := erfc_strictAnti.injective

theorem erfcInv_erfc (x : ℝ) : erfcInv (erfc x) = x :=
  Function.leftInverse_invFun erfc_injective x

/-- Every value in `(0, 2)` is attained by `erfc` (intermediate value theorem). -/
theorem exists_erfc_eq {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) : ∃ x, erfc x = y := by
  obtain ⟨a, ha⟩ := (tendsto_erfc_atBot.eventually (lt_mem_nhds hy2)).exists
  obtain ⟨b, hb⟩ := (tendsto_erfc_atTop.eventually (gt_mem_nhds hy0)).exists
  exact intermediate_value_univ b a continuous_erfc ⟨hb.le, ha.le⟩

theorem erfc_erfcInv {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) : erfc (erfcInv y) = y :=
  Function.invFun_eq (exists_erfc_eq hy0 hy2)

/-! ### The inverse error function -/

/-- The inverse error function, `erfInv y = erfcInv (1 - y)`. It is a genuine inverse of `erf`
on `(-1, 1)`, the range of `erf`; see `erfInv_erf` and `erf_erfInv`. -/
def erfInv (y : ℝ) : ℝ := erfcInv (1 - y)

theorem erf_injective : Function.Injective erf := erf_strictMono.injective

theorem erfInv_erf (x : ℝ) : erfInv (erf x) = x := by
  show erfcInv (1 - erf x) = x
  exact erfcInv_erfc x

theorem erf_erfInv {y : ℝ} (h1 : -1 < y) (h2 : y < 1) : erf (erfInv y) = y := by
  have h := erfc_erfcInv (y := 1 - y) (by linarith) (by linarith)
  have e : erfc (erfcInv (1 - y)) = 1 - erf (erfcInv (1 - y)) := rfl
  show erf (erfcInv (1 - y)) = y
  linarith

theorem erfInv_zero : erfInv 0 = 0 := by
  have h := erfInv_erf 0
  rwa [erf_zero] at h

/-- `erfc⁻¹(y) = erf⁻¹(1 - y)`, so the profiles (3.47) and (3.56) can be written with either. -/
theorem erfcInv_eq_erfInv (y : ℝ) : erfcInv y = erfInv (1 - y) := by
  show erfcInv y = erfcInv (1 - (1 - y))
  rw [sub_sub_cancel]

/-- `erfInv` is odd on `(-1, 1)`. -/
theorem erfInv_neg {y : ℝ} (h1 : -1 < y) (h2 : y < 1) : erfInv (-y) = -erfInv y := by
  apply erf_injective
  rw [erf_erfInv (y := -y) (by linarith) (by linarith), erf_neg, erf_erfInv h1 h2]

theorem erfInv_strictMonoOn : StrictMonoOn erfInv (Ioo (-1) 1) := by
  intro a ha b hb hab
  by_contra h
  push_neg at h
  have h' := erf_strictMono.monotone h
  rw [erf_erfInv hb.1 hb.2, erf_erfInv ha.1 ha.2] at h'
  linarith

theorem image_erfInv : erfInv '' Ioo (-1) 1 = univ := by
  ext x
  simp only [mem_image, mem_univ, iff_true]
  exact ⟨erf x, ⟨neg_one_lt_erf x, erf_lt_one x⟩, erfInv_erf x⟩

theorem continuousAt_erfInv {y : ℝ} (h1 : -1 < y) (h2 : y < 1) : ContinuousAt erfInv y := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds erfInv_strictMonoOn.monotoneOn
    (Ioo_mem_nhds h1 h2) ?_
  rw [image_erfInv]
  exact univ_mem

/-- The derivative of the inverse error function, `d erfInv/dy = (√π/2) exp(erfInv(y)²)`. -/
theorem hasDerivAt_erfInv {y : ℝ} (h1 : -1 < y) (h2 : y < 1) :
    HasDerivAt erfInv (Real.sqrt Real.pi / 2 * Real.exp (erfInv y ^ 2)) y := by
  have hf := hasDerivAt_erf (erfInv y)
  have hne : 2 / Real.sqrt Real.pi * Real.exp (-erfInv y ^ 2) ≠ 0 := by positivity
  have hev : ∀ᶠ z in 𝓝 y, erf (erfInv z) = z := by
    filter_upwards [Ioo_mem_nhds h1 h2] with z hz
    exact erf_erfInv hz.1 hz.2
  refine (HasDerivAt.of_local_left_inverse (continuousAt_erfInv h1 h2) hf hne hev).congr_deriv ?_
  rw [mul_inv, inv_div, Real.exp_neg, inv_inv]

/-! ### Relation to the Gaussian distribution -/

/-- The tail probability of the Gaussian density with mean `μ` and variance `v`:
`∫_c^∞ gaussianPDFReal μ v = ½ erfc((c - μ)/√(2v))`. -/
theorem integral_Ioi_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ x in Ioi c, gaussianPDFReal μ v x
      = erfc ((c - μ) / Real.sqrt (2 * (v : ℝ))) / 2 := by
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt (2 * (v : ℝ)) := ⟨_, rfl⟩
  rw [← hσdef]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ : 0 < σ := by
    rw [hσdef]
    exact Real.sqrt_pos.mpr (by positivity)
  have hσsq : σ ^ 2 = 2 * (v : ℝ) := by
    rw [hσdef]
    exact Real.sq_sqrt (by positivity)
  have hπ := sqrt_pi_pos.ne'
  have hσ' := hσ.ne'
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun x => -(erfc ((x - μ) / σ) / 2))
      (gaussianPDFReal μ v x) x := by
    intro x _
    have hs : HasDerivAt (fun x => (x - μ) / σ) (1 / σ) x :=
      ((hasDerivAt_id x).sub_const μ).div_const σ
    have h1 : HasDerivAt (fun x => erfc ((x - μ) / σ))
        (-(2 / Real.sqrt Real.pi * Real.exp (-((x - μ) / σ) ^ 2)) * (1 / σ)) x := by
      have h2 := (hasDerivAt_erfc ((x - μ) / σ)).comp x hs
      exact h2
    have h : HasDerivAt (fun x => -(erfc ((x - μ) / σ) / 2))
        (-(-(2 / Real.sqrt Real.pi * Real.exp (-((x - μ) / σ) ^ 2)) * (1 / σ) / 2)) x :=
      (h1.div_const 2).neg
    refine h.congr_deriv ?_
    have he : Real.exp (-((x - μ) / σ) ^ 2) = Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) := by
      congr 1
      rw [div_pow, hσsq]
      ring
    have hsq : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt Real.pi * σ := by
      rw [hσdef, ← Real.sqrt_mul Real.pi_pos.le]
      congr 1
      ring
    rw [gaussianPDFReal, he, hsq]
    field_simp_ring
  have hs : Tendsto (fun x : ℝ => (x - μ) / σ) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x + -μ) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-μ) tendsto_id
    refine (h1.atTop_div_const hσ).congr fun x => ?_
    rw [sub_eq_add_neg]
  have hlim : Tendsto (fun x => -(erfc ((x - μ) / σ) / 2)) atTop (𝓝 0) := by
    have h := ((tendsto_erfc_atTop.comp hs).div_const 2).neg
    rw [zero_div, neg_zero] at h
    exact h
  have hint : IntegrableOn (gaussianPDFReal μ v) (Ioi c) :=
    (integrable_gaussianPDFReal μ v).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp only [zero_sub, neg_neg]

end PetersTC
