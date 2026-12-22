import PopeTF.Appendix.Spectra

/-!
# The remaining results (Pope, Appendices D–F)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Fourier transforms of derivatives and of even functions, the Fourier representation of the delta
function, and Parseval's theorem for real functions and for derivatives (Appendix D); the
increments of the discrete spectral representation of a periodic process (Appendix E); and the
discrete Fourier transform of a Fourier series, with aliasing and derivatives (Appendix F).

## Main results

* `integral_deriv_mul_mode`, `fourierT_deriv`, `fourierT_iterated_deriv` — Eq. (D.3):
  `F{dⁿf/dtⁿ} = (iω)ⁿF{f}`, by integration by parts against a Fourier mode.
* `inverse_fourier_iterated_deriv` — Eq. (D.4): `F⁻¹{dⁿg/dωⁿ} = (−it)ⁿF⁻¹{g}`.
* `integral_even`, `inverse_transform_even` — Eqs. (D.7), (D.9): for real, even, integrable `g`,
  `∫ g(ω)e^{iωt} dω = 2∫₀^∞ g(ω)cos(ωt) dω`.
* `delta_fourier_representation` — Eqs. (D.12)–(D.13): `δ(t − a) = (1/2π)∫ e^{iω(t−a)} dω`, in
  the sense of integrals against a function represented by its Fourier transform.
* `parseval_real_half` — Eq. (D.20): for real `f`, Parseval's theorem reads
  `∫ f² dt = 2π∫ g(ω)g*(ω) dω = 4π∫₀^∞ g(ω)g*(ω) dω`.
* `parseval_derivative` — Exercise D.1, Eq. (D.23): if Parseval's theorem holds for `dⁿf/dtⁿ`,
  then `∫ (dⁿf/dtⁿ)² dt = 2π∫ ω²ⁿg(ω)g(−ω) dω`.
* `discreteIncrement`, `discreteSpectrumIncrement`, `discrete_spectrum_increments` —
  Eqs. (E.33)–(E.35): the increments `z dω` and `Ě dω` over an interval containing at most one
  of the frequencies `ωₙ`, with `Ě dω = ⟨z z*⟩`.
* `dft_series_samples` — Eq. (F.10): at the sampling times the discrete Fourier series
  reproduces the Fourier series.
* `dft_aliasing` — Eq. (F.15), with the printed inner exponent `2πinj` corrected to `2πinj/N`:
  aliasing, `c̃ₖ = Σ_{n ≡ k (mod N)} cₙ`.
* `fourier_series_iteratedDeriv` — Eq. (F.16): `dⁿu/dtⁿ = Σₖ (iωₖ)ⁿcₖe^{iωₖt}` for a finite
  Fourier series.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix D: Fourier transforms of derivatives, even functions, the delta function -/

/-- Integration by parts against a Fourier mode: for integrable `f` with integrable derivative
`f′`, `∫ f′(t)e^{ict} dt = −ic∫ f(t)e^{ict} dt`. -/
theorem integral_deriv_mul_mode (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (h1 : Integrable f) (h2 : Integrable f') (c : ℝ) :
    ∫ t, f' t * Complex.exp (Complex.I * c * t)
      = -(Complex.I * c) * ∫ t, f t * Complex.exp (Complex.I * c * t) := by
  have hnorm : ∀ y : ℝ, ‖Complex.exp (Complex.I * c * y)‖ = 1 := by
    intro y
    rw [Complex.norm_eq_abs, Complex.abs_exp]
    simp
  have hm : AEStronglyMeasurable (fun y : ℝ => Complex.exp (Complex.I * c * y)) volume :=
    (by fun_prop : Continuous fun y : ℝ => Complex.exp (Complex.I * c * y)).aestronglyMeasurable
  have huv' : Integrable fun y : ℝ => Complex.exp (Complex.I * c * y) * f' y :=
    h2.bdd_mul' hm (ae_of_all _ fun y => (hnorm y).le)
  have huv : Integrable fun y : ℝ => Complex.exp (Complex.I * c * y) * f y :=
    h1.bdd_mul' hm (ae_of_all _ fun y => (hnorm y).le)
  have hu'v : Integrable fun y : ℝ => Complex.I * c * Complex.exp (Complex.I * c * y) * f y := by
    refine (huv.const_mul (Complex.I * c)).congr (ae_of_all _ fun y => ?_)
    beta_reduce
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t => Prob.hasDerivAt_mode (Complex.I * c) t) hf huv' hu'v huv
  have e1 : ∫ t : ℝ, f' t * Complex.exp (Complex.I * c * t)
      = ∫ t : ℝ, Complex.exp (Complex.I * c * t) * f' t := by
    congr 1
    funext t
    ring
  have e2 : ∫ t : ℝ, Complex.I * c * Complex.exp (Complex.I * c * t) * f t
      = Complex.I * c * ∫ t : ℝ, f t * Complex.exp (Complex.I * c * t) := by
    rw [← integral_mul_left]
    congr 1
    funext t
    ring
  rw [e1, h, e2]
  ring

/-- Eq. (D.3) for the first derivative: `F{df/dt} = iωF{f}` when `f` and `df/dt` are
integrable. -/
theorem fourierT_deriv (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (h1 : Integrable f)
    (h2 : Integrable f') (ω : ℝ) : fourierT f' ω = Complex.I * ω * fourierT f ω := by
  have e : ∀ g : ℝ → ℂ, fourierT g ω
      = 1 / (2 * π) * ∫ t, g t * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) := by
    intro g
    have hfun : (fun t : ℝ => g t * Complex.exp (-(Complex.I * ω * t)))
        = fun t : ℝ => g t * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) := by
      funext t
      rw [show -(Complex.I * (ω : ℂ) * (t : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) * t by
        push_cast
        ring]
    unfold fourierT
    rw [hfun]
  rw [e f', e f, integral_deriv_mul_mode f f' hf h1 h2 (-ω)]
  push_cast
  ring

/-- Eq. (D.3): `F{dⁿf/dtⁿ} = (iω)ⁿF{f}` for `f` whose derivatives `F k` (`F 0 = f`) are all
integrable. -/
theorem fourierT_iterated_deriv (F : ℕ → ℝ → ℂ) (hF : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t)
    (hI : ∀ k, Integrable (F k)) (n : ℕ) (ω : ℝ) :
    fourierT (F n) ω = (Complex.I * ω) ^ n * fourierT (F 0) ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fourierT_deriv (F k) (F (k + 1)) (hF k) (hI k) (hI (k + 1)) ω, ih, pow_succ]
    ring

/-- Eq. (D.4): for the inverse transform `F⁻¹{g}(t) = ∫ g(ω)e^{iωt} dω`,
`F⁻¹{dⁿg/dωⁿ} = (−it)ⁿF⁻¹{g}` when the derivatives `G k` (`G 0 = g`) are all integrable. -/
theorem inverse_fourier_iterated_deriv (G : ℕ → ℝ → ℂ)
    (hG : ∀ k ω, HasDerivAt (G k) (G (k + 1) ω) ω) (hI : ∀ k, Integrable (G k)) (n : ℕ)
    (t : ℝ) :
    ∫ ω, G n ω * Complex.exp (Complex.I * t * ω)
      = (-(Complex.I * t)) ^ n * ∫ ω, G 0 ω * Complex.exp (Complex.I * t * ω) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [integral_deriv_mul_mode (G k) (G (k + 1)) (hG k) (hI k) (hI (k + 1)) t, ih, pow_succ]
    ring

/-- For an even integrable function, `∫_{−∞}^∞ h = 2∫₀^∞ h`. -/
theorem integral_even (h : ℝ → ℂ) (heven : ∀ x, h (-x) = h x) (hint : Integrable h) :
    ∫ x, h x = 2 * ∫ x in Set.Ioi 0, h x := by
  have h1 := integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hint
  rw [Set.compl_Ioi] at h1
  have h2 : ∫ x in Set.Iic 0, h x = ∫ x in Set.Ioi 0, h x := by
    calc ∫ x in Set.Iic 0, h x = ∫ x, Set.indicator (Set.Iic 0) h x :=
          (integral_indicator measurableSet_Iic).symm
      _ = ∫ x, Set.indicator (Set.Iic 0) h (-x) :=
          (integral_neg_eq_self (fun x => Set.indicator (Set.Iic 0) h x) volume).symm
      _ = ∫ x, Set.indicator (Set.Ici 0) h x := by
          congr 1
          funext x
          by_cases hx : 0 ≤ x
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (neg_nonpos.mpr hx)),
              Set.indicator_of_mem (Set.mem_Ici.mpr hx), heven]
          · rw [Set.indicator_of_not_mem (fun h' => hx (neg_nonpos.mp (Set.mem_Iic.mp h'))),
              Set.indicator_of_not_mem (fun h' => hx (Set.mem_Ici.mp h'))]
      _ = ∫ x in Set.Ici 0, h x := integral_indicator measurableSet_Ici
      _ = ∫ x in Set.Ioi 0, h x := integral_Ici_eq_integral_Ioi
  rw [← h1, h2]
  ring

/-- Eqs. (D.7), (D.9): if `g` is real, even and integrable, then
`∫ g(ω)e^{iωt} dω = 2∫₀^∞ g(ω)cos(ωt) dω`. So the inversion formula (D.2) for a real even `f`,
whose transform `g` is real and even (Eq. (D.6)), is `f(t) = 2∫₀^∞ g(ω)cos(ωt) dω` (D.7), i.e.
`f(t) = ∫₀^∞ ḡ(ω)cos(ωt) dω` with `ḡ = 2g` (D.8)–(D.9). -/
theorem inverse_transform_even (g : ℝ → ℝ) (heven : ∀ ω, g (-ω) = g ω) (hg : Integrable g)
    (t : ℝ) :
    ∫ ω, (g ω : ℂ) * Complex.exp (Complex.I * ω * t)
        = ((2 * ∫ ω in Set.Ioi 0, g ω * Real.cos (ω * t) : ℝ) : ℂ) ∧
      ∫ ω, (g ω : ℂ) * Complex.exp (Complex.I * ω * t)
        = ((∫ ω in Set.Ioi 0, 2 * g ω * Real.cos (ω * t) : ℝ) : ℂ) := by
  have hnorm : ∀ ω : ℝ, ‖Complex.exp (Complex.I * ω * t)‖ = 1 := by
    intro ω
    rw [Complex.norm_eq_abs, Complex.abs_exp]
    simp
  have hm : AEStronglyMeasurable (fun ω : ℝ => Complex.exp (Complex.I * ω * t)) volume :=
    (by fun_prop : Continuous fun ω : ℝ => Complex.exp (Complex.I * ω * t)).aestronglyMeasurable
  have hgc : Integrable fun ω : ℝ => (g ω : ℂ) := hg.ofReal
  have hH : Integrable fun ω : ℝ => (g ω : ℂ) * Complex.exp (Complex.I * ω * t) := by
    refine (hgc.bdd_mul' hm (ae_of_all _ fun ω => (hnorm ω).le)).congr (ae_of_all _ fun ω => ?_)
    beta_reduce
    ring
  have hH' : Integrable fun ω : ℝ =>
      (g (-ω) : ℂ) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t) :=
    hH.comp_neg
  have hE : ∀ ω : ℝ, ((g ω * Real.cos (ω * t) : ℝ) : ℂ)
      = ((g ω : ℂ) * Complex.exp (Complex.I * ω * t)
        + (g (-ω) : ℂ) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t)) / 2 := by
    intro ω
    rw [heven, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  have hneg : ∫ ω : ℝ, (g (-ω) : ℂ) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * t)
      = ∫ ω : ℝ, (g ω : ℂ) * Complex.exp (Complex.I * ω * t) :=
    integral_neg_eq_self (fun ω : ℝ => (g ω : ℂ) * Complex.exp (Complex.I * ω * t)) volume
  have hsplit : ∫ ω : ℝ, (g ω : ℂ) * Complex.exp (Complex.I * ω * t)
      = ∫ ω : ℝ, ((g ω * Real.cos (ω * t) : ℝ) : ℂ) := by
    simp only [hE]
    rw [integral_div, integral_add hH hH', hneg]
    ring
  have hEint : Integrable fun ω : ℝ => ((g ω * Real.cos (ω * t) : ℝ) : ℂ) :=
    ((hH.add hH').div_const 2).congr (ae_of_all _ fun ω => (hE ω).symm)
  have hEeven : ∀ ω : ℝ, ((g (-ω) * Real.cos (-ω * t) : ℝ) : ℂ)
      = ((g ω * Real.cos (ω * t) : ℝ) : ℂ) := by
    intro ω
    rw [heven, neg_mul, Real.cos_neg]
  have h2 := integral_even (fun ω : ℝ => ((g ω * Real.cos (ω * t) : ℝ) : ℂ)) hEeven hEint
  have e1 : ∫ ω, (g ω : ℂ) * Complex.exp (Complex.I * ω * t)
      = ((2 * ∫ ω in Set.Ioi 0, g ω * Real.cos (ω * t) : ℝ) : ℂ) := by
    rw [hsplit]
    refine h2.trans ?_
    beta_reduce
    have hc : ∫ ω in Set.Ioi (0 : ℝ), ((g ω * Real.cos (ω * t) : ℝ) : ℂ)
        = ((∫ ω in Set.Ioi (0 : ℝ), g ω * Real.cos (ω * t) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun ω => g ω * Real.cos (ω * t))
    rw [hc, Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine ⟨e1, ?_⟩
  rw [e1]
  congr 1
  rw [← integral_mul_left]
  congr 1
  funext ω
  ring

/-- Eqs. (D.12)–(D.13): the Fourier representation of the delta function,
`δ(t − a) = (1/2π)∫ e^{iω(t−a)} dω`, in the sense that for a function `G` represented by its
Fourier transform (Eq. (D.2)), `∫ dω (1/2π)∫ G(t)e^{iω(t−a)} dt = G(a)`. -/
theorem delta_fourier_representation (G : ℝ → ℂ) (a : ℝ)
    (hinv : ∀ t, G t = ∫ ω, fourierT G ω * Complex.exp (Complex.I * ω * t)) :
    ∫ ω : ℝ, (1 / (2 * π) * ∫ t : ℝ, G t * Complex.exp (Complex.I * ω * (t - a))) = G a := by
  have e : ∀ ω : ℝ, (1 / (2 * π) * ∫ t : ℝ, G t * Complex.exp (Complex.I * ω * (t - a)))
      = fourierT G (-ω) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * a) := by
    intro ω
    rw [fourierT, mul_assoc, ← integral_mul_right]
    congr 1
    congr 1
    funext t
    rw [mul_assoc (G t), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h : ∫ ω : ℝ, fourierT G (-ω) * Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * a)
      = ∫ ω : ℝ, fourierT G ω * Complex.exp (Complex.I * ω * a) :=
    integral_neg_eq_self (fun ω : ℝ => fourierT G ω * Complex.exp (Complex.I * ω * a)) volume
  simp only [e]
  rw [h, ← hinv a]

/-- Eq. (D.20): for real `f` with transform `g`, `g(−ω) = g*(ω)` (Eq. (D.5)), so Parseval's
theorem (D.19) reads `∫ f² dt = 2π∫ g(ω)g*(ω) dω`; and since `|g|²` is even this is
`4π∫₀^∞ g(ω)g*(ω) dω`. -/
theorem parseval_real_half (f : ℝ → ℝ)
    (h19 : ∫ t, (f t : ℂ) * f t = 2 * π * ∫ ω, fourierT (fun t => (f t : ℂ)) ω
      * fourierT (fun t => (f t : ℂ)) (-ω))
    (hint : Integrable fun ω => fourierT (fun t => (f t : ℂ)) ω
      * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω)) :
    ∫ t, (f t : ℂ) * f t = 2 * π * ∫ ω, fourierT (fun t => (f t : ℂ)) ω
        * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω) ∧
      ∫ t, (f t : ℂ) * f t = 4 * π * ∫ ω in Set.Ioi 0, fourierT (fun t => (f t : ℂ)) ω
        * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω) := by
  have h1 := fourierT_conj f
  have hev : ∀ ω : ℝ, fourierT (fun t => (f t : ℂ)) (-ω)
      * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) (-ω))
      = fourierT (fun t => (f t : ℂ)) ω * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω) := by
    intro ω
    rw [h1 ω, Complex.conj_conj, mul_comm]
  have h2 := integral_even (fun ω : ℝ => fourierT (fun t => (f t : ℂ)) ω
    * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω)) hev hint
  simp only [h1] at h19
  refine ⟨h19, ?_⟩
  rw [h19, show (∫ ω, fourierT (fun t => (f t : ℂ)) ω
      * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω))
      = 2 * ∫ ω in Set.Ioi 0, fourierT (fun t => (f t : ℂ)) ω
        * starRingEnd ℂ (fourierT (fun t => (f t : ℂ)) ω) from h2]
  ring

/-- Exercise D.1, Eq. (D.23): if `f` has integrable derivatives `F k` (`F 0 = f`) and Parseval's
theorem (D.19) holds for `dⁿf/dtⁿ`, then, by (D.3),
`∫ (dⁿf/dtⁿ)² dt = 2π∫ ω²ⁿg(ω)g(−ω) dω`. -/
theorem parseval_derivative (F : ℕ → ℝ → ℂ) (hF : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t)
    (hI : ∀ k, Integrable (F k)) (n : ℕ)
    (h19 : ∫ t, F n t * F n t = 2 * π * ∫ ω, fourierT (F n) ω * fourierT (F n) (-ω)) :
    ∫ t, F n t * F n t
      = 2 * π * ∫ ω : ℝ, (ω : ℂ) ^ (2 * n) * fourierT (F 0) ω * fourierT (F 0) (-ω) := by
  rw [h19]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show fourierT (F n) ω * fourierT (F n) (-ω)
    = (ω : ℂ) ^ (2 * n) * fourierT (F 0) ω * fourierT (F 0) (-ω)
  rw [fourierT_iterated_deriv F hF hI n ω, fourierT_iterated_deriv F hF hI n (-ω)]
  have e : (Complex.I * ω) ^ n * (Complex.I * ((-ω : ℝ) : ℂ)) ^ n = (ω : ℂ) ^ (2 * n) := by
    rw [← mul_pow, pow_mul]
    congr 1
    push_cast
    linear_combination (-(ω : ℂ) ^ 2) * Complex.I_sq
  linear_combination (fourierT (F 0) ω * fourierT (F 0) (-ω)) * e

/-! ### Appendix E: the spectral representation of a periodic process -/

/-- The increment `z(ω)dω` of the discrete spectral representation over the interval `(a, b)`:
the sum of the (random) Fourier coefficients `cₙ` whose frequencies `ωₙ` lie in `(a, b)`. -/
def discreteIncrement {ι Ω : Type*} (S : Finset ι) (ωn : ι → ℝ) (c : ι → Ω → ℂ) (a b : ℝ)
    (w : Ω) : ℂ :=
  ∑ n ∈ S.filter (fun n => a < ωn n ∧ ωn n < b), c n w

/-- The spectrum increment `Ě(ω)dω` over `(a, b)`: the sum of `⟨cₙcₙ*⟩` over the frequencies in
`(a, b)`. -/
def discreteSpectrumIncrement {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ι)
    (ωn : ι → ℝ) (c : ι → Ω → ℂ) (a b : ℝ) : ℂ :=
  ∑ n ∈ S.filter (fun n => a < ωn n ∧ ωn n < b), ∫ w, c n w * starRingEnd ℂ (c n w) ∂μ

/-- Eqs. (E.33)–(E.35): for an interval `(a, b)` containing none of the frequencies `ωₙ`,
`z dω = 0` and `Ě dω = 0` (E.33); if it contains exactly one, `ωₘ`, then `z dω = cₘ` and
`Ě dω = ⟨cₘcₘ*⟩` (E.34); in either case `Ě dω = ⟨z z*⟩` (E.35). -/
theorem discrete_spectrum_increments {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (ωn : ι → ℝ) (c : ι → Ω → ℂ) (a b : ℝ) :
    (S.filter (fun n => a < ωn n ∧ ωn n < b) = ∅ →
      (∀ w, discreteIncrement S ωn c a b w = 0) ∧ discreteSpectrumIncrement μ S ωn c a b = 0) ∧
    (∀ m, S.filter (fun n => a < ωn n ∧ ωn n < b) = {m} →
      (∀ w, discreteIncrement S ωn c a b w = c m w) ∧
        discreteSpectrumIncrement μ S ωn c a b = ∫ w, c m w * starRingEnd ℂ (c m w) ∂μ) ∧
    (S.filter (fun n => a < ωn n ∧ ωn n < b) = ∅
        ∨ (∃ m, S.filter (fun n => a < ωn n ∧ ωn n < b) = {m}) →
      discreteSpectrumIncrement μ S ωn c a b
        = ∫ w, discreteIncrement S ωn c a b w
          * starRingEnd ℂ (discreteIncrement S ωn c a b w) ∂μ) := by
  refine ⟨fun h => ⟨fun w => ?_, ?_⟩, fun m h => ⟨fun w => ?_, ?_⟩, fun h => ?_⟩
  · simp only [discreteIncrement, h, Finset.sum_empty]
  · simp only [discreteSpectrumIncrement, h, Finset.sum_empty]
  · simp only [discreteIncrement, h, Finset.sum_singleton]
  · simp only [discreteSpectrumIncrement, h, Finset.sum_singleton]
  · rcases h with h | ⟨m, h⟩
    · simp only [discreteSpectrumIncrement, discreteIncrement, h, Finset.sum_empty, zero_mul,
        integral_zero]
    · simp only [discreteSpectrumIncrement, discreteIncrement, h, Finset.sum_singleton]

/-! ### Appendix F: the discrete Fourier transform of a Fourier series -/

/-- Eq. (F.10): at the sampling times `tⱼ` (`j < N`), the discrete Fourier series with the
coefficients `c̃ₖ` reproduces the Fourier series: `Σₖ c̃ₖe^{iωₖtⱼ} = Σₙ cₙe^{iωₙtⱼ}` (for a
Fourier series with finitely many modes `n ∈ S`, `e^{iωₙtⱼ} = e^{2πinj/N}`). -/
theorem dft_series_samples (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (c : ℤ → ℂ) (j : ℕ)
    (hj : j < N) :
    ∑ k ∈ Finset.range N,
        Prob.dft N (fun l => ∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n * l / N)) k
          * Complex.exp (2 * π * Complex.I * j * k / N)
      = ∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n * j / N) :=
  Prob.dft_inversion N hN _ j hj

/-- Eq. (F.15): aliasing. For the samples `uⱼ = Σₙ cₙe^{2πinj/N}` of a Fourier series (finitely
many modes `n ∈ S`), the discrete Fourier coefficient is
`c̃ₖ = (1/N)Σⱼ Σₙ cₙe^{2πinj/N}e^{−2πijk/N} = Σₙ I_{n−k,N}cₙ = Σ_{n ≡ k (mod N)} cₙ`: the sum of
the coefficients of all the modes aliased to mode `k`. Pope's (F.15) prints the inner exponent as
`2πinj`; it must be `2πinj/N`, because `ωₙtⱼ = 2πnj/N` (see the corrigendum in the README). -/
theorem dft_aliasing (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) :
    Prob.dft N (fun j => ∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n * j / N)) k
      = ∑ n ∈ S.filter (fun n => (N : ℤ) ∣ n - k), c n := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have e : ∀ (n : ℤ) (j : ℕ), Complex.exp (2 * π * Complex.I * n * j / N)
      * Complex.exp (-(2 * π * Complex.I * j * k / N))
      = Complex.exp (2 * π * Complex.I * ((n - k : ℤ) : ℂ) / N) ^ j := by
    intro n j
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [Prob.dft, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ n ∈ S, ∑ j ∈ Finset.range N, c n * Complex.exp (2 * π * Complex.I * n * j / N)
      * Complex.exp (-(2 * π * Complex.I * j * k / N))
      = c n * (if (N : ℤ) ∣ n - k then (N : ℂ) else 0) := by
    intro n _
    rw [← dft_orthogonality N hN (n - k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, e n j]
  rw [Finset.sum_congr rfl e2, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> field_ring

/-- Eq. (F.16): for a (finite) Fourier series `u(t) = Σₖ cₖe^{iωₖt}`, the `n`-th derivative is
`dⁿu/dtⁿ = Σₖ (iωₖ)ⁿcₖe^{iωₖt} = F⁻¹{(iω)ⁿF{u}}`. -/
theorem fourier_series_iteratedDeriv (S : Finset ℤ) (c : ℤ → ℂ) (ω : ℤ → ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => ∑ k ∈ S, c k * Complex.exp (Complex.I * ω k * t))
      = fun t : ℝ => ∑ k ∈ S, (Complex.I * ω k) ^ n * c k * Complex.exp (Complex.I * ω k * t) := by
  induction n with
  | zero =>
    funext t
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : ∀ k ∈ S, HasDerivAt
        (fun t : ℝ => (Complex.I * ω k) ^ n * c k * Complex.exp (Complex.I * ω k * t))
        ((Complex.I * ω k) ^ (n + 1) * c k * Complex.exp (Complex.I * ω k * t)) t := by
      intro k _
      have h1 := (Prob.hasDerivAt_mode (Complex.I * ω k) t).const_mul
        ((Complex.I * ω k) ^ n * c k)
      refine h1.congr_deriv ?_
      ring
    exact (HasDerivAt.sum h).deriv

end PopeTF.Appendix
