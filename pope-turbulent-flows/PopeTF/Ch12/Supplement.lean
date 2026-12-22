import PopeTF.Ch12.PDFMethods
import PopeTF.Ch11.Supplement
import PopeTF.Ch03.Supplement

/-!
# PDF methods: further relations (Pope, Chapter 12)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

PDFs are densities on velocity space `Vec` (with Lebesgue measure); stochastic models enter
through their drift and diffusion coefficients, and their consequences are stated as algebraic
or analytic theorems. The file covers:

* PDF moments and conditional PDFs — Eqs. (12.2)–(12.5), (12.16)–(12.18), (12.81),
  (12.204)–(12.208), (12.218);
* the generalized Langevin model — Eqs. (12.58), (12.64)–(12.66), (12.109)–(12.114),
  (12.121)–(12.122);
* the Langevin equation and dispersion — Eqs. (12.89)–(12.102), (12.156), (12.160)–(12.165);
* Lagrangian maps — Eqs. (12.131)–(12.144);
* the turbulence frequency — Eqs. (12.173)–(12.181), (12.185)–(12.190), (12.192), (12.200),
  (12.202)–(12.203);
* estimation, wall boundary conditions and the particle representation — Eqs. (12.232)–(12.239),
  (12.248), (12.255)–(12.258), (12.284)–(12.293), (12.298), (12.304);
* scalar PDF methods and mixing models — Eqs. (12.321), (12.342)–(12.349), (12.353).

## Main results

* `pdfMean` — Eq. (12.2): the mean of `Q(U)` defined through the Eulerian PDF,
  `⟨Q(U)⟩ ≡ ∫ Q(V)f(V) dV`.
* `fluct_pdf_mean` — Eqs. (12.16)–(12.18) and (12.81), in one dimension: the PDF of the
  fluctuation has zero first moment.
* `condMean_mass` — Eqs. (12.206) and (12.218): `∫ V f*_L(V, x) dV = f*_X(x)⟨U*|x⟩`.
* `slm_consistency` — Eqs. (12.58) and (12.111): with the simplified Langevin model the trace of
  `Rᵢⱼ − εᵢⱼ` is `−2ε`.
* `glm_lrr` — Eqs. (12.64)–(12.66): the generalized Langevin model with
  `Gᵢⱼ = −α(ε/k)δᵢⱼ + C₂∂⟨Uᵢ⟩/∂xⱼ` implies the LRR-IP model.
* `glm_diffusion` — Eqs. (12.109)–(12.114): the diffusion `B = bI` matches Kolmogorov's
  structure function `C₀εsδᵢⱼ` for `b = (C₀ε)^{1/2}`.
* `gaussian_drift` — Eqs. (12.121)–(12.122): for a joint-normal PDF the drift of the equivalent
  deterministic model is linear in `Vⱼ − ⟨Uⱼ⟩`.
* `exp_autocorr_integral` — Eqs. (12.92)–(12.93) and (12.164): `∫₀ᵗ ρ(s) ds = T_L(1 − e^{−t/T_L})`
  for the exponential autocorrelation, which gives the turbulent diffusivity.
* `scalar_backward` — Eqs. (12.131)–(12.132) and (12.140)–(12.141): a conserved scalar satisfies
  `φ(x, t) = φ₀(Y⁺(t, x))`.
* `lognormal_chi_exp_mean` — Eq. (12.187): for the log-normal frequency model,
  `⟨χ*e^{χ*}⟩ = ½σ²`.
* `ensemble_error` — Eqs. (12.188)–(12.190): the normalized mean-square error of the ensemble
  estimate of `⟨ω⟩` from `N` uncorrelated samples is `var(ω*/⟨ω⟩)/N`.
* `gamma_moment_value` — Eq. (12.200), algebraic step: the moments `⟨ωⁿ⟩ = Γ(n + α)/(αⁿΓ(α))`
  of the standardized gamma PDF.
* `kernel_estimate_weights` — Eqs. (12.233)–(12.235): the kernel estimate is a weighted mean
  of the particle values, with weights that sum to one.
* `mse_decomposition` — Exercise 12.42, Eqs. (12.236)–(12.239) and (12.248): the mean-square
  error of an estimate is the squared bias plus the variance.
* `kernelVariance` — Eq. (12.257): the variance `γ_D𝒱 var(Q)/(Nh^D)` of the kernel estimate.
* `prm_orthogonality` — Eqs. (12.294)–(12.298): the rapid-distortion evolutions preserve the
  orthogonality of the velocity and the unit wavevector.
* `iem_conditional_diffusion` — Eqs. (12.342) and (12.349): the conditional diffusion implied by
  the IEM model.
* `iem_mean_preserved` — Eq. (12.353): the multi-scalar IEM model preserves the means.
-/

noncomputable section

namespace PopeTF.Ch12

open Real MeasureTheory Filter

/-! ### PDFs, moments and conditional PDFs -/

/-- Eq. (12.2): the mean of `Q(U)` defined through the Eulerian PDF, `⟨Q(U)⟩ ≡ ∫ Q(V)f(V) dV`. -/
def pdfMean (f : Vec → ℝ) (Q : Vec → ℝ) : ℝ := ∫ V, Q V * f V

/-- Eq. (12.3): the mean velocity `⟨Uᵢ⟩ = ∫ Vᵢ f dV`. -/
def pdfMeanVel (f : Vec → ℝ) : Vec := fun i => pdfMean f fun V => V i

/-- Eq. (12.4): the Reynolds stresses `⟨uᵢuⱼ⟩ = ∫ (Vᵢ − ⟨Uᵢ⟩)(Vⱼ − ⟨Uⱼ⟩) f dV`. -/
def pdfStress (f : Vec → ℝ) : Ten :=
  fun i j => pdfMean f fun V => (V i - pdfMeanVel f i) * (V j - pdfMeanVel f j)

/-- Eq. (12.4): the Reynolds stresses from the PDF are symmetric. -/
theorem pdfStress_symm (f : Vec → ℝ) (i j : Fin 3) : pdfStress f i j = pdfStress f j i := by
  simp only [pdfStress, pdfMean]
  congr 1
  funext V
  ring

/-- Eq. (12.5): the conditional PDF `f_{φ|U}(ψ|V) ≡ f_{Uφ}(V, ψ)/f(V)`. -/
def condPdf (fUφ : Vec → ℝ → ℝ) (f : Vec → ℝ) (V : Vec) (ψ : ℝ) : ℝ := fUφ V ψ / f V

/-- Eq. (12.5): where `f(V) > 0`, `f_{Uφ} = f_{φ|U} f`. -/
theorem condPdf_mul (fUφ : Vec → ℝ → ℝ) (f : Vec → ℝ) (V : Vec) (ψ : ℝ) (h : f V ≠ 0) :
    condPdf fUφ f V ψ * f V = fUφ V ψ := by
  simp only [condPdf]
  field_ring

/-- Eqs. (12.16)–(12.18) and (12.81), in one dimension: the PDF `g(v) = f(⟨U⟩ + v)` of the
fluctuation has zero first moment, `∫ v g(v) dv = 0`, when `∫ f = 1` and `∫ V f = ⟨U⟩`. -/
theorem fluct_pdf_mean (f : ℝ → ℝ) (U : ℝ) (hf : Integrable f) (hVf : Integrable fun V => V * f V)
    (h1 : ∫ V, f V = 1) (hU : ∫ V, V * f V = U) : ∫ v, v * f (U + v) = 0 := by
  have e : (fun v => v * f (U + v)) = fun v => (fun V => (V - U) * f V) (U + v) := by
    funext v
    show v * f (U + v) = (U + v - U) * f (U + v)
    ring
  rw [e, integral_add_left_eq_self (fun V => (V - U) * f V) U]
  have e2 : (fun V => (V - U) * f V) = fun V => V * f V - U * f V := by
    funext V
    ring
  rw [e2, integral_sub hVf (hf.const_mul U), integral_mul_left, hU, h1]
  ring

/-- Eqs. (12.204)–(12.205): the particle position PDF `f*_X(x) = ∫ f*_L(V, x) dV` and the
conditional velocity PDF `f*(V|x) = f*_L(V, x)/f*_X(x)`. -/
def positionPdf (fL : Vec → Vec → ℝ) (x : Vec) : ℝ := ∫ V, fL V x

/-- Eq. (12.205): the conditional PDF of particle velocity. -/
def condVelPdf (fL : Vec → Vec → ℝ) (V x : Vec) : ℝ := fL V x / positionPdf fL x

/-- Eqs. (12.206) and (12.218): the conditional mean `⟨U*|x⟩ = ∫ V f*(V|x) dV` satisfies
`∫ V f*_L(V, x) dV = f*_X(x)⟨U*|x⟩`. -/
theorem condMean_mass (fL : Vec → Vec → ℝ) (x : Vec) (i : Fin 3) (hX : positionPdf fL x ≠ 0) :
    ∫ V, V i * fL V x = positionPdf fL x * ∫ V, V i * condVelPdf fL V x := by
  simp only [condVelPdf]
  rw [← integral_mul_left]
  congr 1
  funext V
  field_ring

/-- Eqs. (12.207)–(12.208): the conditional covariance of particle velocity
`⟨u*ᵢu*ⱼ|x⟩ = ∫ (Vᵢ − ⟨U*ᵢ|x⟩)(Vⱼ − ⟨U*ⱼ|x⟩) f*(V|x) dV`. -/
def condCov (fL : Vec → Vec → ℝ) (x : Vec) (i j : Fin 3) : ℝ :=
  ∫ V, (V i - ∫ W, W i * condVelPdf fL W x) * (V j - ∫ W, W j * condVelPdf fL W x)
    * condVelPdf fL V x

/-! ### The generalized Langevin model -/

/-- Eq. (12.58): the redistribution implied by the generalized Langevin model,
`Rᵢⱼ − εᵢⱼ = Gᵢₖ⟨uⱼuₖ⟩ + Gⱼₖ⟨uᵢuₖ⟩ + C₀εδᵢⱼ`. -/
def glmRedistribution (G R : Ten) (C0 ε : ℝ) (i j : Fin 3) : ℝ :=
  ∑ m, G i m * R j m + ∑ m, G j m * R i m + C0 * ε * kd i j

/-- Eqs. (12.58) and (12.111): with the simplified Langevin model
`Gᵢⱼ = −(½ + ¾C₀)(ε/k)δᵢⱼ` and `⟨uᵢuᵢ⟩ = 2k`, the trace of `Rᵢⱼ − εᵢⱼ` is `−2ε`, as required by a
traceless `Rᵢⱼ` and `εᵢᵢ = 2ε`. -/
theorem slm_consistency (R : Ten) (C0 ε k : ℝ) (hk : k ≠ 0) (hR : tr R = 2 * k) :
    glmRedistribution (fun a b => -(1 / 2 + 3 / 4 * C0) * (ε / k) * kd a b) R C0 ε 0 0
      + glmRedistribution (fun a b => -(1 / 2 + 3 / 4 * C0) * (ε / k) * kd a b) R C0 ε 1 1
      + glmRedistribution (fun a b => -(1 / 2 + 3 / 4 * C0) * (ε / k) * kd a b) R C0 ε 2 2
      = -2 * ε := by
  simp only [tr_expand] at hR
  simp only [glmRedistribution, Fin.sum_univ_three, pope_idx]
  have e : (R 0 0 + R 1 1 + R 2 2) * (ε / k) = 2 * ε := by
    rw [hR]
    field_ring
  linear_combination (-(2 * (1 / 2 + 3 / 4 * C0))) * e

set_option maxHeartbeats 2000000 in
/-- Eqs. (12.64)–(12.66): the generalized Langevin model with
`Gᵢⱼ = −α(ε/k)δᵢⱼ + C₂∂⟨Uᵢ⟩/∂xⱼ` and `α = ½ + ¾C₀ − ½C₂P/ε` implies the LRR-IP model
`Rᵢⱼ = −C_Rε(⟨uᵢuⱼ⟩/k − ⅔δᵢⱼ) − C₂(Pᵢⱼ − ⅔Pδᵢⱼ)` (with `εᵢⱼ = ⅔εδᵢⱼ`) with
`C_R = 1 + (3/2)C₀ − C₂P/ε` (12.66). -/
theorem glm_lrr (C0 C2 ε k Pk : ℝ) (R A : Ten) (hε : ε ≠ 0) (hk : k ≠ 0) (h10 : R 1 0 = R 0 1)
    (h20 : R 2 0 = R 0 2) (h21 : R 2 1 = R 1 2) (i j : Fin 3) :
    glmRedistribution
        (fun a b => -((1 / 2 + 3 / 4 * C0 - 1 / 2 * C2 * Pk / ε) * ε / k) * kd a b + C2 * A a b)
        R C0 ε i j + 2 / 3 * ε * kd i j
      = -((1 + 3 / 2 * C0 - C2 * Pk / ε) * ε) * (R i j / k - 2 / 3 * kd i j)
        - C2 * (Ch07.production R A i j - 2 / 3 * Pk * kd i j) := by
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [glmRedistribution, Ch07.production, Fin.sum_univ_three, pope_idx, h10, h20, h21] <;>
    field_ring

/-- Eqs. (12.109)–(12.114): for the diffusion `B = bI` the short-time structure function is
`BᵢₖBⱼₖs = b²sδᵢⱼ` (12.112); it matches Kolmogorov's `C₀εsδᵢⱼ` (12.113) for
`b = (C₀ε)^{1/2}` (12.114). -/
theorem glm_diffusion (C0 ε s : ℝ) (h : 0 ≤ C0 * ε) (i j : Fin 3) :
    ∑ m, (Real.sqrt (C0 * ε) * kd i m) * (Real.sqrt (C0 * ε) * kd j m) * s = C0 * ε * s * kd i j := by
  have hs : Real.sqrt (C0 * ε) * Real.sqrt (C0 * ε) = C0 * ε := Real.mul_self_sqrt h
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx] <;> first | ring1 | linear_combination s * hs

/-- Eqs. (12.121)–(12.122): for a joint-normal PDF, `∂ ln f/∂Vᵢ = −C⁻¹ᵢⱼ(Vⱼ − ⟨Uⱼ⟩)`, so the
drift `Āᵢ = Gᵢⱼ(Vⱼ − ⟨Uⱼ⟩) − ½C₀ε ∂ ln f/∂Vᵢ` of the equivalent deterministic model is
`Āᵢ = (Gᵢⱼ + ½C₀εC⁻¹ᵢⱼ)(Vⱼ − ⟨Uⱼ⟩)`. -/
theorem gaussian_drift (G Cinv : Ten) (C0 ε : ℝ) (V U : Vec) (dlnf : Vec)
    (h : ∀ i, dlnf i = -∑ j, Cinv i j * (V j - U j)) (i : Fin 3) :
    ∑ j, G i j * (V j - U j) - 1 / 2 * C0 * ε * dlnf i
      = ∑ j, (G i j + 1 / 2 * C0 * ε * Cinv i j) * (V j - U j) := by
  rw [h i]
  simp only [Fin.sum_univ_three]
  ring

/-! ### The Langevin equation and turbulent dispersion -/

/-- Eqs. (12.92)–(12.93) and (12.164): for the exponential autocorrelation `ρ(s) = e^{−s/T_L}`,
`∫₀ᵗ ρ(s) ds = T_L(1 − e^{−t/T_L})`, so the turbulent diffusivity is
`Γ_T(t) = ⟨u²⟩T_L(1 − e^{−t/T_L})`, tending to `⟨u²⟩T_L` (12.156). -/
theorem exp_autocorr_integral (T t : ℝ) (hT : T ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(s / T)) = T * (1 - Real.exp (-(t / T))) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -(T * Real.exp (-(s / T)))) (Real.exp (-(s / T))) s := by
    intro s _
    have h := (((hasDerivAt_id' s).div_const T).neg.exp).const_mul T |>.neg
    refine h.congr_deriv ?_
    field_ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp ((continuous_id.div_const T).neg)).intervalIntegrable 0 t)]
  simp only [zero_div, neg_zero, Real.exp_zero]
  ring

/-- Eq. (12.93): the integral timescale is recovered as `t → ∞`. -/
theorem exp_autocorr_limit (T : ℝ) (hT : 0 < T) :
    Tendsto (fun t => T * (1 - Real.exp (-(t / T)))) atTop (nhds T) := by
  have h : Tendsto (fun t => Real.exp (-(t / T))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hT))
  have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => T) atTop (nhds T)).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1)).sub h)
  simpa using h2

/-- Eqs. (12.96)–(12.97): the Langevin model's Lagrangian structure function
`D_L(s) = 2σ²(1 − e^{−s/T_L})` has slope `2σ²/T_L` at `s = 0`; matching Kolmogorov's `C₀εs`
requires `2σ²/T_L = C₀ε`. -/
theorem langevin_structure_slope (σ2 T : ℝ) :
    HasDerivAt (fun s => 2 * σ2 * (1 - Real.exp (-(s / T)))) (2 * σ2 / T) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).div_const T).neg.exp.const_sub 1).const_mul (2 * σ2)
  refine h.congr_deriv ?_
  simp only [zero_div, neg_zero, Real.exp_zero]
  ring

/-- Eqs. (12.90) and (12.102): the explicit scheme
`U(t + Δt) = U(t) − U(t)Δt/T_L + (2σ²Δt/T_L)^{1/2}ξ` maps the variance `σ²` to
`(1 − Δt/T_L)²σ² + 2σ²Δt/T_L = σ²(1 + (Δt/T_L)²)`: stationary up to `O(Δt²)`. -/
theorem langevin_scheme_variance (σ2 a : ℝ) : (1 - a) ^ 2 * σ2 + 2 * σ2 * a = σ2 * (1 + a ^ 2) := by
  ring

/-- Eqs. (12.100)–(12.101): the mean of the Langevin process obeys `d⟨U*⟩/dt = −⟨U*⟩/T_L`, solved by
`⟨U*⟩(t) = ⟨U*⟩(0)e^{−t/T_L}`. -/
theorem langevin_mean_decay (U0 T t : ℝ) :
    HasDerivAt (fun t => U0 * Real.exp (-(t / T))) (-(U0 * Real.exp (-(t / T))) / T) t := by
  have h := (((hasDerivAt_id' t).div_const T).neg.exp).const_mul U0
  refine h.congr_deriv ?_
  ring

/-- Eq. (12.160): the isotropic joint-normal PDF of particle position,
`f_X(x) = (2πσ_X²)^{−3/2} exp(−½xᵢxᵢ/σ_X²)`. -/
def positionGaussian (σ2 : ℝ) (x : Vec) : ℝ :=
  (2 * π * σ2) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2) * nsq x / σ2)

/-- Eq. (12.160): the PDF factorizes into three one-dimensional normal densities. -/
theorem positionGaussian_factor (σ2 : ℝ) (hσ : 0 < σ2) (x : Vec) :
    positionGaussian σ2 x = ∏ i, (2 * π * σ2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * x i ^ 2 / σ2) := by
  have hb : 0 < 2 * π * σ2 := mul_pos (mul_pos two_pos Real.pi_pos) hσ
  simp only [positionGaussian, Fin.prod_univ_three, nsq, dot, Fin.sum_univ_three]
  have e1 : (2 * π * σ2) ^ (-(3 / 2 : ℝ))
      = (2 * π * σ2) ^ (-(1 / 2 : ℝ)) * (2 * π * σ2) ^ (-(1 / 2 : ℝ))
        * (2 * π * σ2) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb]
    norm_num
  have e2 : Real.exp (-(1 / 2) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) / σ2)
      = Real.exp (-(1 / 2) * x 0 ^ 2 / σ2) * Real.exp (-(1 / 2) * x 1 ^ 2 / σ2)
        * Real.exp (-(1 / 2) * x 2 ^ 2 / σ2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e1, e2]
  ring

/-! ### Lagrangian maps and backward PDFs -/

/-- Eqs. (12.131)–(12.132) and (12.140)–(12.141): if `Y⁺(t, ·)` inverts `X⁺(t, ·)` and a
conserved scalar satisfies `φ(X⁺(t, Y), t) = φ₀(Y)`, then `φ(x, t) = φ₀(Y⁺(t, x))`. -/
theorem scalar_backward (X Y : Vec → Vec) (φ φ0 : Vec → ℝ) (hXY : ∀ x, X (Y x) = x)
    (h : ∀ y, φ (X y) = φ0 y) (x : Vec) : φ x = φ0 (Y x) := by
  rw [← h (Y x), hXY]

/-- Eqs. (12.135)–(12.136) and (12.142): with the fine-grained backward PDF
`f′_Y(Y; t|x) = δ(Y⁺(t, x) − Y)` (a Dirac measure), `∫ f′_Y φ₀ dY = φ₀(Y⁺(t, x)) = φ(x, t)`. -/
theorem backward_dirac (y : Vec) (φ0 : Vec → ℝ) :
    ∫ Y, φ0 Y ∂(Measure.dirac y) = φ0 y := by
  rw [integral_dirac]

/-- Eqs. (12.142)–(12.144): `⟨φ(x, t)⟩ = ∫ f_X(x; t|Y)φ₀(Y) dY`; for a unit point source
`φ₀ = δ(· − Y₀)` (a Dirac measure) this is `⟨φ(x, t)⟩ = f_X(x; t|Y₀)`. -/
theorem point_source (fX : Vec → Vec → ℝ) (x Y0 : Vec) :
    ∫ Y, fX x Y ∂(Measure.dirac Y0) = fX x Y0 := by
  rw [integral_dirac]

/-! ### The turbulence frequency -/

/-- Eqs. (12.173)–(12.174): the instantaneous turbulence frequency `ω ≡ ε₀/k`; its mean is
`⟨ω⟩ = ε/k = 1/τ`. -/
theorem mean_frequency (ε k : ℝ) : ε / k = 1 / (k / ε) := by
  rw [one_div_div]

/-- Eqs. (12.175)–(12.177): the mean frequency `⟨ω⟩ = ∫₀^∞ θf_ω(θ) dθ` and the marginals of the
joint PDF `f̄(V, θ)`. -/
def meanFrequency (fω : ℝ → ℝ) : ℝ := ∫ θ in Set.Ioi 0, θ * fω θ

/-- Eqs. (12.178)–(12.181): with `χ* ≡ ln(ω*/⟨ω⟩)` evolving by
`dχ* = a dt + b dW`, Itô's lemma for `ω* = ⟨ω⟩e^{χ*}` gives the drift `ω*(a + ½b²)`; with
`b² = 2σ²/T_χ` this is `ω*(a + σ²/T_χ)` (12.181). -/
theorem ito_lognormal_drift (ω a σ2 Tχ : ℝ) :
    ω * (a + 1 / 2 * (2 * σ2 / Tχ)) = ω * (a + σ2 / Tχ) := by
  ring

/-- Eq. (12.180): the DNS-based coefficients `σ² = 1.0` and `T_χ⁻¹ = C_χ⟨ω⟩`. -/
def chiCoeffs (Cχ ωmean : ℝ) : ℝ × ℝ := (1.0, Cχ * ωmean)

/-- Eqs. (12.185)–(12.186): for log-normal `ω*` with `⟨ω*⟩ = ⟨ω⟩`, `⟨e^{χ*}⟩ = exp(⟨χ*⟩ + ½σ²) = 1`
gives `⟨χ*⟩ = −½σ²`. -/
theorem lognormal_chi_mean (m σ2 : ℝ) (h : Real.exp (m + 1 / 2 * σ2) = 1) : m = -(1 / 2 * σ2) := by
  have := Real.exp_eq_one_iff (m + 1 / 2 * σ2) |>.mp h
  linarith

/-- The mean of the normal distribution `N(m, σ²)` is `m`. -/
theorem normal_mean (m σ : ℝ) (hσ : 0 < σ) :
    ∫ x, x * (Real.exp (-(1 / 2) * (x - m) ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2)) = m := by
  have hσ' : σ ≠ 0 := hσ.ne'
  have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hG : ∀ y : ℝ,
      Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) = Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2) := by
    intro y
    congr 1
    field_ring
  have h := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => x * (Real.exp (-(1 / 2) * (x - m) ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2))) m
  simp only [add_sub_cancel_right] at h
  rw [← h]
  have i1 : Integrable fun y : ℝ =>
      y * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2)) := by
    simp only [hG, ← mul_div_assoc]
    exact (integrable_mul_exp_neg_mul_sq hb).div_const _
  have i2 : Integrable fun y : ℝ =>
      m * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2)) := by
    simp only [hG]
    exact ((integrable_exp_neg_mul_sq hb).div_const _).const_mul m
  have e : (fun y : ℝ => (y + m) * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2)))
      = fun y => y * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2))
        + m * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2)) := by
    funext y
    ring
  rw [e, integral_add i1 i2, integral_mul_left]
  have hodd : ∫ y : ℝ, y * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2)) = 0 := by
    have h2 := integral_neg_eq_self (fun y : ℝ => y * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2))) volume
    have hneg : (fun y : ℝ => -y * (Real.exp (-(1 / 2) * (-y) ^ 2 / σ ^ 2)
        / Real.sqrt (2 * π * σ ^ 2)))
        = fun y => -(y * (Real.exp (-(1 / 2) * y ^ 2 / σ ^ 2) / Real.sqrt (2 * π * σ ^ 2))) := by
      funext y
      rw [neg_sq, neg_mul]
    simp only [hneg, integral_neg] at h2
    linarith
  have hn := PopeTF.Ch03.normal_norm 0 σ hσ
  simp only [sub_zero] at hn
  rw [hodd, hn]
  ring

/-- Eq. (12.187): if `χ* = ln(ω*/⟨ω⟩)` is Gaussian with variance `σ²` and mean `−½σ²`
(Eq. (12.186)), then `⟨(ω*/⟨ω⟩) ln(ω*/⟨ω⟩)⟩ = ⟨χ*e^{χ*}⟩ = ½σ²`: completing the square, `xeˣ`
times the density of `N(−½σ², σ²)` is `x` times the density of `N(½σ², σ²)`. -/
theorem lognormal_chi_exp_mean (σ : ℝ) (hσ : 0 < σ) :
    ∫ x, x * Real.exp x * (Real.exp (-(1 / 2) * (x - -(1 / 2 * σ ^ 2)) ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2)) = 1 / 2 * σ ^ 2 := by
  have hσ' : σ ≠ 0 := hσ.ne'
  have hpt : ∀ x : ℝ, x * Real.exp x * (Real.exp (-(1 / 2) * (x - -(1 / 2 * σ ^ 2)) ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2))
      = x * (Real.exp (-(1 / 2) * (x - 1 / 2 * σ ^ 2) ^ 2 / σ ^ 2)
        / Real.sqrt (2 * π * σ ^ 2)) := by
    intro x
    have e : x + -(1 / 2) * (x - -(1 / 2 * σ ^ 2)) ^ 2 / σ ^ 2
        = -(1 / 2) * (x - 1 / 2 * σ ^ 2) ^ 2 / σ ^ 2 := by
      field_ring
    rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add, e]
  simp only [hpt]
  exact normal_mean (1 / 2 * σ ^ 2) σ hσ

/-- Eq. (12.188): the ensemble estimate `⟨ω⟩_N = N⁻¹Σω⁽ⁿ⁾` is unbiased. -/
theorem ensemble_unbiased {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    {N : ℕ} (hN : 0 < N) (ω : Fin N → R) (m : ℝ) (h : ∀ n, P.E (ω n) = m) :
    P.E (Ch03.Expectation.k (1 / (N : ℝ)) * ∑ n, ω n) = m := by
  rw [P.E_cst_mul, map_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_ring

/-- Eqs. (12.188)–(12.190): for `N` uncorrelated samples `ω⁽ⁿ⁾` with common mean `⟨ω⟩ = m ≠ 0`
and common variance `σ²`, the normalized r.m.s. error `ε_N` of the ensemble estimate
`⟨ω⟩_N = N⁻¹Σω⁽ⁿ⁾` (12.188), defined by `ε_N² ≡ ⟨((⟨ω⟩_N − ⟨ω⟩)/⟨ω⟩)²⟩` (12.189), is
`ε_N² = (1/N)var(ω*/⟨ω⟩) = (1/N)(σ²/⟨ω⟩²)` (12.190). -/
theorem ensemble_error {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    {N : ℕ} (hN : 0 < N) (ω : Fin N → R) (m σ2 : ℝ) (hm : m ≠ 0) (hμ : ∀ n, P.E (ω n) = m)
    (hv : ∀ n, P.var (ω n) = σ2) (hc : ∀ i j, i ≠ j → P.cov (ω i) (ω j) = 0) :
    P.E ((Ch03.Expectation.k m⁻¹ * (Ch03.Expectation.k (1 / (N : ℝ)) * ∑ n, ω n
        - Ch03.Expectation.k m))
      * (Ch03.Expectation.k m⁻¹ * (Ch03.Expectation.k (1 / (N : ℝ)) * ∑ n, ω n
        - Ch03.Expectation.k m)))
      = 1 / N * (σ2 / m ^ 2) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set X : R := Ch03.Expectation.k (1 / (N : ℝ)) * ∑ n, ω n with hX
  have hX1 : P.E X = m := by
    rw [hX, one_div]
    exact P.sample_mean_mean hN ω m hμ
  have hX2 : P.E (X * X) = m ^ 2 + σ2 / N := by
    rw [hX, one_div]
    exact P.sample_mean_sq hN ω m σ2 hμ hv hc
  have e : (Ch03.Expectation.k m⁻¹ * (X - Ch03.Expectation.k m))
      * (Ch03.Expectation.k m⁻¹ * (X - Ch03.Expectation.k m))
      = Ch03.Expectation.k (m⁻¹ ^ 2) * (X * X)
        + Ch03.Expectation.k (-(2 * m * m⁻¹ ^ 2)) * X
        + Ch03.Expectation.k (m ^ 2 * m⁻¹ ^ 2) := by
    simp only [Ch03.Expectation.k, map_mul, map_pow, map_neg, map_ofNat]
    ring
  rw [e, map_add, map_add, P.E_cst_mul, P.E_cst_mul, P.E_cst, hX1, hX2]
  field_ring

/-- Eq. (12.192): the gamma distribution of `ω`,
`f_ω(θ) = (1/⟨ω⟩)(α^α/Γ(α))(θ/⟨ω⟩)^{α−1} exp(−αθ/⟨ω⟩)`. -/
def gammaFreqPdf (α ωm θ : ℝ) : ℝ :=
  1 / ωm * (α ^ α / Real.Gamma α) * (θ / ωm) ^ (α - 1) * Real.exp (-(α * θ / ωm))

/-- Eq. (12.200), algebraic step: for the standardized gamma PDF (`⟨ω⟩ = 1`), the normalization
`α^α/Γ(α)` times `∫₀^∞ θ^{n+α−1}e^{−αθ} dθ = Γ(n + α)/α^{n+α}` gives
`⟨ωⁿ⟩ = Γ(n + α)/(αⁿΓ(α))` (the moment integral itself is `gamma_freq_moment`). -/
theorem gamma_moment_value (α : ℝ) (n : ℕ) (hα : 0 < α) :
    α ^ α / Real.Gamma α * (Real.Gamma (n + α) / α ^ ((n : ℝ) + α))
      = Real.Gamma (n + α) / (α ^ (n : ℝ) * Real.Gamma α) := by
  have hg : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hp : α ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have ha : α ^ α ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [Real.rpow_add hα]
  field_ring

/-- Eq. (12.202): the complementary incomplete gamma function
`Q(a, z) ≡ Γ(a)⁻¹∫_z^∞ x^{a−1}e^{−x} dx`. -/
def incGammaQ (a z : ℝ) : ℝ := (∫ x in Set.Ioi z, x ^ (a - 1) * Real.exp (-x)) / Real.Gamma a

/-- Eq. (12.203): the model coefficient `C_Ω = Q(α, α)/Q(α + 1, α)`. -/
def COmega (α : ℝ) : ℝ := incGammaQ α α / incGammaQ (α + 1) α

/-! ### Estimation, wall conditions and the particle representation -/

/-- Eq. (12.232): the conditional mean to be estimated, `⟨Q|x⟩ ≡ ⟨Q(U*[t])|X*(t) = x⟩`, as the mean
of `Q(V)` over the conditional PDF `f*(V|x)` of particle velocity (`condVelPdf`). -/
def condMeanQ (fL : Vec → Vec → ℝ) (Q : Vec → ℝ) (x : Vec) : ℝ :=
  ∫ V, Q V * condVelPdf fL V x

/-- Eqs. (12.233)–(12.235): the kernel estimate
`⟨Q|x⟩_{N,h} = (𝒱/N)∑ₙK(x − X⁽ⁿ⁾, h)Q⁽ⁿ⁾ / ((𝒱/N)∑ₙK(x − X⁽ⁿ⁾, h))` is the weighted mean
`∑ₙw⁽ⁿ⁾Q⁽ⁿ⁾` with the weights `w⁽ⁿ⁾ = (𝒱/N)K(x − X⁽ⁿ⁾, h)/((𝒱/N)∑ₘK(x − X⁽ᵐ⁾, h))`, and the
weights sum to one; here `c = 𝒱/N` and `Kn n = K(x − X⁽ⁿ⁾, h)`. -/
theorem kernel_estimate_weights {N : ℕ} (c : ℝ) (Kn Q : Fin N → ℝ) (hc : c ≠ 0)
    (hK : ∑ m, Kn m ≠ 0) :
    c * (∑ n, Kn n * Q n) / (c * ∑ m, Kn m) = ∑ n, c * Kn n / (c * ∑ m, Kn m) * Q n
      ∧ ∑ n, c * Kn n / (c * ∑ m, Kn m) = 1 := by
  have hcK : c * ∑ m, Kn m ≠ 0 := mul_ne_zero hc hK
  constructor
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · rw [← Finset.sum_div, ← Finset.mul_sum, div_self hcK]

/-- Exercise 12.42, Eqs. (12.236)–(12.239) and (12.248): the mean-square error of an estimate `X`
of `c` is the squared bias plus the variance, `⟨(X − c)²⟩ = (⟨X⟩ − c)² + var(X)`. For the kernel
estimate `X = ⟨Q|x⟩_{N,h}` of `c = ⟨Q|x⟩` this is `⟨ε_Q²⟩ = B_Q² + ε_s²`, with the error
`ε_Q ≡ X − c` (12.236), the bias `B_Q ≡ ⟨X⟩ − c = ⟨ε_Q⟩` (12.237), and the random part
`ε_Q − B_Q = X − ⟨X⟩ = ε_sξ` (12.238), whose variance is `ε_s² = var(X)` (12.239). -/
theorem mse_decomposition {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (X : R) (c : ℝ) :
    P.E ((X - Ch03.Expectation.k c) * (X - Ch03.Expectation.k c)) = (P.E X - c) ^ 2 + P.var X := by
  have h : (X - Ch03.Expectation.k c) * (X - Ch03.Expectation.k c)
      = P.fl X * P.fl X + Ch03.Expectation.k (2 * (P.E X - c)) * P.fl X
        + Ch03.Expectation.k ((P.E X - c) ^ 2) := by
    simp only [Ch03.Expectation.fl, Ch03.Expectation.k, map_mul, map_sub, map_pow, map_ofNat]
    ring
  rw [h, map_add, map_add, P.E_cst_mul, P.E_fl, P.E_cst, Ch03.Expectation.var]
  ring

/-- Eqs. (12.255)–(12.256): for large `N` a weight is `w* = (𝒱/N)K(r*, h)`, with `r*` uniformly
distributed (density `1/𝒱`) over the domain, which contains the support of `K` (so that the
integrals over the domain are integrals over all space); then `⟨w*²⟩ = (𝒱/N²)∫K(r, h)² dr`, which
is `𝒱γ_D/(N²h^D)` when `∫K(r, h)² dr = h^{−D}γ_D`. -/
theorem kernel_weight_second_moment {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (Vol γD h : ℝ) (N D : ℕ) (K : E → ℝ) (hV : Vol ≠ 0) (hN : (N : ℝ) ≠ 0)
    (hK : ∫ r, K r ^ 2 ∂μ = γD / h ^ D) :
    ∫ r, (Vol / N * K r) ^ 2 * Vol⁻¹ ∂μ = Vol / (N : ℝ) ^ 2 * ∫ r, K r ^ 2 ∂μ
      ∧ Vol / (N : ℝ) ^ 2 * ∫ r, K r ^ 2 ∂μ = Vol * γD / ((N : ℝ) ^ 2 * h ^ D) := by
  constructor
  · have e : (fun r => (Vol / N * K r) ^ 2 * Vol⁻¹) = fun r => Vol / (N : ℝ) ^ 2 * K r ^ 2 := by
      funext r
      field_ring
    rw [e, integral_mul_left]
  · rw [hK]
    ring

/-- Eq. (12.257): the variance of the kernel estimate,
`ε_s² = (γ_D/N)(𝓛/h)^D var(Q) = γ_D𝒱 var(Q)/(Nh^D)` (`𝓛 = 𝒱^{1/D}`). -/
def kernelVariance (γD Vol varQ : ℝ) (N : ℕ) (h : ℝ) (D : ℕ) : ℝ :=
  γD * Vol * varQ / (N * h ^ D)

/-- Eq. (12.257): halving the bandwidth in `D` dimensions multiplies the variance by `2^D`. -/
theorem kernelVariance_half (γD Vol varQ h : ℝ) (N D : ℕ) (hh : h ≠ 0) (hN : (N : ℝ) ≠ 0) :
    kernelVariance γD Vol varQ N (h / 2) D = 2 ^ D * kernelVariance γD Vol varQ N h D := by
  simp only [kernelVariance, div_pow]
  field_ring

/-- Eq. (12.258): with `N_h = Nv_Dh^D/𝒱` the expected number of particles within the support of
the kernel (of volume `v_Dh^D`), the variance (12.257) is `ε_s² = (γ′_D/N_h) var(Q)` with the
constant `γ′_D = γ_Dv_D`. -/
theorem kernelVariance_Nh (γD Vol varQ vD h : ℝ) (N D : ℕ) (hv : vD ≠ 0) (hh : h ≠ 0)
    (hN : (N : ℝ) ≠ 0) :
    kernelVariance γD Vol varQ N h D = γD * vD / (N * vD * h ^ D / Vol) * varQ := by
  simp only [kernelVariance]
  field_ring

/-- Eq. (12.284): the near-wall form `Gᵢⱼ = (gᵢⱼ − ½εδᵢⱼ)/k` of the elliptic Langevin drift. -/
def ellipticG (g : Ten) (ε k : ℝ) : Ten := fun i j => (g i j - 1 / 2 * ε * kd i j) / k

/-- Eqs. (12.285)–(12.286): with `gᵢⱼ = −γ₀ε₀nᵢnⱼ` the drift is symmetric. -/
theorem ellipticG_symm (γ0 ε0 ε k : ℝ) (n : Vec) (i j : Fin 3) :
    ellipticG (fun a b => -(γ0 * ε0 * n a * n b)) ε k i j
      = ellipticG (fun a b => -(γ0 * ε0 * n a * n b)) ε k j i := by
  simp only [ellipticG, kd_comm i j]
  ring

/-- Eq. (12.287): the Dreeben–Pope relation `ε = ω(k + νC_T²ω)`. -/
def dreebenPopeEps (ω k ν CT : ℝ) : ℝ := ω * (k + ν * CT ^ 2 * ω)

/-- Eqs. (12.290)–(12.292): in wall units `Y⁺ = X*₂/δ_ν`, `t⁺ = tν/δ_ν²`, the molecular diffusion
`dX* = (2ν)^{1/2}dW` becomes `dY⁺ = √2 dW⁺`: the increment variances satisfy
`(2ν dt)/δ_ν² = 2 dt⁺`. -/
theorem wall_units_diffusion (ν δν dt : ℝ) :
    2 * ν * dt / δν ^ 2 = 2 * (dt * ν / δν ^ 2) := by
  ring

/-- Eq. (12.293): reflection at the wall, `Y⁺(t⁺ + dt⁺) = |Y⁺(t⁺) + √2 dW⁺|`. -/
def reflectedStep (Y dW : ℝ) : ℝ := |Y + Real.sqrt 2 * dW|

/-- Eq. (12.293): the reflected step never leaves the fluid. -/
theorem reflectedStep_nonneg (Y dW : ℝ) : 0 ≤ reflectedStep Y dW := abs_nonneg _

/-- Eqs. (12.294)–(12.298): in the particle representation the velocity and unit wavevector are
orthogonal, and the rapid-distortion evolutions (12.296)–(12.297) preserve `ê·û = 0`
(cf. Eqs. (11.85)–(11.86)). -/
theorem prm_orthogonality (A : Ten) (κ u e : Vec) (s : ℝ) (he : ∀ i, κ i = s * e i)
    (hn : nsq e = 1) :
    ∑ j, ((-∑ i, κ i * A i j) * u j
      + κ j * (-∑ k, u k * ∑ l, A l k * (kd j l - 2 * e j * e l))) = 0 :=
  Ch11.rdt_mode_continuity A κ u e s he hn

/-- Eq. (12.304): `G*ᵢⱼ ≡ 2e*ᵢe*ₗ∂⟨Uₗ⟩/∂xⱼ`. -/
def prmG (e : Vec) (A : Ten) (i j : Fin 3) : ℝ := 2 * e i * ∑ l, e l * A l j

/-! ### Scalar PDF methods and mixing models -/

/-- Eq. (12.321): the reactive-scalar equation `Dφ/Dt = Γ∇²φ + S(φ)`, as a residual. -/
def scalarResidual (Dφ lapφ Γ Sφ : ℝ) : ℝ := Dφ - (Γ * lapφ + Sφ)

/-- Eqs. (12.342) and (12.349): the IEM model `dφ*/dt = −½C_φ(ε/k)(φ* − ⟨φ⟩) + S(φ*)`, whose
conditional diffusion is `⟨Γ∇²φ|ψ⟩ = −½(ε_φ/⟨φ′²⟩)(ψ − ⟨φ⟩)` when `ε_φ/⟨φ′²⟩ = C_φε/k`. -/
theorem iem_conditional_diffusion (Cφ ε k εφ v ψ m : ℝ) (h : εφ / v = Cφ * ε / k) :
    -(1 / 2) * Cφ * (ε / k) * (ψ - m) = -(1 / 2) * (εφ / v) * (ψ - m) := by
  rw [h]
  ring

/-- Eqs. (12.343)–(12.344): for the double-delta initial PDF `½[δ(ψ) + δ(1 − ψ)]` the mean is `½`
and the variance `¼`; the IEM variance then decays as `d⟨φ′²⟩/dt = −ε_φ`. -/
theorem double_delta_moments :
    (1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2 ∧
      (1 / 2 : ℝ) * (0 - 1 / 2) ^ 2 + 1 / 2 * (1 - 1 / 2) ^ 2 = 1 / 4 := by
  constructor <;> norm_num

/-- Eqs. (12.344) and (12.346): the scalar dissipation `ε_φ = 2Γ∇φ′·∇φ′` (pointwise; its
conditional mean given `φ = ψ` is the conditional dissipation `ε_φ^c(ψ)`). -/
def scalarDissipation (Γ gradsq : ℝ) : ℝ := 2 * Γ * gradsq

/-- Eqs. (12.345)–(12.347): with `ε_φ^c` replaced by its mean, the PDF evolves by
`∂f_φ/∂t = −½ε_φ ∂²f_φ/∂ψ²`; this is its right-hand side. -/
def meanDissipationPdfRHS (εφ f2 : ℝ) : ℝ := -(1 / 2) * εφ * f2

/-- Eq. (12.348): for statistically homogeneous fields (`∂⟨·⟩/∂xᵢ = 0`),
`⟨φΓ∇²φ⟩ = −Γ⟨∇φ·∇φ⟩` (here with `Γ = 1`). -/
theorem homogeneous_scalar_dissipation {F : Type*} [CommRing F] [Algebra ℝ F]
    {K : FieldCalculus F} (A : ReynoldsAvg K) (hom : ∀ i f, K.dx i (A.avg f) = 0) (φ : F) :
    A.avg (φ * K.lap φ) = -A.avg (∑ i, K.dx i φ * K.dx i φ) := by
  have e : φ * K.lap φ = ∑ i, K.dx i (φ * K.dx i φ) - ∑ i, K.dx i φ * K.dx i φ := by
    simp only [FieldCalculus.lap, Finset.mul_sum, FieldCalculus.dx_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, map_sub, map_sum]
  simp only [A.avg_dx, hom, Finset.sum_const_zero, zero_sub]

/-- Eq. (12.353): the multi-scalar IEM model `dφ*_α/dt = −½C_φ(ε/k)(φ*_α − ⟨φ_α⟩) + S_α`, which
preserves the means: `d⟨φ*_α⟩/dt = ⟨S_α⟩`. -/
theorem iem_mean_preserved {N : ℕ} (Cφ ε k : ℝ) (φ : Fin N → ℝ) (m : ℝ)
    (hm : (∑ n, φ n) / N = m) (hN : (N : ℝ) ≠ 0) :
    (∑ n, (-(1 / 2) * Cφ * (ε / k) * (φ n - m))) / N = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff hN] at hm
  rw [hm]
  ring

end PopeTF.Ch12
