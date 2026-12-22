import PopeTF.Ch12.PhaseSpace
import PopeTF.Prob.Conditional
import PopeTF.Prob.Density
import PopeTF.Ch03.Processes

/-!
# Lagrangian statistics, dispersion and particle methods (Pope, Chapter 12)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Relations between Lagrangian and Eulerian PDFs are stated in weak form (integrated against test
functions), where the sifting property of the delta function becomes a change of variables
under the measure-preserving flow map. Stochastic models enter through their discretizations
and moment equations, computed in an abstract expectation algebra (`Ch03.Expectation`).
Turbulent dispersion from a point source, Eqs. (12.145)–(12.149), is formalized in
`PopeTF.Ch12.Extensions`.

## Main results

* `lagrangian_sifting` — Eqs. (12.76)–(12.79): the sifting identity in weak form, under the
  measure-preserving map from initial to current fluid-particle positions.
* `lagrangian_eulerian_pdf` — Eq. (12.80): over the ensemble of flows, `∫ f_L dY = f` in weak
  form.
* `fluct_lagrangian` — Eq. (12.84): `∫ g⁺(v, x|Y) dY = g(v; x)`.
* `homogeneous_lagrangian` — Eqs. (12.85)–(12.88): in homogeneous turbulence, integrating over
  initial or over current positions gives the marginal `g_L`.
* `backward_map` — Eqs. (12.131)–(12.134): the forward and backward maps are inverse to each
  other, and the backward map preserves volume.
* `forward_backward` — Eqs. (12.128)–(12.130), (12.135)–(12.139): the forward and backward PDFs
  are equal (Eq. (12.137)), in weak form.
* `lagrangian_structure_function` — Eqs. (12.95), (12.97): `D_L(s) = 2(R(0) − R(s))` for a
  stationary zero-mean process.
* `taylor_double_integral` — Exercise 12.26, Eqs. (12.150)–(12.151), (12.161)–(12.162): the
  double integral of the autocorrelation in Taylor's formula.
* `taylor_diffusivity` — Eqs. (12.151), (12.157)–(12.158): the effective diffusivity of
  Taylor's formula, `Γ̂_T(t) = u′²∫₀ᵗ ρ(s) ds`.
* `straight_line_dispersion` — Eqs. (12.152)–(12.153): for straight-line motion (`t ≪ T_L`),
  `σ_X = u′t`.
* `langevin_dispersion_long` — Eqs. (12.154)–(12.155): for the Langevin model,
  `σ_X²/t → 2u′²T_L`.
* `langevin_position_velocity` — Exercise 12.29, Eq. (12.165): the evolution of the covariance
  `⟨X*U*⟩` under the Langevin model.
* `taylor_walk` — Exercise 12.30, Eq. (12.166): Taylor's random-walk model; the discretized
  Langevin velocity keeps the variance `σ²` exactly when `b² = σ²(1 − c²)`.
* `wakeProfile` — Eq. (12.167): the Gaussian mean temperature profile of the thermal wake.
* `anandPope_props` — Eqs. (12.168)–(12.170): `r − s = 2 − n`, and the turbulent part of the
  Anand–Pope wake thickness vanishes at the wire.
* `gradient_diffusion_wake` — Exercise 12.31, Eq. (12.172): the wake thickness given by the
  gradient-diffusion model.
* `wake_normalization` — Eq. (12.172) normalized with `L₀² = k₀³/ε₀²`: the coefficient of
  `(w^{2−n} − 1)` is `2nC_μ/((2 − n)σ_T)`.
* `lognormalDrift` — Eq. (12.182): the drift of the log-normal frequency model.
* `jpDrift` — Eqs. (12.191), (12.197): the drift of the Jayesh–Pope model.
* `jayeshPope_mean` — Eq. (12.191) (equivalently Eq. (12.194) with `S_ω = 0` and
  `T_ω⁻¹ = C₃Ω`): the mean of the Jayesh–Pope model relaxes to `⟨ω⟩`.
* `jayeshPope_stationary` — Exercise 12.34, Eq. (12.198): the stationary distribution
  `Cθ^{α−1}exp(−αθ/⟨ω⟩)` (`α = 1/σ²`) of the Jayesh–Pope model has zero probability flux.
* `omegaCond` — Eqs. (12.193), (12.195): the conditional turbulence frequency `Ω`, which defines
  the mean dissipation `ε = kΩ`.
* `weights_moments` — Exercise 12.44, Eqs. (12.252)–(12.253): the first and second moments of
  exchangeable normalized weights.
* `weights_variance` — Eq. (12.254): the variance of the weighted estimate and the effective
  sample size.
* `wall_reflection_symmetry` — Exercise 12.47, Eqs. (12.272)–(12.273): the reflection at the
  wall preserves the joint-normal distribution of the velocities.
* `fluid_velocity_drift` — Eqs. (12.276)–(12.278): the Itô drift of the fluid velocity
  following a diffusing particle (Eq. (12.275)).
* `molecular_diffusion_concentration` — Exercise 12.49, Eqs. (12.279)–(12.280): the
  concentration of diffusing molecules obeys `∂φ/∂t + Uᵢ∂φ/∂xᵢ = Γ∇²φ`.
* `rdt_wavevector` — Eqs. (12.300)–(12.305): the rapid-distortion evolution of the particle
  velocity and of the unit wavevector.
* `wavevector_constraints` — Exercise 12.52, Eqs. (12.313), (12.315), (12.317)–(12.318): the
  constraints satisfied by the diffusion coefficients (12.310)–(12.311).
* `wavevector_drift` — Eqs. (12.309), (12.312), (12.314), (12.316), (12.318)–(12.320): the drift
  (12.309) keeps the wavevector of unit length and orthogonal to the velocity.
* `scalar_pdf_weak` — Eqs. (12.322)–(12.323), (12.333): the conditional-Laplacian and
  conditional-dissipation forms of the composition-PDF equation agree, in weak form.
* `cond_source` — Eq. (12.324): the chemical source is in closed form.
* `cond_mean_total` — Eq. (12.25): the mean of a conditional mean is the unconditional mean.
* `gradDiffFlux` — Eq. (12.325): the gradient-diffusion model of the conditional scalar flux.
* `lrr_ip_C0` — Eq. (12.67): `C₀ = (2/3)(C_R − 1 + C₂P/ε)`.
* `haworthPope` — Eqs. (12.68)–(12.69): the Haworth–Pope model for `Gᵢⱼ`.
* `lipm_rotta` — Eqs. (12.70)–(12.71): the Rotta coefficient implied by the Lagrangian IP
  model.
* `hp_coeff_identity` — Exercise 12.15, Eq. (12.73): an identity between the coefficients
  `f⁽ⁿ⁾` implied by the Haworth–Pope model.
* `standardized_slm` — Exercise 12.11, Eqs. (12.44)–(12.46): the evolution equation of the
  standardized PDF under the simplified Langevin model.
-/

noncomputable section

namespace PopeTF.Ch12

open Real MeasureTheory Filter Topology
open PopeTF.Ch03.Expectation (k)

/-! ### Lagrangian and Eulerian PDFs -/

/-- Eqs. (12.76)–(12.79): the sifting identity in weak form. Let `X⁺(Y)` be the (measure
preserving, `J = 1`) map from initial to current fluid-particle positions and
`U⁺(Y) = U(X⁺(Y))` the Lagrangian velocity. Integrating the fine-grained Lagrangian PDF
`δ(U⁺ − V)δ(X⁺ − x)` over all `Y` against test functions `Q(V)φ(x)` gives
`∫ Q(U⁺(Y))φ(X⁺(Y)) dY = ∫ Q(U(x))φ(x) dx`, the same test integral of the fine-grained Eulerian
PDF `δ(U(x) − V)`. -/
theorem lagrangian_sifting (Xp U Up : Vec → Vec) (hX : MeasurePreserving Xp volume volume)
    (hemb : MeasurableEmbedding Xp) (hUp : ∀ Y, Up Y = U (Xp Y)) (Q φ : Vec → ℝ) :
    ∫ Y, Q (Up Y) * φ (Xp Y) = ∫ x, Q (U x) * φ x := by
  simp only [hUp]
  exact hX.integral_comp hemb (fun x => Q (U x) * φ x)

/-- Eq. (12.80): the expectation of Eq. (12.79) over the ensemble of flows `ω`. For every test
function, `∫ ⟨Q(U⁺(Y))φ(X⁺(Y))⟩ dY = ∫ ⟨Q(U(x))⟩φ(x) dx`; in terms of densities this is
`∫∫∫ f_L(V, x; t|Y) Q(V)φ(x) dV dx dY = ∫∫ f(V; x, t) Q(V)φ(x) dV dx`, i.e.
`∫ f_L dY = f`. -/
theorem lagrangian_eulerian_pdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (Xp U Up : Ω → Vec → Vec) (hX : ∀ ω, MeasurePreserving (Xp ω) volume volume)
    (hemb : ∀ ω, MeasurableEmbedding (Xp ω)) (hUp : ∀ ω Y, Up ω Y = U ω (Xp ω Y))
    (Q φ : Vec → ℝ)
    (hL : Integrable (Function.uncurry fun ω Y => Q (Up ω Y) * φ (Xp ω Y)) (μ.prod volume))
    (hE : Integrable (Function.uncurry fun ω x => Q (U ω x) * φ x) (μ.prod volume)) :
    ∫ Y, ∫ ω, Q (Up ω Y) * φ (Xp ω Y) ∂μ = ∫ x, (∫ ω, Q (U ω x) ∂μ) * φ x := by
  rw [← integral_integral_swap hL]
  have e : ∀ ω, ∫ Y, Q (Up ω Y) * φ (Xp ω Y) = ∫ x, Q (U ω x) * φ x := fun ω =>
    lagrangian_sifting (Xp ω) (U ω) (Up ω) (hX ω) (hemb ω) (hUp ω) Q φ
  simp only [e]
  rw [integral_integral_swap hE]
  congr 1
  funext x
  rw [integral_mul_right]

/-- Eq. (12.81): the PDF of the Eulerian velocity fluctuation, `g(v; x) = f(⟨U(x)⟩ + v; x)`. -/
def flPdf (f : Vec → Vec → ℝ) (Ubar : Vec → Vec) (v x : Vec) : ℝ := f (Ubar x + v) x

/-- Eqs. (12.82)–(12.83): the joint PDF of `X⁺` and `u⁺ = U⁺ − ⟨U(X⁺)⟩`,
`g⁺(v, x|Y) = f_L(⟨U(x)⟩ + v, x|Y)`. -/
def flLagPdf (fL : Vec → Vec → Vec → ℝ) (Ubar : Vec → Vec) (v x Y : Vec) : ℝ :=
  fL (Ubar x + v) x Y

/-- Eq. (12.84): from `∫ f_L dY = f` (Eq. (12.80)), `∫ g⁺(v, x|Y) dY = g(v; x)`. -/
theorem fluct_lagrangian (fL : Vec → Vec → Vec → ℝ) (f : Vec → Vec → ℝ) (Ubar : Vec → Vec)
    (h80 : ∀ V x, ∫ Y, fL V x Y = f V x) (v x : Vec) :
    ∫ Y, flLagPdf fL Ubar v x Y = flPdf f Ubar v x :=
  h80 _ _

/-- Eqs. (12.85)–(12.88): in homogeneous turbulence the joint PDF of `u⁺` and the displacement
`R⁺ = X⁺ − Y` does not depend on `Y`, `g⁺(v, x|Y) = g⁺_R(v, x − Y)`. Integrating over initial
positions, or over current positions, gives the marginal `g_L(v) = ∫ g⁺_R(v, r) dr`
(Eq. (12.86)): `∫ g⁺ dY = g_L` (Eq. (12.87)) and `∫ g⁺ dx = g_L` (Eq. (12.88)). -/
theorem homogeneous_lagrangian (gR : Vec → Vec → ℝ) (v x Y : Vec) :
    ∫ Y', gR v (x - Y') = ∫ r, gR v r ∧ ∫ x', gR v (x' - Y) = ∫ r, gR v r :=
  ⟨integral_sub_left_eq_self (fun r => gR v r) volume x,
    integral_sub_right_eq_self (fun r => gR v r) Y⟩

/-! ### Forward and backward particle positions -/

/-- Eqs. (12.131)–(12.134): the forward map `X⁺(t, ·)` and the backward map `Y⁺(t, ·)` are
inverse to each other, and the backward map also preserves volume (unit Jacobian). -/
theorem backward_map (e : Vec ≃ᵐ Vec) (h : MeasurePreserving e volume volume) :
    (∀ x, e (e.symm x) = x) ∧ (∀ Y, e.symm (e Y) = Y) ∧ MeasurePreserving e.symm volume volume :=
  ⟨e.apply_symm_apply, e.symm_apply_apply, h.symm e⟩

/-- Eqs. (12.128)–(12.130), (12.135)–(12.139): the forward PDF `f_X(x; t|Y)` of `X⁺(t, Y)` and
the backward PDF `f_Y(Y; t|x)` of `Y⁺(t, x)` are equal (Eq. (12.137)). In weak form, for every
realization, `∫ φ(X⁺(Y))ψ(Y) dY = ∫ φ(x)ψ(Y⁺(x)) dx`: the left side tests
`δ(X⁺(t, Y) − x)` and the right side `δ(Y⁺(t, x) − Y)` against `φ(x)ψ(Y)` (Eq. (12.138)). With
`ψ = φ₀` the initial scalar field (Eq. (12.139)) this is the dispersion relation (12.142). -/
theorem forward_backward (e : Vec ≃ᵐ Vec) (h : MeasurePreserving e volume volume)
    (φ ψ : Vec → ℝ) : ∫ Y, φ (e Y) * ψ Y = ∫ x, φ x * ψ (e.symm x) := by
  have h' := (h.symm e).integral_comp e.symm.measurableEmbedding (fun Y => φ (e Y) * ψ Y)
  simp only [MeasurableEquiv.apply_symm_apply] at h'
  exact h'.symm

/-! ### The Lagrangian structure function -/

/-- Eqs. (12.95), (12.97): for a statistically stationary, zero-mean process with
autocovariance `R(s)`, the Lagrangian structure function is
`D_L(s) = ⟨[U⁺(t + s) − U⁺(t)]²⟩ = 2(R(0) − R(s))`; for the Langevin model
(`R(s) = σ²e^{−s/T_L}`) this is `2σ²(1 − e^{−s/T_L})`, linear in `s` for `s ≪ T_L`. -/
theorem lagrangian_structure_function {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ch03.Expectation R) (u : ℝ → R) (Rf : ℝ → ℝ) (hst : Ch03.Stationary P u Rf)
    (hm : ∀ t, P.E (u t) = 0) (t s : ℝ) :
    P.E ((u (t + s) - u t) * (u (t + s) - u t)) = 2 * (Rf 0 - Rf s) := by
  have hcov : ∀ a b, P.cov (u a) (u b) = P.E (u a * u b) := by
    intro a b
    simp only [Ch03.Expectation.cov, Ch03.Expectation.fl, hm, map_zero, sub_zero]
  have h1 := hst t s
  have h2 := hst t 0
  have h3 := hst (t + s) 0
  rw [hcov] at h1 h2 h3
  rw [add_zero] at h2 h3
  have e : (u (t + s) - u t) * (u (t + s) - u t)
      = u (t + s) * u (t + s) - u t * u (t + s) - u t * u (t + s) + u t * u t := by ring
  rw [e, map_add, map_sub, map_sub, h1, h2, h3]
  ring

/-! ### Turbulent dispersion -/

/-- Exercise 12.26, Eqs. (12.150)–(12.151), (12.161)–(12.162): for a continuous autocorrelation
`ρ`, `∫₀ᵗ∫₀ʳ ρ(s) ds dr = t∫₀ᵗ ρ(s) ds − ∫₀ᵗ rρ(r) dr = ∫₀ᵗ (t − r)ρ(r) dr`, so that
`σ_X² = 2u′²∫₀ᵗ∫₀ʳ ρ ds dr` (Eq. (12.161)) is Taylor's formula (Eq. (12.151)). -/
theorem taylor_double_integral (ρ : ℝ → ℝ) (hρ : Continuous ρ) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, (∫ s in (0 : ℝ)..r, ρ s)
        = t * (∫ s in (0 : ℝ)..t, ρ s) - ∫ r in (0 : ℝ)..t, r * ρ r
      ∧ t * (∫ s in (0 : ℝ)..t, ρ s) - ∫ r in (0 : ℝ)..t, r * ρ r
        = ∫ r in (0 : ℝ)..t, (t - r) * ρ r := by
  constructor
  · have hu : ∀ r ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, ρ s) (ρ r) r :=
      fun r _ => (hρ.integral_hasStrictDerivAt 0 r).hasDerivAt
    have hv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ => r) 1 r :=
      fun r _ => hasDerivAt_id' r
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hρ.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)
    simp only [mul_one, intervalIntegral.integral_same, mul_zero, sub_zero] at h
    rw [h]
    have e : ∫ r in (0 : ℝ)..t, ρ r * r = ∫ r in (0 : ℝ)..t, r * ρ r := by
      congr 1
      funext r
      ring
    rw [e]
    ring
  · have e : (fun r => (t - r) * ρ r) = fun r => t * ρ r - r * ρ r := by
      funext r
      ring
    rw [e, intervalIntegral.integral_sub ((hρ.intervalIntegrable 0 t).const_mul t)
      ((continuous_id'.mul hρ).intervalIntegrable 0 t), intervalIntegral.integral_const_mul]

/-- Eqs. (12.151), (12.157)–(12.158): the effective diffusivity of Taylor's formula,
`Γ̂_T(t) = ½ dσ_X²/dt`, is `u′²∫₀ᵗ ρ(s) ds`. -/
theorem taylor_diffusivity (u2 : ℝ) (ρ : ℝ → ℝ) (hρ : Continuous ρ) (t : ℝ) :
    HasDerivAt (fun t => 2 * u2 * ∫ s in (0 : ℝ)..t, (t - s) * ρ s)
      (2 * (u2 * ∫ s in (0 : ℝ)..t, ρ s)) t := by
  have e : (fun t => 2 * u2 * ∫ s in (0 : ℝ)..t, (t - s) * ρ s)
      = fun t => 2 * u2 * (t * (∫ s in (0 : ℝ)..t, ρ s) - ∫ s in (0 : ℝ)..t, s * ρ s) := by
    funext t
    rw [← (taylor_double_integral ρ hρ t).2]
  rw [e]
  have h1 := (hρ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := ((continuous_id'.mul hρ).integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := (((hasDerivAt_id' t).mul h1).sub h2).const_mul (2 * u2)
  refine h.congr_deriv ?_
  ring

/-- Eqs. (12.152)–(12.153): for `t ≪ T_L` the particle moves in a straight line,
`X⁺(t) ≈ U⁺(0)t`; for such motion `⟨X⁺²⟩ = ⟨U⁺(0)²⟩t² = u′²t²`, i.e. `σ_X = u′t`. -/
theorem straight_line_dispersion {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (U0 : R) (u2 t : ℝ) (hU : P.E (U0 * U0) = u2) :
    P.E ((k t * U0) * (k t * U0)) = u2 * t ^ 2 := by
  have e : (k t * U0) * (k t * U0) = k (t ^ 2) * (U0 * U0) := by
    simp only [map_pow]
    ring
  rw [e, P.E_cst_mul, hU]
  ring

/-- Eqs. (12.154)–(12.155): for the Langevin model (Eq. (12.159)) the dispersion grows
linearly at large times, `σ_X²/t → 2u′²T_L` (square-root spreading `σ_X ≈ (2u′²T_Lt)^{1/2}`). -/
theorem langevin_dispersion_long (u2 T : ℝ) (hT : 0 < T) :
    Tendsto (fun t => 2 * u2 * T * (t - T * (1 - Real.exp (-t / T))) / t) atTop
      (𝓝 (2 * u2 * T)) := by
  have hexp : Tendsto (fun t => Real.exp (-t / T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hT)
  have hnum : Tendsto (fun t => 2 * u2 * T * T * (1 - Real.exp (-t / T))) atTop
      (𝓝 (2 * u2 * T * T * (1 - 0))) :=
    (tendsto_const_nhds.sub hexp).const_mul _
  have hb : Tendsto (fun t => 2 * u2 * T * T * (1 - Real.exp (-t / T)) / t) atTop (𝓝 0) :=
    hnum.div_atTop tendsto_id
  have hc : Tendsto (fun _ : ℝ => 2 * u2 * T) atTop (𝓝 (2 * u2 * T)) := tendsto_const_nhds
  have h3 := hc.sub hb
  rw [sub_zero] at h3
  have e : (fun t => 2 * u2 * T - 2 * u2 * T * T * (1 - Real.exp (-t / T)) / t)
      =ᶠ[atTop] fun t => 2 * u2 * T * (t - T * (1 - Real.exp (-t / T))) / t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : t ≠ 0 := ht.ne'
    field_ring
  exact h3.congr' e

/-- Exercise 12.29, Eq. (12.165): for a discretization step of the Langevin model,
`X' = X + UΔt`, `U' = (1 − Δt/T_L)U + bξ` with `ξ` independent of `X` and `U`, the covariance
evolves by `⟨X'U'⟩ = (1 − Δt/T_L)(⟨XU⟩ + Δt⟨U²⟩)`; in the limit `d⟨X*U*⟩/dt = u′² − ⟨X*U*⟩/T_L`,
whose solution from `⟨X*U*⟩ = 0` is `⟨X*U*⟩ = u′²T_L(1 − e^{−t/T_L})`. -/
theorem langevin_position_velocity {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ch03.Expectation R) (X U ξ : R) (dt T b : ℝ) (hXξ : P.E (X * ξ) = 0)
    (hUξ : P.E (U * ξ) = 0) (u2 t : ℝ) (hT : T ≠ 0) :
    P.E ((X + k dt * U) * (k (1 - dt / T) * U + k b * ξ))
        = (1 - dt / T) * (P.E (X * U) + dt * P.E (U * U))
      ∧ HasDerivAt (fun t => u2 * T * (1 - Real.exp (-t / T)))
        (u2 - u2 * T * (1 - Real.exp (-t / T)) / T) t := by
  constructor
  · have e : (X + k dt * U) * (k (1 - dt / T) * U + k b * ξ)
        = k (1 - dt / T) * (X * U) + k b * (X * ξ) + k ((1 - dt / T) * dt) * (U * U)
          + k (dt * b) * (U * ξ) := by
      simp only [map_mul]
      ring
    rw [e, map_add, map_add, map_add, P.E_cst_mul, P.E_cst_mul, P.E_cst_mul, P.E_cst_mul, hXξ, hUξ]
    ring
  · have h := ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).neg.div_const T).exp).const_mul (u2 * T)
    refine h.congr_deriv ?_
    field_ring

/-- Exercise 12.30, Eq. (12.166): Taylor's random-walk model prescribes the increments
`Δ = Δ_{Δt}X*` by `⟨Δ⟩ = 0`, `⟨Δ²⟩ = d²`, `⟨Δ(t + Δt)Δ(t)⟩ = cd²`. For the discretized Langevin
velocity `U*' = cU* + bξ` (`ξ` standardized and independent of `U*`, `⟨U*²⟩ = σ²`), the
lag-one correlation is `c` and the variance stays `σ²` exactly when `b² = σ²(1 − c²)`; with
`c = 1 − Δt/T_L` this is `b² ≈ 2σ²Δt/T_L` (Eq. (12.90)), and `Δ = U*Δt` has `d² = σ²Δt²`. -/
theorem taylor_walk {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (U ξ : R) (c b σ2 : ℝ) (hU : P.E (U * U) = σ2) (hUξ : P.E (U * ξ) = 0)
    (hξ : P.E (ξ * ξ) = 1) :
    P.E ((k c * U + k b * ξ) * U) = c * σ2
      ∧ (P.E ((k c * U + k b * ξ) * (k c * U + k b * ξ)) = σ2 ↔ b ^ 2 = σ2 * (1 - c ^ 2)) := by
  have hξU : P.E (ξ * U) = 0 := by rw [mul_comm]; exact hUξ
  have e1 : (k c * U + k b * ξ) * U = k c * (U * U) + k b * (ξ * U) := by ring
  have e2 : (k c * U + k b * ξ) * (k c * U + k b * ξ)
      = k (c ^ 2) * (U * U) + k (2 * c * b) * (U * ξ) + k (b ^ 2) * (ξ * ξ) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [e1, map_add, P.E_cst_mul, P.E_cst_mul, hU, hξU, e2, map_add, map_add, P.E_cst_mul,
    P.E_cst_mul, P.E_cst_mul, hU, hUξ, hξ]
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linear_combination h

/-- Eq. (12.167): the Gaussian mean temperature profile of the thermal wake, of thickness `σ_Y`;
it has unit integral across the flow. -/
def wakeProfile (σY y : ℝ) : ℝ := Real.exp (-(1 / 2) * y ^ 2 / σY ^ 2) / Real.sqrt (2 * π * σY ^ 2)

theorem wakeProfile_norm (σY : ℝ) (hσ : 0 < σY) : ∫ y, wakeProfile σY y = 1 := by
  have h := Prob.normalPdf_norm 0 σY hσ
  simpa [Prob.normalPdf, wakeProfile] using h

/-- Eqs. (12.169)–(12.170): the constants `r`, `s` of the Anand–Pope formula. -/
def apR (n C0 : ℝ) : ℝ := 1 / 2 * n * (3 / 2 * C0 - 1) + 1

def apS (n C0 : ℝ) : ℝ := 1 / 2 * n * (3 / 2 * C0 + 1) - 1

/-- Eq. (12.168): the turbulent part of the Anand–Pope thermal-wake thickness,
`(4n²/3)[(1 + x_w/x₀)^{r−s}/(r(r − s)) + (1 + x_w/x₀)^{−s}/(rs) − 1/(s(r − s))]`. -/
def anandPopeTurb (n r s ξ : ℝ) : ℝ :=
  4 * n ^ 2 / 3 * ((1 + ξ) ^ (r - s) / (r * (r - s)) + (1 + ξ) ^ (-s) / (r * s)
    - 1 / (s * (r - s)))

/-- Eqs. (12.168)–(12.170): `r − s = 2 − n`, and the turbulent contribution vanishes at the
wire, `x_w = 0`. -/
theorem anandPope_props (n C0 : ℝ) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r - s ≠ 0) :
    apR n C0 - apS n C0 = 2 - n ∧ anandPopeTurb n r s 0 = 0 := by
  refine ⟨by unfold apR apS; ring, ?_⟩
  unfold anandPopeTurb
  rw [add_zero, Real.one_rpow, Real.one_rpow]
  have hb : (1 : ℝ) / (r * (r - s)) + 1 / (r * s) - 1 / (s * (r - s)) = 0 := by field_ring
  rw [hb, mul_zero]

/-- Eq. (12.171): the gradient-diffusion turbulent diffusivity `Γ_T = (C_μ/σ_T)k²/ε`. -/
def gradDiffusivity (Cmu σT kk ε : ℝ) : ℝ := Cmu / σT * kk ^ 2 / ε

/-- With power-law decay `k = k₀w^{−n}`, `ε = ε₀w^{−(n+1)}` (`w = 1 + t/t₀ > 0`),
`k²/ε = (k₀²/ε₀)w^{1−n}`. -/
theorem powerlaw_k2_eps (k0 ε0 n w : ℝ) (hw : 0 < w) :
    (k0 * w ^ (-n)) ^ 2 / (ε0 * w ^ (-(n + 1))) = k0 ^ 2 / ε0 * w ^ (1 - n) := by
  have h1 : (w ^ (-n)) ^ 2 = w ^ (1 - n) * w ^ (-(n + 1)) := by
    rw [← Real.rpow_add hw, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    congr 1
    push_cast
    ring
  have hpos : w ^ (-(n + 1)) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  rw [mul_pow, h1, ← mul_assoc, mul_div_mul_right _ _ hpos]
  ring

/-- Exercise 12.31, Eq. (12.172): with `Γ_T = C(k₀²/ε₀)w^{1−n}` (`C = C_μ/σ_T`, `w = 1 + t/t₀`),
the gradient-diffusion model `dσ_Y²/dt = 2(Γ + Γ_T)` is satisfied by
`σ_Y² = 2Γt + 2C(k₀²/ε₀)(t₀/(2 − n))(w^{2−n} − 1)`. -/
theorem gradient_diffusion_wake (Γ C k0 ε0 t0 n t : ℝ) (ht0 : t0 ≠ 0) (hn : 2 - n ≠ 0)
    (hw : 0 < 1 + t / t0) :
    HasDerivAt (fun t => 2 * Γ * t
        + 2 * C * (k0 ^ 2 / ε0) * (t0 / (2 - n)) * ((1 + t / t0) ^ (2 - n) - 1))
      (2 * (Γ + C * (k0 ^ 2 / ε0) * (1 + t / t0) ^ (1 - n))) t := by
  have hb : HasDerivAt (fun t => 1 + t / t0) (1 / t0) t :=
    ((hasDerivAt_id' t).div_const t0).const_add 1
  have hp := hb.rpow_const (p := 2 - n) (Or.inl hw.ne')
  have h := ((hasDerivAt_id' t).const_mul (2 * Γ)).add
    ((hp.sub_const 1).const_mul (2 * C * (k0 ^ 2 / ε0) * (t0 / (2 - n))))
  refine h.congr_deriv ?_
  rw [show (2 - n - 1 : ℝ) = 1 - n by ring]
  have e : t0 / (2 - n) * (1 / t0 * (2 - n)) = 1 := by
    rw [div_mul_eq_mul_div, ← mul_assoc, one_div, mul_inv_cancel₀ ht0, one_mul, div_self hn]
  linear_combination (2 * C * (k0 ^ 2 / ε0) * (1 + t / t0) ^ (1 - n)) * e

/-- Eq. (12.172) normalized: with `L₀² = k₀³/ε₀²` and the decay law `ε₀ = nk₀/t₀`, the
coefficient of `(w^{2−n} − 1)` in `σ_Y²/L₀²` is `2nC_μ/((2 − n)σ_T)`. -/
theorem wake_normalization (C k0 ε0 t0 n : ℝ) (hk : k0 ≠ 0) (ht : t0 ≠ 0) (hn0 : n ≠ 0)
    (hn : 2 - n ≠ 0) (hε : ε0 = n * k0 / t0) :
    2 * C * (k0 ^ 2 / ε0) * (t0 / (2 - n)) / (k0 ^ 3 / ε0 ^ 2) = 2 * n * C / (2 - n) := by
  subst hε
  field_simp
  ring

/-! ### The turbulence frequency -/

/-- Eq. (12.182): the drift of the log-normal frequency model in non-stationary inhomogeneous
flows, `−ω*⟨ω⟩{S_ω + C_χ[ln(ω*/⟨ω⟩) − ⟨(ω*/⟨ω⟩)ln(ω*/⟨ω⟩)⟩]} + ⟨ω⟩²h` (with `m` the mean
`⟨(ω*/⟨ω⟩) ln(ω*/⟨ω⟩)⟩`); the diffusion coefficient is `ω*(2C_χ⟨ω⟩σ²)^{1/2}`. -/
def lognormalDrift (Sω Cχ ωm h m θ : ℝ) : ℝ :=
  -(θ * ωm * (Sω + Cχ * (Real.log (θ / ωm) - m))) + ωm ^ 2 * h

/-- Eqs. (12.191), (12.197): the Jayesh–Pope model in the form `dω* = a dt + b dW`, with
`a(θ) = −(θ − ⟨ω⟩)/T_ω` and `b(θ)² = 2σ²⟨ω⟩θ/T_ω`. -/
def jpDrift (ωm Tω θ : ℝ) : ℝ := -(θ - ωm) / Tω

def jpDiff2 (σ2 ωm Tω θ : ℝ) : ℝ := 2 * σ2 * ωm * θ / Tω

/-- Eq. (12.191) (equivalently Eq. (12.194) with `S_ω = 0` and `T_ω⁻¹ = C₃Ω`): since the drift is
linear, the mean obeys `d⟨ω*⟩/dt = ⟨a(ω*)⟩ = −(⟨ω*⟩ − ⟨ω⟩)/T_ω`, solved by
`⟨ω⟩ + (m₀ − ⟨ω⟩)e^{−t/T_ω}`; the stationary mean is `⟨ω⟩`. -/
theorem jayeshPope_mean (ωm Tω m0 t : ℝ) (hT : Tω ≠ 0) :
    HasDerivAt (fun t => ωm + (m0 - ωm) * Real.exp (-t / Tω))
      (jpDrift ωm Tω (ωm + (m0 - ωm) * Real.exp (-t / Tω))) t := by
  have h := (((hasDerivAt_id' t).neg.div_const Tω).exp.const_mul (m0 - ωm)).const_add ωm
  refine h.congr_deriv ?_
  unfold jpDrift
  field_ring

/-- Exercise 12.34, Eq. (12.198): the stationary distribution of the Jayesh–Pope model. With
`α = 1/σ²`, the PDF `f_ω(θ) = Cθ^{α−1}exp(−αθ/⟨ω⟩)` makes the probability flux
`a(θ)f_ω − ½d(b(θ)²f_ω)/dθ` vanish for `θ > 0`, where `a = jpDrift` and `b² = jpDiff2` are the
coefficients of Eq. (12.197); so `f_ω` is a stationary solution of the Fokker–Planck equation. -/
theorem jayeshPope_stationary (σ2 ωm Tω C θ : ℝ) (hσ : σ2 ≠ 0) (hω : ωm ≠ 0) (hT : Tω ≠ 0)
    (hθ : 0 < θ) :
    HasDerivAt (fun θ => 1 / 2 * jpDiff2 σ2 ωm Tω θ
        * (C * θ ^ (1 / σ2 - 1) * Real.exp (-(1 / σ2 * θ / ωm))))
      (jpDrift ωm Tω θ * (C * θ ^ (1 / σ2 - 1) * Real.exp (-(1 / σ2 * θ / ωm)))) θ := by
  have hθ0 := hθ.ne'
  have hb := (((hasDerivAt_id' θ).const_mul (2 * σ2 * ωm)).div_const Tω).const_mul (1 / 2)
  have hp := (Real.hasDerivAt_rpow_const (p := 1 / σ2 - 1) (Or.inl hθ0)).const_mul C
  have hE := (((hasDerivAt_id' θ).const_mul (1 / σ2)).div_const ωm).neg.exp
  have h := hb.mul (hp.mul hE)
  refine h.congr_deriv ?_
  unfold jpDrift
  rw [Real.rpow_sub_one hθ0 (1 / σ2 - 1)]
  field_ring

/-- Eqs. (12.193), (12.195): the conditional turbulence frequency
`Ω = C_Ω⟨ω*|ω* ≥ ⟨ω⟩⟩ = C_Ω ∫_{⟨ω⟩}^∞ θf_ω dθ / ∫_{⟨ω⟩}^∞ f_ω dθ`, which defines the mean
dissipation `ε = kΩ`. -/
def omegaCond (CΩ ωm : ℝ) (fω : ℝ → ℝ) : ℝ :=
  CΩ * (∫ θ in Set.Ioi ωm, θ * fω θ) / ∫ θ in Set.Ioi ωm, fω θ

/-! ### Particle weights -/

/-- Exercise 12.44, Eqs. (12.252)–(12.253): for exchangeable weights normalized by
`∑ₙ w⁽ⁿ⁾ = 1` (with `⟨w⁽ⁿ⁾²⟩ = a` and `⟨w⁽ⁿ⁾w⁽ᵐ⁾⟩ = b` for `n ≠ m`), `⟨w⁽ⁿ⁾⟩ = 1/N` and
`b = 1/N² − var(w*)/(N − 1)`, where `var(w*) = a − 1/N²`; i.e.
`⟨w⁽ⁿ⁾w⁽ᵐ⁾⟩ = 1/N² + ((Nδₙₘ − 1)/(N − 1))var(w*)`. -/
theorem weights_moments {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    {N : ℕ} (hN : 1 < N) (w : Fin N → R) (hsum : ∑ n, w n = 1)
    (hmean : ∀ n m, P.E (w n) = P.E (w m)) (a b : ℝ) (hdiag : ∀ n, P.E (w n * w n) = a)
    (hoff : ∀ n m, n ≠ m → P.E (w n * w m) = b) (n0 : Fin N) :
    P.E (w n0) = 1 / N ∧ b = 1 / N ^ 2 - (a - 1 / N ^ 2) / (N - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  have h1 : (N : ℝ) * P.E (w n0) = 1 := by
    have e : ∑ n, P.E (w n) = 1 := by rw [← map_sum, hsum, P.E_one]
    rw [Finset.sum_congr rfl (fun n _ => hmean n n0), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at e
    exact e
  have hm : P.E (w n0) = 1 / N := by
    rw [eq_div_iff hN0]
    linear_combination h1
  refine ⟨hm, ?_⟩
  have h2 : a + ((N : ℝ) - 1) * b = 1 / N := by
    have e : ∑ m, P.E (w n0 * w m) = P.E (w n0) := by
      rw [← map_sum, ← Finset.mul_sum, hsum, mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n0), hdiag,
      Finset.sum_congr rfl (fun m hm => hoff n0 m (Finset.ne_of_mem_erase hm).symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ n0), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN.le, Nat.cast_one, hm] at e
    exact e
  have hb : b = (1 / N - a) / (N - 1) := by
    rw [eq_div_iff hN1]
    linear_combination h2
  rw [hb]
  field_ring

/-- Eq. (12.254): for weights independent of the samples `Q⁽ⁿ⁾` (with `⟨Q⁽ⁿ⁾⟩ = μ` and
`⟨Q⁽ⁿ⁾Q⁽ᵐ⁾⟩ = μ² + δₙₘvar(Q)`), the variance of the weighted estimate is
`var(∑ₙ w⁽ⁿ⁾Q⁽ⁿ⁾) = var(Q)∑ₙ⟨w⁽ⁿ⁾²⟩ = var(Q)N⟨w*²⟩`, so the effective sample size is
`N_s = 1/(N⟨w*²⟩)`. -/
theorem weights_variance {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    {N : ℕ} (w Q : Fin N → R) (μ v : ℝ) (hsum : ∑ n, w n = 1)
    (h1 : ∀ n, P.E (w n * Q n) = P.E (w n) * μ)
    (h2 : ∀ n m, P.E (w n * w m * (Q n * Q m))
      = P.E (w n * w m) * (μ ^ 2 + if n = m then v else 0)) :
    P.var (∑ n, w n * Q n) = v * ∑ n, P.E (w n * w n) := by
  rw [P.var_eq]
  have hm : P.E (∑ n, w n * Q n) = μ := by
    rw [map_sum]
    simp only [h1]
    rw [← Finset.sum_mul, ← map_sum, hsum, P.E_one, one_mul]
  have hw2 : ∑ n, ∑ m, P.E (w n * w m) = 1 := by
    simp only [← map_sum]
    rw [← Finset.sum_mul_sum, hsum, one_mul, P.E_one]
  have e : ∀ n m, P.E (w n * Q n * (w m * Q m))
      = P.E (w n * w m) * μ ^ 2 + if n = m then v * P.E (w n * w n) else 0 := by
    intro n m
    rw [show w n * Q n * (w m * Q m) = w n * w m * (Q n * Q m) by ring, h2]
    split_ifs with h
    · subst h
      ring
    · ring
  have hsq : P.E ((∑ n, w n * Q n) * (∑ n, w n * Q n))
      = μ ^ 2 + v * ∑ n, P.E (w n * w n) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum, e, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hw2, one_mul]
  rw [hm, hsq]
  ring

/-! ### Wall boundary conditions -/

/-- Exercise 12.47, Eqs. (12.272)–(12.273): let `U`, `V` be jointly normal with `⟨V⟩ = 0`, and
`U* = U + αV`, `V* = −V` with `α⟨V²⟩ = −2⟨UV⟩`. Then `{U*, V*}` has the same means and second
moments as `{U, V}`, hence (being joint normal) the same distribution: the reflection maps the
ellipse of constant probability density onto itself. -/
theorem wall_reflection_symmetry {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ch03.Expectation R) (U V : R) (α : ℝ) (hV : P.E V = 0)
    (hα : α * P.E (V * V) = -2 * P.E (U * V)) :
    P.E (U + k α * V) = P.E U ∧ P.E (-V) = P.E V
      ∧ P.E ((U + k α * V) * (U + k α * V)) = P.E (U * U)
      ∧ P.E ((U + k α * V) * -V) = P.E (U * V) ∧ P.E (-V * -V) = P.E (V * V) := by
  have e1 : (U + k α * V) * (U + k α * V)
      = U * U + k (2 * α) * (U * V) + k (α ^ 2) * (V * V) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  have e2 : (U + k α * V) * -V = -(U * V) + k (-α) * (V * V) := by
    simp only [map_neg]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, P.E_cst_mul, hV, mul_zero, add_zero]
  · rw [map_neg, hV, neg_zero]
  · rw [e1, map_add, map_add, P.E_cst_mul, P.E_cst_mul]
    linear_combination α * hα
  · rw [e2, map_add, map_neg, P.E_cst_mul]
    linear_combination -hα
  · rw [neg_mul_neg]

/-! ### Molecular diffusion of particles -/

/-- Eqs. (12.276)–(12.278): for a particle that diffuses, `dX* = U dt + (2ν)^{1/2}dW′`
(Eq. (12.275), with `U*` replaced by `U(X*(t), t)`, Eq. (12.276)), the fluid velocity following
it, `U(X*(t), t)`, has Itô drift
`∂Uᵢ/∂t + Uⱼ∂Uᵢ/∂xⱼ + ν∇²Uᵢ`; by the Navier–Stokes equations this is
`−ρ⁻¹∂p/∂xᵢ + 2ν∇²Uᵢ`, the drift retained in the extended model (12.278). -/
theorem fluid_velocity_drift {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (ν ρ : ℝ) (U : Fin 3 → F) (p : F) (hNS : K.IsNS ν ρ U p) (i : Fin 3) :
    K.matD U (U i) + cst ν * K.lap (U i) = -(cst ρ⁻¹ * K.dx i p) + cst (2 * ν) * K.lap (U i) := by
  rw [hNS.mom i, cst_mul, cst_ofNat]
  ring

/-- Exercise 12.49, Eqs. (12.279)–(12.280): the PDF (hence the concentration `φ`) of molecules
moving by `dX* = U dt + (2Γ)^{1/2}dW` obeys the Fokker–Planck equation
`∂φ/∂t = −∂(Uᵢφ)/∂xᵢ + Γ∇²φ`; for a solenoidal velocity this is
`∂φ/∂t + Uᵢ∂φ/∂xᵢ = Γ∇²φ`. -/
theorem molecular_diffusion_concentration {F : Type*} [CommRing F] [Algebra ℝ F]
    (K : FieldCalculus F) (Γ : ℝ) (U : Fin 3 → F) (φ : F) (hU : K.div U = 0)
    (hfp : K.dt φ = -K.div (fun i => U i * φ) + cst Γ * K.lap φ) :
    K.dt φ + K.adv U φ = cst Γ * K.lap φ := by
  field_expand at hU hfp ⊢
  linear_combination hfp - φ * hU

/-! ### The velocity–wavevector model -/

/-- Eqs. (12.301)–(12.302): the rapid-distortion evolution of the particle velocity and of the
unit wavevector, `du*ᵢ/dt = −u*ⱼ(∂⟨U_l⟩/∂xⱼ)(δᵢₗ − 2e*ᵢe*ₗ)` and
`de*ᵢ/dt = −e*ₗ(∂⟨U_l⟩/∂xⱼ)(δᵢⱼ − e*ᵢe*ⱼ)`, with `dU l j = ∂⟨U_l⟩/∂xⱼ`. -/
def rdtVel (dU : Ten) (u e : Vec) (i : Fin 3) : ℝ :=
  -∑ j, ∑ l, u j * dU l j * (kd i l - 2 * e i * e l)

def rdtWave (dU : Ten) (e : Vec) (i : Fin 3) : ℝ := -∑ j, ∑ l, e l * dU l j * (kd i j - e i * e j)

/-- Eqs. (12.300)–(12.305): (a) with `G*ᵢⱼ = 2e*ᵢe*ₗ ∂⟨U_l⟩/∂xⱼ` (Eq. (12.304)) the velocity
equation is `du*ᵢ/dt = −u*ⱼ∂⟨Uᵢ⟩/∂xⱼ + G*ᵢⱼu*ⱼ` (Eq. (12.303)), of the same form as the GLM in the
rapid-distortion limit (Eq. (12.305)); (b) the wavevector keeps unit length; and (c) the
velocity stays orthogonal to the wavevector (Eq. (12.300)). -/
theorem rdt_wavevector (dU : Ten) (u e : Vec) (he : ∑ i, e i * e i = 1)
    (hue : ∑ i, u i * e i = 0) :
    (∀ i, rdtVel dU u e i
      = -∑ j, u j * dU i j + ∑ j, (2 * e i * ∑ l, e l * dU l j) * u j)
    ∧ ∑ i, e i * rdtWave dU e i = 0
    ∧ ∑ i, (u i * rdtWave dU e i + e i * rdtVel dU u e i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine fin3_ind ?_ ?_ ?_ <;>
      simp only [rdtVel, Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2,
        kd_2_0, kd_2_1, kd_2_2] <;> ring
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ∑ l, e j * e l * dU l j := ⟨_, rfl⟩
    simp only [rdtWave, Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2,
      kd_2_0, kd_2_1, kd_2_2] at he hS ⊢
    linear_combination S * he - (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 - 1) * hS
  · obtain ⟨S1, hS1⟩ : ∃ S, S = ∑ j, ∑ l, e j * e l * dU l j := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ S, S = ∑ j, ∑ l, u j * e l * dU l j := ⟨_, rfl⟩
    simp only [rdtWave, rdtVel, Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1,
      kd_1_2, kd_2_0, kd_2_1, kd_2_2] at he hue hS1 hS2 ⊢
    linear_combination S1 * hue + 2 * S2 * he
      - (u 0 * e 0 + u 1 * e 1 + u 2 * e 2) * hS1
      - (2 * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) - 2) * hS2

/-- Eq. (12.310): `Bᵢⱼ = −u*ᵢe*ⱼ (C₀ε)^{1/2}/(u*ₖu*ₖ)`; here `b = (C₀ε)^{1/2}` and
`r = 1/(u*ₖu*ₖ)`. -/
def vsB (b r : ℝ) (u e : Vec) : Ten := fun i j => -(u i * e j) * r * b

/-- Eq. (12.311): `B′ᵢⱼ = (δᵢⱼ − e*ᵢe*ⱼ − u*ᵢu*ⱼ/(u*ₗu*ₗ))(C_eε/k)^{1/2}`; here
`c = (C_eε/k)^{1/2}`. -/
def vsB' (c r : ℝ) (u e : Vec) : Ten := fun i j => (kd i j - e i * e j - u i * u j * r) * c

/-- Exercise 12.52, Eqs. (12.313), (12.315), (12.317)–(12.318): for a unit wavevector orthogonal
to the velocity (`r u*ₖu*ₖ = 1`), the diffusion coefficients (12.310)–(12.311) satisfy
`e*ᵢBᵢⱼ = 0`, `e*ᵢB′ᵢⱼ = 0`, `u*ᵢB′ᵢⱼ = 0`, `u*ᵢBᵢⱼ + be*ⱼ = 0`, `Bᵢᵢ = 0`,
`BᵢⱼBᵢⱼ = b²/(u*ₖu*ₖ) = C₀ε/(u*ₖu*ₖ)` and `B′ᵢⱼB′ᵢⱼ = c² = C_eε/k`. -/
theorem wavevector_constraints (b c r : ℝ) (u e : Vec) (he : ∑ i, e i * e i = 1)
    (hue : ∑ i, u i * e i = 0) (hr : r * ∑ i, u i * u i = 1) (j : Fin 3) :
    ∑ i, e i * vsB b r u e i j = 0 ∧ ∑ i, e i * vsB' c r u e i j = 0
      ∧ ∑ i, u i * vsB' c r u e i j = 0 ∧ ∑ i, u i * vsB b r u e i j + b * e j = 0
      ∧ ∑ i, vsB b r u e i i = 0 ∧ ∑ i, ∑ l, vsB b r u e i l * vsB b r u e i l = b ^ 2 * r
      ∧ ∑ i, ∑ l, vsB' c r u e i l * vsB' c r u e i l = c ^ 2 := by
  have hue' : ∑ i, e i * u i = 0 := by
    rw [← hue]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have s1 : ∑ i, e i * vsB b r u e i j = -(e j * r * b) * ∑ i, e i * u i := by
    simp only [vsB, Fin.sum_univ_three]; ring
  have s2 : ∑ i, e i * vsB' c r u e i j
      = c * ∑ i, e i * kd i j - c * e j * ∑ i, e i * e i - c * r * u j * ∑ i, e i * u i := by
    simp only [vsB', Fin.sum_univ_three]; ring
  have s3 : ∑ i, u i * vsB' c r u e i j
      = c * ∑ i, u i * kd i j - c * e j * ∑ i, u i * e i - c * u j * (r * ∑ i, u i * u i) := by
    simp only [vsB', Fin.sum_univ_three]; ring
  have s4 : ∑ i, u i * vsB b r u e i j = -(e j * b) * (r * ∑ i, u i * u i) := by
    simp only [vsB, Fin.sum_univ_three]; ring
  have s5 : ∑ i, vsB b r u e i i = -(r * b) * ∑ i, u i * e i := by
    simp only [vsB, Fin.sum_univ_three]; ring
  have s6 : ∑ i, ∑ l, vsB b r u e i l * vsB b r u e i l
      = b ^ 2 * r * ((r * ∑ i, u i * u i) * ∑ l, e l * e l) := by
    simp only [vsB, Fin.sum_univ_three]; ring
  have s7 : ∑ i, ∑ l, vsB' c r u e i l * vsB' c r u e i l
      = c ^ 2 * (3 - 2 * ∑ i, e i * e i - 2 * (r * ∑ i, u i * u i) + (∑ i, e i * e i) ^ 2
        + 2 * r * (∑ i, u i * e i) ^ 2 + (r * ∑ i, u i * u i) ^ 2) := by
    simp only [vsB', Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2,
      kd_2_0, kd_2_1, kd_2_2]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s1, hue', mul_zero]
  · rw [s2, sum_mul_kd, he, hue']; ring
  · rw [s3, sum_mul_kd, hue, hr]; ring
  · rw [s4, hr]; ring
  · rw [s5, hue, mul_zero]
  · rw [s6, hr, he]; ring
  · rw [s7, he, hue, hr]; ring

/-- Eq. (12.309): the drift of the wavevector,
`Eᵢ = −e*ᵢ(ε/2k)(C_e + C₀k/(u*ₗu*ₗ)) − (u*ᵢu*ₖe*ₗ/(u*ₘu*ₘ))Aₗₖ` (with `r = 1/(u*ₘu*ₘ)`). -/
def vsE (ε kk Ce C0 r : ℝ) (u e : Vec) (A : Ten) (i : Fin 3) : ℝ :=
  -(e i * (ε / (2 * kk)) * (Ce + C0 * kk * r)) - r * u i * ∑ q, ∑ l, u q * e l * A l q

/-- Eqs. (12.309), (12.312), (12.314), (12.316), (12.318)–(12.320): with `du*ᵢ = Aᵢⱼu*ⱼdt + b dWᵢ`
(Eq. (12.312)), Itô's formula shows that `e*` keeps unit length and stays orthogonal to `u*`
iff `2e*ᵢEᵢ + BᵢⱼBᵢⱼ + B′ᵢⱼB′ᵢⱼ = 0` (Eq. (12.314)) and `u*ᵢEᵢ + e*ᵢu*ⱼAᵢⱼ + bBᵢᵢ = 0`
(Eq. (12.316)). With `BᵢⱼBᵢⱼ = C₀ε/(u*ₖu*ₖ)`, `B′ᵢⱼB′ᵢⱼ = C_eε/k` (Eq. (12.318)) and
`Bᵢᵢ = 0` these read `e*ᵢEᵢ = −½(C₀ε/(u*ₖu*ₖ) + C_eε/k)` and `u*ᵢEᵢ = −e*ᵢu*ⱼAᵢⱼ`
(Eqs. (12.319)–(12.320)), and the drift (12.309),
`Eᵢ = −e*ᵢ(ε/2k)(C_e + C₀k/(u*ₗu*ₗ)) − (u*ᵢu*ₖe*ₗ/(u*ₘu*ₘ))Aₗₖ`, satisfies both. -/
theorem wavevector_drift (ε kk Ce C0 r : ℝ) (u e : Vec) (A : Ten) (hk : kk ≠ 0)
    (he : ∑ i, e i * e i = 1) (hue : ∑ i, u i * e i = 0) (hr : r * ∑ i, u i * u i = 1) :
    ∑ i, e i * vsE ε kk Ce C0 r u e A i = -(1 / 2) * (C0 * ε * r + Ce * ε / kk)
      ∧ ∑ i, u i * vsE ε kk Ce C0 r u e A i = -∑ i, ∑ j, e i * u j * A i j := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ q, ∑ l, u q * e l * A l q := ⟨_, rfl⟩
  have hE : ∀ i, vsE ε kk Ce C0 r u e A i
      = -(e i * (ε / (2 * kk)) * (Ce + C0 * kk * r)) - r * u i * S := by
    intro i
    unfold vsE
    rw [← hS]
  have hS' : ∑ i, ∑ j, e i * u j * A i j = S := by
    rw [hS, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun l _ => by ring))
  simp only [hE, hS']
  simp only [Fin.sum_univ_three] at he hue hr ⊢
  constructor
  · linear_combination (-(ε / (2 * kk) * (Ce + C0 * kk * r))) * he - r * S * hue
      - (ε * C0 * r / 2) * mul_inv_cancel₀ hk
  · linear_combination (-(ε / (2 * kk) * (Ce + C0 * kk * r))) * hue - S * hr

/-! ### Scalar PDF methods -/

/-- Eqs. (12.322)–(12.323), (12.333) in weak form: for any function `Q` of the scalar (with
`Q′`, `Q″` its derivatives, so that `∇Q(φ) = Q′(φ)∇φ` and `∇Q′(φ) = Q″(φ)∇φ`),
`Γ∇²Q(φ) = Q′(φ)Γ∇²φ + Q″(φ)Γ∇φ·∇φ`. Taking the mean,
`⟨Q′(φ)Γ∇²φ⟩ = Γ∇²⟨Q(φ)⟩ − ⟨Q″(φ)Γ∇φ·∇φ⟩`: this is the identity between the conditional
Laplacian form (12.322) and the conditional dissipation form (12.323) of the composition-PDF
equation, tested against `Q`. -/
theorem scalar_pdf_weak {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (A : ReynoldsAvg K) (Γ : ℝ) (φ Qφ Q1 Q2 : F) (h1 : ∀ i, K.dx i Qφ = Q1 * K.dx i φ)
    (h2 : ∀ i, K.dx i Q1 = Q2 * K.dx i φ) :
    A.avg (Q1 * (cst Γ * K.lap φ))
      = cst Γ * K.lap (A.avg Qφ) - A.avg (Q2 * (cst Γ * ∑ i, K.dx i φ * K.dx i φ)) := by
  have hlap : K.lap Qφ = Q1 * K.lap φ + Q2 * ∑ i, K.dx i φ * K.dx i φ := by
    simp only [FieldCalculus.lap, h1, FieldCalculus.dx_mul, h2, Fin.sum_univ_three]
    ring
  have hl : K.lap (A.avg Qφ) = A.avg (K.lap Qφ) := by
    simp only [FieldCalculus.lap, map_sum, A.avg_dx]
  rw [hl, hlap, ← A.avg_cst_mul, ← map_sub]
  congr 1
  ring

/-- Eq. (12.324): the chemical source is in closed form, `⟨S(φ)|φ = ψ⟩ = S(ψ)`: a function of the
conditioning variable is unchanged by conditioning. -/
theorem cond_source {R : Type*} [CommRing R] [Algebra ℝ R] {P : Ch03.Expectation R}
    (Cx : Prob.CondExpectation P) (Sφ : R) (hS : Sφ ∈ Cx.B) : Cx.C Sφ = Sφ :=
  Cx.fix Sφ hS

/-- Eq. (12.25) (and similarly for `ε^c_ij`): the mean of a conditional mean is the unconditional
mean, `⟨R^c_ij(u(x, t))⟩ = R_ij`. -/
theorem cond_mean_total {R : Type*} [CommRing R] [Algebra ℝ R] {P : Ch03.Expectation R}
    (Cx : Prob.CondExpectation P) (X : R) : P.E (Cx.C X) = P.E X :=
  Cx.mean X

/-- Eq. (12.325): the gradient-diffusion model of the conditional scalar flux,
`−f_φ⟨u|ψ⟩ = Γ_T∇f_φ`. -/
def gradDiffFlux {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (ΓT : F)
    (fφ : F) (i : Fin 3) : F := ΓT * K.dx i fφ

/-! ### Reynolds-stress closures implied by the GLM -/

/-- Eq. (12.67): rearranging the constraint (12.66), `C_R = 1 + (3/2)C₀ − C₂P/ε`, gives
`C₀ = (2/3)(C_R − 1 + C₂P/ε)`. -/
theorem lrr_ip_C0 (CR C0 C2 Pe : ℝ) (h : CR = 1 + 3 / 2 * C0 - C2 * Pe) :
    C0 = 2 / 3 * (CR - 1 + C2 * Pe) := by
  linarith

/-- Eqs. (12.68)–(12.69): the Haworth–Pope model
`Gᵢⱼ = (ε/k)(α₁δᵢⱼ + α₂bᵢⱼ + α₃b²ᵢⱼ) + Hᵢⱼₖₗ ∂⟨Uₖ⟩/∂xₗ`, with the fourth-order tensor `H` linear
in the anisotropy `b` (coefficients `β 0…2 = β₁…β₃`, `γ 0…5 = γ₁…γ₆`). -/
def haworthPopeH (β : Fin 3 → ℝ) (γ : Fin 6 → ℝ) (b : Ten) (i j kk l : Fin 3) : ℝ :=
  β 0 * kd i j * kd kk l + β 1 * kd i kk * kd j l + β 2 * kd i l * kd j kk
    + γ 0 * kd i j * b kk l + γ 1 * kd i kk * b j l + γ 2 * kd i l * b j kk
    + γ 3 * b i j * kd kk l + γ 4 * b i kk * kd j l + γ 5 * b i l * kd j kk

def haworthPope (ε kk α1 α2 α3 : ℝ) (β : Fin 3 → ℝ) (γ : Fin 6 → ℝ) (b dU : Ten)
    (i j : Fin 3) : ℝ :=
  ε / kk * (α1 * kd i j + α2 * b i j + α3 * (b * b) i j)
    + ∑ m, ∑ l, haworthPopeH β γ b i j m l * dU m l

/-- Eq. (12.72): the coefficients `f⁽ⁿ⁾` of the pressure–rate-of-strain model (11.135) implied by
the Haworth–Pope model (`b2 = b²ᵢᵢ`). -/
def hpF1 (α1 α2 α3 b2 : ℝ) : ℝ := 4 * α1 + 4 / 3 * α2 + 2 * b2 * α3

def hpF2 (α2 α3 : ℝ) : ℝ := 4 * α2 + 4 / 3 * α3

def hpF3 (β : Fin 3 → ℝ) : ℝ := 4 / 3 * (β 1 + β 2)

def hpF4 (β : Fin 3 → ℝ) (γ : Fin 6 → ℝ) : ℝ :=
  2 * (β 1 + β 2) + 2 / 3 * (γ 1 + γ 2 + γ 4 + γ 5)

def hpF5 (β : Fin 3 → ℝ) (γ : Fin 6 → ℝ) : ℝ :=
  2 * (β 1 - β 2) + 2 / 3 * (γ 1 - γ 2 - γ 4 + γ 5)

def hpF6 (γ : Fin 6 → ℝ) : ℝ := 2 * (γ 1 + γ 2)

def hpF7 (γ : Fin 6 → ℝ) : ℝ := 2 * (γ 1 - γ 2)

def hpF8 (γ : Fin 6 → ℝ) : ℝ := 4 * (γ 4 + γ 5)

/-- Eqs. (12.70)–(12.71): for the Lagrangian IP model (`α₃ = −3α₂` and
`α₁ = −(½ + ¾C₀) + ½C₂P/ε + 3α₂b³ᵢᵢ`), the implied Rotta coefficient `C_R = −f⁽¹⁾/2` is
`1 + (3/2)C₀ − C₂P/ε − (2/3)α₂F`, where `F = 1 − (9/2)b²ᵢᵢ + 9b³ᵢᵢ` (Eq. (11.34)). -/
theorem lipm_rotta (α1 α2 α3 C0 C2 Pe b2 b3 : ℝ) (h3 : α3 = -3 * α2)
    (h1 : α1 = -(1 / 2 + 3 / 4 * C0) + 1 / 2 * C2 * Pe + 3 * α2 * b3) :
    -hpF1 α1 α2 α3 b2 / 2 = 1 + 3 / 2 * C0 - C2 * Pe - 2 / 3 * α2 * (1 - 9 / 2 * b2 + 9 * b3) := by
  unfold hpF1
  subst h3 h1
  ring

/-- Exercise 12.15, Eq. (12.73): `(3/2)f⁽³⁾ − f⁽⁴⁾ + (1/3)f⁽⁶⁾ + (1/6)f⁽⁸⁾ = 0`. -/
theorem hp_coeff_identity (β : Fin 3 → ℝ) (γ : Fin 6 → ℝ) :
    3 / 2 * hpF3 β - hpF4 β γ + 1 / 3 * hpF6 γ + 1 / 6 * hpF8 γ = 0 := by
  unfold hpF3 hpF4 hpF6 hpF8
  ring

/-! ### The standardized PDF under the simplified Langevin model -/

/-- Exercise 12.11, Eqs. (12.44)–(12.46): let `ĝ(v̂, t̂) = σg(σv̂, t)` be the standardized PDF,
with `dt̂ = (3/4)C₀(ε/k)dt` (Eq. (12.45)), where `g` evolves by the SLM (Eq. (12.36)),
`∂g/∂t = (½ + ¾C₀)(ε/k)∂(gv)/∂v + ½C₀ε ∂²g/∂v²`, in decaying turbulence
(`σ² = (2/3)k`, so `dσ/dt = −½(ε/k)σ`). By the chain rule
`∂ĝ/∂t = σ′(g + vg_v) + σg_t`, `∂ĝ/∂v̂ = σ²g_v`, `∂²ĝ/∂v̂² = σ³g_vv` (with `v = σv̂`); then
`∂ĝ/∂t̂ = ∂(ĝv̂)/∂v̂ + ∂²ĝ/∂v̂²` (Eq. (12.46)), i.e.
`∂ĝ/∂t = (3/4)C₀(ε/k)(ĝ + v̂∂ĝ/∂v̂ + ∂²ĝ/∂v̂²)`. -/
theorem standardized_slm (g gv gvv σ σ' vh kk ε C0 : ℝ) (hk : kk ≠ 0)
    (hσ2 : σ ^ 2 = 2 / 3 * kk) (hσ' : σ' = -(1 / 2) * (ε / kk) * σ) :
    σ' * (g + σ * vh * gv)
        + σ * ((1 / 2 + 3 / 4 * C0) * (ε / kk) * (g + σ * vh * gv) + 1 / 2 * C0 * ε * gvv)
      = 3 / 4 * C0 * (ε / kk) * (σ * g + vh * (σ ^ 2 * gv) + σ ^ 3 * gvv) := by
  linear_combination (g + σ * vh * gv) * hσ' + (-(3 / 4) * C0 * (ε / kk) * σ * gvv) * hσ2
    + (-(1 / 2) * σ * C0 * ε * gvv) * mul_inv_cancel₀ hk

end PopeTF.Ch12
