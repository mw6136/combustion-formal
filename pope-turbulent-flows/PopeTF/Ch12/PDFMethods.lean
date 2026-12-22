import PopeTF.Fields
import PopeTF.Ch03.Distributions

/-!
# PDF methods (Pope, Chapter 12)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Stochastic models are represented through the deterministic equations they imply (moment and
PDF equations); the model is an explicit hypothesis.

## Main results

* `slm_timescale` — Eqs. (12.28), (12.30)–(12.31): with the isotropic drift `Gᵢⱼ = −δᵢⱼ/T_L`,
  `T_L⁻¹ = (½ + ¾C₀)ε/k`.
* `glm_rotta` — Eqs. (12.59)–(12.62): the simplified Langevin model implies Rotta's model with
  `C_R = 1 + (3/2)C₀`.
* `gaussVar` — the Gaussian density with variance `S`.
* `gaussVar_x` — the first and second `x`-derivatives of the Gaussian.
* `gaussVar_t` — the time derivative of the Gaussian whose variance grows as `dS/dt = 2Γ`.
* `gaussVar_diffusion` — Eqs. (12.29), (12.40)–(12.41), (12.157), (12.163): the Gaussian with
  variance `σ²(t)` solves `∂φ/∂t = Γ ∂²φ/∂x²` whenever `dσ²/dt = 2Γ`.
* `charfun_diffusion` — Eqs. (12.37)–(12.39): `Ψ(s, t) = Ψ(s, 0)exp(−Ds²t)` solves
  `∂Ψ/∂t = −Ds²Ψ`.
* `charfun_drift` — Eqs. (12.42)–(12.43): `Ψ(s, t) = Ψ₀(se^{−t/T})` solves
  `∂Ψ/∂t + (s/T)∂Ψ/∂s = 0`.
* `charfun_ou` — Exercise 12.11, Eqs. (12.46)–(12.48): the characteristic function of the
  standardized OU process.
* `langevin_timescale` — Eqs. (12.94), (12.98)–(12.99): `T_L⁻¹ = (3/4)C₀ε/k`.
* `langevin_variance` — Eq. (12.103): the variance of the Langevin velocity relaxes to `σ²`.
* `langevin_autocovariance` — Eqs. (12.104)–(12.105): the stationary autocovariance
  `R(s) = σ²e^{−s/T_L}` satisfies `dR/ds = −R/T_L` (likewise the decay of Eq. (12.33)).
* `langevin_stationary` — Eq. (12.107): the stationary characteristic function
  `Ψ = exp(−½s²σ²)` of the Langevin process.
* `drift_variance` — Eqs. (12.32)–(12.34): under pure drift the variance decays as
  `σ² = σ₀²e^{−2t/T_L}`.
* `langevin_dispersion` — Eqs. (12.151), (12.159): Taylor's formula with the Langevin
  autocorrelation, `σ_X² = 2⟨u²⟩T_L[t − T_L(1 − e^{−t/T_L})]`.
* `langevin_diffusivity` — Eqs. (12.157)–(12.158): the effective diffusivity of the Langevin
  model.
* `frequency_equation` — Eqs. (12.183)–(12.184): in homogeneous turbulence the `k–ε` equations
  imply `dω/dt = −ω²S_ω`.
* `lognormal_frequency_mean` — Exercise 12.32, Eqs. (12.185)–(12.186): for the log-normal
  frequency, `⟨χ*⟩ = −½σ²`.
* `kernel_moments` — Eqs. (12.230)–(12.231) and Exercise 12.41, Eqs. (12.242), (12.244)–(12.247),
  for `D = 1`: the moments of the kernel `K(r, h) = h⁻¹(1 − |r|/h)`.
* `kernel_bandwidth` — Eqs. (12.259)–(12.260): the mean-square error of a kernel estimate is
  stationary in the bandwidth at `h = (DC_s/(4NC_b))^{1/(D+4)}`.
* `wall_reflection` — Eqs. (12.261)–(12.265), (12.268)–(12.270): the wall statistics of incident
  and reflected particles.
* `particle_diffusion_consistency` — Exercise 12.56, Eqs. (12.339)–(12.341): the
  particle-position diffusion with `a = U + ∇Γ_T`, `b² = 2Γ_T` keeps a uniform particle density.
* `iem_ensemble` — Eqs. (12.326), (12.335): the IEM model conserves the mean and makes the
  variance decay exponentially.
* `iem_solution` — under IEM each particle relaxes exponentially to the conserved mean, and the
  shape of the PDF is preserved.
-/

noncomputable section

namespace PopeTF.Ch12

open Real MeasureTheory

/-! ### The generalized Langevin model -/

/-- Eqs. (12.28), (12.30)–(12.31): with the isotropic drift `Gᵢⱼ = −δᵢⱼ/T_L`, the constraint
`(1 + (3/2)C₀)ε + Gᵢⱼ⟨uᵢuⱼ⟩ = 0` (with `⟨uᵢuᵢ⟩ = 2k`) gives `T_L⁻¹ = (½ + ¾C₀)ε/k`. -/
theorem slm_timescale (C0 ε q TL : ℝ) (hq : q ≠ 0)
    (h : (1 + 3 / 2 * C0) * ε + -(1 / TL) * (2 * q) = 0) :
    1 / TL = (1 / 2 + 3 / 4 * C0) * ε / q := by
  rw [eq_div_iff hq]
  linarith

/-- Eqs. (12.59)–(12.62): the pressure–rate-of-strain model implied by the GLM is
`Rᵢⱼ = Gᵢₖ⟨uⱼuₖ⟩ + Gⱼₖ⟨uᵢuₖ⟩ + (C₀ + ⅔)εδᵢⱼ`; for the SLM (`Gᵢⱼ = −(½ + ¾C₀)(ε/k)δᵢⱼ`) this
is Rotta's model `−C_R(ε/k)(⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ)` with `C_R = 1 + (3/2)C₀` (here `Rij = ⟨uᵢuⱼ⟩`,
`d = δᵢⱼ`). -/
theorem glm_rotta (C0 ε q Rij d : ℝ) (hq : q ≠ 0) :
    2 * (-((1 / 2 + 3 / 4 * C0) * ε / q)) * Rij + (C0 + 2 / 3) * ε * d
      = -(1 + 3 / 2 * C0) * (ε / q) * (Rij - 2 / 3 * q * d) := by
  field_ring

/-! ### Diffusion in sample space -/

/-- The Gaussian density with variance `S`. -/
noncomputable def gaussVar (S x : ℝ) : ℝ :=
  (2 * π) ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * S))

/-- The first and second `x`-derivatives of the Gaussian:
`∂φ/∂x = −(x/S)φ` and `∂²φ/∂x² = (x²/S² − 1/S)φ`. -/
theorem gaussVar_x (S x : ℝ) (hS : 0 < S) :
    HasDerivAt (fun x => gaussVar S x) (-(x / S) * gaussVar S x) x ∧
      HasDerivAt (fun x => -(x / S) * gaussVar S x) ((x ^ 2 / S ^ 2 - 1 / S) * gaussVar S x) x := by
  have hS0 := hS.ne'
  have h1 : HasDerivAt (fun x => gaussVar S x) (-(x / S) * gaussVar S x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).neg.div_const (2 * S)).exp).const_mul
      ((2 * π) ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ)))
    refine h.congr_deriv ?_
    simp only [gaussVar]
    field_ring
  refine ⟨h1, ?_⟩
  have h := (((hasDerivAt_id' x).div_const S).neg).mul h1
  refine h.congr_deriv ?_
  field_ring

/-- The time derivative of the Gaussian whose variance `S(t)` grows as `dS/dt = 2Γ`:
`∂φ/∂t = Γ(x²/S² − 1/S)φ`. -/
theorem gaussVar_t (S : ℝ → ℝ) (Γ x t : ℝ) (hS : 0 < S t) (hS' : HasDerivAt S (2 * Γ) t) :
    HasDerivAt (fun t => gaussVar (S t) x)
      (Γ * ((x ^ 2 / S t ^ 2 - 1 / S t) * gaussVar (S t) x)) t := by
  have hS0 := hS.ne'
  have hA := hS'.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hS0)
  have hE := ((hasDerivAt_const t (-(x ^ 2))).div (hS'.const_mul 2)
    (mul_ne_zero two_ne_zero hS0)).exp
  have h := (hA.const_mul ((2 * π) ^ (-(1 / 2 : ℝ)))).mul hE
  refine h.congr_deriv ?_
  simp only [gaussVar]
  rw [Real.rpow_sub hS, Real.rpow_one]
  field_ring

/-- Eqs. (12.29), (12.40)–(12.41), (12.157), (12.163): the Gaussian with variance `S(t)`
satisfies the diffusion equation `∂φ/∂t = Γ ∂²φ/∂x²` when `dS/dt = 2Γ` — in particular
`S = 2Dt` for constant diffusivity `D` in velocity space (12.29), and `S = σ_X²(t)` with
`Γ_T = ½dσ_X²/dt` for turbulent dispersion (12.157), (12.163). -/
theorem gaussVar_diffusion (S : ℝ → ℝ) (Γ x t : ℝ) (hS : 0 < S t)
    (hS' : HasDerivAt S (2 * Γ) t) :
    ∃ φt φxx : ℝ, HasDerivAt (fun t => gaussVar (S t) x) φt t ∧
      HasDerivAt (fun y => -(y / S t) * gaussVar (S t) y) φxx x ∧ φt = Γ * φxx := by
  exact ⟨_, _, gaussVar_t S Γ x t hS hS', (gaussVar_x (S t) x hS).2, rfl⟩

/-- Eqs. (12.37)–(12.39): `Ψ(s, t) = Ψ(s, 0)exp(−Ds²t)` solves `∂Ψ/∂t = −Ds²Ψ`. -/
theorem charfun_diffusion (Ψ0 D s t : ℝ) :
    HasDerivAt (fun t => Ψ0 * Real.exp (-(D * s ^ 2) * t))
      (-(D * s ^ 2) * (Ψ0 * Real.exp (-(D * s ^ 2) * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-(D * s ^ 2))).exp).const_mul Ψ0
  refine h.congr_deriv ?_
  ring

/-- Eqs. (12.42)–(12.43): `Ψ(s, t) = Ψ₀(se^{−t/T})` solves `∂Ψ/∂t + (s/T)∂Ψ/∂s = 0` (for each of
the real and imaginary parts). -/
theorem charfun_drift (Ψ0 Ψ0' : ℝ → ℝ) (hΨ : ∀ z, HasDerivAt Ψ0 (Ψ0' z) z) (T s t : ℝ)
    (hT : T ≠ 0) :
    ∃ dt ds : ℝ, HasDerivAt (fun t => Ψ0 (s * Real.exp (-t / T))) dt t ∧
      HasDerivAt (fun s => Ψ0 (s * Real.exp (-t / T))) ds s ∧ dt + s / T * ds = 0 := by
  have hin_t : HasDerivAt (fun t => s * Real.exp (-t / T))
      (s * (Real.exp (-t / T) * (-1 / T))) t :=
    (((hasDerivAt_id' t).neg.div_const T).exp).const_mul s
  have hin_s : HasDerivAt (fun s => s * Real.exp (-t / T)) (1 * Real.exp (-t / T)) s :=
    (hasDerivAt_id' s).mul_const _
  refine ⟨_, _, (hΨ _).comp t hin_t, (hΨ _).comp s hin_s, ?_⟩
  field_ring

/-- Exercise 12.11, Eqs. (12.46)–(12.48): for the standardized OU process,
`Ψ(s, t) = Ψ₀(se^{−t})exp[−½s²(1 − e^{−2t})]` solves `∂Ψ/∂t = −s∂Ψ/∂s − s²Ψ`. -/
theorem charfun_ou (Ψ0 Ψ0' : ℝ → ℝ) (hΨ : ∀ z, HasDerivAt Ψ0 (Ψ0' z) z) (s t : ℝ) :
    ∃ dt ds : ℝ,
      HasDerivAt (fun t => Ψ0 (s * Real.exp (-t))
        * Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2)) dt t ∧
      HasDerivAt (fun s => Ψ0 (s * Real.exp (-t))
        * Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2)) ds s ∧
      dt = -s * ds - s ^ 2 * (Ψ0 (s * Real.exp (-t))
        * Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2)) := by
  have hin_t : HasDerivAt (fun t => s * Real.exp (-t)) (s * (Real.exp (-t) * (-1))) t :=
    ((hasDerivAt_id' t).neg.exp).const_mul s
  have hF_t : HasDerivAt (fun t => Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2))
      (Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2)
        * (-(s ^ 2 * (0 - Real.exp (-(2 * t)) * (-(2 * 1)))) / 2)) t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id' t).const_mul 2).neg.exp)).const_mul (s ^ 2)).neg.div_const 2).exp
  have hin_s : HasDerivAt (fun s => s * Real.exp (-t)) (1 * Real.exp (-t)) s :=
    (hasDerivAt_id' s).mul_const _
  have hF_s : HasDerivAt (fun s => Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2))
      (Real.exp (-(s ^ 2 * (1 - Real.exp (-(2 * t)))) / 2)
        * (-(↑2 * s ^ (2 - 1) * 1 * (1 - Real.exp (-(2 * t)))) / 2)) s :=
    ((((hasDerivAt_id' s).pow 2).mul_const (1 - Real.exp (-(2 * t)))).neg.div_const 2).exp
  refine ⟨_, _, ((hΨ _).comp t hin_t).mul hF_t, ((hΨ _).comp s hin_s).mul hF_s, ?_⟩
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat, Function.comp_apply]
  ring

/-! ### The Langevin equation -/

/-- Eqs. (12.94), (12.98)–(12.99): with `σ² = ⅔k` and `2σ²/T_L = C₀ε`,
`T_L⁻¹ = (3/4)C₀ε/k`. -/
theorem langevin_timescale (C0 ε q TL : ℝ) (hq : q ≠ 0) (hT : TL ≠ 0)
    (h : 2 * (2 / 3 * q) / TL = C0 * ε) : 1 / TL = 3 / 4 * C0 * ε / q := by
  rw [eq_div_iff hq]
  have h' : q / TL = 3 / 4 * (C0 * ε) := by
    rw [← h]
    field_ring
  rw [show 1 / TL * q = q / TL by field_ring, h']
  ring

/-- Eq. (12.103): the variance of the Langevin velocity relaxes to `σ²`:
`⟨u*²⟩ = σ² + (⟨u*²⟩₀ − σ²)e^{−2t/T_L}` solves `d⟨u*²⟩/dt = (2/T_L)(σ² − ⟨u*²⟩)`. -/
theorem langevin_variance (σ2 v0 TL t : ℝ) :
    HasDerivAt (fun t => σ2 + (v0 - σ2) * Real.exp (-(2 * t) / TL))
      (2 / TL * (σ2 - (σ2 + (v0 - σ2) * Real.exp (-(2 * t) / TL)))) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).neg.div_const TL).exp.const_mul (v0 - σ2)).const_add σ2
  refine h.congr_deriv ?_
  field_ring

/-- Eqs. (12.104)–(12.105): the stationary autocovariance `R(s) = σ²e^{−s/T_L}` satisfies
`dR/ds = −R/T_L`; likewise Eq. (12.33): `σ(t)² = σ₀²e^{−2t/T_L}` decays at rate `2/T_L`. -/
theorem langevin_autocovariance (σ2 TL s : ℝ) (hT : TL ≠ 0) :
    HasDerivAt (fun s => σ2 * Real.exp (-s / TL)) (-(σ2 * Real.exp (-s / TL)) / TL) s := by
  have h := ((hasDerivAt_id' s).neg.div_const TL).exp.const_mul σ2
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (12.107): the stationary characteristic function `Ψ = exp(−½s²σ²)` of the Langevin
process satisfies `−(s/T_L)∂Ψ/∂s − (s²σ²/T_L)Ψ = 0`. -/
theorem langevin_stationary (σ2 TL s : ℝ) (hT : TL ≠ 0) :
    HasDerivAt (fun s => Real.exp (-(1 / 2) * s ^ 2 * σ2))
      (-(s * σ2) * Real.exp (-(1 / 2) * s ^ 2 * σ2)) s ∧
      -(s / TL) * (-(s * σ2) * Real.exp (-(1 / 2) * s ^ 2 * σ2))
        - s ^ 2 * σ2 / TL * Real.exp (-(1 / 2) * s ^ 2 * σ2) = 0 := by
  constructor
  · have h := ((((hasDerivAt_id' s).pow 2).const_mul (-(1 / 2))).mul_const σ2).exp
    refine h.congr_deriv ?_
    field_ring
  · field_ring

/-- Eqs. (12.32)–(12.34): under pure drift, `∂g/∂t = (1/T_L)∂(gv)/∂v`, the variance decays as
`σ² = σ₀²e^{−2t/T_L}`, i.e. `dσ²/dt = −2σ²/T_L`. -/
theorem drift_variance (σ0 TL t : ℝ) :
    HasDerivAt (fun t => σ0 ^ 2 * Real.exp (-(2 * t) / TL))
      (-(2 / TL) * (σ0 ^ 2 * Real.exp (-(2 * t) / TL))) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).neg.div_const TL).exp).const_mul (σ0 ^ 2)
  refine h.congr_deriv ?_
  field_ring

/-! ### Turbulent dispersion -/

/-- Eqs. (12.151), (12.159): with the Langevin autocorrelation `ρ(s) = e^{−s/T_L}`, Taylor's
formula `σ_X² = 2⟨u²⟩∫₀ᵗ(t − s)ρ(s)ds` gives `σ_X² = 2⟨u²⟩T_L[t − T_L(1 − e^{−t/T_L})]`. -/
theorem langevin_dispersion (u2 T t : ℝ) (hT : T ≠ 0) :
    2 * u2 * (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-s / T))
      = 2 * u2 * T * (t - T * (1 - Real.exp (-t / T))) := by
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (-s / T)) (Real.exp (-s / T) * (-1 / T)) s :=
    fun s => ((hasDerivAt_id' s).neg.div_const T).exp
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun s => -T * ((t - s) * Real.exp (-s / T)) + T ^ 2 * Real.exp (-s / T))
      ((t - s) * Real.exp (-s / T)) s := by
    intro s _
    have h := ((((hasDerivAt_const s t).sub (hasDerivAt_id' s)).mul (hE s)).const_mul (-T)).add
      ((hE s).const_mul (T ^ 2))
    refine h.congr_deriv ?_
    field_ring
  have hc : Continuous fun s => (t - s) * Real.exp (-s / T) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [sub_self, zero_mul, neg_zero, zero_div, Real.exp_zero, sub_zero]
  ring

/-- Eqs. (12.157)–(12.158): the effective diffusivity `Γ_T(t) = ½dσ_X²/dt` for the Langevin
model is `⟨u²⟩T_L(1 − e^{−t/T_L}) = ⟨u²⟩∫₀ᵗρ(s)ds`. -/
theorem langevin_diffusivity (u2 T t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t => 2 * u2 * T * (t - T * (1 - Real.exp (-t / T))))
      (2 * (u2 * T * (1 - Real.exp (-t / T)))) t ∧
      u2 * (∫ s in (0 : ℝ)..t, Real.exp (-s / T)) = u2 * T * (1 - Real.exp (-t / T)) := by
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (-s / T)) (Real.exp (-s / T) * (-1 / T)) s :=
    fun s => ((hasDerivAt_id' s).neg.div_const T).exp
  constructor
  · have h := (((hasDerivAt_id' t).sub (((hasDerivAt_const t (1 : ℝ)).sub (hE t)).const_mul T)).const_mul
      (2 * u2 * T))
    refine h.congr_deriv ?_
    field_ring
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s => -T * Real.exp (-s / T))
        (Real.exp (-s / T)) s := by
      intro s _
      refine ((hE s).const_mul (-T)).congr_deriv ?_
      field_ring
    have hc : Continuous fun s => Real.exp (-s / T) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp only [neg_zero, zero_div, Real.exp_zero]
    ring

/-! ### The turbulence frequency -/

/-- Eqs. (12.183)–(12.184): for homogeneous turbulence the `k–ε` equations imply for
`ω = ε/k`: `dω/dt = −ω²S_ω` with `S_ω = −C_{ω1}P/ε + C_{ω2}`, `C_{ω1} = Cε1 − 1`,
`C_{ω2} = Cε2 − 1`. -/
theorem frequency_equation (k e : ℝ → ℝ) (P Ce1 Ce2 t : ℝ) (hk : 0 < k t) (he : 0 < e t)
    (hk' : HasDerivAt k (P - e t) t)
    (he' : HasDerivAt e (Ce1 * P * e t / k t - Ce2 * e t ^ 2 / k t) t) :
    HasDerivAt (fun t => e t / k t)
      (-(e t / k t) ^ 2 * (-(Ce1 - 1) * (P / e t) + (Ce2 - 1))) t := by
  have hk0 := hk.ne'
  have he0 := he.ne'
  have h := he'.div hk' hk0
  refine h.congr_deriv ?_
  field_ring

/-- Exercise 12.32, Eqs. (12.185)–(12.186): if `χ* = ln(ω*/⟨ω*⟩)` is Gaussian with mean `μ` and
variance `σ²`, the normalization `⟨e^{χ*}⟩ = 1` forces `⟨χ*⟩ = μ = −½σ²` (using the
moment-generating function of Eq. (3.52)). -/
theorem lognormal_frequency_mean (μ σ : ℝ) (hσ : 0 < σ)
    (h : ∫ x, Real.exp (1 * x) * (Real.exp (-(1 / 2) * (x - μ) ^ 2 / σ ^ 2)
      / Real.sqrt (2 * π * σ ^ 2)) = 1) :
    μ = -(1 / 2) * σ ^ 2 := by
  rw [PopeTF.Ch03.gauss_mgf μ σ 1 hσ, Real.exp_eq_one_iff] at h
  linarith

/-! ### Kernel estimation -/

/-- Eqs. (12.230)–(12.231) and Exercise 12.41, Eqs. (12.242), (12.244)–(12.247), for `D = 1`: the
kernel `K(r, h) = h⁻¹(1 − |r|/h)` (`|r| ≤ h`) is normalized (`α₁ = 1`), has second moment
`β₁h² = h²/6`, and `∫K² dr = γ₁/h` with `γ₁ = 2/3` (each integral over `[−h, h]` is twice that
over `[0, h]`, the kernel being even; its first moment vanishes by symmetry). -/
theorem kernel_moments (h : ℝ) (hh : 0 < h) :
    2 * (∫ r in (0 : ℝ)..h, 1 / h * (1 - r / h)) = 1 ∧
      2 * (∫ r in (0 : ℝ)..h, r ^ 2 * (1 / h * (1 - r / h))) = 1 / 6 * h ^ 2 ∧
      2 * (∫ r in (0 : ℝ)..h, (1 / h * (1 - r / h)) ^ 2) = 2 / 3 / h := by
  have hh0 := hh.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ r ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun r => 1 / h * (r - r ^ 2 / (2 * h))) (1 / h * (1 - r / h)) r := by
      intro r _
      refine (((hasDerivAt_id' r).sub (((hasDerivAt_id' r).pow 2).div_const (2 * h))).const_mul
        (1 / h)).congr_deriv ?_
      field_ring
    have hc : Continuous fun r : ℝ => 1 / h * (1 - r / h) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_ring
  · have hd : ∀ r ∈ Set.uIcc (0 : ℝ) h, HasDerivAt
        (fun r => 1 / h * (r ^ 3 / 3 - r ^ 4 / (4 * h))) (r ^ 2 * (1 / h * (1 - r / h))) r := by
      intro r _
      refine (((((hasDerivAt_id' r).pow 3).div_const 3).sub
        (((hasDerivAt_id' r).pow 4).div_const (4 * h))).const_mul (1 / h)).congr_deriv ?_
      field_ring
    have hc : Continuous fun r : ℝ => r ^ 2 * (1 / h * (1 - r / h)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_ring
  · have hd : ∀ r ∈ Set.uIcc (0 : ℝ) h, HasDerivAt
        (fun r => 1 / h ^ 2 * (r - r ^ 2 / h + r ^ 3 / (3 * h ^ 2)))
        ((1 / h * (1 - r / h)) ^ 2) r := by
      intro r _
      refine ((((hasDerivAt_id' r).sub (((hasDerivAt_id' r).pow 2).div_const h)).add
        (((hasDerivAt_id' r).pow 3).div_const (3 * h ^ 2))).const_mul (1 / h ^ 2)).congr_deriv ?_
      field_ring
    have hc : Continuous fun r : ℝ => (1 / h * (1 - r / h)) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_ring

/-- Eqs. (12.259)–(12.260): the mean-square error `ε² = C_b h⁴ + C_s/(N h^D)` of a kernel
estimate is stationary in the bandwidth `h` where `h^D h⁴ = DC_s/(4NC_b)`, i.e.
`h = (DC_s/(4NC_b))^{1/(D+4)}`. -/
theorem kernel_bandwidth (Cb Cs N D h : ℝ) (hh : 0 < h) (hN : N ≠ 0) (hC : Cb ≠ 0) :
    HasDerivAt (fun h => Cb * h ^ 4 + Cs / N * h ^ (-D))
      (4 * Cb * h ^ 3 - D * Cs / N * h ^ (-D) / h) h ∧
      (h ^ D * h ^ 4 = D * Cs / (4 * N * Cb) → 4 * Cb * h ^ 3 - D * Cs / N * h ^ (-D) / h = 0) := by
  have hh0 := hh.ne'
  constructor
  · have h1 := ((hasDerivAt_id' h).pow 4).const_mul Cb
    have h2 := (Real.hasDerivAt_rpow_const (p := -D) (Or.inl hh0)).const_mul (Cs / N)
    refine (h1.add h2).congr_deriv ?_
    rw [Real.rpow_sub hh, Real.rpow_one]
    field_ring
  · intro hopt
    have hA : h ^ D ≠ 0 := (Real.rpow_pos_of_pos hh D).ne'
    have hDC : D * Cs / N = 4 * Cb * (h ^ D * h ^ 4) := by
      rw [hopt]
      field_ring
    rw [hDC, Real.rpow_neg hh.le]
    field_ring

/-- Eqs. (12.261)–(12.265), (12.268)–(12.270): with the reflection
`V_R = (V₁ + αV₂, −V₂, V₃)` of incident particles, the wall statistics (equal weights for
incident and reflected particles) are `⟨v⟩_p = 0`, `⟨v²⟩_p = ⟨V_I²⟩` and `⟨uv⟩_p = −½α⟨v²⟩_p`;
here `a = ⟨U_IV_I⟩`, `b = ⟨V_I²⟩`. -/
theorem wall_reflection (mV a b α : ℝ) :
    1 / 2 * (mV + -mV) = 0 ∧ 1 / 2 * (b + (-1) ^ 2 * b) = b ∧
      1 / 2 * (a + (-a - α * b)) = -(1 / 2) * α * b := by
  refine ⟨by ring, by ring, by ring⟩

/-! ### Particle methods and mixing models -/

section Consistency

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Exercise 12.56, Eqs. (12.339)–(12.341): the particle-position diffusion
`dX* = a dt + b dW` keeps a uniform particle density iff `∇ · a = ½∇²b²`; this holds for
`a = U + ∇Γ_T`, `b² = 2Γ_T` with solenoidal `U`. -/
theorem particle_diffusion_consistency (U : Fin 3 → F) (Γ : F) (hU : K.div U = 0) :
    K.div (fun i => U i + K.dx i Γ) = cst (1 / 2) * K.lap (cst 2 * Γ) := by
  have h2 : (cst (1 / 2) : F) * cst 2 = 1 := by
    rw [← cst_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, cst_one]
  field_expand at hU ⊢
  linear_combination hU
    - (K.dx 0 (K.dx 0 Γ) + K.dx 1 (K.dx 1 Γ) + K.dx 2 (K.dx 2 Γ)) * h2

end Consistency

/-- Eqs. (12.326), (12.335): the IEM mixing model `dφₙ/dt = −c(φₙ − ⟨φ⟩)` (with
`c = ½C_φε/k`) applied to an ensemble of `N` particles conserves the mean and makes the
variance decay as `d⟨φ'²⟩/dt = −2c⟨φ'²⟩` (i.e. `−C_φ(ε/k)⟨φ'²⟩`: Eq. (12.335) for a homogeneous,
non-reacting scalar). -/
theorem iem_ensemble {N : ℕ} (hN : 0 < N) (φ : Fin N → ℝ → ℝ) (c t : ℝ)
    (hφ : ∀ n, HasDerivAt (φ n) (-c * (φ n t - (∑ m, φ m t) / N)) t) :
    HasDerivAt (fun t => ∑ n, φ n t) 0 t ∧
      HasDerivAt (fun t => ∑ n, (φ n t - (∑ m, φ m t) / N) ^ 2)
        (-2 * c * ∑ n, (φ n t - (∑ m, φ m t) / N) ^ 2) t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : HasDerivAt (fun t => ∑ n, φ n t) (∑ n, -c * (φ n t - (∑ m, φ m t) / N)) t :=
    HasDerivAt.sum (fun n _ => hφ n)
  have hzero : ∑ n, -c * (φ n t - (∑ m, φ m t) / N) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_ring
  have hS0 : HasDerivAt (fun t => ∑ n, φ n t) 0 t := hS.congr_deriv hzero
  refine ⟨hS0, ?_⟩
  have hbar : HasDerivAt (fun t => (∑ m, φ m t) / N) 0 t :=
    (hS0.div_const (N : ℝ)).congr_deriv (zero_div _)
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t => (φ n t - (∑ m, φ m t) / N) ^ 2)
        (-2 * c * (φ n t - (∑ m, φ m t) / N) ^ 2) t := by
    intro n _
    refine (((hφ n).sub hbar).pow 2).congr_deriv ?_
    field_ring
  refine (HasDerivAt.sum hterm).congr_deriv ?_
  rw [Finset.mul_sum]

/-- Under IEM each particle relaxes exponentially to the (conserved) mean:
`φ(t) = ⟨φ⟩ + (φ(0) − ⟨φ⟩)e^{−ct}` — the shape of the PDF is preserved. -/
theorem iem_solution (m φ0 c t : ℝ) :
    HasDerivAt (fun t => m + (φ0 - m) * Real.exp (-(c * t)))
      (-c * ((m + (φ0 - m) * Real.exp (-(c * t))) - m)) t := by
  have h := ((((hasDerivAt_id' t).const_mul c).neg.exp).const_mul (φ0 - m)).const_add m
  refine h.congr_deriv ?_
  ring

end PopeTF.Ch12
