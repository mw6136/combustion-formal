import PopeTF.Ch12.Composition
import PopeTF.Ch12.Lagrangian
import PopeTF.Ch06.Shells
import PopeTF.Ch03.Distributions

/-!
# PDF methods: remaining relations (Pope, Chapter 12)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

PDF transport equations are stated in the phase-space calculi of `PopeTF.Ch12.PhaseSpace` and
`PopeTF.Ch12.Composition`; stochastic models enter through their drift and diffusion
coefficients (or their Euler–Maruyama steps); expectations over an ensemble are integrals
against a probability measure.

## Main results

* `IsVelocityPdf` — Eq. (12.1): a realizable velocity PDF is nonnegative and normalized.
* `pdfMean_one` — Eqs. (12.1)–(12.2): the mean of the constant `Q = 1` is one.
* `IsFluctPdfEq` — Eqs. (12.19)–(12.21): the transport equation of the PDF `g(v; x, t)` of the
  velocity fluctuation.
* `IsHomFluctPdfEq` — Eq. (12.22): the fluctuation-PDF equation for homogeneous turbulence.
* `fluct_pdf_homogeneous` — Eqs. (12.19)–(12.22): in homogeneous turbulence the fluctuation-PDF
  equation reduces to Eq. (12.22).
* `hom_fluct_reynolds` — Exercise 12.8: for homogeneous turbulence, Eq. (12.22) gives the
  Reynolds-stress equation.
* `glmDrift` — Eqs. (12.74), (12.110): the drift of the generalized Langevin model, including
  the mean pressure gradient.
* `IsGLMPdfEq` — Eq. (12.26): the generalized Langevin model equation for the velocity PDF.
* `glm_pdf_eq_iff_fp` — Eqs. (12.26), (12.115), (12.117): the generalized Langevin PDF equation
  is the Fokker–Planck equation (Eq. (J.56)) of the particle model.
* `glm_zero_diffusion` — Eqs. (12.74)–(12.75): with zero diffusion (`C₀ = 0`), Eq. (12.26) is
  the PDF equation of the deterministic model (12.74).
* `IsLinearForceModel` — Eq. (12.74): the deterministic model for the fluid-particle velocity.
* `eulerian_from_lagrangian` — Eqs. (12.115)–(12.117): the Eulerian PDF `f* = ∫ f*_L dY` obeys
  the Fokker–Planck equation of the particle model.
* `zDrift` — Exercises 12.22 and 12.50, Eqs. (12.118) and (12.281): the drift of
  `Z* = (X*, U*)`.
* `zDiffusion` — Eq. (12.281): the diffusion matrix of `Z*` for the model with molecular
  transport.
* `zDiffusion_coeff` — Eq. (12.281): the blocks of the diffusion coefficient `B̂ = BBᵀ`.
* `glm_zDiffusion` — Exercise 12.22, Eq. (12.118): for the generalized Langevin model only the
  velocity block `C₀εI` of the diffusion coefficient remains.
* `glm_charfun_solution` — Exercise 12.12, Eqs. (12.51)–(12.56) in one dimension: the
  characteristic function `Ψ(s, t) = Ψ(B⁻¹s, 0)e^{−Cs²/2}` of the generalized Langevin model in
  homogeneous turbulence.
* `glm_charfun_normal` — Exercise 12.12: a joint-normal PDF remains joint normal.
* `langevinDrift` — Eq. (12.89): the drift coefficient `−U*/T_L` of the Langevin equation.
* `langevinDiffusion` — Eq. (12.89): the diffusion coefficient `(2σ²/T_L)^{1/2}` of the Langevin
  equation.
* `langevin_fp_coeffs` — Eqs. (12.89), (12.91): the coefficients of the Fokker–Planck equation
  of the Langevin equation.
* `langevin_stationary_gaussian` — Eq. (12.91): the Gaussian `N(0, σ²)` is the stationary
  solution.
* `langevin_charfun_step` — Exercise 12.21, Eq. (12.106): the characteristic function over one
  step of the discretized Langevin equation (12.90).
* `IsParticleStep` — Eqs. (12.108), (12.212)–(12.213): the particle position and velocity over
  a time step (Euler–Maruyama form).
* `glmSpecificForce` — Exercise 12.24, Eq. (12.123): the model of the fluctuating
  pressure-gradient and viscous terms implied by the generalized Langevin model.
* `fluct_following_particle` — Exercise 12.25, Eqs. (12.124)–(12.125): the increment of the
  velocity fluctuation `u*` following a particle.
* `glm_fluct_drift` — Exercise 12.25, Eq. (12.126): the drift of `u*` in homogeneous
  turbulence.
* `glm_fluct_stress` — Exercise 12.25: the mean rate of change of `⟨u*ᵢu*ₗ⟩` from Itô's product
  rule, which is Eq. (12.57).
* `dispersionX` — Eq. (12.145): the displacement of the fluid particle from the source.
* `dispersion_mean` — Eq. (12.146): if the Lagrangian velocity has zero mean, so does the
  displacement.
* `dispersion_covariance` — Eq. (12.147): the displacement covariance is the double time
  integral of the two-time Lagrangian velocity correlation.
* `dispersion_isotropic` — Eqs. (12.148)–(12.149): in stationary isotropic turbulence the
  displacement covariance is isotropic.
* `VFCalculus` — a phase-space calculus for the joint PDF of velocity and turbulence frequency.
* `IsVelFreqPdfEq` — Eq. (12.196): the model equation for the velocity–frequency joint PDF.
* `VFCalculus.velocity_marginal` — Eq. (12.196): the velocity marginal obeys the generalized
  Langevin PDF equation (12.26).
* `VFCalculus.frequency_marginal` — Eq. (12.196): the frequency marginal obeys the
  Fokker–Planck equation of the frequency model (12.194).
* `gamma_tail_moment` — Exercise 12.36, Eq. (12.201): the tail moments of the gamma
  distribution (12.192).
* `gamma_freq_moment` — Exercise 12.35, Eq. (12.200): the moments
  `⟨ωⁿ⟩/⟨ω⟩ⁿ = Γ(n + α)/(αⁿΓ(α))` of the gamma distribution.
* `gamma_freq_norm` — Exercise 12.34, Eq. (12.199): the gamma distribution is normalized.
* `two_particle_correlation` — Eq. (12.209): for statistically independent particles the
  two-particle correlation factorizes.
* `kernel_estimate_mean` — Exercise 12.43, Eq. (12.249): the expectation of the numerator of the
  kernel estimate (12.233).
* `taylor2Vec` — the second-order Taylor polynomial of `⟨Q|x − r⟩` about `x`.
* `kernel_bias` — Exercise 12.43, Eq. (12.250): `∫ K(r)⟨Q|x − r⟩ dr` in terms of the kernel
  moments, up to a third-moment remainder.
* `kernel_bias_isotropic` — Exercise 12.43, Eq. (12.251): for a normalized isotropic kernel the
  bias is `½β_Dh²∇²⟨Q|x⟩`, up to the third-moment remainder.
* `reflected_velocity_mean` — Exercise 12.46, Eq. (12.271): the mean velocity of the reflected
  particles, `(2v²/π)^{1/2}`.
* `IsEllipticRelaxation` — Eq. (12.283): the elliptic-relaxation model of Dreeben and Pope.
* `elliptic_relaxation_local` — Eqs. (12.283)–(12.284): where the elliptic term is negligible
  the model reduces to the local model.
* `wall_frequency` — Eq. (12.288): the turbulence frequency at the wall,
  `ω₀ = C_T⁻¹∂(2k)^{1/2}/∂y` (with Pope's correction `(2k)^{1/2}`).
* `wallJointMeasure` — Eq. (12.289): the wall boundary condition for the velocity–frequency
  joint PDF.
* `wall_joint_mean` — Eq. (12.289): at the wall, means are means over the frequency alone.
* `reynolds_from_modes` — Eq. (12.299) in one dimension: the Reynolds stress is the sum over
  modes of the products of the Fourier coefficients.
* `vspG` — Eq. (12.307): the coefficient `G*ᵢⱼ` of the velocity–wavevector model.
* `vspDrift` — Eq. (12.306): the drift of the velocity–wavevector model.
* `vsp_energy` — Eqs. (12.300), (12.306)–(12.307): the rapid-pressure part of `G*` does no work,
  and the return-to-isotropy term does not change the kinetic energy.
* `IsWavevectorStep` — Eq. (12.308): a general diffusion process for the wavevector over a time
  step.
* `scalar_flux_equation` — Exercise 12.58, Eqs. (12.356)–(12.357): the model scalar-flux
  equation.
* `PhaseCalculus.pdf_eq_mean_pressure` — Eqs. (H.13)–(H.16) and (12.9): the general PDF
  equation, with the mean pressure gradient taken out of the conditional acceleration.
* `cond_mean_nonrandom` — Eqs. (H.15)–(H.16): a non-random quantity is unaffected by
  conditioning.
-/

noncomputable section

namespace PopeTF.Ch12

open Real MeasureTheory Filter Topology
open PopeTF.Ch03.Expectation (k)

/-! ### The Eulerian PDF -/

/-- Eq. (12.1): a realizable velocity PDF is nonnegative and normalized, `∫ f(V) dV = 1`. -/
def IsVelocityPdf (f : Vec → ℝ) : Prop := (∀ V, 0 ≤ f V) ∧ ∫ V, f V = 1

/-- Eqs. (12.1)–(12.2): the mean of the constant `Q = 1` is one. -/
theorem pdfMean_one {f : Vec → ℝ} (h : IsVelocityPdf f) : pdfMean f (fun _ => 1) = 1 := by
  simp only [pdfMean, one_mul]
  exact h.2

namespace PhaseCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (P : PhaseCalculus F)

/-! ### The PDF of the velocity fluctuation -/

/-- Eqs. (12.19)–(12.21), first form: the transport equation of the PDF `g(v; x, t)` of the
velocity fluctuation (the coordinates `V` stand for the fluctuation `v`),
`∂g/∂t + (⟨Uᵢ⟩ + vᵢ)∂g/∂xᵢ + (∂⟨uᵢuⱼ⟩/∂xᵢ)∂g/∂vⱼ − vᵢ(∂⟨Uⱼ⟩/∂xᵢ)∂g/∂vⱼ = −∂(gAᵢ)/∂vᵢ`,
where `Aᵢ = ⟨ν∇²uᵢ − ρ⁻¹∂p′/∂xᵢ | v⟩` is the conditional fluctuating acceleration. -/
def IsFluctPdfEq (Ub : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (A : Fin 3 → F) (g : F) : Prop :=
  P.dt g + ∑ i, (Ub i + P.V i) * P.dx i g + ∑ i, ∑ j, P.dx i (R i j) * P.dv j g
      - ∑ i, ∑ j, P.V i * P.dx i (Ub j) * P.dv j g
    = -∑ i, P.dv i (g * A i)

/-- Eq. (12.22): the fluctuation-PDF equation for homogeneous turbulence,
`∂g/∂t = vᵢ(∂⟨Uⱼ⟩/∂xᵢ)∂g/∂vⱼ + ½∂²[g(R^c_ij − ε^c_ij)]/∂vᵢ∂vⱼ`, with `dU j i = ∂⟨Uⱼ⟩/∂xᵢ` and
`H i j = R^c_ij − ε^c_ij`, the conditional pressure–rate-of-strain and dissipation tensors
(Eqs. (12.20)–(12.21)). -/
def IsHomFluctPdfEq (dU H : Fin 3 → Fin 3 → F) (g : F) : Prop :=
  P.dt g = ∑ i, ∑ j, P.V i * dU j i * P.dv j g
    + cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g))

/-- Eqs. (12.19)–(12.22): with the second form of the right-hand side of Eq. (12.19),
`−∂(gAᵢ)/∂vᵢ = ν∇²g + ∂²(g⟨p′/ρ|v⟩)/∂xᵢ∂vᵢ + ½∂²[g(R^c_ij − ε^c_ij)]/∂vᵢ∂vⱼ`, in homogeneous
turbulence (`g`, `⟨uᵢuⱼ⟩` and `g⟨p′/ρ|v⟩` independent of `x`) the fluctuation-PDF equation
reduces to Eq. (12.22). -/
theorem fluct_pdf_homogeneous (Ub : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (A : Fin 3 → F) (g : F)
    (ν : ℝ) (Pc : F) (H : Fin 3 → Fin 3 → F)
    (hsecond : -∑ i, P.dv i (g * A i) = cst ν * P.lap g + ∑ i, P.dx i (P.dv i (g * Pc))
      + cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g)))
    (hg : ∀ i, P.dx i g = 0) (hR : ∀ i j, P.dx i (R i j) = 0) (hPc : ∀ i, P.dx i (g * Pc) = 0)
    (h : P.IsFluctPdfEq Ub R A g) : P.IsHomFluctPdfEq (fun j i => P.dx i (Ub j)) H g := by
  have e1 : P.lap g = 0 := by
    simp only [FieldCalculus.lap, hg, map_zero, Finset.sum_const_zero]
  have e2 : ∀ i, P.dx i (P.dv i (g * Pc)) = 0 := fun i => by rw [← P.dv_dx, hPc i, map_zero]
  unfold IsFluctPdfEq at h
  simp only [hg, hR, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
  simp only [e1, e2, mul_zero, Finset.sum_const_zero, zero_add] at hsecond
  show P.dt g = ∑ i, ∑ j, P.V i * P.dx i (Ub j) * P.dv j g
    + cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g))
  linear_combination h + hsecond

/-- `∫ VₖVₗ ∂h/∂Vⱼ dV = −(δⱼₖ∫Vₗh dV + δⱼₗ∫Vₖh dV)`. -/
theorem I_VV_dv (k l j : Fin 3) (h : F) :
    P.I (P.V k * P.V l * P.dv j h)
      = -(cst (kd j k) * P.I (P.V l * h) + cst (kd j l) * P.I (P.V k * h)) := by
  rw [P.I_ibp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, P.dv_V, P.dv_V, add_mul, map_add,
    show P.V k * cst (kd j l) * h = cst (kd j l) * (P.V k * h) by ring,
    show P.V l * cst (kd j k) * h = cst (kd j k) * (P.V l * h) by ring,
    P.I_mul _ _ (P.vind_cst _), P.I_mul _ _ (P.vind_cst _)]
  ring

/-- Exercise 12.8 for homogeneous turbulence: multiplying Eq. (12.22) by `vₖvₗ` and integrating
over velocity space gives the Reynolds-stress equation
`d⟨uₖuₗ⟩/dt = −⟨uₗuᵢ⟩∂⟨Uₖ⟩/∂xᵢ − ⟨uₖuᵢ⟩∂⟨Uₗ⟩/∂xᵢ + ½⟨Hₖₗ + Hₗₖ⟩`: production, and
redistribution minus dissipation (`H = R^c − ε^c`, whose means are `Rᵢⱼ − εᵢⱼ` by Eq. (12.25)).
The mean velocity gradient is solenoidal. -/
theorem hom_fluct_reynolds (g : F) (dU H : Fin 3 → Fin 3 → F) (hdU : ∀ i j, P.VInd (dU i j))
    (hdiv : ∑ i, dU i i = 0) (h : P.IsHomFluctPdfEq dU H g) (k l : Fin 3) :
    P.dt (P.I (P.V k * P.V l * g))
      = -(∑ i, dU k i * P.I (P.V l * (P.V i * g)) + ∑ i, dU l i * P.I (P.V k * (P.V i * g)))
        + cst (1 / 2) * (P.I (H k l * g) + P.I (H l k * g)) := by
  have h' : P.dt g = ∑ i, ∑ j, P.V i * dU j i * P.dv j g
      + cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g)) := h
  have hT : P.I (P.V k * P.V l * P.dt g) = P.dt (P.I (P.V k * P.V l * g)) := by
    rw [P.I_mul_dt]
    simp only [FieldCalculus.dt_mul, P.dt_V, mul_zero, add_zero, map_zero, sub_zero]
  have eA : ∀ i j, P.I (P.V k * P.V l * (P.V i * dU j i * P.dv j g))
      = -(cst (kd j k) * (dU j i * P.I (P.V l * (P.V i * g)))
        + cst (kd j l) * (dU j i * P.I (P.V k * (P.V i * g)))
        + cst (kd j i) * (dU j i * P.I (P.V k * P.V l * g))) := by
    intro i j
    have hV : P.V i * P.dv j g = P.dv j (P.V i * g) - cst (kd j i) * g := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, P.dv_V]
      ring
    rw [show P.V k * P.V l * (P.V i * dU j i * P.dv j g)
        = dU j i * (P.V k * P.V l * (P.V i * P.dv j g)) by ring,
      P.I_mul _ _ (hdU j i), hV, mul_sub, map_sub, P.I_VV_dv,
      show P.V k * P.V l * (cst (kd j i) * g) = cst (kd j i) * (P.V k * P.V l * g) by ring,
      P.I_mul _ _ (P.vind_cst _)]
    ring
  have hA : P.I (P.V k * P.V l * ∑ i, ∑ j, P.V i * dU j i * P.dv j g)
      = -(∑ i, dU k i * P.I (P.V l * (P.V i * g)) + ∑ i, dU l i * P.I (P.V k * (P.V i * g))) := by
    simp only [Finset.mul_sum, map_sum, eA, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sum_cst_kd_mul]
    rw [← Finset.sum_mul, hdiv, zero_mul, add_zero]
  have eB : ∀ i j, P.I (P.V k * P.V l * P.dv i (P.dv j (H i j * g)))
      = cst (kd j l) * (cst (kd i k) * P.I (H i j * g))
        + cst (kd j k) * (cst (kd i l) * P.I (H i j * g)) := by
    intro i j
    rw [P.I_VV_dv, P.I_V_dv, P.I_V_dv]
    ring
  have hB : P.I (P.V k * P.V l * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g)))
      = P.I (H k l * g) + P.I (H l k * g) := by
    simp only [Finset.mul_sum, map_sum, eB, Finset.sum_add_distrib, sum_cst_kd_mul]
  calc P.dt (P.I (P.V k * P.V l * g)) = P.I (P.V k * P.V l * P.dt g) := hT.symm
    _ = P.I (P.V k * P.V l * (∑ i, ∑ j, P.V i * dU j i * P.dv j g
          + cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g)))) := by rw [h']
    _ = P.I (P.V k * P.V l * ∑ i, ∑ j, P.V i * dU j i * P.dv j g)
          + cst (1 / 2) * P.I (P.V k * P.V l * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g))) := by
        rw [mul_add, map_add,
          show P.V k * P.V l * (cst (1 / 2) * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g)))
            = cst (1 / 2) * (P.V k * P.V l * ∑ i, ∑ j, P.dv i (P.dv j (H i j * g))) by ring,
          P.I_mul _ _ (P.vind_cst _)]
    _ = _ := by rw [hA, hB]

/-! ### The generalized Langevin model PDF equation -/

/-- The drift of the generalized Langevin model including the mean pressure gradient,
`aᵢ = −ρ⁻¹∂⟨p⟩/∂xᵢ + Gᵢⱼ(Vⱼ − ⟨Uⱼ⟩)` (Eqs. (12.74), (12.110)). -/
def glmDrift (ρ : ℝ) (pbar : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F) : Fin 3 → F :=
  fun i => -(cst ρ⁻¹ * P.dx i pbar) + ∑ j, G i j * (P.V j - Ub j)

/-- Eq. (12.26): the generalized Langevin model equation for the velocity PDF,
`∂f/∂t + Vᵢ∂f/∂xᵢ − ρ⁻¹(∂⟨p⟩/∂xᵢ)∂f/∂Vᵢ = −∂[fGᵢⱼ(Vⱼ − ⟨Uⱼ⟩)]/∂Vᵢ + ½C₀ε∂²f/∂Vᵢ∂Vᵢ`
(`C0ε` is the product `C₀ε`). -/
def IsGLMPdfEq (ρ : ℝ) (pbar : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F) (C0ε f : F) : Prop :=
  P.dt f + ∑ i, P.V i * P.dx i f - cst ρ⁻¹ * ∑ i, P.dx i pbar * P.dv i f
    = -∑ i, P.dv i (f * ∑ j, G i j * (P.V j - Ub j)) + cst (1 / 2) * C0ε * ∑ i, P.dv i (P.dv i f)

/-- Eqs. (12.26), (12.115), (12.117): the generalized Langevin PDF equation is the
Fokker–Planck equation (Eq. (J.56)) of the particle model `dX* = U* dt`,
`dU* = a dt + (C₀ε)^{1/2}dW`, with the drift `glmDrift` (the mean pressure gradient does not
depend on `V`). -/
theorem glm_pdf_eq_iff_fp (ρ : ℝ) (pbar : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (C0ε f : F) (hp : ∀ i, P.VInd (P.dx i pbar)) :
    P.IsGLMPdfEq ρ pbar Ub G C0ε f ↔ P.fpOp C0ε (P.glmDrift ρ pbar Ub G) f = 0 := by
  have e : ∀ i, P.dv i (f * P.glmDrift ρ pbar Ub G i)
      = -(cst ρ⁻¹ * P.dx i pbar * P.dv i f) + P.dv i (f * ∑ j, G i j * (P.V j - Ub j)) := by
    intro i
    have hc : P.dv i (cst ρ⁻¹ * P.dx i pbar) = 0 := P.vind_mul (P.vind_cst _) (hp i) i
    show P.dv i (f * (-(cst ρ⁻¹ * P.dx i pbar) + ∑ j, G i j * (P.V j - Ub j))) = _
    rw [mul_add, map_add, Derivation.leibniz (P.dv i) f (-(cst ρ⁻¹ * P.dx i pbar)), map_neg, hc,
      smul_eq_mul, smul_eq_mul, neg_zero, mul_zero, zero_add]
    ring
  have key : ∑ i, cst ρ⁻¹ * P.dx i pbar * P.dv i f = cst ρ⁻¹ * ∑ i, P.dx i pbar * P.dv i f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  unfold IsGLMPdfEq fpOp
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_neg_distrib, key]
  constructor <;> intro h <;> linear_combination h

/-- Eqs. (12.74)–(12.75): with the diffusion coefficient set to zero (`C₀ = 0`), Eq. (12.26)
becomes the PDF equation implied by the deterministic model (12.74),
`∂f/∂t + Vᵢ∂f/∂xᵢ = ρ⁻¹(∂⟨p⟩/∂xᵢ)∂f/∂Vᵢ − ∂[fGᵢⱼ(Vⱼ − ⟨Uⱼ⟩)]/∂Vᵢ`. -/
theorem glm_zero_diffusion (ρ : ℝ) (pbar : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F) (f : F) :
    P.IsGLMPdfEq ρ pbar Ub G 0 f ↔ P.dt f + ∑ i, P.V i * P.dx i f
      = cst ρ⁻¹ * ∑ i, P.dx i pbar * P.dv i f - ∑ i, P.dv i (f * ∑ j, G i j * (P.V j - Ub j)) := by
  unfold IsGLMPdfEq
  simp only [mul_zero, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- Eqs. (12.115)–(12.117): the Lagrangian PDF `f*_L(V, x; t|Y)` obeys the Fokker–Planck
equation of the particle model, whose coefficients do not depend on the initial position `Y`.
Integrating over all `Y` (`IY`, a linear map commuting with the derivatives and with
multiplication by `Y`-independent fields), the Eulerian PDF `f* = ∫ f*_L dY` (Eq. (12.116))
obeys the same equation (Eq. (12.117)). -/
theorem eulerian_from_lagrangian (IY : F →ₗ[ℝ] F) (b2 : F) (a : Fin 3 → F)
    (hdt : ∀ g, IY (P.dt g) = P.dt (IY g)) (hdx : ∀ i g, IY (P.dx i g) = P.dx i (IY g))
    (hdv : ∀ i g, IY (P.dv i g) = P.dv i (IY g)) (hV : ∀ i g, IY (P.V i * g) = P.V i * IY g)
    (ha : ∀ i g, IY (g * a i) = IY g * a i) (hb : ∀ g, IY (b2 * g) = b2 * IY g) (fL : F)
    (h : P.fpOp b2 a fL = 0) : P.fpOp b2 a (IY fL) = 0 := by
  have hc : ∀ g, IY (cst (1 / 2) * b2 * g) = cst (1 / 2) * b2 * IY g := by
    intro g
    rw [mul_assoc, show (cst (1 / 2) : F) * (b2 * g) = (1 / 2 : ℝ) • (b2 * g)
      from (Algebra.smul_def _ _).symm, _root_.map_smul, hb, Algebra.smul_def, mul_assoc]
  have h1 := congrArg IY h
  unfold fpOp at h1 ⊢
  simp only [map_zero, map_sub, map_add, map_sum, hdt, hdx, hdv, hV, ha, hc] at h1
  exact h1

/-- Eqs. (H.13)–(H.16) and (12.9): the general PDF equation
`∂f/∂t + Vᵢ∂f/∂xᵢ = −∂(f⟨DUᵢ/Dt|V⟩)/∂Vᵢ` (H.13), with the Navier–Stokes equations
`⟨DUᵢ/Dt|V⟩ = ⟨ν∇²Uᵢ − ρ⁻¹∂p′/∂xᵢ|V⟩ − ρ⁻¹∂⟨p⟩/∂xᵢ` (Eqs. (H.14)–(H.15); the mean pressure
gradient is non-random and so unaffected by the conditioning, Eq. (H.16)), becomes Eq. (12.9):
`∂f/∂t + Vᵢ∂f/∂xᵢ − ρ⁻¹(∂⟨p⟩/∂xᵢ)∂f/∂Vᵢ = −∂(f⟨ν∇²Uᵢ − ρ⁻¹∂p′/∂xᵢ|V⟩)/∂Vᵢ`. -/
theorem pdf_eq_mean_pressure (ρ : ℝ) (pbar f : F) (A B : Fin 3 → F)
    (hp : ∀ i, P.VInd (P.dx i pbar)) (hA : ∀ i, A i = B i - cst ρ⁻¹ * P.dx i pbar)
    (h : P.dt f + ∑ i, P.V i * P.dx i f = -∑ i, P.dv i (f * A i)) :
    P.dt f + ∑ i, P.V i * P.dx i f - cst ρ⁻¹ * ∑ i, P.dx i pbar * P.dv i f
      = -∑ i, P.dv i (f * B i) := by
  have e : ∀ i, P.dv i (f * A i) = P.dv i (f * B i) - cst ρ⁻¹ * P.dx i pbar * P.dv i f := by
    intro i
    have hc : P.dv i (cst ρ⁻¹ * P.dx i pbar) = 0 := P.vind_mul (P.vind_cst _) (hp i) i
    rw [hA i, mul_sub, map_sub, Derivation.leibniz (P.dv i) f (cst ρ⁻¹ * P.dx i pbar), hc,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  have key : ∑ i, cst ρ⁻¹ * P.dx i pbar * P.dv i f
      = ∑ i, cst ρ⁻¹ * (P.dx i pbar * P.dv i f) :=
    Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, key] at h
  rw [Finset.mul_sum]
  linear_combination h

end PhaseCalculus

/-- Eqs. (H.15)–(H.16): a non-random quantity is unaffected by conditioning,
`⟨c|V⟩ = c`, so `⟨c + Q|V⟩ = c + ⟨Q|V⟩` (e.g. `⟨∂p/∂xᵢ|V⟩ = ∂⟨p⟩/∂xᵢ + ⟨∂p′/∂xᵢ|V⟩`). -/
theorem cond_mean_nonrandom (f Q : ℝ → ℝ → ℝ) (c V1 : ℝ) (h : Prob.marginal f V1 ≠ 0)
    (h1 : Integrable fun V2 => c * Prob.condPdf f V1 V2)
    (h2 : Integrable fun V2 => Q V1 V2 * Prob.condPdf f V1 V2) :
    Prob.condMean f (fun _ _ => c) V1 = c
      ∧ Prob.condMean f (fun a b => c + Q a b) V1 = c + Prob.condMean f Q V1 := by
  refine ⟨Prob.condMean_fun_fst f (fun _ => c) V1 h, ?_⟩
  simp only [Prob.condMean]
  have e : (fun V2 => (c + Q V1 V2) * Prob.condPdf f V1 V2)
      = fun V2 => c * Prob.condPdf f V1 V2 + Q V1 V2 * Prob.condPdf f V1 V2 := by
    funext V2
    ring
  rw [e, integral_add h1 h2, integral_mul_left, Prob.condPdf_norm f V1 h, mul_one]

/-- Eq. (12.74): the deterministic model for the fluid-particle velocity,
`DUᵢ/Dt = −ρ⁻¹∂⟨p⟩/∂xᵢ + Gᵢⱼ(Uⱼ − ⟨Uⱼ⟩)`. -/
def IsLinearForceModel {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (ρ : ℝ)
    (pbar : F) (Ub U : Fin 3 → F) (G : Fin 3 → Fin 3 → F) : Prop :=
  ∀ i, K.matD U (U i) = -(cst ρ⁻¹ * K.dx i pbar) + ∑ j, G i j * (U j - Ub j)

/-! ### Particle position and velocity as one diffusion process -/

/-- Exercises 12.22 and 12.50, Eqs. (12.118) and (12.281): the drift of `Z* = (X*, U*)` is
`(U*, A)`, with `A` the drift of the velocity. -/
def zDrift (U A : Vec) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim U A

/-- Eq. (12.281): the diffusion matrix of `Z* = (X*, U*)` for the model with molecular
transport (Eqs. (12.275), (12.278)): `dX* = U*dt + (2ν)^{1/2}dW′`,
`dU*ᵢ = … + (2ν)^{1/2}(∂⟨Uᵢ⟩/∂xⱼ)dW′ⱼ + (C₀ε)^{1/2}dWᵢ` (`dU i j = ∂⟨Uᵢ⟩/∂xⱼ`, `q = C₀ε`). -/
def zDiffusion (ν q : ℝ) (dU : Ten) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Real.sqrt (2 * ν) • 1) 0 (Real.sqrt (2 * ν) • dU) (Real.sqrt q • 1)

/-- Eq. (12.281): the diffusion coefficient `B̂ = BBᵀ` has the blocks `2νI`, `2ν(∇⟨U⟩)ᵀ`,
`2ν∇⟨U⟩` and `2ν∇⟨U⟩(∇⟨U⟩)ᵀ + C₀εI`. -/
theorem zDiffusion_coeff (ν q : ℝ) (hν : 0 ≤ ν) (hq : 0 ≤ q) (dU : Ten) :
    zDiffusion ν q dU * (zDiffusion ν q dU).transpose
      = Matrix.fromBlocks ((2 * ν) • 1) ((2 * ν) • dU.transpose)
        ((2 * ν) • dU) ((2 * ν) • (dU * dU.transpose) + q • 1) := by
  have h1 : Real.sqrt (2 * ν) * Real.sqrt (2 * ν) = 2 * ν := Real.mul_self_sqrt (by linarith)
  have h2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
  simp only [zDiffusion, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
    add_zero, zero_add, smul_smul, h1, h2]

/-- Exercise 12.22, Eq. (12.118): for the generalized Langevin model (no molecular transport,
`ν = 0`) the diffusion coefficient of `Z*` vanishes except for the velocity block `C₀εI`. -/
theorem glm_zDiffusion (q : ℝ) (hq : 0 ≤ q) (dU : Ten) :
    zDiffusion 0 q dU * (zDiffusion 0 q dU).transpose = Matrix.fromBlocks 0 0 0 (q • 1) := by
  have h := zDiffusion_coeff 0 q le_rfl hq dU
  simp only [mul_zero, zero_smul, zero_add] at h
  exact h

/-! ### The characteristic function in homogeneous turbulence -/

/-- Exercise 12.12, Eqs. (12.51)–(12.56) in one dimension: for the generalized Langevin model in
homogeneous turbulence the characteristic function obeys `∂Ψ/∂t + A(t)s∂Ψ/∂s = −½C₀ε(t)s²Ψ`.
Along the characteristics `ŝ = B(t)s₀`, `B = exp∫₀ᵗA dt′` (Eqs. (12.52)–(12.53)),
`d ln Ψ/dt = −½C₀εŝ²` (12.54), so `Ψ(s, t) = Ψ(B⁻¹s, 0)e^{−Cs²/2}` (12.55) with
`C = B⁻²∫₀ᵗC₀εB² dt′` (12.56). Here `β = ln B` and `J = ∫₀ᵗ C₀εB² dt′` enter through their
derivatives `A = a` and `C₀εB² = qe^{2β}` at `t`. -/
theorem glm_charfun_solution (Ψ0 Ψ0' : ℝ → ℝ) (hΨ : ∀ z, HasDerivAt Ψ0 (Ψ0' z) z)
    (β J : ℝ → ℝ) (a q t s : ℝ) (hβ : HasDerivAt β a t)
    (hJ : HasDerivAt J (q * Real.exp (2 * β t)) t) :
    ∃ dt ds : ℝ,
      HasDerivAt (fun t => Ψ0 (s * Real.exp (-β t))
        * Real.exp (-(Real.exp (-(2 * β t)) * J t) * s ^ 2 / 2)) dt t ∧
      HasDerivAt (fun s => Ψ0 (s * Real.exp (-β t))
        * Real.exp (-(Real.exp (-(2 * β t)) * J t) * s ^ 2 / 2)) ds s ∧
      dt + a * s * ds = -(1 / 2) * q * s ^ 2 * (Ψ0 (s * Real.exp (-β t))
        * Real.exp (-(Real.exp (-(2 * β t)) * J t) * s ^ 2 / 2)) := by
  have hin_t : HasDerivAt (fun t => s * Real.exp (-β t)) (s * (Real.exp (-β t) * -a)) t :=
    (hβ.neg.exp).const_mul s
  have hC : HasDerivAt (fun t => Real.exp (-(2 * β t)) * J t)
      (Real.exp (-(2 * β t)) * -(2 * a) * J t
        + Real.exp (-(2 * β t)) * (q * Real.exp (2 * β t))) t :=
    ((hβ.const_mul 2).neg.exp).mul hJ
  have hE_t := ((hC.neg.mul_const (s ^ 2)).div_const 2).exp
  have hin_s : HasDerivAt (fun s => s * Real.exp (-β t)) (1 * Real.exp (-β t)) s :=
    (hasDerivAt_id' s).mul_const _
  have hE_s := ((((hasDerivAt_id' s).pow 2).const_mul
    (-(Real.exp (-(2 * β t)) * J t))).div_const 2).exp
  refine ⟨_, _, ((hΨ _).comp t hin_t).mul hE_t, ((hΨ _).comp s hin_s).mul hE_s, ?_⟩
  have hexp : Real.exp (-(2 * β t)) * Real.exp (2 * β t) = 1 := by
    rw [← Real.exp_add]
    simp
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  linear_combination (-(1 / 2) * q * s ^ 2 * (Ψ0 (s * Real.exp (-β t))
    * Real.exp (-(Real.exp (-(2 * β t)) * J t) * s ^ 2 / 2))) * hexp

/-- Exercise 12.12: a Gaussian initial characteristic function `Ψ₀(s) = e^{−σ₀s²/2}` stays
Gaussian, `Ψ₀(se^{−b})e^{−cs²/2} = e^{−(σ₀e^{−2b} + c)s²/2}`: a joint-normal PDF remains
joint normal, with variance `σ₀B⁻² + C`. -/
theorem glm_charfun_normal (σ0 b c s : ℝ) :
    Real.exp (-(σ0 * (s * Real.exp (-b)) ^ 2) / 2) * Real.exp (-c * s ^ 2 / 2)
      = Real.exp (-(σ0 * Real.exp (-(2 * b)) + c) * s ^ 2 / 2) := by
  have h : Real.exp (-b) ^ 2 = Real.exp (-(2 * b)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← Real.exp_add, mul_pow, h]
  congr 1
  ring

/-! ### The Langevin equation -/

/-- Eq. (12.89): the drift coefficient `−U*/T_L` of the Langevin equation
`dU* = −U*dt/T_L + (2σ²/T_L)^{1/2}dW`. -/
def langevinDrift (TL U : ℝ) : ℝ := -U / TL

/-- Eq. (12.89): the diffusion coefficient `(2σ²/T_L)^{1/2}` of the Langevin equation. -/
def langevinDiffusion (σ2 TL : ℝ) : ℝ := Real.sqrt (2 * σ2 / TL)

/-- Eqs. (12.89), (12.91): the Fokker–Planck equation `∂f/∂t = −∂(fa)/∂V + ½b²∂²f/∂V²` of the
Langevin equation has `−a = V/T_L` and `½b² = σ²/T_L`, so it is
`∂f*_L/∂t = T_L⁻¹∂(Vf*_L)/∂V + (σ²/T_L)∂²f*_L/∂V²` (12.91). -/
theorem langevin_fp_coeffs (σ2 TL V : ℝ) (hσ : 0 ≤ σ2) (hT : 0 < TL) :
    -langevinDrift TL V = 1 / TL * V ∧ 1 / 2 * langevinDiffusion σ2 TL ^ 2 = σ2 / TL := by
  constructor
  · simp only [langevinDrift]
    ring
  · rw [langevinDiffusion, Real.sq_sqrt (by positivity)]
    ring

/-- Eq. (12.91): the Gaussian `N(0, σ²)` is the stationary solution — the probability flux
`T_L⁻¹(Vf + σ²∂f/∂V)` vanishes identically, and
`T_L⁻¹∂(Vf)/∂V + (σ²/T_L)∂²f/∂V² = 0`. -/
theorem langevin_stationary_gaussian (σ2 TL V : ℝ) (hσ : 0 < σ2) (hT : TL ≠ 0) :
    ∃ d1 d2 : ℝ, HasDerivAt (fun y => y * gaussVar σ2 y) d1 V
      ∧ HasDerivAt (fun y => -(y / σ2) * gaussVar σ2 y) d2 V
      ∧ V * gaussVar σ2 V + σ2 * (-(V / σ2) * gaussVar σ2 V) = 0
      ∧ 1 / TL * d1 + σ2 / TL * d2 = 0 := by
  have hσ0 := hσ.ne'
  obtain ⟨h1, h2⟩ := gaussVar_x σ2 V hσ
  refine ⟨_, _, (hasDerivAt_id' V).mul h1, h2, by field_ring, ?_⟩
  field_ring

/-- Exercise 12.21, Eq. (12.106): if `U*(t + Δt) = (1 − Δt/T_L)U*(t) + (2σ²Δt/T_L)^{1/2}ξ`
(Eq. (12.90)) with `ξ` a standardized Gaussian independent of `U*(t)` (joint law `μ ⊗ ν`, with
`∫ e^{isy} dν(y) = e^{−s²/2}`), the characteristic function obeys
`Ψ(s, t + Δt) = Ψ((1 − Δt/T_L)s, t)exp(−s²σ²Δt/T_L)`. -/
theorem langevin_charfun_step (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (hξ : ∀ s : ℝ, ∫ y, Complex.exp (Complex.I * s * y) ∂ν = Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ))
    (TL σ2 Δt s : ℝ) (hb : 0 ≤ 2 * σ2 * Δt / TL) :
    ∫ z, Complex.exp (Complex.I * s
        * (((1 - Δt / TL) * z.1 + Real.sqrt (2 * σ2 * Δt / TL) * z.2 : ℝ) : ℂ)) ∂(μ.prod ν)
      = (∫ x, Complex.exp (Complex.I * (((1 - Δt / TL) * s : ℝ) : ℂ) * x) ∂μ)
        * Complex.exp ((-(s ^ 2 * σ2 * Δt / TL) : ℝ) : ℂ) := by
  have h1 : ∫ z, Complex.exp (Complex.I * s
        * (((1 - Δt / TL) * z.1 + Real.sqrt (2 * σ2 * Δt / TL) * z.2 : ℝ) : ℂ)) ∂(μ.prod ν)
      = (∫ x, Complex.exp (Complex.I * (((1 - Δt / TL) * s : ℝ) : ℂ) * x) ∂μ)
        * ∫ y, Complex.exp (Complex.I * ((Real.sqrt (2 * σ2 * Δt / TL) * s : ℝ) : ℂ) * y) ∂ν := by
    rw [← integral_prod_mul]
    congr 1
    funext z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hx : -((Real.sqrt (2 * σ2 * Δt / TL) * s) ^ 2 / 2) = -(s ^ 2 * σ2 * Δt / TL) := by
    rw [mul_pow, Real.sq_sqrt hb]
    ring
  rw [h1, hξ, hx]

/-- Eqs. (12.108), (12.212)–(12.213): over a time step `Δt` with Wiener increment `ΔW`, the
particle moves with its own velocity, `X*′ = X* + U*Δt`, while its velocity evolves by the
diffusion process `U*′ = U* + a(U*, X*, t)Δt + b(X*, t)ΔW` (Euler–Maruyama form). -/
def IsParticleStep (a : Vec → Vec → ℝ → Vec) (b : Vec → ℝ → ℝ) (X U X' U' : Vec) (t Δt : ℝ)
    (ΔW : Vec) : Prop :=
  X' = X + Δt • U ∧ U' = U + Δt • a U X t + b X t • ΔW

/-! ### The velocity fluctuation following a particle -/

/-- Exercise 12.24, Eq. (12.123): the generalized Langevin model amounts to modeling the
fluctuating pressure-gradient and viscous terms of the Navier–Stokes equations by
`Ãᵢ ≡ Gᵢⱼ(Uⱼ − ⟨Uⱼ⟩) + (C₀ε)^{1/2}Ẇᵢ`. -/
def glmSpecificForce (G : Ten) (U Ub : Vec) (C0ε : ℝ) (Wdot : Vec) : Vec :=
  fun i => ∑ j, G i j * (U j - Ub j) + Real.sqrt C0ε * Wdot i

/-- Exercise 12.25, Eqs. (12.124)–(12.125): for `u*(t) ≡ U*(t) − ⟨U⟩(X*(t), t)` with
`dX* = U* dt`, the increment `du*ᵢ = dU*ᵢ − (∂⟨Uᵢ⟩/∂t + U*ⱼ∂⟨Uᵢ⟩/∂xⱼ)dt` equals
`dU*ᵢ − u*ⱼ(∂⟨Uᵢ⟩/∂xⱼ)dt − (D̄⟨Uᵢ⟩/D̄t)dt` (`X*` is differentiable, so no Itô term arises). -/
theorem fluct_following_particle (dUdt : Vec) (dU : Ten) (Us Ub : Vec) (dUs dt : ℝ) (i : Fin 3) :
    dUs - (dUdt i + ∑ j, Us j * dU i j) * dt
      = dUs - (∑ j, (Us j - Ub j) * dU i j) * dt - (dUdt i + ∑ j, Ub j * dU i j) * dt := by
  simp only [Fin.sum_univ_three]
  ring

/-- Exercise 12.25, Eq. (12.126): in homogeneous turbulence, with the generalized Langevin model
`dU*ᵢ = −ρ⁻¹(∂⟨p⟩/∂xᵢ)dt + Gᵢⱼ(U*ⱼ − ⟨Uⱼ⟩)dt + (C₀ε)^{1/2}dWᵢ` and the mean-momentum equation
`D̄⟨Uᵢ⟩/D̄t = −ρ⁻¹∂⟨p⟩/∂xᵢ`, the drift of `u*` is `−u*ⱼ∂⟨Uᵢ⟩/∂xⱼ + Gᵢⱼu*ⱼ` (here `dpdx`
stands for `ρ⁻¹∂⟨p⟩/∂xᵢ` and `DU` for `D̄⟨Uᵢ⟩/D̄t`). -/
theorem glm_fluct_drift (G dU : Ten) (Us Ub : Vec) (dpdx DU : ℝ) (i : Fin 3) (hmom : DU = -dpdx) :
    (-dpdx + ∑ j, G i j * (Us j - Ub j)) - ∑ j, (Us j - Ub j) * dU i j - DU
      = -∑ j, (Us j - Ub j) * dU i j + ∑ j, G i j * (Us j - Ub j) := by
  rw [hmom]
  ring

/-- Exercise 12.25: with `du* = Mu* dt + (C₀ε)^{1/2}dW` (`M = G − ∇⟨U⟩`, Eq. (12.126)), Itô's
product rule gives the mean rate of change of `⟨u*ᵢu*ₗ⟩` as
`⟨u*ᵢ(Mu*)ₗ + u*ₗ(Mu*)ᵢ⟩ + C₀εδᵢₗ = Mₗⱼ⟨u*ᵢu*ⱼ⟩ + Mᵢⱼ⟨u*ₗu*ⱼ⟩ + C₀εδᵢₗ`. This is Eq. (12.57):
the mean-gradient part of `M` gives the production, and `G` the redistribution of
Eq. (12.58). -/
theorem glm_fluct_stress {R : Type*} [CommRing R] [Algebra ℝ R] (P : Ch03.Expectation R)
    (u : Fin 3 → R) (M : Ten) (q : ℝ) (i l : Fin 3) :
    P.E (u i * ∑ j, k (M l j) * u j + u l * ∑ j, k (M i j) * u j) + q * kd i l
      = ∑ j, (M l j * P.E (u i * u j) + M i j * P.E (u l * u j)) + q * kd i l := by
  congr 1
  simp only [Finset.mul_sum, map_add, map_sum, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> rw [mul_left_comm, P.E_cst_mul]

/-! ### Turbulent dispersion from a point source -/

/-- Eq. (12.145): the displacement of the fluid particle from the source,
`X⁺(t, 0) = ∫₀ᵗ U⁺(t′, 0) dt′`, on each realization `ω`. -/
def dispersionX {Ω : Type*} (U : Ω → ℝ → Vec) (t : ℝ) (ω : Ω) : Vec :=
  fun i => ∫ s in (0 : ℝ)..t, U ω s i

/-- Eq. (12.146): if the Lagrangian velocity has zero mean, so does the displacement. -/
theorem dispersion_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ → Vec) (t : ℝ) (ht : 0 ≤ t) (i : Fin 3)
    (hint : Integrable (Function.uncurry fun ω s => U ω s i)
      (μ.prod (volume.restrict (Set.Ioc 0 t))))
    (hmean : ∀ s, ∫ ω, U ω s i ∂μ = 0) :
    ∫ ω, dispersionX U t ω i ∂μ = 0 := by
  simp only [dispersionX, intervalIntegral.integral_of_le ht]
  rw [integral_integral_swap hint]
  simp only [hmean, integral_zero]

/-- Eq. (12.147): the covariance of the displacement is the double time integral of the
two-time Lagrangian velocity correlation (by Fubini's theorem). -/
theorem dispersion_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ → Vec) (t : ℝ) (ht : 0 ≤ t) (i j : Fin 3)
    (hA : Integrable (Function.uncurry fun ω s => ∫ s' in Set.Ioc 0 t, U ω s i * U ω s' j)
      (μ.prod (volume.restrict (Set.Ioc 0 t))))
    (hB : ∀ s, Integrable (Function.uncurry fun ω s' => U ω s i * U ω s' j)
      (μ.prod (volume.restrict (Set.Ioc 0 t)))) :
    ∫ ω, dispersionX U t ω i * dispersionX U t ω j ∂μ
      = ∫ s in Set.Ioc 0 t, ∫ s' in Set.Ioc 0 t, ∫ ω, U ω s i * U ω s' j ∂μ := by
  simp only [dispersionX, intervalIntegral.integral_of_le ht]
  have e : ∀ ω, (∫ s in Set.Ioc 0 t, U ω s i) * (∫ s in Set.Ioc 0 t, U ω s j)
      = ∫ s in Set.Ioc 0 t, ∫ s' in Set.Ioc 0 t, U ω s i * U ω s' j := by
    intro ω
    rw [← integral_mul_right]
    congr 1
    funext s
    rw [← integral_mul_left]
  simp only [e]
  rw [integral_integral_swap hA]
  congr 1
  funext s
  rw [integral_integral_swap (hB s)]

/-- Eqs. (12.148)–(12.149): for stationary isotropic turbulence,
`⟨U⁺ᵢ(t′)U⁺ⱼ(t″)⟩ = u′²ρ(t″ − t′)δᵢⱼ`, the displacement covariance is isotropic,
`⟨X⁺ᵢX⁺ⱼ⟩ = σ_X²δᵢⱼ` with `σ_X² = u′²∫₀ᵗ∫₀ᵗ ρ(t″ − t′) dt″ dt′`. -/
theorem dispersion_isotropic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ → Vec) (t : ℝ) (ht : 0 ≤ t) (i j : Fin 3)
    (hA : Integrable (Function.uncurry fun ω s => ∫ s' in Set.Ioc 0 t, U ω s i * U ω s' j)
      (μ.prod (volume.restrict (Set.Ioc 0 t))))
    (hB : ∀ s, Integrable (Function.uncurry fun ω s' => U ω s i * U ω s' j)
      (μ.prod (volume.restrict (Set.Ioc 0 t))))
    (u2 : ℝ) (ρ : ℝ → ℝ) (hiso : ∀ s s', ∫ ω, U ω s i * U ω s' j ∂μ = u2 * ρ (s' - s) * kd i j) :
    ∫ ω, dispersionX U t ω i * dispersionX U t ω j ∂μ
      = (u2 * ∫ s in Set.Ioc 0 t, ∫ s' in Set.Ioc 0 t, ρ (s' - s)) * kd i j := by
  rw [dispersion_covariance μ U t ht i j hA hB]
  simp only [hiso]
  have e : ∀ s, ∫ s' in Set.Ioc 0 t, u2 * ρ (s' - s) * kd i j
      = u2 * (∫ s' in Set.Ioc 0 t, ρ (s' - s)) * kd i j := by
    intro s
    rw [integral_mul_right, integral_mul_left]
  simp only [e]
  rw [integral_mul_right, integral_mul_left]

/-! ### The velocity–frequency joint PDF -/

/-- A phase-space calculus for the joint PDF of velocity and turbulence frequency: the velocity
phase-space calculus together with the frequency sample variable `θ` (`Th`), the derivative
`∂/∂θ` (`dth`) and the integral over frequency space `Jth f = ∫ f dθ`, which annihilates
`θ`-derivatives and commutes with the other derivatives and with multiplication by functions
independent of `θ`. -/
structure VFCalculus (F : Type*) [CommRing F] [Algebra ℝ F] extends PhaseCalculus F where
  /-- The frequency sample-space derivative `∂/∂θ`. -/
  dth : Derivation ℝ F F
  /-- The frequency sample-space coordinate `θ`. -/
  Th : F
  dth_Th : dth Th = 1
  dth_V : ∀ j, dth (V j) = 0
  dv_Th : ∀ i, dv i Th = 0
  /-- Integration over the frequency sample space. -/
  Jth : F →ₗ[ℝ] F
  Jth_dth : ∀ f, Jth (dth f) = 0
  Jth_mul : ∀ c f, dth c = 0 → Jth (c * f) = c * Jth f
  Jth_dx : ∀ i f, Jth (dx i f) = dx i (Jth f)
  Jth_dt : ∀ f, Jth (dt f) = dt (Jth f)
  Jth_dv : ∀ i f, Jth (dv i f) = dv i (Jth f)
  I_dth : ∀ f, I (dth f) = dth (I f)

/-- Eq. (12.196): the model equation for the velocity–frequency joint PDF `f̄(V, θ; x, t)` that
follows from the generalized Langevin model (with `ε = kΩ`, Eq. (12.195)) and the frequency
model (12.194):
`∂f̄/∂t + Vᵢ∂f̄/∂xᵢ = ρ⁻¹(∂⟨p⟩/∂xᵢ)∂f̄/∂Vᵢ − Gᵢⱼ∂[f̄(Vⱼ − ⟨Uⱼ⟩)]/∂Vᵢ + ½C₀Ωk∂²f̄/∂Vᵢ∂Vᵢ
  + ∂{f̄[C₃(θ − ⟨ω⟩)Ω + ΩθS_ω]}/∂θ + C₃σ²⟨ω⟩Ω∂²(f̄θ)/∂θ²`. -/
def IsVelFreqPdfEq {F : Type*} [CommRing F] [Algebra ℝ F] (K : VFCalculus F) (ρ : ℝ) (P : F)
    (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F) (C0 Ωc kk C3 ωm σ2 Sω f : F) : Prop :=
  K.dt f + ∑ i, K.V i * K.dx i f
    = cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i f - ∑ i, ∑ j, G i j * K.dv i (f * (K.V j - Ub j))
      + cst (1 / 2) * C0 * Ωc * kk * ∑ i, K.dv i (K.dv i f)
      + K.dth (f * (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω))
      + C3 * σ2 * ωm * Ωc * K.dth (K.dth (f * K.Th))

namespace VFCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : VFCalculus F)

/-- Eq. (12.196): integrating over the frequency sample space, the velocity marginal
`f = ∫ f̄ dθ` obeys the generalized Langevin PDF equation (12.26) with `ε = kΩ`
(Eq. (12.195)): the frequency terms integrate to zero. -/
theorem velocity_marginal (ρ : ℝ) (P : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (C0 Ωc kk C3 ωm σ2 Sω f : F) (hP : ∀ i, K.dth (K.dx i P) = 0) (hU : ∀ j, K.dth (Ub j) = 0)
    (hG : ∀ i j, K.dth (G i j) = 0) (hC : K.dth (cst (1 / 2) * C0 * Ωc * kk) = 0)
    (hD : K.dth (C3 * σ2 * ωm * Ωc) = 0)
    (h : IsVelFreqPdfEq K ρ P Ub G C0 Ωc kk C3 ωm σ2 Sω f) :
    K.dt (K.Jth f) + ∑ i, K.V i * K.dx i (K.Jth f)
      = cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i (K.Jth f)
        - ∑ i, ∑ j, G i j * K.dv i (K.Jth f * (K.V j - Ub j))
        + cst (1 / 2) * C0 * Ωc * kk * ∑ i, K.dv i (K.dv i (K.Jth f)) := by
  have a1 : ∀ i, K.Jth (K.V i * K.dx i f) = K.V i * K.dx i (K.Jth f) := fun i => by
    rw [K.Jth_mul _ _ (K.dth_V i), K.Jth_dx]
  have a2 : K.Jth (cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i f)
      = cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i (K.Jth f) := by
    rw [K.Jth_mul (cst ρ⁻¹) _ (Derivation.map_algebraMap K.dth ρ⁻¹), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.Jth_mul _ _ (hP i), K.Jth_dv]
  have a3 : ∀ i j, K.Jth (G i j * K.dv i (f * (K.V j - Ub j)))
      = G i j * K.dv i (K.Jth f * (K.V j - Ub j)) := by
    intro i j
    have hc : K.dth (K.V j - Ub j) = 0 := by rw [map_sub, K.dth_V, hU, sub_zero]
    rw [K.Jth_mul _ _ (hG i j), K.Jth_dv, mul_comm f, K.Jth_mul _ _ hc,
      mul_comm (K.V j - Ub j)]
  have a4 : K.Jth (cst (1 / 2) * C0 * Ωc * kk * ∑ i, K.dv i (K.dv i f))
      = cst (1 / 2) * C0 * Ωc * kk * ∑ i, K.dv i (K.dv i (K.Jth f)) := by
    rw [K.Jth_mul _ _ hC, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.Jth_dv, K.Jth_dv]
  have a5 : K.Jth (K.dth (f * (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω))) = 0 := K.Jth_dth _
  have a6 : K.Jth (C3 * σ2 * ωm * Ωc * K.dth (K.dth (f * K.Th))) = 0 := by
    rw [K.Jth_mul _ _ hD, K.Jth_dth, mul_zero]
  have hL := congrArg K.Jth h
  simp only [map_add, map_sub, map_sum, K.Jth_dt, a1, a2, a3, a4, a5, a6, add_zero] at hL
  exact hL

/-- Eq. (12.196): integrating over velocity space, the frequency marginal `f_ω = ∫ f̄ dV` obeys
`∂f_ω/∂t + ∂(∫Vᵢf̄ dV)/∂xᵢ = ∂{f_ω[C₃(θ − ⟨ω⟩)Ω + ΩθS_ω]}/∂θ + C₃σ²⟨ω⟩Ω∂²(f_ωθ)/∂θ²`, the
Fokker–Planck equation of the frequency model (12.194) with turbulent transport: the velocity
terms integrate to zero. -/
theorem frequency_marginal (ρ : ℝ) (P : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (C0 Ωc kk C3 ωm σ2 Sω f : F) (hP : ∀ i j, K.dv j (K.dx i P) = 0)
    (hG : ∀ i j l, K.dv l (G i j) = 0) (hC : ∀ l, K.dv l (cst (1 / 2) * C0 * Ωc * kk) = 0)
    (ha : ∀ l, K.dv l (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω) = 0)
    (hD : ∀ l, K.dv l (C3 * σ2 * ωm * Ωc) = 0)
    (h : IsVelFreqPdfEq K ρ P Ub G C0 Ωc kk C3 ωm σ2 Sω f) :
    K.dt (K.I f) + ∑ i, K.dx i (K.I (K.V i * f))
      = K.dth (K.I f * (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω))
        + C3 * σ2 * ωm * Ωc * K.dth (K.dth (K.I f * K.Th)) := by
  have b1 : ∀ i, K.I (K.V i * K.dx i f) = K.dx i (K.I (K.V i * f)) := fun i => by
    rw [K.toPhaseCalculus.I_mul_dx, K.dx_V, mul_zero, map_zero, sub_zero]
  have b2' : ∀ i, K.I (K.dx i P * K.dv i f) = 0 := fun i => by
    rw [K.I_mul _ _ (hP i), K.I_dv, mul_zero]
  have b2 : K.I (cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i f) = 0 := by
    rw [K.I_mul (cst ρ⁻¹) _ (fun i => Derivation.map_algebraMap (K.dv i) ρ⁻¹), map_sum]
    simp only [b2', Finset.sum_const_zero, mul_zero]
  have b3 : ∀ i j, K.I (G i j * K.dv i (f * (K.V j - Ub j))) = 0 := fun i j => by
    rw [K.I_mul _ _ (hG i j), K.I_dv, mul_zero]
  have b4 : K.I (cst (1 / 2) * C0 * Ωc * kk * ∑ i, K.dv i (K.dv i f)) = 0 := by
    rw [K.I_mul _ _ hC, map_sum]
    simp only [K.I_dv, Finset.sum_const_zero, mul_zero]
  have b5 : K.I (K.dth (f * (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω)))
      = K.dth (K.I f * (C3 * (K.Th - ωm) * Ωc + Ωc * K.Th * Sω)) := by
    rw [K.I_dth, mul_comm f, K.I_mul _ _ ha, mul_comm _ (K.I f)]
  have b6 : K.I (C3 * σ2 * ωm * Ωc * K.dth (K.dth (f * K.Th)))
      = C3 * σ2 * ωm * Ωc * K.dth (K.dth (K.I f * K.Th)) := by
    rw [K.I_mul _ _ hD, K.I_dth, K.I_dth, mul_comm f, K.I_mul _ _ K.dv_Th, mul_comm K.Th]
  have hL := congrArg K.I h
  simp only [map_add, map_sub, map_sum, K.I_dt, b1, b2, b3, b4, b5, b6,
    Finset.sum_const_zero] at hL
  linear_combination hL

end VFCalculus

/-- Exercise 12.36, Eq. (12.201): for the gamma distribution (12.192),
`∫_z^∞ θⁿf_ω(θ) dθ = (⟨ω⟩/α)ⁿ(Γ(n + α)/Γ(α))Q(n + α, αz/⟨ω⟩)` (substitute `x = αθ/⟨ω⟩`). -/
theorem gamma_tail_moment (α ωm z n : ℝ) (hα : 0 < α) (hω : 0 < ωm) (hz : 0 ≤ z)
    (hn : 0 < n + α) :
    ∫ θ in Set.Ioi z, θ ^ n * gammaFreqPdf α ωm θ
      = (ωm / α) ^ n * Real.Gamma (n + α) / Real.Gamma α * incGammaQ (n + α) (α * z / ωm) := by
  have hb : 0 < α / ωm := div_pos hα hω
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓn : Real.Gamma (n + α) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
  have hω0 := hω.ne'
  have hα0 := hα.ne'
  have hαα : α ^ α = α ^ (α - 1) * α := by
    have h := Real.rpow_add hα (α - 1) 1
    rw [sub_add_cancel, Real.rpow_one] at h
    exact h
  have hpt : ∀ θ, z < θ → θ ^ n * gammaFreqPdf α ωm θ
      = (ωm / α) ^ n * (α / ωm) / Real.Gamma α
        * ((α / ωm * θ) ^ (n + α - 1) * Real.exp (-(α / ωm * θ))) := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_le_of_lt hz hθ
    have e1 : (α / ωm * θ) ^ (n + α - 1)
        = α ^ n / ωm ^ n * (α ^ (α - 1) / ωm ^ (α - 1)) * (θ ^ n * θ ^ (α - 1)) := by
      rw [show n + α - 1 = n + (α - 1) by ring, Real.mul_rpow hb.le hθ0.le, Real.rpow_add hb,
        Real.rpow_add hθ0, Real.div_rpow hα.le hω.le, Real.div_rpow hα.le hω.le]
    have hωn : ωm ^ n ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have hωa : ωm ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have hαn : α ^ n ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    simp only [gammaFreqPdf]
    rw [e1, Real.div_rpow hθ0.le hω.le, Real.div_rpow hω.le hα.le, hαα,
      show α * θ / ωm = α / ωm * θ by ring]
    field_ring
  rw [Ch06.setIntegral_Ioi_congr z hpt, integral_mul_left]
  have hsub := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ (n + α - 1) * Real.exp (-x)) z hb
  simp only [smul_eq_mul] at hsub
  rw [hsub]
  simp only [incGammaQ]
  rw [show α * z / ωm = α / ωm * z by ring]
  field_ring

/-- Exercise 12.35, Eq. (12.200): the moments of the gamma distribution (12.192),
`∫₀^∞ θⁿf_ω(θ) dθ = ⟨ω⟩ⁿΓ(n + α)/(αⁿΓ(α))`, i.e. `⟨ωⁿ⟩/⟨ω⟩ⁿ = Γ(n + α)/(αⁿΓ(α))`, for real
`n > −α` (in particular every natural `n`): the case `z = 0` of `gamma_tail_moment`, with
`Q(n + α, 0) = 1`. -/
theorem gamma_freq_moment (α ωm n : ℝ) (hα : 0 < α) (hω : 0 < ωm) (hn : 0 < n + α) :
    ∫ θ in Set.Ioi 0, θ ^ n * gammaFreqPdf α ωm θ
      = ωm ^ n * Real.Gamma (n + α) / (α ^ n * Real.Gamma α) := by
  have hQ : incGammaQ (n + α) 0 = 1 := by
    have hΓ : Real.Gamma (n + α) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
    have e : ∫ x in Set.Ioi (0 : ℝ), x ^ (n + α - 1) * Real.exp (-x) = Real.Gamma (n + α) := by
      rw [Real.Gamma_eq_integral hn]
      congr 1
      funext x
      ring
    simp only [incGammaQ, e, div_self hΓ]
  have h := gamma_tail_moment α ωm 0 n hα hω le_rfl hn
  rw [mul_zero, zero_div, hQ, mul_one, Real.div_rpow hω.le hα.le] at h
  rw [h]
  ring

/-- Exercise 12.34, Eq. (12.199): the gamma distribution (12.192) is normalized,
`∫₀^∞ f_ω(θ) dθ = 1` (the case `n = 0` of `gamma_freq_moment`). -/
theorem gamma_freq_norm (α ωm : ℝ) (hα : 0 < α) (hω : 0 < ωm) :
    ∫ θ in Set.Ioi 0, gammaFreqPdf α ωm θ = 1 := by
  have h := gamma_freq_moment α ωm 0 hα hω (by linarith)
  simp only [Real.rpow_zero, one_mul, zero_add] at h
  rw [h, div_self (Real.Gamma_pos_of_pos hα).ne']

/-! ### Particle methods -/

/-- Eq. (12.209): for statistically independent particles `n` and `m`, the joint PDF of their
velocities conditional on their positions is the product of the conditional PDFs, so the
two-particle correlation factorizes, `⟨U⁽ⁿ⁾ᵢU⁽ᵐ⁾ⱼ|x, y⟩ = ⟨U*ᵢ|x⟩⟨U*ⱼ|y⟩` — it does not
correspond to the two-point correlation of the fluid. -/
theorem two_particle_correlation (fL gL : Vec → Vec → ℝ) (x y : Vec) (i j : Fin 3) :
    ∫ z : Vec × Vec, z.1 i * z.2 j * (condVelPdf fL z.1 x * condVelPdf gL z.2 y)
        ∂(volume.prod volume)
      = (∫ V, V i * condVelPdf fL V x) * ∫ W, W j * condVelPdf gL W y := by
  rw [← integral_prod_mul]
  congr 1
  funext z
  try dsimp only
  ring

/-- Exercise 12.43, Eq. (12.249): with `N` identically distributed particles whose joint PDF of
position and velocity is `f*_L(V, y) = V⁻¹f*(V|y)` (uniform position density), the expectation
of the numerator of the kernel estimate (12.233),
`(V/N)∑ₙ⟨K(x − X⁽ⁿ⁾)Q(U⁽ⁿ⁾)⟩`, is `∫∫ K(r)Q(V)f*(V|x − r) dV dr`. -/
theorem kernel_estimate_mean (N : ℕ) (hN : 0 < N) (Vol : ℝ) (hV : Vol ≠ 0) (K Q : Vec → ℝ)
    (fc : Vec → Vec → ℝ) (x : Vec) :
    Vol / N * ∑ _n : Fin N, ∫ y, ∫ V, K (x - y) * Q V * (Vol⁻¹ * fc V y)
      = ∫ r, ∫ V, K r * Q V * fc V (x - r) := by
  have e1 : ∀ y, ∫ V, K (x - y) * Q V * (Vol⁻¹ * fc V y)
      = Vol⁻¹ * ∫ V, K (x - y) * Q V * fc V y := by
    intro y
    rw [← integral_mul_left]
    congr 1
    funext V
    ring
  simp only [e1, integral_mul_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h := integral_sub_left_eq_self (fun r => ∫ V, K r * Q V * fc V (x - r)) volume x
  simp only [sub_sub_cancel] at h
  rw [h]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_ring

/-- The second-order Taylor polynomial `q₀ − rᵢgᵢ + ½rᵢrⱼHᵢⱼ` of `⟨Q|x − r⟩` about `x`. -/
def taylor2Vec (q0 : ℝ) (g : Vec) (H : Ten) (r : Vec) : ℝ :=
  q0 - ∑ i, r i * g i + 1 / 2 * ∑ i, ∑ j, r i * r j * H i j

/-- Exercise 12.43, Eq. (12.250): if `q(x − r) = ⟨Q|x − r⟩` agrees with its second-order Taylor
polynomial (`gᵢ = ∂⟨Q|x⟩/∂xᵢ`, `Hᵢⱼ = ∂²⟨Q|x⟩/∂xᵢ∂xⱼ`) up to `C|r|³`, then
`∫ K(r)⟨Q|x − r⟩ dr = q₀∫K dr − Kᵢgᵢ + ½KᵢⱼHᵢⱼ` up to `C∫|K||r|³ dr`, with the kernel moments
`Kᵢ = ∫ rᵢK dr` and `Kᵢⱼ = ∫ rᵢrⱼK dr`. -/
theorem kernel_bias (K q : Vec → ℝ) (x : Vec) (q0 C : ℝ) (g : Vec) (H : Ten)
    (hq : ∀ r, |q (x - r) - taylor2Vec q0 g H r| ≤ C * ‖r‖ ^ 3)
    (hK : Integrable K) (hK1 : ∀ i, Integrable fun r => K r * r i)
    (hK2 : ∀ i j, Integrable fun r => K r * (r i * r j))
    (hK3 : Integrable fun r => |K r| * ‖r‖ ^ 3) (hKq : Integrable fun r => K r * q (x - r)) :
    |(∫ r, K r * q (x - r)) - (q0 * (∫ r, K r) - ∑ i, g i * (∫ r, K r * r i)
        + 1 / 2 * ∑ i, ∑ j, H i j * ∫ r, K r * (r i * r j))|
      ≤ C * ∫ r, |K r| * ‖r‖ ^ 3 := by
  have eT : (fun r => K r * taylor2Vec q0 g H r) = fun r => q0 * K r - ∑ i, g i * (K r * r i)
      + 1 / 2 * ∑ i, ∑ j, H i j * (K r * (r i * r j)) := by
    funext r
    simp only [taylor2Vec, Fin.sum_univ_three]
    ring
  have i0 : Integrable fun r => q0 * K r := hK.const_mul q0
  have i1 : Integrable fun r => ∑ i, g i * (K r * r i) :=
    integrable_finset_sum _ fun i _ => (hK1 i).const_mul (g i)
  have i2 : Integrable fun r => ∑ i, ∑ j, H i j * (K r * (r i * r j)) :=
    integrable_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun j _ => (hK2 i j).const_mul (H i j)
  have hA : Integrable fun r => q0 * K r - ∑ i, g i * (K r * r i) := i0.sub i1
  have hB : Integrable fun r => 1 / 2 * ∑ i, ∑ j, H i j * (K r * (r i * r j)) :=
    i2.const_mul (1 / 2)
  have hKT : Integrable fun r => K r * taylor2Vec q0 g H r := by
    rw [eT]
    exact hA.add hB
  have j1 : ∫ r, ∑ i, g i * (K r * r i) = ∑ i, g i * ∫ r, K r * r i := by
    rw [integral_finset_sum _ fun i _ => (hK1 i).const_mul (g i)]
    simp only [integral_mul_left]
  have j2 : ∫ r, ∑ i, ∑ j, H i j * (K r * (r i * r j))
      = ∑ i, ∑ j, H i j * ∫ r, K r * (r i * r j) := by
    rw [integral_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun j _ => (hK2 i j).const_mul (H i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hK2 i j).const_mul (H i j)]
    simp only [integral_mul_left]
  have hint : ∫ r, K r * taylor2Vec q0 g H r = q0 * (∫ r, K r) - ∑ i, g i * (∫ r, K r * r i)
      + 1 / 2 * ∑ i, ∑ j, H i j * ∫ r, K r * (r i * r j) := by
    rw [eT, integral_add hA hB, integral_sub i0 i1, integral_mul_left, integral_mul_left, j1, j2]
  rw [← hint, ← integral_sub hKq hKT]
  calc |∫ r, (K r * q (x - r) - K r * taylor2Vec q0 g H r)|
      ≤ ∫ r, |K r * q (x - r) - K r * taylor2Vec q0 g H r| := by
        have hn : ‖∫ r, (K r * q (x - r) - K r * taylor2Vec q0 g H r)‖
            ≤ ∫ r, ‖K r * q (x - r) - K r * taylor2Vec q0 g H r‖ :=
          norm_integral_le_integral_norm _
        simpa only [Real.norm_eq_abs] using hn
    _ ≤ ∫ r, C * (|K r| * ‖r‖ ^ 3) := by
        refine integral_mono (hKq.sub hKT).abs (hK3.const_mul C) fun r => ?_
        show |K r * q (x - r) - K r * taylor2Vec q0 g H r| ≤ C * (|K r| * ‖r‖ ^ 3)
        rw [← mul_sub, abs_mul]
        calc |K r| * |q (x - r) - taylor2Vec q0 g H r| ≤ |K r| * (C * ‖r‖ ^ 3) :=
              mul_le_mul_of_nonneg_left (hq r) (abs_nonneg _)
          _ = C * (|K r| * ‖r‖ ^ 3) := by ring
    _ = C * ∫ r, |K r| * ‖r‖ ^ 3 := integral_mul_left C _

/-- Exercise 12.43, Eq. (12.251): for a normalized kernel with `Kᵢ = 0` and
`Kᵢⱼ = β_Dh²δᵢⱼ` (Eqs. (12.243)–(12.244)), the bias of the kernel estimate is
`B_Q = ∫ K⟨Q|x − r⟩ dr − ⟨Q|x⟩ = ½β_Dh²∇²⟨Q|x⟩` up to the third-moment remainder
`C∫|K||r|³ dr` (which is `O(h³)` for `K(r) = h^{−D}K₁(r/h)`; `O(h⁴)` for symmetric kernels and
smoother means). -/
theorem kernel_bias_isotropic (K q : Vec → ℝ) (x : Vec) (q0 C βh2 : ℝ) (g : Vec) (H : Ten)
    (hq : ∀ r, |q (x - r) - taylor2Vec q0 g H r| ≤ C * ‖r‖ ^ 3)
    (hK : Integrable K) (hK1 : ∀ i, Integrable fun r => K r * r i)
    (hK2 : ∀ i j, Integrable fun r => K r * (r i * r j))
    (hK3 : Integrable fun r => |K r| * ‖r‖ ^ 3) (hKq : Integrable fun r => K r * q (x - r))
    (m0 : ∫ r, K r = 1) (m1 : ∀ i, ∫ r, K r * r i = 0)
    (m2 : ∀ i j, ∫ r, K r * (r i * r j) = βh2 * kd i j) :
    |(∫ r, K r * q (x - r)) - (q0 + 1 / 2 * βh2 * (H 0 0 + H 1 1 + H 2 2))|
      ≤ C * ∫ r, |K r| * ‖r‖ ^ 3 := by
  have h := kernel_bias K q x q0 C g H hq hK hK1 hK2 hK3 hKq
  have e : q0 * (∫ r, K r) - ∑ i, g i * (∫ r, K r * r i)
      + 1 / 2 * ∑ i, ∑ j, H i j * ∫ r, K r * (r i * r j)
      = q0 + 1 / 2 * βh2 * (H 0 0 + H 1 1 + H 2 2) := by
    simp only [m0, m1, m2, mul_zero, Finset.sum_const_zero, sub_zero, mul_one, Fin.sum_univ_three,
      pope_idx]
    ring
  rw [e] at h
  exact h

/-! ### Wall boundary conditions and the velocity–frequency model -/

/-- Exercise 12.46, Eq. (12.271): for a standardized Gaussian wall-normal velocity, the mean of
the velocity of the particles moving away from the wall (`V > 0`, the reflected particles
`V*_R = −V*_I`) is `(2/π)^{1/2}`; for variance `v²`, `−⟨V*_I⟩ = ⟨V*_R⟩ = v(2/π)^{1/2}
= (2v²/π)^{1/2}`. -/
theorem reflected_velocity_mean (v : ℝ) (hv : 0 ≤ v) :
    (∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2))
        / (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * y ^ 2)) = Real.sqrt (2 / π)
      ∧ v * Real.sqrt (2 / π) = Real.sqrt (2 * v ^ 2 / π) := by
  constructor
  · have h1 : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2) = 1 := by
      have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y => -Real.exp (-(1 / 2) * y ^ 2))
          (y ^ 1 * Real.exp (-(1 / 2) * y ^ 2)) y := by
        intro y _
        have h := (((hasDerivAt_pow 2 y).const_mul (-(1 / 2))).exp).neg
        refine h.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
      have hlim : Tendsto (fun y : ℝ => -Real.exp (-(1 / 2) * y ^ 2)) atTop (𝓝 0) := by
        have h := (Ch03.tendsto_gauss_pow_atTop 0).neg
        simp only [pow_zero, one_mul, neg_zero] at h
        exact h
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
        (Ch03.integrable_gauss_pow 1).integrableOn hlim
      simp only [pow_one] at h
      rw [h]
      simp
    have h0 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * y ^ 2) = Real.sqrt (2 * π) / 2 := by
      rw [integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hp : (0 : ℝ) ≤ 2 / π := by positivity
    have hs0 : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 / π) * Real.sqrt (2 * π) = 2 := by
      rw [← Real.sqrt_mul hp, show 2 / π * (2 * π) = (2 : ℝ) ^ 2 by field_ring,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1, h0, div_div_eq_mul_div, one_mul, div_eq_iff hs0]
    exact hsq.symm
  · rw [show 2 * v ^ 2 / π = v ^ 2 * (2 / π) by ring, Real.sqrt_mul (sq_nonneg v),
      Real.sqrt_sq hv]

/-- Eq. (12.283): the elliptic-relaxation model of Dreeben and Pope for the GLM coefficients,
`gᵢⱼ − L_D∇²(L_D gᵢⱼ) = k(Ḡᵢⱼ + ½⟨ω⟩δᵢⱼ)`. -/
def IsEllipticRelaxation {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (LD kk ωm : F) (Gbar g : Fin 3 → Fin 3 → F) : Prop :=
  ∀ i j, g i j - LD * K.lap (LD * g i j) = kk * (Gbar i j + cst (1 / 2) * ωm * cst (kd i j))

/-- Eqs. (12.283)–(12.284): where the elliptic term is negligible and `ε = k⟨ω⟩`,
`Gᵢⱼ = (gᵢⱼ − ½εδᵢⱼ)/k` (Eq. (12.284)) reduces to the local model `Ḡᵢⱼ`. -/
theorem elliptic_relaxation_local {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (LD kk ωm ε kinv : F) (Gbar g : Fin 3 → Fin 3 → F) (h : IsEllipticRelaxation K LD kk ωm Gbar g)
    (hlap : ∀ i j, K.lap (LD * g i j) = 0) (hε : ε = kk * ωm) (hk : kk * kinv = 1) (i j : Fin 3) :
    (g i j - cst (1 / 2) * ε * cst (kd i j)) * kinv = Gbar i j := by
  have h1 := h i j
  rw [hlap, mul_zero, sub_zero] at h1
  rw [h1, hε]
  linear_combination Gbar i j * hk

/-- Eq. (12.288): at the wall (`k = 0`) the Dreeben–Pope relation (12.287) gives `ε₀ = νC_T²ω₀²`;
with `ε₀ = 2ν(∂k^{1/2}/∂y)²` (Eq. (11.160)) and `d = ∂k^{1/2}/∂y ≥ 0`,
`ω₀ = 2^{1/2}d/C_T = C_T⁻¹∂(2k)^{1/2}/∂y` (with Pope's correction `(2k)^{1/2}`). -/
theorem wall_frequency (ν CT ω d : ℝ) (hν : 0 < ν) (hC : 0 < CT) (hω : 0 ≤ ω) (hd : 0 ≤ d)
    (hε : dreebenPopeEps ω 0 ν CT = 2 * ν * d ^ 2) : ω = Real.sqrt 2 * d / CT := by
  simp only [dreebenPopeEps] at hε
  have h0 : ν * ((CT * ω) ^ 2 - (Real.sqrt 2 * d) ^ 2) = 0 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linear_combination hε
  have h1 : (CT * ω) ^ 2 = (Real.sqrt 2 * d) ^ 2 := by
    have := (mul_eq_zero.mp h0).resolve_left hν.ne'
    linarith
  have h2 : CT * ω = Real.sqrt 2 * d := by
    have e := Real.sqrt_sq (mul_nonneg hC.le hω)
    rw [h1, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hd)] at e
    exact e.symm
  rw [eq_div_iff hC.ne']
  linarith

/-- Eq. (12.289): the wall boundary condition `f̄(V, θ; x₁, 0, x₃, t) = δ(V)f°_ω(θ)` for the
velocity–frequency joint PDF — the product of the Dirac measure at `V = 0` (no slip and
impermeability) and the frequency distribution `ν_ω` (the gamma distribution with mean
`ω₀`). -/
def wallJointMeasure (νω : Measure ℝ) : Measure (Vec × ℝ) := (Measure.dirac (0 : Vec)).prod νω

/-- Eq. (12.289): at the wall, means are means over the frequency alone with `V = 0`,
`∫∫ g(V, θ)f̄ dV dθ = ∫ g(0, θ)f°_ω(θ) dθ`. -/
theorem wall_joint_mean (νω : Measure ℝ) [SFinite νω] (g : Vec × ℝ → ℝ)
    (hg : Integrable g (wallJointMeasure νω)) :
    ∫ z, g z ∂(wallJointMeasure νω) = ∫ θ, g (0, θ) ∂νω := by
  unfold wallJointMeasure at hg ⊢
  rw [integral_prod g hg, integral_dirac]

/-! ### Velocity–wavevector models -/

/-- Eq. (12.299) (in one dimension): the Reynolds stress is the sum over modes of the products
of the Fourier coefficients, `⟨uᵢuⱼ⟩ = ∑_κ û*ᵢ(κ)ûⱼ(κ)` — the box average of `u*ᵢuⱼ` for
finite Fourier series (Eq. (6.168) at zero separation). -/
theorem reynolds_from_modes (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c d : ℤ → ℂ) :
    1 / (L : ℂ) * ∫ x in (0 : ℝ)..L,
        starRingEnd ℂ (∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n / L * x))
          * ∑ m ∈ S, d m * Complex.exp (2 * π * Complex.I * m / L * x)
      = ∑ n ∈ S, starRingEnd ℂ (c n) * d n := by
  have h := Ch06.box_average_correlation L hL S c d 0
  simp only [add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  exact h

/-- Eq. (12.307): the coefficient of the velocity–wavevector model for homogeneous turbulence,
`G*ᵢⱼ = (ε/k)[−(½ + ¾C₀)δᵢⱼ + α₂(bᵢⱼ − b²δᵢⱼ)] + 2e*ᵢe*ₗ∂⟨U_l⟩/∂xⱼ`, with `b² = bₚqbₚq`. -/
def vspG (ε kk C0 α2 : ℝ) (b dU : Ten) (e : Vec) : Ten :=
  fun i j => ε / kk * (-(1 / 2 + 3 / 4 * C0) * kd i j
    + α2 * (b i j - (∑ p, ∑ q, b p q * b p q) * kd i j)) + 2 * e i * ∑ l, e l * dU l j

/-- Eq. (12.306): the drift `(G*ᵢⱼ − ∂⟨Uᵢ⟩/∂xⱼ)u*ⱼ` of the velocity–wavevector model (whose
diffusion is `(C₀ε)^{1/2}dWᵢ`). -/
def vspDrift (Gs dU : Ten) (u : Vec) (i : Fin 3) : ℝ := ∑ j, (Gs i j - dU i j) * u j

/-- Eqs. (12.300), (12.306)–(12.307): for a particle with `e*·u* = 0`, the rapid-pressure part of
`G*` does no work, `u*ᵢ(2e*ᵢe*ₗ∂⟨U_l⟩/∂xⱼ)u*ⱼ = 0`; and the nonlinear return-to-isotropy term
does not change the kinetic energy, `(bᵢⱼ − b²δᵢⱼ)⟨uᵢuⱼ⟩ = 0` for
`⟨uᵢuⱼ⟩ = 2k(bᵢⱼ + δᵢⱼ/3)` with `bᵢᵢ = 0`. -/
theorem vsp_energy (b R dU : Ten) (e u : Vec) (kk : ℝ) (heu : ∑ i, e i * u i = 0)
    (htr : tr b = 0) (hR : ∀ i j, R i j = 2 * kk * (b i j + kd i j / 3)) :
    ∑ i, ∑ j, u i * (2 * e i * ∑ l, e l * dU l j) * u j = 0
      ∧ ∑ i, ∑ j, (b i j - (∑ p, ∑ q, b p q * b p q) * kd i j) * R i j = 0 := by
  constructor
  · have e1 : ∑ i, ∑ j, u i * (2 * e i * ∑ l, e l * dU l j) * u j
        = 2 * (∑ i, e i * u i) * ∑ j, (∑ l, e l * dU l j) * u j := by
      simp only [Fin.sum_univ_three]
      ring
    rw [e1, heu, mul_zero, zero_mul]
  · simp only [tr, Fin.sum_univ_three] at htr
    simp only [hR, Fin.sum_univ_three, pope_idx]
    linear_combination (2 * kk * (1 / 3 - (b 0 0 * b 0 0 + b 0 1 * b 0 1 + b 0 2 * b 0 2
      + (b 1 0 * b 1 0 + b 1 1 * b 1 1 + b 1 2 * b 1 2)
      + (b 2 0 * b 2 0 + b 2 1 * b 2 1 + b 2 2 * b 2 2)))) * htr

/-- Eq. (12.308): a general diffusion process for the wavevector over a time step,
`e*′ = e* + EΔt + BΔW + B′ΔW′`, with `W′` independent of the Wiener process `W` of the velocity
equation. -/
def IsWavevectorStep (E : Vec) (B B' : Ten) (e e' ΔW ΔW' : Vec) (Δt : ℝ) : Prop :=
  ∀ i, e' i = e i + E i * Δt + ∑ j, B i j * ΔW j + ∑ j, B' i j * ΔW' j

/-! ### The scalar flux -/

/-- Exercise 12.58, Eqs. (12.356)–(12.357): subtracting `⟨φ_β⟩` times the mean-momentum
equation and `⟨Uⱼ⟩` times the mean-scalar equation from the mixed-moment equation (12.356),
with the decompositions `⟨Uⱼφ_β⟩ = ⟨Uⱼ⟩⟨φ_β⟩ + ⟨uⱼφ′_β⟩` and
`⟨UᵢUⱼφ_β⟩ = ⟨Uᵢ⟩⟨Uⱼ⟩⟨φ_β⟩ + ⟨Uᵢ⟩⟨uⱼφ′⟩ + ⟨Uⱼ⟩⟨uᵢφ′⟩ + ⟨φ_β⟩⟨uᵢuⱼ⟩ + ⟨uᵢuⱼφ′⟩`, and using
continuity, gives the model scalar-flux equation
`D̄⟨uⱼφ′⟩/D̄t + ∂⟨uᵢuⱼφ′⟩/∂xᵢ + ⟨uᵢuⱼ⟩∂⟨φ⟩/∂xᵢ + ⟨uᵢφ′⟩∂⟨Uⱼ⟩/∂xᵢ − ⟨uⱼS⟩ = RHS`
(for the GLM and IEM, `RHS = (Gⱼₗ − ½C_φ(ε/k)δⱼₗ)⟨uₗφ′⟩`). Here `w = ⟨uφ′⟩`, `T = ⟨uuφ′⟩`,
`US = ⟨UⱼS⟩`, `uS = ⟨uⱼS⟩`, and `ρinv * dP j = ρ⁻¹∂⟨p⟩/∂xⱼ`. -/
theorem scalar_flux_equation {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (U w : Fin 3 → F) (R T : Fin 3 → Fin 3 → F) (Φ S US uS ρinv RHS : F) (dP : Fin 3 → F)
    (j : Fin 3) (hcont : ∑ i, K.dx i (U i) = 0)
    (hmom : K.dt (U j) + ∑ i, K.dx i (U i * U j + R i j) + ρinv * dP j = 0)
    (hscal : K.dt Φ + ∑ i, K.dx i (U i * Φ + w i) - S = 0)
    (hmix : K.dt (U j * Φ + w j)
        + ∑ i, K.dx i (U i * U j * Φ + U i * w j + U j * w i + Φ * R i j + T i j)
        + Φ * ρinv * dP j - US = RHS)
    (huS : uS = US - U j * S) :
    K.dt (w j) + ∑ i, U i * K.dx i (w j) + ∑ i, K.dx i (T i j) + ∑ i, R i j * K.dx i Φ
      + ∑ i, w i * K.dx i (U j) - uS = RHS := by
  simp only [map_add, FieldCalculus.dt_mul, FieldCalculus.dx_mul, Fin.sum_univ_three]
    at hcont hmom hscal hmix ⊢
  rw [huS]
  linear_combination hmix - Φ * hmom - U j * hscal - (w j - U j * Φ) * hcont

end PopeTF.Ch12
