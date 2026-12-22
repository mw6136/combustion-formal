import PopeTF.Ch05.Energy
import PopeTF.Ch05.FreeShear

/-!
# Kinetic-energy and scalar-variance budgets (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Every budget equation here is *derived*: from the Navier–Stokes equations
(`FieldCalculus.IsNS`) or the scalar conservation equation (`FieldCalculus.IsScalar`), together
with the defining properties of a Reynolds average (`ReynoldsAvg`). No closure assumption enters.
Apart from homogeneity (Exercise 5.40), stated as the vanishing of the spatial derivatives of the
relevant means, the only extra inputs are the divergence theorem in `energy_control_volume`
(hypothesis `gauss`) and, in `cauchy_energy`, the general momentum equation, Eq. (5.111), with a
symmetric stress.

## Main results

* `matD_half_dot`, `energy_material` — `D(½VⱼVⱼ)/Dt = Vⱼ DVⱼ/Dt`, and for a solenoidal velocity
  `U · DU/Dt = DE/Dt = ∂E/∂t + ∇ · (UE)`, Exercise 5.14, Eq. (5.110).
* `cauchy_energy`, `newtonianStress`, `newtonian_momentum`, `newtonian_energy` — the
  kinetic-energy equation for a symmetric stress tensor and for the Newtonian stress
  `τᵢⱼ = −pδᵢⱼ + 2ρνSᵢⱼ`, Eqs. (5.111)–(5.115).
* `energy_control_volume` — the kinetic-energy balance of a fixed control volume (the
  divergence theorem as a hypothesis), Eq. (5.118).
* `velocity_laplacian`, `energy_eq_alt`, `strain_rot_squares` — the alternative form of the
  kinetic-energy equation, with the flux `T = Up/ρ − ν∇E`, and the squares `2SᵢⱼSᵢⱼ` and
  `2ΩᵢⱼΩᵢⱼ`, Exercises 5.15–5.16, Eqs. (5.119)–(5.123).
* `mean_material`, `avg_dissip`, `mean_energy_full` — the mean of a material derivative, the
  split of the mean dissipation into `ε̄ + ε`, and the mean kinetic-energy equation
  `D̄⟨E⟩/D̄t + ∇ · ⟨uE + T⟩ = −ε̄ − ε`, Exercise 5.18, Eqs. (5.124)–(5.128).
* `mean_strain`, `fl_strain` — the mean and fluctuating rates of strain are those of the mean
  and fluctuating velocities, Eqs. (5.129)–(5.130).
* `fluct_conservative`, `fluct_eq`, `fluct_eq_mean`, `tke_pointwise`, `tke_equation` — the
  equation of the fluctuating velocity and the turbulent-kinetic-energy equation
  `D̄k/D̄t + ∇ · T′ = P − ε`, Exercise 5.20, Eqs. (5.137)–(5.140) (and Eq. (10.35)).
* `pseudoDissip`, `visc_flux_form` — the pseudo-dissipation `ε̃` and the viscous term
  `νuᵢ∇²uᵢ` in flux form, Eqs. (5.159), (5.163).
* `homogeneous_material`, `homogeneous_pressure`, `homogeneous_viscous`,
  `homogeneous_tke` — the turbulent-kinetic-energy equation `dk/dt = P − ε` of homogeneous
  turbulence, Exercise 5.40, Eqs. (5.264)–(5.268).
* `scalar_decomp`, `scalar_fluct_eq`, `scalar_variance_pointwise`, `scalar_variance_eq` — the
  equation of the scalar fluctuation and the scalar-variance equation
  `D̄⟨φ′²⟩/D̄t + ∇ · T_φ = P_φ − ε_φ`, Exercise 5.44, Eqs. (5.281)–(5.284), (5.296)–(5.297).
-/

noncomputable section

namespace PopeTF.Ch05

open FieldCalculus

section Pointwise

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- `D(½VⱼVⱼ)/Dt = Vⱼ DVⱼ/Dt` for any convecting velocity `U`. -/
theorem matD_half_dot (U V : Fin 3 → F) :
    K.matD U (cst (1 / 2) * ∑ j, V j * V j) = ∑ j, V j * K.matD U (V j) := by
  simp only [FieldCalculus.matD, FieldCalculus.adv, K.dt_cst_mul, K.dx_cst_mul, K.half_dt_dot,
    K.half_dx_dot]
  simp only [Fin.sum_univ_three]
  ring

/-- Exercise 5.14, Eq. (5.110): for a solenoidal velocity,
`U · DU/Dt = DE/Dt = ∂E/∂t + ∇ · (UE)` with `E = ½UᵢUᵢ`. -/
theorem energy_material (U : Fin 3 → F) (hU : K.div U = 0) :
    ∑ j, U j * K.matD U (U j) = K.matD U (kineticE U) ∧
      K.matD U (kineticE U) = K.dt (kineticE U) + ∑ i, K.dx i (U i * kineticE U) := by
  refine ⟨(matD_half_dot K U U).symm, ?_⟩
  rw [FieldCalculus.matD, K.adv_conservative U hU]

/-- Eq. (5.113): the stress tensor of a Newtonian fluid, `τᵢⱼ = −pδᵢⱼ + 2ρνSᵢⱼ`. -/
def newtonianStress (ν ρ : ℝ) (U : Fin 3 → F) (p : F) (i j : Fin 3) : F :=
  -(p * cst (kd i j)) + 2 * cst ρ * cst ν * K.strain U i j

/-- The Newtonian stress (5.113) is symmetric. -/
theorem newtonianStress_symm (ν ρ : ℝ) (U : Fin 3 → F) (p : F) (i j : Fin 3) :
    newtonianStress K ν ρ U p i j = newtonianStress K ν ρ U p j i := by
  simp only [newtonianStress, FieldCalculus.strain]
  rw [kd_comm i j]
  ring

/-- Exercise 5.14, Eqs. (5.111)–(5.112): if the momentum equation is `ρ DUⱼ/Dt = ∂τᵢⱼ/∂xᵢ`
(5.111) with a symmetric stress tensor `τ`, then `ρ DE/Dt − ∂(Uⱼτᵢⱼ)/∂xᵢ = −Sᵢⱼτᵢⱼ` (5.112). -/
theorem cauchy_energy (ρ : ℝ) (U : Fin 3 → F) (τ : Fin 3 → Fin 3 → F)
    (hτ : ∀ i j, τ i j = τ j i) (hmom : ∀ j, cst ρ * K.matD U (U j) = ∑ i, K.dx i (τ i j)) :
    cst ρ * K.matD U (kineticE U) - ∑ i, K.dx i (∑ j, U j * τ i j)
      = -∑ i, ∑ j, K.strain U i j * τ i j := by
  rw [kineticE, matD_half_dot]
  have m0 := hmom 0
  have m1 := hmom 1
  have m2 := hmom 2
  have s01 := hτ 0 1
  have s02 := hτ 0 2
  have s12 := hτ 1 2
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  field_expand at m0 m1 m2 ⊢
  linear_combination U 0 * m0 + U 1 * m1 + U 2 * m2 + ((K.dx 1 (U 0))
      - (K.dx 1 (U 0)) * (cst (1 / 2)) - (K.dx 0 (U 1)) * (cst (1 / 2))) * s01
    + ((K.dx 2 (U 0)) - (K.dx 2 (U 0)) * (cst (1 / 2)) - (K.dx 0 (U 2)) * (cst (1 / 2))) * s02
    + ((K.dx 2 (U 1)) - (K.dx 2 (U 1)) * (cst (1 / 2)) - (K.dx 1 (U 2)) * (cst (1 / 2))) * s12
    + ((K.dx 0 (U 0)) * (τ 0 0) + (K.dx 1 (U 0)) * (τ 0 1) + (K.dx 2 (U 0)) * (τ 0 2)
    + (K.dx 0 (U 1)) * (τ 0 1) + (K.dx 1 (U 1)) * (τ 1 1) + (K.dx 2 (U 1)) * (τ 1 2)
    + (K.dx 0 (U 2)) * (τ 0 2) + (K.dx 1 (U 2)) * (τ 1 2) + (K.dx 2 (U 2)) * (τ 2 2)) * hh

/-- Eq. (5.111) for a Newtonian fluid: with the stress (5.113) and `∇ · U = 0`, the
Navier–Stokes equations are `ρ DUⱼ/Dt = ∂τᵢⱼ/∂xᵢ`. -/
theorem newtonian_momentum {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F}
    (h : K.IsNS ν ρ U p) :
    ∀ j, cst ρ * K.matD U (U j) = ∑ i, K.dx i (newtonianStress K ν ρ U p i j) := by
  have hrr : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  refine fin3_ind ?_ ?_ ?_
  · have m := h.mom 0
    have hx := congrArg (K.dx 0) h.cont
    simp only [newtonianStress]
    field_expand at m hx ⊢
    linear_combination cst ρ * m - K.dx 0 p * hrr - 2 * cst ρ * cst ν * cst (1 / 2) * hx
      + (- (K.dx 0 (K.dx 0 (U 0))) * (cst ν) * (cst ρ)
      - (K.dx 1 (K.dx 1 (U 0))) * (cst ν) * (cst ρ)
      - (K.dx 2 (K.dx 2 (U 0))) * (cst ν) * (cst ρ)) * hh
  · have m := h.mom 1
    have hx := congrArg (K.dx 1) h.cont
    simp only [newtonianStress]
    field_expand at m hx ⊢
    linear_combination cst ρ * m - K.dx 1 p * hrr - 2 * cst ρ * cst ν * cst (1 / 2) * hx
      + (- (K.dx 0 (K.dx 0 (U 1))) * (cst ν) * (cst ρ)
      - (K.dx 1 (K.dx 1 (U 1))) * (cst ν) * (cst ρ)
      - (K.dx 2 (K.dx 2 (U 1))) * (cst ν) * (cst ρ)) * hh
  · have m := h.mom 2
    have hx := congrArg (K.dx 2) h.cont
    simp only [newtonianStress]
    field_expand at m hx ⊢
    linear_combination cst ρ * m - K.dx 2 p * hrr - 2 * cst ρ * cst ν * cst (1 / 2) * hx
      + (- (K.dx 0 (K.dx 0 (U 2))) * (cst ν) * (cst ρ)
      - (K.dx 1 (K.dx 1 (U 2))) * (cst ν) * (cst ρ)
      - (K.dx 2 (K.dx 2 (U 2))) * (cst ν) * (cst ρ)) * hh

/-- Exercise 5.14, Eqs. (5.112)–(5.115) for a Newtonian fluid: with the stress (5.113),
`−Sᵢⱼτᵢⱼ = −2ρνSᵢⱼSᵢⱼ` (as `∇ · U = 0`), so Eq. (5.112) becomes
`ρ DE/Dt − ∂(Uⱼτᵢⱼ)/∂xᵢ = −2ρνSᵢⱼSᵢⱼ`: the kinetic-energy equation (5.114) with the flux
`Tᵢ = −Uⱼτᵢⱼ/ρ = Uᵢp/ρ − 2νUⱼSᵢⱼ` (5.115), multiplied by `ρ`. -/
theorem newtonian_energy {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    cst ρ * K.matD U (kineticE U) - ∑ i, K.dx i (∑ j, U j * newtonianStress K ν ρ U p i j)
      = -(cst ρ * dissip K ν U) := by
  rw [cauchy_energy K ρ U (newtonianStress K ν ρ U p) (newtonianStress_symm K ν ρ U p)
    (newtonian_momentum K hρ h)]
  have hc := h.cont
  simp only [newtonianStress, dissip]
  field_expand at hc ⊢
  linear_combination 2 * p * cst (1 / 2) * hc

/-- Eq. (5.118): integrated over a fixed control volume `V` with bounding surface `A`,
`d/dt ∫_V E dV + ∮_A (UE + T) · n dA = −∫_V 2νSᵢⱼSᵢⱼ dV`. The volume integral is a linear
functional `vol`, the integral of the outward normal flux over the surface is `surf`, and the
divergence theorem `vol (∇ · G) = surf G` is the hypothesis `gauss`; for a fixed volume the rate
of change of `∫_V E dV` is `vol (∂E/∂t)`. -/
theorem energy_control_volume {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (vol : F →ₗ[ℝ] ℝ) (surf : (Fin 3 → F) → ℝ) (gauss : ∀ G, vol (K.div G) = surf G) :
    vol (K.dt (kineticE U))
      + surf (fun i => U i * kineticE U
          + (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j))
      = -vol (dissip K ν U) := by
  have e : K.matD U (kineticE U)
      + ∑ i, K.dx i (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j)
      = -dissip K ν U := energy_eq K h
  have m := (energy_material K U h.cont).2
  have e2 : K.dt (kineticE U) + K.div (fun i => U i * kineticE U
      + (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j)) = -dissip K ν U := by
    rw [FieldCalculus.div]
    simp only [map_add, Finset.sum_add_distrib]
    rw [← add_assoc, ← m]
    exact e
  have h2 := congrArg vol e2
  rw [map_add, map_neg, gauss] at h2
  exact h2

/-- `∇²(cf) = c∇²f` for a constant `c`. -/
theorem lap_cst_mul (c : ℝ) (f : F) : K.lap (cst c * f) = cst c * K.lap f := by
  simp only [FieldCalculus.lap, K.dx_cst_mul, Finset.mul_sum]

/-- Exercise 5.15, Eq. (5.119): `U · ∇²U = ∇²E − (∂Uᵢ/∂xⱼ)(∂Uᵢ/∂xⱼ)`. -/
theorem velocity_laplacian (U : Fin 3 → F) :
    ∑ i, U i * K.lap (U i) = K.lap (kineticE U) - ∑ i, ∑ j, K.dx j (U i) * K.dx j (U i) := by
  rw [laplacian_identity K U, kineticE, lap_cst_mul]

/-- Exercise 5.15, Eqs. (5.120)–(5.121): the alternative form of the kinetic-energy equation,
`DE/Dt + ∇ · T = −ν (∂Uᵢ/∂xⱼ)(∂Uᵢ/∂xⱼ)` with the flux `T = Up/ρ − ν∇E`. -/
theorem energy_eq_alt {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    K.matD U (kineticE U) + ∑ i, K.dx i (U i * p * cst ρ⁻¹ - cst ν * K.dx i (kineticE U))
      = -(cst ν * ∑ i, ∑ j, K.dx j (U i) * K.dx j (U i)) := by
  rw [kineticE, matD_half_dot]
  have m0 := h.mom 0
  have m1 := h.mom 1
  have m2 := h.mom 2
  have hc := h.cont
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  field_expand at m0 m1 m2 hc ⊢
  linear_combination U 0 * m0 + U 1 * m1 + U 2 * m2 + cst ρ⁻¹ * p * hc
    + (- (U 0) * (K.dx 0 (K.dx 0 (U 0))) * (cst ν) - (U 0) * (K.dx 1 (K.dx 1 (U 0))) * (cst ν)
    - (U 0) * (K.dx 2 (K.dx 2 (U 0))) * (cst ν) - (K.dx 0 (U 0)) * (K.dx 0 (U 0)) * (cst ν)
    - (K.dx 1 (U 0)) * (K.dx 1 (U 0)) * (cst ν) - (K.dx 2 (U 0)) * (K.dx 2 (U 0)) * (cst ν)
    - (U 1) * (K.dx 0 (K.dx 0 (U 1))) * (cst ν) - (U 1) * (K.dx 1 (K.dx 1 (U 1))) * (cst ν)
    - (U 1) * (K.dx 2 (K.dx 2 (U 1))) * (cst ν) - (K.dx 0 (U 1)) * (K.dx 0 (U 1)) * (cst ν)
    - (K.dx 1 (U 1)) * (K.dx 1 (U 1)) * (cst ν) - (K.dx 2 (U 1)) * (K.dx 2 (U 1)) * (cst ν)
    - (U 2) * (K.dx 0 (K.dx 0 (U 2))) * (cst ν) - (U 2) * (K.dx 1 (K.dx 1 (U 2))) * (cst ν)
    - (U 2) * (K.dx 2 (K.dx 2 (U 2))) * (cst ν) - (K.dx 0 (U 2)) * (K.dx 0 (U 2)) * (cst ν)
    - (K.dx 1 (U 2)) * (K.dx 1 (U 2)) * (cst ν) - (K.dx 2 (U 2)) * (K.dx 2 (U 2)) * (cst ν)) * hh

/-- Exercise 5.16, Eqs. (5.122)–(5.123):
`2SᵢⱼSᵢⱼ = (∂Uᵢ/∂xⱼ)(∂Uᵢ/∂xⱼ) + (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ)` and
`2ΩᵢⱼΩᵢⱼ = (∂Uᵢ/∂xⱼ)(∂Uᵢ/∂xⱼ) − (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ)`. -/
theorem strain_rot_squares (U : Fin 3 → F) :
    2 * ∑ i, ∑ j, K.strain U i j * K.strain U i j
        = ∑ i, ∑ j, K.dx j (U i) * K.dx j (U i) + ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j) ∧
      2 * ∑ i, ∑ j, K.rot U i j * K.rot U i j
        = ∑ i, ∑ j, K.dx j (U i) * K.dx j (U i) - ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j) := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  constructor
  · field_expand
    linear_combination (2 * (K.dx 0 (U 0)) * (K.dx 0 (U 0))
        + 4 * (K.dx 0 (U 0)) * (K.dx 0 (U 0)) * (cst (1 / 2)) + (K.dx 1 (U 0)) * (K.dx 1 (U 0))
        + 2 * (K.dx 1 (U 0)) * (K.dx 1 (U 0)) * (cst (1 / 2))
        + 2 * (K.dx 1 (U 0)) * (K.dx 0 (U 1))
        + 4 * (K.dx 1 (U 0)) * (K.dx 0 (U 1)) * (cst (1 / 2)) + (K.dx 2 (U 0)) * (K.dx 2 (U 0))
        + 2 * (K.dx 2 (U 0)) * (K.dx 2 (U 0)) * (cst (1 / 2))
        + 2 * (K.dx 2 (U 0)) * (K.dx 0 (U 2))
        + 4 * (K.dx 2 (U 0)) * (K.dx 0 (U 2)) * (cst (1 / 2)) + (K.dx 0 (U 1)) * (K.dx 0 (U 1))
        + 2 * (K.dx 0 (U 1)) * (K.dx 0 (U 1)) * (cst (1 / 2))
        + 2 * (K.dx 1 (U 1)) * (K.dx 1 (U 1))
        + 4 * (K.dx 1 (U 1)) * (K.dx 1 (U 1)) * (cst (1 / 2)) + (K.dx 2 (U 1)) * (K.dx 2 (U 1))
        + 2 * (K.dx 2 (U 1)) * (K.dx 2 (U 1)) * (cst (1 / 2))
        + 2 * (K.dx 2 (U 1)) * (K.dx 1 (U 2))
        + 4 * (K.dx 2 (U 1)) * (K.dx 1 (U 2)) * (cst (1 / 2)) + (K.dx 0 (U 2)) * (K.dx 0 (U 2))
        + 2 * (K.dx 0 (U 2)) * (K.dx 0 (U 2)) * (cst (1 / 2)) + (K.dx 1 (U 2)) * (K.dx 1 (U 2))
        + 2 * (K.dx 1 (U 2)) * (K.dx 1 (U 2)) * (cst (1 / 2))
        + 2 * (K.dx 2 (U 2)) * (K.dx 2 (U 2))
        + 4 * (K.dx 2 (U 2)) * (K.dx 2 (U 2)) * (cst (1 / 2))) * hh
  · field_expand
    linear_combination ((K.dx 1 (U 0)) * (K.dx 1 (U 0))
        + 2 * (K.dx 1 (U 0)) * (K.dx 1 (U 0)) * (cst (1 / 2))
        - 2 * (K.dx 1 (U 0)) * (K.dx 0 (U 1))
        - 4 * (K.dx 1 (U 0)) * (K.dx 0 (U 1)) * (cst (1 / 2)) + (K.dx 2 (U 0)) * (K.dx 2 (U 0))
        + 2 * (K.dx 2 (U 0)) * (K.dx 2 (U 0)) * (cst (1 / 2))
        - 2 * (K.dx 2 (U 0)) * (K.dx 0 (U 2))
        - 4 * (K.dx 2 (U 0)) * (K.dx 0 (U 2)) * (cst (1 / 2)) + (K.dx 0 (U 1)) * (K.dx 0 (U 1))
        + 2 * (K.dx 0 (U 1)) * (K.dx 0 (U 1)) * (cst (1 / 2)) + (K.dx 2 (U 1)) * (K.dx 2 (U 1))
        + 2 * (K.dx 2 (U 1)) * (K.dx 2 (U 1)) * (cst (1 / 2))
        - 2 * (K.dx 2 (U 1)) * (K.dx 1 (U 2))
        - 4 * (K.dx 2 (U 1)) * (K.dx 1 (U 2)) * (cst (1 / 2)) + (K.dx 0 (U 2)) * (K.dx 0 (U 2))
        + 2 * (K.dx 0 (U 2)) * (K.dx 0 (U 2)) * (cst (1 / 2)) + (K.dx 1 (U 2)) * (K.dx 1 (U 2))
        + 2 * (K.dx 1 (U 2)) * (K.dx 1 (U 2)) * (cst (1 / 2))) * hh

/-- Eq. (5.159): the pseudo-dissipation `ε̃ ≡ ν⟨(∂uᵢ/∂xⱼ)(∂uᵢ/∂xⱼ)⟩` (before averaging). -/
def pseudoDissip (ν : ℝ) (u : Fin 3 → F) : F := cst ν * ∑ i, ∑ j, K.dx j (u i) * K.dx j (u i)

/-- Exercise 5.26, Eq. (5.163): for solenoidal `u`,
`νuᵢ∇²uᵢ = νuᵢ ∂(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ)/∂xⱼ = 2ν ∂(uᵢsᵢⱼ)/∂xⱼ − 2νsᵢⱼsᵢⱼ`, whose mean is
`2ν ∂⟨uᵢsᵢⱼ⟩/∂xⱼ − ε`. -/
theorem visc_flux_form (ν : ℝ) (u : Fin 3 → F) (hu : K.div u = 0) :
    cst ν * ∑ i, u i * K.lap (u i)
        = cst ν * ∑ i, u i * ∑ j, K.dx j (K.dx j (u i) + K.dx i (u j)) ∧
      cst ν * ∑ i, u i * K.lap (u i)
        = 2 * cst ν * ∑ j, K.dx j (∑ i, u i * K.strain u i j) - dissip K ν u := by
  have hx0 := congrArg (K.dx 0) hu
  have hx1 := congrArg (K.dx 1) hu
  have hx2 := congrArg (K.dx 2) hu
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  constructor
  · field_expand at hx0 hx1 hx2 ⊢
    linear_combination -(cst ν) * (u 0 * hx0 + u 1 * hx1 + u 2 * hx2)
  · simp only [dissip]
    field_expand at hx0 hx1 hx2 ⊢
    linear_combination -(2 * cst (1 / 2) * cst ν) * (u 0 * hx0 + u 1 * hx1 + u 2 * hx2)
      + (4 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 0)) * (K.dx 0 (u 0))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 0)) * (K.dx 1 (u 0))
      + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 0)) * (K.dx 0 (u 1))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 0)) * (K.dx 2 (u 0))
      + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 0)) * (K.dx 0 (u 2))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 1)) * (K.dx 0 (u 1))
      + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 1)) * (K.dx 1 (u 1))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 1)) * (K.dx 2 (u 1))
      + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 1)) * (K.dx 1 (u 2))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 2)) * (K.dx 0 (u 2))
      + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 2)) * (K.dx 1 (u 2))
      + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 2)) * (K.dx 2 (u 2))
      - (cst ν) * (u 0) * (K.dx 0 (K.dx 0 (u 0))) - (cst ν) * (u 0) * (K.dx 1 (K.dx 1 (u 0)))
      - (cst ν) * (u 0) * (K.dx 2 (K.dx 2 (u 0))) - (cst ν) * (u 1) * (K.dx 0 (K.dx 0 (u 1)))
      - (cst ν) * (u 1) * (K.dx 1 (K.dx 1 (u 1))) - (cst ν) * (u 1) * (K.dx 2 (K.dx 2 (u 1)))
      - (cst ν) * (u 2) * (K.dx 0 (K.dx 0 (u 2))) - (cst ν) * (u 2) * (K.dx 1 (K.dx 1 (u 2)))
      - (cst ν) * (u 2) * (K.dx 2 (K.dx 2 (u 2)))) * hh

/-- Exercise 5.20: the pointwise identity behind the turbulent-kinetic-energy equation. If `u` is
solenoidal and obeys the fluctuation equation (5.138) with mean velocity `Ub`, Reynolds stresses
`R`, and fluctuating pressure `pf`, then
`D̄(½uⱼuⱼ)/D̄t + ∇ · T′ = −uᵢuⱼ ∂Ubᵢ/∂xⱼ − 2νsᵢⱼsᵢⱼ + uⱼ ∂Rᵢⱼ/∂xᵢ`, where `T′` is the flux (5.140)
before averaging. -/
theorem tke_pointwise (ν ρ : ℝ) (Ub u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (pf : F)
    (hu : K.div u = 0)
    (hfl : ∀ j, K.matD Ub (u j) = -(∑ i, u i * K.dx i (Ub j)) - ∑ i, u i * K.dx i (u j)
      + ∑ i, K.dx i (R i j) + cst ν * K.lap (u j) - cst ρ⁻¹ * K.dx j pf) :
    K.matD Ub (kineticE u) + ∑ i, K.dx i (tkeFlux K ν ρ u pf i)
      = -(∑ i, ∑ j, u i * u j * K.dx j (Ub i)) - dissip K ν u
        + ∑ j, u j * ∑ i, K.dx i (R i j) := by
  have f0 := hfl 0
  have f1 := hfl 1
  have f2 := hfl 2
  have hc := hu
  have hx0 := congrArg (K.dx 0) hu
  have hx1 := congrArg (K.dx 1) hu
  have hx2 := congrArg (K.dx 2) hu
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  simp only [kineticE, tkeFlux, dissip]
  field_expand at f0 f1 f2 hc hx0 hx1 hx2 ⊢
  linear_combination 2 * cst (1 / 2) * (u 0 * f0 + u 1 * f1 + u 2 * f2)
    + ((cst (1 / 2)) * (u 0) * (u 0) + (cst (1 / 2)) * (u 1) * (u 1)
    + (cst (1 / 2)) * (u 2) * (u 2) + pf * (cst ρ⁻¹)) * hc
    - 2 * cst (1 / 2) * cst ν * (u 0 * hx0 + u 1 * hx1 + u 2 * hx2)
    + (- (K.dx 0 (Ub 0)) * (u 0) * (u 0) - (K.dx 1 (Ub 0)) * (u 0) * (u 1)
    - (K.dx 2 (Ub 0)) * (u 0) * (u 2) - (K.dx 0 (Ub 1)) * (u 0) * (u 1)
    - (K.dx 1 (Ub 1)) * (u 1) * (u 1) - (K.dx 2 (Ub 1)) * (u 1) * (u 2)
    - (K.dx 0 (Ub 2)) * (u 0) * (u 2) - (K.dx 1 (Ub 2)) * (u 1) * (u 2)
    - (K.dx 2 (Ub 2)) * (u 2) * (u 2) + (K.dx 0 (R 0 0)) * (u 0) + (K.dx 0 (R 0 1)) * (u 1)
    + (K.dx 0 (R 0 2)) * (u 2) + (K.dx 1 (R 1 0)) * (u 0) + (K.dx 1 (R 1 1)) * (u 1)
    + (K.dx 1 (R 1 2)) * (u 2) + (K.dx 2 (R 2 0)) * (u 0) + (K.dx 2 (R 2 1)) * (u 1)
    + (K.dx 2 (R 2 2)) * (u 2) + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 0)) * (K.dx 0 (u 0))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 0)) * (K.dx 1 (u 0))
    + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 0)) * (K.dx 0 (u 1))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 0)) * (K.dx 2 (u 0))
    + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 0)) * (K.dx 0 (u 2))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 1)) * (K.dx 0 (u 1))
    + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 1)) * (K.dx 1 (u 1))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 1)) * (K.dx 2 (u 1))
    + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 1)) * (K.dx 1 (u 2))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 0 (u 2)) * (K.dx 0 (u 2))
    + 2 * (cst (1 / 2)) * (cst ν) * (K.dx 1 (u 2)) * (K.dx 1 (u 2))
    + 4 * (cst (1 / 2)) * (cst ν) * (K.dx 2 (u 2)) * (K.dx 2 (u 2))
    - (K.dx 0 pf) * (cst ρ⁻¹) * (u 0) - (K.dx 1 pf) * (cst ρ⁻¹) * (u 1)
    - (K.dx 2 pf) * (cst ρ⁻¹) * (u 2)) * hh

/-- The pointwise identity behind Eq. (5.281): if `g` obeys
`Dg/Dt = −uᵢ ∂φ̄/∂xᵢ + ∂Wᵢ/∂xᵢ + Γ∇²g`, then (using Eq. (5.298))
`D(g²)/Dt − ∇ · (Γ∇g²) = −2uᵢg ∂φ̄/∂xᵢ + 2g ∂Wᵢ/∂xᵢ − 2Γ∇g · ∇g`. -/
theorem scalar_variance_pointwise (Γ : ℝ) (U u W : Fin 3 → F) (g φb : F)
    (hg : K.matD U g = -(∑ i, u i * K.dx i φb) + ∑ i, K.dx i (W i) + cst Γ * K.lap g) :
    K.matD U (g * g) - ∑ i, K.dx i (cst Γ * K.dx i (g * g))
      = -(2 * ∑ i, u i * g * K.dx i φb) + 2 * g * ∑ i, K.dx i (W i) - scalarDissip K Γ g := by
  simp only [scalarDissip]
  field_expand at hg ⊢
  linear_combination 2 * g * hg

end Pointwise

section Averaged

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (A : ReynoldsAvg K)

/-- `⟨2f⟩ = 2⟨f⟩`. -/
theorem avg_two_mul (f : F) : A.avg (2 * f) = 2 * A.avg f := by
  have e : (2 : F) * f = f + f := two_mul f
  rw [e, map_add, two_mul]

/-- `⟨2cf⟩ = 2c⟨f⟩` for a constant `c`. -/
theorem avg_two_cst_mul (c : ℝ) (f : F) : A.avg (2 * cst c * f) = 2 * cst c * A.avg f := by
  have e : (2 : F) * cst c * f = cst c * f + cst c * f := by ring
  rw [e, map_add, A.avg_cst_mul]
  ring

/-- The mean commutes with convection by a mean velocity: `⟨D̄f/D̄t⟩ = D̄⟨f⟩/D̄t`. -/
theorem avg_matD_mean (V : Fin 3 → F) (f : F) :
    A.avg (K.matD (fun i => A.avg (V i)) f) = K.matD (fun i => A.avg (V i)) (A.avg f) := by
  simp only [FieldCalculus.matD, FieldCalculus.adv, map_add, map_sum, A.avg_dt, A.avg_mul_avg,
    A.avg_dx]

/-- `⟨f ∂⟨g⟩/∂xⱼ⟩ = ⟨f⟩ ∂⟨g⟩/∂xⱼ`: mean gradients are deterministic factors. -/
theorem avg_mul_dx_mean (f g : F) (j : Fin 3) :
    A.avg (f * K.dx j (A.avg g)) = A.avg f * K.dx j (A.avg g) := by
  rw [← A.avg_dx, A.avg_mul_avg']

/-- Exercise 5.18, Eq. (5.124): for a solenoidal velocity, the mean of a material derivative is
`⟨DQ/Dt⟩ = D̄⟨Q⟩/D̄t + ∇ · ⟨uQ⟩`, with `D̄/D̄t = ∂/∂t + ⟨U⟩ · ∇` and `u = U − ⟨U⟩`. -/
theorem mean_material (U : Fin 3 → F) (hU : K.div U = 0) (Q : F) :
    A.avg (K.matD U Q)
      = K.matD (fun i => A.avg (U i)) (A.avg Q) + ∑ i, K.dx i (A.avg (A.fl (U i) * Q)) := by
  have hm := Ch04.mean_cont K A hU
  have hsplit : ∀ i, A.avg (U i * Q) = A.avg (U i) * A.avg Q + A.avg (A.fl (U i) * Q) := by
    intro i
    have e : U i * Q = A.avg (U i) * Q + A.fl (U i) * Q := by simp only [ReynoldsAvg.fl]; ring
    rw [e, map_add, A.avg_mul_avg]
  rw [show K.matD U Q = K.dt Q + ∑ i, K.dx i (U i * Q) by
    rw [FieldCalculus.matD, K.adv_conservative U hU]]
  rw [map_add, map_sum, A.avg_dt]
  simp only [A.avg_dx, hsplit]
  field_expand at hm ⊢
  linear_combination A.avg Q * hm

/-- Eq. (5.129): the mean rate of strain is the rate of strain of the mean velocity,
`S̄ᵢⱼ = ⟨Sᵢⱼ⟩ = ½(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)`. -/
theorem mean_strain (U : Fin 3 → F) (i j : Fin 3) :
    A.avg (K.strain U i j) = K.strain (fun k => A.avg (U k)) i j :=
  Ch04.strain_mean K A U i j

/-- Eq. (5.130): the fluctuating rate of strain `sᵢⱼ = Sᵢⱼ − ⟨Sᵢⱼ⟩` is the rate of strain of the
fluctuating velocity, `sᵢⱼ = ½(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ)`. -/
theorem fl_strain (U : Fin 3 → F) (i j : Fin 3) :
    A.fl (K.strain U i j) = K.strain (fun k => A.fl (U k)) i j := by
  simp only [FieldCalculus.strain, A.fl_cst_mul, A.fl_add, A.fl_dx]

/-- Eqs. (5.127)–(5.128): the mean of the dissipation `2νSᵢⱼSᵢⱼ` is the dissipation of the mean
flow `ε̄ = 2νS̄ᵢⱼS̄ᵢⱼ` plus the turbulent dissipation `ε = 2ν⟨sᵢⱼsᵢⱼ⟩`. -/
theorem avg_dissip (ν : ℝ) (U : Fin 3 → F) :
    A.avg (dissip K ν U)
      = dissip K ν (fun k => A.avg (U k)) + A.avg (dissip K ν (fun k => A.fl (U k))) := by
  have hs : ∀ i j, A.avg (K.strain U i j * K.strain U i j)
      = K.strain (fun k => A.avg (U k)) i j * K.strain (fun k => A.avg (U k)) i j
        + A.avg (K.strain (fun k => A.fl (U k)) i j * K.strain (fun k => A.fl (U k)) i j) := by
    intro i j
    rw [A.avg_mul (K.strain U i j) (K.strain U i j), Ch04.strain_mean K A U i j,
      fl_strain K A U i j]
  simp only [dissip, avg_two_cst_mul K A, map_sum, hs, Finset.sum_add_distrib]
  ring

/-- Exercise 5.18, Eqs. (5.125)–(5.126): the mean of the kinetic-energy equation (5.116) is
`D̄⟨E⟩/D̄t + ∇ · ⟨uE + T⟩ = −ε̄ − ε`, with the flux `T` of Eq. (5.117). -/
theorem mean_energy_full {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    K.matD (fun i => A.avg (U i)) (A.avg (kineticE U))
      + ∑ i, K.dx i (A.avg (A.fl (U i) * kineticE U)
          + A.avg (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j))
      = -dissip K ν (fun k => A.avg (U k)) - A.avg (dissip K ν (fun k => A.fl (U k))) := by
  have e : K.matD U (kineticE U)
      + ∑ i, K.dx i (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j)
      = -dissip K ν U := energy_eq K h
  have ha := congrArg A.avg e
  rw [map_add, mean_material K A U h.cont, map_sum, map_neg, avg_dissip K A] at ha
  simp only [A.avg_dx] at ha
  simp only [map_add, Finset.sum_add_distrib]
  linear_combination ha

/-- Exercise 5.20, Eq. (5.137): subtracting the Reynolds equations from the Navier–Stokes
equations, `∂uⱼ/∂t + ∂(UᵢUⱼ − ⟨UᵢUⱼ⟩)/∂xᵢ = ν∇²uⱼ − (1/ρ) ∂p′/∂xⱼ`. -/
theorem fluct_conservative {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.dt (A.fl (U j)) + ∑ i, K.dx i (U i * U j - A.avg (U i * U j))
      = cst ν * K.lap (A.fl (U j)) - cst ρ⁻¹ * K.dx j (A.fl p) := by
  have m := h.mom j
  have r := Ch04.reynolds_eq K A h j
  have hc := h.cont
  have hb := Ch04.mean_cont K A h.cont
  have hs : ∀ i, A.avg (U i * U j)
      = A.avg (U i) * A.avg (U j) + A.avg (A.fl (U i) * A.fl (U j)) :=
    fun i => A.avg_mul _ _
  simp only [hs]
  simp only [ReynoldsAvg.fl] at r ⊢
  field_expand at m r hc hb ⊢
  linear_combination m - r + U j * hc - A.avg (U j) * hb

/-- Exercise 5.20, Eq. (5.138), and Exercise 5.40, Eq. (5.264): the fluctuating velocity
`u = U − ⟨U⟩` evolves by `Duⱼ/Dt = −uᵢ ∂⟨Uⱼ⟩/∂xᵢ + ∂⟨uᵢuⱼ⟩/∂xᵢ + ν∇²uⱼ − (1/ρ) ∂p′/∂xⱼ`
(`D/Dt` following the full velocity `U`); derived from the Navier–Stokes equations. -/
theorem fluct_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.matD U (A.fl (U j))
      = -(∑ i, A.fl (U i) * K.dx i (A.avg (U j)))
        + ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl (U j))) + cst ν * K.lap (A.fl (U j))
        - cst ρ⁻¹ * K.dx j (A.fl p) := by
  have m := h.mom j
  have r := Ch04.reynolds_eq K A h j
  simp only [ReynoldsAvg.fl] at r ⊢
  field_expand at m r ⊢
  linear_combination m - r

/-- Eq. (5.138) with the mean substantial derivative `D̄/D̄t = ∂/∂t + ⟨U⟩ · ∇`:
`D̄uⱼ/D̄t = −uᵢ ∂⟨Uⱼ⟩/∂xᵢ − uᵢ ∂uⱼ/∂xᵢ + ∂⟨uᵢuⱼ⟩/∂xᵢ + ν∇²uⱼ − (1/ρ) ∂p′/∂xⱼ`
(Eq. (11.66) is its homogeneous form, in which `∂⟨uᵢuⱼ⟩/∂xᵢ = 0`). -/
theorem fluct_eq_mean {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.matD (fun i => A.avg (U i)) (A.fl (U j))
      = -(∑ i, A.fl (U i) * K.dx i (A.avg (U j))) - ∑ i, A.fl (U i) * K.dx i (A.fl (U j))
        + ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl (U j))) + cst ν * K.lap (A.fl (U j))
        - cst ρ⁻¹ * K.dx j (A.fl p) := by
  have m := h.mom j
  have r := Ch04.reynolds_eq K A h j
  simp only [ReynoldsAvg.fl] at r ⊢
  field_expand at m r ⊢
  linear_combination m - r

/-- Exercise 5.20, Eqs. (5.139)–(5.140), and Eq. (10.35): the turbulent kinetic energy
`k = ½⟨uᵢuᵢ⟩` evolves by `D̄k/D̄t + ∇ · T′ = P − ε`, with the flux
`T′ᵢ = ½⟨uᵢuⱼuⱼ⟩ + ⟨uᵢp′⟩/ρ − 2ν⟨uⱼsᵢⱼ⟩` (5.140), the production `P = −⟨uᵢuⱼ⟩ ∂⟨Uᵢ⟩/∂xⱼ`
(5.133), and the dissipation `ε = 2ν⟨sᵢⱼsᵢⱼ⟩` (5.128). Derived from the Navier–Stokes
equations alone. -/
theorem tke_equation {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    K.matD (fun i => A.avg (U i)) (A.avg (kineticE (fun i => A.fl (U i))))
      + ∑ i, K.dx i (A.avg (tkeFlux K ν ρ (fun k => A.fl (U k)) (A.fl p) i))
      = production K (fun i j => A.avg (A.fl (U i) * A.fl (U j))) (fun i => A.avg (U i))
        - A.avg (dissip K ν (fun k => A.fl (U k))) := by
  have hpt := tke_pointwise K ν ρ (fun i => A.avg (U i)) (fun i => A.fl (U i))
    (fun i j => A.avg (A.fl (U i) * A.fl (U j))) (A.fl p) (Ch04.fluct_cont K A h.cont)
    (fluct_eq_mean K A h)
  have ha := congrArg A.avg hpt
  have hz : ∀ j, A.avg (A.fl (U j) * ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl (U j)))) = 0 := by
    intro j
    have e : ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl (U j)))
        = A.avg (∑ i, K.dx i (A.fl (U i) * A.fl (U j))) := by
      simp only [map_sum, A.avg_dx]
    rw [e, A.avg_mul_avg', A.avg_fl, zero_mul]
  simp only [map_add, map_sub, map_neg, map_sum, avg_matD_mean K A, A.avg_dx,
    avg_mul_dx_mean K A, hz, Finset.sum_const_zero, add_zero] at ha
  simp only [production]
  linear_combination ha

/-- Exercise 5.40, Eq. (5.265): in homogeneous turbulence (the means `k` and `⟨uᵢ ½uⱼuⱼ⟩` uniform
in space) `⟨uⱼ Duⱼ/Dt⟩ = dk/dt`. -/
theorem homogeneous_material (U : Fin 3 → F) (hU : K.div U = 0)
    (hk : ∀ i, K.dx i (A.avg (kineticE (fun j => A.fl (U j)))) = 0)
    (hq : ∀ i, K.dx i (A.avg (A.fl (U i) * kineticE (fun j => A.fl (U j)))) = 0) :
    A.avg (∑ j, A.fl (U j) * K.matD U (A.fl (U j)))
      = K.dt (A.avg (kineticE (fun j => A.fl (U j)))) := by
  rw [show ∑ j, A.fl (U j) * K.matD U (A.fl (U j)) = K.matD U (kineticE (fun j => A.fl (U j)))
    from (matD_half_dot K U (fun j => A.fl (U j))).symm, mean_material K A U hU]
  simp only [FieldCalculus.matD, FieldCalculus.adv, hk, hq, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- Exercise 5.40, Eq. (5.266): in homogeneous turbulence (`⟨uⱼp′⟩` uniform),
`⟨uⱼ ∂p′/∂xⱼ⟩ = 0`. -/
theorem homogeneous_pressure (u : Fin 3 → F) (hu : K.div u = 0) (pf : F)
    (hp : ∀ j, K.dx j (A.avg (u j * pf)) = 0) : A.avg (∑ j, u j * K.dx j pf) = 0 := by
  have e : ∑ j, u j * K.dx j pf = ∑ j, K.dx j (u j * pf) := K.adv_conservative u hu pf
  rw [e, map_sum]
  simp only [A.avg_dx, hp, Finset.sum_const_zero]

/-- Exercise 5.40, Eq. (5.267): in homogeneous turbulence (`⟨uᵢsᵢⱼ⟩` uniform),
`ν⟨uⱼ∇²uⱼ⟩ = −ε`. -/
theorem homogeneous_viscous (ν : ℝ) (u : Fin 3 → F) (hu : K.div u = 0)
    (hs : ∀ j, K.dx j (A.avg (∑ i, u i * K.strain u i j)) = 0) :
    A.avg (cst ν * ∑ i, u i * K.lap (u i)) = -A.avg (dissip K ν u) := by
  rw [(visc_flux_form K ν u hu).2, map_sub, avg_two_cst_mul K A, map_sum]
  simp only [A.avg_dx, hs, Finset.sum_const_zero, mul_zero, zero_sub]

/-- Exercise 5.40, Eq. (5.268): in homogeneous turbulence (`k` and the flux `T′` uniform) the
kinetic energy evolves by `dk/dt = P − ε`. -/
theorem homogeneous_tke {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (hk : ∀ i, K.dx i (A.avg (kineticE (fun j => A.fl (U j)))) = 0)
    (hT : ∀ i, K.dx i (A.avg (tkeFlux K ν ρ (fun k => A.fl (U k)) (A.fl p) i)) = 0) :
    K.dt (A.avg (kineticE (fun j => A.fl (U j))))
      = production K (fun i j => A.avg (A.fl (U i) * A.fl (U j))) (fun i => A.avg (U i))
        - A.avg (dissip K ν (fun k => A.fl (U k))) := by
  have e := tke_equation K A h
  simp only [FieldCalculus.matD, FieldCalculus.adv, hk, hT, mul_zero, Finset.sum_const_zero,
    add_zero] at e
  exact e

/-- Exercise 5.44, Eq. (5.296): `Uφ − ⟨Uφ⟩ = Uφ′ + u⟨φ⟩ − ⟨uφ′⟩`. -/
theorem scalar_decomp (U : Fin 3 → F) (φ : F) (i : Fin 3) :
    U i * φ - A.avg (U i * φ)
      = U i * A.fl φ + A.fl (U i) * A.avg φ - A.avg (A.fl (U i) * A.fl φ) := by
  rw [A.avg_mul (U i) φ]
  simp only [ReynoldsAvg.fl]
  ring

/-- Exercise 5.44, Eq. (5.297): the scalar fluctuation `φ′ = φ − ⟨φ⟩` evolves by
`Dφ′/Dt = −u · ∇⟨φ⟩ + ∇ · ⟨uφ′⟩ + Γ∇²φ′`. -/
theorem scalar_fluct_eq {Γ : ℝ} {U : Fin 3 → F} {φ : F} (hU : K.div U = 0)
    (hφ : K.IsScalar Γ U φ) :
    K.matD U (A.fl φ) = -(∑ i, A.fl (U i) * K.dx i (A.avg φ))
      + ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl φ)) + cst Γ * K.lap (A.fl φ) := by
  have hm := Ch04.mean_scalar_eq K A hU hφ
  have h' : K.matD U φ = cst Γ * K.lap φ := hφ
  simp only [ReynoldsAvg.fl] at hm ⊢
  field_expand at hm h' ⊢
  linear_combination h' - hm

/-- Exercise 5.44, Eqs. (5.281)–(5.284): the scalar variance `⟨φ′²⟩` evolves by
`D̄⟨φ′²⟩/D̄t + ∇ · T_φ = P_φ − ε_φ`, with the flux `T_φ = ⟨uφ′²⟩ − Γ∇⟨φ′²⟩`, the production
`P_φ = −2⟨uφ′⟩ · ∇⟨φ⟩`, and the dissipation `ε_φ = 2Γ⟨∇φ′ · ∇φ′⟩`. -/
theorem scalar_variance_eq {Γ : ℝ} {U : Fin 3 → F} {φ : F} (hU : K.div U = 0)
    (hφ : K.IsScalar Γ U φ) :
    K.matD (fun i => A.avg (U i)) (A.avg (A.fl φ * A.fl φ))
      + ∑ i, K.dx i (A.avg (scalarFlux K Γ (fun k => A.fl (U k)) (A.fl φ) i))
      = scalarProduction K (fun i => A.avg (A.fl (U i) * A.fl φ)) (A.avg φ)
        - A.avg (scalarDissip K Γ (A.fl φ)) := by
  have hpt := scalar_variance_pointwise K Γ U (fun i => A.fl (U i))
    (fun i => A.avg (A.fl (U i) * A.fl φ)) (A.fl φ) (A.avg φ) (scalar_fluct_eq K A hU hφ)
  have ha := congrArg A.avg hpt
  have hz : A.avg (2 * A.fl φ * ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl φ))) = 0 := by
    have e : ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl φ))
        = A.avg (∑ i, K.dx i (A.fl (U i) * A.fl φ)) := by
      simp only [map_sum, A.avg_dx]
    rw [e, A.avg_mul_avg', avg_two_mul K A, A.avg_fl, mul_zero, zero_mul]
  rw [map_sub, map_sub, mean_material K A U hU] at ha
  simp only [map_add, map_neg, map_sum, A.avg_dx, A.avg_cst_mul, avg_two_mul K A,
    avg_mul_dx_mean K A, hz, add_zero] at ha
  simp only [scalarFlux, scalarProduction, map_sub, A.avg_cst_mul, A.avg_dx,
    Finset.sum_sub_distrib]
  linear_combination ha

end Averaged

end PopeTF.Ch05
