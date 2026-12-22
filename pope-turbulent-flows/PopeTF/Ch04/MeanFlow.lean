import PopeTF.Fields
import PopeTF.Ch02.NavierStokes

/-!
# Mean-flow equations (Pope, Chapter 4)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The averaged continuity, momentum and scalar equations, derived from the Navier–Stokes
equations (`K.IsNS`) and the scalar transport equation (`K.IsScalar`), together with the
turbulent kinetic energy, the Reynolds-stress anisotropy, and the turbulent-viscosity and
gradient-diffusion hypotheses. `A` is a Reynolds average (Section 4.1) for the field calculus
`K`; `A.fl` is the fluctuation.

## Main results

* `mean_cont`, `fluct_cont` — the mean and fluctuating velocity fields are solenoidal,
  Eqs. (4.3)–(4.5).
* `avg_UU` — `⟨UᵢUⱼ⟩ = ⟨Uᵢ⟩⟨Uⱼ⟩ + ⟨uᵢuⱼ⟩`, Eq. (4.8).
* `reynolds_eq` — the Reynolds equations
  `D̄⟨Uⱼ⟩/D̄t = ν∇²⟨Uⱼ⟩ − (1/ρ)∂⟨p⟩/∂xⱼ − ∂⟨uᵢuⱼ⟩/∂xᵢ`, Eqs. (4.9)–(4.12).
* `reynolds_eq_stress` — the mean momentum equation in terms of the total stress, Eq. (4.21).
* `mean_poisson` — the Poisson equation for the mean pressure, Eq. (4.13).
* `strain_mean`, `rot_mean` — the mean rates of strain and rotation are the rates of strain and
  rotation of the mean velocity, Exercise 4.3, Eqs. (4.16)–(4.18).
* `mean_scalar_eq`, `gradient_diffusion` — the mean scalar equation
  `D̄⟨φ⟩/D̄t = ∇ · (Γ∇⟨φ⟩ − ⟨uφ′⟩)`, Eqs. (4.36)–(4.41), and its form
  `D̄⟨φ⟩/D̄t = ∇ · (Γ_eff ∇⟨φ⟩)` under the gradient-diffusion hypothesis, Eqs. (4.42)–(4.44).
* `tke`, `aniso`, `bAniso`, `anisotropy_trace`, `stress_from_anisotropy`, `bAniso_eq` — the
  turbulent kinetic energy `k = ½⟨uᵢuᵢ⟩`, the anisotropy `aᵢⱼ = ⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ` (deviatoric),
  its normalized form `bᵢⱼ = aᵢⱼ/(2k) = ⟨uᵢuⱼ⟩/⟨uₖuₖ⟩ − ⅓δᵢⱼ`, and
  `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ + aᵢⱼ = 2k(⅓δᵢⱼ + bᵢⱼ)`, Eqs. (4.24)–(4.27).
* `turbulent_viscosity_momentum` — the Reynolds equations under the turbulent-viscosity
  hypothesis, with effective viscosity `ν_eff = ν + νT` and modified pressure `⟨p⟩ + ⅔ρk`,
  Eqs. (4.45)–(4.47) (and (4.28)).
* `realizability_viscosity` — realizability limits the turbulent viscosity: under the
  turbulent-viscosity hypothesis the normal stresses are nonnegative in every direction if and
  only if `νT ≤ k/(3Sλ)`, with `Sλ` the largest eigenvalue of the mean rate of strain,
  Exercise 4.9, Eq. (4.52).
-/

noncomputable section

namespace PopeTF.Ch04

open FieldCalculus ReynoldsAvg

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (A : ReynoldsAvg K)

/-- Eq. (4.4): the mean velocity field is solenoidal. -/
theorem mean_cont {U : Fin 3 → F} (hU : K.div U = 0) : K.div (fun i => A.avg (U i)) = 0 := by
  have h := congrArg A.avg hU
  simp only [FieldCalculus.div, map_sum, A.avg_dx, map_zero] at h ⊢
  exact h

/-- Eq. (4.5): the fluctuating velocity field is solenoidal. -/
theorem fluct_cont {U : Fin 3 → F} (hU : K.div U = 0) : K.div (fun i => A.fl (U i)) = 0 := by
  have e : K.div (fun i => A.fl (U i)) = A.fl (K.div U) := by
    simp only [FieldCalculus.div, Fin.sum_univ_three, A.fl_add, A.fl_dx]
  rw [e, hU, A.fl_zero]

/-- Eq. (4.8): `⟨UᵢUⱼ⟩ = ⟨Uᵢ⟩⟨Uⱼ⟩ + ⟨uᵢuⱼ⟩`. -/
theorem avg_UU (U : Fin 3 → F) (i j : Fin 3) :
    A.avg (U i * U j) = A.avg (U i) * A.avg (U j) + A.avg (A.fl (U i) * A.fl (U j)) :=
  A.avg_mul _ _

/-- The averaged convective term: `⟨Uᵢ ∂Uⱼ/∂xᵢ⟩` split into mean convection, the divergence of
the Reynolds stress, and a term that vanishes once summed over `i` (by Eq. (4.5)). -/
theorem avg_convective (U : Fin 3 → F) (i j : Fin 3) :
    A.avg (U i * K.dx i (U j)) = A.avg (U i) * K.dx i (A.avg (U j))
      + K.dx i (A.avg (A.fl (U i) * A.fl (U j))) - A.avg (A.fl (U j) * K.dx i (A.fl (U i))) := by
  have e1 := A.avg_mul (U i) (K.dx i (U j))
  rw [A.avg_dx, A.fl_dx] at e1
  have e2 : K.dx i (A.avg (A.fl (U i) * A.fl (U j)))
      = A.avg (A.fl (U i) * K.dx i (A.fl (U j))) + A.avg (A.fl (U j) * K.dx i (A.fl (U i))) := by
    rw [← A.avg_dx, K.dx_mul, map_add]
  rw [e1, e2]; ring

/-- The Reynolds equations, Eqs. (4.9)–(4.12):
`D̄⟨Uⱼ⟩/D̄t = ν∇²⟨Uⱼ⟩ − (1/ρ)∂⟨p⟩/∂xⱼ − ∂⟨uᵢuⱼ⟩/∂xᵢ`, with `D̄/D̄t = ∂/∂t + ⟨U⟩ · ∇`
(Eq. (4.10)). -/
theorem reynolds_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.dt (A.avg (U j)) + ∑ i, A.avg (U i) * K.dx i (A.avg (U j))
      = cst ν * K.lap (A.avg (U j)) - cst ρ⁻¹ * K.dx j (A.avg p)
        - ∑ i, K.dx i (A.avg (A.fl (U i) * A.fl (U j))) := by
  have hm := congrArg A.avg (h.mom j)
  simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, Fin.sum_univ_three,
    map_add, map_neg, A.avg_cst_mul, A.avg_dt, A.avg_dx] at hm
  have k0 := avg_convective K A U 0 j
  have k1 := avg_convective K A U 1 j
  have k2 := avg_convective K A U 2 j
  have hdivu : K.dx 0 (A.fl (U 0)) + K.dx 1 (A.fl (U 1)) + K.dx 2 (A.fl (U 2)) = 0 := by
    have := fluct_cont K A h.cont
    simpa only [FieldCalculus.div, Fin.sum_univ_three] using this
  have hz : A.avg (A.fl (U j) * K.dx 0 (A.fl (U 0))) + A.avg (A.fl (U j) * K.dx 1 (A.fl (U 1)))
      + A.avg (A.fl (U j) * K.dx 2 (A.fl (U 2))) = 0 := by
    rw [← map_add, ← map_add, ← mul_add, ← mul_add, hdivu, mul_zero, map_zero]
  simp only [FieldCalculus.lap, Fin.sum_univ_three]
  linear_combination hm - k0 - k1 - k2 + hz

/-- Eq. (4.21): the mean momentum equation in terms of the stress
`μ(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ) − ⟨p⟩δᵢⱼ − ρ⟨uᵢuⱼ⟩` (with `μ = ρν`). -/
theorem reynolds_eq_stress {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (j : Fin 3) :
    cst ρ * (K.dt (A.avg (U j)) + ∑ i, A.avg (U i) * K.dx i (A.avg (U j)))
      = ∑ i, K.dx i (cst ρ * cst ν * (K.dx j (A.avg (U i)) + K.dx i (A.avg (U j)))
          - A.avg p * cst (kd i j) - cst ρ * A.avg (A.fl (U i) * A.fl (U j))) := by
  have hrr : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  revert j
  refine fin3_ind ?_ ?_ ?_
  · have hr := reynolds_eq K A h 0
    have hx := congrArg (K.dx 0) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination cst ρ * hr - K.dx 0 (A.avg p) * hrr - cst ρ * cst ν * hx
  · have hr := reynolds_eq K A h 1
    have hx := congrArg (K.dx 1) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination cst ρ * hr - K.dx 1 (A.avg p) * hrr - cst ρ * cst ν * hx
  · have hr := reynolds_eq K A h 2
    have hx := congrArg (K.dx 2) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination cst ρ * hr - K.dx 2 (A.avg p) * hrr - cst ρ * cst ν * hx

/-- The pointwise identity behind Eq. (4.13): for a solenoidal field `u`,
`∂²(uᵢuⱼ)/∂xᵢ∂xⱼ = (∂uᵢ/∂xⱼ)(∂uⱼ/∂xᵢ)`. -/
theorem ddot_solenoidal (u : Fin 3 → F) (hu : K.div u = 0) :
    ∑ i, ∑ j, K.dx i (K.dx j (u i * u j)) = ∑ i, ∑ j, K.dx j (u i) * K.dx i (u j) := by
  have hc := hu
  have h0 := congrArg (K.dx 0) hu
  have h1 := congrArg (K.dx 1) hu
  have h2 := congrArg (K.dx 2) hu
  field_expand at hc h0 h1 h2 ⊢
  linear_combination (K.dx 0 (u 0) + K.dx 1 (u 1) + K.dx 2 (u 2)) * hc
    + 2 * (u 0 * h0 + u 1 * h1 + u 2 * h2)

/-- Eq. (4.13): the mean pressure satisfies the Poisson equation
`(1/ρ)∇²⟨p⟩ = −(∂⟨Uᵢ⟩/∂xⱼ)(∂⟨Uⱼ⟩/∂xᵢ) − ∂²⟨uᵢuⱼ⟩/∂xᵢ∂xⱼ`. -/
theorem mean_poisson {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    cst ρ⁻¹ * K.lap (A.avg p)
      = -(∑ i, ∑ j, K.dx j (A.avg (U i)) * K.dx i (A.avg (U j)))
        - ∑ i, ∑ j, K.dx i (K.dx j (A.avg (A.fl (U i) * A.fl (U j)))) := by
  have hp := congrArg A.avg (Ch02.poisson_pressure K hρ h)
  have hpt := congrArg A.avg (ddot_solenoidal K (fun i => A.fl (U i)) (fluct_cont K A h.cont))
  have hrr : (cst ρ⁻¹ : F) * cst ρ = 1 := by rw [mul_comm]; exact cst_mul_inv hρ
  have hsplit : ∀ i j, A.avg (K.dx j (U i) * K.dx i (U j))
      = K.dx j (A.avg (U i)) * K.dx i (A.avg (U j))
        + A.avg (K.dx j (A.fl (U i)) * K.dx i (A.fl (U j))) := by
    intro i j; rw [A.avg_mul, A.avg_dx, A.avg_dx, A.fl_dx, A.fl_dx]
  simp only [FieldCalculus.lap, map_sum, map_neg, A.avg_cst_mul, A.avg_dx, hsplit,
    Finset.sum_add_distrib] at hp hpt
  simp only [FieldCalculus.lap]
  rw [hpt]
  linear_combination cst ρ⁻¹ * hp
    - ((∑ i, ∑ j, K.dx j (A.avg (U i)) * K.dx i (A.avg (U j)))
      + ∑ i, ∑ j, A.avg (K.dx j (A.fl (U i)) * K.dx i (A.fl (U j)))) * hrr

/-- Exercise 4.3, Eqs. (4.16)–(4.18): the mean rate of strain is the rate of strain of the mean
velocity, `⟨Sᵢⱼ⟩ = S̄ᵢⱼ`. -/
theorem strain_mean (U : Fin 3 → F) (i j : Fin 3) :
    A.avg (K.strain U i j) = K.strain (fun k => A.avg (U k)) i j := by
  simp only [FieldCalculus.strain, A.avg_cst_mul, map_add, A.avg_dx]

/-- Exercise 4.3, Eqs. (4.17)–(4.18): the mean rate of rotation is the rate of rotation of the
mean velocity, `⟨Ωᵢⱼ⟩ = Ω̄ᵢⱼ`. -/
theorem rot_mean (U : Fin 3 → F) (i j : Fin 3) :
    A.avg (K.rot U i j) = K.rot (fun k => A.avg (U k)) i j := by
  simp only [FieldCalculus.rot, A.avg_cst_mul, map_sub, A.avg_dx]

/-- Eqs. (4.38)–(4.41): the mean of a conserved passive scalar obeys
`D̄⟨φ⟩/D̄t = ∇ · (Γ∇⟨φ⟩ − ⟨uφ′⟩)`. -/
theorem mean_scalar_eq {Γ : ℝ} {U : Fin 3 → F} {φ : F} (hU : K.div U = 0)
    (h : K.IsScalar Γ U φ) :
    K.dt (A.avg φ) + ∑ i, A.avg (U i) * K.dx i (A.avg φ)
      = ∑ i, K.dx i (cst Γ * K.dx i (A.avg φ) - A.avg (A.fl (U i) * A.fl φ)) := by
  have h' : K.matD U φ = cst Γ * K.lap φ := h
  have hm := congrArg A.avg h'
  simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, Fin.sum_univ_three,
    map_add, A.avg_cst_mul, A.avg_dt, A.avg_dx] at hm
  have k : ∀ i, A.avg (U i * K.dx i φ) = A.avg (U i) * K.dx i (A.avg φ)
      + K.dx i (A.avg (A.fl (U i) * A.fl φ)) - A.avg (A.fl φ * K.dx i (A.fl (U i))) := by
    intro i
    have e1 := A.avg_mul (U i) (K.dx i φ)
    rw [A.avg_dx, A.fl_dx] at e1
    have e2 : K.dx i (A.avg (A.fl (U i) * A.fl φ))
        = A.avg (A.fl (U i) * K.dx i (A.fl φ)) + A.avg (A.fl φ * K.dx i (A.fl (U i))) := by
      rw [← A.avg_dx, K.dx_mul, map_add]
    rw [e1, e2]; ring
  have hdivu : K.dx 0 (A.fl (U 0)) + K.dx 1 (A.fl (U 1)) + K.dx 2 (A.fl (U 2)) = 0 := by
    have := fluct_cont K A hU
    simpa only [FieldCalculus.div, Fin.sum_univ_three] using this
  have hz : A.avg (A.fl φ * K.dx 0 (A.fl (U 0))) + A.avg (A.fl φ * K.dx 1 (A.fl (U 1)))
      + A.avg (A.fl φ * K.dx 2 (A.fl (U 2))) = 0 := by
    rw [← map_add, ← map_add, ← mul_add, ← mul_add, hdivu, mul_zero, map_zero]
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  simp only [Fin.sum_univ_three, map_sub, K.dx_cst_mul]
  linear_combination hm - k0 - k1 - k2 + hz

/-- Eqs. (4.42)–(4.44): with the gradient-diffusion hypothesis `⟨uφ′⟩ = −Γ_T∇⟨φ⟩`, the mean
scalar equation becomes `D̄⟨φ⟩/D̄t = ∇ · (Γ_eff ∇⟨φ⟩)` with `Γ_eff = Γ + Γ_T` (4.43). This is
also the Eulerian turbulent-dispersion model, Eq. (12.127). -/
theorem gradient_diffusion {Γ : ℝ} {U : Fin 3 → F} {φ : F} (hU : K.div U = 0)
    (h : K.IsScalar Γ U φ) (ΓT : F)
    (hgd : ∀ i, A.avg (A.fl (U i) * A.fl φ) = -(ΓT * K.dx i (A.avg φ))) :
    K.dt (A.avg φ) + ∑ i, A.avg (U i) * K.dx i (A.avg φ)
      = ∑ i, K.dx i ((cst Γ + ΓT) * K.dx i (A.avg φ)) := by
  rw [mean_scalar_eq K A hU h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hgd i]; congr 1; ring

/-- Eq. (4.24): the turbulent kinetic energy `k = ½⟨uᵢuᵢ⟩`; for a Reynolds-stress tensor `R`
(the values `⟨uᵢuⱼ⟩` at a point), `k = ½ tr R`. -/
noncomputable def tke (R : Ten) : ℝ := tr R / 2

/-- Eq. (4.25): the anisotropy `aᵢⱼ = ⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ`. -/
noncomputable def aniso (R : Ten) : Ten := fun i j => R i j - 2 / 3 * tke R * kd i j

/-- Eq. (4.26): the normalized anisotropy `bᵢⱼ = aᵢⱼ/(2k)`. -/
noncomputable def bAniso (R : Ten) : Ten := fun i j => aniso R i j / (2 * tke R)

/-- The anisotropy tensor is deviatoric: `aᵢᵢ = 0`. -/
theorem anisotropy_trace (R : Ten) : tr (aniso R) = 0 := by
  simp only [tr_expand, aniso, tke, kd_0_0, kd_1_1, kd_2_2]; ring

/-- Eq. (4.27): `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ + aᵢⱼ = 2k(⅓δᵢⱼ + bᵢⱼ)` (for `k ≠ 0`). -/
theorem stress_from_anisotropy (R : Ten) (hk : tke R ≠ 0) (i j : Fin 3) :
    R i j = 2 / 3 * tke R * kd i j + aniso R i j ∧
      R i j = 2 * tke R * (1 / 3 * kd i j + bAniso R i j) := by
  constructor
  · simp only [aniso]; ring
  · simp only [bAniso, aniso]; field_ring

/-- Eq. (4.26): `bᵢⱼ = ⟨uᵢuⱼ⟩/⟨uₖuₖ⟩ − ⅓δᵢⱼ`. -/
theorem bAniso_eq (R : Ten) (hk : tke R ≠ 0) (i j : Fin 3) :
    bAniso R i j = R i j / tr R - 1 / 3 * kd i j := by
  have htr : tr R ≠ 0 := by intro h; apply hk; simp [tke, h]
  simp only [bAniso, aniso, tke]
  field_ring

/-- Eqs. (4.45)–(4.47) (and (4.28)): with the turbulent-viscosity hypothesis
`⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ − νT(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)` (a field `νT`), the Reynolds equations become
`D̄⟨Uⱼ⟩/D̄t = ∂/∂xᵢ[ν_eff(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)] − (1/ρ)∂(⟨p⟩ + ⅔ρk)/∂xⱼ` with
`ν_eff = ν + νT`. -/
theorem turbulent_viscosity_momentum {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F}
    (h : K.IsNS ν ρ U p) (νT k : F)
    (htv : ∀ i j, A.avg (A.fl (U i) * A.fl (U j))
      = cst (2 / 3) * k * cst (kd i j) - νT * (K.dx j (A.avg (U i)) + K.dx i (A.avg (U j))))
    (j : Fin 3) :
    K.dt (A.avg (U j)) + ∑ i, A.avg (U i) * K.dx i (A.avg (U j))
      = ∑ i, K.dx i ((cst ν + νT) * (K.dx j (A.avg (U i)) + K.dx i (A.avg (U j))))
        - cst ρ⁻¹ * K.dx j (A.avg p + cst (2 / 3) * cst ρ * k) := by
  have hrr : (cst ρ⁻¹ : F) * cst ρ = 1 := by rw [mul_comm]; exact cst_mul_inv hρ
  revert j
  refine fin3_ind ?_ ?_ ?_
  · have hr := reynolds_eq K A h 0
    simp only [htv] at hr
    have hx := congrArg (K.dx 0) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination hr - cst ν * hx + cst (2 / 3) * K.dx 0 k * hrr
  · have hr := reynolds_eq K A h 1
    simp only [htv] at hr
    have hx := congrArg (K.dx 1) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination hr - cst ν * hx + cst (2 / 3) * K.dx 1 k * hrr
  · have hr := reynolds_eq K A h 2
    simp only [htv] at hr
    have hx := congrArg (K.dx 2) (mean_cont K A h.cont)
    field_expand at hr hx ⊢
    linear_combination hr - cst ν * hx + cst (2 / 3) * K.dx 2 k * hrr

/-- Exercise 4.9, Eq. (4.52): realizability limits the turbulent viscosity. At a point, let the
Reynolds stresses `Rᵢⱼ = ⟨uᵢuⱼ⟩` follow the turbulent-viscosity hypothesis
`⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ − 2νT S̄ᵢⱼ` with `νT ≥ 0`, and let `Sλ > 0` be the largest eigenvalue of the
mean rate of strain `S̄`. `Sλ` enters through the two properties that characterize the largest
eigenvalue of a symmetric tensor (the Rayleigh principle, assumed here, not proved): it is an
eigenvalue, with unit eigenvector `e`, and `vᵢS̄ᵢⱼvⱼ ≤ Sλ vᵢvᵢ` for every `v`. Then the normal
stresses `vᵢ⟨uᵢuⱼ⟩vⱼ = ⟨(vᵢuᵢ)²⟩` are nonnegative in every direction `v` if and only if
`νT ≤ k/(3Sλ)`; necessity comes from the direction `e`, along which
`eᵢ⟨uᵢuⱼ⟩eⱼ = ⅔k − 2νT Sλ`. -/
theorem realizability_viscosity (R S : Ten) (k νT Sl : ℝ) (e : Vec)
    (htv : ∀ i j, R i j = 2 / 3 * k * kd i j - 2 * νT * S i j) (hν : 0 ≤ νT) (hS : 0 < Sl)
    (he : ∑ i, e i ^ 2 = 1) (heig : ∀ i, ∑ j, S i j * e j = Sl * e i)
    (hmax : ∀ v : Vec, ∑ i, ∑ j, v i * S i j * v j ≤ Sl * ∑ i, v i ^ 2) :
    (∀ v : Vec, 0 ≤ ∑ i, ∑ j, v i * R i j * v j) ↔ νT ≤ k / (3 * Sl) := by
  have hq : ∀ v : Vec, ∑ i, ∑ j, v i * R i j * v j
      = 2 / 3 * k * ∑ i, v i ^ 2 - 2 * νT * ∑ i, ∑ j, v i * S i j * v j := by
    intro v
    simp only [htv, Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2, kd_2_0,
      kd_2_1, kd_2_2]
    ring
  have hee : ∑ i, ∑ j, e i * S i j * e j = Sl := by
    have h0 := heig 0
    have h1 := heig 1
    have h2 := heig 2
    simp only [Fin.sum_univ_three] at h0 h1 h2 he ⊢
    linear_combination e 0 * h0 + e 1 * h1 + e 2 * h2 + Sl * he
  have h3 : 0 < 3 * Sl := by positivity
  rw [le_div_iff₀ h3]
  constructor
  · intro h
    have h1 := h e
    rw [hq, he, hee] at h1
    linarith
  · intro h v
    rw [hq]
    have hv : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    nlinarith [mul_nonneg hν (sub_nonneg.mpr (hmax v)), mul_nonneg (sub_nonneg.mpr h) hv]

end PopeTF.Ch04
