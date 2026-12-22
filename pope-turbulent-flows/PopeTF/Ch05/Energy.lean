import PopeTF.Ch04.MeanFlow
import PopeTF.Ch03.Moments

/-!
# Kinetic energy, Kolmogorov scales, and related results (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The kinetic-energy equations of a Navier–Stokes flow and of the mean flow, the production of
turbulent kinetic energy, the Kolmogorov scales, isotropic velocity-gradient statistics, the
pointwise identities behind the dissipation, the mean rate of rotation in homogeneous
turbulence, intermittency, and an identity behind the scalar-variance equation.

## Main results

* `energy_eq` — `DE/Dt + ∇ · T = −2νSᵢⱼSᵢⱼ` with `E = ½UᵢUᵢ` and `Tᵢ = Uᵢp/ρ − 2νUⱼSᵢⱼ`,
  Eqs. (5.110)–(5.117).
* `mean_energy_eq` — the mean-flow kinetic energy `D̄Ē/D̄t + ∇ · T̄ = −P − ε̄` (written for any
  mean fields satisfying the Reynolds equations with a symmetric Reynolds stress),
  Eqs. (5.131), (5.133)–(5.136).
* `energy_split` — `⟨E⟩ = Ē + k`, Eqs. (5.106)–(5.108).
* `production_aniso`, `production_viscosity`, `production_shear` — the production
  `P = −aᵢⱼS̄ᵢⱼ`, its turbulent-viscosity form `P = 2νT S̄ᵢⱼS̄ᵢⱼ ≥ 0` and its simple-shear form,
  Eqs. (5.141)–(5.145).
* `abs_uv_le_k` — `|⟨uv⟩| ≤ k`, Exercise 5.13, Eq. (5.109).
* `etaK`, `tauK`, `uK`, `kolmogorov_identities`, `kolmogorov_ratios` — the Kolmogorov scales,
  `ηuη/ν = 1`, `ν(uη/η)² = ν/τη² = ε`, and, for the round jet, `η/r½ = Re₀^{−3/4} ε̂^{−1/4}`,
  Eqs. (5.149)–(5.156).
* `isoGrad`, `isoGrad_contractions`, `iso_dissipation` — the isotropic form of
  `⟨∂uᵢ/∂xⱼ ∂uₖ/∂xₗ⟩`, its contractions, which give the relations `3α + β + γ = 0` (continuity)
  and `α + β + 3γ = 0` (homogeneity), and, in isotropic turbulence,
  `ε = 15ν⟨(∂u₁/∂x₁)²⟩ = 7½ν⟨(∂u₁/∂x₂)²⟩`, Exercise 5.28, Eqs. (5.165)–(5.171).
* `dissipation_identity`, `laplacian_identity` — the pointwise identities behind
  Eqs. (5.160)–(5.162).
* `mean_rotation_eq` — the antisymmetric part of `A²` is `SΩ + ΩS`, Eqs. (5.270)–(5.272).
* `intermittency_mean`, `intermittency_var` — the mean and the variance of an intermittent
  mixture `f = γf_T + (1 − γ)f_N`, Eqs. (5.301)–(5.306).
* `scalar_variance_identity` — `2φ∇²φ = ∇²(φ²) − 2∇φ · ∇φ`, Eq. (5.298).
-/

noncomputable section

namespace PopeTF.Ch05

open FieldCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (5.114)–(5.117): the kinetic energy `E = ½UᵢUᵢ` of a Navier–Stokes flow evolves by
`DE/Dt + ∇ · T = −2νSᵢⱼSᵢⱼ`, with flux `Tᵢ = Uᵢp/ρ − 2νUⱼSᵢⱼ`. -/
theorem energy_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    K.matD U (cst (1 / 2) * ∑ i, U i * U i)
      + ∑ i, K.dx i (U i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, U j * K.strain U i j)
      = -(2 * cst ν * ∑ i, ∑ j, K.strain U i j * K.strain U i j) := by
  have m0 := h.mom 0
  have m1 := h.mom 1
  have m2 := h.mom 2
  have hc := h.cont
  have hx0 := congrArg (K.dx 0) h.cont
  have hx1 := congrArg (K.dx 1) h.cont
  have hx2 := congrArg (K.dx 2) h.cont
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  field_expand at m0 m1 m2 hc hx0 hx1 hx2 ⊢
  linear_combination 2 * cst (1 / 2) * U 0 * m0 + 2 * cst (1 / 2) * U 1 * m1
    + 2 * cst (1 / 2) * U 2 * m2 + cst ρ⁻¹ * p * hc
    - 2 * cst ν * cst (1 / 2) * (U 0 * hx0 + U 1 * hx1 + U 2 * hx2)
    + (- (U 0) * (K.dx 0 p) * (cst ρ⁻¹) + 4 * (K.dx 0 (U 0)) * (K.dx 0 (U 0)) * (cst (1 / 2)) *
      (cst ν) + 2 * (K.dx 1 (U 0)) * (K.dx 1 (U 0)) * (cst (1 / 2)) * (cst ν) + 4 * (K.dx 1 (U
      0)) * (K.dx 0 (U 1)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 2 (U 0)) * (K.dx 2 (U 0)) *
      (cst (1 / 2)) * (cst ν) + 4 * (K.dx 2 (U 0)) * (K.dx 0 (U 2)) * (cst (1 / 2)) * (cst ν) -
      (U 1) * (K.dx 1 p) * (cst ρ⁻¹) + 2 * (K.dx 0 (U 1)) * (K.dx 0 (U 1)) * (cst (1 / 2)) *
      (cst ν) + 4 * (K.dx 1 (U 1)) * (K.dx 1 (U 1)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 2 (U
      1)) * (K.dx 2 (U 1)) * (cst (1 / 2)) * (cst ν) + 4 * (K.dx 2 (U 1)) * (K.dx 1 (U 2)) *
      (cst (1 / 2)) * (cst ν) - (U 2) * (K.dx 2 p) * (cst ρ⁻¹) + 2 * (K.dx 0 (U 2)) * (K.dx 0 (U
      2)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 1 (U 2)) * (K.dx 1 (U 2)) * (cst (1 / 2)) * (cst
      ν) + 4 * (K.dx 2 (U 2)) * (K.dx 2 (U 2)) * (cst (1 / 2)) * (cst ν)) * hh

/-- Eqs. (5.131) and (5.133)–(5.136): if mean fields `Ū`, `p̄` and a symmetric Reynolds stress
`R` satisfy the Reynolds equations (4.12) and `∇ · Ū = 0`, the mean kinetic energy
`Ē = ½ŪᵢŪᵢ` evolves by `D̄Ē/D̄t + ∇ · T̄ = −P − ε̄`, with
`T̄ᵢ = ŪⱼRᵢⱼ + Ūᵢp̄/ρ − 2νŪⱼS̄ᵢⱼ`, `P = −Rᵢⱼ ∂Ūᵢ/∂xⱼ`, and `ε̄ = 2νS̄ᵢⱼS̄ᵢⱼ`. -/
theorem mean_energy_eq (ν ρ : ℝ) (Ub : Fin 3 → F) (pb : F) (R : Fin 3 → Fin 3 → F)
    (hR : ∀ i j, R i j = R j i) (hcont : K.div Ub = 0)
    (hrey : ∀ j, K.dt (Ub j) + ∑ i, Ub i * K.dx i (Ub j)
      = cst ν * K.lap (Ub j) - cst ρ⁻¹ * K.dx j pb - ∑ i, K.dx i (R i j)) :
    K.dt (cst (1 / 2) * ∑ i, Ub i * Ub i) + ∑ i, Ub i * K.dx i (cst (1 / 2) * ∑ k, Ub k * Ub k)
      + ∑ i, K.dx i (∑ j, Ub j * R i j + Ub i * pb * cst ρ⁻¹
          - 2 * cst ν * ∑ j, Ub j * K.strain Ub i j)
      = ∑ i, ∑ j, R i j * K.dx j (Ub i)
        - 2 * cst ν * ∑ i, ∑ j, K.strain Ub i j * K.strain Ub i j := by
  have r0 := hrey 0
  have r1 := hrey 1
  have r2 := hrey 2
  have hc := hcont
  have hx0 := congrArg (K.dx 0) hcont
  have hx1 := congrArg (K.dx 1) hcont
  have hx2 := congrArg (K.dx 2) hcont
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have s10 := hR 1 0
  have s20 := hR 2 0
  have s21 := hR 2 1
  field_expand at r0 r1 r2 hc hx0 hx1 hx2 ⊢
  simp only [s10, s20, s21] at r0 r1 r2 ⊢
  linear_combination 2 * cst (1 / 2) * Ub 0 * r0 + 2 * cst (1 / 2) * Ub 1 * r1
    + 2 * cst (1 / 2) * Ub 2 * r2 + cst ρ⁻¹ * pb * hc
    - 2 * cst ν * cst (1 / 2) * (Ub 0 * hx0 + Ub 1 * hx1 + Ub 2 * hx2)
    + (- (K.dx 0 (R 0 0)) * (Ub 0) - (K.dx 0 (R 0 1)) * (Ub 1) - (K.dx 1 (R 0 1)) * (Ub 0) -
      (K.dx 0 (R 0 2)) * (Ub 2) - (K.dx 2 (R 0 2)) * (Ub 0) - (K.dx 1 (R 1 1)) * (Ub 1) - (K.dx
      1 (R 1 2)) * (Ub 2) - (K.dx 2 (R 1 2)) * (Ub 1) - (K.dx 2 (R 2 2)) * (Ub 2) - (Ub 0) *
      (K.dx 0 pb) * (cst ρ⁻¹) + 4 * (K.dx 0 (Ub 0)) * (K.dx 0 (Ub 0)) * (cst (1 / 2)) * (cst ν)
      + 2 * (K.dx 1 (Ub 0)) * (K.dx 1 (Ub 0)) * (cst (1 / 2)) * (cst ν) + 4 * (K.dx 1 (Ub 0)) *
      (K.dx 0 (Ub 1)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 2 (Ub 0)) * (K.dx 2 (Ub 0)) * (cst
      (1 / 2)) * (cst ν) + 4 * (K.dx 2 (Ub 0)) * (K.dx 0 (Ub 2)) * (cst (1 / 2)) * (cst ν) - (Ub
      1) * (K.dx 1 pb) * (cst ρ⁻¹) + 2 * (K.dx 0 (Ub 1)) * (K.dx 0 (Ub 1)) * (cst (1 / 2)) *
      (cst ν) + 4 * (K.dx 1 (Ub 1)) * (K.dx 1 (Ub 1)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 2
      (Ub 1)) * (K.dx 2 (Ub 1)) * (cst (1 / 2)) * (cst ν) + 4 * (K.dx 2 (Ub 1)) * (K.dx 1 (Ub
      2)) * (cst (1 / 2)) * (cst ν) - (Ub 2) * (K.dx 2 pb) * (cst ρ⁻¹) + 2 * (K.dx 0 (Ub 2)) *
      (K.dx 0 (Ub 2)) * (cst (1 / 2)) * (cst ν) + 2 * (K.dx 1 (Ub 2)) * (K.dx 1 (Ub 2)) * (cst
      (1 / 2)) * (cst ν) + 4 * (K.dx 2 (Ub 2)) * (K.dx 2 (Ub 2)) * (cst (1 / 2)) * (cst ν)) * hh

/-- Eqs. (5.106)–(5.108): the mean kinetic energy `⟨E⟩ = ⟨½UᵢUᵢ⟩` is the sum of the kinetic
energy of the mean flow `Ē = ½⟨Uᵢ⟩⟨Uᵢ⟩` and the turbulent kinetic energy `k = ½⟨uᵢuᵢ⟩`. -/
theorem energy_split (A : ReynoldsAvg K) (U : Fin 3 → F) :
    A.avg (cst (1 / 2) * ∑ i, U i * U i)
      = cst (1 / 2) * ∑ i, A.avg (U i) * A.avg (U i)
        + cst (1 / 2) * ∑ i, A.avg (A.fl (U i) * A.fl (U i)) := by
  rw [A.avg_cst_mul, map_sum]
  have e : ∀ i, A.avg (U i * U i) = A.avg (U i) * A.avg (U i) + A.avg (A.fl (U i) * A.fl (U i)) :=
    fun i => A.avg_mul (U i) (U i)
  simp only [e, Finset.sum_add_distrib]
  ring

/-! ### Production -/

/-- Eqs. (5.141)–(5.142): only the symmetric part of the velocity gradient and the anisotropic
part of the Reynolds stresses contribute to production: for a symmetric Reynolds stress `R` and a
solenoidal mean gradient `G` (`Gᵢⱼ = ∂⟨Uᵢ⟩/∂xⱼ`, `tr G = 0`),
`P = −RᵢⱼGᵢⱼ = −RᵢⱼS̄ᵢⱼ = −aᵢⱼS̄ᵢⱼ`. -/
theorem production_aniso (R G : Ten) (hR : ∀ i j, R i j = R j i) (hG : tr G = 0) :
    -ddot R G = -ddot R (symPart G) ∧ -ddot R (symPart G) = -ddot (Ch04.aniso R) (symPart G) := by
  constructor
  · rw [ddot_expand, ddot_expand]; simp only [symPart]
    rw [hR 1 0, hR 2 0, hR 2 1]; ring
  · rw [ddot_expand, ddot_expand]; simp only [symPart, Ch04.aniso, Ch04.tke, pope_idx]
    rw [tr_expand] at hG
    linear_combination (-(2 / 3) * (tr R / 2)) * hG

/-- Eq. (5.143): with the turbulent-viscosity hypothesis `aᵢⱼ = −2νT S̄ᵢⱼ`, the production is
`P = 2νT S̄ᵢⱼS̄ᵢⱼ ≥ 0` (for `νT ≥ 0`). -/
theorem production_viscosity (νT : ℝ) (hν : 0 ≤ νT) (S : Ten) :
    -ddot (fun i j => -2 * νT * S i j) S = 2 * νT * ddot S S ∧ 0 ≤ 2 * νT * ddot S S := by
  constructor
  · simp only [ddot_expand]; ring
  · refine mul_nonneg (by linarith) ?_
    show 0 ≤ ∑ i, ∑ j, S i j * S i j
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (S i j)))

/-- Eqs. (5.144)–(5.145): in a simple shear flow `P = −⟨uv⟩ ∂⟨U⟩/∂y`, which with
`⟨uv⟩ = −νT ∂⟨U⟩/∂y` is `νT (∂⟨U⟩/∂y)²`. -/
theorem production_shear (uv νT dUdy : ℝ) (h : uv = -νT * dUdy) : -uv * dUdy = νT * dUdy ^ 2 := by
  rw [h]; ring

/-- Exercise 5.13, Eq. (5.109): `|⟨uv⟩| ≤ k = ½(⟨u²⟩ + ⟨v²⟩ + ⟨w²⟩)`. -/
theorem abs_uv_le_k {R' : Type*} [CommRing R'] [Algebra ℝ R'] (P : Ch03.Expectation R')
    (u v w : R') : |P.cov u v| ≤ (P.var u + P.var v + P.var w) / 2 := by
  have hcs := P.cov_sq_le u v
  have hu := P.var_nonneg u
  have hv := P.var_nonneg v
  have hw := P.var_nonneg w
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P.var u - P.var v), sq_nonneg (P.cov u v),
    sq_abs (P.cov u v), sq_nonneg (P.var u + P.var v - 2 * P.cov u v),
    sq_nonneg (P.var u + P.var v + 2 * P.cov u v)]

/-! ### Kolmogorov scales -/

/-- The Kolmogorov length, time, and velocity scales, Eqs. (5.149)–(5.151). -/
noncomputable def etaK (ν ε : ℝ) : ℝ := (ν ^ 3 / ε) ^ (1 / 4 : ℝ)
noncomputable def tauK (ν ε : ℝ) : ℝ := (ν / ε) ^ (1 / 2 : ℝ)
noncomputable def uK (ν ε : ℝ) : ℝ := (ε * ν) ^ (1 / 4 : ℝ)

/-- Eqs. (5.155)–(5.156): `ηuη/ν = 1` and `ν(uη/η)² = ν/τη² = ε`. -/
theorem kolmogorov_identities (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    etaK ν ε * uK ν ε / ν = 1 ∧ ν * (uK ν ε / etaK ν ε) ^ 2 = ε ∧ ν / tauK ν ε ^ 2 = ε := by
  have h1 : etaK ν ε * uK ν ε = ν := by
    unfold etaK uK
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [show ν ^ 3 / ε * (ε * ν) = ν ^ 4 by field_ring]
    rw [show (ν ^ 4) = ν ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hν.le]; norm_num
  have h2 : (uK ν ε / etaK ν ε) ^ 2 = ε / ν := by
    unfold etaK uK
    rw [← Real.div_rpow (by positivity) (by positivity)]
    rw [show ε * ν / (ν ^ 3 / ε) = (ε / ν) ^ 2 by field_ring]
    rw [show ((ε / ν) ^ 2) = (ε / ν) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : tauK ν ε ^ 2 = ν / ε := by
    unfold tauK
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨by rw [h1]; field_ring, by rw [h2]; field_ring, by rw [h3]; field_ring⟩

/-- Eqs. (5.152)–(5.154): with `ε = ε̂ U₀³/r½` and `Re₀ = U₀r½/ν`, `η/r½ = Re₀^{−3/4} ε̂^{−1/4}`
(and similarly for `τη` and `uη`); shown here for the length scale. -/
theorem kolmogorov_ratios (ν U0 r εh : ℝ) (hν : 0 < ν) (hU : 0 < U0) (hr : 0 < r) (he : 0 < εh) :
    etaK ν (εh * U0 ^ 3 / r) / r = (U0 * r / ν) ^ (-(3 / 4 : ℝ)) * εh ^ (-(1 / 4 : ℝ)) := by
  unfold etaK
  have hx : ν ^ 3 / (εh * U0 ^ 3 / r) = r ^ 4 * ((U0 * r / ν) ^ 3 * εh)⁻¹ := by field_ring
  rw [hx, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) he.le]
  rw [show (r ^ 4) = r ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
  rw [show ((U0 * r / ν) ^ 3) = (U0 * r / ν) ^ (3 : ℝ) by norm_cast,
    ← Real.rpow_mul (by positivity)]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg he.le]
  norm_num
  field_ring

/-! ### Isotropic velocity-gradient statistics -/

/-- Exercise 5.28, Eq. (5.165): the general isotropic fourth-order form
`⟨∂uᵢ/∂xⱼ ∂uₖ/∂xₗ⟩ = αδᵢⱼδₖₗ + βδᵢₖδⱼₗ + γδᵢₗδⱼₖ`. -/
def isoGrad (α β γ : ℝ) (i j k l : Fin 3) : ℝ :=
  α * kd i j * kd k l + β * kd i k * kd j l + γ * kd i l * kd j k

/-- Exercise 5.28, Eqs. (5.166)–(5.167): the contractions of the isotropic form `isoGrad` are
`⟨∂uᵢ/∂xᵢ ∂uₖ/∂xₗ⟩ = (3α + β + γ)δₖₗ` and `⟨∂uᵢ/∂xⱼ ∂uⱼ/∂xₗ⟩ = (α + β + 3γ)δᵢₗ`. Continuity
(`∂uᵢ/∂xᵢ = 0`) makes the first vanish, which gives `3α + β + γ = 0`; homogeneity makes the
second vanish, which gives `α + β + 3γ = 0`. -/
theorem isoGrad_contractions (α β γ : ℝ) :
    (∀ k l, ∑ i, isoGrad α β γ i i k l = (3 * α + β + γ) * kd k l) ∧
      (∀ i l, ∑ j, isoGrad α β γ i j j l = (α + β + 3 * γ) * kd i l) := by
  constructor <;> refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [isoGrad, Fin.sum_univ_three, pope_idx] <;> ring

/-- Exercise 5.28, Eqs. (5.166)–(5.171): continuity (`3α + β + γ = 0`) and homogeneity
(`α + β + 3γ = 0`), the relations that `isoGrad_contractions` derives from the isotropic form,
give `γ = α`, `β = −4α`, so that the dissipation `ε = ν⟨∂uᵢ/∂xⱼ ∂uᵢ/∂xⱼ⟩` equals
`15ν⟨(∂u₁/∂x₁)²⟩` and `7½ν⟨(∂u₁/∂x₂)²⟩`, and `⟨∂u₁/∂x₂ ∂u₂/∂x₁⟩ = −½⟨(∂u₁/∂x₁)²⟩`. -/
theorem iso_dissipation (α β γ ν : ℝ) (hc : 3 * α + β + γ = 0) (hh : α + β + 3 * γ = 0) :
    ν * (∑ i, ∑ j, isoGrad α β γ i j i j) = 15 * ν * isoGrad α β γ 0 0 0 0 ∧
      ν * (∑ i, ∑ j, isoGrad α β γ i j i j) = 15 / 2 * ν * isoGrad α β γ 0 1 0 1 ∧
      isoGrad α β γ 0 1 1 0 = -(1 / 2) * isoGrad α β γ 0 0 0 0 := by
  have hγ : γ = α := by linarith
  have hβ : β = -4 * α := by linarith
  simp only [isoGrad, Fin.sum_univ_three, pope_idx]
  subst hγ hβ
  refine ⟨by ring, by ring, by ring⟩

/-! ### Pointwise identities behind the dissipation -/

/-- Eqs. (5.160)–(5.161): `2sᵢⱼsᵢⱼ = (∂uᵢ/∂xⱼ)² + ∂²(uᵢuⱼ)/∂xᵢ∂xⱼ` for a solenoidal field, so
that `ε = ε̃ + ν ∂²⟨uᵢuⱼ⟩/∂xᵢ∂xⱼ` after averaging (with `ε̃ = ν⟨(∂uᵢ/∂xⱼ)²⟩`). -/
theorem dissipation_identity (u : Fin 3 → F) (hu : K.div u = 0) :
    2 * ∑ i, ∑ j, K.strain u i j * K.strain u i j
      = ∑ i, ∑ j, K.dx j (u i) * K.dx j (u i) + ∑ i, ∑ j, K.dx i (K.dx j (u i * u j)) := by
  rw [Ch04.ddot_solenoidal K u hu]
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  simp only [FieldCalculus.strain, Fin.sum_univ_three]
  linear_combination (4 * (cst (1 / 2)) * (K.dx 0 (u 0)) * (K.dx 0 (u 0)) + 2 * (cst (1 / 2)) * (K.dx 1 (u 0)) *
    (K.dx 1 (u 0)) + 4 * (cst (1 / 2)) * (K.dx 1 (u 0)) * (K.dx 0 (u 1)) + 2 * (cst (1 / 2)) *
    (K.dx 2 (u 0)) * (K.dx 2 (u 0)) + 4 * (cst (1 / 2)) * (K.dx 2 (u 0)) * (K.dx 0 (u 2)) + 2 *
    (cst (1 / 2)) * (K.dx 0 (u 1)) * (K.dx 0 (u 1)) + 4 * (cst (1 / 2)) * (K.dx 1 (u 1)) * (K.dx
    1 (u 1)) + 2 * (cst (1 / 2)) * (K.dx 2 (u 1)) * (K.dx 2 (u 1)) + 4 * (cst (1 / 2)) * (K.dx 2
    (u 1)) * (K.dx 1 (u 2)) + 2 * (cst (1 / 2)) * (K.dx 0 (u 2)) * (K.dx 0 (u 2)) + 2 * (cst (1
    / 2)) * (K.dx 1 (u 2)) * (K.dx 1 (u 2)) + 4 * (cst (1 / 2)) * (K.dx 2 (u 2)) * (K.dx 2 (u
    2)) + 2 * (K.dx 0 (u 0)) * (K.dx 0 (u 0)) + (K.dx 1 (u 0)) * (K.dx 1 (u 0)) + 2 * (K.dx 1 (u
    0)) * (K.dx 0 (u 1)) + (K.dx 2 (u 0)) * (K.dx 2 (u 0)) + 2 * (K.dx 2 (u 0)) * (K.dx 0 (u 2))
    + (K.dx 0 (u 1)) * (K.dx 0 (u 1)) + 2 * (K.dx 1 (u 1)) * (K.dx 1 (u 1)) + (K.dx 2 (u 1)) *
    (K.dx 2 (u 1)) + 2 * (K.dx 2 (u 1)) * (K.dx 1 (u 2)) + (K.dx 0 (u 2)) * (K.dx 0 (u 2)) +
    (K.dx 1 (u 2)) * (K.dx 1 (u 2)) + 2 * (K.dx 2 (u 2)) * (K.dx 2 (u 2))) * hh

/-- Eq. (5.162): `uᵢ∇²uᵢ = ½∇²(uᵢuᵢ) − (∂uᵢ/∂xⱼ)²`, so that `ν⟨uᵢ∇²uᵢ⟩ = ν∇²k − ε̃`. -/
theorem laplacian_identity (u : Fin 3 → F) :
    ∑ i, u i * K.lap (u i)
      = cst (1 / 2) * K.lap (∑ i, u i * u i) - ∑ i, ∑ j, K.dx j (u i) * K.dx j (u i) := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  field_expand
  linear_combination (- (u 0) * (K.dx 0 (K.dx 0 (u 0))) - (u 0) * (K.dx 1 (K.dx 1 (u 0))) - (u 0) * (K.dx 2 (K.dx
    2 (u 0))) - (K.dx 0 (u 0)) * (K.dx 0 (u 0)) - (K.dx 1 (u 0)) * (K.dx 1 (u 0)) - (K.dx 2 (u
    0)) * (K.dx 2 (u 0)) - (u 1) * (K.dx 0 (K.dx 0 (u 1))) - (u 1) * (K.dx 1 (K.dx 1 (u 1))) -
    (u 1) * (K.dx 2 (K.dx 2 (u 1))) - (K.dx 0 (u 1)) * (K.dx 0 (u 1)) - (K.dx 1 (u 1)) * (K.dx 1
    (u 1)) - (K.dx 2 (u 1)) * (K.dx 2 (u 1)) - (u 2) * (K.dx 0 (K.dx 0 (u 2))) - (u 2) * (K.dx 1
    (K.dx 1 (u 2))) - (u 2) * (K.dx 2 (K.dx 2 (u 2))) - (K.dx 0 (u 2)) * (K.dx 0 (u 2)) - (K.dx
    1 (u 2)) * (K.dx 1 (u 2)) - (K.dx 2 (u 2)) * (K.dx 2 (u 2))) * hh

/-! ### Homogeneous turbulence: the mean rate of rotation -/

/-- Eqs. (5.270)–(5.272): for uniform mean velocity gradients `A = S̄ + Ω̄`, the antisymmetric
part of `A²` is `S̄Ω̄ + Ω̄S̄` (the symmetric pressure Hessian drops out), so that
`dΩ̄ⱼₖ/dt + S̄ᵢₖΩ̄ⱼᵢ + Ω̄ᵢₖS̄ⱼᵢ = 0`. -/
theorem mean_rotation_eq (A : Ten) (j k : Fin 3) :
    antiPart (A * A) j k
      = ∑ i, (symPart A j i * antiPart A i k + antiPart A j i * symPart A i k) := by
  simp only [antiPart, symPart, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-! ### Intermittency -/

/-- Eqs. (5.301)–(5.305): with the PDF `f = γf_T + (1 − γ)f_N`, the mean is
`⟨φ⟩ = γ⟨φ⟩_T + (1 − γ)⟨φ⟩_N` (5.303)–(5.305). -/
theorem intermittency_mean (fT fN : ℝ → ℝ) (γ : ℝ)
    (hT : MeasureTheory.Integrable (fun ψ => ψ * fT ψ))
    (hN : MeasureTheory.Integrable (fun ψ => ψ * fN ψ)) :
    ∫ ψ, ψ * (γ * fT ψ + (1 - γ) * fN ψ)
      = γ * (∫ ψ, ψ * fT ψ) + (1 - γ) * ∫ ψ, ψ * fN ψ := by
  have e : (fun ψ : ℝ => ψ * (γ * fT ψ + (1 - γ) * fN ψ))
      = fun ψ => γ * (ψ * fT ψ) + (1 - γ) * (ψ * fN ψ) := by funext ψ; ring
  rw [e, MeasureTheory.integral_add (hT.const_mul γ) (hN.const_mul (1 - γ)),
    MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]

/-- Eq. (5.306): the variance of the mixture is
`⟨φ′²⟩ = γ⟨φ′²⟩_T + (1 − γ)⟨φ′²⟩_N + γ(1 − γ)(⟨φ⟩_T − ⟨φ⟩_N)²`, where the conditional second
moments are `vT + mT²` and `vN + mN²`. -/
theorem intermittency_var (γ mT mN vT vN : ℝ) :
    γ * (vT + mT ^ 2) + (1 - γ) * (vN + mN ^ 2) - (γ * mT + (1 - γ) * mN) ^ 2
      = γ * vT + (1 - γ) * vN + γ * (1 - γ) * (mT - mN) ^ 2 := by
  ring

/-! ### The scalar variance -/

/-- Eq. (5.298): `2φ∇²φ = ∇²(φ²) − 2∇φ · ∇φ`. -/
theorem scalar_variance_identity (φ : F) :
    2 * φ * K.lap φ = K.lap (φ * φ) - 2 * ∑ i, K.dx i φ * K.dx i φ := by
  field_expand
  ring

end PopeTF.Ch05
