import PopeTF.Ch11.ReynoldsStressModels
import PopeTF.Ch07.Supplement

/-!
# Reynolds-stress and related models: further relations (Pope, Chapter 11)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Further relations of Chapter 11, by topic:

* the Reynolds-stress equation and the pressure terms — Eqs. (11.1)–(11.17);
* the Green's-function representations — Eqs. (11.15), (11.18)–(11.20), (11.106);
* return to isotropy and realizability — Eqs. (11.40)–(11.44), (11.53)–(11.57);
* rapid distortion theory — Eqs. (11.65)–(11.75), (11.80)–(11.90), (11.107)–(11.109),
  (11.119)–(11.127);
* model coefficients and transport — Eqs. (11.136)–(11.152);
* near-wall treatments — Eqs. (11.153)–(11.196);
* elliptic relaxation — Eqs. (11.197)–(11.209);
* algebraic stress and nonlinear viscosity models — Eqs. (11.212)–(11.243).

## Main results

* `RSEquation`, `rs_half_trace` — the Reynolds-stress equation at a point, whose half trace is
  the kinetic-energy equation `D̄k/D̄t + ∇·T′ = P − ε`, Eqs. (11.1)–(11.2).
* `vpg_decomposition` — `Πᵢⱼ = R⁽ᵃ⁾ᵢⱼ − ⅔δᵢⱼ∇·T⁽ᵖ⁾`, Eqs. (11.5)–(11.8).
* `rapidSource`, `slowSource`, `fluctuating_pressure_poisson` — the Poisson equation for the
  fluctuating pressure, `∇²p′/ρ = −2(∂⟨Uᵢ⟩/∂xⱼ)(∂uⱼ/∂xᵢ) − ∂²(uᵢuⱼ − ⟨uᵢuⱼ⟩)/∂xᵢ∂xⱼ`, derived
  from the Poisson equation for `p` and the mean pressure equation, with its rapid and slow
  sources, Exercise 11.1, Eqs. (11.9)–(11.12), (11.16)–(11.17) (cf. Eq. (11.67)).
* `IsFluctuationEq`, `fluctuation_equation` — the equation for the fluctuating velocity,
  obtained by subtracting the Reynolds equations from the Navier–Stokes equations,
  Eqs. (11.66) and (5.138).
* `Mtensor`, `greenSolution` — the tensor `Mᵢⱼₖₗ = −(1/4π)∫ (1/|r|) ∂²Rᵢⱼ(r)/∂r_k∂r_l dr` and
  the free-space solution of `∇²φ = S`, Eqs. (11.15), (11.18)–(11.20) and (11.179).
* `greenSolution_origin`, `m_fourier_modes` — the Green's-function solution `mᵢⱼₖₗ` of
  Eq. (11.105) is `Mᵢⱼₖₗ` at the origin, and, for a field of Fourier modes,
  `mᵢⱼₖₗ(0) = Σ Φᵢⱼκₖκₗ/κ²`, Exercise 11.16, Eqs. (11.106)–(11.108).
* `rotta_log_rate` — under Rotta's model `d ln(bᵢⱼbᵢⱼ)/dt = −2c`, Eq. (11.44).
* `IsRDT`, `rdt_mode_continuity`, `rdt_mode_pressure` — the rapid-distortion equations
  (Eqs. (11.66)–(11.69)) and, for a Fourier mode, the preservation of `κ̂·û = 0`
  (Eqs. (11.80), (11.84)–(11.85)) and the rapid pressure `p̂ = 2iρκ̂ₗûₖAₗₖ/κ̂²`
  (Eqs. (11.69) and (11.90)).
* `rdt_phase_material`, `conserved_gradient` — in the uniform-gradient mean flow, the material
  derivative of the factor `φ̂e^{iκ̂(t)·x}` of a Fourier mode, and the evolution
  `D̄gₗ/D̄t = −gⱼ∂⟨Uⱼ⟩/∂xₗ` of the gradient of a conserved scalar, Exercises 11.11–11.12,
  Eqs. (11.87)–(11.89).
* `eps_eq_karman` — the balance of diffusion and source in the model dissipation equation in
  the log layer determines the von Kármán constant, `κ² = 4(C_ε2 − C_ε1)|b₁₂|³/(C_ε(b₂₂ + ⅓))`,
  Eq. (11.152).
* `nominal_friction_velocity`, `wallFunction` — wall functions: under the ideal log-law
  conditions the nominal friction velocity `u*_τ ≡ C_μ^{1/4}k_p^{1/2}` equals `u_τ`,
  Eqs. (11.184)–(11.191).
* `grid_count`, `grid_count_wallfn` — the number of grid nodes between the wall and `y = δ`,
  `N_y ≈ 1/c + (1/b) ln(cδ/(aδ_ν))`, and its value with wall functions, Eqs. (11.193),
  (11.195)–(11.196).
* `ellipticR`, `ellipticR_trace`, `elliptic_form`, `elliptic_local` — the traceless
  redistribution term `R⁽ᵉ⁾ᵢⱼ = (Πᵢⱼ − ⅓Πₖₖδᵢⱼ) − (εᵢⱼ − ⟨uᵢuⱼ⟩ε/k)` and the
  elliptic-relaxation form of the exact Reynolds-stress equation (Eqs. (11.197)–(11.198)),
  and the recovery of the local model `R⁽ᵉ⁾ᵢⱼ = R̄ᵢⱼ` where `f` is uniform
  (Eqs. (11.201)–(11.204)).
* `asm_lrr` — the algebraic stress model with the LRR-IP model gives
  `⟨uᵢuⱼ⟩/k − ⅔δᵢⱼ = ((1 − C₂)/(C_R − 1 + P/ε))(Pᵢⱼ − ⅔Pδᵢⱼ)/ε`, Eqs. (11.217)–(11.218).
* `explicitB`, `explicitB_linear`, `linear_keps_stress`, `explicit_2d_stress` — explicit models
  `bᵢⱼ = Σₙ G⁽ⁿ⁾T⁽ⁿ⁾ᵢⱼ`, the linear `k–ε` relation they contain, and the Reynolds stresses they
  give in two-dimensional flows, Eqs. (11.224)–(11.229).

## Implementation notes

Model specifications (the closures of Chapter 11) are definitions; their consequences are
theorems whose hypotheses state the modeling assumptions.
-/

noncomputable section

namespace PopeTF.Ch11

open Real FieldCalculus Filter MeasureTheory

/-! ### The Reynolds-stress equation and the pressure terms -/

/-- Eq. (11.1): the Reynolds-stress equation `D̄⟨uᵢuⱼ⟩/D̄t + ∂T_kij/∂x_k = Pᵢⱼ + Rᵢⱼ − εᵢⱼ`, for
the values of its terms at a point. -/
def RSEquation (DR divT P R ε : Ten) : Prop := ∀ i j, DR i j + divT i j = P i j + R i j - ε i j

/-- Eqs. (11.2) and (11.165): the isotropic dissipation tensor `εᵢⱼ = ⅔εδᵢⱼ`. -/
def epsIso (ε : ℝ) : Ten := fun i j => 2 / 3 * ε * kd i j

/-- Eq. (11.2): `εᵢᵢ = 2ε`. -/
theorem epsIso_trace (ε : ℝ) : tr (epsIso ε) = 2 * ε := by
  rw [tr_expand]
  simp only [epsIso, pope_idx]
  ring

/-- Eqs. (11.1)–(11.2): half the trace of the Reynolds-stress equation is the kinetic-energy
equation `D̄k/D̄t + ∇·T′ = P − ε`, the pressure–rate-of-strain tensor being traceless. -/
theorem rs_half_trace (DR divT P R : Ten) (ε Pk : ℝ) (h : RSEquation DR divT P R (epsIso ε))
    (hR : tr R = 0) (hP : tr P = 2 * Pk) : tr DR / 2 + tr divT / 2 = Pk - ε := by
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 2
  simp only [tr_expand] at hR hP ⊢
  simp only [epsIso, pope_idx] at h0 h1 h2
  linear_combination (h0 + h1 + h2) / 2 + hR / 2 + hP / 2

/-- Eq. (11.6): the anisotropic part `R⁽ᵃ⁾ᵢⱼ ≡ Πᵢⱼ − ⅓Πₖₖδᵢⱼ` is traceless. -/
theorem aniso_trace (V : Ten) : tr (devPart V) = 0 := by
  simp only [tr_expand, devPart, pope_idx]
  ring

/-- Eqs. (11.5)–(11.8): with `R⁽ᵃ⁾ = Π − ⅓Πₖₖ I` (11.6) and `½Πᵢᵢ = −∇·T⁽ᵖ⁾` (11.8), the
velocity–pressure-gradient tensor is `Πᵢⱼ = R⁽ᵃ⁾ᵢⱼ − ⅔δᵢⱼ∇·T⁽ᵖ⁾` (11.5). -/
theorem vpg_decomposition (V : Ten) (divTp : ℝ) (h8 : tr V / 2 = -divTp) (i j : Fin 3) :
    V i j = devPart V i j - 2 / 3 * kd i j * divTp := by
  simp only [devPart]
  linear_combination (2 / 3 * kd i j) * h8

/-- Eq. (11.7): the pressure transport flux `T⁽ᵖ⁾ ≡ ⟨up′⟩/ρ`. -/
def pressureFlux (up : Vec) (ρ : ℝ) : Vec := fun k => up k / ρ

/-- Eqs. (11.138)–(11.141): written with the deviatoric part `R⁽ᵃ⁾ᵢⱼ` of the
velocity–pressure-gradient tensor, the exact Reynolds-stress equation (11.138) has the isotropic
pressure-transport flux `T⁽ᵖ′⁾_kij = ⅔δᵢⱼ⟨uₖp′⟩/ρ` (11.140); its half trace is the same
kinetic-energy flux `⟨uₖp′⟩/ρ` as that of the flux `T⁽ᵖ⁾` of Eq. (7.193). -/
theorem iso_pressure_transport_trace (up : Vec) (ρ : ℝ) (k : Fin 3) :
    (2 / 3 * kd 0 0 * up k / ρ + 2 / 3 * kd 1 1 * up k / ρ + 2 / 3 * kd 2 2 * up k / ρ) / 2
      = up k / ρ := by
  simp only [pope_idx]
  ring

section Fields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (11.3) and (11.8): for a solenoidal fluctuation `½Πᵢᵢ = −(1/ρ)∂(uᵢp′)/∂xᵢ`. -/
theorem vpg_trace_field (ρ : ℝ) (u : Fin 3 → F) (p : F) (hu : K.div u = 0) :
    (Ch07.velPressGrad K ρ u p 0 0 + Ch07.velPressGrad K ρ u p 1 1
        + Ch07.velPressGrad K ρ u p 2 2) * cst (1 / 2)
      = -(cst ρ⁻¹ * ∑ i, K.dx i (u i * p)) :=
  Ch07.velPressGrad_trace K ρ u p hu

/-- Eq. (11.4): the pressure–rate-of-strain tensor is traceless for `∇·u = 0`. -/
theorem ps_trace_field (ρ : ℝ) (u : Fin 3 → F) (p : F) (hu : K.div u = 0) :
    Ch07.pressStrain K ρ u p 0 0 + Ch07.pressStrain K ρ u p 1 1 + Ch07.pressStrain K ρ u p 2 2
      = 0 :=
  Ch07.pressStrain_trace K ρ u p hu

/-- Eqs. (11.10)–(11.12): the rapid source `−2(∂⟨Uᵢ⟩/∂xⱼ)(∂uⱼ/∂xᵢ)` of the fluctuating pressure. -/
def rapidSource (Ub u : Fin 3 → F) : F := -(2 * ∑ i, ∑ j, K.dx j (Ub i) * K.dx i (u j))

/-- Eqs. (11.10)–(11.12): the slow source `−∂²(uᵢuⱼ − ⟨uᵢuⱼ⟩)/∂xᵢ∂xⱼ`. -/
def slowSource (u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) : F :=
  -∑ i, ∑ j, K.dx i (K.dx j (u i * u j - R i j))

/-- Eqs. (11.9)–(11.12): if `∇²p⁽ʳ⁾/ρ`, `∇²p⁽ˢ⁾/ρ` equal the rapid and slow sources and
`∇²p⁽ʰ⁾ = 0`, then `p′ = p⁽ʳ⁾ + p⁽ˢ⁾ + p⁽ʰ⁾` (11.10) satisfies the full Poisson equation (11.9). -/
theorem pressure_split (ρ : ℝ) (pr ps ph Sr Ss : F) (hr : K.lap pr = cst ρ * Sr)
    (hs : K.lap ps = cst ρ * Ss) (hh : K.lap ph = 0) :
    K.lap (pr + ps + ph) = cst ρ * (Sr + Ss) := by
  have e : K.lap (pr + ps + ph) = K.lap pr + K.lap ps + K.lap ph := by
    simp only [FieldCalculus.lap, map_add, Finset.sum_add_distrib]
  rw [e, hr, hs, hh]
  ring

set_option maxHeartbeats 4000000 in
/-- Exercise 11.1, Eqs. (11.9) and (11.16)–(11.17) (cf. Eq. (11.67)): subtracting the mean
pressure equation (11.17), with `⟨UᵢUⱼ⟩ = ⟨Uᵢ⟩⟨Uⱼ⟩ + ⟨uᵢuⱼ⟩`, from the Poisson equation (11.16)
for `U = ⟨U⟩ + u`, and using continuity for `⟨U⟩` and `u`, gives Eq. (11.9),
`∇²p′/ρ = −2(∂⟨Uᵢ⟩/∂xⱼ)(∂uⱼ/∂xᵢ) − ∂²(uᵢuⱼ − ⟨uᵢuⱼ⟩)/∂xᵢ∂xⱼ`. -/
theorem fluctuating_pressure_poisson (ρ : ℝ) (Ub u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (p pb : F)
    (hp : K.lap p = -(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j ((Ub i + u i) * (Ub j + u j)))))
    (hpb : K.lap pb = -(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j (Ub i * Ub j + R i j))))
    (hUb : K.div Ub = 0) (hu : K.div u = 0) :
    K.lap (p - pb) = cst ρ * (rapidSource K Ub u + slowSource K u R) := by
  have dUb0 : K.dx 0 (K.div Ub) = 0 := by rw [hUb, map_zero]
  have dUb1 : K.dx 1 (K.div Ub) = 0 := by rw [hUb, map_zero]
  have dUb2 : K.dx 2 (K.div Ub) = 0 := by rw [hUb, map_zero]
  have du0 : K.dx 0 (K.div u) = 0 := by rw [hu, map_zero]
  have du1 : K.dx 1 (K.div u) = 0 := by rw [hu, map_zero]
  have du2 : K.dx 2 (K.div u) = 0 := by rw [hu, map_zero]
  simp only [rapidSource, slowSource]
  field_expand at hp hpb hUb hu dUb0 dUb1 dUb2 du0 du1 du2 ⊢
  linear_combination hp - hpb - (2 * cst ρ) * (u 0 * dUb0 + u 1 * dUb1 + u 2 * dUb2
    + (K.dx 0 (u 0) + K.dx 1 (u 1) + K.dx 2 (u 2)) * hUb
    + Ub 0 * du0 + Ub 1 * du1 + Ub 2 * du2)

/-- Eqs. (11.66) and (5.138): the equation for the fluctuating velocity,
`D̄uⱼ/D̄t = −uᵢ∂⟨Uⱼ⟩/∂xᵢ − uᵢ∂uⱼ/∂xᵢ + ∂⟨uᵢuⱼ⟩/∂xᵢ + ν∇²uⱼ − (1/ρ)∂p′/∂xⱼ`. -/
def IsFluctuationEq (ρ ν : ℝ) (Ub u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (p : F) : Prop :=
  ∀ j, K.matD Ub (u j) = -(∑ i, u i * K.dx i (Ub j)) - ∑ i, u i * K.dx i (u j)
    + ∑ i, K.dx i (R i j) + cst ν * K.lap (u j) - cst ρ⁻¹ * K.dx j p

/-- Eqs. (11.66) and (5.138): subtracting the Reynolds equations for `⟨U⟩` (with Reynolds
stresses `R`) from the Navier–Stokes equations for `U = ⟨U⟩ + u` gives the fluctuation equation,
with `p′ = p − ⟨p⟩`. -/
theorem fluctuation_equation (ρ ν : ℝ) (Ub u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (P Pb : F)
    (hns : ∀ j, K.matD (fun i => Ub i + u i) (Ub j + u j)
      = -(cst ρ⁻¹ * K.dx j P) + cst ν * K.lap (Ub j + u j))
    (hrans : ∀ j, K.matD Ub (Ub j)
      = -(cst ρ⁻¹ * K.dx j Pb) + cst ν * K.lap (Ub j) - ∑ i, K.dx i (R i j)) :
    IsFluctuationEq K ρ ν Ub u R (P - Pb) := by
  intro j
  have h1 := hns j
  have h2 := hrans j
  field_expand at h1 h2 ⊢
  linear_combination h1 - h2

end Fields

section Avg

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F}

/-- Eq. (11.16): averaging the Poisson equation `∇²p/ρ = −∂²(UᵢUⱼ)/∂xᵢ∂xⱼ` gives the mean
pressure equation `∇²⟨p⟩/ρ = −∂²⟨UᵢUⱼ⟩/∂xᵢ∂xⱼ`. -/
theorem mean_pressure_poisson (A : ReynoldsAvg K) (ρ : ℝ) (U : Fin 3 → F)
    (p : F) (hp : K.lap p = -(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j (U i * U j)))) :
    K.lap (A.avg p) = -(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j (A.avg (U i * U j)))) := by
  have h : A.avg (K.lap p) = A.avg (-(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j (U i * U j)))) := by
    rw [hp]
  simp only [FieldCalculus.lap, map_sum, map_neg, A.avg_cst_mul, A.avg_dx] at h ⊢
  exact h

end Avg

/-! ### Green's-function representations -/

/-- The Euclidean norm `|r|` on `Vec`. -/
def rnorm (r : Vec) : ℝ := Real.sqrt (nsq r)

/-- Second partial derivative `∂²f/∂r_k∂r_l` of a function on `Vec`. -/
def pd2 (f : Vec → ℝ) (k l : Fin 3) (r : Vec) : ℝ :=
  fderiv ℝ (fun s => fderiv ℝ f s (Pi.single l 1)) r (Pi.single k 1)

/-- Eqs. (11.15) and (11.20): the fourth-order tensor
`Mᵢⱼₖₗ = −(1/4π)∫ (1/|r|) ∂²Rᵢⱼ(r)/∂r_k∂r_l dr` built from the two-point correlation. -/
def Mtensor (R : Fin 3 → Fin 3 → Vec → ℝ) (i j k l : Fin 3) : ℝ :=
  -(1 / (4 * π)) * ∫ r, 1 / rnorm r * pd2 (R i j) k l r

/-- Eqs. (11.18)–(11.19) and (11.179): the free-space solution of `∇²φ = S`,
`φ(x) = −(1/4π)∫ S(y)/|x − y| dy`. -/
def greenSolution (S : Vec → ℝ) (x : Vec) : ℝ := -(1 / (4 * π)) * ∫ y, S y / rnorm (x - y)

/-- Exercise 11.16, Eq. (11.106): the Green's-function solution `mᵢⱼₖₗ` of the Poisson equation
`∂²mᵢⱼₖₗ/∂r_q∂r_q = ∂²Rᵢⱼ/∂r_k∂r_l`, evaluated at the origin, is
`mᵢⱼₖₗ(0) = −(1/4π)∫ (1/|r|) ∂²Rᵢⱼ/∂r_k∂r_l dr = Mᵢⱼₖₗ`. -/
theorem greenSolution_origin (R : Fin 3 → Fin 3 → Vec → ℝ) (i j k l : Fin 3) :
    greenSolution (pd2 (R i j) k l) 0 = Mtensor R i j k l := by
  have e : ∀ y : Vec, pd2 (R i j) k l y / rnorm (0 - y) = 1 / rnorm y * pd2 (R i j) k l y := by
    intro y
    have h : rnorm (0 - y) = rnorm y := by
      simp only [rnorm, nsq, dot, zero_sub, Pi.neg_apply, neg_mul_neg]
    rw [h]
    ring
  simp only [greenSolution, Mtensor, e]

/-! ### Return to isotropy and realizability -/

/-- Eq. (11.40): the sufficient condition `C_μ ≤ 3^{−1/2}(Sk/ε)⁻¹` for the k–ε Reynolds stresses
to be realizable. -/
def KEpsRealizable (Cμ S k ε : ℝ) : Prop := Cμ ≤ 1 / Real.sqrt 3 * (S * k / ε)⁻¹

/-- Eqs. (11.41)–(11.42): `E(V, α) ≡ α⁻² C⁻¹ᵢⱼ(Vᵢ − ⟨Uᵢ⟩)(Vⱼ − ⟨Uⱼ⟩)`; `E ≤ 1` is an ellipsoid in
velocity space. -/
def ellipsoidE (Cinv : Ten) (U V : Vec) (α : ℝ) : ℝ :=
  1 / α ^ 2 * ∑ i, ∑ j, Cinv i j * (V i - U i) * (V j - U j)

/-- Eq. (11.42): the realizability ellipsoid `{V : E(V, α) ≤ 1}`. -/
def realizabilityEllipsoid (Cinv : Ten) (U : Vec) (α : ℝ) : Set Vec :=
  {V | ellipsoidE Cinv U V α ≤ 1}

/-- Eq. (11.43): for joint-normal velocities the probability of the ellipsoid is
`(2/π)^{1/2} ∫₀^α s² e^{−s²/2} ds` (the χ-distribution with three degrees of freedom). -/
def chiThreeCdf (α : ℝ) : ℝ := Real.sqrt (2 / π) * ∫ s in (0 : ℝ)..α, s ^ 2 * Real.exp (-(s ^ 2) / 2)

/-- Eq. (11.43): the probability vanishes for `α = 0`. -/
theorem chiThreeCdf_zero : chiThreeCdf 0 = 0 := by
  simp [chiThreeCdf]

/-- Eq. (11.44): under Rotta's model `dbᵢⱼ/dt = −c bᵢⱼ` (with `c = (C_R − 1)ε/k`), the normalized
rate of return to isotropy is `d ln(bᵢⱼbᵢⱼ)/dt = −2c`. -/
theorem rotta_log_rate (b : Fin 3 → Fin 3 → ℝ → ℝ) (c t : ℝ)
    (hb : ∀ i j, HasDerivAt (b i j) (-c * b i j t) t) (hpos : 0 < ∑ i, ∑ j, b i j t ^ 2) :
    HasDerivAt (fun s => Real.log (∑ i, ∑ j, b i j s ^ 2)) (-2 * c) t := by
  have hne := hpos.ne'
  have hsq : ∀ i j, HasDerivAt (fun s => b i j s ^ 2) (2 * b i j t * (-c * b i j t)) t :=
    fun i j => ((hb i j).pow 2).congr_deriv (by field_ring)
  have hsum : HasDerivAt (fun s => ∑ i, ∑ j, b i j s ^ 2)
      (∑ i, ∑ j, 2 * b i j t * (-c * b i j t)) t :=
    HasDerivAt.sum fun i _ => HasDerivAt.sum fun j _ => hsq i j
  have e : ∑ i, ∑ j, 2 * b i j t * (-c * b i j t) = -2 * c * ∑ i, ∑ j, b i j t ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e] at hsum
  refine (hsum.log hne).congr_deriv ?_
  field_ring

/-- Eqs. (11.53)–(11.56): the evolution `dF/dt = (ε/k)F⁽³⁾` of Lumley's `F`; a trajectory leaves
the realizable region across the two-component line when `F = 0` and `dF/dt < 0` (11.54). -/
def LeavesRealizable (F : ℝ → ℝ) (t : ℝ) : Prop := F t = 0 ∧ deriv F t < 0

/-- Eq. (11.55): the trajectory turns back into the realizable region (`F = 0`, `dF/dt > 0`). -/
def EntersRealizable (F : ℝ → ℝ) (t : ℝ) : Prop := F t = 0 ∧ 0 < deriv F t

/-- Eq. (11.56): tangency with the boundary from inside (`F = dF/dt = 0`, `d²F/dt² > 0`). -/
def TouchesRealizable (F : ℝ → ℝ) (t : ℝ) : Prop :=
  F t = 0 ∧ deriv F t = 0 ∧ 0 < deriv (deriv F) t

/-- Eq. (11.57): Speziale's coefficients `f⁽¹⁾ = −3.4`, `f⁽²⁾ = 4.2`. -/
def spezialeF : ℝ × ℝ := (-3.4, 4.2)

/-! ### Rapid distortion theory -/

/-- Eq. (11.65): the magnitude of the mean strain rate `S ≡ (2S̄ᵢⱼS̄ᵢⱼ)^{1/2}`. -/
def strainMag (A : Ten) : ℝ := Real.sqrt (2 * ∑ i, ∑ j, symPart A i j ^ 2)

section RDTFields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (11.66)–(11.69): the rapid-distortion equations for a homogeneous fluctuation in a
uniform mean gradient: `D̄uⱼ/D̄t = −uᵢ∂⟨Uⱼ⟩/∂xᵢ − (1/ρ)∂p⁽ʳ⁾/∂xⱼ` (11.68) and
`∇²p⁽ʳ⁾/ρ = −2(∂⟨Uᵢ⟩/∂xⱼ)(∂uⱼ/∂xᵢ)` (11.69). -/
structure IsRDT (ρ : ℝ) (Ub u : Fin 3 → F) (pr : F) : Prop where
  mom : ∀ j, K.matD Ub (u j) = -(∑ i, u i * K.dx i (Ub j)) - cst ρ⁻¹ * K.dx j pr
  poisson : K.lap pr = cst ρ * rapidSource K Ub u
  cont : K.div u = 0

end RDTFields

/-- Eqs. (11.70)–(11.73): with the strain time `s(t) = ∫₀ᵗ S dt′` (11.70), a solution `ũ(s)` of the
rescaled equation `dũ/ds = g(ũ)` (11.73) gives `u(t) = ũ(s(t))` with `du/dt = S(t) g(u)`. -/
theorem strain_time (ut : ℝ → ℝ) (s : ℝ → ℝ) (g : ℝ → ℝ) (S t : ℝ)
    (hu : HasDerivAt ut (g (ut (s t))) (s t)) (hs : HasDerivAt s S t) :
    HasDerivAt (fun t => ut (s t)) (S * g (ut (s t))) t := by
  have h := hu.comp t hs
  refine h.congr_deriv ?_
  ring

/-- Eq. (11.75): for irrotational mean flow (`∂⟨Uᵢ⟩/∂xⱼ` symmetric), vortex stretching
`ωᵢ∂⟨Uⱼ⟩/∂xᵢ` equals `ωᵢS̄ᵢⱼ`. -/
theorem stretching_irrotational (A : Ten) (ω : Vec) (hA : ∀ i j, A i j = A j i) (j : Fin 3) :
    ∑ i, ω i * A j i = ∑ i, ω i * symPart A i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [symPart, hA j i]
  ring

/-- Eqs. (11.80) and (11.84)–(11.85): for a Fourier mode under rapid distortion by a uniform
gradient `Aᵢⱼ = ∂⟨Uᵢ⟩/∂xⱼ`, the evolutions `dκ̂ⱼ/dt = −κ̂ᵢAᵢⱼ` and
`dûⱼ/dt = −ûₖAₗₖ(δⱼₗ − 2êⱼêₗ)` (with `κ̂ = |κ̂|ê`, `|ê| = 1`) preserve continuity:
`d(κ̂·û)/dt = 0`. -/
theorem rdt_mode_continuity (A : Ten) (κ u e : Vec) (s : ℝ) (he : ∀ i, κ i = s * e i)
    (hn : nsq e = 1) :
    ∑ j, ((-∑ i, κ i * A i j) * u j
      + κ j * (-∑ k, u k * ∑ l, A l k * (kd j l - 2 * e j * e l))) = 0 := by
  simp only [nsq, dot, Fin.sum_univ_three] at hn
  simp only [he, Fin.sum_univ_three, pope_idx]
  linear_combination (2 * s * (e 0 * (A 0 0 * u 0 + A 0 1 * u 1 + A 0 2 * u 2)
    + e 1 * (A 1 0 * u 0 + A 1 1 * u 1 + A 1 2 * u 2)
    + e 2 * (A 2 0 * u 0 + A 2 1 * u 1 + A 2 2 * u 2))) * hn

/-- Eq. (11.86): with `κ̂ = sê` and `dκ̂ₗ/dt = −κ̂ₘAₘₗ`, the quotient rule
`dê/dt = (dκ̂/dt − ê ds/dt)/s` with `ds/dt = ê·dκ̂/dt` gives
`dêᵢ/dt = −Aₘₗêₘ(δᵢₗ − êᵢêₗ)`. -/
theorem rdt_unit_wavenumber (A : Ten) (e : Vec) (s : ℝ) (hs : s ≠ 0) (i : Fin 3) :
    (-(∑ m, s * e m * A m i) - e i * ∑ l, e l * (-∑ m, s * e m * A m l)) / s
      = -∑ m, ∑ l, A m l * e m * (kd i l - e i * e l) := by
  revert i
  refine fin3_ind ?_ ?_ ?_ <;> simp only [Fin.sum_univ_three, pope_idx] <;> field_ring

/-- Exercise 11.11, Eqs. (11.87)–(11.88): in the uniform-gradient mean flow
`⟨Uⱼ⟩ = (∂⟨Uⱼ⟩/∂xₗ)xₗ = Aⱼₗxₗ` (11.87), the factor `φ = φ̂e^{iκ̂(t)·x}` of a Fourier mode, whose
spatial derivatives are `∂φ/∂xⱼ = iκ̂ⱼφ`, evolves by
`D̄φ/D̄t = ∂φ/∂t + ⟨Uⱼ⟩∂φ/∂xⱼ = iφxₗ(dκ̂ₗ/dt + κ̂ⱼ∂⟨Uⱼ⟩/∂xₗ)` (11.88) (here `κ' = dκ̂/dt`); the
bracket vanishes when `κ̂` evolves by `dκ̂ₗ/dt = −κ̂ⱼ∂⟨Uⱼ⟩/∂xₗ`, the case of `phase_convected`. -/
theorem rdt_phase_material (A : Ten) (κ : ℝ → Vec) (κ' x : Vec) (φh : ℂ) (t : ℝ)
    (hκ : HasDerivAt κ κ' t) :
    ∃ d, HasDerivAt (fun s => φh * Complex.exp (Complex.I * ((∑ m, κ s m * x m : ℝ) : ℂ))) d t ∧
      d + ∑ j, ((∑ l, A j l * x l : ℝ) : ℂ)
          * (Complex.I * κ t j * (φh * Complex.exp (Complex.I * ((∑ m, κ t m * x m : ℝ) : ℂ))))
        = Complex.I * (φh * Complex.exp (Complex.I * ((∑ m, κ t m * x m : ℝ) : ℂ)))
          * ∑ l, (x l : ℂ) * ((κ' l : ℂ) + ∑ j, (κ t j : ℂ) * A j l) := by
  have hc : ∀ m, HasDerivAt (fun s => κ s m) (κ' m) t := fun m => (hasDerivAt_pi.mp hκ) m
  have hθ : HasDerivAt (fun s => ∑ m, κ s m * x m) (∑ m, κ' m * x m) t :=
    HasDerivAt.sum fun m _ => (hc m).mul_const (x m)
  have hE := (((hθ.ofReal_comp).const_mul Complex.I).cexp).const_mul φh
  refine ⟨_, hE, ?_⟩
  simp only [Fin.sum_univ_three]
  push_cast
  ring

section ScalarGradient

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Exercise 11.12, Eq. (11.89): if a scalar `φ` is conserved, `D̄φ/D̄t = ∂φ/∂t + ⟨Uⱼ⟩∂φ/∂xⱼ = 0`,
its gradient `gₗ = ∂φ/∂xₗ` evolves by `D̄gₗ/D̄t = −gⱼ∂⟨Uⱼ⟩/∂xₗ` (shown here for any mean velocity
field, the uniform-gradient flow of Exercise 11.11 included). -/
theorem conserved_gradient (Ub : Fin 3 → F) (φ : F) (h : K.matD Ub φ = 0) (l : Fin 3) :
    K.matD Ub (K.dx l φ) = -∑ j, K.dx j φ * K.dx l (Ub j) := by
  have h0 : K.dx 0 (K.matD Ub φ) = 0 := by rw [h, map_zero]
  have h1 : K.dx 1 (K.matD Ub φ) = 0 := by rw [h, map_zero]
  have h2 : K.dx 2 (K.matD Ub φ) = 0 := by rw [h, map_zero]
  revert l
  refine fin3_ind ?_ ?_ ?_
  · field_expand at h0 ⊢
    linear_combination h0
  · field_expand at h1 ⊢
    linear_combination h1
  · field_expand at h2 ⊢
    linear_combination h2

end ScalarGradient

/-- Exercise 11.13, Eqs. (11.69) and (11.90): for a mode `u = ûe^{iκ̂·x}`, `p⁽ʳ⁾ = p̂e^{iκ̂·x}`,
the rapid-pressure Poisson equation (11.69) reads `−κ̂²p̂/ρ = −2Aₗₖ(iκ̂ₗ)ûₖ`, which gives
`p̂ = 2iρ κ̂ₗûₖAₗₖ/κ̂²` (11.90); here `S` stands for `κ̂ₗûₖAₗₖ`. -/
theorem rdt_mode_pressure (ρ κ2 : ℝ) (hκ : κ2 ≠ 0) (hρ : ρ ≠ 0) (p S : ℂ)
    (h : -(κ2 : ℂ) * p / ρ = -2 * (Complex.I * S)) :
    p = Complex.I * 2 * ρ * S / κ2 := by
  have hκ' : (κ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  linear_combination (-(ρ : ℂ) * (κ2 : ℂ)⁻¹) * h - p * ((ρ : ℂ) * (ρ : ℂ)⁻¹) * mul_inv_cancel₀ hκ'
    - p * mul_inv_cancel₀ hρ'

/-- Exercise 11.16, Eqs. (11.107)–(11.108), for a field of Fourier modes (the spectrum
`Φᵢⱼ(κ) = Σ δ(κ − κ̂)Φ⁽ⁿ⁾` a finite sum of delta functions, `m` with coefficients `m̂⁽ⁿ⁾`):
each derivative `∂/∂r_j` acts on a mode as the factor `iκ̂ⱼ`, so Eq. (11.105) for the coefficients,
`(iκ̂_q)(iκ̂_q)m̂⁽ⁿ⁾ = (iκ̂ₖ)(iκ̂ₗ)Φ⁽ⁿ⁾`, is its Fourier transform `−κ̂²m̂⁽ⁿ⁾ = −κ̂ₖκ̂ₗΦ⁽ⁿ⁾`
(11.107); hence `mᵢⱼₖₗ(0) = Σ m̂⁽ⁿ⁾ = Σ Φ⁽ⁿ⁾κ̂ₖκ̂ₗ/κ̂²` (11.108), the Fourier form of `Mᵢⱼₖₗ`
(here `κ̂² = nsq (κ n)`). -/
theorem m_fourier_modes {ι : Type*} (s : Finset ι) (κ : ι → Vec) (Φ mh : ι → ℂ) (k l : Fin 3)
    (hκ : ∀ n, nsq (κ n) ≠ 0)
    (h : ∀ n, (∑ q, (Complex.I * κ n q) * (Complex.I * κ n q)) * mh n
      = (Complex.I * κ n k) * (Complex.I * κ n l) * Φ n) :
    (∀ n, -(nsq (κ n) : ℂ) * mh n = -((κ n k : ℂ) * κ n l) * Φ n) ∧
      ∑ n ∈ s, mh n = ∑ n ∈ s, Φ n * ((κ n k : ℂ) * κ n l / nsq (κ n)) := by
  have hI : ∀ a b : ℂ, Complex.I * a * (Complex.I * b) = -(a * b) := by
    intro a b
    rw [show Complex.I * a * (Complex.I * b) = Complex.I * Complex.I * (a * b) by ring,
      Complex.I_mul_I]
    ring
  have h1 : ∀ n, -(nsq (κ n) : ℂ) * mh n = -((κ n k : ℂ) * κ n l) * Φ n := by
    intro n
    have e := h n
    simp only [hI, Fin.sum_univ_three] at e
    simp only [nsq, dot, Fin.sum_univ_three]
    push_cast
    linear_combination e
  refine ⟨h1, Finset.sum_congr rfl fun n _ => ?_⟩
  have hc : (nsq (κ n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hκ n)
  rw [mul_div_assoc', eq_div_iff hc]
  linear_combination -(h1 n)

/-- Eqs. (11.126)–(11.127) and the last relation of Eq. (11.109): for a finite set of modes with
unit directions `ê`, `Mᵢⱼₖₗ = Σ ⟨û*ᵢûⱼ⟩êₖêₗ` contracts to `Mᵢⱼₖₖ = Σ ⟨û*ᵢûⱼ⟩ = ⟨uᵢuⱼ⟩`. -/
theorem M_contraction {ι : Type*} (s : Finset ι) (Φ : ι → Ten) (e : ι → Vec)
    (he : ∀ n, nsq (e n) = 1) (i j : Fin 3) :
    ∑ k, ∑ n ∈ s, Φ n i j * e n k * e n k = ∑ n ∈ s, Φ n i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := he n
  simp only [nsq, dot, Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three]
  linear_combination Φ n i j * h

/-- Eq. (11.119): in rapid distortion `d⟨uᵢuⱼ⟩/dt = Pᵢⱼ + R⁽ʳ⁾ᵢⱼ`; with
`R⁽ʳ⁾ᵢⱼ = −(9/10)(Pᵢⱼ − ⅔Pδᵢⱼ)` (11.121) the kinetic energy obeys `dk/dt = P`. -/
theorem rdt_energy (P : Ten) (Pk : ℝ) (hP : tr P = 2 * Pk) :
    tr (fun i j => P i j + -(9 / 10) * (P i j - 2 / 3 * Pk * kd i j)) / 2 = Pk := by
  simp only [tr_expand, pope_idx] at hP ⊢
  linear_combination hP / 20

/-- Eq. (11.123): plane strain with `∂⟨U₁⟩/∂x₁ = Sλ`, `∂⟨U₂⟩/∂x₂ = −Sλ` gives
`P₁₁ = −2⟨u₁²⟩Sλ`, `P₂₂ = 2⟨u₂²⟩Sλ`, `P₃₃ = 0`. -/
theorem production_plane_strain (R G : Ten) (a : ℝ) (h00 : G 0 0 = a) (h11 : G 1 1 = -a)
    (h22 : G 2 2 = 0) (h01 : G 0 1 = 0) (h02 : G 0 2 = 0) (h10 : G 1 0 = 0) (h12 : G 1 2 = 0)
    (h20 : G 2 0 = 0) (h21 : G 2 1 = 0) :
    Ch07.production R G 0 0 = -2 * R 0 0 * a ∧ Ch07.production R G 1 1 = 2 * R 1 1 * a ∧
      Ch07.production R G 2 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Ch07.production, Fin.sum_univ_three, h00, h11, h22, h01, h02, h10, h12, h20,
      h21] <;>
    ring

/-- Eq. (11.125): in simple shear `P₁₁ = −2⟨u₁u₂⟩S` and `P₁₂ = −⟨u₂²⟩S`. -/
theorem production_shear_rdt (R : Ten) (S : ℝ) (G : Ten)
    (hG : ∀ i j, G i j = if i = 0 ∧ j = 1 then S else 0) :
    Ch07.production R G 0 0 = -2 * R 0 1 * S ∧ Ch07.production R G 0 1 = -R 1 1 * S :=
  ⟨(Ch07.production_simple_shear R S G hG).1, (Ch07.production_simple_shear R S G hG).2.2.2.1⟩

/-! ### Normalized gradients, transport and the dissipation equation -/

/-- Eq. (11.136): the normalized mean rate of strain `Ŝᵢⱼ = ½(k/ε)(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)`. -/
def normStrain (k ε : ℝ) (A : Ten) : Ten := fun i j => 1 / 2 * (k / ε) * (A i j + A j i)

/-- Eq. (11.137): the normalized mean rotation `Ω̂ᵢⱼ = ½(k/ε)(∂⟨Uᵢ⟩/∂xⱼ − ∂⟨Uⱼ⟩/∂xᵢ)`. -/
def normRot (k ε : ℝ) (A : Ten) : Ten := fun i j => 1 / 2 * (k / ε) * (A i j - A j i)

/-- Eqs. (11.136)–(11.137): `Ŝ + Ω̂ = (k/ε)∂⟨U⟩/∂x`. -/
theorem normStrain_add_normRot (k ε : ℝ) (A : Ten) (i j : Fin 3) :
    normStrain k ε A i j + normRot k ε A i j = k / ε * A i j := by
  simp only [normStrain, normRot]
  ring

/-- Eq. (11.146): Shir's gradient-diffusion model `T_kij = −C_s(k²/ε)∂⟨uᵢuⱼ⟩/∂x_k`
(`dR k i j = ∂⟨uᵢuⱼ⟩/∂x_k`). -/
def shirFlux (Cs k ε : ℝ) (dR : Fin 3 → Ten) (kk i j : Fin 3) : ℝ := -(Cs * k ^ 2 / ε) * dR kk i j

/-- Eq. (11.147): the Daly–Harlow model `T_kij = −C_s(k/ε)⟨u_ku_l⟩∂⟨uᵢuⱼ⟩/∂x_l`. -/
def dalyHarlowFlux (Cs k ε : ℝ) (R : Ten) (dR : Fin 3 → Ten) (kk i j : Fin 3) : ℝ :=
  -(Cs * k / ε) * ∑ l, R kk l * dR l i j

/-- Eq. (11.148): the symmetric model `T_kij = −C_s(k²/ε)(∂⟨uⱼu_k⟩/∂xᵢ + ∂⟨uᵢu_k⟩/∂xⱼ +
∂⟨uᵢuⱼ⟩/∂x_k)`. -/
def symmetricFlux (Cs k ε : ℝ) (dR : Fin 3 → Ten) (kk i j : Fin 3) : ℝ :=
  -(Cs * k ^ 2 / ε) * (dR i j kk + dR j i kk + dR kk i j)

/-- Eq. (11.149): the Hanjalić–Launder model
`T_kij = −C_s(k/ε)(⟨uᵢu_l⟩∂⟨uⱼu_k⟩/∂x_l + ⟨uⱼu_l⟩∂⟨uᵢu_k⟩/∂x_l + ⟨u_ku_l⟩∂⟨uᵢuⱼ⟩/∂x_l)`. -/
def hanjalicLaunderFlux (Cs k ε : ℝ) (R : Ten) (dR : Fin 3 → Ten) (kk i j : Fin 3) : ℝ :=
  -(Cs * k / ε) * ∑ l, (R i l * dR l j kk + R j l * dR l i kk + R kk l * dR l i j)

/-- Eqs. (11.146)–(11.147): for isotropic stresses `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ` the Daly–Harlow flux is
`⅔` of Shir's flux. -/
theorem dalyHarlow_isotropic (Cs k ε : ℝ) (dR : Fin 3 → Ten) (kk i j : Fin 3) :
    dalyHarlowFlux Cs k ε (fun a b => 2 / 3 * k * kd a b) dR kk i j
      = 2 / 3 * shirFlux Cs k ε dR kk i j := by
  revert kk
  refine fin3_ind ?_ ?_ ?_ <;> simp only [dalyHarlowFlux, shirFlux, Fin.sum_univ_three, pope_idx] <;>
    ring

/-- Eqs. (11.147) and (11.149): the Daly–Harlow and Hanjalić–Launder fluxes are symmetric in
`i, j` when the stress gradients are. -/
theorem flux_symmetric (Cs k ε : ℝ) (R : Ten) (dR : Fin 3 → Ten)
    (hdR : ∀ l i j, dR l i j = dR l j i) (kk i j : Fin 3) :
    dalyHarlowFlux Cs k ε R dR kk i j = dalyHarlowFlux Cs k ε R dR kk j i ∧
      hanjalicLaunderFlux Cs k ε R dR kk i j = hanjalicLaunderFlux Cs k ε R dR kk j i := by
  constructor
  · simp only [dalyHarlowFlux, hdR _ i j]
  · simp only [hanjalicLaunderFlux]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hdR l i j]
    ring

/-- Eq. (11.150): the source of the model dissipation equation,
`C_ε1Pε/k − C_ε2ε²/k`, and its diffusion coefficient `C_ε(k/ε)⟨uᵢuⱼ⟩`. -/
def epsSource (Cε1 Cε2 P ε k : ℝ) : ℝ := Cε1 * P * ε / k - Cε2 * ε ^ 2 / k

/-- Eq. (11.151): Launder's anisotropy-dependent coefficients
`C_ε1 = 1.0`, `C_ε2 = 1.92/(1 + 3.4ηF)` (as printed). -/
def launderCoeffs (η F : ℝ) : ℝ × ℝ := (1.0, 1.92 / (1 + 3.4 * η * F))

/-- Eq. (11.152), part 1: in the log-law region `ε = u_τ³/(κy)`, so the modeled flux
`C_ε(k/ε)⟨v²⟩ dε/dy = −C_εk⟨v²⟩/y` has `y`-derivative `C_εk⟨v²⟩/y²`. -/
theorem log_layer_eps_flux (Cε k vv y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y => -(Cε * k * vv) / y) (Cε * k * vv / y ^ 2) y := by
  have h := (hasDerivAt_inv hy).const_mul (-(Cε * k * vv))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · ring
  · simp only [div_eq_mul_inv]

/-- Eq. (11.152), part 2: the balance of diffusion and source in the log layer,
`C_εk⟨v²⟩/y² + (C_ε1 − C_ε2)ε²/k = 0` with `ε = u_τ³/(κy)`, `u_τ² = 2k|b₁₂|` and
`⟨v²⟩ = 2k(b₂₂ + ⅓)`, determines the von Kármán constant:
`κ² = 4(C_ε2 − C_ε1)|b₁₂|³/(C_ε(b₂₂ + ⅓))`. -/
theorem eps_eq_karman (Cε Cε1 Cε2 k vv uτ κ y b12 b22 : ℝ) (hk : 0 < k) (hy : 0 < y)
    (hκ : κ ≠ 0) (hCε : Cε ≠ 0) (hb : b22 + 1 / 3 ≠ 0)
    (hbal : Cε * k * vv / y ^ 2 + (Cε1 - Cε2) * (uτ ^ 3 / (κ * y)) ^ 2 / k = 0)
    (huv : uτ ^ 2 = 2 * k * |b12|) (hvv : vv = 2 * k * (b22 + 1 / 3)) :
    κ ^ 2 = 4 * (Cε2 - Cε1) * |b12| ^ 3 / (Cε * (b22 + 1 / 3)) := by
  have hk0 := hk.ne'
  have hy0 := hy.ne'
  have h6 : uτ ^ 6 = 8 * k ^ 3 * |b12| ^ 3 := by
    rw [show uτ ^ 6 = (uτ ^ 2) ^ 3 by ring, huv]
    ring
  have e1 : Cε * k * vv / y ^ 2 = (Cε2 - Cε1) * (uτ ^ 3 / (κ * y)) ^ 2 / k := by
    linear_combination hbal
  rw [div_eq_div_iff (pow_ne_zero 2 hy0) hk0] at e1
  have e2 : (uτ ^ 3 / (κ * y)) ^ 2 * y ^ 2 = uτ ^ 6 / κ ^ 2 := by field_ring
  have key : Cε * k * vv * k = (Cε2 - Cε1) * (uτ ^ 6 / κ ^ 2) := by
    linear_combination e1 + (Cε2 - Cε1) * e2
  rw [hvv, h6] at key
  have key2 : Cε * k * (2 * k * (b22 + 1 / 3)) * k * κ ^ 2
      = (Cε2 - Cε1) * (8 * k ^ 3 * |b12| ^ 3) := by
    rw [key]
    field_ring
  have key3 : κ ^ 2 * (Cε * (b22 + 1 / 3)) = 4 * (Cε2 - Cε1) * |b12| ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 3 hk0))
    linear_combination key2
  rw [eq_div_iff (mul_ne_zero hCε hb)]
  exact key3

/-! ### Near-wall treatments -/

/-- Eqs. (11.153)–(11.154): with `τ_η = (ν/ε)^{1/2}`, the shear parameter `τ_η∂⟨U⟩/∂y` satisfies
`(τ_η∂⟨U⟩/∂y)² = 1/ε₀⁺` at the wall (`∂⟨U⟩/∂y = u_τ²/ν`, `ε = ε₀⁺u_τ⁴/ν`) and
`(τ_η∂⟨U⟩/∂y)² = 1/(κy⁺)` in the log-law region (`∂⟨U⟩/∂y = u_τ/(κy)`, `ε = u_τ³/(κy)`). -/
theorem shear_parameter_wall (ν uτ ε0p τη : ℝ) (hν : ν ≠ 0) (hu : uτ ≠ 0) (he : ε0p ≠ 0)
    (hτ : τη ^ 2 = ν / (ε0p * uτ ^ 4 / ν)) : (τη * (uτ ^ 2 / ν)) ^ 2 = 1 / ε0p := by
  rw [mul_pow, hτ]
  field_ring

/-- Eq. (11.154): the log-law value `(τ_η∂⟨U⟩/∂y)² = (κy⁺)⁻¹`. -/
theorem shear_parameter_log (ν uτ κ y τη : ℝ) (hu : uτ ≠ 0) (hκ : κ ≠ 0) (hy : y ≠ 0)
    (hτ : τη ^ 2 = ν / (uτ ^ 3 / (κ * y))) : (τη * (uτ / (κ * y))) ^ 2 = 1 / (κ * (y * uτ / ν)) := by
  rw [mul_pow, hτ]
  field_ring

/-- Eq. (11.155): the damped turbulent viscosity `ν_T = f_μC_μk²/ε`. -/
def dampedViscosity (fμ Cμ k ε : ℝ) : ℝ := fμ * Cμ * k ^ 2 / ε

/-- Eq. (11.157): the Rodi–Mansour damping function `f_μ = 1 − exp(−0.0002y⁺ − 0.00065y⁺²)`. -/
def rodiMansourFmu (yp : ℝ) : ℝ := 1 - Real.exp (-0.0002 * yp - 0.00065 * yp ^ 2)

/-- Eq. (11.157): `f_μ` vanishes at the wall. -/
theorem rodiMansourFmu_zero : rodiMansourFmu 0 = 0 := by
  simp [rodiMansourFmu]

/-- Eqs. (11.158) and (11.209): Durbin's viscosity `ν_T = C′_μ⟨v²⟩k/ε`. -/
def durbinViscosity (Cμ' vv k ε : ℝ) : ℝ := Cμ' * vv * k / ε

/-- Eq. (11.159): the right-hand side of the low-Reynolds-number k equation,
`∇·((ν + ν_T/σ_k)∇k) + P − ε`, given the divergence term `D`. -/
def lowReKSource (D P ε : ℝ) : ℝ := D + P - ε

/-- Eq. (11.160): the wall value `ε₀ = ν∂²k/∂y²|₀ = 2ν(∂k^{1/2}/∂y)²|₀` (cf. (7.73)): with
`k = ½By²` near the wall, `2ν(d(k^{1/2})/dy)² = 2ν(B/2) = νB = ν d²k/dy²`. -/
theorem wall_eps_value (B ν : ℝ) (hB : 0 ≤ B) : 2 * ν * Real.sqrt (B / 2) ^ 2 = ν * B := by
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- Eq. (11.161): the Jones–Launder variable `ε̃ ≡ ε − ε₀`. -/
def jonesLaunderEps (ε ε0 : ℝ) : ℝ := ε - ε0

/-- Eq. (11.162): the Jones–Launder dissipation source `C_ε1f₁ε̃P/k − C_ε2f₂ε̃²/k + E`. -/
def jonesLaunderSource (Cε1 Cε2 f1 f2 εt P k E : ℝ) : ℝ :=
  Cε1 * f1 * εt * P / k - Cε2 * f2 * εt ^ 2 / k + E

/-- Eq. (11.163): Durbin's timescale `T ≡ max(τ, C_Tτ_η)` with `τ_η = (ν/ε)^{1/2}`. -/
def durbinTimescale (k ε ν CT : ℝ) : ℝ := max (k / ε) (CT * Real.sqrt (ν / ε))

/-- Eq. (11.164): the dissipation source `C_ε1P/T − C_ε2ε/T`; for `T = k/ε` it is the standard
source `C_ε1Pε/k − C_ε2ε²/k`. -/
theorem timescale_source (Cε1 Cε2 P ε k : ℝ) (hk : k ≠ 0) :
    Cε1 * P / (k / ε) - Cε2 * ε / (k / ε) = epsSource Cε1 Cε2 P ε k := by
  simp only [epsSource]
  field_ring

/-- Eq. (11.166): near the wall `εᵢⱼ/ε = ⟨uᵢuⱼ⟩/k` (`i, j ≠ 2`), `εᵢ₂/ε = 2⟨uᵢu₂⟩/k` (`i ≠ 2`)
and `ε₂₂/ε = 4⟨u₂²⟩/k` (the book's suffix 2 is the index `1`). -/
def NearWallDissipation (εt R : Ten) (ε k : ℝ) : Prop :=
  (∀ i j, i ≠ 1 → j ≠ 1 → εt i j / ε = R i j / k) ∧ εt 0 1 / ε = 2 * R 0 1 / k ∧
    εt 2 1 / ε = 2 * R 2 1 / k ∧ εt 1 1 / ε = 4 * R 1 1 / k

/-- Eq. (11.169): the blended dissipation `εᵢⱼ = f_sε*ᵢⱼ + (1 − f_s)⅔εδᵢⱼ`. -/
def blendedDissipation (fs : ℝ) (εstar : Ten) (ε : ℝ) : Ten :=
  fun i j => fs * εstar i j + (1 - fs) * (2 / 3 * ε * kd i j)

/-- Eq. (11.169): the blend has trace `2ε` whenever `ε*` does. -/
theorem blendedDissipation_trace (fs : ℝ) (εstar : Ten) (ε : ℝ) (h : tr εstar = 2 * ε) :
    tr (blendedDissipation fs εstar ε) = 2 * ε := by
  simp only [tr_expand, blendedDissipation, pope_idx] at h ⊢
  linear_combination fs * h

/-- Eq. (11.170): the Lai–So blending function `f_s = exp(−(Re_L/150)²)`. -/
def laiSoBlend (ReL : ℝ) : ℝ := Real.exp (-(ReL / 150) ^ 2)

/-- Eq. (11.171): the wall-normal vector field `n_w ≡ ∇w` from the wall-distance function `w`. -/
def wallNormalField (w : Vec → ℝ) (x : Vec) : Vec := fun i => fderiv ℝ w x (Pi.single i 1)

/-- Eq. (11.172): at a wall `∇k^{1/2} = |g|n` and `ε = 2ν|g|²` (Eq. (11.160)), so
`nᵢnⱼ = (2ν/ε)(∂k^{1/2}/∂xᵢ)(∂k^{1/2}/∂xⱼ)`. -/
theorem wall_normal_from_k (ν ε a : ℝ) (n : Vec) (hε : ε = 2 * ν * a ^ 2) (ha : a ≠ 0) (hν : ν ≠ 0)
    (i j : Fin 3) : n i * n j = 2 * ν / ε * (a * n i) * (a * n j) := by
  rw [hε]
  field_ring

/-- Eq. (11.173): at the wall all velocities and tangential derivatives vanish, so the normal
component of the fluctuating momentum equation reduces to `(1/ρ)∂p′/∂y = ν∂²v/∂y²`. -/
theorem wall_pressure_neumann (ρ ν py vxx vyy vzz : ℝ) (hx : vxx = 0) (hz : vzz = 0)
    (h : 0 = -(py / ρ) + ν * (vxx + vyy + vzz)) : py / ρ = ν * vyy := by
  subst hx hz
  linear_combination h

/-- Eq. (11.174): the harmonic pressure mode `p̂ exp(−κy/δ_ν + iκ₁x/δ_ν + iκ₃z/δ_ν)` with
`κ² = κ₁² + κ₃²` satisfies Laplace's equation: the sum of its second-derivative factors vanishes. -/
theorem harmonic_mode (κ κ1 κ3 δν : ℝ) (hκ : κ ^ 2 = κ1 ^ 2 + κ3 ^ 2) :
    (Complex.I * κ1 / δν) ^ 2 + ((-κ : ℂ) / δν) ^ 2 + (Complex.I * κ3 / δν) ^ 2 = 0 := by
  have h : ((κ : ℂ)) ^ 2 = (κ1 : ℂ) ^ 2 + (κ3 : ℂ) ^ 2 := by exact_mod_cast hκ
  rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, Complex.I_sq, neg_sq, h]
  ring

/-- Eq. (11.175): the inertial pressure `p⁽ⁱ⁾ ≡ p⁽ʳ⁾ + p⁽ˢ⁾ = p − p⁽ʰ⁾`. -/
theorem inertial_pressure (pr ps ph : ℝ) : pr + ps = (pr + ps + ph) - ph := by
  ring

/-- Eq. (11.178): the source reflected about the wall, `S(x, y, z) ≡ S(x, |y|, z)` for `y < 0`. -/
def reflectedSource (S : Vec → ℝ) (x : Vec) : ℝ := S (Function.update x 1 |x 1|)

/-- Eq. (11.180): the image point `x″ = (x, −y, z)`. -/
def imagePoint (x : Vec) : Vec := Function.update x 1 (-x 1)

/-- Eq. (11.180): the components of the image point. -/
theorem imagePoint_apply (x : Vec) :
    imagePoint x 0 = x 0 ∧ imagePoint x 1 = -x 1 ∧ imagePoint x 2 = x 2 :=
  ⟨Function.update_of_ne (by decide) _ _, Function.update_self _ _ _,
    Function.update_of_ne (by decide) _ _⟩

/-- Eq. (11.180): taking the image twice returns the point. -/
theorem imagePoint_imagePoint (x : Vec) : imagePoint (imagePoint x) = x := by
  funext i
  by_cases h : i = 1
  · subst h
    simp [imagePoint]
  · simp [imagePoint, Function.update_of_ne h]

/-- Eqs. (11.177)–(11.178): the reflected source is even in `y`. -/
theorem reflectedSource_image (S : Vec → ℝ) (x : Vec) :
    reflectedSource S (imagePoint x) = reflectedSource S x := by
  simp only [reflectedSource, imagePoint, Function.update_idem, Function.update_self, abs_neg]

/-- Eqs. (11.181)–(11.182): reflection is an isometry, `|x − x′″| = |x″ − x′|`, so the image
contribution `1/|r″|` in the half-space Green's function is the free-space kernel at the image point. -/
theorem image_distance (x x' : Vec) : nsq (x - imagePoint x') = nsq (imagePoint x - x') := by
  obtain ⟨a0, a1, a2⟩ := imagePoint_apply x
  obtain ⟨b0, b1, b2⟩ := imagePoint_apply x'
  simp only [nsq, dot, Fin.sum_univ_three, Pi.sub_apply, a0, a1, a2, b0, b1, b2]
  ring

/-- Eq. (11.183): the Gibson–Launder wall-reflection term
`R⁽ʷ⁾ᵢⱼ = 0.2(ε/k)(L/y)(⟨uₘuₗ⟩nₘnₗδᵢⱼ − (3/2)⟨uᵢuₗ⟩nⱼnₗ − (3/2)⟨uⱼuₗ⟩nᵢnₗ)`. -/
def wallReflection (ε k L y : ℝ) (R : Ten) (n : Vec) (i j : Fin 3) : ℝ :=
  0.2 * (ε / k) * (L / y) * ((∑ m, ∑ l, R m l * n m * n l) * kd i j
    - 3 / 2 * ∑ l, R i l * n j * n l - 3 / 2 * ∑ l, R j l * n i * n l)

/-- Eq. (11.183): the wall-reflection term is traceless. -/
theorem wallReflection_trace (ε k L y : ℝ) (R : Ten) (n : Vec) :
    wallReflection ε k L y R n 0 0 + wallReflection ε k L y R n 1 1
      + wallReflection ε k L y R n 2 2 = 0 := by
  simp only [wallReflection, Fin.sum_univ_three, pope_idx]
  ring

/-! ### Wall functions -/

/-- Eqs. (11.184)–(11.187): under the ideal log-law conditions `−⟨uv⟩ = u_τ² = C_μ^{1/2}k`
(11.186), the nominal friction velocity `u*_τ ≡ C_μ^{1/4}k_p^{1/2}` (11.187) equals `u_τ`
(here `c = C_μ^{1/4} > 0`). -/
theorem nominal_friction_velocity (c uτ kp : ℝ) (hc : 0 < c) (hu : 0 ≤ uτ) (h : uτ ^ 2 = c ^ 2 * kp) :
    c * Real.sqrt kp = uτ := by
  have hc0 := hc.ne'
  have hkp : kp = (uτ / c) ^ 2 := by
    rw [div_pow, h]
    field_ring
  rw [hkp, Real.sqrt_sq (div_nonneg hu hc.le)]
  field_ring

/-- Eqs. (11.188)–(11.191): the wall-function quantities `y*_p ≡ y_pu*_τ/ν` (11.188),
`U*_p = u*_τ((1/κ) ln y*_p + B)` (11.189), the shear-stress condition
`−⟨uv⟩_p = u*_τ²U_p/U*_p` (11.190) and `ε_p = u*_τ³/(κy_p)` (11.191). -/
def wallFunction (κ B ν us yp Up : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let ysp := yp * us / ν
  let Usp := us * (1 / κ * Real.log ysp + B)
  (ysp, Usp, us ^ 2 * Up / Usp, us ^ 3 / (κ * yp))

/-- Eq. (11.190): when `U_p = U*_p` the imposed shear stress is `u*_τ²`. -/
theorem wallFunction_stress (κ B ν us yp : ℝ)
    (h : us * (1 / κ * Real.log (yp * us / ν) + B) ≠ 0) :
    (wallFunction κ B ν us yp (us * (1 / κ * Real.log (yp * us / ν) + B))).2.2.1 = us ^ 2 := by
  simp only [wallFunction]
  rw [mul_div_assoc, div_self h, mul_one]

/-- Eq. (11.192): the grid spacing `Δy = min[max(aδ_ν, by), cδ]`. -/
def gridSpacing (a b c δ δν y : ℝ) : ℝ := min (max (a * δν) (b * y)) (c * δ)

/-- Eq. (11.193): the number of grid nodes `N_y ≈ ∫₀^δ dy/Δy = 1/c + (1/b) ln(cδ/(aδ_ν))`, the
integral being split at `y = aδ_ν/b` and `y = cδ/b`. -/
theorem grid_count (a b c δ δν : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hδ : 0 < δ)
    (hν : 0 < δν) :
    (∫ _ in (0 : ℝ)..a * δν / b, 1 / (a * δν)) + (∫ y in a * δν / b..c * δ / b, 1 / (b * y))
      + (∫ _ in c * δ / b..δ, 1 / (c * δ)) = 1 / c + 1 / b * Real.log (c * δ / (a * δν)) := by
  have ha0 := ha.ne'
  have hb0 := hb.ne'
  have hc0 := hc.ne'
  have hδ0 := hδ.ne'
  have hν0 := hν.ne'
  have hy1 : 0 < a * δν / b := by positivity
  have hy2 : 0 < c * δ / b := by positivity
  have e : ∀ y : ℝ, 1 / (b * y) = 1 / b * y⁻¹ := fun y => by ring
  simp only [e]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hy1 hy2, smul_eq_mul, smul_eq_mul,
    show c * δ / b / (a * δν / b) = c * δ / (a * δν) by field_ring]
  field_ring

/-- Eq. (11.194): with `cδ/(aδ_ν) = (c/a)Re_τ` and `Re_τ ≈ 0.09Re^{0.88}`, the logarithmic term of
(11.193) is `(0.88/b) ln Re + (1/b) ln(0.09c/a)`. -/
theorem grid_count_asymptote (a b c Re : ℝ) (ha : 0 < a) (hc : 0 < c) (hR : 0 < Re) :
    1 / b * Real.log (c / a * (0.09 * Re ^ (0.88 : ℝ)))
      = 0.88 / b * Real.log Re + 1 / b * Real.log (c / a * 0.09) := by
  have h1 : 0 < c / a := div_pos hc ha
  have h2 : 0 < Re ^ (0.88 : ℝ) := Real.rpow_pos_of_pos hR _
  rw [show c / a * (0.09 * Re ^ (0.88 : ℝ)) = c / a * 0.09 * Re ^ (0.88 : ℝ) by ring,
    Real.log_mul (mul_pos h1 (by norm_num)).ne' h2.ne', Real.log_rpow hR]
  ring

/-- Eqs. (11.195)–(11.196): with wall functions (`Δy = min(by, cδ)` from `y = y_p`),
`N_y ≈ 1/c + (1/b)(ln(cδ/(by_p)) − 1)`. -/
theorem grid_count_wallfn (b c δ yp : ℝ) (hb : 0 < b) (hc : 0 < c) (hδ : 0 < δ) (hp : 0 < yp) :
    (∫ y in yp..c * δ / b, 1 / (b * y)) + (∫ _ in c * δ / b..δ, 1 / (c * δ))
      = 1 / c + 1 / b * (Real.log (c * δ / (b * yp)) - 1) := by
  have hb0 := hb.ne'
  have hc0 := hc.ne'
  have hδ0 := hδ.ne'
  have hp0 := hp.ne'
  have hy2 : 0 < c * δ / b := by positivity
  have e : ∀ y : ℝ, 1 / (b * y) = 1 / b * y⁻¹ := fun y => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hy2,
    intervalIntegral.integral_const, smul_eq_mul,
    show c * δ / b / yp = c * δ / (b * yp) by field_ring]
  field_ring

/-! ### Elliptic relaxation -/

/-- Eq. (11.198): the redistribution term of elliptic relaxation,
`R⁽ᵉ⁾ᵢⱼ ≡ (Πᵢⱼ − ⅓Πₖₖδᵢⱼ) − (εᵢⱼ − ⟨uᵢuⱼ⟩ε/k)`: the deviatoric part `R⁽ᵃ⁾ᵢⱼ` of the
velocity–pressure-gradient tensor `Πᵢⱼ` (here `V`), plus the difference between the simple
anisotropic (Rotta) model `⟨uᵢuⱼ⟩ε/k` (here `Rs = ⟨uᵢuⱼ⟩`) and `εᵢⱼ` (here `εt`). -/
def ellipticR (V εt Rs : Ten) (ε k : ℝ) : Ten :=
  fun i j => devPart V i j - (εt i j - Rs i j * ε / k)

/-- Eqs. (11.197)–(11.198): the exact Reynolds-stress equation (11.138), written with the
deviatoric part `R⁽ᵃ⁾ᵢⱼ = Πᵢⱼ − ⅓Πₖₖδᵢⱼ` of the velocity–pressure-gradient tensor,
`D̄⟨uᵢuⱼ⟩/D̄t + ∂(T⁽ᵛ⁾ + T⁽ᵖ′⁾ + T⁽ᵘ⁾)/∂x_k = Pᵢⱼ + R⁽ᵃ⁾ᵢⱼ − εᵢⱼ`, takes the elliptic-relaxation
form `D̄⟨uᵢuⱼ⟩/D̄t + ∂(T⁽ᵛ⁾ + T⁽ᵖ′⁾ + T⁽ᵘ⁾)/∂x_k = Pᵢⱼ + R⁽ᵉ⁾ᵢⱼ − ⟨uᵢuⱼ⟩ε/k` (here `divT` stands
for the divergence of the three fluxes and `R⁽ᵃ⁾ = devPart V`). -/
theorem elliptic_form (DR divT P V εt Rs : Ten) (ε k : ℝ) (i j : Fin 3)
    (h : DR i j + divT i j = P i j + devPart V i j - εt i j) :
    DR i j + divT i j = P i j + ellipticR V εt Rs ε k i j - Rs i j * ε / k := by
  simp only [ellipticR]
  linear_combination h

/-- Eq. (11.198): with `εᵢᵢ = 2ε` and `⟨uᵢuᵢ⟩ = 2k`, the redistribution term `R⁽ᵉ⁾` is
traceless. -/
theorem ellipticR_trace (V εt Rs : Ten) (ε k : ℝ) (hk : k ≠ 0) (hε : tr εt = 2 * ε)
    (hRs : tr Rs = 2 * k) : tr (ellipticR V εt Rs ε k) = 0 := by
  have hV := aniso_trace V
  simp only [tr_expand, ellipticR] at hV hε hRs ⊢
  have e : (Rs 0 0 + Rs 1 1 + Rs 2 2) * ε / k = 2 * ε := by
    rw [hRs]
    field_ring
  linear_combination hV - hε + e

/-- Eq. (11.199): the transport model `∂(C_sT⟨u_ku_l⟩∂⟨uᵢuⱼ⟩/∂x_l)/∂x_k` uses the flux
`C_sT⟨u_ku_l⟩∂⟨uᵢuⱼ⟩/∂x_l`. -/
def ellipticFlux (Cs T : ℝ) (R : Ten) (dR : Fin 3 → Ten) (kk i j : Fin 3) : ℝ :=
  Cs * T * ∑ l, R kk l * dR l i j

/-- Eq. (11.200): `R̄ᵢⱼ = −((C_R − 1)/T)(⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ) − C₂(Pᵢⱼ − ⅔Pδᵢⱼ)`. -/
def Rbar (CR C2 T k Pk : ℝ) (R P : Ten) : Ten :=
  fun i j => -((CR - 1) / T) * (R i j - 2 / 3 * k * kd i j) - C2 * (P i j - 2 / 3 * Pk * kd i j)

/-- Eq. (11.200): `R̄` is traceless when `⟨uᵢuᵢ⟩ = 2k` and `Pᵢᵢ = 2P`. -/
theorem Rbar_trace (CR C2 T k Pk : ℝ) (R P : Ten) (hR : tr R = 2 * k) (hP : tr P = 2 * Pk) :
    tr (Rbar CR C2 T k Pk R P) = 0 := by
  simp only [tr_expand, Rbar, pope_idx] at hR hP ⊢
  linear_combination (-((CR - 1) / T)) * hR - C2 * hP

/-- Eqs. (11.201)–(11.204): `R⁽ᵉ⁾ᵢⱼ = kfᵢⱼ` (11.202) with `(I − L_D²∇²)fᵢⱼ = R̄ᵢⱼ/k` (11.203) and
`L_D = C_L max(L, C_ηη)` (11.204); where `f` is uniform (`∇²f = 0`) the local model
`R⁽ᵉ⁾ᵢⱼ = R̄ᵢⱼ` (11.201) is recovered. -/
theorem elliptic_local (f lapf Rb k LD : ℝ) (hk : k ≠ 0) (h : f - LD ^ 2 * lapf = Rb / k)
    (hl : lapf = 0) : k * f = Rb := by
  rw [hl, mul_zero, sub_zero] at h
  rw [h]
  field_ring

/-- Eq. (11.204): the elliptic-relaxation lengthscale `L_D = C_L max(L, C_ηη)`. -/
def ellipticLength (CL Cη L η : ℝ) : ℝ := CL * max L (Cη * η)

/-- Eq. (11.207): the exponential model of the source–fluctuation correlation,
`⟨S(y)φ(x)⟩ = ⟨S(y)φ(y)⟩e^{−|x−y|/L_D}`. -/
def expCorrelation (Sφ : ℝ) (r LD : ℝ) : ℝ := Sφ * Real.exp (-(r / LD))

/-- Eqs. (11.205)–(11.206): the Green's-function representation `⟨p(x)φ(x)⟩ = −(1/4π)∫⟨S(y)φ(x)⟩/|x−y| dy`
with the exponential model (11.207). -/
def ellipticGreen (Sφ : Vec → ℝ) (LD : ℝ) (x : Vec) : ℝ :=
  -(1 / (4 * π)) * ∫ y, expCorrelation (Sφ y) (rnorm (x - y)) LD / rnorm (x - y)

/-! ### Algebraic stress and nonlinear viscosity models -/

/-- Eqs. (11.212)–(11.213): if `D⟨uᵢuⱼ⟩ = Pᵢⱼ + Rᵢⱼ − ⅔εδᵢⱼ` (transport lumped into `D`), half the
trace gives `½D_kk = P − ε`. -/
theorem weak_eq_trace (D P R : Ten) (Pk ε : ℝ) (h : ∀ i j, D i j = P i j + R i j - 2 / 3 * ε * kd i j)
    (hR : tr R = 0) (hP : tr P = 2 * Pk) : tr D / 2 = Pk - ε := by
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 2
  simp only [tr_expand] at hR hP ⊢
  simp only [pope_idx] at h0 h1 h2
  linear_combination (h0 + h1 + h2) / 2 + hR / 2 + hP / 2

/-- Eqs. (11.217)–(11.218): the algebraic stress model `(⟨uᵢuⱼ⟩/k)(P − ε) = Pᵢⱼ + Rᵢⱼ − ⅔εδᵢⱼ`
with the LRR-IP model `Rᵢⱼ = −C_Rε(⟨uᵢuⱼ⟩/k − ⅔δᵢⱼ) − C₂(Pᵢⱼ − ⅔Pδᵢⱼ)` gives
`⟨uᵢuⱼ⟩/k − ⅔δᵢⱼ = ((1 − C₂)/(C_R − 1 + P/ε))(Pᵢⱼ − ⅔Pδᵢⱼ)/ε`. -/
theorem asm_lrr (r Pij Rij d P ε CR C2 : ℝ) (hε : ε ≠ 0) (hD : CR - 1 + P / ε ≠ 0)
    (hasm : r * (P - ε) = Pij + Rij - 2 / 3 * ε * d)
    (hR : Rij = -(CR * ε * (r - 2 / 3 * d)) - C2 * (Pij - 2 / 3 * P * d)) :
    r - 2 / 3 * d = (1 - C2) / (CR - 1 + P / ε) * ((Pij - 2 / 3 * P * d) / ε) := by
  have e : ε * (P / ε) = P := by field_ring
  have key : (r - 2 / 3 * d) * (ε * (CR - 1 + P / ε)) = (1 - C2) * (Pij - 2 / 3 * P * d) := by
    linear_combination hasm + hR + (r - 2 / 3 * d) * e
  linear_combination (ε⁻¹ * (CR - 1 + P / ε)⁻¹) * key
    - (r - 2 / 3 * d) * ((CR - 1 + P / ε) * (CR - 1 + P / ε)⁻¹) * mul_inv_cancel₀ hε
    - (r - 2 / 3 * d) * mul_inv_cancel₀ hD

/-- Eq. (11.221): the weak-equilibrium assumption `D̄bᵢⱼ/D̄t = 0`. -/
def WeakEquilibrium (db : Ten) : Prop := ∀ i j, db i j = 0

/-- Eq. (11.223): the implicit algebraic stress relation
`bᵢⱼ = −g[γ₁Ŝᵢⱼ + γ₂(Ŝᵢₖbₖⱼ + bᵢₖŜₖⱼ − ⅔Ŝₖₗbₗₖδᵢⱼ) + γ₃(Ω̂ᵢₖbₖⱼ − bᵢₖΩ̂ₖⱼ)]` (its right-hand
side). -/
def asmRHS (g γ1 γ2 γ3 : ℝ) (S Ω b : Ten) (i j : Fin 3) : ℝ :=
  -g * (γ1 * S i j + γ2 * (∑ k, (S i k * b k j + b i k * S k j)
      - 2 / 3 * (∑ k, ∑ l, S k l * b l k) * kd i j)
    + γ3 * ∑ k, (Ω i k * b k j - b i k * Ω k j))

/-- Eqs. (11.224)–(11.225): an explicit model `bᵢⱼ = Σₙ G⁽ⁿ⁾T⁽ⁿ⁾ᵢⱼ` built from basis tensors. -/
def explicitB {N : ℕ} (G : Fin N → ℝ) (T : Fin N → Ten) : Ten := fun i j => ∑ n, G n * T n i j

/-- Table 11.6: the first two integrity-basis tensors `T̂⁽¹⁾ = Ŝ`, `T̂⁽²⁾ = ŜΩ̂ − Ω̂Ŝ`. -/
def basisT2 (S Ω : Ten) : Ten := fun i j => ∑ k, (S i k * Ω k j - Ω i k * S k j)

/-- Eq. (11.226): with `G⁽¹⁾ = −C_μ` and `G⁽ⁿ⁾ = 0` otherwise, the explicit model is the linear
k–ε relation `bᵢⱼ = −C_μŜᵢⱼ`. -/
theorem explicitB_linear (Cμ : ℝ) (S Ω : Ten) (i j : Fin 3) :
    explicitB ![-Cμ, 0] ![S, basisT2 S Ω] i j = -Cμ * S i j := by
  simp [explicitB, Fin.sum_univ_two]

/-- Eqs. (11.226)–(11.227): with `⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ = 2kbᵢⱼ` and the normalized strain
`Ŝᵢⱼ = ½(k/ε)(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)` (`normStrain`, with `A` the mean velocity gradient), the
linear relation `bᵢⱼ = −C_μŜᵢⱼ` is
`⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ = −C_μ(k²/ε)(∂⟨Uᵢ⟩/∂xⱼ + ∂⟨Uⱼ⟩/∂xᵢ)`. -/
theorem linear_keps_stress (Cμ k ε : ℝ) (A : Ten) (i j : Fin 3) :
    2 * k * (-Cμ * normStrain k ε A i j) = -Cμ * (k ^ 2 / ε) * (A i j + A j i) := by
  simp only [normStrain]
  ring

/-- Eqs. (11.228)–(11.229): for two-dimensional flows `b = G⁽¹⁾T⁽¹⁾ + G⁽²⁾T⁽²⁾`; with
`⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ = 2kbᵢⱼ`, `Ŝ = (k/ε)S̄` and `Ω̂ = (k/ε)Ω̄`,
`⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ = 2G⁽¹⁾(k²/ε)S̄ᵢⱼ + 2G⁽²⁾(k³/ε²)(S̄ᵢₖΩ̄ₖⱼ − Ω̄ᵢₖS̄ₖⱼ)`. -/
theorem explicit_2d_stress (G1 G2 k ε : ℝ) (S Ω : Ten) (i j : Fin 3) :
    2 * k * (G1 * (k / ε * S i j) + G2 * basisT2 (fun a b => k / ε * S a b) (fun a b => k / ε * Ω a b) i j)
      = 2 * G1 * (k ^ 2 / ε) * S i j + 2 * G2 * (k ^ 3 / ε ^ 2) * basisT2 S Ω i j := by
  simp only [basisT2, Fin.sum_univ_three]
  ring

/-- Eqs. (11.230)–(11.231): the LRR-IP coefficients `G⁽¹⁾ = −C_μ`, `G⁽²⁾ = −λC_μ`,
`G⁽³⁾ = 2λC_μ` with `λ ≡ (1 − C₂)/(C_R − 1 + P/ε)`. -/
def lrrIPCoeffs (Cμ C2 CR Pe : ℝ) : ℝ × ℝ × ℝ :=
  let lam := (1 - C2) / (CR - 1 + Pe)
  (-Cμ, -lam * Cμ, 2 * lam * Cμ)

/-- Eq. (11.234): the planar Kronecker delta `δ⁽²⁾ = diag(1, 1, 0)`. -/
def kd2 (i j : Fin 3) : ℝ := if i = j ∧ i ≠ 2 then 1 else 0

/-- Eq. (11.236): `T⁽⁰⁾ᵢⱼ ≡ ⅓δᵢⱼ − ½δ⁽²⁾ᵢⱼ` is traceless. -/
theorem T0_trace : (1 / 3 * kd 0 0 - 1 / 2 * kd2 0 0) + (1 / 3 * kd 1 1 - 1 / 2 * kd2 1 1)
    + (1 / 3 * kd 2 2 - 1 / 2 * kd2 2 2) = 0 := by
  have h0 : kd2 0 0 = 1 := if_pos ⟨rfl, by decide⟩
  have h1 : kd2 1 1 = 1 := if_pos ⟨rfl, by decide⟩
  have h2 : kd2 2 2 = 0 := if_neg fun h => h.2 rfl
  rw [h0, h1, h2]
  simp only [pope_idx]
  norm_num

/-- Eq. (11.240): a quadratic nonlinear-viscosity term `Ŝᵢₖ∂⟨Uₖ⟩/∂xⱼ`-type product minus its
isotropic part `Qδᵢⱼ`. -/
def quadraticTerm (S A : Ten) (i j : Fin 3) : ℝ :=
  ∑ k, S i k * A k j - (∑ k, ∑ l, S k l * A l k) / 3 * kd i j

/-- Eq. (11.240): the quadratic term is traceless. -/
theorem quadraticTerm_trace (S A : Ten) :
    quadraticTerm S A 0 0 + quadraticTerm S A 1 1 + quadraticTerm S A 2 2 = 0 := by
  simp only [quadraticTerm, Fin.sum_univ_three, pope_idx]
  ring

/-- Eq. (11.241): the cubic term `Ŝ³ᵢⱼ − ⅓Ŝ³ₖₖδᵢⱼ` is traceless. -/
theorem cubic_trace (S : Ten) :
    let S3 : Ten := fun i j => ∑ k, ∑ l, S i k * S k l * S l j
    (S3 0 0 - (S3 0 0 + S3 1 1 + S3 2 2) / 3 * kd 0 0) + (S3 1 1 - (S3 0 0 + S3 1 1 + S3 2 2) / 3 * kd 1 1)
      + (S3 2 2 - (S3 0 0 + S3 1 1 + S3 2 2) / 3 * kd 2 2) = 0 := by
  intro S3
  simp only [pope_idx]
  ring

/-- Eqs. (11.242)–(11.243): in the mean-momentum equation the Reynolds-stress divergence
`−∂⟨uᵢuⱼ⟩/∂xⱼ` from a nonlinear model `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ − 2ν_TS̄ᵢⱼ + N_ij` splits into the
gradient of `⅔k`, the viscous part, and the nonlinear part. -/
theorem stress_divergence_split (dk : Vec) (dνS dN : Ten) (i : Fin 3) :
    -∑ j, (2 / 3 * dk j * kd i j - 2 * dνS i j + dN i j)
      = -(2 / 3 * dk i) + 2 * ∑ j, dνS i j - ∑ j, dN i j := by
  revert i
  refine fin3_ind ?_ ?_ ?_ <;> simp only [Fin.sum_univ_three, pope_idx] <;> ring

end PopeTF.Ch11
