import PopeTF.Ch12.PhaseSpace

/-!
# Composition and velocity–composition PDF methods (Pope, Section 12.7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

As in `PopeTF.Ch12.PhaseSpace`, a PDF equation is a linear equation in physical space and a
sample space, and moment equations follow from integration by parts in the sample space.

## Main results

* `ScalarCalculus` — a calculus for functions of `(ψ, x, t)`: the sample-space derivative
  `∂/∂ψ` and the integral over the composition sample space.
* `IsParticleComposition` — Eqs. (12.336)–(12.337): the particle position and composition over
  a time step (Euler–Maruyama form).
* `IsJointCompFP` — Eq. (12.338): the evolution equation of the joint PDF `f*_φX(ψ, x; t)`
  (with `b²`, Pope's correction).
* `position_density_comp` — Exercise 12.56, Eq. (12.338): integrating over the composition
  sample space gives the evolution equation of the particle-position density `f*_X`.
* `surrogateField` — Eq. (12.350): the surrogate field of the mapping closure.
* `IsReactiveScalars` — Eq. (12.351): the reactive-scalar equations.
* `VCCalculus` — a phase-space calculus for the joint PDF of velocity and compositions.
* `IsVCPdfEq` — Eq. (12.352): the transport equation of the velocity–composition joint PDF,
  with modeled conditional terms.
* `vc_mean_momentum` — Exercise 12.58, Eq. (12.354): the mean-momentum equation.
* `vc_scalar_mean` — Exercise 12.58, Eq. (12.355): the mean scalar equation.
* `vc_mixed_moment` — Exercise 12.58, Eq. (12.356): the equation for the mixed moment
  `⟨Uⱼφ_β⟩`.
* `glm_drift_mean` — Eq. (12.354): the closed form of the right-hand side for the generalized
  Langevin drift, which vanishes for a normalized PDF.
* `iem_drift_mean` — Eqs. (12.353) and (12.355): the closed form of the right-hand side for the
  IEM model, which vanishes for a normalized PDF.
-/

noncomputable section

namespace PopeTF.Ch12

/-! ### The joint PDF of particle position and composition -/

/-- A calculus for functions of `(ψ, x, t)` with the composition sample variable `ψ`: the
derivative `∂/∂ψ`, and the integral `f ↦ ∫ f dψ` with `∫ ∂f/∂ψ dψ = 0`, which commutes with
`∂/∂xᵢ`, `∂/∂t` and with multiplication by functions independent of `ψ`. -/
structure ScalarCalculus (F : Type*) [CommRing F] [Algebra ℝ F] extends FieldCalculus F where
  /-- The sample-space derivative `∂/∂ψ`. -/
  dpsi : Derivation ℝ F F
  /-- The sample-space coordinate `ψ`. -/
  Psi : F
  dpsi_Psi : dpsi Psi = 1
  /-- Integration over the composition sample space. -/
  Jpsi : F →ₗ[ℝ] F
  Jpsi_dpsi : ∀ f, Jpsi (dpsi f) = 0
  Jpsi_mul : ∀ c f, dpsi c = 0 → Jpsi (c * f) = c * Jpsi f
  Jpsi_dx : ∀ i f, Jpsi (dx i f) = dx i (Jpsi f)
  Jpsi_dt : ∀ f, Jpsi (dt f) = dt (Jpsi f)

/-- Eqs. (12.336)–(12.337): the particle position and composition evolve by
`dX* = a(X*, t)dt + b(X*, t)dW` and `dφ* = c(φ*, X*, t)dt`; over a time step `Δt` with Wiener
increment `ΔW` (Euler–Maruyama form). -/
def IsParticleComposition (a : Vec → ℝ → Vec) (b : Vec → ℝ → ℝ) (c : ℝ → Vec → ℝ → ℝ)
    (X X' : Vec) (φ φ' t Δt : ℝ) (ΔW : Vec) : Prop :=
  X' = X + Δt • a X t + b X t • ΔW ∧ φ' = φ + c φ X t * Δt

/-- Eq. (12.338): the joint PDF `f*_φX(ψ, x; t)` evolves by
`∂f/∂t = −∂(faᵢ)/∂xᵢ + ½∂²(fb²)/∂xᵢ∂xᵢ − ∂(fc)/∂ψ` (with `b²`, Pope's correction). -/
def IsJointCompFP {F : Type*} [CommRing F] [Algebra ℝ F] (K : ScalarCalculus F)
    (a : Fin 3 → F) (b c f : F) : Prop :=
  K.dt f = -∑ i, K.dx i (f * a i) + cst (1 / 2) * ∑ i, K.dx i (K.dx i (f * b ^ 2))
    - K.dpsi (f * c)

/-- Exercise 12.56, Eq. (12.338): integrating over all `ψ` gives the evolution equation of the
particle-position density `f*_X = ∫ f*_φX dψ`,
`∂f*_X/∂t = −∂(f*_X aᵢ)/∂xᵢ + ½∂²(f*_X b²)/∂xᵢ∂xᵢ` (from which Eq. (12.339) follows). -/
theorem position_density_comp {F : Type*} [CommRing F] [Algebra ℝ F] (K : ScalarCalculus F)
    (a : Fin 3 → F) (b c f : F) (ha : ∀ i, K.dpsi (a i) = 0) (hb : K.dpsi b = 0)
    (h : IsJointCompFP K a b c f) :
    K.dt (K.Jpsi f) = -∑ i, K.dx i (K.Jpsi f * a i)
      + cst (1 / 2) * ∑ i, K.dx i (K.dx i (K.Jpsi f * b ^ 2)) := by
  have hb2 : K.dpsi (b ^ 2) = 0 := by
    rw [pow_two, Derivation.leibniz, hb, smul_zero, add_zero]
  have hc : K.dpsi (cst (1 / 2) : F) = 0 := Derivation.map_algebraMap _ _
  have h1 := congrArg K.Jpsi h
  rw [K.Jpsi_dt, map_sub, map_add, map_neg, map_sum, K.Jpsi_mul _ _ hc, map_sum, K.Jpsi_dpsi,
    sub_zero] at h1
  rw [h1]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.Jpsi_dx, mul_comm f, K.Jpsi_mul _ _ (ha i), mul_comm]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.Jpsi_dx, K.Jpsi_dx, mul_comm f, K.Jpsi_mul _ _ hb2, mul_comm]

/-- Eq. (12.350): the mapping closure. Given a Gaussian field `θ(x)` and the nondecreasing
mapping `X(η, t)`, the surrogate field is `φˢ(x, t) ≡ X(θ(x), t)`. -/
def surrogateField (Xmap : ℝ → ℝ → ℝ) (θ : Vec → ℝ) (x : Vec) (t : ℝ) : ℝ := Xmap (θ x) t

/-- Eq. (12.351): reactive scalars `Dφ_α/Dt = Γ∇²φ_α + S_α(φ)`. -/
def IsReactiveScalars {F : Type*} [CommRing F] [Algebra ℝ F] {m : ℕ} (K : FieldCalculus F)
    (Γ : ℝ) (U : Fin 3 → F) (φ S : Fin m → F) : Prop :=
  ∀ α, K.matD U (φ α) = cst Γ * K.lap (φ α) + S α

/-! ### The velocity–composition joint PDF -/

/-- A phase-space calculus for the joint PDF of velocity and `m` compositions: derivatives in
`(x, t)`, in the velocity sample space (`dv`, coordinates `V`) and in the composition sample
space (`dpsi`, coordinates `Psi`), and the joint integral `J f = ∫∫ f dV dψ`. -/
structure VCCalculus (F : Type*) [CommRing F] [Algebra ℝ F] (m : ℕ) extends FieldCalculus F where
  dv : Fin 3 → Derivation ℝ F F
  V : Fin 3 → F
  dpsi : Fin m → Derivation ℝ F F
  Psi : Fin m → F
  dv_V : ∀ i j, dv i (V j) = cst (kd i j)
  dpsi_V : ∀ α j, dpsi α (V j) = 0
  dv_Psi : ∀ i β, dv i (Psi β) = 0
  dpsi_Psi : ∀ α β, dpsi α (Psi β) = if α = β then 1 else 0
  dx_V : ∀ i j, dx i (V j) = 0
  dt_V : ∀ j, dt (V j) = 0
  dx_Psi : ∀ i β, dx i (Psi β) = 0
  dt_Psi : ∀ β, dt (Psi β) = 0
  /-- The integral over velocity and composition space. -/
  J : F →ₗ[ℝ] F
  J_dv : ∀ i f, J (dv i f) = 0
  J_dpsi : ∀ α f, J (dpsi α f) = 0
  J_mul : ∀ c f, (∀ i, dv i c = 0) → (∀ α, dpsi α c = 0) → J (c * f) = c * J f
  J_dx : ∀ i f, J (dx i f) = dx i (J f)
  J_dt : ∀ f, J (dt f) = dt (J f)

/-- Eq. (12.352) with modeled right-hand side: the transport equation of the joint PDF
`f̂(V, ψ; x, t)`,
`∂f̂/∂t + Vᵢ∂f̂/∂xᵢ − (1/ρ)(∂⟨p⟩/∂xᵢ)∂f̂/∂Vᵢ + ∂(f̂S_α)/∂ψ_α
  = −∂(f̂Aᵢ)/∂Vᵢ + D∂²f̂/∂Vᵢ∂Vᵢ − ∂(f̂B_α)/∂ψ_α`,
where `Aᵢ` is the modeled conditional acceleration (e.g. the generalized Langevin drift
`Gᵢⱼ(Vⱼ − ⟨Uⱼ⟩)`, with `D = ½C₀ε`) and `B_α` the modeled conditional diffusion (e.g. IEM,
`B_α = −½C_φ(ε/k)(ψ_α − ⟨φ_α⟩)`, Eq. (12.353)). -/
def IsVCPdfEq {F : Type*} [CommRing F] [Algebra ℝ F] {m : ℕ} (K : VCCalculus F m) (ρ : ℝ)
    (P D : F) (A : Fin 3 → F) (S B : Fin m → F) (f : F) : Prop :=
  K.dt f + ∑ i, K.V i * K.dx i f - cst ρ⁻¹ * ∑ i, K.dx i P * K.dv i f + ∑ α, K.dpsi α (f * S α)
    = -∑ i, K.dv i (f * A i) + D * ∑ i, K.dv i (K.dv i f) - ∑ α, K.dpsi α (f * B α)

namespace VCCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] {m : ℕ} (K : VCCalculus F m)

/-- `c` does not depend on the sample-space variables. -/
def Ind (c : F) : Prop := (∀ i, K.dv i c = 0) ∧ (∀ α, K.dpsi α c = 0)

theorem ind_cst (a : ℝ) : K.Ind (cst a) :=
  ⟨fun i => Derivation.map_algebraMap (K.dv i) a, fun α => Derivation.map_algebraMap (K.dpsi α) a⟩

theorem ind_mul {a b : F} (ha : K.Ind a) (hb : K.Ind b) : K.Ind (a * b) :=
  ⟨fun i => by rw [Derivation.leibniz, ha.1 i, hb.1 i, smul_zero, smul_zero, add_zero],
    fun α => by rw [Derivation.leibniz, ha.2 α, hb.2 α, smul_zero, smul_zero, add_zero]⟩

/-- Integration by parts in velocity space. -/
theorem J_ibp_v (i : Fin 3) (p h : F) : K.J (p * K.dv i h) = -K.J (K.dv i p * h) := by
  have e := K.J_dv i (p * h)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at e
  rw [mul_comm (K.dv i p) h]
  linear_combination e

/-- Integration by parts in composition space. -/
theorem J_ibp_psi (α : Fin m) (p h : F) : K.J (p * K.dpsi α h) = -K.J (K.dpsi α p * h) := by
  have e := K.J_dpsi α (p * h)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at e
  rw [mul_comm (K.dpsi α p) h]
  linear_combination e

theorem J_mul_dt (w f : F) : K.J (w * K.dt f) = K.dt (K.J (w * f)) - K.J (f * K.dt w) := by
  rw [← K.J_dt, FieldCalculus.dt_mul, map_add]
  ring

theorem J_mul_dx (j : Fin 3) (w f : F) :
    K.J (w * K.dx j f) = K.dx j (K.J (w * f)) - K.J (f * K.dx j w) := by
  rw [← K.J_dx, FieldCalculus.dx_mul, map_add]
  ring

theorem J_V_dv (j i : Fin 3) (h : F) : K.J (K.V j * K.dv i h) = -(cst (kd i j) * K.J h) := by
  rw [K.J_ibp_v, K.dv_V, K.J_mul _ _ (K.ind_cst _).1 (K.ind_cst _).2]

theorem J_V_dpsi (j : Fin 3) (α : Fin m) (h : F) : K.J (K.V j * K.dpsi α h) = 0 := by
  rw [K.J_ibp_psi, K.dpsi_V, zero_mul, map_zero, neg_zero]

theorem J_Psi_dv (β : Fin m) (i : Fin 3) (h : F) : K.J (K.Psi β * K.dv i h) = 0 := by
  rw [K.J_ibp_v, K.dv_Psi, zero_mul, map_zero, neg_zero]

theorem J_Psi_dpsi (β α : Fin m) (h : F) :
    K.J (K.Psi β * K.dpsi α h) = -((if α = β then 1 else 0) * K.J h) := by
  rw [K.J_ibp_psi, K.dpsi_Psi]
  split_ifs <;> simp

omit [Algebra ℝ F] in
/-- `∑_α δ_αβ X_α = X_β`. -/
theorem sum_ite_eq_mul (β : Fin m) (X : Fin m → F) :
    ∑ α, (if α = β then (1 : F) else 0) * X α = X β := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exercise 12.58, Eq. (12.354): multiplying the joint-PDF equation by `Vⱼ` and integrating,
`∂⟨Uⱼ⟩/∂t + ∂⟨UᵢUⱼ⟩/∂xᵢ + (1/ρ)(∂⟨p⟩/∂xⱼ)∫f̂ = ∫f̂Aⱼ` (with `⟨Q⟩ = ∫∫ Qf̂ dV dψ`); the
reaction and mixing terms do not contribute, and for the generalized Langevin drift the
right-hand side vanishes (`glm_drift_mean`), giving the mean-momentum equation. -/
theorem vc_mean_momentum (ρ : ℝ) (P D : F) (A : Fin 3 → F) (S B : Fin m → F) (f : F)
    (hP : ∀ i, K.Ind (K.dx i P)) (hD : K.Ind D) (h : IsVCPdfEq K ρ P D A S B f) (j : Fin 3) :
    K.dt (K.J (K.V j * f)) + ∑ i, K.dx i (K.J (K.V i * K.V j * f))
      + cst ρ⁻¹ * K.dx j P * K.J f = K.J (f * A j) := by
  have t1 : K.J (K.V j * K.dt f) = K.dt (K.J (K.V j * f)) := by
    rw [K.J_mul_dt, K.dt_V, mul_zero, map_zero, sub_zero]
  have t2 : ∀ i, K.J (K.V j * (K.V i * K.dx i f)) = K.dx i (K.J (K.V i * K.V j * f)) := by
    intro i
    rw [show K.V j * (K.V i * K.dx i f) = K.V i * K.V j * K.dx i f by ring, K.J_mul_dx,
      FieldCalculus.dx_mul, K.dx_V, K.dx_V, mul_zero, mul_zero, add_zero, mul_zero, map_zero,
      sub_zero]
  have t3 : ∀ i, K.J (K.V j * (cst ρ⁻¹ * (K.dx i P * K.dv i f)))
      = -(cst (kd i j) * (cst ρ⁻¹ * K.dx i P * K.J f)) := by
    intro i
    rw [show K.V j * (cst ρ⁻¹ * (K.dx i P * K.dv i f))
        = (cst ρ⁻¹ * K.dx i P) * (K.V j * K.dv i f) by ring,
      K.J_mul _ _ (K.ind_mul (K.ind_cst _) (hP i)).1 (K.ind_mul (K.ind_cst _) (hP i)).2,
      K.J_V_dv]
    ring
  have t4 : ∀ α, K.J (K.V j * K.dpsi α (f * S α)) = 0 := fun α => K.J_V_dpsi j α _
  have r1 : ∀ i, K.J (K.V j * K.dv i (f * A i)) = -(cst (kd i j) * K.J (f * A i)) :=
    fun i => K.J_V_dv j i _
  have r2 : ∀ i, K.J (K.V j * (D * K.dv i (K.dv i f))) = 0 := by
    intro i
    rw [show K.V j * (D * K.dv i (K.dv i f)) = D * (K.V j * K.dv i (K.dv i f)) by ring,
      K.J_mul _ _ hD.1 hD.2, K.J_V_dv, K.J_dv, mul_zero, neg_zero, mul_zero]
  have r3 : ∀ α, K.J (K.V j * K.dpsi α (f * B α)) = 0 := fun α => K.J_V_dpsi j α _
  have hL := congrArg (fun g => K.J (K.V j * g)) h
  simp only [mul_add, mul_sub, mul_neg, Finset.mul_sum, map_add, map_sub, map_neg, map_sum,
    t1, t2, t3, t4, r1, r2, r3] at hL
  simp only [Finset.sum_const_zero, Finset.sum_neg_distrib, sum_cst_kd_mul, sub_zero,
    add_zero, neg_neg, sub_neg_eq_add, neg_zero] at hL
  linear_combination hL

/-- Exercise 12.58, Eq. (12.355): multiplying the joint-PDF equation by `ψ_β` and integrating,
`∂⟨φ_β⟩/∂t + ∂⟨Uᵢφ_β⟩/∂xᵢ − ⟨S_β⟩ = ∫f̂B_β`; for IEM the right-hand side vanishes
(`iem_drift_mean`: the means are not affected by mixing), giving the mean scalar equation. -/
theorem vc_scalar_mean (ρ : ℝ) (P D : F) (A : Fin 3 → F) (S B : Fin m → F) (f : F)
    (hP : ∀ i, K.Ind (K.dx i P)) (hD : K.Ind D) (h : IsVCPdfEq K ρ P D A S B f) (β : Fin m) :
    K.dt (K.J (K.Psi β * f)) + ∑ i, K.dx i (K.J (K.V i * K.Psi β * f)) - K.J (f * S β)
      = K.J (f * B β) := by
  have t1 : K.J (K.Psi β * K.dt f) = K.dt (K.J (K.Psi β * f)) := by
    rw [K.J_mul_dt, K.dt_Psi, mul_zero, map_zero, sub_zero]
  have t2 : ∀ i, K.J (K.Psi β * (K.V i * K.dx i f)) = K.dx i (K.J (K.V i * K.Psi β * f)) := by
    intro i
    rw [show K.Psi β * (K.V i * K.dx i f) = K.V i * K.Psi β * K.dx i f by ring, K.J_mul_dx,
      FieldCalculus.dx_mul, K.dx_V, K.dx_Psi, mul_zero, mul_zero, add_zero, mul_zero, map_zero,
      sub_zero]
  have t3 : ∀ i, K.J (K.Psi β * (cst ρ⁻¹ * (K.dx i P * K.dv i f))) = 0 := by
    intro i
    rw [show K.Psi β * (cst ρ⁻¹ * (K.dx i P * K.dv i f))
        = (cst ρ⁻¹ * K.dx i P) * (K.Psi β * K.dv i f) by ring,
      K.J_mul _ _ (K.ind_mul (K.ind_cst _) (hP i)).1 (K.ind_mul (K.ind_cst _) (hP i)).2,
      K.J_Psi_dv, mul_zero]
  have t4 : ∀ α, K.J (K.Psi β * K.dpsi α (f * S α))
      = -((if α = β then 1 else 0) * K.J (f * S α)) := fun α => K.J_Psi_dpsi β α _
  have r1 : ∀ i, K.J (K.Psi β * K.dv i (f * A i)) = 0 := fun i => K.J_Psi_dv β i _
  have r2 : ∀ i, K.J (K.Psi β * (D * K.dv i (K.dv i f))) = 0 := by
    intro i
    rw [show K.Psi β * (D * K.dv i (K.dv i f)) = D * (K.Psi β * K.dv i (K.dv i f)) by ring,
      K.J_mul _ _ hD.1 hD.2, K.J_Psi_dv, mul_zero]
  have r3 : ∀ α, K.J (K.Psi β * K.dpsi α (f * B α))
      = -((if α = β then 1 else 0) * K.J (f * B α)) := fun α => K.J_Psi_dpsi β α _
  have hL := congrArg (fun g => K.J (K.Psi β * g)) h
  simp only [mul_add, mul_sub, mul_neg, Finset.mul_sum, map_add, map_sub, map_neg, map_sum,
    t1, t2, t3, t4, r1, r2, r3] at hL
  simp only [Finset.sum_const_zero, Finset.sum_neg_distrib, sum_ite_eq_mul, sub_zero,
    add_zero, neg_neg, sub_neg_eq_add, neg_zero, zero_add, mul_zero] at hL
  linear_combination hL

/-- Eq. (12.354): for the generalized Langevin drift `Aⱼ = Gⱼₖ(Vₖ − ⟨Uₖ⟩)`,
`∫f̂Aⱼ = Gⱼₖ(⟨Uₖ⟩ − ⟨Uₖ⟩∫f̂)`, which vanishes for a normalized PDF. -/
theorem glm_drift_mean (G : Fin 3 → Fin 3 → F) (U : Fin 3 → F) (hG : ∀ j k, K.Ind (G j k))
    (hU : ∀ k, K.Ind (U k)) (f : F) (j : Fin 3) :
    K.J (f * ∑ k, G j k * (K.V k - U k)) = ∑ k, G j k * (K.J (K.V k * f) - U k * K.J f) := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show f * (G j k * (K.V k - U k)) = G j k * (K.V k * f) - G j k * U k * f by ring,
    map_sub, K.J_mul _ _ (hG j k).1 (hG j k).2,
    K.J_mul _ _ (K.ind_mul (hG j k) (hU k)).1 (K.ind_mul (hG j k) (hU k)).2]
  ring

/-- Eqs. (12.353) and (12.355): for the IEM model `B_β = −½Ω(ψ_β − ⟨φ_β⟩)` with the mixing rate
`Ω = C_φε/k` (not the conditional turbulence frequency `Ω` of Section 12.5.3),
`∫f̂B_β = −½Ω(⟨φ_β⟩ − ⟨φ_β⟩∫f̂)`, which vanishes for a normalized PDF. -/
theorem iem_drift_mean (Ω : F) (phibar : Fin m → F) (hΩ : K.Ind Ω) (hφ : ∀ β, K.Ind (phibar β))
    (f : F) (β : Fin m) :
    K.J (f * -(cst (1 / 2) * Ω * (K.Psi β - phibar β)))
      = -(cst (1 / 2) * Ω * (K.J (K.Psi β * f) - phibar β * K.J f)) := by
  have hc : K.Ind (cst (1 / 2) * Ω) := K.ind_mul (K.ind_cst _) hΩ
  rw [show f * -(cst (1 / 2) * Ω * (K.Psi β - phibar β))
      = -(cst (1 / 2) * Ω * (K.Psi β * f) - cst (1 / 2) * Ω * phibar β * f) by ring,
    map_neg, map_sub, K.J_mul _ _ hc.1 hc.2,
    K.J_mul _ _ (K.ind_mul hc (hφ β)).1 (K.ind_mul hc (hφ β)).2]
  ring

/-- `∫∫ Vⱼψ_β ∂h/∂Vᵢ dV dψ = −δᵢⱼ ∫∫ ψ_β h dV dψ`. -/
theorem J_VPsi_dv (j : Fin 3) (β : Fin m) (i : Fin 3) (h : F) :
    K.J (K.V j * K.Psi β * K.dv i h) = -(cst (kd i j) * K.J (K.Psi β * h)) := by
  rw [K.J_ibp_v, Derivation.leibniz, smul_eq_mul, smul_eq_mul, K.dv_Psi, K.dv_V, mul_zero,
    zero_add, show K.Psi β * cst (kd i j) * h = cst (kd i j) * (K.Psi β * h) by ring,
    K.J_mul _ _ (K.ind_cst _).1 (K.ind_cst _).2]

/-- `∫∫ Vⱼψ_β ∂h/∂ψ_α dV dψ = −δ_αβ ∫∫ Vⱼ h dV dψ`. -/
theorem J_VPsi_dpsi (j : Fin 3) (β α : Fin m) (h : F) :
    K.J (K.V j * K.Psi β * K.dpsi α h) = -((if α = β then 1 else 0) * K.J (K.V j * h)) := by
  rw [K.J_ibp_psi, Derivation.leibniz, smul_eq_mul, smul_eq_mul, K.dpsi_Psi, K.dpsi_V,
    mul_zero, add_zero]
  split_ifs <;> simp

/-- Exercise 12.58, Eq. (12.356): multiplying the joint-PDF equation by `Vⱼψ_β` and integrating,
`∂⟨Uⱼφ_β⟩/∂t + ∂⟨UᵢUⱼφ_β⟩/∂xᵢ + ρ⁻¹(∂⟨p⟩/∂xⱼ)⟨φ_β⟩ − ⟨UⱼS_β⟩ = ⟨φ_βAⱼ⟩ + ⟨UⱼB_β⟩` (with
`⟨Q⟩ = ∫∫ Qf̂ dV dψ`); for the generalized Langevin drift and IEM the right-hand side is
`Gⱼₗ⟨uₗφ_β⟩ − ½C_φ(ε/k)⟨Uⱼφ′_β⟩`. -/
theorem vc_mixed_moment (ρ : ℝ) (P D : F) (A : Fin 3 → F) (S B : Fin m → F) (f : F)
    (hP : ∀ i, K.Ind (K.dx i P)) (hD : K.Ind D) (h : IsVCPdfEq K ρ P D A S B f) (j : Fin 3)
    (β : Fin m) :
    K.dt (K.J (K.V j * K.Psi β * f)) + ∑ i, K.dx i (K.J (K.V i * K.V j * K.Psi β * f))
      + cst ρ⁻¹ * K.dx j P * K.J (K.Psi β * f) - K.J (K.V j * (f * S β))
      = K.J (K.Psi β * (f * A j)) + K.J (K.V j * (f * B β)) := by
  have t1 : K.J (K.V j * K.Psi β * K.dt f) = K.dt (K.J (K.V j * K.Psi β * f)) := by
    rw [K.J_mul_dt]
    simp only [FieldCalculus.dt_mul, K.dt_V, K.dt_Psi, mul_zero, add_zero, map_zero, sub_zero]
  have t2 : ∀ i, K.J (K.V j * K.Psi β * (K.V i * K.dx i f))
      = K.dx i (K.J (K.V i * K.V j * K.Psi β * f)) := by
    intro i
    rw [show K.V j * K.Psi β * (K.V i * K.dx i f) = K.V i * K.V j * K.Psi β * K.dx i f by ring,
      K.J_mul_dx]
    simp only [FieldCalculus.dx_mul, K.dx_V, K.dx_Psi, mul_zero, add_zero, map_zero, sub_zero]
  have t3 : ∀ i, K.J (K.V j * K.Psi β * (cst ρ⁻¹ * (K.dx i P * K.dv i f)))
      = -(cst (kd i j) * (cst ρ⁻¹ * K.dx i P * K.J (K.Psi β * f))) := by
    intro i
    rw [show K.V j * K.Psi β * (cst ρ⁻¹ * (K.dx i P * K.dv i f))
        = (cst ρ⁻¹ * K.dx i P) * (K.V j * K.Psi β * K.dv i f) by ring,
      K.J_mul _ _ (K.ind_mul (K.ind_cst _) (hP i)).1 (K.ind_mul (K.ind_cst _) (hP i)).2,
      K.J_VPsi_dv]
    ring
  have t4 : ∀ α, K.J (K.V j * K.Psi β * K.dpsi α (f * S α))
      = -((if α = β then 1 else 0) * K.J (K.V j * (f * S α))) := fun α => K.J_VPsi_dpsi j β α _
  have r1 : ∀ i, K.J (K.V j * K.Psi β * K.dv i (f * A i))
      = -(cst (kd i j) * K.J (K.Psi β * (f * A i))) := fun i => K.J_VPsi_dv j β i _
  have r2 : ∀ i, K.J (K.V j * K.Psi β * (D * K.dv i (K.dv i f))) = 0 := by
    intro i
    rw [show K.V j * K.Psi β * (D * K.dv i (K.dv i f))
        = D * (K.V j * K.Psi β * K.dv i (K.dv i f)) by ring, K.J_mul _ _ hD.1 hD.2,
      K.J_VPsi_dv, K.J_Psi_dv, mul_zero, neg_zero, mul_zero]
  have r3 : ∀ α, K.J (K.V j * K.Psi β * K.dpsi α (f * B α))
      = -((if α = β then 1 else 0) * K.J (K.V j * (f * B α))) := fun α => K.J_VPsi_dpsi j β α _
  have hL := congrArg (fun g => K.J (K.V j * K.Psi β * g)) h
  simp only [mul_add, mul_sub, mul_neg, Finset.mul_sum, map_add, map_sub, map_neg, map_sum,
    t1, t2, t3, t4, r1, r2, r3] at hL
  simp only [Finset.sum_const_zero, Finset.sum_neg_distrib, sum_cst_kd_mul, sum_ite_eq_mul,
    sub_zero, add_zero, neg_neg, sub_neg_eq_add, neg_zero, zero_add, mul_zero] at hL
  linear_combination hL

end VCCalculus

end PopeTF.Ch12
