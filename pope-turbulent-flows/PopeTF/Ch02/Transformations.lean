import PopeTF.Ch02.NavierStokes

/-!
# Transformation properties of the Navier–Stokes equations (Pope, Section 2.9)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

How the Navier–Stokes equations behave under a change of scale, shifts in time and space, a
rotation or reflection of the axes, time reversal, and Galilean and extended Galilean
transformations; the kinematics of rotating frames and the vorticity equation in a rotating
frame; and the streamfunction of two-dimensional flow. The transformed derivatives are written
as explicit operators on a `FieldCalculus`.

## Main results

* `reynolds`, `scaled_NS`, `scaled_poisson` — Eqs. (2.76)–(2.82): nondimensionalization leaves
  the Reynolds number `Re = 𝒰L/ν` as the only parameter.
* `shifted_NS` — Eqs. (2.83)–(2.84): invariance under shifts in time and space.
* `rot_adv`, `rot_lap`, `rot_div`, `rotated_NS` — Eqs. (2.85)–(2.86): invariance under fixed
  rotations and reflections of the axes (any orthogonal direction-cosine matrix).
* `timeReversed_NS`, `timeReversed_euler` — Eqs. (2.87)–(2.88): time reversal changes the sign
  of the viscous term, so the Euler equations are invariant.
* `galilean_grad`, `galilean_matD`, `galilean_NS_iff` — Eqs. (2.89)–(2.93): Galilean invariance
  of the velocity gradients, of the acceleration, and of the Navier–Stokes equations.
* `galilean_curl`, `galilean_helicity`, `galilean_enstrophy` — Exercise 2.14(c)–(d): the
  vorticity and the enstrophy are Galilean invariant, the helicity is not.
* `accelerating_NS`, `accelerating_pressure` — Eqs. (2.94)–(2.96): in a translating frame with
  acceleration `A` the Navier–Stokes equations gain the term `−Aⱼ`, which is absorbed into the
  modified pressure `p + ρx̄ᵢAᵢ`.
* `rotating_frame_velocity`, `rotating_frame_acceleration`, `fictitious_force` —
  Eqs. (2.97)–(2.98), (2.101)–(2.103) (Exercise 2.15): the velocity and acceleration of a point
  described in a rotating frame, and the fictitious force per unit mass.
* `fictitiousForceField`, `vorticity_eq_forced`, `rotating_vorticity_eq` — Eqs. (2.98)–(2.100):
  the fictitious force as a field, the vorticity equation with a body force, and the vorticity
  equation in a rotating frame, in which the centrifugal force drops out and the Coriolis and
  angular-acceleration forces remain.
* `streamfunction_div`, `streamfunction_vorticity` — Eqs. (2.104)–(2.106): a velocity field
  derived from a streamfunction `ψ` is solenoidal, and its vorticity is `ω₃ = −∇²ψ`.
-/

noncomputable section

namespace PopeTF.Ch02

open FieldCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-! ### Change of scale and the Reynolds number -/

/-- The Reynolds number `Re ≡ 𝒰L/ν`, Eq. (2.81). -/
noncomputable def reynolds (Uc L ν : ℝ) : ℝ := Uc * L / ν

/-- Eqs. (2.76)–(2.79) and (2.81): with `x̂ = x/L`, `t̂ = t𝒰/L`, `Û = U/𝒰`, and
`p̂ = p/(ρ𝒰²)`, so that `∂/∂x̂ᵢ = L ∂/∂xᵢ` and `∂/∂t̂ = (L/𝒰) ∂/∂t`, a Navier–Stokes flow
satisfies `∂Ûᵢ/∂x̂ᵢ = 0` (2.78) and `∂Ûⱼ/∂t̂ + Ûᵢ ∂Ûⱼ/∂x̂ᵢ = Re⁻¹ ∂²Ûⱼ/∂x̂ᵢ∂x̂ᵢ − ∂p̂/∂x̂ⱼ` (2.79),
in which the only parameter is the Reynolds number (2.81). Two flows with the same `Re` (2.82)
therefore satisfy the same scaled equations. The scaled Poisson equation is `scaled_poisson`. -/
theorem scaled_NS {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (L Uc : ℝ)
    (hL : L ≠ 0) (hU : Uc ≠ 0) :
    (∑ i, cst L * K.dx i (cst Uc⁻¹ * U i) = 0) ∧
    ∀ j, cst (L / Uc) * K.dt (cst Uc⁻¹ * U j)
        + ∑ i, cst Uc⁻¹ * U i * (cst L * K.dx i (cst Uc⁻¹ * U j))
      = cst (reynolds Uc L ν)⁻¹ * ∑ i, cst L * K.dx i (cst L * K.dx i (cst Uc⁻¹ * U j))
        - cst L * K.dx j (cst (ρ * Uc ^ 2)⁻¹ * p) := by
  constructor
  · have hc := h.cont
    simp only [FieldCalculus.div, Fin.sum_univ_three, K.dx_cst_mul] at hc ⊢
    linear_combination cst L * cst Uc⁻¹ * hc
  · intro j
    have m := h.mom j
    simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, Fin.sum_univ_three,
      K.dx_cst_mul, K.dt_cst_mul] at m ⊢
    have R1 : (cst (L / Uc) : F) * cst Uc⁻¹ = cst (L / Uc ^ 2) := by
      rw [← cst_mul]; congr 1; field_ring
    have R2 : (cst Uc⁻¹ : F) * cst L * cst Uc⁻¹ = cst (L / Uc ^ 2) := by
      rw [← cst_mul, ← cst_mul]; congr 1; field_ring
    have R3 : (cst L : F) * cst (ρ * Uc ^ 2)⁻¹ = cst (L / Uc ^ 2) * cst ρ⁻¹ := by
      rw [← cst_mul, ← cst_mul]; congr 1; field_ring
    have R4 : (cst (reynolds Uc L ν)⁻¹ : F) * cst L * cst L * cst Uc⁻¹
        = cst (L / Uc ^ 2) * cst ν := by
      rw [← cst_mul, ← cst_mul, ← cst_mul, ← cst_mul]; congr 1; unfold reynolds
      field_ring
    linear_combination cst (L / Uc ^ 2) * m + K.dt (U j) * R1
      + (U 0 * K.dx 0 (U j) + U 1 * K.dx 1 (U j) + U 2 * K.dx 2 (U j)) * R2
      + K.dx j p * R3
      - (K.dx 0 (K.dx 0 (U j)) + K.dx 1 (K.dx 1 (U j)) + K.dx 2 (K.dx 2 (U j))) * R4

/-- Eq. (2.80): in the scaled variables `x̂ = x/L`, `Û = U/𝒰`, `p̂ = p/(ρ𝒰²)` (Eqs. (2.76)–(2.77))
the pressure of a Navier–Stokes flow satisfies the Poisson equation
`∂²p̂/∂x̂ᵢ∂x̂ᵢ = −(∂Ûᵢ/∂x̂ⱼ)(∂Ûⱼ/∂x̂ᵢ)`, which contains no parameter. -/
theorem scaled_poisson {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (L Uc : ℝ) :
    ∑ i, cst L * K.dx i (cst L * K.dx i (cst (ρ * Uc ^ 2)⁻¹ * p))
      = -∑ i, ∑ j, (cst L * K.dx j (cst Uc⁻¹ * U i)) * (cst L * K.dx i (cst Uc⁻¹ * U j)) := by
  have hp := poisson_pressure K hρ h
  have R : (ρ * Uc ^ 2)⁻¹ * ρ = Uc⁻¹ * Uc⁻¹ := by
    rw [mul_inv, mul_comm ρ⁻¹, mul_assoc, inv_mul_cancel₀ hρ, mul_one, sq, mul_inv]
  have R' : (cst (ρ * Uc ^ 2)⁻¹ : F) * cst ρ = cst Uc⁻¹ * cst Uc⁻¹ := by
    rw [← cst_mul, ← cst_mul, R]
  have e1 : ∑ i, cst L * K.dx i (cst L * K.dx i (cst (ρ * Uc ^ 2)⁻¹ * p))
      = cst L * cst L * cst (ρ * Uc ^ 2)⁻¹ * K.lap p := by
    simp only [K.dx_cst_mul, FieldCalculus.lap, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, ∑ j, (cst L * K.dx j (cst Uc⁻¹ * U i)) * (cst L * K.dx i (cst Uc⁻¹ * U j))
      = cst L * cst L * (cst Uc⁻¹ * cst Uc⁻¹) * ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j) := by
    simp only [K.dx_cst_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [e1, e2, hp]
  linear_combination (-(cst L * cst L * ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j))) * R'

/-! ### Shifts in time and space -/

/-- Eqs. (2.83)–(2.84): the Navier–Stokes equations are invariant under shifts in time and
space. The shift `x̄ = x − X`, `t̄ = t − T` acts on fields by `f ↦ f(x̄ + X, t̄ + T)`, a
homomorphism `σ` of the algebra of fields that commutes with `∂/∂t` and with every `∂/∂xᵢ`; for
any such `σ`, `(σU, σp)` is again a Navier–Stokes flow. The scaling by `L` and `𝒰` that the two
equations also contain is that of `scaled_NS`. -/
theorem shifted_NS (σ : F →ₐ[ℝ] F) (hdt : ∀ f, K.dt (σ f) = σ (K.dt f))
    (hdx : ∀ i f, K.dx i (σ f) = σ (K.dx i f)) {ν ρ : ℝ} {U : Fin 3 → F} {p : F}
    (h : K.IsNS ν ρ U p) : K.IsNS ν ρ (fun i => σ (U i)) (σ p) := by
  refine ⟨?_, fun j => ?_⟩
  · have hc := congrArg σ h.cont
    simp only [FieldCalculus.div, map_sum, map_zero] at hc ⊢
    simp only [hdx]
    exact hc
  · have hm := congrArg σ (h.mom j)
    simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, map_add, map_neg,
      map_mul, map_sum, cst, AlgHom.commutes] at hm
    simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, hdt, hdx]
    exact hm

/-! ### Rotation and reflection of the coordinate axes -/

/-- The derivative `∂/∂x̄ᵢ = aₖᵢ ∂/∂xₖ` along the axes `ēᵢ` with direction cosines
`aₖᵢ = eₖ · ēᵢ` (Eq. (2.85) with `L = 1`). -/
def rdx (a : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (f : F) : F := ∑ k, cst (a k i) * K.dx k f

/-- The velocity components in the rotated axes, `Ūᵢ = aⱼᵢUⱼ`, Eq. (2.86). -/
def rvel (a : Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 3 → F) (i : Fin 3) : F :=
  ∑ j, cst (a j i) * U j

/-- Orthogonality of the direction cosines, `aⱼₘaₖₘ = δⱼₖ`, written out in `F`. -/
theorem orth_expand (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ j k, ∑ m, a j m * a k m = kd j k)
    (j k : Fin 3) :
    (cst (a j 0) * cst (a k 0) + cst (a j 1) * cst (a k 1) + cst (a j 2) * cst (a k 2) : F)
      = cst (kd j k) := by
  rw [← ha j k, Fin.sum_univ_three, cst_add, cst_add, cst_mul, cst_mul, cst_mul]

/-- The convective derivative is invariant: `Ūₘ ∂g/∂x̄ₘ = Uⱼ ∂g/∂xⱼ`. -/
theorem rot_adv (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ j k, ∑ m, a j m * a k m = kd j k)
    (U : Fin 3 → F) (g : F) :
    ∑ m, rvel a U m * rdx K a m g = ∑ j, U j * K.dx j g := by
  have h00 := orth_expand (F := F) a ha 0 0; have h01 := orth_expand (F := F) a ha 0 1
  have h02 := orth_expand (F := F) a ha 0 2; have h10 := orth_expand (F := F) a ha 1 0
  have h11 := orth_expand (F := F) a ha 1 1; have h12 := orth_expand (F := F) a ha 1 2
  have h20 := orth_expand (F := F) a ha 2 0; have h21 := orth_expand (F := F) a ha 2 1
  have h22 := orth_expand (F := F) a ha 2 2
  simp only [pope_idx, cst_one, cst_zero] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [rvel, rdx]
  field_expand
  linear_combination U 0 * K.dx 0 g * h00 + U 0 * K.dx 1 g * h01 + U 0 * K.dx 2 g * h02
    + U 1 * K.dx 0 g * h10 + U 1 * K.dx 1 g * h11 + U 1 * K.dx 2 g * h12
    + U 2 * K.dx 0 g * h20 + U 2 * K.dx 1 g * h21 + U 2 * K.dx 2 g * h22

/-- The Laplacian is invariant: `∂²g/∂x̄ₘ∂x̄ₘ = ∂²g/∂xₖ∂xₖ`. -/
theorem rot_lap (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ j k, ∑ m, a j m * a k m = kd j k)
    (g : F) :
    ∑ m, rdx K a m (rdx K a m g) = K.lap g := by
  have h00 := orth_expand (F := F) a ha 0 0; have h01 := orth_expand (F := F) a ha 0 1
  have h02 := orth_expand (F := F) a ha 0 2; have h10 := orth_expand (F := F) a ha 1 0
  have h11 := orth_expand (F := F) a ha 1 1; have h12 := orth_expand (F := F) a ha 1 2
  have h20 := orth_expand (F := F) a ha 2 0; have h21 := orth_expand (F := F) a ha 2 1
  have h22 := orth_expand (F := F) a ha 2 2
  simp only [pope_idx, cst_one, cst_zero] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [rdx]
  field_expand
  linear_combination K.dx 0 (K.dx 0 g) * h00 + K.dx 0 (K.dx 1 g) * h01
    + K.dx 0 (K.dx 2 g) * h02 + K.dx 0 (K.dx 1 g) * h10 + K.dx 1 (K.dx 1 g) * h11
    + K.dx 1 (K.dx 2 g) * h12 + K.dx 0 (K.dx 2 g) * h20 + K.dx 1 (K.dx 2 g) * h21
    + K.dx 2 (K.dx 2 g) * h22

/-- The divergence is invariant: `∂Ūₘ/∂x̄ₘ = ∂Uₖ/∂xₖ`. -/
theorem rot_div (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ j k, ∑ m, a j m * a k m = kd j k)
    (U : Fin 3 → F) :
    ∑ m, rdx K a m (rvel a U m) = K.div U := by
  have h00 := orth_expand (F := F) a ha 0 0; have h01 := orth_expand (F := F) a ha 0 1
  have h02 := orth_expand (F := F) a ha 0 2; have h10 := orth_expand (F := F) a ha 1 0
  have h11 := orth_expand (F := F) a ha 1 1; have h12 := orth_expand (F := F) a ha 1 2
  have h20 := orth_expand (F := F) a ha 2 0; have h21 := orth_expand (F := F) a ha 2 1
  have h22 := orth_expand (F := F) a ha 2 2
  simp only [pope_idx, cst_one, cst_zero] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [rvel, rdx]
  field_expand
  linear_combination K.dx 0 (U 0) * h00 + K.dx 0 (U 1) * h01 + K.dx 0 (U 2) * h02
    + K.dx 1 (U 0) * h10 + K.dx 1 (U 1) * h11 + K.dx 1 (U 2) * h12
    + K.dx 2 (U 0) * h20 + K.dx 2 (U 1) * h21 + K.dx 2 (U 2) * h22

/-- Eqs. (2.85)–(2.86): the Navier–Stokes equations are invariant under a fixed rotation or
reflection of the coordinate axes: in the new axes, `∂Ūᵢ/∂x̄ᵢ = 0` and
`∂Ūᵢ/∂t + Ūₘ ∂Ūᵢ/∂x̄ₘ = −(1/ρ)∂p/∂x̄ᵢ + ν ∂²Ūᵢ/∂x̄ₘ∂x̄ₘ`. -/
theorem rotated_NS (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ j k, ∑ m, a j m * a k m = kd j k)
    {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) :
    ∑ m, rdx K a m (rvel a U m) = 0 ∧
    ∀ i, K.dt (rvel a U i) + ∑ m, rvel a U m * rdx K a m (rvel a U i)
      = -(cst ρ⁻¹ * rdx K a i p) + cst ν * ∑ m, rdx K a m (rdx K a m (rvel a U i)) := by
  refine ⟨by rw [rot_div K a ha U, h.cont], fun i => ?_⟩
  rw [rot_adv K a ha, rot_lap K a ha]
  have m0 := h.mom 0
  have m1 := h.mom 1
  have m2 := h.mom 2
  simp only [rvel, rdx]
  simp only [FieldCalculus.matD] at m0 m1 m2
  field_expand at m0 m1 m2 ⊢
  linear_combination cst (a 0 i) * m0 + cst (a 1 i) * m1 + cst (a 2 i) * m2

/-! ### Time reversal -/

/-- Eqs. (2.87)–(2.88): under time reversal (`∂/∂t̂ = −∂/∂t`, `Û = −U`) a Navier–Stokes flow
satisfies the Navier–Stokes equations with the sign of the viscous term reversed. -/
theorem timeReversed_NS {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    -K.dt (-U j) + ∑ i, (-U i) * K.dx i (-U j)
      = -(cst ρ⁻¹ * K.dx j p) - cst ν * K.lap (-U j) := by
  have m := h.mom j
  simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, map_neg,
    Fin.sum_univ_three] at m ⊢
  linear_combination m

/-- The Euler equations are invariant under time reversal. -/
theorem timeReversed_euler {ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsEuler ρ U p) (j : Fin 3) :
    -K.dt (-U j) + ∑ i, (-U i) * K.dx i (-U j) = -(cst ρ⁻¹ * K.dx j p) := by
  have := timeReversed_NS K h j
  rw [this, cst_zero, zero_mul, sub_zero]

/-! ### Galilean invariance -/

/-- The time derivative following the moving frame, Eq. (2.92):
`∂/∂t̄ = ∂/∂t + Vⱼ ∂/∂xⱼ`. -/
def galDt (V : Vec) (f : F) : F := K.dt f + ∑ j, cst (V j) * K.dx j f

/-- Eq. (2.91): velocity gradients are Galilean invariant, `∂Ūᵢ/∂x̄ⱼ = ∂Uᵢ/∂xⱼ`. -/
theorem galilean_grad (V : Vec) (U : Fin 3 → F) (i j : Fin 3) :
    K.dx j (U i - cst (V i)) = K.dx j (U i) := by
  rw [map_sub, K.dx_cst, sub_zero]

/-- Eq. (2.93): the fluid acceleration is Galilean invariant, `DŪᵢ/Dt̄ = DUᵢ/Dt`. -/
theorem galilean_matD (V : Vec) (U : Fin 3 → F) (i : Fin 3) :
    galDt K V (U i - cst (V i)) + ∑ j, (U j - cst (V j)) * K.dx j (U i - cst (V i))
      = K.matD U (U i) := by
  simp only [galDt, FieldCalculus.matD, FieldCalculus.adv, map_sub, K.dx_cst, K.dt_cst,
    sub_zero, Fin.sum_univ_three]
  ring

/-- Galilean invariance of the Navier–Stokes equations (Section 2.9): `(U, p)` is a
Navier–Stokes flow if and only if `Ū = U − V` satisfies the Navier–Stokes equations written
with `∂/∂t̄` and `∂/∂x̄ = ∂/∂x`. -/
theorem galilean_NS_iff (V : Vec) (ν ρ : ℝ) (U : Fin 3 → F) (p : F) :
    K.IsNS ν ρ U p ↔
      (K.div (fun i => U i - cst (V i)) = 0 ∧
        ∀ j, galDt K V (U j - cst (V j)) + ∑ i, (U i - cst (V i)) * K.dx i (U j - cst (V j))
          = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j - cst (V j))) := by
  have hdiv : K.div (fun i => U i - cst (V i)) = K.div U := by
    simp only [FieldCalculus.div, map_sub, K.dx_cst, sub_zero]
  have hlap : ∀ j, K.lap (U j - cst (V j)) = K.lap (U j) := by
    intro j; simp only [FieldCalculus.lap, map_sub, K.dx_cst, map_zero, sub_zero]
  simp only [galilean_matD, hdiv, hlap]
  exact ⟨fun h => ⟨h.cont, h.mom⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Exercise 2.14: the vorticity is Galilean invariant. -/
theorem galilean_curl (V : Vec) (U : Fin 3 → F) (i : Fin 3) :
    K.curl (fun j => U j - cst (V j)) i = K.curl U i := by
  simp only [FieldCalculus.curl, map_sub, K.dx_cst, sub_zero]

/-- Exercise 2.14(c): the helicity `U · ω` is not Galilean invariant; it changes by `−V · ω`. -/
theorem galilean_helicity (V : Vec) (U : Fin 3 → F) :
    ∑ i, (U i - cst (V i)) * K.curl (fun j => U j - cst (V j)) i
      = ∑ i, U i * K.curl U i - ∑ i, cst (V i) * K.curl U i := by
  simp only [galilean_curl, sub_mul, Finset.sum_sub_distrib]

/-- Exercise 2.14(d): the enstrophy `ω · ω` is Galilean invariant. -/
theorem galilean_enstrophy (V : Vec) (U : Fin 3 → F) :
    ∑ i, K.curl (fun j => U j - cst (V j)) i * K.curl (fun j => U j - cst (V j)) i
      = ∑ i, K.curl U i * K.curl U i := by
  simp only [galilean_curl]

/-! ### Extended Galilean invariance -/

/-- Eq. (2.94): in a frame translating with a velocity `V(t)` (fields `V j` that are uniform
in space), `Ū = U − V` satisfies the Navier–Stokes equations with the extra term `−Aⱼ`, where
`Aⱼ = dVⱼ/dt` is the acceleration of the frame. Here `∂/∂t̄ = ∂/∂t + Vⱼ ∂/∂xⱼ`. -/
theorem accelerating_NS {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (V : Fin 3 → F) (hV : ∀ i j, K.dx i (V j) = 0) (j : Fin 3) :
    K.dt (U j - V j) + ∑ k, V k * K.dx k (U j - V j)
        + ∑ i, (U i - V i) * K.dx i (U j - V j)
      = cst ν * K.lap (U j - V j) - cst ρ⁻¹ * K.dx j p - K.dt (V j) := by
  have m := h.mom j
  simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, map_sub, hV, sub_zero,
    map_zero, Fin.sum_univ_three] at m ⊢
  linear_combination m

/-- Eqs. (2.95)–(2.96): if the frame acceleration `A` is uniform in space and `x̄` are the
coordinates of the moving frame (`∂x̄ᵢ/∂x̄ⱼ = δᵢⱼ`), the acceleration is absorbed into the
modified pressure `p + ρ x̄ᵢAᵢ`: `(1/ρ)∂p/∂x̄ⱼ + Aⱼ = (1/ρ) ∂(p + ρx̄ᵢAᵢ)/∂x̄ⱼ`. -/
theorem accelerating_pressure (ρ : ℝ) (hρ : ρ ≠ 0) (p : F) (X A : Fin 3 → F)
    (hX : ∀ i j, K.dx j (X i) = cst (kd i j)) (hA : ∀ i j, K.dx j (A i) = 0) (j : Fin 3) :
    cst ρ⁻¹ * K.dx j p + A j = cst ρ⁻¹ * K.dx j (p + cst ρ * ∑ i, X i * A i) := by
  have hr : (cst ρ⁻¹ : F) * cst ρ = 1 := by rw [mul_comm]; exact cst_mul_inv hρ
  have e : K.dx j (∑ i, X i * A i) = A j := by
    simp only [map_sum, K.dx_mul, hA, mul_zero, zero_add, hX]
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [map_add, K.dx_cst_mul, e]
  linear_combination (-A j) * hr

/-! ### Rotating frames -/

/-- Eqs. (2.101)–(2.102) (Exercise 2.15): the velocity of a point `X = X₀ + Yⱼēⱼ`, where the origin
`X₀(t) = ∫₀ᵗ V dt′` of the frame moves with velocity `V` (2.101), described in a frame
whose basis vectors rotate by `dēᵢ/dt = Ω̃ᵢⱼēⱼ` (2.97):
`Ẋ = V + ēⱼ(Ẏⱼ + YᵢΩ̃ᵢⱼ)`. -/
theorem rotating_frame_velocity {X0 : ℝ → Vec} {e : Fin 3 → ℝ → Vec} {Y : Fin 3 → ℝ → ℝ}
    {Om : Fin 3 → Fin 3 → ℝ → ℝ} {t : ℝ} {V : Vec} {Yd : Fin 3 → ℝ}
    (hX0 : HasDerivAt X0 V t) (he : ∀ i, HasDerivAt (e i) (∑ j, Om i j t • e j t) t)
    (hY : ∀ j, HasDerivAt (Y j) (Yd j) t) :
    HasDerivAt (fun s => X0 s + ∑ j, Y j s • e j s)
      (V + ∑ j, (Yd j + ∑ i, Y i t * Om i j t) • e j t) t := by
  have hs : HasDerivAt (fun s => ∑ j, Y j s • e j s)
      (∑ j, (Y j t • ∑ k, Om j k t • e k t + Yd j • e j t)) t :=
    HasDerivAt.sum (fun j _ => (hY j).smul (he j))
  refine (hX0.add hs).congr_deriv ?_
  funext c
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Eq. (2.103) (Exercise 2.15): differentiating the velocity of Eq. (2.102) once more gives
`Ẍ = V̇ + ēⱼ(Ÿⱼ + YᵢΩ̃ᵢₖΩ̃ₖⱼ + 2ẎᵢΩ̃ᵢⱼ + Yᵢ dΩ̃ᵢⱼ/dt)`. -/
theorem rotating_frame_acceleration {V : ℝ → Vec} {e : Fin 3 → ℝ → Vec}
    {Y Yd : Fin 3 → ℝ → ℝ} {Om : Fin 3 → Fin 3 → ℝ → ℝ} {t : ℝ} {Vd : Vec}
    {Ydd : Fin 3 → ℝ} {Omd : Fin 3 → Fin 3 → ℝ}
    (hV : HasDerivAt V Vd t) (he : ∀ i, HasDerivAt (e i) (∑ j, Om i j t • e j t) t)
    (hY : ∀ j, HasDerivAt (Y j) (Yd j t) t) (hYd : ∀ j, HasDerivAt (Yd j) (Ydd j) t)
    (hOm : ∀ i j, HasDerivAt (Om i j) (Omd i j) t) :
    HasDerivAt (fun s => V s + ∑ j, (Yd j s + ∑ i, Y i s * Om i j s) • e j s)
      (Vd + ∑ j, (Ydd j + ∑ i, ∑ k, Y i t * Om i k t * Om k j t
        + 2 * ∑ i, Yd i t * Om i j t + ∑ i, Y i t * Omd i j) • e j t) t := by
  have hc : ∀ j, HasDerivAt (fun s => Yd j s + ∑ i, Y i s * Om i j s)
      (Ydd j + ∑ i, (Yd i t * Om i j t + Y i t * Omd i j)) t := by
    intro j
    refine (hYd j).add (HasDerivAt.sum (fun i _ => ?_))
    exact ((hY i).mul (hOm i j)).congr_deriv (by ring)
  have hs : HasDerivAt (fun s => ∑ j, (Yd j s + ∑ i, Y i s * Om i j s) • e j s)
      (∑ j, ((Yd j t + ∑ i, Y i t * Om i j t) • ∑ k, Om j k t • e k t
        + (Ydd j + ∑ i, (Yd i t * Om i j t + Y i t * Omd i j)) • e j t)) t :=
    HasDerivAt.sum (fun j _ => (hc j).smul (he j))
  refine (hV.add hs).congr_deriv ?_
  funext c
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Eq. (2.98): the fictitious force per unit mass in a frame rotating at `Ω̃` (centrifugal,
Coriolis, and angular-acceleration contributions). By Eq. (2.103), the inertial acceleration
relative to the origin has frame components `Ÿⱼ − Fⱼ`. -/
noncomputable def fictitiousForce (Y Yd : Fin 3 → ℝ) (Om Omd : Fin 3 → Fin 3 → ℝ)
    (j : Fin 3) : ℝ :=
  -(∑ i, ∑ k, Y i * Om i k * Om k j) - 2 * ∑ i, Yd i * Om i j - ∑ i, Y i * Omd i j

theorem fictitious_force (Y Yd : Fin 3 → ℝ) (Ydd : Fin 3 → ℝ) (Om Omd : Fin 3 → Fin 3 → ℝ)
    (j : Fin 3) :
    Ydd j + ∑ i, ∑ k, Y i * Om i k * Om k j + 2 * ∑ i, Yd i * Om i j + ∑ i, Y i * Omd i j
      = Ydd j - fictitiousForce Y Yd Om Omd j := by
  unfold fictitiousForce; ring

/-- Eq. (2.98) for fields: the fictitious force `Fⱼ = −x̄ᵢΩ̃ᵢₖΩ̃ₖⱼ − 2ŪᵢΩ̃ᵢⱼ − x̄ᵢ dΩ̃ᵢⱼ/dt̄` in a
frame rotating at `Ω̃ = W`, for the coordinate fields `x̄ = X` of the frame and the fluid velocity
`Ū = U` relative to it. -/
def fictitiousForceField (X U : Fin 3 → F) (W : Fin 3 → Fin 3 → F) (j : Fin 3) : F :=
  -(∑ i, ∑ k, X i * W i k * W k j) - 2 * ∑ i, U i * W i j - ∑ i, X i * K.dt (W i j)

set_option maxHeartbeats 800000 in
/-- The vorticity equation with a body force: if `∇ · U = 0` and
`DUⱼ/Dt = −(1/ρ)∂p/∂xⱼ + ν∇²Uⱼ + Gⱼ`, then `Dωᵢ/Dt = ωⱼ ∂Uᵢ/∂xⱼ + ν∇²ωᵢ + (∇ × G)ᵢ`; for
`G = 0` this is `vorticity_eq`. -/
theorem vorticity_eq_forced {ν ρ : ℝ} {U G : Fin 3 → F} {p : F} (hc : K.div U = 0)
    (hmom : ∀ j, K.matD U (U j) = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j) + G j)
    (i : Fin 3) :
    K.matD U (K.curl U i)
      = ∑ j, K.curl U j * K.dx j (U i) + cst ν * K.lap (K.curl U i) + K.curl G i := by
  revert i
  refine fin3_ind ?_ ?_ ?_
  · have a := congrArg (K.dx 1) (hmom 2)
    have b := congrArg (K.dx 2) (hmom 1)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 1 (U 2) - K.dx 2 (U 1)) * hc
  · have a := congrArg (K.dx 2) (hmom 0)
    have b := congrArg (K.dx 0) (hmom 2)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 2 (U 0) - K.dx 0 (U 2)) * hc
  · have a := congrArg (K.dx 0) (hmom 1)
    have b := congrArg (K.dx 1) (hmom 0)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 0 (U 1) - K.dx 1 (U 0)) * hc

set_option maxHeartbeats 2000000 in
/-- The curl of the fictitious force `fictitiousForceField` for coordinate fields `x̄`
(`∂x̄ᵢ/∂x̄ⱼ = δᵢⱼ`) and a rotation rate `Ω̃ᵢⱼ = −Ω̃ⱼᵢ` that is uniform in space:
`εᵢⱼₖ ∂Fₖ/∂x̄ⱼ = −2εᵢⱼₖ (∂Ūₗ/∂x̄ⱼ) Ω̃ₗₖ − εᵢⱼₖ dΩ̃ⱼₖ/dt`. The centrifugal force has no curl,
because `Ω̃ᵢₖΩ̃ₖⱼ` is symmetric. -/
theorem curl_fictitiousForceField (X U : Fin 3 → F) (W : Fin 3 → Fin 3 → F)
    (hX : ∀ i j, K.dx j (X i) = cst (kd i j)) (hW : ∀ i j k, K.dx k (W i j) = 0)
    (hanti : ∀ i j, W i j = -W j i) (i : Fin 3) :
    K.curl (fictitiousForceField K X U W) i
      = -(2 * ∑ j, ∑ k, ∑ l, cst (eps i j k) * K.dx j (U l) * W l k)
        - ∑ j, ∑ k, cst (eps i j k) * K.dt (W j k) := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have h00 : W 0 0 = 0 := by linear_combination cst (1 / 2) * hanti 0 0 - W 0 0 * hh
  have h11 : W 1 1 = 0 := by linear_combination cst (1 / 2) * hanti 1 1 - W 1 1 * hh
  have h22 : W 2 2 = 0 := by linear_combination cst (1 / 2) * hanti 2 2 - W 2 2 * hh
  have h10 := hanti 1 0
  have h20 := hanti 2 0
  have h21 := hanti 2 1
  have hWt : ∀ a b k, K.dx k (K.dt (W a b)) = 0 := fun a b k => by
    rw [← K.dt_dx, hW, map_zero]
  revert i
  refine fin3_ind ?_ ?_ ?_ <;>
    (simp only [FieldCalculus.curl, fictitiousForceField]
     field_expand
     simp only [hX, hW, hWt, h00, h11, h22, h10, h20, h21, pope_idx, cst_one, cst_zero, map_neg,
       map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one,
       one_mul]
     all_goals ring_nf)

/-- Eq. (2.100): the vorticity equation in a frame rotating at the rate `Ω̃ᵢⱼ(t) = −Ω̃ⱼᵢ(t)`.
Let `x̄ = X` be the coordinate fields of the frame (`∂x̄ᵢ/∂x̄ⱼ = δᵢⱼ`), let `Ω̃ = W` be uniform in
space, and let the solenoidal velocity `Ū = U` satisfy the Navier–Stokes equation (2.94) with
the fictitious force `Fⱼ` of Eq. (2.98) in place of `−Aⱼ`. Then the vorticity `ω̄ᵢ = εᵢⱼₖ ∂Ūₖ/∂x̄ⱼ`
(Eq. (2.99)) evolves by
`Dω̄ᵢ/Dt̄ = ν∇²ω̄ᵢ + ω̄ⱼ ∂Ūᵢ/∂x̄ⱼ − 2εᵢⱼₖ (∂Ūₗ/∂x̄ⱼ) Ω̃ₗₖ − εᵢⱼₖ dΩ̃ⱼₖ/dt`: the centrifugal force
drops out, and the Coriolis and angular-acceleration forces remain. -/
theorem rotating_vorticity_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (X : Fin 3 → F)
    (W : Fin 3 → Fin 3 → F) (hX : ∀ i j, K.dx j (X i) = cst (kd i j))
    (hW : ∀ i j k, K.dx k (W i j) = 0) (hanti : ∀ i j, W i j = -W j i) (hc : K.div U = 0)
    (hmom : ∀ j, K.matD U (U j)
      = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j) + fictitiousForceField K X U W j)
    (i : Fin 3) :
    K.matD U (K.curl U i)
      = cst ν * K.lap (K.curl U i) + ∑ j, K.curl U j * K.dx j (U i)
        - 2 * ∑ j, ∑ k, ∑ l, cst (eps i j k) * K.dx j (U l) * W l k
        - ∑ j, ∑ k, cst (eps i j k) * K.dt (W j k) := by
  have h1 := vorticity_eq_forced K hc hmom i
  have h2 := curl_fictitiousForceField K X U W hX hW hanti i
  linear_combination h1 + h2

/-! ### Two-dimensional flow: the streamfunction -/

/-- Eqs. (2.104)–(2.105): a velocity field derived from a streamfunction,
`U₁ = ∂ψ/∂x₂`, `U₂ = −∂ψ/∂x₁`, `U₃ = 0`, is solenoidal. -/
theorem streamfunction_div (ψ : F) :
    K.div ![K.dx 1 ψ, -K.dx 0 ψ, 0] = 0 := by
  simp [FieldCalculus.div, Fin.sum_univ_three, K.dx_1_0]

/-- Eq. (2.106): the only nonzero component of vorticity is `ω₃ = −∇²ψ` (when `ψ` does not
depend on `x₃`). -/
theorem streamfunction_vorticity (ψ : F) (h3 : K.dx 2 ψ = 0) :
    K.curl ![K.dx 1 ψ, -K.dx 0 ψ, 0] 2 = -K.lap ψ := by
  rw [K.curl_two]
  simp [FieldCalculus.lap, Fin.sum_univ_three, h3]
  ring

end PopeTF.Ch02
