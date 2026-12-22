import PopeTF.Fields

/-!
# The Navier–Stokes equations, pressure, scalars, and vorticity (Pope, Sections 2.3–2.8)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Navier–Stokes equations from the momentum equation with Newtonian stress, the role of
pressure (the Poisson equation and a projection method), conserved passive scalars, and the
vorticity equation. All results hold in any `FieldCalculus` (commuting partial derivatives with
the product rule).

## Main results

* `div_newtonStress`, `isNS_of_momentum` — Eqs. (2.30)–(2.35): with Newtonian stress (2.32)
  and a solenoidal velocity, `∂τᵢⱼ/∂xᵢ = −∂P/∂xⱼ + μ∇²Uⱼ` (2.33), and the momentum equation
  becomes the Navier–Stokes equation (2.35) for the modified pressure `p = P + ρΨ` (2.34).
* `wall_conditions_iff` — Eqs. (2.36)–(2.37): at a wall, `n · U = 0` and `U − n(n · U) = 0`
  together say `U = 0`.
* `dilatation_eq` — Eqs. (2.40)–(2.41): `(D/Dt − ν∇²)Δ = R`.
* `poisson_pressure` — Eq. (2.42): `∇²p = −ρ (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ)`.
* `dilatation_homogeneous` — if `p` satisfies (2.42) then `(D/Dt − ν∇²)Δ = 0`.
* `wall_pressure_gradient` — Eq. (2.43) at a stationary plane wall: `∂p/∂n = μ ∂²Uₙ/∂n²`.
* `projection_div_intermediate`, `projection_solenoidal_iff` — Exercise 2.7, Eqs. (2.51)–(2.53):
  in a projection method the corrected field is solenoidal if and only if `φ` solves a Poisson
  equation.
* `scalar_max_principle` — Eqs. (2.56)–(2.58): at a local maximum of a conserved passive scalar
  its rate of change is `Γ∇²φ ≤ 0`, the key step of the boundedness property (2.55).
* `vorticity_eq` — Eq. (2.60): `Dωᵢ/Dt = ωⱼ ∂Uᵢ/∂xⱼ + ν∇²ωᵢ`.
* `div_curl`, `curl_grad`, `curl_curl`, `cross_curl` — Eqs. (2.62)–(2.65): `∇ · ω = 0`,
  `∇ × ∇φ = 0`, `∇ × (∇ × U) = ∇(∇ · U) − ∇²U`, and `U × ω = ½∇(U · U) − U · ∇U`.
* `lamb_form` — Eq. (2.66): the momentum equation in Lamb's form.
* `enstrophy_eq` — Eq. (2.68), Exercise 2.10: the evolution equation of the enstrophy `ωᵢωᵢ`.
* `stretching_strain`, `vorticity_eq_strain` — Eq. (2.75) (Exercise 2.12): the vortex-stretching
  term is `Sᵢⱼωⱼ`, so `Dωᵢ/Dt = ν∇²ωᵢ + Sᵢⱼωⱼ`.
* `poisson_source_strain_rotation` — Exercise 2.12: `(∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ) = SᵢⱼSᵢⱼ − ΩᵢⱼΩᵢⱼ`.
-/

noncomputable section

namespace PopeTF.Ch02

open FieldCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-! ### Momentum and the Navier–Stokes equations -/

/-- The Newtonian stress, Eq. (2.32): `τᵢⱼ = −Pδᵢⱼ + μ(∂Uᵢ/∂xⱼ + ∂Uⱼ/∂xᵢ)`. -/
def newtonStress (mu : ℝ) (U : Fin 3 → F) (P : F) (i j : Fin 3) : F :=
  -(P * cst (kd i j)) + cst mu * (K.dx j (U i) + K.dx i (U j))

/-- Eq. (2.33): for a solenoidal velocity field the divergence of the Newtonian stress is
`∂τᵢⱼ/∂xᵢ = −∂P/∂xⱼ + μ∇²Uⱼ`. -/
theorem div_newtonStress (mu : ℝ) (U : Fin 3 → F) (P : F) (hU : K.div U = 0) (j : Fin 3) :
    ∑ i, K.dx i (newtonStress K mu U P i j) = -K.dx j P + cst mu * K.lap (U j) := by
  have h0 := congrArg (K.dx 0) hU
  have h1 := congrArg (K.dx 1) hU
  have h2 := congrArg (K.dx 2) hU
  field_expand at h0 h1 h2
  simp only [newtonStress]
  revert j
  refine fin3_ind ?_ ?_ ?_
  · field_expand; linear_combination cst mu * h0
  · field_expand; linear_combination cst mu * h1
  · field_expand; linear_combination cst mu * h2

/-- Eqs. (2.30)–(2.35): the momentum equation `ρ DUⱼ/Dt = ∂τᵢⱼ/∂xᵢ − ρ ∂Ψ/∂xⱼ` (2.31) with
Newtonian stress (2.32) and `∇ · U = 0` (2.19) is the Navier–Stokes equation (2.35) for the
modified pressure `p = P + ρΨ` (2.34) and `ν = μ/ρ`. -/
theorem isNS_of_momentum (mu ρ : ℝ) (hρ : ρ ≠ 0) (U : Fin 3 → F) (P Ψ : F)
    (hU : K.div U = 0)
    (hmom : ∀ j, cst ρ * K.matD U (U j)
      = ∑ i, K.dx i (newtonStress K mu U P i j) - cst ρ * K.dx j Ψ) :
    K.IsNS (mu / ρ) ρ U (P + cst ρ * Ψ) := by
  refine ⟨hU, fun j => ?_⟩
  have h1 := hmom j
  rw [div_newtonStress K mu U P hU j] at h1
  have hr : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  have hν : (cst (mu / ρ) : F) = cst mu * cst ρ⁻¹ := by rw [div_eq_mul_inv, cst_mul]
  rw [hν, map_add, K.dx_cst_mul]
  linear_combination cst ρ⁻¹ * h1 - K.matD U (U j) * hr

/-- The no-slip and impermeability conditions, Eqs. (2.36)–(2.37): at a wall with unit normal
`n`, `n · U = 0` and `U − n(n · U) = 0` together say `U = 0`. -/
theorem wall_conditions_iff (n U : Vec) :
    (dot n U = 0 ∧ ∀ i, U i - n i * dot n U = 0) ↔ U = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    have := h2 i
    rw [h1, mul_zero, sub_zero] at this
    exact this
  · rintro rfl
    simp [dot]

/-! ### The role of pressure -/

/-- Eqs. (2.40)–(2.41): the divergence of the momentum equation alone (without assuming
`∇ · U = 0`) is `(D/Dt − ν∇²)Δ = R` with `Δ = ∇ · U` and
`R = −(1/ρ)∇²p − (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ)`. -/
theorem dilatation_eq (ν ρ : ℝ) (U : Fin 3 → F) (p : F)
    (hmom : ∀ j, K.matD U (U j) = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j)) :
    K.matD U (K.div U) - cst ν * K.lap (K.div U)
      = -(cst ρ⁻¹ * K.lap p) - ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j) := by
  have h0 := congrArg (K.dx 0) (hmom 0)
  have h1 := congrArg (K.dx 1) (hmom 1)
  have h2 := congrArg (K.dx 2) (hmom 2)
  field_expand at h0 h1 h2 ⊢
  linear_combination h0 + h1 + h2

/-- Eq. (2.42): in a solenoidal flow the pressure satisfies the Poisson equation
`∇²p = −ρ (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ)`. -/
theorem poisson_pressure {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F}
    (h : K.IsNS ν ρ U p) :
    K.lap p = -(cst ρ * ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j)) := by
  have hd := dilatation_eq K ν ρ U p h.mom
  rw [h.cont] at hd
  have hz : K.matD U 0 - cst ν * K.lap 0 = 0 := by
    simp [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap]
  rw [hz] at hd
  have hr : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  linear_combination cst ρ * hd - K.lap p * hr

/-- The converse direction behind Eq. (2.42): if the pressure satisfies the Poisson equation,
the dilatation obeys the homogeneous equation `(D/Dt − ν∇²)Δ = 0`, so that `Δ = 0` initially
and on the boundary keeps `Δ = 0`. -/
theorem dilatation_homogeneous (ν ρ : ℝ) (hρ : ρ ≠ 0) (U : Fin 3 → F) (p : F)
    (hmom : ∀ j, K.matD U (U j) = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j))
    (hp : K.lap p = -(cst ρ * ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j))) :
    K.matD U (K.div U) - cst ν * K.lap (K.div U) = 0 := by
  rw [dilatation_eq K ν ρ U p hmom, hp]
  have hr : (cst ρ : F) * cst ρ⁻¹ = 1 := cst_mul_inv hρ
  linear_combination (∑ i, ∑ j, K.dx j (U i) * K.dx i (U j)) * hr

/-- Eq. (2.43): at a stationary plane wall `x₂ = 0` (index `1`) where `U` vanishes, so that `U`
and its derivatives along the wall and in time vanish there, the normal component of the
Navier–Stokes equation gives `∂p/∂n = μ ∂²Uₙ/∂n²` (with `μ = ρν`). The point is represented by
an evaluation homomorphism `ev`. -/
theorem wall_pressure_gradient {ν ρ : ℝ} (hρ : ρ ≠ 0) {U : Fin 3 → F} {p : F}
    (h : K.IsNS ν ρ U p) (ev : F →ₐ[ℝ] ℝ) (hU : ∀ i, ev (U i) = 0)
    (ht : ev (K.dt (U 1)) = 0) (h00 : ev (K.dx 0 (K.dx 0 (U 1))) = 0)
    (h22 : ev (K.dx 2 (K.dx 2 (U 1))) = 0) :
    ev (K.dx 1 p) = ρ * ν * ev (K.dx 1 (K.dx 1 (U 1))) := by
  have hm := congrArg ev (h.mom 1)
  simp only [FieldCalculus.matD, FieldCalculus.adv, FieldCalculus.lap, Fin.sum_univ_three,
    map_add, map_mul, map_neg, cst, AlgHom.commutes, Algebra.id.map_eq_self, hU, ht, h00,
    h22] at hm
  have hr : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ
  linear_combination ρ * hm - ev (K.dx 1 p) * hr

/-! ### Exercise 2.7: a projection method -/

/-- Eq. (2.51): the intermediate field of the first sub-step. -/
def projStar (ν Δt : ℝ) (U : Fin 3 → F) (j : Fin 3) : F :=
  U j + cst Δt * (cst ν * K.lap (U j) - K.adv U (U j))

/-- Exercise 2.7(b): if `U⁽ⁿ⁾` is divergence-free, `∇ · U* = −Δt (∂Uₖ/∂xⱼ)(∂Uⱼ/∂xₖ)`. -/
theorem projection_div_intermediate (ν Δt : ℝ) (U : Fin 3 → F) (hU : K.div U = 0) :
    K.div (projStar K ν Δt U) = -(cst Δt * ∑ j, ∑ k, K.dx j (U k) * K.dx k (U j)) := by
  have h0 := hU
  have hx0 := congrArg (K.dx 0) hU
  have hx1 := congrArg (K.dx 1) hU
  have hx2 := congrArg (K.dx 2) hU
  have hl : K.lap (K.div U) = 0 := by rw [hU]; simp [FieldCalculus.lap]
  have e : K.div (projStar K ν Δt U)
      = ∑ j, K.dx j (U j + cst Δt * (cst ν * K.lap (U j) - K.adv U (U j))) := rfl
  rw [e]
  field_expand at h0 hx0 hx1 hx2 hl ⊢
  linear_combination h0 + cst Δt * cst ν * hl - cst Δt * (U 0 * hx0 + U 1 * hx1 + U 2 * hx2)

/-- Exercise 2.7(c)–(d), Eqs. (2.52)–(2.53): after the second sub-step
`U⁽ⁿ⁺¹⁾ = U* − Δt ∇φ⁽ⁿ⁾`, the new field is solenoidal if and only if
`∇²φ⁽ⁿ⁾ = −(∂Uₖ/∂xⱼ)(∂Uⱼ/∂xₖ)` (for `Δt ≠ 0`). -/
theorem projection_solenoidal_iff (ν Δt : ℝ) (hΔt : Δt ≠ 0) (U : Fin 3 → F) (hU : K.div U = 0)
    (φ : F) :
    K.div (fun j => projStar K ν Δt U j - cst Δt * K.dx j φ) = 0 ↔
      K.lap φ = -∑ j, ∑ k, K.dx j (U k) * K.dx k (U j) := by
  have hs := projection_div_intermediate K ν Δt U hU
  have hsplit : K.div (fun j => projStar K ν Δt U j - cst Δt * K.dx j φ)
      = K.div (projStar K ν Δt U) - cst Δt * K.lap φ := by
    simp only [FieldCalculus.div, FieldCalculus.lap, map_sub, K.dx_cst_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit, hs]
  have hr : (cst Δt : F) * cst Δt⁻¹ = 1 := cst_mul_inv hΔt
  constructor
  · intro h
    linear_combination (-cst Δt⁻¹) * h
      - (K.lap φ + ∑ j, ∑ k, K.dx j (U k) * K.dx k (U j)) * hr
  · intro h
    rw [h]; ring

/-! ### Conserved passive scalars -/

/-- Eqs. (2.55)–(2.58), the key step of the boundedness property (2.55): at a point (represented
by `ev`) where `∇φ = 0` and `∇²φ ≤ 0` (a local
maximum), any rate of change `∂φ/∂t + V · ∇φ` of a conserved passive scalar (2.54) is
`Γ∇²φ ≤ 0` for `Γ ≥ 0`, whatever the vector `V`. -/
theorem scalar_max_principle {Γ : ℝ} (hΓ : 0 ≤ Γ) {U : Fin 3 → F} {φ : F}
    (h : K.IsScalar Γ U φ) (ev : F →ₐ[ℝ] ℝ) (hgrad : ∀ i, ev (K.dx i φ) = 0)
    (hlap : ev (K.lap φ) ≤ 0) (V : Vec) :
    ev (K.dt φ) + ∑ i, V i * ev (K.dx i φ) ≤ 0 := by
  have h' : K.matD U φ = cst Γ * K.lap φ := h
  have hm := congrArg ev h'
  simp only [FieldCalculus.matD, FieldCalculus.adv, map_add, map_sum, map_mul, hgrad,
    mul_zero, Finset.sum_const_zero, add_zero, cst, AlgHom.commutes,
    Algebra.id.map_eq_self] at hm
  simp only [hgrad, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hm]
  exact mul_nonpos_of_nonneg_of_nonpos hΓ hlap

/-! ### Vorticity -/

set_option maxHeartbeats 800000 in
/-- Eq. (2.60): the vorticity `ω = ∇ × U` of a Navier–Stokes flow evolves by
`Dωᵢ/Dt = ωⱼ ∂Uᵢ/∂xⱼ + ν∇²ωᵢ` (vortex stretching plus diffusion; the pressure drops out). -/
theorem vorticity_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (i : Fin 3) :
    K.matD U (K.curl U i)
      = ∑ j, K.curl U j * K.dx j (U i) + cst ν * K.lap (K.curl U i) := by
  have hc := h.cont
  revert i
  refine fin3_ind ?_ ?_ ?_
  · have a := congrArg (K.dx 1) (h.mom 2)
    have b := congrArg (K.dx 2) (h.mom 1)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 1 (U 2) - K.dx 2 (U 1)) * hc
  · have a := congrArg (K.dx 2) (h.mom 0)
    have b := congrArg (K.dx 0) (h.mom 2)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 2 (U 0) - K.dx 0 (U 2)) * hc
  · have a := congrArg (K.dx 0) (h.mom 1)
    have b := congrArg (K.dx 1) (h.mom 0)
    field_expand at a b hc ⊢
    linear_combination a - b - (K.dx 0 (U 1) - K.dx 1 (U 0)) * hc

/-- Eq. (2.62): `∇ · ω = 0`. -/
theorem div_curl (U : Fin 3 → F) : K.div (K.curl U) = 0 := by
  field_expand
  ring

/-- Eq. (2.63): `∇ × ∇φ = 0`. -/
theorem curl_grad (φ : F) (i : Fin 3) : K.curl (fun j => K.dx j φ) i = 0 := by
  revert i
  refine fin3_ind ?_ ?_ ?_ <;> (field_expand; ring)

set_option maxHeartbeats 800000 in
/-- Eq. (2.64): `∇ × (∇ × U) = ∇(∇ · U) − ∇²U`. -/
theorem curl_curl (U : Fin 3 → F) (i : Fin 3) :
    K.curl (K.curl U) i = K.dx i (K.div U) - K.lap (U i) := by
  revert i
  refine fin3_ind ?_ ?_ ?_ <;> (field_expand; ring)

/-- The cross product of two fields, `(a × b)ᵢ = εᵢⱼₖaⱼbₖ`. -/
def crossF (a b : Fin 3 → F) (i : Fin 3) : F := ∑ j, ∑ k, cst (eps i j k) * a j * b k

/-- Eq. (2.65): `U × ω = ½∇(U · U) − U · ∇U`. -/
theorem cross_curl (U : Fin 3 → F) (i : Fin 3) :
    crossF (U) (K.curl U) i
      = cst (1 / 2) * K.dx i (∑ j, U j * U j) - K.adv U (U i) := by
  rw [K.half_dx_dot i U]
  revert i
  refine fin3_ind ?_ ?_ ?_ <;> (simp only [crossF]; field_expand; ring)

set_option maxHeartbeats 800000 in
/-- Eq. (2.66): the Navier–Stokes momentum equation in Lamb's form,
`∂U/∂t − U × ω + ∇(½U · U + p/ρ) = ν∇²U`. -/
theorem lamb_form {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (i : Fin 3) :
    K.dt (U i) - crossF U (K.curl U) i
      + K.dx i (cst (1 / 2) * ∑ j, U j * U j + cst ρ⁻¹ * p) = cst ν * K.lap (U i) := by
  rw [map_add, K.dx_cst_mul, K.dx_cst_mul, K.half_dx_dot i U]
  have m0 := h.mom 0
  have m1 := h.mom 1
  have m2 := h.mom 2
  field_expand at m0 m1 m2
  revert i
  refine fin3_ind ?_ ?_ ?_
  · simp only [crossF]; field_expand; linear_combination m0
  · simp only [crossF]; field_expand; linear_combination m1
  · simp only [crossF]; field_expand; linear_combination m2

/-- Eq. (2.68), Exercise 2.10: if `ω` satisfies the vorticity equation (2.60), the enstrophy
`ω² = ωᵢωᵢ` evolves by `Dω²/Dt = ν∇²ω² + 2ωᵢωⱼ ∂Uᵢ/∂xⱼ − 2ν (∂ωᵢ/∂xⱼ)(∂ωᵢ/∂xⱼ)`. -/
theorem enstrophy_eq (ν : ℝ) (U W : Fin 3 → F)
    (hW : ∀ i, K.matD U (W i) = ∑ j, W j * K.dx j (U i) + cst ν * K.lap (W i)) :
    K.matD U (∑ i, W i * W i)
      = cst ν * K.lap (∑ i, W i * W i) + 2 * ∑ i, ∑ j, W i * W j * K.dx j (U i)
        - 2 * cst ν * ∑ i, ∑ j, K.dx j (W i) * K.dx j (W i) := by
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  field_expand at h0 h1 h2 ⊢
  linear_combination 2 * W 0 * h0 + 2 * W 1 * h1 + 2 * W 2 * h2

/-- Eq. (2.75) (Exercise 2.12), pointwise part: the vortex-stretching term involves only the
rate of strain, `ωⱼ ∂Uᵢ/∂xⱼ = Sᵢⱼωⱼ`, because `Ωᵢⱼωⱼ = 0`. -/
theorem stretching_strain (U : Fin 3 → F) (i : Fin 3) :
    ∑ j, K.curl U j * K.dx j (U i) = ∑ j, K.strain U i j * K.curl U j := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have e2 : ∀ i', ∑ j, K.curl U j * (K.dx j (U i') - K.dx i' (U j)) = 0 := by
    refine fin3_ind ?_ ?_ ?_ <;> (field_expand; ring)
  have e1 : ∀ j, K.strain U i j * K.curl U j = K.curl U j * K.dx j (U i)
      - cst (1 / 2) * (K.curl U j * (K.dx j (U i) - K.dx i (U j))) := by
    intro j
    simp only [FieldCalculus.strain]
    linear_combination (K.curl U j * K.dx j (U i)) * hh
  simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, mul_zero, sub_zero]

/-- Eq. (2.75): `Dωᵢ/Dt = ν∇²ωᵢ + Sᵢⱼωⱼ`. -/
theorem vorticity_eq_strain {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (i : Fin 3) :
    K.matD U (K.curl U i) = cst ν * K.lap (K.curl U i) + ∑ j, K.strain U i j * K.curl U j := by
  rw [vorticity_eq K h i, stretching_strain K U i]; ring

/-- Exercise 2.12: the source in the Poisson equation (2.42) in terms of strain and rotation,
`(∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ) = SᵢⱼSᵢⱼ − ΩᵢⱼΩᵢⱼ`. -/
theorem poisson_source_strain_rotation (U : Fin 3 → F) :
    ∑ i, ∑ j, K.dx j (U i) * K.dx i (U j)
      = ∑ i, ∑ j, (K.strain U i j * K.strain U i j - K.rot U i j * K.rot U i j) := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have e : ∀ i j, K.strain U i j * K.strain U i j - K.rot U i j * K.rot U i j
      = K.dx j (U i) * K.dx i (U j) := by
    intro i j
    simp only [FieldCalculus.strain, FieldCalculus.rot]
    linear_combination (2 * cst (1 / 2) + 1) * (K.dx j (U i) * K.dx i (U j)) * hh
  simp only [e]

end PopeTF.Ch02
