import PopeTF.Fields

/-!
# Eulerian and Lagrangian fields, and the continuity equation (Pope, Sections 2.2–2.3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The material derivative along fluid-particle paths, material line elements, the Jacobian of the
Lagrangian map, and the continuity equation. Rates of change along paths are computed from the
Fréchet derivative of a space–time field `f(x, t)`; the continuity equation is stated in a
`FieldCalculus`.

## Main results

* `dX`, `dT`, `hasDerivAt_along_path` — Eqs. (2.7)–(2.13): along a fluid-particle path
  (`dX⁺/dt = U(X⁺, t)`, Eq. (2.8)) the rate of change of any Eulerian field is its material
  derivative `∂/∂t + U · ∇` (2.11)–(2.12); applied to `U` this gives Eq. (2.13).
* `hasDerivAt_lineElement`, `lineElement_length` — Eqs. (2.16) and (2.61), Exercise 2.11:
  material line elements `s = (∂X⁺/∂Y) dY` evolve by `ds/dt = s · ∇U`, and the rate of growth of
  `|s|²` involves only the rate of strain.
* `det_one_add_smul`, `hasDerivAt_det`, `hasDerivAt_log_det` — Eqs. (2.23)–(2.29): the Jacobian
  `J = det(∂X⁺/∂Y)` satisfies `J(t₀ + dt) = 1 + (∇ · U) dt + O(dt²)` (2.26) and
  `∂ ln J/∂t = ∇ · U` (2.27), (2.29).
* `IsContinuity`, `continuity_specificVolume`, `continuity_constant_density` — Eqs. (2.17)–(2.19):
  the continuity equation, its form for the specific volume, and `∇ · U = 0` for constant
  density.
-/

noncomputable section

namespace PopeTF.Ch02

open FieldCalculus

/-! ### The material derivative along fluid-particle paths -/

/-- The spatial partial derivative `∂f/∂xᵢ` of a space–time field `f(x, t)` at `z = (x, t)`. -/
noncomputable def dX (f : Vec × ℝ → ℝ) (i : Fin 3) (z : Vec × ℝ) : ℝ :=
  fderiv ℝ f z ((Pi.single i 1 : Vec), (0 : ℝ))

/-- The partial time derivative `∂f/∂t` of a space–time field at `z = (x, t)`. -/
noncomputable def dT (f : Vec × ℝ → ℝ) (z : Vec × ℝ) : ℝ := fderiv ℝ f z ((0 : Vec), (1 : ℝ))

/-- The space–time increment `(V, 1)` split along the coordinate directions. -/
theorem pair_decomp (V : Vec) :
    ((V, (1 : ℝ)) : Vec × ℝ) = V 0 • ((Pi.single 0 1 : Vec), (0 : ℝ))
      + V 1 • ((Pi.single 1 1 : Vec), (0 : ℝ)) + V 2 • ((Pi.single 2 1 : Vec), (0 : ℝ))
      + ((0 : Vec), (1 : ℝ)) := by
  ext j
  · fin_cases j <;> simp [Pi.single_apply]
  · simp

/-- Eqs. (2.11)–(2.12): along any path `X(t)` with velocity `V = dX/dt`, a differentiable
Eulerian field `f(x, t)` changes at the rate `∂f/∂t + Vᵢ ∂f/∂xᵢ`. For a fluid particle,
`V = U(X⁺, t)` (Eq. (2.8)) and this is the material derivative `Df/Dt`; with `f = Uⱼ` it gives
the fluid-particle acceleration, Eq. (2.13). -/
theorem hasDerivAt_along_path {f : Vec × ℝ → ℝ} {X : ℝ → Vec} {V : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (X t, t)) (hX : HasDerivAt X V t) :
    HasDerivAt (fun s => f (X s, s)) (dT f (X t, t) + ∑ i, V i * dX f i (X t, t)) t := by
  have hpath : HasDerivAt (fun s => (X s, s)) (V, (1 : ℝ)) t := hX.prod (hasDerivAt_id' t)
  have h := HasFDerivAt.comp_hasDerivAt_of_eq t hf.hasFDerivAt hpath rfl
  refine h.congr_deriv ?_
  rw [pair_decomp V]
  simp only [map_add, map_smul, smul_eq_mul, dX, dT, Fin.sum_univ_three]
  ring

/-! ### Material line elements -/

/-- Eqs. (2.16) and (2.61): if the deformation gradient `Fᵢⱼ = ∂X⁺ᵢ/∂Yⱼ` evolves by
`dFᵢⱼ/dt = (∂Uᵢ/∂xₖ) Fₖⱼ` (the `Y`-derivative of Eq. (2.8)), then the material line element
`sᵢ = Fᵢⱼ dYⱼ` evolves by `dsᵢ/dt = (∂Uᵢ/∂xₖ) sₖ`, i.e. `ds/dt = s · ∇U`. -/
theorem hasDerivAt_lineElement {Fm : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ} (hF : ∀ i j, HasDerivAt (fun s => Fm s i j) ((G * Fm t) i j) t) (dY : Vec)
    (c : Fin 3) :
    HasDerivAt (fun s => ∑ j, Fm s c j * dY j) (∑ k, G c k * ∑ j, Fm t k j * dY j) t := by
  have h : HasDerivAt (fun s => ∑ j, Fm s c j * dY j) (∑ j, (G * Fm t) c j * dY j) t :=
    HasDerivAt.sum (fun j _ => (hF c j).mul_const (dY j))
  refine h.congr_deriv ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Exercise 2.11: the rate of change of `|s|²` for a line element with `dsᵢ/dt = Gᵢₖsₖ` is
`2 sᵢ Sᵢⱼ sⱼ`, which depends on the velocity gradient `G` only through its symmetric part (the
rate of strain), not on the rate of rotation. -/
theorem lineElement_length (G : Ten) (s : Vec) :
    2 * ∑ c, s c * ∑ k, G c k * s k = 2 * ∑ c, ∑ k, s c * symPart G c k * s k := by
  simp only [symPart, Fin.sum_univ_three]
  ring

/-! ### The Jacobian of the Lagrangian map -/

/-- Eq. (2.26) and Exercise 2.4: `det(I + h G) = 1 + h tr G + h² I₂(G) + h³ det G`, so that the
Jacobian after a short time `dt` is `1 + (∇ · U) dt + O(dt²)` (with `G = ∇U`). -/
theorem det_one_add_smul (G : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) :
    (1 + h • G).det = 1 + h * G.trace
      + h ^ 2 * ((G.trace ^ 2 - (G * G).trace) / 2) + h ^ 3 * G.det := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  ring

/-- Eqs. (2.27) and (2.29), Liouville's formula: if the deformation gradient `F` evolves by
`dF/dt = G F` with `G = ∇U`, the Jacobian `J = det F` satisfies `dJ/dt = (tr G) J`, i.e.
`∂ ln J/∂t = ∇ · U`. -/
theorem hasDerivAt_det {Fm : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ} (hF : ∀ i j, HasDerivAt (fun s => Fm s i j) ((G * Fm t) i j) t) :
    HasDerivAt (fun s => (Fm s).det) (G.trace * (Fm t).det) t := by
  have hfun : (fun s => (Fm s).det) = fun s =>
      Fm s 0 0 * Fm s 1 1 * Fm s 2 2 - Fm s 0 0 * Fm s 1 2 * Fm s 2 1
        - Fm s 0 1 * Fm s 1 0 * Fm s 2 2 + Fm s 0 1 * Fm s 1 2 * Fm s 2 0
        + Fm s 0 2 * Fm s 1 0 * Fm s 2 1 - Fm s 0 2 * Fm s 1 1 * Fm s 2 0 := by
    funext s; exact Matrix.det_fin_three (Fm s)
  rw [hfun]
  have h1 := ((hF 0 0).mul (hF 1 1)).mul (hF 2 2)
  have h2 := ((hF 0 0).mul (hF 1 2)).mul (hF 2 1)
  have h3 := ((hF 0 1).mul (hF 1 0)).mul (hF 2 2)
  have h4 := ((hF 0 1).mul (hF 1 2)).mul (hF 2 0)
  have h5 := ((hF 0 2).mul (hF 1 0)).mul (hF 2 1)
  have h6 := ((hF 0 2).mul (hF 1 1)).mul (hF 2 0)
  have hd := ((((h1.sub h2).sub h3).add h4).add h5).sub h6
  refine hd.congr_deriv ?_
  rw [Matrix.det_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Eq. (2.29) in logarithmic form: where `J > 0`, `d ln J/dt = ∇ · U`. -/
theorem hasDerivAt_log_det {Fm : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ} (hF : ∀ i j, HasDerivAt (fun s => Fm s i j) ((G * Fm t) i j) t)
    (hJ : 0 < (Fm t).det) :
    HasDerivAt (fun s => Real.log (Fm s).det) G.trace t := by
  have h := (hasDerivAt_det hF).log hJ.ne'
  refine h.congr_deriv ?_
  rw [mul_div_assoc, div_self hJ.ne', mul_one]

/-! ### The continuity equation -/

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- The continuity equation, Eq. (2.17): `∂ρ/∂t + ∇ · (ρU) = 0`. -/
def IsContinuity (ρ : F) (U : Fin 3 → F) : Prop := K.dt ρ + ∑ i, K.dx i (ρ * U i) = 0

/-- Eq. (2.18): in terms of the specific volume `ϑ = 1/ρ`, continuity reads
`Dϑ/Dt = ϑ ∇ · U` (equivalently `D ln ϑ/Dt = ∇ · U`). -/
theorem continuity_specificVolume (ρ θ : F) (U : Fin 3 → F) (hc : IsContinuity K ρ U)
    (hθ : θ * ρ = 1) :
    K.matD U θ = θ * K.div U := by
  have hc' : K.dt ρ + ∑ i, K.dx i (ρ * U i) = 0 := hc
  have ht := congrArg K.dt hθ
  have h0 := congrArg (K.dx 0) hθ
  have h1 := congrArg (K.dx 1) hθ
  have h2 := congrArg (K.dx 2) hθ
  field_expand at hc' ht h0 h1 h2 ⊢
  linear_combination
    (θ * (K.dx 0 (U 0) + K.dx 1 (U 1) + K.dx 2 (U 2))
      - (K.dt θ + (U 0 * K.dx 0 θ + U 1 * K.dx 1 θ + U 2 * K.dx 2 θ))) * hθ
    + θ * ht + θ * (U 0 * h0 + U 1 * h1 + U 2 * h2) - θ * θ * hc'

/-- Eq. (2.19): for constant density (`ρ` independent of `x` and `t`, and invertible), the
continuity equation reduces to `∇ · U = 0`. -/
theorem continuity_constant_density (ρ θ : F) (U : Fin 3 → F) (hc : IsContinuity K ρ U)
    (hθ : θ * ρ = 1) (ht : K.dt ρ = 0) (hx : ∀ i, K.dx i ρ = 0) :
    K.div U = 0 := by
  have hc' : K.dt ρ + ∑ i, K.dx i (ρ * U i) = 0 := hc
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  field_expand at hc' ⊢
  linear_combination θ * hc' - θ * ht - θ * (U 0 * hx0 + U 1 * hx1 + U 2 * hx2)
    - (K.dx 0 (U 0) + K.dx 1 (U 1) + K.dx 2 (U 2)) * hθ

end PopeTF.Ch02
