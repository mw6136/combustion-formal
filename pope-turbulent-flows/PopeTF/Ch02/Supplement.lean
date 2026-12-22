import PopeTF.Ch02.Kinematics
import PopeTF.Ch02.NavierStokes
import PopeTF.Ch02.Continuum

/-!
# Supplement: particle maps, Poisson's equation, Bernoulli, moving frames (Pope, Chapter 2)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Further results of Chapter 2: the fluid-particle position function and Lagrangian fields,
volume elements, ideal fluids, Poisson's equation and Green's functions, Bernoulli's theorem,
the Galilean transformation, and two-dimensional flow in a rotating frame.

## Main results

* `ParticleMap`, `lagrangian`, `materialSurface`, `lineElement` — Eqs. (2.7)–(2.15), (2.24): the
  fluid-particle position function, Lagrangian fields, material surfaces and line elements.
* `deformation_first_order`, `volume_linear_deformation` — Eqs. (2.22)–(2.25), (2.28): the
  deformation gradient and the Jacobian to first order in time, and the volume of a region
  under a linear particle map.
* `idealStress`, `div_idealStress` — Eq. (2.38): the stress of an ideal fluid and its divergence.
* `WeakPoisson`, `IsGreen`, `green_superposition`, `freeGreen`, `poissonIntegral`,
  `pressure_poisson_solution`, `lap_inv_radius` — Eqs. (2.44)–(2.50): Poisson's equation and
  Green's functions in weak form, superposition, the kernel `−1/(4π|x − y|)` (that it is a
  Green's function is not proved), the Poisson integral and its form for the pressure, and
  `∇²|x|⁻¹ = 0` away from the origin.
* `head`, `bernoulli_grad`, `bernoulli_streamline`, `bernoulli_vortexline`,
  `bernoulli_irrotational` — Eq. (2.67) and Bernoulli's theorem (Exercise 2.9).
* `galileanPosition`, `galileanVelocity`, `galilean_time_derivative` — Eqs. (2.89)–(2.90):
  the coordinates and the velocity in a frame moving with constant velocity, and the time
  derivative at fixed `x̄`.
* `omegaStar`, `omegaStar_planar`, `omegaStar_planar_zero` — Eqs. (2.107)–(2.108)
  (Exercise 2.17): the quantity `Ω*`, which up to the factor `−2` is the Coriolis term of the
  vorticity equation in a rotating frame, and which vanishes for planar solenoidal flow.
-/

noncomputable section

namespace PopeTF.Ch02

open FieldCalculus MeasureTheory

/-! ### Fluid-particle position and Lagrangian fields -/

/-- A fluid-particle position function for the velocity field `U(x, t)` with reference time
`t₀`: the particle labeled `Y` starts at `X⁺(t₀, Y) = Y` (Eq. (2.7)) and moves with the local
fluid velocity, `∂X⁺(t, Y)/∂t = U(X⁺(t, Y), t)` (Eq. (2.8)). -/
structure ParticleMap (U : Vec → ℝ → Vec) (t0 : ℝ) where
  /-- The position `X⁺(t, Y)` of the fluid particle with label `Y`. -/
  X : ℝ → Vec → Vec
  /-- The initial condition (2.7). -/
  init : ∀ Y, X t0 Y = Y
  /-- The particle moves with the fluid (2.8). -/
  vel : ∀ t Y, HasDerivAt (fun s => X s Y) (U (X t Y) t) t

variable {U : Vec → ℝ → Vec} {t0 : ℝ}

/-- Eqs. (2.9)–(2.10): the Lagrangian field `Q⁺(t, Y) ≡ Q(X⁺(t, Y), t)` corresponding to an
Eulerian field `Q(x, t)`, such as the density `ρ⁺` or the velocity `U⁺`. -/
def lagrangian {α : Type*} (P : ParticleMap U t0) (Q : Vec → ℝ → α) (t : ℝ) (Y : Vec) : α :=
  Q (P.X t Y) t

/-- Eqs. (2.7) and (2.9)–(2.10): at the reference time a Lagrangian field equals the Eulerian
field at the particle label, `Q⁺(t₀, Y) = Q(Y, t₀)`. -/
theorem lagrangian_init {α : Type*} (P : ParticleMap U t0) (Q : Vec → ℝ → α) (Y : Vec) :
    lagrangian P Q t0 Y = Q Y t0 := by
  simp only [lagrangian, P.init]

/-- Eqs. (2.8) and (2.10): the Lagrangian velocity `U⁺(t, Y)` is the rate of change of the
particle position. -/
theorem lagrangian_velocity (P : ParticleMap U t0) (t : ℝ) (Y : Vec) :
    HasDerivAt (fun s => P.X s Y) (lagrangian P U t Y) t :=
  P.vel t Y

/-- Eq. (2.24): to first order in `dt`, `X⁺ᵢ(t₀ + dt, Y) = Yᵢ + Uᵢ(Y, t₀) dt`; that is, the
particle position has derivative `U(Y, t₀)` at the reference time. -/
theorem particle_first_order (P : ParticleMap U t0) (Y : Vec) :
    HasDerivAt (fun s => P.X s Y) (U Y t0) t0 := by
  have h := P.vel t0 Y
  rwa [P.init] at h

/-- Eq. (2.14): the material surface `S(t) ≡ {X⁺(t, Y) : Y ∈ S₀}`, made of the fluid particles
that compose the surface `S₀` at the reference time. -/
def materialSurface (P : ParticleMap U t0) (S0 : Set Vec) (t : ℝ) : Set Vec :=
  (fun Y => P.X t Y) '' S0

/-- Eq. (2.14): at the reference time the material surface is `S₀`. -/
theorem materialSurface_init (P : ParticleMap U t0) (S0 : Set Vec) :
    materialSurface P S0 t0 = S0 := by
  simp only [materialSurface, P.init, Set.image_id']

/-- Eq. (2.15): the material line element `s(t) ≡ X⁺(t, Y + dY) − X⁺(t, Y)` joining the
particles labeled `Y` and `Y + dY`. -/
def lineElement (P : ParticleMap U t0) (Y dY : Vec) (t : ℝ) : Vec := P.X t (Y + dY) - P.X t Y

/-- Eq. (2.15): the line element starts as `dY` and changes at the rate
`ds/dt = U(X⁺(t, Y + dY), t) − U(X⁺(t, Y), t)`, the velocity difference of its end points. -/
theorem lineElement_init_deriv (P : ParticleMap U t0) (Y dY : Vec) (t : ℝ) :
    lineElement P Y dY t0 = dY ∧
      HasDerivAt (fun s => lineElement P Y dY s)
        (U (P.X t (Y + dY)) t - U (P.X t Y) t) t := by
  refine ⟨?_, (P.vel t (Y + dY)).sub (P.vel t Y)⟩
  simp only [lineElement, P.init]
  abel

/-! ### Volume elements -/

/-- Eqs. (2.22)–(2.25): at the reference time the deformation gradient `Fᵢⱼ = ∂X⁺ᵢ/∂Yⱼ` is the
identity, and since `dF/dt = (∇U) F`, to first order `Fᵢⱼ(t₀ + dt) = δᵢⱼ + (∂Uᵢ/∂xⱼ) dt`
(2.25). The Jacobian `J = det F` (2.23) then has `dJ/dt = ∇ · U` at `t₀`, and the material volume
element `dV = J dY` satisfies `d ln dV/dt = ∇ · U` (2.22). -/
theorem deformation_first_order {Fm : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Matrix (Fin 3) (Fin 3) ℝ} {s0 : ℝ} (h0 : Fm s0 = 1)
    (hF : ∀ i j, HasDerivAt (fun s => Fm s i j) ((G * Fm s0) i j) s0) :
    (∀ i j, HasDerivAt (fun s => Fm s i j) (G i j) s0) ∧
      HasDerivAt (fun s => (Fm s).det) G.trace s0 ∧
      HasDerivAt (fun s => Real.log (Fm s).det) G.trace s0 := by
  have hG : ∀ i j, (G * Fm s0) i j = G i j := by
    intro i j
    rw [h0, Matrix.mul_one]
  have hdet : (Fm s0).det = 1 := by rw [h0, Matrix.det_one]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have h := hF i j
    rwa [hG i j] at h
  · have h := hasDerivAt_det hF
    rwa [hdet, mul_one] at h
  · exact hasDerivAt_log_det hF (by rw [hdet]; exact one_pos)

/-- Eq. (2.28) for a uniform deformation: if the particle map is linear, `X⁺ = F Y`, the volume
of the material region is `∫_{V(t)} dx = |det F| ∫_{V(t₀)} dY`, i.e. `J = |det F|`. -/
theorem volume_linear_deformation (M : Matrix (Fin 3) (Fin 3) ℝ) (s : Set Vec) :
    volume (Matrix.toLin' M '' s) = ENNReal.ofReal |M.det| * volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']

/-! ### Ideal fluids -/

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (2.38): the isotropic stress tensor `τᵢⱼ = −Pδᵢⱼ` of an ideal (inviscid) fluid. -/
def idealStress (P : F) (i j : Fin 3) : F := -(P * cst (kd i j))

/-- Eq. (2.38): the divergence of the ideal-fluid stress is `∂τᵢⱼ/∂xᵢ = −∂P/∂xⱼ`, so the
momentum equation (2.31) reduces to Euler's equation. -/
theorem div_idealStress (P : F) (j : Fin 3) :
    ∑ i, K.dx i (idealStress P i j) = -K.dx j P := by
  revert j
  refine fin3_ind ?_ ?_ ?_ <;> (simp only [idealStress]; field_expand; ring)

/-! ### Poisson's equation and Green's functions -/

section Green

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

/-- Eq. (2.44) in weak form: `f` solves `∇²f = S` when `∫ f ∇²φ dx = ∫ S φ dx` for every test
function `φ ∈ T`, where `L` is the Laplacian acting on test functions. -/
def WeakPoisson (T : Set (X → ℝ)) (L : (X → ℝ) → X → ℝ) (f S : X → ℝ) : Prop :=
  ∀ φ ∈ T, ∫ x, f x * L φ x ∂μ = ∫ x, S x * φ x ∂μ

/-- Eqs. (2.45)–(2.46) in weak form: `g(x|y)` solves `∇²g(x|y) = δ(x − y)`, i.e.
`∫ g(x|y) ∇²φ(x) dx = φ(y)` for every test function `φ`; the source representation (2.45) is the
statement that `δ(x − y)` integrates against `S(y)` to give `S(x)`. -/
def IsGreen (T : Set (X → ℝ)) (L : (X → ℝ) → X → ℝ) (g : X → X → ℝ) : Prop :=
  ∀ φ ∈ T, ∀ y, ∫ x, g x y * L φ x ∂μ = φ y

/-- Eqs. (2.45)–(2.46), (2.48): superposing Green's functions solves Poisson's equation: if `g`
is a Green's function, `f(x) = ∫ g(x|y) S(y) dy` satisfies `∇²f = S` (weakly), provided the
double integral may be exchanged. -/
theorem green_superposition (T : Set (X → ℝ)) (L : (X → ℝ) → X → ℝ) (g : X → X → ℝ)
    (S : X → ℝ) (hg : IsGreen μ T L g)
    (hint : ∀ φ ∈ T, Integrable (Function.uncurry fun x y => g x y * S y * L φ x) (μ.prod μ)) :
    WeakPoisson μ T L (fun x => ∫ y, g x y * S y ∂μ) S := by
  intro φ hφ
  calc ∫ x, (∫ y, g x y * S y ∂μ) * L φ x ∂μ
      = ∫ x, ∫ y, g x y * S y * L φ x ∂μ ∂μ := by
        congr 1
        funext x
        rw [← integral_mul_right]
    _ = ∫ y, ∫ x, g x y * S y * L φ x ∂μ ∂μ := integral_integral_swap (hint φ hφ)
    _ = ∫ y, S y * φ y ∂μ := by
        congr 1
        funext y
        rw [← hg φ hφ y, ← integral_mul_left]
        congr 1
        funext x
        ring

end Green

/-- Eq. (2.47): the kernel `g(x|y) = −1/(4π|x − y|)` (that it is a Green's function in the sense
of `IsGreen` is not proved here). -/
def freeGreen (x y : Vec) : ℝ := -1 / (4 * Real.pi * edist3 x y)

/-- Eq. (2.48): the integral `f(x) = ∫ g(x|y) S(y) dy` with the kernel `freeGreen`; by
`green_superposition` it solves Poisson's equation weakly once `IsGreen` holds for
`freeGreen`. -/
def poissonIntegral (S : Vec → ℝ) (x : Vec) : ℝ := ∫ y, freeGreen x y * S y

/-- Eq. (2.48): `f(x) = −(1/4π) ∫ S(y)/|x − y| dy`. -/
theorem poissonIntegral_eq (S : Vec → ℝ) (x : Vec) :
    poissonIntegral S x = -(1 / (4 * Real.pi)) * ∫ y, S y / edist3 x y := by
  rw [poissonIntegral, ← integral_mul_left]
  congr 1
  funext y
  simp only [freeGreen]
  ring

/-- Eq. (2.49): with the source of the pressure Poisson equation (2.42),
`S = −ρ (∂Uᵢ/∂xⱼ)(∂Uⱼ/∂xᵢ) ≡ −ρQ`, the integral (2.48) is
`p(x) = (ρ/4π) ∫ Q(y)/|x − y| dy`, the integral term of (2.49) (the harmonic part `p⁽ʰ⁾` is zero
in free space). As for `poissonIntegral`, that this integral solves the Poisson equation is not
proved here. -/
theorem pressure_poisson_solution (ρ : ℝ) (Q : Vec → ℝ) (x : Vec) :
    poissonIntegral (fun y => -(ρ * Q y)) x = ρ / (4 * Real.pi) * ∫ y, Q y / edist3 x y := by
  rw [poissonIntegral_eq]
  have e : (fun y => -(ρ * Q y) / edist3 x y) = fun y => (-ρ) * (Q y / edist3 x y) := by
    funext y
    ring
  rw [e, integral_mul_left]
  ring

/-- Eq. (2.50) (Exercise 2.6): away from the origin `∇²|x|⁻¹ = 0`. Here `x` are coordinate
fields (`∂xⱼ/∂xᵢ = δᵢⱼ`) and `g = |x|⁻¹` is characterized by `g²(xⱼxⱼ) = 1`; then
`∂g/∂xᵢ = −g³xᵢ` and `∇²g = 3g³(g²xⱼxⱼ − 1) = 0`. -/
theorem lap_inv_radius (x : Fin 3 → F) (hx : ∀ i j, K.dx i (x j) = cst (kd i j)) (g : F)
    (hg : g * g * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) = 1) : K.lap g = 0 := by
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  have hd : ∀ i, K.dx i g = -(g * g * g * x i) := by
    refine fin3_ind ?_ ?_ ?_
    · have h1 := congrArg (K.dx 0) hg
      field_expand at h1
      simp only [hx, pope_idx, cst_one, cst_zero] at h1
      linear_combination (-(K.dx 0 g)) * hg + cst (1 / 2) * g * h1
        - (g * g * g * x 0 + g * g * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * K.dx 0 g) * hh
    · have h1 := congrArg (K.dx 1) hg
      field_expand at h1
      simp only [hx, pope_idx, cst_one, cst_zero] at h1
      linear_combination (-(K.dx 1 g)) * hg + cst (1 / 2) * g * h1
        - (g * g * g * x 1 + g * g * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * K.dx 1 g) * hh
    · have h1 := congrArg (K.dx 2) hg
      field_expand at h1
      simp only [hx, pope_idx, cst_one, cst_zero] at h1
      linear_combination (-(K.dx 2 g)) * hg + cst (1 / 2) * g * h1
        - (g * g * g * x 2 + g * g * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * K.dx 2 g) * hh
  simp only [FieldCalculus.lap, Fin.sum_univ_three, hd]
  field_expand
  simp only [hd, hx, pope_idx, cst_one, cst_zero]
  linear_combination (3 * g * g * g) * hg

/-! ### Bernoulli's theorem -/

/-- Eq. (2.67): the Bernoulli integral (head) `H ≡ ½U · U + p/ρ`. -/
def head (ρ : ℝ) (U : Fin 3 → F) (p : F) : F := cst (1 / 2) * ∑ i, U i * U i + cst ρ⁻¹ * p

/-- Eqs. (2.66)–(2.67): in a steady inviscid constant-density flow Lamb's form of the momentum
equation gives `∇H = U × ω`. -/
theorem bernoulli_grad {ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsEuler ρ U p)
    (hs : ∀ j, K.dt (U j) = 0) (i : Fin 3) :
    K.dx i (head ρ U p) = crossF U (K.curl U) i := by
  have h' : K.IsNS 0 ρ U p := h
  have e := lamb_form K h' i
  rw [hs i, cst_zero, zero_mul] at e
  simp only [head]
  linear_combination e

/-- Bernoulli's theorem (a), Eq. (2.67): in steady inviscid flow `H` is constant along
streamlines, `U · ∇H = 0`. -/
theorem bernoulli_streamline {ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsEuler ρ U p)
    (hs : ∀ j, K.dt (U j) = 0) : K.adv U (head ρ U p) = 0 := by
  simp only [FieldCalculus.adv, bernoulli_grad K h hs, crossF, Fin.sum_univ_three, pope_idx,
    cst_one, cst_zero, cst_neg]
  ring

/-- Bernoulli's theorem (b), Eq. (2.67): `H` is constant along vortex lines, `ω · ∇H = 0`. -/
theorem bernoulli_vortexline {ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsEuler ρ U p)
    (hs : ∀ j, K.dt (U j) = 0) : ∑ i, K.curl U i * K.dx i (head ρ U p) = 0 := by
  simp only [bernoulli_grad K h hs, crossF, Fin.sum_univ_three, pope_idx, cst_one, cst_zero,
    cst_neg]
  ring

/-- Bernoulli's theorem (c), Eq. (2.67): in steady inviscid irrotational flow `H` is uniform. -/
theorem bernoulli_irrotational {ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsEuler ρ U p)
    (hs : ∀ j, K.dt (U j) = 0) (hω : ∀ k, K.curl U k = 0) (i : Fin 3) :
    K.dx i (head ρ U p) = 0 := by
  rw [bernoulli_grad K h hs i]
  simp only [crossF, hω, mul_zero, Finset.sum_const_zero]

/-! ### Galilean transformation -/

/-- Eq. (2.89): the coordinates `x̄ = x − Vt`, `t̄ = t` of a frame moving with constant
velocity `V`. -/
def galileanPosition (V : Vec) (z : Vec × ℝ) : Vec × ℝ := (z.1 - z.2 • V, z.2)

/-- Eq. (2.89): the point `x = x̄ + Vt̄` has moving-frame coordinates `(x̄, t̄)`. -/
theorem galileanPosition_inv (V xb : Vec) (t : ℝ) :
    galileanPosition V (xb + t • V, t) = (xb, t) := by
  simp [galileanPosition]

/-- Eq. (2.90): the velocity in the moving frame, `Ū(x̄, t̄) = U(x, t) − V` with
`x = x̄ + Vt̄`. -/
def galileanVelocity (U : Vec × ℝ → Vec) (V : Vec) (z : Vec × ℝ) : Vec :=
  U (z.1 + z.2 • V, z.2) - V

/-- Eqs. (2.89)–(2.90): at fixed `x̄`, the time derivative of a field in the moving frame is
`∂/∂t̄ = ∂/∂t + Vᵢ ∂/∂xᵢ`; this is the operator `galDt` of the Galilean-invariance theorems. -/
theorem galilean_time_derivative {f : Vec × ℝ → ℝ} {xb V : Vec} {t : ℝ}
    (hf : DifferentiableAt ℝ f (xb + t • V, t)) :
    HasDerivAt (fun s => f (xb + s • V, s))
      (dT f (xb + t • V, t) + ∑ i, V i * dX f i (xb + t • V, t)) t := by
  have hX : HasDerivAt (fun s : ℝ => xb + s • V) V t := by
    simpa using ((hasDerivAt_id' t).smul_const V).const_add xb
  exact hasDerivAt_along_path hf hX

/-! ### Two-dimensional flow in a rotating frame -/

/-- Eq. (2.107) (Exercise 2.17): `Ω*ᵢ ≡ εᵢⱼₖ (∂Ūₗ/∂x̄ⱼ) Ω̃ₗₖ`, which up to the factor `−2` is
the penultimate (Coriolis) term of Pope's vorticity equation in a rotating frame
(`rotating_vorticity_eq`), for velocity gradient `Aₗⱼ = ∂Ūₗ/∂x̄ⱼ` and frame rotation tensor
`W = Ω̃`. -/
def omegaStar (A W : Ten) (i : Fin 3) : ℝ := ∑ j, ∑ k, ∑ l, eps i j k * A l j * W l k

/-- Eq. (2.108): for two-dimensional flow in the `x₁–x₂` plane (no third row or column of the
velocity gradient) and frame rotation in that plane (`Ω̃₁₂ = −Ω̃₂₁` the only nonzero entries),
`Ω*₁ = Ω*₂ = 0` and `Ω*₃ = Ω̃₁₂(∂Ū₁/∂x̄₁ + ∂Ū₂/∂x̄₂)`. -/
theorem omegaStar_planar (A W : Ten) (hA : ∀ i, A i 2 = 0 ∧ A 2 i = 0)
    (hW : W 0 0 = 0 ∧ W 1 1 = 0 ∧ W 2 2 = 0 ∧ W 0 2 = 0 ∧ W 2 0 = 0 ∧ W 1 2 = 0 ∧
      W 2 1 = 0 ∧ W 1 0 = -W 0 1) :
    omegaStar A W 0 = 0 ∧ omegaStar A W 1 = 0 ∧
      omegaStar A W 2 = W 0 1 * (A 0 0 + A 1 1) := by
  obtain ⟨w00, w11, w22, w02, w20, w12, w21, w10⟩ := hW
  obtain ⟨a02, a20⟩ := hA 0
  obtain ⟨a12, a21⟩ := hA 1
  have a22 := (hA 2).1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [omegaStar, Fin.sum_univ_three, pope_idx, w00, w11, w22, w02, w20, w12, w21, w10,
      a02, a20, a12, a21, a22]
  all_goals ring

/-- Eq. (2.108) and Exercise 2.17: by continuity (`∂Ū₁/∂x̄₁ + ∂Ū₂/∂x̄₂ = 0`) `Ω*`, and with it
the Coriolis term `−2Ω*ᵢ`, vanishes, so planar flow is unaffected by steady rotation of the
frame. -/
theorem omegaStar_planar_zero (A W : Ten) (hA : ∀ i, A i 2 = 0 ∧ A 2 i = 0)
    (hW : W 0 0 = 0 ∧ W 1 1 = 0 ∧ W 2 2 = 0 ∧ W 0 2 = 0 ∧ W 2 0 = 0 ∧ W 1 2 = 0 ∧
      W 2 1 = 0 ∧ W 1 0 = -W 0 1) (hc : A 0 0 + A 1 1 = 0) (i : Fin 3) :
    omegaStar A W i = 0 := by
  obtain ⟨h0, h1, h2⟩ := omegaStar_planar A W hA hW
  revert i
  refine fin3_ind h0 h1 ?_
  rw [h2, hc, mul_zero]

end PopeTF.Ch02
