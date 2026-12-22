import PopeTF.Ch05.FreeShear

/-!
# Polar-cylindrical coordinates and the round jet (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The continuity and Navier–Stokes equations in polar-cylindrical coordinates `(x, r, θ)`, stated
in an abstract calculus of derivations with the radial coordinate `r` and its inverse; the
Reynolds equations of non-swirling, statistically axisymmetric flow, derived by averaging; and
the mean pressure, the axial-stress gradient, the flow rates and the stream function of the
round jet.

## Main results

* `CylCalculus` — derivations `∂/∂t`, `∂/∂x`, `∂/∂r`, `∂/∂θ` and the radial coordinate `r`.
* `CylCalculus.div`, `CylCalculus.lap`, `CylCalculus.matD`, `CylCalculus.IsNS` — the continuity
  and Navier–Stokes equations in polar-cylindrical coordinates, Eqs. (5.40)–(5.44).
* `CylAvg`, `axisym_reynolds` — a Reynolds average for the cylindrical calculus, and the
  Reynolds equations of non-swirling, statistically axisymmetric flow, derived by averaging
  (5.40)–(5.42), Exercise 5.9, Eqs. (5.45)–(5.48).
* `axisym_pressure`, `axialStressGradient` — the mean pressure in the axisymmetric boundary
  layer and the axial-stress-gradient term neglected in the boundary-layer momentum equation,
  Eqs. (5.59)–(5.60).
* `radial_moment_scaling`, `roundJet_momentum_flow`, `roundJet_mass_flow`,
  `roundJet_energy_flow` — the momentum, mass and mean-flow kinetic-energy flow rates of the
  self-similar round jet, Eqs. (5.67)–(5.69).
* `IsSelfSimilarShear` — a self-similar shear-stress profile
  `⟨uv⟩ = U(x)² ḡ((y − ȳ(x))/δ(x))` (with `ȳ = 0` except for the mixing layer),
  Eqs. (5.70), (5.182), (5.216), (5.246).
* `axi_uniform_viscosity` — the axisymmetric boundary-layer momentum equation with a uniform
  turbulent viscosity, Eq. (5.81).
* `roundJet_streamfunction` — the Stokes stream function `ψ = x²U₀(x) ∫₀^η η′ f(η′) dη′`,
  Eq. (5.88).
-/

noncomputable section

namespace PopeTF.Ch05

open MeasureTheory Set Filter Topology Real

/-- A calculus for fields in polar-cylindrical coordinates `(x, r, θ)`: derivations `∂/∂t`,
`∂/∂x`, `∂/∂r`, `∂/∂θ` on an `ℝ`-algebra `F`, with the radial coordinate `r ∈ F` and its inverse
`1/r` (away from the axis): `∂r/∂r = 1`, and the other derivatives of `r` vanish. -/
structure CylCalculus (F : Type*) [CommRing F] [Algebra ℝ F] where
  /-- `∂/∂t`. -/
  dt : Derivation ℝ F F
  /-- `∂/∂x` (axial). -/
  ddx : Derivation ℝ F F
  /-- `∂/∂r` (radial). -/
  ddr : Derivation ℝ F F
  /-- `∂/∂θ` (circumferential). -/
  ddθ : Derivation ℝ F F
  /-- The radial coordinate. -/
  r : F
  /-- Its inverse `1/r`. -/
  rinv : F
  r_rinv : r * rinv = 1
  dt_r : dt r = 0
  ddx_r : ddx r = 0
  ddr_r : ddr r = 1
  ddθ_r : ddθ r = 0

namespace CylCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (C : CylCalculus F)

/-- Eq. (5.40): the divergence `∂U/∂x + (1/r) ∂(rV)/∂r + (1/r) ∂W/∂θ` of the velocity with
axial, radial, and circumferential components `U`, `V`, `W`. -/
def div (U V W : F) : F := C.ddx U + C.rinv * C.ddr (C.r * V) + C.rinv * C.ddθ W

/-- Eq. (5.44): the Laplacian `∇²f = ∂²f/∂x² + (1/r) ∂(r ∂f/∂r)/∂r + (1/r²) ∂²f/∂θ²`. -/
def lap (f : F) : F :=
  C.ddx (C.ddx f) + C.rinv * C.ddr (C.r * C.ddr f) + C.rinv * (C.rinv * C.ddθ (C.ddθ f))

/-- The material derivative `∂f/∂t + U ∂f/∂x + V ∂f/∂r + (W/r) ∂f/∂θ` (the left-hand side of
Eq. (5.41)). -/
def matD (U V W f : F) : F := C.dt f + U * C.ddx f + V * C.ddr f + W * (C.rinv * C.ddθ f)

/-- Eq. (5.48): the mean substantial derivative of non-swirling axisymmetric flow,
`D̄/D̄t = ∂/∂t + ⟨U⟩ ∂/∂x + ⟨V⟩ ∂/∂r`. -/
def meanMatD (Ub Vb f : F) : F := C.dt f + Ub * C.ddx f + Vb * C.ddr f

/-- Eqs. (5.40)–(5.44): the continuity equation and the Navier–Stokes equations in
polar-cylindrical coordinates:
`DU/Dt = −(1/ρ) ∂p/∂x + ν∇²U` (5.41),
`DV/Dt − W²/r = −(1/ρ) ∂p/∂r + ν(∇²V − V/r² − (2/r²) ∂W/∂θ)` (5.42),
`DW/Dt + VW/r = −(1/(rρ)) ∂p/∂θ + ν(∇²W + (2/r²) ∂V/∂θ − W/r²)` (5.43). -/
structure IsNS (ν ρ : ℝ) (U V W p : F) : Prop where
  cont : C.div U V W = 0
  momx : C.matD U V W U = -(cst ρ⁻¹ * C.ddx p) + cst ν * C.lap U
  momr : C.matD U V W V - C.rinv * (W * W)
    = -(cst ρ⁻¹ * C.ddr p) + cst ν * (C.lap V - C.rinv * (C.rinv * V)
      - C.rinv * (C.rinv * (2 * C.ddθ W)))
  momθ : C.matD U V W W + C.rinv * (V * W)
    = -(cst ρ⁻¹ * (C.rinv * C.ddθ p)) + cst ν * (C.lap W + C.rinv * (C.rinv * (2 * C.ddθ V))
      - C.rinv * (C.rinv * W))

/-- Eq. (5.44): the radial part of the Laplacian, `(1/r) ∂(r ∂f/∂r)/∂r = ∂²f/∂r² + (1/r) ∂f/∂r`. -/
theorem radial_lap (f : F) :
    C.rinv * C.ddr (C.r * C.ddr f) = C.ddr (C.ddr f) + C.rinv * C.ddr f := by
  simp only [Derivation.leibniz, C.ddr_r, smul_eq_mul, mul_one]
  linear_combination C.ddr (C.ddr f) * C.r_rinv

/-- Eq. (5.40): the radial part of the divergence, `(1/r) ∂(rV)/∂r = ∂V/∂r + V/r`. -/
theorem radial_div (V : F) : C.rinv * C.ddr (C.r * V) = C.ddr V + C.rinv * V := by
  simp only [Derivation.leibniz, C.ddr_r, smul_eq_mul, mul_one]
  linear_combination C.ddr V * C.r_rinv

/-- The convective terms of the axial momentum equation (5.41) in conservative form:
`U ∂U/∂x + V ∂U/∂r + (W/r) ∂U/∂θ = ∂(UU)/∂x + (1/r) ∂(rUV)/∂r + (1/r) ∂(UW)/∂θ − U ∇ · U`. -/
theorem conservative_x (U V W : F) :
    U * C.ddx U + V * C.ddr U + W * (C.rinv * C.ddθ U)
      = C.ddx (U * U) + C.rinv * C.ddr (C.r * (U * V)) + C.rinv * C.ddθ (U * W)
        - U * C.div U V W := by
  simp only [CylCalculus.div, Derivation.leibniz, smul_eq_mul, map_add, C.ddr_r, mul_one]
  linear_combination -(V * C.ddr U) * C.r_rinv

/-- The convective terms of the radial momentum equation (5.42) in conservative form:
`U ∂V/∂x + V ∂V/∂r + (W/r) ∂V/∂θ = ∂(UV)/∂x + (1/r) ∂(rVV)/∂r + (1/r) ∂(VW)/∂θ − V ∇ · U`. -/
theorem conservative_r (U V W : F) :
    U * C.ddx V + V * C.ddr V + W * (C.rinv * C.ddθ V)
      = C.ddx (U * V) + C.rinv * C.ddr (C.r * (V * V)) + C.rinv * C.ddθ (V * W)
        - V * C.div U V W := by
  simp only [CylCalculus.div, Derivation.leibniz, smul_eq_mul, map_add, C.ddr_r, mul_one]
  linear_combination -(V * C.ddr V) * C.r_rinv

end CylCalculus

/-- A Reynolds average for a cylindrical calculus: linear, `⟨1⟩ = 1`, `⟨⟨f⟩g⟩ = ⟨f⟩⟨g⟩`,
commuting with the four derivatives, and with the coordinate `r` deterministic. -/
structure CylAvg {F : Type*} [CommRing F] [Algebra ℝ F] (C : CylCalculus F) where
  /-- The mean `⟨f⟩`. -/
  avg : F →ₗ[ℝ] F
  avg_one : avg 1 = 1
  avg_mul_avg : ∀ f g, avg (avg f * g) = avg f * avg g
  avg_dt : ∀ f, avg (C.dt f) = C.dt (avg f)
  avg_ddx : ∀ f, avg (C.ddx f) = C.ddx (avg f)
  avg_ddr : ∀ f, avg (C.ddr f) = C.ddr (avg f)
  avg_ddθ : ∀ f, avg (C.ddθ f) = C.ddθ (avg f)
  avg_r : avg C.r = C.r

namespace CylAvg

variable {F : Type*} [CommRing F] [Algebra ℝ F] {C : CylCalculus F} (A : CylAvg C)

/-- The fluctuation `f′ = f − ⟨f⟩`. -/
def fl (f : F) : F := f - A.avg f

theorem avg_avg (f : F) : A.avg (A.avg f) = A.avg f := by
  have h := A.avg_mul_avg f 1
  rwa [mul_one, A.avg_one, mul_one] at h

/-- `⟨fg⟩ = ⟨f⟩⟨g⟩ + ⟨f′g′⟩`. -/
theorem avg_mul (f g : F) : A.avg (f * g) = A.avg f * A.avg g + A.avg (A.fl f * A.fl g) := by
  have h1 : A.avg (A.fl f * A.fl g) = A.avg (f * g) - A.avg (A.avg g * f) - A.avg (A.avg f * g)
      + A.avg (A.avg f * A.avg g) := by
    rw [show A.fl f * A.fl g = f * g - A.avg g * f - A.avg f * g + A.avg f * A.avg g by
      simp only [fl]; ring]
    simp only [map_add, map_sub]
  have e1 := A.avg_mul_avg g f
  have e2 := A.avg_mul_avg f g
  have e3 := A.avg_mul_avg f (A.avg g)
  have e4 := A.avg_avg g
  rw [h1]
  linear_combination e1 + e2 - e3 - A.avg f * e4

theorem avg_cst_mul (c : ℝ) (f : F) : A.avg (cst c * f) = cst c * A.avg f := by
  rw [show (cst c : F) * f = c • f from (Algebra.smul_def c f).symm, _root_.map_smul,
    Algebra.smul_def]

theorem avg_two_mul (f : F) : A.avg (2 * f) = 2 * A.avg f := by
  have e : (2 : F) * f = f + f := two_mul f
  rw [e, map_add, two_mul]

/-- The coordinate `r` is a deterministic factor. -/
theorem avg_r_mul (f : F) : A.avg (C.r * f) = C.r * A.avg f := by
  have h := A.avg_mul_avg C.r f
  rwa [A.avg_r] at h

/-- `1/r` is deterministic. -/
theorem avg_rinv : A.avg C.rinv = C.rinv := by
  have h1 : A.avg (C.r * C.rinv) = 1 := by rw [C.r_rinv, A.avg_one]
  rw [A.avg_r_mul] at h1
  linear_combination C.rinv * h1 - A.avg C.rinv * C.r_rinv

theorem avg_rinv_mul (f : F) : A.avg (C.rinv * f) = C.rinv * A.avg f := by
  have h := A.avg_mul_avg C.rinv f
  rwa [A.avg_rinv] at h

/-- The mean of the Laplacian (5.44) is the Laplacian of the mean. -/
theorem avg_lap (f : F) : A.avg (C.lap f) = C.lap (A.avg f) := by
  simp only [CylCalculus.lap, map_add, A.avg_ddx, A.avg_rinv_mul, A.avg_ddr, A.avg_r_mul,
    A.avg_ddθ]

end CylAvg

section Axisymmetric

variable {F : Type*} [CommRing F] [Algebra ℝ F] (C : CylCalculus F) (A : CylAvg C)

/-- Exercise 5.9, Eqs. (5.45)–(5.48): for non-swirling, statistically axisymmetric flow
(`⟨W⟩ = 0`, and every mean independent of `θ`), averaging the continuity and Navier–Stokes
equations (5.40)–(5.42) gives the Reynolds equations
`∂⟨U⟩/∂x + (1/r) ∂(r⟨V⟩)/∂r = 0` (5.45),
`D̄⟨U⟩/D̄t = −(1/ρ) ∂⟨p⟩/∂x − ∂⟨u²⟩/∂x − (1/r) ∂(r⟨uv⟩)/∂r + ν∇²⟨U⟩` (5.46), and
`D̄⟨V⟩/D̄t = −(1/ρ) ∂⟨p⟩/∂r − ∂⟨uv⟩/∂x − (1/r) ∂(r⟨v²⟩)/∂r + ⟨w²⟩/r + ν(∇²⟨V⟩ − ⟨V⟩/r²)`
(5.47), with `D̄/D̄t = ∂/∂t + ⟨U⟩ ∂/∂x + ⟨V⟩ ∂/∂r` (5.48). -/
theorem axisym_reynolds {ν ρ : ℝ} {U V W p : F} (h : C.IsNS ν ρ U V W p)
    (hW : A.avg W = 0) (hθ : ∀ f, C.ddθ (A.avg f) = 0) :
    C.ddx (A.avg U) + C.rinv * C.ddr (C.r * A.avg V) = 0 ∧
    C.meanMatD (A.avg U) (A.avg V) (A.avg U)
      = -(cst ρ⁻¹ * C.ddx (A.avg p)) - C.ddx (A.avg (A.fl U * A.fl U))
        - C.rinv * C.ddr (C.r * A.avg (A.fl U * A.fl V)) + cst ν * C.lap (A.avg U) ∧
    C.meanMatD (A.avg U) (A.avg V) (A.avg V)
      = -(cst ρ⁻¹ * C.ddr (A.avg p)) - C.ddx (A.avg (A.fl U * A.fl V))
        - C.rinv * C.ddr (C.r * A.avg (A.fl V * A.fl V)) + C.rinv * A.avg (A.fl W * A.fl W)
        + cst ν * (C.lap (A.avg V) - C.rinv * (C.rinv * A.avg V)) := by
  have hc : C.ddx (A.avg U) + C.rinv * C.ddr (C.r * A.avg V) = 0 := by
    have e := congrArg A.avg h.cont
    simp only [CylCalculus.div, map_add, map_zero, A.avg_ddx, A.avg_rinv_mul, A.avg_ddr,
      A.avg_r_mul, A.avg_ddθ, hθ, mul_zero, add_zero] at e
    exact e
  have consx := C.conservative_x U V W
  have consr := C.conservative_r U V W
  rw [h.cont, mul_zero, sub_zero] at consx consr
  have hx : C.dt U + C.ddx (U * U) + C.rinv * C.ddr (C.r * (U * V)) + C.rinv * C.ddθ (U * W)
      = -(cst ρ⁻¹ * C.ddx p) + cst ν * C.lap U := by
    have m := h.momx
    simp only [CylCalculus.matD] at m
    linear_combination m - consx
  have hr : C.dt V + C.ddx (U * V) + C.rinv * C.ddr (C.r * (V * V)) + C.rinv * C.ddθ (V * W)
        - C.rinv * (W * W)
      = -(cst ρ⁻¹ * C.ddr p) + cst ν * (C.lap V - C.rinv * (C.rinv * V)
        - C.rinv * (C.rinv * (2 * C.ddθ W))) := by
    have m := h.momr
    simp only [CylCalculus.matD] at m
    linear_combination m - consr
  have ax := congrArg A.avg hx
  have ar := congrArg A.avg hr
  simp only [map_add, map_sub, map_neg, A.avg_dt, A.avg_ddx, A.avg_rinv_mul, A.avg_ddr,
    A.avg_r_mul, A.avg_ddθ, hθ, mul_zero, add_zero, sub_zero, A.avg_cst_mul, A.avg_lap,
    A.avg_two_mul] at ax ar
  rw [A.avg_mul U U, A.avg_mul U V] at ax
  rw [A.avg_mul U V, A.avg_mul V V, A.avg_mul W W, hW] at ar
  refine ⟨hc, ?_, ?_⟩
  · simp only [CylCalculus.meanMatD, Derivation.leibniz, smul_eq_mul, map_add, C.ddr_r,
      mul_one] at ax hc ⊢
    linear_combination ax - A.avg U * hc - A.avg V * C.ddr (A.avg U) * C.r_rinv
  · simp only [CylCalculus.meanMatD, Derivation.leibniz, smul_eq_mul, map_add, C.ddr_r,
      mul_one] at ar hc ⊢
    linear_combination ar - A.avg V * hc - A.avg V * C.ddr (A.avg V) * C.r_rinv

end Axisymmetric

/-! ### Mean pressure and axial-stress gradient in the axisymmetric boundary layer -/

/-- Eq. (5.59): in the axisymmetric boundary layer the radial momentum equation reduces to
`(1/ρ) ∂p/∂r + ∂⟨v²⟩/∂r + (⟨v²⟩ − ⟨w²⟩)/r = 0`; integrating from `r` to `∞` (where
`p/ρ + ⟨v²⟩ → p₀/ρ`) gives `p/ρ = p₀/ρ − ⟨v²⟩ + ∫_r^∞ (⟨v²⟩ − ⟨w²⟩)/r′ dr′`. -/
theorem axisym_pressure {ρ p0 r : ℝ} {p vv ww p' vv' : ℝ → ℝ}
    (hp : ∀ s ∈ Ioi r, HasDerivAt p (p' s) s) (hv : ∀ s ∈ Ioi r, HasDerivAt vv (vv' s) s)
    (hcont : ContinuousWithinAt (fun s => p s / ρ + vv s) (Ici r) r)
    (hmom : ∀ s ∈ Ioi r, p' s / ρ + vv' s + (vv s - ww s) / s = 0)
    (hint : IntegrableOn (fun s => (vv s - ww s) / s) (Ioi r))
    (hlim : Tendsto (fun s => p s / ρ + vv s) atTop (𝓝 (p0 / ρ))) :
    p r / ρ = p0 / ρ - vv r + ∫ s in Ioi r, (vv s - ww s) / s := by
  have hd : ∀ s ∈ Ioi r, HasDerivAt (fun s => -(p s / ρ + vv s)) ((vv s - ww s) / s) s := by
    intro s hs
    have h1 := (((hp s hs).div_const ρ).add (hv s hs)).neg
    convert h1 using 1
    linarith [hmom s hs]
  have hI : ∫ s in Ioi r, (vv s - ww s) / s = -(p0 / ρ) - -(p r / ρ + vv r) :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont.neg hd hint hlim.neg
  linarith

/-- Eq. (5.60): the axial-stress-gradient term neglected in the boundary-layer momentum equation
(5.58), `−∂/∂x (⟨u²⟩ − ⟨v²⟩ + ∫_r^∞ (⟨v²⟩ − ⟨w²⟩)/r′ dr′)`. -/
def axialStressGradient (uu vv ww : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ :=
  -deriv (fun x => uu x r - vv x r + ∫ s in Ioi r, (vv x s - ww x s) / s) x

/-! ### Flow rates of the self-similar round jet -/

/-- The change of variables `r = r½ ξ` in a radial moment:
`∫₀^∞ r g(r/r½) dr = r½² ∫₀^∞ ξ g(ξ) dξ`. -/
theorem radial_moment_scaling (g : ℝ → ℝ) {r12 : ℝ} (hr : 0 < r12) :
    ∫ r in Ioi (0 : ℝ), r * g (r / r12) = r12 ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * g ξ := by
  have hr' : r12 ≠ 0 := hr.ne'
  have e : (fun r : ℝ => r * g (r / r12)) = fun r => r12 * (r12⁻¹ * r * g (r12⁻¹ * r)) := by
    funext r
    have h1 : r12 * (r12⁻¹ * r) = r := by rw [← mul_assoc, mul_inv_cancel₀ hr', one_mul]
    rw [div_eq_inv_mul, ← mul_assoc, h1]
  have h : ∫ x in Ioi (0 : ℝ), (fun ξ => ξ * g ξ) (r12⁻¹ * x)
      = r12⁻¹⁻¹ • ∫ x in Ioi (r12⁻¹ * 0), (fun ξ => ξ * g ξ) x :=
    integral_comp_mul_left_Ioi (fun ξ => ξ * g ξ) 0 (inv_pos.mpr hr)
  simp only [mul_zero, smul_eq_mul, inv_inv] at h
  rw [e, integral_mul_left, h]
  ring

/-- Eq. (5.67): with the self-similar profile `⟨U⟩ = U₀ f̄(r/r½)` (5.65), the momentum flow
rate `∫₀^∞ 2πrρ⟨U⟩² dr` of the round jet is `2πρ(r½U₀)² ∫₀^∞ ξ f̄(ξ)² dξ`. -/
theorem roundJet_momentum_flow (ρ U0 : ℝ) (f : ℝ → ℝ) {r12 : ℝ} (hr : 0 < r12) :
    ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (U0 * f (r / r12)) ^ 2
      = 2 * π * ρ * (r12 * U0) ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 2 := by
  have h : ∫ r in Ioi (0 : ℝ), r * f (r / r12) ^ 2 = r12 ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 2 :=
    radial_moment_scaling (fun ξ => f ξ ^ 2) hr
  calc ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (U0 * f (r / r12)) ^ 2
      = ∫ r in Ioi (0 : ℝ), 2 * π * ρ * U0 ^ 2 * (r * f (r / r12) ^ 2) := by
        congr 1
        funext r
        ring
    _ = 2 * π * ρ * U0 ^ 2 * ∫ r in Ioi (0 : ℝ), r * f (r / r12) ^ 2 := integral_mul_left _ _
    _ = 2 * π * ρ * (r12 * U0) ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 2 := by
        rw [h]
        ring

/-- Eq. (5.68): the mass flow rate of the self-similar round jet,
`ṁ = ∫₀^∞ 2πrρ⟨U⟩ dr = 2πρr½(r½U₀) ∫₀^∞ ξ f̄(ξ) dξ`. -/
theorem roundJet_mass_flow (ρ U0 : ℝ) (f : ℝ → ℝ) {r12 : ℝ} (hr : 0 < r12) :
    ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (U0 * f (r / r12))
      = 2 * π * ρ * r12 * (r12 * U0) * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ := by
  have h : ∫ r in Ioi (0 : ℝ), r * f (r / r12) = r12 ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ :=
    radial_moment_scaling f hr
  calc ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (U0 * f (r / r12))
      = ∫ r in Ioi (0 : ℝ), 2 * π * ρ * U0 * (r * f (r / r12)) := by
        congr 1
        funext r
        ring
    _ = 2 * π * ρ * U0 * ∫ r in Ioi (0 : ℝ), r * f (r / r12) := integral_mul_left _ _
    _ = 2 * π * ρ * r12 * (r12 * U0) * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ := by
        rw [h]
        ring

/-- Eq. (5.69): the flow rate of mean-flow kinetic energy of the self-similar round jet,
`Ė = ∫₀^∞ 2πrρ ½⟨U⟩³ dr = (πρ/r½)(r½U₀)³ ∫₀^∞ ξ f̄(ξ)³ dξ`. -/
theorem roundJet_energy_flow (ρ U0 : ℝ) (f : ℝ → ℝ) {r12 : ℝ} (hr : 0 < r12) :
    ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (1 / 2) * (U0 * f (r / r12)) ^ 3
      = π * ρ / r12 * (r12 * U0) ^ 3 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 3 := by
  have hr' : r12 ≠ 0 := hr.ne'
  have h : ∫ r in Ioi (0 : ℝ), r * f (r / r12) ^ 3 = r12 ^ 2 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 3 :=
    radial_moment_scaling (fun ξ => f ξ ^ 3) hr
  calc ∫ r in Ioi (0 : ℝ), 2 * π * r * ρ * (1 / 2) * (U0 * f (r / r12)) ^ 3
      = ∫ r in Ioi (0 : ℝ), π * ρ * U0 ^ 3 * (r * f (r / r12) ^ 3) := by
        congr 1
        funext r
        ring
    _ = π * ρ * U0 ^ 3 * ∫ r in Ioi (0 : ℝ), r * f (r / r12) ^ 3 := integral_mul_left _ _
    _ = π * ρ / r12 * (r12 * U0) ^ 3 * ∫ ξ in Ioi (0 : ℝ), ξ * f ξ ^ 3 := by
        rw [h]
        field_simp
        ring

/-- Eqs. (5.70), (5.182), (5.216), and (5.246): a self-similar shear-stress profile,
`⟨uv⟩(x, y) = U(x)² ḡ((y − ȳ(x))/δ(x))`, i.e. `ḡ(ξ) ≡ ⟨uv⟩/U²` with `ξ = (y − ȳ)/δ`: `ȳ = 0`,
`U = U₀` and `δ = r½` (round jet) or `δ = y½` (plane jet); `ȳ = 0`, `U = U_s` and `δ = y½`
(plane wake); `U = U_s` with `ȳ(x)` and `δ(x)` the reference position and the thickness of the
layer (mixing layer, whose similarity variable is `ξ = (y − ȳ(x))/δ(x)`). -/
def IsSelfSimilarShear (uv : ℝ → ℝ → ℝ) (Us yb δ g : ℝ → ℝ) : Prop :=
  ∀ x y, uv x y = Us x ^ 2 * g ((y - yb x) / δ x)

/-- Eq. (5.81): with a uniform turbulent viscosity `⟨uv⟩ = −νT ∂⟨U⟩/∂r` (5.79), the axisymmetric
boundary-layer momentum equation (5.58) becomes
`U ∂U/∂x + V ∂U/∂r = (νT/r) ∂(r ∂U/∂r)/∂r`. -/
theorem axi_uniform_viscosity {F : Type*} [CommRing F] [Algebra ℝ F] (Ax : AxiCalculus F)
    {U V uv : F} (νT : ℝ) (h : IsAxiShearLayer Ax U V uv) (huv : uv = -(cst νT * Ax.ddr U)) :
    U * Ax.ddx U + V * Ax.ddr U = cst νT * (Ax.rinv * Ax.ddr (Ax.r * Ax.ddr U)) := by
  have hm := h.mom
  rw [huv] at hm
  rw [hm]
  have e : Ax.ddr (Ax.r * -(cst νT * Ax.ddr U)) = -(cst νT * Ax.ddr (Ax.r * Ax.ddr U)) := by
    rw [show Ax.r * -(cst νT * Ax.ddr U) = -(νT • (Ax.r * Ax.ddr U)) by
      rw [Algebra.smul_def]; ring, map_neg, Derivation.map_smul, Algebra.smul_def]
  rw [e]
  ring

/-- Eq. (5.88): with `⟨U⟩ = U₀(x) f(r/x)` (`η = r/x`), the Stokes stream function is
`ψ = ∫₀^r r′⟨U⟩ dr′ = x²U₀(x) ∫₀^η η′ f(η′) dη′`. -/
theorem roundJet_streamfunction (U0 x r : ℝ) (f : ℝ → ℝ) (hx : x ≠ 0) :
    ∫ s in (0 : ℝ)..r, s * (U0 * f (s / x)) = x ^ 2 * U0 * ∫ η in (0 : ℝ)..(r / x), η * f η := by
  have h : ∫ s in (0 : ℝ)..r, (fun η => η * f η) (s / x)
      = x • ∫ η in (0 : ℝ) / x..r / x, (fun η => η * f η) η :=
    intervalIntegral.integral_comp_div (fun η => η * f η) hx
  simp only [zero_div, smul_eq_mul] at h
  calc ∫ s in (0 : ℝ)..r, s * (U0 * f (s / x))
      = ∫ s in (0 : ℝ)..r, U0 * x * (s / x * f (s / x)) := by
        congr 1
        funext s
        field_ring
    _ = U0 * x * ∫ s in (0 : ℝ)..r, s / x * f (s / x) :=
        intervalIntegral.integral_const_mul _ _
    _ = x ^ 2 * U0 * ∫ η in (0 : ℝ)..(r / x), η * f η := by
        rw [h]
        ring

end PopeTF.Ch05
