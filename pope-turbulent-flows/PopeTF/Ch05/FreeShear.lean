import PopeTF.Ch05.SelfSimilar
import PopeTF.Fields

/-!
# Free shear flows: self-similarity, boundary-layer equations, jets and wakes (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The definitions and elementary relations of Chapter 5: the centerline velocity, half-width and
self-similarity, derivatives of self-similar profiles, turbulent viscosity and lengthscales, the
round jet with uniform turbulent viscosity, boundary-layer equations, the conservation and decay
laws of the plane jet and the plane wake, the mixing layer, kinetic energy, dissipation and
scalar variance, intermittency, and the viscous superlayer. Mean fields of a statistically
stationary two-dimensional or axisymmetric flow are written as functions `Q x y` (or `Q x r`)
of the axial and cross-stream coordinates.

## Main results

* `centerline`, `IsHalfWidth`, `simVar`, `scaledVar`, `IsSelfSimilar`, `selfSimilar_form`,
  `spreadingRate` — the centerline velocity, the half-width, the scaled variables,
  self-similarity and the spreading rate, Eqs. (5.1)–(5.5), (5.7), (5.10)–(5.12),
  (5.65)–(5.66), (5.172)–(5.174), (5.178)–(5.179).
* `ss_hasDerivAt_x`, `ss_hasDerivAt_y`, `ss_scaled_derivs` — the derivatives of a self-similar
  field, Eqs. (5.76)–(5.77).
* `roundJet_derivs` — their round-jet forms, Eqs. (5.13)–(5.16).
* `ShearViscosity`, `SelfSimilarViscosity`, `viscLength`, `kepsLength`, `normCorr`,
  `integralLength`, `turbulentReynolds`, `planeJet_Re` — turbulent-viscosity and lengthscale
  definitions, Eqs. (5.33)–(5.39), (5.79)–(5.80), (5.85), (5.157), (5.184)–(5.186), (5.239).
* `IsStokesStream`, `jetF`, `jetF_hasDerivAt`, `roundJet_stream_velocities`, `jetF_zero`,
  `jetF_ode`, `jetF_ode_deriv`, `jetF_log` — the uniform-viscosity round jet: the Stokes stream
  function and the scaled stream function `F(η) = 4aη²/(1 + aη²)`, Eqs. (5.86)–(5.99).
* `IsPlanarMeanFlow`, `planar_conservative`, `pressure_freestream`,
  `planar_momentum_freestream`, `AxiCalculus`, `IsAxiShearLayer`,
  `axi_momentum_conservative` — boundary-layer equations in a field calculus,
  Eqs. (5.49)–(5.58), (5.62), (5.175), (5.242).
* `planeJet_decay`, `wake_decay` — the decay laws implied by the conservation of the momentum
  flow rate of the plane jet and of the momentum deficit of the plane wake,
  Eqs. (5.176)–(5.181), (5.233)–(5.237), (5.243).
* `mixConvection`, `mixDifference`, `IsAlphaLocation`, `mixThickness`, `mixCenter`,
  `mix_scaled`, `mix_spreading` — mixing-layer definitions, Eqs. (5.201)–(5.207), (5.210).
* `kineticE`, `dissip`, `tkeFlux`, `ssDissipation`, `production`, `scalarProduction`,
  `scalarDissip`, `scalarFlux` — energy and scalar definitions, Eqs. (5.105), (5.127)–(5.128),
  (5.140) (and (10.36)), (5.146)–(5.148), (5.269), (5.282)–(5.284).
* `scalar_profile_power` — with a constant turbulent diffusivity the scalar profile is the
  Gaussian velocity profile raised to the power `σT`, Eqs. (5.279)–(5.280).
* `indicator`, `intermittency`, `intermittency_mem` — the indicator function and the
  intermittency factor `0 ≤ γ ≤ 1`, Eqs. (5.299)–(5.300).
* `superlayer_thickness` — the superlayer thickness `Λ/δ = (Γ/(c′ν)) Re^{-3/4}`, Eq. (5.309).
-/

noncomputable section

namespace PopeTF.Ch05

open FieldCalculus

/-! ### Centerline velocity, half-width, and self-similarity -/

/-- Eqs. (5.1) and (5.172): the centerline velocity `U₀(x) ≡ ⟨U(x, 0, 0)⟩`. -/
def centerline (U : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := U x 0

/-- Eqs. (5.2) and (5.173): `r₁/₂(x)` is the half-width, `⟨U(x, r₁/₂(x), 0)⟩ = ½U₀(x)`. -/
def IsHalfWidth (U : ℝ → ℝ → ℝ) (r12 : ℝ → ℝ) : Prop := ∀ x, U x (r12 x) = centerline U x / 2

/-- Eqs. (5.3), (5.10), (5.66), and (5.179): the scaled cross-stream variable `ξ ≡ y/δ(x)`. -/
def simVar (δ : ℝ → ℝ) (x y : ℝ) : ℝ := y / δ x

/-- Eq. (5.4): the scaled dependent variable `Q̃(ξ, x) ≡ Q(x, y)/Q₀(x)` at `y = ξδ(x)`. -/
def scaledVar (Q : ℝ → ℝ → ℝ) (Q0 δ : ℝ → ℝ) (ξ x : ℝ) : ℝ := Q x (ξ * δ x) / Q0 x

/-- Eq. (5.5): `Q` is self-similar when its scaled form is independent of `x`,
`Q̃(ξ, x) = Q̂(ξ)`. -/
def IsSelfSimilar (Q : ℝ → ℝ → ℝ) (Q0 δ : ℝ → ℝ) : Prop :=
  ∃ Qh : ℝ → ℝ, ∀ ξ x, scaledVar Q Q0 δ ξ x = Qh ξ

/-- Eqs. (5.3)–(5.5), (5.12), (5.65), and (5.178): a self-similar field is its profile scaled
by `Q₀`, `Q(x, y) = Q₀(x) Q̂(y/δ(x))`. -/
theorem selfSimilar_form {Q : ℝ → ℝ → ℝ} {Q0 δ Qh : ℝ → ℝ}
    (h : ∀ ξ x, scaledVar Q Q0 δ ξ x = Qh ξ) (x y : ℝ) (hQ : Q0 x ≠ 0) (hδ : δ x ≠ 0) :
    Q x y = Q0 x * Qh (simVar δ x y) := by
  have e := h (y / δ x) x
  simp only [scaledVar, div_mul_cancel₀ y hδ] at e
  rw [simVar, ← e]
  field_ring

/-- Eqs. (5.7) and (5.174): the spreading rate `S ≡ dr₁/₂/dx`; a linearly spreading flow
`r₁/₂ = S(x − x₀)` has spreading rate `S`. -/
def spreadingRate (r12 : ℝ → ℝ) (x : ℝ) : ℝ := deriv r12 x

/-- Eqs. (5.7) and (5.174): `r₁/₂ = S(x − x₀)` has `dr₁/₂/dx = S`. -/
theorem spreadingRate_linear (S x0 x : ℝ) : spreadingRate (fun x => S * (x - x0)) x = S := by
  have h : HasDerivAt (fun x => S * (x - x0)) (S * 1) x :=
    ((hasDerivAt_id' x).sub_const x0).const_mul S
  rw [spreadingRate, h.deriv, mul_one]

/-- Eqs. (5.9)–(5.11): for the round jet with `r₁/₂ = S(x − x₀)` and
`U₀ = BU_Jd/(x − x₀)`, the similarity variables `ξ = r/r₁/₂` and `η = r/(x − x₀)` are related by
`η = Sξ`, and the local Reynolds number `Re₀ = r₁/₂U₀/ν = SBU_Jd/ν` is independent of `x`. -/
theorem roundJet_variables (S B UJ d ν x0 x r : ℝ) (hx : x - x0 ≠ 0) (hS : S ≠ 0) (hν : ν ≠ 0) :
    r / (x - x0) = S * (r / (S * (x - x0))) ∧
      S * (x - x0) * (B * UJ * d / (x - x0)) / ν = S * B * UJ * d / ν := by
  refine ⟨by field_ring, by field_ring⟩

/-! ### Derivatives of self-similar profiles -/

/-- The axial derivative of a self-similar field `U(x, y) = U₀(x) f(y/δ(x))`:
`∂U/∂x = U₀′f − U₀ ξ f′ δ′/δ`, with `ξ = y/δ`. -/
theorem ss_hasDerivAt_x {U0 δ f : ℝ → ℝ} {U0' δ' f' x y : ℝ} (hU : HasDerivAt U0 U0' x)
    (hδ : HasDerivAt δ δ' x) (hδ0 : δ x ≠ 0) (hf : HasDerivAt f f' (y / δ x)) :
    HasDerivAt (fun x => U0 x * f (y / δ x))
      (U0' * f (y / δ x) - U0 x * (y / δ x) * f' * δ' / δ x) x := by
  have hg : HasDerivAt (fun x => y / δ x) ((0 * δ x - y * δ') / δ x ^ 2) x :=
    (hasDerivAt_const x y).div hδ hδ0
  refine (hU.mul (hf.comp x hg)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_ring

/-- The cross-stream derivative of a self-similar field: `∂U/∂y = U₀ f′/δ`. -/
theorem ss_hasDerivAt_y {U0 δ f : ℝ → ℝ} {f' x y : ℝ} (hf : HasDerivAt f f' (y / δ x)) :
    HasDerivAt (fun y => U0 x * f (y / δ x)) (U0 x * f' / δ x) y := by
  have hg : HasDerivAt (fun y => y / δ x) (1 / δ x) y := (hasDerivAt_id' y).div_const (δ x)
  refine ((hf.comp y hg).const_mul (U0 x)).congr_deriv ?_
  ring

/-- Eqs. (5.76)–(5.77) (Exercise 5.12): in scaled form the derivatives of
`U = U₀(x) f̄(ξ)`, `ξ = r/r₁/₂(x)`, are
`(r₁/₂/U₀) ∂U/∂x = f̄ (r₁/₂/U₀)(dU₀/dx) − ξ f̄′ dr₁/₂/dx` and `(r₁/₂/U₀) ∂U/∂r = f̄′`. -/
theorem ss_scaled_derivs (U0x δx U0' δ' fξ f' ξ : ℝ) (hU : U0x ≠ 0) (hδ : δx ≠ 0) :
    δx / U0x * (U0' * fξ - U0x * ξ * f' * δ' / δx) = fξ * (δx / U0x * U0') - ξ * f' * δ' ∧
      δx / U0x * (U0x * f' / δx) = f' := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eqs. (5.13)–(5.16): for the self-similar round jet with `U₀ = C/(x − x₀)` and
`U = U₀ f(η)`, `η = r/(x − x₀)`, `r₁/₂ = S(x − x₀)`:
`∂U/∂x = −(U₀/(x − x₀))(f + ηf′)`, i.e. `(r₁/₂/U₀) ∂U/∂x = −S(ηf)′` (5.15), and
`(r₁/₂/U₀) ∂U/∂r = Sf′` (5.16). -/
theorem roundJet_derivs {f : ℝ → ℝ} {f' : ℝ} (C S x0 x r : ℝ) (hx : x - x0 ≠ 0) (hC : C ≠ 0)
    (hf : HasDerivAt f f' (r / (x - x0))) :
    HasDerivAt (fun x => C / (x - x0) * f (r / (x - x0)))
        (-(C / (x - x0)) / (x - x0) * (f (r / (x - x0)) + r / (x - x0) * f')) x ∧
      S * (x - x0) / (C / (x - x0)) *
          (-(C / (x - x0)) / (x - x0) * (f (r / (x - x0)) + r / (x - x0) * f'))
        = -S * (f (r / (x - x0)) + r / (x - x0) * f') ∧
      S * (x - x0) / (C / (x - x0)) * (C / (x - x0) * f' / (x - x0)) = S * f' := by
  have hU : HasDerivAt (fun x => C / (x - x0)) ((0 * (x - x0) - C * 1) / (x - x0) ^ 2) x :=
    (hasDerivAt_const x C).div ((hasDerivAt_id' x).sub_const x0) hx
  have hδ : HasDerivAt (fun x => x - x0) 1 x := (hasDerivAt_id' x).sub_const x0
  refine ⟨(ss_hasDerivAt_x hU hδ hx hf).congr_deriv ?_, by field_ring, by field_ring⟩
  field_ring

/-! ### Turbulent viscosity and lengthscales -/

/-- Eqs. (5.33) and (5.79): the turbulent-viscosity hypothesis for the shear stress of a thin
shear flow, `⟨uv⟩ = −νT ∂⟨U⟩/∂r`. -/
def ShearViscosity (uv νT dUdr : ℝ → ℝ → ℝ) : Prop := ∀ x r, uv x r = -(νT x r * dUdr x r)

/-- Eqs. (5.34), (5.80), (5.184), and (5.239): a self-similar turbulent-viscosity profile,
`νT(x, r) = U₀(x) r₁/₂(x) ν̂T(η)`, with `η` the similarity variable. -/
def SelfSimilarViscosity (νT : ℝ → ℝ → ℝ) (U0 r12 : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (νh : ℝ → ℝ) :
    Prop := ∀ x r, νT x r = U0 x * r12 x * νh (η x r)

/-- Eq. (5.32): the centerline r.m.s. axial velocity `u′₀(x) ≡ ⟨u²⟩^{1/2}` at `r = 0`. -/
def centerlineRMS (uu : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (uu x 0)

/-- Eq. (5.35): the lengthscale `l ≡ νT/u′` (so that `νT = u′l`) defined by the turbulent
viscosity and the r.m.s. velocity. -/
def viscLength (νT u' : ℝ) : ℝ := νT / u'

/-- Eq. (5.157): `L ≡ k^{3/2}/ε`. -/
def kepsLength (k ε : ℝ) : ℝ := k ^ ((3 : ℝ) / 2) / ε

/-- Eq. (5.35): `νT = u′l`. -/
theorem viscLength_spec (νT u' : ℝ) (hu : u' ≠ 0) : νT = u' * viscLength νT u' := by
  rw [viscLength]
  field_ring

/-- Eqs. (5.36)–(5.37): a normalized two-point autocorrelation of the axial velocity between
points displaced `±½s` from a reference point, `R̄(s) = ⟨u(+)u(−)⟩/[⟨u(+)²⟩⟨u(−)²⟩]^{1/2}`. -/
def normCorr (cov varP varM : ℝ → ℝ) (s : ℝ) : ℝ := cov s / Real.sqrt (varP s * varM s)

/-- Eqs. (5.38)–(5.39): the integral lengthscales `L₁₁ ≡ ∫₀^∞ R̄₁ ds` and `L₂₂ ≡ ∫₀^∞ R̄₂ ds`. -/
def integralLength (R : ℝ → ℝ) : ℝ := ∫ s in Set.Ioi 0, R s

/-- Eqs. (5.85) and (5.186): the turbulent Reynolds number `R_T ≡ U₀r₁/₂/νT`; with
`νT = U₀r₁/₂ν̂T` it is `1/ν̂T` (≈ 35 for the round jet, with `ν̂T ≈ 0.028`). -/
theorem turbulentReynolds (U0 r12 νh : ℝ) (hU : U0 ≠ 0) (hr : r12 ≠ 0) :
    U0 * r12 / (U0 * r12 * νh) = 1 / νh := by
  rcases eq_or_ne νh 0 with h | h
  · rw [h]; simp
  · field_ring

/-- Eq. (5.85): numerically, `1/0.028 ≈ 35.7`. -/
theorem roundJet_RT_value : 35 < (1 : ℝ) / 0.028 ∧ (1 : ℝ) / 0.028 < 36 := by
  constructor <;> norm_num

/-- Eq. (5.185): the local Reynolds number of the plane jet `Re₀ = U₀y₁/₂/ν`; with
`U₀ ∝ x^{-1/2}` and `y₁/₂ ∝ x` (here `U₀ = c/q`, `y₁/₂ = Sq²` with `q = x^{1/2}`), it grows as
`x^{1/2}`. -/
theorem planeJet_Re (c S ν q : ℝ) (hq : q ≠ 0) : c / q * (S * q ^ 2) / ν = c * S / ν * q := by
  linear_combination (c * S / ν * q) * mul_inv_cancel₀ hq

/-! ### The round jet with uniform turbulent viscosity -/

/-- Eqs. (5.86)–(5.87): the Stokes stream function `ψ(x, r)` of an axisymmetric flow,
`U = (1/r) ∂ψ/∂r`, `V = −(1/r) ∂ψ/∂x`; then the continuity equation (5.57) holds. -/
def IsStokesStream (U V ψx ψr : ℝ → ℝ → ℝ) : Prop :=
  ∀ x r, r * U x r = ψr x r ∧ r * V x r = -ψx x r

/-- Eq. (5.99): the self-similar scaled stream function of the round jet,
`F(η) = 4aη²/(1 + aη²)` (Eq. (5.89): `ψ = νT x F(η)`). -/
def jetF (a η : ℝ) : ℝ := 4 * a * η ^ 2 / (1 + a * η ^ 2)

/-- The derivative `F′(η) = 8aη/(1 + aη²)²`. -/
theorem jetF_hasDerivAt (a η : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (jetF a) (8 * a * η / (1 + a * η ^ 2) ^ 2) η := by
  have hpos : 0 < 1 + a * η ^ 2 := by
    have := mul_nonneg ha (sq_nonneg η)
    linarith
  have hn := (hasDerivAt_pow 2 η).const_mul (4 * a)
  have hd := ((hasDerivAt_pow 2 η).const_mul a).const_add 1
  refine (hn.div hd hpos.ne').congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  congr 1
  ring

/-- Eqs. (5.90)–(5.91): from `ψ = νT x F(η)`, `η = r/x`, the velocities are
`U = (νT/x) F′/η` and `V = (νT/x)(F′ − F/η)`: here `rU = ∂ψ/∂r` and `rV = −∂ψ/∂x` evaluated
with `∂η/∂r = 1/x`, `∂η/∂x = −η/x`. -/
theorem roundJet_stream_velocities (νT x η F F' : ℝ) (hx : x ≠ 0) (hη : η ≠ 0) :
    (η * x) * (νT / x * (F' / η)) = νT * x * F' * (1 / x) ∧
      (η * x) * (νT / x * (F' - F / η)) = -(νT * F + νT * x * F' * (-(η / x))) := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eq. (5.92): the stream function satisfies `F(0) = F′(0) = 0`. -/
theorem jetF_zero (a : ℝ) : jetF a 0 = 0 ∧ 8 * a * 0 / (1 + a * 0 ^ 2) ^ 2 = 0 := by
  simp [jetF]

/-- Eqs. (5.96)–(5.97): `F = 4aη²/(1 + aη²)` satisfies `½F² = 2F − ηF′`, i.e.
`(2F − ½F²)⁻¹ dF/dη = 1/η` where `F ≠ 0, 4`. -/
theorem jetF_ode (a η : ℝ) (ha : 0 ≤ a) :
    jetF a η ^ 2 / 2 = 2 * jetF a η - η * (8 * a * η / (1 + a * η ^ 2) ^ 2) := by
  have hpos : (1 + a * η ^ 2) ≠ 0 := by
    have := mul_nonneg ha (sq_nonneg η)
    linarith
  rw [jetF]
  field_ring

/-- Eqs. (5.94)–(5.95): differentiating Eq. (5.96), `FF′ = F′ − ηF″`, i.e.
`(½F²)′ = 2F′ − (ηF′)′`; stated for any twice-differentiable `F` obeying (5.96). -/
theorem jetF_ode_deriv {F F' : ℝ → ℝ} {F'' η : ℝ} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : HasDerivAt F' F'' η) (h96 : ∀ s, F s ^ 2 / 2 = 2 * F s - s * F' s) :
    F η * F' η = F' η - η * F'' := by
  have h1 := ((hF η).pow 2).div_const 2
  have h2 : HasDerivAt (fun s => 2 * F s - s * F' s) (2 * F' η - (1 * F' η + η * F'')) η :=
    ((hF η).const_mul 2).sub ((hasDerivAt_id' η).mul hF')
  have e : (fun s => F s ^ 2 / 2) = fun s => 2 * F s - s * F' s := funext h96
  rw [e] at h1
  have h3 := h1.unique h2
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h3
  linear_combination h3

/-- Eq. (5.98): the third integration, `½ ln[F/(4 − F)] = ln η + c`; for `F = 4aη²/(1 + aη²)`
with `a = e^{2c}`, `F/(4 − F) = aη²`. -/
theorem jetF_log (a η : ℝ) (ha : 0 ≤ a) :
    jetF a η / (4 - jetF a η) = a * η ^ 2 := by
  have hpos : (1 + a * η ^ 2) ≠ 0 := by
    have := mul_nonneg ha (sq_nonneg η)
    linarith
  have h4 : 4 - jetF a η = 4 / (1 + a * η ^ 2) := by
    rw [jetF]
    field_ring
  rw [h4, jetF]
  field_ring

/-! ### Boundary-layer equations -/

section BoundaryLayer

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (5.49)–(5.50): the mean continuity and axial-momentum equations of a statistically
stationary two-dimensional flow (`x = x₁`, `y = x₂`, no dependence on `x₃`), with Reynolds
stresses `uu = ⟨u²⟩`, `uv = ⟨uv⟩`. -/
structure IsPlanarMeanFlow (ν ρ : ℝ) (U V p uu uv : F) : Prop where
  cont : K.dx 0 U + K.dx 1 V = 0
  mom : U * K.dx 0 U + V * K.dx 1 U
    = -(cst ρ⁻¹ * K.dx 0 p) + cst ν * (K.dx 0 (K.dx 0 U) + K.dx 1 (K.dx 1 U))
      - K.dx 0 uu - K.dx 1 uv

/-- Eq. (5.175) (and (5.62), (5.242)): with continuity the convective terms are in conservative
form, `U ∂U/∂x + V ∂U/∂y = ∂(U²)/∂x + ∂(UV)/∂y`; hence for a free shear flow with no pressure
gradient and negligible viscous and normal-stress terms, `∂(U²)/∂x + ∂(UV)/∂y = −∂⟨uv⟩/∂y`. -/
theorem planar_conservative {ν ρ : ℝ} {U V p uu uv : F} (h : IsPlanarMeanFlow K ν ρ U V p uu uv)
    (hp : K.dx 0 p = 0) (hvisc : K.dx 0 (K.dx 0 U) + K.dx 1 (K.dx 1 U) = 0)
    (huu : K.dx 0 uu = 0) :
    K.dx 0 (U * U) + K.dx 1 (U * V) = -K.dx 1 uv := by
  have hm := h.mom
  have hc := h.cont
  rw [hp, hvisc, huu] at hm
  rw [K.dx_mul, K.dx_mul]
  linear_combination hm + U * hc

/-- Eqs. (5.52)–(5.54): if the lateral momentum equation reduces to
`∂(p/ρ + ⟨v²⟩)/∂y = 0`, so that `p/ρ = p₀/ρ − ⟨v²⟩` (5.53) with `p₀(x)` the free-stream
pressure, then `(1/ρ)∂p/∂x = (1/ρ) dp₀/dx − ∂⟨v²⟩/∂x` (5.54). -/
theorem pressure_freestream {ρ : ℝ} {p p0 vv : F} (h53 : cst ρ⁻¹ * p = cst ρ⁻¹ * p0 - vv) :
    cst ρ⁻¹ * K.dx 0 p = cst ρ⁻¹ * K.dx 0 p0 - K.dx 0 vv := by
  have h := congrArg (K.dx 0) h53
  rw [K.dx_cst_mul, map_sub, K.dx_cst_mul] at h
  exact h

/-- Eqs. (5.55)–(5.56): substituting (5.54) into the axial momentum equation gives
`U ∂U/∂x + V ∂U/∂y = ν∇²U − (1/ρ) dp₀/dx − ∂⟨uv⟩/∂y − ∂(⟨u²⟩ − ⟨v²⟩)/∂x`. -/
theorem planar_momentum_freestream {ν ρ : ℝ} {U V p p0 uu uv vv : F}
    (h : IsPlanarMeanFlow K ν ρ U V p uu uv) (h53 : cst ρ⁻¹ * p = cst ρ⁻¹ * p0 - vv) :
    U * K.dx 0 U + V * K.dx 1 U
      = cst ν * (K.dx 0 (K.dx 0 U) + K.dx 1 (K.dx 1 U)) - cst ρ⁻¹ * K.dx 0 p0
        - K.dx 1 uv - (K.dx 0 uu - K.dx 0 vv) := by
  have hm := h.mom
  have h54 := pressure_freestream K h53
  linear_combination hm - h54

end BoundaryLayer

/-! ### Axisymmetric boundary-layer equations -/

/-- A calculus for axisymmetric mean fields: commuting derivations `∂/∂x` and `∂/∂r` on an
`ℝ`-algebra, with the radial coordinate `r` (`∂r/∂r = 1`, `∂r/∂x = 0`) and its inverse. -/
structure AxiCalculus (F : Type*) [CommRing F] [Algebra ℝ F] where
  /-- Axial derivative. -/
  ddx : Derivation ℝ F F
  /-- Radial derivative. -/
  ddr : Derivation ℝ F F
  /-- The radial coordinate. -/
  r : F
  /-- Its inverse `1/r` (away from the axis). -/
  rinv : F
  r_rinv : r * rinv = 1
  ddr_r : ddr r = 1
  ddx_r : ddx r = 0

/-- Eqs. (5.57)–(5.58): the axisymmetric thin-shear-layer equations,
`∂U/∂x + (1/r) ∂(rV)/∂r = 0` and `U ∂U/∂x + V ∂U/∂r = −(1/r) ∂(r⟨uv⟩)/∂r` (viscous term
neglected). -/
structure IsAxiShearLayer {F : Type*} [CommRing F] [Algebra ℝ F] (A : AxiCalculus F)
    (U V uv : F) : Prop where
  cont : A.ddx U + A.rinv * A.ddr (A.r * V) = 0
  mom : U * A.ddx U + V * A.ddr U = -(A.rinv * A.ddr (A.r * uv))

/-- Eq. (5.62): multiplying the axial momentum equation by `r` and using continuity,
`∂(rU²)/∂x + ∂(rUV + r⟨uv⟩)/∂r = 0`, the conservative form from which the conservation of the
momentum flow rate (5.63)–(5.64) follows on integration. -/
theorem axi_momentum_conservative {F : Type*} [CommRing F] [Algebra ℝ F] (A : AxiCalculus F)
    {U V uv : F} (h : IsAxiShearLayer A U V uv) :
    A.ddx (A.r * (U * U)) + A.ddr (A.r * U * V + A.r * uv) = 0 := by
  have hc := h.cont
  have hm := h.mom
  have h1 := A.r_rinv
  simp only [Derivation.leibniz, map_add, smul_eq_mul, A.ddx_r, A.ddr_r] at hc hm ⊢
  linear_combination A.r * U * hc + A.r * hm
    - (A.r * U * A.ddr V + U * V + A.r * A.ddr uv + uv) * h1

/-! ### Plane jet, plane wake: conservation and decay laws -/

/-- Eqs. (5.176)–(5.181): if the momentum flow rate of the self-similar plane jet,
`Ṁ = ρU₀²y₁/₂ ∫ f̄² dξ` (5.180), is conserved, then `U₀²y₁/₂` is constant and
`(y₁/₂/U₀) dU₀/dx = −½ dy₁/₂/dx` (5.181). -/
theorem planeJet_decay {U0 y12 : ℝ → ℝ} {U0' y12' x : ℝ} (hU : HasDerivAt U0 U0' x)
    (hy : HasDerivAt y12 y12' x) (hJ : HasDerivAt (fun x => U0 x ^ 2 * y12 x) 0 x)
    (h0 : U0 x ≠ 0) :
    y12 x / U0 x * U0' = -(1 / 2) * y12' := by
  have h := (hU.pow 2).mul hy
  have e := h.unique hJ
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at e
  have e2 : U0 x * (2 * U0' * y12 x + U0 x * y12') = 0 := by linear_combination e
  have e3 : 2 * U0' * y12 x + U0 x * y12' = 0 := by
    rcases mul_eq_zero.mp e2 with h' | h'
    · exact absurd h' h0
    · exact h'
  rw [div_mul_eq_mul_div, div_eq_iff h0]
  linear_combination (1 / 2 : ℝ) * e3

/-- Eqs. (5.233)–(5.237) and (5.243): if the momentum deficit of the self-similar plane wake,
`Ṁ ∝ U_s y₁/₂`, is conserved, then `(y₁/₂/U_s) dU_s/dx = −dy₁/₂/dx`, so that with
`S ≡ (U_c/U_s) dy₁/₂/dx` (5.237), `(U_c y₁/₂/U_s²) dU_s/dx = −S` (5.243). -/
theorem wake_decay {Us y12 : ℝ → ℝ} {Us' y12' x Uc : ℝ} (hU : HasDerivAt Us Us' x)
    (hy : HasDerivAt y12 y12' x) (hM : HasDerivAt (fun x => Us x * y12 x) 0 x)
    (h0 : Us x ≠ 0) :
    y12 x / Us x * Us' = -y12' ∧ Uc * y12 x / Us x ^ 2 * Us' = -(Uc / Us x * y12') := by
  have e := (hU.mul hy).unique hM
  have h1 : y12 x / Us x * Us' = -y12' := by
    rw [div_mul_eq_mul_div, div_eq_iff h0]
    linear_combination e
  refine ⟨h1, ?_⟩
  have e2 : Uc * y12 x / Us x ^ 2 * Us' = Uc / Us x * (y12 x / Us x * Us') := by field_ring
  rw [e2, h1]
  ring

/-! ### The mixing layer -/

/-- Eqs. (5.201)–(5.202): the characteristic convection velocity `U_c ≡ ½(U_h + U_l)` and
velocity difference `U_s ≡ U_h − U_l` of a mixing layer. -/
def mixConvection (Uh Ul : ℝ) : ℝ := (Uh + Ul) / 2

/-- Eq. (5.202): `U_s ≡ U_h − U_l`. -/
def mixDifference (Uh Ul : ℝ) : ℝ := Uh - Ul

/-- Eq. (5.203): the cross-stream location `y_α(x)` where
`⟨U(x, y_α, 0)⟩ = U_l + α(U_h − U_l)`. -/
def IsAlphaLocation (U : ℝ → ℝ → ℝ) (Uh Ul α : ℝ) (yα : ℝ → ℝ) : Prop :=
  ∀ x, U x (yα x) = Ul + α * (Uh - Ul)

/-- Eqs. (5.204)–(5.205): the thickness `δ = y₀.₉ − y₀.₁` and reference position
`ȳ = ½(y₀.₉ + y₀.₁)`. -/
def mixThickness (y09 y01 : ℝ) : ℝ := y09 - y01

/-- Eq. (5.205): `ȳ ≡ ½(y₀.₉ + y₀.₁)`. -/
def mixCenter (y09 y01 : ℝ) : ℝ := (y09 + y01) / 2

/-- Eqs. (5.206)–(5.207): the similarity variable `ξ = (y − ȳ)/δ` and scaled velocity
`f = (U − U_c)/U_s`; at `y₀.₁` and `y₀.₉` the scaled velocity is `∓0.4`, and these
points are at `ξ = ∓½`. -/
theorem mix_scaled (Uh Ul y09 y01 : ℝ) (hs : Uh - Ul ≠ 0) (hd : y09 - y01 ≠ 0) :
    (Ul + 1 / 10 * (Uh - Ul) - mixConvection Uh Ul) / mixDifference Uh Ul = -2 / 5 ∧
      (Ul + 9 / 10 * (Uh - Ul) - mixConvection Uh Ul) / mixDifference Uh Ul = 2 / 5 ∧
      (y01 - mixCenter y09 y01) / mixThickness y09 y01 = -1 / 2 ∧
      (y09 - mixCenter y09 y01) / mixThickness y09 y01 = 1 / 2 := by
  simp only [mixConvection, mixDifference, mixCenter, mixThickness]
  refine ⟨by field_ring, by field_ring, by field_ring, by field_ring⟩

/-- Eqs. (5.209)–(5.210): if the thickness grows linearly with the convection time `x/U_c`,
`δ = S(U_s/U_c)(x − x₀)`, then `(U_c/U_s) dδ/dx = S`. -/
theorem mix_spreading (S Us Uc x0 x : ℝ) (hs : Us ≠ 0) (hc : Uc ≠ 0) :
    Uc / Us * deriv (fun x => S * (Us / Uc) * (x - x0)) x = S := by
  have h : HasDerivAt (fun x => S * (Us / Uc) * (x - x0)) (S * (Us / Uc) * 1) x :=
    ((hasDerivAt_id' x).sub_const x0).const_mul (S * (Us / Uc))
  rw [h.deriv]
  field_ring

/-! ### Kinetic energy, dissipation, and scalar variance -/

section Energy

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (5.105): the kinetic energy per unit mass `E ≡ ½U · U`. -/
def kineticE (U : Fin 3 → F) : F := cst (1 / 2) * ∑ i, U i * U i

/-- Eqs. (5.127)–(5.128) and (6.312): the dissipation `2νSᵢⱼSᵢⱼ` of a velocity field (applied
to the mean it is `ε̄`, to the fluctuation it is the instantaneous dissipation `ε₀ = 2νsᵢⱼsᵢⱼ`
whose mean is `ε`). -/
def dissip (ν : ℝ) (U : Fin 3 → F) : F := 2 * cst ν * ∑ i, ∑ j, K.strain U i j * K.strain U i j

/-- Eqs. (5.140) and (10.36): the turbulent-kinetic-energy flux
`T′ᵢ ≡ ½uᵢuⱼuⱼ + uᵢp′/ρ − 2νuⱼsᵢⱼ` (before averaging). -/
def tkeFlux (ν ρ : ℝ) (u : Fin 3 → F) (p : F) (i : Fin 3) : F :=
  cst (1 / 2) * u i * ∑ j, u j * u j + u i * p * cst ρ⁻¹ - 2 * cst ν * ∑ j, u j * K.strain u i j

/-- Eq. (5.269): the production `P ≡ −⟨uᵢuⱼ⟩ ∂⟨Uᵢ⟩/∂xⱼ` from Reynolds stresses `R` and mean
velocity `Ub`. -/
def production (R : Fin 3 → Fin 3 → F) (Ub : Fin 3 → F) : F :=
  -∑ i, ∑ j, R i j * K.dx j (Ub i)

/-- Eq. (5.282): the scalar-variance production `P_φ = −2⟨uφ′⟩ · ∇⟨φ⟩`. -/
def scalarProduction (uφ : Fin 3 → F) (φb : F) : F := -(2 * ∑ i, uφ i * K.dx i φb)

/-- Eq. (5.283): the scalar dissipation `ε_φ = 2Γ ∇φ′ · ∇φ′` (before averaging). -/
def scalarDissip (Γ : ℝ) (φ' : F) : F := 2 * cst Γ * ∑ i, K.dx i φ' * K.dx i φ'

/-- Eq. (5.284): the scalar-variance flux `T_φ = ⟨uφ′²⟩ − Γ∇⟨φ′²⟩` (before averaging). -/
def scalarFlux (Γ : ℝ) (u : Fin 3 → F) (φ' : F) (i : Fin 3) : F :=
  u i * (φ' * φ') - cst Γ * K.dx i (φ' * φ')

/-- Eq. (5.128): the dissipation of the (unaveraged) velocity is nonnegative in any
evaluation: `2ν sᵢⱼsᵢⱼ ≥ 0` for `ν ≥ 0`. -/
theorem dissip_nonneg (ν : ℝ) (hν : 0 ≤ ν) (U : Fin 3 → F) (ev : F →ₐ[ℝ] ℝ) :
    0 ≤ ev (dissip K ν U) := by
  simp only [dissip, map_mul, map_sum, cst, AlgHom.commutes, Algebra.id.map_eq_self, map_ofNat]
  have hs : 0 ≤ ∑ i, ∑ j, ev (K.strain U i j) * ev (K.strain U i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  exact mul_nonneg (mul_nonneg (by norm_num) hν) hs

end Energy

/-- Eqs. (5.146)–(5.148): self-similar scalings of production and dissipation,
`P̂ ≡ P/(U₀³/r₁/₂)` and `ε̂ ≡ ε/(U₀³/r₁/₂)`; two experiments with the same `U₀` and `r₁/₂` but
different viscosities have the same `ε(x, r) = ε̂ U₀³/r₁/₂` (5.148). -/
def ssDissipation (εh U0 r12 : ℝ) : ℝ := εh * (U0 ^ 3 / r12)

/-- Eqs. (5.279)–(5.280): with a constant turbulent diffusivity `ΓT = νT/σT`, the scalar
profile `φ/φ₀ = exp(−ξ²σT ln 2)` is the Gaussian velocity profile `f = exp(−ξ² ln 2)` (5.240)
raised to the power `σT`. -/
theorem scalar_profile_power (ξ σT : ℝ) :
    Real.exp (-(ξ ^ 2) * σT * Real.log 2) = Real.exp (-(ξ ^ 2) * Real.log 2) ^ σT := by
  rw [← Real.exp_mul]
  congr 1
  ring

/-! ### Intermittency -/

/-- Eq. (5.299): the indicator function `I = H(|ω| − ω_thresh)` (here with `H(0) = 0`). -/
def indicator (ωmag ωthresh : ℝ) : ℝ := if ωthresh < ωmag then 1 else 0

/-- Eq. (5.300): the intermittency factor `γ = ⟨I⟩`; for a finite sample of vorticity
magnitudes it is the fraction above threshold, which lies in `[0, 1]`. -/
def intermittency {N : ℕ} (ω : Fin N → ℝ) (ωthresh : ℝ) : ℝ :=
  (∑ n, indicator (ω n) ωthresh) / N

/-- Eq. (5.300): `0 ≤ γ ≤ 1`. -/
theorem intermittency_mem {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) (ωthresh : ℝ) :
    0 ≤ intermittency ω ωthresh ∧ intermittency ω ωthresh ≤ 1 := by
  have h0 : ∀ n, 0 ≤ indicator (ω n) ωthresh := fun n => by
    unfold indicator; split_ifs <;> norm_num
  have h1 : ∀ n, indicator (ω n) ωthresh ≤ 1 := fun n => by
    unfold indicator; split_ifs <;> norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ n, indicator (ω n) ωthresh ≤ N := by
    calc ∑ n, indicator (ω n) ωthresh ≤ ∑ _n : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ => h1 n
      _ = N := by simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ => h0 n) hNpos.le, ?_⟩
  rw [intermittency, div_le_one hNpos]
  exact hsum

/-- Eq. (5.309): the superlayer thickness `Λ = Γ/u_e` relative to the flow width, with
`u_e/U_s = c′Re^{-1/4}` and `Re = U_sδ/ν` (here `q = Re^{1/4}`, `U_sδ = νq⁴`), is
`Λ/δ = (Γ/(c′ν)) Re^{-3/4}`. -/
theorem superlayer_thickness (Γ Us δ ν c q : ℝ) (hq : q ≠ 0) (hc : c ≠ 0) (hU : Us ≠ 0)
    (hδ : δ ≠ 0) (hRe : Us * δ = ν * q ^ 4) :
    Γ / (Us * c / q) / δ = Γ / (c * ν) / q ^ 3 := by
  have hν : ν ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hRe
    exact mul_ne_zero hU hδ hRe
  have hUs : Us = ν * q ^ 4 / δ := by
    rw [eq_div_iff hδ]
    exact hRe
  rw [hUs]
  field_ring

end PopeTF.Ch05
