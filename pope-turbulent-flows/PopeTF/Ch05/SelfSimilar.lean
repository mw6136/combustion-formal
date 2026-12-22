import PopeTF.Basic

/-!
# Self-similar free shear flows (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The self-similar solutions of the boundary-layer equations with uniform turbulent viscosity are
checked exactly: the round jet, the plane jet, the temporal mixing layer, the plane and
axisymmetric wakes, and the scalar profile in the plane wake; together with the growth of
homogeneous shear flow, the decay of grid turbulence, and the viscous superlayer.

## Main results

Round jet:
* `jet_decay` — `U₀ ∝ 1/x`, `r½ = Sx` give `dU₀/dx = −U₀/x` and `(r½/U₀) dU₀/dx = −S`,
  Eqs. (5.6)–(5.8), (5.13)–(5.14).
* `jet_momentum_spreading` — momentum conservation `U₀²r½² = const` gives
  `C = (r½/U₀)dU₀/dx = −dr½/dx`, Eqs. (5.72)–(5.75).
* `jetProfile`, `hasDerivAt_jetProfile`, `jetProfile_half`, `jet_slope_half` — the profile
  `f(η) = (1 + aη²)⁻²`, its derivative, the half-width condition `a = (√2 − 1)/S²` and the slope
  at the half-width, Eqs. (5.17)–(5.20), (5.82)–(5.83).
* `jetV`, `jet_continuity`, `jetV_half`, `jetV_far` — the radial-velocity profile, which
  satisfies continuity, and its values at the half-width and far from the axis,
  Exercises 5.4–5.5, Eqs. (5.21)–(5.27).
* `jetStream`, `jetStream_ode`, `jetStream_ode'`, `jetStream_velocity`,
  `jet_spreading_viscosity` — the scaled stream function `F(η) = 4aη²/(1 + aη²)` satisfies the
  integrated momentum equations (5.94) and (5.96) and gives the axial velocity
  `U = (8aνT/x)(1 + aη²)⁻²`, whence `S = 8(√2 − 1)ν̂T`, Eqs. (5.89)–(5.104), (5.84).

Plane jet:
* `planeF_ode`, `planeProfile_eq`, `plane_alpha`, `plane_spreading` — the profile `sech²(αξ)`
  with `α = ln(1 + √2)` and the spreading rate `S = 4[ln(1 + √2)]² ν̂T`, Eqs. (5.187)–(5.199).

Mixing layer:
* `mixing_ode`, `mixing_stress` — the error-function profile of the temporal mixing layer and
  its peak shear stress `Sσ/√(2π)`, Eqs. (5.223)–(5.228).

Plane wake:
* `wake_ode`, `wake_alpha` — the Gaussian profile `f = exp(−αξ²)` with `α = ln 2`, i.e.
  `S = 2 ln 2 ν̂T`, Eqs. (5.238)–(5.241), (5.249)–(5.252).

Axisymmetric wake:
* `axiWake_similarity`, `axiWake_integrate`, `axiWake_ode` — the self-similar form
  `−S(2ξf + ξ²f′) = (ξg)′` of the boundary-layer equation, the integrated equation `g = −Sξf`
  and its solution `f = exp(−ξ² ln 2)` with `S = 2 ln 2 ν̂T`, Exercise 5.39,
  Eqs. (5.257)–(5.260).

Homogeneous shear and grid turbulence:
* `shear_growth`, `grid_decay` — the exponential growth of `k` in homogeneous shear flow and the
  power-law decay `k = k₀(t/t₀)⁻ⁿ` of grid turbulence with `ε = nk/t`, Eqs. (5.261)–(5.263),
  (5.273)–(5.277).

Scalar wake profile:
* `scalar_wake`, `scalar_prandtl` — the Gaussian scalar profile of the plane wake and its
  half-width `ξ½` with `σT = 1/ξ½²`, Eqs. (5.291)–(5.295).

Viscous superlayer:
* `superlayer` — `φ = φ₀ exp(−s/Λ)` solves `−uₑ dφ/ds = Γ d²φ/ds²` with `Λ = Γ/uₑ`,
  Eqs. (5.307)–(5.308).
-/

noncomputable section

namespace PopeTF.Ch05

open Real Filter Topology

/-! ### The round jet -/

/-- Eqs. (5.6), (5.8), (5.13)–(5.14): with `U₀ = B U_J d/x` and `r½ = Sx`,
`dU₀/dx = −U₀/x` and `(r½/U₀) dU₀/dx = −S`. -/
theorem jet_decay (B UJ d S x : ℝ) (hx : x ≠ 0) (hc : B * UJ * d ≠ 0) :
    HasDerivAt (fun x => B * UJ * d / x) (-(B * UJ * d / x) / x) x ∧
      S * x / (B * UJ * d / x) * (-(B * UJ * d / x) / x) = -S := by
  constructor
  · have h := (hasDerivAt_const x (B * UJ * d)).div (hasDerivAt_id' x) hx
    refine h.congr_deriv ?_
    field_ring
  · field_ring

/-- Eqs. (5.72)–(5.75): if the momentum flow rate `Ṁ ∝ U₀² r½²` (5.67) is independent of `x`,
then `(r½/U₀) dU₀/dx = −dr½/dx`. -/
theorem jet_momentum_spreading (U0 r U0' r' : ℝ) (hU : U0 ≠ 0) (hr : r ≠ 0)
    (hM : 2 * U0 * U0' * r ^ 2 + U0 ^ 2 * 2 * r * r' = 0) :
    r / U0 * U0' = -r' := by
  have h : U0 * r * (r * U0' + U0 * r') = 0 := by linear_combination hM / 2
  have h2 : r * U0' + U0 * r' = 0 := by
    rcases mul_eq_zero.mp h with h3 | h3
    · exact absurd h3 (mul_ne_zero hU hr)
    · exact h3
  field_simp
  linear_combination h2

/-- The round-jet profile with uniform turbulent viscosity, Eqs. (5.17) and (5.82):
`f(η) = (1 + aη²)⁻²`. -/
noncomputable def jetProfile (a η : ℝ) : ℝ := ((1 + a * η ^ 2) ^ 2)⁻¹

/-- Eq. (5.19), divided by `S` (the left side of (5.19) is `(r½/U₀) ∂⟨U⟩/∂r = S df/dη`):
`df/dη = −4aη/(1 + aη²)³`. -/
theorem hasDerivAt_jetProfile (a η : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (jetProfile a) (-4 * a * η / (1 + a * η ^ 2) ^ 3) η := by
  have hpos : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (sq_nonneg η))
  have hne : 1 + a * η ^ 2 ≠ 0 := hpos.ne'
  have h := ((((hasDerivAt_id' η).pow 2).const_mul a).const_add 1).pow 2 |>.inv
    (pow_ne_zero 2 hpos.ne')
  refine h.congr_deriv ?_
  field_ring

/-- Eqs. (5.18) and (5.83): the half-width condition `f(S) = ½` holds for
`a = (√2 − 1)/S²`. -/
theorem jetProfile_half (S : ℝ) (hS : S ≠ 0) :
    jetProfile ((Real.sqrt 2 - 1) / S ^ 2) S = 1 / 2 := by
  unfold jetProfile
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : 1 + (Real.sqrt 2 - 1) / S ^ 2 * S ^ 2 = Real.sqrt 2 := by field_ring
  rw [e, h2]; norm_num

/-- Eq. (5.20): at the half-width, `(r½/U₀) ∂U/∂r = S f′(S) = −2 + √2`. -/
theorem jet_slope_half (S : ℝ) (hS : S ≠ 0) :
    S * (-4 * ((Real.sqrt 2 - 1) / S ^ 2) * S / (1 + (Real.sqrt 2 - 1) / S ^ 2 * S ^ 2) ^ 3)
      = -2 + Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have e : 1 + (Real.sqrt 2 - 1) / S ^ 2 * S ^ 2 = Real.sqrt 2 := by field_ring
  rw [e]
  have e2 : S * (-4 * ((Real.sqrt 2 - 1) / S ^ 2) * S / Real.sqrt 2 ^ 3)
      = -4 * (Real.sqrt 2 - 1) / Real.sqrt 2 ^ 3 := by field_ring
  rw [e2, div_eq_iff (pow_ne_zero 3 hs)]
  linear_combination -(Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 2) * h2

/-- The radial-velocity profile of Eq. (5.25): `h(η) = ½(η − aη³)/(1 + aη²)²`. -/
noncomputable def jetV (a η : ℝ) : ℝ := (η - a * η ^ 3) / (2 * (1 + a * η ^ 2) ^ 2)

/-- Exercises 5.4–5.5, Eqs. (5.21)–(5.25): continuity `η(ηf)′ = (ηh)′` (5.24) holds for the jet
profiles `f` of Eq. (5.17) and `h` of Eq. (5.25): both derivatives equal
`(η − 3aη³)/(1 + aη²)³`. -/
theorem jet_continuity (a η : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun s => s * jetProfile a s) ((1 - 3 * a * η ^ 2) / (1 + a * η ^ 2) ^ 3) η ∧
      HasDerivAt (fun s => s * jetV a s) (η * ((1 - 3 * a * η ^ 2) / (1 + a * η ^ 2) ^ 3)) η := by
  have hpos : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (sq_nonneg η))
  have hne : 1 + a * η ^ 2 ≠ 0 := hpos.ne'
  constructor
  · refine ((hasDerivAt_id' η).mul (hasDerivAt_jetProfile a η ha)).congr_deriv ?_
    unfold jetProfile; field_ring
  · have hD := (((((hasDerivAt_id' η).pow 2).const_mul a).const_add 1).pow 2).const_mul 2
    have hN := ((hasDerivAt_id' η).sub (((hasDerivAt_id' η).pow 3).const_mul a))
    have hq := hN.div hD (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
    have h := (hasDerivAt_id' η).mul hq
    refine h.congr_deriv ?_
    field_ring

/-- Eq. (5.26): at the half-width `η = S`, `V = (½ − ¼√2) S U₀`. -/
theorem jetV_half (S : ℝ) (hS : S ≠ 0) :
    jetV ((Real.sqrt 2 - 1) / S ^ 2) S = (1 / 2 - 1 / 4 * Real.sqrt 2) * S := by
  unfold jetV
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : 1 + (Real.sqrt 2 - 1) / S ^ 2 * S ^ 2 = Real.sqrt 2 := by field_ring
  have e3 : S - (Real.sqrt 2 - 1) / S ^ 2 * S ^ 3 = S * (2 - Real.sqrt 2) := by field_ring
  rw [e, e3, h2]; ring

/-- Eq. (5.27): far from the axis the entrainment velocity decays as `ηh(η) → −1/(2a)`. -/
theorem jetV_far (a : ℝ) (ha : 0 < a) :
    Tendsto (fun η => η * jetV a η) atTop (𝓝 (-1 / (2 * a))) := by
  have key : ∀ η : ℝ, 0 < η → η * jetV a η
      = (η⁻¹ ^ 2 - a) / (2 * (η⁻¹ ^ 2 + a) ^ 2) := by
    intro η hη
    unfold jetV
    have h1 : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le (sq_nonneg η))
    have h1' : 1 + a * η ^ 2 ≠ 0 := h1.ne'
    have h2 : η⁻¹ ^ 2 + a ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) ha).ne'
    have hη' : η ≠ 0 := hη.ne'
    field_ring
  have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun η : ℝ => (η⁻¹ ^ 2 - a) / (2 * (η⁻¹ ^ 2 + a) ^ 2)) atTop
      (𝓝 ((0 ^ 2 - a) / (2 * (0 ^ 2 + a) ^ 2))) := by
    refine ((hinv.pow 2).sub_const a).div (((hinv.pow 2).add_const a).pow 2 |>.const_mul 2) ?_
    simp [ha.ne']
  have hval : ((0 : ℝ) ^ 2 - a) / (2 * (0 ^ 2 + a) ^ 2) = -1 / (2 * a) := by
    have ha' : a ≠ 0 := ha.ne'
    field_ring
  rw [hval] at hlim
  exact hlim.congr' (eventually_gt_atTop 0 |>.mono fun η hη => (key η hη).symm)

/-- The scaled stream function of the round jet, Eq. (5.99): `F(η) = 4aη²/(1 + aη²)`. -/
noncomputable def jetStream (a η : ℝ) : ℝ := 4 * a * η ^ 2 / (1 + a * η ^ 2)

/-- `F′(η) = 8aη/(1 + aη²)²`. -/
theorem hasDerivAt_jetStream (a η : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (jetStream a) (8 * a * η / (1 + a * η ^ 2) ^ 2) η := by
  have hpos : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (sq_nonneg η))
  have hne : 1 + a * η ^ 2 ≠ 0 := hpos.ne'
  have h := (((hasDerivAt_id' η).pow 2).const_mul (4 * a)).div
    ((((hasDerivAt_id' η).pow 2).const_mul a).const_add 1) hpos.ne'
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (5.96): the once-integrated momentum equation `½F² = 2F − ηF′`, satisfied by (5.99). -/
theorem jetStream_ode (a η : ℝ) (ha : 0 ≤ a) :
    jetStream a η ^ 2 / 2 = 2 * jetStream a η - η * (8 * a * η / (1 + a * η ^ 2) ^ 2) := by
  have hpos : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (sq_nonneg η))
  have hne : 1 + a * η ^ 2 ≠ 0 := hpos.ne'
  unfold jetStream; field_ring

/-- Eq. (5.94): `FF′ = F′ − ηF″` for the stream function (5.99), with
`F″ = 8a(1 − 3aη²)/(1 + aη²)³`. -/
theorem jetStream_ode' (a η : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun s => 8 * a * s / (1 + a * s ^ 2) ^ 2)
        (8 * a * (1 - 3 * a * η ^ 2) / (1 + a * η ^ 2) ^ 3) η ∧
      jetStream a η * (8 * a * η / (1 + a * η ^ 2) ^ 2)
        = 8 * a * η / (1 + a * η ^ 2) ^ 2 - η * (8 * a * (1 - 3 * a * η ^ 2) / (1 + a * η ^ 2) ^ 3) := by
  have hpos : 0 < 1 + a * η ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (sq_nonneg η))
  have hne : 1 + a * η ^ 2 ≠ 0 := hpos.ne'
  constructor
  · have h := ((hasDerivAt_id' η).const_mul (8 * a)).div
      ((((hasDerivAt_id' η).pow 2).const_mul a).const_add 1 |>.pow 2) (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    field_ring
  · unfold jetStream; field_ring

/-- Eqs. (5.90) and (5.100)–(5.102): the axial velocity `U = (νT/x)F′/η` is
`(8aνT/x)(1 + aη²)⁻²`, so `U₀ = 8aνT/x` and the profile is (5.102). -/
theorem jetStream_velocity (a η νT x : ℝ) (hη : η ≠ 0) :
    νT / x * ((8 * a * η / (1 + a * η ^ 2) ^ 2) / η) = 8 * a * νT / x * jetProfile a η := by
  unfold jetProfile
  have h1 : η * η⁻¹ = 1 := mul_inv_cancel₀ hη
  simp only [div_eq_mul_inv]
  linear_combination (8 * a * νT * x⁻¹ * ((1 + a * η ^ 2) ^ 2)⁻¹) * h1

/-- Eqs. (5.84), (5.103)–(5.104): with `a = (√2 − 1)/S²`, `U₀ = 8aνT/x`, and `r½ = Sx`, the
normalized turbulent viscosity `ν̂T = νT/(U₀r½)` satisfies `S = 8(√2 − 1)ν̂T`. -/
theorem jet_spreading_viscosity (S νT x : ℝ) (hS : S ≠ 0) (hν : νT ≠ 0) (hx : x ≠ 0) :
    S = 8 * (Real.sqrt 2 - 1) * (νT / (8 * ((Real.sqrt 2 - 1) / S ^ 2) * νT / x * (S * x))) := by
  have hs : Real.sqrt 2 - 1 ≠ 0 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  field_ring

/-! ### The plane jet -/

/-- `tanh` as a quotient, with its derivative `sech²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt (fun s => sinh s / cosh s) (1 / cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  refine h.congr_deriv ?_
  rw [show cosh x * cosh x - sinh x * sinh x = 1 by linear_combination Real.cosh_sq x]

/-- The scaled stream function of the plane jet, Eq. (5.195): `F = (1/α) tanh(αξ)`. -/
noncomputable def planeF (α ξ : ℝ) : ℝ := sinh (α * ξ) / cosh (α * ξ) / α

/-- Eqs. (5.194)–(5.196): `F′ = 1 − (αF)²`, and `F′ = sech²(αξ)` is the profile (5.187). -/
theorem planeF_ode (α ξ : ℝ) (hα : α ≠ 0) :
    HasDerivAt (planeF α) (1 / cosh (α * ξ) ^ 2) ξ ∧
      1 / cosh (α * ξ) ^ 2 = 1 - (α * planeF α ξ) ^ 2 := by
  constructor
  · have h := ((hasDerivAt_tanh (α * ξ)).comp ξ ((hasDerivAt_id' ξ).const_mul α)).div_const α
    refine h.congr_deriv ?_
    have hc0 : cosh (α * ξ) ≠ 0 := (cosh_pos (α * ξ)).ne'
    field_ring
  · have hc := Real.cosh_sq (α * ξ)
    have hc0 : cosh (α * ξ) ≠ 0 := (cosh_pos (α * ξ)).ne'
    have hF : α * planeF α ξ = sinh (α * ξ) / cosh (α * ξ) := by unfold planeF; field_ring
    rw [hF, div_pow, eq_sub_iff_add_eq, div_add_div_same, div_eq_one_iff_eq (pow_ne_zero 2 hc0)]
    linear_combination -hc

/-- Eqs. (5.192)–(5.193): `F′ = 1 − (αF)²` with `α² = S/(4ν̂T)` is the twice-integrated
momentum equation `¼SF² = ν̂T(1 − F′)`. -/
theorem planeProfile_eq (S νT α F F' : ℝ) (hν : νT ≠ 0) (hα : α ^ 2 = S / (4 * νT))
    (hF : F' = 1 - (α * F) ^ 2) :
    1 / 4 * S * F ^ 2 = -νT * F' + νT := by
  rw [hF, mul_pow, hα]; field_ring

/-- Eqs. (5.197)–(5.198): `sech²(α) = ½` for `α = ln(1 + √2) ≈ 0.88`. -/
theorem plane_alpha : 1 / cosh (Real.log (1 + Real.sqrt 2)) ^ 2 = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + Real.sqrt 2 := by positivity
  have hinv : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination h2)
  have hc : cosh (Real.log (1 + Real.sqrt 2)) = Real.sqrt 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hp, ← hinv]; ring
  rw [hc, h2]

/-- Eq. (5.199): `S = 4[ln(1 + √2)]² ν̂T` (from (5.193) with `α = ln(1 + √2)`). -/
theorem plane_spreading (S νT : ℝ) (hν : νT ≠ 0)
    (hα : Real.log (1 + Real.sqrt 2) ^ 2 = S / (4 * νT)) :
    S = 4 * Real.log (1 + Real.sqrt 2) ^ 2 * νT := by
  rw [hα]; field_ring

/-! ### The temporal mixing layer -/

/-- Eqs. (5.223)–(5.225): with `σ² = ν̂T/S`, the Gaussian `f′ = e^{−ξ²/(2σ²)}/(σ√(2π))` (the
derivative of `½ erf(ξ/(σ√2))`) satisfies `Sξf′ = −ν̂T f″`. -/
theorem mixing_ode (S νT σ ξ : ℝ) (hσ : 0 < σ) (hS : S ≠ 0) (hσ2 : σ ^ 2 = νT / S) :
    HasDerivAt (fun s => exp (-(s ^ 2) / (2 * σ ^ 2)) / (σ * sqrt (2 * π)))
        (-(ξ / σ ^ 2) * (exp (-(ξ ^ 2) / (2 * σ ^ 2)) / (σ * sqrt (2 * π)))) ξ ∧
      S * ξ * (exp (-(ξ ^ 2) / (2 * σ ^ 2)) / (σ * sqrt (2 * π)))
        = -νT * (-(ξ / σ ^ 2) * (exp (-(ξ ^ 2) / (2 * σ ^ 2)) / (σ * sqrt (2 * π)))) := by
  have hνT : νT = S * σ ^ 2 := by rw [hσ2]; field_ring
  have hs : 0 < sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hs' : sqrt (2 * π) ≠ 0 := hs.ne'
  have hσ' : σ ≠ 0 := hσ.ne'
  constructor
  · have h := ((((hasDerivAt_id' ξ).pow 2).neg.div_const (2 * σ ^ 2)).exp).div_const
      (σ * sqrt (2 * π))
    refine h.congr_deriv ?_
    field_ring
  · rw [hνT]; field_ring

/-- Eq. (5.228): the peak shear stress `−g(0) = ν̂T f′(0) = Sσ/√(2π)`. -/
theorem mixing_stress (S νT σ : ℝ) (hσ : 0 < σ) (hσ2 : σ ^ 2 = νT / S) (hS : S ≠ 0) :
    νT * (exp (-(0 ^ 2) / (2 * σ ^ 2)) / (σ * sqrt (2 * π))) = S * σ / sqrt (2 * π) := by
  have hνT : νT = S * σ ^ 2 := by rw [hσ2]; field_ring
  have hs : 0 < sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hs' : sqrt (2 * π) ≠ 0 := hs.ne'
  have hσ' : σ ≠ 0 := hσ.ne'
  have e0 : exp (-((0 : ℝ) ^ 2) / (2 * σ ^ 2)) = 1 := by simp
  rw [hνT, e0]; field_ring

/-! ### The plane and axisymmetric wakes -/

/-- Eqs. (5.238), (5.240)–(5.241), (5.249)–(5.251): the Gaussian `f = exp(−αξ²)` with
`α = S/(2ν̂T)` satisfies `ν̂T f′ = −Sξf` (i.e. `g = −Sξf` with `g = ν̂T f′`). -/
theorem wake_ode (S νT ξ : ℝ) (hν : νT ≠ 0) :
    HasDerivAt (fun s => exp (-(S / (2 * νT)) * s ^ 2))
        (-(S / νT) * ξ * exp (-(S / (2 * νT)) * ξ ^ 2)) ξ ∧
      νT * (-(S / νT) * ξ * exp (-(S / (2 * νT)) * ξ ^ 2)) = -S * ξ * exp (-(S / (2 * νT)) * ξ ^ 2) := by
  constructor
  · have h := (((hasDerivAt_id' ξ).pow 2).const_mul (-(S / (2 * νT)))).exp
    refine h.congr_deriv ?_
    field_ring
  · field_ring

/-- Eqs. (5.241) and (5.252): `f(1) = ½` requires `α = ln 2`, i.e. `S = 2 ln 2 ν̂T`. -/
theorem wake_alpha (α : ℝ) : exp (-α * 1 ^ 2) = 1 / 2 ↔ α = Real.log 2 := by
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_exp, one_div, Real.log_inv] at this
    linarith
  · rintro rfl
    rw [one_pow, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Exercise 5.39, Eq. (5.257), in its corrected form (with `2ξf`, as in Pope's corrections
list): for the self-similar axisymmetric wake, `⟨U⟩ = U_c − U_s f(ξ)`, `ξ = r/r½`,
`⟨uv⟩ = U_s²g(ξ)`, the boundary-layer equation `U_c ∂⟨U⟩/∂x = −(1/r) ∂(r⟨uv⟩)/∂r` (5.253), with
`∂⟨U⟩/∂x = −f dU_s/dx + (U_s/r½)(dr½/dx)ξf′` and `(1/r) ∂(r⟨uv⟩)/∂r = U_s²(ξg)′/(r½ξ)`
(`G = (ξg)′`), becomes `−S(2ξf + ξ²f′) = (ξg)′` with `S = (U_c/U_s) dr½/dx`, by the decay law
`(r½U_c/U_s²) dU_s/dx = −2S` (5.255). -/
theorem axiWake_similarity (Uc Us rh Us' rh' f f' ξ G : ℝ) (hs : Us ≠ 0) (hr : rh ≠ 0)
    (hξ : ξ ≠ 0) (h255 : rh * Uc / Us ^ 2 * Us' = -2 * (Uc / Us * rh')) :
    Uc * (-f * Us' + Us / rh * rh' * ξ * f') = -(Us ^ 2 * G / (rh * ξ))
      ↔ -(Uc / Us * rh') * (2 * ξ * f + ξ ^ 2 * f') = G := by
  have hc : Us ^ 2 / (rh * ξ) ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero hr hξ)
  have key : Uc * (-f * Us' + Us / rh * rh' * ξ * f')
      = Us ^ 2 / (rh * ξ) * (Uc / Us * rh' * (2 * ξ * f + ξ ^ 2 * f')) := by
    linear_combination (norm := skip) (-(f * Us ^ 2 / rh)) * h255
    field_ring
  constructor
  · intro h
    have h2 : Us ^ 2 / (rh * ξ) * (Uc / Us * rh' * (2 * ξ * f + ξ ^ 2 * f') + G) = 0 := by
      linear_combination h - key
    linear_combination -((mul_eq_zero.mp h2).resolve_left hc)
  · intro h
    linear_combination key - Us ^ 2 / (rh * ξ) * h

/-- Exercise 5.39, Eq. (5.258): `−S(2ξf + ξ²f′) = (−Sξ²f)′`, so integrating
`−S(2ξf + ξ²f′) = (ξg)′` (`axiWake_similarity`) from the axis gives `ξg = −Sξ²f`, i.e.
`g = −Sξf`. -/
theorem axiWake_integrate (S : ℝ) {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun s => -S * s ^ 2 * f s) (-S * (2 * ξ * f ξ + ξ ^ 2 * f')) ξ := by
  have h := (((hasDerivAt_id' ξ).pow 2).const_mul (-S)).mul hf
  refine h.congr_deriv ?_
  field_ring

/-- Exercise 5.39, Eqs. (5.259)–(5.260): `f = exp(−ξ² ln 2)` satisfies `ν̂T f′ = −Sξf` when
`S = 2 ln 2 ν̂T`, and `f(1) = ½`. -/
theorem axiWake_ode (νT ξ : ℝ) :
    HasDerivAt (fun s => exp (-(s ^ 2) * Real.log 2))
        (-(2 * Real.log 2) * ξ * exp (-(ξ ^ 2) * Real.log 2)) ξ ∧
      νT * (-(2 * Real.log 2) * ξ * exp (-(ξ ^ 2) * Real.log 2))
        = -(2 * Real.log 2 * νT) * ξ * exp (-(ξ ^ 2) * Real.log 2) ∧
      exp (-(1 ^ 2) * Real.log 2) = 1 / 2 := by
  refine ⟨?_, by ring, ?_⟩
  · have h := ((((hasDerivAt_id' ξ).pow 2).neg).mul_const (Real.log 2)).exp
    refine h.congr_deriv ?_
    field_ring
  · rw [one_pow, neg_mul, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-! ### Homogeneous shear flow and grid turbulence -/

/-- Eqs. (5.261)–(5.263): with `dk/dt = P − ε`, the normalized growth rate is
`(τ/k) dk/dt = P/ε − 1` (`τ = k/ε`); if `P/ε` and `Sk/ε` are constant, `k` grows exponentially,
`k = k₀ exp(λSt)` with `λ = (P/ε − 1)/(Sk/ε)`. -/
theorem shear_growth (k0 lam S t : ℝ) :
    HasDerivAt (fun t => k0 * exp (lam * S * t)) (lam * S * (k0 * exp (lam * S * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (lam * S)).exp).const_mul k0
  refine h.congr_deriv ?_
  ring

theorem shear_growth_rate (k P ε : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    k / ε / k * (P - ε) = P / ε - 1 := by field_ring

/-- Eqs. (5.274)–(5.277): the power-law decay `k = k₀(t/t₀)⁻ⁿ` with `dk/dt = −ε` requires
`ε = (nk₀/t₀)(t/t₀)^{−(n+1)}`, i.e. `ε = nk/t`. -/
theorem grid_decay (k0 t0 n t : ℝ) (ht0 : 0 < t0) (ht : 0 < t) :
    HasDerivAt (fun t => k0 * (t / t0) ^ (-n)) (-(n * k0 / t0 * (t / t0) ^ (-n - 1))) t ∧
      n * k0 / t0 * (t / t0) ^ (-n - 1) = n * (k0 * (t / t0) ^ (-n)) / t := by
  have hpos : 0 < t / t0 := div_pos ht ht0
  constructor
  · have h := (((hasDerivAt_id' t).div_const t0).rpow_const (p := -n) (Or.inl hpos.ne')).const_mul k0
    refine h.congr_deriv ?_
    field_ring
  · rw [Real.rpow_sub hpos, Real.rpow_one]
    field_ring

/-! ### Scalar profile in the plane wake -/

/-- Eqs. (5.291)–(5.293): `ϕ = exp(−βξ²)` with `β = SσT/(2ν̂T)` has `ϕ′ = −2βξϕ`, so the
once-integrated form `−Sξϕ = (ν̂T/σT)ϕ′` of `−S(ξϕ)′ = (ν̂T/σT)ϕ″` (5.291) holds. -/
theorem scalar_wake (S νT σT ξ : ℝ) (hν : νT ≠ 0) (hσ : σT ≠ 0) :
    HasDerivAt (fun s => exp (-(S * σT / (2 * νT)) * s ^ 2))
        (-(S * σT / νT) * ξ * exp (-(S * σT / (2 * νT)) * ξ ^ 2)) ξ ∧
      -S * ξ * exp (-(S * σT / (2 * νT)) * ξ ^ 2)
        = νT / σT * (-(S * σT / νT) * ξ * exp (-(S * σT / (2 * νT)) * ξ ^ 2)) := by
  constructor
  · have h := (((hasDerivAt_id' ξ).pow 2).const_mul (-(S * σT / (2 * νT)))).exp
    refine h.congr_deriv ?_
    field_ring
  · field_ring

/-- Eqs. (5.294)–(5.295): the scalar profile `exp(−ξ² σT ln 2)` (velocity half-width at
`ξ = 1`) has its own half-width `ξ½` with `σT = 1/ξ½²`. -/
theorem scalar_prandtl (σT ξh : ℝ) (hξ : ξh ≠ 0)
    (h : exp (-(ξh ^ 2) * σT * Real.log 2) = 1 / 2) : σT = 1 / ξh ^ 2 := by
  have h1 := congrArg Real.log h
  rw [Real.log_exp, one_div, Real.log_inv] at h1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h2 : ξh ^ 2 * σT = 1 := by
    have h3 : (ξh ^ 2 * σT - 1) * Real.log 2 = 0 := by linear_combination (-1 : ℝ) * h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 hl
  rw [eq_div_iff (pow_ne_zero 2 hξ)]
  linarith

/-! ### The viscous superlayer -/

/-- Eqs. (5.307)–(5.308): `φ = φ₀ exp(−s/Λ)` solves `−uₑ dφ/ds = Γ d²φ/ds²` with `Λ = Γ/uₑ`. -/
theorem superlayer (φ0 Γ ue s : ℝ) (hΓ : Γ ≠ 0) :
    HasDerivAt (fun s => φ0 * exp (-s / (Γ / ue))) (-(ue / Γ) * (φ0 * exp (-s / (Γ / ue)))) s ∧
      -ue * (-(ue / Γ) * (φ0 * exp (-s / (Γ / ue))))
        = Γ * ((ue / Γ) ^ 2 * (φ0 * exp (-s / (Γ / ue)))) := by
  constructor
  · have h := (((hasDerivAt_id' s).neg.div_const (Γ / ue)).exp).const_mul φ0
    refine h.congr_deriv ?_
    have e : (-1 : ℝ) / (Γ / ue) = -(ue / Γ) := by
      rw [div_div_eq_mul_div]
      ring
    rw [e]
    ring
  · field_ring

end PopeTF.Ch05
