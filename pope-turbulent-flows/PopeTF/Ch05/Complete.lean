import PopeTF.Ch05.Budgets
import PopeTF.Ch05.Cylindrical
import PopeTF.Ch04.MeanFlow
import PopeTF.Ch03.Complete

/-!
# The remaining results on free shear flows (Pope, Chapter 5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The results of Chapter 5 not formalized in the other files of the chapter, grouped by flow:
boundary-layer equations derived from the Reynolds equations, the round jet, the plane jet,
the mixing layer, wakes, and grid turbulence and scalars.

## Main results

Boundary-layer equations derived from the Reynolds equations:
* `planar_momentum` — the mean axial and lateral momentum equations of a statistically
  stationary, statistically two-dimensional flow, Eqs. (5.50)–(5.51).
* `planar_scalar_bl` — the boundary-layer equation of the mean of a conserved passive scalar,
  Eq. (5.278).
* `irrotational_normal_stresses` — `⟨v²⟩ = ⟨u²⟩ + ⟨w²⟩` in the irrotational non-turbulent flow
  outside the temporal mixing layer, Exercise 5.45, Eq. (5.310).

The round jet:
* `roundJet_axial_stress_gradient` — the scaled axial-stress gradient
  `(r½/U₀²) d⟨u²⟩₀/dx = −2S⟨u²⟩₀/U₀²`, Eq. (5.61).
* `roundJet_similarity` — the self-similar boundary-layer equation
  `ξf̄²A − f̄′I(A + 2B) = −(ξḡ)′`, Eq. (5.71).
* `roundJet_V` — the scaled lateral velocity from the continuity equation, Eq. (5.78).
* `roundJet_lhs_deriv`, `roundJet_ode_93` — the left-hand side of the self-similar round-jet
  equation (5.93) is `(−FF′/η)′`, and every solution of its integral `FF′ = F′ − ηF″` (5.94)
  satisfies (5.93), Eqs. (5.93)–(5.94).
* `roundJet_timescales` — the mean flight time, the entrainment rate and the axial strain rate
  normalized by `τ₀ = r½/U₀`, Exercise 5.23, Eq. (5.158).

The plane jet:
* `planeJet_similarity` — the self-similar boundary-layer equation
  `½(dy½/dx)[f̄² + f̄′∫₀^ξ f̄ dξ] = ḡ′`, Eq. (5.183).
* `planeJet_uniform_viscosity`, `planeJet_identity` — the equation with uniform turbulent
  viscosity, `½S[(F′)² + FF″] = −ν̂T F‴`, and `(F′)² + FF″ = (FF′)′ = ½(F²)″`,
  Eqs. (5.188)–(5.191).
* `plane_reynolds` — the turbulent Reynolds number `R_T = 4[ln(1 + √2)]²/S` (≈ 31 for
  `S ≈ 0.1`), Eq. (5.200).

The mixing layer:
* `mixing_208_218` — the two forms of the self-similar mixing-layer equation are the same
  equation, Eqs. (5.208), (5.218).
* `mixing_small_velocity_ratio` — the limit `U_s/U_c → 0` at fixed spreading parameter,
  `Sξf′ = g′`, Eq. (5.211).
* `mixing_dUdx` — the axial derivative of the self-similar mean velocity, Eq. (5.212).
* `mixingV`, `mixing_V` — the scaled lateral velocity, the continuity equation it satisfies and
  its limits in the two streams, Eqs. (5.213)–(5.214).
* `mixing_bl_similarity` — the self-similar boundary-layer equation, Eq. (5.215).
* `mixing_ybar`, `mixing_218` — the location `ȳ(x)` of the peak shear stress and the resulting
  form of the self-similar equation, Eqs. (5.217)–(5.218).
* `mixing_entrainment` — the entrainment velocity `V_{y=−∞}`, Eq. (5.219).
* `mixing_integral_constraint` — the integral constraint on the self-similar profile,
  Eq. (5.220).
* `mixing_symmetric_entrainment` — the entrainment for a symmetric profile such as the error
  function, Eqs. (5.221)–(5.222).
* `errorFn_strictMono`, `mixing_sigma` — `erf` is strictly increasing, so the 10%–90% thickness
  determines the width `σ ≈ 0.3902` of the error-function profile, Eq. (5.226).
* `mixing_peak_stress` — the peak shear stress `−g(0) = S∫₀^∞(½ − f) dξ` of the temporal mixing
  layer, Eq. (5.227).

Wakes:
* `wakeUs`, `IsWakeHalfWidth`, `wakeDefect`, `wake_U`, `wakeDefect_values` — the characteristic
  velocity difference, the half-width and the self-similar velocity defect of the plane wake,
  Eqs. (5.229)–(5.232).
* `wake_dUdx`, `wake_scaled_dUdx`, `wake_similarity` — the self-similar plane-wake equation
  `S(ξf)′ = −g′`, Eqs. (5.244)–(5.248).
* `axiWakeDeficit`, `axiWake_deficit_conserved`, `axiWakeDeficit_selfSimilar`,
  `axiWake_decay` — the momentum deficit of the axisymmetric wake, its conservation, and the
  decay law `(r½U_c/U_s²) dU_s/dx = −2S`, Exercise 5.38, Eqs. (5.253)–(5.256).

Grid turbulence and scalars:
* `gridDecayLaw`, `gridDecayLaw_time` — the power-law decay of grid turbulence in the laboratory
  frame and as a temporal decay, Eq. (5.273).
* `isoscalarSurface`, `isoscalarSurface_disjoint` — isoscalar surfaces of different values are
  disjoint, Eq. (5.285).
* `scalarWake_conserved`, `scalarWake_decay`, `scalarWake_dphidx`, `scalarWake_flux`,
  `scalarWake_equation` — the conserved scalar in the plane wake and its self-similar equation
  `−S(ξϕ)′ = (ν̂_T/σ_T)ϕ″`, Exercise 5.43, Eqs. (5.286)–(5.291).
-/

noncomputable section

namespace PopeTF.Ch05

open FieldCalculus Filter Topology MeasureTheory

/-! ### Boundary-layer equations from the Reynolds equations -/

section Fields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) (A : ReynoldsAvg K)

/-- Eqs. (5.50)–(5.51): for a statistically stationary, statistically two-dimensional flow (the
time derivative and the `z`-derivative of every mean vanish, and `⟨W⟩ = 0`), the Reynolds
equations (4.12) reduce to the mean axial (`j = 0`, Eq. (5.50)) and lateral (`j = 1`,
Eq. (5.51)) momentum equations
`⟨U⟩∂⟨Uⱼ⟩/∂x + ⟨V⟩∂⟨Uⱼ⟩/∂y = ν(∂²/∂x² + ∂²/∂y²)⟨Uⱼ⟩ − (1/ρ)∂⟨p⟩/∂xⱼ − ∂⟨uuⱼ⟩/∂x − ∂⟨vuⱼ⟩/∂y`. -/
theorem planar_momentum {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (hst : ∀ f, K.dt (A.avg f) = 0) (hz : ∀ f, K.dx 2 (A.avg f) = 0) (hW : A.avg (U 2) = 0)
    (j : Fin 3) :
    A.avg (U 0) * K.dx 0 (A.avg (U j)) + A.avg (U 1) * K.dx 1 (A.avg (U j))
      = cst ν * (K.dx 0 (K.dx 0 (A.avg (U j))) + K.dx 1 (K.dx 1 (A.avg (U j))))
        - cst ρ⁻¹ * K.dx j (A.avg p)
        - K.dx 0 (A.avg (A.fl (U 0) * A.fl (U j))) - K.dx 1 (A.avg (A.fl (U 1) * A.fl (U j))) := by
  have hr := Ch04.reynolds_eq K A h j
  simp only [FieldCalculus.lap, Fin.sum_univ_three] at hr
  have h1 := hst (U j)
  have h3 : K.dx 2 (K.dx 2 (A.avg (U j))) = 0 := by rw [hz, map_zero]
  have h4 := hz (A.fl (U 2) * A.fl (U j))
  linear_combination hr - h1 - K.dx 2 (A.avg (U j)) * hW + cst ν * h3 - h4

/-- Eq. (5.278): for a statistically stationary, two-dimensional flow the mean of a conserved
passive scalar obeys (4.41); dropping the streamwise diffusion terms `Γ∂²⟨φ⟩/∂x²` and
`∂⟨uφ′⟩/∂x` (the boundary-layer approximation, hypothesis `hbl`) leaves
`⟨U⟩∂⟨φ⟩/∂x + ⟨V⟩∂⟨φ⟩/∂y = Γ∂²⟨φ⟩/∂y² − ∂⟨vφ′⟩/∂y`. -/
theorem planar_scalar_bl {Γ : ℝ} {U : Fin 3 → F} {φ : F} (hU : K.div U = 0)
    (h : K.IsScalar Γ U φ) (hst : ∀ f, K.dt (A.avg f) = 0) (hz : ∀ f, K.dx 2 (A.avg f) = 0)
    (hW : A.avg (U 2) = 0)
    (hbl : K.dx 0 (cst Γ * K.dx 0 (A.avg φ) - A.avg (A.fl (U 0) * A.fl φ)) = 0) :
    A.avg (U 0) * K.dx 0 (A.avg φ) + A.avg (U 1) * K.dx 1 (A.avg φ)
      = cst Γ * K.dx 1 (K.dx 1 (A.avg φ)) - K.dx 1 (A.avg (A.fl (U 1) * A.fl φ)) := by
  have hm := Ch04.mean_scalar_eq K A hU h
  simp only [Fin.sum_univ_three] at hm
  have h1 : K.dx 1 (cst Γ * K.dx 1 (A.avg φ) - A.avg (A.fl (U 1) * A.fl φ))
      = cst Γ * K.dx 1 (K.dx 1 (A.avg φ)) - K.dx 1 (A.avg (A.fl (U 1) * A.fl φ)) := by
    rw [map_sub, K.dx_cst_mul]
  have h2 : K.dx 2 (cst Γ * K.dx 2 (A.avg φ) - A.avg (A.fl (U 2) * A.fl φ)) = 0 := by
    rw [hz, mul_zero, zero_sub, map_neg, hz, neg_zero]
  linear_combination hm - hst φ - K.dx 2 (A.avg φ) * hW + hbl + h1 + h2

end Fields

/-- Exercise 5.45, Eq. (5.310): in the irrotational non-turbulent flow outside the temporal mixing
layer (statistically homogeneous in `x` and `z`) the `y`-component of the Corrsin–Kistler
equation (4.30) reads `d⟨v²⟩/dy = d(½⟨q²⟩)/dy`, `q² = u² + v² + w²`; as all the stresses vanish
far from the layer, `⟨v²⟩ − ½⟨q²⟩ = 0`, i.e. `⟨v²⟩ = ⟨u²⟩ + ⟨w²⟩`. -/
theorem irrotational_normal_stresses (uu vv ww duu dvv dww : ℝ → ℝ)
    (hu : ∀ y, HasDerivAt uu (duu y) y) (hv : ∀ y, HasDerivAt vv (dvv y) y)
    (hw : ∀ y, HasDerivAt ww (dww y) y) (hCK : ∀ y, dvv y = (duu y + dvv y + dww y) / 2)
    (hlim : Tendsto (fun y => vv y - (uu y + vv y + ww y) / 2) atTop (𝓝 0)) (y : ℝ) :
    vv y = uu y + ww y := by
  have hd : ∀ s, HasDerivAt (fun s => vv s - (uu s + vv s + ww s) / 2) 0 s := by
    intro s
    refine ((hv s).sub ((((hu s).add (hv s)).add (hw s)).div_const 2)).congr_deriv ?_
    rw [sub_eq_zero]
    exact hCK s
  have hc : ∀ a, vv a - (uu a + vv a + ww a) / 2 = vv y - (uu y + vv y + ww y) / 2 :=
    fun a => is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      a y
  have hT : Tendsto (fun s => vv s - (uu s + vv s + ww s) / 2) atTop
      (𝓝 (vv y - (uu y + vv y + ww y) / 2)) := by
    refine tendsto_const_nhds.congr ?_
    intro a
    exact (hc a).symm
  have h0 := tendsto_nhds_unique hT hlim
  linarith

/-! ### The round jet -/

/-- Eq. (5.61): in the self-similar round jet the centerline values decay as `U₀ ∝ x⁻¹`
(`dU₀/dx = −U₀/x`), `r½ = Sx`, and `⟨u²⟩₀ = cU₀²`; then `d⟨u²⟩₀/dx = −2cU₀²/x` and the scaled
axial-stress gradient is `(r½/U₀²) d⟨u²⟩₀/dx = −2S⟨u²⟩₀/U₀²` (≈ −0.014 with the measured `S` and
`⟨u²⟩₀/U₀²`). -/
theorem roundJet_axial_stress_gradient (U0 : ℝ → ℝ) (S c x : ℝ) (hx : x ≠ 0) (hU : U0 x ≠ 0)
    (hU0 : HasDerivAt U0 (-(U0 x / x)) x) :
    HasDerivAt (fun y => c * U0 y ^ 2) (-2 * c * U0 x ^ 2 / x) x ∧
      S * x / U0 x ^ 2 * (-2 * c * U0 x ^ 2 / x) = -2 * S * (c * U0 x ^ 2 / U0 x ^ 2) := by
  refine ⟨((hU0.pow 2).const_mul c).congr_deriv ?_, by field_ring⟩
  field_ring

/-- Eq. (5.71): substituting the self-similar forms (5.76)–(5.78) — with `A = (r½/U₀)dU₀/dx`,
`B = dr½/dx`, `(r½/U₀)∂⟨U⟩/∂x = f̄A − ξf̄′B`, `(r½/U₀)∂⟨U⟩/∂r = f̄′`,
`⟨V⟩/U₀ = ξf̄B − (A + 2B)ξ⁻¹∫₀^ξ ξ̂f̄ dξ̂` (`I` the integral), and `⟨uv⟩ = U₀²ḡ`, so that
`(1/r)∂(r⟨uv⟩)/∂r = U₀²(ξḡ)′/(r½ξ)` (`G` = `(ξḡ)′`) — into the boundary-layer equation (5.58)
gives `ξf̄²A − f̄′I(A + 2B) = −(ξḡ)′`. -/
theorem roundJet_similarity (U0 rh A B ξ f f' I G : ℝ) (hU : U0 ≠ 0) (hr : rh ≠ 0)
    (hξ : ξ ≠ 0) :
    U0 * f * (U0 / rh * (f * A - ξ * f' * B))
        + U0 * (ξ * f * B - (A + 2 * B) * I / ξ) * (U0 * f' / rh) = -(U0 ^ 2 * G / (rh * ξ))
      ↔ ξ * f ^ 2 * A - f' * I * (A + 2 * B) = -G := by
  have hc : U0 ^ 2 / (rh * ξ) ≠ 0 := div_ne_zero (pow_ne_zero 2 hU) (mul_ne_zero hr hξ)
  have key : U0 * f * (U0 / rh * (f * A - ξ * f' * B))
      + U0 * (ξ * f * B - (A + 2 * B) * I / ξ) * (U0 * f' / rh) + U0 ^ 2 * G / (rh * ξ)
      = U0 ^ 2 / (rh * ξ) * (ξ * f ^ 2 * A - f' * I * (A + 2 * B) + G) := by
    field_ring
  constructor
  · intro h
    have h2 : U0 ^ 2 / (rh * ξ) * (ξ * f ^ 2 * A - f' * I * (A + 2 * B) + G) = 0 := by
      linear_combination h - key
    linear_combination (mul_eq_zero.mp h2).resolve_left hc
  · intro h
    linear_combination key + U0 ^ 2 / (rh * ξ) * h

/-- Eq. (5.78) (Exercise 5.12): integrating the continuity equation, the scaled lateral velocity
`⟨V⟩/U₀ = −ξ⁻¹∫₀^ξ ξ̂ (r½/U₀)∂⟨U⟩/∂x dξ̂` with `(r½/U₀)∂⟨U⟩/∂x = f̄A − ξ̂f̄′B` (Eq. (5.76)) is,
after an integration by parts, `ξf̄B − (A + 2B)ξ⁻¹∫₀^ξ ξ̂f̄ dξ̂`. -/
theorem roundJet_V (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f)
    (hf'c : Continuous f') (A B ξ : ℝ) (hξ : ξ ≠ 0) :
    -(1 / ξ) * ∫ s in (0 : ℝ)..ξ, s * (f s * A - s * f' s * B)
      = ξ * f ξ * B - (A + 2 * B) * (1 / ξ) * ∫ s in (0 : ℝ)..ξ, s * f s := by
  have hu : ∀ s ∈ Set.uIcc (0 : ℝ) ξ, HasDerivAt (fun s : ℝ => s * s) (2 * s) s := fun s _ =>
    ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).congr_deriv (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun s _ => hf s)
    ((continuous_const.mul continuous_id').intervalIntegrable 0 ξ) (hf'c.intervalIntegrable 0 ξ)
  have i1 : IntervalIntegrable (fun s => s * f s * A) volume 0 ξ :=
    ((continuous_id'.mul hfc).mul continuous_const).intervalIntegrable 0 ξ
  have i2 : IntervalIntegrable (fun s => s * s * f' s * B) volume 0 ξ :=
    (((continuous_id'.mul continuous_id').mul hf'c).mul continuous_const).intervalIntegrable 0 ξ
  have e1 : ∫ s in (0 : ℝ)..ξ, s * (f s * A - s * f' s * B)
      = (∫ s in (0 : ℝ)..ξ, s * f s * A) - ∫ s in (0 : ℝ)..ξ, s * s * f' s * B := by
    rw [← intervalIntegral.integral_sub i1 i2]
    congr 1
    funext s
    ring
  have e2 : ∫ s in (0 : ℝ)..ξ, s * f s * A = (∫ s in (0 : ℝ)..ξ, s * f s) * A :=
    intervalIntegral.integral_mul_const _ _
  have e3 : ∫ s in (0 : ℝ)..ξ, s * s * f' s * B = (∫ s in (0 : ℝ)..ξ, s * s * f' s) * B :=
    intervalIntegral.integral_mul_const _ _
  have e4 : ∫ s in (0 : ℝ)..ξ, 2 * s * f s = 2 * ∫ s in (0 : ℝ)..ξ, s * f s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [e1, e2, e3, hibp, e4]
  field_ring

/-- Eq. (5.93): the left-hand side `FF′/η² − F′²/η − FF″/η` of the self-similar round-jet
equation is `(−FF′/η)′`. -/
theorem roundJet_lhs_deriv {F F' F'' : ℝ → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hF : HasDerivAt F (F' η) η) (hF' : HasDerivAt F' (F'' η) η) :
    HasDerivAt (fun s => -(F s * F' s / s))
      (F η * F' η / η ^ 2 - F' η ^ 2 / η - F η * F'' η / η) η := by
  have h := ((hF.mul hF').div (hasDerivAt_id' η) hη).neg
  refine h.congr_deriv ?_
  field_ring

/-- Eqs. (5.93)–(5.94): since the left-hand side of (5.93) is `(−FF′/η)′`, Eq. (5.93),
`FF′/η² − F′²/η − FF″/η = (F″ − F′/η)′`, integrates to `FF′ = F′ − ηF″` (5.94) (the constant
vanishing by (5.92)); conversely every solution of (5.94) — such as `F = 4aη²/(1 + aη²)`, see
`jetF_ode_deriv` — satisfies (5.93), where `(F″ − F′/η)′ = F‴ − (F″η − F′)/η²`. -/
theorem roundJet_ode_93 {F F' F'' : ℝ → ℝ} {F''' η : ℝ} (hη : η ≠ 0)
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : ∀ s, HasDerivAt F' (F'' s) s)
    (hF'' : HasDerivAt F'' F''' η) (h94 : ∀ s, F s * F' s = F' s - s * F'' s) :
    F η * F' η / η ^ 2 - F' η ^ 2 / η - F η * F'' η / η
      = F''' - (F'' η * η - F' η) / η ^ 2 := by
  have h1 := roundJet_lhs_deriv hη (hF η) (hF' η)
  have h2 : HasDerivAt (fun s => F'' s - F' s / s) (F''' - (F'' η * η - F' η * 1) / η ^ 2) η :=
    hF''.sub ((hF' η).div (hasDerivAt_id' η) hη)
  have heq : (fun s => -(F s * F' s / s)) =ᶠ[𝓝 η] fun s => F'' s - F' s / s := by
    filter_upwards [eventually_ne_nhds hη] with s hs
    rw [h94 s]
    field_ring
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [h3, mul_one]

/-- Exercise 5.23, Eq. (5.158): in the self-similar round jet (`U₀ = B/x`, `r½ = Sx`, mass flow
rate `ṁ = c r½²U₀`, Eq. (5.68)), normalized by `τ₀ = r½/U₀`: the mean flight time
`τ_J = ½x/U₀` from the virtual origin is `τ_J/τ₀ = 1/(2S)` (≈ 5.3); the entrainment rate
`Ω_m = (U₀/ṁ)dṁ/dx` and the axial strain rate `Ω_A = |dU₀/dx|` satisfy `τ₀Ω_m = τ₀Ω_A = S`. -/
theorem roundJet_timescales (B S c x : ℝ) (hx : 0 < x) (hB : 0 < B) (hS : 0 < S) (hc : 0 < c) :
    1 / 2 * x / (B / x) / (S * x / (B / x)) = 1 / (2 * S) ∧
      HasDerivAt (fun x => c * (S * x) ^ 2 * (B / x)) (c * S ^ 2 * B) x ∧
      S * x / (B / x) * (B / x / (c * (S * x) ^ 2 * (B / x)) * (c * S ^ 2 * B)) = S ∧
      HasDerivAt (fun x => B / x) (-(B / x ^ 2)) x ∧ S * x / (B / x) * |-(B / x ^ 2)| = S := by
  have hx0 := hx.ne'
  have hB0 := hB.ne'
  have hS0 := hS.ne'
  have hc0 := hc.ne'
  have hlin : (fun x : ℝ => c * (S * x) ^ 2 * (B / x)) = fun x => c * S ^ 2 * B * x := by
    funext y
    rcases eq_or_ne y 0 with h | h
    · subst h
      simp
    · field_ring
  refine ⟨by field_ring, ?_, by field_ring, ?_, ?_⟩
  · rw [hlin]
    exact ((hasDerivAt_id' x).const_mul (c * S ^ 2 * B)).congr_deriv (mul_one _)
  · exact ((hasDerivAt_const x B).div (hasDerivAt_id' x) hx0).congr_deriv (by ring)
  · rw [abs_neg, abs_of_pos (by positivity)]
    field_ring

/-! ### The plane jet -/

/-- Eq. (5.183): for the self-similar plane jet, `⟨U⟩ = U₀f̄(ξ)`, `ξ = y/y½`, `⟨uv⟩ = U₀²ḡ`, with
`A = (y½/U₀)dU₀/dx = −½B` (momentum conservation, Eq. (5.181)) and `B = dy½/dx`; the scaled
derivatives are `(y½/U₀)∂⟨U⟩/∂x = f̄A − ξf̄′B`, `(y½/U₀)∂⟨U⟩/∂y = f̄′`, and continuity gives
`⟨V⟩/U₀ = ξf̄B − (A + B)∫₀^ξ f̄ dξ̂` (`I` the integral). The boundary-layer equation
`⟨U⟩∂⟨U⟩/∂x + ⟨V⟩∂⟨U⟩/∂y = −∂⟨uv⟩/∂y = −U₀²ḡ′/y½` (`G` = `ḡ′`) is then
`½(dy½/dx)[f̄² + f̄′∫₀^ξ f̄ dξ] = ḡ′`. -/
theorem planeJet_similarity (U0 yh A B ξ f f' I G : ℝ) (hU : U0 ≠ 0) (hy : yh ≠ 0)
    (hA : A = -(1 / 2) * B) :
    U0 * f * (U0 / yh * (f * A - ξ * f' * B)) + U0 * (ξ * f * B - (A + B) * I) * (U0 * f' / yh)
        = -(U0 ^ 2 * G / yh) ↔ 1 / 2 * B * (f ^ 2 + f' * I) = G := by
  have hc : U0 ^ 2 / yh ≠ 0 := div_ne_zero (pow_ne_zero 2 hU) hy
  subst hA
  have key : U0 * f * (U0 / yh * (f * (-(1 / 2) * B) - ξ * f' * B))
      + U0 * (ξ * f * B - (-(1 / 2) * B + B) * I) * (U0 * f' / yh) + U0 ^ 2 * G / yh
      = U0 ^ 2 / yh * (G - 1 / 2 * B * (f ^ 2 + f' * I)) := by
    ring
  constructor
  · intro h
    have h2 : U0 ^ 2 / yh * (G - 1 / 2 * B * (f ^ 2 + f' * I)) = 0 := by
      linear_combination h - key
    linear_combination -((mul_eq_zero.mp h2).resolve_left hc)
  · intro h
    linear_combination key - U0 ^ 2 / yh * h

/-- Eqs. (5.188)–(5.190): with a uniform turbulent viscosity, `ḡ = −ν̂T f̄′`, the self-similar
plane-jet equation (5.183) becomes `½S[f̄² + f̄′∫₀^ξ f̄ dξ] = −ν̂T f̄″` (5.188). With
`F(ξ) ≡ ∫₀^ξ f̄(s) ds` (5.189), `F′ = f̄` (so `F″ = f̄′`, `F‴ = f̄″`), and the equation reads
`½S[(F′)² + FF″] = −ν̂T F‴` (5.190). -/
theorem planeJet_uniform_viscosity (f f' f'' g g' : ℝ → ℝ) (hfc : Continuous f) (S νT : ℝ)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s) (hg : ∀ s, g s = -νT * f' s)
    (hg' : ∀ s, HasDerivAt g (g' s) s)
    (h183 : ∀ ξ, 1 / 2 * S * (f ξ ^ 2 + f' ξ * ∫ s in (0 : ℝ)..ξ, f s) = g' ξ) (ξ : ℝ) :
    1 / 2 * S * (f ξ ^ 2 + f' ξ * ∫ s in (0 : ℝ)..ξ, f s) = -νT * f'' ξ ∧
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f ξ) ξ ∧
      1 / 2 * S * (f ξ ^ 2 + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ) = -νT * f'' ξ := by
  have hgd : HasDerivAt g (-νT * f'' ξ) ξ := by
    have e : g = fun s => -νT * f' s := funext hg
    rw [e]
    exact (hf' ξ).const_mul (-νT)
  have h1 : 1 / 2 * S * (f ξ ^ 2 + f' ξ * ∫ s in (0 : ℝ)..ξ, f s) = -νT * f'' ξ := by
    rw [h183 ξ]
    exact (hg' ξ).unique hgd
  refine ⟨h1, (hfc.integral_hasStrictDerivAt 0 ξ).hasDerivAt, ?_⟩
  rw [mul_comm (∫ s in (0 : ℝ)..ξ, f s)]
  exact h1

/-- Eq. (5.191): `(F′)² + FF″ = (FF′)′ = ½(F²)″`. -/
theorem planeJet_identity {F F' : ℝ → ℝ} {F'' ξ : ℝ} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : HasDerivAt F' F'' ξ) :
    HasDerivAt (fun s => F s * F' s) (F' ξ ^ 2 + F ξ * F'') ξ ∧
      HasDerivAt (deriv fun t => F t ^ 2 / 2) (F' ξ ^ 2 + F ξ * F'') ξ := by
  have h1 : HasDerivAt (fun s => F s * F' s) (F' ξ ^ 2 + F ξ * F'') ξ :=
    ((hF ξ).mul hF').congr_deriv (by ring)
  refine ⟨h1, ?_⟩
  have e : (deriv fun t => F t ^ 2 / 2) = fun s => F s * F' s := by
    funext s
    rw [(((hF s).pow 2).div_const 2).deriv]
    field_ring
  rw [e]
  exact h1

/-- Eq. (5.200): from `S = 4[ln(1 + √2)]²ν̂T` (5.199), `R_T = 1/ν̂T = 4[ln(1 + √2)]²/S`; with the
experimental value `S ≈ 0.1` this is `≈ 31` (here `29 < R_T < 33`). -/
theorem plane_reynolds (S νT : ℝ) (hν : νT ≠ 0) (hS : S ≠ 0)
    (hα : Real.log (1 + Real.sqrt 2) ^ 2 = S / (4 * νT)) :
    1 / νT = 4 * Real.log (1 + Real.sqrt 2) ^ 2 / S ∧
      29 < 4 * Real.log (1 + Real.sqrt 2) ^ 2 / 0.1 ∧
      4 * Real.log (1 + Real.sqrt 2) ^ 2 / 0.1 < 33 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 < 1.4143 := by nlinarith [h2, hs0]
  have hp : 0 < (1 + Real.sqrt 2) / 2 := by positivity
  have hsplit : Real.log (1 + Real.sqrt 2) = Real.log 2 + Real.log ((1 + Real.sqrt 2) / 2) := by
    rw [← Real.log_mul (by norm_num) hp.ne']
    congr 1
    ring
  have hinv : ((1 + Real.sqrt 2) / 2)⁻¹ = 2 * (Real.sqrt 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by linear_combination h2)
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hhi := Real.log_le_sub_one_of_pos hp
  rw [hinv] at hlo
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  have hL1 : 0.8644 < Real.log (1 + Real.sqrt 2) := by rw [hsplit]; linarith
  have hL2 : Real.log (1 + Real.sqrt 2) < 0.9004 := by rw [hsplit]; linarith
  refine ⟨by rw [hα]; field_ring, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith [mul_self_nonneg (Real.log (1 + Real.sqrt 2) - 0.8644)]
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith [mul_pos (sub_pos.mpr hL1) (sub_pos.mpr hL2)]

/-! ### The mixing layer -/

/-- Eqs. (5.208) and (5.218): the self-similar mixing-layer equation in the two forms
`(U_c/U_s)(dδ/dx)[ξ + (U_s/U_c)∫₀^ξ f dξ̂] f′ = g′` (5.208) and
`(dδ/dx)[(U_c/U_s)ξ + ∫₀^ξ f dξ̂] f′ = g′` (5.218) (`I` the integral, `G = g′`) are the same
equation. -/
theorem mixing_208_218 (Uc Us δ' ξ I f' G : ℝ) (hc : Uc ≠ 0) (hs : Us ≠ 0) :
    Uc / Us * δ' * (ξ + Us / Uc * I) * f' = G ↔ δ' * (Uc / Us * ξ + I) * f' = G := by
  have e : Uc / Us * δ' * (ξ + Us / Uc * I) * f' = δ' * (Uc / Us * ξ + I) * f' := by field_ring
  rw [e]

/-- Eq. (5.211): with the spreading parameter `S = (U_c/U_s)dδ/dx` fixed, the term of (5.208)
proportional to `U_s/U_c` vanishes as `U_s/U_c → 0`, leaving `Sξf′ = g′`; and (taking
`dȳ/dx = 0`, `∂⟨U⟩/∂x = −(U_s/δ)ξf′ dδ/dx`, `∂⟨uv⟩/∂y = U_s²g′/δ`) this is exactly
`U_c∂⟨U⟩/∂x = −∂⟨uv⟩/∂y`. -/
theorem mixing_small_velocity_ratio (S ξ I f' Uc Us δ G : ℝ) (hc : Uc ≠ 0) (hs : Us ≠ 0)
    (hδ : δ ≠ 0) :
    Tendsto (fun r => S * (ξ + r * I) * f') (𝓝 0) (𝓝 (S * ξ * f')) ∧
      (Uc * (-(Us / δ) * ξ * f' * (S * Us / Uc)) = -(Us ^ 2 * G / δ) ↔ S * ξ * f' = G) := by
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℝ => S * (ξ + r * I) * f') (𝓝 0) (𝓝 (S * (ξ + 0 * I) * f')) :=
      ((continuous_const.mul (continuous_const.add (continuous_id'.mul continuous_const))).mul
        continuous_const).tendsto 0
    rw [zero_mul, add_zero] at h
    exact h
  · have e : Uc * (-(Us / δ) * ξ * f' * (S * Us / Uc)) = -(Us ^ 2 / δ) * (S * ξ * f') := by
      field_ring
    have e2 : -(Us ^ 2 * G / δ) = -(Us ^ 2 / δ) * G := by ring
    rw [e, e2]
    have hk : -(Us ^ 2 / δ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hs) hδ)
    exact mul_right_inj' hk

/-- Exercise 5.29, Eq. (5.212): for `⟨U⟩ = U_c + U_s f(ξ)`, `ξ = (y − ȳ(x))/δ(x)`,
`∂⟨U⟩/∂x = −(U_s/δ) f′ [ξ dδ/dx + dȳ/dx]`. -/
theorem mixing_dUdx {f ybar δ : ℝ → ℝ} {f' yb' δ' : ℝ} (Uc Us x y : ℝ) (hδ : δ x ≠ 0)
    (hf : HasDerivAt f f' ((y - ybar x) / δ x)) (hy : HasDerivAt ybar yb' x)
    (hd : HasDerivAt δ δ' x) :
    HasDerivAt (fun x => Uc + Us * f ((y - ybar x) / δ x))
      (-(Us / δ x) * f' * ((y - ybar x) / δ x * δ' + yb')) x := by
  have hξ : HasDerivAt (fun x => (y - ybar x) / δ x)
      (((0 - yb') * δ x - (y - ybar x) * δ') / δ x ^ 2) x :=
    ((hasDerivAt_const x y).sub hy).div hd hδ
  have h := ((hf.comp x hξ).const_mul Us).const_add Uc
  refine h.congr_deriv ?_
  field_ring

/-- Exercise 5.29, Eq. (5.214): the scaled lateral velocity of the mixing layer (in coordinates
with `⟨V⟩ = 0` in the high-speed stream),
`⟨V⟩/U_s = (dδ/dx)[ξ(f − ½) + ∫_ξ^∞(f − ½) dξ̂] + (dȳ/dx)(f − ½)`, written with
`∫_ξ^∞ = J₀ − ∫₀^ξ`, `J₀ = ∫₀^∞(f − ½) dξ`. -/
def mixingV (f : ℝ → ℝ) (δ' yb' J0 ξ : ℝ) : ℝ :=
  δ' * (ξ * (f ξ - 1 / 2) + (J0 - ∫ s in (0 : ℝ)..ξ, (f s - 1 / 2))) + yb' * (f ξ - 1 / 2)

/-- Exercise 5.29, Eqs. (5.213)–(5.214): the scaled lateral velocity `mixingV` (5.214) satisfies
the continuity equation `dv/dξ = (ξ dδ/dx + dȳ/dx) f′` (i.e. `∂⟨V⟩/∂y = −∂⟨U⟩/∂x`,
Eq. (5.212)), vanishes in the high-speed stream (`ξ → ∞`), and tends to
`(dδ/dx)(P₀ + J₀) − dȳ/dx` in the low-speed stream (`ξ → −∞`), `P₀ = ∫_{−∞}^0(½ + f) dξ`; hence
`(V_{y=∞} − V_{y=−∞})/U_s = dȳ/dx + (dδ/dx)[−∫_{−∞}^0(½ + f) dξ + ∫₀^∞(½ − f) dξ]` (5.213). -/
theorem mixing_V (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f)
    (δ' yb' J0 P0 : ℝ)
    (hJ : Tendsto (fun ξ => ∫ s in (0 : ℝ)..ξ, (f s - 1 / 2)) atTop (𝓝 J0))
    (hP : Tendsto (fun ξ => ∫ s in ξ..(0 : ℝ), (f s + 1 / 2)) atBot (𝓝 P0))
    (hf1 : Tendsto f atTop (𝓝 (1 / 2))) (hf2 : Tendsto f atBot (𝓝 (-(1 / 2))))
    (hm1 : Tendsto (fun ξ => ξ * (f ξ - 1 / 2)) atTop (𝓝 0))
    (hm2 : Tendsto (fun ξ => ξ * (f ξ + 1 / 2)) atBot (𝓝 0)) :
    (∀ ξ, HasDerivAt (mixingV f δ' yb' J0) ((ξ * δ' + yb') * f' ξ) ξ) ∧
      Tendsto (mixingV f δ' yb' J0) atTop (𝓝 0) ∧
      Tendsto (mixingV f δ' yb' J0) atBot (𝓝 (δ' * (P0 + J0) - yb')) := by
  have hgc : Continuous fun s => f s - 1 / 2 := hfc.sub continuous_const
  refine ⟨fun ξ => ?_, ?_, ?_⟩
  · have hI := (hgc.integral_hasStrictDerivAt 0 ξ).hasDerivAt
    have h := ((((hasDerivAt_id' ξ).mul ((hf ξ).sub_const (1 / 2))).add
      (hI.const_sub J0)).const_mul δ').add (((hf ξ).sub_const (1 / 2)).const_mul yb')
    refine h.congr_deriv ?_
    ring
  · have hc : Tendsto (fun _ : ℝ => J0) atTop (𝓝 J0) := tendsto_const_nhds
    have h := ((hm1.add (hc.sub hJ)).const_mul δ').add ((hf1.sub_const (1 / 2)).const_mul yb')
    have e : δ' * (0 + (J0 - J0)) + yb' * (1 / 2 - 1 / 2) = 0 := by ring
    rw [e] at h
    exact h
  · have e : ∀ ξ : ℝ, ∫ s in (0 : ℝ)..ξ, (f s - 1 / 2)
        = -(∫ s in ξ..(0 : ℝ), (f s + 1 / 2)) - ξ := by
      intro ξ
      have i1 : IntervalIntegrable (fun s => f s + 1 / 2) volume 0 ξ :=
        (hfc.add continuous_const).intervalIntegrable 0 ξ
      have i2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 ξ :=
        continuous_const.intervalIntegrable 0 ξ
      have e1 : ∫ s in (0 : ℝ)..ξ, (f s - 1 / 2) = ∫ s in (0 : ℝ)..ξ, ((f s + 1 / 2) - 1) := by
        congr 1
        funext s
        ring
      rw [e1, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_symm 0 ξ,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      ring
    have hv : mixingV f δ' yb' J0 = fun ξ =>
        δ' * (ξ * (f ξ + 1 / 2) + J0 + ∫ s in ξ..(0 : ℝ), (f s + 1 / 2)) + yb' * (f ξ - 1 / 2) := by
      funext ξ
      unfold mixingV
      rw [e ξ]
      ring
    rw [hv]
    have hc : Tendsto (fun _ : ℝ => J0) atBot (𝓝 J0) := tendsto_const_nhds
    have h := (((hm2.add hc).add hP).const_mul δ').add ((hf2.sub_const (1 / 2)).const_mul yb')
    have e2 : δ' * (0 + J0 + P0) + yb' * (-(1 / 2) - 1 / 2) = δ' * (P0 + J0) - yb' := by ring
    rw [e2] at h
    exact h

/-- Exercise 5.29, Eq. (5.215): with `⟨U⟩ = U_c + U_s f`, `∂⟨U⟩/∂x = −(U_s/δ)f′(ξδ′ + ȳ′)`
(5.212), `∂⟨U⟩/∂y = (U_s/δ)f′`, `⟨V⟩ = U_s[δ′(ξ(f − ½) + J) + ȳ′(f − ½)]` (5.214, `J` the value of
`∫_ξ^∞(f − ½) dξ̂`) and `⟨uv⟩ = U_s²g` (5.216, `G = g′`), the boundary-layer equation
`⟨U⟩∂⟨U⟩/∂x + ⟨V⟩∂⟨U⟩/∂y = −∂⟨uv⟩/∂y` becomes
`[(U_c/U_s + ½)(ξ dδ/dx + dȳ/dx) − (dδ/dx)∫_ξ^∞(f − ½) dξ̂] f′ = g′`. -/
theorem mixing_bl_similarity (Uc Us δ δ' yb' ξ f f' J G : ℝ) (hs : Us ≠ 0) (hδ : δ ≠ 0) :
    (Uc + Us * f) * (-(Us / δ) * f' * (ξ * δ' + yb'))
        + Us * (δ' * (ξ * (f - 1 / 2) + J) + yb' * (f - 1 / 2)) * (Us / δ * f')
        = -(Us ^ 2 * G / δ)
      ↔ ((Uc / Us + 1 / 2) * (ξ * δ' + yb') - δ' * J) * f' = G := by
  have hc : Us ^ 2 / δ ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) hδ
  have key : (Uc + Us * f) * (-(Us / δ) * f' * (ξ * δ' + yb'))
      + Us * (δ' * (ξ * (f - 1 / 2) + J) + yb' * (f - 1 / 2)) * (Us / δ * f') + Us ^ 2 * G / δ
      = Us ^ 2 / δ * (G - ((Uc / Us + 1 / 2) * (ξ * δ' + yb') - δ' * J) * f') := by
    field_ring
  constructor
  · intro h
    have h2 : Us ^ 2 / δ * (G - ((Uc / Us + 1 / 2) * (ξ * δ' + yb') - δ' * J) * f') = 0 := by
      linear_combination h - key
    linear_combination -((mul_eq_zero.mp h2).resolve_left hc)
  · intro h
    linear_combination key - Us ^ 2 / δ * h

/-- Exercise 5.29, Eq. (5.217): if `ȳ(x)` is the location of the peak shear stress (`g′(0) = 0`)
and `f′(0) ≠ 0`, then (5.215) at `ξ = 0` gives `(U_c/U_s + ½) dȳ/dx = (dδ/dx)J₀` with
`J₀ = ∫₀^∞(f − ½) dξ = −K₀`; since `U_c + ½U_s = U_h`,
`dȳ/dx = −(dδ/dx)K₀/(U_c/U_s + ½) = −(U_s/U_h)(dδ/dx)∫₀^∞(½ − f) dξ`. -/
theorem mixing_ybar (Uc Us Uh δ' yb' K0 f0' : ℝ) (hs : Us ≠ 0) (hh : Uh = Uc + Us / 2)
    (hUh : Uh ≠ 0) (hf0 : f0' ≠ 0)
    (h215 : ((Uc / Us + 1 / 2) * (0 * δ' + yb') - δ' * -K0) * f0' = 0) :
    yb' = -(Us / Uh) * δ' * K0 := by
  have h1 := (mul_eq_zero.mp h215).resolve_right hf0
  have e : Us * (Uc / Us + 1 / 2) = Uh := by
    rw [hh]
    field_ring
  have h2 : Uh * yb' + Us * δ' * K0 = 0 := by
    rw [← e]
    linear_combination Us * h1
  have hyb : yb' = -(Us * δ' * K0) / Uh := by
    rw [eq_div_iff hUh]
    linear_combination h2
  rw [hyb]
  ring

/-- Exercise 5.29, Eq. (5.218): with the peak-shear-stress specification
`(U_c/U_s + ½)dȳ/dx = −(dδ/dx)K₀` (5.217), and `∫_ξ^∞(f − ½) = −K₀ − ∫₀^ξ(f − ½)` (so that
`J = −K₀ − I + ½ξ` with `I = ∫₀^ξ f`), the bracket of (5.215) becomes
`(dδ/dx)[(U_c/U_s)ξ + ∫₀^ξ f dξ̂]`. -/
theorem mixing_218 (Uc Us δ' yb' ξ K0 I J : ℝ) (h217 : (Uc / Us + 1 / 2) * yb' = -δ' * K0)
    (hJ : J = -K0 - (I - 1 / 2 * ξ)) :
    (Uc / Us + 1 / 2) * (ξ * δ' + yb') - δ' * J = δ' * (Uc / Us * ξ + I) := by
  rw [hJ]
  linear_combination h217

/-- Exercise 5.30, Eq. (5.219): the entrainment velocity. By (5.213)–(5.214),
`V_{y=−∞}/U_s = (dδ/dx)[∫_{−∞}^0(½ + f) dξ − ∫₀^∞(½ − f) dξ] − dȳ/dx`; with (5.217) and
`U_h − U_s = U_l`, `V_{y=−∞} = U_s(dδ/dx)[∫_{−∞}^0(½ + f) dξ − (U_l/U_h)∫₀^∞(½ − f) dξ]`. -/
theorem mixing_entrainment (Us Uh Ul δ' yb' P0 K0 : ℝ) (hUh : Uh ≠ 0) (hl : Ul = Uh - Us)
    (h217 : yb' = -(Us / Uh) * δ' * K0) :
    Us * (δ' * (P0 - K0) - yb') = Us * δ' * (P0 - Ul / Uh * K0) := by
  rw [h217, hl]
  field_ring

/-- Exercise 5.31, Eq. (5.220): integrating the self-similar mixing-layer equation (5.218),
`g′ = (dδ/dx)[(U_c/U_s)ξ + F]f′` with `F(ξ) = ∫₀^ξ f` and `r = U_c/U_s`, over all `ξ` (the shear
stress `g` vanishing in both streams) and integrating by parts (`ξ(f ∓ ½)` and `F(f ∓ ½)`
vanishing as `ξ → ±∞`) gives
`(U_c/U_s)[∫₀^∞(½ − f) dξ − ∫_{−∞}^0(½ + f) dξ] + ∫₀^∞ f(½ − f) dξ + ∫_{−∞}^0 −f(½ + f) dξ = 0`.
-/
theorem mixing_integral_constraint (f f' g : ℝ → ℝ) (δ' r : ℝ) (hδ : δ' ≠ 0)
    (hf : ∀ ξ, HasDerivAt f (f' ξ) ξ) (hfc : Continuous f)
    (hg : ∀ ξ, HasDerivAt g (δ' * ((r * ξ + ∫ s in (0 : ℝ)..ξ, f s) * f' ξ)) ξ)
    (hg1 : Tendsto g atTop (𝓝 0)) (hg2 : Tendsto g atBot (𝓝 0))
    (hm1 : Tendsto (fun ξ => ξ * (f ξ - 1 / 2)) atTop (𝓝 0))
    (hm2 : Tendsto (fun ξ => ξ * (f ξ + 1 / 2)) atBot (𝓝 0))
    (hF1 : Tendsto (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * (f ξ - 1 / 2)) atTop (𝓝 0))
    (hF2 : Tendsto (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * (f ξ + 1 / 2)) atBot (𝓝 0))
    (i1 : IntegrableOn (fun ξ => ξ * f' ξ) (Set.Ioi 0))
    (i2 : IntegrableOn (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * f' ξ) (Set.Ioi 0))
    (i3 : IntegrableOn (fun ξ => f ξ - 1 / 2) (Set.Ioi 0))
    (i4 : IntegrableOn (fun ξ => f ξ * (f ξ - 1 / 2)) (Set.Ioi 0))
    (j1 : IntegrableOn (fun ξ => ξ * f' ξ) (Set.Iic 0))
    (j2 : IntegrableOn (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * f' ξ) (Set.Iic 0))
    (j3 : IntegrableOn (fun ξ => f ξ + 1 / 2) (Set.Iic 0))
    (j4 : IntegrableOn (fun ξ => f ξ * (f ξ + 1 / 2)) (Set.Iic 0)) :
    r * ((∫ ξ in Set.Ioi (0 : ℝ), (1 / 2 - f ξ)) - ∫ ξ in Set.Iic (0 : ℝ), (1 / 2 + f ξ))
      + (∫ ξ in Set.Ioi (0 : ℝ), f ξ * (1 / 2 - f ξ))
      + ∫ ξ in Set.Iic (0 : ℝ), -f ξ * (1 / 2 + f ξ) = 0 := by
  have hF : ∀ ξ, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f ξ) ξ :=
    fun ξ => (hfc.integral_hasStrictDerivAt 0 ξ).hasDerivAt
  have hF0 : ∫ s in (0 : ℝ)..0, f s = 0 := intervalIntegral.integral_same
  -- `∫ g′ = 0`, split at `ξ = 0`
  have dG1 : ∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt g
      (δ' * (r * (ξ * f' ξ) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ)) ξ :=
    fun ξ _ => (hg ξ).congr_deriv (by ring)
  have dG2 : ∀ ξ ∈ Set.Iic (0 : ℝ), HasDerivAt g
      (δ' * (r * (ξ * f' ξ) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ)) ξ :=
    fun ξ _ => (hg ξ).congr_deriv (by ring)
  have iG1 : IntegrableOn (fun ξ => δ' * (r * (ξ * f' ξ) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ))
      (Set.Ioi 0) := ((i1.const_mul r).add i2).const_mul δ'
  have iG2 : IntegrableOn (fun ξ => δ' * (r * (ξ * f' ξ) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ))
      (Set.Iic 0) := ((j1.const_mul r).add j2).const_mul δ'
  have G1 := integral_Ioi_of_hasDerivAt_of_tendsto' dG1 iG1 hg1
  have G2 := integral_Iic_of_hasDerivAt_of_tendsto' dG2 iG2 hg2
  rw [integral_mul_left, integral_add (i1.const_mul r) i2, integral_mul_left] at G1
  rw [integral_mul_left, integral_add (j1.const_mul r) j2, integral_mul_left] at G2
  -- integrations by parts on `(0, ∞)`
  have dA1 : ∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt (fun ξ => ξ * (f ξ - 1 / 2))
      ((f ξ - 1 / 2) + ξ * f' ξ) ξ :=
    fun ξ _ => ((hasDerivAt_id' ξ).mul ((hf ξ).sub_const (1 / 2))).congr_deriv (by ring)
  have A1 := integral_Ioi_of_hasDerivAt_of_tendsto' dA1 (i3.add i1) hm1
  rw [integral_add i3 i1, zero_mul, sub_zero] at A1
  have dB1 : ∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * (f ξ - 1 / 2))
      (f ξ * (f ξ - 1 / 2) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ) ξ :=
    fun ξ _ => (hF ξ).mul ((hf ξ).sub_const (1 / 2))
  have B1 := integral_Ioi_of_hasDerivAt_of_tendsto' dB1 (i4.add i2) hF1
  rw [integral_add i4 i2, hF0, zero_mul, sub_zero] at B1
  -- integrations by parts on `(−∞, 0)`
  have dA2 : ∀ ξ ∈ Set.Iic (0 : ℝ), HasDerivAt (fun ξ => ξ * (f ξ + 1 / 2))
      ((f ξ + 1 / 2) + ξ * f' ξ) ξ :=
    fun ξ _ => ((hasDerivAt_id' ξ).mul ((hf ξ).add_const (1 / 2))).congr_deriv (by ring)
  have A2 := integral_Iic_of_hasDerivAt_of_tendsto' dA2 (j3.add j1) hm2
  rw [integral_add j3 j1, zero_mul, sub_zero] at A2
  have dB2 : ∀ ξ ∈ Set.Iic (0 : ℝ), HasDerivAt
      (fun ξ => (∫ s in (0 : ℝ)..ξ, f s) * (f ξ + 1 / 2))
      (f ξ * (f ξ + 1 / 2) + (∫ s in (0 : ℝ)..ξ, f s) * f' ξ) ξ :=
    fun ξ _ => (hF ξ).mul ((hf ξ).add_const (1 / 2))
  have B2 := integral_Iic_of_hasDerivAt_of_tendsto' dB2 (j4.add j2) hF2
  rw [integral_add j4 j2, hF0, zero_mul, sub_zero] at B2
  have key : δ' * (r * ((∫ ξ in Set.Ioi (0 : ℝ), (f ξ - 1 / 2))
      + ∫ ξ in Set.Iic (0 : ℝ), (f ξ + 1 / 2)) + (∫ ξ in Set.Ioi (0 : ℝ), f ξ * (f ξ - 1 / 2))
      + ∫ ξ in Set.Iic (0 : ℝ), f ξ * (f ξ + 1 / 2)) = 0 := by
    linear_combination δ' * r * A1 + δ' * B1 + δ' * r * A2 + δ' * B2 - G1 - G2
  have h := (mul_eq_zero.mp key).resolve_left hδ
  have e1 : ∫ ξ in Set.Ioi (0 : ℝ), (1 / 2 - f ξ) = -∫ ξ in Set.Ioi (0 : ℝ), (f ξ - 1 / 2) := by
    rw [← integral_neg]
    congr 1
    funext ξ
    ring
  have e2 : ∫ ξ in Set.Iic (0 : ℝ), (1 / 2 + f ξ) = ∫ ξ in Set.Iic (0 : ℝ), (f ξ + 1 / 2) := by
    congr 1
    funext ξ
    ring
  have e3 : ∫ ξ in Set.Ioi (0 : ℝ), f ξ * (1 / 2 - f ξ)
      = -∫ ξ in Set.Ioi (0 : ℝ), f ξ * (f ξ - 1 / 2) := by
    rw [← integral_neg]
    congr 1
    funext ξ
    ring
  have e4 : ∫ ξ in Set.Iic (0 : ℝ), -f ξ * (1 / 2 + f ξ)
      = -∫ ξ in Set.Iic (0 : ℝ), f ξ * (f ξ + 1 / 2) := by
    rw [← integral_neg]
    congr 1
    funext ξ
    ring
  rw [e1, e2, e3, e4]
  linear_combination -h

/-- Exercise 5.32, Eq. (5.222): for a profile with `∫_{−∞}^0(½ + f) dξ = ∫₀^∞(½ − f) dξ = I₀`
(Eq. (5.221), e.g. the error function), (5.217) and (5.219) give
`−dȳ/dx = V_{y=−∞}/U_s = (U_s/U_h)(dδ/dx)I₀`. -/
theorem mixing_symmetric_entrainment (Us Uh Ul δ' yb' I0 : ℝ) (hUh : Uh ≠ 0)
    (hl : Ul = Uh - Us) (h217 : yb' = -(Us / Uh) * δ' * I0) :
    -yb' = Us / Uh * δ' * I0 ∧ δ' * (I0 - Ul / Uh * I0) = Us / Uh * δ' * I0 := by
  refine ⟨by rw [h217]; ring, ?_⟩
  rw [hl]
  field_ring

/-- The error function is strictly increasing (its derivative is `(2/√π)e^{−x²} > 0`). -/
theorem errorFn_strictMono : StrictMono Ch03.errorFn := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  have hd : ∀ x, HasDerivAt Ch03.errorFn (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) x :=
    fun x => ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (2 / Real.sqrt Real.pi)
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hd x).deriv]
  positivity

/-- Eq. (5.226): for the error-function profile `f = ½ erf(ξ/(√2σ))` the condition `f(½) = 0.4`
(`δ` the 10%–90% thickness) is `erf(1/(2√2σ)) = 4/5`; as `erf` is strictly increasing this
determines `σ = (2√2 erf⁻¹(4/5))⁻¹` (≈ 0.3902): if also `erf(y₀) = 4/5`, then `σ = 1/(2√2 y₀)`. -/
theorem mixing_sigma (σ y0 : ℝ) (hσ : 0 < σ)
    (h : 1 / 2 * Ch03.errorFn (1 / 2 / (Real.sqrt 2 * σ)) = 0.4)
    (hy : Ch03.errorFn y0 = 4 / 5) : σ = 1 / (2 * Real.sqrt 2 * y0) := by
  have h1 : Ch03.errorFn (1 / 2 / (Real.sqrt 2 * σ)) = Ch03.errorFn y0 := by
    rw [hy]
    linarith
  have h2 := errorFn_strictMono.injective h1
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [← h2]
  field_ring

/-- Exercise 5.34, Eq. (5.227): for the temporal mixing layer the self-similar equation is
`g′ = Sξf′` (the temporal limit `U_s/U_c → 0` of the mixing-layer equation, see
`mixing_small_velocity_ratio`); integrating from `0` to `∞` (with `g → 0`) the peak shear stress is
`−g(0) = S∫₀^∞ ξf′ dξ`, and integrating by parts (with `ξ(f − ½) → 0`)
`∫₀^∞ ξf′ dξ = ∫₀^∞(½ − f) dξ`. -/
theorem mixing_peak_stress (f f' g : ℝ → ℝ) (S : ℝ) (hf : ∀ ξ, HasDerivAt f (f' ξ) ξ)
    (hg : ∀ ξ, HasDerivAt g (S * (ξ * f' ξ)) ξ) (hg0 : Tendsto g atTop (𝓝 0))
    (hfl : Tendsto (fun ξ => ξ * (f ξ - 1 / 2)) atTop (𝓝 0))
    (h1 : IntegrableOn (fun ξ => ξ * f' ξ) (Set.Ioi 0))
    (h2 : IntegrableOn (fun ξ => f ξ - 1 / 2) (Set.Ioi 0)) :
    -g 0 = S * ∫ ξ in Set.Ioi (0 : ℝ), ξ * f' ξ ∧
      ∫ ξ in Set.Ioi (0 : ℝ), ξ * f' ξ = ∫ ξ in Set.Ioi (0 : ℝ), (1 / 2 - f ξ) := by
  have hd : ∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt g (S * (ξ * f' ξ)) ξ := fun ξ _ => hg ξ
  have hA := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h1.const_mul S) hg0
  rw [integral_mul_left, zero_sub] at hA
  have hH : ∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt (fun ξ => ξ * (f ξ - 1 / 2))
      ((f ξ - 1 / 2) + ξ * f' ξ) ξ :=
    fun ξ _ => ((hasDerivAt_id' ξ).mul ((hf ξ).sub_const (1 / 2))).congr_deriv (by ring)
  have hB := integral_Ioi_of_hasDerivAt_of_tendsto' hH (h2.add h1) hfl
  rw [integral_add h2 h1, zero_mul, sub_zero] at hB
  refine ⟨hA.symm, ?_⟩
  have e : ∫ ξ in Set.Ioi (0 : ℝ), (1 / 2 - f ξ) = -∫ ξ in Set.Ioi (0 : ℝ), (f ξ - 1 / 2) := by
    rw [← integral_neg]
    congr 1
    funext ξ
    ring
  rw [e]
  linear_combination hB

/-! ### Wakes -/

/-- Eq. (5.229): the characteristic velocity difference of the plane wake,
`U_s(x) ≡ U_c − ⟨U(x, 0, 0)⟩`. -/
def wakeUs (Uc : ℝ) (U : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := Uc - U x 0

/-- Eq. (5.230): the half-width `y½(x)` of the plane wake, defined by
`⟨U(x, ±y½, 0)⟩ = U_c − ½U_s(x)`. -/
def IsWakeHalfWidth (Uc : ℝ) (U : ℝ → ℝ → ℝ) (yh : ℝ → ℝ) : Prop :=
  ∀ x, U x (yh x) = Uc - 1 / 2 * wakeUs Uc U x ∧ U x (-yh x) = Uc - 1 / 2 * wakeUs Uc U x

/-- Eq. (5.231): the self-similar velocity defect `f(ξ) = [U_c − ⟨U(x, y, 0)⟩]/U_s(x)` at
`y = ξy½(x)`. -/
def wakeDefect (Uc : ℝ) (U : ℝ → ℝ → ℝ) (yh : ℝ → ℝ) (x ξ : ℝ) : ℝ :=
  (Uc - U x (ξ * yh x)) / wakeUs Uc U x

/-- Eq. (5.232): `⟨U⟩ = U_c − U_s(x)f(ξ)`, `ξ = y/y½(x)`. -/
theorem wake_U (Uc : ℝ) (U : ℝ → ℝ → ℝ) (yh : ℝ → ℝ) (x y : ℝ) (hs : wakeUs Uc U x ≠ 0)
    (hy : yh x ≠ 0) :
    U x y = Uc - wakeUs Uc U x * wakeDefect Uc U yh x (y / yh x) := by
  have e : y / yh x * yh x = y := by field_simp
  unfold wakeDefect
  rw [e]
  field_ring

/-- Eqs. (5.231)–(5.232): `f = 1` on the centerline and `f = ½` at `ξ = ±1`. -/
theorem wakeDefect_values (Uc : ℝ) (U : ℝ → ℝ → ℝ) (yh : ℝ → ℝ) (hyh : IsWakeHalfWidth Uc U yh)
    (x : ℝ) (hs : wakeUs Uc U x ≠ 0) :
    wakeDefect Uc U yh x 0 = 1 ∧ wakeDefect Uc U yh x 1 = 1 / 2 ∧
      wakeDefect Uc U yh x (-1) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := hyh x
  refine ⟨?_, ?_, ?_⟩
  · unfold wakeDefect
    rw [zero_mul]
    exact div_self hs
  · unfold wakeDefect
    rw [one_mul, h1]
    field_ring
  · unfold wakeDefect
    rw [neg_one_mul, h2]
    field_ring

/-- Exercise 5.36, Eq. (5.244): for `⟨U⟩ = U_c − U_s(x)f(y/y½(x))`,
`∂⟨U⟩/∂x = −f dU_s/dx + (U_s/y½)(dy½/dx)ξf′`. -/
theorem wake_dUdx {f Us yh : ℝ → ℝ} {f' Us' yh' : ℝ} (Uc x y : ℝ) (hy : yh x ≠ 0)
    (hf : HasDerivAt f f' (y / yh x)) (hU : HasDerivAt Us Us' x) (hh : HasDerivAt yh yh' x) :
    HasDerivAt (fun x => Uc - Us x * f (y / yh x))
      (-(f (y / yh x)) * Us' + Us x / yh x * yh' * (y / yh x) * f') x := by
  have hξ : HasDerivAt (fun x => y / yh x) ((0 * yh x - y * yh') / yh x ^ 2) x :=
    (hasDerivAt_const x y).div hh hy
  have h := (hU.mul (hf.comp x hξ)).const_sub Uc
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  field_ring

/-- Exercise 5.36, Eq. (5.245): with the momentum-deficit conservation
`dU_s/dx = −(U_s/y½)dy½/dx` (Eq. (5.243)) and `S = (U_c/U_s)dy½/dx` (5.237),
`(U_c y½/U_s²)∂⟨U⟩/∂x = S(ξf)′ = S(f + ξf′)`. -/
theorem wake_scaled_dUdx (Uc Us yh Us' yh' f f' ξ : ℝ) (hs : Us ≠ 0) (hy : yh ≠ 0)
    (hcons : Us' = -(Us / yh) * yh') :
    Uc * yh / Us ^ 2 * (-f * Us' + Us / yh * yh' * ξ * f') = Uc / Us * yh' * (f + ξ * f') := by
  rw [hcons]
  field_ring

/-- Exercise 5.36, Eqs. (5.246)–(5.248): with `⟨uv⟩ = U_s²g(ξ)` (5.246), the approximate
boundary-layer equation `U_c∂⟨U⟩/∂x = −∂⟨uv⟩/∂y` (5.247), with `∂⟨U⟩/∂x = (U_s/y½)y½′(ξf)′`
(5.245) and `∂⟨uv⟩/∂y = U_s²g′/y½`, is `S(ξf)′ = −g′` (5.248), `S = (U_c/U_s)y½′`
(`F₁` = `(ξf)′`, `G` = `g′`). -/
theorem wake_similarity (Uc Us yh yh' F1 G : ℝ) (hs : Us ≠ 0) (hy : yh ≠ 0) :
    Uc * (Us / yh * yh' * F1) = -(Us ^ 2 * G / yh) ↔ Uc / Us * yh' * F1 = -G := by
  have hc : Us ^ 2 / yh ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) hy
  have e1 : Uc * (Us / yh * yh' * F1) = Us ^ 2 / yh * (Uc / Us * yh' * F1) := by field_ring
  have e2 : -(Us ^ 2 * G / yh) = Us ^ 2 / yh * -G := by ring
  rw [e1, e2]
  exact mul_right_inj' hc

/-- Exercise 5.38, Eq. (5.254): the momentum-deficit flow rate of the axisymmetric wake,
`Ṁ ≡ ∫₀^∞ 2πrρU_c(U_c − ⟨U⟩) dr`. -/
def axiWakeDeficit (ρ Uc : ℝ) (U : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), 2 * Real.pi * r * ρ * Uc * (Uc - U x r)

/-- Exercise 5.38, Eqs. (5.253)–(5.254): for the far axisymmetric wake,
`U_c∂⟨U⟩/∂x = −(1/r)∂(r⟨uv⟩)/∂r` (5.253, multiplied by `r`; `ruv` = `r⟨uv⟩`), the momentum
deficit `Ṁ` (5.254) is conserved: if `Ṁ` may be differentiated under the integral sign,
`dṀ/dx = −∫₀^∞ 2πrρU_c ∂⟨U⟩/∂x dr = 2πρ∫₀^∞ ∂(r⟨uv⟩)/∂r dr = 0`, as `r⟨uv⟩` vanishes on the axis
and far from it. -/
theorem axiWake_deficit_conserved (ρ Uc : ℝ) (U : ℝ → ℝ → ℝ) (x : ℝ)
    (dUdx ruv druv : ℝ → ℝ) (h253 : ∀ r, Uc * (r * dUdx r) = -druv r)
    (hD : HasDerivAt (axiWakeDeficit ρ Uc U)
      (∫ r in Set.Ioi (0 : ℝ), 2 * Real.pi * ρ * Uc * -(r * dUdx r)) x)
    (hruv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt ruv (druv r) r) (h0 : ruv 0 = 0)
    (hinf : Tendsto ruv atTop (𝓝 0)) (hint : IntegrableOn druv (Set.Ioi 0)) :
    HasDerivAt (axiWakeDeficit ρ Uc U) 0 x := by
  have hF : ∫ r in Set.Ioi (0 : ℝ), druv r = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hruv hint hinf
    rw [h, h0, sub_zero]
  have e : (fun r => 2 * Real.pi * ρ * Uc * -(r * dUdx r))
      = fun r => 2 * Real.pi * ρ * druv r := by
    funext r
    have h := h253 r
    calc 2 * Real.pi * ρ * Uc * -(r * dUdx r) = -(2 * Real.pi * ρ) * (Uc * (r * dUdx r)) := by
          ring
      _ = 2 * Real.pi * ρ * druv r := by
          rw [h]
          ring
  rw [e, integral_mul_left, hF, mul_zero] at hD
  exact hD

/-- Exercise 5.38, Eq. (5.254): for the self-similar wake, `⟨U⟩ = U_c − U_s f(r/r½)`, the
momentum deficit is `Ṁ = 2πρU_cU_s r½² ∫₀^∞ ξf dξ`. -/
theorem axiWakeDeficit_selfSimilar (ρ Uc Us : ℝ) (f : ℝ → ℝ) {rh : ℝ} (hr : 0 < rh)
    (U : ℝ → ℝ → ℝ) (x : ℝ) (hU : ∀ r, U x r = Uc - Us * f (r / rh)) :
    axiWakeDeficit ρ Uc U x
      = 2 * Real.pi * ρ * Uc * Us * rh ^ 2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ * f ξ := by
  unfold axiWakeDeficit
  have h := radial_moment_scaling f hr
  calc ∫ r in Set.Ioi (0 : ℝ), 2 * Real.pi * r * ρ * Uc * (Uc - U x r)
      = ∫ r in Set.Ioi (0 : ℝ), 2 * Real.pi * ρ * Uc * Us * (r * f (r / rh)) := by
        congr 1
        funext r
        rw [hU r]
        ring
    _ = 2 * Real.pi * ρ * Uc * Us * ∫ r in Set.Ioi (0 : ℝ), r * f (r / rh) :=
        integral_mul_left _ _
    _ = 2 * Real.pi * ρ * Uc * Us * rh ^ 2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ * f ξ := by
        rw [h]
        ring

/-- Exercise 5.38, Eqs. (5.255)–(5.256): as `Ṁ = 2πρU_cU_s r½² ∫₀^∞ ξf dξ` is conserved,
`U_s r½² = const`; then `(r½U_c/U_s²) dU_s/dx = −2S` (5.255) with the spreading parameter
`S ≡ (U_c/U_s) dr½/dx` (5.256). -/
theorem axiWake_decay {Us rh : ℝ → ℝ} {Us' rh' : ℝ} (Uc x : ℝ) (hs : Us x ≠ 0)
    (hr0 : rh x ≠ 0) (hU : HasDerivAt Us Us' x) (hr : HasDerivAt rh rh' x)
    (hcons : HasDerivAt (fun x => Us x * rh x ^ 2) 0 x) :
    rh x * Uc / Us x ^ 2 * Us' = -2 * (Uc / Us x * rh') := by
  have h1 := (hU.mul (hr.pow 2)).unique hcons
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
  have e2 : Us' * rh x = -(2 * Us x * rh') := by
    have h3 : rh x * (Us' * rh x + 2 * Us x * rh') = 0 := by linear_combination h1
    linear_combination (mul_eq_zero.mp h3).resolve_left hr0
  calc rh x * Uc / Us x ^ 2 * Us' = Uc * (Us' * rh x) / Us x ^ 2 := by ring
    _ = Uc * -(2 * Us x * rh') / Us x ^ 2 := by rw [e2]
    _ = -2 * (Uc / Us x * rh') := by field_ring

/-! ### Grid turbulence and scalars -/

/-- Eq. (5.273): the power-law decay of grid turbulence in the laboratory frame,
`k/U₀² = A((x − x₀)/M)^{−n}` (an empirical fit: `x₀` the virtual origin, `M` the mesh size). -/
def gridDecayLaw (A M x0 n x : ℝ) : ℝ := A * ((x - x0) / M) ^ (-n)

/-- Eq. (5.273): with `x − x₀ = U₀t` (the mean flow `U₀` convecting the turbulence) the law is the
temporal decay `k = k₀(t/t₀)^{−n}` of Eq. (5.274), with `k₀ = AU₀²` and `t₀ = M/U₀`. -/
theorem gridDecayLaw_time (A M x0 n U0 t : ℝ) :
    U0 ^ 2 * gridDecayLaw A M x0 n (x0 + U0 * t) = A * U0 ^ 2 * (t / (M / U0)) ^ (-n) := by
  unfold gridDecayLaw
  rw [div_div_eq_mul_div, show x0 + U0 * t - x0 = U0 * t by ring, mul_comm t U0]
  ring

/-- Eq. (5.285): the isoscalar surface `{x : φ(x, t) = ψ}` of a scalar field. -/
def isoscalarSurface (φ : Vec → ℝ → ℝ) (t ψ : ℝ) : Set Vec := {x | φ x t = ψ}

/-- Eq. (5.285): isoscalar surfaces of different values are disjoint. -/
theorem isoscalarSurface_disjoint (φ : Vec → ℝ → ℝ) (t : ℝ) {ψ1 ψ2 : ℝ} (h : ψ1 ≠ ψ2) :
    Disjoint (isoscalarSurface φ t ψ1) (isoscalarSurface φ t ψ2) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have h1' : φ x t = ψ1 := h1
  have h2' : φ x t = ψ2 := h2
  exact h (h1'.symm.trans h2')

/-- Exercise 5.43, Eqs. (5.286)–(5.287): integrating the mean scalar equation of the plane wake,
`U_c∂⟨φ⟩/∂x = −∂⟨vφ′⟩/∂y` (5.286), over all `y` — the flux `⟨vφ′⟩` vanishing in both free
streams — gives `∫ U_c∂⟨φ⟩/∂x dy = 0`, so `U_c∫⟨φ⟩ dy` is conserved; and for the self-similar
profile `⟨φ⟩ = φ₀(x)ϕ(y/y½)` (5.287), `∫⟨φ⟩ dy = φ₀y½∫ϕ dξ`. -/
theorem scalarWake_conserved (Uc φ0 yh : ℝ) (hy : 0 < yh) (ϕ dphidx flux dflux : ℝ → ℝ)
    (h286 : ∀ y, Uc * dphidx y = -dflux y) (hflux : ∀ y, HasDerivAt flux (dflux y) y)
    (hint : Integrable dflux) (hbot : Tendsto flux atBot (𝓝 0))
    (htop : Tendsto flux atTop (𝓝 0)) :
    ∫ y, Uc * dphidx y = 0 ∧ ∫ y, φ0 * ϕ (y / yh) = φ0 * yh * ∫ ξ, ϕ ξ := by
  constructor
  · have h := integral_of_hasDerivAt_of_tendsto hflux hint hbot htop
    have e : (fun y => Uc * dphidx y) = fun y => -dflux y := funext h286
    rw [e, integral_neg, h, sub_zero, neg_zero]
  · have h := Measure.integral_comp_mul_left ϕ yh⁻¹
    simp only [smul_eq_mul, inv_inv, abs_of_pos hy] at h
    have e : (fun y => ϕ (y / yh)) = fun y => ϕ (yh⁻¹ * y) := by
      funext y
      rw [div_eq_inv_mul]
    rw [integral_mul_left, e, h]
    ring

/-- Exercise 5.43, Eq. (5.288): `U_cφ₀y½` being conserved, with `S ≡ (U_c/U_s) dy½/dx`,
`−(U_c y½/(U_sφ₀)) dφ₀/dx = S`. -/
theorem scalarWake_decay {φ0 yh : ℝ → ℝ} {φ0' yh' : ℝ} (Uc Us x : ℝ) (hφ : φ0 x ≠ 0)
    (hs : Us ≠ 0) (hφ0 : HasDerivAt φ0 φ0' x) (hy : HasDerivAt yh yh' x)
    (hcons : HasDerivAt (fun x => Uc * φ0 x * yh x) 0 x) :
    -(Uc * yh x / (Us * φ0 x)) * φ0' = Uc / Us * yh' := by
  rcases eq_or_ne Uc 0 with hc | hc
  · subst hc
    simp
  have h1 := ((hφ0.const_mul Uc).mul hy).unique hcons
  have e : φ0' * yh x = -(φ0 x * yh') := by
    have h2 : Uc * (φ0' * yh x + φ0 x * yh') = 0 := by linear_combination h1
    linear_combination (mul_eq_zero.mp h2).resolve_left hc
  calc -(Uc * yh x / (Us * φ0 x)) * φ0' = -(Uc / (Us * φ0 x)) * (φ0' * yh x) := by ring
    _ = -(Uc / (Us * φ0 x)) * -(φ0 x * yh') := by rw [e]
    _ = Uc / Us * yh' := by field_ring

/-- Exercise 5.43, Eq. (5.289): for `⟨φ⟩ = φ₀(x)ϕ(y/y½(x))`, with `(U_c y½/(U_sφ₀))dφ₀/dx = −S`
(5.288), `(U_c y½/(U_sφ₀))∂⟨φ⟩/∂x = −S(ξϕ)′ = −S(ϕ + ξϕ′)`. -/
theorem scalarWake_dphidx {φ0 yh ϕ : ℝ → ℝ} {φ0' yh' ϕ' : ℝ} (Uc Us x y : ℝ)
    (hφ : φ0 x ≠ 0) (hs : Us ≠ 0) (hy : yh x ≠ 0) (hφ0 : HasDerivAt φ0 φ0' x)
    (hh : HasDerivAt yh yh' x) (hϕ : HasDerivAt ϕ ϕ' (y / yh x))
    (h288 : Uc * yh x / (Us * φ0 x) * φ0' = -(Uc / Us * yh')) :
    HasDerivAt (fun x => φ0 x * ϕ (y / yh x))
        (φ0' * ϕ (y / yh x) + φ0 x * (ϕ' * (-(y * yh') / yh x ^ 2))) x ∧
      Uc * yh x / (Us * φ0 x) * (φ0' * ϕ (y / yh x) + φ0 x * (ϕ' * (-(y * yh') / yh x ^ 2)))
        = -(Uc / Us * yh') * (ϕ (y / yh x) + y / yh x * ϕ') := by
  have hξ : HasDerivAt (fun x => y / yh x) ((0 * yh x - y * yh') / yh x ^ 2) x :=
    (hasDerivAt_const x y).div hh hy
  refine ⟨(hφ0.mul (hϕ.comp x hξ)).congr_deriv ?_, ?_⟩
  · simp only [Function.comp_apply]
    ring
  · have e : Uc * yh x / (Us * φ0 x)
          * (φ0' * ϕ (y / yh x) + φ0 x * (ϕ' * (-(y * yh') / yh x ^ 2)))
        = Uc * yh x / (Us * φ0 x) * φ0' * ϕ (y / yh x) - Uc / Us * yh' * (y / yh x * ϕ') := by
      field_ring
    rw [e, h288]
    ring

/-- Exercise 5.43, Eq. (5.290): for `⟨φ⟩ = φ₀ϕ(y/y½)`, `∂⟨φ⟩/∂y = φ₀ϕ′/y½`; so the
constant-turbulent-diffusivity hypothesis
`−⟨vφ′⟩ = Γ_T∂⟨φ⟩/∂y = (ν_T/σ_T)∂⟨φ⟩/∂y = (ν̂_T/σ_T)U_s y½ ∂⟨φ⟩/∂y` (with `ν_T = ν̂_T U_s y½`)
gives the flux `−⟨vφ′⟩ = (ν̂_T/σ_T)U_sφ₀ϕ′(ξ)` and `−∂⟨vφ′⟩/∂y = (ν̂_T/σ_T)U_sφ₀ϕ″/y½`. -/
theorem scalarWake_flux {ϕ ϕ' : ℝ → ℝ} {ϕ'' : ℝ} (νT σT Us yh φ0 y : ℝ) (hy : yh ≠ 0)
    (hϕ : ∀ s, HasDerivAt ϕ (ϕ' s) s) (hϕ' : HasDerivAt ϕ' ϕ'' (y / yh)) :
    HasDerivAt (fun y => φ0 * ϕ (y / yh)) (φ0 * ϕ' (y / yh) / yh) y ∧
      HasDerivAt (fun y => νT / σT * Us * yh * (φ0 * ϕ' (y / yh) / yh))
        (νT / σT * Us * φ0 * ϕ'' / yh) y := by
  have hξ : HasDerivAt (fun y => y / yh) (1 / yh) y := (hasDerivAt_id' y).div_const yh
  refine ⟨(((hϕ (y / yh)).comp y hξ).const_mul φ0).congr_deriv ?_,
    ((((hϕ'.comp y hξ).const_mul φ0).div_const yh).const_mul (νT / σT * Us * yh)).congr_deriv ?_⟩
  · field_ring
  · have h1 : yh * (1 / yh) = 1 := by rw [mul_one_div, div_self hy]
    linear_combination (νT / σT * Us * φ0 * ϕ'' / yh) * h1

/-- Exercise 5.43, Eqs. (5.290)–(5.291): with the flux of (5.290),
`−∂⟨vφ′⟩/∂y = (ν̂_T/σ_T)U_sφ₀ϕ″/y½`, the scalar equation (5.286) reads
`U_c∂⟨φ⟩/∂x = (ν̂_T/σ_T)U_sφ₀ϕ″/y½`; combined with (5.289),
`(U_c y½/(U_sφ₀))∂⟨φ⟩/∂x = −S(ξϕ)′` (`X` = `(ξϕ)′`), it becomes `−S(ξϕ)′ = (ν̂_T/σ_T)ϕ″`
(5.291). -/
theorem scalarWake_equation (Uc Us yh φ0 νT σT S dphidx ϕ2 X : ℝ) (hs : Us ≠ 0) (hy : yh ≠ 0)
    (hφ : φ0 ≠ 0) (hσ : σT ≠ 0) (h286 : Uc * dphidx = νT / σT * Us * φ0 * ϕ2 / yh)
    (h289 : Uc * yh / (Us * φ0) * dphidx = -S * X) :
    -S * X = νT / σT * ϕ2 := by
  rw [← h289]
  calc Uc * yh / (Us * φ0) * dphidx = yh / (Us * φ0) * (Uc * dphidx) := by ring
    _ = νT / σT * ϕ2 := by
        rw [h286]
        field_ring

end PopeTF.Ch05
