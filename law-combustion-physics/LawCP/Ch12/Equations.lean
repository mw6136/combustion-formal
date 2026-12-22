import LawCP.Ch12.BoundaryLayer
import LawCP.Ch10.Formulation
import LawCP.Ch08.Governing

/-!
# The boundary-layer equations, their transformation, and the ignition problems (Law, Chapter 12)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch12.BoundaryLayer` with:

* the order-of-magnitude reduction of the two-dimensional equations (12.1.1)–(12.1.11): the scaled
  continuity equation, the boundary-layer scaling `Re ∼ (ℓ/δ)² ≫ 1`, the limits of the scaled
  momentum and scalar equations, and the external pressure gradient from Bernoulli's relation;
* the operator `L_b` (12.1.12)–(12.1.15), its coupling functions (12.1.46)–(12.1.47), the
  Howarth–Dorodnitzyn transformation (12.1.16)–(12.1.28) with the chain rule for `f(s, η)`, and the
  similarity cases (12.1.35)–(12.1.41);
* the boundary conditions (12.2.1)–(12.2.2) and the Blasius problem (12.2.7)–(12.2.8);
* ignition at the stagnation point (12.3.4)–(12.3.7), along the flat plate (12.3.8)–(12.3.15),
  and in the mixing layer (12.3.16)–(12.3.34), including the Gaussian-tail asymptotics
  (12.3.25)–(12.3.29) behind the mixing-layer scaling;
* the jet equations (12.4.1)–(12.4.13), (12.4.21), and the similarity reduction of the fuel
  equation (12.4.28);
* the supersonic flat plate (12.5.1)–(12.5.4), (12.5.10), and (12.5.12);
* the natural-convection equations (12.6.1)–(12.6.12) and (12.6.19).

## Main results

* `boundary_layer_scaling` — the two terms of continuity balance when `v ∼ uδ/ℓ`, and the
  viscous term balances convection exactly when `Re = (ℓ/δ)²`, Eqs. (12.1.5)–(12.1.6) and (12.1.8).
* `boundary_layer_limits` — as `δ/ℓ → 0` streamwise diffusion drops out and the pressure is
  uniform across the layer, Eqs. (12.1.2)–(12.1.4) and (12.1.9).
* `boundaryOp` — the boundary-layer operator `L_b(φ) = ρu ∂φ/∂x + ρv ∂φ/∂y − ∂(μ ∂φ/∂y)/∂y`,
  Eq. (12.1.15).
* `boundaryOp_coupling` — the coupling functions `T̃ + Ỹᵢ` and `Ỹ_F − Ỹ_O` satisfy `L_b = 0`,
  Eqs. (12.1.12)–(12.1.14), (12.1.46), and (12.4.21).
* `howarth_operator` — `L_b` in the Howarth–Dorodnitzyn variables, Eq. (12.1.23), and with it
  the transformed equations (12.1.24)–(12.1.26).
* `blasius_velocity_bounds` — for `f″(0) > 0` the Blasius velocity satisfies `0 ≤ f′(η) < 1`,
  Eqs. (12.2.7)–(12.2.8).
* `stagnation_ignition_criterion` — the inner problem at the stagnation point has a solution only
  for `Δ ≤ 1`, so ignition occurs for `Δ ≥ 1`, Eqs. (12.3.5), (12.3.7), and (12.3.15).
* `flat_plate_ignition_distance` — the criterion `Δ ≥ 1` holds exactly beyond the ignition
  distance `x_I = U∞[f″(0)]²/(2D)`, Eqs. (12.3.14)–(12.3.15).
* `gaussian_left_tail` — `f′ = λ + c₂√(2/λ)J(z)` with `J(z) = ∫_{−∞}^z e^{−t²} dt`, and
  `J(z) ∼ e^{−z²}/(2|z|)` as `z → −∞`, Eqs. (12.3.25)–(12.3.26).
* `mixing_layer_inner` — the streamwise term of the inner mixing-layer equation is of order
  `1/ln ε` and vanishes as `ε → 0`, Eqs. (12.3.30)–(12.3.32).
* `jet_momentum_flux_balance` — the momentum `J = ∫₀^∞ρu²(2πr)dr` of the jet does not change
  with `x`, Eqs. (12.4.2)–(12.4.4) and (12.4.6).
* `jet_fuel_reduction` — the jet fuel equation reduces to `(ηg′)′/Sc + (fg)′ = 0`,
  Eqs. (12.4.28)–(12.4.29).
* `supersonic_dissipation` — viscous dissipation gives the source `−2H̃(f″)²` of (12.5.2),
  Eqs. (12.5.1)–(12.5.3).
* `buoyant_pressure` — the pressure `p = −g cos θ∫_y^∞(ρ∞ − ρ) dy` of the natural-convection
  layer, Eqs. (12.6.2), (12.6.6), and (12.6.8).
-/

open Real Filter Topology MeasureTheory Set

namespace LawCP.BoundaryLayer

/-! ### Section 12.1.1: the boundary-layer approximation -/

/-- Eqs. (12.1.1), (12.1.16), (12.4.1), and (12.4.5): with `ρu = c ∂ψ/∂y` and `ρv = −c ∂ψ/∂x`, continuity
`∂(ρu)/∂x + ∂(ρv)/∂y = c(ψ_yx − ψ_xy)` vanishes when the mixed derivatives of `ψ` agree (`c = 1` for the
plane flow, `c = ρ_o` for the jet, with `r` in place of `y`). Here `ψy` is `∂ψ/∂y` along the `x`-line
and `ψx` is `∂ψ/∂x` along the `y`-line through the point. -/
theorem stream_function_continuity {ψy ψx : ℝ → ℝ} {x y ψyx ψxy c : ℝ}
    (h1 : HasDerivAt ψy ψyx x) (h2 : HasDerivAt ψx ψxy y) (hsym : ψxy = ψyx) :
    HasDerivAt (fun x => c * ψy x) (c * ψyx) x ∧ HasDerivAt (fun y => -(c * ψx y)) (-(c * ψxy)) y ∧
      c * ψyx + -(c * ψxy) = 0 := by
  refine ⟨h1.const_mul c, (h2.const_mul c).neg, ?_⟩
  rw [hsym]
  ring

/-- Eqs. (12.1.5)–(12.1.6) and (12.1.8): with `∂/∂x ∼ 1/ℓ` and `∂/∂y ∼ 1/δ`, the two terms of continuity
balance when `v ∼ uδ/ℓ` (12.1.6), so that in the scaled variables continuity keeps its form; and the
dominant viscous term of (12.1.2), of order `Re⁻¹(ℓ/δ)²`, balances convection exactly when
`Re = (ℓ/δ)²` (12.1.8). -/
theorem boundary_layer_scaling {U ℓ δ ρ ρux ρvy Re : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (hU : U ≠ 0)
    (hρ : ρ ≠ 0) (hRe : Re ≠ 0) :
    (ρ * U / ℓ * ρux + ρ * (U * δ / ℓ) / δ * ρvy = 0 ↔ ρux + ρvy = 0) ∧
      (Re⁻¹ * (ℓ / δ) ^ 2 = 1 ↔ Re = (ℓ / δ) ^ 2) := by
  constructor
  · have e : ρ * U / ℓ * ρux + ρ * (U * δ / ℓ) / δ * ρvy = ρ * U / ℓ * (ρux + ρvy) := by
      field_simp_ring
    have hk : ρ * U / ℓ ≠ 0 := div_ne_zero (mul_ne_zero hρ hU) hℓ
    rw [e]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hk
    · intro h
      rw [h, mul_zero]
  · constructor
    · intro h
      calc Re = Re * (Re⁻¹ * (ℓ / δ) ^ 2) := by rw [h, mul_one]
        _ = (ℓ / δ) ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hRe, one_mul]
    · intro h
      rw [← h]
      exact inv_mul_cancel₀ hRe

/-- Eqs. (12.1.7)–(12.1.8): a thin layer, `0 < δ/ℓ < 1`, requires a large Reynolds number,
`Re = (ℓ/δ)² > 1`. -/
theorem boundary_layer_reynolds {ℓ δ : ℝ} (hδ : δ ≠ 0) (h0 : 0 < δ / ℓ)
    (h1 : δ / ℓ < 1) : 1 < (ℓ / δ) ^ 2 := by
  have e : ℓ / δ = 1 / (δ / ℓ) := by field_simp_ring
  have hu : 1 < ℓ / δ := by
    rw [e, lt_div_iff₀ h0, one_mul]
    exact h1
  nlinarith

/-- Eqs. (12.1.2)–(12.1.4) and (12.1.9): in units of `U∞²/ℓ`, with `ε = δ/ℓ` and `Re = ε⁻²`, the scaled
x-momentum equation (12.1.2) reads `C_x = ε²A_x + B_x − P_x`, where `B_x` is the transverse viscous term
and `A_x` collects the other viscous terms; the y-momentum equation (12.1.3), multiplied by `ε`, gives the
transverse pressure gradient `P_y = ε²(B_y − C_y) + ε⁴A_y`; and the scalar equation (12.1.4) reads
`C_s = ε²A_s + B_s + W`. As `ε → 0` these become `C_x = B_x − P_x` (12.1.9), `P_y = 0`, and
`C_s = B_s + W`: streamwise diffusion drops out and the pressure is uniform across the layer. -/
theorem boundary_layer_limits (Ax Bx Px By Cy Ay As Bs W : ℝ) :
    Tendsto (fun ε : ℝ => ε ^ 2 * Ax + Bx - Px) (𝓝 0) (𝓝 (Bx - Px)) ∧
      Tendsto (fun ε : ℝ => ε ^ 2 * (By - Cy) + ε ^ 4 * Ay) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ε ^ 2 * As + Bs + W) (𝓝 0) (𝓝 (Bs + W)) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · have h : Tendsto (fun ε : ℝ => ε ^ 2 * Ax + Bx - Px) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 * Ax + Bx - Px)) :=
      (((hε.pow 2).mul_const Ax).add_const Bx).sub_const Px
    rwa [show (0 : ℝ) ^ 2 * Ax + Bx - Px = Bx - Px by ring] at h
  · have h : Tendsto (fun ε : ℝ => ε ^ 2 * (By - Cy) + ε ^ 4 * Ay) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 * (By - Cy) + (0 : ℝ) ^ 4 * Ay)) :=
      ((hε.pow 2).mul_const (By - Cy)).add ((hε.pow 4).mul_const Ay)
    rwa [show (0 : ℝ) ^ 2 * (By - Cy) + (0 : ℝ) ^ 4 * Ay = 0 by ring] at h
  · have h : Tendsto (fun ε : ℝ => ε ^ 2 * As + Bs + W) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 * As + Bs + W)) :=
      (((hε.pow 2).mul_const As).add_const Bs).add_const W
    rwa [show (0 : ℝ) ^ 2 * As + Bs + W = Bs + W by ring] at h

/-- Eqs. (12.1.9)–(12.1.11): in the inviscid external flow Bernoulli's relation
`p + ρ∞U²/2 = const` gives `dp/dx = −ρ∞U dU/dx` (12.1.10), so the momentum equation (12.1.9) with
`−∂p/∂x` on the right becomes (12.1.11) with `ρ∞U dU/dx` on the right. -/
theorem external_pressure_gradient {p U : ℝ → ℝ} {ρ x p' U' L : ℝ} (hp : HasDerivAt p p' x)
    (hU : HasDerivAt U U' x) (hB : ∀ x, p x + ρ * U x ^ 2 / 2 = p 0 + ρ * U 0 ^ 2 / 2) :
    p' = -(ρ * U x * U') ∧ (L = -p' → L = ρ * U x * U') := by
  have hU2 : HasDerivAt (fun x => U x ^ 2) (2 * U x * U') x := by simpa using hU.pow 2
  have h1 : HasDerivAt (fun x => p x + ρ * U x ^ 2 / 2) (p' + ρ * (2 * U x * U') / 2) x :=
    hp.add ((hU2.const_mul ρ).div_const 2)
  have h2 : HasDerivAt (fun x => p x + ρ * U x ^ 2 / 2) 0 x := by
    have e : (fun x => p x + ρ * U x ^ 2 / 2) = fun _ => p 0 + ρ * U 0 ^ 2 / 2 := funext hB
    rw [e]
    exact hasDerivAt_const _ _
  have h := h1.unique h2
  have hp' : p' = -(ρ * U x * U') := by linear_combination h
  exact ⟨hp', fun hL => by rw [hL, hp']; ring⟩

/-! ### Section 12.1.2: the operator `L_b` and the Howarth–Dorodnitzyn transformation -/

/-- Eq. (12.1.15): the boundary-layer operator `L_b(φ) = ρu ∂φ/∂x + ρv ∂φ/∂y − ∂(μ ∂φ/∂y)/∂y` at a point,
from `φ_x`, `φ_y`, and the `y`-derivative `τ_y` of `τ = μ ∂φ/∂y`. For the jet, (12.4.2), (12.4.21), and
(12.4.28), the coefficients are `ρur`, `ρvr`, and `μr` (or `μr/Sc`). -/
noncomputable def boundaryOp (ρu ρv φx φy τy : ℝ) : ℝ := ρu * φx + ρv * φy - τy

/-- Eqs. (12.1.12)–(12.1.14), (12.1.46), and (12.4.21): since `L_b(T̃) = −w_F` (12.1.13) and
`L_b(Ỹᵢ) = w_F` (12.1.14), the coupling function `βᵢ = T̃ + Ỹᵢ` has `L_b(βᵢ) = 0`; and since fuel and
oxidizer are consumed at the same scaled rate, `β_{F,O} = Ỹ_F − Ỹ_O` has `L_b(β_{F,O}) = 0`, which for the
jet operator is (12.4.21). -/
theorem boundaryOp_coupling {ρu ρv Tx Ty Tτ Yx Yy Yτ Ox Oy Oτ w : ℝ}
    (hT : boundaryOp ρu ρv Tx Ty Tτ = -w) (hY : boundaryOp ρu ρv Yx Yy Yτ = w)
    (hO : boundaryOp ρu ρv Ox Oy Oτ = w) :
    boundaryOp ρu ρv (Tx + Yx) (Ty + Yy) (Tτ + Yτ) = 0 ∧
      boundaryOp ρu ρv (Yx - Ox) (Yy - Oy) (Yτ - Oτ) = 0 := by
  unfold boundaryOp at *
  exact ⟨by linear_combination hT + hY, by linear_combination hY - hO⟩

/-- Eqs. (12.1.46)–(12.1.47): `L_b` annihilates constants and is linear, so `L_b(c₁ + c₃u) = c₃L_b(u)`;
with `L_b(u) = ρ∞U dU/dx = 0` (12.1.12) for `dU/dx = 0`, the coupling function `βᵢ = c₁ + c₃u` solves
`L_b(βᵢ) = 0`, as (12.1.47) states. -/
theorem boundaryOp_affine (ρu ρv ux uy uτ c3 : ℝ) :
    boundaryOp ρu ρv (0 + c3 * ux) (0 + c3 * uy) (0 + c3 * uτ) = c3 * boundaryOp ρu ρv ux uy uτ := by
  unfold boundaryOp
  ring

/-- Eq. (12.1.27): for `u = U(x)F` with `F = ∂f/∂η`, the product rule gives
`L_b(u) = U L_b(F) + ρu (dU/dx) F`. -/
theorem boundaryOp_scaled (ρu ρv U U' F Fx Fy Fτ : ℝ) :
    boundaryOp ρu ρv (U' * F + U * Fx) (U * Fy) (U * Fτ)
      = U * boundaryOp ρu ρv Fx Fy Fτ + ρu * U' * F := by
  unfold boundaryOp
  ring

/-- Eqs. (12.1.17)–(12.1.18): `s = ρ∞μ∞∫₀ˣU dx` has `ds/dx = ρ∞μ∞U`, and since `∫₀ʸρ dy` has `y`-derivative
`ρ`, `η = (U/√(2s))∫₀ʸρ dy` has `∂η/∂y = Uρ/√(2s)` (12.1.20). -/
theorem howarth_variables {U ρ : ℝ → ℝ} (hU : Continuous U) (hρ : Continuous ρ) (C Ux s x y : ℝ) :
    HasDerivAt (fun x => C * ∫ t in (0 : ℝ)..x, U t) (C * U x) x ∧
      HasDerivAt (fun y => Ux / Real.sqrt (2 * s) * ∫ t in (0 : ℝ)..y, ρ t)
        (Ux / Real.sqrt (2 * s) * ρ y) y :=
  ⟨((hU.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul C,
    ((hρ.integral_hasStrictDerivAt 0 y).hasDerivAt).const_mul _⟩

/-- Eq. (12.1.20), the chain rule for `F(a(x), b(x))` when `F` has the Fréchet derivative `L`:
`d/dx F(a, b) = a′ ∂F/∂a + b′ ∂F/∂b` with `∂F/∂a = L(1, 0)` and `∂F/∂b = L(0, 1)`. -/
theorem chain_rule_two_var {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ → ℝ} {a' b' x : ℝ}
    (hF : HasFDerivAt F L (a x, b x)) (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun x => F (a x, b x)) (a' * L (1, 0) + b' * L (0, 1)) x := by
  have h := hF.comp_hasDerivAt x (ha.prod hb)
  refine h.congr_deriv ?_
  have h1 : ((a', b') : ℝ × ℝ) = a' • ((1 : ℝ), (0 : ℝ)) + b' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h1, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]

/-- Eqs. (12.1.19)–(12.1.22): with `ψ = √(2s) f(s, η)` (12.1.19) and the chain rule (12.1.20),
`∂ψ/∂x = (s′/√(2s))f + √(2s)(s′f_s + η_x f_η)`. With `s′ = ρ∞μ∞U` this is
`−ρv = (ρ∞μ∞U/√(2s))(2sf_s + f) + √(2s)η_x f_η` (12.1.22) (`howarth_velocity_values`). -/
theorem howarth_stream_function {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {s η : ℝ → ℝ} {s' η' x : ℝ}
    (hF : HasFDerivAt F L (s x, η x)) (hs : HasDerivAt s s' x) (hη : HasDerivAt η η' x)
    (hpos : 0 < s x) :
    HasDerivAt (fun x => Real.sqrt (2 * s x) * F (s x, η x))
      (s' / Real.sqrt (2 * s x) * F (s x, η x)
        + Real.sqrt (2 * s x) * (s' * L (1, 0) + η' * L (0, 1))) x := by
  have hq : 0 < 2 * s x := by linarith
  have hsq : HasDerivAt (fun x => Real.sqrt (2 * s x)) (s' / Real.sqrt (2 * s x)) x :=
    ((hs.const_mul 2).sqrt hq.ne').congr_deriv (by
      have h0 : Real.sqrt (2 * s x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      field_simp_ring)
  exact hsq.mul (chain_rule_two_var hF hs hη)

/-- Eqs. (12.1.21)–(12.1.22) as values: with `q = √(2s)` (`q² = 2s`), at fixed `x` (`s′ = 0`)
`ρu = ∂ψ/∂y = q(0·f_s + (Uρ/q)f_η) = Uρf_η` (12.1.21), and with `s′ = CU`, `C = ρ∞μ∞`,
`ρv = −[(CU/q)f + q(CUf_s + η_x f_η)] = −(CU/q)(2sf_s + f) − qη_x f_η` (12.1.22). -/
theorem howarth_velocity_values {q s C U ρ Fs Fη F0 ηx : ℝ} (hq : q ^ 2 = 2 * s) (hq0 : q ≠ 0) :
    q * (0 * Fs + U * ρ / q * Fη) = U * ρ * Fη ∧
      -(C * U / q * F0 + q * (C * U * Fs + ηx * Fη))
        = -(C * U / q * (2 * s * Fs + F0)) - q * ηx * Fη := by
  refine ⟨by field_simp_ring, ?_⟩
  rw [← hq]
  field_simp_ring

/-- Eqs. (12.1.23)–(12.1.26): with `φ_x = CUΦ_s + η_xΦ_η`, `φ_y = (Uρ/q)Φ_η`, the Chapman–Rubesin form
`∂(μ ∂φ/∂y)/∂y = (CU²ρ/2s)Φ_ηη` (`C = ρ∞μ∞ = ρμ`), and the velocities (12.1.21)–(12.1.22),
`L_b(φ) = −(CU²ρ/2s)[Φ_ηη + fΦ_η + 2sf_sΦ_η − 2sf_ηΦ_s]` (12.1.23). Hence `L_b(φ) = S` becomes
`Φ_ηη + fΦ_η + 2sf_sΦ_η − 2sf_ηΦ_s = −(2s/CU²)(S/ρ)`, which with `S = ρ∞U dU/dx`, `−w_F`, and `w_F` is
(12.1.24), (12.1.25), and (12.1.26) (`howarth_momentum_coefficient`). -/
theorem howarth_operator {ρ U s C q ηx f fs fη Φs Φη Φηη φx φy τy ρu ρv S : ℝ}
    (hq : q ^ 2 = 2 * s) (hq0 : q ≠ 0) (hs0 : s ≠ 0) (hC : C ≠ 0) (hU : U ≠ 0) (hρ : ρ ≠ 0)
    (hφx : φx = C * U * Φs + ηx * Φη) (hφy : φy = U * ρ / q * Φη)
    (hτ : τy = C * U ^ 2 * ρ / (2 * s) * Φηη)
    (hρu : ρu = U * ρ * fη) (hρv : ρv = -(C * U / q * (2 * s * fs + f)) - q * ηx * fη) :
    boundaryOp ρu ρv φx φy τy
        = -(C * U ^ 2 * ρ / (2 * s)) * (Φηη + f * Φη + 2 * s * fs * Φη - 2 * s * fη * Φs) ∧
      (boundaryOp ρu ρv φx φy τy = S →
        Φηη + f * Φη + 2 * s * fs * Φη - 2 * s * fη * Φs = -(2 * s / (C * U ^ 2) * (S / ρ))) := by
  have key : boundaryOp ρu ρv φx φy τy
      = -(C * U ^ 2 * ρ / (2 * s)) * (Φηη + f * Φη + 2 * s * fs * Φη - 2 * s * fη * Φs) := by
    unfold boundaryOp
    rw [hφx, hφy, hτ, hρu, hρv]
    have e : C * U / q * (U * ρ / q) = C * U ^ 2 * ρ / (2 * s) := by
      rw [← hq]
      field_simp_ring
    linear_combination (norm := skip) -(2 * s * fs + f) * Φη * e
    field_simp_ring
  refine ⟨key, fun hS => ?_⟩
  rw [key] at hS
  rw [← hS]
  field_simp_ring

/-- Eq. (12.1.24): with `C = ρ∞μ∞` and `S = ρ∞U dU/dx`, the right side `−(2s/CU²)(S/ρ)` of
`howarth_operator` is `−(2s/μ∞U)(1/ρ) dU/dx`. -/
theorem howarth_momentum_coefficient {s ρinf μinf U U' ρ : ℝ} (hρinf : ρinf ≠ 0) (hμ : μinf ≠ 0)
    (hU : U ≠ 0) (hρ : ρ ≠ 0) :
    -(2 * s / (ρinf * μinf * U ^ 2) * (ρinf * U * U' / ρ)) = -(2 * s / (μinf * U) * (1 / ρ) * U') := by
  field_simp_ring

/-- Eqs. (12.1.27)–(12.1.28): with `L_b(∂f/∂η) = −(CU²ρ/2s)X` (12.1.23), where
`X = f_ηηη + ff_ηη + 2sf_sf_ηη − 2sf_ηf_sη`, and `ρu = Uρf_η`, the momentum equation
`U L_b(f_η) + ρu (dU/dx) f_η = ρ∞U dU/dx` (12.1.27) is `X = −(2s/CU²)(ρ∞/ρ − f_η²) dU/dx` (12.1.28). -/
theorem momentum_rearranged {C U ρ s X fη U' ρinf : ℝ} (hC : C ≠ 0) (hU : U ≠ 0) (hρ : ρ ≠ 0)
    (hs : s ≠ 0) :
    U * (-(C * U ^ 2 * ρ / (2 * s)) * X) + U * ρ * fη * U' * fη = ρinf * U * U' ↔
      X = -(2 * s / (C * U ^ 2) * (ρinf / ρ - fη ^ 2) * U') := by
  have hK : -(C * U ^ 3 * ρ / (2 * s)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hC (pow_ne_zero 3 hU)) hρ)
      (mul_ne_zero two_ne_zero hs))
  exact iff_of_sub_eq_mul hK (by field_simp_ring)

/-- Eqs. (12.1.34)–(12.1.37): for the stagnation flow `U = ax`, `2s/(ρ∞μ∞U²) = 1/a` (12.1.34), and the
right sides of (12.1.28), (12.1.26), and (12.1.25) become `−(ρ∞/ρ − f′²)`, `−w_F/(aρ)`, and `w_F/(aρ)`. -/
theorem stagnation_odes {a K ρinf ρ f1 w : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hK : K = 1 / a) :
    -(K * (ρinf / ρ - f1 ^ 2) * a) = -(ρinf / ρ - f1 ^ 2) ∧ -(K * (w / ρ)) = -(w / (a * ρ)) ∧
      K * (w / ρ) = w / (a * ρ) := by
  subst hK
  exact ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-- Eqs. (12.1.38)–(12.1.41): the momentum equation (12.1.28) decouples from the scalars when
`ρ∞/ρ = 1` (12.1.38): with `U = axᵐ` (12.1.39), `(2s/ρ∞μ∞U²)dU/dx = 2m/(m + 1)` (`falkner_skan`), and its
right side is `−[2m/(m + 1)](1 − f′²)`; or when `dU/dx = 0` (12.1.41), when the right side vanishes and
the equation is Blasius' equation (12.1.42). -/
theorem similarity_decoupled {K U' m f1 ρinf ρ : ℝ} (hK : K * U' = 2 * m / (m + 1)) :
    -(K * (1 - f1 ^ 2) * U') = -(2 * m / (m + 1) * (1 - f1 ^ 2)) ∧
      -(K * (ρinf / ρ - f1 ^ 2) * 0) = 0 := by
  refine ⟨?_, by ring⟩
  rw [← hK]
  ring

/-! ### Section 12.2: the ablating flat plate -/

/-- Eqs. (12.2.1)–(12.2.2): a coupling function `β = c₁ + c₂f′` with the no-slip condition `f′(0) = 0`,
`f′ → 1` at the edge, `β(0) = β_s`, and `β → β∞` has `c₁ = β_s` and `c₂ = β∞ − β_s`, which gives
(12.2.3)–(12.2.4). -/
theorem coupling_from_bc {β f1 : ℝ → ℝ} {c1 c2 βs βinf : ℝ} (hβ : ∀ η, β η = c1 + c2 * f1 η)
    (h0 : f1 0 = 0) (hinf : Tendsto f1 atTop (𝓝 1)) (hβ0 : β 0 = βs)
    (hβinf : Tendsto β atTop (𝓝 βinf)) : c1 = βs ∧ c2 = βinf - βs := by
  have hc1 : c1 = βs := by rw [← hβ0, hβ 0, h0, mul_zero, add_zero]
  have h2 : Tendsto β atTop (𝓝 (c1 + c2 * 1)) := by
    have h := (hinf.const_mul c2).const_add c1
    exact h.congr fun η => (hβ η).symm
  have h3 := tendsto_nhds_unique hβinf h2
  exact ⟨hc1, by rw [h3, hc1]; ring⟩

/-- Eqs. (12.2.7) and (12.5.1): along a solution of Blasius' equation `f‴ = −ff″`, with `F′ = f`, the
product `f″e^{F}` is constant, so `f″(η) = f″(0)e^{F(0) − F(η)}` keeps the sign of `f″(0)`. -/
theorem blasius_shear {f f2 F : ℝ → ℝ} (hF : ∀ η, HasDerivAt F (f η) η)
    (h2 : ∀ η, HasDerivAt f2 (-(f η * f2 η)) η) (η : ℝ) :
    f2 η * Real.exp (F η) = f2 0 * Real.exp (F 0) := by
  have hd : ∀ η, HasDerivAt (fun η => f2 η * Real.exp (F η)) 0 η := fun η =>
    ((h2 η).mul (hF η).exp).congr_deriv (by ring)
  exact eq_of_hasDerivAt_zero' hd η 0

/-- Eqs. (12.2.7)–(12.2.8): if `f″(0) > 0`, then `f″ > 0` everywhere (`blasius_shear`), so the velocity
`f′` increases; with `f′(0) = 0` and `f′(∞) = 1` it satisfies `0 ≤ f′(η) < 1` for `η ≥ 0`. -/
theorem blasius_velocity_bounds {f f1 f2 F : ℝ → ℝ} (hF : ∀ η, HasDerivAt F (f η) η)
    (h1 : ∀ η, HasDerivAt f1 (f2 η) η) (h2 : ∀ η, HasDerivAt f2 (-(f η * f2 η)) η)
    (h20 : 0 < f2 0) (h0 : f1 0 = 0) (hinf : Tendsto f1 atTop (𝓝 1)) {η : ℝ} (hη : 0 ≤ η) :
    0 < f2 η ∧ 0 ≤ f1 η ∧ f1 η < 1 := by
  have hpos : ∀ η, 0 < f2 η := by
    intro η
    have h := blasius_shear hF h2 η
    have hr : 0 < f2 η * Real.exp (F η) := by
      rw [h]
      exact mul_pos h20 (Real.exp_pos _)
    have he := Real.exp_pos (F η)
    nlinarith
  have hmono : StrictMono f1 := strictMono_of_deriv_pos fun x => by
    rw [(h1 x).deriv]
    exact hpos x
  refine ⟨hpos η, ?_, ?_⟩
  · rw [← h0]
    exact hmono.monotone hη
  · have hle : f1 (η + 1) ≤ 1 := hmono.monotone.ge_of_tendsto hinf (η + 1)
    have hlt : f1 η < f1 (η + 1) := hmono (by linarith)
    linarith

/-! ### Section 12.3: ignition -/

/-- Eqs. (12.3.3)–(12.3.6): at the stagnation surface (`ξ = 0`, `T̃ = T̃_s`, (12.3.4)) the reaction term of
(12.3.3) is `−[W(∞)]²Da_C Ỹ_OỸ_F e^{−T̃_a/T̃}`, and with `T̃ = T̃_s + εθ(χ)`, `χ = βξ/ε`, the inner equation is
that of the hot surface of Section 8.2, `θ″ = −(Δ/2)e^{θ/(1 + εθ/T̃_s)}`, with
`Δ = 2ε[W(∞)]²Da_C Ỹ_OỸ_F e^{−T̃_a/T̃_s}/β²` (12.3.6) (`Limit.hot_surface_inner_equation`). -/
theorem stagnation_ignition_inner {ε β W2 Da YO YF Ta Ts θ d2θ : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (hTs : Ts ≠ 0) (hεTa : ε * Ta = Ts ^ 2) (hden : Ts + ε * θ ≠ 0) :
    β ^ 2 / ε * d2θ = -(W2 * Da) * (YO * YF) * Real.exp (-Ta / (Ts + ε * θ)) ↔
      d2θ = -((2 * ε * (W2 * Da) * (YO * YF) * Real.exp (-Ta / Ts) / β ^ 2) / 2)
        * Real.exp (θ / (1 + ε * θ / Ts)) :=
  (Limit.hot_surface_inner_equation (θ0 := 0) hε hβ hTs hεTa hden).2

/-- Eqs. (12.3.5), (12.3.7), and (12.3.15): the inner problem `θ″ = −(Δ/2)e^θ` with `θ(0) = 0` and the
matching `θ′ → −1` to the frozen outer solution, which reaches the free stream (12.3.5), has a solution
only for `Δ ≤ 1` (`Limit.hot_surface_ignition_criterion`); ignition therefore occurs for `Δ ≥ 1`. -/
theorem stagnation_ignition_criterion {θ θ' : ℝ → ℝ} {Δ : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (-(Δ / 2) * Real.exp (θ χ)) χ)
    (h1 : Tendsto θ' atTop (𝓝 (-1))) (h0 : Tendsto (fun χ => Real.exp (θ χ)) atTop (𝓝 0))
    (hθ0 : θ 0 = 0) : Δ ≤ 1 :=
  (Limit.hot_surface_ignition_criterion hθ hθ' h1 h0 hθ0).1

/-- Eqs. (12.3.8)–(12.3.9) and (12.5.3): for the flat plate, `U = U∞` and `s = ρ∞μ∞U∞x`, so
`2s/(ρ∞μ∞U∞²) = 2x/U∞` and `2s ∂/∂s = 2x ∂/∂x`; with `f = f(η)` (`f_s = 0`), the equations (12.1.25)–(12.1.26)
with source `S = ±w_F/ρ` become `T̃_ηη + fT̃_η − 2xf′T̃_x = (2x/U∞)S`, which is (12.3.8) and (12.3.9). -/
theorem flat_plate_variables {C U x Φx Φη Φηη f fη S : ℝ} (hC : C ≠ 0) (hU : U ≠ 0) :
    2 * (C * U * x) / (C * U ^ 2) = 2 * x / U ∧ 2 * (C * U * x) * (Φx / (C * U)) = 2 * x * Φx ∧
      (Φηη + f * Φη + 2 * (C * U * x) * 0 * Φη - 2 * (C * U * x) * fη * (Φx / (C * U))
          = 2 * (C * U * x) / (C * U ^ 2) * S ↔
        Φηη + f * Φη - 2 * x * fη * Φx = 2 * x / U * S) := by
  have e0 : 2 * (C * U * x) / (C * U ^ 2) = 2 * x / U := by field_simp_ring
  have e1 : Φηη + f * Φη + 2 * (C * U * x) * 0 * Φη - 2 * (C * U * x) * fη * (Φx / (C * U))
      = Φηη + f * Φη - 2 * x * fη * Φx := by field_simp_ring
  refine ⟨e0, by field_simp_ring, ?_⟩
  rw [e1, e0]

/-- Eqs. (12.3.10)–(12.3.13): with `ξ = f′` and `f″ ≈ f″(0)` next to the plate, (12.3.11) reads
`[f″(0)]²T̃_ξξ − 2ξxT̃_x = R`; with the inner variable `χ = βξ/ε` (so `ξ = εχ/β` and
`∂²/∂ξ² = (β/ε)²∂²/∂χ²`) this is `T̃_χχ − (2xχ/[f″(0)]²)(ε/β)³T̃_x = [ε/(βf″(0))]²R`, which is
(12.3.12) with the factor `χ` that the printed coefficient omits (`χ = O(1)` in the inner region;
see the corrigendum in the README), and the streamwise term vanishes as `ε → 0` (12.3.13). -/
theorem flat_plate_inner {f0 β ε χ x Tχχ Tx R : ℝ} (hf0 : f0 ≠ 0) (hβ : β ≠ 0) (hε : ε ≠ 0) :
    (f0 ^ 2 * ((β / ε) ^ 2 * Tχχ) - 2 * (ε * χ / β) * x * Tx = R ↔
        Tχχ - 2 * x * χ / f0 ^ 2 * (ε / β) ^ 3 * Tx = (ε / (β * f0)) ^ 2 * R) ∧
      Tendsto (fun ε : ℝ => 2 * x * χ / f0 ^ 2 * (ε / β) ^ 3) (𝓝 0) (𝓝 0) := by
  have hK : f0 ^ 2 * (β / ε) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hf0) (pow_ne_zero 2 (div_ne_zero hβ hε))
  refine ⟨iff_of_sub_eq_mul hK (by field_simp_ring), ?_⟩
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  have h : Tendsto (fun ε : ℝ => 2 * x * χ / f0 ^ 2 * (ε / β) ^ 3) (𝓝 0)
      (𝓝 (2 * x * χ / f0 ^ 2 * ((0 : ℝ) / β) ^ 3)) :=
    ((hid.div_const β).pow 3).const_mul _
  rwa [show 2 * x * χ / f0 ^ 2 * ((0 : ℝ) / β) ^ 3 = 0 by ring] at h

/-- Eqs. (12.3.14)–(12.3.15): under local similarity the reduced Damköhler number grows linearly with
the distance, `Δ(x) = [2x/(U∞[f″(0)]²)]D` with `D = 2Da_Cε Ỹ_O,∞Ỹ_F,∞e^{−T̃_a/T̃_s}/(β²ρ_s) > 0`, so the
criterion `Δ ≥ 1` holds exactly beyond the ignition distance `x_I = U∞[f″(0)]²/(2D)`. -/
theorem flat_plate_ignition_distance {U f0 D x : ℝ} (hU : 0 < U) (hf0 : 0 < f0) (hD : 0 < D) :
    1 ≤ 2 * x / (U * f0 ^ 2) * D ↔ U * f0 ^ 2 / (2 * D) ≤ x := by
  have hP : 0 < U * f0 ^ 2 := mul_pos hU (pow_pos hf0 2)
  have e : 2 * x / (U * f0 ^ 2) * D = 2 * D * x / (U * f0 ^ 2) := by ring
  rw [e, one_le_div hP, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * D)]
  constructor <;> intro h <;> linarith

/-- Eq. (12.5.12): with temperature recovery the heat-transfer parameter `β` becomes `β − H̃`, and the
ignition distance follows from `flat_plate_ignition_distance` with `(β − H̃)²` in `D`. -/
theorem supersonic_ignition_distance {U f0 Da ε β H ρs YY E x : ℝ} (hU : 0 < U) (hf0 : 0 < f0)
    (hD : 0 < 2 * Da * ε / ((β - H) ^ 2 * ρs) * YY * E) :
    1 ≤ 2 * x / (U * f0 ^ 2) * (2 * Da * ε / ((β - H) ^ 2 * ρs) * YY * E) ↔
      U * f0 ^ 2 / (2 * (2 * Da * ε / ((β - H) ^ 2 * ρs) * YY * E)) ≤ x :=
  flat_plate_ignition_distance hU hf0 hD

/-- Eqs. (12.3.14) and (12.5.10): under local similarity (the `x`-derivative dropped) in `ξ = f′`,
where `T̃_ηη + fT̃_η = (f″)²T̃_ξξ` (`blasius_transform`), the energy equation (12.5.2) is
`T̃_ξξ = (f″)⁻²(2x/U∞)(w_F/ρ) − 2H̃` (12.5.10), which for `H̃ = 0` is (12.3.14). -/
theorem supersonic_local_similarity {f2 Tξξ R H : ℝ} (hf2 : f2 ≠ 0) :
    f2 ^ 2 * Tξξ = R - 2 * H * f2 ^ 2 ↔ Tξξ = 1 / f2 ^ 2 * R - 2 * H :=
  iff_of_sub_eq_mul (pow_ne_zero 2 hf2) (by field_simp_ring)

/-- Eqs. (12.3.16)–(12.3.20): with `f′(−∞) = λ` and `f′(∞) = 1` (12.3.16), `ξ = (f′ − λ)/(1 − λ)` (12.3.20)
runs from `0` (hot inert stream) to `1` (cold stream), and the initial profile `T̃ = T̃_{−∞} − βξ`
(12.3.19), with `β = T̃_{−∞} − T̃∞`, meets the conditions (12.3.17); the concentrations (12.3.18) are
`Ỹᵢ,∞ξ` in the frozen state. -/
theorem mixing_layer_bcs {f1 : ℝ → ℝ} {lam Tm Tinf Yinf : ℝ} (hlam : lam ≠ 1)
    (hm : Tendsto f1 atBot (𝓝 lam)) (hp : Tendsto f1 atTop (𝓝 1)) :
    Tendsto (fun η => (f1 η - lam) / (1 - lam)) atBot (𝓝 0) ∧
      Tendsto (fun η => (f1 η - lam) / (1 - lam)) atTop (𝓝 1) ∧
      Tm - (Tm - Tinf) * 0 = Tm ∧ Tm - (Tm - Tinf) * 1 = Tinf ∧ Yinf * 0 = 0 ∧
      Yinf * 1 = Yinf := by
  have h1 : (1 : ℝ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  refine ⟨?_, ?_, by ring, by ring, by ring, by ring⟩
  · have h := (hm.sub_const lam).div_const (1 - lam)
    rw [sub_self, zero_div] at h
    exact h
  · have h := (hp.sub_const lam).div_const (1 - lam)
    rw [div_self h1] at h
    exact h

/-- The Mills ratio of the Gaussian tail tends to one: `bỹe^{bỹ²/2}∫_ỹ^∞e^{−bs²/2}ds → 1` (from
`Aerodynamics.mills_ratio_expansion`). -/
theorem mills_ratio_tendsto_one {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y => -Aerodynamics.cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2)) atTop (𝓝 1) := by
  have h0 := (Aerodynamics.mills_ratio_expansion hb).div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 := h0.add_const 1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  show y ^ 2 * (-Aerodynamics.cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1) / y ^ 2 + 1
    = -Aerodynamics.cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2)
  field_simp_ring

/-- Eqs. (12.3.25)–(12.3.26): `J(z) = −I(−z; 2)` has `J′(z) = e^{−z²}` and `J → 0` as `z → −∞`, so it is
`∫_{−∞}^z e^{−t²} dt = (√π/2)erfc(z)` in the book's normalization of erfc, and `f′ = λ + c₂√(2/λ)J(z)`
(12.3.25); and `J(z) ∼ e^{−z²}/(2|z|)`, that is, `−2ze^{z²}J(z) → 1` as `z → −∞`, which is
`erfc(z) ∼ −e^{−z²}/(√π z)` and gives (12.3.26). -/
theorem gaussian_left_tail :
    (∀ z, HasDerivAt (fun z => -Aerodynamics.cfI 2 (-z)) (Real.exp (-z ^ 2)) z) ∧
      Tendsto (fun z => -Aerodynamics.cfI 2 (-z)) atBot (𝓝 0) ∧
      Tendsto (fun z => -Aerodynamics.cfI 2 (-z) * (-2 * z) * Real.exp (z ^ 2)) atBot (𝓝 1) := by
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have h := ((Aerodynamics.hasDerivAt_cfI 2 (-z)).comp z (hasDerivAt_id' z).neg).neg
    refine h.congr_deriv ?_
    have e : -(2 / 2 : ℝ) * (-z) ^ 2 = -z ^ 2 := by ring
    rw [e]
    ring
  · have h := ((Aerodynamics.cfI_tendsto_atTop two_pos).comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h
    exact h
  · have h := (mills_ratio_tendsto_one two_pos).comp tendsto_neg_atBot_atTop
    refine h.congr fun z => ?_
    show -Aerodynamics.cfI 2 (-z) * (2 * -z) * Real.exp (2 / 2 * (-z) ^ 2)
      = -Aerodynamics.cfI 2 (-z) * (-2 * z) * Real.exp (z ^ 2)
    rw [show (2 : ℝ) / 2 * (-z) ^ 2 = z ^ 2 by ring]
    ring

/-- `ln y/y² → 0` as `y → ∞`. -/
theorem log_div_sq_tendsto_zero : Tendsto (fun y : ℝ => Real.log y / y ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with y hy
    exact div_nonneg (Real.log_nonneg hy) (sq_nonneg y)
  · filter_upwards [eventually_ge_atTop 1] with y hy
    have hy0 : 0 < y := by linarith
    have hl : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    rw [div_le_div_iff₀ (pow_pos hy0 2) hy0]
    nlinarith [mul_le_mul_of_nonneg_right hl hy0.le]

/-- Eqs. (12.3.27)–(12.3.28): if `ξ = Ag(z)e^{−z²}/(−z)` with `A > 0` and `g → 1` as `z → −∞` (the form of
(12.3.27), by `gaussian_left_tail`, with `A = c₂/[√(2λ)(1 − λ)]`), then `ln ξ/z² → −1`, that is,
`ln ξ ∼ −z²` (12.3.28). -/
theorem log_gaussian_tail {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (hg : Tendsto g atBot (𝓝 1)) :
    Tendsto (fun z => Real.log (A * g z * Real.exp (-z ^ 2) / (-z)) / z ^ 2) atBot (𝓝 (-1)) := by
  have hz2 : Tendsto (fun z : ℝ => z ^ 2) atBot atTop := by
    refine tendsto_atTop_mono' atBot ?_ tendsto_neg_atBot_atTop
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with z hz
    show -z ≤ z ^ 2
    nlinarith [sq_nonneg (z + 1)]
  have hlogg : Tendsto (fun z => Real.log (g z)) atBot (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hg
    rw [Real.log_one] at h
    exact h
  have t1 : Tendsto (fun z => (Real.log A + Real.log (g z)) / z ^ 2) atBot (𝓝 0) :=
    (tendsto_const_nhds.add hlogg).div_atTop hz2
  have t2 : Tendsto (fun z : ℝ => Real.log (-z) / z ^ 2) atBot (𝓝 0) :=
    (log_div_sq_tendsto_zero.comp tendsto_neg_atBot_atTop).congr fun z => by
      simp only [Function.comp_apply, neg_sq]
  have hsum := (t1.sub t2).sub_const 1
  rw [show (0 : ℝ) - 0 - 1 = -1 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_lt_atBot 0, hg.eventually (eventually_gt_nhds zero_lt_one)]
    with z hz hgz
  have hz0 : z ≠ 0 := hz.ne
  have hnz : 0 < -z := by linarith
  have hlog : Real.log (A * g z * Real.exp (-z ^ 2) / (-z))
      = Real.log A + Real.log (g z) - z ^ 2 - Real.log (-z) := by
    rw [Real.log_div (mul_pos (mul_pos hA hgz) (Real.exp_pos _)).ne' hnz.ne',
      Real.log_mul (mul_pos hA hgz).ne' (Real.exp_pos _).ne', Real.log_mul hA.ne' hgz.ne',
      Real.log_exp]
    ring
  show (Real.log A + Real.log (g z)) / z ^ 2 - Real.log (-z) / z ^ 2 - 1
    = Real.log (A * g z * Real.exp (-z ^ 2) / (-z)) / z ^ 2
  rw [hlog]
  linear_combination (z * z⁻¹ + 1) * mul_inv_cancel₀ hz0

/-- Eq. (12.3.29), second relation: with `ln ξ ∼ −z²` (`log_gaussian_tail`), `λ(2z²)ξ² ∼ −λξ² ln ξ²`, that is,
the ratio `2z²/(−ln ξ²)` tends to one as `z → −∞`. -/
theorem log_gaussian_ratio {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (hg : Tendsto g atBot (𝓝 1)) :
    Tendsto (fun z => 2 * z ^ 2 / -Real.log ((A * g z * Real.exp (-z ^ 2) / (-z)) ^ 2)) atBot
      (𝓝 1) := by
  have h0 := log_gaussian_tail hA hg
  have h := h0.neg.inv₀ (by norm_num : -(-1 : ℝ) ≠ 0)
  rw [show (-(-1 : ℝ))⁻¹ = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0,
    h0.eventually (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))] with z hz hL
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne
  have hL0 : Real.log (A * g z * Real.exp (-z ^ 2) / (-z)) ≠ 0 := by
    intro h1
    rw [h1, zero_div] at hL
    exact lt_irrefl 0 hL
  have key : ∀ L : ℝ, L ≠ 0 → (-(L / z ^ 2))⁻¹ = 2 * z ^ 2 / -((2 : ℕ) * L) := by
    intro L hL'
    push_cast
    field_simp_ring
  show (-(Real.log (A * g z * Real.exp (-z ^ 2) / (-z)) / z ^ 2))⁻¹
    = 2 * z ^ 2 / -Real.log ((A * g z * Real.exp (-z ^ 2) / (-z)) ^ 2)
  rw [Real.log_pow]
  exact key _ hL0

/-- Eq. (12.3.29), first relation: with `f″ = ce^{−z²}` (12.3.24) and `ξ = −ce^{−z²}/[√(2λ)(1 − λ)z]`
(12.3.27), `[f″/(1 − λ)]² = λ(2z²)ξ²` exactly. -/
theorem mixing_layer_coefficient {c z lam E : ℝ} (hz : z ≠ 0) (hlam : 0 < lam) (hl1 : lam ≠ 1) :
    (c * E / (1 - lam)) ^ 2
      = lam * (2 * z ^ 2) * (-(c / Real.sqrt (2 * lam) / (1 - lam)) * E / z) ^ 2 := by
  have key : ∀ s : ℝ, s ^ 2 = 2 * lam → s ≠ 0 →
      (c * E / (1 - lam)) ^ 2 = lam * (2 * z ^ 2) * (-(c / s / (1 - lam)) * E / z) ^ 2 := by
    intro s hs hs0
    have h1 : (1 : ℝ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
    have e : lam * (2 * z ^ 2) = s ^ 2 * z ^ 2 := by rw [hs]; ring
    rw [e]
    field_simp_ring
  exact key _ (Real.sq_sqrt (by linarith)) (Real.sqrt_pos.mpr (by linarith)).ne'

/-- Eqs. (12.3.30)–(12.3.32): near `ξ → 0`, where `λ + (1 − λ)ξ ≈ λ`, the stretching `ξ = εχ` keeps
`ξ²∂²/∂ξ² = χ²∂²/∂χ²`, and `ln ξ² = 2 ln ε + 2 ln χ ∼ 2 ln ε` as `ε → 0` for fixed `χ`; with this, the equation
`−λχ²(2 ln ε)T̃_χχ − 2xλT̃_x = (2x/U∞)W` (12.3.30) is `χ²T̃_χχ + (x/ln ε)T̃_x = −[x/(U_{−∞} ln ε)]W` with
`U_{−∞} = λU∞` (12.3.31), and the streamwise term, of order `1/ln ε`, vanishes as `ε → 0` (12.3.32). -/
theorem mixing_layer_inner {lam U Um x χ T2 Tx W ε : ℝ} (hlam : lam ≠ 0)
    (hU : lam * U = Um) (hε : ε ≠ 0) (hχ : χ ≠ 0) (hL : Real.log ε ≠ 0) :
    (ε * χ) ^ 2 * (T2 / ε ^ 2) = χ ^ 2 * T2 ∧
      Real.log ((ε * χ) ^ 2) = 2 * Real.log ε + 2 * Real.log χ ∧
      Tendsto (fun ε => (2 * Real.log ε + 2 * Real.log χ) / (2 * Real.log ε)) (𝓝[≠] 0) (𝓝 1) ∧
      (-lam * (χ ^ 2 * (2 * Real.log ε)) * T2 - 2 * x * lam * Tx = 2 * x / U * W ↔
        χ ^ 2 * T2 + x / Real.log ε * Tx = -(x / (Um * Real.log ε)) * W) ∧
      Tendsto (fun ε => x / Real.log ε) (𝓝[≠] 0) (𝓝 0) := by
  subst hU
  have hlog0 : Tendsto (fun ε => Real.log χ / Real.log ε) (𝓝[≠] 0) (𝓝 0) :=
    LawCP.tendsto_div_atBot_zero tendsto_const_nhds Real.tendsto_log_nhdsWithin_zero
  refine ⟨by linear_combination (χ ^ 2 * T2 * (ε * ε⁻¹ + 1)) * mul_inv_cancel₀ hε, ?_, ?_, ?_,
    LawCP.tendsto_div_atBot_zero tendsto_const_nhds Real.tendsto_log_nhdsWithin_zero⟩
  · rw [Real.log_pow, Real.log_mul hε hχ]
    push_cast
    ring
  · have h := hlog0.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Real.tendsto_log_nhdsWithin_zero.eventually (eventually_lt_atBot 0)] with e he
    have he0 : Real.log e ≠ 0 := he.ne
    show 1 + Real.log χ / Real.log e = (2 * Real.log e + 2 * Real.log χ) / (2 * Real.log e)
    rw [eq_div_iff (mul_ne_zero two_ne_zero he0)]
    linear_combination (2 * Real.log χ) * mul_inv_cancel₀ he0
  · have hK : -(2 * lam * Real.log ε) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hlam) hL)
    exact iff_of_sub_eq_mul hK (by
      linear_combination (2 * x * lam * Tx + 2 * x * W * U⁻¹) * mul_inv_cancel₀ hL
        + (2 * x * W * U⁻¹ * (Real.log ε * (Real.log ε)⁻¹)) * mul_inv_cancel₀ hlam)

/-- Eq. (12.3.33): the ignition criterion of the nonsimilar solution is the first appearance of a local
temperature maximum, where `∂T̃/∂η = 0`. -/
theorem temperature_bulge {T : ℝ → ℝ} {T' ηI : ℝ} (hmax : IsLocalMax T ηI)
    (hd : HasDerivAt T T' ηI) : T' = 0 :=
  hmax.hasDerivAt_eq_zero hd

/-- Eq. (12.3.34): if the criterion of (12.3.32) reads `[x/(ρ_{−∞}U_{−∞}ℓ)](f°)²K = 1`, with the reaction
rate proportional to `(f°)²` and `ℓ`, `K` fixed, then `x_I = [ρ_{−∞}U_{−∞}/(f°)²](ℓ/K) ∝ ρ_{−∞}U_{−∞}/(f°)²`. -/
theorem ignition_distance_scaling {x ρ U f0 K l : ℝ} (hK : K ≠ 0) (hf : f0 ≠ 0) (hl : l ≠ 0)
    (hρU : ρ * U ≠ 0) (h : x / (ρ * U * l) * (f0 ^ 2 * K) = 1) :
    x = ρ * U / f0 ^ 2 * (l / K) := by
  have hd : ρ * U * l ≠ 0 := mul_ne_zero hρU hl
  have h2 : x * (f0 ^ 2 * K) = ρ * U * l := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hd] at h
    exact h
  have hf2 : f0 ^ 2 * K ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf) hK
  have e : x = ρ * U * l / (f0 ^ 2 * K) := by
    rw [eq_div_iff hf2]
    exact h2
  rw [e]
  field_simp_ring

/-! ### Section 12.4: jet flows -/

/-- Eqs. (12.4.1)–(12.4.2): with continuity `∂(ρur)/∂x + ∂(ρvr)/∂r = 0`, the convective terms of the
momentum equation are in conservation form,
`ρur u_x + ρvr u_r = ∂(ρu²r)/∂x + ∂(ρuvr)/∂r` (product rule with `A = ρur`, `B = ρvr`). -/
theorem jet_conservative_form {u ux ur A Ax B Br : ℝ} (hcont : Ax + Br = 0) :
    (Ax * u + A * ux) + (Br * u + B * ur) = A * ux + B * ur := by
  linear_combination u * hcont

/-- Eqs. (12.4.3)–(12.4.4): a radial flux `F` with `F(0) = 0` (axis, `∂u/∂r = 0` and `v = 0`) and `F → 0`
as `r → ∞` integrates to zero, `∫₀^∞ ∂F/∂r dr = 0`. -/
theorem jet_radial_flux_integral {F F' : ℝ → ℝ} (hc : ContinuousWithinAt F (Ici 0) 0)
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (F' r) r) (hint : IntegrableOn F' (Ioi 0))
    (h0 : F 0 = 0) (hinf : Tendsto F atTop (𝓝 0)) : ∫ r in Ioi (0 : ℝ), F' r = 0 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hinf, h0, sub_zero]

/-- Eqs. (12.4.2)–(12.4.4) and (12.4.6): in conservation form (`jet_conservative_form`),
`∂(ρu²r)/∂x = ∂(μr ∂u/∂r)/∂r − ∂(ρuvr)/∂r`; the viscous flux `H = μr ∂u/∂r` and the convective flux
`F = ρuvr` vanish on the axis (12.4.3) and far away (12.4.4), so `∫₀^∞ ∂(ρu²r)/∂x dr = 0`: the momentum
`J = ∫₀^∞ρu²(2πr)dr` does not change with `x`. -/
theorem jet_momentum_flux_balance {A F F' H H' : ℝ → ℝ}
    (hF0 : ContinuousWithinAt F (Ici 0) 0) (hH0 : ContinuousWithinAt H (Ici 0) 0)
    (hF : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (F' r) r) (hH : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt H (H' r) r)
    (hFi : IntegrableOn F' (Ioi 0)) (hHi : IntegrableOn H' (Ioi 0))
    (hF00 : F 0 = 0) (hH00 : H 0 = 0) (hFinf : Tendsto F atTop (𝓝 0))
    (hHinf : Tendsto H atTop (𝓝 0)) (hA : ∀ r, A r = H' r - F' r) :
    ∫ r in Ioi (0 : ℝ), A r = 0 := by
  simp only [hA]
  rw [integral_sub hHi hFi, jet_radial_flux_integral hH0 hH hHi hH00 hHinf,
    jet_radial_flux_integral hF0 hF hFi hF00 hFinf, sub_zero]

/-- Eqs. (12.4.7)–(12.4.9): with `ψ ∼ xᵖf(η)`, `η ∼ r/xⁿ` (12.4.7), the scalings (12.4.8) give
`u ∼ x^{p−2n}`, `J ∼ x^{2(p−2n)+2n}`, inertia `∼ x^{2(p−2n)−1}`, and viscous force `∼ x^{p−4n}`; a constant
`J` and the balance of inertia and viscosity force `p = n = 1`, which gives `η = r̃/x` (12.4.9). -/
theorem jet_exponents {p n : ℝ} (hJ : 2 * (p - 2 * n) + 2 * n = 0)
    (hbal : (p - 2 * n) + (p - 2 * n - 1) = p - 4 * n) : p = 1 ∧ n = 1 := by
  constructor <;> linarith

/-- Eqs. (12.4.9)–(12.4.11): `r̃² = 2∫₀ʳ(ρ/ρ_o)r dr` (12.4.11) has `d(r̃²)/dr = 2ρr/ρ_o`, and for constant
density it is `r²`, so that `η = r̃/x` (12.4.9) reduces to `r/x`. -/
theorem jet_radial_variable {ρ : ℝ → ℝ} (hρ : Continuous ρ) (ρo r : ℝ) :
    HasDerivAt (fun r => 2 * ∫ t in (0 : ℝ)..r, ρ t / ρo * t) (2 * (ρ r / ρo * r)) r ∧
      2 * ∫ t in (0 : ℝ)..r, t = r ^ 2 := by
  have hc : Continuous fun t => ρ t / ρo * t := (hρ.div_const ρo).mul continuous_id
  refine ⟨((hc.integral_hasStrictDerivAt 0 r).hasDerivAt).const_mul 2, ?_⟩
  rw [integral_id]
  ring

/-- Eqs. (12.4.10) and (12.4.13): with `ψ = (μ_o x/ρ_o)f(η)` (12.4.10),
`ρvr = −ρ_o ∂ψ/∂x = −μ_o(f + xf′ ∂η/∂x)` (12.4.13a). -/
theorem jet_radial_velocity {f η : ℝ → ℝ} {f' η' μo ρo x : ℝ} (hρo : ρo ≠ 0)
    (hf : HasDerivAt f f' (η x)) (hη : HasDerivAt η η' x) :
    HasDerivAt (fun x => μo * x / ρo * f (η x)) (μo / ρo * (f (η x) + x * f' * η')) x ∧
      -ρo * (μo / ρo * (f (η x) + x * f' * η')) = -(μo * (f (η x) + x * f' * η')) := by
  constructor
  · have h1 : HasDerivAt (fun x => μo * x / ρo) (μo * 1 / ρo) x :=
      ((hasDerivAt_id' x).const_mul μo).div_const ρo
    have h2 : HasDerivAt (fun x => f (η x)) (f' * η') x := hf.comp x hη
    exact (h1.mul h2).congr_deriv (by ring)
  · field_simp_ring

/-- Eq. (12.4.13b): for incompressible flow `η = r/x`, `∂η/∂x = −r/x²`, and
`ρvr = −μ_o(f + xf′(−r/x²)) = −μ_o(f − ηf′)`. -/
theorem jet_radial_velocity_incompressible {f0 f1 μo r x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => r / x) (-(r / x ^ 2)) x ∧
      -(μo * (f0 + x * f1 * -(r / x ^ 2))) = -(μo * (f0 - r / x * f1)) :=
  ⟨((hasDerivAt_const x r).div (hasDerivAt_id' x) hx).congr_deriv (by field_simp_ring),
    by field_simp_ring⟩

/-- The `x`-derivative of a jet similarity form: for `G(x) = g(r/x)/x`,
`∂G/∂x = −[g(η) + ηg′(η)]/x²` with `η = r/x`. -/
theorem jet_similarity_ansatz {g : ℝ → ℝ} {g' r x : ℝ} (hx : x ≠ 0)
    (hg : HasDerivAt g g' (r / x)) :
    HasDerivAt (fun x => g (r / x) / x) (-(g (r / x) + r / x * g') / x ^ 2) x := by
  have hη : HasDerivAt (fun x => r / x) ((0 * x - r * 1) / x ^ 2) x :=
    (hasDerivAt_const x r).div (hasDerivAt_id' x) hx
  have h2 : HasDerivAt (fun x => g (r / x)) (g' * ((0 * x - r * 1) / x ^ 2)) x := hg.comp x hη
  exact (h2.div (hasDerivAt_id' x) hx).congr_deriv (by field_simp_ring)

/-- Eqs. (12.4.28)–(12.4.29): with `ρur = μ_o f′(η)` and `ρvr = −μ_o(f − ηf′)` (12.4.12)–(12.4.13),
`η = r/x`, the form `Y_F = g(η)/x` has `∂Y_F/∂x = −(g + ηg′)/x²` (`jet_similarity_ansatz`),
`∂Y_F/∂r = g′/x²`, and `∂[(μ_o r/Sc) ∂Y_F/∂r]/∂r = [μ_o/(Sc x²)](g′ + ηg″)`, so the fuel equation (12.4.28)
reduces to the ordinary differential equation `(g′ + ηg″)/Sc + (f′g + fg′) = 0`, that is,
`(ηg′)′/Sc + (fg)′ = 0`. -/
theorem jet_fuel_reduction {g g1 g2 : ℝ → ℝ} {μo Sc x r f0 f1 : ℝ} (hx : x ≠ 0) (hμ : μo ≠ 0)
    (hSc : Sc ≠ 0) (h1 : HasDerivAt g (g1 (r / x)) (r / x))
    (h2 : HasDerivAt g1 (g2 (r / x)) (r / x)) :
    HasDerivAt (fun r => g (r / x) / x) (g1 (r / x) / x ^ 2) r ∧
      HasDerivAt (fun r => μo * r / Sc * (g1 (r / x) / x ^ 2))
        (μo / (Sc * x ^ 2) * (g1 (r / x) + r / x * g2 (r / x))) r ∧
      (μo * f1 * (-(g (r / x) + r / x * g1 (r / x)) / x ^ 2)
          + -(μo * (f0 - r / x * f1)) * (g1 (r / x) / x ^ 2)
          = μo / (Sc * x ^ 2) * (g1 (r / x) + r / x * g2 (r / x)) ↔
        (g1 (r / x) + r / x * g2 (r / x)) / Sc + (f1 * g (r / x) + f0 * g1 (r / x)) = 0) := by
  have hη : HasDerivAt (fun r => r / x) (1 / x) r := (hasDerivAt_id' r).div_const x
  have hg : HasDerivAt (fun r => g (r / x)) (g1 (r / x) * (1 / x)) r := h1.comp r hη
  have hg1 : HasDerivAt (fun r => g1 (r / x)) (g2 (r / x) * (1 / x)) r := h2.comp r hη
  have hK : -(μo / x ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hμ (pow_ne_zero 2 hx))
  refine ⟨(hg.div_const x).congr_deriv (by field_simp_ring), ?_,
    iff_of_sub_eq_mul hK (by field_simp_ring)⟩
  have hm : HasDerivAt (fun r => μo * r / Sc) (μo * 1 / Sc) r :=
    ((hasDerivAt_id' r).const_mul μo).div_const Sc
  exact (hm.mul (hg1.div_const (x ^ 2))).congr_deriv (by field_simp_ring)

/-! ### Section 12.5: supersonic boundary layers -/

/-- Eqs. (12.5.1)–(12.5.3): the viscous dissipation `μ(∂u/∂y)²/q_c` in the scaled energy equation, with
`u = U∞f′`, `∂η/∂y = Uρ/q` (`q² = 2s`), and `ρμ = C = ρ∞μ∞`, multiplied by the factor `2s/(CU²ρ)` of (12.1.25),
is `2H̃(f″)²` with `H̃ = U²/(2q_c)`; it is the source `−2H̃(f″)²` of (12.5.2), the other two equations
(12.5.1) and (12.5.3) being unchanged. -/
theorem supersonic_dissipation {s C U ρ μ f2 q qc : ℝ} (hq : q ^ 2 = 2 * s) (hs : s ≠ 0)
    (hU : U ≠ 0) (hρ : ρ ≠ 0) (hμ : μ ≠ 0) (hqc : qc ≠ 0) (hCR : μ * ρ = C) :
    2 * s / (C * U ^ 2 * ρ) * (μ * (U * f2 * (U * ρ / q)) ^ 2 / qc)
      = 2 * (U ^ 2 / (2 * qc)) * f2 ^ 2 := by
  have hq0 : q ≠ 0 := by
    have h2 : q ^ 2 ≠ 0 := by
      rw [hq]
      exact mul_ne_zero two_ne_zero hs
    exact fun h => h2 (by rw [h]; ring)
  have e : (U * f2 * (U * ρ / q)) ^ 2 = U ^ 4 * f2 ^ 2 * ρ ^ 2 / q ^ 2 := by field_simp_ring
  rw [e, hq, ← hCR]
  field_simp_ring

/-- Eq. (12.5.4): with the sound speed `a∞² = (γ − 1)c_pT∞` and `M∞ = U∞/a∞`, the recovery parameter
`H̃ = [(γ − 1)/2]T̃∞M∞²`, with `T̃∞ = c_pT∞/q_c`, is `U∞²/(2q_c)`, the scaled kinetic energy of the free
stream (`supersonic_dissipation`). -/
theorem recovery_parameter {γ cp Tinf qc U a M : ℝ} (hcp : cp ≠ 0) (hT : Tinf ≠ 0)
    (hγ : γ - 1 ≠ 0) (hqc : qc ≠ 0) (ha : a ^ 2 = (γ - 1) * cp * Tinf) (hM : M = U / a) :
    (γ - 1) / 2 * (cp * Tinf / qc) * M ^ 2 = U ^ 2 / (2 * qc) := by
  rw [hM, div_pow, ha]
  field_simp_ring

/-! ### Section 12.6: natural convection -/

/-- Eqs. (12.6.2), (12.6.6), and (12.6.8): with `h = ρ∞ − ρ` integrable over the layer,
`p = −g cos θ∫_y^∞h dy = −g cos θ[∫₀^∞h − ∫₀ʸh]` (12.6.6) satisfies `∂p/∂y = g cos θ h(y)`, which is (12.6.2),
vanishes as `y → ∞`, and at the plate is `p(x, 0) = −g cos θ∫₀^∞h dy` (12.6.8). -/
theorem buoyant_pressure {h : ℝ → ℝ} (hc : Continuous h) (hi : IntegrableOn h (Ioi 0))
    (g θ y : ℝ) :
    HasDerivAt (fun y => -(g * Real.cos θ) * ((∫ t in Ioi (0 : ℝ), h t) - ∫ t in (0 : ℝ)..y, h t))
        (g * Real.cos θ * h y) y ∧
      Tendsto (fun y => -(g * Real.cos θ) * ((∫ t in Ioi (0 : ℝ), h t) - ∫ t in (0 : ℝ)..y, h t))
        atTop (𝓝 0) ∧
      -(g * Real.cos θ) * ((∫ t in Ioi (0 : ℝ), h t) - ∫ t in (0 : ℝ)..0, h t)
        = -(g * Real.cos θ) * ∫ t in Ioi (0 : ℝ), h t := by
  refine ⟨?_, ?_, by rw [intervalIntegral.integral_same, sub_zero]⟩
  · have h1 := (((hc.integral_hasStrictDerivAt 0 y).hasDerivAt).const_sub
      (∫ t in Ioi (0 : ℝ), h t)).const_mul (-(g * Real.cos θ))
    exact h1.congr_deriv (by ring)
  · have h1 := ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hi tendsto_id).const_sub
      (∫ t in Ioi (0 : ℝ), h t)).const_mul (-(g * Real.cos θ))
    rw [sub_self, mul_zero] at h1
    exact h1

/-- Eqs. (12.6.1), (12.6.4), (12.6.7), and (12.6.9): with `∂p/∂x = −g cos θ ∂Φ/∂x`, `Φ = ∫_y^∞(ρ∞ − ρ)dy`, the
momentum equation (12.6.1) becomes (12.6.7); at the plate, where `u = v = 0` (12.6.4), it is
`−μ(∂²u/∂y²)₀ = g cos θ ∂Φ/∂x + g(ρ∞ − ρ)sin θ` (12.6.9). -/
theorem natural_convection_wall {ρ μ u v ux uy uyy px g θ Φx dρ : ℝ}
    (h61 : ρ * u * ux + ρ * v * uy = -px + μ * uyy + g * dρ * Real.sin θ)
    (hp : px = -(g * Real.cos θ) * Φx) :
    ρ * u * ux + ρ * v * uy = g * Real.cos θ * Φx + μ * uyy + g * dρ * Real.sin θ ∧
      (u = 0 → v = 0 → -(μ * uyy) = g * Real.cos θ * Φx + g * dρ * Real.sin θ) := by
  refine ⟨by rw [h61, hp]; ring, fun hu hv => ?_⟩
  rw [hu, hv, hp] at h61
  linear_combination h61

/-- Eqs. (12.6.3)–(12.6.5): with `T̂ = (T − T∞)/(T_s − T∞)`, the energy equation
`ρuT_x + ρvT_y = (λ/c_p)T_yy + q_c w` (12.6.3) is `ρuT̂_x + ρvT̂_y = (λ/c_p)T̂_yy + q_c w/(T_s − T∞)`, and the
boundary values `T = T_s` at the plate (12.6.4) and `T = T∞` in the ambience (12.6.5) are `T̂ = 1` and
`T̂ = 0`. -/
theorem natural_convection_energy {ρu ρv Tx Ty Tyy lam cp qc w Ts Tinf : ℝ} (hcp : cp ≠ 0)
    (hd : Ts - Tinf ≠ 0) :
    (ρu * Tx + ρv * Ty = lam / cp * Tyy + qc * w ↔
      ρu * (Tx / (Ts - Tinf)) + ρv * (Ty / (Ts - Tinf))
        = lam / cp * (Tyy / (Ts - Tinf)) + qc * w / (Ts - Tinf)) ∧
      (Ts - Tinf) / (Ts - Tinf) = 1 ∧ (Tinf - Tinf) / (Ts - Tinf) = 0 :=
  ⟨iff_of_sub_eq_mul hd (by field_simp_ring), div_self hd, by rw [sub_self, zero_div]⟩

/-- Eqs. (12.6.10)–(12.6.11): since `Gr_x ∝ x³`, `s = (Gr_x sin⁵θ/cos⁴θ)^{1/3} = c^{1/3}x` is proportional to
`x`. -/
theorem natural_convection_s {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (c * x ^ 3) ^ ((1 : ℝ) / 3) = c ^ ((1 : ℝ) / 3) * x := by
  rw [Real.mul_rpow hc (pow_nonneg hx 3)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Eqs. (12.6.12)–(12.6.13): a coefficient `s^a` of (12.6.12) is independent of `s` exactly when its
exponent vanishes; for the second term, `a = m + n − 1`, this is (12.6.13). -/
theorem similarity_power_constant {a : ℝ} : (∀ s : ℝ, 0 < s → s ^ a = 1) ↔ a = 0 := by
  constructor
  · intro h
    have h3 : a * Real.log 2 = 0 := by
      rw [← Real.log_rpow two_pos, h 2 two_pos, Real.log_one]
    exact (mul_eq_zero.mp h3).resolve_right (Real.log_pos (by norm_num)).ne'
  · rintro rfl s _
    exact Real.rpow_zero s

/-- Eqs. (12.6.12)–(12.6.14): in the transformed momentum equation (12.6.12) the second term carries
`s^{m+n−1}[(n − m)(f′)² − nff″]` and the right side `s^{m+n}` and `s^{3m−2n}`; with `n = 1 − m` (12.6.13)
these are `s⁰[(1 − 2m)(f′)² − (1 − m)ff″]`, `s`, and `s^{5m−2}`, as in (12.6.14). -/
theorem natural_convection_powers {m n : ℝ} (hn : n = 1 - m) :
    m + n - 1 = 0 ∧ m + n = 1 ∧ 3 * m - 2 * n = 5 * m - 2 ∧ n - m = 1 - 2 * m := by
  subst hn
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Eq. (12.6.19): the reaction term of the transformed energy equation carries `s^{2m}`, which for
`m > 0` increases strictly with `s`; finite-rate chemistry therefore makes `T̂` nonsimilar, even for the
vertical and horizontal plates. -/
theorem reaction_coefficient_nonsimilar {m s1 s2 : ℝ} (hm : 0 < m) (hs1 : 0 ≤ s1) (h12 : s1 < s2) :
    s1 ^ (2 * m) < s2 ^ (2 * m) :=
  Real.rpow_lt_rpow hs1 h12 (by linarith)

end LawCP.BoundaryLayer
