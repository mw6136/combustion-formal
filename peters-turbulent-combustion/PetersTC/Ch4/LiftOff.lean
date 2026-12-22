import PetersTC.Basic

/-!
# Scaling of the lift-off height (Peters, Sections 4.4, 4.6)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

At the stabilization point of a lifted jet flame the premixed burning velocity balances the
mean flow velocity on the stoichiometric surface (Eq. (4.18)), where the turbulence intensity
is a fixed fraction of the mean velocity (Eq. (4.23)). The two limits of the burning-velocity
function (4.19) are proved in `PetersTC.Ch2.BurningVelocity` (`BurningVelocity.tendsto_largeDa`
and `BurningVelocity.tendsto_smallDa`); the small-`Da` limit is proved in the corrected form
`(a₄b₃² Da)^{1/2}` (see the corrigendum in the README).

## Main results

* `premixed_burning_velocity` — averaging the conditional burning velocity, Eqs. (4.6)–(4.8) and
  (4.20).
* `no_balance_largeDa` — in the large-Damköhler limit the burning velocity balances the flow
  velocity only if `b₁ b₅ = 1`, Eqs. (4.18), (4.22)–(4.24).
* `liftoff_height` — a constant Damköhler number at stoichiometric mixture and
  `H ∝ u₀ Z_st D/s_L(Z_st)²`, Eqs. (4.25)–(4.29).
-/

noncomputable section

namespace PetersTC

namespace LiftOff

/-- Eqs. (4.18), (4.22)–(4.24): in the large-Damköhler limit `s_{T,p} = b₁ v'` with
`v' = b₅ ū`, so the burning velocity balances the flow velocity `ū > 0` only if `b₁ b₅ = 1`.
Since `b₁ b₅` is typically below one, no balance is possible in this limit. -/
theorem no_balance_largeDa (sT ubar b1 b5 : ℝ) (hu : ubar ≠ 0)
    (h418 : sT = ubar) (h424 : sT = b1 * b5 * ubar) : b1 * b5 = 1 := by
  have h : (b1 * b5) * ubar = 1 * ubar := by
    rw [one_mul, ← h424, h418]
  exact mul_right_cancel₀ hu h

/-- Eqs. (4.6)–(4.8) and (4.20): if the conditional turbulent burning velocity is
`s_T(Z) = s_L(Z) + c` with the constant `c = b₁ v'` (the large-Damköhler form of `v' f{Da}`),
and `∫₀¹ ρ(Z) P(Z) dZ = ρ̄`, then the density-weighted average is
`(1/ρ̄) ∫₀¹ ρ s_T P dZ = (1/ρ̄) ∫₀¹ ρ s_L P dZ + c`. -/
theorem premixed_burning_velocity {ρ sL P : ℝ → ℝ} {c ρbar : ℝ} (hρbar : ρbar ≠ 0)
    (h1 : IntervalIntegrable (fun Z => ρ Z * sL Z * P Z) MeasureTheory.volume 0 1)
    (h2 : IntervalIntegrable (fun Z => ρ Z * P Z) MeasureTheory.volume 0 1)
    (hmean : ∫ Z in (0 : ℝ)..1, ρ Z * P Z = ρbar) :
    (∫ Z in (0 : ℝ)..1, ρ Z * (sL Z + c) * P Z) / ρbar
      = (∫ Z in (0 : ℝ)..1, ρ Z * sL Z * P Z) / ρbar + c := by
  have e : (fun Z => ρ Z * (sL Z + c) * P Z) = fun Z => ρ Z * sL Z * P Z + c * (ρ Z * P Z) := by
    funext Z
    ring
  rw [e, intervalIntegral.integral_add h1 (h2.const_mul c), intervalIntegral.integral_const_mul,
    hmean]
  field_simp_ring

/-- Eqs. (4.25)–(4.29). In the small-Damköhler limit the burning velocity is
`s_{T,p} = s_L P̃ (ΔZ) (v'ℓ/D)^{1/2}` (Eq. (4.25) without the laminar term). Balancing it with
the flow velocity `ū = v'/b₅` (Eqs. (4.18), (4.23)) gives Eq. (4.26). Then the Damköhler
number at stoichiometric mixture, `s_L²ℓ/(v'D)`, is the constant `1/(b₅ P̃ ΔZ)²` (Eq. (4.27)).
With `v' = b₅u₀Z_st` (Eq. (4.23)) and `ℓ = c_ℓ H` (Eq. (4.28)), the lift-off height is
`H = u₀ Z_st D/(c_ℓ b₅ (P̃ ΔZ)² s_L²)` (Eq. (4.29)). Eq. (4.25) as printed sets the coefficient
`(a₄b₃²)^{1/2}` of `(v'ℓ/D)^{1/2}` to one; keeping it multiplies the constant in (4.27) and the
prefactor of `H` by `1/(a₄b₃²)`. -/
theorem liftoff_height (sL P ΔZ b5 D cℓ u0 Zst H u ℓ : ℝ)
    (hsL : 0 < sL) (hP : 0 < P) (hΔ : 0 < ΔZ) (hb5 : 0 < b5) (hD : 0 < D) (hc : 0 < cℓ)
    (hu0 : 0 < u0) (hZ : 0 < Zst) (hH : 0 < H)
    (h423 : u = b5 * u0 * Zst) (h428 : ℓ = cℓ * H)
    (h426 : sL * P * ΔZ * b5 * Real.sqrt (u * ℓ / D) = u) :
    sL ^ 2 * ℓ / (u * D) = 1 / (b5 * P * ΔZ) ^ 2 ∧
      H = u0 * Zst * D / (cℓ * b5 * (P * ΔZ) ^ 2 * sL ^ 2) := by
  have hu : 0 < u := by
    rw [h423]
    positivity
  have hℓ : 0 < ℓ := by
    rw [h428]
    positivity
  have hs : Real.sqrt (u * ℓ / D) ^ 2 = u * ℓ / D := Real.sq_sqrt (by positivity)
  have hsq : (sL * P * ΔZ * b5) ^ 2 * (u * ℓ / D) = u ^ 2 := by
    rw [← hs, ← mul_pow, h426]
  have hD' := hD.ne'
  have hu' := hu.ne'
  have hsL' := hsL.ne'
  have hP' := hP.ne'
  have hΔ' := hΔ.ne'
  have hb5' := hb5.ne'
  have hc' := hc.ne'
  have key : (sL * P * ΔZ * b5) ^ 2 * ℓ = u * D := by
    calc (sL * P * ΔZ * b5) ^ 2 * ℓ = (sL * P * ΔZ * b5) ^ 2 * (u * ℓ / D) * (D / u) := by
          field_simp_ring
      _ = u ^ 2 * (D / u) := by rw [hsq]
      _ = u * D := by field_simp_ring
  have hK : (sL * P * ΔZ * b5) ^ 2 ≠ 0 := by positivity
  have hℓeq : ℓ = u * D / (sL * P * ΔZ * b5) ^ 2 := by
    rw [eq_div_iff hK]
    linear_combination key
  constructor
  · rw [hℓeq]
    field_simp_ring
  · have h1 : cℓ * H * (sL * P * ΔZ * b5) ^ 2 = b5 * u0 * Zst * D := by
      rw [← h428, ← h423]
      linear_combination key
    have hden : cℓ * b5 * (P * ΔZ) ^ 2 * sL ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden]
    have h2 : b5 * (H * (cℓ * b5 * (P * ΔZ) ^ 2 * sL ^ 2)) = b5 * (u0 * Zst * D) := by
      linear_combination h1
    exact mul_left_cancel₀ hb5' h2

end LiftOff

end PetersTC
