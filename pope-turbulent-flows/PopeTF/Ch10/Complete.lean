import PopeTF.Ch10.ViscosityModels

/-!
# The remaining results on turbulent-viscosity models (Pope, Chapter 10)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The remaining equations of Chapter 10: molecular estimates for air, the mixing-length velocity
scale, the `ω` equation implied by the `k–ε` model, and the coefficient `c_{b1}` of the
Spalart–Allmaras model in homogeneous shear flow. The `ω` equation is derived for a
`FieldCalculus`, with the reciprocals of `k` and `ω` as fields `kinv`, `winv` satisfying
`k · kinv = 1` and `ω · winv = 1`.

## Main results

* `air_molecular_estimates` — for air, `λ ≈ 5.9 × 10⁻⁸` [m], `λ/C̄ ≈ 1.3 × 10⁻¹⁰` [s] and
  `τ₁₂/p ≈ 1.7 × 10⁻¹⁰`, Exercise 10.1, Eq. (10.15).
* `mixingLengthVelocity`, `mixing_length_velocity` — the velocity scale `u* = ℓ_m|∂⟨U⟩/∂y|`
  and the mixing-length model `ν_T = ℓ_m²|∂⟨U⟩/∂y|`, Eqs. (10.31)–(10.32).
* `omega_equation` — the `ω` equation implied by the `k–ε` model with `ε = ωk`, Exercise 10.13,
  Eq. (10.99).
* `cb1_homogeneous_shear` — in self-similar homogeneous shear flow
  `c_{b1} = (P/ε − 1)(Sk/ε)⁻¹`, Exercise 10.14, Eq. (10.102).
-/

noncomputable section

namespace PopeTF.Ch10

open Real FieldCalculus

/-- Exercise 10.1, Eq. (10.15): for air (`a = 332` [m/s], `ν = 1.33 × 10⁻⁵` [m²/s]), with
`C̄ = 1.35a` and `ν = ½C̄λ` (10.12): `λ ≈ 5.9 × 10⁻⁸` [m], `λ/C̄ ≈ 1.3 × 10⁻¹⁰` [s] (so
`Sλ/C̄ ≈ 1.3 × 10⁻¹⁰` for `S = 1` [s⁻¹]), and, with `τ₁₂ = ρνS` and `p = ρa²/γ` (`γ = 1.4`),
`τ₁₂/p = γνS/a² ≈ 1.7 × 10⁻¹⁰`. -/
theorem air_molecular_estimates (a ν Cbar lam : ℝ) (ha : a = 332) (hν : ν = 1.33e-5)
    (hC : Cbar = 1.35 * a) (h12 : ν = 1 / 2 * Cbar * lam) :
    5.85e-8 < lam ∧ lam < 5.95e-8 ∧ 1.25e-10 < 1 * lam / Cbar ∧ 1 * lam / Cbar < 1.35e-10 ∧
      1.65e-10 < 1.4 * ν * 1 / a ^ 2 ∧ 1.4 * ν * 1 / a ^ 2 < 1.75e-10 := by
  subst ha hν hC
  refine ⟨by linarith, by linarith, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- Eq. (10.32): the mixing-length velocity scale `u* = ℓ_m|∂⟨U⟩/∂y|`. -/
def mixingLengthVelocity (lm dUdy : ℝ) : ℝ := lm * |dUdy|

/-- Eqs. (10.31)–(10.32): with `ν_T = ℓ*u*` and `ℓ* = ℓ_m`, the mixing-length model is
`ν_T = ℓ_m²|∂⟨U⟩/∂y|`; the velocity scale is locally determined by the mean shear and vanishes
where `∂⟨U⟩/∂y = 0`. -/
theorem mixing_length_velocity (lm dUdy : ℝ) :
    lm * mixingLengthVelocity lm dUdy = lm ^ 2 * |dUdy| ∧ mixingLengthVelocity lm 0 = 0 := by
  unfold mixingLengthVelocity
  refine ⟨by ring, by simp⟩

/-- Exercise 10.14, Eq. (10.102): in self-similar homogeneous shear flow (`−⟨uv⟩/k = a`,
`Ω = S = ∂⟨U⟩/∂y`), `ν_T = −⟨uv⟩/S = ak/S` and `dk/dt = P − ε`, so `dν_T/dt = a(P − ε)/S`;
matching the Spalart–Allmaras form `dν_T/dt = c_{b1}ν_TΩ` (10.101) gives
`c_{b1} = (P/ε − 1)(Sk/ε)⁻¹`. -/
theorem cb1_homogeneous_shear (a S P ε t : ℝ) (k : ℝ → ℝ) (hk : HasDerivAt k (P - ε) t)
    (hS : S ≠ 0) (ha : a ≠ 0) (hk0 : k t ≠ 0) (hε : ε ≠ 0) :
    HasDerivAt (fun t => a * k t / S) (a * (P - ε) / S) t ∧
      a * (P - ε) / S / (a * k t / S * S) = (P / ε - 1) * (S * k t / ε)⁻¹ := by
  refine ⟨(hk.const_mul a).div_const S, ?_⟩
  field_ring

section Omega

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Exercise 10.13, Eq. (10.99): the `ω` equation implied by the `k–ε` model. With `ε = ωk`,
`ν_T = C_μk²/ε = C_μk/ω` (`kinv`, `winv` the reciprocals of `k`, `ω`), the model equations
`D̄k/D̄t = ∇·(ν_T/σ_k ∇k) + P − ε` and `D̄ε/D̄t = ∇·(ν_T/σ_ε ∇ε) + C_{ε1}Pε/k − C_{ε2}ε²/k` imply
`D̄ω/D̄t = ∇·(ν_T/σ_ε ∇ω) + (C_{ε1} − 1)Pω/k − (C_{ε2} − 1)ω²
+ C_μ[(1/σ_ε + 1/σ_k)(1/ω)∇ω·∇k + (1/σ_ε − 1/σ_k)(∇²k + (1/k)∇k·∇k)]`. -/
theorem omega_equation (U : Fin 3 → F) (k ω kinv winv P : F) (Cμ σk σe C1 C2 : ℝ)
    (hk : k * kinv = 1) (hw : ω * winv = 1)
    (hkE : K.matD U k = ∑ i, K.dx i (cst σk⁻¹ * (cst Cμ * k * winv) * K.dx i k) + P - ω * k)
    (heE : K.matD U (ω * k) = ∑ i, K.dx i (cst σe⁻¹ * (cst Cμ * k * winv) * K.dx i (ω * k))
      + cst C1 * P * (ω * k) * kinv - cst C2 * (ω * k) * (ω * k) * kinv) :
    K.matD U ω = ∑ i, K.dx i (cst σe⁻¹ * (cst Cμ * k * winv) * K.dx i ω)
      + cst (C1 - 1) * P * ω * kinv - cst (C2 - 1) * ω * ω
      + cst Cμ * (cst (σe⁻¹ + σk⁻¹) * winv * ∑ i, K.dx i ω * K.dx i k
        + cst (σe⁻¹ - σk⁻¹) * (∑ i, K.dx i (K.dx i k) + kinv * ∑ i, K.dx i k * K.dx i k)) := by
  -- the derivative of the reciprocal `1/ω`
  have dw : ∀ i, K.dx i winv = -(winv * winv * K.dx i ω) := by
    intro i
    have h := congrArg (K.dx i) hw
    rw [K.dx_mul, K.dx_one] at h
    linear_combination winv * h - K.dx i winv * hw
  -- the material derivative of the product `ε = ωk`
  have hprod : K.matD U (ω * k) = k * K.matD U ω + ω * K.matD U k := by
    simp only [FieldCalculus.matD, FieldCalculus.adv, K.dt_mul, K.dx_mul, Fin.sum_univ_three]
    ring
  rw [hprod] at heE
  simp only [cst_sub, cst_add, cst_one]
  simp only [Fin.sum_univ_three, map_add, K.dx_mul, K.dx_cst, dw] at heE hkE ⊢
  -- the certificate (checked symbolically): eliminate `D̄(ωk)/D̄t` and `D̄k/D̄t`, then use
  -- `k · kinv = 1` and `ω · winv = 1`
  linear_combination kinv * heE - ω * kinv * hkE
    + (cst C1 * P * ω * kinv - cst C2 * ω * ω * (k * kinv + 1) + ω * ω
      + cst σe⁻¹ * cst Cμ * (winv * K.dx 0 k * K.dx 0 ω - ω * winv * winv * K.dx 0 ω * K.dx 0 k
        - k * winv * winv * K.dx 0 ω * K.dx 0 ω + ω * winv * K.dx 0 (K.dx 0 k)
        + 2 * winv * K.dx 0 k * K.dx 0 ω + k * winv * K.dx 0 (K.dx 0 ω))
      - cst σk⁻¹ * cst Cμ * (-(ω * winv * winv * K.dx 0 ω * K.dx 0 k)
        + ω * winv * K.dx 0 (K.dx 0 k))
      + cst σe⁻¹ * cst Cμ * (winv * K.dx 1 k * K.dx 1 ω - ω * winv * winv * K.dx 1 ω * K.dx 1 k
        - k * winv * winv * K.dx 1 ω * K.dx 1 ω + ω * winv * K.dx 1 (K.dx 1 k)
        + 2 * winv * K.dx 1 k * K.dx 1 ω + k * winv * K.dx 1 (K.dx 1 ω))
      - cst σk⁻¹ * cst Cμ * (-(ω * winv * winv * K.dx 1 ω * K.dx 1 k)
        + ω * winv * K.dx 1 (K.dx 1 k))
      + cst σe⁻¹ * cst Cμ * (winv * K.dx 2 k * K.dx 2 ω - ω * winv * winv * K.dx 2 ω * K.dx 2 k
        - k * winv * winv * K.dx 2 ω * K.dx 2 ω + ω * winv * K.dx 2 (K.dx 2 k)
        + 2 * winv * K.dx 2 k * K.dx 2 ω + k * winv * K.dx 2 (K.dx 2 ω))
      - cst σk⁻¹ * cst Cμ * (-(ω * winv * winv * K.dx 2 ω * K.dx 2 k)
        + ω * winv * K.dx 2 (K.dx 2 k))
      - K.matD U ω) * hk
    + (cst σe⁻¹ - cst σk⁻¹) * cst Cμ
      * ((kinv * K.dx 0 k * K.dx 0 k - winv * K.dx 0 ω * K.dx 0 k + K.dx 0 (K.dx 0 k))
      + (kinv * K.dx 1 k * K.dx 1 k - winv * K.dx 1 ω * K.dx 1 k + K.dx 1 (K.dx 1 k))
      + (kinv * K.dx 2 k * K.dx 2 k - winv * K.dx 2 ω * K.dx 2 k + K.dx 2 (K.dx 2 k))) * hw

end Omega

end PopeTF.Ch10
