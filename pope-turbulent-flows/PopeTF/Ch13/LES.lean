import PopeTF.Fields

/-!
# Large-eddy simulation (Pope, Chapter 13)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The filter is an abstract linear operator commuting with differentiation (`FilterOp`,
Eqs. (13.1)–(13.6) and (13.8) for a uniform filter); residual-stress models are explicit
hypotheses.
The main results below cover, in order, the filters of Table 13.2, the filtered equations and
the residual-stress models.

## Main results

* `box_filter` — Table 13.2: the box filter is normalized, has second moment `Δ²/12`
  (Eq. (13.154)) and transfer function `sin(κΔ/2)/(κΔ/2)`.
* `gaussian_filter_norm` — Eq. (13.13), Table 13.2: the Gaussian filter is normalized.
* `gaussian_transfer_compose` — Eqs. (13.23)–(13.26): Gaussian transfer functions compose, with
  `Δc² = Δa² + Δb²`.
* `gaussian_transfer_curvature` — Eq. (13.27): the second moment of a filter is minus the
  curvature of its transfer function at the origin; for the Gaussian, `d²Ĝ/dκ²(0) = −Δ²/12`.
* `sharp_idempotent` — Eqs. (13.19)–(13.21): the sharp spectral filter is idempotent.
* `residual_energy_sharp` — Eqs. (13.65)–(13.66): the residual kinetic energy for the sharp
  spectral filter, `k_r = (3/2)Cε^{2/3}κc^{−2/3}`.
* `filtered_continuity` — Eqs. (13.87)–(13.88): the filtered and residual velocity fields are
  solenoidal.
* `filtered_NS` — Eqs. (13.89)–(13.95): the filtered Navier–Stokes equations, with the residual
  stress (13.90).
* `residual_stress_parts` — Eqs. (13.90)–(13.93), (13.120): the anisotropic residual stress
  `τʳᵢⱼ = τᴿᵢⱼ − ⅔k_rδᵢⱼ` is traceless.
* `leonard_decomposition` — Eqs. (13.99)–(13.102): the Galilean-invariant decomposition of the
  residual stress into Leonard, cross and Reynolds stresses.
* `leonard_original` — Eqs. (13.103)–(13.109): Leonard's original decomposition, equivalently
  `(UᵢUⱼ)‾ = (ŪᵢŪⱼ)‾ + τᵏᵢⱼ`.
* `residual_galilean` — Eqs. (13.110)–(13.111): the residual stress is Galilean invariant.
* `leonard_galilean` — Eq. (13.112): the Leonard stress `Lᵢⱼ` is not Galilean invariant.
* `smagorinsky_production` — Eqs. (13.128)–(13.129): `P_r = ν_r S̄²`.
* `smagorinsky_constant` — Eqs. (13.130)–(13.132): `C_S = π⁻¹(3C/2)^{−3/4}`.
* `smagorinsky_numeric` — Eq. (13.132) with `C = 1.5`: `C_S = π⁻¹(3C/2)^{−3/4} ≈ 0.17`, between
  `0.17` and `0.18`.
* `lognormal_strain_ratio` — Eq. (13.133): for log-normal `S̄`,
  `⟨S̄³⟩/⟨S̄²⟩^{3/2} = exp(3σ²/8)`.
* `lognormal_strain_correlation` — Eqs. (13.189)–(13.190): for log-normal `S̄`, the correlation
  coefficient between the Smagorinsky stress and the strain is `−exp(−σ²/8)`.
* `germano_identity` — Eqs. (13.250)–(13.252): the Germano identity.
* `dynamic_least_squares` — Eqs. (13.258)–(13.261): the least-squares dynamic-model coefficient
  `c_S = MᵢⱼLᵢⱼ/MᵢⱼMᵢⱼ` (Lilly 1992).
* `structure_function_scale` — Eq. (13.283), second part: `AᵢⱼAᵢⱼ = S̄ᵢⱼS̄ᵢⱼ + Ω̄ᵢⱼΩ̄ᵢⱼ`.
* `upwind_numerical_viscosity` — Eqs. (13.293)–(13.298): `ν_num = ½uh`.
-/

noncomputable section

namespace PopeTF.Ch13

open Real MeasureTheory

/-! ### Filters in one dimension -/

/-- Table 13.2 and Eq. (13.154): the box filter `G(r) = 1/Δ` on `|r| ≤ Δ/2` is normalized, has
second moment `∫r²G dr = Δ²/12`, and its transfer function (real part; the imaginary part
vanishes by symmetry) is `∫G(r)cos(κr)dr = sin(κΔ/2)/(κΔ/2)`. -/
theorem box_filter (Δ κ : ℝ) (hΔ : 0 < Δ) (hκ : κ ≠ 0) :
    (∫ _ in (-(Δ / 2))..(Δ / 2), 1 / Δ) = 1 ∧
      (∫ r in (-(Δ / 2))..(Δ / 2), r ^ 2 / Δ) = Δ ^ 2 / 12 ∧
      (∫ r in (-(Δ / 2))..(Δ / 2), Real.cos (κ * r) / Δ)
        = Real.sin (κ * Δ / 2) / (κ * Δ / 2) := by
  have hΔ0 := hΔ.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    field_ring
  · have hd : ∀ r ∈ Set.uIcc (-(Δ / 2)) (Δ / 2),
        HasDerivAt (fun r => r ^ 3 / (3 * Δ)) (r ^ 2 / Δ) r := by
      intro r _
      refine (((hasDerivAt_id' r).pow 3).div_const (3 * Δ)).congr_deriv ?_
      field_ring
    have hc : Continuous fun r : ℝ => r ^ 2 / Δ := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_ring
  · have hd : ∀ r ∈ Set.uIcc (-(Δ / 2)) (Δ / 2),
        HasDerivAt (fun r => Real.sin (κ * r) / (κ * Δ)) (Real.cos (κ * r) / Δ) r := by
      intro r _
      refine ((((hasDerivAt_id' r).const_mul κ).sin).div_const (κ * Δ)).congr_deriv ?_
      field_ring
    have hc : Continuous fun r : ℝ => Real.cos (κ * r) / Δ := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    rw [show κ * -(Δ / 2) = -(κ * Δ / 2) by ring, show κ * (Δ / 2) = κ * Δ / 2 by ring,
      Real.sin_neg]
    field_ring

/-- Eq. (13.13), Table 13.2: the Gaussian filter `G(r) = (6/(πΔ²))^{1/2}exp(−6r²/Δ²)` is
normalized. -/
theorem gaussian_filter_norm (Δ : ℝ) (hΔ : Δ ≠ 0) :
    ∫ r, Real.sqrt (6 / (π * Δ ^ 2)) * Real.exp (-(6 / Δ ^ 2) * r ^ 2) = 1 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [integral_mul_left, integral_gaussian,
    ← Real.sqrt_mul (show (0 : ℝ) ≤ 6 / (π * Δ ^ 2) by positivity)]
  rw [show 6 / (π * Δ ^ 2) * (π / (6 / Δ ^ 2)) = 1 by field_ring, Real.sqrt_one]

/-- Eqs. (13.23)–(13.26): the Gaussian transfer functions `Ĝ(κ; Δ) = exp(−κ²Δ²/24)` compose as
`Ĝ(κ; Δa)Ĝ(κ; Δb) = Ĝ(κ; Δc)` with `Δc² = Δa² + Δb²`; in particular filtering twice with
width `Δ` is filtering once with width `√2Δ`. -/
theorem gaussian_transfer_compose (κ Δa Δb Δ : ℝ) :
    Real.exp (-(κ ^ 2 * Δa ^ 2 / 24)) * Real.exp (-(κ ^ 2 * Δb ^ 2 / 24))
        = Real.exp (-(κ ^ 2 * (Δa ^ 2 + Δb ^ 2) / 24)) ∧
      Real.exp (-(κ ^ 2 * Δ ^ 2 / 24)) * Real.exp (-(κ ^ 2 * Δ ^ 2 / 24))
        = Real.exp (-(κ ^ 2 * (Real.sqrt 2 * Δ) ^ 2 / 24)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [← Real.exp_add]
    congr 1
    ring
  · rw [← Real.exp_add, mul_pow, h2]
    congr 1
    ring

/-- Eq. (13.27): the second moment of a filter is minus the curvature of its transfer function
at the origin, `∫r²G dr = −d²Ĝ/dκ²(0)`; for the Gaussian, `dĜ/dκ = −(κΔ²/12)Ĝ` and
`d²Ĝ/dκ²(0) = −Δ²/12`, minus its second moment `Δ²/12`. -/
theorem gaussian_transfer_curvature (Δ κ : ℝ) :
    HasDerivAt (fun κ => Real.exp (-(κ ^ 2 * Δ ^ 2 / 24)))
      (-(κ * Δ ^ 2 / 12) * Real.exp (-(κ ^ 2 * Δ ^ 2 / 24))) κ ∧
      HasDerivAt (fun κ => -(κ * Δ ^ 2 / 12) * Real.exp (-(κ ^ 2 * Δ ^ 2 / 24)))
        (-(Δ ^ 2 / 12)) 0 := by
  have hG : ∀ κ, HasDerivAt (fun κ => Real.exp (-(κ ^ 2 * Δ ^ 2 / 24)))
      (-(κ * Δ ^ 2 / 12) * Real.exp (-(κ ^ 2 * Δ ^ 2 / 24))) κ := by
    intro κ
    refine (((((hasDerivAt_id' κ).pow 2).mul_const (Δ ^ 2)).div_const 24).neg.exp).congr_deriv ?_
    field_ring
  refine ⟨hG κ, ?_⟩
  refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (Δ ^ 2)).div_const 12).neg.mul (hG 0)).congr_deriv ?_
  norm_num

/-- Eqs. (13.19)–(13.21): the sharp spectral filter `Ĝ(κ) = H(κc − |κ|)` is idempotent,
`Ĝ² = Ĝ`, so filtering twice changes nothing and the filtered residual `Ĝ(1 − Ĝ)Û` vanishes. -/
theorem sharp_idempotent (κ κc : ℝ) :
    (if |κ| < κc then (1 : ℝ) else 0) ^ 2 = (if |κ| < κc then (1 : ℝ) else 0) ∧
      (if |κ| < κc then (1 : ℝ) else 0) * (1 - if |κ| < κc then (1 : ℝ) else 0) = 0 := by
  split_ifs <;> norm_num

/-- Eqs. (13.65)–(13.66): with the sharp spectral filter at `κc` and the inertial-range spectrum
`E = Cε^{2/3}κ^{−5/3}`, the residual kinetic energy is
`k_r = ∫_{κc}^∞ E dκ = (3/2)Cε^{2/3}κc^{−2/3}`. -/
theorem residual_energy_sharp (A κc : ℝ) (hκ : 0 < κc) :
    ∫ κ in Set.Ioi κc, A * κ ^ (-(5 / 3) : ℝ) = 3 / 2 * A * κc ^ (-(2 / 3) : ℝ) := by
  rw [integral_mul_left, integral_Ioi_rpow_of_lt (show (-(5 / 3) : ℝ) < -1 by norm_num) hκ,
    show (-(5 / 3) : ℝ) + 1 = -(2 / 3) by norm_num]
  ring

/-! ### Filtered conservation equations -/

section Filtered

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F} (G : FilterOp K)

/-- Eqs. (13.87)–(13.88): the filtered and residual velocity fields are solenoidal. -/
theorem filtered_continuity (U : Fin 3 → F) (hU : K.div U = 0) :
    K.div (fun i => G.flt (U i)) = 0 ∧ K.div (fun i => U i - G.flt (U i)) = 0 := by
  have h := congrArg G.flt hU
  simp only [FieldCalculus.div, Fin.sum_univ_three, map_add, G.flt_dx, map_zero] at h hU
  constructor
  · simp only [FieldCalculus.div, Fin.sum_univ_three]
    exact h
  · simp only [FieldCalculus.div, Fin.sum_univ_three, map_sub]
    linear_combination hU - h

/-- Eqs. (13.89)–(13.95): filtering the Navier–Stokes equations gives
`∂Ūⱼ/∂t + Ūᵢ∂Ūⱼ/∂xᵢ = ν∇²Ūⱼ − ρ⁻¹∂p̄/∂xⱼ − ∂τᴿᵢⱼ/∂xᵢ` with the residual stress
`τᴿᵢⱼ = (UᵢUⱼ)‾ − ŪᵢŪⱼ` (13.90). -/
theorem filtered_NS {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (j : Fin 3) :
    K.dt (G.flt (U j)) + ∑ i, G.flt (U i) * K.dx i (G.flt (U j))
      = cst ν * K.lap (G.flt (U j)) - cst ρ⁻¹ * K.dx j (G.flt p)
        - ∑ i, K.dx i (G.flt (U i * U j) - G.flt (U i) * G.flt (U j)) := by
  have hm := h.mom j
  rw [FieldCalculus.matD, K.adv_conservative U h.cont] at hm
  have hf := congrArg G.flt hm
  have hdiv : K.dx 0 (G.flt (U 0)) + K.dx 1 (G.flt (U 1)) + K.dx 2 (G.flt (U 2)) = 0 := by
    have h0 := congrArg G.flt h.cont
    simp only [FieldCalculus.div, Fin.sum_univ_three, map_add, G.flt_dx, map_zero] at h0
    exact h0
  simp only [FieldCalculus.lap, Fin.sum_univ_three, map_add, map_neg, G.flt_cst_mul, G.flt_dt,
    G.flt_dx] at hf
  field_expand at hf ⊢
  linear_combination hf - G.flt (U j) * hdiv

/-- Eqs. (13.90)–(13.93), (13.120): the residual kinetic energy `k_r = ½τᴿᵢᵢ` is
`½(U·U)‾ − ½Ū·Ū`, and the anisotropic residual stress `τʳᵢⱼ = τᴿᵢⱼ − ⅔k_rδᵢⱼ` is traceless. -/
theorem residual_stress_parts (τ : Fin 3 → Fin 3 → F) :
    (τ 0 0 - cst (2 / 3) * (cst (1 / 2) * (τ 0 0 + τ 1 1 + τ 2 2)))
      + (τ 1 1 - cst (2 / 3) * (cst (1 / 2) * (τ 0 0 + τ 1 1 + τ 2 2)))
      + (τ 2 2 - cst (2 / 3) * (cst (1 / 2) * (τ 0 0 + τ 1 1 + τ 2 2))) = 0 := by
  have h : (3 : F) * (cst (2 / 3) * cst (1 / 2)) = 1 := by
    rw [← cst_mul, show (3 : F) = cst 3 by rw [cst_ofNat], ← cst_mul,
      show (3 : ℝ) * (2 / 3 * (1 / 2)) = 1 by norm_num, cst_one]
  linear_combination (-(τ 0 0 + τ 1 1 + τ 2 2)) * h

/-- Eqs. (13.99)–(13.102): the Galilean-invariant decomposition `τᴿᵢⱼ = L°ᵢⱼ + C°ᵢⱼ + R°ᵢⱼ` of
the residual stress into Leonard, cross, and Reynolds stresses (here `u' = U − Ū`). -/
theorem leonard_decomposition (Ui Uj : F) :
    G.flt (Ui * Uj) - G.flt Ui * G.flt Uj
      = (G.flt (G.flt Ui * G.flt Uj) - G.flt (G.flt Ui) * G.flt (G.flt Uj))
        + (G.flt (G.flt Ui * (Uj - G.flt Uj)) + G.flt ((Ui - G.flt Ui) * G.flt Uj)
          - G.flt (G.flt Ui) * G.flt (Uj - G.flt Uj)
          - G.flt (Ui - G.flt Ui) * G.flt (G.flt Uj))
        + (G.flt ((Ui - G.flt Ui) * (Uj - G.flt Uj))
          - G.flt (Ui - G.flt Ui) * G.flt (Uj - G.flt Uj)) := by
  have e : Ui * Uj = G.flt Ui * G.flt Uj + G.flt Ui * (Uj - G.flt Uj)
      + (Ui - G.flt Ui) * G.flt Uj + (Ui - G.flt Ui) * (Uj - G.flt Uj) := by ring
  conv_lhs => rw [e]
  simp only [map_add, map_sub]
  ring

/-- Eqs. (13.105)–(13.109): Leonard's original decomposition `τᴿᵢⱼ = Lᵢⱼ + Cᵢⱼ + Rᵢⱼ` with
`Lᵢⱼ = (ŪᵢŪⱼ)‾ − ŪᵢŪⱼ`, `Cᵢⱼ = (Ūᵢu'ⱼ)‾ + (u'ᵢŪⱼ)‾`, `Rᵢⱼ = (u'ᵢu'ⱼ)‾`; hence
`τᴿᵢⱼ − τᵏᵢⱼ = Lᵢⱼ` with `τᵏ = C + R` (13.104), equivalently
`(UᵢUⱼ)‾ = (ŪᵢŪⱼ)‾ + τᵏᵢⱼ` (13.103). -/
theorem leonard_original (Ui Uj : F) :
    G.flt (Ui * Uj) - G.flt Ui * G.flt Uj
      = (G.flt (G.flt Ui * G.flt Uj) - G.flt Ui * G.flt Uj)
        + (G.flt (G.flt Ui * (Uj - G.flt Uj)) + G.flt ((Ui - G.flt Ui) * G.flt Uj))
        + G.flt ((Ui - G.flt Ui) * (Uj - G.flt Uj)) := by
  have e : Ui * Uj = G.flt Ui * G.flt Uj + G.flt Ui * (Uj - G.flt Uj)
      + (Ui - G.flt Ui) * G.flt Uj + (Ui - G.flt Ui) * (Uj - G.flt Uj) := by ring
  conv_lhs => rw [e]
  simp only [map_add]
  ring

/-- Eqs. (13.110)–(13.111): the residual stress is Galilean invariant: for `W = U + V` with
a constant `V`, `(WᵢWⱼ)‾ − W̄ᵢW̄ⱼ = (UᵢUⱼ)‾ − ŪᵢŪⱼ`. -/
theorem residual_galilean (Ui Uj : F) (Vi Vj : ℝ) :
    G.flt ((Ui + cst Vi) * (Uj + cst Vj)) - G.flt (Ui + cst Vi) * G.flt (Uj + cst Vj)
      = G.flt (Ui * Uj) - G.flt Ui * G.flt Uj := by
  have e : (Ui + cst Vi) * (Uj + cst Vj)
      = Ui * Uj + cst Vj * Ui + cst Vi * Uj + cst Vi * cst Vj := by ring
  rw [e, ← cst_mul]
  simp only [map_add, G.flt_cst_mul, G.flt_cst]
  rw [cst_mul]
  ring

/-- Eq. (13.112): the Leonard stress `Lᵢⱼ = (ŪᵢŪⱼ)‾ − ŪᵢŪⱼ` is not Galilean invariant:
under `W = U + V`, `L(W)ᵢⱼ = L(U)ᵢⱼ − Vᵢū'ⱼ − Vⱼū'ᵢ` where `ū' = (U − Ū)‾`. -/
theorem leonard_galilean (Ui Uj : F) (Vi Vj : ℝ) :
    G.flt (G.flt (Ui + cst Vi) * G.flt (Uj + cst Vj)) - G.flt (Ui + cst Vi) * G.flt (Uj + cst Vj)
      = (G.flt (G.flt Ui * G.flt Uj) - G.flt Ui * G.flt Uj)
        - cst Vi * G.flt (Uj - G.flt Uj) - cst Vj * G.flt (Ui - G.flt Ui) := by
  simp only [map_add, G.flt_cst]
  have e : (G.flt Ui + cst Vi) * (G.flt Uj + cst Vj)
      = G.flt Ui * G.flt Uj + cst Vj * G.flt Ui + cst Vi * G.flt Uj + cst (Vi * Vj) := by
    rw [cst_mul]
    ring
  rw [e]
  simp only [map_add, map_sub, G.flt_cst_mul, G.flt_cst]
  rw [cst_mul]
  ring

/-- Eqs. (13.250)–(13.252), the Germano identity: with the grid filter `G` (overbar) and the
test filter `G2` (tilde), the resolved stress `Lᵢⱼ = (ŪᵢŪⱼ)~ − Ū̃ᵢŪ̃ⱼ` equals
`Tᵢⱼ − τ̃ᴿᵢⱼ`, where `Tᵢⱼ = ((UᵢUⱼ)‾)~ − Ū̃ᵢŪ̃ⱼ` is the residual stress of the double filter. -/
theorem germano_identity (G2 : FilterOp K) (Ui Uj : F) :
    G2.flt (G.flt Ui * G.flt Uj) - G2.flt (G.flt Ui) * G2.flt (G.flt Uj)
      = (G2.flt (G.flt (Ui * Uj)) - G2.flt (G.flt Ui) * G2.flt (G.flt Uj))
        - G2.flt (G.flt (Ui * Uj) - G.flt Ui * G.flt Uj) := by
  rw [map_sub]
  ring

end Filtered

/-! ### Residual-stress models -/

/-- Eqs. (13.128)–(13.129): with the Smagorinsky model `τʳᵢⱼ = −2ν_r S̄ᵢⱼ`, the rate of
transfer of energy to the residual motions is `P_r = −τʳᵢⱼS̄ᵢⱼ = 2ν_rS̄ᵢⱼS̄ᵢⱼ = ν_rS̄²` with
`S̄ = (2S̄ᵢⱼS̄ᵢⱼ)^{1/2}`. -/
theorem smagorinsky_production (S : Ten) (νr : ℝ) :
    -ddot (fun i j => -2 * νr * S i j) S = νr * (2 * ddot S S) := by
  simp only [ddot_expand]
  ring

/-- Eqs. (13.130)–(13.132): for the sharp spectral filter (`Δ = π/κc`) and the inertial-range
spectrum, `⟨S̄²⟩ = (3/2)Cε^{2/3}κc^{4/3}`; the balance `ε = (C_SΔ)²⟨S̄²⟩^{3/2}` then determines
`C_S = π⁻¹(3C/2)^{−3/4}`. Here `ε = q³`, `κc = m³` and `3C/2 = w⁴`, so `⟨S̄²⟩^{3/2} = w⁶q³m⁶`. -/
theorem smagorinsky_constant (CS w q m : ℝ) (hCS : 0 < CS) (hw : 0 < w) (hq : 0 < q)
    (hm : 0 < m) (h : q ^ 3 = CS ^ 2 * (π / m ^ 3) ^ 2 * (w ^ 6 * q ^ 3 * m ^ 6)) :
    CS = 1 / (π * w ^ 3) := by
  have hπ := Real.pi_pos
  have hq3 : q ^ 3 ≠ 0 := by positivity
  have hm3 : m ^ 3 ≠ 0 := by positivity
  have h1 : (CS * π * w ^ 3) ^ 2 = 1 := by
    have e : CS ^ 2 * (π / m ^ 3) ^ 2 * (w ^ 6 * q ^ 3 * m ^ 6) = (CS * π * w ^ 3) ^ 2 * q ^ 3 := by
      field_ring
    rw [e] at h
    have := mul_right_cancel₀ hq3 (h.symm.trans (one_mul (q ^ 3)).symm)
    exact this
  have hpos : 0 < CS * π * w ^ 3 := by positivity
  have h2 : CS * π * w ^ 3 = 1 := by
    have h3 : (CS * π * w ^ 3 - 1) * (CS * π * w ^ 3 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exfalso
      linarith
  have hw3 : π * w ^ 3 ≠ 0 := by positivity
  rw [eq_div_iff hw3]
  linarith

/-- Eq. (13.132) with `C = 1.5`: `C_S = π⁻¹(9/4)^{−3/4} = 2/(3π√(3/2))` lies between `0.17` and
`0.18`. -/
theorem smagorinsky_numeric :
    (17 / 100 : ℝ) < 2 / (3 * π * Real.sqrt (3 / 2)) ∧
      2 / (3 * π * Real.sqrt (3 / 2)) < 18 / 100 := by
  have hs1 : Real.sqrt (3 / 2) < 49 / 40 := by
    have e : Real.sqrt ((49 / 40 : ℝ) ^ 2) = 49 / 40 := Real.sqrt_sq (by norm_num)
    calc Real.sqrt (3 / 2) < Real.sqrt ((49 / 40 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 49 / 40 := e
  have hs2 : (61 / 50 : ℝ) < Real.sqrt (3 / 2) := by
    have e : Real.sqrt ((61 / 50 : ℝ) ^ 2) = 61 / 50 := Real.sqrt_sq (by norm_num)
    calc (61 / 50 : ℝ) = Real.sqrt ((61 / 50) ^ 2) := e.symm
      _ < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hπ1 : (157 / 50 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d2
  have hπ2 : π < (63 / 20 : ℝ) := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hs0 : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hD : 0 < 3 * π * Real.sqrt (3 / 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hD]
    nlinarith [mul_pos (sub_pos.2 hπ2) hs0, mul_pos Real.pi_pos (sub_pos.2 hs1)]
  · rw [div_lt_iff₀ hD]
    nlinarith [mul_pos (sub_pos.2 hπ1) hs0, mul_pos Real.pi_pos (sub_pos.2 hs2)]

/-- Eq. (13.133): if `S̄` is log-normal (`ln S̄` with mean `μ` and variance `s`, so that
`⟨S̄ⁿ⟩ = exp(nμ + n²s/2)`), then `⟨S̄³⟩/⟨S̄²⟩^{3/2} = exp(3s/2)`, i.e. `exp(3σ²/8)` with
`σ² = 4s` the variance of `ln S̄²`. -/
theorem lognormal_strain_ratio (μ s : ℝ) :
    Real.exp (3 * μ + 9 / 2 * s) / Real.exp (2 * μ + 2 * s) ^ (3 / 2 : ℝ)
      = Real.exp (3 / 2 * s) := by
  rw [← Real.exp_mul, ← Real.exp_sub]
  congr 1
  ring

/-- Eqs. (13.189)–(13.190): for log-normal `S̄`, the correlation coefficient between the
Smagorinsky stress and the strain, `ρ_r = −⟨S̄³⟩/(⟨S̄²⟩⟨S̄⁴⟩)^{1/2}`, is `−exp(−s/2)`
(`= −exp(−σ²/8)`). -/
theorem lognormal_strain_correlation (μ s : ℝ) :
    -(Real.exp (3 * μ + 9 / 2 * s)
        / Real.sqrt (Real.exp (2 * μ + 2 * s) * Real.exp (4 * μ + 8 * s)))
      = -Real.exp (-(1 / 2) * s) := by
  have e : Real.exp (2 * μ + 2 * s) * Real.exp (4 * μ + 8 * s) = Real.exp (3 * μ + 5 * s) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    ring
  rw [e, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_sub]
  congr 2
  ring

/-- Eqs. (13.258)–(13.261): the dynamic-model coefficient. The squared error
`ε(c) = (cMᵢⱼ − Lᵢⱼ)(cMᵢⱼ − Lᵢⱼ)` is the quadratic `c²MᵢⱼMᵢⱼ − 2cMᵢⱼLᵢⱼ + LᵢⱼLᵢⱼ`, and it is
minimized by `c_S = MᵢⱼLᵢⱼ/MᵢⱼMᵢⱼ` (Lilly 1992). -/
theorem dynamic_least_squares (M L : Ten) (hM : 0 < ddot M M) (c : ℝ) :
    ddot (fun i j => c * M i j - L i j) (fun i j => c * M i j - L i j)
        = c ^ 2 * ddot M M - 2 * c * ddot M L + ddot L L ∧
      ddot (fun i j => ddot M L / ddot M M * M i j - L i j)
          (fun i j => ddot M L / ddot M M * M i j - L i j)
        ≤ ddot (fun i j => c * M i j - L i j) (fun i j => c * M i j - L i j) := by
  have hq : ∀ c : ℝ, ddot (fun i j => c * M i j - L i j) (fun i j => c * M i j - L i j)
      = c ^ 2 * ddot M M - 2 * c * ddot M L + ddot L L := by
    intro c
    simp only [ddot_expand]
    ring
  refine ⟨hq c, ?_⟩
  rw [hq, hq]
  have hM0 := hM.ne'
  have key : c ^ 2 * ddot M M - 2 * c * ddot M L + ddot L L
      - ((ddot M L / ddot M M) ^ 2 * ddot M M - 2 * (ddot M L / ddot M M) * ddot M L + ddot L L)
      = ddot M M * (c - ddot M L / ddot M M) ^ 2 := by
    field_ring
  nlinarith [mul_nonneg hM.le (sq_nonneg (c - ddot M L / ddot M M))]

/-- Eq. (13.283), second part: `AᵢⱼAᵢⱼ = S̄ᵢⱼS̄ᵢⱼ + Ω̄ᵢⱼΩ̄ᵢⱼ` (the cross term vanishes). The first
part, that for a linear velocity difference `ΔU = A r` the squared difference averaged over a
sphere of radius `Δ` is `⅓Δ²AᵢⱼAᵢⱼ`, is `structure_function_linear` (in `Analysis.lean`), which
takes the second moments of the sphere as a hypothesis. -/
theorem structure_function_scale (A : Ten) :
    ddot A A = ddot (symPart A) (symPart A) + ddot (antiPart A) (antiPart A) := by
  simp only [ddot_expand, symPart, antiPart]
  ring

/-- Eqs. (13.293)–(13.298): for the cubic Taylor polynomial `u(x + y) = u₀ + u₁y + ½u₂y² +
(1/6)u₃y³`, the backward difference is `D⁻ₕu = u₁ − ½hu₂ + (1/6)h²u₃` and the central second
difference is exactly `u₂`; hence `uD⁻ₕu = u∂u/∂x − ½uh ∂²u/∂x² + O(h²)` and the scheme solves
`∂u/∂t + u∂u/∂x = (ν + ν_num)∂²u/∂x²` with `ν_num = ½uh`. -/
theorem upwind_numerical_viscosity (u0 u1 u2 u3 h u ν : ℝ) (hh : h ≠ 0) :
    ((u0 + u1 * 0 + u2 / 2 * 0 ^ 2 + u3 / 6 * 0 ^ 3)
        - (u0 + u1 * (-h) + u2 / 2 * (-h) ^ 2 + u3 / 6 * (-h) ^ 3)) / h
      = u1 - h / 2 * u2 + h ^ 2 / 6 * u3 ∧
    ((u0 + u1 * h + u2 / 2 * h ^ 2 + u3 / 6 * h ^ 3)
        - 2 * (u0 + u1 * 0 + u2 / 2 * 0 ^ 2 + u3 / 6 * 0 ^ 3)
        + (u0 + u1 * (-h) + u2 / 2 * (-h) ^ 2 + u3 / 6 * (-h) ^ 3)) / h ^ 2 = u2 ∧
    ν * u2 - u * (u1 - h / 2 * u2) = (ν + 1 / 2 * u * h) * u2 - u * u1 := by
  refine ⟨by field_ring, by field_ring, by ring⟩

end PopeTF.Ch13
