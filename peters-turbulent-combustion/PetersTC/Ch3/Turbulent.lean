import PetersTC.Basic

/-!
# Regimes, the turbulent jet flame, and conditional dissipation (Peters, Sections 3.6, 3.9, 3.12)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The thickness of the reaction zone and the flamelet criterion in the regime diagram of
nonpremixed combustion, the similarity solution of the round turbulent jet with its flame
length and virtual origin, and the conditional scalar dissipation rate.

## Main results

* `NonpremixedRegimes.reaction_zone_ratio` — `(ΔZ)_R/(ΔZ)_F = ε_q (χ_st/χ_q)^{1/4}`,
  Eqs. (3.63)–(3.65).
* `NonpremixedRegimes.flamelet_criterion` — the criterion (3.71) is equivalent to `8 ε_q⁴ Ka < 1`,
  Eqs. (3.72)–(3.73).
* `Jet.F`, `Jet.ω` — the stream function and the mixture-fraction profile of the similarity
  solution, Eq. (3.100).
* `Jet.hasDerivAt_F`, `Jet.hasDerivAt_Fq`, `Jet.momentum`, `Jet.hasDerivAt_ω`, `Jet.mixture` — the
  similarity solution (3.100) satisfies the once-integrated similarity equations (3.98).
* `Jet.axial_velocity` — the axial velocity profile, Eqs. (3.95) and (3.101).
* `Jet.flame_length`, `Jet.density_factor`, `Jet.flame_length_coefficient` — the flame length,
  Eqs. (3.104)–(3.107).
* `Jet.virtual_origin`, `Jet.density_ratio` — the virtual origin and the density ratio,
  Eqs. (3.108)–(3.110).
* `ConditionalDissipation.mean_eq`, `ConditionalDissipation.stoich_eq` — the conditional scalar
  dissipation rate: its mean and its value at `Z_st`, Eqs. (3.155)–(3.157).
-/

noncomputable section

namespace PetersTC

namespace NonpremixedRegimes

/-- Eqs. (3.63)–(3.65): with `(ΔZ)_R = ε (ΔZ)_F` and `ε = ε_q (χ_st/χ_q)^{1/4}`,
`(ΔZ)_R/(ΔZ)_F = ε_q (χ_st/χ_q)^{1/4}`. -/
theorem reaction_zone_ratio {ΔZR ΔZF ε εq r : ℝ} (hF : ΔZF ≠ 0) (hR : ΔZR = ε * ΔZF)
    (hε : ε = εq * r) : ΔZR / ΔZF = εq * r := by
  rw [hR, hε, mul_div_assoc, div_self hF, mul_one]

/-- Eqs. (3.71)–(3.73): with the strain rate `a = 1/t_η` and `Ka = t_F/t_η = ℓ_F²/η²`, the
fourth power of the criterion (3.71), `ε_q⁴ ℓ_F⁴ (8 t_η/t_F) < η⁴`, is equivalent to
`8 ε_q⁴ Ka < 1`. -/
theorem flamelet_criterion {εq ℓF tF tη η : ℝ} (htF : 0 < tF) (htη : 0 < tη) (hη : 0 < η)
    (hKa : tF / tη = ℓF ^ 2 / η ^ 2) :
    εq ^ 4 * ℓF ^ 4 * (8 * tη / tF) < η ^ 4 ↔ 8 * εq ^ 4 * (tF / tη) < 1 := by
  have htF0 : tF ≠ 0 := htF.ne'
  have htη0 : tη ≠ 0 := htη.ne'
  have hη0 : η ≠ 0 := hη.ne'
  have hℓ : ℓF ^ 2 = tF / tη * η ^ 2 := by
    rw [hKa, div_mul_cancel₀ _ (pow_ne_zero 2 hη0)]
  have key : εq ^ 4 * ℓF ^ 4 * (8 * tη / tF) = 8 * εq ^ 4 * (tF / tη) * η ^ 4 := by
    have e : ℓF ^ 4 = (ℓF ^ 2) ^ 2 := by ring
    rw [e, hℓ]
    field_simp_ring
  have hη4 : 0 < η ^ 4 := pow_pos hη 4
  rw [key]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

end NonpremixedRegimes

namespace Jet

/-- Nondimensional stream function `F(η) = C γ² η²/(1 + (γη)²/4)`, Eq. (3.100). -/
def F (C γ η : ℝ) : ℝ := C * γ ^ 2 * η ^ 2 / (1 + (γ * η) ^ 2 / 4)

/-- `F_η/η = 2Cγ²/(1 + (γη)²/4)²`. -/
def Fq (C γ η : ℝ) : ℝ := 2 * C * γ ^ 2 / (1 + (γ * η) ^ 2 / 4) ^ 2

/-- Mixture-fraction profile `ω(η) = (1 + (γη)²/4)^{-2 Sc_t}`, Eq. (3.100). -/
def ω (Sc γ η : ℝ) : ℝ := (1 + (γ * η) ^ 2 / 4) ^ (-2 * Sc)

theorem denom_pos (γ η : ℝ) : 0 < 1 + (γ * η) ^ 2 / 4 := by positivity

theorem hasDerivAt_denom (γ η : ℝ) :
    HasDerivAt (fun η => 1 + (γ * η) ^ 2 / 4) (γ ^ 2 * η / 2) η := by
  have h := ((((hasDerivAt_id' (x := η)).const_mul γ).pow 2).div_const 4).const_add 1
  refine h.congr_deriv ?_
  simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

/-- `F_η = η · (F_η/η)`. -/
theorem hasDerivAt_F (C γ η : ℝ) : HasDerivAt (F C γ) (η * Fq C γ η) η := by
  have hD0 : 1 + (γ * η) ^ 2 / 4 ≠ 0 := (denom_pos γ η).ne'
  have hD4 : (4 : ℝ) + (γ * η) ^ 2 ≠ 0 := by positivity
  have hN : HasDerivAt (fun η => C * γ ^ 2 * η ^ 2) (C * γ ^ 2 * (2 * η)) η := by
    refine ((hasDerivAt_pow 2 η).const_mul (C * γ ^ 2)).congr_deriv ?_
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
  refine (hN.div (hasDerivAt_denom γ η) hD0).congr_deriv ?_
  simp only [Fq]
  field_simp_ring

/-- `d(F_η/η)/dη = -2Cγ⁴η/(1 + (γη)²/4)³`. -/
theorem hasDerivAt_Fq (C γ η : ℝ) :
    HasDerivAt (Fq C γ) (-(2 * C * γ ^ 4 * η) / (1 + (γ * η) ^ 2 / 4) ^ 3) η := by
  have hD0 : 1 + (γ * η) ^ 2 / 4 ≠ 0 := (denom_pos γ η).ne'
  have hD4 : (4 : ℝ) + (γ * η) ^ 2 ≠ 0 := by positivity
  have hD2 : HasDerivAt (fun η => (1 + (γ * η) ^ 2 / 4) ^ 2)
      (2 * (1 + (γ * η) ^ 2 / 4) * (γ ^ 2 * η / 2)) η := by
    refine ((hasDerivAt_denom γ η).pow 2).congr_deriv ?_
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
  refine ((hasDerivAt_const η (2 * C * γ ^ 2)).div hD2 (pow_ne_zero 2 hD0)).congr_deriv ?_
  field_simp_ring

/-- Eq. (3.98), momentum, integrated once: `-F F_η/η = C η (F_η/η)_η`. -/
theorem momentum (C γ η : ℝ) :
    -(F C γ η * Fq C γ η) = C * η * (-(2 * C * γ ^ 4 * η) / (1 + (γ * η) ^ 2 / 4) ^ 3) := by
  have hD0 : 1 + (γ * η) ^ 2 / 4 ≠ 0 := (denom_pos γ η).ne'
  have hD4 : (4 : ℝ) + (γ * η) ^ 2 ≠ 0 := by positivity
  simp only [F, Fq]
  field_simp_ring

/-- `ω_η = -Sc_t γ² η (1 + (γη)²/4)^{-2 Sc_t - 1}`. -/
theorem hasDerivAt_ω (Sc γ η : ℝ) :
    HasDerivAt (ω Sc γ) (-(Sc * γ ^ 2 * η) * (1 + (γ * η) ^ 2 / 4) ^ (-2 * Sc - 1)) η := by
  have h := (hasDerivAt_denom γ η).rpow_const (p := -2 * Sc) (Or.inl (denom_pos γ η).ne')
  refine h.congr_deriv ?_
  ring

/-- Eq. (3.98), mixture fraction, integrated once: `-F ω = (C/Sc_t) η ω_η`. -/
theorem mixture (C Sc γ η : ℝ) (hSc : Sc ≠ 0) :
    -(F C γ η * ω Sc γ η)
      = C / Sc * η * (-(Sc * γ ^ 2 * η) * (1 + (γ * η) ^ 2 / 4) ^ (-2 * Sc - 1)) := by
  have hD0 : 1 + (γ * η) ^ 2 / 4 ≠ 0 := (denom_pos γ η).ne'
  have hD4 : (4 : ℝ) + (γ * η) ^ 2 ≠ 0 := by positivity
  rw [Real.rpow_sub_one hD0]
  simp only [F, ω]
  field_simp_ring

/-- Eqs. (3.95) and (3.101): the axial velocity `ν_tr F_η/(η ζ)` equals
`(2Cγ²ν_tr/ζ)(1 + (γη)²/4)^{-2}`. -/
theorem axial_velocity (C γ ν ζ η : ℝ) (hη : η ≠ 0) (hζ : ζ ≠ 0) :
    ν * (η * Fq C γ η) / (η * ζ) = 2 * C * γ ^ 2 * ν / ζ * ((1 + (γ * η) ^ 2 / 4) ^ 2)⁻¹ := by
  have hD0 : 1 + (γ * η) ^ 2 / 4 ≠ 0 := (denom_pos γ η).ne'
  have hD4 : (4 : ℝ) + (γ * η) ^ 2 ≠ 0 := by positivity
  simp only [Fq]
  field_simp_ring

/-- Eqs. (3.104)–(3.105): if the centerline mixture fraction is `A d/(x + x₀)` and equals `Z_st`
at the flame tip `x = L`, then `(L + x₀)/d = A/Z_st`. -/
theorem flame_length {A d L x₀ Zst : ℝ} (hd : d ≠ 0) (hL : L + x₀ ≠ 0) (hZ : Zst ≠ 0)
    (h : A * d / (L + x₀) = Zst) : (L + x₀) / d = A / Zst := by
  rw [div_eq_div_iff hd hZ]
  rw [div_eq_iff hL] at h
  linear_combination -h

/-- Eqs. (3.105)–(3.107): with `C = (ρ₀ρ_st)^{1/2}/ρ_∞`, the density factor `ρ₀/(ρ_∞C)` equals
`(ρ₀/ρ_st)^{1/2}`. -/
theorem density_factor {ρ0 ρst ρinf : ℝ} (h0 : 0 < ρ0) (hst : 0 < ρst) (hinf : 0 < ρinf) :
    ρ0 / (ρinf * (Real.sqrt (ρ0 * ρst) / ρinf)) = Real.sqrt (ρ0 / ρst) := by
  have h0' : ρ0 ≠ 0 := h0.ne'
  have hst' : ρst ≠ 0 := hst.ne'
  have hinf' : ρinf ≠ 0 := hinf.ne'
  refine eq_sqrt_of_sq_eq
    (div_nonneg h0.le (mul_nonneg hinf.le (div_nonneg (Real.sqrt_nonneg _) hinf.le))) ?_
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (mul_pos h0 hst).le]
  field_simp_ring

/-- Eqs. (3.105)–(3.106): with `Sc_t = 0.71` the coefficient `2.19 (1 + 2 Sc_t)` is
`5.2998 ≈ 5.3`. -/
theorem flame_length_coefficient : (2.19 : ℝ) * (1 + 2 * 0.71) = 5.2998 := by
  norm_num

/-- Eqs. (3.108)–(3.109): if `u_CL/u₀ = 6.56 d s/(x + x₀)` equals one at `x = 0`, then
`x₀ = 6.56 d s`, with `s = (ρ₀/ρ_st)^{1/2}`. -/
theorem virtual_origin {d s x₀ : ℝ} (hx : x₀ ≠ 0) (h : 6.56 * d * s / (0 + x₀) = 1) :
    x₀ = 6.56 * d * s := by
  rw [zero_add, div_eq_one_iff_eq hx] at h
  exact h.symm

/-- Eq. (3.110): for ideal gases at the same pressure, `ρ = pW/(RT)`, so
`ρ₀/ρ_st = (W₀/W_st)(T_st/T₀)`; the book then sets `W_st = W_{N₂}`. -/
theorem density_ratio {p R W0 Wst T0 Tst : ℝ} (hp : p ≠ 0) (hR : R ≠ 0) (hW : Wst ≠ 0)
    (hT0 : T0 ≠ 0) (_hTst : Tst ≠ 0) :
    p * W0 / (R * T0) / (p * Wst / (R * Tst)) = W0 / Wst * (Tst / T0) := by
  field_simp_ring

end Jet

namespace ConditionalDissipation

/-- Eqs. (3.155)–(3.156): with the conditional dissipation `χ_Z = χ_st f(Z)/f(Z_st)`, the mean
`∫₀¹ χ_Z P̃ dZ` equals `(χ_st/f(Z_st)) ∫₀¹ f P̃ dZ`. -/
theorem mean_eq (f P : ℝ → ℝ) (χst Zst : ℝ) :
    ∫ Z in (0 : ℝ)..1, χst * f Z / f Zst * P Z = χst / f Zst * ∫ Z in (0 : ℝ)..1, f Z * P Z := by
  have e : (fun Z => χst * f Z / f Zst * P Z) = fun Z => χst / f Zst * (f Z * P Z) := by
    funext Z
    ring
  rw [e, intervalIntegral.integral_const_mul]

/-- Eq. (3.157): `χ̃_st = χ̃ f(Z_st)/∫₀¹ f P̃ dZ`. -/
theorem stoich_eq {f P : ℝ → ℝ} {χst Zst χbar : ℝ} (hf : f Zst ≠ 0)
    (hI : ∫ Z in (0 : ℝ)..1, f Z * P Z ≠ 0)
    (h : χbar = ∫ Z in (0 : ℝ)..1, χst * f Z / f Zst * P Z) :
    χst = χbar * f Zst / ∫ Z in (0 : ℝ)..1, f Z * P Z := by
  rw [mean_eq] at h
  rw [h]
  field_simp_ring

end ConditionalDissipation

end PetersTC
