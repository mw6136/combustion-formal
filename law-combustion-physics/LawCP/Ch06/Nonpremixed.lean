import LawCP.Basic

/-!
# Laminar nonpremixed flames (Law, Sections 6.1–6.5)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Exact results of Sections 6.1–6.5: the reaction-sheet relations shared by the flames of the
chapter, and the chambered flame, the Burke–Schumann flame, the Stefan problem, droplets, and the
counterflow flame. `LawCP.Ch06.FlameProblems` adds their governing equations and boundary
conditions.

## Main results

* `canonical_sheet`, `normalized_equivalence_ratio` — the canonical reaction-sheet relations
  shared by every `Le = 1` flame of the chapter.
* `chambered_flame`, `chambered_jump`, `mixture_fraction_profiles`, `element_conservation_flame` —
  Section 6.1, the chambered flame, in all four formulations (coupling function, reaction sheet,
  mixture fraction, element conservation), Eqs. (6.1.1)–(6.1.52).
* `bs_mode_solves`, `integral_cos_mul_cos_npi`, `bs_fuel_projections`, `bs_sheet` — Section 6.2,
  the Burke–Schumann flame: the separated modes, the Fourier integrals that give the coefficients,
  Eqs. (6.2.21)–(6.2.22), and the flame relations, Eqs. (6.2.26)–(6.2.31).
* `stefan_mass`, `stefan_heat`, `wet_bulb_concentration` — Section 6.3, the Stefan problem:
  `f = (ρD/ℓ) ln(1 + B_m)` and `f = (λ/(c_p ℓ)) ln(1 + B_h)` from the ordinary differential
  equations, and the wet-bulb relations, Eqs. (6.3.16)–(6.3.17).
* `sphere_profile`, `droplet_vaporization_mass`, `d2_law`, `droplet_burning_rate`,
  `droplet_flame_radius` — Section 6.4, droplets: the spherical convective–diffusive profile,
  `m̃ = ln(1 + B)`, the d²-law, and the flame-sheet results, Eqs. (6.4.24)–(6.4.37).
* `droplet_alt_consistent` — with `Ỹ_{F,s}` from Eq. (6.4.32) rather than `Ỹ_{F,s} = 1`, the
  sheet of Eq. (6.4.36) is the sheet of Eq. (6.4.29) (see the corrigendum in the README).
* `counterflow_coupling`, `counterflow_I_infinity`, `counterflow_sheet` — Section 6.5, the
  counterflow flame: the error-function coupling functions, the Gaussian integral
  `I(∞) = √(2π)`, and the flame relations, Eqs. (6.5.7)–(6.5.8).

## Notation

Throughout, `T`, `Y_F` and `Y_O` denote the scaled variables `T̃`, `Ỹ_F` and `Ỹ_O` of the book.
-/

namespace LawCP.Nonpremixed

open Real Filter Topology Set

/-! ### The canonical reaction-sheet relations -/

/-- The reaction-sheet algebra shared by the chambered flame (6.1.12)–(6.1.16), the
Burke–Schumann flame (6.2.28)–(6.2.31), the droplet flame (6.4.36)–(6.4.37), and the
counterflow flame (6.5.7)–(6.5.8). In a coordinate `s` running from the fuel boundary (`s = 0`)
to the oxidizer boundary (`s = 1`), the coupling functions are
`βF = (Ỹ_{F,o} + T̃_o) + (T̃_ℓ − T̃_o − Ỹ_{F,o}) s` and `βO = T̃_o + (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) s`.
At the sheet `Ỹ_F = Ỹ_O = 0`, so both equal `T̃_f`. Then `s_f = Φ* = Ỹ_{F,o}/(Ỹ_{F,o} + Ỹ_{O,ℓ})`,
`T̃_f − T̃_o = (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Φ*`, and `(T̃_f − T̃_o)/Ỹ_{F,o} + (T̃_f − T̃_ℓ)/Ỹ_{O,ℓ} = 1`. -/
theorem canonical_sheet {To Tl YFo YOl s Tf : ℝ} (hF : 0 < YFo) (hO : 0 < YOl)
    (hβF : Tf = (YFo + To) + (Tl - To - YFo) * s)
    (hβO : Tf = To + (Tl - To + YOl) * s) :
    s = YFo / (YFo + YOl) ∧ Tf - To = (Tl - To + YOl) * (YFo / (YFo + YOl)) ∧
      (Tf - To) / YFo + (Tf - Tl) / YOl = 1 := by
  have hsum : YFo + YOl ≠ 0 := by positivity
  have hsm : s * (YFo + YOl) = YFo := by linear_combination hβF - hβO
  have hs : s = YFo / (YFo + YOl) := by rw [eq_div_iff hsum]; exact hsm
  refine ⟨hs, ?_, ?_⟩
  · linear_combination hβO + (Tl - To + YOl) * hs
  · rw [div_add_div _ _ hF.ne' hO.ne', div_eq_one_iff_eq (mul_ne_zero hF.ne' hO.ne')]
    linear_combination (YFo + YOl) * hβO + (Tl - To + YOl) * hsm

/-- `φ*/(1 + φ*) = Ỹ_{F,o}/(Ỹ_{F,o} + Ỹ_{O,ℓ})` for `φ* = Ỹ_{F,o}/Ỹ_{O,ℓ}`, Eqs. (6.1.12)–(6.1.14). -/
theorem normalized_equivalence_ratio {YFo YOl : ℝ} (hF : 0 < YFo) (hO : 0 < YOl) :
    (YFo / YOl) / (1 + YFo / YOl) = YFo / (YFo + YOl) := by
  have h1 : YOl ≠ 0 := hO.ne'
  have h2 : YFo + YOl ≠ 0 := by positivity
  have h3 : 1 + YFo / YOl ≠ 0 := by positivity
  rw [div_eq_div_iff h3 h2]
  linear_combination YFo * mul_inv_cancel₀ h1

/-! ### Section 6.1: the chambered flame -/

/-- Eqs. (6.1.2), (6.1.4)–(6.1.6): a coupling function with `d²β/dx̃² = 0` on `[0, 1]` is the
linear interpolation of its wall values. -/
theorem coupling_linear {β β' : ℝ → ℝ}
    (hβ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt β (β' x) x)
    (hβ' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt β' 0 x) :
    ∀ x ∈ Icc (0 : ℝ) 1, β x = β 0 + (β 1 - β 0) * x := by
  intro x hx
  rw [affine_interp_of_deriv2_zero (by norm_num : (0 : ℝ) < 1) hβ hβ' x hx]
  ring

/-- Section 6.1.1, Eqs. (6.1.5)–(6.1.16). With the coupling functions (6.1.5)–(6.1.6) and a
reaction sheet at `x̃_f` where `Ỹ_F = Ỹ_O = 0`: `x̃_f = Ỹ_{F,o}/(Ỹ_{F,o} + Ỹ_{O,ℓ}) = Φ*`
(6.1.12)–(6.1.14), `T̃_f − T̃_o = (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Φ*` (6.1.15), and Eq. (6.1.16). -/
theorem chambered_flame {T YF YO : ℝ → ℝ} {To Tl YFo YOl xf : ℝ} (hF : 0 < YFo) (hO : 0 < YOl)
    (hβF : ∀ x ∈ Icc (0 : ℝ) 1, T x + YF x = (YFo + To) + (Tl - To - YFo) * x)
    (hβO : ∀ x ∈ Icc (0 : ℝ) 1, T x + YO x = To + (Tl - To + YOl) * x)
    (hxf : xf ∈ Icc (0 : ℝ) 1) (hYF : YF xf = 0) (hYO : YO xf = 0) :
    xf = YFo / (YFo + YOl) ∧ T xf - To = (Tl - To + YOl) * (YFo / (YFo + YOl)) ∧
      (T xf - To) / YFo + (T xf - Tl) / YOl = 1 := by
  have h1 := hβF xf hxf
  have h2 := hβO xf hxf
  rw [hYF, add_zero] at h1
  rw [hYO, add_zero] at h2
  exact canonical_sheet hF hO h1 h2

/-- Eqs. (6.1.7)–(6.1.11): with no reactant leakage (`Ỹ_O = 0` on the fuel side and `Ỹ_F = 0`
on the oxidizer side) the temperature and reactant profiles are piecewise linear. -/
theorem chambered_profiles {T YF YO : ℝ → ℝ} {To Tl YFo YOl xf : ℝ}
    (hβF : ∀ x ∈ Icc (0 : ℝ) 1, T x + YF x = (YFo + To) + (Tl - To - YFo) * x)
    (hβO : ∀ x ∈ Icc (0 : ℝ) 1, T x + YO x = To + (Tl - To + YOl) * x)
    (hxf : xf ∈ Icc (0 : ℝ) 1) (hYO : ∀ x ∈ Icc 0 xf, YO x = 0)
    (hYF : ∀ x ∈ Icc xf 1, YF x = 0) :
    (∀ x ∈ Icc 0 xf, T x = To + (Tl - To + YOl) * x ∧ YF x = YFo - (YFo + YOl) * x) ∧
      (∀ x ∈ Icc xf 1, T x = (To + YFo) + (Tl - To - YFo) * x ∧
        YO x = -YFo + (YFo + YOl) * x) := by
  constructor
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hxf.2⟩
    have h1 := hβF x hx'
    have h2 := hβO x hx'
    rw [hYO x hx, add_zero] at h2
    exact ⟨h2, by linear_combination h1 - h2⟩
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxf.1.trans hx.1, hx.2⟩
    have h1 := hβF x hx'
    have h2 := hβO x hx'
    rw [hYF x hx, add_zero] at h1
    exact ⟨by linear_combination h1, by linear_combination h2 - h1⟩

/-- Eqs. (6.1.17)–(6.1.18): with `Y_F = Y_{F,o} Ỹ_F` and `Ỹ_F = 1 − (1 + Ỹ_{O,ℓ}) x/ℓ` on the fuel
side (`Ỹ_{F,o} = 1`), the fuel flux `f_F = −(λ/c_p) dY_F/dx` is `(λ/c_p) Y_{F,o}/(ℓ Φ*)` with
`Φ* = 1/(1 + Ỹ_{O,ℓ})`. Here `k = λ/c_p`. -/
theorem chambered_fuel_flux {k l YFo YOt : ℝ} (hl : 0 < l) (hYOt : 0 ≤ YOt) (x : ℝ) :
    HasDerivAt (fun x => YFo * (1 - (1 + YOt) * (x / l))) (-(YFo * (1 + YOt) / l)) x ∧
      -k * (-(YFo * (1 + YOt) / l)) = k * YFo / (l * (1 / (1 + YOt))) := by
  have h1 : (1 : ℝ) + YOt ≠ 0 := by positivity
  have hl0 : l ≠ 0 := hl.ne'
  constructor
  · have h := ((((hasDerivAt_id' x).div_const l).const_mul (1 + YOt)).const_sub 1).const_mul YFo
    refine h.congr_deriv ?_
    field_simp_ring
  · field_simp_ring

/-- After Eq. (6.1.18): with `Ỹ_{O,ℓ} = Y_{O,ℓ}/(σ_O Y_{F,o})` and `Y_{F,o} = Y_{O,ℓ} = 1`, the maximum
burning rate is `f_{F,max} = (λ/c_p)(1 + σ_O⁻¹)/ℓ`. -/
theorem chambered_max_flux {k l σ : ℝ} (hσ : 0 < σ) :
    k * 1 / (l * (1 / (1 + 1 / (σ * 1)))) = k * (1 + σ⁻¹) / l := by
  have h1 : 1 + 1 / (σ * 1) ≠ 0 := by positivity
  linear_combination (-k * l⁻¹ * (1 + 1 / (σ * 1))⁻¹⁻¹) * mul_inv_cancel₀ h1
    + (k * l⁻¹ * (1 + σ⁻¹)) * mul_inv_cancel₀ (inv_ne_zero h1)

/-- Eqs. (6.1.19)–(6.1.22) and (6.1.33): the product coupling function and the inert, which
vary linearly, and the inert mass fraction at the sheet. With `Y_{I,o} = 1 − Y_{F,o}` and
`Y_{I,ℓ} = 1 − Y_{O,ℓ}`, `Y_I = (1 − Y_{F,o}) + (Y_{F,o} − Y_{O,ℓ}) x̃`, so `Y_{P,f} = 1 − Y_{I,f}`. -/
theorem chambered_inert (YFo YOl x : ℝ) :
    (1 - YFo) + ((1 - YOl) - (1 - YFo)) * x = (1 - YFo) + (YFo - YOl) * x := by ring

/-- Section 6.1.2, Eqs. (6.1.25)–(6.1.30): the reaction-sheet formulation. With the slopes of
the profiles (6.1.25)–(6.1.28), `dỸ_F/dx̃ = −Ỹ_{F,o}/x̃_f`, `dỸ_O/dx̃ = Ỹ_{O,ℓ}/(1 − x̃_f)`,
`dT̃⁻/dx̃ = (T̃_f − T̃_o)/x̃_f`, `dT̃⁺/dx̃ = −(T̃_f − T̃_ℓ)/(1 − x̃_f)`, the jump relations (6.1.29) and
(6.1.30) give `x̃_f` of Eq. (6.1.12) and `T̃_f` of Eq. (6.1.16). -/
theorem chambered_jump {YFo YOl To Tl Tf xf : ℝ} (hF : 0 < YFo) (hO : 0 < YOl)
    (hx0 : 0 < xf) (hx1 : xf < 1)
    (hjF : -YFo / xf = -(YOl / (1 - xf)))
    (hjT : -YFo / xf = -(Tf - Tl) / (1 - xf) - (Tf - To) / xf) :
    xf = YFo / (YFo + YOl) ∧ (Tf - To) / YFo + (Tf - Tl) / YOl = 1 := by
  have hxf : xf ≠ 0 := hx0.ne'
  have h1x : 1 - xf ≠ 0 := by linarith
  have hsum : YFo + YOl ≠ 0 := by positivity
  have e1 : YFo * (1 - xf) = YOl * xf := by
    calc YFo * (1 - xf) = -(-YFo / xf) * (xf * (1 - xf)) := by field_simp_ring
      _ = -(-(YOl / (1 - xf))) * (xf * (1 - xf)) := by rw [hjF]
      _ = YOl * xf := by field_simp_ring
  have e2 : -YFo * (1 - xf) = -(Tf - Tl) * xf - (Tf - To) * (1 - xf) := by
    calc -YFo * (1 - xf) = (-YFo / xf) * (xf * (1 - xf)) := by field_simp_ring
      _ = (-(Tf - Tl) / (1 - xf) - (Tf - To) / xf) * (xf * (1 - xf)) := by rw [hjT]
      _ = -(Tf - Tl) * xf - (Tf - To) * (1 - xf) := by field_simp_ring
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hsum]
    linear_combination -e1
  · rw [div_add_div _ _ hF.ne' hO.ne', div_eq_one_iff_eq (mul_ne_zero hF.ne' hO.ne')]
    linear_combination (YFo + YOl) * e2 + (YFo + To - Tl) * e1

/-- Section 6.1.3, Eqs. (6.1.36)–(6.1.39): in mixture-fraction space, with
`Z_f = Ỹ_{F,o}/(Ỹ_{F,o} + Ỹ_{O,ℓ})`, `Ỹ_{F,o} − (Ỹ_{F,o} + Ỹ_{O,ℓ}) Z = Ỹ_{F,o}(1 − Z/Z_f)` and
`−Ỹ_{F,o} + (Ỹ_{F,o} + Ỹ_{O,ℓ}) Z = Ỹ_{O,ℓ}(Z − Z_f)/(1 − Z_f)`. -/
theorem mixture_fraction_profiles {YFo YOl Z : ℝ} (hF : 0 < YFo) (hO : 0 < YOl) :
    YFo - (YFo + YOl) * Z = YFo * (1 - Z / (YFo / (YFo + YOl))) ∧
      -YFo + (YFo + YOl) * Z = YOl * ((Z - YFo / (YFo + YOl)) / (1 - YFo / (YFo + YOl))) := by
  have hsum : YFo + YOl ≠ 0 := by positivity
  have h1 : 1 - YFo / (YFo + YOl) = YOl / (YFo + YOl) := by field_simp_ring
  have hF0 : YFo ≠ 0 := hF.ne'
  have hO0 : YOl ≠ 0 := hO.ne'
  constructor
  · field_simp_ring
  · rw [h1]
    field_simp_ring

/-- Eqs. (6.1.38)–(6.1.39): the temperature in mixture-fraction space,
`T̃⁻ = T̃_f − (T̃_f − T̃_o)(1 − Z/Z_f)` on the fuel side, given `T̃⁻ = T̃_o + (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Z`
and `T̃_f = T̃_o + (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Z_f` (`Z_f ≠ 0`). -/
theorem mixture_fraction_temperature {To Tl YOl Z Zf : ℝ} (hZf : Zf ≠ 0) :
    To + (Tl - To + YOl) * Z =
      (To + (Tl - To + YOl) * Zf) - ((To + (Tl - To + YOl) * Zf) - To) * (1 - Z / Zf) := by
  field_simp_ring

/-- Section 6.1.4, Eqs. (6.1.43)–(6.1.52): the element-conservation formulation. The element
mass fractions `Z₁ = µ₁₁Y₁ + µ₃₁Y₃` and `Z₂ = µ₂₂Y₂ + µ₃₂Y₃` vary linearly, (6.1.48)–(6.1.49);
at the sheet `Y₁ = Y₂ = 0`, which gives the location (6.1.50). The enthalpy
`h = c_pT + Σ Yᵢhᵢ°` also varies linearly, (6.1.51); with the heat of combustion (6.1.52),
`q_c = h₁° + (µ₁₁µ₃₂/(µ₃₁µ₂₂)) h₂° − (µ₁₁/µ₃₁) h₃°`, the flame temperature satisfies the
dimensional form of Eq. (6.1.16),
`c_p(T_f − T_o)/(q_c Y_{1,o}) + c_p(T_f − T_ℓ) σ_O/(q_c Y_{2,ℓ}) = 1`, with
`σ_O = (µ₁₁/µ₃₁)/(µ₂₂/µ₃₂)`. Here `A = µ₁₁/µ₃₁` and `B = µ₂₂/µ₃₂`. -/
theorem element_conservation_flame {A B Y1o Y2l Y3f xf cp To Tl Tf h1 h2 h3 qc : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hY1 : 0 < Y1o) (hY2 : 0 < Y2l) (hqc : qc ≠ 0)
    (hZ1 : Y3f = A * Y1o * (1 - xf)) (hZ2 : Y3f = B * Y2l * xf)
    (hh : cp * Tf + Y3f * h3 = (cp * To + Y1o * h1) + ((cp * Tl + Y2l * h2) -
      (cp * To + Y1o * h1)) * xf)
    (hq : qc = h1 + A / B * h2 - A * h3) :
    xf = A * Y1o / (A * Y1o + B * Y2l) ∧
      cp * (Tf - To) / (qc * Y1o) + cp * (Tf - Tl) * (A / B) / (qc * Y2l) = 1 := by
  have hsum : A * Y1o + B * Y2l ≠ 0 := by positivity
  have hB0 : B ≠ 0 := hB.ne'
  have hY10 : Y1o ≠ 0 := hY1.ne'
  have hY20 : Y2l ≠ 0 := hY2.ne'
  have hxf : xf * (A * Y1o + B * Y2l) = A * Y1o := by linear_combination hZ1 - hZ2
  refine ⟨by rw [eq_div_iff hsum]; exact hxf, ?_⟩
  -- `Y_{2,ℓ} x_f = (A/B) Y_{1,o}(1 − x_f)`
  have e7 : Y2l * xf = A / B * (Y1o * (1 - xf)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hB0]
    linear_combination hZ1 - hZ2
  -- `c_p T_f = c_p(T_o(1 − x_f) + T_ℓ x_f) + Y_{1,o}(1 − x_f) q_c`
  have hT : cp * Tf = cp * (To * (1 - xf) + Tl * xf) + Y1o * (1 - xf) * qc := by
    linear_combination hh + h2 * e7 - h3 * hZ1 - Y1o * (1 - xf) * hq
  rw [div_add_div _ _ (mul_ne_zero hqc hY10) (mul_ne_zero hqc hY20),
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hqc hY10) (mul_ne_zero hqc hY20))]
  linear_combination qc * (Y2l + A / B * Y1o) * hT + qc * (cp * (Tl - To) - Y1o * qc) * e7

/-- After Eq. (6.1.50), for `2H₂ + O₂ → 2H₂O`: the element mass fractions are `µ₁₁ = 1`,
`µ₃₁ = 2/18`, `µ₂₂ = 1`, `µ₃₂ = 16/18`, so `µ₁₁/µ₃₁ = 9 = ν₃W₃/(ν₁W₁)`, `µ₂₂/µ₃₂ = 9/8`, and
`σ_O = (µ₁₁/µ₃₁)/(µ₂₂/µ₃₂) = 8`; then Eq. (6.1.50) is Eq. (6.1.14) with `Ỹ_O = Y_O/σ_O`. -/
theorem hydrogen_element_coefficients :
    (1 : ℝ) / (2 / 18) = 9 ∧ (2 * 18 : ℝ) / (2 * 2) = 9 ∧ (1 : ℝ) / (16 / 18) = 9 / 8 ∧
      (9 : ℝ) / (9 / 8) = 8 ∧ (32 : ℝ) / 4 = 8 := by
  norm_num

/-- Eq. (6.1.50) for hydrogen–oxygen is Eq. (6.1.14): `9Y₁/(9Y₁ + (9/8)Y₂) = Y₁/(Y₁ + Y₂/8)`. -/
theorem hydrogen_flame_location {Y1 Y2 : ℝ} (h1 : 0 < Y1) (h2 : 0 < Y2) :
    9 * Y1 / (9 * Y1 + 9 / 8 * Y2) = Y1 / (Y1 + Y2 / 8) := by
  have a : 9 * Y1 + 9 / 8 * Y2 ≠ 0 := by positivity
  have b : Y1 + Y2 / 8 ≠ 0 := by positivity
  field_simp_ring

/-! ### Section 6.2: the Burke–Schumann flame -/

/-- Eqs. (6.2.13)–(6.2.15): the decaying exponent `λ = (Pe − √(Pe² + 4k²))/2` is a root of the
characteristic equation `λ² − Pe λ − k² = 0`. -/
theorem bs_exponent_root (Pe k : ℝ) :
    ((Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) ^ 2
      - Pe * ((Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) - k ^ 2 = 0 := by
  have h : Real.sqrt (Pe ^ 2 + 4 * k ^ 2) ^ 2 = Pe ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination h / 4

/-- Eq. (6.2.16): for `k ≠ 0` the root `(Pe − √(Pe² + 4k²))/2` is negative (decaying, as
required by boundedness), while the other root `(Pe + √(Pe² + 4k²))/2` is positive. -/
theorem bs_exponent_sign (Pe : ℝ) {k : ℝ} (hk : k ≠ 0) :
    (Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2 < 0 ∧
      0 < (Pe + Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hs0 : 0 ≤ Real.sqrt (Pe ^ 2 + 4 * k ^ 2) := Real.sqrt_nonneg _
  have hs : Real.sqrt (Pe ^ 2 + 4 * k ^ 2) ^ 2 = Pe ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h1 : Pe < Real.sqrt (Pe ^ 2 + 4 * k ^ 2) := by
    nlinarith [sq_nonneg (Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2))]
  have h2 : -Pe < Real.sqrt (Pe ^ 2 + 4 * k ^ 2) := by
    nlinarith [sq_nonneg (Pe + Real.sqrt (Pe ^ 2 + 4 * k ^ 2))]
  constructor <;> linarith

/-- Eqs. (6.2.10)–(6.2.16): the separated mode `β = cos(k x̃) e^{λỹ}`, with `λ` any root of
`λ² − Pe λ − k² = 0`, solves Eq. (6.2.4), `Pe ∂β/∂ỹ − (∂²β/∂x̃² + ∂²β/∂ỹ²) = 0`. The four
partial derivatives are given by `HasDerivAt`. -/
theorem bs_mode_solves (Pe k lam x y : ℝ) (hlam : lam ^ 2 - Pe * lam - k ^ 2 = 0) :
    HasDerivAt (fun y => Real.cos (k * x) * Real.exp (lam * y))
        (lam * (Real.cos (k * x) * Real.exp (lam * y))) y ∧
      HasDerivAt (fun y => lam * (Real.cos (k * x) * Real.exp (lam * y)))
        (lam ^ 2 * (Real.cos (k * x) * Real.exp (lam * y))) y ∧
      HasDerivAt (fun x => Real.cos (k * x) * Real.exp (lam * y))
        (-(k * Real.sin (k * x)) * Real.exp (lam * y)) x ∧
      HasDerivAt (fun x => -(k * Real.sin (k * x)) * Real.exp (lam * y))
        (-k ^ 2 * (Real.cos (k * x) * Real.exp (lam * y))) x ∧
      Pe * (lam * (Real.cos (k * x) * Real.exp (lam * y)))
        - (-k ^ 2 * (Real.cos (k * x) * Real.exp (lam * y))
          + lam ^ 2 * (Real.cos (k * x) * Real.exp (lam * y))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_exp_mul lam y).const_mul (Real.cos (k * x))).congr_deriv (by ring)
  · exact (((hasDerivAt_exp_mul lam y).const_mul (Real.cos (k * x))).const_mul lam).congr_deriv
      (by ring)
  · exact (((hasDerivAt_id' x).const_mul k).cos.mul_const (Real.exp (lam * y))).congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' x).const_mul k).sin.const_mul k).neg.mul_const
      (Real.exp (lam * y))).congr_deriv (by ring)
  · linear_combination (-(Real.cos (k * x) * Real.exp (lam * y))) * hlam

/-- `∫_a^b cos(nπx̃) dx̃ = (sin(nπb) − sin(nπa))/(nπ)` for `n ≥ 1`. -/
theorem integral_cos_npi (n : ℕ) (hn : n ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.cos (n * π * x) = (Real.sin (n * π * b) - Real.sin (n * π * a)) / (n * π) := by
  have hc : (n : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => Real.sin (n * π * x) / (n * π))
      (Real.cos (n * π * x)) x := by
    intro x _
    have h := (((hasDerivAt_id' x).const_mul ((n : ℝ) * π)).sin).div_const ((n : ℝ) * π)
    refine h.congr_deriv ?_
    field_simp_ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (n * π * x)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  field_simp_ring

/-- After Eq. (6.2.21): `∫₀¹ cos(nπx̃) dx̃ = 0` for `n ≥ 1`. -/
theorem integral_cos_npi_unit (n : ℕ) (hn : n ≠ 0) : ∫ x in (0 : ℝ)..1, Real.cos (n * π * x) = 0 := by
  rw [integral_cos_npi n hn, mul_one, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, sub_zero,
    zero_div]

/-- After Eq. (6.2.22): the orthogonality relations
`∫₀¹ cos(mπx̃) cos(nπx̃) dx̃ = 0` for `m ≠ n` and `= 1/2` for `m = n` (`m, n ≥ 1`). -/
theorem integral_cos_mul_cos_npi {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (m * π * x) * Real.cos (n * π * x) = if m = n then 1 / 2 else 0 := by
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (m * π * x) * Real.cos (n * π * x))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  split_ifs with hmn
  · rw [hmn] at hint ⊢
    have hc : 2 * (n : ℝ) * π ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn)) Real.pi_ne_zero
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x => x / 2 + Real.sin (2 * (n : ℝ) * π * x) / (2 * (2 * (n : ℝ) * π)))
        (Real.cos (n * π * x) * Real.cos (n * π * x)) x := by
      intro x _
      have h := ((hasDerivAt_id' x).div_const 2).add
        ((((hasDerivAt_id' x).const_mul (2 * (n : ℝ) * π)).sin).div_const (2 * (2 * (n : ℝ) * π)))
      refine h.congr_deriv ?_
      have e : Real.cos (2 * (n : ℝ) * π * x) = 2 * Real.cos (n * π * x) ^ 2 - 1 := by
        rw [show 2 * (n : ℝ) * π * x = 2 * (n * π * x) by ring, Real.cos_two_mul]
      rw [e]
      field_simp_ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hs : Real.sin (2 * (n : ℝ) * π * 1) = 0 := by
      have h := Real.sin_nat_mul_pi (2 * n)
      push_cast at h
      rw [mul_one]
      exact h
    rw [hs, mul_zero, Real.sin_zero]
    ring
  · have hd : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hs : (m : ℝ) + n ≠ 0 := by positivity
    have hd' : ((m : ℝ) - n) * π ≠ 0 := mul_ne_zero hd Real.pi_ne_zero
    have hs' : ((m : ℝ) + n) * π ≠ 0 := mul_ne_zero hs Real.pi_ne_zero
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x => Real.sin (((m : ℝ) - n) * π * x) / (2 * (((m : ℝ) - n) * π))
          + Real.sin (((m : ℝ) + n) * π * x) / (2 * (((m : ℝ) + n) * π)))
        (Real.cos (m * π * x) * Real.cos (n * π * x)) x := by
      intro x _
      have h := ((((hasDerivAt_id' x).const_mul (((m : ℝ) - n) * π)).sin).div_const
          (2 * (((m : ℝ) - n) * π))).add
        ((((hasDerivAt_id' x).const_mul (((m : ℝ) + n) * π)).sin).div_const
          (2 * (((m : ℝ) + n) * π)))
      refine h.congr_deriv ?_
      have e1 : ((m : ℝ) - n) * π * x = m * π * x - n * π * x := by ring
      have e2 : ((m : ℝ) + n) * π * x = m * π * x + n * π * x := by ring
      rw [e1, e2, Real.cos_sub, Real.cos_add]
      field_simp_ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have h1 : Real.sin (((m : ℝ) - n) * π * 1) = 0 := by
      have h := Real.sin_int_mul_pi ((m : ℤ) - n)
      push_cast at h
      rw [mul_one]
      exact h
    have h2 : Real.sin (((m : ℝ) + n) * π * 1) = 0 := by
      have h := Real.sin_nat_mul_pi (m + n)
      push_cast at h
      rw [mul_one]
      exact h
    rw [h1, h2, mul_zero, mul_zero, Real.sin_zero]
    ring

/-- Eqs. (6.2.19)–(6.2.22): the projections of the exit profile of `βF` (`T̃_o + Ỹ_{F,o}` on
`(0, x̃_in)`, `T̃_o` on `(x̃_in, 1)`) onto `1` and onto `cos(mπx̃)`. With
`∫₀¹ cos(nπx̃) dx̃ = 0` and `∫₀¹ cos(mπx̃) cos(nπx̃) dx̃ = δ_{mn}/2` these give
`c₀ = T̃_o + x̃_in Ỹ_{F,o}` and `c_m = 2Ỹ_{F,o} sin(mπx̃_in)/(mπ)`. (The term-by-term integration of
the series is the one step not formalized.) -/
theorem bs_fuel_projections (To YFo xin : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (To + YFo) * (xin - 0) + To * (1 - xin) = To + xin * YFo ∧
      (To + YFo) * (∫ x in (0 : ℝ)..xin, Real.cos (m * π * x))
        + To * (∫ x in xin..1, Real.cos (m * π * x))
        = YFo * Real.sin (m * π * xin) / (m * π) := by
  have hc : (m : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero
  refine ⟨by ring, ?_⟩
  rw [integral_cos_npi m hm, integral_cos_npi m hm, mul_one, mul_zero, Real.sin_zero,
    Real.sin_nat_mul_pi]
  field_simp_ring

/-- Eq. (6.2.25): the same projections for `βO` (`T̃_o` on `(0, x̃_in)`, `T̃_o + Ỹ_{O,o}` on
`(x̃_in, 1)`), giving `c₀ = T̃_o + (1 − x̃_in) Ỹ_{O,o}` and `c_m = −2Ỹ_{O,o} sin(mπx̃_in)/(mπ)`. -/
theorem bs_oxidizer_projections (To YOo xin : ℝ) (m : ℕ) (hm : m ≠ 0) :
    To * (xin - 0) + (To + YOo) * (1 - xin) = To + (1 - xin) * YOo ∧
      To * (∫ x in (0 : ℝ)..xin, Real.cos (m * π * x))
        + (To + YOo) * (∫ x in xin..1, Real.cos (m * π * x))
        = -(YOo * Real.sin (m * π * xin) / (m * π)) := by
  have hc : (m : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero
  refine ⟨by ring, ?_⟩
  rw [integral_cos_npi m hm, integral_cos_npi m hm, mul_one, mul_zero, Real.sin_zero,
    Real.sin_nat_mul_pi]
  field_simp_ring

/-- Eqs. (6.2.26)–(6.2.31): with `S = Σ Gₙ(x̃_f, ỹ_f; Pe)`, the sheet relations
`T̃_f = T̃_o + Ỹ_{F,o}(x̃_in + 2S)` and `T̃_f = T̃_o + Ỹ_{O,o}((1 − x̃_in) − 2S)` give the flame
shape `(1 − x̃_in) − 2S = Φ*` (6.2.28), the flame temperature `T̃_f − T̃_o = Ỹ_{O,o} Φ*` (6.2.29),
and Eq. (6.2.31). -/
theorem bs_sheet {To YFo YOo xin S Tf : ℝ} (hF : 0 < YFo) (hO : 0 < YOo)
    (hβF : Tf = To + YFo * (xin + 2 * S)) (hβO : Tf = To + YOo * ((1 - xin) - 2 * S)) :
    (1 - xin) - 2 * S = YFo / (YFo + YOo) ∧ Tf - To = YOo * (YFo / (YFo + YOo)) ∧
      (Tf - To) / YFo + (Tf - To) / YOo = 1 := by
  have h := canonical_sheet (To := To) (Tl := To) (s := (1 - xin) - 2 * S) (Tf := Tf) hF hO
    (by linear_combination hβF) (by linear_combination hβO)
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, by linear_combination h2, h3⟩

/-- Eq. (6.2.30): the transition between under- and overventilated flames (`ỹ_f → ∞`, so
`S → 0`) occurs at `1 − x̃_in = Φ*`. -/
theorem bs_transition {To YFo YOo xin Tf : ℝ} (hF : 0 < YFo) (hO : 0 < YOo)
    (hβF : Tf = To + YFo * (xin + 2 * 0)) (hβO : Tf = To + YOo * ((1 - xin) - 2 * 0)) :
    1 - xin = YFo / (YFo + YOo) := by
  have h := (bs_sheet hF hO hβF hβO).1
  linarith

/-! ### Section 6.3: condensed-fuel vaporization and the Stefan flow -/

/-- Eqs. (6.3.6)–(6.3.8): if `f Y₁ − ρD dY₁/dx = f` on `[0, ℓ]` (`ρD` constant), then
`1 − Y₁(ℓ) = (1 − Y₁(0)) e^{fℓ/ρD}` and `f = (ρD/ℓ) ln(1 + B_{m,v})` with
`B_{m,v} = (Y_{1,o} − Y_{1,ℓ})/(1 − Y_{1,o})`. -/
theorem stefan_mass {Y dY : ℝ → ℝ} {f ρD l : ℝ} (hρD : 0 < ρD) (hl : 0 ≤ l)
    (hY : ∀ x ∈ Icc 0 l, HasDerivAt Y (dY x) x)
    (hflux : ∀ x ∈ Icc 0 l, f * Y x - ρD * dY x = f) (hY0 : Y 0 < 1) :
    1 - Y l = (1 - Y 0) * Real.exp (f / ρD * l) ∧
      f / ρD * l = Real.log (1 + (Y 0 - Y l) / (1 - Y 0)) := by
  have hg : ∀ x ∈ Icc 0 l, HasDerivAt (fun x => 1 - Y x) (f / ρD * (1 - Y x)) x := by
    intro x hx
    refine ((hY x hx).const_sub 1).congr_deriv ?_
    rw [div_mul_eq_mul_div, eq_div_iff hρD.ne']
    linear_combination hflux x hx
  have h : 1 - Y l = (1 - Y 0) * Real.exp (f / ρD * l) := by
    have h' : 1 - Y l = (1 - Y 0) * Real.exp (f / ρD * (l - 0)) :=
      linear_ode_homog (f := fun x => 1 - Y x) hl hg
    rwa [sub_zero] at h'
  refine ⟨h, ?_⟩
  have hne : 1 - Y 0 ≠ 0 := by linarith
  have e : 1 + (Y 0 - Y l) / (1 - Y 0) = Real.exp (f / ρD * l) := by
    rw [show 1 + (Y 0 - Y l) / (1 - Y 0) = (1 - Y l) / (1 - Y 0) by field_simp_ring, h,
      mul_div_cancel_left₀ _ hne]
  rw [e, Real.log_exp]

/-- Eq. (6.3.9): for slow vaporization, `ln(1 + B)` is bracketed by `B/(1 + B)` and `B`
(`B > −1`), so `f ≈ (ρD/ℓ) B_{m,v}` when `|B_{m,v}| ≪ 1`. -/
theorem log_one_add_bounds {B : ℝ} (hB : -1 < B) :
    B / (1 + B) ≤ Real.log (1 + B) ∧ Real.log (1 + B) ≤ B := by
  have h1 : 0 < 1 + B := by linarith
  have h1' : 1 + B ≠ 0 := h1.ne'
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + B)⁻¹ = B / (1 + B) := by field_simp_ring
    rwa [e] at h
  · have h := Real.log_le_sub_one_of_pos h1
    linarith

/-- Eqs. (6.3.10)–(6.3.15): if `f c_p(T − T_o) − λ dT/dx = −f q_v` on `[0, ℓ]` (the integral of
the energy equation with the interface condition (6.3.12)), then
`f = (λ/(c_p ℓ)) ln(1 + B_{h,v})` with `B_{h,v} = c_p(T_ℓ − T_o)/q_v`. -/
theorem stefan_heat {T dT : ℝ → ℝ} {f lam cp qv l : ℝ} (hlam : 0 < lam) (hcp : 0 < cp)
    (hqv : 0 < qv) (hl : 0 ≤ l)
    (hT : ∀ x ∈ Icc 0 l, HasDerivAt T (dT x) x)
    (hflux : ∀ x ∈ Icc 0 l, f * cp * (T x - T 0) - lam * dT x = -(f * qv)) :
    f * cp / lam * l = Real.log (1 + cp * (T l - T 0) / qv) := by
  have hg : ∀ x ∈ Icc 0 l, HasDerivAt (fun x => T x - T 0 + qv / cp)
      (f * cp / lam * (T x - T 0 + qv / cp)) x := by
    intro x hx
    refine (((hT x hx).sub_const (T 0)).add_const (qv / cp)).congr_deriv ?_
    have hcp0 : cp ≠ 0 := hcp.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have e : f * cp / lam * (T x - T 0 + qv / cp) = (f * cp * (T x - T 0) + f * qv) / lam := by
      field_simp_ring
    rw [e, eq_div_iff hlam0]
    linear_combination -(hflux x hx)
  have h : T l - T 0 + qv / cp = qv / cp * Real.exp (f * cp / lam * l) := by
    have h' : T l - T 0 + qv / cp = (T 0 - T 0 + qv / cp) * Real.exp (f * cp / lam * (l - 0)) :=
      linear_ode_homog (f := fun x => T x - T 0 + qv / cp) hl hg
    rwa [sub_zero, sub_self, zero_add] at h'
  have hq : 0 < qv / cp := div_pos hqv hcp
  have e : 1 + cp * (T l - T 0) / qv = Real.exp (f * cp / lam * l) := by
    have e1 : 1 + cp * (T l - T 0) / qv = (T l - T 0 + qv / cp) / (qv / cp) := by
      have : qv ≠ 0 := hqv.ne'
      have : cp ≠ 0 := hcp.ne'
      field_simp_ring
    rw [e1, h, mul_div_cancel_left₀ _ hq.ne']
  rw [e, Real.log_exp]

/-- Eqs. (6.3.16)–(6.3.17): with unity Lewis number `B_{m,v} = B_{h,v}`, and then
`Y_{1,o} = (Y_{1,ℓ} + B_{h,v})/(1 + B_{h,v})`. -/
theorem wet_bulb_concentration {Y1o Y1l Bh : ℝ} (h1 : Y1o ≠ 1) (hB : 1 + Bh ≠ 0)
    (h : (Y1o - Y1l) / (1 - Y1o) = Bh) : Y1o = (Y1l + Bh) / (1 + Bh) := by
  have h1' : 1 - Y1o ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [div_eq_iff h1'] at h
  rw [eq_div_iff hB]
  linear_combination h

/-- Eq. (6.3.20): the Clausius–Clapeyron mole fraction `X(T) = (p_n/p) exp[(Q_v/R°)(1/T_{b,n} − 1/T)]`
is increasing in the surface temperature (for `Q_v/R° > 0`). -/
theorem clausius_clapeyron_mono {pn p Qv R Tbn T1 T2 : ℝ} (hpn : 0 < pn) (hp : 0 < p)
    (hQ : 0 < Qv / R) (hT1 : 0 < T1) (h12 : T1 < T2) :
    pn / p * Real.exp (Qv / R * (1 / Tbn - 1 / T1)) <
      pn / p * Real.exp (Qv / R * (1 / Tbn - 1 / T2)) := by
  have hT : 1 / T2 < 1 / T1 := one_div_lt_one_div_of_lt hT1 h12
  refine mul_lt_mul_of_pos_left ?_ (div_pos hpn hp)
  refine Real.exp_lt_exp.mpr ?_
  refine mul_lt_mul_of_pos_left ?_ hQ
  linarith

/-! ### Section 6.4: droplet vaporization and combustion -/

/-- The spherical convective–diffusive profile: if `dY/dr̃ = (m̃/r̃²)(Y − a)` on `[1, R]`, then
`Y(R) − a = (Y(1) − a) e^{m̃(1 − 1/R)}`. This is Eq. (6.4.3) and the integral (6.4.21). -/
theorem sphere_profile {Y : ℝ → ℝ} {m a R : ℝ} (hR : 1 ≤ R)
    (hY : ∀ r ∈ Icc 1 R, HasDerivAt Y (m / r ^ 2 * (Y r - a)) r) :
    Y R - a = (Y 1 - a) * Real.exp (m * (1 - R⁻¹)) := by
  have hg : ∀ r ∈ Icc 1 R, HasDerivAt (fun r => (Y r - a) * Real.exp (-m * (1 - r⁻¹))) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr.1).ne'
    have he := (((hasDerivAt_inv hr0).const_sub 1).const_mul (-m)).exp
    refine (((hY r hr).sub_const a).mul he).congr_deriv ?_
    ring
  have h : (Y 1 - a) * Real.exp (-m * (1 - (1 : ℝ)⁻¹)) = (Y R - a) * Real.exp (-m * (1 - R⁻¹)) :=
    eq_of_hasDerivAt_zero (f := fun r => (Y r - a) * Real.exp (-m * (1 - r⁻¹))) hR hg
  rw [inv_one, sub_self, mul_zero, Real.exp_zero, mul_one] at h
  have e : -m * (1 - R⁻¹) + m * (1 - R⁻¹) = 0 := by ring
  calc Y R - a = (Y R - a) * (Real.exp (-m * (1 - R⁻¹)) * Real.exp (m * (1 - R⁻¹))) := by
        rw [← Real.exp_add, e, Real.exp_zero, mul_one]
    _ = ((Y R - a) * Real.exp (-m * (1 - R⁻¹))) * Real.exp (m * (1 - R⁻¹)) := by ring
    _ = (Y 1 - a) * Real.exp (m * (1 - R⁻¹)) := by rw [← h]

/-- The far-field limit of the spherical profile: if moreover `Y → Y_∞` as `r̃ → ∞`, then
`Y_∞ − a = (Y(1) − a) e^{m̃}`. -/
theorem sphere_profile_limit {Y : ℝ → ℝ} {m a Yinf : ℝ}
    (hY : ∀ r, 1 ≤ r → HasDerivAt Y (m / r ^ 2 * (Y r - a)) r)
    (hlim : Tendsto Y atTop (𝓝 Yinf)) :
    Yinf - a = (Y 1 - a) * Real.exp m := by
  have hprof : ∀ R, 1 ≤ R → Y R = a + (Y 1 - a) * Real.exp (m * (1 - R⁻¹)) := by
    intro R hR
    have := sphere_profile hR fun r hr => hY r hr.1
    linear_combination this
  have h0 : Tendsto (fun R : ℝ => m * (1 - R⁻¹)) atTop (𝓝 (m * (1 - 0))) :=
    (tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul m
  have h2 : Tendsto (fun R : ℝ => Real.exp (m * (1 - R⁻¹))) atTop
      (𝓝 (Real.exp (m * (1 - 0)))) := (Real.continuous_exp.tendsto _).comp h0
  have h1 : Tendsto (fun R : ℝ => a + (Y 1 - a) * Real.exp (m * (1 - R⁻¹))) atTop
      (𝓝 (a + (Y 1 - a) * Real.exp (m * (1 - 0)))) := (h2.const_mul (Y 1 - a)).const_add a
  have h3 : Tendsto Y atTop (𝓝 (a + (Y 1 - a) * Real.exp (m * (1 - 0)))) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hprof R hR).symm
  rw [tendsto_nhds_unique hlim h3, sub_zero, mul_one]
  ring

/-- Eqs. (6.4.2)–(6.4.6): if `m̃_v Y₁ − r̃² dY₁/dr̃ = m̃_v` for `r̃ ≥ 1` (all the gasified mass is
species 1) and `Y₁ → Y_{1,∞}`, then `m̃_v = ln(1 + B_{m,v})`,
`B_{m,v} = (Y_{1,s} − Y_{1,∞})/(1 − Y_{1,s})`. -/
theorem droplet_vaporization_mass {Y dY : ℝ → ℝ} {m Yinf : ℝ}
    (hd : ∀ r, 1 ≤ r → HasDerivAt Y (dY r) r)
    (hflux : ∀ r, 1 ≤ r → m * Y r - r ^ 2 * dY r = m)
    (hlim : Tendsto Y atTop (𝓝 Yinf)) (hs : Y 1 < 1) :
    m = Real.log (1 + (Y 1 - Yinf) / (1 - Y 1)) := by
  have hY : ∀ r, 1 ≤ r → HasDerivAt Y (m / r ^ 2 * (Y r - 1)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr).ne'
    refine (hd r hr).congr_deriv ?_
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hr0)]
    linear_combination -(hflux r hr)
  have h := sphere_profile_limit hY hlim
  have hne : 1 - Y 1 ≠ 0 := by linarith
  have e : 1 + (Y 1 - Yinf) / (1 - Y 1) = Real.exp m := by
    have e1 : 1 + (Y 1 - Yinf) / (1 - Y 1) = (1 - Yinf) / (1 - Y 1) := by field_simp_ring
    rw [e1, show 1 - Yinf = (1 - Y 1) * Real.exp m by linear_combination -h,
      mul_div_cancel_left₀ _ hne]
  rw [e, Real.log_exp]

/-- Eqs. (6.4.7)–(6.4.8): the energy version. If `dT̃/dr̃ = (m̃/r̃²)(T̃ − (T̃_s − q̃_v))` for `r̃ ≥ 1`
(the integral of the energy equation with the surface condition), `T̃(1) = T̃_s`, and
`T̃ → T̃_∞`, then `m̃_v = ln(1 + B_{h,v})` with `B_{h,v} = (T̃_∞ − T̃_s)/q̃_v`. -/
theorem droplet_vaporization_heat {T : ℝ → ℝ} {m Ts qv Tinf : ℝ} (hqv : 0 < qv)
    (hT : ∀ r, 1 ≤ r → HasDerivAt T (m / r ^ 2 * (T r - (Ts - qv))) r)
    (hTs : T 1 = Ts) (hlim : Tendsto T atTop (𝓝 Tinf)) :
    m = Real.log (1 + (Tinf - Ts) / qv) := by
  have h := sphere_profile_limit hT hlim
  rw [hTs] at h
  have hq0 : qv ≠ 0 := hqv.ne'
  have e : 1 + (Tinf - Ts) / qv = Real.exp m := by
    rw [show 1 + (Tinf - Ts) / qv = (Tinf - (Ts - qv)) / qv by field_simp_ring, h,
      show Ts - (Ts - qv) = qv by ring, mul_div_cancel_left₀ _ hqv.ne']
  rw [e, Real.log_exp]

/-- Eqs. (6.4.11)–(6.4.15), the d²-law: if the droplet mass loss `−d(4πr_s³ρ_ℓ/3)/dt`
equals `m_v = 4π(λ/c_p) r_s L` (with `L = ln(1 + B)` constant), then
`r_s² = r_{s,o}² − K t` with `K = 2(λ/c_p)L/ρ_ℓ` (6.4.14). Here `k = λ/c_p`. -/
theorem d2_law {rs drs : ℝ → ℝ} {ρl k L t : ℝ} (hρl : 0 < ρl) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt rs (drs s) s)
    (hpos : ∀ s ∈ Icc 0 t, 0 < rs s)
    (hmass : ∀ s ∈ Icc 0 t, -(4 * π * rs s ^ 2 * drs s * ρl) = 4 * π * k * rs s * L) :
    rs t ^ 2 = rs 0 ^ 2 - 2 * k / ρl * L * t := by
  have hρ0 : ρl ≠ 0 := hρl.ne'
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => rs s ^ 2) (-(2 * k / ρl * L)) s := by
    intro s hs
    have hr0 := hpos s hs
    have key : 2 * rs s * drs s = -(2 * k / ρl * L) := by
      have hden : 2 * π * rs s * ρl ≠ 0 := by positivity
      apply mul_left_cancel₀ hden
      have e : 2 * π * rs s * ρl * -(2 * k / ρl * L) = -(4 * π * k * rs s * L) := by
        field_simp_ring
      rw [e]
      linear_combination -(hmass s hs)
    have h2 : HasDerivAt (fun s => rs s ^ 2) (2 * rs s * drs s) s := by
      have := (hr s hs).pow 2
      simpa using this
    exact h2.congr_deriv key
  have h : rs t ^ 2 = rs 0 ^ 2 + -(2 * k / ρl * L) * (t - 0) :=
    linear_ode_unique_zero (f := fun s => rs s ^ 2) ht hd
  rw [h]
  ring

/-- Eq. (6.4.12): `d(4πr_s³ρ_ℓ/3)/dt = 2πρ_ℓ r_s d(r_s²)/dt`. -/
theorem droplet_mass_rate (ρl rs drs : ℝ) :
    4 / 3 * π * ρl * (3 * rs ^ 2 * drs) = 2 * π * ρl * rs * (2 * rs * drs) := by ring

/-- Eq. (6.4.16) and Eq. (6.4.43): the droplet lifetime `τ = r_{s,o}²/K` is where
`r_s² = r_{s,o}² − K t` vanishes. -/
theorem droplet_lifetime {r0 K : ℝ} (hK : K ≠ 0) : r0 ^ 2 - K * (r0 ^ 2 / K) = 0 := by
  field_simp_ring

/-- Eqs. (6.4.24), (6.4.27), (6.4.28), (6.4.31): evaluating the oxidizer coupling function at
the surface, where `Ỹ_O = 0` and `T̃ = T̃_s`, gives `m̃_c = ln(1 + B_{h,c})` with
`B_{h,c} = (T̃_∞ − T̃_s + Ỹ_{O,∞})/q̃_v`. -/
theorem droplet_burning_rate {Ts qv Tinf YOinf m : ℝ} (hqv : 0 < qv)
    (hsurf : Ts = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m)) :
    m = Real.log (1 + (Tinf - Ts + YOinf) / qv) := by
  have h1 : (Tinf - (Ts - qv) + YOinf) * Real.exp (-m) = qv := by linear_combination -hsurf
  have e0 : m + -m = 0 := by ring
  have hee : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add, e0, Real.exp_zero]
  have h2 : Real.exp m * qv = Tinf - (Ts - qv) + YOinf := by
    linear_combination (-Real.exp m) * h1 + (Tinf - (Ts - qv) + YOinf) * hee
  have h3 : Real.exp m = (Tinf - (Ts - qv) + YOinf) / qv := (eq_div_iff hqv.ne').mpr h2
  have hq0 : qv ≠ 0 := hqv.ne'
  have e : 1 + (Tinf - Ts + YOinf) / qv = Real.exp m := by
    rw [h3]
    field_simp_ring
  rw [e, Real.log_exp]

/-- Eqs. (6.4.24)–(6.4.26), (6.4.29): at the reaction sheet `βF = βO = T̃_f`, which gives
`e^{−m̃_c/r̃_f}(1 + Ỹ_{O,∞}) = 1` and the standoff ratio `r̃_f = m̃_c/ln(1 + Ỹ_{O,∞})`. -/
theorem droplet_flame_radius {Ts qv Tinf YOinf m rf Tf : ℝ} (hY : 0 < YOinf) (hrf : 0 < rf)
    (hO : Tf = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m / rf))
    (hF : Tf = (1 + (Ts - qv)) + (Tinf - (1 + (Ts - qv))) * Real.exp (-m / rf)) :
    Real.exp (-m / rf) * (1 + YOinf) = 1 ∧ rf = m / Real.log (1 + YOinf) := by
  have hE : Real.exp (-m / rf) * (1 + YOinf) = 1 := by linear_combination hF - hO
  refine ⟨hE, ?_⟩
  have h1 : 0 < 1 + YOinf := by linarith
  have hL : 0 < Real.log (1 + YOinf) := Real.log_pos (by linarith)
  have e : m / rf + -m / rf = 0 := by ring
  have hexp : Real.exp (m / rf) = 1 + YOinf := by
    calc Real.exp (m / rf) = Real.exp (m / rf) * (Real.exp (-m / rf) * (1 + YOinf)) := by
          rw [hE, mul_one]
      _ = Real.exp (m / rf + -m / rf) * (1 + YOinf) := by rw [Real.exp_add]; ring
      _ = 1 + YOinf := by rw [e, Real.exp_zero, one_mul]
  have hm : m / rf = Real.log (1 + YOinf) := by rw [← hexp, Real.log_exp]
  have hrf0 : rf ≠ 0 := hrf.ne'
  rw [eq_div_iff hL.ne', ← hm]
  field_simp_ring

/-- Eq. (6.4.30), nondimensional form `1 = q̃_v + (T̃_f − T̃_s) + (T̃_f − T̃_∞)/Ỹ_{O,∞}`: the heat
of combustion gasifies the fuel, heats it from `T_s` to `T_f`, and heats `σ_O/Y_{O,∞}` units of
ambient gas from `T_∞` to `T_f`. -/
theorem droplet_flame_temperature {Ts qv Tinf YOinf E Tf : ℝ} (hY : 0 < YOinf)
    (hO : Tf = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * E) (hE : E * (1 + YOinf) = 1) :
    1 = qv + (Tf - Ts) + (Tf - Tinf) / YOinf := by
  have h : (Tf - Tinf) / YOinf = 1 - qv - (Tf - Ts) := by
    rw [div_eq_iff hY.ne']
    linear_combination (1 + YOinf) * hO + (Tinf - (Ts - qv) + YOinf) * hE
  linarith

/-- Eq. (6.4.30), dimensional form: `σ_O/Y_{O,∞} = σ_O + (1 − Y_{O,∞})σ_O/Y_{O,∞}`, the stoichiometric
oxidizer plus the accompanying inert. -/
theorem droplet_oxidizer_split {σ Y : ℝ} (hY : Y ≠ 0) : σ / Y = σ + (1 - Y) / Y * σ := by
  field_simp_ring

/-- Eq. (6.4.29), second form: `r̃_f = 1 + ln(1 + (T̃_f − T̃_s)/q̃_v)/ln(1 + Ỹ_{O,∞})`. -/
theorem droplet_flame_radius' {Ts qv Tinf YOinf m rf Tf : ℝ} (hqv : 0 < qv) (hY : 0 < YOinf)
    (hrf : 0 < rf)
    (hsurf : Ts = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m))
    (hO : Tf = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m / rf))
    (hF : Tf = (1 + (Ts - qv)) + (Tinf - (1 + (Ts - qv))) * Real.exp (-m / rf)) :
    rf = 1 + Real.log (1 + (Tf - Ts) / qv) / Real.log (1 + YOinf) := by
  obtain ⟨hE, hrf'⟩ := droplet_flame_radius hY hrf hO hF
  have hm := droplet_burning_rate hqv hsurf
  have h1 : (Tinf - (Ts - qv) + YOinf) * Real.exp (-m) = qv := by linear_combination -hsurf
  have hA : 0 < Tinf - (Ts - qv) + YOinf := by nlinarith [Real.exp_pos (-m)]
  have h1Y : 0 < 1 + YOinf := by linarith
  have hL : 0 < Real.log (1 + YOinf) := Real.log_pos (by linarith)
  have hq0 : qv ≠ 0 := hqv.ne'
  have hL0 : Real.log (1 + YOinf) ≠ 0 := hL.ne'
  -- `1 + (T̃_f − T̃_s)/q̃_v = (1 + B_{h,c})/(1 + Ỹ_{O,∞})`
  have hTf : Tf - Ts + qv = (Tinf - (Ts - qv) + YOinf) / (1 + YOinf) := by
    rw [eq_div_iff h1Y.ne']
    linear_combination (1 + YOinf) * hO + (Tinf - (Ts - qv) + YOinf) * hE
  have hpos : 0 < 1 + (Tf - Ts) / qv := by
    have : 1 + (Tf - Ts) / qv = (Tf - Ts + qv) / qv := by field_simp_ring
    rw [this, hTf]
    positivity
  have hsplit : 1 + (Tinf - Ts + YOinf) / qv = (1 + YOinf) * (1 + (Tf - Ts) / qv) := by
    have : 1 + (Tf - Ts) / qv = (Tf - Ts + qv) / qv := by field_simp_ring
    rw [this, hTf]
    field_simp_ring
  rw [hrf', hm, hsplit, Real.log_mul h1Y.ne' hpos.ne']
  field_simp_ring

/-- Eq. (6.4.32): evaluating `βF` at the surface, `Y_{F,s} = 1 − q̃_v + [T̃_∞ − (1 + T̃_s − q̃_v)] e^{−m̃_c}`. -/
theorem droplet_surface_fuel {Ts qv Tinf YFs m : ℝ}
    (hF : Ts + YFs = (1 + (Ts - qv)) + (Tinf - (1 + (Ts - qv))) * Real.exp (-m)) :
    YFs = 1 - qv + (Tinf - (1 + Ts - qv)) * Real.exp (-m) := by
  linear_combination hF

/-- Eqs. (6.4.34)–(6.4.37): with the alternate surface conditions (`Ỹ_O = Ỹ_{O,s} = 0`,
`Ỹ_F = Ỹ_{F,s}`, `T̃ = T̃_s`) and `ζ = (e^{−m̃_c/r̃} − e^{−m̃_c})/(1 − e^{−m̃_c})`, the sheet is at
`ζ_f = Φ* = Ỹ_{F,s}/(Ỹ_{F,s} + Ỹ_{O,∞})` (6.4.36) and `T̃_f − T̃_s = (T̃_∞ − T̃_s + Ỹ_{O,∞})Φ*`
(6.4.37). -/
theorem droplet_sheet_alt {Ts Tinf YFs YOinf ζ Tf : ℝ} (hF : 0 < YFs) (hO : 0 < YOinf)
    (hβO : Tf = (Tinf + YOinf) - ((Tinf + YOinf) - (Ts + 0)) * (1 - ζ))
    (hβF : Tf = Tinf - (Tinf - (Ts + YFs)) * (1 - ζ)) :
    ζ = YFs / (YFs + YOinf) ∧ Tf - Ts = (Tinf - Ts + YOinf) * (YFs / (YFs + YOinf)) := by
  obtain ⟨h1, h2, -⟩ := canonical_sheet (To := Ts) (Tl := Tinf) (s := ζ) (Tf := Tf) hF hO
    (by linear_combination hβF) (by linear_combination hβO)
  exact ⟨h1, h2⟩

/-- Consistency of Eqs. (6.4.29), (6.4.32), and (6.4.36): with `A e^{−m̃_c} = q̃_v`
(`A = T̃_∞ − T̃_s + q̃_v + Ỹ_{O,∞}`, from (6.4.28)) and `Y_{F,s}` from (6.4.32), the sheet position
`ζ_f = Y_{F,s}/(Y_{F,s} + Ỹ_{O,∞})` of (6.4.36) is the same sheet as (6.4.29):
`e^{−m̃_c/r̃_f} = e^{−m̃_c} + ζ_f(1 − e^{−m̃_c})` equals `1/(1 + Ỹ_{O,∞})`. Note that this uses the
general `Ỹ_{F,s}` of Eq. (6.4.32), not `Ỹ_{F,s} = 1`. -/
theorem droplet_alt_consistent {Ts qv Tinf YOinf E1 YFs : ℝ} (hY : 0 < YOinf) (hYF : 0 < YFs)
    (hA : (Tinf - (Ts - qv) + YOinf) * E1 = qv)
    (hYFs : YFs = 1 - qv + (Tinf - (1 + Ts - qv)) * E1) :
    (E1 + YFs / (YFs + YOinf) * (1 - E1)) * (1 + YOinf) = 1 := by
  have hs : YFs + YOinf ≠ 0 := by positivity
  have key : (E1 * (YFs + YOinf) + YFs * (1 - E1)) * (1 + YOinf) = YFs + YOinf := by
    linear_combination YOinf * hYFs + YOinf * hA
  calc (E1 + YFs / (YFs + YOinf) * (1 - E1)) * (1 + YOinf)
      = (E1 * (YFs + YOinf) + YFs * (1 - E1)) * (1 + YOinf) / (YFs + YOinf) := by
        field_simp_ring
    _ = 1 := by rw [key, div_self hs]

/-- Eqs. (6.4.38)–(6.4.42): the quasi-steady assumption (6.4.38) that the gasification rate
`m_v = −d(4πr_s³ρ_ℓ/3)/dt` equals the burning rate `m_c = 4π(λ/c_p) r_s ln(1 + B_{h,c})` (6.4.39)
gives the burning-rate constant `K_c = 2(λ/c_p) ln(1 + B_{h,c})/ρ_ℓ` and the d²-law for droplet
combustion; it is `d2_law` with `L = ln(1 + B_{h,c})`. -/
theorem d2_law_combustion {rs drs : ℝ → ℝ} {ρl k B t : ℝ} (hρl : 0 < ρl) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Icc 0 t, HasDerivAt rs (drs s) s) (hpos : ∀ s ∈ Icc 0 t, 0 < rs s)
    (hmass : ∀ s ∈ Icc 0 t,
      -(4 * π * rs s ^ 2 * drs s * ρl) = 4 * π * k * rs s * Real.log (1 + B)) :
    rs t ^ 2 = rs 0 ^ 2 - 2 * k / ρl * Real.log (1 + B) * t :=
  d2_law hρl ht hr hpos hmass

/-! ### Section 6.5: the counterflow flame -/

/-- `J(ỹ) = ∫₀^ỹ e^{−t²/2} dt`; the book's `I(ỹ) = ∫_{−∞}^ỹ e^{−t²/2} dt` is `√(2π)/2 + J(ỹ)`. -/
noncomputable def cfJ (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.exp (-(1 / 2) * t ^ 2)

/-- `dJ/dỹ = e^{−ỹ²/2}`. -/
theorem hasDerivAt_cfJ (y : ℝ) : HasDerivAt cfJ (Real.exp (-(1 / 2) * y ^ 2)) y :=
  (Continuous.integral_hasStrictDerivAt (f := fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))
    (by fun_prop) 0 y).hasDerivAt

/-- Eqs. (6.5.3), (6.5.5)–(6.5.6): `β = c₁ + c₂ I(ỹ)` solves `ỹ dβ/dỹ + d²β/dỹ² = 0`. -/
theorem counterflow_coupling (c1 c2 y : ℝ) :
    HasDerivAt (fun y => c1 + c2 * cfJ y) (c2 * Real.exp (-(1 / 2) * y ^ 2)) y ∧
      HasDerivAt (fun y => c2 * Real.exp (-(1 / 2) * y ^ 2))
        (-(y * (c2 * Real.exp (-(1 / 2) * y ^ 2)))) y ∧
      y * (c2 * Real.exp (-(1 / 2) * y ^ 2)) + -(y * (c2 * Real.exp (-(1 / 2) * y ^ 2))) = 0 := by
  refine ⟨((hasDerivAt_cfJ y).const_mul c2).const_add c1, ?_, by ring⟩
  have hy2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  exact (((hy2.const_mul (-(1 / 2))).exp).const_mul c2).congr_deriv (by ring)

/-- `I(∞) = ∫_{−∞}^{∞} e^{−t²/2} dt = √(2π)`. -/
theorem counterflow_I_infinity : ∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2) = Real.sqrt (2 * π) := by
  rw [integral_gaussian, show π / (1 / 2) = 2 * π by ring]

/-- `J(ỹ) → √(2π)/2` as `ỹ → ∞`, so `I(ỹ)/I(∞) = 1/2 + J(ỹ)/√(2π) → 1`. -/
theorem cfJ_tendsto : Tendsto cfJ atTop (𝓝 (Real.sqrt (2 * π) / 2)) := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  rw [integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring] at h
  exact h

/-- The normalized coordinate `I(ỹ)/I(∞) = 1/2 + J(ỹ)/√(2π)` tends to `1` as `ỹ → ∞`. -/
theorem counterflow_ratio_tendsto :
    Tendsto (fun y => 1 / 2 + cfJ y / Real.sqrt (2 * π)) atTop (𝓝 1) := by
  have hs : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := (cfJ_tendsto.div_const (Real.sqrt (2 * π))).const_add (1 / 2)
  have e : 1 / 2 + Real.sqrt (2 * π) / 2 / Real.sqrt (2 * π) = (1 : ℝ) := by field_simp_ring
  rw [e] at h
  exact h

/-- Eqs. (6.5.5)–(6.5.8): with `s = I(ỹ)/I(∞)`, the coupling functions are
`T̃ + Ỹ_F = (Ỹ_{F,−∞} + T̃_{−∞}) + [T̃_∞ − (Ỹ_{F,−∞} + T̃_{−∞})] s` and
`T̃ + Ỹ_O = T̃_{−∞} + [(Ỹ_{O,∞} + T̃_∞) − T̃_{−∞}] s`; at the sheet `s_f = Φ*` (6.5.7) and
`T̃_f − T̃_{−∞} = (Ỹ_{O,∞} + T̃_∞ − T̃_{−∞})Φ*` (6.5.8). -/
theorem counterflow_sheet {Tm Tp YFm YOp s Tf : ℝ} (hF : 0 < YFm) (hO : 0 < YOp)
    (hβF : Tf = (YFm + Tm) + (Tp - (YFm + Tm)) * s)
    (hβO : Tf = Tm + ((YOp + Tp) - Tm) * s) :
    s = YFm / (YFm + YOp) ∧ Tf - Tm = (YOp + Tp - Tm) * (YFm / (YFm + YOp)) := by
  obtain ⟨h1, h2, -⟩ := canonical_sheet (To := Tm) (Tl := Tp) (s := s) (Tf := Tf) hF hO
    (by linear_combination hβF) (by linear_combination hβO)
  exact ⟨h1, by linear_combination h2⟩

end LawCP.Nonpremixed
