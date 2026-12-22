import LawCP.Ch06.Nonpremixed
import LawCP.Ch01.Equilibrium

/-!
# Laminar nonpremixed flames (Law, Problems of Chapter 6)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 6.1–6.18. Problem 6.9 (the axisymmetric Burke–Schumann flame) needs Bessel functions,
which Mathlib does not provide, and Problem 6.19 is an asymptotic expansion of `erfc`; both are
listed in the README as not formalized. The numerical answers of Problems 6.14 and 6.15 are
checked in `scripts/check_ch06.py`; see the corrigendum in the README for Problem 6.15.

## Main results

* `p1_nonunity_lewis` — Problem 6.1: with nonunity Lewis numbers the sheet location and
  temperature are the `Le = 1` results with `Ỹ_i` replaced by `Ỹ_i/Le_i`.
* `cdProfile_solves`, `p2_location_zeroth`, `p2_location_first_order` — Problem 6.2: the
  convective–diffusive profile, and the sheet location to zeroth and first order in `m`,
  Eqs. (6.S.2.6)–(6.S.2.7).
* `p3_xi_solves`, `p4_transform`, `p4_transformed_equation` — Problems 6.3 and 6.4: the coupling
  functions are linear in `ξ = (e^{m̃x̃} − 1)/(e^{m̃} − 1)`, Eqs. (6.S.3.1)–(6.S.3.2), so the
  chambered-flame results hold with `x̃` replaced by `ξ`; the general change of variable
  eliminates the first-order term.
* `p5_soret_profile`, `p5_sheet_slope`, `p5_flame_temperature`, `p5_first_order`, `p5_xlogx` —
  Problem 6.5, Soret diffusion: the profiles `Ỹ = C₁T̃^{−α} + C₂T̃`, the flame temperature,
  Eq. (6.S.5.6), and its first-order correction, which has the sign of `α_{T,F}`.
* `p6_sheet_locations`, `p6_sheet_temperatures`, `p6_burning_rate` — Problem 6.6: the locations
  of the two reaction sheets, Eqs. (6.S.6.1)–(6.S.6.2), with the `F₂ + O` sheet on the fuel
  side of the `F + O₂` sheet, their temperatures, and the `F₂` burning rate.
* `p7_lewis_scaling`, `p7_high_Pe`, `p7_low_Pe` — Problem 6.7: the scaling `Pe' = Le·Pe`, and
  the flame height, which grows linearly with `Pe` as `Pe → ∞` and tends to a constant as
  `Pe → 0`.
* `p8_robin_coefficient` — Problem 6.8: the series coefficients `cₙ` with the porous-plate
  condition `β − (1/Pe)∂β/∂ỹ = β_{−∞}`.
* `p10_affine_solution`, `p10_geometry_independent`, `p11_surface`, `p11_transfer_numbers` —
  Problems 6.10 and 6.11: for `Le = 1` the vaporization relation holds whatever the geometry;
  for burning, the flame temperature and `B_{h,c} = B_{m,c}`, Eqs. (6.S.11.1)–(6.S.11.4).
* `p12_fluxes`, `p12_rate_sign`, `p12_energy` — Problem 6.12, alcohol and water through
  stagnant air: the fluxes, Eq. (6.S.12.5), the sign of the rate, and the energy balance,
  Eq. (6.S.12.8).
* `p13_slow_vaporization`, `p13_lewis` — Problem 6.13: bounds on the vaporization rate and its
  slow-vaporization limit, and `Le` entering only through `Le·c_p = λ/(ρD)`.
* `p14_numbers`, `p14_boiling`, `p15_numbers`, `p15_radius` — Problems 6.14 and 6.15: the
  numbers of the solutions, the boiling point at pressure `p` from Eq. (6.3.20), and the radius
  `r_{s,o} = √(K_v τ)` that just vaporizes in time `τ`.
* `p16_scaled_conditions`, `p17_profile`, `p17_flame_radius`, `p18_leakage` —
  Problems 6.16–6.18: the scaled surface conditions, fuel vapor in the ambience (the flame
  radius `r̃_f = m̃_c/ln(1 + Ỹ_{O,∞} − Ỹ_{F,∞})`), and oxidizer leakage,
  `m̃_c = m̃_c° − ln(1 + Ỹ_{O,s}/q̃_v)`.
-/

namespace LawCP.Problems.Ch06

open Real Filter Topology Set LawCP.Nonpremixed

/-! ### Problem 6.1 -/

/-- Problem 6.1: nonunity Lewis numbers. With the coupling functions `β_i = T̃ + Ỹ_i/Le_i` linear,
the sheet is at `x̃_f = (Ỹ_{F,o}/Le_F)/(Ỹ_{F,o}/Le_F + Ỹ_{O,ℓ}/Le_O)` and
`(T̃_f − T̃_o)/(Ỹ_{F,o}/Le_F) + (T̃_f − T̃_ℓ)/(Ỹ_{O,ℓ}/Le_O) = 1`: the Le = 1 results with
`Ỹ_i` replaced by `Ỹ_i/Le_i`. -/
theorem p1_nonunity_lewis {T YF YO : ℝ → ℝ} {To Tl YFo YOl LeF LeO xf : ℝ}
    (hF : 0 < YFo) (hO : 0 < YOl) (hLF : 0 < LeF) (hLO : 0 < LeO)
    (hβF : ∀ x ∈ Icc (0 : ℝ) 1,
      T x + YF x / LeF = (YFo / LeF + To) + (Tl - To - YFo / LeF) * x)
    (hβO : ∀ x ∈ Icc (0 : ℝ) 1, T x + YO x / LeO = To + (Tl - To + YOl / LeO) * x)
    (hxf : xf ∈ Icc (0 : ℝ) 1) (hYF : YF xf = 0) (hYO : YO xf = 0) :
    xf = (YFo / LeF) / (YFo / LeF + YOl / LeO) ∧
      (T xf - To) / (YFo / LeF) + (T xf - Tl) / (YOl / LeO) = 1 := by
  have h1 := hβF xf hxf
  have h2 := hβO xf hxf
  rw [hYF, zero_div, add_zero] at h1
  rw [hYO, zero_div, add_zero] at h2
  obtain ⟨a, -, c⟩ := canonical_sheet (div_pos hF hLF) (div_pos hO hLO) h1 h2
  exact ⟨a, c⟩

/-! ### Problem 6.2 -/

/-- The convective–diffusive two-point profile: the solution of `m dY/dx = ρD d²Y/dx²`
(`κ = m/ρD`) with `Y(a) = A`, `Y(b) = B`. -/
noncomputable def cdProfile (κ A B a b x : ℝ) : ℝ :=
  A + (B - A) * ((Real.exp (κ * x) - Real.exp (κ * a)) / (Real.exp (κ * b) - Real.exp (κ * a)))

theorem cdProfile_left (κ A B a b : ℝ) : cdProfile κ A B a b a = A := by
  simp [cdProfile]

theorem cdProfile_right {κ A B a b : ℝ} (h : Real.exp (κ * b) - Real.exp (κ * a) ≠ 0) :
    cdProfile κ A B a b b = B := by
  unfold cdProfile
  rw [div_self h]
  ring

/-- Problem 6.2: the profile solves `dY/dx = Y'` with `dY'/dx = κY'`, that is
`m dY/dx − ρD d²Y/dx² = 0` for `κ = m/ρD`. -/
theorem cdProfile_solves (κ A B a b x : ℝ) :
    HasDerivAt (cdProfile κ A B a b)
        ((B - A) * (κ * Real.exp (κ * x) / (Real.exp (κ * b) - Real.exp (κ * a)))) x ∧
      HasDerivAt (fun x => (B - A) * (κ * Real.exp (κ * x) / (Real.exp (κ * b) - Real.exp (κ * a))))
        (κ * ((B - A) * (κ * Real.exp (κ * x) / (Real.exp (κ * b) - Real.exp (κ * a))))) x := by
  constructor
  · exact ((((hasDerivAt_exp_mul κ x).sub_const (Real.exp (κ * a))).div_const
      (Real.exp (κ * b) - Real.exp (κ * a))).const_mul (B - A)).const_add A
  · exact ((((hasDerivAt_exp_mul κ x).const_mul κ).div_const
      (Real.exp (κ * b) - Real.exp (κ * a))).const_mul (B - A)).congr_deriv (by ring)

/-- Problem 6.2, Eq. (6.S.2.6): to zeroth order in `m` the fuel and oxidizer profiles are
linear and the jump relation `(ρD_F) Y_{F,o}/x̃_f = (ρD_O)(Y_{O,ℓ}/σ_O)/(1 − x̃_f)` puts the sheet at
`x̃_f = φ*_eff/(1 + φ*_eff)` with `φ*_eff = ((ρD_F)/(ρD_O)) φ*` and `φ* = σ_O Y_{F,o}/Y_{O,ℓ}`. -/
theorem p2_location_zeroth {DF DO YFo YOl σ xf : ℝ} (hDF : 0 < DF) (hDO : 0 < DO)
    (hF : 0 < YFo) (hO : 0 < YOl) (hσ : 0 < σ) (hx0 : 0 < xf) (hx1 : xf < 1)
    (hjump : DF * YFo / xf = DO * (YOl / σ) / (1 - xf)) :
    xf = (DF / DO * (σ * YFo / YOl)) / (1 + DF / DO * (σ * YFo / YOl)) := by
  have hxf : xf ≠ 0 := hx0.ne'
  have h1x : 1 - xf ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hDO0 : DO ≠ 0 := hDO.ne'
  have hO0 : YOl ≠ 0 := hO.ne'
  have e : DF * YFo * (1 - xf) = DO * (YOl / σ) * xf := by
    calc DF * YFo * (1 - xf) = DF * YFo / xf * (xf * (1 - xf)) := by field_simp_ring
      _ = DO * (YOl / σ) / (1 - xf) * (xf * (1 - xf)) := by rw [hjump]
      _ = DO * (YOl / σ) * xf := by field_simp_ring
  have hsum : 0 < DF * YFo + DO * (YOl / σ) := by positivity
  have hx : xf * (DF * YFo + DO * (YOl / σ)) = DF * YFo := by linear_combination -e
  have h1 : 0 < 1 + DF / DO * (σ * YFo / YOl) := by positivity
  rw [show (DF / DO * (σ * YFo / YOl)) / (1 + DF / DO * (σ * YFo / YOl))
      = DF * YFo / (DF * YFo + DO * (YOl / σ)) by field_simp_ring, eq_div_iff hsum.ne']
  exact hx

/-- Problem 6.2, Eq. (6.S.2.7): to first order in `m` the jump relation reads
`a/x̃_f − b/(1 − x̃_f) = −(mℓ/2)(a/(ρD_F) + b/(ρD_O))` with `a = (ρD_F)Y_{F,o}` and
`b = (ρD_O)Y_{O,ℓ}/σ_O`. Linearizing about `x̃_{f,0} = a/(a + b)` (derivative of the left side
given by `HasDerivAt`), the correction `x̃_f = x̃_{f,0} + m x̃_{f,1}` has
`x̃_{f,1} = (ℓ/2)(φ*_eff/(ρD_F) + 1/(ρD_O)) Φ*_eff/(1 + φ*_eff)²`, `φ*_eff = a/b` and
`Φ*_eff = φ*_eff/(1 + φ*_eff) = x̃_{f,0}` (the manual's notation, Eq. (6.S.2.6)). -/
theorem p2_location_first_order {a b DF DO l : ℝ} (ha : 0 < a) (hb : 0 < b) (hDF : 0 < DF)
    (hDO : 0 < DO) :
    HasDerivAt (fun x => a * x⁻¹ - b * (1 - x)⁻¹)
        (a * -((a / (a + b)) ^ 2)⁻¹ - b * (-(-1) / (1 - a / (a + b)) ^ 2)) (a / (a + b)) ∧
      (a * -((a / (a + b)) ^ 2)⁻¹ - b * (-(-1) / (1 - a / (a + b)) ^ 2)) *
          (l / 2 * (a / b / DF + 1 / DO) * (a / b / (1 + a / b)) / (1 + a / b) ^ 2)
        = -(l / 2 * (a / DF + b / DO)) := by
  have hab : a + b ≠ 0 := by positivity
  have hx0 : a / (a + b) ≠ 0 := by positivity
  have h1x : 1 - a / (a + b) ≠ 0 := by
    rw [show 1 - a / (a + b) = b / (a + b) by field_simp_ring]
    positivity
  constructor
  · have h1 := (hasDerivAt_inv hx0).const_mul a
    have h2 := (((hasDerivAt_id' (a / (a + b))).const_sub 1).inv h1x).const_mul b
    exact (h1.sub h2).congr_deriv (by ring)
  · have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hDF0 : DF ≠ 0 := hDF.ne'
    have hDO0 : DO ≠ 0 := hDO.ne'
    have h1b : 1 + a / b ≠ 0 := by positivity
    rw [show 1 - a / (a + b) = b / (a + b) by field_simp_ring]
    field_simp_ring

/-! ### Problems 6.3 and 6.4 -/

/-- The coordinate `ξ = (e^{m̃x̃} − 1)/(e^{m̃} − 1)` of Problem 6.3. -/
noncomputable def xiCoord (m x : ℝ) : ℝ := (Real.exp (m * x) - 1) / (Real.exp m - 1)

theorem hasDerivAt_xiCoord (m x : ℝ) :
    HasDerivAt (xiCoord m) (m * Real.exp (m * x) / (Real.exp m - 1)) x :=
  ((hasDerivAt_exp_mul m x).sub_const 1).div_const (Real.exp m - 1)

theorem xiDen_ne_zero {m : ℝ} (hm : m ≠ 0) : Real.exp m - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h => hm ((Real.exp_eq_one_iff m).mp h)

theorem xiCoord_zero (m : ℝ) : xiCoord m 0 = 0 := by simp [xiCoord]

theorem xiCoord_one {m : ℝ} (hm : m ≠ 0) : xiCoord m 1 = 1 := by
  unfold xiCoord
  rw [mul_one, div_self (xiDen_ne_zero hm)]

/-- The inverse map used in Problem 6.6: `x̃ = ln(1 + (e^{m̃} − 1)ξ)/m̃`. -/
theorem xiCoord_inv {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    Real.log (1 + (Real.exp m - 1) * xiCoord m x) / m = x := by
  have hE := xiDen_ne_zero hm
  have e : 1 + (Real.exp m - 1) * ((Real.exp (m * x) - 1) / (Real.exp m - 1)) = Real.exp (m * x) := by
    field_simp_ring
  unfold xiCoord
  rw [e, Real.log_exp]
  field_simp_ring

/-- Problem 6.3, Eqs. (6.S.3.1)–(6.S.3.2): `β = b₀ + (b₁ − b₀)ξ(x̃)` solves the convective equation
`m̃ dβ/dx̃ − d²β/dx̃² = 0` (it is linear in `ξ`, so `d²β/dξ² = 0`), and takes the wall values
`b₀`, `b₁`. Hence all the chambered-flame results hold with `x̃` replaced by `ξ`. -/
theorem p3_xi_solves {m : ℝ} (hm : m ≠ 0) (b0 b1 x : ℝ) :
    HasDerivAt (fun x => b0 + (b1 - b0) * xiCoord m x)
        ((b1 - b0) * (m * Real.exp (m * x) / (Real.exp m - 1))) x ∧
      HasDerivAt (fun x => (b1 - b0) * (m * Real.exp (m * x) / (Real.exp m - 1)))
        (m * ((b1 - b0) * (m * Real.exp (m * x) / (Real.exp m - 1)))) x ∧
      b0 + (b1 - b0) * xiCoord m 0 = b0 ∧ b0 + (b1 - b0) * xiCoord m 1 = b1 := by
  refine ⟨((hasDerivAt_xiCoord m x).const_mul (b1 - b0)).const_add b0, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_exp_mul m x).const_mul m).div_const (Real.exp m - 1)).const_mul
      (b1 - b0) |>.congr_deriv (by ring)
  · rw [xiCoord_zero]; ring
  · rw [xiCoord_one hm]; ring

/-- The constant convective–diffusive flux of a profile linear in `ξ`:
`m̃β − dβ/dx̃ = m̃(b₀ − (b₁ − b₀)/(e^{m̃} − 1))` at every `x̃`. Used in Problems 6.6 and 6.12. -/
theorem xi_flux {m : ℝ} (hm : m ≠ 0) (b0 b1 x : ℝ) :
    m * (b0 + (b1 - b0) * xiCoord m x) - (b1 - b0) * (m * Real.exp (m * x) / (Real.exp m - 1))
      = m * (b0 - (b1 - b0) / (Real.exp m - 1)) := by
  have hE := xiDen_ne_zero hm
  unfold xiCoord
  field_simp_ring

/-- Problem 6.4: with `ξ' = F/C` (`C = ∫_{x₁}^{x₂} F`) and `F' = −(a₂/a₁)F`, the chain rule gives
`d(g∘ξ)/dx = g'(ξ) F/C` and `d/dx[g'(ξ) F/C] = g''(ξ)(F/C)² + g'(ξ)(−(a₂/a₁)F/C)`, and then
`a₁ f'' + a₂ f' = a₁ (F/C)² g''(ξ)`: the first-order term is eliminated. -/
theorem p4_transform {g g' g'' ξ F a1 a2 : ℝ → ℝ} {C x : ℝ} (hC : C ≠ 0) (ha1 : a1 x ≠ 0)
    (hξ : HasDerivAt ξ (F x / C) x)
    (hF : HasDerivAt F (-(a2 x / a1 x) * F x) x)
    (hg : HasDerivAt g (g' (ξ x)) (ξ x))
    (hg' : HasDerivAt g' (g'' (ξ x)) (ξ x)) :
    HasDerivAt (fun y => g (ξ y)) (g' (ξ x) * (F x / C)) x ∧
      HasDerivAt (fun y => g' (ξ y) * (F y / C))
        (g'' (ξ x) * (F x / C) ^ 2 + g' (ξ x) * (-(a2 x / a1 x) * F x / C)) x ∧
      a1 x * (g'' (ξ x) * (F x / C) ^ 2 + g' (ξ x) * (-(a2 x / a1 x) * F x / C))
        + a2 x * (g' (ξ x) * (F x / C)) = a1 x * (F x / C) ^ 2 * g'' (ξ x) := by
  refine ⟨hg.comp x hξ, ?_, by field_simp_ring⟩
  refine ((hg'.comp x hξ).mul (hF.div_const C)).congr_deriv ?_
  (try simp only [Function.comp_apply])
  ring

/-- Problem 6.4: the transformed equation `d²f/dξ² = [(∫F)/F(x)]² a₃/a₁`. -/
theorem p4_transformed_equation {a1 a3 F C g2 : ℝ} (ha1 : a1 ≠ 0) (hF : F ≠ 0) (hC : C ≠ 0)
    (h : a1 * (F / C) ^ 2 * g2 = a3) : g2 = (C / F) ^ 2 * (a3 / a1) := by
  rw [← h]
  field_simp_ring

/-- Problem 6.4 related to Problem 6.3: for `−d²β/dx̃² + m̃ dβ/dx̃ = 0` (`a₁ = −1`, `a₂ = m̃`),
`F = e^{m̃x̃}` satisfies `F' = −(a₂/a₁)F`, and `ξ' = F/C` with `C = (e^{m̃} − 1)/m̃`. -/
theorem p4_relates_p3 {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Real.exp (m * x)) (-(m / -1) * Real.exp (m * x)) x ∧
      HasDerivAt (xiCoord m) (Real.exp (m * x) / ((Real.exp m - 1) / m)) x := by
  have hE := xiDen_ne_zero hm
  constructor
  · exact (hasDerivAt_exp_mul m x).congr_deriv (by ring)
  · exact (hasDerivAt_xiCoord m x).congr_deriv (by field_simp_ring)

/-! ### Problem 6.5 -/

/-- Problem 6.5: with `T̃` having slope `g`, the Soret profile `Ỹ = C₁T̃^{−α} + C₂T̃` has the
constant total flux `dỸ/dx̃ + αỸ d(ln T̃)/dx̃ = (1 + α)C₂g`, so it solves
`d/dx̃ (dỸ/dx̃ + αỸ d ln T̃/dx̃) = 0`. -/
theorem p5_soret_profile {T : ℝ → ℝ} {C1 C2 α g x : ℝ} (hT : HasDerivAt T g x)
    (hTpos : 0 < T x) :
    HasDerivAt (fun y => C1 * T y ^ (-α) + C2 * T y)
        (C1 * (g * (-α) * T x ^ (-α - 1)) + C2 * g) x ∧
      (C1 * (g * (-α) * T x ^ (-α - 1)) + C2 * g) + α * (C1 * T x ^ (-α) + C2 * T x) * (g / T x)
        = (1 + α) * C2 * g := by
  have hT0 : T x ≠ 0 := hTpos.ne'
  constructor
  · exact ((hT.rpow_const (Or.inl hT0)).const_mul C1).add (hT.const_mul C2)
  · rw [Real.rpow_sub_one hT0]
    field_simp_ring

/-- Problem 6.5: the jump relations (6.S.5.2)–(6.S.5.3) are those without Soret diffusion,
because the Soret flux `αỸ d ln T̃/dx̃` vanishes where `Ỹ = 0`. -/
theorem p5_soret_flux_at_sheet (α dY dlnT : ℝ) : dY + α * 0 * dlnT = dY := by ring

/-- Problem 6.5: on the fuel side `Ỹ_F = C₁T̃^{−a} + C₂T̃` with `Ỹ_F = Ỹ_{F,o}` at `T̃_o` and
`Ỹ_F = 0` at `T̃_f`; then `dỸ_F/dT̃` at the sheet satisfies
`(dỸ_F/dT̃)_f (T̃_f^{1+a} − T̃_o^{1+a}) = −(1 + a)Ỹ_{F,o}T̃_o^a`. -/
theorem p5_sheet_slope {C1 C2 a To Tf YFo : ℝ} (ho : 0 < To) (hf : 0 < Tf)
    (h0 : C1 * To ^ (-a) + C2 * To = YFo) (hs : C1 * Tf ^ (-a) + C2 * Tf = 0) :
    (C1 * (-a * Tf ^ (-a - 1)) + C2) * (Tf ^ (1 + a) - To ^ (1 + a)) = -((1 + a) * YFo * To ^ a) := by
  have hu : Tf ^ (-a) * Tf ^ a = 1 := by rw [← Real.rpow_add hf]; simp
  have hp : To ^ (-a) * To ^ a = 1 := by rw [← Real.rpow_add ho]; simp
  have e1 : Tf ^ (-a - 1) = Tf ^ (-a) * Tf⁻¹ := by rw [Real.rpow_sub_one hf.ne', div_eq_mul_inv]
  have e2 : Tf ^ (1 + a) = Tf * Tf ^ a := by rw [Real.rpow_add hf, Real.rpow_one]
  have e3 : To ^ (1 + a) = To * To ^ a := by rw [Real.rpow_add ho, Real.rpow_one]
  have hi : Tf * Tf⁻¹ = 1 := mul_inv_cancel₀ hf.ne'
  rw [e1, e2, e3]
  linear_combination (-(1 + a) * To ^ a) * h0 + (Tf ^ a + a * To * To ^ a * Tf⁻¹) * hs
    + (-a * C1 * Tf * Tf⁻¹ - C1) * hu + (1 + a) * C1 * hp + (-a * C1 - a * To * To ^ a * C2) * hi

/-- Problem 6.5, Eq. (6.S.5.6): with `dỸ_F/dx̃ = D_F dT̃/dx̃` on the fuel side and
`dỸ_O/dx̃ = D_O dT̃/dx̃` on the oxidizer side (`D_F`, `D_O` the sheet slopes of `p5_sheet_slope`),
the jump relations `dỸ_F/dx̃⁻ = dT̃/dx̃⁺ − dT̃/dx̃⁻` and `dỸ_F/dx̃⁻ = −dỸ_O/dx̃⁺` give
`N_F + N_O = 1` where `D_F N_F = D_O N_O = −1`, that is
`(T̃_f^{1+α_F} − T̃_o^{1+α_F})/((1 + α_F)Ỹ_{F,o}T̃_o^{α_F})
  + (T̃_f^{1+α_O} − T̃_ℓ^{1+α_O})/((1 + α_O)Ỹ_{O,ℓ}T̃_ℓ^{α_O}) = 1`. -/
theorem p5_flame_temperature {DF DO gm gp NF NO : ℝ} (hgm : gm ≠ 0) (hDF : DF ≠ 0)
    (hDO : DO ≠ 0) (hjT : DF * gm = gp - gm) (hjY : DF * gm = -(DO * gp))
    (hNF : DF * NF = -1) (hNO : DO * NO = -1) : NF + NO = 1 := by
  have h1 : gm * (DO * (1 + DF) + DF) = 0 := by linear_combination hjY + DO * hjT
  have h2 := (mul_eq_zero.mp h1).resolve_left hgm
  have eF : NF = -1 / DF := by rw [eq_div_iff hDF]; linear_combination hNF
  have eO : NO = -1 / DO := by rw [eq_div_iff hDO]; linear_combination hNO
  rw [eF, eO, div_add_div _ _ hDF hDO, div_eq_one_iff_eq (mul_ne_zero hDF hDO)]
  linear_combination -h2

/-- Problem 6.5: the first-order Soret correction. With `N(α) = (T̃_f^{1+α} − T̃_o^{1+α})/((1 + α)T̃_o^α)`,
`N(0) = T̃_f − T̃_o` and `N'(0) = T̃_f ln(T̃_f/T̃_o) − (T̃_f − T̃_o) = T̃_o[x ln x − (x − 1)]` with
`x = T̃_f/T̃_o`. -/
theorem p5_first_order {To Tf : ℝ} (ho : 0 < To) (hf : 0 < Tf) :
    HasDerivAt (fun α : ℝ => (Tf ^ (1 + α) - To ^ (1 + α)) / ((1 + α) * To ^ α))
      (Tf * Real.log (Tf / To) - (Tf - To)) 0 := by
  have e : (fun α : ℝ => (Tf ^ (1 + α) - To ^ (1 + α)) / ((1 + α) * To ^ α)) =
      fun α => (Real.exp (Real.log Tf * (1 + α)) - Real.exp (Real.log To * (1 + α))) /
        ((1 + α) * Real.exp (Real.log To * α)) := by
    funext α
    rw [Real.rpow_def_of_pos hf, Real.rpow_def_of_pos ho, Real.rpow_def_of_pos ho]
  rw [e]
  have hN := ((((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul (Real.log Tf)).exp).sub
    ((((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul (Real.log To)).exp)
  have hD := ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul
    (((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log To)).exp)
  have hD0 : (1 + (0 : ℝ)) * Real.exp (Real.log To * 0) ≠ 0 := by simp
  refine (hN.div hD hD0).congr_deriv ?_
  simp only [add_zero, mul_one, mul_zero, Real.exp_zero, one_mul, one_pow, div_one,
    Real.exp_log hf, Real.exp_log ho]
  rw [Real.log_div hf.ne' ho.ne']
  ring

/-- Problem 6.5: `x ln x − (x − 1) > 0` for `x > 1`, so the first-order correction has the sign
of `α_{T,F}`: negative for hydrogen (higher `T̃_f`), positive for heptane (lower `T̃_f`). -/
theorem p5_xlogx {x : ℝ} (hx : 1 < x) : 0 < x * Real.log x - (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hlt : 1 / x < 1 := by
    have := one_div_lt_one_div_of_lt one_pos hx
    rwa [div_one] at this
  have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 / x) hlt.ne
  rw [one_div, Real.log_inv] at h
  have h2 := mul_lt_mul_of_pos_left h hx0
  rw [mul_neg, mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at h2
  linarith

/-! ### Problem 6.6 -/

/-- Problem 6.6, Eqs. (6.S.6.1)–(6.S.6.2): with `a = Y_{F₂,o}/W_{F₂}`, `b = Y_{F,o}/W_F`,
`c = Y_{O₂,ℓ}/W_{O₂}`, the coupling functions `Y_{O₂}/W_{O₂} + Y_O/W_O − Y_{F₂}/W_{F₂} = −a + (a + c)ξ`
and `Y_{F₂}/W_{F₂} + Y_F/W_F − Y_{O₂}/W_{O₂} = (a + b) − (a + b + c)ξ` vanish at the two sheets:
`ξ_{f,1} = φ₁*/(1 + φ₁*)` and `ξ_{f,2} = (φ₁* + φ₂*)/(1 + φ₁* + φ₂*)` with `φ₁* = a/c`, `φ₂* = b/c`,
and the F₂ + O sheet lies on the fuel side of the F + O₂ sheet. -/
theorem p6_sheet_locations {a b c ξ1 ξ2 : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (h1 : -a + (a + c) * ξ1 = 0) (h2 : (a + b) - (a + b + c) * ξ2 = 0) :
    ξ1 = (a / c) / (1 + a / c) ∧ ξ2 = (a / c + b / c) / (1 + a / c + b / c) ∧ ξ1 ≤ ξ2 := by
  have hc0 : c ≠ 0 := hc.ne'
  have hac : 0 < a + c := by positivity
  have habc : 0 < a + b + c := by positivity
  have e1 : ξ1 = a / (a + c) := by rw [eq_div_iff hac.ne']; linear_combination h1
  have e2 : ξ2 = (a + b) / (a + b + c) := by rw [eq_div_iff habc.ne']; linear_combination -h2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_eq_div_iff hac.ne' (by positivity)]
    linear_combination (-a) * mul_inv_cancel₀ hc0
  · rw [e2, div_eq_div_iff habc.ne' (by positivity)]
    linear_combination (-(a + b)) * mul_inv_cancel₀ hc0
  · rw [e1, e2, div_le_div_iff₀ hac habc]
    nlinarith [mul_nonneg hb hc.le]

/-- Problem 6.6: the sheet temperatures from `c_pT + Q₁Y_{F₂}/W_{F₂} + Q₂Y_{O₂}/W_{O₂}`, linear in `ξ`
(`Q₁`, `Q₂` the heats released per mole, positive for exothermic steps; the manual's coupling
function `c_pT − Q₁Y_{F₂}/W_{F₂} − Q₂Y_{O₂}/W_{O₂}` uses heats of reaction of the opposite sign,
Eq. (1.4.3)): `T_{f,1} = T_o + (T_ℓ − T_o + (Q₁ + Q₂)c/c_p)ξ_{f,1}` and
`T_{f,2} = T_o + (T_ℓ − T_o)ξ_{f,2} + (Q₁ac + Q₂c(a + b))/(c_p(a + b + c))`. -/
theorem p6_sheet_temperatures {cp To Tl Q1 Q2 a b c ξ1 ξ2 Tf1 Tf2 : ℝ} (hcp : cp ≠ 0)
    (habc : 0 < a + b + c)
    (hξ1 : ξ1 * (a + c) = a) (hξ2 : ξ2 * (a + b + c) = a + b)
    (hT1 : cp * Tf1 = (cp * To + Q1 * a) + (cp * (Tl - To) + Q2 * c - Q1 * a) * ξ1)
    (hT2 : cp * Tf2 = (cp * To + Q1 * a) + (cp * (Tl - To) + Q2 * c - Q1 * a) * ξ2) :
    Tf1 = To + (Tl - To + (Q1 + Q2) / cp * c) * ξ1 ∧
      Tf2 = To + (Tl - To) * ξ2 + (Q1 * a * c + Q2 * c * (a + b)) / (cp * (a + b + c)) := by
  have hS : a + b + c ≠ 0 := habc.ne'
  constructor
  · apply mul_left_cancel₀ hcp
    have e : cp * (To + (Tl - To + (Q1 + Q2) / cp * c) * ξ1)
        = cp * To + cp * (Tl - To) * ξ1 + (Q1 + Q2) * c * ξ1 := by field_simp_ring
    rw [e]
    linear_combination hT1 - Q1 * hξ1
  · apply mul_left_cancel₀ hcp
    have e : cp * (To + (Tl - To) * ξ2 + (Q1 * a * c + Q2 * c * (a + b)) / (cp * (a + b + c)))
        = cp * To + cp * (Tl - To) * ξ2 + (Q1 * a * c + Q2 * c * (a + b)) / (a + b + c) := by
      field_simp_ring
    have e3 : (Q1 * a * c + Q2 * c * (a + b)) / (a + b + c) = Q1 * a * (1 - ξ2) + Q2 * c * ξ2 := by
      rw [div_eq_iff hS]
      linear_combination (Q1 * a - Q2 * c) * hξ2
    rw [e, e3]
    linear_combination hT2

/-- Problem 6.6: the F₂ burning rate. On the fuel side `Y_{F₂}/W_{F₂} = a − (a + c)ξ`, so by
`xi_flux` the nondimensional flux is `m̃(a + (a + c)/(e^{m̃} − 1)) = m̃a[1 + (1 + 1/φ₁*)/(e^{m̃} − 1)]`. -/
theorem p6_burning_rate {m a c : ℝ} (hm : m ≠ 0) (ha : 0 < a) (hc : 0 < c) :
    m * (a - (-c - a) / (Real.exp m - 1)) = m * a * (1 + (1 + 1 / (a / c)) / (Real.exp m - 1)) := by
  have hE := xiDen_ne_zero hm
  have ha0 : a ≠ 0 := ha.ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp_ring

/-! ### Problem 6.7 -/

/-- Problem 6.7(a): with `Le_O = Le_F = Le`, the equation for `β_{F,O} = Ỹ_F − Ỹ_O`,
`Pe ∂β/∂ỹ − (1/Le)(∂²β/∂x̃² + ∂²β/∂ỹ²) = 0`, is Eq. (6.2.4) with `Pe' = Le·Pe`. -/
theorem p7_lewis_scaling {Pe Le βy βxx βyy : ℝ} (hLe : Le ≠ 0) :
    Pe * βy - (βxx + βyy) / Le = (1 / Le) * ((Le * Pe) * βy - (βxx + βyy)) := by
  field_simp_ring

/-- Problem 6.7(b), `Pe → ∞`: `Pe · (Pe − √(Pe² + 4k²))/2 → −k²`, so the decay exponent of the
`n`-th mode (`k = nπ`) is `≈ −n²π²/Pe` and the flame height grows linearly with `Pe`. -/
theorem p7_high_Pe (k : ℝ) :
    Tendsto (fun Pe : ℝ => Pe * ((Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2)) atTop
      (𝓝 (-k ^ 2)) := by
  have key : ∀ Pe : ℝ, 0 < Pe → Pe * ((Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) =
      -(2 * k ^ 2) / (1 + Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2)) := by
    intro Pe hPe
    have hPe0 : Pe ≠ 0 := hPe.ne'
    have ht0 : 0 ≤ Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) := Real.sqrt_nonneg _
    have ht2 : Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) ^ 2 = 1 + 4 * k ^ 2 * Pe⁻¹ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hs : Pe * Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) = Real.sqrt (Pe ^ 2 + 4 * k ^ 2) := by
      refine LawCP.eq_sqrt_of_sq_eq ?_ ?_
      · positivity
      · rw [mul_pow, ht2]
        field_simp_ring
    rw [← hs]
    have h1t : 1 + Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) ≠ 0 := by positivity
    rw [eq_div_iff h1t]
    have e : Pe ^ 2 * Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) ^ 2 = Pe ^ 2 + 4 * k ^ 2 := by
      rw [ht2]
      field_simp_ring
    linear_combination (-1 / 2 : ℝ) * e
  have hu : Tendsto (fun Pe : ℝ => 1 + 4 * k ^ 2 * Pe⁻¹ ^ 2) atTop
      (𝓝 (1 + 4 * k ^ 2 * (0 : ℝ) ^ 2)) :=
    ((tendsto_inv_atTop_zero.pow 2).const_mul (4 * k ^ 2)).const_add 1
  have hsq : Tendsto (fun Pe : ℝ => Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2)) atTop
      (𝓝 (Real.sqrt (1 + 4 * k ^ 2 * (0 : ℝ) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp hu
  have hv1 : 1 + Real.sqrt (1 + 4 * k ^ 2 * (0 : ℝ) ^ 2) = 2 := by
    rw [show (1 : ℝ) + 4 * k ^ 2 * (0 : ℝ) ^ 2 = 1 by ring, Real.sqrt_one]
    norm_num
  have hden : Tendsto (fun Pe : ℝ => 1 + Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2)) atTop (𝓝 2) := by
    have h := hsq.const_add 1
    rwa [hv1] at h
  have hlim : Tendsto (fun Pe : ℝ => -(2 * k ^ 2) * (1 + Real.sqrt (1 + 4 * k ^ 2 * Pe⁻¹ ^ 2))⁻¹)
      atTop (𝓝 (-(2 * k ^ 2) * (2 : ℝ)⁻¹)) := (hden.inv₀ two_ne_zero).const_mul _
  rw [show -(2 * k ^ 2) * (2 : ℝ)⁻¹ = -k ^ 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Pe hPe
  rw [key Pe hPe, div_eq_mul_inv]

/-- Problem 6.7(b), `Pe → 0`: the decay exponent `(Pe − √(Pe² + 4k²))/2 → −k` (`k ≥ 0`), which is
independent of `Pe`, so the flame height tends to a constant. -/
theorem p7_low_Pe {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun Pe : ℝ => (Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) (𝓝 0) (𝓝 (-k)) := by
  have hc : Continuous (fun Pe : ℝ => (Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) :=
    (continuous_id.sub (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))).div_const 2
  have h : Tendsto (fun Pe : ℝ => (Pe - Real.sqrt (Pe ^ 2 + 4 * k ^ 2)) / 2) (𝓝 0)
      (𝓝 (((0 : ℝ) - Real.sqrt ((0 : ℝ) ^ 2 + 4 * k ^ 2)) / 2)) := hc.tendsto 0
  have hv : ((0 : ℝ) - Real.sqrt ((0 : ℝ) ^ 2 + 4 * k ^ 2)) / 2 = -k := by
    rw [← LawCP.eq_sqrt_of_sq_eq (by positivity : (0 : ℝ) ≤ 2 * k)
      (by ring : (2 * k) ^ 2 = (0 : ℝ) ^ 2 + 4 * k ^ 2)]
    ring
  rwa [hv] at h

/-! ### Problem 6.8 -/

/-- Problem 6.8: with the porous-plate condition `β − (1/Pe)∂β/∂ỹ = β_{−∞}` at `ỹ = 0`, the `n`-th
coefficient satisfies `(1 − λₙ/Pe) cₙ = 2Ỹ_{F,−∞} sin(nπx̃_in)/(nπ)`; since
`1 − λₙ/Pe = (Pe + √(Pe² + 4n²π²))/(2Pe)`, `cₙ = 2Pe Yₙ/(Pe + √(Pe² + 4n²π²))` where `Yₙ` is the
projection, i.e. `cₙ = 4Pe Ỹ_{F,−∞} sin(nπx̃_in)/(nπ(Pe + √(Pe² + 4n²π²)))`. -/
theorem p8_robin_coefficient {Pe s Yn cn : ℝ} (hPe : 0 < Pe) (hs : 0 ≤ s)
    (h : (1 - ((Pe - s) / 2) / Pe) * cn = Yn) : cn = 2 * Pe * Yn / (Pe + s) := by
  have hPe0 : Pe ≠ 0 := hPe.ne'
  have hps : 0 < Pe + s := by linarith
  have e : 1 - ((Pe - s) / 2) / Pe = (Pe + s) / (2 * Pe) := by field_simp_ring
  rw [e] at h
  have h' : (Pe + s) * cn = 2 * Pe * Yn := by
    calc (Pe + s) * cn = 2 * Pe * ((Pe + s) / (2 * Pe) * cn) := by field_simp_ring
      _ = 2 * Pe * Yn := by rw [h]
  rw [eq_div_iff hps.ne']
  linear_combination h'

/-! ### Problems 6.10 and 6.11 -/

/-- Problem 6.10: for Le = 1 the vapor fraction and temperature obey the same linear equation, so
`Y₁ = C₁ + C₂T` solves it in any geometry (the operator `L` annihilates constants by continuity). -/
theorem p10_affine_solution {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E)
    (one T : E) (hone : L one = 0) (hT : L T = 0) (C1 C2 : ℝ) : L (C1 • one + C2 • T) = 0 := by
  simp [hone, hT]

/-- Problem 6.10: with `Y₁ = C₁ + C₂T`, the surface conditions `λ ∂T/∂n = f q_v` and
`fY_{1,o} − ρD ∂Y₁/∂n = f` (`ρD = λ/c_p`) give `(Y_{1,o} − Y_{1,ℓ})/(1 − Y_{1,o}) = c_p(T_ℓ − T_o)/q_v`,
whatever the geometry: only the normal derivatives at the surface enter. -/
theorem p10_geometry_independent {Y1o Y1l To Tl f qv cp lam C2 gT : ℝ} (hf : f ≠ 0)
    (hqv : 0 < qv) (hcp : 0 < cp) (hY : Y1o ≠ 1)
    (hlin : Y1l - Y1o = C2 * (Tl - To)) (hheat : lam * gT = f * qv)
    (hspec : f * Y1o - lam / cp * (C2 * gT) = f) :
    (Y1o - Y1l) / (1 - Y1o) = cp * (Tl - To) / qv := by
  have hcp0 : cp ≠ 0 := hcp.ne'
  have hr : lam / cp * cp = lam := by field_simp
  have h1 : f * (cp * Y1o - C2 * qv - cp) = 0 := by
    linear_combination cp * hspec + C2 * hheat + C2 * gT * hr
  have h2 := (mul_eq_zero.mp h1).resolve_left hf
  have h1Y : 1 - Y1o ≠ 0 := sub_ne_zero.mpr (Ne.symm hY)
  rw [div_eq_div_iff h1Y hqv.ne']
  linear_combination (Tl - To) * h2 - qv * hlin

/-- Problem 6.11, Eq. (6.S.11.1): for burning, `Ỹ_F = C₁ + C₂T` between the surface (`Ỹ_{F,o}`, `T_o`)
and the sheet (`0`, `T_f`); the surface conditions give `Y_{F,o}/(1 − Y_{F,o}) = c_p(T_f − T_o)/q_v`. -/
theorem p11_surface {YFo To Tf f qv cp lam C1 C2 gT : ℝ} (hf : f ≠ 0) (hqv : 0 < qv)
    (hcp : 0 < cp) (hY : YFo ≠ 1)
    (h0 : C1 + C2 * To = YFo) (hsheet : C1 + C2 * Tf = 0)
    (hheat : lam * gT = f * qv) (hspec : f * YFo - lam / cp * (C2 * gT) = f) :
    YFo / (1 - YFo) = cp * (Tf - To) / qv := by
  have hcp0 : cp ≠ 0 := hcp.ne'
  have hr : lam / cp * cp = lam := by field_simp
  have h1 : f * (cp * YFo - C2 * qv - cp) = 0 := by
    linear_combination cp * hspec + C2 * hheat + C2 * gT * hr
  have h2 := (mul_eq_zero.mp h1).resolve_left hf
  have h1Y : 1 - YFo ≠ 0 := sub_ne_zero.mpr (Ne.symm hY)
  rw [div_eq_div_iff h1Y hqv.ne']
  linear_combination (Tf - To) * h2 - qv * h0 + qv * hsheet

/-- Problem 6.11, Eqs. (6.S.11.2)–(6.S.11.4): with (6.S.11.1) and the jump relation
`(T_f − T_o)/Y_{F,o} + (T_f − T_ℓ)/Ỹ_{O,ℓ} = q_c/c_p` (`Ỹ_{O,ℓ} = Y_{O,ℓ}/σ_O`), the flame temperature
is (6.S.11.3) and `B_{h,c} = [c_p(T_ℓ − T_o) + Ỹ_{O,ℓ}q_c]/q_v` equals
`B_{m,c} = (Y_{F,o} + Ỹ_{O,ℓ})/(1 − Y_{F,o})` (6.S.11.4). -/
theorem p11_transfer_numbers {Y w qc qv cp To Tl Tf : ℝ} (hY : 0 < Y) (hY1 : Y < 1)
    (hw : 0 < w) (hqv : 0 < qv) (hcp : 0 < cp)
    (h1 : Y / (1 - Y) = cp * (Tf - To) / qv)
    (h2 : (Tf - To) / Y + (Tf - Tl) / w = qc / cp) :
    Tf = (qc / cp + To / Y + Tl / w) / (1 / Y + 1 / w) ∧
      (cp * (Tl - To) + w * qc) / qv = (Y + w) / (1 - Y) := by
  have h1Y : 1 - Y ≠ 0 := by linarith
  have hY0 : Y ≠ 0 := hY.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hcp0 : cp ≠ 0 := hcp.ne'
  constructor
  · have hden : 1 / Y + 1 / w ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linear_combination h2
  · have h1' : Y * qv = cp * (Tf - To) * (1 - Y) := by
      rw [div_eq_div_iff h1Y hqv.ne'] at h1
      exact h1
    have h2' : cp * (Tf - To) * w + cp * (Tf - Tl) * Y = qc * Y * w := by
      calc cp * (Tf - To) * w + cp * (Tf - Tl) * Y
          = cp * Y * w * ((Tf - To) / Y + (Tf - Tl) / w) := by field_simp_ring
        _ = cp * Y * w * (qc / cp) := by rw [h2]
        _ = qc * Y * w := by field_simp_ring
    have hYG : Y * ((cp * (Tl - To) + w * qc) * (1 - Y) - (Y + w) * qv) = 0 := by
      linear_combination -(1 - Y) * h2' - (w + Y) * h1'
    have hG := (mul_eq_zero.mp hYG).resolve_left hY0
    rw [div_eq_div_iff hqv.ne' h1Y]
    linear_combination hG

/-! ### Problem 6.12 -/

/-- Problem 6.12, Eq. (6.S.12.5): the air is stagnant (zero net flux), so with `E = e^{f̃}`,
`E = Y_{air,ℓ}/Y_{air,o} = (1 − Y_{A,ℓ} − Y_{W,ℓ})/(1 − Y_{A,o})`, and the alcohol and water fluxes
(6.S.12.3)–(6.S.12.4) add up to the total, `f̃_A + f̃_W = f̃`. -/
theorem p12_fluxes {fm E YAo YAl YWl : ℝ} (hE : E - 1 ≠ 0) (hYA : YAo < 1) (hfm : fm ≠ 0)
    (hair : fm * ((1 - YAo) - ((1 - YAl - YWl) - (1 - YAo)) / (E - 1)) = 0) :
    E = (1 - YAl - YWl) / (1 - YAo) ∧
      fm * (YAo - (YAl - YAo) / (E - 1)) + fm * (0 - (YWl - 0) / (E - 1)) = fm := by
  have h1 : 1 - YAo ≠ 0 := by linarith
  have h := (mul_eq_zero.mp hair).resolve_left hfm
  have hE' : E * (1 - YAo) = 1 - YAl - YWl := by
    have : (1 - YAo) * (E - 1) - ((1 - YAl - YWl) - (1 - YAo)) = 0 := by
      calc (1 - YAo) * (E - 1) - ((1 - YAl - YWl) - (1 - YAo))
          = (E - 1) * ((1 - YAo) - ((1 - YAl - YWl) - (1 - YAo)) / (E - 1)) := by field_simp_ring
        _ = 0 := by rw [h, mul_zero]
    linear_combination this
  refine ⟨by rw [eq_div_iff h1]; exact hE', ?_⟩
  have key : YAo - (YAl - YAo) / (E - 1) + (0 - (YWl - 0) / (E - 1)) = 1 := by
    calc YAo - (YAl - YAo) / (E - 1) + (0 - (YWl - 0) / (E - 1))
        = (YAo * (E - 1) - (YAl - YAo) - YWl) / (E - 1) := by field_simp_ring
      _ = 1 := by
          rw [div_eq_one_iff_eq hE]
          linear_combination -hE'
  calc fm * (YAo - (YAl - YAo) / (E - 1)) + fm * (0 - (YWl - 0) / (E - 1))
      = fm * (YAo - (YAl - YAo) / (E - 1) + (0 - (YWl - 0) / (E - 1))) := by ring
    _ = fm := by rw [key, mul_one]

/-- Problem 6.12: `f̃ = ln(1 + (Y_{A,o} − Y_{A,ℓ} − Y_{W,ℓ})/(1 − Y_{A,o}))`; `f̃ > 0` exactly when the alcohol
concentration drop exceeds the ambient water concentration, `Y_{A,o} − Y_{A,ℓ} > Y_{W,ℓ}`. -/
theorem p12_rate_sign {fm YAo YAl YWl : ℝ} (hYA : YAo < 1)
    (hf : Real.exp fm = (1 - YAl - YWl) / (1 - YAo)) (hpos : 0 < 1 - YAl - YWl) :
    fm = Real.log (1 + (YAo - YAl - YWl) / (1 - YAo)) ∧
      (YWl < YAo - YAl → 0 < fm) ∧ (YAo - YAl < YWl → fm < 0) := by
  have h1 : 0 < 1 - YAo := by linarith
  have e : 1 + (YAo - YAl - YWl) / (1 - YAo) = (1 - YAl - YWl) / (1 - YAo) := by
    have : 1 - YAo ≠ 0 := h1.ne'
    field_simp_ring
  have hfm : fm = Real.log ((1 - YAl - YWl) / (1 - YAo)) := by rw [← hf, Real.log_exp]
  refine ⟨by rw [e]; exact hfm, fun h => ?_, fun h => ?_⟩
  · rw [hfm]
    apply Real.log_pos
    rw [one_lt_div h1]
    linarith
  · rw [hfm]
    apply Real.log_neg (div_pos hpos h1)
    rw [div_lt_one h1]
    linarith

/-- Problem 6.12, Eq. (6.S.12.8): the surface energy balance
`c_p(T_ℓ − T_o)/(E − 1) = q_A f̃_A/f̃ + q_W f̃_W/f̃` gives
`E = 1 + [q_W Y_{W,ℓ} + c_p(T_ℓ − T_o) − q_A(Y_{A,o} − Y_{A,ℓ})]/(q_A Y_{A,o})`. -/
theorem p12_energy {E cp Tl To qA qW YAo YAl YWl : ℝ} (hE : E - 1 ≠ 0) (hqA : 0 < qA)
    (hYA : 0 < YAo)
    (h : cp * (Tl - To) / (E - 1) =
      qA * (YAo - (YAl - YAo) / (E - 1)) + qW * (0 - (YWl - 0) / (E - 1))) :
    E = 1 + (qW * YWl + cp * (Tl - To) - qA * (YAo - YAl)) / (qA * YAo) := by
  have hq : qA * YAo ≠ 0 := by positivity
  have h' : cp * (Tl - To) = qA * (YAo * (E - 1) - (YAl - YAo)) - qW * YWl := by
    calc cp * (Tl - To) = (E - 1) * (cp * (Tl - To) / (E - 1)) := by field_simp_ring
      _ = (E - 1) * (qA * (YAo - (YAl - YAo) / (E - 1)) + qW * (0 - (YWl - 0) / (E - 1))) := by
          rw [h]
      _ = qA * (YAo * (E - 1) - (YAl - YAo)) - qW * YWl := by field_simp_ring
  have h2 : E - 1 = (qW * YWl + cp * (Tl - To) - qA * (YAo - YAl)) / (qA * YAo) := by
    rw [eq_div_iff hq]
    linear_combination -h'
  linarith

/-! ### Problem 6.13 -/

/-- Problem 6.13(a): `m_v = 4π(λ/c_p)r_s ln(1 + B_{h,v})` with `B_{h,v} = c_pΔT/q_v` lies between
`4πλr_sΔT/(q_v + c_pΔT)` and `4πλr_sΔT/q_v`; for slow vaporization (`c_pΔT ≪ q_v`) both bounds tend to
the `c_p`-independent value `4πλr_sΔT/q_v`. -/
theorem p13_slow_vaporization {lam cp rs dT qv : ℝ} (hlam : 0 < lam) (hcp : 0 < cp)
    (hrs : 0 < rs) (hdT : 0 ≤ dT) (hqv : 0 < qv) :
    4 * π * lam * rs * dT / (qv + cp * dT) ≤ 4 * π * (lam / cp) * rs * Real.log (1 + cp * dT / qv) ∧
      4 * π * (lam / cp) * rs * Real.log (1 + cp * dT / qv) ≤ 4 * π * lam * rs * dT / qv := by
  have hB : -1 < cp * dT / qv := by
    have : 0 ≤ cp * dT / qv := by positivity
    linarith
  obtain ⟨hlo, hhi⟩ := log_one_add_bounds hB
  have hk : 0 ≤ 4 * π * (lam / cp) * rs := by positivity
  have hcp0 : cp ≠ 0 := hcp.ne'
  have hqv0 : qv ≠ 0 := hqv.ne'
  have hd : qv + cp * dT ≠ 0 := by positivity
  constructor
  · calc 4 * π * lam * rs * dT / (qv + cp * dT)
        = 4 * π * (lam / cp) * rs * (cp * dT / qv / (1 + cp * dT / qv)) := by field_simp_ring
      _ ≤ 4 * π * (lam / cp) * rs * Real.log (1 + cp * dT / qv) := mul_le_mul_of_nonneg_left hlo hk
  · calc 4 * π * (lam / cp) * rs * Real.log (1 + cp * dT / qv)
        ≤ 4 * π * (lam / cp) * rs * (cp * dT / qv) := mul_le_mul_of_nonneg_left hhi hk
      _ = 4 * π * lam * rs * dT / qv := by field_simp_ring

/-- Problem 6.13(b): equating the linearized rates `4π(ρD)r_s B_{m,v} = 4π(λ/c_p)r_s B_{h,v}` gives
`B_{m,v} = Le·B_{h,v}` with `Le = λ/(c_pρD)`; so `Le` enters only through `Le·c_p`, and
`Le·c_p = λ/(ρD)` does not involve `c_p` at all. -/
theorem p13_lewis {ρD lam cp rs Bm Bh : ℝ} (hρD : 0 < ρD) (hcp : 0 < cp) (hrs : 0 < rs)
    (h : 4 * π * ρD * rs * Bm = 4 * π * (lam / cp) * rs * Bh) :
    Bm = lam / (cp * ρD) * Bh ∧ lam / (cp * ρD) * cp = lam / ρD := by
  have hρ0 : ρD ≠ 0 := hρD.ne'
  have hcp0 : cp ≠ 0 := hcp.ne'
  have hk : 4 * π * rs * ρD ≠ 0 := by positivity
  constructor
  · apply mul_left_cancel₀ hk
    have e : 4 * π * rs * ρD * (lam / (cp * ρD) * Bh) = 4 * π * (lam / cp) * rs * Bh := by
      field_simp_ring
    rw [e, ← h]
    ring
  · field_simp_ring

/-! ### Problems 6.14 and 6.15 -/

/-- Problem 6.14: the vapor mass fraction from the mole fraction, `Y = 18X/(18X + 29(1 − X)) =
18X/(29 − 11X)`, and the heat transfer numbers `B_{h,v} = 0.3(372 − 305.8)/540 = 331/9000 ≈ 0.0368` at
1 [atm] and `0.3(372 − 330)/540 = 7/300 ≈ 0.0233` at 5 [atm]. -/
theorem p14_numbers (X : ℝ) :
    18 * X / (18 * X + 29 * (1 - X)) = 18 * X / (29 - 11 * X) ∧
      (3 / 10 : ℝ) * (372 - 3058 / 10) / 540 = 331 / 9000 ∧
      (3 / 10 : ℝ) * (372 - 330) / 540 = 7 / 300 := by
  refine ⟨by rw [show 18 * X + 29 * (1 - X) = 29 - 11 * X by ring], by norm_num, by norm_num⟩

/-- Problem 6.14: the boiling point at pressure `p` (in [atm]) follows from Eq. (6.3.20) with
`X = 1`: `1/T_b(p) = 1/T_{b,n} − (R°/Q_v) ln p` (`LawCP.Equilibrium.inv_boiling_temperature`). For
water at 5 [atm] (`T_{b,n} = 373` [K], `Q_v = 540·18` [cal/mol], `R° = 1.987`) this is 425.2 [K];
the value is checked numerically in `scripts/check_ch06.py`. -/
theorem p14_boiling {p Qv R Tbn T : ℝ} (hQ : Qv ≠ 0) (hR : R ≠ 0)
    (h : p = LawCP.Equilibrium.vaporPressure 1 Qv R Tbn T) :
    T⁻¹ = Tbn⁻¹ - (R / Qv) * Real.log p :=
  LawCP.Equilibrium.inv_boiling_temperature hQ hR h

/-- Problem 6.15: `B_{h,v} = 0.3(1500 − 370)/70 = 339/70 ≈ 4.843`, and the time from the start of the
intake stroke to the end of the compression stroke at 1000 [rpm] is two strokes, one revolution,
`60/1000 = 0.06` [s] (the solution manual uses half of this; see the corrigendum in the README). -/
theorem p15_numbers :
    (3 / 10 : ℝ) * (1500 - 370) / 70 = 339 / 70 ∧ (2 : ℝ) * ((1 / 2) * (60 / 1000)) = 6 / 100 := by
  norm_num

/-- Problem 6.15: the initial radius that just vaporizes in time `τ` is `r_{s,o} = √(K_v τ)`. -/
theorem p15_radius {K τ : ℝ} (hK : 0 ≤ K) (hτ : 0 ≤ τ) :
    Real.sqrt (K * τ) ^ 2 - K * τ = 0 := by
  rw [Real.sq_sqrt (mul_nonneg hK hτ), sub_self]

/-! ### Problems 6.16–6.18 -/

/-- Problem 6.16: with `T̂ = T̃ − (T̃_s − q̃_v)` and `β̂_i = T̂ + Ỹ_i`, the surface conditions
`dT̃/dr̃ = m̃q̃_v`, `m̃Ỹ_{F,s} − dỸ_F/dr̃ = m̃`, `m̃Ỹ_{O,s} − dỸ_O/dr̃ = 0` become
`dβ̂_F/dr̃ = m̃(β̂_{F,s} − 1)` and `dβ̂_O/dr̃ = m̃β̂_{O,s}`, with `β̂_{F,s} = q̃_v + Ỹ_{F,s}`,
`β̂_{O,s} = q̃_v + Ỹ_{O,s}`; `T̃_s` and `q̃_v` no longer appear separately. -/
theorem p16_scaled_conditions {m qv YFs YOs dT dYF dYO Ts : ℝ} (hT : dT = m * qv)
    (hF : m * YFs - dYF = m) (hO : m * YOs - dYO = 0) :
    dT + dYF = m * ((Ts - (Ts - qv) + YFs) - 1) ∧ dT + dYO = m * (Ts - (Ts - qv) + YOs) := by
  constructor
  · linear_combination hT - hF
  · linear_combination hT - hO

/-- Problem 6.17: fuel vapor in the ambience. `β_{F,O} = Ỹ_F − Ỹ_O = 1 + (β_{F,O,∞} − 1)e^{−m̃/r̃}` solves
`r̃² dβ/dr̃ = m̃(β − 1)`; the oxidizer coupling function, and hence the burning rate
`m̃_c = ln(1 + B_{h,c})`, are unchanged (`LawCP.Nonpremixed.droplet_burning_rate`). -/
theorem p17_profile (m Binf : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => 1 + (Binf - 1) * Real.exp (-m / r))
        ((Binf - 1) * (m / r ^ 2 * Real.exp (-m / r))) r ∧
      r ^ 2 * ((Binf - 1) * (m / r ^ 2 * Real.exp (-m / r)))
        = m * ((1 + (Binf - 1) * Real.exp (-m / r)) - 1) := by
  refine ⟨((hasDerivAt_exp_neg_div m hr).const_mul (Binf - 1)).const_add 1, ?_⟩
  field_simp_ring

/-- Problem 6.17: at the sheet `β_{F,O} = 0`, so `r̃_f = m̃_c/ln(1 + Ỹ_{O,∞} − Ỹ_{F,∞})`: the flame grows
with `Ỹ_{F,∞}` and blows up as the ambience approaches stoichiometry. -/
theorem p17_flame_radius {m rf YOinf YFinf : ℝ} (hrf : 0 < rf) (hd : YFinf < YOinf)
    (hsheet : 1 + ((YFinf - YOinf) - 1) * Real.exp (-m / rf) = 0) :
    rf = m / Real.log (1 + YOinf - YFinf) := by
  have hE : Real.exp (-m / rf) * (1 + YOinf - YFinf) = 1 := by linear_combination -hsheet
  have hL : 0 < Real.log (1 + YOinf - YFinf) := Real.log_pos (by linarith)
  have e : m / rf + -m / rf = 0 := by ring
  have hexp : Real.exp (m / rf) = 1 + YOinf - YFinf := by
    calc Real.exp (m / rf) = Real.exp (m / rf) * (Real.exp (-m / rf) * (1 + YOinf - YFinf)) := by
          rw [hE, mul_one]
      _ = Real.exp (m / rf + -m / rf) * (1 + YOinf - YFinf) := by rw [Real.exp_add]; ring
      _ = 1 + YOinf - YFinf := by rw [e, Real.exp_zero, one_mul]
  have hm : m / rf = Real.log (1 + YOinf - YFinf) := by rw [← hexp, Real.log_exp]
  have hrf0 : rf ≠ 0 := hrf.ne'
  rw [eq_div_iff hL.ne', ← hm]
  field_simp_ring

/-- Problem 6.18: oxidizer leakage. If `Ỹ_{O,s} > 0` at the surface, evaluating (6.4.24) at `r̃ = 1`
gives `m̃_c = m̃_c° − ln(1 + Ỹ_{O,s}/q̃_v)` exactly, where `m̃_c°` is the flame-sheet value; hence
`m̃_c° − Ỹ_{O,s}/q̃_v ≤ m̃_c ≤ m̃_c°`, and `m̃_c ≈ m̃_c° − Ỹ_{O,s}/q̃_v` for small leakage. -/
theorem p18_leakage {Ts qv Tinf YOinf YOs m m0 : ℝ} (hqv : 0 < qv) (hYOs : 0 ≤ YOs)
    (hsurf : Ts + YOs = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m))
    (hsurf0 : Ts = (Ts - qv) + (Tinf - (Ts - qv) + YOinf) * Real.exp (-m0)) :
    m = m0 - Real.log (1 + YOs / qv) ∧ m0 - YOs / qv ≤ m ∧ m ≤ m0 := by
  have h1 : (Tinf - (Ts - qv) + YOinf) * Real.exp (-m) = qv + YOs := by linear_combination -hsurf
  have h0 : (Tinf - (Ts - qv) + YOinf) * Real.exp (-m0) = qv := by linear_combination -hsurf0
  have key : Real.exp (m0 - m) * qv = qv + YOs := by
    calc Real.exp (m0 - m) * qv
        = Real.exp (m0 - m) * ((Tinf - (Ts - qv) + YOinf) * Real.exp (-m0)) := by rw [h0]
      _ = (Tinf - (Ts - qv) + YOinf) * (Real.exp (m0 - m) * Real.exp (-m0)) := by ring
      _ = (Tinf - (Ts - qv) + YOinf) * Real.exp (-m) := by
          rw [← Real.exp_add, show m0 - m + -m0 = -m by ring]
      _ = qv + YOs := h1
  have hq0 : qv ≠ 0 := hqv.ne'
  have hexp : Real.exp (m0 - m) = 1 + YOs / qv := by
    rw [show 1 + YOs / qv = (qv + YOs) / qv by field_simp_ring, eq_div_iff hq0]
    exact key
  have hlog : m0 - m = Real.log (1 + YOs / qv) := by rw [← hexp, Real.log_exp]
  have hz : 0 ≤ YOs / qv := by positivity
  have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + YOs / qv)
  have hnn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + YOs / qv)
  refine ⟨by linarith, by linarith, by linarith⟩

end LawCP.Problems.Ch06
