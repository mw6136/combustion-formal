import LawCP.Ch12.BoundaryLayer

/-!
# Combustion in boundary-layer flows (Law, Problems of Chapter 12)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 12.1–12.5, following the solution manual.

## Main results

* `p1_howarth` — Problem 12.1: the Howarth–Dorodnitzyn transformation turns the variable-density
  continuity and momentum equations into their constant-density forms (pointwise, given the
  chain rule).
* `p2_relation`, `p2_thickness`, `p2_profile` — Problem 12.2: the Kármán–Pohlhausen integral
  method: the boundary-layer thickness, Eq. (12.P.9), and the quartic velocity profile,
  Eq. (12.P.11).
* `p3_similarity_transform` — Problem 12.3: the transformation `ξ = ∫₀^η e^{−s²/4} ds` removes
  the convection-like term of the transient hot-plate problem, Eqs. (12.S.39)–(12.S.42).
* `p4_jet_parameter`, `p4_centerline_velocity`, `p4_convection_suppressed` — Problem 12.4: the
  hot inert jet: the similarity parameter and centerline velocity in terms of the nozzle
  conditions, and the coordinate `ξ = f′/(xη)` that removes transverse convection from the
  energy equation, Eqs. (12.S.74)–(12.S.81).
* `p5_transform`, `p5_coupling_linear`, `p5_natural_convection_flame` — Problem 12.5: the
  vertical ablating plate in natural convection: the coupling-function equations become
  `d²β/dχ² = 0` in `χ = W/W(∞)`, so the coupling functions are linear in `χ`, and the flame
  location and temperature follow, Eqs. (12.S.100)–(12.S.105).
-/

open Real Filter Topology Set LawCP.BoundaryLayer

namespace LawCP.Problems.Ch12

/-! ### Problem 12.1 -/

/-- Problem 12.1, Eqs. (12.S.1)–(12.S.9), the Howarth–Dorodnitzyn transformation at a point. With
`ξ = ρμx`, `z = ∫₀ʸρ dy`, `∂z/∂x = I = ∫₀ʸ∂ρ/∂x dy`, and `ρμ = C` constant, the chain rule gives
`u_x = Cu_ξ + Iu_z` and `u_y = ρu_z` (12.S.4)–(12.S.5); with `Cw = ρv + uI`,
`C ρw_z = ∂(ρv + uI)/∂y = ρ_yv + ρv_y + u_yI + uρ_x`, and `ρ³u_zz = ρu_yy − ρ_yu_y`. Then the
continuity equation `ρ_xu + ρu_x + ρ_yv + ρv_y = 0` (12.P.1) becomes `u_ξ + w_z = 0` (12.P.3), and the
momentum equation `ρuu_x + ρvu_y = ∂(μu_y)/∂y` with `μ = C/ρ` (12.P.2) becomes
`uu_ξ + wu_z = u_zz` (12.P.4). -/
theorem p1_howarth {C ρ ρx ρy I u ux uy uyy v vy uξ uz uzz w wz : ℝ} (hC : C ≠ 0) (hρ : ρ ≠ 0)
    (hx : ux = C * uξ + I * uz) (hy : uy = ρ * uz) (hw : C * w = ρ * v + u * I)
    (hwz : C * (ρ * wz) = ρy * v + ρ * vy + uy * I + u * ρx)
    (huzz : ρ ^ 3 * uzz = uyy * ρ - uy * ρy)
    (hcont : ρx * u + ρ * ux + ρy * v + ρ * vy = 0)
    (hmom : ρ ^ 2 * (ρ * u * ux + ρ * v * uy) = -(C * ρy) * uy + C * ρ * uyy) :
    uξ + wz = 0 ∧ u * uξ + w * uz = uzz := by
  constructor
  · have key : C * ρ * (uξ + wz) = 0 := by
      linear_combination (-ρ) * hx + hwz + I * hy + hcont
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_ne_zero hC hρ)
    · exact h
  · have key : C * ρ ^ 3 * (u * uξ + w * uz - uzz) = 0 := by
      linear_combination (-(ρ ^ 3 * u)) * hx + (ρ ^ 3 * uz) * hw - C * huzz + hmom - (ρ ^ 3 * v) * hy
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_ne_zero hC (pow_ne_zero 3 hρ))
    · linarith

/-! ### Problem 12.2 -/

/-- Problem 12.2(b), Eqs. (12.S.15)–(12.S.18): with `u = U_∞φ(y/δ)`, `v₀ = νβ/δ`, and
`∫₀^δ(U_∞ − u)u dy = U_∞²δI`, the integral relation (12.P.8),
`v₀U_∞ − U_∞²Iδ′ = −νU_∞φ′(0)/δ`, becomes `U_∞Iδδ′ = ν(β + φ′(0))`. -/
theorem p2_relation {v0 U I dδ ν φ1 δ β : ℝ} (hδ : δ ≠ 0)
    (hrel : v0 * U - U ^ 2 * I * dδ = -(ν * U * φ1) / δ) (hv0 : v0 * δ = ν * β) (hU : U ≠ 0) :
    U * I * δ * dδ = ν * (β + φ1) := by
  have h8 : (v0 * U - U ^ 2 * I * dδ) * δ = -(ν * U * φ1) := by
    rw [hrel]
    field_simp_ring
  have key : U * (U * I * δ * dδ - ν * (β + φ1)) = 0 := by
    linear_combination -h8 + U * hv0
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hU
  · linarith

/-- Problem 12.2(b), Eq. (12.S.19): integrating `U_∞Iδδ′ = ν(β + φ′(0))` from `δ(0) = 0` gives
`δ² = 2ν(β + φ′(0))x/(U_∞I)` (12.P.9). The relation and the derivative are required for
`0 < x ≤ X` only, with `δ` continuous on `[0, X]`: the solution `δ ∝ x^{1/2}` has no derivative at
the leading edge `x = 0`. -/
theorem p2_thickness {δ δ' : ℝ → ℝ} {ν U I β φ1 X : ℝ} (hU : U ≠ 0) (hI : I ≠ 0) (hX : 0 ≤ X)
    (hc : ContinuousOn δ (Icc 0 X))
    (hd : ∀ x ∈ Ioc (0 : ℝ) X, HasDerivAt δ (δ' x) x)
    (hrel : ∀ x ∈ Ioc (0 : ℝ) X, U * I * δ x * δ' x = ν * (β + φ1)) (h0 : δ 0 = 0) :
    δ X ^ 2 = 2 * ν / (U * I) * (β + φ1) * X := by
  rcases eq_or_lt_of_le hX with hX0 | hX0
  · rw [← hX0, h0]
    ring
  have hd2 : ∀ x ∈ Ioo (0 : ℝ) X,
      HasDerivAt (fun x => δ x * δ x - 2 * ν * (β + φ1) / (U * I) * x) 0 x := by
    intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) X := Ioo_subset_Ioc_self hx
    refine (((hd x hx').mul (hd x hx')).sub
      ((hasDerivAt_id' x).const_mul (2 * ν * (β + φ1) / (U * I)))).congr_deriv ?_
    have hr := hrel x hx'
    rw [mul_one, sub_eq_zero, eq_div_iff (mul_ne_zero hU hI)]
    linear_combination 2 * hr
  have hcont : ContinuousOn (fun x => δ x * δ x - 2 * ν * (β + φ1) / (U * I) * x) (Icc 0 X) :=
    (hc.mul hc).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun x => δ x * δ x - 2 * ν * (β + φ1) / (U * I) * x) (fun _ => (0 : ℝ)) hX0 hcont hd2
  have h2 : ((δ X * δ X - 2 * ν * (β + φ1) / (U * I) * X)
      - (δ 0 * δ 0 - 2 * ν * (β + φ1) / (U * I) * 0)) / (X - 0) = 0 := hcd.symm
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · rw [h0] at h3
    linear_combination h3
  · exact absurd h3 (sub_ne_zero.mpr hX0.ne')

/-- Problem 12.2(c), Eqs. (12.P.10)–(12.P.11): a quartic `φ = a + bη + cη² + dη³ + eη⁴` satisfies
`φ(0) = 0`, `φ(1) = 1`, `φ′(1) = 0`, `φ″(1) = 0`, and `βφ′(0) = φ″(0)` exactly when
`φ(η) = 12/(6 + β)[η + βη²/2 − (3 + 2β)η³/3 + (2 + β)η⁴/4]`. -/
theorem p2_profile {β a b c d e : ℝ} (hβ : 6 + β ≠ 0) :
    (a = 0 ∧ a + b + c + d + e = 1 ∧ b + 2 * c + 3 * d + 4 * e = 0 ∧
        2 * c + 6 * d + 12 * e = 0 ∧ β * b = 2 * c) ↔
      (a = 0 ∧ b = 12 / (6 + β) ∧ c = 12 / (6 + β) * (β / 2) ∧
        d = -(12 / (6 + β) * ((3 + 2 * β) / 3)) ∧ e = 12 / (6 + β) * ((2 + β) / 4)) := by
  constructor
  · rintro ⟨ha, h1, h2, h3, h4⟩
    have hb : b = 12 / (6 + β) := by
      rw [eq_div_iff hβ]
      linear_combination 12 * h1 - 6 * h2 + h3 + h4 - 12 * ha
    have hc : c = β * b / 2 := by linarith
    have he : 3 * e = c + 3 := by linarith
    have hd : d = -(c + 2) := by linarith
    refine ⟨ha, hb, ?_, ?_, ?_⟩
    · rw [hc, hb]
      ring
    · rw [hd, hc, hb]
      field_simp_ring
    · have he' : e = (c + 3) / 3 := by linarith
      rw [he', hc, hb]
      field_simp_ring
  · rintro ⟨ha, hb, hc, hd, he⟩
    subst ha hb hc hd he
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> field_simp_ring

/-! ### Problem 12.3 -/

/-- Problem 12.3, Eqs. (12.S.39)–(12.S.42): with `ξ = W(η) = ∫₀^η e^{−s²/4} ds`, a profile
`T(η) = Θ(ξ)` has `T′ = Θ′(ξ)e^{−η²/4}` and `T″ = Θ″(ξ)e^{−η²/2} − (η/2)T′`, so that
`T_ηη + (η/2)T_η = e^{−η²/2}T_ξξ` and the convection-like term is removed. -/
theorem p3_similarity_transform {W Θ Θ1 Θ2 : ℝ → ℝ} {η : ℝ}
    (hW : HasDerivAt W (exp (-η ^ 2 / 4)) η)
    (hΘ : HasDerivAt Θ (Θ1 (W η)) (W η)) (hΘ1 : HasDerivAt Θ1 (Θ2 (W η)) (W η)) :
    HasDerivAt (fun η => Θ (W η)) (Θ1 (W η) * exp (-η ^ 2 / 4)) η ∧
      HasDerivAt (fun η => Θ1 (W η) * exp (-η ^ 2 / 4))
        (Θ2 (W η) * exp (-η ^ 2 / 2) - η / 2 * (Θ1 (W η) * exp (-η ^ 2 / 4))) η := by
  have hq : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
  have hE : HasDerivAt (fun η => exp (-η ^ 2 / 4)) (exp (-η ^ 2 / 4) * (-(2 * η) / 4)) η :=
    (hq.neg.div_const 4).exp
  have hEE : exp (-η ^ 2 / 4) * exp (-η ^ 2 / 4) = exp (-η ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · have h : HasDerivAt (fun η => Θ (W η)) (Θ1 (W η) * exp (-η ^ 2 / 4)) η := hΘ.comp η hW
    exact h
  · have h : HasDerivAt (fun η => Θ1 (W η)) (Θ2 (W η) * exp (-η ^ 2 / 4)) η := hΘ1.comp η hW
    refine (h.mul hE).congr_deriv ?_
    rw [mul_assoc (Θ2 (W η)), hEE]
    ring

/-! ### Problem 12.4 -/

/-- Problem 12.4, Eqs. (12.S.64)–(12.S.67): for a jet issuing from a nozzle of radius `r₀` with
velocity `u₀`, the momentum flux is `J = πρ₀r₀²u₀²`, and the similarity parameter
`k = 3ρ₀J/(16πμ₀²C²)` of `jet_k` is `k = (3/16)(ρ₀u₀r₀/(μ₀C))²`, a jet Reynolds number squared. -/
theorem p4_jet_parameter {ρo μo C ro uo J k : ℝ} (hμ : μo ≠ 0) (hC : C ≠ 0)
    (hJ : J = π * ρo * ro ^ 2 * uo ^ 2) (hk : k = 3 * ρo * J / (16 * π * μo ^ 2 * C ^ 2)) :
    k = 3 / 16 * (ρo * uo * ro / (μo * C)) ^ 2 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hk, hJ]
  field_simp_ring

/-- Problem 12.4, Eq. (12.S.68) on the axis: the centerline velocity `3J/(8πμ₀Cx)` of
`jet_velocity` is `u₀ · (3/8)(ρ₀u₀r₀/μ₀)(r₀/x)/C`, so the hot jet slows (and is diluted by
entrainment) as `1/x`. -/
theorem p4_centerline_velocity {ρo μo C ro uo J x : ℝ} (hμ : μo ≠ 0) (hC : C ≠ 0) (hx : x ≠ 0)
    (hJ : J = π * ρo * ro ^ 2 * uo ^ 2) :
    3 * J / (8 * π * μo * C * x) = 3 / 8 * (ρo * uo * ro / μo) * (ro / x) / C * uo := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hJ]
  field_simp_ring

/-- Problem 12.4, Eqs. (12.S.74)–(12.S.81), the suppression of transverse convection at a point.
In the energy equation `C(ηT_η)_η + fT_η − xf′T_x = ⋯` (12.S.74) of the jet, use
`ξ = g(η)/x` with `g = f′/η` (12.S.75), so that `ξ_η = g′/x`, `ξ_ηη = g″/x`, and `ξ_x = −g/x²`,
and write `T(x, η) = Θ(x, ξ)`. By the chain rule, `T_η = Θ_ξξ_η`, `T_ηη = Θ_ξξξ_η² + Θ_ξξ_ηη`, and
`T_x = Θ_x + Θ_ξξ_x`. The momentum equation (12.S.62), `C(ηg′)′ + (fg)′ = 0`, then removes every
`Θ_ξ` term:
`x²[C(ηT_η)_η + fT_η − xf′T_x] = Cηg′²Θ_ξξ − x³f′Θ_x` (12.S.80)–(12.S.81). -/
theorem p4_convection_suppressed
    {C x η f f1 g g1 g2 Θξ Θξξ Θx ξη ξηη ξx Tη Tηη Tx : ℝ}
    (hTη : Tη = Θξ * ξη) (hTηη : Tηη = Θξξ * ξη ^ 2 + Θξ * ξηη) (hTx : Tx = Θx + Θξ * ξx)
    (hξη : x * ξη = g1) (hξηη : x * ξηη = g2) (hξx : x ^ 2 * ξx = -g)
    (hmom : C * (g1 + η * g2) + f1 * g + f * g1 = 0) :
    x ^ 2 * (C * (Tη + η * Tηη) + f * Tη - x * f1 * Tx) =
      C * η * g1 ^ 2 * Θξξ - x ^ 3 * f1 * Θx := by
  linear_combination (x ^ 2 * (C + f)) * hTη + (x ^ 2 * C * η) * hTηη - (x ^ 3 * f1) * hTx
    + (C * Θξ * x + C * η * Θξξ * (x * ξη + g1) + f * Θξ * x) * hξη + (C * η * Θξ * x) * hξηη
    - (x * f1 * Θξ) * hξx + (x * Θξ) * hmom

/-! ### Problem 12.5 -/

/-- Problem 12.5, Eqs. (12.S.92)–(12.S.95): with `χ = W(η)/W(∞)` and
`W′ = E = exp(−(3/4)Pr∫₀^η f dη)`, so that `E′ = −(3/4)Pr fE`, a coupling function
`β(η) = B(χ(η))` has `β″ + (3/4)Pr fβ′ = B″(χ)(E/W(∞))²` (`convection_free_transform` with
`(3/4)Pr f` in place of `f`). Hence the coupling-function equations (12.S.88)–(12.S.89) become
`d²B/dχ² = 0` (12.S.96)–(12.S.97). -/
theorem p5_transform {f W E B B1 B2 : ℝ → ℝ} {Winf Pr η β2 : ℝ}
    (hW : HasDerivAt W (E η) η) (hE : HasDerivAt E (-(3 / 4 * Pr * f η) * E η) η)
    (hB : HasDerivAt B (B1 (W η / Winf)) (W η / Winf))
    (hB1 : HasDerivAt B1 (B2 (W η / Winf)) (W η / Winf))
    (hβ2 : HasDerivAt (fun η => B1 (W η / Winf) * (E η / Winf)) β2 η)
    (heq : β2 + 3 / 4 * Pr * f η * (B1 (W η / Winf) * (E η / Winf)) = 0)
    (hEη : E η ≠ 0) (hWinf : Winf ≠ 0) :
    B2 (W η / Winf) = 0 := by
  have h2 : HasDerivAt (fun η => B1 (W η / Winf) * (E η / Winf))
      (B2 (W η / Winf) * (E η / Winf) ^ 2 - 3 / 4 * Pr * f η * (B1 (W η / Winf) * (E η / Winf)))
      η :=
    (convection_free_transform (f := fun η => 3 / 4 * Pr * f η) hW hE hB hB1).2
  have huniq := hβ2.unique h2
  have key : B2 (W η / Winf) * (E η / Winf) ^ 2 = 0 := by
    rw [huniq] at heq
    linear_combination heq
  rcases mul_eq_zero.mp key with hB2 | hB2
  · exact hB2
  · exact absurd hB2 (pow_ne_zero 2 (div_ne_zero hEη hWinf))

/-- Problem 12.5, Eqs. (12.S.92)–(12.S.97): with `χ = W(η)/W(∞)` and
`W′ = exp(−(3/4)Pr∫₀^η f dη)`, the coupling-function equation `β″ + (3/4)Pr fβ′ = 0` becomes
`d²β/dχ² = 0` (`convection_free_transform` with `(3/4)Pr f` in place of `f`); so `β` is linear in
`χ` between its wall value at `χ = 0` and its ambient value at `χ = 1`. -/
theorem p5_coupling_linear {β β1 : ℝ → ℝ} {βw βinf : ℝ}
    (hβ : ∀ χ ∈ Icc (0 : ℝ) 1, HasDerivAt β (β1 χ) χ)
    (hβ1 : ∀ χ ∈ Icc (0 : ℝ) 1, HasDerivAt β1 0 χ) (h0 : β 0 = βw) (h1 : β 1 = βinf) :
    ∀ χ ∈ Icc (0 : ℝ) 1, β χ = βw + (βinf - βw) * χ := by
  intro χ hχ
  have h := affine_interp_of_deriv2_zero (by norm_num : (0 : ℝ) < 1) hβ hβ1 χ hχ
  rw [h0, h1] at h
  rw [h]
  ring

/-- Problem 12.5, Eqs. (12.S.100)–(12.S.105): with `β_{F,O} = Ỹ_F − Ỹ_O` going from `Ỹ_{F,w}` at
the wall to `−Ỹ_{O,∞}` in the ambience and `β_O = Ỹ_O + T̃` from `T̃_w` to `Ỹ_{O,∞} + T̃_∞`, the flame
(`β_{F,O} = 0`, `Ỹ_O = 0`) lies at `χ(η_f) = Ỹ_{F,w}/(Ỹ_{F,w} + Ỹ_{O,∞}) = Φ*` with
`T̃_f = (Ỹ_{O,∞} + T̃_∞ − T̃_w)Φ* + T̃_w`. -/
theorem p5_natural_convection_flame {YFw YOinf Tw Tinf χf Tf : ℝ} (hY : YFw + YOinf ≠ 0)
    (hFO : YFw + (-YOinf - YFw) * χf = 0) (hO : Tf = Tw + (YOinf + Tinf - Tw) * χf) :
    χf = YFw / (YFw + YOinf) ∧ Tf = (YOinf + Tinf - Tw) * (YFw / (YFw + YOinf)) + Tw := by
  have hχ : χf = YFw / (YFw + YOinf) := by
    rw [eq_div_iff hY]
    linear_combination -hFO
  refine ⟨hχ, ?_⟩
  rw [← hχ, hO]
  ring

end LawCP.Problems.Ch12
