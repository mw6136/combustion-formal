import LawCP.Basic

/-!
# Combustion in Boundary-Layer Flows (Law, Chapter 12)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file holds the exact content of Chapter 12:

* the similarity conditions of Section 12.1.3: the Falkner–Skan parameter (12.1.29)–(12.1.30) and
  (12.1.40), the uniqueness of the stagnation flow for reacting similarity (12.1.31)–(12.1.34),
  and the coupling-function solutions (12.1.43)–(12.1.45);
* the coordinate changes that remove the transverse convection term, `ξ = W/W(∞)` (12.3.1)–(12.3.3)
  and `ξ = f′` (12.3.10)–(12.3.11), (12.5.6);
* the ablating flat plate (12.2.1)–(12.2.15): flame location and temperature, the transfer number,
  and the local and average burning rate and shear stress;
* the mixing layer (12.3.20)–(12.3.24);
* the round jet (12.4.6)–(12.4.39): the similarity solution and its momentum and fuel integrals,
  the flame shape and height, and the lifted flame with its blowout limit;
* the supersonic flat plate (12.5.4)–(12.5.13), including the maximum of the ignition distance;
* the natural-convection similarity exponents (12.6.13)–(12.6.18) and the isobaric density
  relation (12.6.20).

`LawCP.Ch12.Equations` completes this file with the boundary-layer equations, their
transformation, and the ignition problems.

## Main results

* `falkner_skan` — for `U = ax^m` the coefficient of the pressure gradient in (12.1.28) is
  `2m/(m + 1)` at every `x > 0`, Eqs. (12.1.29)–(12.1.30) and (12.1.40).
* `stagnation_similarity` — the coefficient `2s/(ρ∞μ∞U²)` of the reaction term takes the same
  value at two stations only for the stagnation flow `m = 1`, Eqs. (12.1.31)–(12.1.34).
* `blasius_coupling` — `β = c₁ + c₂f′` solves the coupling-function equation `β″ + fβ′ = 0`,
  Eqs. (12.1.42)–(12.1.45).
* `convection_free_transform` — in `ξ = W/W(∞)`, `T″ + fT′ = (E/W(∞))²Θ″(ξ)`,
  Eqs. (12.3.1)–(12.3.3).
* `ablating_flame` — the flame of the ablating plate lies at `f′(η_f) = Z*`, with
  `T̃_f − T̃_s = (Ỹ_{O,∞} + T̃_∞ − T̃_s)Z*`, Eqs. (12.2.3)–(12.2.6).
* `surface_energy_balance` — the surface energy balance gives `B_{h,c}f″(0) = −f(0)`,
  Eqs. (12.2.9)–(12.2.11) and (12.5.9).
* `average_inv_sqrt` — the average of `Cx^{−1/2}` over `0 < x < ℓ` is twice its value at `ℓ`,
  Eqs. (12.2.13) and (12.2.15).
* `mixing_layer_coupling` — the mixing-layer coupling function in `ξ = (f′ − λ)/(1 − λ)`,
  Eqs. (12.3.20)–(12.3.22).
* `jet_momentum` — the momentum flux of the constant-density jet, `J = 16πμ₀²C²k/(3ρ₀)`,
  Eqs. (12.4.6), (12.4.12), and (12.4.18).
* `jet_flame_shape` — the jet flame shape, with the square restored in (12.4.24) (see the
  corrigendum in the README), Eqs. (12.4.22)–(12.4.25).
* `lifted_flame` — the lift-off height `x_L = (a/s)(aY/(bs))^{1/(Sc−1)}`,
  Eqs. (12.4.33)–(12.4.36).
* `blowout_condition` — for `Sc > 1` a stabilized lifted flame exists only up to the blowout
  velocity, Eqs. (12.4.36), (12.4.38), and (12.4.39).
* `ignition_distance_max` — on the plate-ignition branch the ignition distance is largest at
  `M*` with `5cM*² = β`, Eq. (12.5.13).
* `natural_convection_exponents` — the similarity exponents `m = 1/4` of the vertical plate, where
  the fourth term of (12.6.14) decays as `s^{−3/4}` (corrected; see the corrigendum in the README),
  and `m = 2/5` of the horizontal plate, Eqs. (12.6.13)–(12.6.18).
-/

open Real Filter Topology MeasureTheory Set

namespace LawCP.BoundaryLayer

/-! ### Similarity, Section 12.1.3 -/

/-- Eqs. (12.1.29)–(12.1.30) and (12.1.40), the Falkner–Skan flows: for `U(x) = ax^m` and
`s(x) = ρ∞μ∞∫₀ˣU dx = ρ∞μ∞ax^{m+1}/(m + 1)`, the coefficient `(2s/(ρ∞μ∞U²)) dU/dx` of the pressure
gradient in (12.1.28) equals `2m/(m + 1)` at every `x > 0`. -/
theorem falkner_skan {a m ρμ x : ℝ} (ha : a ≠ 0) (hρμ : ρμ ≠ 0) (hm : m + 1 ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun x => a * x ^ m) (a * m * x ^ (m - 1)) x ∧
      HasDerivAt (fun x => ρμ * a * x ^ (m + 1) / (m + 1)) (ρμ * (a * x ^ m)) x ∧
      2 * (ρμ * a * x ^ (m + 1) / (m + 1)) / (ρμ * (a * x ^ m) ^ 2) * (a * m * x ^ (m - 1)) =
        2 * m / (m + 1) := by
  have hx' := hx.ne'
  have hxm : x ^ m ≠ 0 := (Real.rpow_pos_of_pos hx m).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact ((Real.hasDerivAt_rpow_const (p := m) (Or.inl hx')).const_mul a).congr_deriv (by ring)
  · have h := ((Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl hx')).const_mul (ρμ * a)).div_const
      (m + 1)
    refine h.congr_deriv ?_
    rw [show m + 1 - 1 = m by ring]
    field_simp_ring
  · rw [Real.rpow_add_one hx', Real.rpow_sub_one hx']
    field_simp_ring

/-- Eqs. (12.1.31)–(12.1.34): for `U = ax^m`, the coefficient `2s/(ρ∞μ∞U²)` of the reaction term
is `2x^{1−m}/(a(m + 1))`. It takes the same value at two distinct stations only when `m = 1`, the
stagnation flow, where it equals `1/a`. -/
theorem stagnation_similarity {a m ρμ : ℝ} (ha : a ≠ 0) (hρμ : ρμ ≠ 0) (hm : m + 1 ≠ 0) :
    (∀ x : ℝ, 0 < x → 2 * (ρμ * a * x ^ (m + 1) / (m + 1)) / (ρμ * (a * x ^ m) ^ 2) =
      2 * x ^ (1 - m) / (a * (m + 1))) ∧
    (∀ x1 x2 : ℝ, 0 < x1 → 0 < x2 → x1 ≠ x2 → x1 ^ (1 - m) = x2 ^ (1 - m) → m = 1) ∧
    (m = 1 → ∀ x : ℝ, 0 < x →
      2 * (ρμ * a * x ^ (m + 1) / (m + 1)) / (ρμ * (a * x ^ m) ^ 2) = 1 / a) := by
  have h1 : ∀ x : ℝ, 0 < x → 2 * (ρμ * a * x ^ (m + 1) / (m + 1)) / (ρμ * (a * x ^ m) ^ 2) =
      2 * x ^ (1 - m) / (a * (m + 1)) := by
    intro x hx
    have hx' := hx.ne'
    have hxm : x ^ m ≠ 0 := (Real.rpow_pos_of_pos hx m).ne'
    rw [Real.rpow_add_one hx', Real.rpow_sub hx, Real.rpow_one,
      div_eq_div_iff (mul_ne_zero hρμ (pow_ne_zero 2 (mul_ne_zero ha hxm))) (mul_ne_zero ha hm)]
    linear_combination (2 * ρμ * a ^ 2 * x ^ m * x) * mul_inv_cancel₀ hm
      - (2 * ρμ * a ^ 2 * x ^ m * x) * mul_inv_cancel₀ hxm
  refine ⟨h1, ?_, ?_⟩
  · intro x1 x2 hx1 hx2 hne h
    have h' := congrArg Real.log h
    rw [Real.log_rpow hx1, Real.log_rpow hx2] at h'
    have hl : Real.log x1 ≠ Real.log x2 := by
      intro hl
      apply hne
      rw [← Real.exp_log hx1, ← Real.exp_log hx2, hl]
    have h0 : (1 - m) * (Real.log x1 - Real.log x2) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h0 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.mp h2) hl
  · intro hm1 x hx
    rw [h1 x hx, hm1, sub_self, Real.rpow_zero]
    ring

/-- Eqs. (12.1.42)–(12.1.45): if `f` solves the Blasius equation `f‴ + ff″ = 0`, the function
`β = c₁ + c₂f′` solves the coupling-function equation `β″ + fβ′ = 0`. Here `f1 = f′`, `f2 = f″`,
and `f3 = f‴`. -/
theorem blasius_coupling {f f1 f2 f3 : ℝ → ℝ} (c1 c2 : ℝ) {η : ℝ} (h1 : HasDerivAt f1 (f2 η) η)
    (h2 : HasDerivAt f2 (f3 η) η) (hB : f3 η + f η * f2 η = 0) :
    HasDerivAt (fun η => c1 + c2 * f1 η) (c2 * f2 η) η ∧
      HasDerivAt (fun η => c2 * f2 η) (c2 * f3 η) η ∧ c2 * f3 η + f η * (c2 * f2 η) = 0 := by
  refine ⟨(h1.const_mul c2).const_add c1, h2.const_mul c2, ?_⟩
  linear_combination c2 * hB

/-- Eq. (12.1.44): with `F′ = f` and `W′ = e^{−F}`, the function `β = c₁ + c₂W` has `β′ = c₂e^{−F}`
and `β″ = −fβ′`, so it solves `β″ + fβ′ = 0`. -/
theorem coupling_general_solution {f F W : ℝ → ℝ} (c1 c2 : ℝ) {η : ℝ} (hF : HasDerivAt F (f η) η)
    (hW : HasDerivAt W (exp (-F η)) η) :
    HasDerivAt (fun η => c1 + c2 * W η) (c2 * exp (-F η)) η ∧
      HasDerivAt (fun η => c2 * exp (-F η)) (-(f η) * (c2 * exp (-F η))) η :=
  ⟨(hW.const_mul c2).const_add c1, (hF.neg.exp.const_mul c2).congr_deriv (by ring)⟩

/-! ### Removing the transverse convection term, Eqs. (12.3.1)–(12.3.11) -/

/-- Eqs. (12.3.1)–(12.3.3), the convection-free formulation: with `W′ = E`, `E′ = −fE`, and
`ξ = W/W(∞)`, a profile `T(η) = Θ(ξ(η))` has `T′ = Θ′(ξ)E/W(∞)` and
`T″ = Θ″(ξ)(E/W(∞))² − fT′`, so that `T″ + fT′ = (E/W(∞))²Θ″(ξ)`. -/
theorem convection_free_transform {f W E Θ Θ1 Θ2 : ℝ → ℝ} {Winf η : ℝ}
    (hW : HasDerivAt W (E η) η) (hE : HasDerivAt E (-(f η) * E η) η)
    (hΘ : HasDerivAt Θ (Θ1 (W η / Winf)) (W η / Winf))
    (hΘ1 : HasDerivAt Θ1 (Θ2 (W η / Winf)) (W η / Winf)) :
    HasDerivAt (fun η => Θ (W η / Winf)) (Θ1 (W η / Winf) * (E η / Winf)) η ∧
      HasDerivAt (fun η => Θ1 (W η / Winf) * (E η / Winf))
        (Θ2 (W η / Winf) * (E η / Winf) ^ 2 - f η * (Θ1 (W η / Winf) * (E η / Winf))) η := by
  have hξ : HasDerivAt (fun η => W η / Winf) (E η / Winf) η := hW.div_const Winf
  constructor
  · have h : HasDerivAt (fun η => Θ (W η / Winf)) (Θ1 (W η / Winf) * (E η / Winf)) η :=
      hΘ.comp η hξ
    exact h
  · have h : HasDerivAt (fun η => Θ1 (W η / Winf)) (Θ2 (W η / Winf) * (E η / Winf)) η :=
      hΘ1.comp η hξ
    exact (h.mul (hE.div_const Winf)).congr_deriv (by ring)

/-- Eqs. (12.3.10)–(12.3.11) and (12.5.5)–(12.5.6): for a Blasius stream function
(`f‴ = −ff″`), a profile `T(η) = Θ(ξ)` with `ξ = f′(η)` has `T′ = Θ′(ξ)f″` and
`T″ = Θ″(ξ)(f″)² − fT′`, so that `T″ + fT′ = (f″)²Θ″(ξ)`. -/
theorem blasius_transform {f f1 f2 f3 Θ Θ1 Θ2 : ℝ → ℝ} {η : ℝ} (h1 : HasDerivAt f1 (f2 η) η)
    (h2 : HasDerivAt f2 (f3 η) η) (hB : f3 η = -(f η * f2 η))
    (hΘ : HasDerivAt Θ (Θ1 (f1 η)) (f1 η)) (hΘ1 : HasDerivAt Θ1 (Θ2 (f1 η)) (f1 η)) :
    HasDerivAt (fun η => Θ (f1 η)) (Θ1 (f1 η) * f2 η) η ∧
      HasDerivAt (fun η => Θ1 (f1 η) * f2 η)
        (Θ2 (f1 η) * f2 η ^ 2 - f η * (Θ1 (f1 η) * f2 η)) η := by
  constructor
  · have h : HasDerivAt (fun η => Θ (f1 η)) (Θ1 (f1 η) * f2 η) η := hΘ.comp η h1
    exact h
  · have h : HasDerivAt (fun η => Θ1 (f1 η)) (Θ2 (f1 η) * f2 η) η := hΘ1.comp η h1
    refine (h.mul h2).congr_deriv ?_
    rw [hB]
    ring

/-! ### The ablating flat plate, Section 12.2 -/

/-- Eqs. (12.2.3)–(12.2.6): with `Ỹ_O + T̃ = T̃_s + (Ỹ_{O,∞} + T̃_∞ − T̃_s)f′` and
`Ỹ_F + T̃ = (Ỹ_{F,s} + T̃_s) + (−Ỹ_{F,s} + T̃_∞ − T̃_s)f′`, the reaction sheet
(`Ỹ_O = Ỹ_F = 0`, `T̃ = T̃_f`) lies at `f′(η_f) = Ỹ_{F,s}/(Ỹ_{F,s} + Ỹ_{O,∞}) = Z*`, with
`T̃_f − T̃_s = (Ỹ_{O,∞} + T̃_∞ − T̃_s)Z*`. -/
theorem ablating_flame {YFs YOinf Ts Tinf Tf F : ℝ} (hY : YFs + YOinf ≠ 0)
    (hO : Tf = Ts + (YOinf + Tinf - Ts) * F) (hF : Tf = (YFs + Ts) + (-YFs + Tinf - Ts) * F) :
    F = YFs / (YFs + YOinf) ∧ Tf - Ts = (YOinf + Tinf - Ts) * (YFs / (YFs + YOinf)) := by
  have hF' : F = YFs / (YFs + YOinf) := by
    rw [eq_div_iff hY]
    linear_combination hF - hO
  refine ⟨hF', ?_⟩
  rw [← hF']
  linarith

/-- Eqs. (12.2.9)–(12.2.11) and (12.5.9): the surface energy balance `λ(∂T/∂y)₀ = (ρv)₀q_v`, with
`∂/∂y = (Uρ/√(2s))∂/∂η` (12.1.20), `(ρv)₀ = −ρ∞μ∞Uf(0)/√(2s)` (12.1.22), `T = (q_c/c_p)T̃`,
`dT̃/dη(0) = Gf″(0)`, and `ρλ/c_p = ρ²D = ρ∞μ∞`, gives `(G/q̃_v)f″(0) = −f(0)`. For the subsonic plate
`G = Ỹ_{O,∞} + T̃_∞ − T̃_s` (from (12.2.3)), so `B_{h,c}f″(0) = −f(0)` with
`B_{h,c} = (T̃_∞ − T̃_s + Ỹ_{O,∞})/q̃_v`; in supersonic flow `G` gains the recovery parameter `H̃`
(from (12.5.7)), which gives (12.5.9). Here `S = √(2s)`. -/
theorem surface_energy_balance {lam cp qc qv rho U S rhomu f0 f2 G : ℝ} (hqv : qv ≠ 0)
    (hS : 0 < S) (hU : U ≠ 0) (hrhomu : rhomu ≠ 0) (hk : rho * lam / cp = rhomu)
    (hbal : lam * (U * rho / S) * (qc / cp) * (G * f2) = -(rhomu * U * f0 / S) * qv) :
    G / (qv / qc) * f2 = -f0 := by
  have key : U / S * (rhomu * (qc * (G * f2) + f0 * qv)) = 0 := by
    linear_combination hbal - (U * qc * (G * f2) / S) * hk
  have hUS : U / S ≠ 0 := div_ne_zero hU hS.ne'
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hUS
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hrhomu
    · rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hqv]
      linear_combination h'

/-- Eq. (12.2.12): with `s = ρ∞μ∞U∞x`, the surface flux `(ρv)₀ = −ρ∞μ∞U∞f(0)/√(2s)` gives the
local burning rate `m̃ = (ρv)₀/(ρ∞U∞) = −f(0)/√(2Re_x)`, with `Re_x = ρ∞U∞x/μ∞`. -/
theorem ablating_burning_rate {ρ μ U x f0 : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hU : 0 < U)
    (hx : 0 < x) :
    -(ρ * μ * U * f0 / Real.sqrt (2 * (ρ * μ * U * x))) / (ρ * U) =
      -f0 / Real.sqrt (2 * (ρ * U * x / μ)) := by
  have hμ' := hμ.ne'
  have hρ' := hρ.ne'
  have hU' := hU.ne'
  have e : 2 * (ρ * μ * U * x) = μ ^ 2 * (2 * (ρ * U * x / μ)) := by field_simp_ring
  have hR : 0 < Real.sqrt (2 * (ρ * U * x / μ)) := Real.sqrt_pos.2 (by positivity)
  have hR' := hR.ne'
  rw [e, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  field_simp_ring

/-- Eqs. (12.2.13) and (12.2.15): the average of `Cx^{−1/2}` over `0 < x < ℓ` is twice its value at
`ℓ`. The local burning rate and shear stress vary as `x^{−1/2}` (Eqs. (12.2.12) and (12.2.14)), so
their averages are twice their values at `x = ℓ`. -/
theorem average_inv_sqrt {l : ℝ} (hl : 0 < l) (C : ℝ) :
    1 / l * ∫ x in (0 : ℝ)..l, C * x ^ (-(1 : ℝ) / 2) = 2 * (C * l ^ (-(1 : ℝ) / 2)) := by
  have hl' := hl.ne'
  rw [intervalIntegral.integral_const_mul, integral_rpow (r := -(1 : ℝ) / 2) (Or.inl (by norm_num))]
  have e : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  rw [e, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), sub_zero]
  have h1 : l ^ ((1 : ℝ) / 2) = l * l ^ (-(1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 = 1 + -(1 : ℝ) / 2 by norm_num, Real.rpow_add hl, Real.rpow_one]
  rw [h1]
  field_simp_ring

/-- Eqs. (12.2.12)–(12.2.15): `2/√(2Re) = (2/Re)^{1/2}`, so twice `m̃(ℓ) = −f(0)/√(2Re_ℓ)` is
`m̃_av = −(2/Re_ℓ)^{1/2}f(0)`, and twice `τ̃_s(ℓ) = (2/Re_ℓ)^{1/2}f″(0)` is `2(2/Re_ℓ)^{1/2}f″(0)`. -/
theorem two_div_sqrt_two_mul {Re : ℝ} (hRe : 0 < Re) :
    2 / Real.sqrt (2 * Re) = Real.sqrt (2 / Re) := by
  have hs : 0 < Real.sqrt (2 * Re) := Real.sqrt_pos.2 (by positivity)
  have hs' := hs.ne'
  have hRe' := hRe.ne'
  refine eq_sqrt_of_sq_eq (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Re)]
  field_simp_ring

/-! ### The mixing layer, Section 12.3.3 -/

/-- Eqs. (12.3.20)–(12.3.22): if `β = c₁ + c₂f′` takes the hot-stream value `T̃_{−∞}` at
`f′ = λ` and the cold-stream value `Ỹ_∞ + T̃_∞` at `f′ = 1`, then in the variable
`ξ = (f′ − λ)/(1 − λ)`, `β = T̃_{−∞} + (Ỹ_∞ − β_T)ξ` with `β_T = T̃_{−∞} − T̃_∞`. -/
theorem mixing_layer_coupling {c1 c2 lam Tm Tp Yp v : ℝ} (hlam : lam ≠ 1)
    (hm : c1 + c2 * lam = Tm) (hp : c1 + c2 * 1 = Yp + Tp) :
    c1 + c2 * v = Tm + (Yp - (Tm - Tp)) * ((v - lam) / (1 - lam)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hc2 : c2 = (Yp - (Tm - Tp)) / (1 - lam) := by
    rw [eq_div_iff h1]
    linear_combination hp - hm
  have e : (Yp - (Tm - Tp)) * ((v - lam) / (1 - lam)) = (Yp - (Tm - Tp)) / (1 - lam) * (v - lam) := by
    ring
  rw [e, ← hc2]
  linear_combination hm

/-- Eqs. (12.3.23)–(12.3.24): near the hot boundary `f ≈ λη + c₁`, and the Blasius equation
`(f″)′ = −ff″` is solved by `f″ = c₂e^{−z²}` with `z² = (λη + c₁)²/(2λ)`. -/
theorem mixing_layer_asymptote {lam c1 : ℝ} (hlam : lam ≠ 0) (c2 η : ℝ) :
    HasDerivAt (fun η => c2 * exp (-(lam * η + c1) ^ 2 / (2 * lam)))
      (-(lam * η + c1) * (c2 * exp (-(lam * η + c1) ^ 2 / (2 * lam)))) η := by
  have h1 : HasDerivAt (fun η => lam * η + c1) lam η :=
    (((hasDerivAt_id' η).const_mul lam).add_const c1).congr_deriv (mul_one lam)
  have h2 : HasDerivAt (fun η => (lam * η + c1) ^ 2) (2 * (lam * η + c1) * lam) η := by
    simpa using h1.pow 2
  exact (((h2.neg.div_const (2 * lam)).exp).const_mul c2).congr_deriv (by field_simp_ring)

/-! ### Jet flows, Section 12.4 -/

/-- Eqs. (12.4.14)–(12.4.17): `f(η) = Ckη²/(1 + kη²/4)` has `f′ = 2Ckη/(1 + kη²/4)²`, so
`f′/η = 2Ck/(1 + kη²/4)²`, whose derivative is `−2Ck²η/(1 + kη²/4)³`; and it satisfies
`Cη(f′/η)′ + f(f′/η) = 0`, the integral of (12.4.14) under (12.4.16) (with `f′(0) = 0` in place of
the printed `f″(0) = 0`: this solution has `f″(0) = 2Ck`; see the corrigendum in the README). -/
theorem jet_similarity {C k : ℝ} (hk : 0 ≤ k) (η : ℝ) :
    HasDerivAt (fun η => C * k * η ^ 2 / (1 + k * η ^ 2 / 4))
      (2 * C * k * η / (1 + k * η ^ 2 / 4) ^ 2) η ∧
    HasDerivAt (fun η => 2 * C * k / (1 + k * η ^ 2 / 4) ^ 2)
      (-(2 * C * k ^ 2 * η / (1 + k * η ^ 2 / 4) ^ 3)) η ∧
    C * η * (-(2 * C * k ^ 2 * η / (1 + k * η ^ 2 / 4) ^ 3))
      + C * k * η ^ 2 / (1 + k * η ^ 2 / 4) * (2 * C * k / (1 + k * η ^ 2 / 4) ^ 2) = 0 := by
  have hD : 0 < 1 + k * η ^ 2 / 4 := by positivity
  have hD' := hD.ne'
  have hq : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
  have hDd : HasDerivAt (fun η => 1 + k * η ^ 2 / 4) (k * (2 * η) / 4) η :=
    ((hq.const_mul k).div_const 4).const_add 1
  refine ⟨?_, ?_, ?_⟩
  · exact ((hq.const_mul (C * k)).div hDd hD').congr_deriv (by field_simp_ring)
  · have hD2 : HasDerivAt (fun η => (1 + k * η ^ 2 / 4) ^ 2)
        (2 * (1 + k * η ^ 2 / 4) * (k * (2 * η) / 4)) η := by
      simpa using hDd.pow 2
    exact ((hasDerivAt_const η (2 * C * k)).div hD2 (pow_ne_zero 2 hD')).congr_deriv
      (by field_simp_ring)
  · field_simp_ring

/-- The integral behind Eqs. (12.4.18) and (12.4.32):
`∫₀^∞ η(1 + kη²/4)^{−p} dη = 2/(k(p − 1))` for `k > 0` and `p > 1`. -/
theorem integral_jet {k p : ℝ} (hk : 0 < k) (hp : 1 < p) :
    ∫ η in Ioi (0 : ℝ), η * (1 + k * η ^ 2 / 4) ^ (-p) = 2 / (k * (p - 1)) := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hk' := hk.ne'
  have hp1' := hp1.ne'
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun η => -(2 / (k * (p - 1))) * (1 + k * η ^ 2 / 4) ^ (1 - p))
      (x * (1 + k * x ^ 2 / 4) ^ (-p)) x := by
    intro x _
    have hD : 0 < 1 + k * x ^ 2 / 4 := by positivity
    have hq : HasDerivAt (fun η : ℝ => η ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hDd : HasDerivAt (fun η => 1 + k * η ^ 2 / 4) (k * (2 * x) / 4) x :=
      ((hq.const_mul k).div_const 4).const_add 1
    have h := (hDd.rpow_const (p := 1 - p) (Or.inl hD.ne')).const_mul (-(2 / (k * (p - 1))))
    refine h.congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]
    field_simp_ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * (1 + k * x ^ 2 / 4) ^ (-p) := by
    intro x hx
    have hx' : 0 < x := hx
    have hD : 0 ≤ 1 + k * x ^ 2 / 4 := by positivity
    exact mul_nonneg hx'.le (Real.rpow_nonneg hD _)
  have hbase : Tendsto (fun η : ℝ => 1 + k * η ^ 2 / 4) atTop atTop := by
    have h1 : Tendsto (fun η : ℝ => k / 4 * η ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun η => ?_) h1
    have h0 : 0 ≤ k * η ^ 2 / 4 := by positivity
    have e : k / 4 * η ^ 2 = k * η ^ 2 / 4 := by ring
    linarith
  have hlim : Tendsto (fun η => -(2 / (k * (p - 1))) * (1 + k * η ^ 2 / 4) ^ (1 - p)) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hp1).comp hbase).const_mul (-(2 / (k * (p - 1))))
    rw [mul_zero] at h
    refine h.congr (fun η => ?_)
    simp only [Function.comp_apply]
    rw [show -(p - 1) = 1 - p by ring]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp

/-- Eqs. (12.4.6), (12.4.12), and (12.4.18) for constant density: with
`u = (μ₀/ρ₀)f′/(xη) = (μ₀/ρ₀)2Ck/(x(1 + kη²/4)²)` and `r = xη`, the momentum flux is
`J = ∫₀^∞ρ₀u²2πr dr = 2πρ₀x²∫₀^∞u²η dη = 16πμ₀²C²k/(3ρ₀)`, that is, `k = 3ρ₀J/(16πμ₀²C²)`. -/
theorem jet_momentum {ρo μo C k x : ℝ} (hρ : 0 < ρo) (hk : 0 < k) (hx : 0 < x) :
    2 * π * ρo * x ^ 2 * ∫ η in Ioi (0 : ℝ),
        (μo / ρo * (2 * C * k / (x * (1 + k * η ^ 2 / 4) ^ 2))) ^ 2 * η =
      16 * π * μo ^ 2 * C ^ 2 * k / (3 * ρo) := by
  have hρ' := hρ.ne'
  have hk' := hk.ne'
  have hx' := hx.ne'
  have e : ∀ η : ℝ, (μo / ρo * (2 * C * k / (x * (1 + k * η ^ 2 / 4) ^ 2))) ^ 2 * η =
      4 * μo ^ 2 * C ^ 2 * k ^ 2 / (ρo ^ 2 * x ^ 2) * (η * (1 + k * η ^ 2 / 4) ^ (-(4 : ℝ))) := by
    intro η
    have hD : 0 < 1 + k * η ^ 2 / 4 := by positivity
    have h4 : (1 + k * η ^ 2 / 4) ^ (4 : ℝ) = (1 + k * η ^ 2 / 4) ^ 4 := by
      have h := Real.rpow_natCast (1 + k * η ^ 2 / 4) 4
      rwa [Nat.cast_ofNat] at h
    rw [Real.rpow_neg hD.le, h4]
    generalize 1 + k * η ^ 2 / 4 = D
    ring
  simp_rw [e]
  rw [integral_mul_left, integral_jet hk (by norm_num : (1 : ℝ) < 4)]
  linear_combination
    (16 / 3 * π * μo ^ 2 * C ^ 2 * k * ρo⁻¹ * (ρo * ρo⁻¹) * (x * x⁻¹) ^ 2) * mul_inv_cancel₀ hk'
      + (16 / 3 * π * μo ^ 2 * C ^ 2 * k * ρo⁻¹ * (x * x⁻¹) ^ 2) * mul_inv_cancel₀ hρ'
      + (16 / 3 * π * μo ^ 2 * C ^ 2 * k * ρo⁻¹ * (x * x⁻¹ + 1)) * mul_inv_cancel₀ hx'

/-- Eq. (12.4.18) solved for `k`: `J = 16πμ₀²C²k/(3ρ₀)` gives `k = 3ρ₀J/(16πμ₀²C²)`. -/
theorem jet_k {ρo μo C k J : ℝ} (hρ : ρo ≠ 0) (hμ : μo ≠ 0) (hC : C ≠ 0)
    (hJ : J = 16 * π * μo ^ 2 * C ^ 2 * k / (3 * ρo)) :
    k = 3 * ρo * J / (16 * π * μo ^ 2 * C ^ 2) := by
  have hπ := Real.pi_pos.ne'
  rw [hJ]
  field_simp_ring

/-- Eqs. (12.4.19)–(12.4.20): with `k = 3ρ₀J/(16πμ₀²C²)`, the velocity is
`u = (μ₀/ρ₀)2Ck/(x(1 + kη²/4)²) = 3J/(8πμ₀Cx(1 + kη²/4)²)`, and, for incompressible flow,
`ρvr = −μ₀(f − ηf′) = (3ρ₀J/(16πμ₀C))η²(1 − kη²/4)/(1 + kη²/4)²`. -/
theorem jet_velocity {ρo μo C k J x η : ℝ} (hρ : ρo ≠ 0) (hμ : μo ≠ 0) (hC : C ≠ 0)
    (hk0 : 0 ≤ k) (hk : k = 3 * ρo * J / (16 * π * μo ^ 2 * C ^ 2)) :
    μo / ρo * (2 * C * k / (x * (1 + k * η ^ 2 / 4) ^ 2)) =
        3 * J / (8 * π * μo * C * x) * (1 / (1 + k * η ^ 2 / 4) ^ 2) ∧
      -(μo * (C * k * η ^ 2 / (1 + k * η ^ 2 / 4) - η * (2 * C * k * η / (1 + k * η ^ 2 / 4) ^ 2))) =
        3 * ρo * J / (16 * π * μo * C) * (η ^ 2 * (1 - k * η ^ 2 / 4) / (1 + k * η ^ 2 / 4) ^ 2) := by
  have hπ := Real.pi_pos.ne'
  have hD : 0 < 1 + k * η ^ 2 / 4 := by positivity
  have hD' := hD.ne'
  have hc : μo / ρo * (2 * C * k) = 3 * J / (8 * π * μo * C) := by
    rw [hk]
    field_simp_ring
  constructor
  · rw [show μo / ρo * (2 * C * k / (x * (1 + k * η ^ 2 / 4) ^ 2)) =
      μo / ρo * (2 * C * k) / (x * (1 + k * η ^ 2 / 4) ^ 2) by ring, hc]
    generalize 1 + k * η ^ 2 / 4 = D
    ring
  · have e : 3 * ρo * J / (16 * π * μo * C) = μo * C * k := by
      rw [hk]
      linear_combination (-(3 / 16) * ρo * J * π⁻¹ * μo⁻¹ * C⁻¹ * (C * C⁻¹)) * mul_inv_cancel₀ hμ
        + (-(3 / 16) * ρo * J * π⁻¹ * μo⁻¹ * C⁻¹) * mul_inv_cancel₀ hC
    rw [e]
    generalize hDdef : 1 + k * η ^ 2 / 4 = D
    have hD0 : D ≠ 0 := by
      rw [← hDdef]
      exact hD'
    linear_combination (μo * C * k * η ^ 2 * D⁻¹) * mul_inv_cancel₀ hD0
      + (μo * C * k * η ^ 2 * D⁻¹ ^ 2) * hDdef

/-- Eqs. (12.4.22)–(12.4.25), with the square restored in (12.4.24): on the flame,
`(Ỹ_{F,o} + Ỹ_{O,∞})u/u₀ = Ỹ_{O,∞}`, and `u = 3J/(8πμ₀Cx D²)` with `D = 1 + kη_f²/4` (12.4.19), so
`x_f = (1 + φ*)(3/(8π))(J/u₀)/(μ₀C D²)` with `φ* = Ỹ_{F,o}/Ỹ_{O,∞}`. -/
theorem jet_flame_shape {YFo YOinf uo J μo C x D u : ℝ} (hYO : 0 < YOinf)
    (huo : 0 < uo) (hμ : μo ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hflame : (YFo + YOinf) * u = YOinf * uo) (hu : u * (8 * π * μo * C * x * D ^ 2) = 3 * J) :
    x = (1 + YFo / YOinf) * (3 / (8 * π)) * (J / uo) / (μo * C * D ^ 2) := by
  have hπ := Real.pi_pos.ne'
  have hYO' := hYO.ne'
  have huo' := huo.ne'
  have hden : 8 * π * μo * C * D ^ 2 * YOinf * uo ≠ 0 := by
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have h8 : (8 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 hπ) hμ)
      hC) hD2) hYO') huo'
  have hx : x = 3 * J * (YFo + YOinf) / (8 * π * μo * C * D ^ 2 * YOinf * uo) := by
    rw [eq_div_iff hden]
    linear_combination (YFo + YOinf) * hu - (8 * π * μo * C * x * D ^ 2) * hflame
  rw [hx]
  field_simp_ring

/-- Eqs. (12.4.25)–(12.4.27): on the axis the flame height is
`x_{f,max} = (1 + φ*)(3/(8π))Q/(μ₀C)` with `Q = πr₀²ρ₀u₀`. With a fixed kinematic viscosity
`ν = μ₀/ρ₀` it grows linearly with `u₀` (laminar); with the turbulent viscosity `ν_T = c u₀r₀`,
`x_{f,max}/r₀` is independent of `u₀` (turbulent). -/
theorem jet_flame_height {φ ρo uo ro ν C c : ℝ} (hρ : ρo ≠ 0) (hν : ν ≠ 0) (hC : C ≠ 0)
    (hc : c ≠ 0) (huo : uo ≠ 0) (hro : ro ≠ 0) :
    (1 + φ) * (3 / (8 * π)) * (π * ro ^ 2 * ρo * uo) / (ν * ρo * C) =
        (1 + φ) * 3 * ro ^ 2 / (8 * ν * C) * uo ∧
      (1 + φ) * (3 / (8 * π)) * (π * ro ^ 2 * ρo * uo) / (c * uo * ro * ρo * C) / ro =
        (1 + φ) * 3 / (8 * c * C) := by
  have hπ := Real.pi_pos.ne'
  exact ⟨by field_simp_ring, by field_simp_ring⟩

/-- Eqs. (12.4.29)–(12.4.30): the fuel profile `y_F = A(1 + kη²/4)^{−2Sc}` has
`y_F′ = −A Sc kη(1 + kη²/4)^{−2Sc−1}` and satisfies `(C/Sc)ηy_F′ + fy_F = 0`, the integral of
(12.4.30), with `f = Ckη²/(1 + kη²/4)`. -/
theorem jet_fuel_profile {C k Sc A : ℝ} (hk : 0 ≤ k) (hSc : Sc ≠ 0) (η : ℝ) :
    HasDerivAt (fun η => A * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc)))
      (-(A * Sc * k * η * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc) - 1))) η ∧
    C / Sc * η * (-(A * Sc * k * η * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc) - 1)))
      + C * k * η ^ 2 / (1 + k * η ^ 2 / 4) * (A * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc))) = 0 := by
  have hD : 0 < 1 + k * η ^ 2 / 4 := by positivity
  have hD' := hD.ne'
  have hq : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
  have hDd : HasDerivAt (fun η => 1 + k * η ^ 2 / 4) (k * (2 * η) / 4) η :=
    ((hq.const_mul k).div_const 4).const_add 1
  constructor
  · exact ((hDd.rpow_const (p := -(2 * Sc)) (Or.inl hD')).const_mul A).congr_deriv (by ring)
  · rw [Real.rpow_sub_one hD']
    field_simp_ring

/-- Eqs. (12.4.31)–(12.4.32) for constant density: with `u = 3J/(8πμ₀Cx(1 + kη²/4)²)` and
`Y_F = (A/x)(1 + kη²/4)^{−2Sc}`, the fuel flux is
`I = 2πρ₀x²∫₀^∞uY_Fη dη = 3ρ₀JA/(2μ₀Ck(1 + 2Sc))`; with `k = 3ρ₀J/(16πμ₀²C²)` this is
`8πμ₀CA/(1 + 2Sc)`, so `A = (1 + 2Sc)I/(8πμ₀C)`. -/
theorem jet_fuel_flux {ρo μo C k J Sc A x : ℝ} (hμ : μo ≠ 0) (hC : C ≠ 0)
    (hk : 0 < k) (hSc : 0 < Sc) (hx : 0 < x) :
    2 * π * ρo * x ^ 2 * ∫ η in Ioi (0 : ℝ), 3 * J / (8 * π * μo * C * x * (1 + k * η ^ 2 / 4) ^ 2)
        * (A / x * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc))) * η =
      3 * ρo * J * A / (2 * μo * C * k * (1 + 2 * Sc)) := by
  have hπ := Real.pi_pos.ne'
  have hx' := hx.ne'
  have hk' := hk.ne'
  have hS1 : (1 : ℝ) + 2 * Sc ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * Sc).ne'
  have hS2 : (2 : ℝ) + 2 * Sc - 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 + 2 * Sc - 1).ne'
  have e : ∀ η : ℝ, 3 * J / (8 * π * μo * C * x * (1 + k * η ^ 2 / 4) ^ 2)
      * (A / x * (1 + k * η ^ 2 / 4) ^ (-(2 * Sc))) * η =
      3 * J * A / (8 * π * μo * C * x ^ 2) * (η * (1 + k * η ^ 2 / 4) ^ (-(2 + 2 * Sc))) := by
    intro η
    have hD : 0 < 1 + k * η ^ 2 / 4 := by positivity
    have hD' := hD.ne'
    have h2 : (1 + k * η ^ 2 / 4) ^ (-(2 + 2 * Sc)) =
        (1 + k * η ^ 2 / 4) ^ (-(2 * Sc)) / (1 + k * η ^ 2 / 4) ^ 2 := by
      rw [show -(2 + 2 * Sc) = -(2 * Sc) - 2 by ring, Real.rpow_sub hD, Real.rpow_two]
    rw [h2]
    field_simp_ring
  simp_rw [e]
  rw [integral_mul_left, integral_jet hk (by linarith : (1 : ℝ) < 2 + 2 * Sc)]
  field_simp_ring

/-- Eqs. (12.4.33)–(12.4.36), the lifted flame: if at the stabilization point the flow speed is the
stoichiometric flame speed, `s = a/(x_L D²)`, and the fuel fraction is stoichiometric,
`Y = b/(x_L D^{2Sc})`, where `D = 1 + kη_L²/4`, `a = 3J/(8πμ₀C)`, and `b = (1 + 2Sc)I/(8πμ₀C)`, then
`D² = (aY/(bs))^{−1/(Sc−1)}` and `x_L = (a/s)(aY/(bs))^{1/(Sc−1)}`. -/
theorem lifted_flame {a b s Y Sc xL D : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hY : 0 < Y)
    (hxL : 0 < xL) (hD : 0 < D) (hSc : Sc ≠ 1) (hu : s = a / (xL * D ^ 2))
    (hy : Y = b / (xL * D ^ (2 * Sc))) :
    D ^ 2 = (a * Y / (b * s)) ^ (-1 / (Sc - 1)) ∧
      xL = a / s * (a * Y / (b * s)) ^ (1 / (Sc - 1)) := by
  have hSc1 : Sc - 1 ≠ 0 := sub_ne_zero.mpr hSc
  have ha' := ha.ne'
  have hs' := hs.ne'
  have hxL' := hxL.ne'
  have hD' := hD.ne'
  have hX : 0 < a * Y / (b * s) := by positivity
  have hD2 : 0 < D ^ 2 := by positivity
  have hDS : 0 < D ^ (2 * Sc) := Real.rpow_pos_of_pos hD _
  have hlog2 : Real.log (D ^ 2) = 2 * Real.log D := by exact_mod_cast Real.log_pow D 2
  have l1 : Real.log s = Real.log a - Real.log xL - 2 * Real.log D := by
    rw [hu, Real.log_div ha.ne' (mul_pos hxL hD2).ne', Real.log_mul hxL.ne' hD2.ne', hlog2]
    ring
  have l2 : Real.log Y = Real.log b - Real.log xL - 2 * Sc * Real.log D := by
    rw [hy, Real.log_div hb.ne' (mul_pos hxL hDS).ne', Real.log_mul hxL.ne' hDS.ne',
      Real.log_rpow hD]
    ring
  have lX : Real.log (a * Y / (b * s)) =
      Real.log a + Real.log Y - Real.log b - Real.log s := by
    rw [Real.log_div (mul_pos ha hY).ne' (mul_pos hb hs).ne', Real.log_mul ha.ne' hY.ne',
      Real.log_mul hb.ne' hs.ne']
    ring
  have key : 2 * Real.log D = Real.log (a * Y / (b * s)) * (-1 / (Sc - 1)) := by
    rw [lX, l1, l2]
    field_simp_ring
  have hD2e : D ^ 2 = (a * Y / (b * s)) ^ (-1 / (Sc - 1)) := by
    rw [Real.rpow_def_of_pos hX, ← key, ← hlog2, Real.exp_log hD2]
  refine ⟨hD2e, ?_⟩
  have hXr : 0 < (a * Y / (b * s)) ^ (1 / (Sc - 1)) := Real.rpow_pos_of_pos hX _
  have hXr' := hXr.ne'
  have hx1 : xL = a / (s * D ^ 2) := by
    rw [hu]
    field_simp_ring
  rw [hx1, hD2e, show -1 / (Sc - 1) = -(1 / (Sc - 1)) by ring, Real.rpow_neg hX.le]
  field_simp_ring

/-- Eq. (12.4.37): `x_L ∝ u₀^{(2Sc−1)/(Sc−1)}` increases with `u₀` exactly when
`(2Sc − 1)/(Sc − 1) > 0`, that is, for `Sc > 1` or `Sc < 1/2`; it decreases for `1/2 < Sc < 1`. -/
theorem liftoff_exponent_sign {Sc : ℝ} (hSc : Sc ≠ 1) :
    0 < (2 * Sc - 1) / (Sc - 1) ↔ (1 < Sc ∨ Sc < 1 / 2) := by
  have hSc1 : Sc - 1 ≠ 0 := sub_ne_zero.mpr hSc
  have hSc2 : 1 - Sc ≠ 0 := sub_ne_zero.mpr (Ne.symm hSc)
  constructor
  · intro h
    have e : 2 * Sc - 1 = (2 * Sc - 1) / (Sc - 1) * (Sc - 1) := by field_simp_ring
    rcases lt_or_gt_of_ne hSc with h1 | h1
    · right
      have h2 : (2 * Sc - 1) / (Sc - 1) * (Sc - 1) < 0 := mul_neg_of_pos_of_neg h (by linarith)
      linarith
    · left
      exact h1
  · rintro (h | h)
    · exact div_pos (by linarith) (by linarith)
    · have e : (2 * Sc - 1) / (Sc - 1) = (1 - 2 * Sc) / (1 - Sc) := by
        rw [div_eq_div_iff hSc1 hSc2]
        ring
      rw [e]
      exact div_pos (by linarith) (by linarith)

/-- Eqs. (12.4.36), (12.4.38), and (12.4.39): for `Sc > 1` the lifted state has
`1 + kη_L²/4 = X^{−1/(2(Sc−1))} ≥ 1` exactly when `X ≤ 1`, where
`X = 3Y_{F,st}u₀/((2Sc + 1)Y_{F,o}s_{u,st})`; so a stabilized lifted flame exists only for
`u₀ ≤ u_{o,BO} = (2Sc + 1)s_{u,st}Y_{F,o}/(3Y_{F,st})`. -/
theorem blowout_condition {X Sc : ℝ} (hX : 0 < X) (hSc : 1 < Sc) :
    1 ≤ X ^ (-1 / (Sc - 1)) ↔ X ≤ 1 := by
  have he : -1 / (Sc - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  constructor
  · intro h
    by_contra hX1
    push_neg at hX1
    exact absurd h (not_le.2 (Real.rpow_lt_one_of_one_lt_of_neg hX1 he))
  · intro h
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX h he.le

/-- Eq. (12.4.39): `3Yu₀/((2Sc + 1)s) ≤ 1` exactly when `u₀ ≤ (2Sc + 1)s/(3Y)`. -/
theorem blowout_velocity {Y uo s Sc : ℝ} (hY : 0 < Y) (hs : 0 < s) (hSc : 0 < Sc) :
    3 * Y * uo / ((2 * Sc + 1) * s) ≤ 1 ↔ uo ≤ (2 * Sc + 1) * s / (3 * Y) := by
  have hd : 0 < (2 * Sc + 1) * s := by positivity
  have h3 : 0 < 3 * Y := by positivity
  rw [div_le_one hd]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_nonneg.2 h3.le)
    have e1 : 3 * Y * uo * (3 * Y)⁻¹ = uo := by field_simp_ring
    rw [e1] at h1
    rw [div_eq_mul_inv]
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h h3.le
    have e1 : 3 * Y * ((2 * Sc + 1) * s / (3 * Y)) = (2 * Sc + 1) * s := by field_simp_ring
    rw [e1] at h1
    linarith

/-! ### Supersonic flat plate, Section 12.5 -/

/-- Eqs. (12.5.5)–(12.5.7): in `ξ = f′`, the coupling function obeys `d²β/dξ² = −2H̃`; with
`β(0) = β_s` and `β(1) = β_∞` it is `β = β_s + [(β_∞ − β_s) + H̃]ξ − H̃ξ²` on `[0, 1]`. -/
theorem supersonic_coupling {β β1 : ℝ → ℝ} {H βs βinf : ℝ}
    (hβ : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt β (β1 ξ) ξ)
    (hβ1 : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt β1 (-2 * H) ξ) (h0 : β 0 = βs) (h1 : β 1 = βinf) :
    ∀ ξ ∈ Icc (0 : ℝ) 1, β ξ = βs + ((βinf - βs) + H) * ξ - H * ξ ^ 2 := by
  have hq : ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ => ξ ^ 2) (2 * ξ) ξ := fun ξ => by
    simpa using hasDerivAt_pow 2 ξ
  have hg : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ => β ξ + H * ξ ^ 2) (β1 ξ + H * (2 * ξ)) ξ :=
    fun ξ hξ => (hβ ξ hξ).add ((hq ξ).const_mul H)
  have hg' : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ => β1 ξ + H * (2 * ξ)) 0 ξ := by
    intro ξ hξ
    have h2 : HasDerivAt (fun ξ : ℝ => H * (2 * ξ)) (H * (2 * 1)) ξ :=
      ((hasDerivAt_id' ξ).const_mul 2).const_mul H
    exact ((hβ1 ξ hξ).add h2).congr_deriv (by ring)
  intro ξ hξ
  have h := affine_interp_of_deriv2_zero (by norm_num : (0 : ℝ) < 1) hg hg' ξ hξ
  simp only [h0, h1] at h
  linear_combination h

/-- Eq. (12.5.8): with both coupling functions given by (12.5.7) with the same `H̃`, the flame
(`Ỹ_O = Ỹ_F = 0`) still lies at `f′(η_f) = Ỹ_{F,s}/(Ỹ_{F,s} + Ỹ_{O,∞}) = Z*`, and
`T̃_f − T̃_s = [(Ỹ_{O,∞} + T̃_∞ − T̃_s) + H̃]Z* − H̃(Z*)²`. -/
theorem supersonic_flame {YFs YOinf Ts Tinf H Tf F : ℝ} (hY : YFs + YOinf ≠ 0)
    (hO : Tf = Ts + ((YOinf + Tinf - Ts) + H) * F - H * F ^ 2)
    (hF : Tf = (YFs + Ts) + ((-YFs + Tinf - Ts) + H) * F - H * F ^ 2) :
    F = YFs / (YFs + YOinf) ∧
      Tf - Ts = ((YOinf + Tinf - Ts) + H) * (YFs / (YFs + YOinf)) - H * (YFs / (YFs + YOinf)) ^ 2 := by
  have hF' : F = YFs / (YFs + YOinf) := by
    rw [eq_div_iff hY]
    linear_combination hF - hO
  refine ⟨hF', ?_⟩
  rw [← hF']
  linarith

/-- Eq. (12.5.11): the frozen profile `T̃₀(ξ) = T̃_s − (β − H̃)ξ − H̃ξ²` satisfies `T̃₀″ = −2H̃`,
`T̃₀(0) = T̃_s`, and `T̃₀(1) = T̃_s − β = T̃_∞`; its wall gradient `−(β − H̃)` changes sign at
`β = H̃`. -/
theorem supersonic_frozen (Ts βT H ξ : ℝ) :
    HasDerivAt (fun ξ => Ts - (βT - H) * ξ - H * ξ ^ 2) (-(βT - H) - H * (2 * ξ)) ξ ∧
      HasDerivAt (fun ξ => -(βT - H) - H * (2 * ξ)) (-2 * H) ξ ∧
      Ts - (βT - H) * 0 - H * 0 ^ 2 = Ts ∧ Ts - (βT - H) * 1 - H * 1 ^ 2 = Ts - βT := by
  have hq : HasDerivAt (fun ξ : ℝ => ξ ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
  refine ⟨?_, ?_, by ring, by ring⟩
  · exact (((hasDerivAt_id' ξ).const_mul (βT - H)).const_sub Ts |>.sub (hq.const_mul H)).congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' ξ).const_mul 2).const_mul H).const_sub (-(βT - H))).congr_deriv
      (by ring)

/-- Eq. (12.5.13): `x_I ∝ M(β − cM²)²` with `c = (γ − 1)T̃∞/2` has derivative
`(β − cM²)(β − 5cM²)`, which vanishes at `M² = β/(5c)`, that is, `M = {(2β/5)/[(γ − 1)T̃∞]}^{1/2}`,
where the value is `M(4β/5)²`. -/
theorem ignition_distance_deriv (βT c M : ℝ) :
    HasDerivAt (fun M => M * (βT - c * M ^ 2) ^ 2) ((βT - c * M ^ 2) * (βT - 5 * c * M ^ 2)) M ∧
      (5 * c * M ^ 2 = βT → M * (βT - c * M ^ 2) ^ 2 = M * (4 * βT / 5) ^ 2) := by
  have hq : HasDerivAt (fun M : ℝ => M ^ 2) (2 * M) M := by simpa using hasDerivAt_pow 2 M
  have h1 : HasDerivAt (fun M => βT - c * M ^ 2) (-(c * (2 * M))) M := (hq.const_mul c).const_sub βT
  have e : (fun M => M * (βT - c * M ^ 2) ^ 2) =
      fun M => M * ((βT - c * M ^ 2) * (βT - c * M ^ 2)) := by
    funext M
    ring
  constructor
  · rw [e]
    exact ((hasDerivAt_id' M).mul (h1.mul h1)).congr_deriv (by ring)
  · intro h
    have e2 : βT - c * M ^ 2 = 4 * βT / 5 := by linarith
    rw [e2]

/-- Eq. (12.5.13): on the plate-ignition branch `cM² ≤ β`, the ignition distance
`M(β − cM²)²` is largest at `M*` with `5cM*² = β`. -/
theorem ignition_distance_max {c m M : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hMb : c * M ^ 2 ≤ 5 * c * m ^ 2) :
    M * (5 * c * m ^ 2 - c * M ^ 2) ^ 2 ≤ m * (5 * c * m ^ 2 - c * m ^ 2) ^ 2 := by
  have hM2 : M ^ 2 ≤ 5 * m ^ 2 := by nlinarith
  have key : m * (5 * c * m ^ 2 - c * m ^ 2) ^ 2 - M * (5 * c * m ^ 2 - c * M ^ 2) ^ 2 =
      c ^ 2 * ((M - m) ^ 2 * (16 * m ^ 3 + 7 * m ^ 2 * M - 2 * m * M ^ 2 - M ^ 3)) := by ring
  have hq : 0 ≤ 16 * m ^ 3 + 7 * m ^ 2 * M - 2 * m * M ^ 2 - M ^ 3 := by
    nlinarith [mul_nonneg hm (sub_nonneg.2 hM2), mul_nonneg hM (sub_nonneg.2 hM2),
      pow_nonneg hm 3, mul_nonneg (sq_nonneg m) hM]
  have h := mul_nonneg (sq_nonneg c) (mul_nonneg (sq_nonneg (M - m)) hq)
  linarith

/-! ### Natural convection, Section 12.6 -/

/-- Eqs. (12.6.13)–(12.6.18), with the decay exponent of the vertical case corrected: with
`n = 1 − m`, the vertical plate (`s → ∞`) requires `4m − 1 = 0`, so `m = 1/4`, the fourth term of
(12.6.14) decays as `s^{5m−2} = s^{−3/4}`, and (12.6.16) has coefficients `1 − 2m = 1/2` and
`1 − m = 3/4`; the horizontal plate (`s → 0`) requires `5m − 2 = 0`, so `m = 2/5`, the fifth term
decays as `s^{4m−1} = s^{3/5}`, and (12.6.18) has coefficients `1/5`, `3/5`, and `2/5`. -/
theorem natural_convection_exponents :
    (∀ m : ℝ, 4 * m - 1 = 0 → m = 1 / 4 ∧ 5 * m - 2 = -(3 / 4) ∧ 1 - 2 * m = 1 / 2 ∧
      1 - m = 3 / 4) ∧
    (∀ m : ℝ, 5 * m - 2 = 0 → m = 2 / 5 ∧ 4 * m - 1 = 3 / 5 ∧ 1 - 2 * m = 1 / 5 ∧
      1 - m = 3 / 5) ∧
    Tendsto (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ => s ^ (3 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun m h => ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun m h => ⟨by linarith, by linarith, by linarith, by linarith⟩,
    tendsto_rpow_neg_atTop (by norm_num), ?_⟩
  have h : Tendsto (fun s : ℝ => s ^ (3 / 5 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (3 / 5 : ℝ))) :=
    (Real.continuousAt_rpow_const 0 (3 / 5) (Or.inr (by norm_num))).tendsto
  rw [Real.zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0)] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Eq. (12.6.20): for an isobaric ideal gas (`ρT = ρ∞T∞`), `(ρ − ρ∞)/ρ = (T∞ − T)/T∞` exactly,
which is the relation used in place of the Boussinesq approximation. -/
theorem isobaric_density {ρ ρinf T Tinf : ℝ} (hρ : ρ ≠ 0) (hT : Tinf ≠ 0)
    (h : ρ * T = ρinf * Tinf) : (ρ - ρinf) / ρ = (Tinf - T) / Tinf := by
  rw [div_eq_div_iff hρ hT]
  linear_combination h

/-- Eq. (12.6.20): for `ρ(T) = ρ∞T∞/T`, the expansion coefficient `−(1/ρ)(∂ρ/∂T)_p` is `1/T`. -/
theorem thermal_expansion_ideal {ρinf Tinf T : ℝ} (hT : T ≠ 0) (hρ : ρinf * Tinf ≠ 0) :
    HasDerivAt (fun T => ρinf * Tinf / T) (-(ρinf * Tinf) / T ^ 2) T ∧
      -(1 / (ρinf * Tinf / T)) * (-(ρinf * Tinf) / T ^ 2) = 1 / T := by
  constructor
  · have h := (hasDerivAt_inv hT).const_mul (ρinf * Tinf)
    have e : (fun T => ρinf * Tinf / T) = fun T => ρinf * Tinf * T⁻¹ := by
      funext T
      ring
    rw [e]
    exact h.congr_deriv (by ring)
  · have hρ1 : ρinf ≠ 0 := left_ne_zero_of_mul hρ
    have hT1 : Tinf ≠ 0 := right_ne_zero_of_mul hρ
    field_simp_ring

end LawCP.BoundaryLayer
