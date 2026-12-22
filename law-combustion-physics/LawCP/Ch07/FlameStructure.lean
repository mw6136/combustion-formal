import LawCP.Basic

/-!
# The standard premixed flame (Law, Sections 7.2–7.8)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes the standard premixed flame of Sections 7.2–7.8: the phenomenological,
integral, Frank-Kamenetskii, and asymptotic analyses of its structure, the relations used to
determine laminar flame speeds, the overall reaction order and activation energy, and the
two-step methane flame. `LawCP.Ch07.Governing` adds the governing equations, boundary
conditions, and matching.

## Main results

* `adiabatic_flame_temperature`, `phenomenological_scaling`, `flame_speed_pressure` —
  Section 7.2: adiabatic flame temperature and the phenomenological scalings,
  Eqs. (7.2.5)–(7.2.14).
* `coupling_function_le1`, `flame_temperature_at_infinity`, `cold_boundary_difficulty` —
  Section 7.3: the coupling function, Eqs. (7.3.10)–(7.3.12), and the cold-boundary difficulty.
* `integral_eigenvalue`, `integral_burning_flux`, `frank_kamenetskii` — Section 7.4: the integral
  analysis, Eqs. (7.4.1)–(7.4.16), and the Frank-Kamenetskii solution, Eqs. (7.4.17)–(7.4.34).
* `outer_preheat`, `inner_coupling`, `structure_eigenvalue`, `laminar_flame_eigenvalue`,
  `burning_flux_ratio` — Section 7.5: the outer solutions, the inner coupling function, and the
  reaction-zone eigenvalue `Δ° = 1`, Eqs. (7.5.44)–(7.5.51), proved from the structure equation
  and its matching conditions; the flame-temperature dependence, Eqs. (7.5.52)–(7.5.55).
* `bunsen_average`, `bomb_mass_balance`, `bomb_radius_deriv`, `consumption_speed` — Section 7.6:
  flame-speed measurement relations, Eqs. (7.6.1)–(7.6.11), including the pressure-history
  method, Eqs. (7.6.4)–(7.6.9).
* `overall_reaction_order`, `overall_activation_energy` — Section 7.7: the overall reaction
  order, Eq. (7.7.1), and activation energy, Eq. (7.7.2).
* `two_step_activation` — Section 7.8: the equivalent activation energy of the two-step methane
  flame, Eqs. (7.8.3)–(7.8.4), computed exactly; the printed forms replace `T₀ − T_u` by
  `T_b° − T_u` (see the corrigendum in the README).
-/

namespace LawCP.PremixedFlame

open Real Filter Topology Set

/-! ### Section 7.2 -/

/-- Eqs. (7.2.3)–(7.2.4): `c_p(T_b° − T_u) = q_c Y_u` gives `T_b° = T_ad = T_u + q_c Y_u/c_p`. -/
theorem adiabatic_flame_temperature {cp Tb Tu qc Yu : ℝ} (hcp : cp ≠ 0)
    (h : cp * (Tb - Tu) = qc * Yu) : Tb = Tu + qc * Yu / cp := by
  have h1 : qc * Yu / cp = Tb - Tu := by
    rw [div_eq_iff hcp]
    linear_combination -h
  linarith

/-- Eqs. (7.2.5)–(7.2.11), with the order-of-magnitude relations taken as equalities:
`f°ℓ_D° = λ/c_p` (7.2.6), `f° = w_b°ℓ_R°` (7.2.7) and `ℓ_R°/ℓ_D° = Ze⁻¹` (7.2.5) give
`(f°)² = (λ/c_p)w_b°/Ze` (7.2.8), `(ℓ_D°)² = (λ/c_p)Ze/w_b°` (7.2.9), and `f°/ℓ_D° = w_b°/Ze`
(7.2.11). Here `k = λ/c_p`. -/
theorem phenomenological_scaling {f lD lR k w Ze : ℝ} (hw : w ≠ 0) (hZe : Ze ≠ 0) (hlD : lD ≠ 0)
    (hD : f * lD = k) (hR : f = w * lR) (hZ : lR * Ze = lD) :
    f ^ 2 = k * w / Ze ∧ lD ^ 2 = k * Ze / w ∧ f / lD = w / Ze := by
  have hf : f * Ze = w * lD := by rw [hR]; linear_combination w * hZ
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hZe]; linear_combination f * hf + w * hD
  · rw [eq_div_iff hw]; linear_combination Ze * hD - lD * hf
  · rw [div_eq_div_iff hlD hZe]; exact hf

/-- Eqs. (7.2.12)–(7.2.14): with `w_b° = C pⁿ e^{−T_a/T_b°}` (written `C pⁿ E`) and `ρ_u = ρ₁p`, the flame
speed `s_u° = f°/ρ_u = [(λ/c_p)w_b°/Ze]^{1/2}/ρ_u` varies as `p^{n/2 − 1}`. -/
theorem flame_speed_pressure {k C E Ze ρ1 p n : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hZe : 0 < Ze) (hρ1 : 0 < ρ1) (hp : 0 < p) :
    Real.sqrt (k * (C * p ^ n * E) / Ze) / (ρ1 * p) =
      Real.sqrt (k * C * E / Ze) / ρ1 * p ^ (n / 2 - 1) := by
  have e1 : k * (C * p ^ n * E) / Ze = k * C * E / Ze * p ^ n := by ring
  have hρ0 : ρ1 ≠ 0 := hρ1.ne'
  have hp0 : p ≠ 0 := hp.ne'
  rw [e1, Real.sqrt_mul (by positivity) (p ^ n)]
  have e2 : Real.sqrt (p ^ n) = p ^ (n / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [e2, Real.rpow_sub_one hp0]
  field_simp_ring

/-- After Eq. (7.2.14): for a second-order reaction (`n = 2`), `p^{n/2 − 1} = 1`, so `s_u°` is
independent of pressure. -/
theorem flame_speed_second_order (p : ℝ) : p ^ ((2 : ℝ) / 2 - 1) = 1 := by
  norm_num

/-! ### Section 7.3 -/

/-- Eqs. (7.3.10)–(7.3.12): for `Le = 1` the integrated equation
`(T̃ + Ỹ) − d(T̃ + Ỹ)/dx̃ = T̃_u + 1 = T̃_b°` makes `G = T̃ + Ỹ − T̃_b°` satisfy `G' = G`; boundedness as
`x̃ → ∞` forces `T̃ + Ỹ = T̃_b°` everywhere. -/
theorem coupling_function_le1 {T Y dT dY : ℝ → ℝ} {Tb L : ℝ}
    (hT : ∀ x, HasDerivAt T (dT x) x) (hY : ∀ x, HasDerivAt Y (dY x) x)
    (h : ∀ x, (T x + Y x) - (dT x + dY x) = Tb)
    (hlim : Tendsto (fun x => T x + Y x - Tb) atTop (𝓝 L)) :
    ∀ x, T x + Y x = Tb := by
  have hG : ∀ x, HasDerivAt (fun x => T x + Y x - Tb) (T x + Y x - Tb) x := by
    intro x
    refine (((hT x).add (hY x)).sub_const Tb).congr_deriv ?_
    linarith [h x]
  intro x
  have := (eq_zero_of_deriv_eq_self hG hlim x : T x + Y x - Tb = 0)
  linarith

/-- Eq. (7.3.11): evaluating (7.3.10) at `x̃ = ∞`, where the gradients vanish, gives the
adiabatic flame temperature `T̃_b° = 1 + T̃_u`. -/
theorem flame_temperature_at_infinity {T Y dT dY : ℝ → ℝ} {Tu Tb Le : ℝ}
    (h : ∀ x, (T x + Y x) - (dT x + dY x / Le) = Tu + 1)
    (hT : Tendsto T atTop (𝓝 Tb)) (hY : Tendsto Y atTop (𝓝 0))
    (hdT : Tendsto dT atTop (𝓝 0)) (hdY : Tendsto dY atTop (𝓝 0)) :
    Tb = Tu + 1 := by
  have hlim : Tendsto (fun x => (T x + Y x) - (dT x + dY x / Le)) atTop
      (𝓝 ((Tb + 0) - (0 + 0 / Le))) := (hT.add hY).sub (hdT.add (hdY.div_const Le))
  have hconst : Tendsto (fun _ : ℝ => Tu + 1) atTop (𝓝 ((Tb + 0) - (0 + 0 / Le))) :=
    hlim.congr fun x => h x
  have := tendsto_nhds_unique tendsto_const_nhds hconst
  simp only [add_zero, zero_div, sub_zero] at this
  linarith

/-- Section 7.3.2, the cold boundary difficulty: Eq. (7.3.4) cannot hold at `x̃ = −∞` with
`T̃ → T̃_u > 0`, `Ỹ → 1` and vanishing derivatives, since the left side tends to `0` while the
reaction term tends to `−Da_C e^{−T̃_a/T̃_u} ≠ 0`. -/
theorem cold_boundary_difficulty {T Y dT d2T : ℝ → ℝ} {Da Ta Tu : ℝ} (hDa : Da ≠ 0) (hTu : Tu ≠ 0)
    (h : ∀ x, d2T x - dT x = -Da * Y x * Real.exp (-Ta * (T x)⁻¹))
    (hT : Tendsto T atBot (𝓝 Tu)) (hY : Tendsto Y atBot (𝓝 1))
    (hdT : Tendsto dT atBot (𝓝 0)) (hd2T : Tendsto d2T atBot (𝓝 0)) : False := by
  have hL : Tendsto (fun x => d2T x - dT x) atBot (𝓝 (0 - 0)) := hd2T.sub hdT
  have hinv : Tendsto (fun x => -Ta * (T x)⁻¹) atBot (𝓝 (-Ta * Tu⁻¹)) :=
    (hT.inv₀ hTu).const_mul (-Ta)
  have hexp : Tendsto (fun x => Real.exp (-Ta * (T x)⁻¹)) atBot (𝓝 (Real.exp (-Ta * Tu⁻¹))) :=
    (Real.continuous_exp.tendsto _).comp hinv
  have hR : Tendsto (fun x => -Da * Y x * Real.exp (-Ta * (T x)⁻¹)) atBot
      (𝓝 (-Da * 1 * Real.exp (-Ta * Tu⁻¹))) := (hY.const_mul (-Da)).mul hexp
  have hL' : Tendsto (fun x => -Da * Y x * Real.exp (-Ta * (T x)⁻¹)) atBot (𝓝 (0 - 0)) :=
    hL.congr fun x => h x
  have := tendsto_nhds_unique hR hL'
  have hne : -Da * 1 * Real.exp (-Ta * Tu⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hDa) one_ne_zero) (Real.exp_pos _).ne'
  exact hne (by rw [this, sub_self])

/-! ### Section 7.4: approximate analyses -/

/-- Eqs. (7.4.1)–(7.4.6): with `dT̃/dx̃ = 1` and `dT̃/dx̃ + Le⁻¹ dỸ/dx̃ = 0` at `x̃_f⁻`, the thicknesses
`ℓ̃_T = 1/(dT̃/dx̃)` and `ℓ̃_M = −1/(dỸ/dx̃)` satisfy `ℓ̃_T = 1` and `ℓ̃_T/ℓ̃_M = Le`. -/
theorem integral_thicknesses {dT dY Le : ℝ} (hLe : Le ≠ 0) (h741 : dT = 1)
    (h742 : dT + dY / Le = 0) : 1 / dT = 1 ∧ (1 / dT) / (-1 / dY) = Le := by
  have hdY : dY = -Le := by
    have : dY / Le = -1 := by linarith
    rw [div_eq_iff hLe] at this
    linarith
  rw [h741, hdY, neg_div_neg_eq]
  constructor
  · norm_num
  · field_simp_ring

/-- Eqs. (7.4.9)–(7.4.13): with `Ỹ_av = ℓ̃_R/ℓ̃_M` (7.4.11), `ℓ̃_R = Ze⁻¹` (7.4.12) and `ℓ̃_M = Le⁻¹`
(7.4.5)–(7.4.6), the reaction-zone balance `Da_C Ỹ_av e^{−Ar} ℓ̃_R = 1` (7.4.9) becomes
`Le Da_C e^{−Ar}/Ze² = 1` (7.4.13). -/
theorem integral_eigenvalue {Da Ze Le Yav lR lM Ar : ℝ} (hZe : Ze ≠ 0)
    (h749 : Da * Yav * Real.exp (-Ar) * lR = 1) (h7411 : Yav = lR / lM) (h7412 : lR = 1 / Ze)
    (hM : lM = 1 / Le) : Le * Da * Real.exp (-Ar) / Ze ^ 2 = 1 := by
  rw [h7411, h7412, hM] at h749
  rw [← h749]
  field_simp_ring

/-- Eqs. (7.4.14)–(7.4.16): with `Da_C = (λ/c_p)B_C/(f°)²` (7.3.6), Eq. (7.4.13) gives
`(f°)² = (λ/c_p)Le B_C e^{−Ar}/Ze²`, so `f°(Le) = √Le f°(Le = 1)`. Here `k = λ/c_p`. -/
theorem integral_burning_flux {f k B Le Ze Ar : ℝ} (hf : f ≠ 0) (hZe : Ze ≠ 0)
    (h : Le * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 2 = 1) :
    f ^ 2 = k * Le * B * Real.exp (-Ar) / Ze ^ 2 := by
  have e : k * Le * B * Real.exp (-Ar) / Ze ^ 2
      = f ^ 2 * (Le * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 2) := by field_simp_ring
  rw [h, mul_one] at e
  exact e.symm

/-- Eq. (7.4.15): `√(k Le B e^{−Ar}/Ze²) = √Le · √(k B e^{−Ar}/Ze²)`. -/
theorem burning_flux_lewis {k B Le Ze Ar : ℝ} (hLe : 0 ≤ Le) :
    Real.sqrt (k * Le * B * Real.exp (-Ar) / Ze ^ 2)
      = Real.sqrt Le * Real.sqrt (k * B * Real.exp (-Ar) / Ze ^ 2) := by
  rw [← Real.sqrt_mul hLe]
  congr 1
  ring

/-- Eqs. (7.4.17)–(7.4.19): in the preheat zone `T̃'' − T̃' = 0`; with `T̃ → T̃_u` and `T̃' → 0` as
`x̃ → −∞`, `dT̃/dx̃ = T̃ − T̃_u`. -/
theorem preheat_gradient {T dT : ℝ → ℝ} {Tu : ℝ} (hT : ∀ x, HasDerivAt T (dT x) x)
    (hdT : ∀ x, HasDerivAt dT (dT x) x) (hlimT : Tendsto T atBot (𝓝 Tu))
    (hlimdT : Tendsto dT atBot (𝓝 0)) : ∀ x, dT x = T x - Tu := by
  have hz : ∀ x, HasDerivAt (fun x => dT x - T x) 0 x := fun x =>
    ((hdT x).sub (hT x)).congr_deriv (by ring)
  have hc : ∀ x, dT x - T x = dT 0 - T 0 := fun x =>
    eq_of_hasDerivAt_zero' (f := fun x => dT x - T x) hz x 0
  have hlim : Tendsto (fun x => dT x - T x) atBot (𝓝 (0 - Tu)) := hlimdT.sub hlimT
  have hconst : Tendsto (fun _ : ℝ => dT 0 - T 0) atBot (𝓝 (0 - Tu)) := hlim.congr fun x => hc x
  have h0 := tendsto_nhds_unique tendsto_const_nhds hconst
  intro x
  linarith [hc x]

/-- Eqs. (7.4.22)–(7.4.23): in the reaction zone `dT̃/dx̃ + Le⁻¹dỸ/dx̃ = 0`; with `Ỹ = 0` where
`T̃ = T̃_b°`, `Ỹ_in = Le(T̃_b° − T̃_in)`. -/
theorem reaction_zone_concentration {T Y dT dY : ℝ → ℝ} {Le Tb x0 : ℝ} (hLe : Le ≠ 0)
    (hT : ∀ x, HasDerivAt T (dT x) x) (hY : ∀ x, HasDerivAt Y (dY x) x)
    (h : ∀ x, dT x + dY x / Le = 0) (hY0 : Y x0 = 0) (hT0 : T x0 = Tb) :
    ∀ x, Y x = Le * (Tb - T x) := by
  have hz : ∀ x, HasDerivAt (fun x => T x + Y x / Le) 0 x := fun x =>
    ((hT x).add ((hY x).div_const Le)).congr_deriv (h x)
  intro x
  have hc : T x + Y x / Le = T x0 + Y x0 / Le :=
    eq_of_hasDerivAt_zero' (f := fun x => T x + Y x / Le) hz x x0
  rw [hY0, hT0, zero_div, add_zero] at hc
  have hY' : Y x / Le = Tb - T x := by linarith
  rw [div_eq_iff hLe] at hY'
  linear_combination hY'

/-- Eq. (7.4.24): `d/dx̃ (dT̃/dx̃)² = 2 (dT̃/dx̃)(d²T̃/dx̃²)`, the identity used to integrate the
reaction-zone equation once. -/
theorem square_gradient_identity {dT : ℝ → ℝ} {d2T x : ℝ} (h : HasDerivAt dT d2T x) :
    HasDerivAt (fun x => dT x * dT x) (2 * dT x * d2T) x :=
  (h.mul h).congr_deriv (by ring)

/-- Eqs. (7.4.27)–(7.4.28), exact form: with `Ar = T̃_a/T̃_b°` and `Ze = T̃_a/(T̃_b°)²`,
`exp(−T̃_a/(T̃_b° − τ)) = e^{−Ar} exp(−Ze τ/(1 − τ/T̃_b°))`; the book drops `τ/T̃_b° ≪ 1`. -/
theorem arrhenius_expansion {Ta Tb τ : ℝ} (hTb : Tb ≠ 0) (hτ : Tb - τ ≠ 0) :
    Real.exp (-(Ta / (Tb - τ))) =
      Real.exp (-(Ta / Tb)) * Real.exp (-(Ta / Tb ^ 2 * τ / (1 - τ / Tb))) := by
  rw [← Real.exp_add]
  congr 1
  have h1 : 1 - τ / Tb ≠ 0 := by
    rw [show 1 - τ / Tb = (Tb - τ) / Tb by field_simp_ring]
    exact div_ne_zero hτ hTb
  field_simp_ring

/-- Eqs. (7.4.29)–(7.4.30): `∫₀^τ t e^{−Ze t} dt = [1 − (1 + Ze τ)e^{−Ze τ}]/Ze²`. -/
theorem integral_t_exp {Ze : ℝ} (hZe : Ze ≠ 0) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, t * Real.exp (-Ze * t) = (1 - (1 + Ze * τ) * Real.exp (-Ze * τ)) / Ze ^ 2 := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt
      (fun t => -((1 + Ze * t) * Real.exp (-Ze * t)) / Ze ^ 2) (t * Real.exp (-Ze * t)) t := by
    intro t _
    have h := (((((hasDerivAt_id' t).const_mul Ze).const_add 1).mul
      (hasDerivAt_exp_mul (-Ze) t)).neg).div_const (Ze ^ 2)
    refine h.congr_deriv ?_
    field_simp_ring
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.exp (-Ze * t)) MeasureTheory.volume 0 τ := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one]
  field_simp_ring

/-- Eqs. (7.4.31)–(7.4.34): matching the reaction-zone gradient `(dT̃/dx̃)² = 2Le Da°/Ze²` with the
preheat-zone gradient `dT̃/dx̃ = 1` at the ignition point gives `2Le Da°/Ze² = 1`. -/
theorem frank_kamenetskii {g Le Da Ze : ℝ} (h1 : g ^ 2 = 2 * Le * Da / Ze ^ 2) (h2 : g = 1) :
    2 * Le * Da / Ze ^ 2 = 1 := by
  rw [← h1, h2, one_pow]

/-! ### Section 7.5: activation energy asymptotics -/

/-- Eqs. (7.5.5) and (7.5.8): the outer preheat solutions. `T̃ = T̃_u + c eˣ` solves `T̃'' − T̃' = 0`,
and then (7.3.10) is `Ỹ − Ỹ'/Le = 1`, solved by `Ỹ = 1 + d e^{Le x̃}`. -/
theorem outer_preheat (Tu c d Le x : ℝ) (hLe : Le ≠ 0) :
    HasDerivAt (fun x => Tu + c * Real.exp x) (c * Real.exp x) x ∧
      HasDerivAt (fun x => 1 + d * Real.exp (Le * x)) (d * (Le * Real.exp (Le * x))) x ∧
      (Tu + c * Real.exp x) - c * Real.exp x = Tu ∧
      (1 + d * Real.exp (Le * x)) - d * (Le * Real.exp (Le * x)) / Le = 1 := by
  refine ⟨((Real.hasDerivAt_exp x).const_mul c).const_add Tu,
    ((hasDerivAt_exp_mul Le x).const_mul d).const_add 1, by ring, by field_simp_ring⟩

/-- Eqs. (7.5.40)–(7.5.41): `dθ₁/dχ − Le⁻¹dφ₁/dχ = 0` with `θ₁, φ₁ → 0` as `χ → ∞` gives
`θ₁ − Le⁻¹φ₁ = 0`. -/
theorem inner_coupling {θ φ dθ dφ : ℝ → ℝ} {Le : ℝ} (hθ : ∀ χ, HasDerivAt θ (dθ χ) χ)
    (hφ : ∀ χ, HasDerivAt φ (dφ χ) χ) (h : ∀ χ, dθ χ - dφ χ / Le = 0)
    (hθ0 : Tendsto θ atTop (𝓝 0)) (hφ0 : Tendsto φ atTop (𝓝 0)) : ∀ χ, θ χ - φ χ / Le = 0 := by
  have hz : ∀ χ, HasDerivAt (fun χ => θ χ - φ χ / Le) 0 χ := fun χ =>
    ((hθ χ).sub ((hφ χ).div_const Le)).congr_deriv (h χ)
  have hc : ∀ χ, θ χ - φ χ / Le = θ 0 - φ 0 / Le := fun χ =>
    eq_of_hasDerivAt_zero' (f := fun χ => θ χ - φ χ / Le) hz χ 0
  have hlim : Tendsto (fun χ => θ χ - φ χ / Le) atTop (𝓝 (0 - 0 / Le)) := hθ0.sub (hφ0.div_const Le)
  have hconst : Tendsto (fun _ : ℝ => θ 0 - φ 0 / Le) atTop (𝓝 (0 - 0 / Le)) :=
    hlim.congr fun χ => hc χ
  have h0 := tendsto_nhds_unique tendsto_const_nhds hconst
  intro χ
  rw [hc χ, h0, zero_div, sub_zero]

/-- The reaction-zone eigenvalue, general form. Let `θ'' = (Λ/2) g(θ)` on `ℝ`, where `G' = −g`,
`G(0) = c₀`, and `G(u) → 0` as `u → ∞`. If `θ, θ' → 0` as `χ → ∞` (matching with the equilibrium
zone) and `θ → ∞`, `θ' → −s` as `χ → −∞` (matching with the preheat zone), then `Λ c₀ = s²`.
The proof is the first integral `(θ')² + Λ G(θ) = const` of Eqs. (7.5.46)–(7.5.48). -/
theorem structure_eigenvalue {θ θ' g G : ℝ → ℝ} {Λ c0 s : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * g (θ χ)) χ)
    (hG : ∀ u, HasDerivAt G (-g u) u) (hG0 : G 0 = c0) (hGinf : Tendsto G atTop (𝓝 0))
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-s))) :
    Λ * c0 = s ^ 2 := by
  have hE : ∀ χ, HasDerivAt (fun χ => θ' χ * θ' χ + Λ * G (θ χ)) 0 χ := by
    intro χ
    have h1 := (hθ' χ).mul (hθ' χ)
    have h2 := ((hG (θ χ)).comp χ (hθ χ)).const_mul Λ
    refine (h1.add h2).congr_deriv ?_
    ring
  have hc : ∀ χ, θ' χ * θ' χ + Λ * G (θ χ) = θ' 0 * θ' 0 + Λ * G (θ 0) := fun χ =>
    eq_of_hasDerivAt_zero' (f := fun χ => θ' χ * θ' χ + Λ * G (θ χ)) hE χ 0
  have hGcont : ContinuousAt G 0 := (hG 0).continuousAt
  have htop : Tendsto (fun χ => θ' χ * θ' χ + Λ * G (θ χ)) atTop (𝓝 (0 * 0 + Λ * G 0)) :=
    (hp1.mul hp1).add ((hGcont.tendsto.comp hp0).const_mul Λ)
  have hbot : Tendsto (fun χ => θ' χ * θ' χ + Λ * G (θ χ)) atBot (𝓝 (-s * -s + Λ * 0)) :=
    (hm1.mul hm1).add ((hGinf.comp hm0).const_mul Λ)
  have e1 := tendsto_nhds_unique tendsto_const_nhds (htop.congr fun χ => hc χ)
  have e2 := tendsto_nhds_unique tendsto_const_nhds (hbot.congr fun χ => hc χ)
  rw [hG0] at e1
  linear_combination e2 - e1

/-- The first integral of the structure equation, Eqs. (7.5.46)–(7.5.48): under the hypotheses of
`structure_eigenvalue` at `χ → ∞`, `(θ')² = Λ (G(0) − G(θ))` for every `χ`. -/
theorem structure_first_integral {θ θ' g G : ℝ → ℝ} {Λ : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * g (θ χ)) χ)
    (hG : ∀ u, HasDerivAt G (-g u) u)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0)) :
    ∀ χ, θ' χ ^ 2 = Λ * (G 0 - G (θ χ)) := by
  have hE : ∀ χ, HasDerivAt (fun χ => θ' χ * θ' χ + Λ * G (θ χ)) 0 χ := by
    intro χ
    have h1 := (hθ' χ).mul (hθ' χ)
    have h2 := ((hG (θ χ)).comp χ (hθ χ)).const_mul Λ
    refine (h1.add h2).congr_deriv ?_
    ring
  have hc : ∀ χ, θ' χ * θ' χ + Λ * G (θ χ) = θ' 0 * θ' 0 + Λ * G (θ 0) := fun χ =>
    eq_of_hasDerivAt_zero' (f := fun χ => θ' χ * θ' χ + Λ * G (θ χ)) hE χ 0
  have hGcont : ContinuousAt G 0 := (hG 0).continuousAt
  have htop : Tendsto (fun χ => θ' χ * θ' χ + Λ * G (θ χ)) atTop (𝓝 (0 * 0 + Λ * G 0)) :=
    (hp1.mul hp1).add ((hGcont.tendsto.comp hp0).const_mul Λ)
  have e1 := tendsto_nhds_unique tendsto_const_nhds (htop.congr fun χ => hc χ)
  intro χ
  linear_combination hc χ + e1

/-- `G₁(u) = (1 + u)e^{−u}` has `G₁' = −u e^{−u}`, `G₁(0) = 1` and `G₁ → 0`: the first-order
(one-reactant) Arrhenius integral of Eq. (7.5.47). -/
theorem G1_props :
    (∀ u, HasDerivAt (fun u => (1 + u) * Real.exp (-u)) (-(u * Real.exp (-u))) u) ∧
      (1 + (0 : ℝ)) * Real.exp (-0) = 1 ∧
      Tendsto (fun u => (1 + u) * Real.exp (-u)) atTop (𝓝 0) := by
  refine ⟨fun u => ?_, by simp, ?_⟩
  · exact (((hasDerivAt_id' u).const_add 1).mul ((hasDerivAt_id' u).neg.exp)).congr_deriv (by ring)
  · have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.add h1
    rw [add_zero] at h
    exact h.congr fun u => by ring

/-- `G₂(u) = (u² + 2u + 2)e^{−u}` has `G₂' = −u²e^{−u}`, `G₂(0) = 2` and `G₂ → 0`: the second-order
(two-reactant) Arrhenius integral of Problem 7.6. -/
theorem G2_props :
    (∀ u, HasDerivAt (fun u => (u ^ 2 + 2 * u + 2) * Real.exp (-u)) (-(u ^ 2 * Real.exp (-u))) u) ∧
      ((0 : ℝ) ^ 2 + 2 * 0 + 2) * Real.exp (-0) = 2 ∧
      Tendsto (fun u => (u ^ 2 + 2 * u + 2) * Real.exp (-u)) atTop (𝓝 0) := by
  refine ⟨fun u => ?_, by simp, ?_⟩
  · have hu2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hp := (hu2.add ((hasDerivAt_id' u).const_mul 2)).add_const 2
    exact (hp.mul ((hasDerivAt_id' u).neg.exp)).congr_deriv (by ring)
  · have h2 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h := (h2.add (h1.const_mul 2)).add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
    simp only [mul_zero, add_zero] at h
    exact h.congr fun u => by ring

/-- Eqs. (7.5.44)–(7.5.50): the structure equation `θ₁'' = (Λ/2)θ₁e^{−θ₁}`, where `Λ` is the
book's burning-flux eigenvalue `Δ°`, with the matching conditions (7.5.26)–(7.5.27) and
(7.5.36)–(7.5.37) determines `Λ = Δ° = 1` (7.5.50); with (7.5.45) this is `2Le Da°/Ze² = 1`
(7.5.51). -/
theorem laminar_flame_eigenvalue {θ θ' : ℝ → ℝ} {Λ : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-1))) : Λ = 1 := by
  obtain ⟨hG, hG0, hGinf⟩ := G1_props
  have h := structure_eigenvalue (g := fun u => u * Real.exp (-u))
    (G := fun u => (1 + u) * Real.exp (-u)) hθ hθ' hG hG0 hGinf hp0 hp1 hm0 hm1
  linear_combination h

/-- Eq. (7.5.51): with the burning-flux eigenvalue `Δ° = 2Le Da°/Ze²` (7.5.45) in the structure
equation `θ₁'' = (Δ°/2)θ₁e^{−θ₁}` (7.5.44), the matching conditions `θ₁, θ₁' → 0` as `χ → ∞` and
`θ₁ → ∞`, `θ₁' → −1` as `χ → −∞` give `Δ° = 1` (7.5.50), that is `2Le Da°/Ze² = 1`, identical to
the Frank-Kamenetskii result (7.4.34). -/
theorem asymptotic_burning_flux {θ θ' : ℝ → ℝ} {Le Da Ze : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (2 * Le * Da / Ze ^ 2 / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-1))) :
    2 * Le * Da / Ze ^ 2 = 1 :=
  laminar_flame_eigenvalue hθ hθ' hp0 hp1 hm0 hm1

/-- Eqs. (7.5.52)–(7.5.54): if `f² = K T⁴ e^{−T_a/T}` at the flame temperature, then
`(f/f°)² = (T_f/T_ad)⁴ exp[−T_a(1/T_f − 1/T_ad)]`. -/
theorem burning_flux_ratio {K Ta Tf Tad : ℝ} (hK : K ≠ 0) (hTad : Tad ≠ 0) :
    K * Tf ^ 4 * Real.exp (-Ta / Tf) / (K * Tad ^ 4 * Real.exp (-Ta / Tad)) =
      (Tf / Tad) ^ 4 * Real.exp (-Ta * (1 / Tf - 1 / Tad)) := by
  rw [show -Ta * (1 / Tf - 1 / Tad) = -Ta / Tf - -Ta / Tad by ring, Real.exp_sub]
  have h1 : Real.exp (-Ta / Tad) ≠ 0 := (Real.exp_pos _).ne'
  field_simp_ring

/-- Eq. (7.5.52): `Ze⁻² = [T_ad²/(T_a(T_ad − T_u))]²`, so `Ze⁻²e^{−T_a/T_ad} ∝ T_ad⁴e^{−T_a/T_ad}` for fixed
`T_a(T_ad − T_u)`. -/
theorem zeldovich_inverse_square {Ta Tad Tu : ℝ} (hTa : Ta ≠ 0) (hd : Tad - Tu ≠ 0) :
    1 / (Ta * (Tad - Tu) / Tad ^ 2) ^ 2 = Tad ^ 4 / (Ta * (Tad - Tu)) ^ 2 := by
  field_simp_ring

/-! ### Section 7.6: determination of laminar flame speeds -/

/-- Eq. (7.6.1): the Bunsen-flame average, `m = ρ_u s_u A_f`, gives `s_u = m/(ρ_u A_f)`. -/
theorem bunsen_average {m ρu su Af : ℝ} (hρ : ρu ≠ 0) (hA : Af ≠ 0) (h : m = ρu * su * Af) :
    su = m / (ρu * Af) := by
  rw [h]
  field_simp_ring

/-- Eq. (7.6.3): continuity across a quasi-planar spherical flame, `ρ_u s_u = ρ_b s_b`. -/
theorem spherical_flame_speed {ρu ρb su sb : ℝ} (hρ : ρu ≠ 0) (h : ρu * su = ρb * sb) :
    su = sb * (ρb / ρu) := by
  rw [mul_div_assoc', eq_div_iff hρ]
  linear_combination h

/-- Eqs. (7.6.4)–(7.6.7): overall mass conservation in the bomb, `(R³ − r_f³)ρ_u + r_f³ρ_b = R³ρ_{u,o}`,
with isentropic compression `ρ_u = ρ_{u,o}P`, `ρ_b = ρ_{b,o}P` (`P = p̃^{1/γ}`), gives
`[1 − (1 − ρ_{b,o}/ρ_{u,o}) r̃_f³] P = 1`. -/
theorem bomb_mass_balance {R rf ρu0 ρb0 P : ℝ} (hR : R ≠ 0) (hρ : ρu0 ≠ 0)
    (h : (R ^ 3 - rf ^ 3) * (ρu0 * P) + rf ^ 3 * (ρb0 * P) = R ^ 3 * ρu0) :
    (1 - (1 - ρb0 / ρu0) * (rf / R) ^ 3) * P = 1 := by
  have key : R ^ 3 * ρu0 * ((1 - (1 - ρb0 / ρu0) * (rf / R) ^ 3) * P - 1)
      = (R ^ 3 - rf ^ 3) * (ρu0 * P) + rf ^ 3 * (ρb0 * P) - R ^ 3 * ρu0 := by
    field_simp_ring
  rw [h, sub_self] at key
  have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero (pow_ne_zero 3 hR) hρ)
  linarith

/-- Eq. (7.6.8): from (7.6.7), `r̃_f = [(1 − p̃^{−1/γ})/a]^{1/3}` with `a = 1 − ρ_{b,o}/ρ_{u,o}`, and its
derivative with respect to `p̃` is `(3γ)⁻¹ a^{−1/3} p̃^{−(1+1/γ)} (1 − p̃^{−1/γ})^{−2/3}`, so that
`s_b/R = dr̃_f/dt` is this factor times `dp̃/dt`. -/
theorem bomb_radius_deriv {a γ p : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hp : 1 < p) :
    HasDerivAt (fun p : ℝ => ((1 - p ^ (-1 / γ)) / a) ^ ((1 : ℝ) / 3))
      (1 / (3 * γ) * a ^ (-(1 : ℝ) / 3) * p ^ (-(1 + 1 / γ)) * (1 - p ^ (-1 / γ)) ^ (-(2 : ℝ) / 3))
      p := by
  have hp0 : 0 < p := by linarith
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hneg : -1 / γ < 0 := by
    have : 0 < 1 / γ := by positivity
    linarith [show -1 / γ = -(1 / γ) by ring]
  have hX : 0 < 1 - p ^ (-1 / γ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hp hneg
    linarith
  have h1 : HasDerivAt (fun p : ℝ => p ^ (-1 / γ)) (-1 / γ * p ^ (-1 / γ - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h2 := (h1.const_sub 1).div_const a
  have h3 := h2.rpow_const (p := (1 : ℝ) / 3) (Or.inl (div_pos hX ha).ne')
  refine h3.congr_deriv ?_
  have eP : p ^ (-1 / γ - 1) = p ^ (-(1 + 1 / γ)) := by
    congr 1
    ring
  have eX : ((1 - p ^ (-1 / γ)) / a) ^ ((1 : ℝ) / 3 - 1)
      = (1 - p ^ (-1 / γ)) ^ (-(2 : ℝ) / 3) / a ^ (-(2 : ℝ) / 3) := by
    rw [show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by norm_num, Real.div_rpow hX.le ha.le]
  have eA : a ^ (-(1 : ℝ) / 3) * (a * a ^ (-(2 : ℝ) / 3)) = 1 := by
    rw [mul_comm a, ← mul_assoc, ← Real.rpow_add ha, ← Real.rpow_add_one ha.ne',
      show -(1 : ℝ) / 3 + -(2 : ℝ) / 3 + 1 = 0 by norm_num, Real.rpow_zero]
  have hinv : 1 / (a * a ^ (-(2 : ℝ) / 3)) = a ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_iff (by positivity)]
    linear_combination -eA
  have hA2 : a ^ (-(2 : ℝ) / 3) ≠ 0 := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  rw [eX, eP]
  calc -(-1 / γ * p ^ (-(1 + 1 / γ))) / a * (1 / 3) *
        ((1 - p ^ (-1 / γ)) ^ (-(2 : ℝ) / 3) / a ^ (-(2 : ℝ) / 3))
      = 1 / (3 * γ) * p ^ (-(1 + 1 / γ)) * (1 - p ^ (-1 / γ)) ^ (-(2 : ℝ) / 3) *
          (1 / (a * a ^ (-(2 : ℝ) / 3))) := by field_simp_ring
    _ = 1 / (3 * γ) * a ^ (-(1 : ℝ) / 3) * p ^ (-(1 + 1 / γ)) *
          (1 - p ^ (-1 / γ)) ^ (-(2 : ℝ) / 3) := by rw [hinv]; ring

/-- Eq. (7.6.9): constant-volume energy conservation `c_v(T_{b,o} − T_{u,o}) = q_c Y_o` gives
`ρ_{u,o}/ρ_{b,o} = T_{b,o}/T_{u,o} = 1 + q̃` with `q̃ = q_cY_o/(c_vT_{u,o})` (equal pressures). -/
theorem bomb_density_ratio {cv Tb Tu qc Yo : ℝ} (hcv : cv ≠ 0) (hTu : Tu ≠ 0)
    (h : cv * (Tb - Tu) = qc * Yo) : Tb / Tu = 1 + qc * Yo / (cv * Tu) := by
  rw [← h]
  field_simp_ring

/-- Eq. (7.6.10), the displacement speed: from `f c_p T' − λT'' = q_c w`, `f = (q_c w + λT'')/(c_pT')`. -/
theorem displacement_speed {f cp lam qc w dT d2T : ℝ} (hcp : cp ≠ 0) (hdT : dT ≠ 0)
    (h : f * cp * dT - lam * d2T = qc * w) : f = (qc * w + lam * d2T) / (cp * dT) := by
  rw [eq_div_iff (mul_ne_zero hcp hdT)]
  linear_combination h

/-- Eq. (7.6.11), the consumption speed, on a finite interval: integrating
`f c_p T' − λT'' = q_c w` from `a` to `b` gives
`f c_p (T(b) − T(a)) − λ(T'(b) − T'(a)) = q_c ∫_a^b w`; with vanishing gradients at both ends and
`T(b) − T(a) = T_b° − T_u` this is `f° = q_c ∫ w /(c_p(T_b° − T_u))`. -/
theorem consumption_speed {T dT d2T w : ℝ → ℝ} {f cp lam qc a b : ℝ}
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (dT x) x)
    (hdT : ∀ x ∈ Set.uIcc a b, HasDerivAt dT (d2T x) x)
    (h : ∀ x ∈ Set.uIcc a b, f * cp * dT x - lam * d2T x = qc * w x)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    f * cp * (T b - T a) - lam * (dT b - dT a) = qc * ∫ x in a..b, w x := by
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => f * cp * T x - lam * dT x) (qc * w x) x :=
    fun x hx => (((hT x hx).const_mul (f * cp)).sub ((hdT x hx).const_mul lam)).congr_deriv (h x hx)
  have hint : IntervalIntegrable (fun x => qc * w x) MeasureTheory.volume a b := hw.const_mul qc
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [intervalIntegral.integral_const_mul] at key
  linear_combination -key

/-! ### Section 7.7: dependence of laminar burning velocities -/

/-- Eq. (7.7.1): if `f° = C p^{n/2}`, then `2 ∂ln f°/∂ln p = n`: as a function of `s = ln p`,
`2 ln(C (eˢ)^{n/2})` has derivative `n`. -/
theorem overall_reaction_order {C n : ℝ} (hC : 0 < C) (s : ℝ) :
    HasDerivAt (fun s => 2 * Real.log (C * Real.exp s ^ (n / 2))) n s := by
  have e : (fun s => 2 * Real.log (C * Real.exp s ^ (n / 2))) = fun s => 2 * Real.log C + n * s := by
    funext s
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_rpow (Real.exp_pos s), Real.log_exp]
    ring
  have h : HasDerivAt (fun s => 2 * Real.log C + n * s) n s :=
    (((hasDerivAt_id' s).const_mul n).const_add (2 * Real.log C)).congr_deriv (by ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun e x)

/-- Eq. (7.7.2): if `f° = C exp(−E_a/(2R°T_ad))`, then `−2R° ∂ln f°/∂(1/T_ad) = E_a`. -/
theorem overall_activation_energy {C Ea R : ℝ} (hC : 0 < C) (hR : R ≠ 0) (u : ℝ) :
    HasDerivAt (fun u => Real.log (C * Real.exp (-(Ea / (2 * R)) * u))) (-(Ea / (2 * R))) u ∧
      -2 * R * (-(Ea / (2 * R))) = Ea := by
  constructor
  · have e : (fun u => Real.log (C * Real.exp (-(Ea / (2 * R)) * u))) =
        fun u => Real.log C + -(Ea / (2 * R)) * u := by
      funext u
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h : HasDerivAt (fun u => Real.log C + -(Ea / (2 * R)) * u) (-(Ea / (2 * R))) u :=
      (((hasDerivAt_id' u).const_mul (-(Ea / (2 * R)))).const_add (Real.log C)).congr_deriv
        (by ring)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun e x)
  · field_simp_ring

/-! ### Section 7.8: two-step methane flames -/

/-- Eqs. (7.8.2)–(7.8.4): with `(f°)² ∝ [(T_b° − T₀)/(T_b° − T_u)]⁴`, `ln f° = 2ln(T_b° − T₀) − 2ln(T_b° − T_u)
+ const`, whose derivative is `2/(T_b° − T₀) − 2/(T_b° − T_u)`; then
`E_a = −2R° ∂ln f°/∂(1/T_b°) = 2R°(T_b°)² ∂ln f°/∂T_b°` gives exactly
`E_a/(R°T_b°) = 4T_b°(T₀ − T_u)/((T_b° − T₀)(T_b° − T_u))` and `Ze = 4(T₀ − T_u)/(T_b° − T₀)`. The book's
(7.8.3)–(7.8.4), `4T_b°/(T_b° − T₀)` and `4(T_b° − T_u)/(T_b° − T₀)`, replace `T₀ − T_u` by `T_b° − T_u`
(they differ from the exact values by `4T_b°/(T_b° − T_u)` and `4`). -/
theorem two_step_activation {T0 Tu Tb : ℝ} (h0 : T0 < Tb) (hu : Tu < Tb) (hTb : 0 < Tb) :
    HasDerivAt (fun T => 2 * Real.log (T - T0) - 2 * Real.log (T - Tu))
        (2 / (Tb - T0) - 2 / (Tb - Tu)) Tb ∧
      2 * Tb ^ 2 * (2 / (Tb - T0) - 2 / (Tb - Tu)) / Tb =
        4 * Tb * (T0 - Tu) / ((Tb - T0) * (Tb - Tu)) ∧
      2 * Tb ^ 2 * (2 / (Tb - T0) - 2 / (Tb - Tu)) * (Tb - Tu) / Tb ^ 2 =
        4 * (T0 - Tu) / (Tb - T0) := by
  have h1 : Tb - T0 ≠ 0 := (sub_pos.mpr h0).ne'
  have h2 : Tb - Tu ≠ 0 := (sub_pos.mpr hu).ne'
  have hTb0 : Tb ≠ 0 := hTb.ne'
  refine ⟨?_, by field_simp_ring, by field_simp_ring⟩
  have d1 := (((hasDerivAt_id' Tb).sub_const T0).log h1).const_mul 2
  have d2 := (((hasDerivAt_id' Tb).sub_const Tu).log h2).const_mul 2
  exact (d1.sub d2).congr_deriv (by field_simp_ring)

end LawCP.PremixedFlame
