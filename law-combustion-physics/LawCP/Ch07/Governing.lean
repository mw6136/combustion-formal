import LawCP.Ch07.FlameStructure

/-!
# The premixed flame: governing equations, boundary conditions, and matching (Law, Sections 7.1–7.8)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch07.FlameStructure` and `LawCP.Ch07.RankineHugoniot` with the
conserved fluxes across the wave, the formulation of the premixed flame, the reaction zone, and
the outer and inner problems of the asymptotic analysis with their matching.

## Main results

* `conserved_flux_jump`, `energy_jump`, `burning_flux_uniform`, `total_consumption` — the jump
  conditions, Eqs. (7.1.1)–(7.1.3), and the burning flux, Eqs. (7.2.1)–(7.2.2), from conserved
  fluxes whose diffusive parts vanish far from the wave.
* `flame_equations_scaled`, `flame_source_elimination`, `flame_gradients_vanish`,
  `temperature_equation_le1`, `ignition_cutoff` — the formulation, Eqs. (7.3.1)–(7.3.9) and
  (7.3.13)–(7.3.14): the nondimensionalization, the elimination of the reaction term, vanishing
  gradients at `x̃ = ±∞`, the `Le = 1` temperature equation, and the ignition-temperature cutoff.
* `reaction_zone_integral`, `downstream_equilibrium`, `fk_reaction_zone` — the reaction-zone
  balances, Eqs. (7.4.7)–(7.4.8), the equilibrium zone, Eq. (7.4.20), and the Frank-Kamenetskii
  first integral, Eqs. (7.4.21)–(7.4.26).
* `outer_general_solution`, `outer_species_general`, `downstream_species` — the outer solutions,
  Eqs. (7.5.1)–(7.5.18).
* `stretched_derivs`, `match_order_by_order`, `inner_downstream_conditions`,
  `inner_upstream_conditions`, `inner_structure_equation` — the inner variable and expansions,
  Eqs. (7.5.19)–(7.5.21), the matching conditions, Eqs. (7.5.22)–(7.5.39), and the inner
  equation, Eqs. (7.5.42)–(7.5.43).
* `flux_thickness_reciprocal`, `bunsen_cone_speed`, `crossover_temperature_increases` —
  Eq. (7.5.55), the Bunsen cone, Eq. (7.6.2), and the crossover temperature, Eq. (7.8.1).
-/

namespace LawCP.PremixedFlame

open Real Filter Topology Set

/-! ### Sections 7.1–7.2: conserved fluxes across the wave -/

/-- Eqs. (7.1.1)–(7.1.3): in the wave frame each steady one-dimensional conservation law says that
a total flux `C + D` has zero derivative, `C` being its convective part and `D` its diffusive
part. Diffusion vanishes far upstream and downstream (`D → 0` as `x → ±∞`), so the convective
parts at the two ends agree, `C_u = C_b`. For mass `C = ρu` (7.1.1), for momentum `C = ρu² + p`
(7.1.2), and for energy `C = ρu(h + u²/2)` (7.1.3, see `energy_jump`). -/
theorem conserved_flux_jump {C D : ℝ → ℝ} {Cu Cb : ℝ}
    (hF : ∀ x, HasDerivAt (fun x => C x + D x) 0 x)
    (hCu : Tendsto C atBot (𝓝 Cu)) (hCb : Tendsto C atTop (𝓝 Cb))
    (hDu : Tendsto D atBot (𝓝 0)) (hDb : Tendsto D atTop (𝓝 0)) : Cu = Cb := by
  have hc : ∀ x, C x + D x = C 0 + D 0 := fun x =>
    eq_of_hasDerivAt_zero' (f := fun x => C x + D x) hF x 0
  have h1 : Tendsto (fun x => C x + D x) atBot (𝓝 (Cu + 0)) := hCu.add hDu
  have h2 : Tendsto (fun x => C x + D x) atTop (𝓝 (Cb + 0)) := hCb.add hDb
  have e1 : Cu + 0 = C 0 + D 0 := tendsto_nhds_unique (h1.congr fun x => hc x) tendsto_const_nhds
  have e2 : Cb + 0 = C 0 + D 0 := tendsto_nhds_unique (h2.congr fun x => hc x) tendsto_const_nhds
  linarith

/-- Eq. (7.1.3): with the mass flux `f = ρ_u u_u = ρ_b u_b ≠ 0`, equal energy fluxes
`f(h_u + u_u²/2) = f(h_b + u_b²/2)` give `h_u + u_u²/2 = h_b + u_b²/2`. -/
theorem energy_jump {f hu uu hb ub : ℝ} (hf : f ≠ 0)
    (h : f * (hu + uu ^ 2 / 2) = f * (hb + ub ^ 2 / 2)) : hu + uu ^ 2 / 2 = hb + ub ^ 2 / 2 :=
  mul_left_cancel₀ hf h

/-- Eq. (7.2.2): continuity `d(ρu)/dx = 0` makes the burning flux uniform,
`f° = ρu = ρ_u u_u° = ρ_b° u_b°`, where `ρu → ρ_u u_u°` upstream and `ρu → ρ_b° u_b°` downstream. -/
theorem burning_flux_uniform {G : ℝ → ℝ} {fu fb : ℝ} (hG : ∀ x, HasDerivAt G 0 x)
    (hu : Tendsto G atBot (𝓝 fu)) (hb : Tendsto G atTop (𝓝 fb)) :
    (∀ x, G x = fu) ∧ fu = fb := by
  have hc : ∀ x, G x = G 0 := fun x => eq_of_hasDerivAt_zero' hG x 0
  have hcu : Tendsto G atBot (𝓝 (G 0)) := tendsto_const_nhds.congr fun x => (hc x).symm
  have hcb : Tendsto G atTop (𝓝 (G 0)) := tendsto_const_nhds.congr fun x => (hc x).symm
  have e1 : fu = G 0 := tendsto_nhds_unique hu hcu
  have e2 : fb = G 0 := tendsto_nhds_unique hb hcb
  exact ⟨fun x => by rw [hc x, e1], by rw [e1, e2]⟩

/-- Eqs. (7.2.1)–(7.2.4): for the one-reactant reaction `Reactant → Products` (7.2.1) the reactant
equation is `d(fY − ρD dY/dx)/dx = −w`. Between an upstream station `a` and a downstream station
`b` where the gradients vanish, `Y(a) = Y_u` and `Y(b) = Y_b° = 0`, the total consumption is
`∫_a^b w dx = f Y_u`: all the reactant carried in by the burning flux is consumed. -/
theorem total_consumption {Y dY w : ℝ → ℝ} {f ρD a b Yu : ℝ}
    (hflux : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => f * Y x - ρD * dY x) (-w x) x)
    (hw : IntervalIntegrable w MeasureTheory.volume a b)
    (ha : dY a = 0) (hb : dY b = 0) (hYa : Y a = Yu) (hYb : Y b = 0) :
    ∫ x in a..b, w x = f * Yu := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux hw.neg
  rw [intervalIntegral.integral_neg, ha, hb, hYa, hYb] at h
  linarith

/-! ### Section 7.3: formulation -/

/-- The chain rule for a stretched profile `A g(cx)`: its first and second derivatives are
`A c g′(cx)` and `A c² g″(cx)`. -/
theorem scaled_profile_deriv {g g' g'' : ℝ → ℝ} {A c x : ℝ}
    (hg : HasDerivAt g (g' (c * x)) (c * x)) (hg' : HasDerivAt g' (g'' (c * x)) (c * x)) :
    HasDerivAt (fun x => A * g (c * x)) (A * c * g' (c * x)) x ∧
      HasDerivAt (fun x => A * c * g' (c * x)) (A * c ^ 2 * g'' (c * x)) x := by
  have hl : HasDerivAt (fun x : ℝ => c * x) (c * 1) x := (hasDerivAt_id' x).const_mul c
  have h1 : HasDerivAt (fun x => g (c * x)) (g' (c * x) * (c * 1)) x := hg.comp x hl
  have h2 : HasDerivAt (fun x => g' (c * x)) (g'' (c * x) * (c * 1)) x := hg'.comp x hl
  exact ⟨(h1.const_mul A).congr_deriv (by ring), (h2.const_mul (A * c)).congr_deriv (by ring)⟩

/-- Eqs. (7.3.1)–(7.3.3) and (7.3.6): with `T = (q_cY_u/c_p) T̃`, `Y = Y_u Ỹ`, and
`x̃ = f°x/k` (7.3.3), `k = λ/c_p`, the derivatives are `dT/dx = (q_cY_u/c_p)(f°/k) T̃′`,
`d²T/dx² = (q_cY_u/c_p)(f°/k)² T̃″` (`scaled_profile_deriv`), and likewise for `Y`. Then the energy
equation (7.3.1) `f°c_p dT/dx − λ d²T/dx² = q_c w` and the species equation (7.3.2)
`f° dY/dx − ρD d²Y/dx² = −w` become `(q_cY_u f°²/k)(T̃′ − T̃″) = q_c w` and
`(Y_u f°²/k)(Ỹ′ − Le⁻¹Ỹ″) = −w` with `Le = k/(ρD)`. With `w = B_C Y e^{−T_a/T}` the first is
Eq. (7.3.4) with `Da_C = (λ/c_p)B_C/(f°)²` (7.3.6). -/
theorem flame_equations_scaled {f cp lam ρD qc Yu k dTt d2Tt dYt d2Yt : ℝ} (hcp : cp ≠ 0)
    (hlam : lam ≠ 0) (hk : k = lam / cp) :
    f * cp * (qc * Yu / cp * (f / k) * dTt) - lam * (qc * Yu / cp * (f / k) ^ 2 * d2Tt)
        = qc * Yu * f ^ 2 / k * (dTt - d2Tt) ∧
      f * (Yu * (f / k) * dYt) - ρD * (Yu * (f / k) ^ 2 * d2Yt)
        = Yu * f ^ 2 / k * (dYt - d2Yt / (k / ρD)) := by
  subst hk
  constructor <;> field_simp_ring

/-- Eqs. (7.3.4)–(7.3.5): adding the scaled energy equation `T̃″ − T̃′ = −R` (7.3.4) and the scaled
species equation `Le⁻¹Ỹ″ − Ỹ′ = R`, with `R = Da_C Ỹ e^{−T̃_a/T̃}`, eliminates the reaction term:
`T̃″ + Le⁻¹Ỹ″ − (T̃′ + Ỹ′) = 0` (7.3.5). -/
theorem flame_source_elimination {d2T dT d2Y dY Le R : ℝ} (hT : d2T - dT = -R)
    (hY : d2Y / Le - dY = R) : d2T + d2Y / Le - (dT + dY) = 0 := by
  linear_combination hT + hY

/-- Eq. (7.3.9) at `x̃ = +∞`: if a profile tends to a constant and its derivative has a limit, that
limit is zero. -/
theorem deriv_tendsto_zero_of_tendsto {f f' : ℝ → ℝ} {L M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hL : Tendsto f atTop (𝓝 L)) (hM : Tendsto f' atTop (𝓝 M)) : M = 0 := by
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  have hg : Tendsto (fun x => f (x + 1) - f x) atTop (𝓝 (L - L)) := (hL.comp hshift).sub hL
  rw [sub_self] at hg
  have hmvt : ∀ x, ∃ ξ, x < ξ ∧ f (x + 1) - f x = f' ξ := by
    intro x
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    refine ⟨ξ, hξ.1, ?_⟩
    rw [hξeq, show x + 1 - x = (1 : ℝ) by ring, div_one]
  by_contra hM0
  rcases lt_or_gt_of_ne hM0 with hneg | hpos
  · have hev : ∀ᶠ x in atTop, f' x < M / 2 := hM.eventually (gt_mem_nhds (by linarith))
    obtain ⟨X, hX⟩ := eventually_atTop.mp hev
    have hev2 : ∀ᶠ x in atTop, f (x + 1) - f x < M / 2 := by
      filter_upwards [eventually_ge_atTop X] with x hx
      obtain ⟨ξ, hξ, hξeq⟩ := hmvt x
      rw [hξeq]
      exact hX ξ (by linarith)
    have hev3 : ∀ᶠ x in atTop, M / 2 < f (x + 1) - f x := hg.eventually (lt_mem_nhds (by linarith))
    obtain ⟨x, h1, h2⟩ := (hev2.and hev3).exists
    linarith
  · have hev : ∀ᶠ x in atTop, M / 2 < f' x := hM.eventually (lt_mem_nhds (by linarith))
    obtain ⟨X, hX⟩ := eventually_atTop.mp hev
    have hev2 : ∀ᶠ x in atTop, M / 2 < f (x + 1) - f x := by
      filter_upwards [eventually_ge_atTop X] with x hx
      obtain ⟨ξ, hξ, hξeq⟩ := hmvt x
      rw [hξeq]
      exact hX ξ (by linarith)
    have hev3 : ∀ᶠ x in atTop, f (x + 1) - f x < M / 2 := hg.eventually (gt_mem_nhds (by linarith))
    obtain ⟨x, h1, h2⟩ := (hev2.and hev3).exists
    linarith

/-- Eq. (7.3.9) at `x̃ = −∞`. -/
theorem deriv_tendsto_zero_of_tendsto_atBot {f f' : ℝ → ℝ} {L M : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hL : Tendsto f atBot (𝓝 L))
    (hM : Tendsto f' atBot (𝓝 M)) : M = 0 := by
  have hg : ∀ x, HasDerivAt (fun x => f (-x)) (-f' (-x)) x := fun x =>
    ((hf (-x)).comp x (hasDerivAt_id' x).neg).congr_deriv (by ring)
  have hL' : Tendsto (fun x => f (-x)) atTop (𝓝 L) := hL.comp tendsto_neg_atTop_atBot
  have hM' : Tendsto (fun x => -f' (-x)) atTop (𝓝 (-M)) := (hM.comp tendsto_neg_atTop_atBot).neg
  have h := deriv_tendsto_zero_of_tendsto hg hL' hM'
  linarith

/-- Eqs. (7.3.7)–(7.3.9): with the boundary values (7.3.7) `T̃ → T̃_u`, `Ỹ → 1` as `x̃ → −∞` and
(7.3.8) `T̃ → T̃_b°`, `Ỹ → 0` as `x̃ → ∞`, any limits of the gradients at `x̃ = ±∞` are zero (7.3.9). -/
theorem flame_gradients_vanish {T dT Y dY : ℝ → ℝ} {Tu Tb a b c d : ℝ}
    (hT : ∀ x, HasDerivAt T (dT x) x) (hY : ∀ x, HasDerivAt Y (dY x) x)
    (hTu : Tendsto T atBot (𝓝 Tu)) (hYu : Tendsto Y atBot (𝓝 1))
    (hTb : Tendsto T atTop (𝓝 Tb)) (hYb : Tendsto Y atTop (𝓝 0))
    (ha : Tendsto dT atBot (𝓝 a)) (hb : Tendsto dY atBot (𝓝 b))
    (hc : Tendsto dT atTop (𝓝 c)) (hd : Tendsto dY atTop (𝓝 d)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨deriv_tendsto_zero_of_tendsto_atBot hT hTu ha, deriv_tendsto_zero_of_tendsto_atBot hY hYu hb,
    deriv_tendsto_zero_of_tendsto hT hTb hc, deriv_tendsto_zero_of_tendsto hY hYb hd⟩

/-- Eq. (7.3.13): for `Le = 1` the coupling function gives `Ỹ = T̃_b° − T̃` (7.3.12,
`coupling_function_le1`), and Eq. (7.3.4) becomes
`d²T̃/dx̃² − dT̃/dx̃ = −Da_C (T̃_b° − T̃) e^{−T̃_a/T̃}`. -/
theorem temperature_equation_le1 {T Y dT dY d2T : ℝ → ℝ} {Tb L Da Ta : ℝ}
    (hT : ∀ x, HasDerivAt T (dT x) x) (hY : ∀ x, HasDerivAt Y (dY x) x)
    (h : ∀ x, (T x + Y x) - (dT x + dY x) = Tb)
    (hlim : Tendsto (fun x => T x + Y x - Tb) atTop (𝓝 L))
    (h734 : ∀ x, d2T x - dT x = -Da * Y x * Real.exp (-Ta / T x)) :
    ∀ x, d2T x - dT x = -Da * (Tb - T x) * Real.exp (-Ta / T x) := by
  intro x
  have hc := coupling_function_le1 hT hY h hlim x
  rw [h734 x, show Y x = Tb - T x by linarith]

/-- Eq. (7.3.14): the ignition-temperature cutoff `w = 0` for `T < T_ig` removes the cold boundary
difficulty. If `T̃ → T̃_u < T̃_ig` as `x̃ → −∞`, the modified rate vanishes on a whole upstream
half-line, where the frozen equation (7.4.17) holds. -/
theorem ignition_cutoff {T w : ℝ → ℝ} {Tu Tig : ℝ} (hTu : Tu < Tig)
    (hT : Tendsto T atBot (𝓝 Tu)) : ∃ X, ∀ x ≤ X, (if T x < Tig then 0 else w (T x)) = 0 := by
  have hev : ∀ᶠ x in atBot, T x < Tig := hT.eventually (gt_mem_nhds hTu)
  obtain ⟨X, hX⟩ := eventually_atBot.mp hev
  exact ⟨X, fun x hx => if_pos (hX x hx)⟩

/-! ### Section 7.4: the reaction zone -/

/-- Eqs. (7.4.7)–(7.4.8): integrating `T̃″ − T̃′ = −R` (Eq. (7.3.4), `R = Da_C Ỹ e^{−T̃_a/T̃}`) across
the reaction zone `[x̃_f⁻, x̃_f⁺]` gives `[T̃′] − [T̃] = −∫ R` (7.4.7). With `T̃′(x̃_f⁺) = 0`,
`T̃′(x̃_f⁻) = 1`, and the temperature change across the thin zone neglected,
`1 = ∫ R` (7.4.8). -/
theorem reaction_zone_integral {T dT d2T R : ℝ → ℝ} {a b : ℝ}
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (dT x) x)
    (hdT : ∀ x ∈ Set.uIcc a b, HasDerivAt dT (d2T x) x)
    (heq : ∀ x ∈ Set.uIcc a b, d2T x - dT x = -R x)
    (hR : IntervalIntegrable R MeasureTheory.volume a b) :
    (dT b - dT a) - (T b - T a) = -∫ x in a..b, R x ∧
      (dT b = 0 → dT a = 1 → T b = T a → ∫ x in a..b, R x = 1) := by
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => dT x - T x) (-R x) x := fun x hx =>
    ((hdT x hx).sub (hT x hx)).congr_deriv (heq x hx)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hR.neg
  rw [intervalIntegral.integral_neg] at h
  refine ⟨by linarith, fun hb ha hab => ?_⟩
  rw [hb, ha, hab] at h
  linarith

/-- A solution of `H' = cH` on `[0, ∞)` (`c > 0`): `H(x)e^{−cx}` is constant. -/
theorem growing_mode_profile {H : ℝ → ℝ} {c : ℝ} (hH : ∀ x, 0 ≤ x → HasDerivAt H (c * H x) x)
    {x : ℝ} (hx : 0 ≤ x) : H x * Real.exp (-(c * x)) = H 0 := by
  have h := rate_deriv_profile (H := H) (c := c) hx fun s hs => hH s hs.1
  rw [h, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- Eqs. (7.4.20), (7.5.10)–(7.5.15): in the downstream zone `x̃ ≥ 0` the chemistry-free equation
`T̃″ − T̃′ = 0` with `T̃ → T̃_b°` as `x̃ → ∞` forces `T̃ = T̃_b°` and `dT̃/dx̃ = 0`: since `T̃′ − T̃` is a
constant `K`, `T̃ + K` grows like `eˣ` unless it vanishes. (With `T̃_b° = 0` this is
`T̃₁⁺ = 0`, Eq. (7.5.15).) -/
theorem downstream_equilibrium {T dT d2T : ℝ → ℝ} {Tb : ℝ}
    (hT : ∀ x, 0 ≤ x → HasDerivAt T (dT x) x) (hdT : ∀ x, 0 ≤ x → HasDerivAt dT (d2T x) x)
    (heq : ∀ x, 0 ≤ x → d2T x - dT x = 0) (hlim : Tendsto T atTop (𝓝 Tb)) :
    ∀ x, 0 ≤ x → T x = Tb ∧ dT x = 0 := by
  have hc : ∀ x, 0 ≤ x → dT x - T x = dT 0 - T 0 := by
    intro x hx
    have hd : ∀ s ∈ Icc (0 : ℝ) x, HasDerivAt (fun x => dT x - T x) 0 s := by
      intro s hs
      refine ((hdT s hs.1).sub (hT s hs.1)).congr_deriv ?_
      linarith [heq s hs.1]
    have h : dT 0 - T 0 = dT x - T x := eq_of_hasDerivAt_zero (f := fun x => dT x - T x) hx hd
    exact h.symm
  have hH : ∀ x, 0 ≤ x → HasDerivAt (fun x => T x + (dT 0 - T 0)) (1 * (T x + (dT 0 - T 0))) x := by
    intro x hx
    refine ((hT x hx).add_const (dT 0 - T 0)).congr_deriv ?_
    linarith [hc x hx]
  have hTx : ∀ x, 0 ≤ x → T x + (dT 0 - T 0) = 0 :=
    eq_zero_of_deriv_eq_mul_self (H := fun x => T x + (dT 0 - T 0)) one_pos hH
      (hlim.add_const _)
  have hTb : Tb = -(dT 0 - T 0) := by
    have h1 : Tendsto T atTop (𝓝 (-(dT 0 - T 0))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have := hTx x hx
      exact (by linarith : -(dT 0 - T 0) = T x)
    exact tendsto_nhds_unique hlim h1
  intro x hx
  have h1 := hTx x hx
  have h2 := hc x hx
  constructor <;> linarith

/-- Eqs. (7.4.21)–(7.4.26): in the reaction zone the convection term is dropped,
`T̃″ = −Da_C Ỹ e^{−T̃_a/T̃}` (7.4.21); with `Ỹ = Le(T̃_b° − T̃)` (7.4.23), the identity (7.4.24), and the
matching condition `T̃′ = 0` where `T̃ = T̃_b°` (7.4.26, at `x̃ = 0`), the first integral is
`(dT̃/dx̃)² = −2Le Da_C H(T̃)` (7.4.25), where `H` is the antiderivative of
`(T̃_b° − T̃)e^{−T̃_a/T̃}` vanishing at `T̃_b°`, that is `H(T̃) = ∫_{T̃_b°}^{T̃} (T̃_b° − s)e^{−T̃_a/s} ds`. -/
theorem fk_reaction_zone {T Y dT d2T H : ℝ → ℝ} {Le Da Ta Tb : ℝ}
    (hT : ∀ x, HasDerivAt T (dT x) x) (hdT : ∀ x, HasDerivAt dT (d2T x) x)
    (h721 : ∀ x, d2T x = -Da * Y x * Real.exp (-Ta / T x))
    (h723 : ∀ x, Y x = Le * (Tb - T x))
    (hH : ∀ u, HasDerivAt H ((Tb - u) * Real.exp (-Ta / u)) u)
    (h726 : dT 0 = 0) (hT0 : T 0 = Tb) (hHb : H Tb = 0) :
    ∀ x, dT x ^ 2 = -2 * Le * Da * H (T x) := by
  have hE : ∀ x, HasDerivAt (fun x => dT x * dT x + 2 * (Le * Da) * H (T x)) 0 x := by
    intro x
    have h1 := (hdT x).mul (hdT x)
    have h2 := ((hH (T x)).comp x (hT x)).const_mul (2 * (Le * Da))
    refine (h1.add h2).congr_deriv ?_
    rw [h721 x, h723 x]
    ring
  intro x
  have hc : dT x * dT x + 2 * (Le * Da) * H (T x) = dT 0 * dT 0 + 2 * (Le * Da) * H (T 0) :=
    eq_of_hasDerivAt_zero' (f := fun x => dT x * dT x + 2 * (Le * Da) * H (T x)) hE x 0
  rw [h726, hT0, hHb] at hc
  linear_combination hc

/-! ### Section 7.5: outer solutions -/

/-- Eqs. (7.5.1)–(7.5.6): the chemistry-free equation `T̃″ − T̃′ = 0` with `T̃ → T̃_u` as `x̃ → −∞` has
exactly the solutions `T̃ = T̃_u + c eˣ`, `c = T̃(0) − T̃_u`; at each order of the expansion (7.5.2)
this gives `T̃₀⁻ = T̃_u + c₀⁻eˣ` (7.5.5) and `T̃₁⁻ = c₁⁻eˣ` (7.5.6, with `T̃_u` replaced by `0`). -/
theorem outer_general_solution {T dT d2T : ℝ → ℝ} {Tu : ℝ} (hT : ∀ x, HasDerivAt T (dT x) x)
    (hdT : ∀ x, HasDerivAt dT (d2T x) x) (heq : ∀ x, d2T x - dT x = 0)
    (hlim : Tendsto T atBot (𝓝 Tu)) : ∀ x, T x = Tu + (T 0 - Tu) * Real.exp x := by
  have hK : ∀ x, HasDerivAt (fun x => dT x - T x) 0 x := fun x =>
    ((hdT x).sub (hT x)).congr_deriv (by linarith [heq x])
  have hc : ∀ x, dT x - T x = dT 0 - T 0 := fun x =>
    eq_of_hasDerivAt_zero' (f := fun x => dT x - T x) hK x 0
  have hE : ∀ x, HasDerivAt (fun x => (T x + (dT 0 - T 0)) * Real.exp (-x)) 0 x := by
    intro x
    have he : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x :=
      ((hasDerivAt_id' x).neg.exp).congr_deriv (by ring)
    refine (((hT x).add_const (dT 0 - T 0)).mul he).congr_deriv ?_
    linear_combination Real.exp (-x) * hc x
  have hprof : ∀ x, T x + (dT 0 - T 0) = (T 0 + (dT 0 - T 0)) * Real.exp x := by
    intro x
    have h : (T x + (dT 0 - T 0)) * Real.exp (-x) = (T 0 + (dT 0 - T 0)) * Real.exp (-0) :=
      eq_of_hasDerivAt_zero' (f := fun x => (T x + (dT 0 - T 0)) * Real.exp (-x)) hE x 0
    rw [neg_zero, Real.exp_zero, mul_one] at h
    calc T x + (dT 0 - T 0) = (T x + (dT 0 - T 0)) * Real.exp (-x) * Real.exp x := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (T 0 + (dT 0 - T 0)) * Real.exp x := by rw [h]
  have hlim2 : Tendsto (fun x => (T 0 + (dT 0 - T 0)) * Real.exp x - (dT 0 - T 0)) atBot
      (𝓝 ((T 0 + (dT 0 - T 0)) * 0 - (dT 0 - T 0))) :=
    (Real.tendsto_exp_atBot.const_mul _).sub_const _
  have hT' : Tendsto T atBot (𝓝 ((T 0 + (dT 0 - T 0)) * 0 - (dT 0 - T 0))) :=
    hlim2.congr fun x =>
      (by linarith [hprof x] : (T 0 + (dT 0 - T 0)) * Real.exp x - (dT 0 - T 0) = T x)
  have hTu := tendsto_nhds_unique hlim hT'
  intro x
  rw [hTu]
  linear_combination hprof x

/-- Eqs. (7.5.7)–(7.5.9): with `T̃ − T̃′ = T̃_u` (outer temperature), Eq. (7.3.10) gives
`Ỹ − Le⁻¹Ỹ′ = a` (`a = 1` at `O(1)`, `a = 0` at `O(ε)`), that is `Ỹ′ = Le(Ỹ − a)`, whose solutions
are `Ỹ = a + (Ỹ(0) − a)e^{Le x̃}`: `Ỹ₀⁻ = 1 + d₀⁻e^{Le x̃}` (7.5.8) and `Ỹ₁⁻ = d₁⁻e^{Le x̃}` (7.5.9). -/
theorem outer_species_general {Y dY : ℝ → ℝ} {Le a : ℝ} (hY : ∀ x, HasDerivAt Y (dY x) x)
    (heq : ∀ x, dY x = Le * (Y x - a)) : ∀ x, Y x = a + (Y 0 - a) * Real.exp (Le * x) := by
  have hE : ∀ x, HasDerivAt (fun x => (Y x - a) * Real.exp (-(Le * x))) 0 x := by
    intro x
    have he : HasDerivAt (fun x => Real.exp (-(Le * x))) (-(Le * Real.exp (-(Le * x)))) x :=
      (((hasDerivAt_id' x).const_mul Le).neg.exp).congr_deriv (by ring)
    refine (((hY x).sub_const a).mul he).congr_deriv ?_
    rw [heq x]
    ring
  intro x
  have h : (Y x - a) * Real.exp (-(Le * x)) = (Y 0 - a) * Real.exp (-(Le * 0)) :=
    eq_of_hasDerivAt_zero' (f := fun x => (Y x - a) * Real.exp (-(Le * x))) hE x 0
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have e : Real.exp (-(Le * x)) * Real.exp (Le * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Y x = a + (Y x - a) * (Real.exp (-(Le * x)) * Real.exp (Le * x)) := by rw [e]; ring
    _ = a + ((Y x - a) * Real.exp (-(Le * x))) * Real.exp (Le * x) := by ring
    _ = a + (Y 0 - a) * Real.exp (Le * x) := by rw [h]

/-- Eqs. (7.5.16)–(7.5.18): downstream, `T̃ = T̃_b° = T̃_u + 1` and `T̃′ = 0`, so Eq. (7.3.10) gives
`Ỹ − Le⁻¹Ỹ′ = 0`, i.e. `Ỹ′ = Le Ỹ`; with `Le > 0` and `Ỹ → 0` as `x̃ → ∞` this forces `Ỹ = 0` on
`x̃ ≥ 0` (to every order). -/
theorem downstream_species {Y dY : ℝ → ℝ} {Le : ℝ} (hLe : 0 < Le)
    (hY : ∀ x, 0 ≤ x → HasDerivAt Y (dY x) x) (heq : ∀ x, 0 ≤ x → Y x - dY x / Le = 0)
    (hlim : Tendsto Y atTop (𝓝 0)) : ∀ x, 0 ≤ x → Y x = 0 := by
  have hH : ∀ x, 0 ≤ x → HasDerivAt Y (Le * Y x) x := by
    intro x hx
    refine (hY x hx).congr_deriv ?_
    have h := heq x hx
    have hLe0 : Le ≠ 0 := hLe.ne'
    field_simp at h
    linarith
  exact eq_zero_of_deriv_eq_mul_self hLe hH hlim

/-! ### Section 7.5: inner variable, matching, and the structure equation -/

/-- Eqs. (7.5.19)–(7.5.21): with the stretched variable `χ = x̃/ε` (7.5.19), the inner expansion
`T̃_in = θ₀ − εθ₁(χ)` (7.5.20) has `dT̃_in/dx̃ = −θ₁′(χ)` and `d²T̃_in/dx̃² = −θ₁″(χ)/ε`; likewise
`Ỹ_in = φ₀ + εφ₁(χ)` (7.5.21) has `dỸ_in/dx̃ = φ₁′(χ)`. -/
theorem stretched_derivs {Θ Θ' Θ'' Φ Φ' : ℝ → ℝ} {θ0 φ0 ε x : ℝ} (hε : ε ≠ 0)
    (h1 : HasDerivAt Θ (Θ' (x / ε)) (x / ε)) (h2 : HasDerivAt Θ' (Θ'' (x / ε)) (x / ε))
    (h3 : HasDerivAt Φ (Φ' (x / ε)) (x / ε)) :
    HasDerivAt (fun x => θ0 - ε * Θ (x / ε)) (-Θ' (x / ε)) x ∧
      HasDerivAt (fun x => -Θ' (x / ε)) (-(Θ'' (x / ε) / ε)) x ∧
      HasDerivAt (fun x => φ0 + ε * Φ (x / ε)) (Φ' (x / ε)) x := by
  refine ⟨?_, (scaled_coordinate_deriv h2).neg, ?_⟩
  · exact (((scaled_coordinate_deriv h1).const_mul ε).const_sub θ0).congr_deriv
      (by field_simp_ring)
  · exact (((scaled_coordinate_deriv h3).const_mul ε).const_add φ0).congr_deriv
      (by field_simp_ring)

/-- Eqs. (7.5.22)–(7.5.25) and (7.5.32)–(7.5.35): matching is carried out order by order in `ε`. If
two expansions `a + εb` and `c + εd` agree for two different values of `ε`, they agree at each
order, `a = c` and `b = d`. -/
theorem match_order_by_order {a b c d ε1 ε2 : ℝ} (hε : ε1 ≠ ε2)
    (h1 : a + ε1 * b = c + ε1 * d) (h2 : a + ε2 * b = c + ε2 * d) : a = c ∧ b = d := by
  have h : (ε1 - ε2) * (b - d) = 0 := by linear_combination h1 - h2
  have hbd : b = d := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (sub_eq_zero.mp h') hε
    · exact sub_eq_zero.mp h'
  refine ⟨?_, hbd⟩
  rw [hbd] at h1
  linarith

/-- Leading-order matching after Eqs. (7.5.24)–(7.5.25) and (7.5.34)–(7.5.35): `θ₀ = T̃_b°`, `φ₀ = 0`,
`T̃_b° = T̃_u + c₀⁻` and `0 = 1 + d₀⁻`, so with `T̃_b° = 1 + T̃_u` (7.3.11), `c₀⁻ = 1` and `d₀⁻ = −1`. -/
theorem leading_order_constants {Tu Tb c0 d0 : ℝ} (hTb : Tb = 1 + Tu) (h1 : Tb = Tu + c0)
    (h2 : (0 : ℝ) = 1 + d0) : c0 = 1 ∧ d0 = -1 := by
  constructor <;> linarith

/-- Eqs. (7.5.26)–(7.5.29): with the inner coupling `φ₁ = Le θ₁` (7.5.41), the downstream matching
conditions `θ₁(∞) = 0` (7.5.26) and `θ₁′(∞) = 0` (7.5.27) imply `φ₁(∞) = 0` (7.5.28) and
`φ₁′(∞) = 0` (7.5.29). -/
theorem inner_downstream_conditions {θ dθ φ dφ : ℝ → ℝ} {Le : ℝ}
    (hφ : ∀ χ, φ χ = Le * θ χ) (hdφ : ∀ χ, dφ χ = Le * dθ χ)
    (h26 : Tendsto θ atTop (𝓝 0)) (h27 : Tendsto dθ atTop (𝓝 0)) :
    Tendsto φ atTop (𝓝 0) ∧ Tendsto dφ atTop (𝓝 0) := by
  have h1 := h26.const_mul Le
  have h2 := h27.const_mul Le
  rw [mul_zero] at h1 h2
  exact ⟨h1.congr fun χ => (hφ χ).symm, h2.congr fun χ => (hdφ χ).symm⟩

/-- Eqs. (7.5.36)–(7.5.39): with `φ₁ = Le θ₁`, the upstream conditions `θ₁ + χ → −c₁⁻` (7.5.36) and
`θ₁′ → −1` (7.5.37) as `χ → −∞` give `φ₁ + Le χ → −Le c₁⁻` and `φ₁′ → −Le` (7.5.39); so (7.5.38)
holds with `d₁⁻ = −Le c₁⁻`. -/
theorem inner_upstream_conditions {θ dθ φ dφ : ℝ → ℝ} {Le c1 : ℝ}
    (hφ : ∀ χ, φ χ = Le * θ χ) (hdφ : ∀ χ, dφ χ = Le * dθ χ)
    (h36 : Tendsto (fun χ => θ χ + χ) atBot (𝓝 (-c1))) (h37 : Tendsto dθ atBot (𝓝 (-1))) :
    Tendsto (fun χ => φ χ + Le * χ) atBot (𝓝 (-(Le * c1))) ∧ Tendsto dφ atBot (𝓝 (-Le)) := by
  have h1 := h36.const_mul Le
  have h2 := h37.const_mul Le
  rw [show Le * -c1 = -(Le * c1) by ring] at h1
  rw [show Le * -1 = -Le by ring] at h2
  refine ⟨h1.congr fun χ => ?_, h2.congr fun χ => (hdφ χ).symm⟩
  show Le * (θ χ + χ) = φ χ + Le * χ
  rw [hφ χ]
  ring

/-- Eqs. (7.5.30)–(7.5.31): an upstream outer solution `A + c₀e^{a x̃} + εc₁e^{a x̃}` (`a = 1` for
`T̃`, `a = Le` for `Ỹ`) written in the inner variable `x̃ = εχ` is
`(A + c₀) + ε(c₀aχ + c₁) + O(ε²)`: for `|aεχ| ≤ 1` the remainder is at most
`|c₀|(aεχ)² + 2|εc₁||aεχ|`. -/
theorem outer_in_inner_variable (A c0 c1 a ε χ : ℝ) (h : |a * (ε * χ)| ≤ 1) :
    |(A + c0 * Real.exp (a * (ε * χ)) + ε * c1 * Real.exp (a * (ε * χ)))
        - ((A + c0) + ε * (c0 * a * χ + c1))|
      ≤ |c0| * (a * (ε * χ)) ^ 2 + 2 * |ε * c1| * |a * (ε * χ)| := by
  have e1 := Real.abs_exp_sub_one_sub_id_le h
  have e2 := Real.abs_exp_sub_one_le h
  have key : (A + c0 * Real.exp (a * (ε * χ)) + ε * c1 * Real.exp (a * (ε * χ)))
        - ((A + c0) + ε * (c0 * a * χ + c1))
      = c0 * (Real.exp (a * (ε * χ)) - 1 - a * (ε * χ))
        + ε * c1 * (Real.exp (a * (ε * χ)) - 1) := by ring
  have hA : |c0 * (Real.exp (a * (ε * χ)) - 1 - a * (ε * χ))| ≤ |c0| * (a * (ε * χ)) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have hB : |ε * c1 * (Real.exp (a * (ε * χ)) - 1)| ≤ |ε * c1| * (2 * |a * (ε * χ)|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [key]
  exact abs_le.mpr ⟨by linarith [hA'.1, hB'.1], by linarith [hA'.2, hB'.2]⟩

/-- Eqs. (7.5.42)–(7.5.45): substituting `T̃_in = T̃_b° − εθ₁(χ)` (so `T̃′ = −θ₁′`, `T̃″ = −θ₁″/ε`) and
`Ỹ_in = εLe θ₁` into Eq. (7.3.4), `T̃″ − T̃′ = −Da° Ỹ E`, and multiplying by `ε` gives
`−θ₁″ + εθ₁′ = −(ε²Le Da°)θ₁E` (7.5.42), `E` being the Arrhenius factor. With `ε = Ze⁻¹` (7.5.43)
the exponent `Ze εθ₁` is `θ₁`, and `ε² Le Da° = Δ°/2` with `Δ° = 2Le Da°/Ze²` (7.5.45). -/
theorem inner_structure_equation {ε Le Da E th d1 d2 Ze : ℝ} (hε : ε ≠ 0) :
    ((-(d2 / ε) - -d1 = -Da * (ε * (Le * th)) * E) ↔
      (-d2 + ε * d1 = -(ε ^ 2 * Le * Da) * th * E)) ∧
      (ε = Ze⁻¹ → Ze * ε * th = th ∧ ε ^ 2 * Le * Da = (2 * Le * Da / Ze ^ 2) / 2) := by
  constructor
  · constructor
    · intro h
      have e : -d2 + ε * d1 = ε * (-(d2 / ε) - -d1) := by field_simp_ring
      rw [e, h]
      ring
    · intro h
      have e : -(d2 / ε) - -d1 = (-d2 + ε * d1) / ε := by field_simp_ring
      rw [e, h]
      field_simp_ring
  · intro h
    have hZe : Ze ≠ 0 := by
      rintro rfl
      rw [inv_zero] at h
      exact hε h
    subst h
    constructor
    · field_simp_ring
    · field_simp_ring

/-! ### Sections 7.5.3, 7.6, and 7.8 -/

/-- Eq. (7.5.55): if `f ℓ_T = λ/c_p` and `f° ℓ_T° = λ/c_p`, then `f̃ ℓ̃_T = 1` with `f̃ = f/f°` and
`ℓ̃_T = ℓ_T/ℓ_T°`. -/
theorem flux_thickness_reciprocal {f fo lT lTo k : ℝ} (hfo : fo ≠ 0) (hlTo : lTo ≠ 0)
    (h1 : f * lT = k) (h2 : fo * lTo = k) : (f / fo) * (lT / lTo) = 1 := by
  rw [div_mul_div_comm, h1, ← h2, div_self (mul_ne_zero hfo hlTo)]

/-- Eq. (7.6.2): on a straight conical flame of half-angle `α` fed by the uniform velocity
`v = (0, u_o)`, the front has unit tangent `t = (sin α, cos α)` and unit normal `n = (cos α, −sin α)`.
The normal component of the flow is `v·n = −u_o sin α` and the tangential one `v·t = u_o cos α`, with
`v = (v·t)t + (v·n)n`; a stationary front therefore propagates at `s_u = u_o sin α`. -/
theorem bunsen_cone_speed (uo α : ℝ) :
    (0 : ℝ) * Real.cos α + uo * -Real.sin α = -(uo * Real.sin α) ∧
      (0 : ℝ) * Real.sin α + uo * Real.cos α = uo * Real.cos α ∧
      Real.cos α * Real.sin α + -Real.sin α * Real.cos α = 0 ∧
      Real.cos α ^ 2 + (-Real.sin α) ^ 2 = 1 ∧
      Real.sin α * (uo * Real.cos α) + Real.cos α * -(uo * Real.sin α) = 0 ∧
      Real.cos α * (uo * Real.cos α) + -Real.sin α * -(uo * Real.sin α) = uo := by
  refine ⟨by ring, by ring, by ring, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq α, by ring, ?_⟩
  linear_combination uo * Real.cos_sq_add_sin_sq α

/-- Eq. (7.8.1), pressure dependence: the rates of (H1), (M3), and (H9) scale as `p²`, `p²`, and `p³`,
so `r_{H1}²/(r_{M3} r_{H9})` scales as `p^{4−2−3} = p⁻¹`, which becomes the factor `p` on the right side. -/
theorem crossover_pressure_exponent {p : ℝ} (hp : p ≠ 0) :
    (p ^ 2) ^ 2 / (p ^ 2 * p ^ 3) = 1 / p := by
  field_simp_ring

/-- Eq. (7.8.1): with Arrhenius rate constants `k_{H1} = A₁e^{−E₁/(R°T)}`, `k_{M3} = A₃e^{−E₃/(R°T)}`,
`k_{H9} = A₉e^{−E₉/(R°T)}` and `2E₁ ≥ E₃ + E₉`, the left side
`F(T₀) = k_{H1}² R°T₀/(k_{M3}k_{H9})` increases with `T₀`, so the crossover temperature defined by
`F(T₀) = 1.5p` increases with pressure, as stated after Eq. (7.8.2). -/
theorem crossover_temperature_increases {A1 A3 A9 E1 E3 E9 R p1 p2 T1 T2 : ℝ}
    (hA3 : 0 < A3) (hA9 : 0 < A9) (hR : 0 < R) (hE : E3 + E9 ≤ 2 * E1) (hT1 : 0 < T1)
    (hT2 : 0 < T2)
    (h1 : (A1 * Real.exp (-E1 / (R * T1))) ^ 2 * R * T1 /
      (A3 * Real.exp (-E3 / (R * T1)) * (A9 * Real.exp (-E9 / (R * T1)))) = 1.5 * p1)
    (h2 : (A1 * Real.exp (-E1 / (R * T2))) ^ 2 * R * T2 /
      (A3 * Real.exp (-E3 / (R * T2)) * (A9 * Real.exp (-E9 / (R * T2)))) = 1.5 * p2)
    (hp : p1 < p2) : T1 < T2 := by
  have key : ∀ T : ℝ, 0 < T → (A1 * Real.exp (-E1 / (R * T))) ^ 2 * R * T /
      (A3 * Real.exp (-E3 / (R * T)) * (A9 * Real.exp (-E9 / (R * T))))
        = A1 ^ 2 * R / (A3 * A9) * (T * Real.exp (-(2 * E1 - E3 - E9) / (R * T))) := by
    intro T hT
    have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
    rw [show -(2 * E1 - E3 - E9) / (R * T)
        = (-E1 / (R * T) + -E1 / (R * T)) - -E3 / (R * T) - -E9 / (R * T) by ring,
      Real.exp_sub, Real.exp_sub, Real.exp_add]
    have h3 : Real.exp (-E3 / (R * T)) ≠ 0 := (Real.exp_pos _).ne'
    have h9 : Real.exp (-E9 / (R * T)) ≠ 0 := (Real.exp_pos _).ne'
    have hA3' : A3 ≠ 0 := hA3.ne'
    have hA9' : A9 ≠ 0 := hA9.ne'
    field_simp_ring
  rw [key T1 hT1] at h1
  rw [key T2 hT2] at h2
  by_contra hT
  push_neg at hT
  have hC : 0 ≤ A1 ^ 2 * R / (A3 * A9) :=
    div_nonneg (mul_nonneg (sq_nonneg A1) hR.le) (mul_pos hA3 hA9).le
  have hD : 0 ≤ 2 * E1 - E3 - E9 := by linarith
  have hexp : Real.exp (-(2 * E1 - E3 - E9) / (R * T2))
      ≤ Real.exp (-(2 * E1 - E3 - E9) / (R * T1)) := by
    apply Real.exp_le_exp.mpr
    have hRT : R * T2 ≤ R * T1 := mul_le_mul_of_nonneg_left hT hR.le
    have hRT2 : 0 < R * T2 := mul_pos hR hT2
    have hinv : 1 / (R * T1) ≤ 1 / (R * T2) := one_div_le_one_div_of_le hRT2 hRT
    have e1 : -(2 * E1 - E3 - E9) / (R * T2) = -((2 * E1 - E3 - E9) * (1 / (R * T2))) := by ring
    have e2 : -(2 * E1 - E3 - E9) / (R * T1) = -((2 * E1 - E3 - E9) * (1 / (R * T1))) := by ring
    rw [e1, e2, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hinv hD
  have hprod : T2 * Real.exp (-(2 * E1 - E3 - E9) / (R * T2))
      ≤ T1 * Real.exp (-(2 * E1 - E3 - E9) / (R * T1)) :=
    mul_le_mul hT hexp (Real.exp_pos _).le hT1.le
  have := mul_le_mul_of_nonneg_left hprod hC
  linarith

end LawCP.PremixedFlame
