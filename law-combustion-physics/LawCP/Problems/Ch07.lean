import LawCP.Ch07.RankineHugoniot
import LawCP.Ch07.FlameStructure

/-!
# Laminar premixed flames (Law, Problems of Chapter 7)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 7.1–7.9. For Problem 7.5, the selection of the inflection root and its asymptotic
expansion `T_b − T_infl ≈ 2ε` are not formalized; see the README.

## Main results

* `p1_rayleigh_slope`, `p1_cj_relation`, `p1_cj_states`, `p1_cj_determined` — Problem 7.1: the
  Rayleigh and Hugoniot slopes, the CJ relation `p̂ = v̂/((γ + 1)v̂ − γ)`, and the proof that the
  CJ relation and the Hugoniot determine exactly the states of Eqs. (7.1.20)–(7.1.21).
* `p2_entropy`, `p2_shock_relations`, `p2_entropy_pos`, `p2_weak_shock_bounds`,
  `p2_weak_shock_limit` — Problem 7.2: the perfect-gas entropy, the nonreacting shock relations,
  and the weak-shock entropy jump, proved as two-sided bounds and as the limit
  `(s_b − s_u)/(R(M_u² − 1)³) → 2γ/(3(γ + 1)²)`.
* `p3_stationary_iff`, `p3_second_at_stationary`, `p3_cj_detonation_min`,
  `p3_cj_deflagration_max` — Problem 7.3: the entropy along the Hugoniot is stationary exactly
  at the CJ points, with a minimum at the CJ detonation and a maximum at the CJ deflagration.
* `p4_critical_temperature`, `p4_maximum`, `p4_bounds` — Problem 7.4: the temperature of maximum
  reaction rate and the bounds on `T_b − T_max`.
* `p5_inflection_cleared`, `p5_inflection_theta` — Problem 7.5: the exact inflection condition
  of the reaction-rate profile in the preheat zone.
* `p6_eigenvalue`, `p6_burning_flux`, `p6_ratio`, `p7_eigenvalue`, `p7_burning_flux` —
  Problems 7.6 and 7.7: the two-reactant and the one-reactant (coupling-function) burning
  fluxes, which differ by the factor `√(2/Ze)`.
* `p8_slope`, `p8_mean_speed`, `p8_parabolic`, `p8_turbulent_speed` — Problem 7.8: the slot
  Bunsen flame with a parabolic velocity profile: the mean speed `V/A` is exactly `s°`, and the
  "turbulent" flame speed referred to the duct area is `s_T = s° + 2u_o/3`.
* `p9_flame_temperature`, `p9_profiles`, `p9_eigenvalue`, `p9_flame_radius` — Problem 7.9: the
  flame ball: `T̃_f = T̃_u + 1/Le`, outer profiles decaying as `1/r̃`, the eigenvalue
  `Δ = 1/Le²`, and the flame radius.
-/

namespace LawCP.Problems.Ch07

open Real Filter Topology Set LawCP.RankineHugoniot LawCP.PremixedFlame

/-! ### Problem 7.1 -/

/-- Problem 7.1, Eq. (7.1.14): the Rayleigh line `p̂ = 1 − γM_u²(v̂ − 1)` has slope `−γM_u²`, which on
the line equals `(p̂ − 1)/(v̂ − 1)`. The Hugoniot slope (7.1.15) is `hugoniot_slope`. -/
theorem p1_rayleigh_slope {γ M2 p v : ℝ} (hv : v - 1 ≠ 0) (h : p - 1 = -(γ * M2) * (v - 1)) :
    HasDerivAt (fun v => 1 - γ * M2 * (v - 1)) (-(γ * M2)) v ∧ -(γ * M2) = (p - 1) / (v - 1) := by
  refine ⟨((((hasDerivAt_id' v).sub_const 1).const_mul (γ * M2)).const_sub 1).congr_deriv
    (by ring), ?_⟩
  rw [eq_div_iff hv]
  linear_combination -h

/-- Problem 7.1: equating the Rayleigh slope `(p̂ − 1)/(v̂ − 1)` with the Hugoniot slope
`−(p̂ + g)/(v̂ − g)`, `g = (γ − 1)/(γ + 1)`, gives the CJ relation `p̂ = v̂/((γ + 1)v̂ − γ)`. -/
theorem p1_cj_relation {p v γ : ℝ} (hγ : γ + 1 ≠ 0) (hv1 : v - 1 ≠ 0)
    (hvg : v - (γ - 1) / (γ + 1) ≠ 0)
    (h : (p - 1) / (v - 1) = -(p + (γ - 1) / (γ + 1)) / (v - (γ - 1) / (γ + 1))) :
    p * ((γ + 1) * v - γ) = v := by
  rw [div_eq_div_iff hv1 hvg] at h
  have hg : (γ - 1) / (γ + 1) * (γ + 1) = γ - 1 := by field_simp
  linear_combination (γ + 1) / 2 * h + (p - v) / 2 * hg

/-- Problem 7.1: the CJ states (7.1.20)–(7.1.21), `v̂ = 1 + q̂(γ − 1)(1 − s)/γ` and
`p̂ = 1 + q̂(γ − 1)(1 + s)` with `s² = 1 + 2γ/((γ² − 1)q̂)`, satisfy both the CJ relation
`p̂((γ + 1)v̂ − γ) = v̂` and the Hugoniot (7.1.11). -/
theorem p1_cj_states {γ q s v p : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hs : s ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q))
    (hv : v = 1 + q * (γ - 1) / γ * (1 - s)) (hp : p = 1 + q * (γ - 1) * (1 + s)) :
    p * ((γ + 1) * v - γ) = v ∧
      ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hg2q : (γ ^ 2 - 1) * q ≠ 0 := mul_ne_zero hg2 hq0
  have hs' : (γ ^ 2 - 1) * q * (s ^ 2 - 1) = 2 * γ := by
    rw [hs]
    field_simp_ring
  obtain ⟨a, ha_def⟩ : ∃ a, a = q * (γ - 1) / γ := ⟨_, rfl⟩
  rw [← ha_def] at hv
  have ha : γ * a = q * (γ - 1) := by
    rw [ha_def]
    field_simp_ring
  have hk : (γ + 1) * a * (s ^ 2 - 1) = 2 := by
    have h1 : γ * ((γ + 1) * a * (s ^ 2 - 1) - 2) = 0 := by
      linear_combination (γ + 1) * (s ^ 2 - 1) * ha + hs'
    have h2 := (mul_eq_zero.mp h1).resolve_left hγ0
    linarith
  subst hv hp
  constructor
  · linear_combination (1 - s) * ha - q * (γ - 1) * hk
  · linear_combination 2 * (γ + 1) * (1 - s) * ha - (γ + 1) * q * (γ - 1) * hk

/-- Problem 7.1, converse: the CJ relation together with the Hugoniot (7.1.11) determines the CJ
states explicitly. With `s ≡ 1 − γ(v̂ − 1)/(q̂(γ − 1))`, so that `v̂ = 1 + q̂(γ − 1)(1 − s)/γ` as in
(7.1.20), necessarily `s² = 1 + 2γ/((γ² − 1)q̂)`: the two roots `s = ±√(…)` are the CJ detonation
and deflagration. -/
theorem p1_cj_determined {γ q p v : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hcj : p * ((γ + 1) * v - γ) = v)
    (hH : ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1)) :
    (1 - γ * (v - 1) / (q * (γ - 1))) ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q) ∧
      v = 1 + q * (γ - 1) / γ * (1 - (1 - γ * (v - 1) / (q * (γ - 1)))) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have hT : (γ + 1) * (v - 1) * (γ * (v - 1) - 2 * (q * (γ - 1))) - 2 * (q * (γ - 1)) = 0 := by
    have h1 : (γ + 1) * ((γ + 1) * (v - 1) * (γ * (v - 1) - 2 * (q * (γ - 1)))
        - 2 * (q * (γ - 1))) = 0 := by
      linear_combination ((γ + 1) * v - γ) * hH - (γ + 1) * (2 + (γ + 1) * (v - 1)) * hcj
    exact (mul_eq_zero.mp h1).resolve_left hγp
  constructor
  · have key : (1 - γ * (v - 1) / (q * (γ - 1))) ^ 2 - (1 + 2 * γ / ((γ ^ 2 - 1) * q))
        = γ * ((γ + 1) * (v - 1) * (γ * (v - 1) - 2 * (q * (γ - 1))) - 2 * (q * (γ - 1)))
          / ((q * (γ - 1)) ^ 2 * (γ + 1)) := by field_simp_ring
    rw [hT, mul_zero, zero_div] at key
    exact sub_eq_zero.mp key
  · field_simp_ring

/-! ### Problem 7.2 -/

/-- Problem 7.2(a): for a perfect gas with constant `c_p`, `s = c_p ln T − R ln p` satisfies the Gibbs
relation `T ds = dh − v dp` with `dh = c_p dT` and `v = RT/p`, along any path `(T(t), p(t))`. -/
theorem p2_entropy_gibbs {T p dT dp : ℝ → ℝ} {cp R t : ℝ} (hT : HasDerivAt T (dT t) t)
    (hp : HasDerivAt p (dp t) t) (hT0 : T t ≠ 0) (hp0 : p t ≠ 0) :
    HasDerivAt (fun t => cp * Real.log (T t) - R * Real.log (p t))
      ((cp * dT t - R * T t / p t * dp t) / T t) t :=
  (((hT.log hT0).const_mul cp).sub ((hp.log hp0).const_mul R)).congr_deriv (by field_simp_ring)

/-- Problem 7.2(a), integrated: if `s(t)` obeys the Gibbs relation `T ds = c_p dT − (RT/p) dp` along a
path on `[t₀, t₁]` with `T, p > 0`, then `s(t₁) − s(t₀) = c_p ln(T₁/T₀) − R ln(p₁/p₀)`, that is,
`s = c_p ln T − R ln p + constant`. -/
theorem p2_entropy {s T p ds dT dp : ℝ → ℝ} {cp R t0 t1 : ℝ} (h01 : t0 ≤ t1)
    (hs : ∀ t ∈ Icc t0 t1, HasDerivAt s (ds t) t) (hT : ∀ t ∈ Icc t0 t1, HasDerivAt T (dT t) t)
    (hp : ∀ t ∈ Icc t0 t1, HasDerivAt p (dp t) t) (hT0 : ∀ t ∈ Icc t0 t1, 0 < T t)
    (hp0 : ∀ t ∈ Icc t0 t1, 0 < p t)
    (hgibbs : ∀ t ∈ Icc t0 t1, T t * ds t = cp * dT t - R * T t / p t * dp t) :
    s t1 - s t0 = cp * Real.log (T t1 / T t0) - R * Real.log (p t1 / p t0) := by
  have hz : ∀ t ∈ Icc t0 t1,
      HasDerivAt (fun t => s t - (cp * Real.log (T t) - R * Real.log (p t))) 0 t := by
    intro t ht
    have h1 := p2_entropy_gibbs (cp := cp) (R := R) (hT t ht) (hp t ht) (hT0 t ht).ne'
      (hp0 t ht).ne'
    refine ((hs t ht).sub h1).congr_deriv ?_
    have hTt := (hT0 t ht).ne'
    rw [← hgibbs t ht]
    field_simp_ring
  have h : s t0 - (cp * Real.log (T t0) - R * Real.log (p t0))
      = s t1 - (cp * Real.log (T t1) - R * Real.log (p t1)) :=
    eq_of_hasDerivAt_zero (f := fun t => s t - (cp * Real.log (T t) - R * Real.log (p t))) h01 hz
  have m1 : t1 ∈ Icc t0 t1 := ⟨h01, le_rfl⟩
  have m0 : t0 ∈ Icc t0 t1 := ⟨le_rfl, h01⟩
  rw [Real.log_div (hT0 t1 m1).ne' (hT0 t0 m0).ne', Real.log_div (hp0 t1 m1).ne' (hp0 t0 m0).ne']
  linear_combination -h

/-- Problem 7.2(b): across a nonreacting shock (`q̂ = 0`), the Rayleigh line and the Hugoniot give,
for the nontrivial solution `v̂ ≠ 1`, `v̂ = ρ_u/ρ_b = (2 + (γ − 1)M_u²)/((γ + 1)M_u²)` and
`p̂ = 1 + 2γ(M_u² − 1)/(γ + 1)`. -/
theorem p2_shock_relations {p v γ M2 : ℝ} (hγ0 : γ ≠ 0) (hγ : γ + 1 ≠ 0) (hM : M2 ≠ 0)
    (hv1 : v - 1 ≠ 0) (hR : p - 1 = -(γ * M2) * (v - 1))
    (hH : ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ) :
    v = (2 + (γ - 1) * M2) / ((γ + 1) * M2) ∧ p = 1 + 2 * γ * (M2 - 1) / (γ + 1) := by
  have hq := rh_quadratic (q := 0) hγ hR (by linear_combination hH)
  have h1 : (v - 1) * (γ * ((γ + 1) * M2 * (v - 1) - 2 * (1 - M2))) = 0 := by
    linear_combination hq
  have hlin := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hv1)).resolve_left hγ0
  constructor
  · rw [eq_div_iff (mul_ne_zero hγ hM)]
    linear_combination hlin
  · have h2 : p - 1 = 2 * γ * (M2 - 1) / (γ + 1) := by
      rw [eq_div_iff hγ]
      linear_combination (γ + 1) * hR - γ * hlin
    linarith

/-- The entropy jump across a shock with `M_u² = 1 + m`, in units of `R`:
`(s_b − s_u)/R = [ln p̂ − γ ln(ρ_b/ρ_u)]/(γ − 1)` with `p̂ = (γ + 1 + 2γm)/(γ + 1)` and
`ρ_b/ρ_u = (γ + 1)(1 + m)/(γ + 1 + (γ − 1)m)` (see `shockEntropy_eq`). -/
noncomputable def shockEntropy (γ m : ℝ) : ℝ :=
  (Real.log (γ + 1 + 2 * γ * m) - Real.log (γ + 1)
    - γ * (Real.log (γ + 1) + Real.log (1 + m) - Real.log (γ + 1 + (γ - 1) * m))) / (γ - 1)

/-- The denominator `(γ + 1 + 2γm)(1 + m)(γ + 1 + (γ − 1)m)` of `d(shockEntropy)/dm`. -/
noncomputable def shockD (γ m : ℝ) : ℝ := (γ + 1 + 2 * γ * m) * (1 + m) * (γ + 1 + (γ - 1) * m)

theorem shockEntropy_zero (γ : ℝ) : shockEntropy γ 0 = 0 := by
  unfold shockEntropy
  simp

theorem shockD_zero (γ : ℝ) : shockD γ 0 = (γ + 1) ^ 2 := by
  unfold shockD
  ring

/-- `shockEntropy` is the entropy jump written with `p̂` and `ρ_b/ρ_u` from `p2_shock_relations`. -/
theorem shockEntropy_eq {γ m : ℝ} (hγ : 0 < γ + 1) (hA : 0 < γ + 1 + 2 * γ * m) (hB : 0 < 1 + m)
    (hC : 0 < γ + 1 + (γ - 1) * m) :
    (Real.log ((γ + 1 + 2 * γ * m) / (γ + 1))
        - γ * Real.log ((γ + 1) * (1 + m) / (γ + 1 + (γ - 1) * m))) / (γ - 1)
      = shockEntropy γ m := by
  unfold shockEntropy
  rw [Real.log_div hA.ne' hγ.ne', Real.log_div (mul_pos hγ hB).ne' hC.ne',
    Real.log_mul hγ.ne' hB.ne']

theorem shockD_pos {γ x : ℝ} (hA : 0 < γ + 1 + 2 * γ * x) (hB : 0 < 1 + x)
    (hC : 0 < γ + 1 + (γ - 1) * x) : 0 < shockD γ x := by
  unfold shockD
  exact mul_pos (mul_pos hA hB) hC

theorem shockD_mono {γ x y : ℝ} (hγ : 1 < γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    shockD γ x ≤ shockD γ y := by
  unfold shockD
  have h1 : 2 * γ * x ≤ 2 * γ * y := mul_le_mul_of_nonneg_left hxy (by linarith)
  have h2 : (γ - 1) * x ≤ (γ - 1) * y := mul_le_mul_of_nonneg_left hxy (by linarith)
  have h3 : 0 ≤ 2 * γ * x := mul_nonneg (by linarith) hx
  have h4 : 0 ≤ (γ - 1) * x := mul_nonneg (by linarith) hx
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith)
    (by linarith) (mul_nonneg (by linarith) (by linarith))

/-- `d(shockEntropy)/dm = 2γm²/((γ + 1 + 2γm)(1 + m)(γ + 1 + (γ − 1)m))`. -/
theorem shockEntropy_hasDerivAt {γ m : ℝ} (hγ : γ - 1 ≠ 0) (hA : 0 < γ + 1 + 2 * γ * m)
    (hB : 0 < 1 + m) (hC : 0 < γ + 1 + (γ - 1) * m) :
    HasDerivAt (shockEntropy γ) (2 * γ * m ^ 2 / shockD γ m) m := by
  have dA : HasDerivAt (fun x => γ + 1 + 2 * γ * x) (2 * γ * 1) m :=
    ((hasDerivAt_id' m).const_mul (2 * γ)).const_add (γ + 1)
  have dB : HasDerivAt (fun x => 1 + x) 1 m := (hasDerivAt_id' m).const_add 1
  have dC : HasDerivAt (fun x => γ + 1 + (γ - 1) * x) ((γ - 1) * 1) m :=
    ((hasDerivAt_id' m).const_mul (γ - 1)).const_add (γ + 1)
  have h := (((dA.log hA.ne').sub_const (Real.log (γ + 1))).sub
    ((((dB.log hB.ne').const_add (Real.log (γ + 1))).sub (dC.log hC.ne')).const_mul γ)).div_const
      (γ - 1)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  unfold shockD
  refine h.congr_deriv ?_
  field_simp_ring

/-- Problem 7.2(b): the entropy jump is positive across a compression shock, `M_u > 1`. -/
theorem p2_entropy_pos {γ m : ℝ} (hγ : 1 < γ) (hm : 0 < m) : 0 < shockEntropy γ m := by
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hd : ∀ x ∈ Icc 0 m, HasDerivAt (shockEntropy γ) (2 * γ * x ^ 2 / shockD γ x) x := by
    intro x hx
    have h1 : 0 ≤ 2 * γ * x := mul_nonneg (by linarith) hx.1
    have h2 : 0 ≤ (γ - 1) * x := mul_nonneg (by linarith) hx.1
    exact shockEntropy_hasDerivAt hγ1 (by linarith) (by linarith [hx.1]) (by linarith)
  have hpos : ∀ x ∈ Ioo 0 m, 0 < 2 * γ * x ^ 2 / shockD γ x := by
    intro x hx
    have h1 : 0 ≤ 2 * γ * x := mul_nonneg (by linarith) hx.1.le
    have h2 : 0 ≤ (γ - 1) * x := mul_nonneg (by linarith) hx.1.le
    exact div_pos (mul_pos (by linarith) (pow_pos hx.1 2))
      (shockD_pos (by linarith) (by linarith [hx.1]) (by linarith))
  have key := lt_of_hasDerivAt_pos (f := shockEntropy γ)
    (f' := fun x => 2 * γ * x ^ 2 / shockD γ x) hm hd hpos
  rwa [shockEntropy_zero] at key

/-- Problem 7.2(b): the entropy jump would be negative for `M_u < 1` (here `−1 < m < 0`, with
`p̂ > 0`), so such shocks cannot exist in adiabatic flow. -/
theorem p2_entropy_neg {γ m : ℝ} (hγ : 1 < γ) (hm : m < 0) (hA : 0 < γ + 1 + 2 * γ * m) :
    shockEntropy γ m < 0 := by
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hB : 0 < 1 + m := by
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ γ)
    nlinarith
  have hd : ∀ x ∈ Icc m 0, HasDerivAt (shockEntropy γ) (2 * γ * x ^ 2 / shockD γ x) x := by
    intro x hx
    have h1 : 2 * γ * m ≤ 2 * γ * x := mul_le_mul_of_nonneg_left hx.1 (by linarith)
    have h2 : (γ - 1) * (-1) < (γ - 1) * x :=
      mul_lt_mul_of_pos_left (by linarith [hx.1]) (by linarith)
    exact shockEntropy_hasDerivAt hγ1 (by linarith) (by linarith [hx.1]) (by linarith)
  have hpos : ∀ x ∈ Ioo m 0, 0 < 2 * γ * x ^ 2 / shockD γ x := by
    intro x hx
    have h1 : 2 * γ * m ≤ 2 * γ * x := mul_le_mul_of_nonneg_left hx.1.le (by linarith)
    have h2 : (γ - 1) * (-1) < (γ - 1) * x :=
      mul_lt_mul_of_pos_left (by linarith [hx.1]) (by linarith)
    have hx2 : 0 < x ^ 2 := by nlinarith [hx.2]
    exact div_pos (mul_pos (by linarith) hx2)
      (shockD_pos (by linarith) (by linarith [hx.1]) (by linarith))
  have key := lt_of_hasDerivAt_pos (f := shockEntropy γ)
    (f' := fun x => 2 * γ * x ^ 2 / shockD γ x) hm hd hpos
  rwa [shockEntropy_zero] at key

/-- Problem 7.2(b), the weak-shock estimate as two-sided bounds: for `m = M_u² − 1 ≥ 0`,
`2γm³/(3D(m)) ≤ (s_b − s_u)/R ≤ 2γm³/(3(γ + 1)²)`, where `D(m) = shockD γ m → (γ + 1)²`. -/
theorem p2_weak_shock_bounds {γ m : ℝ} (hγ : 1 < γ) (hm : 0 ≤ m) :
    2 * γ * m ^ 3 / (3 * shockD γ m) ≤ shockEntropy γ m ∧
      shockEntropy γ m ≤ 2 * γ * m ^ 3 / (3 * (γ + 1) ^ 2) := by
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hγp : 0 < (γ + 1) ^ 2 := pow_pos (by linarith) 2
  have hABC : ∀ x, 0 ≤ x → 0 < γ + 1 + 2 * γ * x ∧ 0 < 1 + x ∧ 0 < γ + 1 + (γ - 1) * x := by
    intro x hx
    have h1 : 0 ≤ 2 * γ * x := mul_nonneg (by linarith) hx
    have h2 : 0 ≤ (γ - 1) * x := mul_nonneg (by linarith) hx
    exact ⟨by linarith, by linarith, by linarith⟩
  have hd : ∀ x ∈ Icc 0 m, HasDerivAt (shockEntropy γ) (2 * γ * x ^ 2 / shockD γ x) x :=
    fun x hx => shockEntropy_hasDerivAt hγ1 (hABC x hx.1).1 (hABC x hx.1).2.1 (hABC x hx.1).2.2
  have hDpos : ∀ x, 0 ≤ x → 0 < shockD γ x := fun x hx =>
    shockD_pos (hABC x hx).1 (hABC x hx).2.1 (hABC x hx).2.2
  have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have hDm := hDpos m hm
  have hDm' := hDm.ne'
  constructor
  · have hmono : shockEntropy γ 0 - 2 * γ * (0 : ℝ) ^ 3 / (3 * shockD γ m)
        ≤ shockEntropy γ m - 2 * γ * m ^ 3 / (3 * shockD γ m) :=
      le_of_hasDerivAt_nonneg (f := fun x => shockEntropy γ x - 2 * γ * x ^ 3 / (3 * shockD γ m))
        (f' := fun x => 2 * γ * x ^ 2 / shockD γ x - 2 * γ * (3 * x ^ 2) / (3 * shockD γ m)) hm
        (fun x hx => (hd x hx).sub (((h3 x).const_mul (2 * γ)).div_const (3 * shockD γ m)))
        (fun x hx => by
          have hDx := hDpos x hx.1.le
          have hle : shockD γ x ≤ shockD γ m := shockD_mono hγ hx.1.le hx.2.le
          have h1 : 1 / shockD γ m ≤ 1 / shockD γ x := one_div_le_one_div_of_le hDx hle
          have h2 := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * γ) (sq_nonneg x))
          have e1 : 2 * γ * x ^ 2 / shockD γ x = 2 * γ * x ^ 2 * (1 / shockD γ x) := by ring
          have e2 : 2 * γ * (3 * x ^ 2) / (3 * shockD γ m) = 2 * γ * x ^ 2 * (1 / shockD γ m) := by
            field_simp_ring
          show 0 ≤ 2 * γ * x ^ 2 / shockD γ x - 2 * γ * (3 * x ^ 2) / (3 * shockD γ m)
          linarith)
    have e0 : shockEntropy γ 0 - 2 * γ * (0 : ℝ) ^ 3 / (3 * shockD γ m) = 0 := by
      rw [shockEntropy_zero]
      ring
    linarith
  · have hmono : 2 * γ * (0 : ℝ) ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ 0
        ≤ 2 * γ * m ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ m :=
      le_of_hasDerivAt_nonneg (f := fun x => 2 * γ * x ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ x)
        (f' := fun x => 2 * γ * (3 * x ^ 2) / (3 * (γ + 1) ^ 2) - 2 * γ * x ^ 2 / shockD γ x) hm
        (fun x hx => (((h3 x).const_mul (2 * γ)).div_const (3 * (γ + 1) ^ 2)).sub (hd x hx))
        (fun x hx => by
          have hle : (γ + 1) ^ 2 ≤ shockD γ x := by
            rw [← shockD_zero]
            exact shockD_mono hγ le_rfl hx.1.le
          have h1 : 1 / shockD γ x ≤ 1 / (γ + 1) ^ 2 := one_div_le_one_div_of_le hγp hle
          have h2 := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * γ) (sq_nonneg x))
          have e1 : 2 * γ * x ^ 2 / shockD γ x = 2 * γ * x ^ 2 * (1 / shockD γ x) := by ring
          have e2 : 2 * γ * (3 * x ^ 2) / (3 * (γ + 1) ^ 2)
              = 2 * γ * x ^ 2 * (1 / (γ + 1) ^ 2) := by
            have h3 : (3 : ℝ) * (γ + 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hγp.ne'
            linear_combination (2 * γ * x ^ 2 * ((γ + 1) ^ 2)⁻¹) * mul_inv_cancel₀ h3
              + (-6 * γ * x ^ 2 * (3 * (γ + 1) ^ 2)⁻¹) * mul_inv_cancel₀ hγp.ne'
          show 0 ≤ 2 * γ * (3 * x ^ 2) / (3 * (γ + 1) ^ 2) - 2 * γ * x ^ 2 / shockD γ x
          linarith)
    have e0 : 2 * γ * (0 : ℝ) ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ 0 = 0 := by
      rw [shockEntropy_zero]
      ring
    linarith

/-- Problem 7.2(b), the weak-shock result `(s_b − s_u)/R ≈ 2γ(M_u² − 1)³/(3(γ + 1)²)`, in the precise
form `shockEntropy(m)/m³ → 2γ/(3(γ + 1)²)` as `m = M_u² − 1 → 0⁺`. -/
theorem p2_weak_shock_limit {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun m => shockEntropy γ m / m ^ 3) (𝓝[>] 0) (𝓝 (2 * γ / (3 * (γ + 1) ^ 2))) := by
  have hγp : 0 < (γ + 1) ^ 2 := pow_pos (by linarith) 2
  have hDc : Continuous fun m => shockD γ m := by
    simp only [shockD]
    fun_prop
  have hD0 : 3 * shockD γ 0 ≠ 0 := by
    rw [shockD_zero]
    exact mul_ne_zero three_ne_zero hγp.ne'
  have hl : Tendsto (fun m => 2 * γ * (3 * shockD γ m)⁻¹) (𝓝 0)
      (𝓝 (2 * γ * (3 * shockD γ 0)⁻¹)) :=
    (((hDc.tendsto 0).const_mul 3).inv₀ hD0).const_mul (2 * γ)
  rw [shockD_zero, ← div_eq_mul_inv] at hl
  have hl' : Tendsto (fun m => 2 * γ / (3 * shockD γ m)) (𝓝[>] 0)
      (𝓝 (2 * γ / (3 * (γ + 1) ^ 2))) :=
    (hl.mono_left nhdsWithin_le_nhds).congr fun m => by ring
  have hlow : ∀ m ∈ Ioi (0 : ℝ), 2 * γ / (3 * shockD γ m) ≤ shockEntropy γ m / m ^ 3 := by
    intro m hm
    have hm0 : 0 < m := hm
    obtain ⟨b1, -⟩ := p2_weak_shock_bounds hγ hm0.le
    have h1 : 0 < 2 * γ * m := mul_pos (by linarith) hm0
    have h2 : 0 < (γ - 1) * m := mul_pos (by linarith) hm0
    have hD : 0 < shockD γ m := shockD_pos (by linarith) (by linarith) (by linarith)
    have hm3 : 0 < m ^ 3 := pow_pos hm0 3
    have hD' := hD.ne'
    have hm3' := hm3.ne'
    have e : shockEntropy γ m / m ^ 3 - 2 * γ / (3 * shockD γ m)
        = (shockEntropy γ m - 2 * γ * m ^ 3 / (3 * shockD γ m)) / m ^ 3 := by field_simp_ring
    have : 0 ≤ (shockEntropy γ m - 2 * γ * m ^ 3 / (3 * shockD γ m)) / m ^ 3 :=
      div_nonneg (by linarith) hm3.le
    linarith
  have hup : ∀ m ∈ Ioi (0 : ℝ), shockEntropy γ m / m ^ 3 ≤ 2 * γ / (3 * (γ + 1) ^ 2) := by
    intro m hm
    have hm0 : 0 < m := hm
    obtain ⟨-, b2⟩ := p2_weak_shock_bounds hγ hm0.le
    have hm3 : 0 < m ^ 3 := pow_pos hm0 3
    have hm3' := hm3.ne'
    have hγp' := hγp.ne'
    have e : 2 * γ / (3 * (γ + 1) ^ 2) - shockEntropy γ m / m ^ 3
        = (2 * γ * m ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ m) / m ^ 3 := by field_simp_ring
    have : 0 ≤ (2 * γ * m ^ 3 / (3 * (γ + 1) ^ 2) - shockEntropy γ m) / m ^ 3 :=
      div_nonneg (by linarith) hm3.le
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' tendsto_const_nhds
    (eventually_nhdsWithin_of_forall hlow) (eventually_nhdsWithin_of_forall hup)

/-! ### Problem 7.3 -/

/-- Problem 7.3, Eq. (7.S.10): with `s = c_p ln T − R ln p`, `c_p = γR/(γ − 1)` and the ideal-gas
`T̂ = p̂v̂`, `s_b − s_u = R[ln p̂ + γ ln v̂]/(γ − 1)`. -/
theorem p3_entropy_jump {R γ p v : ℝ} (hγ : γ - 1 ≠ 0) (hp : 0 < p) (hv : 0 < v) :
    γ * R / (γ - 1) * Real.log (p * v) - R * Real.log p
      = R / (γ - 1) * (Real.log p + γ * Real.log v) := by
  rw [Real.log_mul hp.ne' hv.ne']
  field_simp_ring

/-- The Hugoniot `P(v̂) = K/(v̂ − g) − g` satisfies `P' = −(P + g)/(v̂ − g)` (`hugoniot_slope`). -/
theorem p3_hugoniot_slope {K g v : ℝ} (hv : v - g ≠ 0) :
    HasDerivAt (fun v => K / (v - g) - g) (-((K / (v - g) - g) + g) / (v - g)) v :=
  (hugoniot_slope (K := K) hv).1.congr_deriv (hugoniot_slope (K := K) hv).2

/-- Problem 7.3: along a curve `p̂ = P(v̂)` with `P' = −(P + g)/(v̂ − g)` (the Hugoniot), the entropy
function `σ = ln P + γ ln v̂ = (γ − 1)(s_b − s_u)/R` has `σ' = P'/P + γ/v̂` and
`σ'' = (P''P − P'²)/P² − γ/v̂²` with `P'' = 2(P + g)/(v̂ − g)²`. -/
theorem p3_entropy_derivs {P : ℝ → ℝ} {g γ v : ℝ} (hvg : v - g ≠ 0) (hP0 : P v ≠ 0) (hv : v ≠ 0)
    (hP : HasDerivAt P (-(P v + g) / (v - g)) v) :
    HasDerivAt (fun w => Real.log (P w) + γ * Real.log w) (-(P v + g) / (v - g) / P v + γ / v) v ∧
      HasDerivAt (fun w => -(P w + g) / (w - g) / P w + γ / w)
        ((2 * (P v + g) / (v - g) ^ 2 * P v - (-(P v + g) / (v - g)) ^ 2) / P v ^ 2 - γ / v ^ 2)
        v := by
  constructor
  · exact ((hP.log hP0).add ((Real.hasDerivAt_log hv).const_mul γ)).congr_deriv (by ring)
  · have hQ := ((hP.add_const g).neg).div ((hasDerivAt_id' v).sub_const g) hvg
    have hR := (hasDerivAt_const v γ).div (hasDerivAt_id' v) hv
    exact ((hQ.div hP hP0).add hR).congr_deriv (by field_simp_ring)

/-- Problem 7.3: with `g = (γ − 1)/(γ + 1)`, the entropy along the Hugoniot is stationary,
`σ' = −(p̂ + g)/((v̂ − g)p̂) + γ/v̂ = 0`, exactly at the CJ relation `p̂((γ + 1)v̂ − γ) = v̂`. -/
theorem p3_stationary_iff {p v γ g : ℝ} (hg : g * (γ + 1) = γ - 1) (hγ : γ + 1 ≠ 0)
    (hγ1 : γ - 1 ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hvg : v - g ≠ 0) :
    -(p + g) / (v - g) / p + γ / v = 0 ↔ p * ((γ + 1) * v - γ) = v := by
  have key : (γ + 1) * p * v * (v - g) * (-(p + g) / (v - g) / p + γ / v)
      = (γ - 1) * (p * ((γ + 1) * v - γ) - v) := by
    have e : (γ + 1) * p * v * (v - g) * (-(p + g) / (v - g) / p + γ / v)
        = (γ + 1) * (-(p + g) * v + γ * p * (v - g)) := by field_simp_ring
    rw [e]
    linear_combination (-(v + γ * p)) * hg
  have hne : (γ + 1) * p * v * (v - g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hγ hp) hv) hvg
  constructor
  · intro h0
    rw [h0, mul_zero] at key
    have := (mul_eq_zero.mp key.symm).resolve_left hγ1
    linarith
  · intro hcj
    have h2 : (γ + 1) * p * v * (v - g) * (-(p + g) / (v - g) / p + γ / v) = 0 := by
      rw [key]
      linear_combination (γ - 1) * hcj
    exact (mul_eq_zero.mp h2).resolve_left hne

/-- Problem 7.3: at a stationary point of the entropy along the Hugoniot,
`σ'' = γ(γ − 1)(1 − v̂)/(v̂²(v̂ − g))`. -/
theorem p3_second_at_stationary {p v γ g : ℝ} (hg : g * (γ + 1) = γ - 1) (hp : p ≠ 0)
    (hv : v ≠ 0) (hvg : v - g ≠ 0) (hstat : -(p + g) / (v - g) / p + γ / v = 0) :
    (2 * (p + g) / (v - g) ^ 2 * p - (-(p + g) / (v - g)) ^ 2) / p ^ 2 - γ / v ^ 2
      = γ * (γ - 1) * (1 - v) / (v ^ 2 * (v - g)) := by
  have e1 : (-(p + g) / (v - g) / p + γ / v) * (p * v * (v - g))
      = -(p + g) * v + γ * p * (v - g) := by field_simp_ring
  rw [hstat, zero_mul] at e1
  have hpg : (p + g) * v = γ * p * (v - g) := by linear_combination e1
  have key : p ^ 2 * v ^ 2 * (v - g) ^ 2 *
      ((2 * (p + g) / (v - g) ^ 2 * p - (-(p + g) / (v - g)) ^ 2) / p ^ 2 - γ / v ^ 2
        - γ * (γ - 1) * (1 - v) / (v ^ 2 * (v - g)))
      = v ^ 2 * (2 * (p + g) * p - (p + g) ^ 2) - γ * p ^ 2 * (v - g) ^ 2
        - γ * (γ - 1) * (1 - v) * p ^ 2 * (v - g) := by field_simp_ring
  have hE : v ^ 2 * (2 * (p + g) * p - (p + g) ^ 2) - γ * p ^ 2 * (v - g) ^ 2
      - γ * (γ - 1) * (1 - v) * p ^ 2 * (v - g) = 0 := by
    linear_combination (2 * p * v - ((p + g) * v + γ * p * (v - g))) * hpg
      + γ * p ^ 2 * (v - g) * hg
  rw [hE] at key
  have hne : p ^ 2 * v ^ 2 * (v - g) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hv)) (pow_ne_zero 2 hvg)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

/-- Problem 7.3: at the CJ detonation (`g < v̂ < 1`), `σ'' > 0`: the entropy is a minimum. -/
theorem p3_cj_detonation_min {γ g v : ℝ} (hγ : 1 < γ) (hv : 0 < v) (hgv : g < v) (hv1 : v < 1) :
    0 < γ * (γ - 1) * (1 - v) / (v ^ 2 * (v - g)) :=
  div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (pow_pos hv 2) (by linarith))

/-- Problem 7.3: at the CJ deflagration (`v̂ > 1 > g`), `σ'' < 0`: the entropy is a maximum. -/
theorem p3_cj_deflagration_max {γ g v : ℝ} (hγ : 1 < γ) (hg : g < 1) (hv1 : 1 < v) :
    γ * (γ - 1) * (1 - v) / (v ^ 2 * (v - g)) < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (pow_pos (by linarith) 2) (by linarith))

/-! ### Problem 7.4 -/

/-- Problem 7.4: with `Ỹ = T̃_b° − T̃` (Eq. (7.3.12)), the `n`th-order rate `ω = (T_b − T)ⁿ e^{−T_a/T}`
(`n = k + 1`) has `ω' = (T_b − T)ᵏ e^{−T_a/T} [T_a(T_b − T)/T² − n]`. -/
theorem p4_rate_deriv {Ta Tb T : ℝ} (k : ℕ) (hT : T ≠ 0) :
    HasDerivAt (fun T => (Tb - T) ^ (k + 1) * Real.exp (-Ta / T))
      ((Tb - T) ^ k * Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - (k + 1))) T := by
  have h := (((hasDerivAt_id' T).const_sub Tb).pow (k + 1)).mul (hasDerivAt_exp_neg_div Ta hT)
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  ring

/-- Problem 7.4: at an interior maximum (`ω' = 0`, `T < T_b`), `T_a(T_b − T) = nT²`. -/
theorem p4_critical {Ta Tb T : ℝ} {k : ℕ} (hT : T ≠ 0) (hTb : T < Tb)
    (h : (Tb - T) ^ k * Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - (k + 1)) = 0) :
    Ta * (Tb - T) = (k + 1) * T ^ 2 := by
  have h1 : (Tb - T) ^ k * Real.exp (-Ta / T) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (sub_pos.mpr hTb).ne') (Real.exp_pos _).ne'
  have h2 := (mul_eq_zero.mp h).resolve_left h1
  have h3 : Ta * (Tb - T) / T ^ 2 = k + 1 := by linarith
  rw [div_eq_iff (pow_ne_zero 2 hT)] at h3
  exact h3

/-- Problem 7.4: the critical temperature is `T_m = 2T_b/(1 + √(1 + 4nT_b/T_a))`; it satisfies
`T_a(T_b − T_m) = nT_m²` and `0 < T_m < T_b`. -/
theorem p4_critical_temperature {Ta Tb n Tm : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb) (hn : 0 < n)
    (hTm : Tm = 2 * Tb / (1 + Real.sqrt (1 + 4 * n * Tb / Ta))) :
    Ta * (Tb - Tm) = n * Tm ^ 2 ∧ 0 < Tm ∧ Tm < Tb := by
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (1 + 4 * n * Tb / Ta) := ⟨_, rfl⟩
  rw [← hS_def] at hTm
  have hX : 0 < 4 * n * Tb / Ta := div_pos (mul_pos (mul_pos (by norm_num) hn) hTb) hTa
  have hS0 : 0 ≤ S := by
    rw [hS_def]
    exact Real.sqrt_nonneg _
  have hS2 : S ^ 2 = 1 + 4 * n * Tb / Ta := by
    rw [hS_def]
    exact Real.sq_sqrt (by linarith)
  have hS1 : 1 < S := by nlinarith
  have h1S : 0 < 1 + S := by linarith
  have h1S' := h1S.ne'
  have hTa' := hTa.ne'
  subst hTm
  refine ⟨?_, div_pos (by linarith) h1S, ?_⟩
  · have e : Ta * (Tb - 2 * Tb / (1 + S)) - n * (2 * Tb / (1 + S)) ^ 2
        = Tb * (Ta * (S ^ 2 - 1) - 4 * n * Tb) / (1 + S) ^ 2 := by field_simp_ring
    have h2 : Ta * (S ^ 2 - 1) - 4 * n * Tb = 0 := by
      rw [hS2]
      field_simp_ring
    rw [h2, mul_zero, zero_div] at e
    exact sub_eq_zero.mp e
  · have e : Tb - 2 * Tb / (1 + S) = Tb * (S - 1) / (1 + S) := by field_simp_ring
    have : 0 < Tb * (S - 1) / (1 + S) := div_pos (mul_pos hTb (by linarith)) h1S
    linarith

/-- Problem 7.4: the critical temperature maximizes the rate on `(0, T_b]`. -/
theorem p4_maximum {Ta Tb Tm : ℝ} {k : ℕ} (hTa : 0 < Ta) (hTm0 : 0 < Tm) (hTmb : Tm < Tb)
    (hcrit : Ta * (Tb - Tm) = (k + 1) * Tm ^ 2) {T : ℝ} (hT0 : 0 < T) (hTb : T ≤ Tb) :
    (Tb - T) ^ (k + 1) * Real.exp (-Ta / T) ≤ (Tb - Tm) ^ (k + 1) * Real.exp (-Ta / Tm) := by
  have hderiv : ∀ x, 0 < x → HasDerivAt (fun T => (Tb - T) ^ (k + 1) * Real.exp (-Ta / T))
      ((Tb - x) ^ k * Real.exp (-Ta / x) * (Ta * (Tb - x) / x ^ 2 - (k + 1))) x :=
    fun x hx => p4_rate_deriv k hx.ne'
  have hsign : ∀ x, 0 < x → Ta * (Tb - x) / x ^ 2 - (k + 1)
      = (Ta * (Tb - x) - (k + 1) * x ^ 2) / x ^ 2 := by
    intro x hx
    have := hx.ne'
    field_simp_ring
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rcases le_total T Tm with h | h
  · refine le_of_hasDerivAt_nonneg (f := fun T => (Tb - T) ^ (k + 1) * Real.exp (-Ta / T))
      (f' := fun x => (Tb - x) ^ k * Real.exp (-Ta / x) * (Ta * (Tb - x) / x ^ 2 - (k + 1))) h
      (fun x hx => hderiv x (lt_of_lt_of_le hT0 hx.1)) ?_
    intro x hx
    have hx0 : 0 < x := lt_trans hT0 hx.1
    have hxb : 0 < Tb - x := by linarith [hx.2]
    have hq : 0 < Ta * (Tb - x) - (k + 1) * x ^ 2 := by
      have h1 : Ta * (Tb - Tm) < Ta * (Tb - x) := mul_lt_mul_of_pos_left (by linarith [hx.2]) hTa
      have hsq : x ^ 2 < Tm ^ 2 := by nlinarith [hx.2]
      have h2 : (k + 1) * x ^ 2 < (k + 1) * Tm ^ 2 := mul_lt_mul_of_pos_left hsq hk1
      linarith
    show 0 ≤ (Tb - x) ^ k * Real.exp (-Ta / x) * (Ta * (Tb - x) / x ^ 2 - (k + 1))
    rw [hsign x hx0]
    exact mul_nonneg (mul_nonneg (pow_nonneg hxb.le k) (Real.exp_pos _).le)
      (div_pos hq (pow_pos hx0 2)).le
  · have hle : -((Tb - Tm) ^ (k + 1) * Real.exp (-Ta / Tm))
        ≤ -((Tb - T) ^ (k + 1) * Real.exp (-Ta / T)) :=
      le_of_hasDerivAt_nonneg (f := fun T => -((Tb - T) ^ (k + 1) * Real.exp (-Ta / T)))
        (f' := fun x => -((Tb - x) ^ k * Real.exp (-Ta / x) * (Ta * (Tb - x) / x ^ 2 - (k + 1)))) h
        (fun x hx => (hderiv x (lt_of_lt_of_le hTm0 hx.1)).neg)
        (fun x hx => by
          have hx0 : 0 < x := lt_trans hTm0 hx.1
          have hxb : 0 < Tb - x := by linarith [hx.2]
          have hq : Ta * (Tb - x) - (k + 1) * x ^ 2 < 0 := by
            have h1 : Ta * (Tb - x) < Ta * (Tb - Tm) :=
              mul_lt_mul_of_pos_left (by linarith [hx.1]) hTa
            have hsq : Tm ^ 2 < x ^ 2 := by nlinarith [hx.1]
            have h2 : (k + 1) * Tm ^ 2 < (k + 1) * x ^ 2 := mul_lt_mul_of_pos_left hsq hk1
            linarith
          show 0 ≤ -((Tb - x) ^ k * Real.exp (-Ta / x) * (Ta * (Tb - x) / x ^ 2 - (k + 1)))
          rw [hsign x hx0]
          have h3 : 0 < (Tb - x) ^ k * Real.exp (-Ta / x) := mul_pos (pow_pos hxb k) (Real.exp_pos _)
          have h4 := mul_neg_of_pos_of_neg h3 (div_neg_of_neg_of_pos hq (pow_pos hx0 2))
          linarith)
    linarith

/-- Problem 7.4: if `T_a(T_b − T_m) = nT_m²` with `0 < T_m < T_b` and `nT_b ≤ T_a`, then
`(nT_b/T_a)(1 − nT_b/T_a)² ≤ (T_b − T_m)/T_b ≤ nT_b/T_a`, written without division as below:
the temperature of maximum reaction rate lies below `T_b` by the fractional amount `nT_b/T_a`
to leading order (`T_b/T_a` for a first-order reaction). -/
theorem p4_bounds {Ta Tb Tm n : ℝ} (hn : 0 < n) (hTm0 : 0 < Tm) (hTmb : Tm < Tb)
    (hsmall : n * Tb ≤ Ta) (hcrit : Ta * (Tb - Tm) = n * Tm ^ 2) :
    n * Tb ^ 2 * (Ta - n * Tb) ^ 2 ≤ Ta ^ 3 * (Tb - Tm) ∧ Ta * (Tb - Tm) ≤ n * Tb ^ 2 := by
  have hsq : Tm ^ 2 ≤ Tb ^ 2 := by nlinarith
  have hup : n * Tm ^ 2 ≤ n * Tb ^ 2 := mul_le_mul_of_nonneg_left hsq hn.le
  constructor
  · have h1 : Tb * (Ta - n * Tb) ≤ Ta * Tm := by linarith
    have h0 : 0 ≤ Tb * (Ta - n * Tb) := mul_nonneg (by linarith) (by linarith)
    have h2 : Tb * (Ta - n * Tb) * (Tb * (Ta - n * Tb)) ≤ Ta * Tm * (Ta * Tm) :=
      mul_self_le_mul_self h0 h1
    have h3 : Ta ^ 3 * (Tb - Tm) = n * (Ta * Tm * (Ta * Tm)) := by
      linear_combination Ta ^ 2 * hcrit
    calc n * Tb ^ 2 * (Ta - n * Tb) ^ 2 = n * (Tb * (Ta - n * Tb) * (Tb * (Ta - n * Tb))) := by ring
      _ ≤ n * (Ta * Tm * (Ta * Tm)) := mul_le_mul_of_nonneg_left h2 hn.le
      _ = Ta ^ 3 * (Tb - Tm) := h3.symm
  · linarith

/-! ### Problem 7.5 -/

/-- Problem 7.5, the chain rule for the rate profile `w(x̃) = W(T̃(x̃))` in the preheat zone, where
`T̃ = T̃_u + e^{x̃}` (7.S.11) gives `T̃' = T̃'' = T̃ − T̃_u`:
`w' = W'(T̃)(T̃ − T̃_u)` and `w'' = (T̃ − T̃_u)[(T̃ − T̃_u)W''(T̃) + W'(T̃)]` (7.S.9). -/
theorem p5_rate_second_derivative {T W W1 W2 : ℝ → ℝ} {Tu x : ℝ}
    (hT : ∀ x, HasDerivAt T (T x - Tu) x) (hW : ∀ u, HasDerivAt W (W1 u) u)
    (hW1 : ∀ u, HasDerivAt W1 (W2 u) u) :
    HasDerivAt (fun x => W (T x)) (W1 (T x) * (T x - Tu)) x ∧
      HasDerivAt (fun x => W1 (T x) * (T x - Tu))
        ((T x - Tu) * ((T x - Tu) * W2 (T x) + W1 (T x))) x := by
  have hc : HasDerivAt (fun x => W1 (T x)) (W2 (T x) * (T x - Tu)) x := (hW1 (T x)).comp x (hT x)
  exact ⟨(hW (T x)).comp x (hT x), (hc.mul ((hT x).sub_const Tu)).congr_deriv (by ring)⟩

/-- Problem 7.5: for the first-order rate `W(T̃) = (T̃_b − T̃)e^{−T̃_a/T̃}`,
`W' = e^{−T̃_a/T̃}[T̃_a(T̃_b − T̃)/T̃² − 1]` and
`W'' = e^{−T̃_a/T̃}[T̃_a²(T̃_b − T̃)/T̃⁴ − 2T̃_a/T̃² − 2T̃_a(T̃_b − T̃)/T̃³]`. -/
theorem p5_rate_derivs {Ta Tb T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => (Tb - T) * Real.exp (-Ta / T))
        (Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - 1)) T ∧
      HasDerivAt (fun T => Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - 1))
        (Real.exp (-Ta / T) * (Ta ^ 2 * (Tb - T) / T ^ 4 - 2 * Ta / T ^ 2
          - 2 * Ta * (Tb - T) / T ^ 3)) T := by
  have hE := hasDerivAt_exp_neg_div Ta hT
  have hd : HasDerivAt (fun x => Tb - x) (-1) T := (hasDerivAt_id' T).const_sub Tb
  constructor
  · exact (hd.mul hE).congr_deriv (by field_simp_ring)
  · have hu2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * T) T := by simpa using hasDerivAt_pow 2 T
    have hq := ((hd.const_mul Ta).div hu2 (pow_ne_zero 2 hT)).sub_const 1
    exact (hE.mul hq).congr_deriv (by field_simp_ring)

/-- Problem 7.5: the inflection condition `(T̃ − T̃_u)W'' + W' = 0` is equivalent to the polynomial
condition below (multiply by `T̃⁴e^{T̃_a/T̃}`). -/
theorem p5_inflection_cleared {T Tu Tb Ta : ℝ} (hT : T ≠ 0) :
    (T - Tu) * (Real.exp (-Ta / T) * (Ta ^ 2 * (Tb - T) / T ^ 4 - 2 * Ta / T ^ 2
        - 2 * Ta * (Tb - T) / T ^ 3)) + Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - 1) = 0 ↔
      (T - Tu) * Ta * (Ta * (Tb - T) - 2 * T ^ 2 - 2 * T * (Tb - T)) + Ta * T ^ 2 * (Tb - T)
        - T ^ 4 = 0 := by
  have key : T ^ 4 * ((T - Tu) * (Real.exp (-Ta / T) * (Ta ^ 2 * (Tb - T) / T ^ 4 - 2 * Ta / T ^ 2
        - 2 * Ta * (Tb - T) / T ^ 3)) + Real.exp (-Ta / T) * (Ta * (Tb - T) / T ^ 2 - 1))
      = Real.exp (-Ta / T) * ((T - Tu) * Ta * (Ta * (Tb - T) - 2 * T ^ 2 - 2 * T * (Tb - T))
        + Ta * T ^ 2 * (Tb - T) - T ^ 4) := by field_simp_ring
  have hE : Real.exp (-Ta / T) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hE
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero 4 hT)

/-- Problem 7.5: writing the inflection temperature as `T̃_b − T̃ = θT̃²/T̃_a`, the inflection condition
is exactly `(θ − 2)(T̃ − T̃_u)T̃_a = T̃[2θ(T̃ − T̃_u) − (θ − 1)T̃]`, so `θ = 2 + O(T̃/T̃_a)`:
`T̃_b − T̃_infl ≈ 2T̃²/T̃_a ≈ 2ε`, and then `x̃_infl = ln(T̃_infl − T̃_u) ≈ −2ε`, so that
`ℓ_R°/ℓ_D° = O(ε)`. -/
theorem p5_inflection_theta {T Tu Tb Ta θ : ℝ} (hT : T ≠ 0)
    (hcond : (T - Tu) * Ta * (Ta * (Tb - T) - 2 * T ^ 2 - 2 * T * (Tb - T)) + Ta * T ^ 2 * (Tb - T)
      - T ^ 4 = 0)
    (hθ : Ta * (Tb - T) = θ * T ^ 2) :
    (θ - 2) * (T - Tu) * Ta = T * (2 * θ * (T - Tu) - (θ - 1) * T) := by
  have key : T ^ 2 * ((θ - 2) * (T - Tu) * Ta - T * (2 * θ * (T - Tu) - (θ - 1) * T)) = 0 := by
    linear_combination hcond - ((T - Tu) * Ta - 2 * (T - Tu) * T + T ^ 2) * hθ
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hT))

/-! ### Problems 7.6 and 7.7 -/

/-- Problems 7.6–7.7: for `Le = 1` the coupling function `β = T̃ + Ỹ` obeys `β'' − β' = 0`; with `β'`
convergent as `x̃ → ∞`, `β` is constant, so `β ≡ T̃_u + 1` and `T̃_b° = T̃_u + 1`. -/
theorem p6_coupling {β dβ : ℝ → ℝ} {Tu Tb L : ℝ} (hβ : ∀ x, HasDerivAt β (dβ x) x)
    (hdβ : ∀ x, HasDerivAt dβ (dβ x) x) (hL : Tendsto dβ atTop (𝓝 L))
    (hbot : Tendsto β atBot (𝓝 (Tu + 1))) (htop : Tendsto β atTop (𝓝 Tb)) :
    (∀ x, β x = Tu + 1) ∧ Tb = Tu + 1 := by
  have hz := eq_zero_of_deriv_eq_self hdβ hL
  have hc : ∀ x, β x = β 0 := fun x =>
    eq_of_hasDerivAt_zero' (f := β) (fun y => (hβ y).congr_deriv (hz y)) x 0
  have h1 : β 0 = Tu + 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hc x).symm) hbot
  have h2 : β 0 = Tb := tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hc x).symm) htop
  exact ⟨fun x => (hc x).trans h1, h2.symm.trans h1⟩

/-- Problem 7.6: `(θ₁ − φ_{i,1})'' = 0` (7.S.15), with `θ₁ − φ_{i,1}` and its derivative vanishing as
`χ → ∞`, gives `φ_{i,1} = θ₁`. -/
theorem p6_inner_coupling {d d' : ℝ → ℝ} (hd : ∀ χ, HasDerivAt d (d' χ) χ)
    (hd' : ∀ χ, HasDerivAt d' 0 χ) (h0 : Tendsto d atTop (𝓝 0)) (h1 : Tendsto d' atTop (𝓝 0)) :
    ∀ χ, d χ = 0 := by
  have hc' : ∀ χ, d' χ = d' 0 := fun χ => eq_of_hasDerivAt_zero' hd' χ 0
  have hz' : d' 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun χ => (hc' χ).symm) h1
  have hc : ∀ χ, d χ = d 0 := fun χ =>
    eq_of_hasDerivAt_zero' (f := d) (fun y => (hd y).congr_deriv (by rw [hc' y, hz'])) χ 0
  have hz : d 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun χ => (hc χ).symm) h0
  exact fun χ => (hc χ).trans hz

/-- Problem 7.6: the structure equation `θ₁'' = (Δ/2)θ₁²e^{−θ₁}` (7.S.16) with the matching conditions
`θ₁, θ₁' → 0` (`χ → ∞`) and `θ₁ → ∞`, `θ₁' → −1` (`χ → −∞`) gives `Δ = 1/2`. -/
theorem p6_eigenvalue {θ θ' : ℝ → ℝ} {Δ : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * (θ χ ^ 2 * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-1))) : Δ = 1 / 2 := by
  obtain ⟨hG, hG0, hGinf⟩ := G2_props
  have h := structure_eigenvalue (g := fun u => u ^ 2 * Real.exp (-u))
    (G := fun u => (u ^ 2 + 2 * u + 2) * Real.exp (-u)) hθ hθ' hG hG0 hGinf hp0 hp1 hm0 hm1
  linear_combination h / 2

/-- Problem 7.6: with `Δ = 2ε³Da_C°e^{−Ar} = 2Da_C°e^{−Ar}/Ze³` and `Da_C° = (λ/c_p)B_C/(f°)²`, `Δ = 1/2`
gives `(f°)² = 4(λ/c_p)B_C e^{−Ar}/Ze³`. Here `k = λ/c_p`. -/
theorem p6_burning_flux {f k B Ze Ar Da Δ : ℝ} (hf : f ≠ 0) (hZe : Ze ≠ 0)
    (hΔ : Δ = 2 * Da * Real.exp (-Ar) / Ze ^ 3) (hDa : Da = k * B / f ^ 2) (hhalf : Δ = 1 / 2) :
    f ^ 2 = 4 * k * B * Real.exp (-Ar) / Ze ^ 3 := by
  have h : 2 * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 3 = 1 / 2 := by
    rw [← hDa, ← hΔ, hhalf]
  have e : 4 * k * B * Real.exp (-Ar) / Ze ^ 3
      = f ^ 2 * (2 * (2 * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 3)) := by field_simp_ring
  rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one] at e
  exact e.symm

/-- Problem 7.6: the two-reactant flux differs from the one-reactant flux
`(f°)² = 2(λ/c_p)B_C e^{−Ar}/Ze²` (Problem 7.7, Eq. (7.5.51) with `Le = 1`) by the factor `√(2/Ze)`. -/
theorem p6_ratio {f2 f1 k B E Ze : ℝ} (hk : 0 < k) (hB : 0 < B) (hE : 0 < E) (hZe : 0 < Ze)
    (hf2 : 0 < f2) (hf1 : 0 < f1)
    (h2 : f2 ^ 2 = 4 * k * B * E / Ze ^ 3) (h1 : f1 ^ 2 = 2 * k * B * E / Ze ^ 2) :
    f2 / f1 = Real.sqrt (2 / Ze) := by
  apply eq_sqrt_of_sq_eq (div_pos hf2 hf1).le
  rw [div_pow, h2, h1]
  have := hk.ne'
  have := hB.ne'
  have := hE.ne'
  have := hZe.ne'
  field_simp_ring

/-- Problem 7.7, Eq. (7.S.20): integrating the structure equation `θ'' = (Δ/2)θe^{−θ}` (7.S.19) once
and matching at `χ → ∞` gives `(θ')² = Δ[1 − (1 + θ)e^{−θ}]`. -/
theorem p7_first_integral {θ θ' : ℝ → ℝ} {Δ : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0)) :
    ∀ χ, θ' χ ^ 2 = Δ * (1 - (1 + θ χ) * Real.exp (-θ χ)) := by
  obtain ⟨hG, hG0, -⟩ := G1_props
  intro χ
  have h : θ' χ ^ 2 = Δ * ((1 + 0) * Real.exp (-0) - (1 + θ χ) * Real.exp (-θ χ)) :=
    structure_first_integral (g := fun u => u * Real.exp (-u))
      (G := fun u => (1 + u) * Real.exp (-u)) hθ hθ' hG hp0 hp1 χ
  rw [h, hG0]

/-- Problem 7.7: evaluating (7.S.20) at `χ → −∞`, where `θ → ∞` and `θ' → −1`, gives `Δ = 1`. -/
theorem p7_eigenvalue {θ θ' : ℝ → ℝ} {Δ : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-1))) : Δ = 1 :=
  laminar_flame_eigenvalue hθ hθ' hp0 hp1 hm0 hm1

/-- Problem 7.7: with `Δ = 2ε²Da_C°e^{−Ar} = 2Da_C°e^{−Ar}/Ze²` and `Da_C° = (λ/c_p)B_C/(f°)²`, `Δ = 1`
gives `(f°)² = 2(λ/c_p)B_C e^{−Ar}/Ze²`. -/
theorem p7_burning_flux {f k B Ze Ar Da Δ : ℝ} (hf : f ≠ 0) (hZe : Ze ≠ 0)
    (hΔ : Δ = 2 * Da * Real.exp (-Ar) / Ze ^ 2) (hDa : Da = k * B / f ^ 2) (hone : Δ = 1) :
    f ^ 2 = 2 * k * B * Real.exp (-Ar) / Ze ^ 2 := by
  have h : 2 * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 2 = 1 := by
    rw [← hDa, ← hΔ, hone]
  have e : 2 * k * B * Real.exp (-Ar) / Ze ^ 2
      = f ^ 2 * (2 * (k * B / f ^ 2) * Real.exp (-Ar) / Ze ^ 2) := by field_simp_ring
  rw [h, mul_one] at e
  exact e.symm

/-! ### Problem 7.8 -/

/-- Problem 7.8: the kinematic balance `s° = u sin θ` with the flame slope `f' = −cot θ`
(`0 < θ ≤ π/2`) gives `1 + f'² = (u/s°)²` and `f' = −√((u/s°)² − 1)`. -/
theorem p8_slope {u s0 θ df : ℝ} (hs0 : 0 < s0) (hu : 0 < u) (hsin : Real.sin θ = s0 / u)
    (hcos : 0 ≤ Real.cos θ) (hdf : df * Real.sin θ = -Real.cos θ) :
    1 + df ^ 2 = (u / s0) ^ 2 ∧ df = -Real.sqrt ((u / s0) ^ 2 - 1) := by
  have hsin0 : 0 < Real.sin θ := by
    rw [hsin]
    exact div_pos hs0 hu
  have e1 : (df * Real.sin θ) ^ 2 = 1 - Real.sin θ ^ 2 := by
    rw [hdf, neg_sq]
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsin] at e1
  have hs0' := hs0.ne'
  have hu' := hu.ne'
  have h2 : df ^ 2 = (u / s0) ^ 2 - 1 := by
    have key : (s0 / u) ^ 2 * (df ^ 2 - ((u / s0) ^ 2 - 1))
        = (df * (s0 / u)) ^ 2 - (1 - (s0 / u) ^ 2) := by field_simp_ring
    rw [e1, sub_self] at key
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 (div_ne_zero hs0' hu'))
    linarith
  have hneg : df ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos hcon hsin0
    linarith
  refine ⟨by linarith, ?_⟩
  have h3 : (-df) ^ 2 = (u / s0) ^ 2 - 1 := by
    rw [neg_sq]
    exact h2
  have := eq_sqrt_of_sq_eq (neg_nonneg.mpr hneg) h3
  linarith

/-- Problem 7.8: for any continuous flow profile with `u ≥ s°` across the slot, the flame area per unit
width `A = 2∫₀ᵃ √(1 + f'²) dx` equals `V/s°` with `V = 2∫₀ᵃ u dx`, so `s = V/A = s°` exactly. -/
theorem p8_mean_speed {u : ℝ → ℝ} {s0 a : ℝ} (hs0 : 0 < s0) (ha : 0 < a) (hcont : Continuous u)
    (hu : ∀ x ∈ Icc 0 a, s0 ≤ u x) :
    (2 * ∫ x in (0 : ℝ)..a, u x) /
        (2 * ∫ x in (0 : ℝ)..a, Real.sqrt (1 + (-Real.sqrt ((u x / s0) ^ 2 - 1)) ^ 2)) = s0 := by
  have hs0' := hs0.ne'
  have hA : ∫ x in (0 : ℝ)..a, Real.sqrt (1 + (-Real.sqrt ((u x / s0) ^ 2 - 1)) ^ 2)
      = ∫ x in (0 : ℝ)..a, u x / s0 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    have e : u x / s0 - 1 = (u x - s0) / s0 := by field_simp
    have h1 : 0 ≤ u x / s0 - 1 := by
      rw [e]
      exact div_nonneg (by linarith [hu x hx]) hs0.le
    have h2 : 0 ≤ (u x / s0) ^ 2 - 1 := by
      have := mul_nonneg h1 (by linarith : (0 : ℝ) ≤ u x / s0 + 1)
      nlinarith
    show Real.sqrt (1 + (-Real.sqrt ((u x / s0) ^ 2 - 1)) ^ 2) = u x / s0
    rw [neg_sq, Real.sq_sqrt h2, show 1 + ((u x / s0) ^ 2 - 1) = (u x / s0) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [hA, intervalIntegral.integral_div]
  have hpos : 0 < ∫ x in (0 : ℝ)..a, u x := by
    have hle : ∫ _ in (0 : ℝ)..a, s0 ≤ ∫ x in (0 : ℝ)..a, u x :=
      intervalIntegral.integral_mono_on ha.le (continuous_const.intervalIntegrable 0 a)
        (hcont.intervalIntegrable 0 a) (fun x hx => hu x hx)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    nlinarith [mul_pos ha hs0]
  have hI := hpos.ne'
  field_simp_ring

/-- Problem 7.8: the parabolic slot flow `u = s° + u_o[1 − (x/a)²]` (which has `u ≥ s°` for
`u_o ≥ 0`) carries `∫₀ᵃ u dx = a(s° + 2u_o/3)`. -/
theorem p8_parabolic {s0 uo a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, (s0 + uo * (1 - (x / a) ^ 2)) = a * (s0 + 2 * uo / 3) := by
  have ha' := ha.ne'
  have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt
      (fun x => s0 * x + uo * (x - x ^ 3 / (3 * a ^ 2))) (s0 + uo * (1 - (x / a) ^ 2)) x := by
    intro x _
    refine (((hasDerivAt_id' x).const_mul s0).add
      (((hasDerivAt_id' x).sub ((h3 x).div_const (3 * a ^ 2))).const_mul uo)).congr_deriv ?_
    field_simp_ring
  have hint : IntervalIntegrable (fun x : ℝ => s0 + uo * (1 - (x / a) ^ 2))
      MeasureTheory.volume 0 a :=
    (by fun_prop : Continuous fun x : ℝ => s0 + uo * (1 - (x / a) ^ 2)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  field_simp_ring

theorem p8_parabolic_ge {s0 uo a x : ℝ} (ha : 0 < a) (huo : 0 ≤ uo) (hx : x ∈ Icc 0 a) :
    s0 ≤ s0 + uo * (1 - (x / a) ^ 2) := by
  have h1 : x / a ≤ 1 := (div_le_one ha).mpr hx.2
  have h0 : 0 ≤ x / a := div_nonneg hx.1 ha.le
  have h2 : (x / a) ^ 2 ≤ 1 := by nlinarith
  have := mul_nonneg huo (by linarith : (0 : ℝ) ≤ 1 - (x / a) ^ 2)
  linarith

/-- Problem 7.8: referred to the duct area `2a`, the flow `V = 2a(s° + 2u_o/3)` defines the
"turbulent" flame speed `s_T = V/A_duct = s° + 2u_o/3`. -/
theorem p8_turbulent_speed {s0 uo a : ℝ} (ha : 0 < a) :
    2 * (a * (s0 + 2 * uo / 3)) / (2 * a) = s0 + 2 * uo / 3 := by
  have := ha.ne'
  field_simp_ring

/-! ### Problem 7.9 -/

/-- Problem 7.9(b): on `r ≥ r₀ > 0`, `(r²T')' = 0` integrates to
`T(r) = T(r₀) + r₀²T'(r₀)(1/r₀ − 1/r)`. -/
theorem p9_radial {T dT : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (hT : ∀ r ≥ r0, HasDerivAt T (dT r) r)
    (hflux : ∀ r ≥ r0, HasDerivAt (fun r => r ^ 2 * dT r) 0 r) :
    ∀ r ≥ r0, T r = T r0 + r0 ^ 2 * dT r0 * (r0⁻¹ - r⁻¹) := by
  intro r hr
  have hc : ∀ x ∈ Icc r0 r, x ^ 2 * dT x = r0 ^ 2 * dT r0 := fun x hx =>
    (eq_of_hasDerivAt_zero (f := fun r => r ^ 2 * dT r) hx.1 (fun y hy => hflux y hy.1)).symm
  have hG : ∀ x ∈ Icc r0 r, HasDerivAt (fun r => T r + r0 ^ 2 * dT r0 * r⁻¹) 0 x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hr0 hx.1).ne'
    refine ((hT x hx.1).add ((hasDerivAt_inv hx0).const_mul (r0 ^ 2 * dT r0))).congr_deriv ?_
    rw [← hc x hx]
    field_simp_ring
  have h : T r0 + r0 ^ 2 * dT r0 * r0⁻¹ = T r + r0 ^ 2 * dT r0 * r⁻¹ :=
    eq_of_hasDerivAt_zero (f := fun r => T r + r0 ^ 2 * dT r0 * r⁻¹) hr hG
  linear_combination -h

/-- Problem 7.9(b): with `T → L` as `r → ∞`, the solution of `(r²T')' = 0` on `r ≥ r₀` is
`T = L + (T(r₀) − L)r₀/r`. -/
theorem p9_radial_limit {T dT : ℝ → ℝ} {r0 L : ℝ} (hr0 : 0 < r0)
    (hT : ∀ r ≥ r0, HasDerivAt T (dT r) r)
    (hflux : ∀ r ≥ r0, HasDerivAt (fun r => r ^ 2 * dT r) 0 r)
    (hlim : Tendsto T atTop (𝓝 L)) :
    ∀ r ≥ r0, T r = L + (T r0 - L) * r0 / r := by
  have hprof := p9_radial hr0 hT hflux
  have hlim' : Tendsto (fun r => T r0 + r0 ^ 2 * dT r0 * (r0⁻¹ - r⁻¹)) atTop
      (𝓝 (T r0 + r0 ^ 2 * dT r0 * (r0⁻¹ - 0))) :=
    ((tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul (r0 ^ 2 * dT r0)).const_add (T r0)
  have hev : (fun r => T r0 + r0 ^ 2 * dT r0 * (r0⁻¹ - r⁻¹)) =ᶠ[atTop] T :=
    Filter.eventually_atTop.mpr ⟨r0, fun r hr => (hprof r hr).symm⟩
  have hL := tendsto_nhds_unique (hlim'.congr' hev) hlim
  intro r hr
  have hr' : r ≠ 0 := (lt_of_lt_of_le hr0 hr).ne'
  have hr0' := hr0.ne'
  rw [hprof r hr, ← hL]
  field_simp_ring

/-- Problem 7.9(a): the coupling function `β = T̃ + Ỹ/Le` obeys `(r̃²β')' = 0`; regularity at the
center (the flux `r̃²β'` vanishes at `r̃ = 0`) gives `β' = 0`, so `β` equals its ambient value. -/
theorem p9_coupling {β dβ : ℝ → ℝ} {L : ℝ} (hβ : ∀ r > 0, HasDerivAt β (dβ r) r)
    (hflux : ∀ r ≥ 0, HasDerivAt (fun r => r ^ 2 * dβ r) 0 r) (hlim : Tendsto β atTop (𝓝 L)) :
    ∀ r > 0, β r = L := by
  have hz : ∀ r ≥ 0, r ^ 2 * dβ r = 0 := by
    intro r hr
    have h : (0 : ℝ) ^ 2 * dβ 0 = r ^ 2 * dβ r :=
      eq_of_hasDerivAt_zero (f := fun r => r ^ 2 * dβ r) hr (fun y hy => hflux y hy.1)
    rw [← h]
    ring
  have hd : ∀ r > 0, dβ r = 0 := fun r hr =>
    (mul_eq_zero.mp (hz r hr.le)).resolve_left (pow_ne_zero 2 hr.ne')
  have hconst : ∀ r > 0, ∀ R ≥ r, β r = β R := fun r hr R hR =>
    eq_of_hasDerivAt_zero hR fun y hy =>
      (hβ y (lt_of_lt_of_le hr hy.1)).congr_deriv (hd y (lt_of_lt_of_le hr hy.1))
  intro r hr
  have h2 : Tendsto (fun _ : ℝ => β r) atTop (𝓝 L) :=
    hlim.congr' (Filter.eventually_atTop.mpr ⟨r, fun R hR => (hconst r hr R hR).symm⟩)
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- Problem 7.9(a): evaluating `β = T̃ + Ỹ/Le` in the ambience (`T̃_u`, `Ỹ_u = 1`) and at the sheet
`r̃ = 1` (`Ỹ = 0`) gives `β = T̃_u + 1/Le` and `T̃_f = T̃_u + 1/Le`. -/
theorem p9_flame_temperature {T Y dβ : ℝ → ℝ} {Tu Le Tf : ℝ}
    (hβ : ∀ r > 0, HasDerivAt (fun r => T r + Y r / Le) (dβ r) r)
    (hflux : ∀ r ≥ 0, HasDerivAt (fun r => r ^ 2 * dβ r) 0 r)
    (hT : Tendsto T atTop (𝓝 Tu)) (hY : Tendsto Y atTop (𝓝 1))
    (hT1 : T 1 = Tf) (hY1 : Y 1 = 0) :
    (∀ r > 0, T r + Y r / Le = Tu + 1 / Le) ∧ Tf = Tu + 1 / Le := by
  have h := p9_coupling (β := fun r => T r + Y r / Le) hβ hflux (hT.add (hY.div_const Le))
  refine ⟨h, ?_⟩
  have h1 : T 1 + Y 1 / Le = Tu + 1 / Le := h 1 one_pos
  rw [hT1, hY1, zero_div, add_zero] at h1
  exact h1

/-- Problem 7.9(b): in the reaction-sheet limit, outside the sheet (`r̃ ≥ 1`) the profiles are
`T̃ = T̃_u + (T̃_f − T̃_u)/r̃ = T̃_u + 1/(Le r̃)` and `Ỹ = 1 − 1/r̃`: they decay as `1/r̃`, not exponentially.
Inside, `T̃ = T̃_f` and `Ỹ = 0`. -/
theorem p9_profiles {T dT Y dY : ℝ → ℝ} {Tu Tf : ℝ}
    (hT : ∀ r ≥ 1, HasDerivAt T (dT r) r) (hTf : ∀ r ≥ 1, HasDerivAt (fun r => r ^ 2 * dT r) 0 r)
    (hY : ∀ r ≥ 1, HasDerivAt Y (dY r) r) (hYf : ∀ r ≥ 1, HasDerivAt (fun r => r ^ 2 * dY r) 0 r)
    (hTlim : Tendsto T atTop (𝓝 Tu)) (hYlim : Tendsto Y atTop (𝓝 1))
    (hT1 : T 1 = Tf) (hY1 : Y 1 = 0) :
    ∀ r ≥ 1, T r = Tu + (Tf - Tu) / r ∧ Y r = 1 - 1 / r := by
  intro r hr
  have h1 := p9_radial_limit one_pos hT hTf hTlim r hr
  have h2 := p9_radial_limit one_pos hY hYf hYlim r hr
  rw [hT1] at h1
  rw [hY1] at h2
  constructor
  · rw [h1]
    ring
  · rw [h2]
    ring

/-- Problem 7.9(c): the outer temperature gradient at the sheet is `dT̃/dr̃ = −(T̃_f − T̃_u) = −1/Le`,
which fixes the inner matching slope `θ' → −1/Le`. -/
theorem p9_outer_slope (Tu Tf : ℝ) :
    HasDerivAt (fun r => Tu + (Tf - Tu) / r) (-(Tf - Tu)) 1 :=
  (((hasDerivAt_const (1 : ℝ) (Tf - Tu)).div (hasDerivAt_id' 1) one_ne_zero).const_add Tu).congr_deriv
    (by ring)

/-- Problem 7.9(c): the structure equation `θ'' = (Δ/2)θe^{−θ}` with matching slope `θ' → −1/Le`
gives `Δ = 1/Le²`. -/
theorem p9_eigenvalue {θ θ' : ℝ → ℝ} {Δ Le : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto θ atBot atTop) (hm1 : Tendsto θ' atBot (𝓝 (-(1 / Le)))) :
    Δ = 1 / Le ^ 2 := by
  obtain ⟨hG, hG0, hGinf⟩ := G1_props
  have h := structure_eigenvalue (g := fun u => u * Real.exp (-u))
    (G := fun u => (1 + u) * Real.exp (-u)) hθ hθ' hG hG0 hGinf hp0 hp1 hm0 hm1
  linear_combination h

/-- Problem 7.9(c): with `Δ ≡ 2ε²Le Da_C° e^{−T̃_a/T̃_f}` (here `E = e^{−T̃_a/T̃_f}`) and
`Da_C° = r_f²B_C/(λ/c_p)`, `Δ = 1/Le²` gives `r_f² = (λ/c_p)/(2Le³ε²B_C e^{−T̃_a/T̃_f})`. -/
theorem p9_flame_radius {rf k B Le ε E Δ Da : ℝ} (hk : k ≠ 0) (hB : B ≠ 0) (hLe : Le ≠ 0)
    (hε : ε ≠ 0) (hE : E ≠ 0)
    (hΔ : Δ = 2 * ε ^ 2 * Le * Da * E) (hDa : Da = rf ^ 2 * B / k) (hval : Δ = 1 / Le ^ 2) :
    rf ^ 2 = k / (2 * Le ^ 3 * ε ^ 2 * B * E) := by
  rw [hval, hDa] at hΔ
  have hne : 2 * Le ^ 3 * ε ^ 2 * B * E ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hLe))
      (pow_ne_zero 2 hε)) hB) hE
  rw [eq_div_iff hne]
  have key : rf ^ 2 * (2 * Le ^ 3 * ε ^ 2 * B * E) - k
      = k * Le ^ 2 * (2 * ε ^ 2 * Le * (rf ^ 2 * B / k) * E - 1 / Le ^ 2) := by field_simp_ring
  rw [← hΔ, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

end LawCP.Problems.Ch07
