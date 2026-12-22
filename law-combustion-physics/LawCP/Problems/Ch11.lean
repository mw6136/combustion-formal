import LawCP.Ch11.TurbulentCombustion

/-!
# Combustion in turbulent flows (Law, Problems of Chapter 11)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 11.1–11.6, following the solution manual.

## Main results

* `p1_scaling`, `p1_experiment_A` — Problem 11.1: the jet scalings `Re = 0.1UD/ν` and
  `ε = (0.1U)³/D · (D/l_I)⁴`, and the numbers of experiment A.
* `p2_case_a`, `p2_case_b`, `p2_case_d` — Problem 11.2: the regimes of cases (a), (b), and (d):
  the laminar-flame regime, a case straddling the reaction-sheet and corrugated-flamelet
  regimes, and the reaction-sheet regime.
* `p3_mixing_scales` — Problem 11.3: the diffusion length lies between the Kolmogorov and
  integral scales, so the small eddies are mixed but the large ones are not.
* `p4_mean_temperature`, `p4_mean_temperature_value` — Problem 11.4: the mean temperature for
  `P(Z) = 6Z(1 − Z)` and the Burke–Schumann profile, `T̄ = 337771/250 ≈ 1351` [K].
* `p5_beta_gaussian`, `p5_beta_gaussian_density` — Problem 11.5: the beta pdf approaches a
  Gaussian for large `a` and `b`.
* `p6_bml` — Problem 11.6: the BML relations, Eqs. (11.3.34), (11.3.35), and (11.3.38).
-/

open Real Filter Topology MeasureTheory LawCP.Turbulent

namespace LawCP.Problems.Ch11

/-! ### Problem 11.1 -/

/-- Problem 11.1(a)–(b): with `u′l_I` constant along the jet (`u′ = 0.1U`, `l_I = D` at the exit),
the Reynolds number is `Re = u′l_I/ν = 0.1UD/ν` at every station, and the dissipation
`ε = u′³/l_I` at a station with integral scale `l_I` is `(0.1U)³/D · (D/l_I)⁴`. -/
theorem p1_scaling {U D ν lI u : ℝ} (hD : 0 < D) (hlI : 0 < lI)
    (hu : u * lI = 1 / 10 * U * D) :
    u * lI / ν = 1 / 10 * U * D / ν ∧ u ^ 3 / lI = (1 / 10 * U) ^ 3 / D * (D / lI) ^ 4 := by
  have hD' := hD.ne'
  have hlI' := hlI.ne'
  have hu' : u = 1 / 10 * U * D / lI := by
    rw [← hu]
    field_simp_ring
  refine ⟨by rw [hu], ?_⟩
  rw [hu']
  field_simp_ring

/-- Problem 11.1, experiment A (`D = 1` [mm], `U = 10` [m/s], `ν = 1.5×10⁻⁵` [m²/s] at the exit,
`ν = 15 × 1.5×10⁻⁵` [m²/s] and `l_I = 20D` at the position of maximum heat release):
`Re = 200/3 ≈ 66.7` (the manual's 66) at the exit and `40/9 ≈ 4.4` downstream, and
`ε = 1000` [m²/s³] at the exit and `1/160 = 0.00625` [m²/s³] downstream. -/
theorem p1_experiment_A :
    (1 / 10 * 10 * (1 / 1000) : ℝ) / (3 / 200000) = 200 / 3 ∧
      (1 / 10 * 10 * (1 / 1000) : ℝ) / (15 * (3 / 200000)) = 40 / 9 ∧
      (1 / 10 * 10 : ℝ) ^ 3 / (1 / 1000) = 1000 ∧
      (1 / 10 * 10 : ℝ) ^ 3 / (1 / 1000) * (1 / 20) ^ 4 = 1 / 160 := by
  norm_num

/-! ### Problem 11.2 -/

/-- Problem 11.2(a): behind the grid, `u′ = 0.03 × 0.6 = 0.018` [m/s], `ℓ₀ = 2` [mm], and
`ν = 2×10⁻⁴` [m²/s] give `Re₀ = 0.18 < 1`: the laminar-flame regime. -/
theorem p2_case_a (KaL KaR : ℝ) :
    (18 / 1000 * (2 / 1000) : ℝ) / (2 / 10000) = 18 / 100 ∧
      premixedRegime ((18 / 1000 * (2 / 1000) : ℝ) / (2 / 10000)) KaL KaR (18 / 1000 / (1 / 2)) =
        .laminar :=
  ⟨by norm_num, premixedRegime_laminar (by norm_num)⟩

/-- Problem 11.2(b), `u′ = 5` [m/s] with `ℓ₀` between `0.1` and `1` [m]: at `ℓ₀ = 0.1` [m],
`u_K⁴ = νε = 0.25` gives `Ka_L = 2` (reaction sheet, `Re₀ = 2500`); at `ℓ₀ = 1` [m],
`u_K⁴ = 0.025` gives `Ka_L < 1` (corrugated flamelets, `Re₀ = 25000`, `u′/s_L = 10`). The case
straddles the two regimes. -/
theorem p2_case_b {uK1 uK2 : ℝ} (h1pos : 0 < uK1)
    (h1 : uK1 ^ 4 = 2 / 10000 * (5 ^ 3 / (1 / 10)))
    (h2 : uK2 ^ 4 = 2 / 10000 * (5 ^ 3 / 1)) :
    (uK1 / (1 / 2)) ^ 2 = 2 ∧ (uK2 / (1 / 2)) ^ 2 < 1 ∧
      premixedRegime 2500 2 (2 / 100) 10 = .reactionSheet ∧
      ∀ KaL, KaL < 1 → premixedRegime 25000 KaL (KaL / 100) 10 = .corrugated := by
  have e1 : uK1 ^ 2 = 1 / 2 := by
    have h' : (uK1 ^ 2) ^ 2 = (1 / 2) ^ 2 := by
      have e : (uK1 ^ 2) ^ 2 = uK1 ^ 4 := by ring
      rw [e, h1]
      norm_num
    exact eq_of_npow_eq_npow (by positivity) (by norm_num) (n := 2) (by norm_num) h'
  have e2 : uK2 ^ 2 < 1 / 4 := by
    have h' : (uK2 ^ 2) ^ 2 < (1 / 4) ^ 2 := by
      have e : (uK2 ^ 2) ^ 2 = uK2 ^ 4 := by ring
      rw [e, h2]
      norm_num
    exact lt_of_npow_lt_npow (by norm_num) h'
  refine ⟨?_, ?_, premixedRegime_reactionSheet (by norm_num) (by norm_num) (by norm_num),
    fun KaL hKaL => premixedRegime_corrugated (by norm_num) (by linarith) hKaL.le (by norm_num)⟩
  · rw [div_pow, e1]
    norm_num
  · rw [div_pow]
    have h4 : (0 : ℝ) < (1 / 2) ^ 2 := by norm_num
    rw [div_lt_one h4]
    norm_num
    linarith

/-- Problem 11.2(d), jets with `u′ = 10` [m/s] and `ℓ₀ = 2` [mm]: `Re₀ = 100`, `ε = 5×10⁵` [m²/s³],
and `u_K⁴ = νε = 100`, so `Ka_L = (u_K/s_L)² = 40` and `Ka_R = Ze⁻²Ka_L = 0.4` with `Ze = 10`:
the reaction-sheet regime. -/
theorem p2_case_d {uK : ℝ} (huK : 0 < uK) (h : uK ^ 4 = 2 / 10000 * (10 ^ 3 / (2 / 1000))) :
    (10 * (2 / 1000) : ℝ) / (2 / 10000) = 100 ∧ (uK / (1 / 2)) ^ 2 = 40 ∧
      premixedRegime 100 40 (40 / 10 ^ 2) (10 / (1 / 2)) = .reactionSheet := by
  have e1 : uK ^ 2 = 10 := by
    have h' : (uK ^ 2) ^ 2 = 10 ^ 2 := by
      have e : (uK ^ 2) ^ 2 = uK ^ 4 := by ring
      rw [e, h]
      norm_num
    exact eq_of_npow_eq_npow (by positivity) (by norm_num) (n := 2) (by norm_num) h'
  refine ⟨by norm_num, ?_, premixedRegime_reactionSheet (by norm_num) (by norm_num) (by norm_num)⟩
  rw [div_pow, e1]
  norm_num

/-! ### Problem 11.3 -/

/-- Problem 11.3: for the unignited jet (`U = 50` [m/s], `D = 5` [mm], `ν ≈ D_m ≈ 10⁻⁵` [m²/s]),
the residence time to `x = 0.2` [m] is `4×10⁻³` [s], the diffusion length `(D_m t)^{1/2}` is
`2×10⁻⁴` [m], `Re = D(0.1U)/ν = 2500`, and the Kolmogorov scale `l_K = l_I Re^{−3/4}`
(`l_K⁴ = l_I⁴/Re³`) satisfies `l_K < l_D < l_I = 5` [mm]: the small eddies are mixed but the
large ones are not. -/
theorem p3_mixing_scales {lK : ℝ} (h : lK ^ 4 = (5 / 1000) ^ 4 / 2500 ^ 3) :
    (2 / 10 : ℝ) / 50 = 4 / 1000 ∧
      Real.sqrt (1 / 100000 * (4 / 1000)) = 2 / 10000 ∧
      (5 / 1000 * (1 / 10 * 50) : ℝ) / (1 / 100000) = 2500 ∧
      lK < 2 / 10000 ∧ (2 / 10000 : ℝ) < 5 / 1000 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · rw [show (1 / 100000 * (4 / 1000) : ℝ) = (2 / 10000) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · exact lt_of_npow_lt_npow (by norm_num) (n := 4) (by rw [h]; norm_num)

/-! ### Problem 11.4 -/

/-- The Burke–Schumann temperature of Problem 11.4: linear in `Z` from `T₀` at `Z = 0` to `T_st`
at `Z = Z_st`, and back to `T₀` at `Z = 1`. -/
noncomputable def bsTemperature (T0 Tst Zst Z : ℝ) : ℝ :=
  if Z ≤ Zst then T0 + (Tst - T0) * Z / Zst else T0 + (Tst - T0) * (1 - Z) / (1 - Zst)

/-- The derivative of `c₂x² + c₃x³ + c₄x⁴`. -/
theorem hasDerivAt_quartic (c2 c3 c4 x : ℝ) :
    HasDerivAt (fun x => c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      (2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3) x := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  exact (((h2.const_mul c2).add (h3.const_mul c3)).add (h4.const_mul c4)).congr_deriv (by ring)

/-- Problem 11.4, Eqs. (11.4.8), (9.4.6) and (9.4.9): in the limit of large Damköhler number the
temperature is the piecewise-linear Burke–Schumann profile (the reaction-sheet profile in `Z` with
`β = 0`, equal to `T₀` at `Z = 0` and `Z = 1`), and with `P(Z) = 6Z(1 − Z)`,
`T̄ = ∫₀¹ T(Z)P(Z) dZ = T₀ + (T_st − T₀)[2Z_st² − (3/2)Z_st³
+ (1/2 − 3Z_st² + 4Z_st³ − (3/2)Z_st⁴)/(1 − Z_st)]`. -/
theorem p4_mean_temperature {T0 Tst a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ Z in (0 : ℝ)..1, bsTemperature T0 Tst a Z * (6 * Z * (1 - Z)) =
      T0 + (Tst - T0) * (2 * a ^ 2 - 3 / 2 * a ^ 3 +
        (1 / 2 - 3 * a ^ 2 + 4 * a ^ 3 - 3 / 2 * a ^ 4) / (1 - a)) := by
  have hb : 0 < 1 - a := by linarith
  have ha' := ha0.ne'
  have hb' := hb.ne'
  have hc1 : Continuous fun Z : ℝ => (T0 + (Tst - T0) * Z / a) * (6 * Z * (1 - Z)) := by
    fun_prop
  have hc2 : Continuous fun Z : ℝ =>
      (T0 + (Tst - T0) * (1 - Z) / (1 - a)) * (6 * Z * (1 - Z)) := by
    fun_prop
  have e1 : Set.EqOn (fun Z => bsTemperature T0 Tst a Z * (6 * Z * (1 - Z)))
      (fun Z => (T0 + (Tst - T0) * Z / a) * (6 * Z * (1 - Z))) (Set.uIcc 0 a) := by
    intro Z hZ
    rw [Set.uIcc_of_le ha0.le] at hZ
    simp only [bsTemperature, if_pos hZ.2]
  have e2 : Set.EqOn (fun Z => bsTemperature T0 Tst a Z * (6 * Z * (1 - Z)))
      (fun Z => (T0 + (Tst - T0) * (1 - Z) / (1 - a)) * (6 * Z * (1 - Z))) (Set.uIcc a 1) := by
    intro Z hZ
    rw [Set.uIcc_of_le ha1.le] at hZ
    simp only [bsTemperature]
    by_cases h : Z ≤ a
    · have hZa : Z = a := le_antisymm h hZ.1
      rw [if_pos h, hZa]
      field_simp_ring
    · rw [if_neg h]
  have i1 : IntervalIntegrable (fun Z => bsTemperature T0 Tst a Z * (6 * Z * (1 - Z)))
      volume 0 a :=
    (hc1.continuousOn.congr e1).intervalIntegrable
  have i2 : IntervalIntegrable (fun Z => bsTemperature T0 Tst a Z * (6 * Z * (1 - Z)))
      volume a 1 :=
    (hc2.continuousOn.congr e2).intervalIntegrable
  have hF1 : ∀ x, HasDerivAt (fun x => 3 * T0 * x ^ 2 + (-2 * T0 + 2 * (Tst - T0) / a) * x ^ 3
      + (-3 * (Tst - T0) / (2 * a)) * x ^ 4) ((T0 + (Tst - T0) * x / a) * (6 * x * (1 - x))) x :=
    fun x => (hasDerivAt_quartic _ _ _ x).congr_deriv (by field_simp_ring)
  have hF2 : ∀ x, HasDerivAt (fun x => (3 * T0 + 3 * (Tst - T0) / (1 - a)) * x ^ 2
      + (-2 * T0 - 4 * (Tst - T0) / (1 - a)) * x ^ 3 + (3 * (Tst - T0) / (2 * (1 - a))) * x ^ 4)
      ((T0 + (Tst - T0) * (1 - x) / (1 - a)) * (6 * x * (1 - x))) x :=
    fun x => (hasDerivAt_quartic _ _ _ x).congr_deriv (by field_simp_ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF1 x) (hc1.intervalIntegrable 0 a),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF2 x) (hc2.intervalIntegrable a 1)]
  field_simp_ring

/-- Problem 11.4 for methane–air: `T₀ = 300` [K], `T_st = 2300` [K], and `Z_st = 0.054` give
`T̄ = 337771/250 = 1351.084` [K], the manual's `1351` [K]. -/
theorem p4_mean_temperature_value :
    ∫ Z in (0 : ℝ)..1, bsTemperature 300 2300 (27 / 500) Z * (6 * Z * (1 - Z)) = 337771 / 250 ∧
      (1351 : ℝ) < 337771 / 250 ∧ (337771 / 250 : ℝ) < 1352 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [p4_mean_temperature (T0 := 300) (Tst := 2300) (a := 27 / 500) (by norm_num) (by norm_num)]
  norm_num

/-! ### Problem 11.5 -/

/-- `|ln(1 + y) − y + y²/2| ≤ 2|y|³` for `|y| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y + y ^ 2 / 2| ≤ 2 * |y| ^ 3 := by
  have hy1 : |(-y)| < 1 := by
    rw [abs_neg]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le hy1 2
  have e : Real.log (1 + y) - y + y ^ 2 / 2 =
      (∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -y) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      sub_neg_eq_add]
    ring
  rw [e]
  refine le_trans h ?_
  rw [abs_neg, show (2 + 1 : ℕ) = 3 from rfl]
  have hd : 0 < 1 - |y| := by linarith
  apply div_le_of_le_mul_of_pos_den hd
  have h0 : 0 ≤ |y| ^ 3 := by positivity
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - |y|)]

/-- The logarithm of `(1 + x/Z̄)^{Z̄}(1 − x/(1 − Z̄))^{1−Z̄}` is `−x²/(2Z̄(1 − Z̄))` up to a cubic
error, for `|x| ≤ min(Z̄, 1 − Z̄)/2`. -/
theorem beta_log_bound {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hx : |x| ≤ min m (1 - m) / 2) :
    |m * Real.log (1 + x / m) + (1 - m) * Real.log (1 - x / (1 - m))
        + x ^ 2 / (2 * (m * (1 - m)))| ≤ 2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * |x| ^ 3 := by
  have hn : 0 < 1 - m := by linarith
  have hm' := hm0.ne'
  have hn' := hn.ne'
  have hxm : |x| ≤ m / 2 := le_trans hx (by linarith [min_le_left m (1 - m)])
  have hxn : |x| ≤ (1 - m) / 2 := le_trans hx (by linarith [min_le_right m (1 - m)])
  have hy1 : |x / m| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_of_le_mul_of_pos_den hm0 (by linarith)
  have hy2 : |(-(x / (1 - m)))| ≤ 1 / 2 := by
    rw [abs_neg, abs_div, abs_of_pos hn]
    exact div_le_of_le_mul_of_pos_den hn (by linarith)
  have hE1 := abs_log_one_add_sub_le hy1
  have hE2 := abs_log_one_add_sub_le hy2
  have e : m * Real.log (1 + x / m) + (1 - m) * Real.log (1 - x / (1 - m))
      + x ^ 2 / (2 * (m * (1 - m))) =
      m * (Real.log (1 + x / m) - x / m + (x / m) ^ 2 / 2)
        + (1 - m) * (Real.log (1 + -(x / (1 - m))) - -(x / (1 - m))
          + (-(x / (1 - m))) ^ 2 / 2) := by
    rw [← sub_eq_add_neg]
    field_simp_ring
  rw [e]
  have hb1 : |m * (Real.log (1 + x / m) - x / m + (x / m) ^ 2 / 2)| ≤ m * (2 * |x / m| ^ 3) := by
    rw [abs_mul, abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_left hE1 hm0.le
  have hb2 : |(1 - m) * (Real.log (1 + -(x / (1 - m))) - -(x / (1 - m))
      + (-(x / (1 - m))) ^ 2 / 2)| ≤ (1 - m) * (2 * |(-(x / (1 - m)))| ^ 3) := by
    rw [abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left hE2 hn.le
  have hsum := le_trans (abs_add _ _) (add_le_add hb1 hb2)
  have e2 : m * (2 * |x / m| ^ 3) + (1 - m) * (2 * |(-(x / (1 - m)))| ^ 3) =
      2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * |x| ^ 3 := by
    rw [abs_neg, abs_div, abs_div, abs_of_pos hm0, abs_of_pos hn]
    field_simp_ring
  linarith

/-- Problem 11.5: for the beta pdf with `a = Z̄c` and `b = (1 − Z̄)c` (so that `σ² = Z̄(1 − Z̄)/c`),
the logarithm `a ln(1 + Z′/Z̄) + b ln(1 − Z′/(1 − Z̄))` of the pdf near its mean, evaluated at
`Z′ = sσ`, tends to `−s²/2` as `c → ∞`: the pdf approaches the Gaussian
`exp(−Z′²/(2σ²))`. -/
theorem p5_beta_gaussian {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (s : ℝ) :
    Tendsto (fun c : ℝ => m * c * Real.log (1 + s * Real.sqrt (m * (1 - m) / c) / m)
        + (1 - m) * c * Real.log (1 - s * Real.sqrt (m * (1 - m) / c) / (1 - m)))
      atTop (𝓝 (-(s ^ 2) / 2)) := by
  have hn : 0 < 1 - m := by linarith
  have hm' := hm0.ne'
  have hn' := hn.ne'
  have hx : Tendsto (fun c : ℝ => s * Real.sqrt (m * (1 - m) / c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => m * (1 - m) / c) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h3 := h2.const_mul s
    rw [mul_zero] at h3
    exact h3
  have hxabs : Tendsto (fun c : ℝ => |s * Real.sqrt (m * (1 - m) / c)|) atTop (𝓝 0) := by
    have h := hx.abs
    rwa [abs_zero] at h
  have hδ : 0 < min m (1 - m) / 2 := by
    have := lt_min hm0 hn
    linarith
  have hev := Filter.Tendsto.eventually_lt_const hδ hxabs
  have hB : Tendsto (fun c : ℝ => 2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * (s ^ 2 * (m * (1 - m)))
      * |s * Real.sqrt (m * (1 - m) / c)|) atTop (𝓝 0) := by
    have h := hxabs.const_mul (2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * (s ^ 2 * (m * (1 - m))))
    rwa [mul_zero] at h
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [hev, eventually_gt_atTop 0] with c hc hc0
  have hc' := hc0.ne'
  rw [Real.norm_eq_abs]
  obtain ⟨X, hX⟩ : ∃ X, X = s * Real.sqrt (m * (1 - m) / c) := ⟨_, rfl⟩
  rw [← hX] at hc ⊢
  have hcX : c * X ^ 2 = s ^ 2 * (m * (1 - m)) := by
    rw [hX, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hm0.le hn.le) hc0.le)]
    field_simp_ring
  have hb := beta_log_bound hm0 hm1 hc.le
  have e : m * c * Real.log (1 + X / m) + (1 - m) * c * Real.log (1 - X / (1 - m)) - -(s ^ 2) / 2 =
      c * (m * Real.log (1 + X / m) + (1 - m) * Real.log (1 - X / (1 - m))
        + X ^ 2 / (2 * (m * (1 - m)))) := by
    have h1 : c * (m * Real.log (1 + X / m) + (1 - m) * Real.log (1 - X / (1 - m))
        + X ^ 2 / (2 * (m * (1 - m)))) = m * c * Real.log (1 + X / m)
          + (1 - m) * c * Real.log (1 - X / (1 - m)) + c * X ^ 2 / (2 * (m * (1 - m))) := by
      ring
    rw [h1, hcX]
    field_simp_ring
  rw [e, abs_mul, abs_of_pos hc0]
  have h3 : |X| ^ 3 = X ^ 2 * |X| := by
    rw [← sq_abs]
    ring
  calc c * |m * Real.log (1 + X / m) + (1 - m) * Real.log (1 - X / (1 - m))
          + X ^ 2 / (2 * (m * (1 - m)))|
        ≤ c * (2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * |X| ^ 3) :=
          mul_le_mul_of_nonneg_left hb hc0.le
    _ = 2 * (1 / m ^ 2 + 1 / (1 - m) ^ 2) * (s ^ 2 * (m * (1 - m))) * |X| := by
          rw [h3, ← hcX]
          ring

/-- Problem 11.5, the density itself: `(1 + Z′/Z̄)^a(1 − Z′/(1 − Z̄))^b → exp(−s²/2)` at
`Z′ = sσ` as `c → ∞`. -/
theorem p5_beta_gaussian_density {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (s : ℝ) :
    Tendsto (fun c : ℝ => exp (m * c * Real.log (1 + s * Real.sqrt (m * (1 - m) / c) / m)
        + (1 - m) * c * Real.log (1 - s * Real.sqrt (m * (1 - m) / c) / (1 - m))))
      atTop (𝓝 (exp (-(s ^ 2) / 2))) :=
  (Real.continuous_exp.tendsto _).comp (p5_beta_gaussian hm0 hm1 s)

/-! ### Problem 11.6 -/

/-- Problem 11.6: the BML relations for a bimodal progress variable (`c(1 − c) = 0`) with
`ρ(1 + q̂c) = ρ_u` and `ρ = ρ_u(1 − c) + ρ_b c`: Eq. (11.3.34) for `β = c̄` and `α = (1 − c)‾`,
Eq. (11.3.35) for `(c″²)~` and `(c″³)~`, and Eq. (11.3.38) for `(u″c″)~`. -/
theorem p6_bml {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ) (hM : M 1 = 1) {ρ c w : Ω → ℝ} {ρu ρb q : ℝ}
    (hc : ∀ ω, c ω * (1 - c ω) = 0) (hρ1 : ∀ ω, ρ ω * (1 + q * c ω) = ρu)
    (hρ2 : ∀ ω, ρ ω = ρu * (1 - c ω) + ρb * c ω) (hρ0 : M ρ ≠ 0)
    (hq : 1 + q * (M (fun ω => ρ ω * c ω) / M ρ) ≠ 0) (hα : M (fun ω => 1 - c ω) ≠ 0)
    (hβ : M c ≠ 0) :
    (M c = (1 + q) * (M (fun ω => ρ ω * c ω) / M ρ) / (1 + q * (M (fun ω => ρ ω * c ω) / M ρ)) ∧
      M (fun ω => 1 - c ω) = (1 - M (fun ω => ρ ω * c ω) / M ρ) /
        (1 + q * (M (fun ω => ρ ω * c ω) / M ρ))) ∧
    M (fun ω => ρ ω * (c ω - M (fun ω => ρ ω * c ω) / M ρ) ^ 2) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ) ∧
    M (fun ω => ρ ω * (c ω - M (fun ω => ρ ω * c ω) / M ρ) ^ 3) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ)
        * (1 - 2 * (M (fun ω => ρ ω * c ω) / M ρ)) ∧
    M (fun ω => ρ ω * (w ω - M (fun ω => ρ ω * w ω) / M ρ)
        * (c ω - M (fun ω => ρ ω * c ω) / M ρ)) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ) *
        (M (fun ω => c ω * w ω) / M c
          - M (fun ω => (1 - c ω) * w ω) / M (fun ω => 1 - c ω)) :=
  ⟨bml_weights M hM hc hρ1 hρ0 hq, bml_variance M hc hρ0, bml_skewness M hc hρ0,
    bml_flux M hc hρ2 hρ0 hα hβ⟩

end LawCP.Problems.Ch11
