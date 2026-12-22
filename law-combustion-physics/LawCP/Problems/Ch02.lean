import LawCP.Ch02.Mechanisms

/-!
# Chemical kinetics (Law, Problems of Chapter 2)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 2.1–2.5. In Problem 2.1 the rate equation is `d[HI]/dt = 2(k_f[H₂][I₂] − k_b[HI]²)`
(two HI per reaction; the solution manual writes it as `−½ d[HI]/dt = −k_f[H₂][I₂] + k_b[HI]²`),
and `hasDerivAt_hiConc` shows that the stated solution satisfies it.

## Main results

* `hi_conservation`, `hiConc_zero`, `hasDerivAt_hiConc`, `hiConc_book_form`,
  `hasDerivAt_hiConc_book`, `hiConc_tendsto`, `hiConc_equilibrium` — Problem 2.1
  (`H₂ + I₂ ⇌ 2HI`): `[H₂] = [I₂] = c₀ − [HI]/2` (`hi_conservation`); the stated solution
  `hiConc`, also in the book's variables, solves the rate equation and tends to
  `2c₀/(2ρ + 1)`, the equilibrium of the forward and backward rates.
* `ozone_steady`, `ozone_auto_steady` — Problem 2.2 (photochemical ozone): the steady state of
  `NO₂` gives `[O₃] = k₁[NO₂]/(k₃[NO])`, and the steady states of `NO` and `O` imply that of
  `O₃`.
* `HCl_rate`, `NCl3_Cl_quadratic`, `NCl3_Cl_eq`, `clRoot_zero`, `clRoot_tendsto_slow`,
  `clRoot_tendsto_fast`, `HCl_rate_fast_limit` — Problem 2.3 (`H₂–Cl₂` with the inhibitor
  `NCl₃`): the steady-state production rate of HCl, the quadratic for `[Cl]` and its root
  `clRoot`, and the limits of slow and fast inhibition.
* `assoc_steady`, `assoc_tendsto_high`, `assoc_tendsto_low` — Problem 2.4 (association):
  `k_assoc = k_a k_s[M]/(k_d + k_s[M])` and its high- and low-pressure limits.
* `NH3_OH_rate`, `NH3_runaway_iff`, `NH3_OH_explodes`, `NH3_OH_decays` — Problem 2.5
  (`NH₃` de-NOx runaway): the OH production rate `((3α − 1)/(1 + α)) ω₁`, positive exactly
  when `α > 1/3`, in which case `[OH]` runs away; for `0 ≤ α < 1/3` it decays to zero.
-/

noncomputable section

namespace LawCP
namespace Problems.Ch02

open Filter Topology

/-! ### Problem 2.1 -/

/-- Problem 2.1: if `d[H₂]/dt = −r` and `d[HI]/dt = 2r` on `[0, T]`, with `[H₂](0) = c₀` and
`[HI](0) = 0`, then `[H₂](T) = c₀ − [HI](T)/2` (the same holds for `[I₂]`). -/
theorem hi_conservation {H2 HI r : ℝ → ℝ} {c0 T : ℝ} (hT : 0 ≤ T)
    (hH2 : ∀ t ∈ Set.Icc 0 T, HasDerivAt H2 (-r t) t)
    (hHI : ∀ t ∈ Set.Icc 0 T, HasDerivAt HI (2 * r t) t)
    (h0 : H2 0 = c0) (h0' : HI 0 = 0) :
    H2 T = c0 - HI T / 2 := by
  have h : H2 0 + HI 0 / 2 = H2 T + HI T / 2 :=
    eq_of_hasDerivAt_zero (f := fun y => H2 y + HI y / 2) hT fun t ht =>
      ((hH2 t ht).add ((hHI t ht).div_const 2)).congr_deriv (by ring)
  rw [h0, h0'] at h
  linarith

/-- Problem 2.1: the stated solution, written with `ρ = √(k_b/k_f)` (so `k_b = k_f ρ²` and
`√(k_f k_b) = k_f ρ`):
`[HI](t) = 2c₀(e^{4k_fρc₀t} − 1)/((2ρ − 1) + (2ρ + 1)e^{4k_fρc₀t})`. -/
def hiConc (c0 kf ρ t : ℝ) : ℝ :=
  2 * c0 * (Real.exp (4 * (kf * ρ) * c0 * t) - 1) /
    (2 * ρ - 1 + (2 * ρ + 1) * Real.exp (4 * (kf * ρ) * c0 * t))

theorem hiConc_zero (c0 kf ρ : ℝ) : hiConc c0 kf ρ 0 = 0 := by
  simp [hiConc]

/-- Problem 2.1: for `t ≥ 0` the stated solution satisfies
`d[HI]/dt = 2(k_f[H₂][I₂] − k_b[HI]²)` with `[H₂] = [I₂] = c₀ − [HI]/2` and `k_b = k_f ρ²`. -/
theorem hasDerivAt_hiConc {c0 kf ρ t : ℝ} (hc0 : 0 ≤ c0) (hkf : 0 ≤ kf) (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    HasDerivAt (hiConc c0 kf ρ)
      (2 * (kf * (c0 - hiConc c0 kf ρ t / 2) ^ 2 - kf * ρ ^ 2 * hiConc c0 kf ρ t ^ 2)) t := by
  have hE := hasDerivAt_exp_mul (4 * (kf * ρ) * c0) t
  have hN := (hE.sub_const 1).const_mul (2 * c0)
  have hD := (hE.const_mul (2 * ρ + 1)).const_add (2 * ρ - 1)
  have hE1 : 1 ≤ Real.exp (4 * (kf * ρ) * c0 * t) :=
    Real.one_le_exp (mul_nonneg (by positivity) ht)
  have hDpos : 0 < 2 * ρ - 1 + (2 * ρ + 1) * Real.exp (4 * (kf * ρ) * c0 * t) := by
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hE1)]
  have hD0 := hDpos.ne'
  refine (hN.div hD hD0).congr_deriv ?_
  unfold hiConc
  field_simp_ring

/-- `k_f (√(k_b/k_f))² = k_b`. -/
theorem kf_mul_rho_sq {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 ≤ kb) :
    kf * Real.sqrt (kb / kf) ^ 2 = kb := by
  rw [Real.sq_sqrt (div_nonneg hkb hkf.le)]
  have := hkf.ne'
  field_simp_ring

/-- Problem 2.1: with `ρ = √(k_b/k_f)` the solution is exactly the expression of the problem
statement, `2c₀(e^{4√(k_f k_b)c₀t} − 1)/((2√(k_b/k_f) − 1) + (2√(k_b/k_f) + 1)e^{4√(k_f k_b)c₀t})`. -/
theorem hiConc_book_form {c0 kf kb t : ℝ} (hkf : 0 < kf) :
    hiConc c0 kf (Real.sqrt (kb / kf)) t =
      2 * c0 * (Real.exp (4 * Real.sqrt (kf * kb) * c0 * t) - 1) /
        (2 * Real.sqrt (kb / kf) - 1 + (2 * Real.sqrt (kb / kf) + 1) *
          Real.exp (4 * Real.sqrt (kf * kb) * c0 * t)) := by
  have hs : kf * Real.sqrt (kb / kf) = Real.sqrt (kf * kb) := by
    have e : kf * kb = kf ^ 2 * (kb / kf) := by
      have := hkf.ne'
      field_simp_ring
    rw [e, Real.sqrt_mul (sq_nonneg kf), Real.sqrt_sq hkf.le]
  unfold hiConc
  rw [hs]

/-- Problem 2.1 in the book's variables: the solution satisfies
`d[HI]/dt = 2(k_f(c₀ − [HI]/2)² − k_b[HI]²)`. -/
theorem hasDerivAt_hiConc_book {c0 kf kb t : ℝ} (hc0 : 0 ≤ c0) (hkf : 0 < kf) (hkb : 0 < kb)
    (ht : 0 ≤ t) :
    HasDerivAt (hiConc c0 kf (Real.sqrt (kb / kf)))
      (2 * (kf * (c0 - hiConc c0 kf (Real.sqrt (kb / kf)) t / 2) ^ 2
        - kb * hiConc c0 kf (Real.sqrt (kb / kf)) t ^ 2)) t := by
  have h := hasDerivAt_hiConc hc0 hkf.le (Real.sqrt_pos.mpr (div_pos hkb hkf)) ht
  rwa [kf_mul_rho_sq hkf hkb.le] at h

/-- Problem 2.1: `[HI] → 2c₀/(2ρ + 1)` as `t → ∞`. -/
theorem hiConc_tendsto {c0 kf ρ : ℝ} (hc0 : 0 < c0) (hkf : 0 < kf) (hρ : 0 < ρ) :
    Tendsto (hiConc c0 kf ρ) atTop (𝓝 (2 * c0 / (2 * ρ + 1))) := by
  have ha : 0 < 4 * (kf * ρ) * c0 := by positivity
  have hu : Tendsto (fun t => Real.exp (-(4 * (kf * ρ) * c0) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hN : Tendsto (fun t => 2 * c0 * (1 - Real.exp (-(4 * (kf * ρ) * c0) * t))) atTop
      (𝓝 (2 * c0 * (1 - 0))) :=
    (tendsto_const_nhds.sub hu).const_mul (2 * c0)
  have hD : Tendsto (fun t => (2 * ρ - 1) * Real.exp (-(4 * (kf * ρ) * c0) * t) + (2 * ρ + 1))
      atTop (𝓝 ((2 * ρ - 1) * 0 + (2 * ρ + 1))) :=
    (hu.const_mul (2 * ρ - 1)).add tendsto_const_nhds
  rw [sub_zero, mul_one] at hN
  rw [mul_zero, zero_add] at hD
  have hq : Tendsto (fun t => 2 * c0 * (1 - Real.exp (-(4 * (kf * ρ) * c0) * t)) /
      ((2 * ρ - 1) * Real.exp (-(4 * (kf * ρ) * c0) * t) + (2 * ρ + 1))) atTop
      (𝓝 (2 * c0 / (2 * ρ + 1))) :=
    hN.div hD (by positivity)
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold hiConc
  have hE1 : 1 ≤ Real.exp (4 * (kf * ρ) * c0 * t) := Real.one_le_exp (mul_nonneg ha.le ht)
  have hu0 : 0 < Real.exp (-(4 * (kf * ρ) * c0) * t) := Real.exp_pos _
  have hEu : Real.exp (4 * (kf * ρ) * c0 * t) * Real.exp (-(4 * (kf * ρ) * c0) * t) = 1 := by
    rw [← Real.exp_add]
    have e : 4 * (kf * ρ) * c0 * t + -(4 * (kf * ρ) * c0) * t = 0 := by ring
    rw [e, Real.exp_zero]
  have hD1 : 0 < 2 * ρ - 1 + (2 * ρ + 1) * Real.exp (4 * (kf * ρ) * c0 * t) := by
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hE1)]
  have hD2 : 0 < (2 * ρ - 1) * Real.exp (-(4 * (kf * ρ) * c0) * t) + (2 * ρ + 1) := by
    nlinarith [mul_pos hρ hu0, mul_nonneg hu0.le (sub_nonneg.mpr hE1)]
  rw [div_eq_div_iff hD2.ne' hD1.ne']
  linear_combination (-8 * ρ * c0) * hEu

/-- Problem 2.1: the limit `2c₀/(2ρ + 1)` is the equilibrium of the forward and backward rates,
`k_f(c₀ − [HI]/2)² = k_b[HI]²` with `k_b = k_f ρ²`. -/
theorem hiConc_equilibrium {c0 kf ρ : ℝ} (hρ : 0 < ρ) :
    kf * (c0 - 2 * c0 / (2 * ρ + 1) / 2) ^ 2 = kf * ρ ^ 2 * (2 * c0 / (2 * ρ + 1)) ^ 2 := by
  have : 2 * ρ + 1 ≠ 0 := by positivity
  field_simp_ring

/-! ### Problem 2.2 -/

/-- Problem 2.2: the steady state of `NO₂` (equivalently `NO`), `−k₁[NO₂] + k₃[NO][O₃] = 0`,
gives `[O₃] = k₁[NO₂]/(k₃[NO])`: ozone is set by the ratio `[NO₂]/[NO]`. -/
theorem ozone_steady {k1 k3 NO NO2 O3 : ℝ} (hk3 : k3 ≠ 0) (hNO : NO ≠ 0)
    (h : -k1 * NO2 + k3 * NO * O3 = 0) : O3 = k1 * NO2 / (k3 * NO) := by
  rw [eq_div_iff (mul_ne_zero hk3 hNO)]
  linear_combination h

/-- Problem 2.2: `d[O₃]/dt = d[NO]/dt − d[O]/dt`, so if `NO` and `O` are in steady state then
`O₃` is automatically in steady state: only two of the four species need the assumption. -/
theorem ozone_auto_steady {k1 k2 k3 NO NO2 O O2 O3 M : ℝ}
    (hNO : k1 * NO2 - k3 * NO * O3 = 0) (hO : k1 * NO2 - k2 * O * O2 * M = 0) :
    k2 * O * O2 * M - k3 * NO * O3 = 0 := by
  linear_combination hNO - hO

/-! ### Problem 2.3 -/

/-- Problem 2.3(a): with `Cl` and `H` in steady state,
`[Cl] = (k₁/k₄)^{1/2}[Cl₂]^{1/2}` and `d[HCl]/dt = 2k₂(k₁/k₄)^{1/2}[Cl₂]^{1/2}[H₂]`. -/
theorem HCl_rate {k1 k2 k3 k4 Cl H Cl2 H2 M : ℝ} (hk1 : 0 < k1) (hk4 : 0 < k4) (hM : 0 < M)
    (hCl : 0 ≤ Cl) (hH : k2 * Cl * H2 - k3 * H * Cl2 = 0)
    (hClss : 2 * k1 * Cl2 * M - k2 * Cl * H2 + k3 * H * Cl2 - 2 * k4 * Cl ^ 2 * M = 0) :
    Cl = Real.sqrt (k1 / k4) * Real.sqrt Cl2 ∧
      k2 * Cl * H2 + k3 * H * Cl2 = 2 * k2 * Real.sqrt (k1 / k4) * Real.sqrt Cl2 * H2 := by
  have hsum : 2 * M * (k4 * Cl ^ 2) = 2 * M * (k1 * Cl2) := by
    linear_combination -(hH + hClss)
  have h2M : 2 * M ≠ 0 := by positivity
  have hCl' : k4 * Cl ^ 2 = k1 * Cl2 := mul_left_cancel₀ h2M hsum
  have hCleq : Cl = Real.sqrt (k1 / k4) * Real.sqrt Cl2 := by
    rw [← Real.sqrt_mul (div_nonneg hk1.le hk4.le)]
    refine eq_sqrt_of_sq_eq hCl ?_
    have := hk4.ne'
    field_simp
    linarith
  refine ⟨hCleq, ?_⟩
  have hr : k2 * Cl * H2 + k3 * H * Cl2 = 2 * (k2 * Cl * H2) := by linear_combination -hH
  rw [hr, hCleq]
  ring

/-- Problem 2.3(b): with `NCl₃ + Cl → NCl₂ + Cl₂` (`k₅`) added, the steady states of `H` and `Cl`
give the quadratic `2k₄[M][Cl]² + k₅[NCl₃][Cl] − 2k₁[Cl₂][M] = 0`. -/
theorem NCl3_Cl_quadratic {k1 k2 k3 k4 k5 Cl H Cl2 H2 M N : ℝ}
    (hH : k2 * Cl * H2 - k3 * H * Cl2 = 0)
    (hClss : 2 * k1 * Cl2 * M - k2 * Cl * H2 + k3 * H * Cl2 - 2 * k4 * Cl ^ 2 * M
      - k5 * N * Cl = 0) :
    2 * k4 * M * Cl ^ 2 + k5 * N * Cl - 2 * k1 * Cl2 * M = 0 := by
  linear_combination -(hH + hClss)

/-- Problem 2.3(b): the nonnegative root
`[Cl] = (−k₅[NCl₃] + √((k₅[NCl₃])² + 16k₁k₄[Cl₂][M]²))/(4k₄[M])`. -/
def clRoot (k1 k4 k5 Cl2 M N : ℝ) : ℝ :=
  (-(k5 * N) + Real.sqrt ((k5 * N) ^ 2 + 16 * k1 * k4 * Cl2 * M ^ 2)) / (4 * k4 * M)

/-- Problem 2.3(b): a nonnegative solution of the steady-state quadratic is `clRoot`. -/
theorem NCl3_Cl_eq {k1 k4 k5 Cl Cl2 M N : ℝ} (hk4 : 0 < k4) (hM : 0 < M) (hk5N : 0 ≤ k5 * N)
    (hCl : 0 ≤ Cl) (hq : 2 * k4 * M * Cl ^ 2 + k5 * N * Cl - 2 * k1 * Cl2 * M = 0) :
    Cl = clRoot k1 k4 k5 Cl2 M N := by
  unfold clRoot
  have hsq : (4 * k4 * M * Cl + k5 * N) ^ 2 = (k5 * N) ^ 2 + 16 * k1 * k4 * Cl2 * M ^ 2 := by
    linear_combination (8 * k4 * M) * hq
  have h1 : 0 ≤ 4 * k4 * M * Cl := by positivity
  have hpos : 0 ≤ 4 * k4 * M * Cl + k5 * N := by linarith
  have hs : 4 * k4 * M * Cl + k5 * N = Real.sqrt ((k5 * N) ^ 2 + 16 * k1 * k4 * Cl2 * M ^ 2) :=
    eq_sqrt_of_sq_eq hpos hsq
  rw [← hs]
  have := hk4.ne'
  have := hM.ne'
  field_simp_ring

/-- Problem 2.3(b): without the inhibitor (`k₅ = 0`) the root reduces to part (a),
`[Cl] = (k₁/k₄)^{1/2}[Cl₂]^{1/2}`. -/
theorem clRoot_zero {k1 k4 Cl2 M N : ℝ} (hk1 : 0 ≤ k1) (hk4 : 0 < k4) (hM : 0 < M)
    (hCl2 : 0 ≤ Cl2) :
    clRoot k1 k4 0 Cl2 M N = Real.sqrt (k1 / k4) * Real.sqrt Cl2 := by
  have hx : 0 ≤ Real.sqrt (k1 / k4) * Real.sqrt Cl2 := by positivity
  have hx2 : (Real.sqrt (k1 / k4) * Real.sqrt Cl2) ^ 2 = k1 / k4 * Cl2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hk1 hk4.le), Real.sq_sqrt hCl2]
  refine (NCl3_Cl_eq hk4 hM (by simp) hx ?_).symm
  rw [hx2]
  have := hk4.ne'
  field_simp_ring

/-- Problem 2.3(b), slow inhibition (`k₅ → 0`): `[Cl] → (k₁/k₄)^{1/2}[Cl₂]^{1/2}`, and the
production rate of HCl reverts to that of part (a). -/
theorem clRoot_tendsto_slow {k1 k4 Cl2 M N : ℝ} (hk1 : 0 ≤ k1) (hk4 : 0 < k4) (hM : 0 < M)
    (hCl2 : 0 ≤ Cl2) :
    Tendsto (fun k5 => clRoot k1 k4 k5 Cl2 M N) (𝓝 0)
      (𝓝 (Real.sqrt (k1 / k4) * Real.sqrt Cl2)) := by
  rw [← clRoot_zero (N := N) hk1 hk4 hM hCl2]
  have hc : Continuous (fun k5 => clRoot k1 k4 k5 Cl2 M N) := by
    unfold clRoot
    fun_prop
  exact hc.tendsto 0

/-- Problem 2.3(b), fast inhibition (`k₅ → ∞`): `k₅[Cl] → 2k₁[M][Cl₂]/[NCl₃]`, i.e.
`[Cl] ≈ 2k₁[M][Cl₂]/(k₅[NCl₃])`. -/
theorem clRoot_tendsto_fast {k1 k4 Cl2 M N : ℝ} (hk1 : 0 < k1) (hk4 : 0 < k4) (hM : 0 < M)
    (hCl2 : 0 < Cl2) (hN : 0 < N) :
    Tendsto (fun k5 => k5 * clRoot k1 k4 k5 Cl2 M N) atTop (𝓝 (2 * k1 * M * Cl2 / N)) := by
  set D := 16 * k1 * k4 * Cl2 * M ^ 2 with hD
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have h1 : Tendsto (fun k : ℝ => N ^ 2 + D * k⁻¹ ^ 2) atTop (𝓝 (N ^ 2 + D * 0 ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_inv_atTop_zero.pow 2).const_mul D)
  have h2 : N ^ 2 + D * 0 ^ 2 = N ^ 2 := by ring
  rw [h2] at h1
  have hg : Tendsto (fun k : ℝ => Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2)) atTop (𝓝 N) := by
    have := (Real.continuous_sqrt.tendsto (N ^ 2)).comp h1
    rwa [Real.sqrt_sq hN.le] at this
  have hden : Tendsto (fun k : ℝ => 4 * k4 * M * (Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) + N)) atTop
      (𝓝 (4 * k4 * M * (N + N))) :=
    (hg.add tendsto_const_nhds).const_mul (4 * k4 * M)
  have hc : Tendsto (fun _ : ℝ => D) atTop (𝓝 D) := tendsto_const_nhds
  have hF : Tendsto (fun k : ℝ => D / (4 * k4 * M * (Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) + N)))
      atTop (𝓝 (D / (4 * k4 * M * (N + N)))) :=
    hc.div hden (by positivity)
  have e : D / (4 * k4 * M * (N + N)) = 2 * k1 * M * Cl2 / N := by
    rw [hD]
    have := hk4.ne'
    have := hM.ne'
    have := hN.ne'
    field_simp_ring
  rw [e] at hF
  refine hF.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hk0 : k ≠ 0 := hk.ne'
  have hq0 : 0 ≤ Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) ^ 2 = N ^ 2 + D * k⁻¹ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hq2' : k ^ 2 * Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) ^ 2 = k ^ 2 * N ^ 2 + D := by
    rw [hq2]
    field_simp_ring
  have hs : Real.sqrt ((k * N) ^ 2 + D) = k * Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) := by
    symm
    refine eq_sqrt_of_sq_eq (by positivity) ?_
    linear_combination hq2'
  have hqN : 0 < Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) + N := by linarith
  have hDk : D = k ^ 2 * (Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) - N) *
      (Real.sqrt (N ^ 2 + D * k⁻¹ ^ 2) + N) := by
    linear_combination -hq2'
  unfold clRoot
  rw [← hD, hs]
  rw [div_eq_iff (by positivity)]
  have := hk4.ne'
  have := hM.ne'
  nth_rewrite 1 [hDk]
  field_simp_ring

/-- Problem 2.3(b), fast inhibition: `d[HCl]/dt = 2k₂[Cl][H₂] ≈ 4k₁k₂[M][Cl₂][H₂]/(k₅[NCl₃])`. -/
theorem HCl_rate_fast_limit {k1 k2 k4 Cl2 H2 M N : ℝ} (hk1 : 0 < k1) (hk4 : 0 < k4)
    (hM : 0 < M) (hCl2 : 0 < Cl2) (hN : 0 < N) :
    Tendsto (fun k5 => k5 * (2 * k2 * clRoot k1 k4 k5 Cl2 M N * H2)) atTop
      (𝓝 (4 * k1 * k2 * M * Cl2 * H2 / N)) := by
  have h := (clRoot_tendsto_fast hk1 hk4 hM hCl2 hN).const_mul (2 * k2 * H2)
  have e : 2 * k2 * H2 * (2 * k1 * M * Cl2 / N) = 4 * k1 * k2 * M * Cl2 * H2 / N := by ring
  rw [e] at h
  exact h.congr fun k => by ring

/-! ### Problem 2.4 -/

/-- Problem 2.4: with `C*` in steady state (`k_a[A][B] − k_d[C*] − k_s[M][C*] = 0`),
`d[C]/dt = k_s[C*][M] = k_assoc[A][B]` with `k_assoc = k_a k_s[M]/(k_d + k_s[M])`. -/
theorem assoc_steady {ka kd ks A B M Cs : ℝ} (h : ka * A * B - kd * Cs - ks * M * Cs = 0)
    (hd : kd + ks * M ≠ 0) :
    ks * Cs * M = ka * ks * M / (kd + ks * M) * A * B := by
  have hCs : Cs = ka * A * B / (kd + ks * M) := by
    rw [eq_div_iff hd]
    linear_combination -h
  rw [hCs]
  ring

/-- Problem 2.4, high pressure: `k_assoc → k_a` as `[M] → ∞`. -/
theorem assoc_tendsto_high {ka kd ks : ℝ} (hks : 0 < ks) :
    Tendsto (fun M => ka * ks * M / (kd + ks * M)) atTop (𝓝 ka) := by
  have h1 : Tendsto (fun M : ℝ => kd * M⁻¹ + ks) atTop (𝓝 (kd * 0 + ks)) :=
    (tendsto_inv_atTop_zero.const_mul kd).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h1
  have hc : Tendsto (fun _ : ℝ => ka * ks) atTop (𝓝 (ka * ks)) := tendsto_const_nhds
  have h2 : Tendsto (fun M : ℝ => ka * ks / (kd * M⁻¹ + ks)) atTop (𝓝 (ka * ks / ks)) :=
    hc.div h1 hks.ne'
  have e : ka * ks / ks = ka := by
    have := hks.ne'
    field_simp_ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hM0 : M ≠ 0 := hM.ne'
  by_cases hd : kd + ks * M = 0
  · have h0 : kd * M⁻¹ + ks = 0 := by
      field_simp
      linarith
    rw [h0, hd]
    simp
  · have hd' : kd + ks * M ≠ 0 := hd
    have h0 : kd * M⁻¹ + ks ≠ 0 := by
      intro h0
      apply hd'
      field_simp at h0
      linarith
    field_simp_ring

/-- Problem 2.4, low pressure: `k_assoc/[M] → k_a k_s/k_d` as `[M] → 0⁺`, i.e.
`k_assoc ≈ k_a k_s[M]/k_d`. -/
theorem assoc_tendsto_low {ka kd ks : ℝ} (hkd : 0 < kd) (hks : 0 ≤ ks) :
    Tendsto (fun M => ka * ks * M / (kd + ks * M) / M) (𝓝[>] 0) (𝓝 (ka * ks / kd)) := by
  have h1 : Tendsto (fun M : ℝ => kd + ks * M) (𝓝 0) (𝓝 (kd + ks * 0)) :=
    tendsto_const_nhds.add (tendsto_id.const_mul ks)
  rw [mul_zero, add_zero] at h1
  have hc : Tendsto (fun _ : ℝ => ka * ks) (𝓝 0) (𝓝 (ka * ks)) := tendsto_const_nhds
  have h2 : Tendsto (fun M : ℝ => ka * ks / (kd + ks * M)) (𝓝 0) (𝓝 (ka * ks / kd)) :=
    hc.div h1 hkd.ne'
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hM' : 0 < M := hM
  have := hM'.ne'
  have hd : kd + ks * M ≠ 0 := by positivity
  field_simp_ring

/-! ### Problem 2.5 -/

/-- Problem 2.5: with `NH₂`, `H`, and `O` in steady state (`ω₁ = ω₂ + ω₃`, `ω₂ = ω₄`, `ω₄ = ω₅`)
and the branching ratio `α = ω₂/ω₃`, the production rate of OH,
`−ω₁ + ω₂ + ω₄ + 2ω₅`, equals `((3α − 1)/(1 + α)) ω₁`. -/
theorem NH3_OH_rate {ω1 ω2 ω3 ω4 ω5 α : ℝ} (hα : α ≠ -1)
    (h1 : ω1 - ω2 - ω3 = 0) (h2 : ω2 - ω4 = 0) (h3 : ω4 - ω5 = 0) (hratio : ω2 = α * ω3) :
    -ω1 + ω2 + ω4 + 2 * ω5 = (3 * α - 1) / (1 + α) * ω1 := by
  have hα' : 1 + α ≠ 0 := by
    intro h
    apply hα
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hα']
  linear_combination (-4 * α) * h1 + (-3 * (1 + α)) * h2 + (-2 * (1 + α)) * h3 + 4 * hratio

/-- Problem 2.5: with `ω₁ = κ[OH]`, `κ = k₁[NH₃] > 0`, the OH growth rate
`κ(3α − 1)/(1 + α)` is positive exactly when `α > 1/3`. -/
theorem NH3_runaway_iff {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) :
    0 < κ * ((3 * α - 1) / (1 + α)) ↔ 1 / 3 < α := by
  have h1 : 0 < 1 + α := by linarith
  rw [mul_div_assoc', lt_div_iff₀ h1, zero_mul]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h
    nlinarith

/-- Problem 2.5: for `α > 1/3` the OH concentration, obeying
`d[OH]/dt = κ((3α − 1)/(1 + α))[OH]` with `[NH₃]` (hence `κ`) constant, runs away. -/
theorem NH3_OH_explodes {OH : ℝ → ℝ} {κ α : ℝ} (hα : 1 / 3 < α) (hκ : 0 < κ) (hOH0 : 0 < OH 0)
    (hOH : ∀ t, 0 ≤ t → HasDerivAt OH (κ * ((3 * α - 1) / (1 + α)) * OH t) t) :
    Tendsto OH atTop atTop :=
  Mechanisms.carrier_explodes ((NH3_runaway_iff (by linarith) hκ).mpr hα) le_rfl hOH0.le
    (Or.inr hOH0) fun t ht => (hOH t ht).congr_deriv (add_zero _).symm

/-- Problem 2.5: for `0 ≤ α < 1/3` the OH concentration decays to zero. -/
theorem NH3_OH_decays {OH : ℝ → ℝ} {κ α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 3) (hκ : 0 < κ)
    (hOH : ∀ t, 0 ≤ t → HasDerivAt OH (κ * ((3 * α - 1) / (1 + α)) * OH t) t) :
    Tendsto OH atTop (𝓝 0) := by
  have h1 : 0 < 1 + α := by linarith
  have hneg : κ * ((3 * α - 1) / (1 + α)) < 0 := by
    have : (3 * α - 1) / (1 + α) < 0 := div_neg_of_neg_of_pos (by linarith) h1
    nlinarith
  have h := Mechanisms.carrier_bounded (S := 0) hneg fun t ht =>
    (hOH t ht).congr_deriv (add_zero _).symm
  rwa [zero_div, neg_zero] at h

end Problems.Ch02
end LawCP
