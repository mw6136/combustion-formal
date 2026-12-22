import LawCP.Ch03.Oxidation
import LawCP.Ch03.Reduction

/-!
# Oxidation mechanisms of fuels (Law, Problems of Chapter 3)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 3.1–3.3 and 3.5–3.8. Problem 3.4 asks for a reaction pathway diagram and has no
mathematical content to formalize.

## Main results

* `H_rate_max_pressure`, `max_production_line`, `max_line_below_second_limit` — Problem 3.1:
  at fixed composition the H-atom production rate peaks at `4k₁ = 3k₉[M]`, below the second
  limit `2k₁ = k₉[M]`.
* `extended_second_limit`, `extended_factor` — Problem 3.2: `2k₁ = (2k₁₀/(k₁₀ + k₁₁)) k₉[M]`;
  the factor is below 1 (a more explosive mixture) exactly when `k₁₀ < k₁₁`.
* `zeldovich_NO_rate` — Problem 3.3: `d[NO]/dt = 2k_{N1}K_c[O₂]^{1/2}[N₂]`.
* `methane_three_step`, `methane_two_step_CO2` — Problem 3.5: the three-step methane mechanism
  obtained from the four-step one with H in steady state, and why the partial equilibrium of
  the water–gas shift cannot be substituted back into the rate equations.
* `OH_from_water_equilibrium` — Problem 3.6: `[OH] = K^{1/4}[H₂O]^{1/2}[O₂]^{1/4}`.
* `csp_jacobian_columns`, `csp_eigen`, `csp_eigenvalues`, `csp_slow_relation`,
  `csp_slow_ratio_bounds` — Problem 3.7: the exact CSP structure of `F ⇌ R ⇌ P`: the
  eigenvalues `0` and `−1001 ± √999001`, and the slow-mode relation `ω₂ ≈ ω₁/2`, Eq. (3.S.4).
* `h2o2_three_step` — Problem 3.8: with OH in steady state, the four-step mechanism of
  Section 3.11.3.1 reduces to three steps.
-/

noncomputable section

namespace LawCP
namespace Problems.Ch03

/-! ### Problem 3.1 -/

/-- Problem 3.1: with `[i] = Xᵢp`, Eq. (3.2.4a) gives the H-atom production rate
`2k₁a p² − k₉a X_M p³` (`a = X_H X_O₂`). For `p ≥ 0` it is largest at
`p* = 4k₁/(3k₉X_M)`, because the difference is `k₉ a X_M (p − p*)² (p + p*/2) ≥ 0`. -/
theorem H_rate_max_pressure {k1 k9 a XM p : ℝ} (hk1 : 0 < k1) (hk9 : 0 < k9) (ha : 0 < a)
    (hXM : 0 < XM) (hp : 0 ≤ p) :
    2 * k1 * a * p ^ 2 - k9 * a * XM * p ^ 3 ≤
      2 * k1 * a * (4 * k1 / (3 * k9 * XM)) ^ 2 - k9 * a * XM * (4 * k1 / (3 * k9 * XM)) ^ 3 := by
  have hq0 : 0 < 4 * k1 / (3 * k9 * XM) := by positivity
  have hkey : (2 * k1 * a * (4 * k1 / (3 * k9 * XM)) ^ 2
      - k9 * a * XM * (4 * k1 / (3 * k9 * XM)) ^ 3) - (2 * k1 * a * p ^ 2 - k9 * a * XM * p ^ 3)
      = k9 * a * XM * (p - 4 * k1 / (3 * k9 * XM)) ^ 2 * (p + 4 * k1 / (3 * k9 * XM) / 2) := by
    have := hk9.ne'
    have := hXM.ne'
    field_simp_ring
  have : 0 ≤ k9 * a * XM * (p - 4 * k1 / (3 * k9 * XM)) ^ 2 * (p + 4 * k1 / (3 * k9 * XM) / 2) :=
    by positivity
  linarith

/-- Problem 3.1: at the maximizing pressure `[M] = X_M p*` satisfies `4k₁ = 3k₉[M]`. -/
theorem max_production_line {k1 k9 XM : ℝ} (hk9 : k9 ≠ 0) (hXM : XM ≠ 0) :
    4 * k1 = 3 * k9 * (XM * (4 * k1 / (3 * k9 * XM))) := by
  field_simp_ring

/-- Problem 3.1: the maximum-production line `[M] = (4/3)k₁/k₉` lies below the second limit
`[M] = 2k₁/k₉`. -/
theorem max_line_below_second_limit {k1 k9 : ℝ} (hk1 : 0 < k1) (hk9 : 0 < k9) :
    4 / 3 * (k1 / k9) < 2 * (k1 / k9) := by
  have : 0 < k1 / k9 := div_pos hk1 hk9
  linarith

/-! ### Problem 3.2 -/

/-- Problem 3.2: with (H10) `HO₂ + H → H₂ + O₂` and (H11) `HO₂ + H → 2OH` added, steady states
of H, O, OH, and HO₂ give the extended second limit `2k₁ = (2k₁₀/(k₁₀ + k₁₁)) k₉[M]`. -/
theorem extended_second_limit {k1 k2 k3 k9 k10 k11 H O OH HO2 O2 H2 M : ℝ} (hH0 : H ≠ 0)
    (hO20 : O2 ≠ 0) (hk : k10 + k11 ≠ 0)
    (hO : k1 * H * O2 - k2 * O * H2 = 0)
    (hOH : k1 * H * O2 + k2 * O * H2 - k3 * OH * H2 + 2 * k11 * HO2 * H = 0)
    (hHO2 : k9 * H * O2 * M - (k10 + k11) * HO2 * H = 0)
    (hH : -k1 * H * O2 + k2 * O * H2 + k3 * OH * H2 - k9 * H * O2 * M
      - (k10 + k11) * HO2 * H = 0) :
    2 * k1 = 2 * k10 / (k10 + k11) * k9 * M := by
  have key : H * O2 * (2 * k1 * (k10 + k11)) = H * O2 * (2 * k10 * k9 * M) := by
    linear_combination (k10 + k11) * (hH + hOH + 2 * hO) + (k11 - k10) * hHO2
  have h := mul_left_cancel₀ (mul_ne_zero hH0 hO20) key
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hk]
  linarith

/-- Problem 3.2: the factor `2k₁₀/(k₁₀ + k₁₁)` equals 1 exactly when `k₁₀ = k₁₁`, and is below 1
(more branching, a more explosive mixture) exactly when `k₁₀ < k₁₁`. -/
theorem extended_factor {k10 k11 : ℝ} (h10 : 0 < k10) (h11 : 0 < k11) :
    (2 * k10 / (k10 + k11) = 1 ↔ k10 = k11) ∧ (2 * k10 / (k10 + k11) < 1 ↔ k10 < k11) := by
  have hs : 0 < k10 + k11 := by linarith
  rw [div_eq_one_iff_eq hs.ne', div_lt_one hs]
  constructor <;> constructor <;> intro h <;> linarith

/-! ### Problem 3.3 -/

/-- Problem 3.3: with N in steady state in the Zel'dovich mechanism,
`k_{N1}[O][N₂] − k_{N2}[N][O₂] − k_{N3}[N][OH] = 0`, the NO production rate is
`2k_{N1}[O][N₂]`; with `½O₂ ⇌ O` in partial equilibrium, `[O] = K_c[O₂]^{1/2}`, it is
`2k_{N1}K_c[O₂]^{1/2}[N₂]`. -/
theorem zeldovich_NO_rate {kN1 kN2 kN3 O N2 N O2 OH Kc O2eq : ℝ}
    (hN : kN1 * O * N2 - kN2 * N * O2 - kN3 * N * OH = 0)
    (hO : O = Kc * Real.sqrt O2eq) :
    kN1 * O * N2 + kN2 * N * O2 + kN3 * N * OH = 2 * kN1 * Kc * Real.sqrt O2eq * N2 := by
  have h2 : kN1 * O * N2 + kN2 * N * O2 + kN3 * N * OH = 2 * (kN1 * O * N2) := by
    linear_combination -hN
  rw [h2, hO]
  ring

/-! ### Problem 3.5 -/

/-- Problem 3.5(a): the four-step methane mechanism `CH₄ + 2H + H₂O ⇌ CO + 4H₂` (I),
`CO + H₂O ⇌ CO₂ + H₂` (II), `2H + M ⇌ H₂ + M` (III), `O₂ + 3H₂ ⇌ 2H + 2H₂O` (IV) with H in steady
state (`−2ω_I − 2ω_III + 2ω_IV = 0`) gives the species rates of the three steps
`CH₄ + O₂ ⇌ CO + H₂O + H₂` (I′), `CO + H₂O ⇌ H₂ + CO₂` (II′), `2H₂ + O₂ ⇌ 2H₂O` (III′) with
`ω′ = (ω_I, ω_II, ω_III)` (rates of CH₄, O₂, H₂O, H₂, CO, CO₂). -/
theorem methane_three_step {wI wII wIII wIV : ℝ} (hH : -2 * wI - 2 * wIII + 2 * wIV = 0) :
    -wI = -wI ∧ -wIV = -wI - wIII ∧ -wI - wII + 2 * wIV = wI - wII + 2 * wIII ∧
      4 * wI + wII + wIII - 3 * wIV = wI + wII - 2 * wIII ∧ wI - wII = wI - wII ∧
      wII = wII := by
  refine ⟨rfl, by linear_combination (-1 / 2) * hH, by linear_combination hH,
    by linear_combination (-3 / 2) * hH, rfl, rfl⟩

/-- Problem 3.5(b): putting the water–gas shift II in partial equilibrium by setting `ω_II = 0`
in the rate expressions makes `d[CO₂]/dt = ω_II` vanish identically, so `[CO₂]` never changes from
its initial value, contradicting the finite CO₂ that the partial equilibrium implies; the
leading-order partial-equilibrium relation cannot be substituted back into the rate equations. -/
theorem methane_two_step_CO2 {CO2 : ℝ → ℝ} (h : ∀ t, HasDerivAt CO2 0 t) (t : ℝ) :
    CO2 t = CO2 0 :=
  (eq_of_hasDerivAt_zero' h 0 t).symm

/-! ### Problem 3.6 -/

/-- Problem 3.6: if `2H₂O + O₂ ⇌ 4OH` is in equilibrium, `[OH]⁴ = K[H₂O]²[O₂]`, then
`[OH] = K^{1/4}[H₂O]^{1/2}[O₂]^{1/4}`; the rate of `CO + OH → CO₂ + H` is therefore proportional
to `[CO][H₂O]^{1/2}[O₂]^{1/4}`. -/
theorem OH_from_water_equilibrium {K W O OH : ℝ} (hK : 0 < K) (hW : 0 < W) (hO : 0 < O)
    (hOH : 0 < OH) (h : OH ^ 4 = K * W ^ 2 * O) :
    OH = K ^ (1 / 4 : ℝ) * W ^ (1 / 2 : ℝ) * O ^ (1 / 4 : ℝ) := by
  have h1 : OH = (OH ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hOH.le]
    norm_num
  rw [h1, h, Real.mul_rpow (mul_nonneg hK.le (sq_nonneg W)) hO.le,
    Real.mul_rpow hK.le (sq_nonneg W)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]
  norm_num

/-! ### Problem 3.7 -/

/-- Problem 3.7: for `F ⇌ R` (`ω₁ = c_F − c_R`) and `R ⇌ P` (`ω₂ = 10³(c_R − c_P)`) the right
side `g = (−ω₁, ω₁ − ω₂, ω₂)` has the symmetric Jacobian
`J = [[−1, 1, 0], [1, −1001, 1000], [0, 1000, −1000]]`, whose columns sum to zero: the total
concentration is conserved, the mode with eigenvalue 0. -/
theorem csp_jacobian_columns (cF cR cP : ℝ) :
    -(cF - cR) + ((cF - cR) - 1000 * (cR - cP)) + 1000 * (cR - cP) = 0 ∧
      (-1 : ℝ) + 1 + 0 = 0 ∧ (1 : ℝ) + -1001 + 1000 = 0 ∧ (0 : ℝ) + 1000 + -1000 = 0 := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- Problem 3.7: every root `μ` of `μ² + 2002μ + 3000 = 0` is an eigenvalue of `J`, with
eigenvector `(1000 + μ, (1 + μ)(1000 + μ), 1000(1 + μ))` (rows of `Jv = μv`). -/
theorem csp_eigen {μ : ℝ} (h : μ ^ 2 + 2002 * μ + 3000 = 0) :
    -(1000 + μ) + (1 + μ) * (1000 + μ) = μ * (1000 + μ) ∧
      (1000 + μ) - 1001 * ((1 + μ) * (1000 + μ)) + 1000 * (1000 * (1 + μ))
        = μ * ((1 + μ) * (1000 + μ)) ∧
      1000 * ((1 + μ) * (1000 + μ)) - 1000 * (1000 * (1 + μ)) = μ * (1000 * (1 + μ)) := by
  refine ⟨by ring, by linear_combination (-μ) * h, by ring⟩

/-- Problem 3.7: the nonzero eigenvalues are `−1001 ± √999001`, about `−1.4996` (the slow,
rate-controlling mode) and `−2000.5` (the fast mode), in agreement with `λ₂ ≈ −1.5` and
`λ₁ ≈ −2.0 × 10³` of the solution manual. -/
theorem csp_eigenvalues {s : ℝ} (hs : s ^ 2 = 999001) (hs0 : 0 ≤ s) :
    (-1001 + s) ^ 2 + 2002 * (-1001 + s) + 3000 = 0 ∧
      (-1001 - s) ^ 2 + 2002 * (-1001 - s) + 3000 = 0 ∧
      -15 / 10 < -1001 + s ∧ -1001 + s < -14 / 10 ∧ -2001 < -1001 - s ∧ -1001 - s < -2000 := by
  have h1 : 9995 / 10 < s := by nlinarith
  have h2 : s < 9996 / 10 := by nlinarith
  refine ⟨by linear_combination hs, by linear_combination hs, by linarith, by linarith,
    by linarith, by linarith⟩

/-- Problem 3.7: with `b = (−1 − s, (1000 + s)(1 + s), −1000(1000 + s))` the fast-mode
(left = right, since `J` is symmetric) eigenvector for `μ = −1001 − s`, the exhausted fast mode
`b · g = 0` (Eq. (3.S.1)) gives exactly `ω₂ = ((1 + s)/(1000 + s)) ω₁`. -/
theorem csp_slow_relation {s ω1 ω2 : ℝ} (hs0 : 0 ≤ s)
    (h : -(-1 - s) * ω1 + (1000 + s) * (1 + s) * (ω1 - ω2) + -1000 * (1000 + s) * ω2 = 0) :
    ω2 = (1 + s) / (1000 + s) * ω1 := by
  have hm : (1001 + s) * (ω2 * (1000 + s) - (1 + s) * ω1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hm with h1 | h1
  · linarith
  · have hp : 1000 + s ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    linarith

/-- Problem 3.7: with `s = √999001` the ratio `(1 + s)/(1000 + s)` lies in `(1/2, 0.5004)`, so
`ω₂ ≈ ω₁/2` (Eq. (3.S.4)), whereas the leading-order partial equilibrium `ω₂ ≈ 0` (Eq. (3.S.3))
would give a zero product formation rate. -/
theorem csp_slow_ratio_bounds {s : ℝ} (hs : s ^ 2 = 999001) (hs0 : 0 ≤ s) :
    1 / 2 < (1 + s) / (1000 + s) ∧ (1 + s) / (1000 + s) < 5004 / 10000 := by
  have h1 : 998 < s := by nlinarith
  have h2 : s < 99951 / 100 := by nlinarith
  have hp : 0 < 1000 + s := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

/-! ### Problem 3.8 -/

/-- Problem 3.8: in the four-step mechanism of Section 3.11.3.1 put OH in steady state,
`II′ − III′ − 2IV′ = 0`. The remaining species rates are those of `H₂ + M ⇌ 2H + M` (S_I),
`H₂ + O₂ ⇌ H₂O + O` (S_II), `O₂ + 2H ⇌ H₂ + 2O` (S_III) with rates `Ω_I = I′`, `Ω_II = III′`,
`Ω_III = IV′`. -/
theorem h2o2_three_step (R : Reduction.FourStep) (hOH : R.LOH = 0) :
    R.LH2 = -R.I - R.III + R.IV ∧ R.LO2 = -R.III - R.IV ∧ R.LH2O = R.III ∧
      R.LH = 2 * R.I - 2 * R.IV ∧ R.LO = R.III + 2 * R.IV := by
  simp only [Reduction.FourStep.LOH] at hOH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Reduction.FourStep.LH2, Reduction.FourStep.LO2, Reduction.FourStep.LH2O,
      Reduction.FourStep.LH, Reduction.FourStep.LO]
    try first
      | ring1
      | linear_combination -hOH
      | linear_combination hOH

end Problems.Ch03
end LawCP
