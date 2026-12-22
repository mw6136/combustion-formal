import LawCP.Basic

/-!
# Combustion in Turbulent Flows (Law, Chapter 11)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file holds the exact content of Chapter 11. The chapter is largely phenomenological; what
can be stated and proved is formalized here:

* the statistics of Section 11.1.2: zero-mean fluctuations (11.1.5), the variance (11.1.6), and
  the uncorrelatedness of independent variables (11.1.9), both for probability density functions
  and for an abstract linear averaging operator, together with the Reynolds and Favre
  decompositions (11.1.10)–(11.1.15);
* the Kolmogorov scalings (11.1.19)–(11.1.27) and the cost of direct numerical simulation
  (Section 11.2.1);
* the trace consistency of the Boussinesq closure (11.2.13), the `k`–`ε` viscosity (11.2.19),
  the normalization of the Gaussian filter (11.2.29)–(11.2.30), the trace of the Smagorinsky model
  (11.2.34), and the Germano identity (11.2.37);
* the second-order expansion of the Arrhenius factor and its average (11.2.40)–(11.2.41);
* the premixed regime relations (11.3.1)–(11.3.6) and the regime diagram of Fig. 11.3.1;
* the turbulent burning velocities of the reaction-sheet (11.3.7)–(11.3.9), vector
  (11.3.11)–(11.3.16), fractal (11.3.17)–(11.3.22), and dynamic-evolution (11.3.23)–(11.3.26)
  descriptions, including the bending behavior of (11.3.26);
* the Bray–Moss–Libby relations (11.3.28)–(11.3.39);
* the nonpremixed scales and Damköhler numbers (11.4.1)–(11.4.7) and the beta-pdf parameters
  (11.4.9)–(11.4.10).

`LawCP.Ch11.Equations` completes this file with the remaining statistics, the averaged equations,
and the closure models.

## Main results

* `variance_identity` — `(u′²)‾ = (u²)‾ − ū²` for a linear average with `M 1 = 1`, Eq. (11.1.6).
* `favre_decomposition` — Favre averaging of the convective flux, `(ρuv)‾ = ρ̄ũṽ + (ρu″v″)‾`,
  which absorbs the density-fluctuation terms of (11.1.14), Eq. (11.1.15).
* `kolmogorov_length_ratio` — `(ℓ₀/ℓ_K)⁴ = Re₀³`, that is, `ℓ₀/ℓ_K = Re₀^{3/4}`, Eq. (11.1.23).
* `dns_cost` — resolving down to the Kolmogorov scale in `D` dimensions takes `N = Re₀^{3D/4}`
  grid points and `M = Re₀^{1/2}` time steps, so `NM = Re₀^{3D/4 + 1/2}`, Section 11.2.1.
* `germano_identity` — the Germano identity for any linear test filter, Eq. (11.2.37).
* `arrhenius_mean_expansion` — the mean of the second-order Taylor expansion of the Arrhenius
  factor about `T̄`, Eq. (11.2.40).
* `premixedRegime` — the classification of Section 11.3.1 into the five regimes of Fig. 11.3.1
  by `Re₀`, `Ka_L`, `Ka_R`, and `u′/s_L`.
* `regime_boundaries` — in `X = ln(ℓ₀/ℓ_L)` and `Y = ln(u′/s_L)` the boundaries `Re₀ = 1`,
  `Ka_L = 1`, and `Ka_R = 1` of Fig. 11.3.1 are straight lines.
* `vector_description` — `s_T/s_L = 1/cos θ = (1 + (u′/s_L)²)^{1/2}`, Eqs. (11.3.11)–(11.3.13).
* `fractal_burning_velocity` — `s_T/s_L = (ℓ₀/ℓ_K)^{D−2} = Re₀^{3(D−2)/4}`,
  Eqs. (11.3.20)–(11.3.21).
* `dynamic_bending` — along solutions of (11.3.26), `(s_T/s_L)/(u′/s_L) → 0` as `u′/s_L → ∞`:
  the burning velocity bends, unlike the linear growth (11.3.15) of the vector description.
* `bml_favre_vs_reynolds` — Eq. (11.3.35), first relation, corrected: the Reynolds mean `c̄`, not
  the Favre mean `c̃`, equals the burned probability `β` (see the corrigendum in the README).
* `bml_flux` — the Favre flux `(u″c″)~ = c̃(1 − c̃)(ū_b − ū_u)`, Eq. (11.3.38), which
  `counter_gradient` shows to be counter-gradient when `ū_b > ū_u`, Eq. (11.3.39).
* `beta_parameters` — the mean and variance of the beta pdf and their inversion,
  Eqs. (11.4.8)–(11.4.10).

## Implementation notes

The book's order-of-magnitude relations (`≈`, `∼`) are taken as equalities throughout.
-/

open Real Filter Topology MeasureTheory

namespace LawCP.Turbulent

/-! ### Powers, roots, and logarithms -/

/-- A nonnegative `x` with `xⁿ = yᵐ` (`n ≠ 0`) is the real power `y^{m/n}`. -/
theorem eq_rpow_div_of_pow_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = y ^ m) : x = y ^ ((m : ℝ) / n) := by
  rw [div_eq_mul_inv, Real.rpow_mul hy, Real.rpow_natCast, ← h, Real.pow_rpow_inv_natCast hx hn]

/-- `eq_rpow_div_of_pow_eq` with the exponent written as any real `r = m/n`. -/
theorem eq_rpow_of_pow_eq_of_exp {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m n : ℕ} (hn : n ≠ 0)
    (hr : r = (m : ℝ) / n) (h : x ^ n = y ^ m) : x = y ^ r := by
  rw [hr]
  exact eq_rpow_div_of_pow_eq hx hy m n hn h

/-- Two nonnegative reals with equal `n`-th powers (`n ≠ 0`) are equal. -/
theorem eq_of_npow_eq_npow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = y ^ n) : x = y := by
  have h1 := eq_rpow_div_of_pow_eq hx hy n n hn h
  rwa [div_self (Nat.cast_ne_zero.mpr hn), Real.rpow_one] at h1

/-- For nonnegative bases, an inequality between `n`-th powers gives the same inequality between
the bases. -/
theorem lt_of_npow_lt_npow {x y : ℝ} (hy : 0 ≤ y) {n : ℕ} (h : x ^ n < y ^ n) : x < y := by
  by_contra hxy
  push_neg at hxy
  have h1 := Real.rpow_le_rpow hy hxy (Nat.cast_nonneg n)
  rw [Real.rpow_natCast, Real.rpow_natCast] at h1
  linarith

/-- Strict monotonicity of `t ↦ tⁿ` on `[0, ∞)` for `n ≠ 0`. -/
theorem npow_lt_npow_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {n : ℕ} (hn : n ≠ 0) :
    x ^ n < y ^ n := by
  have h := Real.rpow_lt_rpow hx hxy (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  rwa [Real.rpow_natCast, Real.rpow_natCast] at h

/-- A positive real equals `1` exactly when its logarithm vanishes. -/
theorem eq_one_iff_log_eq_zero_of_pos {a : ℝ} (ha : 0 < a) : a = 1 ↔ Real.log a = 0 := by
  constructor
  · rintro rfl
    exact Real.log_one
  · intro h
    rw [← Real.exp_log ha, h, Real.exp_zero]

/-- `a/b ≤ c` from `a ≤ cb` for `b > 0`. -/
theorem div_le_of_le_mul_of_pos_den {a b c : ℝ} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hb' := hb.ne'
  have h1 := mul_le_mul_of_nonneg_right h (inv_nonneg.2 hb.le)
  have e : c * b * b⁻¹ = c := by field_simp_ring
  rw [div_eq_mul_inv]
  linarith

/-! ### Probability density functions, Eqs. (11.1.1)–(11.1.9) -/

/-- Eq. (11.1.5): for a probability density `P` (`∫P du = 1`, Eq. (11.1.1)) with mean
`ū = ∫u P du`, Eq. (11.1.2), the fluctuation `u′ = u − ū` has zero mean, `∫(u − ū)P du = 0`. -/
theorem pdf_mean_fluct_zero {P : ℝ → ℝ} (h0 : Integrable P)
    (h1 : Integrable fun u => u * P u) (hP : ∫ u, P u = 1) :
    ∫ u, (u - ∫ w, w * P w) * P u = 0 := by
  have e : (fun u => (u - ∫ w, w * P w) * P u) =
      fun u => u * P u - (∫ w, w * P w) * P u := by
    funext u
    ring
  rw [e, integral_sub h1 (h0.const_mul _), integral_mul_left, hP]
  ring

/-- Eq. (11.1.6): the variance is the second moment less the square of the mean,
`∫(u − ū)²P du = ∫u²P du − ū²`. -/
theorem pdf_variance {P : ℝ → ℝ} (h0 : Integrable P) (h1 : Integrable fun u => u * P u)
    (h2 : Integrable fun u => u ^ 2 * P u) (hP : ∫ u, P u = 1) :
    ∫ u, (u - ∫ w, w * P w) ^ 2 * P u = (∫ u, u ^ 2 * P u) - (∫ u, u * P u) ^ 2 := by
  have i1 : Integrable fun u => u ^ 2 * P u - (2 * ∫ w, w * P w) * (u * P u) :=
    h2.sub (h1.const_mul _)
  have e : (fun u => (u - ∫ w, w * P w) ^ 2 * P u) =
      fun u => (u ^ 2 * P u - (2 * ∫ w, w * P w) * (u * P u)) + (∫ w, w * P w) ^ 2 * P u := by
    funext u
    ring
  rw [e, integral_add i1 (h0.const_mul _), integral_sub h2 (h1.const_mul _), integral_mul_left,
    integral_mul_left, hP]
  ring

/-- Eq. (11.1.9) and the remark after it: if the joint pdf factors, `P(u, v) = P₁(u)P₂(v)`, then
`u` and `v` are uncorrelated, `∬ (u − ū)(v − v̄) P₁(u) P₂(v) du dv = 0`. -/
theorem independent_uncorrelated {P Q : ℝ → ℝ} (h0 : Integrable P)
    (h1 : Integrable fun u => u * P u) (hP : ∫ u, P u = 1) :
    ∫ z : ℝ × ℝ, ((z.1 - ∫ u, u * P u) * P z.1) * ((z.2 - ∫ v, v * Q v) * Q z.2)
        ∂((volume : Measure ℝ).prod volume) = 0 := by
  rw [integral_prod_mul (μ := volume) (ν := volume) (fun u => (u - ∫ u, u * P u) * P u) (fun v => (v - ∫ v, v * Q v) * Q v),
    pdf_mean_fluct_zero h0 h1 hP, zero_mul]

/-! ### Reynolds and Favre averaging, Eqs. (11.1.5)–(11.1.15)

Averages are taken with an abstract linear operator `M` on the random variables `Ω → ℝ` that
preserves constants (`M 1 = 1`); ensemble averages are examples. -/

section Averaging

variable {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ)

/-- A linear average with `M 1 = 1` returns each constant unchanged. -/
theorem mean_const (hM : M 1 = 1) (c : ℝ) : M (fun _ => c) = c := by
  have h : (fun _ : Ω => c) = c • (1 : Ω → ℝ) := by
    funext ω
    simp
  rw [h, _root_.map_smul, hM, smul_eq_mul, mul_one]

/-- Eq. (11.1.5): the Reynolds fluctuation `u′ = u − ū` has zero mean. -/
theorem mean_fluct_zero (hM : M 1 = 1) (u : Ω → ℝ) : M (fun ω => u ω - M u) = 0 := by
  have e : (fun ω => u ω - M u) = u - (fun _ => M u) := by
    funext ω
    simp
  rw [e, map_sub, mean_const M hM, sub_self]

/-- Eq. (11.1.6): `(u′²)‾ = (u²)‾ − ū²`. -/
theorem variance_identity (hM : M 1 = 1) (u : Ω → ℝ) :
    M (fun ω => (u ω - M u) ^ 2) = M (fun ω => u ω ^ 2) - M u ^ 2 := by
  have e : (fun ω => (u ω - M u) ^ 2) =
      (fun ω => u ω ^ 2) - (2 * M u) • u + (fun _ => M u ^ 2) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  simp only [map_add, map_sub, _root_.map_smul, smul_eq_mul, mean_const M hM]
  ring

/-- The covariance `(u′v′)‾ = (uv)‾ − ū v̄`. -/
theorem covariance_identity (hM : M 1 = 1) (u v : Ω → ℝ) :
    M (fun ω => (u ω - M u) * (v ω - M v)) = M (fun ω => u ω * v ω) - M u * M v := by
  have e : (fun ω => (u ω - M u) * (v ω - M v)) =
      (fun ω => u ω * v ω) - M v • u - M u • v + (fun _ => M u * M v) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  simp only [map_add, map_sub, _root_.map_smul, smul_eq_mul, mean_const M hM]
  ring

/-- Eq. (11.1.9): statistically independent variables, `(uv)‾ = ū v̄`, are uncorrelated,
`(u′v′)‾ = 0`. -/
theorem uncorrelated_of_independent (hM : M 1 = 1) {u v : Ω → ℝ}
    (h : M (fun ω => u ω * v ω) = M u * M v) : M (fun ω => (u ω - M u) * (v ω - M v)) = 0 := by
  rw [covariance_identity M hM, h, sub_self]

/-- A variable with values in `[0, 1]` has variance at most `ū(1 − ū)` under a positive average.
This is why the beta-pdf parameter of Eq. (11.4.10) is nonnegative. -/
theorem variance_le_mean_mul (hM : M 1 = 1) (hpos : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ M f)
    {Z : Ω → ℝ} (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) :
    M (fun ω => (Z ω - M Z) ^ 2) ≤ M Z * (1 - M Z) := by
  rw [variance_identity M hM]
  have h : 0 ≤ M (fun ω => Z ω - Z ω ^ 2) :=
    hpos _ fun ω => by nlinarith [mul_nonneg (h0 ω) (sub_nonneg.2 (h1 ω))]
  have e : (fun ω => Z ω - Z ω ^ 2) = Z - (fun ω => Z ω ^ 2) := by
    funext ω
    simp
  rw [e, map_sub] at h
  have e2 : M Z * (1 - M Z) = M Z - M Z ^ 2 := by ring
  rw [e2]
  linarith

/-- Eqs. (11.1.10)–(11.1.12): with the Favre average `ũ = (ρu)‾/ρ̄`, the Favre fluctuation
`u″ = u − ũ` satisfies `(ρu″)‾ = 0`. -/
theorem favre_fluct_zero (ρ u : Ω → ℝ) (hρ : M ρ ≠ 0) :
    M (fun ω => ρ ω * (u ω - M (fun ω => ρ ω * u ω) / M ρ)) = 0 := by
  have e : (fun ω => ρ ω * (u ω - M (fun ω => ρ ω * u ω) / M ρ)) =
      (fun ω => ρ ω * u ω) - (M (fun ω => ρ ω * u ω) / M ρ) • ρ := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_sub, _root_.map_smul, smul_eq_mul]
  linear_combination (-M (fun ω => ρ ω * u ω)) * mul_inv_cancel₀ hρ

/-- Eq. (11.1.14): Reynolds averaging of the convective flux, with `ρ = ρ̄ + ρ′`, `u = ū + u′`,
and `v = v̄ + v′`:
`(ρuv)‾ = ρ̄ ū v̄ + ρ̄ (u′v′)‾ + ū (ρ′v′)‾ + v̄ (ρ′u′)‾ + (ρ′u′v′)‾`. -/
theorem reynolds_decomposition (hM : M 1 = 1) (ρ u v : Ω → ℝ) :
    M (fun ω => ρ ω * u ω * v ω) =
      M ρ * M u * M v + M ρ * M (fun ω => (u ω - M u) * (v ω - M v))
        + M u * M (fun ω => (ρ ω - M ρ) * (v ω - M v))
        + M v * M (fun ω => (ρ ω - M ρ) * (u ω - M u))
        + M (fun ω => (ρ ω - M ρ) * (u ω - M u) * (v ω - M v)) := by
  have hu := mean_fluct_zero M hM u
  have hv := mean_fluct_zero M hM v
  have hρ := mean_fluct_zero M hM ρ
  have e : (fun ω => ρ ω * u ω * v ω) =
      (fun _ => M ρ * M u * M v) + (M ρ * M u) • (fun ω => v ω - M v)
        + (M ρ * M v) • (fun ω => u ω - M u) + (M u * M v) • (fun ω => ρ ω - M ρ)
        + M ρ • (fun ω => (u ω - M u) * (v ω - M v))
        + M u • (fun ω => (ρ ω - M ρ) * (v ω - M v))
        + M v • (fun ω => (ρ ω - M ρ) * (u ω - M u))
        + (fun ω => (ρ ω - M ρ) * (u ω - M u) * (v ω - M v)) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  simp only [map_add, _root_.map_smul, smul_eq_mul, mean_const M hM, hu, hv, hρ]
  ring

/-- Eq. (11.1.15): Favre averaging of the convective flux, `(ρuv)‾ = ρ̄ ũ ṽ + (ρu″v″)‾`. The three
density-fluctuation terms of (11.1.14) are absorbed. -/
theorem favre_decomposition (ρ u v : Ω → ℝ) (hρ : M ρ ≠ 0) :
    M (fun ω => ρ ω * u ω * v ω) =
      M ρ * (M (fun ω => ρ ω * u ω) / M ρ) * (M (fun ω => ρ ω * v ω) / M ρ)
        + M (fun ω => ρ ω * (u ω - M (fun ω => ρ ω * u ω) / M ρ)
            * (v ω - M (fun ω => ρ ω * v ω) / M ρ)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = M (fun ω => ρ ω * u ω) / M ρ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = M (fun ω => ρ ω * v ω) / M ρ := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hua : M (fun ω => ρ ω * u ω) = a * M ρ := by
    rw [ha]
    linear_combination (-M (fun ω => ρ ω * u ω)) * mul_inv_cancel₀ hρ
  have hvb : M (fun ω => ρ ω * v ω) = b * M ρ := by
    rw [hb]
    linear_combination (-M (fun ω => ρ ω * v ω)) * mul_inv_cancel₀ hρ
  have e : (fun ω => ρ ω * (u ω - a) * (v ω - b)) =
      (fun ω => ρ ω * u ω * v ω) - b • (fun ω => ρ ω * u ω) - a • (fun ω => ρ ω * v ω)
        + (a * b) • ρ := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  simp only [map_add, map_sub, _root_.map_smul, smul_eq_mul]
  rw [hua, hvb]
  ring

/-- Linearity in the form used for the Arrhenius expansion: the mean of a quadratic in a
zero-mean fluctuation `T′` is `k₀ + k₂ (T′²)‾`. -/
theorem mean_quadratic (hM : M 1 = 1) (k0 k1 k2 : ℝ) (Tp : Ω → ℝ) (hTp : M Tp = 0) :
    M (fun ω => k0 + k1 * Tp ω + k2 * Tp ω ^ 2) = k0 + k2 * M (fun ω => Tp ω ^ 2) := by
  have e : (fun ω => k0 + k1 * Tp ω + k2 * Tp ω ^ 2) =
      (fun _ => k0) + k1 • Tp + k2 • (fun ω => Tp ω ^ 2) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  simp only [map_add, _root_.map_smul, smul_eq_mul, mean_const M hM, hTp]
  ring

end Averaging

/-! ### Turbulence scales, Eqs. (11.1.19)–(11.1.27) -/

/-- Eq. (11.1.23): with `ε = u′³/ℓ₀` (11.1.20), `ℓ_K⁴ = ν³/ε` (11.1.22), and `Re₀ = u′ℓ₀/ν`
(11.1.19), `(ℓ₀/ℓ_K)⁴ = Re₀³`, that is, `ℓ₀/ℓ_K = Re₀^{3/4}`. -/
theorem kolmogorov_length_ratio {ν u0 l0 ε lK Re : ℝ} (hν : 0 < ν) (hu : 0 < u0) (hl : 0 < l0)
    (hlK : 0 < lK) (hε : ε = u0 ^ 3 / l0) (hK : lK ^ 4 = ν ^ 3 / ε) (hRe : Re = u0 * l0 / ν) :
    (l0 / lK) ^ 4 = Re ^ 3 ∧ l0 / lK = Re ^ ((3 : ℝ) / 4) := by
  have hν' := hν.ne'
  have hu' := hu.ne'
  have hl' := hl.ne'
  have h4 : (l0 / lK) ^ 4 = Re ^ 3 := by
    rw [div_pow, hK, hRe, hε]
    field_simp_ring
  refine ⟨h4, ?_⟩
  exact eq_rpow_of_pow_eq_of_exp (by positivity) (by rw [hRe]; positivity) (m := 3) (n := 4)
    (by norm_num) (by norm_num) h4

/-- Eq. (11.1.24): with `τ₀ = ℓ₀/u′` (11.1.21) and `τ_K² = ν/ε` (11.1.22),
`(τ₀/τ_K)² = Re₀`, that is, `τ₀/τ_K = Re₀^{1/2}`. -/
theorem kolmogorov_time_ratio {ν u0 l0 ε τ0 τK Re : ℝ} (hν : 0 < ν) (hu : 0 < u0) (hl : 0 < l0)
    (hτK : 0 < τK) (hε : ε = u0 ^ 3 / l0) (hτ0 : τ0 = l0 / u0) (hK : τK ^ 2 = ν / ε)
    (hRe : Re = u0 * l0 / ν) : (τ0 / τK) ^ 2 = Re ∧ τ0 / τK = Re ^ ((1 : ℝ) / 2) := by
  have hν' := hν.ne'
  have hu' := hu.ne'
  have hl' := hl.ne'
  have h2 : (τ0 / τK) ^ 2 = Re := by
    rw [div_pow, hK, hRe, hε, hτ0]
    field_simp_ring
  refine ⟨h2, ?_⟩
  exact eq_rpow_of_pow_eq_of_exp (by rw [hτ0]; positivity) (by rw [hRe]; positivity) (m := 1)
    (n := 2) (by norm_num) (by norm_num) (by rw [pow_one]; exact h2)

/-- Eq. (11.1.25): the cascade rate is the same at the integral and Kolmogorov scales,
`ε = u′³/ℓ₀ = u′²/τ₀ = u_K³/ℓ_K = u_K²/τ_K`; moreover `u_K = ℓ_K/τ_K` and the Kolmogorov
Reynolds number `u_Kℓ_K/ν` is unity. Here `τ_K² = ν/ε`, `ℓ_K⁴ = ν³/ε`, and `u_K⁴ = νε`
(11.1.22). -/
theorem kolmogorov_cascade {ν u0 l0 ε τ0 τK lK uK : ℝ} (hν : 0 < ν) (hu : 0 < u0) (hl : 0 < l0)
    (hτK : 0 < τK) (hlK : 0 < lK) (huK : 0 < uK) (hε : ε = u0 ^ 3 / l0) (hτ0 : τ0 = l0 / u0)
    (hτ : τK ^ 2 = ν / ε) (hlen : lK ^ 4 = ν ^ 3 / ε) (hvel : uK ^ 4 = ν * ε) :
    ε = u0 ^ 2 / τ0 ∧ ε = uK ^ 3 / lK ∧ ε = uK ^ 2 / τK ∧ uK = lK / τK ∧ uK * lK / ν = 1 := by
  have hν' := hν.ne'
  have hu' := hu.ne'
  have hl' := hl.ne'
  have hεp : 0 < ε := by rw [hε]; positivity
  have hε' := hεp.ne'
  have hτ' := hτK.ne'
  have hlK' := hlK.ne'
  refine ⟨by rw [hε, hτ0]; field_simp_ring, ?_, ?_, ?_, ?_⟩
  · refine (eq_of_npow_eq_npow (by positivity) (by positivity) (n := 4) (by norm_num) ?_)
    have e : (uK ^ 3 / lK) ^ 4 = (uK ^ 4) ^ 3 / lK ^ 4 := by ring
    rw [e, hvel, hlen]
    field_simp_ring
  · refine (eq_of_npow_eq_npow (by positivity) (by positivity) (n := 2) (by norm_num) ?_)
    have e : (uK ^ 2 / τK) ^ 2 = uK ^ 4 / τK ^ 2 := by ring
    rw [e, hvel, hτ]
    field_simp_ring
  · refine (eq_of_npow_eq_npow huK.le (by positivity) (n := 4) (by norm_num) ?_)
    have e : (lK / τK) ^ 4 = lK ^ 4 / (τK ^ 2) ^ 2 := by ring
    rw [e, hvel, hlen, hτ]
    field_simp_ring
  · have h4 : (uK * lK / ν) ^ 4 = 1 ^ 4 := by
      have e : (uK * lK / ν) ^ 4 = uK ^ 4 * lK ^ 4 / ν ^ 4 := by ring
      rw [e, hvel, hlen]
      field_simp_ring
    exact eq_of_npow_eq_npow (by positivity) zero_le_one (n := 4) (by norm_num) h4

/-- Eq. (11.1.26), the "−5/3 law" of the inertial subrange: an eddy of size `ℓ` and velocity `u`
with `ε = u³/ℓ` (11.1.25) and wavenumber `K = 1/ℓ` has `E(K) ∼ k/K = u²ℓ`, with
`(k/K)³ = ε²/K⁵`, that is, `k/K = ε^{2/3}/K^{5/3}`. -/
theorem inertial_spectrum {u l ε K : ℝ} (hu : 0 < u) (hl : 0 < l) (hε : ε = u ^ 3 / l)
    (hK : K = 1 / l) :
    (u ^ 2 / K) ^ 3 = ε ^ 2 / K ^ 5 ∧ u ^ 2 / K = ε ^ ((2 : ℝ) / 3) / K ^ ((5 : ℝ) / 3) := by
  have hKp : 0 < K := by rw [hK]; positivity
  have hεp : 0 < ε := by rw [hε]; positivity
  have h3 : (u ^ 2 / K) ^ 3 = ε ^ 2 / K ^ 5 := by
    have hl' := hl.ne'
    rw [hε, hK]
    field_simp_ring
  refine ⟨h3, ?_⟩
  have h1 := eq_rpow_of_pow_eq_of_exp (x := u ^ 2 / K) (y := ε ^ 2 / K ^ 5) (by positivity)
    (by positivity) (m := 1) (n := 3) (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
    (by rw [pow_one]; exact h3)
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := by positivity
  have hK5 : (0 : ℝ) ≤ K ^ 5 := by positivity
  rw [h1, Real.div_rpow hε2 hK5, ← Real.rpow_natCast ε 2, ← Real.rpow_natCast K 5,
    ← Real.rpow_mul hεp.le, ← Real.rpow_mul hKp.le]
  norm_num

/-- Eq. (11.1.27): the Taylor scale `λ = u′τ_K = ℓ₀ τ_K/τ₀` satisfies `λ² Re₀ = ℓ₀²` (so
`λ = ℓ₀ Re₀^{−1/2}`) and `λ⁴ = Re₀ ℓ_K⁴`; hence `ℓ_K < λ < ℓ₀` when `Re₀ > 1`. -/
theorem taylor_scale {ν u0 l0 ε τ0 τK lK Re lam : ℝ} (hν : 0 < ν) (hu : 0 < u0) (hl : 0 < l0)
    (hτK : 0 < τK) (hlK : 0 < lK) (hε : ε = u0 ^ 3 / l0) (hτ0 : τ0 = l0 / u0)
    (hτ : τK ^ 2 = ν / ε) (hlen : lK ^ 4 = ν ^ 3 / ε) (hRe : Re = u0 * l0 / ν)
    (hlam : lam = u0 * τK) :
    lam = l0 * τK / τ0 ∧ lam ^ 2 * Re = l0 ^ 2 ∧ lam ^ 4 = Re * lK ^ 4 ∧
      (1 < Re → lK < lam ∧ lam < l0) := by
  have hν' := hν.ne'
  have hu' := hu.ne'
  have hl' := hl.ne'
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have h2 : lam ^ 2 * Re = l0 ^ 2 := by
    have e : lam ^ 2 * Re = u0 ^ 2 * τK ^ 2 * Re := by rw [hlam]; ring
    rw [e, hτ, hRe, hε]
    field_simp_ring
  have h4 : lam ^ 4 = Re * lK ^ 4 := by
    have e : lam ^ 4 = u0 ^ 4 * (τK ^ 2) ^ 2 := by rw [hlam]; ring
    rw [e, hτ, hRe, hlen, hε]
    field_simp_ring
  refine ⟨by rw [hlam, hτ0]; field_simp_ring, h2, h4, fun h1 => ⟨?_, ?_⟩⟩
  · apply lt_of_npow_lt_npow hlam0.le (n := 4)
    rw [h4]
    have : 0 < lK ^ 4 := by positivity
    nlinarith
  · apply lt_of_npow_lt_npow hl.le (n := 2)
    rw [← h2]
    have : 0 < lam ^ 2 := by positivity
    nlinarith

/-! ### Direct numerical simulation, Section 11.2.1 -/

/-- Section 11.2.1: resolving down to the Kolmogorov scale in `D` dimensions needs
`N = (ℓ₀/ℓ_K)^D = Re₀^{3D/4}` grid points and `M = τ₀/τ_K = Re₀^{1/2}` time steps, so
`NM = Re₀^{3D/4 + 1/2}`. -/
theorem dns_cost {Re : ℝ} (hRe : 0 < Re) (D : ℝ) :
    (Re ^ ((3 : ℝ) / 4)) ^ D * Re ^ ((1 : ℝ) / 2) = Re ^ (3 * D / 4 + 1 / 2) := by
  rw [← Real.rpow_mul hRe.le, ← Real.rpow_add hRe]
  congr 1
  ring

/-- Section 11.2.1: for `D = 3`, `NM = Re₀^{11/4}`. -/
theorem dns_cost_three_dim {Re : ℝ} (hRe : 0 < Re) :
    (Re ^ ((3 : ℝ) / 4)) ^ (3 : ℝ) * Re ^ ((1 : ℝ) / 2) = Re ^ ((11 : ℝ) / 4) := by
  rw [dns_cost hRe]
  norm_num

/-- Section 11.2.1: at `Re₀ = 10⁴`, `NM = Re₀^{11/4} = 10¹¹`. -/
theorem dns_cost_example : ((10 : ℝ) ^ (4 : ℕ)) ^ ((11 : ℝ) / 4) = (10 : ℝ) ^ (11 : ℕ) := by
  rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    ← Real.rpow_natCast (10 : ℝ) 11]
  congr 1
  norm_num

/-- Section 11.2.1, reacting flows: with `ℓ₀/ℓ_L = Re₀^{3/4} Ka_L^{−1/2}` and
`τ₀/τ_L = Re₀^{1/2} Ka_L^{−1}`, `NM = Re₀^{3D/4 + 1/2} Ka_L^{−D/2 − 1}`
(`Re₀^{11/4} Ka_L^{−5/2}` for `D = 3`). -/
theorem dns_cost_reacting {Re Ka : ℝ} (hRe : 0 < Re) (hKa : 0 < Ka) (D : ℝ) :
    (Re ^ ((3 : ℝ) / 4) * Ka ^ (-(1 : ℝ) / 2)) ^ D * (Re ^ ((1 : ℝ) / 2) * Ka ^ (-(1 : ℝ))) =
      Re ^ (3 * D / 4 + 1 / 2) * Ka ^ (-D / 2 - 1) := by
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ Re ^ ((3 : ℝ) / 4))
      (by positivity : (0 : ℝ) ≤ Ka ^ (-(1 : ℝ) / 2)),
    ← Real.rpow_mul hRe.le, ← Real.rpow_mul hKa.le, mul_mul_mul_comm, ← Real.rpow_add hRe,
    ← Real.rpow_add hKa]
  congr 2 <;> ring

/-! ### Closure models and filtering, Eqs. (11.2.12)–(11.2.37) -/

/-- Eqs. (11.2.12)–(11.2.13): both sides of the Boussinesq closure
`−(ρ̄(u″ᵢu″ⱼ)~ − ⅔ρ̄k̃δᵢⱼ) = μ_T(∂ũᵢ/∂xⱼ + ∂ũⱼ/∂xᵢ) − ⅔μ_T(∂ũₐ/∂xₐ)δᵢⱼ` have zero trace when
`k̃ = ½ Σₐ (u″ₐu″ₐ)~`. Here `R i j = (u″ᵢu″ⱼ)~` and `G i j = ∂ũᵢ/∂xⱼ`. -/
theorem boussinesq_trace (R G : Fin 3 → Fin 3 → ℝ) (ρ μT : ℝ) :
    (∑ i, -(ρ * R i i - 2 / 3 * ρ * (1 / 2 * ∑ a, R a a))) = 0 ∧
      (∑ i, (μT * (G i i + G i i) - 2 / 3 * μT * ∑ a, G a a)) = 0 := by
  constructor <;> simp only [Fin.sum_univ_three] <;> ring

/-- Eq. (11.2.13): without the isotropic term `⅔ρ̄k̃δᵢⱼ`, the trace of the gradient model would force
`k̃ = ½ Σᵢ (u″ᵢu″ᵢ)~ = 0`. -/
theorem boussinesq_needs_isotropic (R G : Fin 3 → Fin 3 → ℝ) {ρ μT : ℝ} (hρ : ρ ≠ 0)
    (h : ∀ i, -(ρ * R i i) = μT * (G i i + G i i) - 2 / 3 * μT * ∑ a, G a a) :
    1 / 2 * ∑ a, R a a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  have hs : ρ * (R 0 0 + R 1 1 + R 2 2) = 0 := by linear_combination -h0 - h1 - h2
  rcases mul_eq_zero.mp hs with h' | h'
  · exact absurd h' hρ
  · rw [h']
    ring

/-- Eqs. (11.2.14)–(11.2.16), the mixing-length model: `u* = ℓ_m|∂ũ/∂y|` and `ℓ* = ℓ_m` give
`ν_T = u*ℓ* = ℓ_m²|∂ũ/∂y|`. -/
theorem mixing_length_viscosity (lm g : ℝ) : lm * |g| * lm = lm ^ 2 * |g| := by ring

/-- Eqs. (11.2.14), (11.2.17), and (11.2.19): with `u* = k̃^{1/2}` and `ℓ* = k̃^{3/2}/ε̃`, the
turbulent viscosity `ν_T ∼ u*ℓ*` is `k̃²/ε̃`. -/
theorem k_epsilon_viscosity {k ε us ls : ℝ} (hε : ε ≠ 0) (hus : us ^ 2 = k)
    (hls : ls = us ^ 3 / ε) : us * ls = k ^ 2 / ε := by
  rw [hls, ← hus]
  field_simp_ring

/-- Eqs. (11.2.29)–(11.2.30): the Gaussian filter
`G(x − r) = (6/π)^{1/2} Δ⁻¹ exp(−6(x − r)²/Δ²)` is normalized, `∫ G dr = 1`. -/
theorem gaussian_filter_normalized {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    ∫ r : ℝ, Real.sqrt 6 / (Real.sqrt π * Δ) * exp (-6 * (x - r) ^ 2 / Δ ^ 2) = 1 := by
  have hΔ' := hΔ.ne'
  have hπ := Real.pi_pos
  have hπ' := hπ.ne'
  have h : ∀ r : ℝ, -6 * (x - r) ^ 2 / Δ ^ 2 = -(6 / Δ ^ 2) * (r - x) ^ 2 := fun r => by ring
  simp_rw [h]
  rw [integral_sub_right_eq_self (μ := volume) (fun s : ℝ =>
      Real.sqrt 6 / (Real.sqrt π * Δ) * exp (-(6 / Δ ^ 2) * s ^ 2)) x,
    integral_mul_left, integral_gaussian]
  have hq : 0 ≤ π / (6 / Δ ^ 2) := by positivity
  refine eq_of_sq_eq_sq_of_nonneg (by positivity) zero_le_one ?_
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hπ.le,
    Real.sq_sqrt hq]
  field_simp_ring

/-- Eq. (11.2.34): the deviatoric part `τᵢⱼ − ⅓δᵢⱼτₖₖ` modeled by the Smagorinsky closure is
trace-free. -/
theorem smagorinsky_trace (τ : Fin 3 → Fin 3 → ℝ) :
    ∑ i, (τ i i - 1 / 3 * ∑ k, τ k k) = 0 := by
  simp only [Fin.sum_univ_three]
  ring

/-- Eq. (11.2.37), the Germano identity: for any linear test filter `F` (the book's `ˆ`), the
resolved stress `F(ũᵢũⱼ) − F(ũᵢ)F(ũⱼ)` equals `T − F(τ)`, with the subgrid stress
`τ = (uᵢuⱼ)~ − ũᵢũⱼ` (11.2.33) and the test-level stress `T = F((uᵢuⱼ)~) − F(ũᵢ)F(ũⱼ)` (11.2.36).
The density factor is taken as unity. -/
theorem germano_identity {X : Type*} (F : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (uu ui uj : X → ℝ) :
    F (ui * uj) - F ui * F uj = (F uu - F ui * F uj) - F (uu - ui * uj) := by
  rw [map_sub]
  ring

/-! ### The averaged Arrhenius factor, Eqs. (11.2.40)–(11.2.41) -/

/-- The Arrhenius factor `k(T) = B e^{−T_a/T}` has derivative `k(T) T_a/T²`. -/
theorem hasDerivAt_arrhenius (B Ta : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => B * exp (-Ta / T)) (B * exp (-Ta / T) * (Ta / T ^ 2)) T := by
  have h1 : HasDerivAt (fun T => -Ta / T) (Ta / T ^ 2) T := by
    have h := (hasDerivAt_inv hT).const_mul (-Ta)
    have e : (fun T => -Ta / T) = fun y => -Ta * y⁻¹ := by
      funext y
      ring
    rw [e]
    exact h.congr_deriv (by ring)
  exact (h1.exp.const_mul B).congr_deriv (by ring)

/-- The second derivative of the Arrhenius factor:
`k″(T) = k(T)(T_a²/T⁴ − 2T_a/T³)`. -/
theorem hasDerivAt_arrhenius_deriv (B Ta : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => B * exp (-Ta / T) * (Ta / T ^ 2))
      (B * exp (-Ta / T) * (Ta ^ 2 / T ^ 4 - 2 * Ta / T ^ 3)) T := by
  have h1 := hasDerivAt_arrhenius B Ta hT
  have hu2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * T) T := by simpa using hasDerivAt_pow 2 T
  have h2 : HasDerivAt (fun T => Ta / T ^ 2) (-2 * Ta / T ^ 3) T :=
    ((hasDerivAt_const T Ta).div hu2 (pow_ne_zero 2 hT)).congr_deriv (by field_simp_ring)
  refine (h1.mul h2).congr_deriv ?_
  field_simp_ring

/-- Eq. (11.2.40), averaged: for `T = T̄ + T′` with `(T′)‾ = 0`, the mean of the second-order
Taylor expansion of `k(T)` about `T̄` (coefficients from `hasDerivAt_arrhenius` and
`hasDerivAt_arrhenius_deriv`) is `k(T̄)[1 + ½((T_a/T̄)² − 2T_a/T̄)(T′T′)‾/T̄²]`. The first-order term
averages out; for `T_a ≫ T̄` the bracket reduces to the book's `1 + ½(T_a/T̄)²(T′T′)‾/T̄²`. -/
theorem arrhenius_mean_expansion {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ) (hM : M 1 = 1)
    (B Ta Tm : ℝ) (Tp : Ω → ℝ) (hTp : M Tp = 0) :
    M (fun ω => B * exp (-Ta / Tm) + B * exp (-Ta / Tm) * (Ta / Tm ^ 2) * Tp ω
        + 1 / 2 * (B * exp (-Ta / Tm) * (Ta ^ 2 / Tm ^ 4 - 2 * Ta / Tm ^ 3)) * Tp ω ^ 2) =
      B * exp (-Ta / Tm) * (1 + 1 / 2 * ((Ta / Tm) ^ 2 - 2 * (Ta / Tm))
        * (M (fun ω => Tp ω ^ 2) / Tm ^ 2)) := by
  rw [mean_quadratic M hM _ _ _ Tp hTp]
  ring

/-- Eq. (11.2.41): the leading correction `½(T_a/T̄)²(T′T′)‾/T̄²` is half the square of the ratio of
`(T′T′)‾^{1/2}/T̄` to `T̄/T_a`, so it is small exactly when (11.2.41) holds. -/
theorem arrhenius_closure_condition {Ta Tm σ : ℝ} (hTm : Tm ≠ 0) :
    1 / 2 * (Ta / Tm) ^ 2 * (σ ^ 2 / Tm ^ 2) = 1 / 2 * ((σ / Tm) / (Tm / Ta)) ^ 2 := by
  field_simp_ring

/-! ### Regimes of premixed turbulent combustion, Eqs. (11.3.1)–(11.3.6) -/

/-- Eqs. (11.3.1)–(11.3.2): with `ℓ_L = ν/s_L` and `τ_L = ν/s_L²`, `τ_L = ℓ_L/s_L = ℓ_L²/ν` and
`Re₀ = u′ℓ₀/ν = (u′/s_L)(ℓ₀/ℓ_L)`. -/
theorem laminar_flame_scales {ν sL u0 l0 lL τL : ℝ} (hν : 0 < ν) (hs : 0 < sL)
    (hlL : lL = ν / sL) (hτL : τL = ν / sL ^ 2) :
    τL = lL / sL ∧ τL = lL ^ 2 / ν ∧ u0 * l0 / ν = u0 / sL * (l0 / lL) := by
  have hν' := hν.ne'
  have hs' := hs.ne'
  subst hlL hτL
  exact ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-- Eq. (11.3.3): `Ka_L = τ_L/τ_K = (ℓ_L/ℓ_K)² = (u_K/s_L)²`, using `τ_K = ℓ_K²/ν = ν/u_K²`, which
follow from (11.1.22). -/
theorem karlovitz_relations {ν sL ε lL τL lK τK uK : ℝ} (hν : 0 < ν) (hs : 0 < sL) (hε : 0 < ε)
    (hlL : lL = ν / sL) (hτL : τL = ν / sL ^ 2) (hτK0 : 0 < τK) (hlK0 : 0 < lK) (huK0 : 0 < uK)
    (hτK : τK ^ 2 = ν / ε) (hlK : lK ^ 4 = ν ^ 3 / ε) (huK : uK ^ 4 = ν * ε) :
    τL / τK = (lL / lK) ^ 2 ∧ τL / τK = (uK / sL) ^ 2 := by
  have hν' := hν.ne'
  have hs' := hs.ne'
  have hε' := hε.ne'
  have hlK' := hlK0.ne'
  have huK' := huK0.ne'
  have e1 : τK = lK ^ 2 / ν := by
    refine eq_of_sq_eq_sq_of_nonneg hτK0.le ?_ ?_
    · positivity
    · have e : (lK ^ 2 / ν) ^ 2 = lK ^ 4 / ν ^ 2 := by ring
      rw [e, hlK, hτK]
      field_simp_ring
  have e2 : τK = ν / uK ^ 2 := by
    refine eq_of_sq_eq_sq_of_nonneg hτK0.le ?_ ?_
    · positivity
    · have e : (ν / uK ^ 2) ^ 2 = ν ^ 2 / uK ^ 4 := by ring
      rw [e, huK, hτK]
      field_simp_ring
  constructor
  · rw [e1, hτL, hlL]
    field_simp_ring
  · rw [e2, hτL]
    field_simp_ring

/-- Eq. (11.3.4): with `ε = u′³/ℓ₀`, `u_K⁴ = νε`, `Ka_L = (u_K/s_L)²`, and `ℓ_L = ν/s_L`,
`(u′/s_L)³ = Ka_L²(ℓ₀/ℓ_L)`. -/
theorem regime_intensity {ν sL u0 l0 ε lL uK Ka : ℝ} (hν : 0 < ν) (hs : 0 < sL) (hl0 : 0 < l0)
    (hε : ε = u0 ^ 3 / l0) (hlL : lL = ν / sL) (huK : uK ^ 4 = ν * ε) (hKa : Ka = (uK / sL) ^ 2) :
    (u0 / sL) ^ 3 = Ka ^ 2 * (l0 / lL) := by
  have hν' := hν.ne'
  have hs' := hs.ne'
  have hl0' := hl0.ne'
  have e : Ka ^ 2 = uK ^ 4 / sL ^ 4 := by
    rw [hKa]
    ring
  rw [e, huK, hε, hlL]
  field_simp_ring

/-- Eq. (11.3.4) in the book's form `u′/s_L = Ka_L^{2/3}(ℓ₀/ℓ_L)^{1/3}`. -/
theorem regime_intensity_rpow {x y Ka : ℝ} (hx : 0 < x) (hy : 0 < y) (hKa : 0 < Ka)
    (h3 : x ^ 3 = Ka ^ 2 * y) : x = Ka ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) := by
  have h1 := eq_rpow_of_pow_eq_of_exp (x := x) (y := Ka ^ 2 * y) hx.le (by positivity)
    (m := 1) (n := 3) (r := (1 : ℝ) / 3) (by norm_num) (by norm_num) (by rw [pow_one]; exact h3)
  rw [h1, Real.mul_rpow (by positivity : (0 : ℝ) ≤ Ka ^ 2) hy.le, ← Real.rpow_natCast Ka 2,
    ← Real.rpow_mul hKa.le]
  norm_num

/-- The relations after Eq. (11.3.4): with `x = u′/s_L`, `y = ℓ₀/ℓ_L`, `Re₀ = xy` (11.3.2), and
`x³ = Ka_L² y` (11.3.4), `y⁴ Ka_L² = Re₀³` (`ℓ₀/ℓ_L = Re₀^{3/4}Ka_L^{−1/2}`) and
`(y/x)² Ka_L² = Re₀` (`τ₀/τ_L = Re₀^{1/2}Ka_L^{−1}`, since `τ₀/τ_L = y/x`). -/
theorem regime_length_time {x y Re Ka : ℝ} (hx : 0 < x) (hRe : Re = x * y)
    (h3 : x ^ 3 = Ka ^ 2 * y) : y ^ 4 * Ka ^ 2 = Re ^ 3 ∧ (y / x) ^ 2 * Ka ^ 2 = Re := by
  have hx' := hx.ne'
  constructor
  · rw [hRe]
    linear_combination (-(y ^ 3)) * h3
  · have e : (y / x) ^ 2 * Ka ^ 2 = y * (Ka ^ 2 * y) / x ^ 2 := by ring
    rw [e, ← h3, hRe]
    field_simp_ring

/-- Eq. (11.3.5): with `ℓ_R = ℓ_L/Ze`, `Ka_R = (ℓ_R/ℓ_K)² = Ze⁻²Ka_L`. -/
theorem reaction_karlovitz (lL lK Ze : ℝ) : (lL / Ze / lK) ^ 2 = (lL / lK) ^ 2 / Ze ^ 2 := by
  ring

/-- Fig. 11.3.1: in the coordinates `X = ln(ℓ₀/ℓ_L)` and `Y = ln(u′/s_L)`, `ln Re₀ = X + Y` and
`ln Ka_L = (3Y − X)/2`, so the boundaries `Re₀ = 1`, `Ka_L = 1`, and `Ka_R = Ze⁻²Ka_L = 1` are the
lines `Y = −X`, `Y = X/3`, and `Y = X/3 + (4/3) ln Ze` (slopes `−1`, `1/3`, and `1/3`). -/
theorem regime_boundaries {x y Re Ka Ze : ℝ} (hx : 0 < x) (hy : 0 < y) (hKa : 0 < Ka)
    (hZe : 0 < Ze) (hRe : Re = x * y) (h3 : x ^ 3 = Ka ^ 2 * y) :
    Real.log Re = Real.log y + Real.log x ∧
      Real.log Ka = (3 * Real.log x - Real.log y) / 2 ∧
      (Re = 1 ↔ Real.log x = -Real.log y) ∧ (Ka = 1 ↔ Real.log x = Real.log y / 3) ∧
      (Ka / Ze ^ 2 = 1 ↔ Real.log x = Real.log y / 3 + 4 / 3 * Real.log Ze) := by
  have hlogRe : Real.log Re = Real.log y + Real.log x := by
    rw [hRe, Real.log_mul hx.ne' hy.ne']
    ring
  have hlogKa : Real.log Ka = (3 * Real.log x - Real.log y) / 2 := by
    have h := congrArg Real.log h3
    rw [Real.log_pow, Real.log_mul (pow_ne_zero 2 hKa.ne') hy.ne', Real.log_pow] at h
    push_cast at h
    linarith
  have hRe0 : 0 < Re := by rw [hRe]; positivity
  refine ⟨hlogRe, hlogKa, ?_, ?_, ?_⟩
  · rw [eq_one_iff_log_eq_zero_of_pos hRe0, hlogRe]
    constructor <;> intro h <;> linarith
  · rw [eq_one_iff_log_eq_zero_of_pos hKa, hlogKa]
    constructor <;> intro h <;> linarith
  · rw [eq_one_iff_log_eq_zero_of_pos (by positivity : (0 : ℝ) < Ka / Ze ^ 2),
      Real.log_div hKa.ne' (pow_ne_zero 2 hZe.ne'), Real.log_pow, hlogKa]
    push_cast
    constructor <;> intro h <;> linarith

/-- Eq. (11.3.6): the Gibson scale `ℓ_G`, whose turnover velocity is `s_L`, satisfies
`u′³/ℓ₀ = s_L³/ℓ_G` (11.1.25), so `ℓ_G/ℓ₀ = (s_L/u′)³`; in particular `ℓ_G < ℓ₀` exactly when
`s_L < u′`. -/
theorem gibson_scale {u0 l0 sL lG : ℝ} (hu : 0 < u0) (hl : 0 < l0) (hs : 0 < sL) (hlG : 0 < lG)
    (h : u0 ^ 3 / l0 = sL ^ 3 / lG) : lG / l0 = (sL / u0) ^ 3 ∧ (lG < l0 ↔ sL < u0) := by
  have hu' := hu.ne'
  have hl' := hl.ne'
  have hlG' := hlG.ne'
  have h' : u0 ^ 3 * lG = sL ^ 3 * l0 := (div_eq_div_iff hl' hlG').mp h
  have hG : lG = sL ^ 3 * l0 / u0 ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hu')]
    linear_combination h'
  have h1 : lG / l0 = (sL / u0) ^ 3 := by
    rw [hG]
    field_simp_ring
  refine ⟨h1, ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · have h2 : (sL / u0) ^ 3 < 1 ^ 3 := by
      rw [← h1, one_pow, div_lt_one hl]
      exact hlt
    have h3 := lt_of_npow_lt_npow zero_le_one h2
    rwa [div_lt_one hu] at h3
  · have h2 : (sL / u0) ^ 3 < 1 ^ 3 :=
      npow_lt_npow_of_lt (by positivity) ((div_lt_one hu).2 hlt) (by norm_num)
    rw [← h1, one_pow, div_lt_one hl] at h2
    exact h2

/-- Section 11.3.1: the lower boundary `Ka_L = 1` of the reaction-sheet regime is `ℓ_K = ℓ_L`. -/
theorem reaction_sheet_onset {lL lK : ℝ} (hlL : 0 < lL) (hlK : 0 < lK) :
    (lL / lK) ^ 2 = 1 ↔ lK = lL := by
  constructor
  · intro h
    have h1 : lL / lK = 1 :=
      eq_of_npow_eq_npow (by positivity) zero_le_one (n := 2) (by norm_num) (by rw [h, one_pow])
    exact ((div_eq_one_iff_eq hlK.ne').mp h1).symm
  · intro h
    rw [h, div_self hlL.ne', one_pow]

/-- The five regimes of Fig. 11.3.1. -/
inductive PremixedRegime
  | laminar
  | wrinkled
  | corrugated
  | reactionSheet
  | wellStirred
  deriving DecidableEq, Repr

/-- The classification of Section 11.3.1 by `Re₀`, `Ka_L`, `Ka_R`, and `u′/s_L`. The regimes are
open regions; points on a boundary are assigned by the order of the tests. -/
noncomputable def premixedRegime (Re KaL KaR ratio : ℝ) : PremixedRegime :=
  if Re < 1 then .laminar
  else if 1 < KaR then .wellStirred
  else if 1 < KaL then .reactionSheet
  else if ratio < 1 then .wrinkled
  else .corrugated

/-- The laminar-flame regime, `Re₀ < 1`. -/
theorem premixedRegime_laminar {Re KaL KaR ratio : ℝ} (h : Re < 1) :
    premixedRegime Re KaL KaR ratio = .laminar := by
  rw [premixedRegime, if_pos h]

/-- The reaction-sheet regime, `Re₀ > 1`, `Ka_L > 1`, `Ka_R < 1`. -/
theorem premixedRegime_reactionSheet {Re KaL KaR ratio : ℝ} (hRe : 1 ≤ Re) (hKaR : KaR ≤ 1)
    (hKaL : 1 < KaL) : premixedRegime Re KaL KaR ratio = .reactionSheet := by
  rw [premixedRegime, if_neg (not_lt.2 hRe), if_neg (not_lt.2 hKaR), if_pos hKaL]

/-- The corrugated-flamelet regime, `Re₀ > 1`, `Ka_L < 1`, `u′/s_L > 1`. -/
theorem premixedRegime_corrugated {Re KaL KaR ratio : ℝ} (hRe : 1 ≤ Re) (hKaR : KaR ≤ 1)
    (hKaL : KaL ≤ 1) (hr : 1 ≤ ratio) : premixedRegime Re KaL KaR ratio = .corrugated := by
  rw [premixedRegime, if_neg (not_lt.2 hRe), if_neg (not_lt.2 hKaR), if_neg (not_lt.2 hKaL),
    if_neg (not_lt.2 hr)]

/-- The wrinkled-flamelet regime, `Re₀ > 1`, `Ka_L < 1`, `u′/s_L < 1`. -/
theorem premixedRegime_wrinkled {Re KaL KaR ratio : ℝ} (hRe : 1 ≤ Re) (hKaR : KaR ≤ 1)
    (hKaL : KaL ≤ 1) (hr : ratio < 1) : premixedRegime Re KaL KaR ratio = .wrinkled := by
  rw [premixedRegime, if_neg (not_lt.2 hRe), if_neg (not_lt.2 hKaR), if_neg (not_lt.2 hKaL),
    if_pos hr]

/-- The well-stirred-reactor regime, `Re₀ > 1`, `Ka_R > 1`. -/
theorem premixedRegime_wellStirred {Re KaL KaR ratio : ℝ} (hRe : 1 ≤ Re) (hKaR : 1 < KaR) :
    premixedRegime Re KaL KaR ratio = .wellStirred := by
  rw [premixedRegime, if_neg (not_lt.2 hRe), if_pos hKaR]

/-! ### Turbulent burning velocities, Eqs. (11.3.7)–(11.3.26) -/

/-- Eqs. (11.3.7)–(11.3.8), Damköhler's small-scale description: if `s ∝ D^{1/2}` with the same
factor (`s_L = C√D`, `s_T = C√D_T`), then `s_T/s_L = (D_T/D)^{1/2}`. -/
theorem damkohler_small_scale {C D DT sL sT : ℝ} (hC : 0 < C) (hD : 0 < D) (hDT : 0 ≤ DT)
    (hsL : sL = C * Real.sqrt D) (hsT : sT = C * Real.sqrt DT) :
    sT / sL = Real.sqrt (DT / D) := by
  have hC' := hC.ne'
  have hD' := hD.ne'
  refine eq_sqrt_of_sq_eq ?_ ?_
  · rw [hsL, hsT]
    positivity
  · rw [hsL, hsT, div_pow, mul_pow, mul_pow, Real.sq_sqrt hDT, Real.sq_sqrt hD.le]
    field_simp_ring

/-- Eq. (11.3.9): with `D_T ∼ u′ℓ₀` and `D ∼ ν`, `s_T/s_L = Re₀^{1/2}`. -/
theorem damkohler_small_scale_Re {C ν u0 l0 sL sT : ℝ} (hC : 0 < C) (hν : 0 < ν) (hu : 0 ≤ u0)
    (hl : 0 ≤ l0) (hsL : sL = C * Real.sqrt ν) (hsT : sT = C * Real.sqrt (u0 * l0)) :
    sT / sL = Real.sqrt (u0 * l0 / ν) :=
  damkohler_small_scale hC hν (mul_nonneg hu hl) hsL hsT

/-- Eq. (11.3.10): `s_T A = s_L A_T` gives `s_T/s_L = A_T/A`. -/
theorem area_ratio {sT sL A AT : ℝ} (hsL : sL ≠ 0) (hA : A ≠ 0) (h : sT * A = sL * AT) :
    sT / sL = AT / A := by
  rw [div_eq_div_iff hsL hA]
  linear_combination h

/-- Eqs. (11.3.11)–(11.3.13), the vector description: `s_T/s_L = A_T/A = (δx² + δy²)^{1/2}/δx
= (1 + tan²θ)^{1/2} = 1/cos θ`; with `tan θ = u′/s_L` (11.3.12),
`s_T/s_L = (1 + (u′/s_L)²)^{1/2}`. -/
theorem vector_description {dx dy θ u0 sL : ℝ} (hdx : 0 < dx) (hθ : dy / dx = tan θ)
    (hθ1 : -(π / 2) < θ) (hθ2 : θ < π / 2) (htan : tan θ = u0 / sL) :
    Real.sqrt (dx ^ 2 + dy ^ 2) / dx = Real.sqrt (1 + tan θ ^ 2) ∧
      Real.sqrt (1 + tan θ ^ 2) = 1 / cos θ ∧
      Real.sqrt (dx ^ 2 + dy ^ 2) / dx = Real.sqrt (1 + (u0 / sL) ^ 2) := by
  have hdx' := hdx.ne'
  have hc : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  have hc' := hc.ne'
  have h1 : Real.sqrt (dx ^ 2 + dy ^ 2) / dx = Real.sqrt (1 + tan θ ^ 2) := by
    rw [← hθ]
    refine eq_sqrt_of_sq_eq (by positivity) ?_
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ dx ^ 2 + dy ^ 2)]
    field_simp_ring
  have h2 : Real.sqrt (1 + tan θ ^ 2) = 1 / cos θ := by
    symm
    refine eq_sqrt_of_sq_eq (by positivity) ?_
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_sq_add_cos_sq θ
    have e : 1 + (sin θ / cos θ) ^ 2 = (sin θ ^ 2 + cos θ ^ 2) / cos θ ^ 2 := by
      field_simp_ring
    rw [e, hs, div_pow, one_pow]
  exact ⟨h1, h2, by rw [h1, htan]⟩

/-- Eq. (11.3.14), weak turbulence: `1 + x²/2 − x⁴/8 ≤ (1 + x²)^{1/2} ≤ 1 + x²/2`, so
`s_T/s_L = 1 + ½(u′/s_L)² + O((u′/s_L)⁴)`. -/
theorem weak_turbulence_bounds (x : ℝ) :
    1 + x ^ 2 / 2 - x ^ 4 / 8 ≤ Real.sqrt (1 + x ^ 2) ∧ Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 := by
  have hu : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  · by_cases hL : 1 + x ^ 2 / 2 - x ^ 4 / 8 ≤ 0
    · exact le_trans hL (Real.sqrt_nonneg _)
    · push_neg at hL
      have hu8 : x ^ 2 < 8 := by nlinarith
      have h3 : 0 ≤ (x ^ 2) ^ 3 * (8 - x ^ 2) := mul_nonneg (pow_nonneg hu 3) (by linarith)
      have h4 : (1 + x ^ 2 / 2 - x ^ 4 / 8) ^ 2 ≤ 1 + x ^ 2 := by nlinarith
      have h5 := Real.sqrt_le_sqrt h4
      rwa [Real.sqrt_sq hL.le] at h5
  · have h4 : 1 + x ^ 2 ≤ (1 + x ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
    have h5 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + x ^ 2 / 2)] at h5

/-- Eq. (11.3.15), strong turbulence: `x ≤ (1 + x²)^{1/2} ≤ x + 1/(2x)` for `x > 0`. -/
theorem strong_turbulence_bounds {x : ℝ} (hx : 0 < x) :
    x ≤ Real.sqrt (1 + x ^ 2) ∧ Real.sqrt (1 + x ^ 2) ≤ x + 1 / (2 * x) := by
  have hx' := hx.ne'
  constructor
  · have h := Real.sqrt_le_sqrt (by linarith : x ^ 2 ≤ 1 + x ^ 2)
    rwa [Real.sqrt_sq hx.le] at h
  · have e : (x + 1 / (2 * x)) ^ 2 = 1 + x ^ 2 + 1 / (4 * x ^ 2) := by field_simp_ring
    have h0 : 0 ≤ 1 / (4 * x ^ 2) := by positivity
    have h4 : 1 + x ^ 2 ≤ (x + 1 / (2 * x)) ^ 2 := by rw [e]; linarith
    have h := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ x + 1 / (2 * x))] at h

/-- Eqs. (11.3.15)–(11.3.16): `(1 + x²)^{1/2}/x → 1` as `x → ∞`, so `s_T ≈ u′` at high turbulence
intensity. -/
theorem strong_turbulence_limit :
    Tendsto (fun x : ℝ => Real.sqrt (1 + x ^ 2) / x) atTop (𝓝 1) := by
  have hup : Tendsto (fun x : ℝ => 1 + 1 / 2 * x⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := ((tendsto_inv_atTop_zero.pow 2).const_mul (1 / 2 : ℝ)).const_add 1
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (one_le_div hx).mpr (strong_turbulence_bounds hx).1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' := hx.ne'
    have h := mul_le_mul_of_nonneg_right (strong_turbulence_bounds hx).2 (inv_nonneg.2 hx.le)
    have e : (x + 1 / (2 * x)) * x⁻¹ = 1 + 1 / 2 * x⁻¹ ^ 2 := by field_simp_ring
    rw [div_eq_mul_inv]
    linarith

/-- Eqs. (11.3.17)–(11.3.18): if `N γ^D = 1` for a measuring scale `0 < γ < 1`, then
`D = −ln N/ln γ`. -/
theorem fractal_dimension {N γ D : ℝ} (hN : 0 < N) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : N * γ ^ D = 1) : D = -Real.log N / Real.log γ := by
  have hlγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have h1 := congrArg Real.log h
  rw [Real.log_mul hN.ne' (Real.rpow_pos_of_pos hγ0 D).ne', Real.log_rpow hγ0,
    Real.log_one] at h1
  have h2 : D * Real.log γ = -Real.log N := by linarith
  rw [eq_div_iff hlγ.ne]
  exact h2

/-- Section 11.3.2.3: a line, square, and cube of unit side measured with `γ = 1/n` give
`N = n, n², n³` units, and (11.3.18) returns the dimensions `D = 1, 2, 3`. -/
theorem fractal_dimension_regular {n : ℝ} (hn : 1 < n) (k : ℕ) :
    -Real.log (n ^ k) / Real.log (1 / n) = k := by
  have hln : 0 < Real.log n := Real.log_pos hn
  have hln' := hln.ne'
  rw [Real.log_pow, one_div, Real.log_inv]
  field_simp_ring

/-- Eq. (11.3.19): with `N = γ^{−D}`, the area `Nγ²` scales as `γ^{2−D}`. -/
theorem fractal_area {γ D : ℝ} (hγ : 0 < γ) : γ ^ (-D) * γ ^ (2 : ℝ) = γ ^ (2 - D) := by
  rw [← Real.rpow_add hγ]
  congr 1
  ring

/-- Eqs. (11.3.20)–(11.3.21): with `A(γ) = cγ^{2−D}`, inner cutoff `ℓ_K`, and outer cutoff `ℓ₀`,
`s_T/s_L = A_T/A = (ℓ_K/ℓ₀)^{2−D} = (ℓ₀/ℓ_K)^{D−2}`; with `ℓ₀/ℓ_K = Re₀^{3/4}` (11.1.23),
`s_T/s_L = Re₀^{3(D−2)/4}`. -/
theorem fractal_burning_velocity {c lK l0 D Re : ℝ} (hc : 0 < c) (hlK : 0 < lK) (hl0 : 0 < l0)
    (hRe : 0 < Re) (hK : l0 / lK = Re ^ ((3 : ℝ) / 4)) :
    c * lK ^ (2 - D) / (c * l0 ^ (2 - D)) = (l0 / lK) ^ (D - 2) ∧
      (l0 / lK) ^ (D - 2) = Re ^ (3 * (D - 2) / 4) := by
  constructor
  · rw [mul_div_mul_left _ _ hc.ne', Real.div_rpow hl0.le hlK.le,
      show (2 - D) = -(D - 2) by ring, Real.rpow_neg hlK.le, Real.rpow_neg hl0.le, inv_div_inv]
  · rw [hK, ← Real.rpow_mul hRe.le]
    congr 1
    ring

/-- Eq. (11.3.22): with the Gibson scale as inner cutoff, `ℓ_G/ℓ₀ = (s_L/u′)³` (11.3.6) gives
`s_T/s_L = (ℓ₀/ℓ_G)^{D−2} = (u′/s_L)^{3(D−2)}`. -/
theorem fractal_gibson {l0 lG u0 sL D : ℝ} (hu : 0 < u0) (hs : 0 < sL)
    (hG : lG / l0 = (sL / u0) ^ 3) : (l0 / lG) ^ (D - 2) = (u0 / sL) ^ (3 * (D - 2)) := by
  have e : l0 / lG = (u0 / sL) ^ 3 := by
    rw [← inv_div lG l0, hG, ← inv_pow, inv_div]
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ u0 / sL)]
  norm_num

/-- Section 11.3.2.3: for the measured `2.31 ≤ D ≤ 2.36`, the exponent `3(D − 2)` of (11.3.22) lies
in `[0.93, 1.08]`, so that `s_T ≈ u′`. -/
theorem fractal_exponent_range {D : ℝ} (h1 : 231 / 100 ≤ D) (h2 : D ≤ 236 / 100) :
    93 / 100 ≤ 3 * (D - 2) ∧ 3 * (D - 2) ≤ 108 / 100 := by
  constructor <;> linarith

/-- Eqs. (11.3.23)–(11.3.24): a flame area obeying `(1/A) dA/dt = κ_T` grows as
`A(τ) = A(0) e^{κ_T τ}`. -/
theorem area_growth {A : ℝ → ℝ} {κ τ : ℝ} (hτ : 0 ≤ τ)
    (hA : ∀ t ∈ Set.Icc 0 τ, HasDerivAt A (κ * A t) t) : A τ = A 0 * exp (κ * τ) := by
  have h := linear_ode_homog hτ hA
  simpa using h

/-- Eqs. (11.3.25)–(11.3.26): for `S = s_T/s_L > 0` and `U = u′/s_L`, the relation
`S = exp(U²/S²)` is equivalent to `S² ln S² = 2U²`. -/
theorem dynamic_relation {S U : ℝ} (hS : 0 < S) :
    S = exp (U ^ 2 / S ^ 2) ↔ S ^ 2 * Real.log (S ^ 2) = 2 * U ^ 2 := by
  have hS' := hS.ne'
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS'
  rw [Real.log_pow]
  push_cast
  constructor
  · intro h
    have h1 := congrArg Real.log h
    rw [Real.log_exp] at h1
    rw [h1]
    field_simp_ring
  · intro h
    have h1 : Real.log S = U ^ 2 / S ^ 2 := by
      rw [eq_div_iff hS2]
      linear_combination h / 2
    rw [← h1, Real.exp_log hS]

/-- Eq. (11.3.25): identifying `κ_T = u′/ℓ₀` and `τ_T = u′ℓ₀/s_T²` gives `κ_Tτ_T = (u′/s_T)²`, and
`(u′/s_T)² = U²/S²` with `S = s_T/s_L` and `U = u′/s_L`; so `s_T/s_L = A(τ_T)/A(0) = e^{κ_Tτ_T}`
is (11.3.26), `(s_T/s_L)² ln(s_T/s_L)² = 2(u′/s_L)²`. -/
theorem dynamic_burning_velocity {u0 l0 sT sL : ℝ} (hu : 0 < u0) (hl : 0 < l0) (hT : 0 < sT)
    (hL : 0 < sL) :
    u0 / l0 * (u0 * l0 / sT ^ 2) = (u0 / sT) ^ 2 ∧
      (sT / sL = exp (u0 / l0 * (u0 * l0 / sT ^ 2)) ↔
        (sT / sL) ^ 2 * Real.log ((sT / sL) ^ 2) = 2 * (u0 / sL) ^ 2) := by
  have hu' := hu.ne'
  have hl' := hl.ne'
  have hT' := hT.ne'
  have hL' := hL.ne'
  have e : u0 / l0 * (u0 * l0 / sT ^ 2) = (u0 / sL) ^ 2 / (sT / sL) ^ 2 := by field_simp_ring
  refine ⟨by field_simp_ring, ?_⟩
  rw [e]
  exact dynamic_relation (by positivity)

/-- The bending of Eq. (11.3.26): along any family of solutions `S(U) > 1` of
`S² ln S² = 2U²`, the ratio `S/U = (s_T/s_L)/(u′/s_L)` tends to zero as `U → ∞`, in contrast to the
linear growth (11.3.15) of the vector description. -/
theorem dynamic_bending {S : ℝ → ℝ} (hS1 : ∀ U, 0 < U → 1 < S U)
    (hS : ∀ U, 0 < U → S U ^ 2 * Real.log (S U ^ 2) = 2 * U ^ 2) :
    Tendsto (fun U => S U / U) atTop (𝓝 0) := by
  have hsq : Tendsto (fun U => (S U / U) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun U => 3 / 2 * (Real.log U)⁻¹) atTop (𝓝 0) := by
      have h := (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul (3 / 2 : ℝ)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with U using sq_nonneg _
    · filter_upwards [eventually_gt_atTop 1] with U hU
      have hU0 : 0 < U := by linarith
      have hs1 := hS1 U hU0
      have hs0 : 0 < S U := by linarith
      have hs0' := hs0.ne'
      have h := hS U hU0
      rw [Real.log_pow] at h
      push_cast at h
      have hls : 0 < Real.log (S U) := Real.log_pos hs1
      have hls' := hls.ne'
      have hlU : 0 < Real.log U := Real.log_pos hU
      have hlU' := hlU.ne'
      have hle : Real.log (S U) ≤ S U - 1 := Real.log_le_sub_one_of_pos hs0
      have hU2 : U ^ 2 = S U ^ 2 * Real.log (S U) := by linear_combination -h / 2
      have hcube : U ^ 2 < S U ^ 3 := by
        rw [hU2]
        have e : S U ^ 3 = S U ^ 2 * S U := by ring
        rw [e]
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have hlog : 2 * Real.log U < 3 * Real.log (S U) := by
        have h' := Real.log_lt_log (by positivity : (0 : ℝ) < U ^ 2) hcube
        rw [Real.log_pow, Real.log_pow] at h'
        push_cast at h'
        linarith
      have hratio : (S U / U) ^ 2 = (Real.log (S U))⁻¹ := by
        rw [div_pow, hU2]
        field_simp_ring
      rw [hratio]
      have key : 3 / 2 * (Real.log U)⁻¹ - (Real.log (S U))⁻¹ =
          (3 * Real.log (S U) - 2 * Real.log U) / (2 * Real.log U * Real.log (S U)) := by
        field_simp_ring
      have hnn : 0 ≤ (3 * Real.log (S U) - 2 * Real.log U) / (2 * Real.log U * Real.log (S U)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with U hU
  have hs0 : 0 < S U := by linarith [hS1 U hU]
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (div_pos hs0 hU).le

/-! ### The Bray–Moss–Libby model, Eqs. (11.3.27)–(11.3.42)

The progress variable `c` is bimodal (`c = 0` or `1`), the limit `γ → 0` of the pdf (11.3.32);
pointwise this is `c(1 − c) = 0`. Averages are taken with a linear operator `M` as above. -/

section BML

variable {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ)

/-- Eqs. (11.3.28)–(11.3.29): `T/T_u = 1 + q̂c` and `ρ/ρ_u = T_u/T` give `ρ_b = ρ_u/(1 + q̂)` at
`c = 1`, so `q̂ = (1 − α)/α` with `α = ρ_b/ρ_u`. -/
theorem bml_heat_release {ρu ρb q : ℝ} (hρu : 0 < ρu) (hq : 0 < 1 + q)
    (hρb : ρb = ρu / (1 + q)) : q = (1 - ρb / ρu) / (ρb / ρu) := by
  have hρu' := hρu.ne'
  have hq' := hq.ne'
  rw [hρb]
  field_simp_ring

/-- Eq. (11.3.31): averaging `ρ(1 + q̂c) = ρ_u` gives `ρ̄(1 + q̂c̃) = ρ_u`, with
`c̃ = (ρc)‾/ρ̄`. -/
theorem bml_mean_density (hM : M 1 = 1) {ρ c : Ω → ℝ} {ρu q : ℝ}
    (hρ : ∀ ω, ρ ω * (1 + q * c ω) = ρu) (hρ0 : M ρ ≠ 0) :
    M ρ * (1 + q * (M (fun ω => ρ ω * c ω) / M ρ)) = ρu := by
  have h : M (fun ω => ρ ω * (1 + q * c ω)) = ρu := by
    have e : (fun ω => ρ ω * (1 + q * c ω)) = fun _ => ρu := funext hρ
    rw [e, mean_const M hM]
  have e2 : (fun ω => ρ ω * (1 + q * c ω)) = ρ + q • (fun ω => ρ ω * c ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e2, map_add, _root_.map_smul, smul_eq_mul] at h
  have e3 : M ρ * (1 + q * (M (fun ω => ρ ω * c ω) / M ρ)) =
      M ρ + q * M (fun ω => ρ ω * c ω) := by
    linear_combination (q * M (fun ω => ρ ω * c ω)) * mul_inv_cancel₀ hρ0
  rw [e3]
  exact h

/-- Eq. (11.3.34): for a bimodal `c` with `ρ(1 + q̂c) = ρ_u`, the probabilities of the burned and
unburned states, `β = c̄` and `α = (1 − c)‾`, are `β = (1 + q̂)c̃/(1 + q̂c̃)` and
`α = (1 − c̃)/(1 + q̂c̃)`. -/
theorem bml_weights (hM : M 1 = 1) {ρ c : Ω → ℝ} {ρu q : ℝ}
    (hc : ∀ ω, c ω * (1 - c ω) = 0) (hρ : ∀ ω, ρ ω * (1 + q * c ω) = ρu) (hρ0 : M ρ ≠ 0)
    (hq : 1 + q * (M (fun ω => ρ ω * c ω) / M ρ) ≠ 0) :
    M c = (1 + q) * (M (fun ω => ρ ω * c ω) / M ρ) / (1 + q * (M (fun ω => ρ ω * c ω) / M ρ)) ∧
      M (fun ω => 1 - c ω) = (1 - M (fun ω => ρ ω * c ω) / M ρ) /
        (1 + q * (M (fun ω => ρ ω * c ω) / M ρ)) := by
  have hden := bml_mean_density M hM hρ hρ0
  have h1 : (1 + q) * M (fun ω => ρ ω * c ω) = ρu * M c := by
    have e : (1 + q) • (fun ω => ρ ω * c ω) = ρu • c := by
      funext ω
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (c ω) * hρ ω + (q * ρ ω) * hc ω
    have h := congrArg M e
    rwa [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul] at h
  obtain ⟨ct, hct⟩ : ∃ ct, ct = M (fun ω => ρ ω * c ω) / M ρ := ⟨_, rfl⟩
  rw [← hct] at hden hq ⊢
  have hrc : M (fun ω => ρ ω * c ω) = ct * M ρ := by
    rw [hct]
    linear_combination (-M (fun ω => ρ ω * c ω)) * mul_inv_cancel₀ hρ0
  have hMc : M c = (1 + q) * ct / (1 + q * ct) := by
    rw [eq_div_iff hq]
    have h2 : ρu * M c = (1 + q) * (ct * M ρ) := by rw [← hrc, h1]
    have key : M ρ * (M c * (1 + q * ct) - (1 + q) * ct) = 0 := by
      linear_combination (M c) * hden + h2
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hρ0
    · linarith
  refine ⟨hMc, ?_⟩
  have e : (fun ω => 1 - c ω) = (fun _ => (1 : ℝ)) - c := by
    funext ω
    simp
  rw [e, map_sub, mean_const M hM, hMc]
  linear_combination (-1 : ℝ) * mul_inv_cancel₀ hq

/-- Eq. (11.3.35), first relation, corrected: it is the Reynolds mean that equals the burned
probability, `c̄ = β`. The Favre mean is `c̃ = β/(1 + q̂(1 − β))`, which is smaller than `β` when
`q̂ > 0` and `0 < β < 1`; the book's `c̃ = β` holds only without heat release. -/
theorem bml_favre_vs_reynolds {q ct β : ℝ} (hq : 0 < q) (hct : 1 + q * ct ≠ 0)
    (hβ : β = (1 + q) * ct / (1 + q * ct)) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ct = β / (1 + q * (1 - β)) ∧ ct < β := by
  have hq1 : 0 < q * (1 - β) := mul_pos hq (by linarith)
  have hd : 0 < 1 + q * (1 - β) := by linarith
  have hd' := hd.ne'
  have h1 : ct = β / (1 + q * (1 - β)) := by
    rw [eq_div_iff hd', hβ]
    field_simp_ring
  refine ⟨h1, ?_⟩
  rw [h1]
  exact div_lt_self hβ0 (by linarith)

/-- Eq. (11.3.35): for a bimodal progress variable the Favre variance is `(c″²)~ = c̃(1 − c̃)`. -/
theorem bml_variance {ρ c : Ω → ℝ} (hc : ∀ ω, c ω * (1 - c ω) = 0) (hρ0 : M ρ ≠ 0) :
    M (fun ω => ρ ω * (c ω - M (fun ω => ρ ω * c ω) / M ρ) ^ 2) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ) := by
  obtain ⟨ct, hct⟩ : ∃ ct, ct = M (fun ω => ρ ω * c ω) / M ρ := ⟨_, rfl⟩
  rw [← hct]
  have hrc : M (fun ω => ρ ω * c ω) = ct * M ρ := by
    rw [hct]
    linear_combination (-M (fun ω => ρ ω * c ω)) * mul_inv_cancel₀ hρ0
  have e : (fun ω => ρ ω * (c ω - ct) ^ 2) =
      (1 - 2 * ct) • (fun ω => ρ ω * c ω) + ct ^ 2 • ρ := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(ρ ω)) * hc ω
  rw [e]
  simp only [map_add, _root_.map_smul, smul_eq_mul]
  rw [hrc, div_eq_iff hρ0]
  ring

/-- Eq. (11.3.35): for a bimodal progress variable the Favre third moment is
`(c″³)~ = c̃(1 − c̃)(1 − 2c̃)`. -/
theorem bml_skewness {ρ c : Ω → ℝ} (hc : ∀ ω, c ω * (1 - c ω) = 0) (hρ0 : M ρ ≠ 0) :
    M (fun ω => ρ ω * (c ω - M (fun ω => ρ ω * c ω) / M ρ) ^ 3) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ)
        * (1 - 2 * (M (fun ω => ρ ω * c ω) / M ρ)) := by
  obtain ⟨ct, hct⟩ : ∃ ct, ct = M (fun ω => ρ ω * c ω) / M ρ := ⟨_, rfl⟩
  rw [← hct]
  have hrc : M (fun ω => ρ ω * c ω) = ct * M ρ := by
    rw [hct]
    linear_combination (-M (fun ω => ρ ω * c ω)) * mul_inv_cancel₀ hρ0
  have e : (fun ω => ρ ω * (c ω - ct) ^ 3) =
      (1 - 3 * ct + 3 * ct ^ 2) • (fun ω => ρ ω * c ω) + (-(ct ^ 3)) • ρ := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (ρ ω * (3 * ct - 1 - c ω)) * hc ω
  rw [e]
  simp only [map_add, _root_.map_smul, smul_eq_mul]
  rw [hrc, div_eq_iff hρ0]
  ring

/-- Eq. (11.3.37): with the two-state density `ρ = ρ_u(1 − c) + ρ_b c` of a bimodal `c`, the
Favre-mean velocity is `ũ = (1 − c̃)ū_u + c̃ ū_b`, where `ū_u = ((1 − c)u)‾/(1 − c)‾` and
`ū_b = (cu)‾/c̄` are the conditional means in the reactants and products, Eq. (11.3.36). -/
theorem bml_velocity {ρ c w : Ω → ℝ} {ρU ρB : ℝ} (hc : ∀ ω, c ω * (1 - c ω) = 0)
    (hρ : ∀ ω, ρ ω = ρU * (1 - c ω) + ρB * c ω) (hρ0 : M ρ ≠ 0)
    (hα : M (fun ω => 1 - c ω) ≠ 0) (hβ : M c ≠ 0) :
    M (fun ω => ρ ω * w ω) / M ρ =
      (1 - M (fun ω => ρ ω * c ω) / M ρ) * (M (fun ω => (1 - c ω) * w ω) / M (fun ω => 1 - c ω))
        + M (fun ω => ρ ω * c ω) / M ρ * (M (fun ω => c ω * w ω) / M c) := by
  have e1 : ρ = ρU • (fun ω => 1 - c ω) + ρB • c := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hρ ω
  have e2 : (fun ω => ρ ω * c ω) = ρB • c := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hρ ω]
    linear_combination (ρU - ρB) * hc ω
  have e3 : (fun ω => ρ ω * w ω) =
      ρU • (fun ω => (1 - c ω) * w ω) + ρB • (fun ω => c ω * w ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hρ ω]
    ring
  have hMρc : M (fun ω => ρ ω * c ω) = ρB * M c := by
    rw [e2, _root_.map_smul, smul_eq_mul]
  have hMρw : M (fun ω => ρ ω * w ω) =
      ρU * M (fun ω => (1 - c ω) * w ω) + ρB * M (fun ω => c ω * w ω) := by
    rw [e3, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  have hMρ : M ρ = ρU * M (fun ω => 1 - c ω) + ρB * M c := by
    conv_lhs => rw [e1]
    rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  rw [hMρc, hMρw, hMρ]
  rw [hMρ] at hρ0
  linear_combination
    (-ρU * M (fun ω => (1 - c ω) * w ω) * (ρU * M (fun ω => 1 - c ω) + ρB * M c)⁻¹)
        * mul_inv_cancel₀ hα
      + (M (fun ω => (1 - c ω) * w ω) * (M (fun ω => 1 - c ω))⁻¹) * mul_inv_cancel₀ hρ0
      + (-ρB * M (fun ω => c ω * w ω) * (ρU * M (fun ω => 1 - c ω) + ρB * M c)⁻¹)
        * mul_inv_cancel₀ hβ

/-- Eq. (11.3.38): with the two-state density of a bimodal `c`, the Favre flux is
`(u″c″)~ = (ρ(u − ũ)(c − c̃))‾/ρ̄ = c̃(1 − c̃)(ū_b − ū_u)`. -/
theorem bml_flux {ρ c w : Ω → ℝ} {ρU ρB : ℝ} (hc : ∀ ω, c ω * (1 - c ω) = 0)
    (hρ : ∀ ω, ρ ω = ρU * (1 - c ω) + ρB * c ω) (hρ0 : M ρ ≠ 0)
    (hα : M (fun ω => 1 - c ω) ≠ 0) (hβ : M c ≠ 0) :
    M (fun ω => ρ ω * (w ω - M (fun ω => ρ ω * w ω) / M ρ)
        * (c ω - M (fun ω => ρ ω * c ω) / M ρ)) / M ρ =
      M (fun ω => ρ ω * c ω) / M ρ * (1 - M (fun ω => ρ ω * c ω) / M ρ) *
        (M (fun ω => c ω * w ω) / M c
          - M (fun ω => (1 - c ω) * w ω) / M (fun ω => 1 - c ω)) := by
  have e1 : ρ = ρU • (fun ω => 1 - c ω) + ρB • c := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hρ ω
  have e2 : (fun ω => ρ ω * c ω) = ρB • c := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hρ ω]
    linear_combination (ρU - ρB) * hc ω
  have e3 : (fun ω => ρ ω * w ω) =
      ρU • (fun ω => (1 - c ω) * w ω) + ρB • (fun ω => c ω * w ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hρ ω]
    ring
  have hMρc : M (fun ω => ρ ω * c ω) = ρB * M c := by
    rw [e2, _root_.map_smul, smul_eq_mul]
  have hMρw : M (fun ω => ρ ω * w ω) =
      ρU * M (fun ω => (1 - c ω) * w ω) + ρB * M (fun ω => c ω * w ω) := by
    rw [e3, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  have hMρ : M ρ = ρU * M (fun ω => 1 - c ω) + ρB * M c := by
    conv_lhs => rw [e1]
    rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨ut, hut⟩ : ∃ ut, ut = M (fun ω => ρ ω * w ω) / M ρ := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct, ct = M (fun ω => ρ ω * c ω) / M ρ := ⟨_, rfl⟩
  rw [← hut, ← hct]
  have e : (fun ω => ρ ω * (w ω - ut) * (c ω - ct)) =
      (-(ρU * ct)) • (fun ω => (1 - c ω) * w ω) + (ρU * ct * ut) • (fun ω => 1 - c ω)
        + (ρB * (1 - ct)) • (fun ω => c ω * w ω) + (-(ρB * (1 - ct) * ut)) • c := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hρ ω]
    linear_combination (w ω - ut) * (ρU - ρB) * hc ω
  rw [e]
  simp only [map_add, _root_.map_smul, smul_eq_mul]
  subst hut hct
  rw [hMρc, hMρw, hMρ]
  rw [hMρ] at hρ0
  linear_combination
    ((ρU * M (fun ω => 1 - c ω) + ρB * M c)⁻¹ *
        (ρB * M c / (ρU * M (fun ω => 1 - c ω) + ρB * M c)
            * (ρU * M (fun ω => (1 - c ω) * w ω) + ρB * M (fun ω => c ω * w ω))
          - ρB * M (fun ω => c ω * w ω)
          + ρB * M c * (M (fun ω => c ω * w ω) * (M c)⁻¹
            - M (fun ω => (1 - c ω) * w ω) * (M (fun ω => 1 - c ω))⁻¹)))
        * mul_inv_cancel₀ hρ0
      + (-ρB * ρU * ((ρU * M (fun ω => 1 - c ω) + ρB * M c)⁻¹) ^ 2 * M (fun ω => 1 - c ω)
          * M (fun ω => c ω * w ω)) * mul_inv_cancel₀ hβ
      + (ρB * ρU * ((ρU * M (fun ω => 1 - c ω) + ρB * M c)⁻¹) ^ 2 * M c
          * M (fun ω => (1 - c ω) * w ω)) * mul_inv_cancel₀ hα

/-- Eq. (11.3.39), counter-gradient diffusion: if the products move faster than the reactants
(`ū_b > ū_u`) and `0 < c̃ < 1`, the BML flux `c̃(1 − c̃)(ū_b − ū_u)` is positive, so it cannot equal
the gradient-transport value `−D_T ∂c̃/∂x` when `D_T > 0` and `∂c̃/∂x > 0`. (The book prints
`∂c̃″/∂x`, but the Favre mean of `c″` is zero; see the corrigendum in the README.) -/
theorem counter_gradient {ct ub uu DT dc : ℝ} (h0 : 0 < ct) (h1 : ct < 1) (hu : uu < ub)
    (hD : 0 < DT) (hdc : 0 < dc) :
    0 < ct * (1 - ct) * (ub - uu) ∧ ct * (1 - ct) * (ub - uu) ≠ -DT * dc := by
  have hpos : 0 < ct * (1 - ct) * (ub - uu) :=
    mul_pos (mul_pos h0 (by linarith)) (by linarith)
  refine ⟨hpos, fun h => ?_⟩
  have h2 : 0 < DT * dc := mul_pos hD hdc
  have h3 : -DT * dc = -(DT * dc) := by ring
  linarith

end BML

/-! ### Nonpremixed turbulent combustion, Eqs. (11.4.1)–(11.4.10) -/

/-- Eqs. (11.4.1)–(11.4.3): with `χ_st = ν|∇Z|²_st` (the factor 2 omitted), the transport-layer
thickness `ℓ_L = 1/|∇Z|_st` is `(ν/χ_st)^{1/2}`, its time `τ_L = ℓ_L²/ν` is `1/χ_st`, and
`Da_L = τ_L/τ_c = 1/(χ_st τ_c)`. -/
theorem nonpremixed_scales {ν g χ τc : ℝ} (hν : 0 < ν) (hg : 0 < g) (hχ : χ = ν * g ^ 2) :
    1 / g = Real.sqrt (ν / χ) ∧ (1 / g) ^ 2 / ν = 1 / χ ∧
      (1 / g) ^ 2 / ν / τc = 1 / (χ * τc) := by
  have hν' := hν.ne'
  have hg' := hg.ne'
  subst hχ
  refine ⟨?_, by field_simp_ring, by field_simp_ring⟩
  refine eq_sqrt_of_sq_eq (by positivity) ?_
  field_simp_ring

/-- Eqs. (11.4.4)–(11.4.7): with `τ_L ≈ τ_K` and `τ₀/τ_K = Re₀^{1/2}` (11.1.24),
`Da₀ = τ₀/τ_c = (τ₀/τ_K)(τ_K/τ_c) = Re₀^{1/2} Da_L`; the reaction-sheet boundary `Da_L = 1` is the
line `Da₀ = Re₀^{1/2}`. -/
theorem nonpremixed_damkohler {τ0 τK τc Re : ℝ} (hK : τK ≠ 0) (hc : τc ≠ 0)
    (h : τ0 / τK = Real.sqrt Re) :
    τ0 / τc = Real.sqrt Re * (τK / τc) ∧ (τK / τc = 1 → τ0 / τc = Real.sqrt Re) := by
  have h1 : τ0 / τc = Real.sqrt Re * (τK / τc) := by
    rw [← h]
    field_simp_ring
  exact ⟨h1, fun h2 => by rw [h1, h2, mul_one]⟩

/-- Eqs. (11.4.8)–(11.4.10): the beta pdf with parameters `a, b > 0` has mean `Z̃ = a/(a + b)` and
variance `V = ab/((a + b)²(a + b + 1))`; these are inverted by `a = Z̃c`, `b = (1 − Z̃)c` (the book
prints `b = (1 − Z)c`; see the corrigendum in the README), with `c = a + b = Z̃(1 − Z̃)/V − 1`. -/
theorem beta_parameters {a b m V : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : m = a / (a + b))
    (hV : V = a * b / ((a + b) ^ 2 * (a + b + 1))) :
    a = m * (a + b) ∧ b = (1 - m) * (a + b) ∧ a + b = m * (1 - m) / V - 1 := by
  have hab : 0 < a + b := by linarith
  have hab' := hab.ne'
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hab1 : a + b + 1 ≠ 0 := by linarith
  subst hm hV
  exact ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-- Eq. (11.4.10): the parameter `c = Z̃(1 − Z̃)/V − 1` is nonnegative because a variable in
`[0, 1]` has `V ≤ Z̃(1 − Z̃)` (`variance_le_mean_mul`). -/
theorem beta_c_nonneg {m V : ℝ} (hV : 0 < V) (h : V ≤ m * (1 - m)) : 0 ≤ m * (1 - m) / V - 1 :=
  sub_nonneg.2 ((one_le_div hV).2 h)

end LawCP.Turbulent
