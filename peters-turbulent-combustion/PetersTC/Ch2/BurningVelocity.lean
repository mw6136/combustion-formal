import PetersTC.Basic

/-!
# Turbulent burning velocity (Peters, Sections 2.10–2.11, 4.6)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The algebraic balance (2.193) for `x = Δs/s_L = σ̄_t/|∇G̃|` is the quadratic
`x² + 2BLx - AR = 0` with `A = a₄b₃²`, `B = a₄b₃²/(2b₁)`, `L = ℓ/ℓ_F` and
`R = v'ℓ/(s_Lℓ_F)`. Its positive root is the burning-velocity formula (2.195). The file also
proves the two limits (4.19) of the burning-velocity function used in Chapter 4 (the second in
corrected form) and checks the constants of Table 2.1.

## Main results

* `root` — the positive root (2.195), `x = -BL + √((BL)² + AR)`.
* `root_spec`, `root_pos`, `root_unique` — (2.195) is the unique positive root of (2.193).
* `root_mul_ratio` — the `v'`-normalized form (2.196) depends on `Da` only.
* `tendsto_largeDa` — `Δs/v' → b₁` as `Da → ∞` (first limit of (4.19)).
* `tendsto_smallDa` — `(Δs/v')/√Da → (a₄b₃²)^{1/2}` as `Da → 0` (second limit of (4.19),
  corrected; the book prints `a₄b₃²Da^{1/2}`).
* `tendsto_root_small_L` — the thin-reaction-zones limit (2.191).
* `b1b2c2` — `b₁b₂c₂ = a₄c₁` in the corrugated flamelets limit, Eqs. (2.188)–(2.189).
* `a3_eq`, `table_2_1` — consistency of Table 2.1.
-/

noncomputable section

open Filter Topology

namespace PetersTC

namespace BurningVelocity

/-- Positive root (2.195) of the quadratic (2.193): `x = -BL + √((BL)² + AR)`. -/
def root (A B L R : ℝ) : ℝ := -(B * L) + Real.sqrt ((B * L) ^ 2 + A * R)

/-- The burning-velocity formula (2.195) solves the quadratic (2.193). -/
theorem root_spec (A B L R : ℝ) (hAR : 0 ≤ A * R) :
    root A B L R ^ 2 + 2 * B * L * root A B L R - A * R = 0 := by
  have hs : 0 ≤ (B * L) ^ 2 + A * R := by
    have := sq_nonneg (B * L)
    linarith
  have h := Real.sq_sqrt hs
  unfold root
  linear_combination h

/-- The root (2.195) is positive when `AR > 0` and `BL ≥ 0`. -/
theorem root_pos (A B L R : ℝ) (hAR : 0 < A * R) (hBL : 0 ≤ B * L) : 0 < root A B L R := by
  have h1 : Real.sqrt ((B * L) ^ 2) < Real.sqrt ((B * L) ^ 2 + A * R) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [Real.sqrt_sq hBL] at h1
  unfold root
  linarith

/-- The root (2.195) is the only nonnegative solution of (2.193). -/
theorem root_unique (A B L R y : ℝ) (hBL : 0 ≤ B * L) (hy : 0 ≤ y)
    (hq : y ^ 2 + 2 * B * L * y - A * R = 0) : y = root A B L R := by
  have h1 : (y + B * L) ^ 2 = (B * L) ^ 2 + A * R := by linear_combination hq
  have hnn : 0 ≤ y + B * L := by linarith
  have h2 : y + B * L = Real.sqrt ((B * L) ^ 2 + A * R) := by
    rw [← h1, Real.sqrt_sq hnn]
  unfold root
  linarith

/-- Eq. (2.196): normalizing by `v'` instead of `s_L`. With `r = s_L/v'`, `L = ℓ/ℓ_F`, and
`R = v'ℓ/(s_Lℓ_F) = L/r`, the quantity `Δs/v' = r · x` depends only on `Da = s_Lℓ/(v'ℓ_F) = rL`:
`Δs/v' = -B Da + √((B Da)² + A Da)`. -/
theorem root_mul_ratio (A B L r : ℝ) (hr : 0 < r) :
    r * root A B L (L / r) = -(B * (r * L)) + Real.sqrt ((B * (r * L)) ^ 2 + A * (r * L)) := by
  have hr' := hr.ne'
  have e : (B * (r * L)) ^ 2 + A * (r * L) = r ^ 2 * ((B * L) ^ 2 + A * (L / r)) := by
    field_simp_ring
  have key : Real.sqrt ((B * (r * L)) ^ 2 + A * (r * L)) =
      r * Real.sqrt ((B * L) ^ 2 + A * (L / r)) := by
    rw [e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [key]
  unfold root
  ring

/-- Large-scale limit of (2.196): `Δs/v' → A/(2B) = b₁` as `Da → ∞`, the first limit in
Eq. (4.19) and Damköhler's result `s_T ∼ v'`. -/
theorem tendsto_largeDa (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun Da : ℝ => -(B * Da) + Real.sqrt ((B * Da) ^ 2 + A * Da)) atTop
      (𝓝 (A / (2 * B))) := by
  have key : ∀ᶠ Da in atTop, A * (B + Real.sqrt (B ^ 2 + A / Da))⁻¹ =
      -(B * Da) + Real.sqrt ((B * Da) ^ 2 + A * Da) := by
    filter_upwards [eventually_gt_atTop 0] with Da hDa
    have hDa' := hDa.ne'
    have hs : 0 ≤ B ^ 2 + A / Da := by positivity
    have hsq := Real.sq_sqrt hs
    have hpos : 0 < B + Real.sqrt (B ^ 2 + A / Da) := by positivity
    have e1 : (B * Da) ^ 2 + A * Da = Da ^ 2 * (B ^ 2 + A / Da) := by
      field_simp_ring
    have e : Real.sqrt ((B * Da) ^ 2 + A * Da) = Da * Real.sqrt (B ^ 2 + A / Da) := by
      rw [e1, Real.sqrt_mul (sq_nonneg Da), Real.sqrt_sq hDa.le]
    have hsq' : Da * Real.sqrt (B ^ 2 + A / Da) ^ 2 = Da * B ^ 2 + A := by
      rw [hsq]
      field_simp_ring
    rw [e, ← div_eq_mul_inv, div_eq_iff hpos.ne']
    linear_combination -hsq'
  have h1 : Tendsto (fun Da : ℝ => A / Da) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun Da : ℝ => Real.sqrt (B ^ 2 + A / Da)) atTop
      (𝓝 (Real.sqrt (B ^ 2 + 0))) :=
    (tendsto_const_nhds.add h1).sqrt
  have hne : B + Real.sqrt (B ^ 2 + 0) ≠ 0 := by positivity
  have hlim : Tendsto (fun Da : ℝ => A * (B + Real.sqrt (B ^ 2 + A / Da))⁻¹) atTop
      (𝓝 (A * (B + Real.sqrt (B ^ 2 + 0))⁻¹)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add h2).inv₀ hne)
  rw [add_zero, Real.sqrt_sq hB.le, show A * (B + B)⁻¹ = A / (2 * B) by ring] at hlim
  exact hlim.congr' key

/-- Small-scale limit of (2.196): `(Δs/v')/√Da → √A` as `Da → 0⁺`, i.e.
`Δs/v' ∼ (a₄b₃² Da)^{1/2}`. This is the second limit of Eq. (4.19) in corrected form: the book
prints `a₄b₃²Da^{1/2}`, without the square root on `a₄b₃²` (see the corrigendum in the
README). -/
theorem tendsto_smallDa (A B : ℝ) :
    Tendsto (fun Da : ℝ => (-(B * Da) + Real.sqrt ((B * Da) ^ 2 + A * Da)) / Real.sqrt Da)
      (𝓝[>] 0) (𝓝 (Real.sqrt A)) := by
  have key : ∀ᶠ Da in 𝓝[>] (0 : ℝ),
      -(B * Real.sqrt Da) + Real.sqrt (B ^ 2 * Da + A) =
        (-(B * Da) + Real.sqrt ((B * Da) ^ 2 + A * Da)) / Real.sqrt Da := by
    filter_upwards [self_mem_nhdsWithin] with Da (hDa : 0 < Da)
    have hs : 0 < Real.sqrt Da := Real.sqrt_pos.mpr hDa
    have hsq : Real.sqrt Da ^ 2 = Da := Real.sq_sqrt hDa.le
    have e : Real.sqrt ((B * Da) ^ 2 + A * Da) = Real.sqrt Da * Real.sqrt (B ^ 2 * Da + A) := by
      rw [← Real.sqrt_mul hDa.le]
      congr 1
      ring
    rw [e, eq_div_iff hs.ne']
    linear_combination (-B) * hsq
  have hcont : Continuous (fun Da : ℝ => -(B * Real.sqrt Da) + Real.sqrt (B ^ 2 * Da + A)) := by
    fun_prop
  have hlim : Tendsto (fun Da : ℝ => -(B * Real.sqrt Da) + Real.sqrt (B ^ 2 * Da + A))
      (𝓝[>] 0) (𝓝 (-(B * Real.sqrt 0) + Real.sqrt (B ^ 2 * 0 + A))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [Real.sqrt_zero, mul_zero, neg_zero, zero_add] at hlim
  exact hlim.congr' key

/-- Thin reaction zones limit, Eq. (2.191): as `ℓ/ℓ_F → 0` at fixed `R = v'ℓ/(s_Lℓ_F)`,
`Δs/s_L → (AR)^{1/2}`. With `A = a₄b₃²`, `D_t = a₄v'ℓ`, and `D = s_Lℓ_F` this is
`s_T/s_L ≈ b₃(D_t/D)^{1/2}`. -/
theorem tendsto_root_small_L (A B R : ℝ) :
    Tendsto (fun L : ℝ => root A B L R) (𝓝 0) (𝓝 (Real.sqrt (A * R))) := by
  have hcont : Continuous (fun L : ℝ => root A B L R) := by
    unfold root
    fun_prop
  have h : Tendsto (fun L : ℝ => root A B L R) (𝓝 0) (𝓝 (root A B 0 R)) := hcont.tendsto 0
  have h0 : root A B 0 R = Real.sqrt (A * R) := by
    unfold root
    simp
  rw [h0] at h
  exact h

/-- Eqs. (2.188)–(2.189): in the corrugated flamelets limit, the balance
`c₂ b₂ s_L σ̄_t = a₄ c₁ v' |∇G̃|` together with `s_L σ̄_t/|∇G̃| = b₁ v'` gives
`b₁ b₂ c₂ = a₄ c₁`. -/
theorem b1b2c2 (a4 b1 b2 c1 c2 sL σt grad u : ℝ) (hu : 0 < u) (hgrad : 0 < grad)
    (h188 : c2 * b2 * sL * σt = a4 * c1 * u * grad) (hlim : sL * σt / grad = b1 * u) :
    b1 * b2 * c2 = a4 * c1 := by
  have hg := hgrad.ne'
  have h1 : sL * σt = b1 * u * grad := by
    rw [div_eq_iff hg] at hlim
    exact hlim
  have h2 : (b1 * b2 * c2) * (u * grad) = (a4 * c1) * (u * grad) := by
    linear_combination h188 - (c2 * b2) * h1
  exact mul_right_cancel₀ (mul_pos hu hgrad).ne' h2

/-- Table 2.1: `a₃ = a₂/a₁` follows from `k̃ = a₂v'²`, `ε̃ = a₁v'³/ℓ`, and
`τ = k̃/ε̃ = a₃ℓ/v'`. -/
theorem a3_eq (a1 a2 a3 u ℓ : ℝ) (ha1 : 0 < a1) (hu : 0 < u) (hℓ : 0 < ℓ)
    (h : a2 * u ^ 2 / (a1 * u ^ 3 / ℓ) = a3 * ℓ / u) : a3 = a2 / a1 := by
  have ha1' := ha1.ne'
  have hu' := hu.ne'
  have hℓ' := hℓ.ne'
  calc a3 = a3 * ℓ / u * (u / ℓ) := by field_simp_ring
    _ = a2 * u ^ 2 / (a1 * u ^ 3 / ℓ) * (u / ℓ) := by rw [h]
    _ = a2 / a1 := by field_simp_ring

/-- Table 2.1: the suggested values are consistent with the relations listed there,
`a₃ = a₂/a₁`, `b₂ = (2a₃a₄/c_s)^{1/2}`, `c₂ = a₄c₁/(b₁b₂)` (from (2.189)), and `c₃ = c₁`
(from `b₃² = c₁/c₃` with `b₃ = 1`, Eq. (2.192)), to the rounding used in the table. -/
theorem table_2_1 :
    |(1.5 : ℝ) / 0.37 - 4.05| < 0.01 ∧
    |(1.78 : ℝ) ^ 2 - 2 * 4.05 * 0.78 / 2.0| < 0.01 ∧
    |(0.78 : ℝ) * 4.63 / (2.0 * 1.78) - 1.01| < 0.01 ∧
    (1.0 : ℝ) ^ 2 = 4.63 / 4.63 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [abs_lt]

end BurningVelocity

end PetersTC
