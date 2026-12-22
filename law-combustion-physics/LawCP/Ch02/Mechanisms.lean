import LawCP.Basic

/-!
# Unimolecular reactions and chain mechanisms (Law, Sections 2.3–2.4)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Lindemann and RRK theories of unimolecular reactions, Troe's fall-off formula, chemically
activated reactions, the straight-chain hydrogen–halogen system, and branched-chain reactions
with their explosion limits.

## Main results

* `lindemann_steady`, `lindemann_rate`, `lindemann_inv_add`, `lindemann_tendsto_highPressure`,
  `lindemann_tendsto_lowPressure`, `lindemann_half_iff`, `lindemann_transition_concentration` —
  Lindemann theory: the rate constant, `1/k = 1/k∞ + 1/k₀`, the high- and low-pressure limits,
  and the transition concentration `c_{M,1/2} = k∞/k₁f`, Eqs. (2.3.5)–(2.3.13).
* `rrk_le_highPressure`, `rrk_le_lowPressure` — the RRK rate constant never exceeds either of
  its limits, Eqs. (2.3.16)–(2.3.17).
* `troe_k_eq`, `troeLogF_eq_iff` — Troe's fall-off formula, Eqs. (2.3.18)–(2.3.19); `F = F_c`
  exactly where `log₁₀ P_r = −c`, which is the point `k₀ = k∞` only when `c = 0`.
* `activated_steady`, `activated_tendsto_low`, `activated_tendsto_high` — the rate constant of a
  chemically activated reaction and its low- and high-pressure limits, Eqs. (2.3.22)–(2.3.29).
* `halogen_rate` — the production rate of HX in the hydrogen–halogen chain, with H and X in
  steady state, Eqs. (2.4.2)–(2.4.8).
* `table21_consistency` — Table 2.1: the heats of (X2f) and (X3f) add up to that of (X0).
* `branching_rate_eq`, `carrier_explodes`, `carrier_bounded`, `carrier_critical` — the carrier
  balance `d[C]/dt = k₁[R]ⁿ + k₂[R](a − a_c)[C]` and the growth or decay of the chain carriers,
  Eqs. (2.4.13)–(2.4.16).
* `criticalFactor_tendsto_zero`, `criticalFactor_tendsto_atTop`, `criticalFactor_ge`,
  `criticalFactor_eq_min`, `explosion_iff_between_limits`, `explosion_limits_product` —
  Eq. (2.4.17) and the C-shaped explosion boundary of Fig. 2.4.1: the critical multiplication
  factor `a_c` grows without bound at low pressure (wall termination) and at high pressure (gas
  termination), has the minimum `1 + 2√(k_g k_w)/k₂`, and the mixture explodes between the
  first and second limits.
-/

noncomputable section

namespace LawCP
namespace Mechanisms

open Filter Topology

/-! ### Lindemann theory, Eqs. (2.3.3)–(2.3.13) -/

/-- Eq. (2.3.7): the steady state of the energized molecule `R*` in the scheme (2.3.3)–(2.3.4),
`dc_{R*}/dt = 0` in (2.3.6). -/
theorem lindemann_steady {k1f k1b k2 cR cM cRs : ℝ}
    (h : k1f * cR * cM - k1b * cRs * cM - k2 * cRs = 0) (hd : k1b * cM + k2 ≠ 0) :
    cRs = k1f * cR * cM / (k1b * cM + k2) := by
  rw [eq_div_iff hd]
  linear_combination -h

/-- Eq. (2.3.9): the Lindemann rate constant `k = k₂(k₁f/k₁b)/(1 + k₂/(k₁b c_M))`. -/
def lindemannK (k1f k1b k2 cM : ℝ) : ℝ := k2 * (k1f / k1b) / (1 + k2 / (k1b * cM))

/-- Eqs. (2.3.5) and (2.3.8): for the unimolecular reaction (2.3.1), written (2.3.2) with the
collision partner `M`, the steady state (2.3.7) gives `dc_R/dt = −k c_R`. -/
theorem lindemann_rate {k1f k1b k2 cR cM : ℝ} (hk1b : 0 < k1b) (hk2 : 0 < k2) (hcM : 0 < cM) :
    -k1f * cR * cM + k1b * (k1f * cR * cM / (k1b * cM + k2)) * cM
      = -lindemannK k1f k1b k2 cM * cR := by
  unfold lindemannK
  have h1 : k1b * cM + k2 ≠ 0 := by positivity
  have h2 : 1 + k2 / (k1b * cM) ≠ 0 := by positivity
  have := hk1b.ne'
  have := hcM.ne'
  field_simp_ring

/-- Eq. (2.3.10): the high-pressure limit `k∞ = k₂ k₁f/k₁b`. -/
def kInf (k1f k1b k2 : ℝ) : ℝ := k2 * (k1f / k1b)

/-- Eq. (2.3.11): the low-pressure limit `k₀ = k₁f c_M`. -/
def kZero (k1f cM : ℝ) : ℝ := k1f * cM

/-- Eq. (2.3.12): `1/k = 1/k∞ + 1/k₀`. -/
theorem lindemann_inv_add {k1f k1b k2 cM : ℝ} (hk1f : 0 < k1f) (hk1b : 0 < k1b) (hk2 : 0 < k2)
    (hcM : 0 < cM) :
    1 / lindemannK k1f k1b k2 cM = 1 / kInf k1f k1b k2 + 1 / kZero k1f cM := by
  unfold lindemannK kInf kZero
  have := hk1f.ne'
  have := hk1b.ne'
  have := hk2.ne'
  have := hcM.ne'
  have h2 : 1 + k2 / (k1b * cM) ≠ 0 := by positivity
  field_simp_ring

/-- Eq. (2.3.10): `k → k∞` as `c_M → ∞` (first-order behavior at high pressure). -/
theorem lindemann_tendsto_highPressure (k1f k1b k2 : ℝ) :
    Tendsto (fun cM => lindemannK k1f k1b k2 cM) atTop (𝓝 (kInf k1f k1b k2)) := by
  have h1 : Tendsto (fun cM : ℝ => 1 + k2 / k1b * cM⁻¹) atTop (𝓝 (1 + k2 / k1b * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (k2 / k1b))
  rw [mul_zero, add_zero] at h1
  have hc : Tendsto (fun _ : ℝ => kInf k1f k1b k2) atTop (𝓝 (kInf k1f k1b k2)) :=
    tendsto_const_nhds
  have h2 : Tendsto (fun cM : ℝ => kInf k1f k1b k2 / (1 + k2 / k1b * cM⁻¹)) atTop
      (𝓝 (kInf k1f k1b k2 / 1)) :=
    hc.div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr fun cM => ?_
  unfold lindemannK kInf
  ring

/-- Eq. (2.3.11): `k/c_M → k₁f` as `c_M → 0⁺`, i.e. `k ≈ k₀ = k₁f c_M` (second-order behavior
at low pressure). -/
theorem lindemann_tendsto_lowPressure {k1f k1b k2 : ℝ} (hk1b : 0 < k1b) (hk2 : 0 < k2) :
    Tendsto (fun cM => lindemannK k1f k1b k2 cM / cM) (𝓝[>] 0) (𝓝 k1f) := by
  have h1 : Tendsto (fun cM : ℝ => cM + k2 / k1b) (𝓝 0) (𝓝 (0 + k2 / k1b)) :=
    tendsto_id.add tendsto_const_nhds
  rw [zero_add] at h1
  have hc : Tendsto (fun _ : ℝ => kInf k1f k1b k2) (𝓝 0) (𝓝 (kInf k1f k1b k2)) :=
    tendsto_const_nhds
  have hden : k2 / k1b ≠ 0 := (div_pos hk2 hk1b).ne'
  have h2 : Tendsto (fun cM : ℝ => kInf k1f k1b k2 / (cM + k2 / k1b)) (𝓝 0)
      (𝓝 (kInf k1f k1b k2 / (k2 / k1b))) :=
    hc.div h1 hden
  have e : kInf k1f k1b k2 / (k2 / k1b) = k1f := by
    unfold kInf
    have := hk1b.ne'
    have := hk2.ne'
    field_simp_ring
  rw [e] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  unfold lindemannK kInf
  have := hk1b.ne'
  have := hx'.ne'
  have h3 : 1 + k2 / (k1b * x) ≠ 0 := by positivity
  have h4 : x + k2 / k1b ≠ 0 := by positivity
  field_simp_ring

/-- Eq. (2.3.13): `k = k∞/2` exactly when `k₀ = k∞`. -/
theorem lindemann_half_iff {k1f k1b k2 cM : ℝ} (hk1f : 0 < k1f) (hk1b : 0 < k1b)
    (hk2 : 0 < k2) (hcM : 0 < cM) :
    lindemannK k1f k1b k2 cM = kInf k1f k1b k2 / 2 ↔ kZero k1f cM = kInf k1f k1b k2 := by
  have hinv := lindemann_inv_add hk1f hk1b hk2 hcM
  constructor
  · intro h
    have h1 : 1 / lindemannK k1f k1b k2 cM = 2 * (1 / kInf k1f k1b k2) := by
      rw [h, one_div_div, mul_one_div]
    have h2 : 1 / kZero k1f cM = 1 / kInf k1f k1b k2 := by linarith
    rw [one_div, one_div] at h2
    exact inv_inj.mp h2
  · intro h
    rw [h] at hinv
    have h1 : 1 / lindemannK k1f k1b k2 cM = 1 / (kInf k1f k1b k2 / 2) := by
      rw [hinv, one_div_div]
      ring
    rw [one_div, one_div] at h1
    exact inv_inj.mp h1

/-- Eq. (2.3.13): the transition concentration is `c_{M,1/2} = k∞/k₁f`. -/
theorem lindemann_transition_concentration {k1f k1b k2 cM : ℝ} (hk1f : 0 < k1f)
    (hk1b : 0 < k1b) (hk2 : 0 < k2) (hcM : 0 < cM) :
    lindemannK k1f k1b k2 cM = kInf k1f k1b k2 / 2 ↔ cM = kInf k1f k1b k2 / k1f := by
  rw [lindemann_half_iff hk1f hk1b hk2 hcM, eq_div_iff hk1f.ne']
  unfold kZero
  constructor <;> intro h <;> linarith

/-! ### RRK theory, Eqs. (2.3.14)–(2.3.17) -/

/-- The integrand of Eq. (2.3.16) is bounded by those of both limits (2.3.17). -/
theorem rrk_integrand_le {k2 f k1b cM : ℝ} (hk2 : 0 ≤ k2) (hf : 0 ≤ f) (hk1b : 0 < k1b)
    (hcM : 0 < cM) :
    k2 * f / (1 + k2 / (k1b * cM)) ≤ k2 * f ∧
      k2 * f / (1 + k2 / (k1b * cM)) ≤ cM * (k1b * f) := by
  have hX : 0 ≤ k2 / (k1b * cM) := by positivity
  have hd0 : 0 < 1 + k2 / (k1b * cM) := by linarith
  constructor
  · rw [div_le_iff₀ hd0]
    nlinarith [mul_nonneg (mul_nonneg hk2 hf) hX]
  · have e : k2 * f / (1 + k2 / (k1b * cM)) = k2 * (k1b * cM) * f / (k1b * cM + k2) := by
      have := hk1b.ne'
      have := hcM.ne'
      have h3 : k1b * cM + k2 ≠ 0 := by positivity
      field_simp_ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk1b.le hcM.le) (mul_nonneg hk1b.le hcM.le)) hf]

/-- Eqs. (2.3.14)–(2.3.17): with the energy distribution `f` of (2.3.14), the RRK rate constant,
the integral of the contributions (2.3.15), does not exceed the high-pressure limit
`k∞ = ∫ k₂ f dE`. -/
theorem rrk_le_highPressure {s : Set ℝ} {k2 k1b f : ℝ → ℝ} {cM : ℝ} (hcM : 0 < cM)
    (hk2 : ∀ E, 0 ≤ k2 E) (hf : ∀ E, 0 ≤ f E) (hk1b : ∀ E, 0 < k1b E)
    (hi1 : MeasureTheory.IntegrableOn (fun E => k2 E * f E / (1 + k2 E / (k1b E * cM))) s)
    (hi2 : MeasureTheory.IntegrableOn (fun E => k2 E * f E) s) :
    ∫ E in s, k2 E * f E / (1 + k2 E / (k1b E * cM)) ≤ ∫ E in s, k2 E * f E :=
  MeasureTheory.integral_mono hi1 hi2 fun E => (rrk_integrand_le (hk2 E) (hf E) (hk1b E) hcM).1

/-- Eqs. (2.3.16)–(2.3.17): the RRK rate constant does not exceed the low-pressure limit
`k₀ = c_M ∫ k₁b f dE`. -/
theorem rrk_le_lowPressure {s : Set ℝ} {k2 k1b f : ℝ → ℝ} {cM : ℝ} (hcM : 0 < cM)
    (hk2 : ∀ E, 0 ≤ k2 E) (hf : ∀ E, 0 ≤ f E) (hk1b : ∀ E, 0 < k1b E)
    (hi1 : MeasureTheory.IntegrableOn (fun E => k2 E * f E / (1 + k2 E / (k1b E * cM))) s)
    (hi2 : MeasureTheory.IntegrableOn (fun E => k1b E * f E) s) :
    ∫ E in s, k2 E * f E / (1 + k2 E / (k1b E * cM)) ≤ cM * ∫ E in s, k1b E * f E := by
  rw [← MeasureTheory.integral_mul_left]
  exact MeasureTheory.integral_mono hi1 (hi2.const_mul cM)
    fun E => (rrk_integrand_le (hk2 E) (hf E) (hk1b E) hcM).2

/-! ### Troe's fall-off formula, Eqs. (2.3.18)–(2.3.19) -/

/-- Eq. (2.3.18): `(1/k₀ + 1/k∞)⁻¹ F = k∞ (P_r/(1 + P_r)) F` with the reduced pressure
`P_r = k₀/k∞`. -/
theorem troe_k_eq {k0 kinf F : ℝ} (h0 : 0 < k0) (hinf : 0 < kinf) :
    (1 / k0 + 1 / kinf)⁻¹ * F = kinf * ((k0 / kinf) / (1 + k0 / kinf)) * F := by
  have hk0 := h0.ne'
  have hki := hinf.ne'
  have h1 : 1 + k0 / kinf ≠ 0 := by positivity
  have h2 : 1 / k0 + 1 / kinf ≠ 0 := by positivity
  linear_combination (-F * (1 / k0 + 1 / kinf)⁻¹ * (1 + k0 / kinf)⁻¹) * mul_inv_cancel₀ hk0
    + (-F * (1 / k0 + 1 / kinf)⁻¹) * mul_inv_cancel₀ h1
    + (F * k0 * (1 + k0 / kinf)⁻¹) * mul_inv_cancel₀ h2
    + (-F * k0 * (1 + k0 / kinf)⁻¹) * mul_inv_cancel₀ hki

/-- Eq. (2.3.19): `log₁₀ F = log₁₀ F_c/(1 + [x/(N − d x)]²)` with `x = log₁₀ P_r + c`. -/
def troeLogF (logFc c N d logPr : ℝ) : ℝ :=
  logFc / (1 + ((logPr + c) / (N - d * (logPr + c))) ^ 2)

/-- Eq. (2.3.19): `F = F_c` exactly when `log₁₀ P_r = −c`. Since `c = −0.4 − 0.67 log₁₀ F_c` is
generally nonzero, this is not the point `k₀ = k∞` at which the text defines the central
broadening factor; the two coincide only when `c = 0`. -/
theorem troeLogF_eq_iff {logFc c N d logPr : ℝ} (hFc : logFc ≠ 0)
    (hden : N - d * (logPr + c) ≠ 0) :
    troeLogF logFc c N d logPr = logFc ↔ logPr + c = 0 := by
  unfold troeLogF
  have hpos : 0 < 1 + ((logPr + c) / (N - d * (logPr + c))) ^ 2 := by positivity
  constructor
  · intro h
    rw [div_eq_iff hpos.ne'] at h
    have h0 : logFc * (((logPr + c) / (N - d * (logPr + c))) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h2 | h2
    · exact absurd h2 hFc
    · have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
      rcases div_eq_zero_iff.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 hden
  · intro h
    rw [h, zero_div]
    norm_num

/-! ### Chemically activated reactions, Eqs. (2.3.20)–(2.3.29) -/

/-- Eqs. (2.3.20)–(2.3.26): for the chemically activated scheme (2.3.20), the net reaction
(2.3.21), with the steady state of `(AB)*` in (2.3.22) and the product rate (2.3.23), has the
rate constant
`k = k₂k₁f/(k₁b + k₂ + k₃c_M)` of `A + B → C + D`. -/
theorem activated_steady {k1f k1b k2 k3 cA cB cM cs : ℝ}
    (h : k1f * cA * cB - (k1b + k2 + k3 * cM) * cs = 0) (hd : k1b + k2 + k3 * cM ≠ 0) :
    k2 * cs = k2 * k1f / (k1b + k2 + k3 * cM) * cA * cB := by
  have hcs : cs = k1f * cA * cB / (k1b + k2 + k3 * cM) := by
    rw [eq_div_iff hd]
    linear_combination -h
  rw [hcs]
  ring

/-- Below Eq. (2.3.29): at low pressure the rate constant tends to `k₂k₁f/(k₁b + k₂)`, independent
of pressure (second-order reaction). -/
theorem activated_tendsto_low {k1f k1b k2 k3 : ℝ} (hd : k1b + k2 ≠ 0) :
    Tendsto (fun cM => k2 * k1f / (k1b + k2 + k3 * cM)) (𝓝 0) (𝓝 (k2 * k1f / (k1b + k2))) := by
  have h : Tendsto (fun cM : ℝ => k1b + k2 + k3 * cM) (𝓝 0) (𝓝 (k1b + k2 + k3 * 0)) :=
    tendsto_const_nhds.add (tendsto_id.const_mul k3)
  rw [mul_zero, add_zero] at h
  have hc : Tendsto (fun _ : ℝ => k2 * k1f) (𝓝 0) (𝓝 (k2 * k1f)) := tendsto_const_nhds
  exact hc.div h hd

/-- Eq. (2.3.29): at high pressure `k c_M → k₂k₁f/k₃`, i.e. `k ≈ k₂k₁f/(k₃c_M)`, inversely
proportional to pressure (first-order behavior of the net reaction). -/
theorem activated_tendsto_high {k1f k1b k2 k3 : ℝ} (hk3 : k3 ≠ 0) :
    Tendsto (fun cM => k2 * k1f / (k1b + k2 + k3 * cM) * cM) atTop (𝓝 (k2 * k1f / k3)) := by
  have h1 : Tendsto (fun cM : ℝ => (k1b + k2) * cM⁻¹ + k3) atTop (𝓝 ((k1b + k2) * 0 + k3)) :=
    (tendsto_inv_atTop_zero.const_mul (k1b + k2)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h1
  have hc : Tendsto (fun _ : ℝ => k2 * k1f) atTop (𝓝 (k2 * k1f)) := tendsto_const_nhds
  have h2 : Tendsto (fun cM : ℝ => k2 * k1f / ((k1b + k2) * cM⁻¹ + k3)) atTop
      (𝓝 (k2 * k1f / k3)) :=
    hc.div h1 hk3
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne'
  by_cases hd : k1b + k2 + k3 * x = 0
  · have h0 : (k1b + k2) * x⁻¹ + k3 = 0 := by
      field_simp
      linarith
    rw [h0, hd]
    simp
  · have hd' : k1b + k2 + k3 * x ≠ 0 := hd
    have h0 : (k1b + k2) * x⁻¹ + k3 ≠ 0 := by
      intro h0
      apply hd'
      field_simp at h0
      linarith
    field_simp_ring

/-! ### Straight-chain reactions: the hydrogen–halogen system, Eqs. (2.4.2)–(2.4.8) -/

/-- Eqs. (2.4.4)–(2.4.8): with `H` and `X` in steady state (Eq. (2.4.7)), the production rate
(2.4.6) of `HX` is
`d[HX]/dt = 2k₂f (k₁f/k₁b)^{1/2} [H₂][X₂]^{1/2}/(1 + (k₂b/k₃f)[HX]/[X₂])`. -/
theorem halogen_rate {k1f k1b k2f k2b k3f H X H2 X2 HX M : ℝ} (hk1f : 0 < k1f)
    (hk1b : 0 < k1b) (hk2b : 0 ≤ k2b) (hk3f : 0 < k3f) (hX2 : 0 < X2) (hHX : 0 ≤ HX)
    (hM : 0 < M) (hX : 0 ≤ X)
    (hH : k2f * X * H2 - k3f * H * X2 - k2b * H * HX = 0)
    (hXss : 2 * k1f * X2 * M - k2f * X * H2 + k3f * H * X2 + k2b * H * HX
      - 2 * k1b * X ^ 2 * M = 0) :
    k2f * X * H2 + k3f * H * X2 - k2b * H * HX
      = 2 * k2f * Real.sqrt (k1f / k1b) * H2 * Real.sqrt X2 / (1 + k2b / k3f * HX / X2) := by
  -- the halogen atom concentration
  have hsum : 2 * M * (k1b * X ^ 2) = 2 * M * (k1f * X2) := by linear_combination -(hH + hXss)
  have h2M : 2 * M ≠ 0 := by positivity
  have hX2' : k1b * X ^ 2 = k1f * X2 := mul_left_cancel₀ h2M hsum
  have hXeq : X = Real.sqrt (k1f / k1b) * Real.sqrt X2 := by
    rw [← Real.sqrt_mul (div_nonneg hk1f.le hk1b.le)]
    refine eq_sqrt_of_sq_eq hX ?_
    have := hk1b.ne'
    field_simp
    linarith
  -- the hydrogen atom concentration
  have hden : k3f * X2 + k2b * HX ≠ 0 := by positivity
  have hHeq : H = k2f * X * H2 / (k3f * X2 + k2b * HX) := by
    rw [eq_div_iff hden]
    linear_combination -hH
  have hrate : k2f * X * H2 + k3f * H * X2 - k2b * H * HX = 2 * k3f * H * X2 := by
    linear_combination hH
  rw [hrate, hHeq, hXeq]
  have := hk3f.ne'
  have := hX2.ne'
  have h1 : 1 + k2b / k3f * HX / X2 ≠ 0 := by positivity
  field_simp_ring

/-- Table 2.1: for every halogen the heats of the chain-carrying steps (X2f) and (X3f) add up to
that of the direct reaction (X0): `−31.6 − 98.1 = −129.7` (F), `1.2 − 45.2 = −44.0` (Cl),
`16.7 − 34.1 = −17.4` (Br), `32.5 − 35.3 = −2.8` (I). -/
theorem table21_consistency :
    -(316 : ℝ) / 10 - 981 / 10 = -1297 / 10 ∧ (12 : ℝ) / 10 - 452 / 10 = -440 / 10 ∧
      (167 : ℝ) / 10 - 341 / 10 = -174 / 10 ∧ (325 : ℝ) / 10 - 353 / 10 = -28 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Branched-chain reactions and explosion limits, Eqs. (2.4.9)–(2.4.17) -/

/-- Eq. (2.4.15): the critical multiplication factor `a_c = 1 + (k_g[R]² + k_w)/(k₂[R])`. -/
def criticalFactor (k2 kg kw R : ℝ) : ℝ := 1 + (kg * R ^ 2 + kw) / (k2 * R)

/-- Eqs. (2.4.13)–(2.4.14): for the scheme (2.4.9)–(2.4.12), the chain-carrier balance can be
written
`d[C]/dt = k₁[R]ⁿ + k₂[R](a − a_c)[C]`. -/
theorem branching_rate_eq {k1 k2 kg kw a R C Rn : ℝ} (hk2 : k2 ≠ 0) (hR : R ≠ 0) :
    k1 * Rn + (a - 1) * k2 * R * C - kg * R ^ 2 * C - kw * C
      = k1 * Rn + k2 * R * (a - criticalFactor k2 kg kw R) * C := by
  unfold criticalFactor
  field_simp_ring

/-- For `λ > 0` the solution `([C]₀ + S/λ)e^{λt} − S/λ` of `[C]' = S + λ[C]`, with `S ≥ 0` and
`[C]₀ ≥ 0` not both zero, grows without bound. -/
theorem branching_explosion {lam S C0 : ℝ} (hlam : 0 < lam) (hS : 0 ≤ S) (hC0 : 0 ≤ C0)
    (hpos : 0 < S ∨ 0 < C0) :
    Tendsto (fun t => (C0 + S / lam) * Real.exp (lam * t) - S / lam) atTop atTop := by
  have hA : 0 < C0 + S / lam := by
    rcases hpos with h | h
    · have := div_pos h hlam
      linarith
    · have := div_nonneg hS hlam.le
      linarith
  have h1 : Tendsto (fun t => Real.exp (lam * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)
  have h2 : Tendsto (fun t => (C0 + S / lam) * Real.exp (lam * t) + -(S / lam)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-(S / lam)) (h1.const_mul_atTop hA)
  exact h2.congr fun t => by ring

/-- For `λ < 0` the same solution relaxes to the bounded level `−S/λ`. -/
theorem branching_decay {lam S C0 : ℝ} (hlam : lam < 0) :
    Tendsto (fun t => (C0 + S / lam) * Real.exp (lam * t) - S / lam) atTop (𝓝 (-(S / lam))) := by
  have h1 : Tendsto (fun t => Real.exp (lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam)
  have h2 : Tendsto (fun t => (C0 + S / lam) * Real.exp (lam * t) - S / lam) atTop
      (𝓝 ((C0 + S / lam) * 0 - S / lam)) :=
    (h1.const_mul (C0 + S / lam)).sub tendsto_const_nhds
  rw [mul_zero, zero_sub] at h2
  exact h2

/-- For `λ = 0` the balance `[C]' = S` gives linear, still unbounded, growth. -/
theorem branching_critical {S C0 : ℝ} (hS : 0 < S) :
    Tendsto (fun t => C0 + S * t) atTop atTop :=
  tendsto_atTop_add_const_left atTop C0 (tendsto_id.const_mul_atTop hS)

/-- Eqs. (2.4.14)–(2.4.16), explosive case: if the carrier concentration obeys
`[C]' = λ[C] + S` for `t ≥ 0` with `λ = k₂[R](a − a_c) > 0` (`a > a_c`), initiation rate
`S = k₁[R]ⁿ ≥ 0`, and `[C](0) ≥ 0` (not both zero), then `[C] → ∞`. -/
theorem carrier_explodes {C : ℝ → ℝ} {lam S : ℝ} (hlam : 0 < lam) (hS : 0 ≤ S)
    (hC0 : 0 ≤ C 0) (hpos : 0 < S ∨ 0 < C 0)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (lam * C t + S) t) :
    Tendsto C atTop atTop := by
  refine (branching_explosion hlam hS hC0 hpos).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [linear_ode_unique hlam.ne' ht fun s hs => hC s hs.1, sub_zero]

/-- Eqs. (2.4.14)–(2.4.16), nonexplosive case: for `λ = k₂[R](a − a_c) < 0` the carrier
concentration tends to the bounded level `−S/λ = k₁[R]ⁿ/(k₂[R](a_c − a))`. -/
theorem carrier_bounded {C : ℝ → ℝ} {lam S : ℝ} (hlam : lam < 0)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (lam * C t + S) t) :
    Tendsto C atTop (𝓝 (-(S / lam))) := by
  refine (branching_decay (C0 := C 0) hlam).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [linear_ode_unique hlam.ne ht fun s hs => hC s hs.1, sub_zero]

/-- Eq. (2.4.16), boundary case `a = a_c`: `[C]' = S > 0` still gives unbounded growth, so the
boundary belongs to the explosive side. -/
theorem carrier_critical {C : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C S t) :
    Tendsto C atTop atTop := by
  refine (branching_critical (C0 := C 0) hS).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [linear_ode_unique_zero ht fun s hs => hC s hs.1, sub_zero]

/-- Eq. (2.4.17), low pressure: with surface termination (`k_w > 0`), `a_c → ∞` as `[R] → 0⁺`. -/
theorem criticalFactor_tendsto_zero {k2 kg kw : ℝ} (hk2 : 0 < k2) (hkg : 0 ≤ kg) (hkw : 0 < kw) :
    Tendsto (criticalFactor k2 kg kw) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun R : ℝ => kw / k2 * R⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hkw hk2)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hR' : 0 < R := hR
  unfold criticalFactor
  have e : (kg * R ^ 2 + kw) / (k2 * R) = kg / k2 * R + kw / k2 * R⁻¹ := by
    have := hk2.ne'
    have := hR'.ne'
    field_simp_ring
  rw [e]
  have : 0 ≤ kg / k2 * R := by positivity
  linarith

/-- Eq. (2.4.17), high pressure: with three-body gas termination (`k_g > 0`), `a_c → ∞` as
`[R] → ∞`. -/
theorem criticalFactor_tendsto_atTop {k2 kg kw : ℝ} (hk2 : 0 < k2) (hkg : 0 < kg) (hkw : 0 ≤ kw) :
    Tendsto (criticalFactor k2 kg kw) atTop atTop := by
  have h1 : Tendsto (fun R : ℝ => kg / k2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos hkg hk2)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold criticalFactor
  have e : (kg * R ^ 2 + kw) / (k2 * R) = kg / k2 * R + kw / k2 * R⁻¹ := by
    have := hk2.ne'
    have := hR.ne'
    field_simp_ring
  rw [e]
  have : 0 ≤ kw / k2 * R⁻¹ := by positivity
  linarith

/-- The minimum of `a_c` over pressure (arithmetic–geometric mean): `a_c([R]) ≥ 1 + 2√(k_g k_w)/k₂`.
A mixture can therefore explode at some pressure only if its multiplication factor reaches this
value. -/
theorem criticalFactor_ge {k2 kg kw R : ℝ} (hk2 : 0 < k2) (hkg : 0 ≤ kg) (hkw : 0 ≤ kw)
    (hR : 0 < R) :
    1 + 2 * Real.sqrt (kg * kw) / k2 ≤ criticalFactor k2 kg kw R := by
  unfold criticalFactor
  have ha := Real.sq_sqrt hkg
  have hb := Real.sq_sqrt hkw
  have hab : Real.sqrt (kg * kw) = Real.sqrt kg * Real.sqrt kw := Real.sqrt_mul hkg kw
  have key : 2 * Real.sqrt (kg * kw) * R ≤ kg * R ^ 2 + kw := by
    have h1 : Real.sqrt kg ^ 2 * R ^ 2 = kg * R ^ 2 := by rw [ha]
    rw [hab]
    nlinarith [sq_nonneg (Real.sqrt kg * R - Real.sqrt kw), h1, hb]
  have h1 : 2 * Real.sqrt (kg * kw) / k2 = 2 * Real.sqrt (kg * kw) * R / (k2 * R) :=
    (mul_div_mul_right _ _ hR.ne').symm
  rw [h1]
  have h2 : 2 * Real.sqrt (kg * kw) * R / (k2 * R) ≤ (kg * R ^ 2 + kw) / (k2 * R) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right key (inv_nonneg.mpr (by positivity))
  linarith

/-- The minimum is attained where `k_g[R]² = k_w`. -/
theorem criticalFactor_eq_min {k2 kg kw R : ℝ} (hk2 : 0 < k2) (hkg : 0 ≤ kg) (hR : 0 < R)
    (hRk : kg * R ^ 2 = kw) :
    criticalFactor k2 kg kw R = 1 + 2 * Real.sqrt (kg * kw) / k2 := by
  have hs : Real.sqrt (kg * kw) = kg * R := by
    rw [← hRk, show kg * (kg * R ^ 2) = (kg * R) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg hkg hR.le)
  unfold criticalFactor
  rw [hs, ← hRk]
  have := hk2.ne'
  have := hR.ne'
  field_simp_ring

/-- The minimizing concentration is `[R] = √(k_w/k_g)`. -/
theorem criticalFactor_at_min {k2 kg kw : ℝ} (hk2 : 0 < k2) (hkg : 0 < kg) (hkw : 0 < kw) :
    criticalFactor k2 kg kw (Real.sqrt (kw / kg)) = 1 + 2 * Real.sqrt (kg * kw) / k2 := by
  refine criticalFactor_eq_min hk2 hkg.le (Real.sqrt_pos.mpr (div_pos hkw hkg)) ?_
  rw [Real.sq_sqrt (div_nonneg hkw.le hkg.le)]
  have := hkg.ne'
  field_simp_ring

/-- Eqs. (2.4.15)–(2.4.16) and Fig. 2.4.1: for `[R] > 0` the explosion condition `a ≥ a_c([R])`
is the quadratic inequality `k_g[R]² − (a − 1)k₂[R] + k_w ≤ 0`. -/
theorem explosion_iff_quadratic {k2 kg kw a R : ℝ} (hk2 : 0 < k2) (hR : 0 < R) :
    criticalFactor k2 kg kw R ≤ a ↔ kg * R ^ 2 - (a - 1) * k2 * R + kw ≤ 0 := by
  unfold criticalFactor
  have hkR : 0 < k2 * R := mul_pos hk2 hR
  constructor
  · intro h
    have h1 : (kg * R ^ 2 + kw) / (k2 * R) ≤ a - 1 := by linarith
    rw [div_le_iff₀ hkR] at h1
    linarith
  · intro h
    have h1 : (kg * R ^ 2 + kw) / (k2 * R) ≤ a - 1 := by
      rw [div_le_iff₀ hkR]
      linarith
    linarith

/-- The C-shaped boundary of Fig. 2.4.1: if `R₁ ≤ R₂` are the roots of `k_g x² − (a − 1)k₂ x + k_w`
(`k_g > 0`), the mixture is explosive exactly for `R₁ ≤ [R] ≤ R₂`; `R₁` and `R₂` are the first
(lower) and second (upper) explosion limits. -/
theorem explosion_iff_between_limits {k2 kg kw a R R1 R2 : ℝ} (hk2 : 0 < k2) (hkg : 0 < kg)
    (hR : 0 < R) (h12 : R1 ≤ R2)
    (hfac : ∀ x, kg * x ^ 2 - (a - 1) * k2 * x + kw = kg * (x - R1) * (x - R2)) :
    criticalFactor k2 kg kw R ≤ a ↔ R1 ≤ R ∧ R ≤ R2 := by
  rw [explosion_iff_quadratic hk2 hR, hfac R]
  constructor
  · intro h
    have h' : (R - R1) * (R - R2) ≤ 0 := by
      by_contra hc
      push_neg at hc
      have : 0 < kg * ((R - R1) * (R - R2)) := mul_pos hkg hc
      linarith
    constructor
    · by_contra h1
      push_neg at h1
      have : 0 < (R - R1) * (R - R2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · by_contra h2
      push_neg at h2
      have : 0 < (R - R1) * (R - R2) := mul_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg (mul_nonneg hkg.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]

/-- Vieta: the product of the two explosion limits is `R₁R₂ = k_w/k_g`. -/
theorem explosion_limits_product {k2 kg kw a R1 R2 : ℝ} (hkg : kg ≠ 0)
    (hfac : ∀ x, kg * x ^ 2 - (a - 1) * k2 * x + kw = kg * (x - R1) * (x - R2)) :
    R1 * R2 = kw / kg := by
  have h0 := hfac 0
  rw [eq_div_iff hkg]
  linear_combination -h0

end Mechanisms
end LawCP
