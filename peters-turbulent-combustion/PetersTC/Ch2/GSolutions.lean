import PetersTC.Ch1.Averaging

/-!
# Exact solutions of the G-equation (Peters, Sections 2.5, 2.8–2.9, 2.12–2.13, 3.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Explicit level-set fields for a slot-burner flame, a spherical flame with curvature, and two
strained flames in an oscillating counterflow, together with the flame-brush thickness and
two chain rules used to derive flamelet equations.

## Main results

* `SlotBurner.hasDerivAt_x`, `SlotBurner.hasDerivAt_y_pos`, `SlotBurner.hasDerivAt_y_neg`,
  `SlotBurner.gEquation_slope` — the field (2.73) solves the steady G-equation (2.69) with `ℒ = 0`,
  Eqs. (2.70)–(2.72).
* `SlotBurner.G_eq_G₀_iff`, `SlotBurner.tip_ratio`, `SlotBurner.sin_angle` — flame surface, tip, and
  cone angle, Eqs. (2.74)–(2.77).
* `SlotBurner.hasDerivAt_unit_slope` — the curvature of the flame contour, Eq. (2.78).
* `SlotBurner.unitGradient_x`, `SlotBurner.unitGradient_norm`, `SlotBurner.G₂_eq_G₀_iff` — the
  alternative field (2.82) has `|∇G| = 1` and the same flame surface, Eqs. (2.80)–(2.82).
* `spherical_markstein` — implicit solution for a spherical flame with Markstein length,
  Eqs. (2.92)–(2.93).
* `Strained.gEquation`, `Strained.G_eq_G₀_iff`, `Strained.hasDerivAt_front` — strained flames in an
  oscillating counterflow, Eqs. (2.94)–(2.101) and (2.104).
* `Strained.constant_front` — constant strain, Eq. (2.102).
* `Ensemble.flame_position_variance` — the variance of `G` equals the variance of the flame position
  for a linear field, Eqs. (2.129)–(2.132).
* `Brush.hasDerivAt_thicknessSq`, `Brush.thicknessSq_zero`, `Brush.tendsto_thicknessSq`,
  `Brush.sqrt_thicknessSq_zero_init` — the flame brush thickness, Eqs. (2.154)–(2.156).
* `sqrt_one_add_le`, `le_sqrt_one_add` — accuracy of `|∇G| ≈ 1 + |∇F|²/2`, Eq. (2.216).
* `hasDerivAt_twoScale`, `hasFDerivAt_twoScale` — chain rules (2.272)–(2.273); with `Z` in place
  of `G` they are Eq. (3.128).
-/

noncomputable section

namespace PetersTC

open Filter Topology

namespace SlotBurner

/-- Slope `(u² - s_L²)^{1/2}/s_L` of the slot-burner flame, Eq. (2.72). -/
def slope (u sL : ℝ) : ℝ := Real.sqrt (u ^ 2 - sL ^ 2) / sL

/-- The G-field (2.73) of a laminar flame on a slot burner of width `b`. -/
def G (u sL b G₀ x y : ℝ) : ℝ := slope u sL * (|y| - b / 2) + x + G₀

/-- `∂G/∂x = 1`. -/
theorem hasDerivAt_x (u sL b G₀ x y : ℝ) : HasDerivAt (fun x => G u sL b G₀ x y) 1 x :=
  ((hasDerivAt_id x).const_add (slope u sL * (|y| - b / 2))).add_const G₀

/-- `∂G/∂y = slope` for `y > 0`. -/
theorem hasDerivAt_y_pos (u sL b G₀ x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => G u sL b G₀ x y) (slope u sL) y := by
  have h : HasDerivAt (fun y => slope u sL * (y - b / 2) + x + G₀) (slope u sL * 1) y :=
    ((((hasDerivAt_id y).sub_const (b / 2)).const_mul (slope u sL)).add_const x).add_const G₀
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with z hz
  simp only [G, abs_of_pos hz]

/-- `∂G/∂y = -slope` for `y < 0`. -/
theorem hasDerivAt_y_neg (u sL b G₀ x : ℝ) {y : ℝ} (hy : y < 0) :
    HasDerivAt (fun y => G u sL b G₀ x y) (-slope u sL) y := by
  have h : HasDerivAt (fun y => slope u sL * (-y - b / 2) + x + G₀) (slope u sL * (-1)) y :=
    (((((hasDerivAt_id y).neg).sub_const (b / 2)).const_mul (slope u sL)).add_const x).add_const G₀
  rw [mul_neg_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hy] with z hz
  simp only [G, abs_of_neg hz]

/-- Eqs. (2.69)–(2.72) with `ℒ_u = 0`: with `∂G/∂x = 1` and `∂G/∂y = ±slope`, the steady
G-equation `u ∂G/∂x = s_L |∇G|` holds, since `u = s_L (1 + slope²)^{1/2}`. -/
theorem gEquation_slope {u sL : ℝ} (hsL : 0 < sL) (hu : sL ≤ u) :
    u * 1 = sL * Real.sqrt (1 ^ 2 + slope u sL ^ 2) := by
  have hsL0 : sL ≠ 0 := hsL.ne'
  have h0 : 0 ≤ u ^ 2 - sL ^ 2 := by nlinarith
  have hs : 1 ^ 2 + slope u sL ^ 2 = (u / sL) ^ 2 := by
    rw [slope, div_pow, Real.sq_sqrt h0]
    field_simp_ring
  rw [hs, Real.sqrt_sq (div_nonneg (hsL.le.trans hu) hsL.le)]
  field_simp_ring

/-- Eq. (2.74): the flame surface `G = G₀` is `x_f = slope (b/2 - |y_f|)`; at `y_f = 0` this is
the tip height `x₀ = (b/2) slope` of Eq. (2.75). -/
theorem G_eq_G₀_iff {u sL b G₀ x y : ℝ} :
    G u sL b G₀ x y = G₀ ↔ x = slope u sL * (b / 2 - |y|) := by
  simp only [G]
  constructor <;> intro h <;> linear_combination h

/-- Eq. (2.76): `tan α = (b/2)/x₀ = s_L/(u² - s_L²)^{1/2}`. -/
theorem tip_ratio {u sL b : ℝ} (hsL : 0 < sL) (hu : sL < u) (hb : b ≠ 0) :
    b / 2 / (b / 2 * slope u sL) = sL / Real.sqrt (u ^ 2 - sL ^ 2) := by
  have hw : 0 < Real.sqrt (u ^ 2 - sL ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsL0 : sL ≠ 0 := hsL.ne'
  have hw0 : Real.sqrt (u ^ 2 - sL ^ 2) ≠ 0 := hw.ne'
  rw [slope]
  field_simp_ring

/-- Eq. (2.77): if `0 < α < π/2` and `tan α = s_L/(u² - s_L²)^{1/2}`, then `sin α = s_L/u`. -/
theorem sin_angle {u sL α : ℝ} (hsL : 0 < sL) (hu : sL < u) (hα0 : 0 < α)
    (hα : α < Real.pi / 2) (htan : Real.tan α = sL / Real.sqrt (u ^ 2 - sL ^ 2)) :
    Real.sin α = sL / u := by
  have hu0 : 0 < u := hsL.trans hu
  have hw2 : 0 < u ^ 2 - sL ^ 2 := by nlinarith
  have hw : 0 < Real.sqrt (u ^ 2 - sL ^ 2) := Real.sqrt_pos.mpr hw2
  have hc : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hs : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hw.ne'] at htan
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sq_sqrt hw2.le
  have hsq : (Real.sin α * u) ^ 2 = sL ^ 2 := by
    linear_combination (Real.sin α * Real.sqrt (u ^ 2 - sL ^ 2) + sL * Real.cos α) * htan
      - Real.sin α ^ 2 * h2 + sL ^ 2 * h1
  have hsu : Real.sin α * u = sL := by
    rw [← Real.sqrt_sq (mul_nonneg hs.le hu0.le), hsq, Real.sqrt_sq hsL.le]
  rw [eq_div_iff hu0.ne']
  exact hsu

/-- Eq. (2.78): for a contour `x = -F(y)`, the `y`-derivative of the normal component
`F'/(1 + F'²)^{1/2}` is `F''/(1 + F'²)^{3/2}`; the curvature is its negative. -/
theorem hasDerivAt_unit_slope {F' : ℝ → ℝ} {q y : ℝ} (h : HasDerivAt F' q y) :
    HasDerivAt (fun y => F' y / Real.sqrt (1 + F' y ^ 2))
      (q / ((1 + F' y ^ 2) * Real.sqrt (1 + F' y ^ 2))) y := by
  have hpos : 0 < 1 + F' y ^ 2 := by positivity
  have hf : HasDerivAt (fun y => 1 + F' y ^ 2) (2 * F' y * q) y :=
    ((h.pow 2).const_add 1).congr_deriv (by norm_num)
  have hs := hf.sqrt hpos.ne'
  have hspos : 0 < Real.sqrt (1 + F' y ^ 2) := Real.sqrt_pos.mpr hpos
  refine (h.div hs hspos.ne').congr_deriv ?_
  set s := Real.sqrt (1 + F' y ^ 2) with hs_def
  set p := F' y with hp_def
  have hs2 : s ^ 2 = 1 + p ^ 2 := Real.sq_sqrt hpos.le
  have hp2 : p ^ 2 = s ^ 2 - 1 := by linarith
  have hs0 : s ≠ 0 := hspos.ne'
  have e1 : 2 * p * q / (2 * s) = p * q / s := by
    rw [mul_assoc, mul_div_mul_left (p * q) s two_ne_zero]
  rw [e1, ← hs2]
  have e2 : q * s - p * (p * q / s) = q * s - p ^ 2 * q / s := by ring
  rw [e2, hp2]
  field_simp_ring

/-- The field (2.82), normalized so that `|∇G| = 1` (Eq. (2.80)). -/
def G₂ (u sL b G₀ x y : ℝ) : ℝ := Real.sqrt (u ^ 2 - sL ^ 2) / u * (|y| - b / 2) + sL / u * x + G₀

/-- Eq. (2.81), first part: `u ∂G₂/∂x = s_L`. -/
theorem unitGradient_x {u sL : ℝ} (hu : u ≠ 0) : u * (sL / u) = sL := by
  field_simp_ring

/-- Eq. (2.81), second part: `(s_L/u)² + (∂G₂/∂y)² = 1`, where `∂G₂/∂y = ±(u² - s_L²)^{1/2}/u`. -/
theorem unitGradient_norm {u sL : ℝ} (hu : u ≠ 0) (h : sL ^ 2 ≤ u ^ 2) :
    (sL / u) ^ 2 + (Real.sqrt (u ^ 2 - sL ^ 2) / u) ^ 2 = 1 := by
  have h0 : 0 ≤ u ^ 2 - sL ^ 2 := by linarith
  rw [div_pow, div_pow, Real.sq_sqrt h0]
  field_simp_ring

/-- Eq. (2.82): `G₂` has the same flame surface `G = G₀` as the field (2.73). -/
theorem G₂_eq_G₀_iff {u sL b G₀ x y : ℝ} (hsL : 0 < sL) (hu : 0 < u) :
    G₂ u sL b G₀ x y = G₀ ↔ G u sL b G₀ x y = G₀ := by
  have hsL0 : sL ≠ 0 := hsL.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hk : G₂ u sL b G₀ x y - G₀ = sL / u * (G u sL b G₀ x y - G₀) := by
    simp only [G₂, G, slope]
    field_simp_ring
  have hc : sL / u ≠ 0 := div_ne_zero hsL0 hu0
  constructor
  · intro h
    rw [h, sub_self] at hk
    rcases mul_eq_zero.mp hk.symm with h0 | h0
    · exact absurd h0 hc
    · linear_combination h0
  · intro h
    rw [h, sub_self, mul_zero] at hk
    linear_combination hk

end SlotBurner

/-- Eqs. (2.92)–(2.93): a spherical flame with Markstein length `ℒ ≥ 0` obeys
`dr_f/dt = s (1 - 2ℒ/r_f)`. If `r_f > 2ℒ` at all times, then
`s t = r_f - r_{f,0} + 2ℒ ln((r_f - 2ℒ)/(r_{f,0} - 2ℒ))`. -/
theorem spherical_markstein {r : ℝ → ℝ} {s L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ t, HasDerivAt r (s * (1 - 2 * L / r t)) t) (hpos : ∀ t, 2 * L < r t) (t : ℝ) :
    s * t = r t - r 0 + 2 * L * Real.log ((r t - 2 * L) / (r 0 - 2 * L)) := by
  have hg : ∀ τ, HasDerivAt (fun τ => r τ + 2 * L * Real.log (r τ - 2 * L) - s * τ) 0 τ := by
    intro τ
    have h1 : r τ - 2 * L ≠ 0 := (sub_pos.mpr (hpos τ)).ne'
    have h2 : r τ ≠ 0 := by
      have := hpos τ
      have : 0 < r τ := by linarith
      exact this.ne'
    have hlog := ((hr τ).sub_const (2 * L)).log h1
    have hsum := ((hr τ).add (hlog.const_mul (2 * L))).sub ((hasDerivAt_id τ).const_mul s)
    refine hsum.congr_deriv ?_
    field_simp_ring
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hg τ).differentiableAt)
    (fun τ => (hg τ).deriv) t 0
  simp only [mul_zero, sub_zero] at hconst
  have ht : 0 < r t - 2 * L := sub_pos.mpr (hpos t)
  have h0 : 0 < r 0 - 2 * L := sub_pos.mpr (hpos 0)
  rw [Real.log_div ht.ne' h0.ne']
  linear_combination -1 * hconst

namespace Strained

/-- Flame-normal gradient `σ(t) = exp ∫₀ᵗ a`, Eq. (2.99). -/
def sigma (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ τ in (0 : ℝ)..t, a τ)

/-- Flame displacement `F(t) = s_L ∫₀ᵗ σ`, Eq. (2.100). -/
def disp (a : ℝ → ℝ) (s t : ℝ) : ℝ := s * ∫ τ in (0 : ℝ)..t, sigma a τ

/-- The ansatz (2.96), `G = e σ(t) y + F(t) + G₀`, with `e = -1` for the upper flame and
`e = 1` for the lower flame. -/
def G (a : ℝ → ℝ) (s e G₀ y t : ℝ) : ℝ := e * sigma a t * y + disp a s t + G₀

theorem sigma_pos (a : ℝ → ℝ) (t : ℝ) : 0 < sigma a t := Real.exp_pos _

variable {a : ℝ → ℝ}

/-- Eq. (2.98): `d ln σ/dt = a`, that is, `dσ/dt = a σ`. -/
theorem hasDerivAt_sigma (ha : Continuous a) (t : ℝ) :
    HasDerivAt (sigma a) (a t * sigma a t) t :=
  (((ha.integral_hasStrictDerivAt 0 t).hasDerivAt).exp).congr_deriv (mul_comm _ _)

theorem continuous_sigma (ha : Continuous a) : Continuous (sigma a) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sigma ha t).continuousAt

/-- `dF/dt = s_L σ`. -/
theorem hasDerivAt_disp (ha : Continuous a) (s t : ℝ) :
    HasDerivAt (disp a s) (s * sigma a t) t :=
  (((continuous_sigma ha).integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul s

/-- Eqs. (2.94)–(2.97): for `|e| = 1` the ansatz (2.96) solves
`∂G/∂t - a y ∂G/∂y = s_L |∂G/∂y|` (Eq. (2.95)), with `∂G/∂t` and `∂G/∂y` as given. -/
theorem gEquation (ha : Continuous a) {e : ℝ} (he : |e| = 1) (s G₀ y t : ℝ) :
    HasDerivAt (fun t => G a s e G₀ y t) (e * (a t * sigma a t) * y + s * sigma a t) t ∧
      HasDerivAt (fun y => G a s e G₀ y t) (e * sigma a t) y ∧
      (e * (a t * sigma a t) * y + s * sigma a t) - a t * y * (e * sigma a t)
        = s * |e * sigma a t| := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((((hasDerivAt_sigma ha t).const_mul e).mul_const y).add
      (hasDerivAt_disp ha s t)).add_const G₀
  · have h := (((hasDerivAt_id y).const_mul (e * sigma a t)).add_const (disp a s t)).add_const G₀
    rw [mul_one] at h
    exact h
  · rw [abs_mul, he, one_mul, abs_of_pos (sigma_pos a t)]
    ring

/-- Eq. (2.101): the upper flame (`e = -1`) sits at `y_F = F(t)/σ(t)`. -/
theorem G_eq_G₀_iff (s G₀ y t : ℝ) :
    G a s (-1) G₀ y t = G₀ ↔ y = disp a s t / sigma a t := by
  rw [eq_div_iff (sigma_pos a t).ne']
  simp only [G]
  constructor <;> intro h <;> linear_combination -h

/-- Eqs. (2.101) and (2.104): the front position `D = F/σ` obeys `dD/dt + a D = s_L`. -/
theorem hasDerivAt_front (ha : Continuous a) (s t : ℝ) :
    HasDerivAt (fun t => disp a s t / sigma a t) (s - a t * (disp a s t / sigma a t)) t := by
  have hσ0 : sigma a t ≠ 0 := (sigma_pos a t).ne'
  refine ((hasDerivAt_disp ha s t).div (hasDerivAt_sigma ha t) hσ0).congr_deriv ?_
  field_simp_ring

/-- Eq. (2.102): for a constant strain rate `a > 0`, every solution
`D = s_L/a + (D₀ - s_L/a) e^{-at}` of Eq. (2.104) tends to the steady position `s_L/a`. -/
theorem constant_front {a s D₀ : ℝ} (ha : 0 < a) :
    (∀ t, HasDerivAt (fun t => s / a + (D₀ - s / a) * Real.exp (-a * t))
      (s - a * (s / a + (D₀ - s / a) * Real.exp (-a * t))) t) ∧
    Tendsto (fun t => s / a + (D₀ - s / a) * Real.exp (-a * t)) atTop (𝓝 (s / a)) := by
  have ha0 : a ≠ 0 := ha.ne'
  constructor
  · intro t
    have h := (((hasDerivAt_id' (x := t)).const_mul (-a)).exp.const_mul (D₀ - s / a)).const_add
      (s / a)
    refine h.congr_deriv ?_
    field_simp_ring
  · have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -a < 0 by linarith))).const_mul
        (D₀ - s / a)).const_add (s / a)
    rw [mul_zero, add_zero] at h
    exact h

end Strained

namespace Ensemble

variable {Ω : Type*} (E : Ensemble Ω)

/-- Eqs. (2.129)–(2.132): if `G(x) - G₀ = x - x_f` with a random flame position `x_f`, the
fluctuation of `G` at a fixed point is `G' = -(x_f - \overline{x_f})`, so the variance of `G`
equals the variance of the flame position. -/
theorem flame_position_variance (xf : Ω → ℝ) (G₀ x : ℝ) :
    E.fluct (fun ω => G₀ + x - xf ω) = (fun ω => -E.fluct xf ω) ∧
      E.avg (E.fluct (fun ω => G₀ + x - xf ω) * E.fluct (fun ω => G₀ + x - xf ω))
        = E.avg (E.fluct xf * E.fluct xf) := by
  have hmean : E.avg (fun ω => G₀ + x - xf ω) = G₀ + x - E.avg xf := by
    have e : (fun ω => G₀ + x - xf ω) = (fun _ => G₀ + x) - xf := by
      funext ω
      simp
    rw [e, _root_.map_sub, E.avg_const]
  have hfl : E.fluct (fun ω => G₀ + x - xf ω) = fun ω => -E.fluct xf ω := by
    funext ω
    simp only [Ensemble.fluct, hmean]
    ring
  refine ⟨hfl, ?_⟩
  rw [hfl]
  exact congrArg E.avg (funext fun ω => by simp only [Pi.mul_apply]; ring)

end Ensemble

namespace Brush

/-- Squared flame brush thickness (2.155) as a function of the time `θ = t/τ` in units of the
integral time `τ`: `ℓ_{F,t}² = b₂² ℓ² (1 - e^{-c_s θ}) + ℓ_F² e^{-c_s θ}` with
`b₂² = 2a₃a₄/c_s`. -/
def thicknessSq (a3 a4 cs ℓ ℓF θ : ℝ) : ℝ :=
  2 * a3 * a4 / cs * ℓ ^ 2 * (1 - Real.exp (-cs * θ)) + ℓF ^ 2 * Real.exp (-cs * θ)

/-- Eqs. (2.154)–(2.155): `d ℓ_{F,t}²/dθ = 2a₃a₄ℓ² - c_s ℓ_{F,t}²`. -/
theorem hasDerivAt_thicknessSq {a3 a4 cs ℓ ℓF : ℝ} (hcs : cs ≠ 0) (θ : ℝ) :
    HasDerivAt (thicknessSq a3 a4 cs ℓ ℓF)
      (2 * a3 * a4 * ℓ ^ 2 - cs * thicknessSq a3 a4 cs ℓ ℓF θ) θ := by
  have hE := ((hasDerivAt_id' (x := θ)).const_mul (-cs)).exp
  have h := ((hE.const_sub 1).const_mul (2 * a3 * a4 / cs * ℓ ^ 2)).add (hE.const_mul (ℓF ^ 2))
  refine h.congr_deriv ?_
  simp only [thicknessSq]
  field_simp_ring

/-- The initial value in Eq. (2.155) is the laminar flame thickness. -/
theorem thicknessSq_zero (a3 a4 cs ℓ ℓF : ℝ) : thicknessSq a3 a4 cs ℓ ℓF 0 = ℓF ^ 2 := by
  simp [thicknessSq]

/-- Eq. (2.156) and the long-time limit: for `c_s > 0`, `ℓ_{F,t}² → b₂² ℓ²`. -/
theorem tendsto_thicknessSq {a3 a4 cs ℓ ℓF : ℝ} (hcs : 0 < cs) :
    Tendsto (thicknessSq a3 a4 cs ℓ ℓF) atTop (𝓝 (2 * a3 * a4 / cs * ℓ ^ 2)) := by
  have hE : Tendsto (fun θ => Real.exp (-cs * θ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -cs < 0 by linarith))
  have h := ((hE.const_sub 1).const_mul (2 * a3 * a4 / cs * ℓ ^ 2)).add (hE.const_mul (ℓF ^ 2))
  rw [sub_zero, mul_one, mul_zero, add_zero] at h
  exact h

/-- Eq. (2.156): with `ℓ_F = 0`, `ℓ_{F,t} = b₂ ℓ (1 - e^{-c_s θ})^{1/2}` for `b₂, ℓ ≥ 0`. -/
theorem sqrt_thicknessSq_zero_init {a3 a4 cs ℓ θ : ℝ} (hb : 0 ≤ 2 * a3 * a4 / cs) (hℓ : 0 ≤ ℓ) :
    Real.sqrt (thicknessSq a3 a4 cs ℓ 0 θ)
      = Real.sqrt (2 * a3 * a4 / cs) * ℓ * Real.sqrt (1 - Real.exp (-cs * θ)) := by
  have e : thicknessSq a3 a4 cs ℓ 0 θ = 2 * a3 * a4 / cs * ℓ ^ 2 * (1 - Real.exp (-cs * θ)) := by
    simp [thicknessSq]
  rw [e, Real.sqrt_mul (mul_nonneg hb (sq_nonneg ℓ)), Real.sqrt_mul hb, Real.sqrt_sq hℓ]

end Brush

/-- Eq. (2.216), upper bound: `(1 + q)^{1/2} ≤ 1 + q/2` for `q ≥ 0`, with `q = |∇F|²`. -/
theorem sqrt_one_add_le {q : ℝ} (hq : 0 ≤ q) : Real.sqrt (1 + q) ≤ 1 + q / 2 :=
  calc Real.sqrt (1 + q) ≤ Real.sqrt ((1 + q / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
    _ = 1 + q / 2 := Real.sqrt_sq (by linarith)

/-- Eq. (2.216), lower bound: `1 + q/2 - q²/8 ≤ (1 + q)^{1/2}` for `0 ≤ q ≤ 8`, so the error of
the expansion is at most `q²/8`. -/
theorem le_sqrt_one_add {q : ℝ} (hq : 0 ≤ q) (hq8 : q ≤ 8) :
    1 + q / 2 - q ^ 2 / 8 ≤ Real.sqrt (1 + q) := by
  by_cases h : 1 + q / 2 - q ^ 2 / 8 ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  · push_neg at h
    calc 1 + q / 2 - q ^ 2 / 8 = Real.sqrt ((1 + q / 2 - q ^ 2 / 8) ^ 2) :=
          (Real.sqrt_sq h.le).symm
      _ ≤ Real.sqrt (1 + q) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (pow_nonneg hq 3) (sub_nonneg.mpr hq8)])

/-- Eq. (2.272): for `ψ(ζ, τ)` with `ζ = ε⁻¹ (G(t) - G₀)` and `τ = ε⁻² t`,
`dψ/dt = ε⁻¹ (dG/dt) ∂ψ/∂ζ + ε⁻² ∂ψ/∂τ`. -/
theorem hasDerivAt_twoScale {ψ : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {Gt ε G₀ t pζ pτ : ℝ}
    (hψ : HasFDerivAt ψ (pζ • ContinuousLinearMap.fst ℝ ℝ ℝ + pτ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ε⁻¹ * (G t - G₀), ε⁻¹ ^ 2 * t))
    (hG : HasDerivAt G Gt t) :
    HasDerivAt (fun t => ψ (ε⁻¹ * (G t - G₀), ε⁻¹ ^ 2 * t))
      (ε⁻¹ * Gt * pζ + ε⁻¹ ^ 2 * pτ) t := by
  have hpath : HasDerivAt (fun t => (ε⁻¹ * (G t - G₀), ε⁻¹ ^ 2 * t)) (ε⁻¹ * Gt, ε⁻¹ ^ 2 * 1) t :=
    ((hG.sub_const G₀).const_mul ε⁻¹).prod ((hasDerivAt_id' (x := t)).const_mul (ε⁻¹ ^ 2))
  refine (hψ.comp_hasDerivAt t hpath).congr_deriv ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Eq. (2.273): for `ψ(ζ, ξ)` with `ζ = ε⁻¹ (G(x) - G₀)` and `ξ = x`, the spatial derivative is
`ψ'(ε⁻¹ ∇G, id)`, that is, `∇ = ε⁻¹ ∇G ∂/∂ζ + ∇_ξ`. -/
theorem hasFDerivAt_twoScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ × E → ℝ} {ψ' : ℝ × E →L[ℝ] ℝ} {G : E → ℝ} {G' : E →L[ℝ] ℝ} {ε G₀ : ℝ} {x : E}
    (hψ : HasFDerivAt ψ ψ' (ε⁻¹ * (G x - G₀), x)) (hG : HasFDerivAt G G' x) :
    HasFDerivAt (fun y => ψ (ε⁻¹ * (G y - G₀), y))
      (ψ'.comp ((ε⁻¹ • G').prod (ContinuousLinearMap.id ℝ E))) x := by
  obtain ⟨p, hp⟩ : ∃ p : E → ℝ × E, p = fun y => (ε⁻¹ * (G y - G₀), y) := ⟨_, rfl⟩
  have hψ' : HasFDerivAt ψ ψ' (p x) := by
    rw [hp]
    exact hψ
  have hpath : HasFDerivAt p ((ε⁻¹ • G').prod (ContinuousLinearMap.id ℝ E)) x := by
    rw [hp]
    exact ((hG.sub_const G₀).const_mul ε⁻¹).prod (hasFDerivAt_id x)
  have h := hψ'.comp x hpath
  rw [hp] at h
  exact h

end PetersTC
