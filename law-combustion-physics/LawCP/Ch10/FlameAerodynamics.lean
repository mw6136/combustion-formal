import LawCP.Ch08.LimitPhenomena
import LawCP.Ch09.AsymptoticStructure

/-!
# Aerodynamics of laminar flames (Law, Chapter 10)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes exact results of Chapter 10:

* Section 10.2 (hydrodynamic stretch): the method of characteristics for the slope equation
  (10.2.12)–(10.2.18), the corner time for a sinusoidal flame (10.2.19), the corner speed
  (10.2.21), the speed of a wrinkled flame (10.2.22)–(10.2.23), and the stretch rates of the
  stagnation, spherical, and conical flames (10.2.36), (10.2.38), and (10.2.40).
* Section 10.4 (flame stretch, integral analysis): the equidiffusive stretched flame is
  adiabatic (10.4.5)–(10.4.11); the exact solution of the integral relations
  (10.4.12)–(10.4.17), giving `A_u/A_M = 1 + (1/Le − 1)Ka` and the flame temperature
  (10.4.19)–(10.4.20) and (10.4.26); the sign of `T_b − T_ad` (10.4.27); the flux relation
  `f̃_u² ln f̃_u² = 2σ°` of (10.4.21) and (10.4.28), and its extinction turning point; the
  downstream flux (10.4.29); the purely curved flame: the diffusion lengths (10.4.36), which the
  book states by analogy with the stretched flame, in corrected form (`ℓ̃_T/ℓ̃_M = 1`, where the
  book prints `Le`, the value of the dimensional ratio `ℓ_T/ℓ_M`; see the corrigendum in the
  README), and the burning fluxes (10.4.37)–(10.4.40); and the asymptotic counterflow flame
  (10.4.46)–(10.4.62).
* Sections 10.6–10.9: the Markstein length (10.6.1)–(10.6.3); stretch combined with heat loss
  (10.6.5)–(10.6.7); the shape equation of Bunsen flames, its critical points and the regimes of
  normal, inverted and open-tipped flames (10.7.4)–(10.7.9); the printed dispersion relation of
  flame-front instability (10.9.27)–(10.9.28), the Landau–Darrieus growth rate (10.9.29), the
  cutoff wavenumbers, the Markstein-number threshold, and the pulsating-instability threshold
  `4(1 + √3) ≈ 10.9`.

Sections 10.3, 10.5, and 10.8 are phenomenological or computational. The dispersion relation
(10.9.27)–(10.9.28) is used here as printed. `LawCP.Ch10.Formulation` derives it from the
stability problem (`normal_mode_dispersion`): the printed `ω̂` coefficient lacks the factor
`1 + (1 − Ma°)ℓ̂k̂`, but the constant term, and with it the stability boundaries, agree with the
derived relation (`dispersion_constant_term`; see the corrigendum in the README).

## Main results

* `characteristics` — the implicit solution `g = g_o(x − c(g)t)` satisfies the slope equation
  `g_t + c(g)g_x = 0` wherever `1 + g_o'c'(g)t ≠ 0`, Eqs. (10.2.12)–(10.2.18).
* `corner_time_sine` — for `ĝ_o = sin x̂` the corner forms at `t̂* = 1`, Eq. (10.2.19).
* `wrinkled_flame_speed` — `s̃_T = (1 + f̂'²)^{1/2} ≥ 1`, with equality only for a flat flame,
  Eqs. (10.2.22)–(10.2.23).
* `equidiffusive_stretched_flame` — with `Le = 1` the stretched flame burns at the adiabatic
  flame temperature, Eqs. (10.4.5)–(10.4.11).
* `stretched_flame_response` — `A_u/A_M = 1 + (1/Le − 1)Ka = 1 + S` and
  `c_p(T_b − T_u) = (1 + S)Y_uq_c`, with `S = (1/Le − 1)Ka = S°/f̃_u²`, Eqs. (10.4.12)–(10.4.20)
  and (10.4.26).
* `stretched_extinction` — a flame with `f̃_u² ln f̃_u² = 2σ°` exists only for `−2σ° ≤ e^{−1}`,
  and `f̃_E = e^{−1/2}` at the turning point, Eq. (10.4.28).
* `pure_curvature_lengths` — a flame without stretch has `ℓ_T/ℓ_M = Le` and `ℓ̃_T/ℓ̃_M = 1`
  (the book prints `Le`), and `ℓ̃_T = ℓ̃_M = 1` when its flux is the unstretched one,
  Eq. (10.4.36).
* `counterflow_flame_temperature` — `T̃_f − T̃_u = e^{(1−Le)ỹ_f²/2}I(ỹ_f;1)/[Le I(ỹ_f;Le)]`,
  Eqs. (10.4.58), (10.4.60), and (10.4.61).
* `counterflow_eigenvalue` — the reaction-zone eigenvalue `Λ = s²`, Eq. (10.4.62).
* `markstein_length` — `s_b = s_b° + L_bκ` with `L_b = (Ma° − 1)ℓ_T°/α°`, Eqs. (10.6.1)–(10.6.3).
* `bunsen_shape_equation` — the shape equation `dg̃/dx̃ = w³(w − ṽ)/(w − Ma°ṽ)` of Bunsen flames,
  Eq. (10.7.4).
* `dispersion_root` — `ω̂ = [(1 + q̃)/(2 + q̃)](−k̂ + D^{1/2})` solves the dispersion relation as
  printed, Eqs. (10.9.27)–(10.9.28).
* `landau_darrieus` — the Landau–Darrieus growth rate is positive for every `q̃ > 0` and `k̂ > 0`,
  Eq. (10.9.29).
* `pulsating_threshold` — `10.9 < 4(1 + √3) < 10.93` (Section 10.9.3).
-/

namespace LawCP.Aerodynamics

open Real Filter Topology Set LawCP.Limit LawCP.Asymptotic

/-- `a < b/c ↔ ac < b` for `c > 0`. -/
theorem lt_div_iff_of_pos {a b c : ℝ} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hc' : c ≠ 0 := hc.ne'
  have h : b / c * c = b := by field_simp_ring
  constructor
  · intro h1
    have h2 := mul_lt_mul_of_pos_right h1 hc
    rwa [h] at h2
  · intro h1
    rw [← h] at h1
    exact lt_of_mul_lt_mul_right h1 hc.le

/-- `a/c < b ↔ a < bc` for `c > 0`. -/
theorem div_lt_iff_of_pos {a b c : ℝ} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  have hc' : c ≠ 0 := hc.ne'
  have h : a / c * c = a := by field_simp_ring
  constructor
  · intro h1
    have h2 := mul_lt_mul_of_pos_right h1 hc
    rwa [h] at h2
  · intro h1
    rw [← h] at h1
    exact lt_of_mul_lt_mul_right h1 hc.le

/-! ### Section 10.2: hydrodynamic stretch -/

/-- The characteristic speed `c(g) = g/(1 + g²)^{1/2}` of (10.2.12)–(10.2.13) has the derivative
`c'(g) = 1/[(1 + g²)(1 + g²)^{1/2}] = (1 + g²)^{−3/2}`. -/
theorem hasDerivAt_char_speed (g : ℝ) :
    HasDerivAt (fun g => g / Real.sqrt (1 + g ^ 2))
      (1 / ((1 + g ^ 2) * Real.sqrt (1 + g ^ 2))) g := by
  have hpos : 0 < 1 + g ^ 2 := by positivity
  have hsq : HasDerivAt (fun g : ℝ => 1 + g ^ 2) (2 * g) g := by
    simpa using (hasDerivAt_pow 2 g).const_add 1
  have hs : HasDerivAt (fun g => Real.sqrt (1 + g ^ 2)) (2 * g / (2 * Real.sqrt (1 + g ^ 2))) g :=
    hsq.sqrt hpos.ne'
  have hspos : 0 < Real.sqrt (1 + g ^ 2) := Real.sqrt_pos.mpr hpos
  refine ((hasDerivAt_id' g).div hs hspos.ne').congr_deriv ?_
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (1 + g ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 + g ^ 2 := by
    rw [hsdef]
    exact Real.sq_sqrt hpos.le
  have hs0 : s ≠ 0 := by
    rw [hsdef]
    exact hspos.ne'
  rw [← hsdef]
  have e1 : (1 * s - g * (2 * g / (2 * s))) / s ^ 2 = (s ^ 2 - g ^ 2) / s ^ 3 := by
    field_simp_ring
  rw [e1, hs2, show 1 + g ^ 2 - g ^ 2 = (1 : ℝ) by ring, ← hs2]
  ring

/-- Eqs. (10.2.12)–(10.2.18), the method of characteristics. Let `c(g) = g/(1 + g²)^{1/2}` and let `g(x, t)`
satisfy the implicit relation `g = g_o(x − c(g)t)` (10.2.17), with partial derivatives `g_x` and `g_t` at
`(x, t)`. Differentiating the relation in `x` and in `t` gives `g_x[1 + g_o'c'(g)t] = g_o'` and
`g_t[1 + g_o'c'(g)t] = −g_o'c(g)`, so wherever `1 + g_o'(ξ)t/(1 + g²)^{3/2} ≠ 0` the slope equation
`g_t + c(g)g_x = 0` (10.2.12) holds; the solution ceases to be single valued where this factor
vanishes, which gives the corner time (10.2.19). -/
theorem characteristics {g : ℝ → ℝ → ℝ} {go go' : ℝ → ℝ} {x t gx gt : ℝ}
    (hgo : ∀ ξ, HasDerivAt go (go' ξ) ξ)
    (hrel : ∀ x t, g x t = go (x - g x t / Real.sqrt (1 + g x t ^ 2) * t))
    (hx : HasDerivAt (fun x => g x t) gx x) (ht : HasDerivAt (fun t => g x t) gt t)
    (hne : 1 + go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2))) * t ≠ 0) :
    gt + g x t / Real.sqrt (1 + g x t ^ 2) * gx = 0 := by
  have hc := hasDerivAt_char_speed (g x t)
  have i1 : HasDerivAt (fun x => g x t / Real.sqrt (1 + g x t ^ 2))
      (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gx) x := by
    have h := hc.comp x hx
    exact h
  have i2 : HasDerivAt (fun x => x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
      (1 - 1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gx * t) x :=
    (hasDerivAt_id' x).sub (i1.mul_const t)
  have i3 : HasDerivAt (fun x => go (x - g x t / Real.sqrt (1 + g x t ^ 2) * t))
      (go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (1 - 1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gx * t)) x :=
    (hgo _).comp x i2
  have ex : (fun x => g x t) = fun x => go (x - g x t / Real.sqrt (1 + g x t ^ 2) * t) :=
    funext fun x => hrel x t
  have i3' : HasDerivAt (fun x => g x t)
      (go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (1 - 1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gx * t)) x := by
    rw [ex]
    exact i3
  have hX := hx.unique i3'
  have j1 : HasDerivAt (fun t => g x t / Real.sqrt (1 + g x t ^ 2))
      (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gt) t := hc.comp t ht
  have j2 : HasDerivAt (fun t => x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
      (0 - (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gt * t
        + g x t / Real.sqrt (1 + g x t ^ 2) * 1)) t :=
    (hasDerivAt_const t x).sub (j1.mul (hasDerivAt_id' t))
  have j3 : HasDerivAt (fun t => go (x - g x t / Real.sqrt (1 + g x t ^ 2) * t))
      (go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (0 - (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gt * t
          + g x t / Real.sqrt (1 + g x t ^ 2) * 1))) t :=
    (hgo _).comp t j2
  have et : (fun t => g x t) = fun t => go (x - g x t / Real.sqrt (1 + g x t ^ 2) * t) :=
    funext fun t => hrel x t
  have j3' : HasDerivAt (fun t => g x t)
      (go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (0 - (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2)) * gt * t
          + g x t / Real.sqrt (1 + g x t ^ 2) * 1))) t := by
    rw [et]
    exact j3
  have hT := ht.unique j3'
  have key : (gt + g x t / Real.sqrt (1 + g x t ^ 2) * gx)
      * (1 + go' (x - g x t / Real.sqrt (1 + g x t ^ 2) * t)
        * (1 / ((1 + g x t ^ 2) * Real.sqrt (1 + g x t ^ 2))) * t) = 0 := by
    linear_combination hT + g x t / Real.sqrt (1 + g x t ^ 2) * hX
  exact (mul_eq_zero.mp key).resolve_right hne

/-- Eq. (10.2.19) for `f̂_o = −cos x̂`, `ĝ_o = sin x̂`: wherever the characteristics converge (`cos x̂ < 0`),
`−(1 + ĝ_o²)^{3/2}/(dĝ_o/dx̂) ≥ 1`, so the corner forms at `t̂* = 1`. -/
theorem corner_time_sine (x : ℝ) (hx : Real.cos x < 0) :
    1 ≤ (1 + Real.sin x ^ 2) * Real.sqrt (1 + Real.sin x ^ 2) / -Real.cos x := by
  have h1 : 1 ≤ 1 + Real.sin x ^ 2 := by nlinarith [sq_nonneg (Real.sin x)]
  have h2 : 1 ≤ Real.sqrt (1 + Real.sin x ^ 2) := by
    have h := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at h
  have h3 : -Real.cos x ≤ 1 := by linarith [Real.neg_one_le_cos x]
  rw [one_le_div (by linarith : (0 : ℝ) < -Real.cos x)]
  nlinarith

/-- Eq. (10.2.19), the minimum: at `x̂ = π` the bound of `corner_time_sine` is attained, `t̂* = 1`. -/
theorem corner_time_sine_at_pi :
    (1 + Real.sin π ^ 2) * Real.sqrt (1 + Real.sin π ^ 2) / -Real.cos π = 1 := by
  simp [Real.sin_pi, Real.cos_pi]

/-- Eqs. (10.2.20)–(10.2.21): integrating `−v*ĝ_ξ + [(1 + ĝ²)^{1/2}]_ξ = 0` across the corner gives
`v* = [(1 + ĝ₊²)^{1/2} − (1 + ĝ₋²)^{1/2}]/(ĝ₊ − ĝ₋)`; for a symmetric corner, `ĝ₋ = −ĝ₊`, the corner is
stationary. -/
theorem corner_speed {v gp gm : ℝ} (hg : gp - gm ≠ 0)
    (hjump : -v * (gp - gm) + (Real.sqrt (1 + gp ^ 2) - Real.sqrt (1 + gm ^ 2)) = 0) :
    v = (Real.sqrt (1 + gp ^ 2) - Real.sqrt (1 + gm ^ 2)) / (gp - gm) ∧
      (gm = -gp → v = 0) := by
  have hv : v = (Real.sqrt (1 + gp ^ 2) - Real.sqrt (1 + gm ^ 2)) / (gp - gm) := by
    rw [eq_div_iff hg]
    linear_combination -hjump
  refine ⟨hv, fun h => ?_⟩
  rw [hv, h, neg_sq, sub_self, zero_div]

/-- Eqs. (10.2.22)–(10.2.23): for a steady flame `Ĝ = ŷ − f̂(x̂)` in the uniform flow `s̃_T ĵ`, the G-equation
`s̃_T ∂Ĝ/∂ŷ = |∇̂Ĝ|` gives `s̃_T = (1 + f̂'²)^{1/2} ≥ 1`, with equality only for a flat flame. -/
theorem wrinkled_flame_speed {sT p : ℝ} (hG : sT * 1 = Real.sqrt ((-p) ^ 2 + 1 ^ 2)) :
    sT = Real.sqrt (1 + p ^ 2) ∧ 1 ≤ sT ∧ (sT = 1 ↔ p = 0) := by
  have hs : sT = Real.sqrt (1 + p ^ 2) := by
    rw [mul_one] at hG
    rw [hG, neg_sq, one_pow, add_comm]
  have h1 : 1 ≤ 1 + p ^ 2 := by nlinarith [sq_nonneg p]
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]
    have h := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at h
  · constructor
    · intro h
      have h2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
      rw [← hs, h] at h2
      have h3 : p ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
    · intro h
      rw [hs, h]
      simp

/-- Eqs. (10.2.35)–(10.2.36): for the stagnation flow `v = [ax/(k + 1), −ay]` (`k = 0, 1` for planar and
axisymmetric flow) the planar flame has `∇_t · v_{s,t} = r^{−k} d[r^k · ar/(k + 1)]/dr = a`, so `κ = a`. -/
theorem stagnation_stretch (a : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => r ^ k * (a * r / (k + 1))) (a * r ^ k) r ∧ 1 / r ^ k * (a * r ^ k) = a := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have e : (fun r : ℝ => r ^ k * (a * r / (k + 1))) = fun r => a / (k + 1) * r ^ (k + 1) := by
    funext r
    rw [pow_succ]
    ring
  constructor
  · rw [e]
    have h := (hasDerivAt_pow (k + 1) r).const_mul (a / ((k : ℝ) + 1))
    rw [Nat.add_sub_cancel] at h
    refine h.congr_deriv ?_
    push_cast
    field_simp_ring
  · field_simp_ring

/-- Eq. (10.2.38): for a spherical flame of radius `R_f(t)`, `κ = (1/A)dA/dt` with `A = 4πR_f²` is
`κ = (2/R_f)dR_f/dt`. This holds for expanding and imploding flames alike (`κ < 0` when
`dR_f/dt < 0`, as for the negatively stretched inward flame of Section 10.3.3). The printed
`κ = ±(2/R_f)dR_f/dt`, with `−` for inward flames, takes `V_f·n = dR_f/dt` also for the inward
normal, where `V_f·n = −dR_f/dt`; it agrees with this result only if `dR_f/dt` is read as the
speed. -/
theorem spherical_stretch {R R' : ℝ → ℝ} {t : ℝ} (hR : HasDerivAt R (R' t) t) (hR0 : 0 < R t) :
    HasDerivAt (fun t => Real.log (4 * π * R t ^ 2)) (2 / R t * R' t) t := by
  have hπ := Real.pi_ne_zero
  have hr := hR0.ne'
  have h1 : HasDerivAt (fun t => R t ^ 2) (2 * R t * R' t) t :=
    (hR.pow 2).congr_deriv (by norm_num)
  have hne : 4 * π * R t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hπ) (pow_ne_zero 2 hr)
  exact ((h1.const_mul (4 * π)).log hne).congr_deriv (by field_simp_ring)

/-- Eqs. (10.2.39)–(10.2.40): for a conical flame with constant `w` and `α`, `∂(rw cos α)/∂r = w cos α` and
the `z`-derivative vanishes, so `κ = −(sin α/r)w cos α = −w sin 2α/(2R_f)`. -/
theorem bunsen_cone_stretch {w α r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => r * w * Real.cos α) (w * Real.cos α) r ∧
      -(Real.sin α / r) * (w * Real.cos α) - Real.cos α * 0 = -(w * Real.sin (2 * α)) / (2 * r) := by
  refine ⟨(((hasDerivAt_id' r).mul_const w).mul_const (Real.cos α)).congr_deriv (by ring), ?_⟩
  rw [Real.sin_two_mul]
  field_simp_ring

/-! ### Section 10.4.1: the stretched planar flame (integral analysis) -/

/-- Eqs. (10.4.5)–(10.4.11): with `Le = 1` (`λ = c_pρD`) and `A_M = A_u`, the preheat-zone balances (10.4.5),
(10.4.8) and the reaction-zone balances (10.4.6), (10.4.9) give `c_p(dT/dx) + q_c(dY/dx) = 0` at `x_f⁻`, so
the overall balances (10.4.7) and (10.4.10) are conservative and `c_p(T_b − T_u) = q_cY_u`: the
equidiffusive stretched flame burns at the adiabatic flame temperature. -/
theorem equidiffusive_stretched_flame {m cp Tb Tu lam dT Au Ab qc R Yu ρD dY AM : ℝ}
    (h45 : m * cp * (Tb - Tu) - lam * dT * Au = 0) (h46 : lam * dT = qc * R)
    (h48 : m * Yu + ρD * dY * AM = 0) (h49 : ρD * dY = -R)
    (hLe : lam = cp * ρD) (hAM : AM = Au) (hm : m ≠ 0) (hρD : ρD ≠ 0) :
    m * cp * (Tb - Tu) + lam * dT * (Ab - Au) = Ab * qc * R ∧
      m * Yu - ρD * dY * (Ab - AM) = Ab * R ∧
      cp * dT + qc * dY = 0 ∧ cp * (Tb - Tu) = qc * Yu := by
  have key1 : ρD * (cp * dT + qc * dY) = 0 := by
    linear_combination -dT * hLe + h46 + qc * h49
  have key2 : m * (cp * (Tb - Tu) - qc * Yu) = 0 := by
    linear_combination h45 + Au * h46 - qc * h48 + qc * AM * h49 - qc * R * hAM
  refine ⟨by linear_combination h45 + Ab * h46, by linear_combination h48 - Ab * h49,
    (mul_eq_zero.mp key1).resolve_left hρD, ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp key2).resolve_left hm)

/-- Eqs. (10.4.12)–(10.4.20) and (10.4.26), solved exactly. With `f_uℓ_T = λ/c_p` (10.4.12),
`λ(T_b − T_u) = q_cRℓ_T` (10.4.13), `f_uℓ_MA_u = ρDA_M` (10.4.14), `ρDY_u = Rℓ_M` (10.4.15), the geometric
relation `(A_b − A_u)ℓ_M = (A_b − A_M)ℓ_T` (10.4.16), `Ka = 1 − A_u/A_b` (10.4.17) and `Le = (λ/c_p)/ρD`:
`ℓ_T/ℓ_M = Le A_u/A_M`, `A_u/A_M = 1 + (1/Le − 1)Ka = 1 + S` (10.4.19), and
`c_p(T_b − T_u) = (1 + S)Y_uq_c` (10.4.26), that is, `T̃_b − T̃_b° = S` (10.4.20), with
`S = (1/Le − 1)Ka = S°/f̃_u²`. -/
theorem stretched_flame_response {fu lT lM k ρD lam cp Tb Tu qc R Yu AM Au Ab Ka Le : ℝ}
    (h12 : fu * lT = k) (h13 : lam * (Tb - Tu) = qc * R * lT) (h14 : fu * lM * Au = ρD * AM)
    (h15 : ρD * Yu = R * lM) (h16 : (Ab - Au) * lM = (Ab - AM) * lT) (h17 : Ka = 1 - Au / Ab)
    (hlam : lam = cp * k) (hLe : Le * ρD = k)
    (hfu : fu ≠ 0) (hlM : lM ≠ 0) (hk : k ≠ 0) (hρD : ρD ≠ 0) (hAM : AM ≠ 0) (hAb : Ab ≠ 0)
    (hLe0 : Le ≠ 0) :
    lT / lM = Le * (Au / AM) ∧ Au / AM = 1 + (1 / Le - 1) * Ka ∧
      cp * (Tb - Tu) = (1 + (1 / Le - 1) * Ka) * Yu * qc := by
  have r1 : lT * ρD * AM = k * lM * Au := by
    have key : fu * (lT * ρD * AM - k * lM * Au) = 0 := by
      linear_combination ρD * AM * h12 - k * h14
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hfu)
  have r2 : lT * AM = Le * lM * Au := by
    have key : ρD * (lT * AM - Le * lM * Au) = 0 := by
      linear_combination r1 - lM * Au * hLe
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hρD)
  have r3 : (Ab - Au) * AM = Le * Au * (Ab - AM) := by
    have key : lM * ((Ab - Au) * AM - Le * Au * (Ab - AM)) = 0 := by
      linear_combination AM * h16 + (Ab - AM) * r2
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hlM)
  have r4 : cp * (Tb - Tu) * AM = qc * Yu * Au := by
    have key : k * lM * (cp * (Tb - Tu) * AM - qc * Yu * Au) = 0 := by
      linear_combination -(lM * AM * (Tb - Tu)) * hlam + lM * AM * h13 - qc * AM * lT * h15
        + qc * Yu * r1
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero hk hlM))
  have hA : Au / AM = 1 + (1 / Le - 1) * Ka := by
    rw [h17]
    have key : Le * AM * Ab * (Au / AM - (1 + (1 / Le - 1) * (1 - Au / Ab)))
        = Le * Au * Ab - AM * (Le * Ab + (1 - Le) * (Ab - Au)) := by
      field_simp_ring
    have h0 : Le * Au * Ab - AM * (Le * Ab + (1 - Le) * (Ab - Au)) = 0 := by
      linear_combination -r3
    rw [h0] at key
    have h1 := (mul_eq_zero.mp key).resolve_left (mul_ne_zero (mul_ne_zero hLe0 hAM) hAb)
    linear_combination h1
  refine ⟨?_, hA, ?_⟩
  · rw [show Le * (Au / AM) = Le * Au / AM by ring, div_eq_div_iff hlM hAM]
    linear_combination r2
  · rw [← hA]
    have key : cp * (Tb - Tu) - Au / AM * Yu * qc
        = (cp * (Tb - Tu) * AM - qc * Yu * Au) / AM := by
      field_simp_ring
    rw [r4, sub_self, zero_div] at key
    exact sub_eq_zero.mp key

/-- Eq. (10.4.27): for `Le > 0` the stretch–nonequidiffusion parameter `S = (1/Le − 1)Ka` is positive (so that
`T_b > T_ad`) exactly when `Ka > 0, Le < 1` or `Ka < 0, Le > 1`. -/
theorem stretch_temperature_sign {Le Ka : ℝ} (hLe : 0 < Le) :
    0 < (1 / Le - 1) * Ka ↔ (0 < Ka ∧ Le < 1) ∨ (Ka < 0 ∧ 1 < Le) := by
  have hLe' : Le ≠ 0 := hLe.ne'
  have hS : (1 / Le - 1) * Ka = (1 - Le) * Ka / Le := by field_simp_ring
  rw [hS]
  constructor
  · intro h
    have h1 : 0 < (1 - Le) * Ka := by
      have h2 := mul_pos h hLe
      have e : (1 - Le) * Ka / Le * Le = (1 - Le) * Ka := by
        field_simp_ring
      rwa [e] at h2
    rcases mul_pos_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hb, by linarith⟩
    · exact Or.inr ⟨hb, by linarith⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact div_pos (mul_pos (by linarith) ha) hLe
    · exact div_pos (mul_pos_of_neg_of_neg (by linarith) ha) hLe

/-- Eqs. (10.4.21) and (10.4.28): if the Arrhenius factor gives `f̃_u² = exp[Ze°(T̃_b − T̃_b°)]` and
`T̃_b − T̃_b° = S°/f̃_u²` (10.4.20), then `f̃_u² ln f̃_u² = 2σ°` with `σ° = (Ze°/2)S°` (10.4.23). -/
theorem stretched_flux_relation {f Ze dTb So : ℝ} (hf : 0 < f)
    (hA : f ^ 2 = Real.exp (Ze * dTb)) (hT : dTb = So / f ^ 2) :
    f ^ 2 * Real.log (f ^ 2) = 2 * (Ze / 2 * So) := by
  have hf2 : f ^ 2 ≠ 0 := (pow_pos hf 2).ne'
  have hl : Real.log (f ^ 2) = Ze * dTb := by rw [hA, Real.log_exp]
  rw [hl, hT]
  linear_combination (Ze * So) * mul_inv_cancel₀ hf2

/-- Eq. (10.4.28) and Figure 8.4.2: a flame with `f̃_u² ln f̃_u² = 2σ°` exists only for `−2σ° ≤ e^{−1}`; at the
extinction turning point `−2σ°_E = e^{−1}` and `f̃_E = e^{−1/2}`. -/
theorem stretched_extinction {f σ : ℝ} (hf : 0 < f) (h : f ^ 2 * Real.log (f ^ 2) = 2 * σ) :
    -(2 * σ) ≤ Real.exp (-1) ∧ (-(2 * σ) = Real.exp (-1) → f = Real.exp (-1 / 2)) := by
  have hf2 : 0 < f ^ 2 := pow_pos hf 2
  have hθ : -Real.log (f ^ 2) * Real.exp (-(-Real.log (f ^ 2))) = -(2 * σ) := by
    rw [neg_neg, Real.exp_log hf2]
    linear_combination -h
  have hfθ : f ^ 2 = Real.exp (-(-Real.log (f ^ 2))) := by
    rw [neg_neg, Real.exp_log hf2]
  obtain ⟨h1, h2⟩ := extinction_turning_point hf hθ hfθ
  exact ⟨h1, fun hE => (h2 hE).2⟩

/-- Eq. (10.4.29): continuity `f_uA_u = f_bA_b` with `Ka = 1 − A_u/A_b` gives `f̃_b = f̃_u(1 − Ka)`. -/
theorem downstream_flux {fu fb Au Ab Ka f0 : ℝ} (hAb : Ab ≠ 0) (hf0 : f0 ≠ 0)
    (hm : fu * Au = fb * Ab) (hKa : Ka = 1 - Au / Ab) : fb / f0 = fu / f0 * (1 - Ka) := by
  rw [hKa]
  have key : fb / f0 - fu / f0 * (1 - (1 - Au / Ab)) = (fb * Ab - fu * Au) / (f0 * Ab) := by
    field_simp_ring
  rw [hm, sub_self, zero_div] at key
  exact sub_eq_zero.mp key

/-! ### Section 10.4.2: pure curvature -/

/-- Eq. (10.4.36), corrected. Let a flame without stretch have preheat-zone balances of the form
of (10.4.12) and (10.4.14) with `A_M = A_u`, `fℓ_T = λ/c_p` and `fℓ_M = ρD` with a single burning
flux `f`, and let the reference flame have `f°ℓ_T° = λ/c_p` and `f°ℓ_M° = ρD`. Then
`ℓ_T/ℓ_M = Le` and `ℓ̃_T/ℓ̃_M = 1`, with `ℓ̃_T = ℓ_T/ℓ_T°` and `ℓ̃_M = ℓ_M/ℓ_M°`, as (10.4.19)
gives at `S° = 0`; and `ℓ̃_T = ℓ̃_M = 1` when `f = f°`. For the stationary spherical flame the
gradients at `R_f⁻` act over the sheet area `A_b`, so `f` is the downstream flux `f_b`, and
`f̃_b = 1` (10.4.38) gives `ℓ̃_T = 1`. The book prints `ℓ̃_T/ℓ̃_M = Le`, the value of the
dimensional ratio `ℓ_T/ℓ_M` (see the corrigendum in the README). -/
theorem pure_curvature_lengths {f f0 lT lM lT0 lM0 k ρD Le : ℝ}
    (hT : f * lT = k) (hM : f * lM = ρD) (hT0 : f0 * lT0 = k) (hM0 : f0 * lM0 = ρD)
    (hLe : Le * ρD = k) (hf : f ≠ 0) (hf0 : f0 ≠ 0) (hk : k ≠ 0) (hρD : ρD ≠ 0) :
    lT / lM = Le ∧ lT / lT0 / (lM / lM0) = 1 ∧ (f = f0 → lT / lT0 = 1 ∧ lM / lM0 = 1) := by
  have e1 : lT = k / f := by rw [eq_div_iff hf]; linear_combination hT
  have e2 : lM = ρD / f := by rw [eq_div_iff hf]; linear_combination hM
  have e3 : lT0 = k / f0 := by rw [eq_div_iff hf0]; linear_combination hT0
  have e4 : lM0 = ρD / f0 := by rw [eq_div_iff hf0]; linear_combination hM0
  subst e1 e2 e3 e4
  refine ⟨?_, by field_simp_ring, fun h => ?_⟩
  · rw [← hLe]
    field_simp_ring
  · subst h
    exact ⟨div_self (div_ne_zero hk hf), div_self (div_ne_zero hρD hf)⟩

/-- Eqs. (10.4.37)–(10.4.39): for the stationary spherical flame, `f̃_u = A_b/A_u = [R_f/(R_f − ℓ_T)]²
= (1 − ℓ_T/R_f)^{−2} = (1 + ½∇·ñ)^{−2}` with `∇·ñ = −2ℓ_T/R_f`, while `f̃_b = (A_u/A_b)f̃_u = 1`. -/
theorem pure_curvature_flux {Rf lT : ℝ} (hR : Rf ≠ 0) (hRl : Rf - lT ≠ 0) :
    4 * π * Rf ^ 2 / (4 * π * (Rf - lT) ^ 2) = (Rf / (Rf - lT)) ^ 2 ∧
      (Rf / (Rf - lT)) ^ 2 = 1 / (1 - lT / Rf) ^ 2 ∧
      1 / (1 - lT / Rf) ^ 2 = 1 / (1 + 1 / 2 * (-2 * lT / Rf)) ^ 2 ∧
      4 * π * (Rf - lT) ^ 2 / (4 * π * Rf ^ 2) * (Rf / (Rf - lT)) ^ 2 = 1 := by
  have hπ := Real.pi_ne_zero
  refine ⟨by field_simp_ring, by field_simp_ring, ?_, by field_simp_ring⟩
  congr 2
  ring

/-- Eq. (10.4.40): the linearization `(1 + ½∇·ñ)^{−2} ≈ 1 − ∇·ñ`: the function has derivative `−1` at `0`. -/
theorem pure_curvature_linear : HasDerivAt (fun x : ℝ => ((1 + 1 / 2 * x) ^ 2)⁻¹) (-1) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + 1 / 2 * x) (1 / 2 * 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2)).const_add 1
  have h2 := (h1.pow 2).inv (by norm_num)
  refine h2.congr_deriv ?_
  norm_num

/-! ### Section 10.4.4: asymptotic analysis of the counterflow flame -/

/-- Eqs. (10.4.46)–(10.4.49): with `I(ỹ; Le) = ∫_∞^ỹ e^{−Le s²/2}ds` (so `dI/dỹ = e^{−Le ỹ²/2}`), the outer
profiles `T̃₀⁺ = T̃_u + (T̃_f − T̃_u)I(ỹ;1)/I(ỹ_f;1)` and `Ỹ₀⁺ = 1 − I(ỹ;Le)/I(ỹ_f;Le)` satisfy the reaction-free
forms of (10.4.42)–(10.4.43), `T̃'' + ỹT̃' = 0` and `Le^{−1}Ỹ'' + ỹỸ' = 0`, with `T̃₀⁺(ỹ_f) = T̃_f`, `Ỹ₀⁺(ỹ_f) = 0`.
Here the derivatives are `T̃' = (T̃_f − T̃_u)e^{−ỹ²/2}/I_f` and `Ỹ' = −e^{−Le ỹ²/2}/I_{L,f}`. -/
theorem counterflow_outer {I1 IL : ℝ → ℝ} {Le Tu Tf yf : ℝ}
    (hI1 : ∀ y, HasDerivAt I1 (Real.exp (-(y ^ 2) / 2)) y)
    (hIL : ∀ y, HasDerivAt IL (Real.exp (-(Le * y ^ 2) / 2)) y)
    (h1 : I1 yf ≠ 0) (hL : IL yf ≠ 0) (y : ℝ) :
    HasDerivAt (fun y => Tu + (Tf - Tu) * (I1 y / I1 yf))
        ((Tf - Tu) * (Real.exp (-(y ^ 2) / 2) / I1 yf)) y ∧
      HasDerivAt (fun y => (Tf - Tu) * (Real.exp (-(y ^ 2) / 2) / I1 yf))
        (-y * ((Tf - Tu) * (Real.exp (-(y ^ 2) / 2) / I1 yf))) y ∧
      HasDerivAt (fun y => 1 - IL y / IL yf) (-(Real.exp (-(Le * y ^ 2) / 2) / IL yf)) y ∧
      HasDerivAt (fun y => -(Real.exp (-(Le * y ^ 2) / 2) / IL yf))
        (-Le * y * -(Real.exp (-(Le * y ^ 2) / 2) / IL yf)) y ∧
      Tu + (Tf - Tu) * (I1 yf / I1 yf) = Tf ∧ 1 - IL yf / IL yf = 0 := by
  have hq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have he1 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) (Real.exp (-(y ^ 2) / 2) * (-y)) y :=
    ((hq.neg.div_const 2).exp).congr_deriv (by ring)
  have heL : HasDerivAt (fun y : ℝ => Real.exp (-(Le * y ^ 2) / 2))
      (Real.exp (-(Le * y ^ 2) / 2) * (-(Le * y))) y :=
    (((hq.const_mul Le).neg.div_const 2).exp).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, by rw [div_self h1]; ring, by rw [div_self hL]; ring⟩
  · exact (((hI1 y).div_const (I1 yf)).const_mul (Tf - Tu)).const_add Tu
  · exact ((he1.div_const (I1 yf)).const_mul (Tf - Tu)).congr_deriv (by ring)
  · exact ((hIL y).div_const (IL yf)).const_sub 1
  · exact ((heL.div_const (IL yf)).neg).congr_deriv (by ring)

/-- Eqs. (10.4.51)–(10.4.53): in the reaction zone `(θ − φ/Le)'' = 0`, and with `θ, φ, θ', φ' → 0` as
`χ → −∞` (complete reaction, uniform burned state), `φ = Leθ`. -/
theorem counterflow_inner_coupling {θ θ' φ φ' : ℝ → ℝ} {Le : ℝ} (hLe : Le ≠ 0)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hφ : ∀ χ, HasDerivAt φ (φ' χ) χ)
    (hc : ∀ χ, HasDerivAt (fun χ => θ' χ - φ' χ / Le) 0 χ)
    (m1 : Tendsto θ atBot (𝓝 0)) (m2 : Tendsto θ' atBot (𝓝 0))
    (m3 : Tendsto φ atBot (𝓝 0)) (m4 : Tendsto φ' atBot (𝓝 0)) (χ : ℝ) :
    φ χ = Le * θ χ := by
  have m1' : Tendsto (fun χ => θ χ + 0 * χ) atBot (𝓝 0) := m1.congr fun χ => by ring
  have m2' : Tendsto θ' atBot (𝓝 (-0)) := by rwa [neg_zero]
  have m3' : Tendsto (fun χ => φ χ - 0 * χ) atBot (𝓝 0) := m3.congr fun χ => by ring
  have h := coupling_from_matching hLe hθ hφ hc m1' m2' m3' m4 χ
  rw [h]
  ring

/-- Eqs. (10.4.58), (10.4.60) and (10.4.61): with `φ = Leθ` the reaction-zone slopes satisfy
`θ'_∞ = φ'_∞/Le`; matching with the outer gradients `θ'_∞ = −(T̃_f − T̃_u)e^{−ỹ_f²/2}/I(ỹ_f;1)` and
`φ'_∞ = −e^{−Le ỹ_f²/2}/I(ỹ_f;Le)` gives `T̃_f − T̃_u = e^{(1−Le)ỹ_f²/2}I(ỹ_f;1)/[Le I(ỹ_f;Le)]`. -/
theorem counterflow_flame_temperature {θi φi Le Tf Tu yf I1 IL : ℝ} (hLe : Le ≠ 0)
    (h1 : I1 ≠ 0) (hL : IL ≠ 0) (hc : θi = φi / Le)
    (h58 : θi = -(Tf - Tu) * Real.exp (-(yf ^ 2) / 2) / I1)
    (h60 : φi = -Real.exp (-(Le * yf ^ 2) / 2) / IL) :
    Tf - Tu = Real.exp ((1 - Le) * yf ^ 2 / 2) * I1 / (Le * IL) := by
  have he : Real.exp ((1 - Le) * yf ^ 2 / 2) * Real.exp (-(yf ^ 2) / 2)
      = Real.exp (-(Le * yf ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : Real.exp (-(yf ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [h58, h60] at hc
  have key : Real.exp (-(yf ^ 2) / 2) * (Le * IL)
      * (Tf - Tu - Real.exp ((1 - Le) * yf ^ 2 / 2) * I1 / (Le * IL))
      = -(Le * IL * I1) * (-(Tf - Tu) * Real.exp (-(yf ^ 2) / 2) / I1
          - -Real.exp (-(Le * yf ^ 2) / 2) / IL / Le) := by
    rw [← he]
    field_simp_ring
  rw [hc, sub_self, mul_zero] at key
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero hE (mul_ne_zero hLe hL)))

/-- Eq. (10.4.62), the reaction-zone eigenvalue: `θ'' = (Λ/2)θe^{−θ}` (`Λ = ΔLe`, using `φ = Leθ`) with
`θ, θ' → 0` as `χ → −∞` and `θ − sχ → c`, `θ' → s > 0` as `χ → ∞` has `Λ = s²`; with
`s = −(T̃_f − T̃_u)e^{−ỹ_f²/2}/I(ỹ_f;1)` this is (10.4.62). The proof reflects `χ → −χ` and applies
`adiabatic_eigenvalue`. -/
theorem counterflow_eigenvalue {θ θ' : ℝ → ℝ} {Λ s c : ℝ} (hs : 0 < s)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hm0 : Tendsto θ atBot (𝓝 0)) (hm1 : Tendsto θ' atBot (𝓝 0))
    (hp0 : Tendsto (fun χ => θ χ - s * χ) atTop (𝓝 c)) (hp1 : Tendsto θ' atTop (𝓝 s)) :
    Λ = s ^ 2 := by
  have hψ : ∀ χ, HasDerivAt (fun χ => θ (-χ)) (-θ' (-χ)) χ := fun χ =>
    ((hθ (-χ)).comp χ (hasDerivAt_id' χ).neg).congr_deriv (by ring)
  have hψ' : ∀ χ, HasDerivAt (fun χ => -θ' (-χ)) (Λ / 2 * (θ (-χ) * Real.exp (-θ (-χ)))) χ :=
    fun χ => (((hθ' (-χ)).comp χ (hasDerivAt_id' χ).neg).neg).congr_deriv (by ring)
  have h0 : Tendsto (fun χ : ℝ => θ (-χ)) atTop (𝓝 0) := hm0.comp tendsto_neg_atTop_atBot
  have h1' : Tendsto (fun χ : ℝ => -θ' (-χ)) atTop (𝓝 (-0)) :=
    (hm1.comp tendsto_neg_atTop_atBot).neg
  rw [neg_zero] at h1'
  have h2' : Tendsto (fun χ : ℝ => θ (-χ) - s * -χ) atBot (𝓝 c) :=
    hp0.comp tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun χ : ℝ => θ (-χ) + s * χ) atBot (𝓝 c) := h2'.congr fun χ => by ring
  have h3 : Tendsto (fun χ : ℝ => -θ' (-χ)) atBot (𝓝 (-s)) :=
    (hp1.comp tendsto_neg_atBot_atTop).neg
  exact adiabatic_eigenvalue hs hψ hψ' h0 h1' h2 h3

/-! ### Section 10.6: Markstein length; stretch with heat loss -/

/-- Eqs. (10.6.1)–(10.6.3): with `f̃_b = 1 + (Ma° − 1)Ka°` (10.4.31, `σ° = Ma°Ka°`), `Ka° = ℓ_T°κ/s_u°`,
`s_b = s_b°f̃_b` and `α° = ρ_b°/ρ_u = s_u°/s_b°`, the downstream flame speed is linear in the stretch rate,
`s_b = s_b° + L_bκ`, with Markstein length `L_b = (Ma° − 1)ℓ_T°/α° = [(Ze°/2)(Le^{−1} − 1) − 1]ℓ_T°/α°`. -/
theorem markstein_length {sb sb0 su0 fbt Ma Ka lT κ α : ℝ} (hsu : su0 ≠ 0) (hα : α ≠ 0)
    (hfb : fbt = 1 + (Ma - 1) * Ka) (hKa : Ka = lT * κ / su0) (hsb : sb = sb0 * fbt)
    (hα' : sb0 * α = su0) : sb = sb0 + (Ma - 1) * (lT / α) * κ := by
  have hsb0 : sb0 ≠ 0 := by
    rintro rfl
    apply hsu
    rw [← hα', zero_mul]
  rw [hsb, hfb, hKa, ← hα']
  field_simp_ring

/-- Eqs. (10.6.5)–(10.6.7): with volumetric loss, `T̃_b = T̃_b° + S°/f̃_u² − L̃_v/(Ze°f̃_u²)`; with the Arrhenius
factor `f̃_u² = exp[Ze°(T̃_b − T̃_b°)]` this gives `f̃_u² ln f̃_u² = 2σ° − L̃_v`, and flames exist only for
`L̃_v − 2σ° ≤ e^{−1}` (extinction for `L̃_v − 2σ° ≥ e^{−1}`). -/
theorem stretch_loss_relation {f Ze dTb So Lv : ℝ} (hf : 0 < f) (hZe : Ze ≠ 0)
    (hA : f ^ 2 = Real.exp (Ze * dTb)) (hT : dTb = So / f ^ 2 - Lv / (Ze * f ^ 2)) :
    f ^ 2 * Real.log (f ^ 2) = 2 * (Ze / 2 * So) - Lv ∧
      Lv - 2 * (Ze / 2 * So) ≤ Real.exp (-1) := by
  have hf2 : f ^ 2 ≠ 0 := (pow_pos hf 2).ne'
  have h1 : f ^ 2 * Real.log (f ^ 2) = 2 * (Ze / 2 * So) - Lv := by
    have hl : Real.log (f ^ 2) = Ze * dTb := by rw [hA, Real.log_exp]
    rw [hl, hT]
    linear_combination (Ze * So - Lv * (Ze * Ze⁻¹)) * mul_inv_cancel₀ hf2
      + (-Lv) * mul_inv_cancel₀ hZe
  refine ⟨h1, ?_⟩
  have h2 := (stretched_extinction hf (σ := Ze / 2 * So - Lv / 2) (by rw [h1]; ring)).1
  linarith

/-! ### Section 10.7: hydrodynamic and flame stretch together -/

/-- Eq. (10.7.4): for the steady flame `G̃ = ỹ − f̃(x̃)` in the uniform flow `(0, ṽ)`, with `g̃ = df̃/dx̃`,
`w = (1 + g̃²)^{1/2}`, curvature `∇·ñ = g̃'/w³`, stretch `κ̃ = ṽg̃'/w⁴` and the flame speed
`s̃_u = 1 − ∇·ñ + Ma°κ̃` (10.4.41), the G-equation `ṽ = s̃_uw` gives `g̃'(w − Ma°ṽ) = w³(w − ṽ)`, that is,
`dg̃/dx̃ = w³(w − ṽ)/(w − Ma°ṽ)`. -/
theorem bunsen_shape_equation {w v g' su Ma : ℝ} (hw : 0 < w)
    (hG : v = su * w) (hsu : su = 1 - g' / w ^ 3 + Ma * (v * g' / w ^ 4))
    (hden : w - Ma * v ≠ 0) : g' = w ^ 3 * (w - v) / (w - Ma * v) := by
  have hw0 := hw.ne'
  have key : w ^ 3 * (su * w) = w ^ 4 - g' * w + Ma * v * g' := by
    rw [hsu]
    field_simp_ring
  rw [eq_div_iff hden]
  linear_combination key + w ^ 3 * hG

/-- Eqs. (10.7.5)–(10.7.7): the numerator of (10.7.4) vanishes where `(1 + g̃²)^{1/2} = ṽ`, that is,
`g̃² = ṽ² − 1` (the Landau slopes `g̃†`), and the denominator where `g̃² = (Ma°ṽ)² − 1` (`g̃*`). For `ṽ > 0`,
`g̃* = 0` exactly when `Ma° = Ma°₁ = 1/ṽ`, and `g̃*² = g̃†²` exactly when `Ma° = Ma°₂ = 1`. -/
theorem bunsen_critical_points {g v Ma : ℝ} (hv : 0 < v) (hMa : 0 < Ma) :
    (Real.sqrt (1 + g ^ 2) = v ↔ g ^ 2 = v ^ 2 - 1) ∧
      (Real.sqrt (1 + g ^ 2) = Ma * v ↔ g ^ 2 = (Ma * v) ^ 2 - 1) ∧
      ((Ma * v) ^ 2 - 1 = 0 ↔ Ma = 1 / v) ∧ ((Ma * v) ^ 2 - 1 = v ^ 2 - 1 ↔ Ma = 1) := by
  have hpos : 0 ≤ 1 + g ^ 2 := by positivity
  have hsq : ∀ c, 0 < c → (Real.sqrt (1 + g ^ 2) = c ↔ g ^ 2 = c ^ 2 - 1) := by
    intro c hc
    constructor
    · intro h
      have h2 := Real.sq_sqrt hpos
      rw [h] at h2
      linarith
    · intro h
      rw [show 1 + g ^ 2 = c ^ 2 by linarith]
      exact Real.sqrt_sq hc.le
  have hMv : 0 < Ma * v := mul_pos hMa hv
  refine ⟨hsq v hv, hsq (Ma * v) hMv, ?_, ?_⟩
  · rw [eq_div_iff hv.ne']
    constructor
    · intro h
      have h1 : (Ma * v - 1) * (Ma * v + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · intro h
      rw [h]
      ring
  · constructor
    · intro h
      have h1 : v ^ 2 * (Ma - 1) * (Ma + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h3) hv.ne'
        · linarith
      · linarith
    · intro h
      rw [h, one_mul]

/-- Eqs. (10.7.8)–(10.7.9): between the Landau slopes (`w = (1 + g̃²)^{1/2} < ṽ`), `dg̃/dx̃ = w³(w − ṽ)/(w − Ma°ṽ)`
is positive exactly when `w < Ma°ṽ` and negative exactly when `Ma°ṽ < w`. Hence `dg̃/dx̃ > 0` for `Ma° > 1`
(inverted flames, 10.7.8a) and `dg̃/dx̃ < 0` for `Ma°ṽ < 1` (normal flames, 10.7.8b); in between the sign
changes where `w = Ma°ṽ`, that is at `g̃ = g̃*±` (10.7.9). -/
theorem bunsen_slope_sign {w v Ma : ℝ} (hw : 1 ≤ w) (hwv : w < v) :
    (0 < w ^ 3 * (w - v) / (w - Ma * v) ↔ w < Ma * v) ∧
      (w ^ 3 * (w - v) / (w - Ma * v) < 0 ↔ Ma * v < w) ∧
      (1 < Ma → 0 < w ^ 3 * (w - v) / (w - Ma * v)) ∧
      (Ma * v < 1 → w ^ 3 * (w - v) / (w - Ma * v) < 0) := by
  have hw3 : 0 < w ^ 3 := by positivity
  have hnum : w ^ 3 * (w - v) < 0 := mul_neg_of_pos_of_neg hw3 (by linarith)
  have i1 : 0 < w ^ 3 * (w - v) / (w - Ma * v) ↔ w < Ma * v := by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      rcases eq_or_lt_of_le hc with h1 | h1
      · rw [h1, sub_self, div_zero] at h
        exact lt_irrefl 0 h
      · have := div_neg_of_neg_of_pos hnum (by linarith : 0 < w - Ma * v)
        linarith
    · intro h
      exact div_pos_of_neg_of_neg hnum (by linarith)
  have i2 : w ^ 3 * (w - v) / (w - Ma * v) < 0 ↔ Ma * v < w := by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      rcases eq_or_lt_of_le hc with h1 | h1
      · rw [h1, sub_self, div_zero] at h
        exact lt_irrefl 0 h
      · have := div_pos_of_neg_of_neg hnum (by linarith : w - Ma * v < 0)
        linarith
    · intro h
      exact div_neg_of_neg_of_pos hnum (by linarith)
  refine ⟨i1, i2, fun h => i1.mpr ?_, fun h => i2.mpr (by linarith)⟩
  have hv : 0 < v := by linarith
  have : v < Ma * v := by nlinarith [mul_pos (by linarith : (0 : ℝ) < Ma - 1) hv]
  linarith

/-! ### Section 10.9: flame-front instabilities -/

/-- Eqs. (10.9.27)–(10.9.28) as printed: with
`D = [1 + q̃(2 + q̃)/(1 + q̃)]k̂² − 2(2 + q̃)(1 − Ma°)ℓ̂k̂³ − (2 + q̃)q̃ĝk̂/(1 + q̃)² ≥ 0`, the growth rate
`ω̂ = [(1 + q̃)/(2 + q̃)](−k̂ + D^{1/2})` is a root of the printed relation
`(2 + q̃)ω̂² + 2(1 + q̃)k̂ω̂ − q̃(1 + q̃)k̂[k̂ − 2(1 − Ma°)ℓ̂(1 + q̃)k̂²/q̃ − ĝ/(1 + q̃)] = 0`. The relation that
follows from the jump conditions has the `ω̂` coefficient `2(1 + q̃)k̂[1 + (1 − Ma°)ℓ̂k̂]` instead
(`normal_mode_dispersion`; see the corrigendum in the README). Its constant term, and with it the
condition for `ω̂ = 0` to be a root, is the same (`dispersion_constant_term`), so for `k̂ > 0` and
`1 + (1 − Ma°)ℓ̂k̂ > 0` it too has a positive root exactly when `D > k̂²`, the criterion that
`growth_rate_pos_iff` proves for the printed root. -/
theorem dispersion_root {q k Ma l g D ω : ℝ} (hq : 0 < q)
    (hDdef : D = (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - Ma) * l * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * g * k)
    (hD0 : 0 ≤ D) (hω : ω = (1 + q) / (2 + q) * (-k + Real.sqrt D)) :
    (2 + q) * ω ^ 2 + 2 * (1 + q) * k * ω
      - q * (1 + q) * k * (k - 2 * (1 - Ma) * l * (1 + q) / q * k ^ 2 - g / (1 + q)) = 0 := by
  have hq0 : q ≠ 0 := hq.ne'
  have hq1 : 1 + q ≠ 0 := (by linarith : (0 : ℝ) < 1 + q).ne'
  have hq2 : 2 + q ≠ 0 := (by linarith : (0 : ℝ) < 2 + q).ne'
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt D := ⟨_, rfl⟩
  have hs : s ^ 2 = D := by
    rw [hsdef]
    exact Real.sq_sqrt hD0
  rw [← hsdef] at hω
  have key : (2 + q) * ω ^ 2 + 2 * (1 + q) * k * ω
      - q * (1 + q) * k * (k - 2 * (1 - Ma) * l * (1 + q) / q * k ^ 2 - g / (1 + q))
      = (1 + q) ^ 2 / (2 + q) * (s ^ 2 - D) := by
    rw [hω, hDdef]
    field_simp_ring
  rw [key, hs, sub_self, mul_zero]

/-- The growth rate `ω̂ = [(1 + q̃)/(2 + q̃)](−k̂ + D^{1/2})` of (10.9.28) is positive (unstable) exactly when
`D > k̂²`, for `k̂ > 0`. -/
theorem growth_rate_pos_iff {q k D : ℝ} (hq : 0 < q) (hk : 0 < k) (hD0 : 0 ≤ D) :
    0 < (1 + q) / (2 + q) * (-k + Real.sqrt D) ↔ k ^ 2 < D := by
  have hc : 0 < (1 + q) / (2 + q) := div_pos (by linarith) (by linarith)
  constructor
  · intro h
    have h1 : 0 < -k + Real.sqrt D := by
      by_contra hc'
      push_neg at hc'
      have h3 := mul_nonneg hc.le (by linarith : 0 ≤ -(-k + Real.sqrt D))
      linarith
    have h2 : k * k < Real.sqrt D * Real.sqrt D :=
      mul_self_lt_mul_self hk.le (by linarith)
    rw [Real.mul_self_sqrt hD0] at h2
    nlinarith
  · intro h
    have h1 : Real.sqrt (k ^ 2) < Real.sqrt D := Real.sqrt_lt_sqrt (by positivity) h
    rw [Real.sqrt_sq hk.le] at h1
    exact mul_pos hc (by linarith)

/-- Eq. (10.9.28), the radicand: `D − k̂² = (2 + q̃)k̂[q̃k̂/(1 + q̃) − 2(1 − Ma°)ℓ̂k̂² − q̃ĝ/(1 + q̃)²]`, so the three
terms (thermal expansion, diffusional-thermal, body force) scale with `k̂²`, `k̂³` and `k̂`. -/
theorem dispersion_excess {q k Ma l g : ℝ} (hq : 0 < q) :
    (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - Ma) * l * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * g * k - k ^ 2
      = (2 + q) * k * (q * k / (1 + q) - 2 * (1 - Ma) * l * k ^ 2 - q * g / (1 + q) ^ 2) := by
  have hq1 : 1 + q ≠ 0 := (by linarith : (0 : ℝ) < 1 + q).ne'
  field_simp_ring

/-- Eq. (10.9.29), the Landau–Darrieus instability: with `ℓ̂ = ĝ = 0`,
`ω̂ = [(1 + q̃)/(2 + q̃)]{−1 + [1 + q̃(2 + q̃)/(1 + q̃)]^{1/2}}k̂ > 0` for every `q̃ > 0` and `k̂ > 0`: the flame is
unstable to disturbances of all wavelengths. -/
theorem landau_darrieus {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    (1 + q) / (2 + q) * (-k + Real.sqrt ((1 + q * (2 + q) / (1 + q)) * k ^ 2))
        = (1 + q) / (2 + q) * (-1 + Real.sqrt (1 + q * (2 + q) / (1 + q))) * k ∧
      0 < (1 + q) / (2 + q) * (-1 + Real.sqrt (1 + q * (2 + q) / (1 + q))) * k := by
  have hB : 0 < q * (2 + q) / (1 + q) := div_pos (mul_pos hq (by linarith)) (by linarith)
  have hA : 0 ≤ 1 + q * (2 + q) / (1 + q) := by linarith
  have hA1 : 1 < 1 + q * (2 + q) / (1 + q) := by linarith
  have hs : 1 < Real.sqrt (1 + q * (2 + q) / (1 + q)) := by
    have h := Real.sqrt_lt_sqrt zero_le_one hA1
    rwa [Real.sqrt_one] at h
  constructor
  · rw [Real.sqrt_mul hA, Real.sqrt_sq hk.le]
    ring
  · have hc : 0 < (1 + q) / (2 + q) := div_pos (by linarith) (by linarith)
    exact mul_pos (mul_pos hc (by linarith)) hk

/-- Section 10.9.2, body-force stabilization: with `ℓ̂ = 0`, `D > k̂²` exactly when `k̂ > k̂_g = ĝ/(1 + q̃)`, so a
downward-propagating flame (`ĝ > 0`) is stable to long waves `k̂ < k̂_g`. -/
theorem gravity_cutoff {q k Ma g : ℝ} (hq : 0 < q) (hk : 0 < k) :
    k ^ 2 < (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - Ma) * 0 * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * g * k ↔ g / (1 + q) < k := by
  have hq1 : 0 < 1 + q := by linarith
  have hq1' : 1 + q ≠ 0 := hq1.ne'
  have e : (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - Ma) * 0 * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * g * k - k ^ 2
      = (2 + q) * k * q / (1 + q) ^ 2 * (k * (1 + q) - g) := by
    field_simp_ring
  have hc : 0 < (2 + q) * k * q / (1 + q) ^ 2 :=
    div_pos (mul_pos (mul_pos (by linarith) hk) hq) (pow_pos hq1 2)
  rw [div_lt_iff_of_pos hq1]
  constructor
  · intro h
    have h1 : 0 < (2 + q) * k * q / (1 + q) ^ 2 * (k * (1 + q) - g) := by linarith
    by_contra hc'
    push_neg at hc'
    have h2 := mul_nonneg hc.le (by linarith : 0 ≤ -(k * (1 + q) - g))
    linarith
  · intro h
    have h1 : 0 < (2 + q) * k * q / (1 + q) ^ 2 * (k * (1 + q) - g) := mul_pos hc (by linarith)
    linarith

/-- Section 10.9.2, curvature stabilization: with `Ma° = 0` and `ĝ = 0`, `D > k̂²` exactly when
`k̂ < k̂_n = q̃/[2ℓ̂(1 + q̃)]`: pure curvature stabilizes short waves. -/
theorem curvature_cutoff {q k l : ℝ} (hq : 0 < q) (hk : 0 < k) (hl : 0 < l) :
    k ^ 2 < (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - 0) * l * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * 0 * k ↔ k < q / (2 * l * (1 + q)) := by
  have hq1 : 0 < 1 + q := by linarith
  have hq1' : 1 + q ≠ 0 := hq1.ne'
  have e : (1 + q * (2 + q) / (1 + q)) * k ^ 2 - 2 * (2 + q) * (1 - 0) * l * k ^ 3
      - (2 + q) * q / (1 + q) ^ 2 * 0 * k - k ^ 2
      = (2 + q) * k ^ 2 / (1 + q) * (q - 2 * l * (1 + q) * k) := by
    field_simp_ring
  have hc : 0 < (2 + q) * k ^ 2 / (1 + q) := div_pos (mul_pos (by linarith) (pow_pos hk 2)) hq1
  rw [lt_div_iff_of_pos (mul_pos (mul_pos two_pos hl) hq1)]
  constructor
  · intro h
    have h1 : 0 < (2 + q) * k ^ 2 / (1 + q) * (q - 2 * l * (1 + q) * k) := by linarith
    by_contra hc'
    push_neg at hc'
    have h2 := mul_nonneg hc.le (by linarith : 0 ≤ -(q - 2 * l * (1 + q) * k))
    linarith
  · intro h
    have h1 : 0 < (2 + q) * k ^ 2 / (1 + q) * (q - 2 * l * (1 + q) * k) :=
      mul_pos hc (by linarith)
    linarith

/-- Section 10.9.2: the diffusional-thermal term of (10.9.28), with factor `1 − Ma°`, is destabilizing for
`Ma° = (Ze°/2)(Le^{−1} − 1) > 1`, that is, for `Le < 1/(1 + 2/Ze°)`. -/
theorem markstein_threshold {Le Ze : ℝ} (hLe : 0 < Le) (hZe : 0 < Ze) :
    1 < Ze / 2 * (1 / Le - 1) ↔ Le < 1 / (1 + 2 / Ze) := by
  have hLe' : Le ≠ 0 := hLe.ne'
  have hZe' : Ze ≠ 0 := hZe.ne'
  have hZ2 : Ze + 2 ≠ 0 := (by linarith : (0 : ℝ) < Ze + 2).ne'
  have e1 : Ze / 2 * (1 / Le - 1) = Ze * (1 - Le) / (2 * Le) := by field_simp_ring
  have e2 : 1 / (1 + 2 / Ze) = Ze / (Ze + 2) := by field_simp_ring
  rw [e1, e2, lt_div_iff_of_pos (by linarith : (0 : ℝ) < 2 * Le),
    lt_div_iff_of_pos (by linarith : (0 : ℝ) < Ze + 2)]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Section 10.9.3: the planar flame is pulsatingly unstable for `Ze°(Le − 1) > 4(1 + √3)`, and
`10.9 < 4(1 + √3) < 10.93`. -/
theorem pulsating_threshold : (10.9 : ℝ) < 4 * (1 + Real.sqrt 3) ∧ 4 * (1 + Real.sqrt 3) < 10.93 := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1.732 : ℝ) ^ 2 < 3)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h2 : Real.sqrt 3 < 1.7321 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 1.7321 ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  constructor <;> linarith

end LawCP.Aerodynamics
