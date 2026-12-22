import PetersTC.Basic

/-!
# The burning velocity as an eigenvalue: a model flame (Peters, Chapter 2)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

A rigorous companion to the asymptotic flame-structure analyses of Chapter 2, where the laminar
burning velocity is not a free parameter but is fixed by the structure of the flame. The model
here is not an equation of the book; it is the simplest setting in which that statement can be
proved in full.

In flame-fixed coordinates, the reduced temperature `T(ξ)` of a steady planar flame obeys

  `c T' = T'' + ω(T)`,   `T(-∞) = 0`,   `T(+∞) = 1`,

with burning velocity `c > 0` and ignition-temperature kinetics: `ω(T) = A (1 - T)` above the
ignition temperature `θ ∈ (0, 1)` and `ω = 0` below it (`reactionRate`).

## Main results

* `reactionRate`, `speed`, `front` — the ignition-temperature kinetics, the burning velocity
  `c* = (1 - θ) √(A/θ)` of the model, and the explicit front.
* `front_isSolution` — at `c* = (1 - θ) √(A/θ)` (`speed`) the explicit `front` is a `C¹` solution
  that crosses `θ` once, at `ξ = 0`.
* `front_unique` — every `C¹` solution with `c > 0` and a single ignition point at `ξ = 0` has
  `c = c*` and equals `front`.
* `speed_eigenvalue` — a front exists for the speed `c > 0` if and only if `c = c*`.

## Implementation notes

The proof integrates the preheat zone with the factor `e^{-cξ}`. In the reaction zone it uses the
two combinations `W' - λ∓ W` of `W = 1 - T`, which grow and decay like `e^{λ±ξ}`. The hot
boundary condition removes the growing mode, and matching `T'` at the ignition point gives
`c = c*` (`front_unique_zones`).
-/

noncomputable section

open Filter Topology Set

namespace PetersTC

namespace FlameSpeed

/-- Ignition-temperature kinetics: first-order consumption above the ignition temperature `θ`. -/
def reactionRate (A θ T : ℝ) : ℝ := if θ < T then A * (1 - T) else 0

/-- The burning velocity of the model, `c* = (1 - θ) √(A/θ)`. -/
def speed (A θ : ℝ) : ℝ := (1 - θ) * Real.sqrt (A / θ)

/-- The negative root of `r² - c r - A = 0`, the decay rate of the burned-side tail. -/
def rootNeg (A c : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 + 4 * A)) / 2

/-- The front: `θ e^{cξ}` in the preheat zone `ξ ≤ 0` and `1 - (1 - θ) e^{λ₋ξ}` behind the
ignition point. -/
def front (A θ c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then θ * Real.exp (c * ξ) else 1 - (1 - θ) * Real.exp (rootNeg A c * ξ)

/-- The derivative of `front`. -/
def front' (A θ c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then c * θ * Real.exp (c * ξ)
  else -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * ξ)

/-! ### Calculus helpers -/

/-- Zero derivative on `(a, b)` and continuity on `[a, b]` give equal endpoint values. -/
theorem endpoints_eq_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f a = f b := by
  obtain ⟨d, -, hd'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hab hc hd
  have h0 : (f b - f a) / (b - a) = 0 := hd'.symm
  rcases div_eq_zero_iff.mp h0 with h | h <;> linarith

/-- Integrating factor: if `u' = k u` on `(a, b)` and `u` is continuous on `[a, b]`, then
`u(b) e^{-kb} = u(a) e^{-ka}`. -/
theorem mul_exp_eq_of_deriv {u : ℝ → ℝ} {k a b : ℝ} (hab : a < b)
    (hc : ContinuousOn u (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt u (k * u s) s) :
    u b * Real.exp (-k * b) = u a * Real.exp (-k * a) := by
  have hc' : ContinuousOn (fun s => u s * Real.exp (-k * s)) (Icc a b) :=
    hc.mul (Continuous.continuousOn (by fun_prop))
  have hd' : ∀ s ∈ Ioo a b, HasDerivAt (fun s => u s * Real.exp (-k * s)) 0 s := by
    intro s hs
    have h := (hd s hs).mul (((hasDerivAt_id' (x := s)).const_mul (-k)).exp)
    convert h using 1
    ring
  exact (endpoints_eq_of_deriv_zero hab hc' hd').symm

/-- If `u' = k u` on `(0, ∞)` and `u` is continuous on `[0, ∞)`, then `u ξ = u 0 e^{kξ}`. -/
theorem eq_exp_of_deriv_right {u : ℝ → ℝ} {k : ℝ} (hc : ∀ s, 0 ≤ s → ContinuousAt u s)
    (hd : ∀ s, 0 < s → HasDerivAt u (k * u s) s) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    u ξ = u 0 * Real.exp (k * ξ) := by
  rcases hξ.eq_or_lt with h | h
  · rw [← h, mul_zero, Real.exp_zero, mul_one]
  · have key := mul_exp_eq_of_deriv h (fun s hs => (hc s hs.1).continuousWithinAt)
      (fun s hs => hd s hs.1)
    have hE : Real.exp (-k * ξ) * Real.exp (k * ξ) = 1 := by
      rw [← Real.exp_add, show -k * ξ + k * ξ = 0 by ring, Real.exp_zero]
    rw [mul_zero, Real.exp_zero, mul_one] at key
    linear_combination Real.exp (k * ξ) * key - u ξ * hE

/-- If `u' = k u` on `(-∞, 0)` and `u` is continuous on `(-∞, 0]`, then `u ξ = u 0 e^{kξ}`. -/
theorem eq_exp_of_deriv_left {u : ℝ → ℝ} {k : ℝ} (hc : ∀ s, s ≤ 0 → ContinuousAt u s)
    (hd : ∀ s, s < 0 → HasDerivAt u (k * u s) s) {ξ : ℝ} (hξ : ξ ≤ 0) :
    u ξ = u 0 * Real.exp (k * ξ) := by
  rcases hξ.eq_or_lt with h | h
  · rw [h, mul_zero, Real.exp_zero, mul_one]
  · have key := mul_exp_eq_of_deriv h (fun s hs => (hc s hs.2).continuousWithinAt)
      (fun s hs => hd s hs.2)
    have hE : Real.exp (-k * ξ) * Real.exp (k * ξ) = 1 := by
      rw [← Real.exp_add, show -k * ξ + k * ξ = 0 by ring, Real.exp_zero]
    rw [mul_zero, Real.exp_zero, mul_one] at key
    linear_combination (-Real.exp (k * ξ)) * key - u ξ * hE

/-! ### Uniqueness -/

/-- Uniqueness in zone form. Let `T` have derivative `T'` everywhere, with `T'` continuous at
the ignition point, `T'' = c T'` for `ξ < 0`, `T'' = c T' - A (1 - T)` for `ξ > 0`, `T(0) = θ`,
`T(-∞) = 0`, and `T(+∞) = 1`. If `c > 0`, then `c = c*` and `T` is the explicit front. -/
theorem front_unique_zones {A θ c : ℝ} {T T' : ℝ → ℝ} (hA : 0 < A) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hc : 0 < c) (hT : ∀ ξ, HasDerivAt T (T' ξ) ξ) (hT'0 : ContinuousAt T' 0)
    (hL : ∀ ξ, ξ < 0 → HasDerivAt T' (c * T' ξ) ξ)
    (hR : ∀ ξ, 0 < ξ → HasDerivAt T' (c * T' ξ - A * (1 - T ξ)) ξ) (h0 : T 0 = θ)
    (hbot : Tendsto T atBot (𝓝 0)) (htop : Tendsto T atTop (𝓝 1)) :
    c = speed A θ ∧ ∀ ξ, T ξ = front A θ c ξ := by
  have hcne : c ≠ 0 := hc.ne'
  -- Preheat zone: `T' = T'(0) e^{cξ}`.
  have hT'L : ∀ ξ, ξ ≤ 0 → T' ξ = T' 0 * Real.exp (c * ξ) := by
    intro ξ hξ
    refine eq_exp_of_deriv_left (fun s hs => ?_) hL hξ
    rcases hs.eq_or_lt with h | h
    · rw [h]; exact hT'0
    · exact (hL s h).continuousAt
  -- `c T - T'(0) e^{cξ}` is constant there.
  have hh : ∀ s, HasDerivAt (fun s => c * T s - T' 0 * Real.exp (c * s))
      (c * T' s - T' 0 * (Real.exp (c * s) * (c * 1))) s := fun s =>
    ((hT s).const_mul c).sub (((hasDerivAt_id' (x := s)).const_mul c).exp.const_mul (T' 0))
  have hTL : ∀ ξ, ξ ≤ 0 → c * T ξ = c * θ - T' 0 + T' 0 * Real.exp (c * ξ) := by
    intro ξ hξ
    rcases hξ.eq_or_lt with h | h
    · rw [h, h0, mul_zero, Real.exp_zero]; ring
    · have key : c * T ξ - T' 0 * Real.exp (c * ξ) = c * T 0 - T' 0 * Real.exp (c * 0) :=
        endpoints_eq_of_deriv_zero (f := fun s => c * T s - T' 0 * Real.exp (c * s)) h
          (fun s _ => (hh s).continuousAt.continuousWithinAt) (fun s hs => by
            convert hh s using 1
            rw [hT'L s hs.2.le]
            ring)
      rw [h0, mul_zero, Real.exp_zero] at key
      linear_combination key
  -- The cold boundary condition gives `T'(0) = c θ`.
  have hexpL : Tendsto (fun ξ => Real.exp (c * ξ)) atBot (𝓝 0) := by
    have h := tendsto_id.const_mul_atBot hc
    exact Real.tendsto_exp_atBot.comp h
  have hT'0v : T' 0 = c * θ := by
    have h1 : Tendsto (fun ξ => c * θ - T' 0 + T' 0 * Real.exp (c * ξ)) atBot
        (𝓝 (c * θ - T' 0 + T' 0 * 0)) :=
      tendsto_const_nhds.add (hexpL.const_mul (T' 0))
    have h2 : Tendsto (fun ξ => c * θ - T' 0 + T' 0 * Real.exp (c * ξ)) atBot (𝓝 (c * 0)) :=
      (hbot.const_mul c).congr' ((eventually_le_atBot 0).mono fun ξ hξ => hTL ξ hξ)
    have h3 := tendsto_nhds_unique h1 h2
    linear_combination -h3
  have hprofL : ∀ ξ, ξ ≤ 0 → T ξ = θ * Real.exp (c * ξ) := by
    intro ξ hξ
    apply mul_left_cancel₀ hcne
    rw [hTL ξ hξ, hT'0v]
    ring
  -- Reaction zone: characteristic roots `λ± = (c ± S)/2` with `S = √(c² + 4A)`.
  obtain ⟨S, hSdef⟩ : ∃ S, S = Real.sqrt (c ^ 2 + 4 * A) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Real.sqrt_nonneg _
  have hSsq : S ^ 2 = c ^ 2 + 4 * A := by
    rw [hSdef, Real.sq_sqrt (show (0 : ℝ) ≤ c ^ 2 + 4 * A by nlinarith [sq_nonneg c])]
  have hcS : c < S := by nlinarith
  obtain ⟨lp, hlp⟩ : ∃ lp, lp = (c + S) / 2 := ⟨_, rfl⟩
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = (c - S) / 2 := ⟨_, rfl⟩
  have hsum : lp + lm = c := by rw [hlp, hlm]; ring
  have hprod : lp * lm = -A := by
    rw [hlp, hlm]; linear_combination (-1 / 4 : ℝ) * hSsq
  have hlp0 : 0 < lp := by rw [hlp]; linarith
  have hlm0 : lm < 0 := by rw [hlm]; linarith
  have hT'cR : ∀ s, 0 ≤ s → ContinuousAt T' s := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h]; exact hT'0
    · exact (hR s h).continuousAt
  -- `P = W' - λ₋ W` and `M = W' - λ₊ W`, with `W = 1 - T`, are pure exponentials.
  have hP : ∀ ξ, 0 ≤ ξ →
      -T' ξ - lm * (1 - T ξ) = (-T' 0 - lm * (1 - θ)) * Real.exp (lp * ξ) := by
    intro ξ hξ
    have hPc : ∀ s, 0 ≤ s → ContinuousAt (fun s => -T' s - lm * (1 - T s)) s := fun s hs =>
      (hT'cR s hs).neg.sub (continuousAt_const.mul (continuousAt_const.sub (hT s).continuousAt))
    have hPd : ∀ s, 0 < s → HasDerivAt (fun s => -T' s - lm * (1 - T s))
        (lp * (-T' s - lm * (1 - T s))) s := by
      intro s hs
      have h := ((hR s hs).neg).sub (((hT s).const_sub 1).const_mul lm)
      convert h using 1
      linear_combination (-T' s) * hsum - (1 - T s) * hprod
    rw [← h0]
    exact eq_exp_of_deriv_right hPc hPd hξ
  have hM : ∀ ξ, 0 ≤ ξ →
      -T' ξ - lp * (1 - T ξ) = (-T' 0 - lp * (1 - θ)) * Real.exp (lm * ξ) := by
    intro ξ hξ
    have hMc : ∀ s, 0 ≤ s → ContinuousAt (fun s => -T' s - lp * (1 - T s)) s := fun s hs =>
      (hT'cR s hs).neg.sub (continuousAt_const.mul (continuousAt_const.sub (hT s).continuousAt))
    have hMd : ∀ s, 0 < s → HasDerivAt (fun s => -T' s - lp * (1 - T s))
        (lm * (-T' s - lp * (1 - T s))) s := by
      intro s hs
      have h := ((hR s hs).neg).sub (((hT s).const_sub 1).const_mul lp)
      convert h using 1
      linear_combination (-T' s) * hsum - (1 - T s) * hprod
    rw [← h0]
    exact eq_exp_of_deriv_right hMc hMd hξ
  -- The hot boundary condition removes the growing mode.
  have hexp1 : Tendsto (fun ξ => Real.exp (-lp * ξ)) atTop (𝓝 0) := by
    have h := tendsto_id.const_mul_atTop_of_neg (show -lp < 0 by linarith)
    exact Real.tendsto_exp_atBot.comp h
  have hexp2 : Tendsto (fun ξ => Real.exp (lm * ξ)) atTop (𝓝 0) := by
    have h := tendsto_id.const_mul_atTop_of_neg hlm0
    exact Real.tendsto_exp_atBot.comp h
  have hPzero : -T' 0 - lm * (1 - θ) = 0 := by
    have hev : ∀ᶠ ξ in atTop, -T' 0 - lm * (1 - θ) =
        ((lp - lm) * (1 - T ξ) + (-T' 0 - lp * (1 - θ)) * Real.exp (lm * ξ))
          * Real.exp (-lp * ξ) :=
      (eventually_ge_atTop 0).mono fun ξ hξ => by
        have hE : Real.exp (lp * ξ) * Real.exp (-lp * ξ) = 1 := by
          rw [← Real.exp_add, show lp * ξ + -lp * ξ = 0 by ring, Real.exp_zero]
        linear_combination -(Real.exp (-lp * ξ) * hP ξ hξ) + Real.exp (-lp * ξ) * hM ξ hξ
          - (-T' 0 - lm * (1 - θ)) * hE
    have h1 : Tendsto (fun ξ => ((lp - lm) * (1 - T ξ)
        + (-T' 0 - lp * (1 - θ)) * Real.exp (lm * ξ)) * Real.exp (-lp * ξ)) atTop
        (𝓝 (((lp - lm) * (1 - 1) + (-T' 0 - lp * (1 - θ)) * 0) * 0)) :=
      (((tendsto_const_nhds.sub htop).const_mul (lp - lm)).add (hexp2.const_mul _)).mul hexp1
    have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) h1
    linear_combination h2
  -- Matching `T'` at the ignition point fixes the speed.
  have hmatch : c * θ = -lm * (1 - θ) := by linear_combination -hT'0v - hPzero
  have hlin : c * (1 + θ) = S * (1 - θ) := by
    rw [hlm] at hmatch
    linear_combination 2 * hmatch
  have hc2 : θ * c ^ 2 = A * (1 - θ) ^ 2 := by
    linear_combination (1 / 4 : ℝ) * (c * (1 + θ) + S * (1 - θ)) * hlin
      + (1 / 4 : ℝ) * (1 - θ) ^ 2 * hSsq
  have hspeed : c = speed A θ := by
    have hθne : θ ≠ 0 := hθ0.ne'
    have hs2 : Real.sqrt (A / θ) ^ 2 = A / θ := Real.sq_sqrt (div_nonneg hA.le hθ0.le)
    have hθinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθne
    have hsq : ((1 - θ) * Real.sqrt (A / θ)) ^ 2 = c ^ 2 := by
      rw [mul_pow, hs2]
      linear_combination (-θ⁻¹) * hc2 + c ^ 2 * hθinv
    rw [speed, ← Real.sqrt_sq hc.le, ← hsq, Real.sqrt_sq
      (mul_nonneg (show (0 : ℝ) ≤ 1 - θ by linarith) (Real.sqrt_nonneg (A / θ)))]
  -- Burned-side profile.
  have hlm_eq : lm = rootNeg A c := by rw [hlm, hSdef, rootNeg]
  have hprofR : ∀ ξ, 0 ≤ ξ → T ξ = 1 - (1 - θ) * Real.exp (lm * ξ) := by
    intro ξ hξ
    have hSne : S ≠ 0 := (lt_trans hc hcS).ne'
    have hdiff : lp - lm = S := by rw [hlp, hlm]; ring
    apply mul_left_cancel₀ hSne
    linear_combination -(hP ξ hξ) + hM ξ hξ
      + ((1 - T ξ) - (1 - θ) * Real.exp (lm * ξ)) * hdiff
      + (Real.exp (lm * ξ) - Real.exp (lp * ξ)) * hPzero
  refine ⟨hspeed, fun ξ => ?_⟩
  by_cases h : ξ ≤ 0
  · rw [front, if_pos h, hprofL ξ h]
  · rw [front, if_neg h, ← hlm_eq, hprofR ξ (not_le.mp h).le]

/-- Uniqueness of the burning velocity. A `C¹` front `T` of `c T' = T'' + ω(T)` with `c > 0`,
`T(-∞) = 0`, `T(+∞) = 1`, and a single ignition point at `ξ = 0` (`T < θ` ahead of it, `T > θ`
behind it) has `c = c*` and equals the explicit front. The ODE is imposed away from `ξ = 0`,
where `ω(T)` jumps. -/
theorem front_unique {A θ c : ℝ} {T T' : ℝ → ℝ} (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc : 0 < c) (hT : ∀ ξ, HasDerivAt T (T' ξ) ξ) (hT'0 : ContinuousAt T' 0)
    (hode : ∀ ξ, ξ ≠ 0 → HasDerivAt T' (c * T' ξ - reactionRate A θ (T ξ)) ξ)
    (hbelow : ∀ ξ, ξ < 0 → T ξ < θ) (habove : ∀ ξ, 0 < ξ → θ < T ξ) (h0 : T 0 = θ)
    (hbot : Tendsto T atBot (𝓝 0)) (htop : Tendsto T atTop (𝓝 1)) :
    c = speed A θ ∧ ∀ ξ, T ξ = front A θ c ξ := by
  refine front_unique_zones hA hθ0 hθ1 hc hT hT'0 (fun ξ hξ => ?_) (fun ξ hξ => ?_) h0 hbot
    htop
  · have h := hode ξ hξ.ne
    rwa [reactionRate, if_neg (not_lt.mpr (hbelow ξ hξ).le), sub_zero] at h
  · have h := hode ξ hξ.ne'
    rwa [reactionRate, if_pos (habove ξ hξ)] at h

/-! ### Existence -/

variable {A θ c : ℝ}

theorem front_zero : front A θ c 0 = θ := by
  rw [front, if_pos le_rfl, mul_zero, Real.exp_zero, mul_one]

/-- `e^x < 1` for `x < 0`. -/
theorem rexp_lt_one_of_neg {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  have h := Real.exp_strictMono hx
  rwa [Real.exp_zero] at h

theorem front_lt_of_neg (hc : 0 < c) (hθ0 : 0 < θ) {ξ : ℝ} (hξ : ξ < 0) :
    front A θ c ξ < θ := by
  rw [front, if_pos hξ.le]
  exact mul_lt_of_lt_one_right hθ0 (rexp_lt_one_of_neg (mul_neg_of_pos_of_neg hc hξ))

theorem lt_front_of_pos (hL0 : rootNeg A c < 0) (hθ1 : θ < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    θ < front A θ c ξ := by
  rw [front, if_neg (not_le.mpr hξ)]
  have h := mul_lt_of_lt_one_right (sub_pos.mpr hθ1)
    (rexp_lt_one_of_neg (mul_neg_of_neg_of_pos hL0 hξ))
  linarith

/-- `front` is `C¹` with derivative `front'` once the slopes of the two branches match at the
ignition point. -/
theorem hasDerivAt_front (hmatch : c * θ = -(1 - θ) * rootNeg A c) (ξ : ℝ) :
    HasDerivAt (front A θ c) (front' A θ c ξ) ξ := by
  have hLd : ∀ x, HasDerivAt (fun y => θ * Real.exp (c * y)) (c * θ * Real.exp (c * x)) x :=
    fun x => (((hasDerivAt_id' (x := x)).const_mul c).exp.const_mul θ).congr_deriv (by ring)
  have hRd : ∀ x, HasDerivAt (fun y => 1 - (1 - θ) * Real.exp (rootNeg A c * y))
      (-(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * x)) x :=
    fun x => ((((hasDerivAt_id' (x := x)).const_mul (rootNeg A c)).exp.const_mul
      (1 - θ)).const_sub 1).congr_deriv (by ring)
  rcases lt_trichotomy ξ 0 with h | h | h
  · have hf' : front' A θ c ξ = c * θ * Real.exp (c * ξ) := by rw [front', if_pos h.le]
    rw [hf']
    exact (hLd ξ).congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun y hy => by
      rw [front, if_pos hy.le])
  · subst h
    have hf' : front' A θ c 0 = c * θ := by
      rw [front', if_pos le_rfl, mul_zero, Real.exp_zero, mul_one]
    rw [hf']
    have h1 : HasDerivWithinAt (front A θ c) (c * θ) (Iic 0) 0 := by
      have h := (hLd 0).hasDerivWithinAt (s := Iic 0)
      rw [mul_zero, Real.exp_zero, mul_one] at h
      exact h.congr_of_mem (fun y hy => by rw [front, if_pos (Set.mem_Iic.mp hy)])
        Set.right_mem_Iic
    have h2 : HasDerivWithinAt (front A θ c) (c * θ) (Ici 0) 0 := by
      have h := (hRd 0).hasDerivWithinAt (s := Ici 0)
      rw [mul_zero, Real.exp_zero, mul_one, ← hmatch] at h
      refine h.congr_of_mem (fun y hy => ?_) Set.left_mem_Ici
      rcases (Set.mem_Ici.mp hy).eq_or_lt with hy0 | hy0
      · rw [← hy0, front, if_pos le_rfl]
        simp only [mul_zero, Real.exp_zero, mul_one]
        ring
      · rw [front, if_neg (not_le.mpr hy0)]
    have h3 := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · have hf' : front' A θ c ξ = -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * ξ) := by
      rw [front', if_neg (not_le.mpr h)]
    rw [hf']
    exact (hRd ξ).congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun y hy => by
      rw [front, if_neg (not_le.mpr hy)])

/-- The slope `front'` is continuous at the ignition point. -/
theorem continuousAt_front' (hmatch : c * θ = -(1 - θ) * rootNeg A c) :
    ContinuousAt (front' A θ c) 0 := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have h : ContinuousWithinAt (fun y => c * θ * Real.exp (c * y)) (Iic 0) 0 :=
      (by fun_prop : Continuous fun y => c * θ * Real.exp (c * y)).continuousWithinAt
    exact h.congr (fun y hy => by rw [front', if_pos (Set.mem_Iic.mp hy)])
      (by rw [front', if_pos le_rfl])
  · have h : ContinuousWithinAt (fun y => -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * y))
        (Ici 0) 0 :=
      (by fun_prop : Continuous fun y =>
        -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * y)).continuousWithinAt
    have h0 : front' A θ c 0 = -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * 0) := by
      rw [front', if_pos le_rfl, mul_zero, Real.exp_zero, mul_one, mul_zero, Real.exp_zero,
        mul_one, hmatch]
    refine h.congr (fun y hy => ?_) h0
    rcases (Set.mem_Ici.mp hy).eq_or_lt with hy0 | hy0
    · rw [← hy0]; exact h0
    · rw [front', if_neg (not_le.mpr hy0)]

/-- Away from the ignition point `front'` satisfies `T'' = c T' - ω(T)`, given that `λ₋` solves
the characteristic equation. -/
theorem hasDerivAt_front' (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL0 : rootNeg A c < 0)
    (hchar : rootNeg A c ^ 2 = c * rootNeg A c + A) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (front' A θ c) (c * front' A θ c ξ - reactionRate A θ (front A θ c ξ)) ξ := by
  rcases hξ.lt_or_lt with h | h
  · rw [reactionRate, if_neg (not_lt.mpr (front_lt_of_neg hc hθ0 h).le), sub_zero, front',
      if_pos h.le]
    have hd : HasDerivAt (fun y => c * θ * Real.exp (c * y)) (c * (c * θ * Real.exp (c * ξ))) ξ :=
      (((hasDerivAt_id' (x := ξ)).const_mul c).exp.const_mul (c * θ)).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun y hy => by
      rw [front', if_pos hy.le])
  · rw [reactionRate, if_pos (lt_front_of_pos hL0 hθ1 h), front', if_neg (not_le.mpr h), front,
      if_neg (not_le.mpr h)]
    have hd : HasDerivAt (fun y => -(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * y))
        (c * (-(1 - θ) * rootNeg A c * Real.exp (rootNeg A c * ξ))
          - A * (1 - (1 - (1 - θ) * Real.exp (rootNeg A c * ξ)))) ξ :=
      (((hasDerivAt_id' (x := ξ)).const_mul (rootNeg A c)).exp.const_mul
        (-(1 - θ) * rootNeg A c)).congr_deriv
        (by linear_combination (-(1 - θ) * Real.exp (rootNeg A c * ξ)) * hchar)
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun y hy => by
      rw [front', if_neg (not_le.mpr hy)])

theorem tendsto_front_atBot (hc : 0 < c) : Tendsto (front A θ c) atBot (𝓝 0) := by
  have he : Tendsto (fun ξ => Real.exp (c * ξ)) atBot (𝓝 0) := by
    have h := tendsto_id.const_mul_atBot hc
    exact Real.tendsto_exp_atBot.comp h
  have h : Tendsto (fun ξ => θ * Real.exp (c * ξ)) atBot (𝓝 (θ * 0)) := he.const_mul θ
  rw [mul_zero] at h
  exact h.congr' ((eventually_le_atBot 0).mono fun ξ hξ => by rw [front, if_pos hξ])

theorem tendsto_front_atTop (hL0 : rootNeg A c < 0) : Tendsto (front A θ c) atTop (𝓝 1) := by
  have he : Tendsto (fun ξ => Real.exp (rootNeg A c * ξ)) atTop (𝓝 0) := by
    have h := tendsto_id.const_mul_atTop_of_neg hL0
    exact Real.tendsto_exp_atBot.comp h
  have h : Tendsto (fun ξ => 1 - (1 - θ) * Real.exp (rootNeg A c * ξ)) atTop
      (𝓝 (1 - (1 - θ) * 0)) :=
    tendsto_const_nhds.sub (he.const_mul (1 - θ))
  rw [mul_zero, sub_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun ξ hξ => by
    rw [front, if_neg (not_le.mpr hξ)])

theorem speed_pos (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < speed A θ :=
  mul_pos (sub_pos.mpr hθ1) (Real.sqrt_pos.mpr (div_pos hA hθ0))

/-- At the burning velocity, `λ₋ = -θ √(A/θ)`. -/
theorem rootNeg_speed (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    rootNeg A (speed A θ) = -θ * Real.sqrt (A / θ) := by
  have hθne : θ ≠ 0 := hθ0.ne'
  have hs2 : Real.sqrt (A / θ) ^ 2 = A / θ := Real.sq_sqrt (div_nonneg hA.le hθ0.le)
  have hθA : θ * (A / θ) = A := by field_simp_ring
  have hsq : speed A θ ^ 2 + 4 * A = ((1 + θ) * Real.sqrt (A / θ)) ^ 2 := by
    rw [speed]
    linear_combination (-4 * θ) * hs2 - 4 * hθA
  rw [rootNeg, hsq, Real.sqrt_sq
    (mul_nonneg (show (0 : ℝ) ≤ 1 + θ by linarith) (Real.sqrt_nonneg (A / θ))), speed]
  ring

theorem rootNeg_speed_neg (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    rootNeg A (speed A θ) < 0 := by
  rw [rootNeg_speed hA hθ0 hθ1]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (div_pos hA hθ0))

/-- At the burning velocity the slopes of the two branches agree at the ignition point. -/
theorem speed_match (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    speed A θ * θ = -(1 - θ) * rootNeg A (speed A θ) := by
  rw [rootNeg_speed hA hθ0 hθ1, speed]
  ring

/-- `λ₋` solves the characteristic equation `λ² = c λ + A` at `c = c*`. -/
theorem speed_char (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    rootNeg A (speed A θ) ^ 2 = speed A θ * rootNeg A (speed A θ) + A := by
  have hθne : θ ≠ 0 := hθ0.ne'
  have hs2 : Real.sqrt (A / θ) ^ 2 = A / θ := Real.sq_sqrt (div_nonneg hA.le hθ0.le)
  have hθA : θ * (A / θ) = A := by field_simp_ring
  rw [rootNeg_speed hA hθ0 hθ1, speed]
  linear_combination θ * hs2 + hθA

/-- Existence: at `c = c*` the explicit front is a `C¹` solution with a single ignition point. -/
theorem front_isSolution (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < speed A θ ∧
      (∀ ξ, HasDerivAt (front A θ (speed A θ)) (front' A θ (speed A θ) ξ) ξ) ∧
      ContinuousAt (front' A θ (speed A θ)) 0 ∧
      (∀ ξ, ξ ≠ 0 → HasDerivAt (front' A θ (speed A θ))
        (speed A θ * front' A θ (speed A θ) ξ
          - reactionRate A θ (front A θ (speed A θ) ξ)) ξ) ∧
      (∀ ξ, ξ < 0 → front A θ (speed A θ) ξ < θ) ∧
      (∀ ξ, 0 < ξ → θ < front A θ (speed A θ) ξ) ∧
      front A θ (speed A θ) 0 = θ ∧
      Tendsto (front A θ (speed A θ)) atBot (𝓝 0) ∧
      Tendsto (front A θ (speed A θ)) atTop (𝓝 1) := by
  have hc := speed_pos hA hθ0 hθ1
  have hL0 := rootNeg_speed_neg hA hθ0 hθ1
  have hm := speed_match hA hθ0 hθ1
  have hch := speed_char hA hθ0 hθ1
  exact ⟨hc, hasDerivAt_front hm, continuousAt_front' hm,
    fun ξ hξ => hasDerivAt_front' hc hθ0 hθ1 hL0 hch hξ,
    fun ξ hξ => front_lt_of_neg hc hθ0 hξ, fun ξ hξ => lt_front_of_pos hL0 hθ1 hξ,
    front_zero, tendsto_front_atBot hc, tendsto_front_atTop hL0⟩

/-- The burning velocity is an eigenvalue: for `c > 0`, a `C¹` front with a single ignition
point exists if and only if `c = c* = (1 - θ) √(A/θ)`. -/
theorem speed_eigenvalue (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    (∃ T T' : ℝ → ℝ, (∀ ξ, HasDerivAt T (T' ξ) ξ) ∧ ContinuousAt T' 0 ∧
      (∀ ξ, ξ ≠ 0 → HasDerivAt T' (c * T' ξ - reactionRate A θ (T ξ)) ξ) ∧
      (∀ ξ, ξ < 0 → T ξ < θ) ∧ (∀ ξ, 0 < ξ → θ < T ξ) ∧ T 0 = θ ∧
      Tendsto T atBot (𝓝 0) ∧ Tendsto T atTop (𝓝 1)) ↔ c = speed A θ := by
  constructor
  · rintro ⟨T, T', hT, hT'0, hode, hbelow, habove, h0, hbot, htop⟩
    exact (front_unique hA hθ0 hθ1 hc hT hT'0 hode hbelow habove h0 hbot htop).1
  · rintro rfl
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := front_isSolution hA hθ0 hθ1
    exact ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8⟩

end FlameSpeed

end PetersTC
