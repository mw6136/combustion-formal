import PopeTF.Ch07.Supplement
import PopeTF.Ch05.Budgets

/-!
# The remaining results on wall flows (Pope, Chapter 7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The remaining equations of Chapter 7: the near-wall orders of magnitude of Exercise 7.5, the
friction law for smooth pipes of Exercise 7.15 with its numerical constants, the log law and the
power law, and the Reynolds-stress equation of Exercise 7.23 with its balance form. The
Reynolds-stress equation is derived, for a `FieldCalculus` with a Reynolds average
(`ReynoldsAvg`), from the Navier–Stokes equations (`IsNS`) alone, by averaging a pointwise
identity for the fluctuations.

## Main results

* `pow_mul_hasDerivAt`, `near_wall_orders` — a quantity vanishing like `y^{n+1}` at the wall has
  a derivative vanishing like `yⁿ`; hence the near-wall orders of `ν d²⟨v²⟩/dy²`, of the
  turbulent and pressure transport, of the production and of `d²k/dy²`, Exercise 7.5,
  Eq. (7.68).
* `pipe_friction_law` — the log law on the pipe axis gives
  `1/√f = (1/(2√2κ)) ln(Re f^{1/2}) − (3 + 5 ln 2 − 2κB)/(4√2κ)`, Exercise 7.15, Eq. (7.109).
* `log_five_quarters_bounds`, `pipe_friction_constants` — `681/3072 ≤ ln(5/4) ≤ 689/3072`, and
  with `κ = 0.41`, `B = 5.2` the friction law is `1/√f ≈ 1.99 log₁₀(Re f^{1/2}) − 0.95`,
  Eq. (7.110).
* `logLaw`, `powerLaw`, `logLaw_hasDerivAt`, `powerLaw_scale` — the log law
  `u⁺ = κ⁻¹ ln y⁺ + B` and the power law `u⁺ = C(y⁺)^α`, with `y⁺ du⁺/dy⁺ = 1/κ` and
  `y⁺ du⁺/dy⁺ = αu⁺`, Eqs. (7.156)–(7.157).
* `rs_pointwise`, `reynolds_stress_eq` — the Reynolds-stress equation
  `D̄⟨uᵢuⱼ⟩/D̄t + ∂⟨uᵢuⱼuₖ⟩/∂xₖ = Pᵢⱼ + Πᵢⱼ + ν⟨uᵢ∇²uⱼ + uⱼ∇²uᵢ⟩`, Exercise 7.23, Eq. (7.190).
* `reynolds_stress_balance` — the balance
  `0 = −D̄⟨uᵢuⱼ⟩/D̄t − ∂⟨uᵢuⱼuₖ⟩/∂xₖ + ν∇²⟨uᵢuⱼ⟩ + Pᵢⱼ + Πᵢⱼ − εᵢⱼ`, Eq. (7.178).
-/

noncomputable section

namespace PopeTF.Ch07

open FieldCalculus Filter Topology

/-! ### Near-wall orders of magnitude -/

/-- The derivative of `y^{n+1} g(y)` is `yⁿ((n + 1)g + y g′)`: a quantity vanishing like
`y^{n+1}` at the wall has a derivative vanishing like `yⁿ`. -/
theorem pow_mul_hasDerivAt (n : ℕ) {g : ℝ → ℝ} {g' y : ℝ} (hg : HasDerivAt g g' y) :
    HasDerivAt (fun y => y ^ (n + 1) * g y) (y ^ n * ((n + 1) * g y + y * g')) y := by
  refine ((hasDerivAt_pow (n + 1) y).mul hg).congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- Exercise 7.5, Eq. (7.68): with the near-wall expansions (7.56)–(7.58) (`u, w = O(y)`,
`v = O(y²)`, `p = O(1)`), `⟨v²⟩ = y⁴g`, `½⟨v u·u⟩ = y⁴h` and `⟨vp⟩ = y²q`, while
`k = y²m` and `⟨uv⟩ = y³a` (Eqs. (7.59)–(7.63)), for smooth `g, h, q, m, a`. Then
`d²⟨v²⟩/dy² = y²(…)` (so `ν d²⟨v²⟩/dy² = O(y²)`), `d(½⟨v u·u⟩)/dy = y³(…) = O(y³)`,
`(1/ρ) d⟨vp⟩/dy = y(…) = O(y)`, `P = −⟨uv⟩ dU/dy = y³(…) = O(y³)`, and
`d²k/dy² = 2m + 4ym′ + y²m″` is `O(1)` (and, like `ε`, nonzero at the wall). -/
theorem near_wall_orders {g g' h q m m' a : ℝ → ℝ} {g'' h' q' m'' dUdy ρ y : ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' g'' y) (hh : HasDerivAt h h' y)
    (hq : HasDerivAt q q' y) (hm : ∀ y, HasDerivAt m (m' y) y) (hm' : HasDerivAt m' m'' y) :
    HasDerivAt (fun y => y ^ 3 * (4 * g y + y * g' y))
        (y ^ 2 * (3 * (4 * g y + y * g' y) + y * (4 * g' y + (g' y + y * g'')))) y ∧
      HasDerivAt (fun y => y ^ 4 * h y) (y ^ 3 * (4 * h y + y * h')) y ∧
      HasDerivAt (fun y => 1 / ρ * (y ^ 2 * q y)) (y * (1 / ρ * (2 * q y + y * q'))) y ∧
      -(y ^ 3 * a y) * dUdy = y ^ 3 * (-(a y) * dUdy) ∧
      HasDerivAt (fun y => y * (2 * m y + y * m' y))
        (2 * m y + y * m' y + y * (2 * m' y + (m' y + y * m''))) y := by
  have hk : HasDerivAt (fun y => 4 * g y + y * g' y) (4 * g' y + (g' y + y * g'')) y :=
    ((hg y).const_mul 4).add (((hasDerivAt_id' y).mul hg').congr_deriv (by ring))
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · refine (pow_mul_hasDerivAt 2 hk).congr_deriv ?_
    push_cast
    ring
  · refine (pow_mul_hasDerivAt 3 hh).congr_deriv ?_
    push_cast
    ring
  · refine ((pow_mul_hasDerivAt 1 hq).const_mul (1 / ρ)).congr_deriv ?_
    push_cast
    ring
  · have hk' : HasDerivAt (fun y => 2 * m y + y * m' y) (2 * m' y + (m' y + y * m'')) y :=
      ((hm y).const_mul 2).add (((hasDerivAt_id' y).mul hm').congr_deriv (by ring))
    have := pow_mul_hasDerivAt 0 hk'
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, one_mul] at this
    refine this.congr_deriv ?_
    ring

/-! ### The friction law for pipe flow -/

/-- Exercise 7.15, Eq. (7.109): assume the log law (7.108) holds on the axis,
`U₀/uτ = κ⁻¹ ln(Ruτ/ν) + B`; with `(U₀ − Ū)/uτ = 3/(2κ)` (7.107), `Ū/uτ = (8/f)^{1/2}`
(7.104) and `Re = 2RŪ/ν` (so `Ruτ/ν = Re f^{1/2}/(4√2)`), and writing `s = f^{1/2}`:
`1/√f = (1/(2√2κ)) ln(Re f^{1/2}) − (3 + 5 ln 2 − 2κB)/(4√2κ)`. -/
theorem pipe_friction_law (κ B Re s Rp U0p Ubp : ℝ) (hκ : κ ≠ 0) (hRe : 0 < Re) (hs : 0 < s)
    (hRp : Rp = Re * s / (4 * Real.sqrt 2)) (h108 : U0p = 1 / κ * Real.log Rp + B)
    (h107 : Ubp = U0p - 3 / (2 * κ)) (h104 : Ubp = 2 * Real.sqrt 2 / s) :
    1 / s = 1 / (2 * Real.sqrt 2 * κ) * Real.log (Re * s)
      - (3 + 5 * Real.log 2 - 2 * κ * B) / (4 * Real.sqrt 2 * κ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2' : Real.sqrt 2 ≠ 0 := hs2.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log Rp = Real.log (Re * s) - 5 / 2 * Real.log 2 := by
    rw [hRp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hs2', Real.log_sqrt (by norm_num), h4]
    ring
  have e : 1 / s = Ubp / (2 * Real.sqrt 2) := by
    rw [h104]
    field_ring
  rw [e, h107, h108, hlog]
  field_ring

/-- Bounds on `ln(5/4)` from the alternating series of `−ln(1 − x)` at `x = −¼` (four terms,
`Real.abs_log_sub_add_sum_range_le`): `681/3072 ≤ ln(5/4) ≤ 689/3072`. -/
theorem log_five_quarters_bounds :
    681 / 3072 ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ 689 / 3072 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -(1 / 4))
    (by rw [abs_lt]; constructor <;> norm_num) 4
  have h' := abs_le.mp h
  norm_num [Finset.sum_range_succ, abs_neg, abs_of_pos] at h'
  obtain ⟨h1, h2⟩ := h'
  constructor <;> linarith

/-- Eq. (7.110): with `κ = 0.41` and `B = 5.2`, writing `ln = ln 10 · log₁₀`, the friction law
(7.109) is `1/√f ≈ 1.99 log₁₀(Re f^{1/2}) − 0.95`: the coefficient `ln 10/(2√2κ)` lies in
`(1.98, 1.99)` and the constant `(3 + 5 ln 2 − 2κB)/(4√2κ)` in `(0.94, 0.96)`. -/
theorem pipe_friction_constants :
    1.98 < Real.log 10 / (2 * Real.sqrt 2 * 0.41) ∧
      Real.log 10 / (2 * Real.sqrt 2 * 0.41) < 1.99 ∧
      0.94 < (3 + 5 * Real.log 2 - 2 * 0.41 * 5.2) / (4 * Real.sqrt 2 * 0.41) ∧
      (3 + 5 * Real.log 2 - 2 * 0.41 * 5.2) / (4 * Real.sqrt 2 * 0.41) < 0.96 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 < 1.41422 := by nlinarith [h2, hs0]
  have hs2 : 1.41421 < Real.sqrt 2 := by nlinarith [h2, hs0]
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  obtain ⟨l1, l2⟩ := log_five_quarters_bounds
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hd1 : 0 < 2 * Real.sqrt 2 * 0.41 := by positivity
  have hd2 : 0 < 4 * Real.sqrt 2 * 0.41 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd1, h10]
    nlinarith
  · rw [div_lt_iff₀ hd1, h10]
    nlinarith
  · rw [lt_div_iff₀ hd2]
    nlinarith
  · rw [div_lt_iff₀ hd2]
    nlinarith

/-! ### Log law and power law -/

/-- Eq. (7.156): the log law `u⁺ = κ⁻¹ ln y⁺ + B`. -/
def logLaw (κ B yp : ℝ) : ℝ := 1 / κ * Real.log yp + B

/-- Eq. (7.157): the power law `u⁺ = C(y⁺)^α` (Barenblatt). -/
def powerLaw (C α yp : ℝ) : ℝ := C * yp ^ α

/-- Eq. (7.156): for the log law `y⁺ du⁺/dy⁺ = 1/κ`. -/
theorem logLaw_hasDerivAt (κ B yp : ℝ) (hy : 0 < yp) :
    HasDerivAt (logLaw κ B) (1 / κ * yp⁻¹) yp ∧ yp * (1 / κ * yp⁻¹) = 1 / κ := by
  refine ⟨((Real.hasDerivAt_log hy.ne').const_mul (1 / κ)).add_const B, ?_⟩
  calc yp * (1 / κ * yp⁻¹) = 1 / κ * (yp * yp⁻¹) := by ring
    _ = 1 / κ := by rw [mul_inv_cancel₀ hy.ne', mul_one]

/-- Eq. (7.157): for the power law `y⁺ du⁺/dy⁺ = αu⁺` (no additive constant). -/
theorem powerLaw_scale (C α yp : ℝ) (hy : 0 < yp) :
    HasDerivAt (powerLaw C α) (C * (α * yp ^ (α - 1))) yp ∧
      yp * (C * (α * yp ^ (α - 1))) = α * powerLaw C α yp := by
  have hy0 : yp ≠ 0 := hy.ne'
  refine ⟨(Real.hasDerivAt_rpow_const (p := α) (Or.inl hy0)).const_mul C, ?_⟩
  unfold powerLaw
  rw [Real.rpow_sub_one hy0]
  field_ring

/-! ### The Reynolds-stress equation -/

section StressEquation

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Exercise 7.23, pointwise: if the fluctuation obeys Eq. (5.138),
`D̄uⱼ/D̄t = −uᵢ∂⟨Uⱼ⟩/∂xᵢ − uᵢ∂uⱼ/∂xᵢ + ∂Rᵢⱼ/∂xᵢ + ν∇²uⱼ − (1/ρ)∂p′/∂xⱼ` (`Rᵢⱼ` the Reynolds
stresses) and `∇·u = 0`, then
`D̄(uᵢuⱼ)/D̄t + ∂(uᵢuⱼuₖ)/∂xₖ = −uᵢuₖ∂⟨Uⱼ⟩/∂xₖ − uⱼuₖ∂⟨Uᵢ⟩/∂xₖ + uᵢ∂Rₖⱼ/∂xₖ + uⱼ∂Rₖᵢ/∂xₖ
− (1/ρ)(uᵢ∂p′/∂xⱼ + uⱼ∂p′/∂xᵢ) + ν(uᵢ∇²uⱼ + uⱼ∇²uᵢ)`. -/
theorem rs_pointwise (ν ρ : ℝ) (Ub u : Fin 3 → F) (R : Fin 3 → Fin 3 → F) (pf : F)
    (hu : K.div u = 0)
    (hfl : ∀ j, K.matD Ub (u j) = -(∑ i, u i * K.dx i (Ub j)) - ∑ i, u i * K.dx i (u j)
      + ∑ i, K.dx i (R i j) + cst ν * K.lap (u j) - cst ρ⁻¹ * K.dx j pf) (i j : Fin 3) :
    K.matD Ub (u i * u j) + ∑ k, K.dx k (u i * u j * u k)
      = -(∑ k, (u i * u k * K.dx k (Ub j) + u j * u k * K.dx k (Ub i)))
        + u i * ∑ k, K.dx k (R k j) + u j * ∑ k, K.dx k (R k i)
        + velPressGrad K ρ u pf i j + cst ν * (u i * K.lap (u j) + u j * K.lap (u i)) := by
  have fi := hfl i
  have fj := hfl j
  have hc := hu
  simp only [velPressGrad]
  field_expand at fi fj hc ⊢
  linear_combination u i * fj + u j * fi + u i * u j * hc

section Averaged

variable (A : ReynoldsAvg K)

/-- Exercise 7.23, Eq. (7.190): the Reynolds-stress equation, derived from the Navier–Stokes
equations alone, `D̄⟨uᵢuⱼ⟩/D̄t + ∂⟨uᵢuⱼuₖ⟩/∂xₖ = Pᵢⱼ + Πᵢⱼ + ν⟨uᵢ∇²uⱼ + uⱼ∇²uᵢ⟩`, with the
production `Pᵢⱼ = −⟨uᵢuₖ⟩∂⟨Uⱼ⟩/∂xₖ − ⟨uⱼuₖ⟩∂⟨Uᵢ⟩/∂xₖ` (7.179) and the velocity–pressure-gradient
tensor `Πᵢⱼ = −(1/ρ)⟨uᵢ∂p′/∂xⱼ + uⱼ∂p′/∂xᵢ⟩` (7.180). -/
theorem reynolds_stress_eq {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p) (i j : Fin 3) :
    K.matD (fun k => A.avg (U k)) (A.avg (A.fl (U i) * A.fl (U j)))
      + ∑ k, K.dx k (A.avg (A.fl (U i) * A.fl (U j) * A.fl (U k)))
      = -(∑ k, (A.avg (A.fl (U i) * A.fl (U k)) * K.dx k (A.avg (U j))
          + A.avg (A.fl (U j) * A.fl (U k)) * K.dx k (A.avg (U i))))
        + A.avg (velPressGrad K ρ (fun k => A.fl (U k)) (A.fl p) i j)
        + A.avg (cst ν * (A.fl (U i) * K.lap (A.fl (U j)) + A.fl (U j) * K.lap (A.fl (U i)))) := by
  have hpt := rs_pointwise K ν ρ (fun k => A.avg (U k)) (fun k => A.fl (U k))
    (fun k l => A.avg (A.fl (U k) * A.fl (U l))) (A.fl p) (Ch04.fluct_cont K A h.cont)
    (Ch05.fluct_eq_mean K A h) i j
  have ha := congrArg A.avg hpt
  have hz : ∀ a b, A.avg (A.fl (U a) * ∑ k, K.dx k (A.avg (A.fl (U k) * A.fl (U b)))) = 0 := by
    intro a b
    have e : ∑ k, K.dx k (A.avg (A.fl (U k) * A.fl (U b)))
        = A.avg (∑ k, K.dx k (A.fl (U k) * A.fl (U b))) := by
      simp only [map_sum, A.avg_dx]
    rw [e, A.avg_mul_avg', A.avg_fl, zero_mul]
  simp only [map_add, map_neg, map_sum, Ch05.avg_matD_mean K A, A.avg_dx,
    Ch05.avg_mul_dx_mean K A, hz, add_zero] at ha
  linear_combination ha

/-- Eq. (7.178): with Eq. (7.191), `ν⟨uᵢ∇²uⱼ + uⱼ∇²uᵢ⟩ = ν∇²⟨uᵢuⱼ⟩ − εᵢⱼ`
(`εᵢⱼ = 2ν⟨∂uᵢ/∂xₖ ∂uⱼ/∂xₖ⟩`, Eq. (7.181)), the Reynolds-stress equation (7.190) becomes the
balance `0 = −D̄⟨uᵢuⱼ⟩/D̄t − ∂⟨uᵢuⱼuₖ⟩/∂xₖ + ν∇²⟨uᵢuⱼ⟩ + Pᵢⱼ + Πᵢⱼ − εᵢⱼ`. -/
theorem reynolds_stress_balance {ν ρ : ℝ} {U : Fin 3 → F} {p : F} (h : K.IsNS ν ρ U p)
    (i j : Fin 3) :
    0 = -K.matD (fun k => A.avg (U k)) (A.avg (A.fl (U i) * A.fl (U j)))
      - ∑ k, K.dx k (A.avg (A.fl (U i) * A.fl (U j) * A.fl (U k)))
      + cst ν * K.lap (A.avg (A.fl (U i) * A.fl (U j)))
      - (∑ k, (A.avg (A.fl (U i) * A.fl (U k)) * K.dx k (A.avg (U j))
          + A.avg (A.fl (U j) * A.fl (U k)) * K.dx k (A.avg (U i))))
      + A.avg (velPressGrad K ρ (fun k => A.fl (U k)) (A.fl p) i j)
      - A.avg (dissipTensor K ν (fun k => A.fl (U k)) i j) := by
  have h190 := reynolds_stress_eq K A h i j
  have hv := congrArg A.avg (viscous_split K ν (fun k => A.fl (U k)) i j)
  have hlap : A.avg (cst ν * K.lap (A.fl (U i) * A.fl (U j)))
      = cst ν * K.lap (A.avg (A.fl (U i) * A.fl (U j))) := by
    rw [A.avg_cst_mul]
    simp only [FieldCalculus.lap, map_sum, A.avg_dx]
  simp only [map_add, map_neg] at hv
  rw [hlap] at hv
  simp only [dissipTensor]
  linear_combination h190 + hv

end Averaged

end StressEquation

end PopeTF.Ch07
