import LawCP.Ch02.Mechanisms

/-!
# Oxidation of hydrogen and postulated semiglobal mechanisms (Law, Sections 3.2 and 3.10.1)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The second explosion limit of hydrogen–oxygen mixtures, from the steady states of `O` and `OH`
(Section 3.2), and the element balances of the postulated semiglobal mechanisms of methane and
the n-alkanes (Section 3.10.1).

## Main results

* `H_rate_second_limit` — with `O` and `OH` in steady state, `d[H]/dt = (2k₁ − k₉[M])[H][O₂]`,
  Eqs. (3.2.1)–(3.2.5).
* `second_limit_pressure` — the second limit `2k₁ = k₉[M]`, i.e. `p = 2k₁R°T/k₉`,
  Eqs. (3.2.6)–(3.2.7).
* `H_explodes_below_second_limit`, `H_decays_above_second_limit` — exponential growth of `[H]`
  for `2k₁ > k₉[M]` and decay for `2k₁ < k₉[M]`.
* `methane_two_step_sum`, `methane_three_step_sum`, `alkane_four_step_sum` — the postulated
  semiglobal mechanisms of Section 3.10.1 conserve the elements and add up to the overall
  reaction.
-/

noncomputable section

namespace LawCP
namespace Oxidation

open Filter Topology

/-- Eqs. (3.2.1)–(3.2.4): setting `d[O]/dt = k₁[H][O₂] − k₂[O][H₂]` and
`d[OH]/dt = k₁[H][O₂] + k₂[O][H₂] − k₃[OH][H₂]` to zero gives `k₂[O][H₂] = k₁[H][O₂]`,
`k₃[OH][H₂] = 2k₁[H][O₂]`, and then
`d[H]/dt = −k₁[H][O₂] + k₂[O][H₂] + k₃[OH][H₂] − k₉[H][O₂][M] = (2k₁ − k₉[M])[H][O₂]`,
which is `2ω₁ − ω₉` (Eq. (3.2.5)). -/
theorem H_rate_second_limit {k1 k2 k3 k9 H O OH O2 H2 M : ℝ}
    (hO : k1 * H * O2 - k2 * O * H2 = 0)
    (hOH : k1 * H * O2 + k2 * O * H2 - k3 * OH * H2 = 0) :
    k2 * O * H2 = k1 * H * O2 ∧ k3 * OH * H2 = 2 * k1 * H * O2 ∧
      -k1 * H * O2 + k2 * O * H2 + k3 * OH * H2 - k9 * H * O2 * M
        = (2 * k1 - k9 * M) * H * O2 := by
  refine ⟨by linear_combination -hO, by linear_combination -hOH - hO, ?_⟩
  linear_combination -2 * hO - hOH

/-- Eqs. (3.2.6)–(3.2.7): with `[M] = p/(R°T)` the second limit `2k₁ = k₉[M]` is
`p = (2k₁/k₉)R°T`. -/
theorem second_limit_pressure {k1 k9 p R T : ℝ} (hk9 : k9 ≠ 0) (hRT : R * T ≠ 0) :
    2 * k1 = k9 * (p / (R * T)) ↔ p = 2 * k1 / k9 * (R * T) := by
  have e1 : k9 * (p / (R * T)) = k9 * p / (R * T) := by ring
  rw [e1, eq_div_iff hRT]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp_ring

/-- Below the second limit (`2k₁ > k₉[M]`, fixed `[O₂]` and `[M]`), Eq. (3.2.4b) makes `[H]` grow
without bound. -/
theorem H_explodes_below_second_limit {Hc : ℝ → ℝ} {k1 k9 M O2 : ℝ} (hO2 : 0 < O2)
    (hlim : k9 * M < 2 * k1) (hH0 : 0 < Hc 0)
    (hH : ∀ t, 0 ≤ t → HasDerivAt Hc ((2 * k1 - k9 * M) * Hc t * O2) t) :
    Tendsto Hc atTop atTop := by
  refine Mechanisms.carrier_explodes (lam := (2 * k1 - k9 * M) * O2) (S := 0)
    (mul_pos (by linarith) hO2) le_rfl hH0.le (Or.inr hH0) fun t ht => ?_
  exact (hH t ht).congr_deriv (by ring)

/-- Above the second limit (`2k₁ < k₉[M]`), `[H]` decays to zero. -/
theorem H_decays_above_second_limit {Hc : ℝ → ℝ} {k1 k9 M O2 : ℝ} (hO2 : 0 < O2)
    (hlim : 2 * k1 < k9 * M)
    (hH : ∀ t, 0 ≤ t → HasDerivAt Hc ((2 * k1 - k9 * M) * Hc t * O2) t) :
    Tendsto Hc atTop (𝓝 0) := by
  have hneg : (2 * k1 - k9 * M) * O2 < 0 := mul_neg_of_neg_of_pos (by linarith) hO2
  have h := Mechanisms.carrier_bounded (S := 0) hneg fun t ht =>
    (hH t ht).congr_deriv (by ring)
  rwa [zero_div, neg_zero] at h

/-! ### Postulated semiglobal mechanisms (Section 3.10.1)

Each species is represented by its numbers of C, H, and O atoms. -/

/-- The two-step mechanism `CH₄ + (3/2)O₂ → CO + 2H₂O`, `CO + ½O₂ → CO₂`: each step conserves
C, H, and O, and the sum is `CH₄ + 2O₂ → CO₂ + 2H₂O`. -/
theorem methane_two_step_sum :
    -- step 1 (C, H, O)
    ((1 : ℚ) = 1 ∧ (4 : ℚ) = 2 * 2 ∧ 3 / 2 * 2 = (1 : ℚ) + 2 * 1) ∧
    -- step 2 (C, O)
    ((1 : ℚ) = 1 ∧ (1 : ℚ) + 1 / 2 * 2 = 2) ∧
    -- the oxygen demand adds up to that of the overall reaction
    (3 / 2 + 1 / 2 : ℚ) = 2 := by
  norm_num

/-- The three-step mechanism `CH₄ + ½O₂ → CO + 2H₂`, `CO + ½O₂ → CO₂`, `H₂ + ½O₂ → H₂O`: each
step conserves the elements, and step 1 + step 2 + 2 × step 3 is `CH₄ + 2O₂ → CO₂ + 2H₂O`. -/
theorem methane_three_step_sum :
    ((1 : ℚ) = 1 ∧ (4 : ℚ) = 2 * 2 ∧ 1 / 2 * 2 = (1 : ℚ)) ∧
    ((1 : ℚ) = 1 ∧ (1 : ℚ) + 1 / 2 * 2 = 2) ∧
    ((2 : ℚ) = 2 ∧ 1 / 2 * 2 = (1 : ℚ)) ∧
    (1 / 2 + 1 / 2 + 2 * (1 / 2) : ℚ) = 2 := by
  norm_num

/-- The four-step mechanism for n-alkanes `CₘH₂ₘ₊₂`: `CₘH₂ₘ₊₂ → (m/2)C₂H₄ + H₂`,
`C₂H₄ + O₂ → 2CO + 2H₂`, `CO + ½O₂ → CO₂`, `H₂ + ½O₂ → H₂O`. The first step conserves C and H,
and with multiplicities `1, m/2, m, m + 1` the oxygen demand is `(3m + 1)/2 = m + (2m + 2)/4`,
that of the overall reaction. -/
theorem alkane_four_step_sum (m : ℝ) :
    m = m / 2 * 2 ∧ 2 * m + 2 = m / 2 * 4 + 2 ∧
      m / 2 * 1 + m * (1 / 2) + (m + 1) * (1 / 2) = m + (2 * m + 2) / 4 ∧
      -- carbon and hydrogen end up as `m CO₂` and `(m + 1) H₂O`
      m / 2 * 2 = m ∧ 1 + m / 2 * 2 = m + 1 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

end Oxidation
end LawCP
