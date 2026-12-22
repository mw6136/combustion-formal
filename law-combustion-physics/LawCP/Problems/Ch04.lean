import LawCP.Ch04.Transport

/-!
# Transport phenomena (Law, Problems of Chapter 4)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 4.1–4.3. Problem 4.2 is formalized in `LawCP.Ch04.Transport` as
`Transport.hardSphere_deflection`, `Transport.hardSphere_cos_deflection`,
`Transport.hardSphere_Q`, and `Transport.gaussian_moment`. The transport-property evaluations of
parts (b)–(d) of Problem 4.3 are numerical table work and are not formalized.

## Main results

* `orbit_equation` — Problem 4.1: the orbit relation behind Eq. (4.2.1).
* `propane_lean_moleFractions`, `propane_rich_initial_moleFractions`,
  `propane_lean_Tad_bracket` — Problem 4.3: the mole fractions of the solution (lean `φ = 0.55`,
  rich `φ = 2.25`) and a check of its adiabatic flame temperature with Tables 1.3 and 1.6.
-/

noncomputable section

namespace LawCP
namespace Problems.Ch04

/-- Problem 4.1: with angular momentum `r²θ̇ = bg` and energy
`(m/2)(ṙ² + r²θ̇²) + φ = (m/2)g²`, the orbit satisfies
`(dθ/dr)² = (θ̇/ṙ)² = (b²/r⁴)/(1 − φ/(mg²/2) − b²/r²)`; integrating `dθ/dr` from `r_m` to `∞`
gives the deflection angle (4.2.1). -/
theorem orbit_equation {m g b r rd θd φ : ℝ} (hm : m ≠ 0) (hg : g ≠ 0) (hr : r ≠ 0)
    (hrd : rd ≠ 0) (hL : r ^ 2 * θd = b * g)
    (hE : m / 2 * (rd ^ 2 + r ^ 2 * θd ^ 2) + φ = m / 2 * g ^ 2) :
    (θd / rd) ^ 2 = b ^ 2 / r ^ 4 / (1 - φ / (m * g ^ 2 / 2) - b ^ 2 / r ^ 2) := by
  have hθ : θd = b * g / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr)]
    linarith
  have hE' : rd ^ 2 = g ^ 2 - r ^ 2 * θd ^ 2 - 2 * φ / m := by
    have h2 : m / 2 * (2 * φ / m) = φ := by field_simp_ring
    have h3 : m / 2 * (rd ^ 2 - (g ^ 2 - r ^ 2 * θd ^ 2 - 2 * φ / m)) = 0 := by
      linear_combination hE + h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (by linarith : m = 0) hm
    · linarith
  have hDen : 1 - φ / (m * g ^ 2 / 2) - b ^ 2 / r ^ 2 = rd ^ 2 / g ^ 2 := by
    rw [hE', hθ]
    field_simp_ring
  rw [hDen, hθ]
  field_simp_ring

/-- Problem 4.3, lean propane (`φ = 0.55`):
`φC₃H₈ + 5(O₂ + 3.76N₂) → 3φCO₂ + 4φH₂O + 5(1 − φ)O₂ + 18.8N₂`. The reactants number `φ + 23.8`
and the products `2φ + 23.8` moles; the mole fractions are `X_C₃H₈ = 0.0226`, `X_O₂ = 0.205`,
`X_N₂ = 0.772` initially and `X_CO₂ = 0.0663`, `X_H₂O = 0.0884`, `X_O₂ = 0.0904`,
`X_N₂ = 0.7550` (stated as 0.756) finally. -/
theorem propane_lean_moleFractions (φ : ℝ) :
    3 * φ + 4 * φ + 5 * (1 - φ) + 188 / 10 = 2 * φ + 238 / 10 ∧
      225 / 10000 < (55 / 100 : ℝ) / (55 / 100 + 238 / 10) ∧
      (55 / 100 : ℝ) / (55 / 100 + 238 / 10) < 227 / 10000 ∧
      2053 / 10000 < (5 : ℝ) / (55 / 100 + 238 / 10) ∧ (5 : ℝ) / (55 / 100 + 238 / 10) < 2054 / 10000 ∧
      662 / 10000 < 3 * (55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) ∧
      3 * (55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) < 663 / 10000 ∧
      883 / 10000 < 4 * (55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) ∧
      4 * (55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) < 884 / 10000 ∧
      903 / 10000 < 5 * (1 - 55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) ∧
      5 * (1 - 55 / 100 : ℝ) / (2 * (55 / 100) + 238 / 10) < 904 / 10000 ∧
      7549 / 10000 < (188 / 10 : ℝ) / (2 * (55 / 100) + 238 / 10) ∧
      (188 / 10 : ℝ) / (2 * (55 / 100) + 238 / 10) < 7551 / 10000 := by
  refine ⟨by ring, ?_⟩
  norm_num

/-- Problem 4.3, rich propane (`φ = 2.25`): initially `X_C₃H₈ = φ/(φ + 23.8) ≈ 0.086`,
`X_O₂ ≈ 0.192`, and `X_N₂ ≈ 0.722`. -/
theorem propane_rich_initial_moleFractions :
    863 / 10000 < (225 / 100 : ℝ) / (225 / 100 + 238 / 10) ∧
      (225 / 100 : ℝ) / (225 / 100 + 238 / 10) < 864 / 10000 ∧
      1919 / 10000 < (5 : ℝ) / (225 / 100 + 238 / 10) ∧
      (5 : ℝ) / (225 / 100 + 238 / 10) < 1920 / 10000 ∧
      7216 / 10000 < (188 / 10 : ℝ) / (225 / 100 + 238 / 10) ∧
      (188 / 10 : ℝ) / (225 / 100 + 238 / 10) < 7217 / 10000 := by
  norm_num

/-- Problem 4.3(a), lean case: the energy balance (4.S.3.1) with Table 1.3
(`h̄°_C₃H₈ = −25.0`, so `Q = −25.0 + 3(94.0) + 4(57.8) = 488.2` [kcal/mol]) gives
`φ = (5h̄ˢ_O₂ + 18.8h̄ˢ_N₂)/(Q − 3h̄ˢ_CO₂ − 4h̄ˢ_H₂O + 5h̄ˢ_O₂)`; with Table 1.6 this is 0.5455 at
1600 [K] and 0.5974 at 1700 [K], so `φ = 0.55` burns at a little above 1600 [K] (about
1609 [K] by interpolation), consistent with the stated 1600 [K]. -/
theorem propane_lean_Tad_bracket :
    -(250 : ℝ) / 10 + 3 * (940 / 10) + 4 * (578 / 10) = 4882 / 10 ∧
      (5 * (10580 / 1000) + 188 / 10 * (10015 / 1000)) /
        (4882 / 10 - 3 * (16157 / 1000) - 4 * (12630 / 1000) + 5 * (10580 / 1000) : ℝ)
        < 55 / 100 ∧
      (55 / 100 : ℝ) < (5 * (11462 / 1000) + 188 / 10 * (10858 / 1000)) /
        (4882 / 10 - 3 * (17565 / 1000) - 4 * (13787 / 1000) + 5 * (11462 / 1000)) := by
  norm_num

end Problems.Ch04
end LawCP
