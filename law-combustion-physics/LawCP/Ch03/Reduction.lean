import LawCP.Basic

/-!
# Systematic reduction of the hydrogen–oxygen mechanism (Law, Sections 3.11–3.12)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The skeletal hydrogen–oxygen mechanism of Section 3.11, its lumping into six semiglobal steps,
and the further reduction to four, two, and one steps by steady-state assumptions; then two
theories of mechanism reduction of Section 3.12, the directed relation graph and computational
singular perturbation.

## Main results

* `Skeletal`, `Skeletal.H_conserved`, `Skeletal.O_conserved` — the skeletal mechanism and its
  species production rates, Eqs. (3.11.1)–(3.11.8), which conserve the elements.
* `Semiglobal`, `toSemiglobal` — the six semiglobal steps and their species production rates,
  Eqs. (3.11.13)–(3.11.20), and the lumped rates, Eqs. (3.11.24)–(3.11.29).
* `toSemiglobal_spec`, `Semiglobal.unique` — the six lumped rates reproduce all eight species
  production rates, Eq. (3.11.21), and they are the only rates that do.
* `fourStep`, `fourStep_rate_IV_corrigendum` — Section 3.11.3.1 (HO₂ and H₂O₂ in steady state),
  with the rate of the fourth step `IV′ = −V`; the printed `IV′ = −IV` is wrong (see the
  corrigendum in the README).
* `twoStep`, `oneStep` — the two-step and one-step mechanisms with O and OH, and then H, also in
  steady state (Sections 3.11.3.2 and 3.11.3.3); the printed step (II″) and the primes of
  Eqs. (3.11.38)–(3.11.39) are misprints (see the corrigendum in the README).
* `drg_coeff_mem_Icc` — the DRG coefficient lies in `[0, 1]`, Eq. (3.12.4).
* `csp_mode_solution` — a decoupled mode evolves as `fᵢ(0) e^{λᵢt}`, Eq. (3.12.9).
-/

noncomputable section

namespace LawCP
namespace Reduction

/-- The twelve elementary reaction rates of the skeletal hydrogen–oxygen mechanism,
Eq. (3.11.12): `ω₁, ω₂, ω₃, ω₅b, ω₇f, ω₈f, ω₉f, ω₁₀, ω₁₁f, ω₁₄f, ω₁₅f, ω₁₇b`. -/
structure Skeletal where
  w1 : ℝ
  w2 : ℝ
  w3 : ℝ
  w5b : ℝ
  w7f : ℝ
  w8f : ℝ
  w9f : ℝ
  w10 : ℝ
  w11f : ℝ
  w14f : ℝ
  w15f : ℝ
  w17b : ℝ

namespace Skeletal

variable (w : Skeletal)

/-- Eq. (3.11.1). -/
def LH2 : ℝ := -w.w2 - w.w3 + w.w5b + w.w10 - w.w17b
/-- Eq. (3.11.2). -/
def LO2 : ℝ := -w.w1 - w.w9f + w.w10 + w.w14f
/-- Eq. (3.11.3). -/
def LH2O : ℝ := w.w3 + w.w8f
/-- Eq. (3.11.4). -/
def LH : ℝ :=
  -w.w1 + w.w2 + w.w3 - 2 * w.w5b - w.w7f - w.w8f - w.w9f - w.w10 - w.w11f + w.w17b
/-- Eq. (3.11.5). -/
def LO : ℝ := w.w1 - w.w2 - w.w7f
/-- Eq. (3.11.6). -/
def LOH : ℝ := w.w1 + w.w2 - w.w3 + w.w7f - w.w8f + 2 * w.w11f + 2 * w.w15f
/-- Eq. (3.11.7). -/
def LHO2 : ℝ := w.w9f - w.w10 - w.w11f - 2 * w.w14f - w.w17b
/-- Eq. (3.11.8). -/
def LH2O2 : ℝ := w.w14f - w.w15f + w.w17b

/-- Hydrogen atoms are conserved by Eqs. (3.11.1)–(3.11.8). -/
theorem H_conserved :
    2 * w.LH2 + 2 * w.LH2O + w.LH + w.LOH + w.LHO2 + 2 * w.LH2O2 = 0 := by
  simp only [LH2, LH2O, LH, LOH, LHO2, LH2O2]
  ring

/-- Oxygen atoms are conserved by Eqs. (3.11.1)–(3.11.8). -/
theorem O_conserved :
    2 * w.LO2 + w.LH2O + w.LO + w.LOH + 2 * w.LHO2 + 2 * w.LH2O2 = 0 := by
  simp only [LO2, LH2O, LO, LOH, LHO2, LH2O2]
  ring

end Skeletal

/-- Section 3.11.2: the count `K − M = 8 − 2 = 6` of linearly independent semiglobal reactions
(the book writes `L = 8` for the number of species `K`; see the corrigendum in the README). That
the six steps I–VI are independent and reproduce the skeletal production rates is
`Semiglobal.unique` and `toSemiglobal_spec`. -/
theorem independent_reactions : (8 : ℕ) - 2 = 6 := rfl

/-- The six semiglobal rates I–VI of Section 3.11.2: chain initiation `H₂ + O₂ ⇌ H + HO₂` (I),
main branching `H + O₂ ⇌ O + OH` (II), main heat release `H₂ + OH ⇌ H₂O + H` (III), chain
termination `H + O₂ ⇌ HO₂` (IV), secondary termination `2HO₂ ⇌ H₂O₂ + O₂` (V), and secondary
branching `H₂O₂ ⇌ 2OH` (VI). -/
structure Semiglobal where
  I : ℝ
  II : ℝ
  III : ℝ
  IV : ℝ
  V : ℝ
  VI : ℝ

namespace Semiglobal

variable (W : Semiglobal)

/-- Eq. (3.11.13). -/
def LH2 : ℝ := -W.I - W.III
/-- Eq. (3.11.14). -/
def LO2 : ℝ := -W.I - W.II - W.IV + W.V
/-- Eq. (3.11.15). -/
def LH2O : ℝ := W.III
/-- Eq. (3.11.16). -/
def LH : ℝ := W.I - W.II + W.III - W.IV
/-- Eq. (3.11.17). -/
def LO : ℝ := W.II
/-- Eq. (3.11.18). -/
def LOH : ℝ := W.II - W.III + 2 * W.VI
/-- Eq. (3.11.19). -/
def LHO2 : ℝ := W.I + W.IV - 2 * W.V
/-- Eq. (3.11.20). -/
def LH2O2 : ℝ := W.V - W.VI

/-- The semiglobal rates are determined by the species production rates (the stoichiometric
matrix `S₈ₓ₆` has full column rank), so the solution (3.11.23) is unique. -/
theorem unique {W W' : Semiglobal} (h1 : W.LH2 = W'.LH2) (h2 : W.LO2 = W'.LO2)
    (h3 : W.LH2O = W'.LH2O) (h4 : W.LH = W'.LH) (h5 : W.LO = W'.LO)
    (h8 : W.LH2O2 = W'.LH2O2) : W = W' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := W
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := W'
  simp only [LH2, LO2, LH2O, LH, LO, LH2O2] at h1 h2 h3 h4 h5 h8
  have e1 : a1 = b1 := by linarith
  have e4 : a4 = b4 := by linarith
  have e5 : a5 = b5 := by linarith
  have e6 : a6 = b6 := by linarith
  simp only [Semiglobal.mk.injEq]
  exact ⟨e1, h5, h3, e4, e5, e6⟩

end Semiglobal

/-- Eqs. (3.11.24)–(3.11.29). -/
def toSemiglobal (w : Skeletal) : Semiglobal where
  I := w.w2 - w.w5b - w.w8f - w.w10 + w.w17b
  II := w.w1 - w.w2 - w.w7f
  III := w.w3 + w.w8f
  IV := w.w2 + w.w5b + 2 * w.w7f + w.w8f + w.w9f + w.w11f
  V := w.w2 + w.w7f + w.w11f + w.w14f + w.w17b
  VI := w.w2 + w.w7f + w.w11f + w.w15f

/-- Eq. (3.11.21), `S₈ₓ₆ Ω₆ₓ₁ = s₈ₓ₁₂ ω₁₂ₓ₁`: the rates (3.11.24)–(3.11.29) reproduce the
production rates (3.11.1)–(3.11.8) of all eight species. -/
theorem toSemiglobal_spec (w : Skeletal) :
    (toSemiglobal w).LH2 = w.LH2 ∧ (toSemiglobal w).LO2 = w.LO2 ∧
      (toSemiglobal w).LH2O = w.LH2O ∧ (toSemiglobal w).LH = w.LH ∧
      (toSemiglobal w).LO = w.LO ∧ (toSemiglobal w).LOH = w.LOH ∧
      (toSemiglobal w).LHO2 = w.LHO2 ∧ (toSemiglobal w).LH2O2 = w.LH2O2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [toSemiglobal, Semiglobal.LH2, Semiglobal.LO2, Semiglobal.LH2O, Semiglobal.LH,
      Semiglobal.LO, Semiglobal.LOH, Semiglobal.LHO2, Semiglobal.LH2O2, Skeletal.LH2,
      Skeletal.LO2, Skeletal.LH2O, Skeletal.LH, Skeletal.LO, Skeletal.LOH, Skeletal.LHO2,
      Skeletal.LH2O2]
    try ring1

/-- Section 3.11.3.1: with HO₂ and H₂O₂ in steady state (Eqs. (3.11.30)–(3.11.31)), the species
rates (3.11.13)–(3.11.18) are those of the four steps `H₂ ⇌ 2H` (I′), `H + O₂ ⇌ O + OH` (II′),
`H₂ + OH ⇌ H₂O + H` (III′), `2OH ⇌ H₂ + O₂` (IV′) with rates `I′ = I − V`, `II′ = II`,
`III′ = III`, and `IV′ = −V` (Eqs. (3.11.32)–(3.11.37)). -/
theorem fourStep (W : Semiglobal) (hHO2 : W.LHO2 = 0) (hH2O2 : W.LH2O2 = 0) :
    W.LH2 = -(W.I - W.V) - W.III + -W.V ∧ W.LO2 = -W.II + -W.V ∧ W.LH2O = W.III ∧
      W.LH = 2 * (W.I - W.V) - W.II + W.III ∧ W.LO = W.II ∧
      W.LOH = W.II - W.III - 2 * -W.V := by
  simp only [Semiglobal.LHO2, Semiglobal.LH2O2] at hHO2 hH2O2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Semiglobal.LH2, Semiglobal.LO2, Semiglobal.LH2O, Semiglobal.LH, Semiglobal.LO,
      Semiglobal.LOH]
    try first
      | ring1
      | linear_combination -hHO2
      | linear_combination -2 * hH2O2

/-- The text gives the fourth rate as `IV′ = −IV`. This is a misprint for `IV′ = −V`, which is
what Eqs. (3.11.32), (3.11.33), and (3.11.37) use: with `I = 2`, `II = III = IV = 0`, `V = VI = 1`
both steady states hold, but `L(OH) = 2` while `II′ − III′ − 2(−IV) = 0`. -/
theorem fourStep_rate_IV_corrigendum :
    ∃ W : Semiglobal, W.LHO2 = 0 ∧ W.LH2O2 = 0 ∧ W.LOH ≠ W.II - W.III - 2 * -W.IV := by
  refine ⟨⟨2, 0, 0, 0, 1, 1⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Semiglobal.LHO2, Semiglobal.LH2O2, Semiglobal.LOH]

/-- The four-step mechanism of Section 3.11.3.1: `H₂ ⇌ 2H` (I′), `H + O₂ ⇌ O + OH` (II′),
`H₂ + OH ⇌ H₂O + H` (III′), `2OH ⇌ H₂ + O₂` (IV′). -/
structure FourStep where
  I : ℝ
  II : ℝ
  III : ℝ
  IV : ℝ

namespace FourStep

variable (R : FourStep)

/-- Eq. (3.11.32). -/
def LH2 : ℝ := -R.I - R.III + R.IV
/-- Eq. (3.11.33). -/
def LO2 : ℝ := -R.II + R.IV
/-- Eq. (3.11.34). -/
def LH2O : ℝ := R.III
/-- Eq. (3.11.35). -/
def LH : ℝ := 2 * R.I - R.II + R.III
/-- Eq. (3.11.36). -/
def LO : ℝ := R.II
/-- Eq. (3.11.37). -/
def LOH : ℝ := R.II - R.III - 2 * R.IV

end FourStep

/-- Section 3.11.3.2: with O and OH also in steady state (Eqs. (3.11.38)–(3.11.39)), the
remaining species rates (3.11.40)–(3.11.43) are those of `H₂ ⇌ 2H` (I″) and
`3H₂ + O₂ ⇌ 2H₂O + 2H` (II″) with `I″ = I′` and `II″ = III′/2`. The book prints (II″) as
`3H + O₂ ⇌ 2H₂O + 2H`, which does not balance hydrogen, and writes (3.11.38)–(3.11.39) with
`Ω_II″, Ω_III″, Ω_IV″` for the four-step rates `Ω_II′, Ω_III′, Ω_IV′` of (3.11.36)–(3.11.37); see
the corrigendum in the README. -/
theorem twoStep (R : FourStep) (hO : R.LO = 0) (hOH : R.LOH = 0) :
    R.LH2 = -R.I - 3 * (R.III / 2) ∧ R.LO2 = -(R.III / 2) ∧ R.LH2O = 2 * (R.III / 2) ∧
      R.LH = 2 * R.I + 2 * (R.III / 2) := by
  simp only [FourStep.LO, FourStep.LOH] at hO hOH
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [FourStep.LH2, FourStep.LO2, FourStep.LH2O, FourStep.LH]
    try first
      | ring1
      | linear_combination (1 / 2) * hO - (1 / 2) * hOH
      | linear_combination (-1 / 2) * hO - (1 / 2) * hOH
      | linear_combination -hO

/-- Section 3.11.3.3: if H is also in steady state, `2I″ + 2II″ = 0` (Eq. (3.11.44)), the rates
(3.11.45)–(3.11.47) are `L(H₂) = −2ω`, `L(O₂) = −ω`, `L(H₂O) = 2ω` with `ω = −I″`: the single
overall step `2H₂ + O₂ ⇌ 2H₂O`. -/
theorem oneStep {a b : ℝ} (hH : 2 * a + 2 * b = 0) :
    -a - 3 * b = -2 * -a ∧ -b = -(-a) ∧ 2 * b = 2 * -a := by
  refine ⟨by linear_combination (-3 / 2) * hH, by linear_combination (-1 / 2) * hH,
    by linear_combination hH⟩

/-! ### Theories of mechanism reduction (Section 3.12) -/

/-- Eqs. (3.12.4)–(3.12.5): the directed-relation-graph coefficient
`r_AB = Σₖ |ν_{A,k} ωₖ δₖ(B)| / Σₖ |ν_{A,k} ωₖ|`, with `δₖ(B) ∈ {0, 1}`, lies in `[0, 1]`.
(The text prints `ν_{A,i}` in the numerator; the summation index is `k`.) -/
theorem drg_coeff_mem_Icc {ι : Type*} (s : Finset ι) (ν ω δ : ι → ℝ)
    (hδ : ∀ k, δ k = 0 ∨ δ k = 1) (hpos : 0 < ∑ k ∈ s, |ν k * ω k|) :
    0 ≤ (∑ k ∈ s, |ν k * ω k * δ k|) / ∑ k ∈ s, |ν k * ω k| ∧
      (∑ k ∈ s, |ν k * ω k * δ k|) / ∑ k ∈ s, |ν k * ω k| ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hpos.le
  · rw [div_le_one hpos]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases hδ k with h | h <;> simp [h]

/-- Eq. (3.12.9): for a time-independent Jacobian the modes decouple, `dfᵢ/dt = λᵢ fᵢ`, so
`fᵢ(t) = fᵢ(0) e^{λᵢt}`; fast modes (`λᵢ ≪ 0`) decay on the time scale `1/|λᵢ|`. -/
theorem csp_mode_solution {f : ℝ → ℝ} {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (lam * f s) s) :
    f t = f 0 * Real.exp (lam * t) := by
  have h := linear_ode_unique (b := 0) hlam ht fun s hs => (hf s hs).congr_deriv (add_zero _).symm
  rw [h, zero_div, add_zero, sub_zero, sub_zero]

end Reduction
end LawCP
