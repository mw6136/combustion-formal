import PetersTC.Basic

/-!
# Presumed beta pdf of the mixture fraction (Peters, Section 3.8)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The beta-function pdf (3.84) has parameters `α = Z̃γ`, `β = (1 - Z̃)γ` with
`γ = Z̃(1 - Z̃)/\widetilde{Z''²} - 1` (Eqs. (3.85)–(3.86)). A beta distribution with
parameters `α, β` has mean `α/(α + β)` and variance `αβ/((α + β)²(α + β + 1))`; the results
below show that this choice of parameters reproduces the prescribed Favre mean and variance.

## Main results

* `γ` — the parameter `γ` of Eq. (3.86).
* `mean_eq` — the parameters (3.85) reproduce the mean, `α/(α + β) = Z̃`.
* `variance_eq` — the parameters (3.85)–(3.86) reproduce the variance,
  `αβ/((α + β)²(α + β + 1)) = \widetilde{Z''²}`.
* `γ_nonneg_iff` — `γ ≥ 0` exactly when the variance does not exceed its maximum `Z̃(1 - Z̃)`,
  Eq. (3.86).
-/

noncomputable section

namespace PetersTC

namespace BetaPdf

/-- The parameter `γ` of Eq. (3.86). -/
def γ (Zm V : ℝ) : ℝ := Zm * (1 - Zm) / V - 1

/-- The parameters (3.85) reproduce the mean: `α/(α + β) = Z̃`. -/
theorem mean_eq (Zm V : ℝ) (hγ : γ Zm V ≠ 0) :
    Zm * γ Zm V / (Zm * γ Zm V + (1 - Zm) * γ Zm V) = Zm := by
  have h : Zm * γ Zm V + (1 - Zm) * γ Zm V = γ Zm V := by ring
  rw [h, mul_div_assoc, div_self hγ, mul_one]

/-- The parameters (3.85)–(3.86) reproduce the variance:
`αβ/((α + β)²(α + β + 1)) = \widetilde{Z''²}`. -/
theorem variance_eq (Zm V : ℝ) (hV : 0 < V) (hγ : γ Zm V ≠ 0) (hZ0 : Zm ≠ 0)
    (hZ1 : 1 - Zm ≠ 0) :
    (Zm * γ Zm V) * ((1 - Zm) * γ Zm V) /
        ((Zm * γ Zm V + (1 - Zm) * γ Zm V) ^ 2 * (Zm * γ Zm V + (1 - Zm) * γ Zm V + 1))
      = V := by
  have hsum : Zm * γ Zm V + (1 - Zm) * γ Zm V = γ Zm V := by ring
  have h1 : γ Zm V + 1 = Zm * (1 - Zm) / V := by
    unfold γ
    ring
  have hV' := hV.ne'
  rw [hsum, h1]
  field_simp_ring

/-- Eq. (3.86): `γ ≥ 0` exactly when the variance does not exceed its maximum `Z̃(1 - Z̃)`. -/
theorem γ_nonneg_iff (Zm V : ℝ) (hV : 0 < V) : 0 ≤ γ Zm V ↔ V ≤ Zm * (1 - Zm) := by
  have hV' := hV.ne'
  have e : γ Zm V = (Zm * (1 - Zm) - V) / V := by
    unfold γ
    field_simp_ring
  rw [e]
  constructor
  · intro h
    have h2 : 0 ≤ (Zm * (1 - Zm) - V) / V * V := mul_nonneg h hV.le
    rw [div_mul_cancel₀ _ hV'] at h2
    linarith
  · intro h
    exact div_nonneg (by linarith) hV.le

end BetaPdf

end PetersTC
