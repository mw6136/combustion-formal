import PetersTC.Basic

/-!
# Presumed Gaussian pdf of `G` (Peters, Section 2.15)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The presumed-shape pdf (2.293) for the level-set scalar is a Gaussian with the Favre mean
`G̃` and the conditional variance `\widetilde{G''²}₀`. It is Mathlib's real Gaussian density,
so its normalization comes for free.

## Main results

* `gaussian` — the presumed Gaussian pdf of `G` with mean `Gm` and variance `V`, Eq. (2.293).
* `gaussian_eq` — the density in (2.293) has the explicit Gaussian form.
* `integral_gaussian` — the presumed pdf (2.293) is normalized.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PetersTC

namespace PresumedPdf

/-- Presumed Gaussian pdf of `G` with mean `Gm` and variance `V`, Eq. (2.293). -/
def gaussian (Gm V G : ℝ) : ℝ := gaussianPDFReal Gm V.toNNReal G

/-- The density in (2.293) has the explicit Gaussian form. -/
theorem gaussian_eq (Gm V G : ℝ) (hV : 0 ≤ V) :
    gaussian Gm V G =
      (Real.sqrt (2 * Real.pi * V))⁻¹ * Real.exp (-(G - Gm) ^ 2 / (2 * V)) := by
  simp only [gaussian, gaussianPDFReal, Real.coe_toNNReal _ hV]

/-- The presumed pdf (2.293) is normalized. -/
theorem integral_gaussian (Gm V : ℝ) (hV : 0 < V) : ∫ G, gaussian Gm V G = 1 := by
  unfold gaussian
  exact integral_gaussianPDFReal_eq_one Gm (Real.toNNReal_pos.mpr hV).ne'

end PresumedPdf

end PetersTC
