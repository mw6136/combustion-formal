import PetersTC.Basic

/-!
# Probability density functions (Peters, Section 1.2)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

A `Density` is a nonnegative integrable function on `ℝ` with total mass one. This file proves
the elementary facts about distribution functions, moments, joint densities, and the Favre
(density-weighted) pdf that the text uses.

## Main results

* `Density.cdf_sub_cdf` — probability of an interval, Eq. (1.2).
* `Density.cdf_mono` — the distribution function is nondecreasing.
* `Density.hasDerivAt_cdf` — the density is the derivative of the distribution function, Eq. (1.3).
* `Density.variance_eq` — variance as second moment minus squared mean, Eq. (1.13).
* `Density.integral_sub_mean_mul` — the first central moment vanishes, Eq. (1.10).
* `Density.marginal_prod`, `Density.covariance_prod` — for independent variables the joint density
  factorizes, its marginal is the factor, and the covariance vanishes, Eqs. (1.14)–(1.17).
* `integral_conditional`, `conditional_mul_marginal` — conditional densities, Eq. (1.16).
* `JointDensity.integral_favrePdf`, `JointDensity.integral_mul_favrePdf`,
  `JointDensity.favrePdf_eq_conditional` — the Favre pdf, Eqs. (1.27)–(1.29).

## Implementation notes

The text defines the distribution function with a strict inequality; for a density this gives
the same value as integrating over `(-∞, U]`, which is the convention used here.
-/

noncomputable section

namespace PetersTC

open MeasureTheory Set

/-- A probability density on `ℝ`, Eq. (1.4). -/
structure Density where
  /-- The density `P(u)`. -/
  P : ℝ → ℝ
  nonneg : ∀ u, 0 ≤ P u
  integrable : Integrable P
  integral_eq_one : ∫ u, P u = 1

namespace Density

variable (D : Density)

/-- Distribution function `F(U)`, Eq. (1.1). -/
def cdf (U : ℝ) : ℝ := ∫ u in Iic U, D.P u

/-- Mean `ū = ∫ u P(u) du`, Eq. (1.8). -/
def mean : ℝ := ∫ u, u * D.P u

/-- Moment of order `n`, Eq. (1.7). -/
def moment (n : ℕ) : ℝ := ∫ u, u ^ n * D.P u

/-- Central moment of order `n`, Eq. (1.10). -/
def centralMoment (n : ℕ) : ℝ := ∫ u, (u - D.mean) ^ n * D.P u

/-- Variance, Eq. (1.11). -/
def variance : ℝ := D.centralMoment 2

/-- Eq. (1.2): `F(U₊) - F(U₋) = ∫_{U₋}^{U₊} P(u) du`. -/
theorem cdf_sub_cdf (a b : ℝ) : D.cdf b - D.cdf a = ∫ u in a..b, D.P u :=
  intervalIntegral.integral_Iic_sub_Iic D.integrable.integrableOn D.integrable.integrableOn

/-- The distribution function is nondecreasing. -/
theorem cdf_mono : Monotone D.cdf := by
  intro a b hab
  have h := D.cdf_sub_cdf a b
  have h0 : 0 ≤ ∫ u in a..b, D.P u :=
    intervalIntegral.integral_nonneg hab (fun u _ => D.nonneg u)
  linarith

/-- Eq. (1.3): for a continuous density, `dF/dU = P(U)`. -/
theorem hasDerivAt_cdf (hc : Continuous D.P) (U : ℝ) : HasDerivAt D.cdf (D.P U) U := by
  have e : D.cdf = fun V => D.cdf 0 + ∫ u in (0 : ℝ)..V, D.P u := by
    funext V
    rw [← D.cdf_sub_cdf 0 V]
    ring
  rw [e]
  exact ((hc.integral_hasStrictDerivAt 0 U).hasDerivAt).const_add _

/-- Eq. (1.10) with `n = 1`: `∫ (u - ū) P(u) du = 0`. -/
theorem integral_sub_mean_mul (h1 : Integrable fun u => u * D.P u) :
    ∫ u, (u - D.mean) * D.P u = 0 := by
  have e : (fun u => (u - D.mean) * D.P u) = fun u => u * D.P u - D.mean * D.P u := by
    funext u
    ring
  rw [e, integral_sub h1 (D.integrable.const_mul _), integral_mul_left, D.integral_eq_one,
    mul_one]
  simp only [mean, sub_self]

/-- Eq. (1.13) for a density, with the definitions of Eqs. (1.7)–(1.8) and (1.10)–(1.11):
`\overline{u'²} = \overline{u²} - ū²`. -/
theorem variance_eq (h1 : Integrable fun u => u * D.P u)
    (h2 : Integrable fun u => u ^ 2 * D.P u) :
    D.variance = D.moment 2 - D.mean ^ 2 := by
  have e : (fun u => (u - D.mean) ^ 2 * D.P u) =
      fun u => u ^ 2 * D.P u - 2 * D.mean * (u * D.P u) + D.mean ^ 2 * D.P u := by
    funext u
    ring
  have hA : Integrable fun u => u ^ 2 * D.P u - 2 * D.mean * (u * D.P u) :=
    h2.sub (h1.const_mul (2 * D.mean))
  have hB : Integrable fun u => D.mean ^ 2 * D.P u := D.integrable.const_mul _
  have hC : Integrable fun u => 2 * D.mean * (u * D.P u) := h1.const_mul _
  rw [variance, centralMoment, e, integral_add hA hB, integral_sub h2 hC, integral_mul_left,
    integral_mul_left, D.integral_eq_one]
  simp only [moment, mean]
  ring

/-- Eq. (1.14) for a product density: integrating `P₁(u) P₂(v)` over `v` returns `P₁(u)`. -/
theorem marginal_prod (D₁ D₂ : Density) (u : ℝ) : ∫ v, D₁.P u * D₂.P v = D₁.P u := by
  rw [integral_mul_left, D₂.integral_eq_one, mul_one]

/-- Eqs. (1.15) and (1.17): if `u` and `v` are statistically independent, so that
`P(u, v) = P₁(u) P₂(v)`, the covariance `\overline{u'v'}` vanishes. -/
theorem covariance_prod (D₁ D₂ : Density) (h₁ : Integrable fun u => u * D₁.P u)
    (_h₂ : Integrable fun v => v * D₂.P v) :
    ∫ z : ℝ × ℝ, (z.1 - D₁.mean) * (z.2 - D₂.mean) * (D₁.P z.1 * D₂.P z.2)
      ∂(volume.prod volume) = 0 := by
  have e : (fun z : ℝ × ℝ => (z.1 - D₁.mean) * (z.2 - D₂.mean) * (D₁.P z.1 * D₂.P z.2)) =
      fun z => ((z.1 - D₁.mean) * D₁.P z.1) * ((z.2 - D₂.mean) * D₂.P z.2) := by
    funext z
    ring
  rw [e, integral_prod_mul (fun u => (u - D₁.mean) * D₁.P u) (fun v => (v - D₂.mean) * D₂.P v),
    D₁.integral_sub_mean_mul h₁, zero_mul]

end Density

/-- Marginal density of the second variable, `P(v) = ∫ P(u, v) du`, Eq. (1.14). -/
def marginal₂ (P : ℝ × ℝ → ℝ) (v : ℝ) : ℝ := ∫ u, P (u, v)

/-- Conditional density `P(u | v) = P(u, v) / P(v)`, Eq. (1.16). -/
def conditional (P : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := P (u, v) / marginal₂ P v

/-- A conditional density integrates to one. -/
theorem integral_conditional (P : ℝ × ℝ → ℝ) (v : ℝ) (h : marginal₂ P v ≠ 0) :
    ∫ u, conditional P u v = 1 := by
  simp only [conditional]
  rw [integral_div]
  exact div_self h

/-- Eq. (1.16): `P(u, v) = P(u | v) P(v)`. -/
theorem conditional_mul_marginal (P : ℝ × ℝ → ℝ) (u v : ℝ) (h : marginal₂ P v ≠ 0) :
    conditional P u v * marginal₂ P v = P (u, v) :=
  div_mul_cancel₀ _ h

/-- A joint density `P(ρ, u)` of the density and a second variable with nonzero mean density,
as used for the Favre pdf, Eq. (1.27). -/
structure JointDensity where
  /-- The joint density `P(ρ, u)`. -/
  P : ℝ × ℝ → ℝ
  integrable_rho : Integrable (fun z => z.1 * P z) (volume.prod volume)
  rhoMean_ne : ∫ z, z.1 * P z ∂(volume.prod volume) ≠ 0

namespace JointDensity

variable (J : JointDensity)

/-- Mean density `ρ̄ = ∫∫ ρ P(ρ, u) dρ du`. -/
def rhoMean : ℝ := ∫ z, z.1 * J.P z ∂(volume.prod volume)

/-- Favre pdf `P̃(u) = ∫ ρ P(ρ, u) dρ / ρ̄`, Eq. (1.27). -/
def favrePdf (u : ℝ) : ℝ := (∫ r, r * J.P (r, u)) / J.rhoMean

/-- Eq. (1.27): the Favre pdf integrates to one. -/
theorem integral_favrePdf : ∫ u, J.favrePdf u = 1 := by
  have h : ∫ z, z.1 * J.P z ∂(volume.prod volume) = ∫ u, ∫ r, r * J.P (r, u) :=
    integral_prod_symm (fun z : ℝ × ℝ => z.1 * J.P z) J.integrable_rho
  simp only [favrePdf]
  rw [integral_div, ← h]
  exact div_self J.rhoMean_ne

/-- Eqs. (1.28)–(1.29): the first moment of the Favre pdf is the Favre mean
`ũ = \overline{ρu}/ρ̄`. -/
theorem integral_mul_favrePdf
    (hρu : Integrable (fun z => z.1 * z.2 * J.P z) (volume.prod volume)) :
    ∫ u, u * J.favrePdf u = (∫ z, z.1 * z.2 * J.P z ∂(volume.prod volume)) / J.rhoMean := by
  have h : ∫ z, z.1 * z.2 * J.P z ∂(volume.prod volume) = ∫ u, ∫ r, r * u * J.P (r, u) :=
    integral_prod_symm (fun z : ℝ × ℝ => z.1 * z.2 * J.P z) hρu
  have e : ∀ u, u * J.favrePdf u = (∫ r, r * u * J.P (r, u)) / J.rhoMean := by
    intro u
    simp only [favrePdf]
    rw [mul_div_assoc', ← integral_mul_left]
    have hf : (fun r => u * (r * J.P (r, u))) = fun r => r * u * J.P (r, u) := by
      funext r
      ring
    rw [hf]
  simp only [e]
  rw [integral_div, h]

/-- Eq. (1.27): `ρ̄ P̃(u) = ⟨ρ | u⟩ P(u)`, with the conditional mean
`⟨ρ | u⟩ = ∫ ρ P(ρ | u) dρ`. -/
theorem favrePdf_eq_conditional (u : ℝ) (h : marginal₂ J.P u ≠ 0) :
    J.rhoMean * J.favrePdf u = (∫ r, r * conditional J.P r u) * marginal₂ J.P u := by
  have hρ : J.rhoMean ≠ 0 := J.rhoMean_ne
  have e : (fun r => r * conditional J.P r u) = fun r => r * J.P (r, u) / marginal₂ J.P u := by
    funext r
    simp only [conditional]
    ring
  rw [e, integral_div, div_mul_cancel₀ _ h]
  simp only [favrePdf]
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hρ]

end JointDensity

end PetersTC
