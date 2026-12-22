import PetersTC.Basic

/-!
# Balance equations for reactive scalars (Peters, Sections 1.5–1.7)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Diffusive and heat fluxes, the Lewis number, the temperature equation, and the expansion of the
Arrhenius heat release rate about the mean temperature.

## Main results

* `sum_flux_eq_zero` — with equal diffusivities the binary fluxes sum to zero, Eq. (1.63).
* `lewis_eq` — the two forms of the Lewis number, Eqs. (1.64)–(1.65).
* `heatFlux_eq`, `heatFlux_unity_lewis` — the heat flux in terms of `∇h`, and its reduction for unit
  Lewis numbers, Eqs. (1.70) and (1.75).
* `temperature_equation`, `temperature_equation_reduced` — the temperature equation,
  Eqs. (1.76)–(1.78).
* `arrheniusSource_shift`, `hasDerivAt_activation` — the Arrhenius heat release rate about the mean
  temperature, Eqs. (1.104)–(1.106).

## Implementation notes

Gradients at a point are elements of a real vector space `V` (or derivatives `E →L[ℝ] ℝ`).
Statements about the energy equation are made at a single point, with the material
derivatives, divergences and dot products appearing there as real numbers; the chain rule and
the product rule for the divergence enter as hypotheses, because Mathlib has no divergence
operator on vector fields. `VectorCalculus.temperature_equation_fields` proves the temperature
equation for fields, with the divergence defined in `PetersTC.Divergence`.
-/

noncomputable section

namespace PetersTC

namespace Scalars

/-- Eq. (1.63): with equal diffusivities the binary fluxes `jᵢ = -ρD∇Yᵢ` sum to zero, because
the mass fractions sum to one. Gradients are represented by derivatives `E →L[ℝ] ℝ`. -/
theorem sum_flux_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (Y : Fin n → E → ℝ) (Y' : Fin n → E →L[ℝ] ℝ) {x : E}
    (hY : ∀ i, HasFDerivAt (Y i) (Y' i) x) (hsum : ∀ y, ∑ i, Y i y = 1) (ρ D : ℝ) :
    ∑ i, (-(ρ * D)) • Y' i = 0 := by
  have h1 : HasFDerivAt (fun y => ∑ i, Y i y) (∑ i, Y' i) x :=
    HasFDerivAt.sum (fun i _ => hY i)
  have h2 : HasFDerivAt (fun y => ∑ i, Y i y) (0 : E →L[ℝ] ℝ) x := by
    have e : (fun y => ∑ i, Y i y) = fun _ => (1 : ℝ) := funext hsum
    rw [e]
    exact hasFDerivAt_const 1 x
  rw [← Finset.smul_sum, h1.unique h2, smul_zero]

/-- Eqs. (1.64)–(1.65): `Leᵢ = λ/(ρ c_p Dᵢ) = D/Dᵢ` with the thermal diffusivity
`D = λ/(ρ c_p)`. -/
theorem lewis_eq (lam ρ cp Di : ℝ) : lam / (ρ * cp * Di) = lam / (ρ * cp) / Di := by
  rw [div_div]

section HeatFlux

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Eqs. (1.70), (1.74), (1.63) and (1.75): the heat flux `j_q = -λ∇T + ∑ hᵢ jᵢ`, with binary
fluxes `jᵢ = -ρDᵢ∇Yᵢ`, equals `-(λ/c_p)∇h + ∑ hᵢ (λ/c_p - ρDᵢ)∇Yᵢ`, where
`∇h = c_p∇T + ∑ hᵢ∇Yᵢ`. Taking `-∇·` gives `∇·((λ/c_p)∇h) - ∇·[∑ hᵢ(λ/c_p - ρDᵢ)∇Yᵢ]`. The
book's (1.75) prints the last term with `hᵢ` outside the divergence, `-∑ hᵢ ∇·[(λ/c_p - ρDᵢ)∇Yᵢ]`,
which drops `-∑ c_{p_i}(λ/c_p - ρDᵢ)∇T·∇Yᵢ`; the two forms agree for unit Lewis numbers (see the
corrigendum in the README). -/
theorem heatFlux_eq (lam cp ρ : ℝ) (hcp : cp ≠ 0) (h D : Fin n → ℝ) (gT : V)
    (gY : Fin n → V) :
    (-lam) • gT + ∑ i, h i • (-(ρ * D i)) • gY i
      = (-(lam / cp)) • (cp • gT + ∑ i, h i • gY i)
        + ∑ i, (h i * (lam / cp - ρ * D i)) • gY i := by
  have hL : ∑ i, h i • (-(ρ * D i)) • gY i = ∑ i, (-(h i * (ρ * D i))) • gY i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring
  have hR1 : (-(lam / cp)) • (cp • gT) = (-lam) • gT := by
    rw [smul_smul, neg_mul, div_mul_cancel₀ lam hcp]
  have hR2 : (-(lam / cp)) • ∑ i, h i • gY i + ∑ i, (h i * (lam / cp - ρ * D i)) • gY i
      = ∑ i, (-(h i * (ρ * D i))) • gY i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  rw [smul_add, hR1, add_assoc, hR2, hL]

/-- Eq. (1.75): with unit Lewis numbers, `ρ c_p Dᵢ = λ`, the last term vanishes and the heat
flux is `-(λ/c_p)∇h`. -/
theorem heatFlux_unity_lewis (lam cp ρ : ℝ) (hcp : cp ≠ 0) (h D : Fin n → ℝ) (gT : V)
    (gY : Fin n → V) (hLe : ∀ i, ρ * cp * D i = lam) :
    (-lam) • gT + ∑ i, h i • (-(ρ * D i)) • gY i
      = (-(lam / cp)) • (cp • gT + ∑ i, h i • gY i) := by
  rw [heatFlux_eq lam cp ρ hcp h D gT gY]
  have hz : ∀ i, lam / cp - ρ * D i = 0 := by
    intro i
    rw [← hLe i]
    field_simp_ring
  simp only [hz, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]

end HeatFlux

/-- Eq. (1.76) at a point, from Eqs. (1.62), (1.69), (1.70) and (1.74). The material derivatives
`Dh`, `DT`, `DYᵢ` obey the chain rule `hchain` (Eq. (1.74)); each species obeys Eq. (1.62) with
flux divergence `divjᵢ` and source `ωᵢ`; the enthalpy obeys Eq. (1.69) without `v·∇p`, with
pressure term `pt`, heat-flux divergence `divq` and radiation `qR`; and `divq` is expanded with
the product rule, `∇·(hᵢ jᵢ) = hᵢ ∇·jᵢ + c_{p_i} jᵢ·∇T`, where `jgTᵢ = jᵢ·∇T` and
`divLam = ∇·(λ∇T)`. -/
theorem temperature_equation {n : ℕ} {ρ cp pt divLam divq qR Dh DT : ℝ}
    {h cpi DY divj w jgT : Fin n → ℝ}
    (hchain : Dh = cp * DT + ∑ i, h i * DY i)
    (hspecies : ∀ i, ρ * DY i = -divj i + w i)
    (henth : ρ * Dh = pt - divq + qR)
    (hdivq : divq = -divLam + ∑ i, (h i * divj i + cpi i * jgT i)) :
    ρ * cp * DT = pt + divLam - ∑ i, cpi i * jgT i - ∑ i, h i * w i + qR := by
  have hs : ρ * ∑ i, h i * DY i = ∑ i, (-(h i * divj i) + h i * w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination h i * hspecies i
  rw [hchain, hdivq] at henth
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hs henth
  linear_combination henth - hs

/-- Eqs. (1.77)–(1.78): with equal and constant heat capacities `c_{p_i} = c_p`, diffusive fluxes
that sum to zero, constant pressure, no radiation, and `∇·(λ∇T) = c_p ∇·(ρD∇T)`, the
temperature equation becomes `ρ DT/Dt = ∇·(ρD∇T) + ω_T` with `ω_T = -(1/c_p) ∑ hᵢ ωᵢ`. -/
theorem temperature_equation_reduced {n : ℕ} {ρ cp divLam divRhoD divq Dh DT : ℝ}
    {h cpi DY divj w jgT : Fin n → ℝ} (hcp : cp ≠ 0)
    (hchain : Dh = cp * DT + ∑ i, h i * DY i)
    (hspecies : ∀ i, ρ * DY i = -divj i + w i)
    (henth : ρ * Dh = -divq)
    (hdivq : divq = -divLam + ∑ i, (h i * divj i + cpi i * jgT i))
    (hcpi : ∀ i, cpi i = cp) (hj : ∑ i, jgT i = 0) (hlam : divLam = cp * divRhoD) :
    ρ * DT = divRhoD + -(1 / cp) * ∑ i, h i * w i := by
  have henth' : ρ * Dh = 0 - divq + 0 := by
    rw [henth]
    ring
  have h176 := temperature_equation hchain hspecies henth' hdivq
  have hs : ∑ i, cpi i * jgT i = 0 := by
    simp only [hcpi, ← Finset.mul_sum, hj, mul_zero]
  rw [hs, hlam] at h176
  have hinv : cp * (1 / cp) = 1 := mul_one_div_cancel hcp
  apply mul_left_cancel₀ hcp
  linear_combination h176 + (∑ i, h i * w i) * hinv

/-- Heat release rate per unit mass `S_T(T) = B (T_b - T) exp(-E/(RT))`, Eq. (1.104). -/
def arrheniusSource (B Tb E R T : ℝ) : ℝ := B * (Tb - T) * Real.exp (-E / (R * T))

/-- Eq. (1.106) in exact form: for `T = T̃ + T''`,
`S_T(T) = S_T(T̃) (1 - T''/(T_b - T̃)) exp(E T''/(R T̃ (T̃ + T'')))`. Replacing `T̃ + T''` by `T̃`
in the last factor gives the linearized form printed in the text. -/
theorem arrheniusSource_shift {B Tb E R Tm T2 : ℝ} (hR : R ≠ 0) (hT : Tm ≠ 0)
    (hT2 : Tm + T2 ≠ 0) (hb : Tb - Tm ≠ 0) :
    arrheniusSource B Tb E R (Tm + T2) =
      arrheniusSource B Tb E R Tm * (1 - T2 / (Tb - Tm))
        * Real.exp (E * T2 / (R * Tm * (Tm + T2))) := by
  have he : -E / (R * (Tm + T2)) = -E / (R * Tm) + E * T2 / (R * Tm * (Tm + T2)) := by
    field_simp_ring
  have hl : Tb - (Tm + T2) = (Tb - Tm) * (1 - T2 / (Tb - Tm)) := by
    field_simp_ring
  simp only [arrheniusSource]
  rw [he, Real.exp_add, hl]
  ring

/-- Eq. (1.105): `d/dT (E/(RT)) = -E/(RT²)`, the coefficient of the linear expansion of the
activation term about the mean temperature. -/
theorem hasDerivAt_activation (E R : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => E / (R * T)) (-(E / (R * T ^ 2))) T := by
  have e : (fun T => E / (R * T)) = fun y => E / R * y⁻¹ := by
    funext y
    ring
  rw [e]
  exact ((hasDerivAt_inv hT).const_mul (E / R)).congr_deriv (by ring)

end Scalars

end PetersTC
