import PetersTC.Basic

/-!
# Mixture relations and chemical source terms (Peters, Sections 1.5–1.6, 3.2)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Mole and mass fractions and the mean molecular weight, the enthalpy differential of a mixture,
chemical source terms and the heat release rate, the element mass fractions, and Arrhenius rate
coefficients.

## Main results

* `sum_massFrac`, `meanWeight_eq_inv` — the mass fractions sum to one and `W = (∑ Yᵢ/Wᵢ)⁻¹`,
  Eqs. (1.72)–(1.73).
* `hasDerivAt_enthalpy` — the differential `dh = c_p dT + ∑ hᵢ dYᵢ`, Eq. (1.74).
* `sum_source` — the source terms sum to zero, Eq. (1.85).
* `heat_release`, `omegaT_eq` — the heat release rate `-∑ᵢ hᵢ ωᵢ = ∑ₖ Q_k w_k` and the temperature
  source `ω_T`, Eqs. (1.86)–(1.88).
* `elementSource_eq_zero` — element mass fractions have no source, Eqs. (3.16)–(3.17).
* `arrhenius_pos`, `arrhenius_mono` — properties of an Arrhenius rate: it is positive and, for
  `n ≥ 0` and `E ≥ 0`, increases with temperature (Section 1.6).

## Implementation notes

Species are indexed by `Fin n`, reactions by `Fin r`, and chemical elements by `Fin ne`.
-/

noncomputable section

namespace PetersTC

namespace Mixture

variable {n : ℕ}

/-- Mean molecular weight from mole fractions, `W = ∑ Xᵢ Wᵢ`. -/
def meanWeight (W X : Fin n → ℝ) : ℝ := ∑ i, X i * W i

/-- Mass fractions from mole fractions, `Yᵢ = (Wᵢ/W) Xᵢ`, Eq. (1.73). -/
def massFrac (W X : Fin n → ℝ) (i : Fin n) : ℝ := W i / meanWeight W X * X i

/-- The mass fractions from Eq. (1.73) sum to one. -/
theorem sum_massFrac (W X : Fin n → ℝ) (hW : meanWeight W X ≠ 0) :
    ∑ i, massFrac W X i = 1 := by
  have h : ∑ i, massFrac W X i = (∑ i, X i * W i) / meanWeight W X := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by simp only [massFrac]; ring)
  rw [h]
  exact div_self hW

/-- Eq. (1.72): `W = (∑ Yᵢ/Wᵢ)⁻¹`. -/
theorem meanWeight_eq_inv (W X : Fin n → ℝ) (hWi : ∀ i, W i ≠ 0) (hX : ∑ i, X i = 1)
    (hW : meanWeight W X ≠ 0) :
    meanWeight W X = (∑ i, massFrac W X i / W i)⁻¹ := by
  have h2 : ∀ i, massFrac W X i / W i = X i / meanWeight W X := by
    intro i
    have := hWi i
    simp only [massFrac]
    field_simp_ring
  have h3 : ∑ i, massFrac W X i / W i = (meanWeight W X)⁻¹ := by
    simp only [h2]
    rw [← Finset.sum_div, hX, one_div]
  rw [h3, inv_inv]

/-- Eqs. (1.66)–(1.68) and (1.74): along any path `s ↦ (T(s), Y(s))`, the mixture enthalpy
`h = ∑ Yᵢ hᵢ(T)` with `dhᵢ/dT = c_{p_i}` changes as `dh = c_p dT + ∑ hᵢ dYᵢ`,
where `c_p = ∑ Yᵢ c_{p_i}`. -/
theorem hasDerivAt_enthalpy (h cp : Fin n → ℝ → ℝ) (Y : Fin n → ℝ → ℝ) (T : ℝ → ℝ)
    (Y' : Fin n → ℝ) (T' s : ℝ)
    (hh : ∀ i, HasDerivAt (h i) (cp i (T s)) (T s))
    (hY : ∀ i, HasDerivAt (Y i) (Y' i) s) (hT : HasDerivAt T T' s) :
    HasDerivAt (fun s => ∑ i, Y i s * h i (T s))
      ((∑ i, Y i s * cp i (T s)) * T' + ∑ i, h i (T s) * Y' i) s := by
  have hterm : ∀ i, HasDerivAt (fun s => Y i s * h i (T s))
      (Y' i * h i (T s) + Y i s * (cp i (T s) * T')) s :=
    fun i => (hY i).mul ((hh i).comp s hT)
  refine (HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) => hterm i)).congr_deriv ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Chemical source term of species `i`, `ωᵢ = Wᵢ ∑ₖ νᵢₖ wₖ`, Eq. (1.84). -/
def source {r : ℕ} (W : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ) (i : Fin n) : ℝ :=
  W i * ∑ k, ν i k * w k

/-- Eq. (1.85): if every reaction conserves mass (`∑ᵢ νᵢₖ Wᵢ = 0`), the source terms sum
to zero. -/
theorem sum_source {r : ℕ} (W : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ)
    (hmass : ∀ k, ∑ i, ν i k * W i = 0) : ∑ i, source W ν w i = 0 := by
  simp only [source, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have h : ∑ i, W i * (ν i k * w k) = (∑ i, ν i k * W i) * w k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h, hmass k, zero_mul]

/-- Heat of reaction `Q_k = -∑ᵢ νᵢₖ Wᵢ hᵢ`, Eq. (1.87). -/
def heatOfReaction {r : ℕ} (W h : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (k : Fin r) : ℝ :=
  -∑ i, ν i k * W i * h i

/-- Eq. (1.86): `-∑ᵢ hᵢ ωᵢ = ∑ₖ Q_k w_k`. -/
theorem heat_release {r : ℕ} (W h : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ) :
    -∑ i, h i * source W ν w i = ∑ k, heatOfReaction W h ν k * w k := by
  have lhs : ∑ i, h i * source W ν w i = ∑ k, ∑ i, ν i k * W i * h i * w k := by
    simp only [source, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
  have rhs : ∑ k, heatOfReaction W h ν k * w k = -∑ k, ∑ i, ν i k * W i * h i * w k := by
    simp only [heatOfReaction, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [lhs, rhs]

/-- Eqs. (1.78) and (1.88): `ω_T = -(1/c_p) ∑ᵢ hᵢ ωᵢ = (1/c_p) ∑ₖ Q_k w_k`. -/
theorem omegaT_eq {r : ℕ} (W h : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ) (cp : ℝ) :
    -(1 / cp) * ∑ i, h i * source W ν w i = (1 / cp) * ∑ k, heatOfReaction W h ν k * w k := by
  rw [← heat_release]
  ring

/-- Chemical source of the element mass fraction `Z_j = ∑ᵢ (a_{ij} W_j/Wᵢ) Yᵢ`
(Eqs. (3.15)–(3.16)), where `a_{ij}` counts atoms of element `j` in species `i`. -/
def elementSource {r ne : ℕ} (a : Fin n → Fin ne → ℝ) (We : Fin ne → ℝ) (W : Fin n → ℝ)
    (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ) (j : Fin ne) : ℝ :=
  ∑ i, a i j * We j / W i * source W ν w i

/-- Eq. (3.17): if every reaction conserves the atoms of element `j`
(`∑ᵢ a_{ij} νᵢₖ = 0`), the element mass fraction has no chemical source. The book prints (3.17)
as `∑ᵢ a_{ij} Wᵢ νᵢₖ = 0`. By (1.84) the source of `Z_j` in (3.16) is `W_j ∑ₖ wₖ ∑ᵢ a_{ij} νᵢₖ`,
so the factor `Wᵢ` is a misprint (at most the constant `W_j` belongs there; see the corrigendum
in the README). -/
theorem elementSource_eq_zero {r ne : ℕ} (a : Fin n → Fin ne → ℝ) (We : Fin ne → ℝ)
    (W : Fin n → ℝ) (ν : Fin n → Fin r → ℝ) (w : Fin r → ℝ) (j : Fin ne)
    (hW : ∀ i, W i ≠ 0) (hatoms : ∀ k, ∑ i, a i j * ν i k = 0) :
    elementSource a We W ν w j = 0 := by
  have h1 : ∀ i, a i j * We j / W i * source W ν w i = We j * ∑ k, a i j * ν i k * w k := by
    intro i
    have hi := hW i
    simp only [source, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp_ring
  have h2 : ∀ k, ∑ i, a i j * ν i k * w k = 0 := by
    intro k
    rw [← Finset.sum_mul, hatoms k, zero_mul]
  simp only [elementSource, h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [h2, Finset.sum_const_zero, mul_zero]

/-- A rate coefficient of Arrhenius form, `k(T) = B Tⁿ exp(-E/(R T))` (Section 1.6). -/
def arrhenius (B n E R T : ℝ) : ℝ := B * T ^ n * Real.exp (-E / (R * T))

theorem arrhenius_pos {B n E R T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    0 < arrhenius B n E R T := by
  unfold arrhenius
  positivity

/-- For `n ≥ 0` and `E ≥ 0` the Arrhenius rate coefficient increases with temperature. -/
theorem arrhenius_mono {B n E R T₁ T₂ : ℝ} (hB : 0 < B) (hn : 0 ≤ n) (hE : 0 ≤ E)
    (hR : 0 < R) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    arrhenius B n E R T₁ ≤ arrhenius B n E R T₂ := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT
  have hR' := hR.ne'
  have hT₁' := hT₁.ne'
  have hT₂' := hT₂.ne'
  have h1 : T₁ ^ n ≤ T₂ ^ n := Real.rpow_le_rpow hT₁.le hT hn
  have h2 : -E / (R * T₁) ≤ -E / (R * T₂) := by
    have key : -E / (R * T₂) - -E / (R * T₁) = E * (T₂ - T₁) / (R * T₁ * T₂) := by
      field_simp_ring
    have hnn : 0 ≤ E * (T₂ - T₁) / (R * T₁ * T₂) :=
      div_nonneg (mul_nonneg hE (by linarith)) (by positivity)
    linarith
  have h3 : Real.exp (-E / (R * T₁)) ≤ Real.exp (-E / (R * T₂)) := Real.exp_le_exp.mpr h2
  have h5 : 0 ≤ Real.exp (-E / (R * T₁)) := (Real.exp_pos _).le
  have h6 : 0 ≤ B * T₂ ^ n := by positivity
  unfold arrhenius
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hB.le) h3 h5 h6

end Mixture

end PetersTC
