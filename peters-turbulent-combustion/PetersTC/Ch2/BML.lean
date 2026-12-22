import PetersTC.Basic

/-!
# Bray–Moss–Libby relations (Peters, Section 2.4)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

In the bimodal limit of the BML model the progress variable `c` takes only the values `0`
(unburned, probability `α`) and `1` (burnt, probability `β`), with `α + β = 1`. The burnt
density is `ρ_b = (1 - γ) ρ_u`, where `γ = (ρ_u - ρ_b)/ρ_u` is the gas expansion parameter of
Eq. (2.17). All the BML relations of Section 2.4 then follow by algebra.

## Main results

* `BML.density_ratio` — `ρ/ρ_u = T_u/T = (1 - γ)/(1 - γ(1 - c))`, Eq. (2.39).
* `BML.ρbar_div_ρu` — `ρ̄/ρ_u = 1 - βγ`, Eq. (2.40).
* `BML.ctilde_eq'` — `c̃ = (ρ_u/ρ̄) β (1 - γ)`, Eq. (2.41).
* `BML.cbar_eq` — `c̄ = c̃/(1 - γ(1 - c̃))`, Eq. (2.43).
* `BML.ρbar_div_ρu'` — `ρ̄/ρ_u = (1 - γ)/(1 - γ(1 - c̃))`, Eq. (2.44).
* `BML.utilde_eq` — `ũ = (1 - c̃) ū_u + c̃ ū_b`, Eq. (2.46).
* `BML.flux_eq` — the turbulent flux `\widetilde{u''c''} = c̃(1 - c̃)(ū_b - ū_u)`, Eq. (2.47).
* `BML.favre_variance` — `\widetilde{c''²} = c̃(1 - c̃)`.
-/

noncomputable section

namespace PetersTC

/-- Parameters of the bimodal (BML) progress-variable pdf. -/
structure BML where
  /-- probability of unburned gas (`c = 0`) -/
  α : ℝ
  /-- probability of burnt gas (`c = 1`) -/
  β : ℝ
  /-- gas expansion parameter of Eq. (2.17), `ρ_b = (1 - γ) ρ_u` -/
  γ : ℝ
  /-- unburned density -/
  ρu : ℝ
  α_nonneg : 0 ≤ α
  β_nonneg : 0 ≤ β
  α_add_β : α + β = 1
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1
  ρu_pos : 0 < ρu

namespace BML

variable (B : BML)

/-- Burnt density `ρ_b = (1 - γ) ρ_u`. -/
def ρb : ℝ := (1 - B.γ) * B.ρu

/-- Mean density `ρ̄ = α ρ_u + β ρ_b`. -/
def ρbar : ℝ := B.α * B.ρu + B.β * B.ρb

/-- Reynolds mean of the progress variable, `c̄ = β`, Eq. (2.42). -/
def cbar : ℝ := B.β

/-- Favre mean of the progress variable, `c̃ = \overline{ρc}/ρ̄ = β ρ_b/ρ̄`, Eq. (2.41). -/
def ctilde : ℝ := B.β * B.ρb / B.ρbar

theorem β_le_one : B.β ≤ 1 := by
  linarith [B.α_nonneg, B.α_add_β]

theorem ρbar_eq : B.ρbar = B.ρu * (1 - B.β * B.γ) := by
  have hα : B.α = 1 - B.β := by linarith [B.α_add_β]
  unfold ρbar ρb
  rw [hα]
  ring

theorem one_sub_βγ_pos : 0 < 1 - B.β * B.γ := by
  have h1 : B.β * B.γ ≤ B.γ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr B.β_le_one) B.γ_nonneg]
  linarith [B.γ_lt_one]

theorem ρbar_pos : 0 < B.ρbar := by
  rw [B.ρbar_eq]
  exact mul_pos B.ρu_pos B.one_sub_βγ_pos

/-- Eq. (2.40): `ρ̄/ρ_u = 1 - βγ`. -/
theorem ρbar_div_ρu : B.ρbar / B.ρu = 1 - B.β * B.γ := by
  have := B.ρu_pos.ne'
  rw [B.ρbar_eq]
  field_simp_ring

theorem ctilde_eq : B.ctilde = B.β * (1 - B.γ) / (1 - B.β * B.γ) := by
  have h := B.one_sub_βγ_pos.ne'
  have hρ := B.ρu_pos.ne'
  unfold ctilde ρb
  rw [B.ρbar_eq]
  field_simp_ring

/-- Eq. (2.41): `c̃ = (ρ_u/ρ̄) β (1 - γ)`. -/
theorem ctilde_eq' : B.ctilde = B.ρu / B.ρbar * B.β * (1 - B.γ) := by
  unfold ctilde ρb
  ring

theorem one_sub_ctilde : 1 - B.ctilde = B.α * B.ρu / B.ρbar := by
  have hρ := B.ρbar_pos.ne'
  unfold ctilde
  rw [eq_div_iff hρ, sub_mul, div_mul_cancel₀ _ hρ, one_mul]
  unfold ρbar
  ring

theorem one_sub_γ_mul : 1 - B.γ * (1 - B.ctilde) = (1 - B.γ) / (1 - B.β * B.γ) := by
  have h := B.one_sub_βγ_pos.ne'
  rw [B.ctilde_eq]
  field_simp_ring

/-- Eq. (2.43): `c̄ = c̃/(1 - γ(1 - c̃))`. -/
theorem cbar_eq : B.cbar = B.ctilde / (1 - B.γ * (1 - B.ctilde)) := by
  have h := B.one_sub_βγ_pos.ne'
  have hγ := (sub_pos.mpr B.γ_lt_one).ne'
  rw [B.one_sub_γ_mul, B.ctilde_eq]
  unfold cbar
  field_simp_ring

/-- Eq. (2.44): `ρ̄/ρ_u = (1 - γ)/(1 - γ(1 - c̃))`. -/
theorem ρbar_div_ρu' : B.ρbar / B.ρu = (1 - B.γ) / (1 - B.γ * (1 - B.ctilde)) := by
  have h := B.one_sub_βγ_pos.ne'
  have hγ := (sub_pos.mpr B.γ_lt_one).ne'
  rw [B.ρbar_div_ρu, B.one_sub_γ_mul]
  field_simp_ring

/-- Favre variance in the bimodal limit: `\widetilde{c''²} = c̃(1 - c̃)`. -/
theorem favre_variance :
    (B.α * B.ρu * (0 - B.ctilde) ^ 2 + B.β * B.ρb * (1 - B.ctilde) ^ 2) / B.ρbar
      = B.ctilde * (1 - B.ctilde) := by
  have hρ := B.ρbar_pos.ne'
  rw [B.one_sub_ctilde]
  unfold ctilde
  field_simp
  unfold ρbar
  ring

/-- Favre mean velocity in the bimodal limit, from the conditional mean velocities `ū_u` in
unburned and `ū_b` in burnt gas. -/
def utilde (uu ub : ℝ) : ℝ := (B.α * B.ρu * uu + B.β * B.ρb * ub) / B.ρbar

/-- Eq. (2.46): `ũ = (1 - c̃) ū_u + c̃ ū_b`. -/
theorem utilde_eq (uu ub : ℝ) : B.utilde uu ub = (1 - B.ctilde) * uu + B.ctilde * ub := by
  have hρ := B.ρbar_pos.ne'
  rw [B.one_sub_ctilde]
  unfold utilde ctilde
  field_simp_ring

/-- Eq. (2.47): the turbulent flux of the progress variable in the bimodal limit,
`\widetilde{u''c''} = c̃(1 - c̃)(ū_b - ū_u)`. -/
theorem flux_eq (uu ub : ℝ) :
    (B.α * B.ρu * (uu - B.utilde uu ub) * (0 - B.ctilde)
      + B.β * B.ρb * (ub - B.utilde uu ub) * (1 - B.ctilde)) / B.ρbar
      = B.ctilde * (1 - B.ctilde) * (ub - uu) := by
  have hρ := B.ρbar_pos.ne'
  rw [B.utilde_eq, B.one_sub_ctilde]
  unfold ctilde
  field_simp
  unfold ρbar
  ring

/-- Eq. (2.39): with `T = T_u + c(T_b - T_u)` and `γ = (T_b - T_u)/T_b`,
`ρ/ρ_u = T_u/T = (1 - γ)/(1 - γ(1 - c))`. -/
theorem density_ratio (Tu Tb c : ℝ) (hTu : 0 < Tu) (hTb : 0 < Tb) (hc0 : 0 ≤ c)
    (hTub : Tu ≤ Tb) :
    Tu / (Tu + c * (Tb - Tu)) = (1 - (Tb - Tu) / Tb) / (1 - (Tb - Tu) / Tb * (1 - c)) := by
  have hT : 0 < Tu + c * (Tb - Tu) := by
    have := mul_nonneg hc0 (sub_nonneg.mpr hTub)
    linarith
  have hTb' := hTb.ne'
  have hT' := hT.ne'
  have hden : 1 - (Tb - Tu) / Tb * (1 - c) = (Tu + c * (Tb - Tu)) / Tb := by
    field_simp_ring
  rw [hden]
  field_simp_ring

end BML

end PetersTC
