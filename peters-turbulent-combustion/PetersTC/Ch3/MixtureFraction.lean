import PetersTC.Basic

/-!
# The mixture fraction (Peters, Section 3.2)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

A two-feed system has a fuel stream (fuel mass fraction `Y_{F,1}`) and an oxidizer stream
(oxygen mass fraction `Y_{O₂,2}`); `ν` is the stoichiometric oxygen-to-fuel mass ratio.

## Main results

* `TwoFeed.Z`, `TwoFeed.Zst` — the mixture fraction (3.9) and its stoichiometric value (3.11).
* `TwoFeed.Z_reaction_invariant` — `Z` is unchanged by stoichiometric reaction, Eqs. (3.2)–(3.3).
* `TwoFeed.Z_unburnt` — the mixture fraction (3.9) of the unburned mixture (3.7)–(3.8).
* `TwoFeed.Z_stoich`, `TwoFeed.Zst_eq` — the stoichiometric mixture fraction, Eqs. (3.10)–(3.11).
* `TwoFeed.equivalence_ratio` — the equivalence ratio of the unburned mixture, Eqs. (3.12)–(3.13).
* `TransportOp.affine_conserved` — affine combinations of conserved scalars are conserved, the step
  from (3.18) to (3.21)–(3.23).
* `TransportOp.mixtureFraction_conserved` — `Z` obeys the source-free equation (3.23).
* `Bilger.normalized_eq_Z` — Bilger's coupling-function definition (3.19)–(3.22) reduces to (3.9)
  for a hydrocarbon fuel.
-/

noncomputable section

namespace PetersTC

/-- A two-feed nonpremixed system. -/
structure TwoFeed where
  /-- stoichiometric oxygen-to-fuel mass ratio `ν = ν'_{O₂}W_{O₂}/(ν'_F W_F)` -/
  ν : ℝ
  /-- fuel mass fraction in the fuel stream -/
  YF1 : ℝ
  /-- oxygen mass fraction in the oxidizer stream -/
  YO2 : ℝ
  ν_pos : 0 < ν
  YF1_pos : 0 < YF1
  YO2_pos : 0 < YO2

namespace TwoFeed

variable (S : TwoFeed)

/-- Mixture fraction from the fuel and oxygen mass fractions, Eq. (3.9). -/
def Z (YF YO : ℝ) : ℝ := (S.ν * YF - YO + S.YO2) / (S.ν * S.YF1 + S.YO2)

/-- Stoichiometric mixture fraction, Eq. (3.11). -/
def Zst : ℝ := S.YO2 / (S.ν * S.YF1 + S.YO2)

theorem denom_pos : 0 < S.ν * S.YF1 + S.YO2 := by
  have := S.ν_pos
  have := S.YF1_pos
  have := S.YO2_pos
  positivity

/-- Eq. (3.11): `Z_st = [1 + νY_{F,1}/Y_{O₂,2}]⁻¹`. -/
theorem Zst_eq : S.Zst = (1 + S.ν * S.YF1 / S.YO2)⁻¹ := by
  have h1 := S.YO2_pos.ne'
  have e : 1 + S.ν * S.YF1 / S.YO2 = (S.ν * S.YF1 + S.YO2) / S.YO2 := by
    field_simp_ring
  unfold Zst
  rw [e, inv_div]

theorem Zst_pos : 0 < S.Zst := div_pos S.YO2_pos S.denom_pos

theorem one_sub_Zst : 1 - S.Zst = S.ν * S.YF1 / (S.ν * S.YF1 + S.YO2) := by
  have h := S.denom_pos.ne'
  unfold Zst
  field_simp_ring

theorem Zst_lt_one : S.Zst < 1 := by
  have h : 0 < 1 - S.Zst := by
    rw [S.one_sub_Zst]
    have := S.ν_pos
    have := S.YF1_pos
    have := S.YO2_pos
    positivity
  linarith

/-- `Z_st (νY_{F,1} + Y_{O₂,2}) = Y_{O₂,2}`. -/
theorem Zst_mul_denom : S.Zst * (S.ν * S.YF1 + S.YO2) = S.YO2 := by
  have h := S.denom_pos.ne'
  unfold Zst
  field_simp_ring

/-- Eqs. (3.7)–(3.9): the unburned mixture `Y_F = Y_{F,1}Z`, `Y_{O₂} = Y_{O₂,2}(1 - Z)` has
mixture fraction `Z`. -/
theorem Z_unburnt (z : ℝ) : S.Z (S.YF1 * z) (S.YO2 * (1 - z)) = z := by
  have h := S.denom_pos.ne'
  unfold Z
  field_simp_ring

/-- Eqs. (3.2)–(3.3): consuming fuel and oxygen in stoichiometric proportion
(`dY_{O₂} = ν dY_F`) leaves the mixture fraction unchanged. -/
theorem Z_reaction_invariant (YF YO d : ℝ) : S.Z (YF - d) (YO - S.ν * d) = S.Z YF YO := by
  unfold Z
  congr 1
  ring

/-- Eqs. (3.10)–(3.11): a stoichiometric mixture (`νY_F - Y_{O₂} = 0`) has `Z = Z_st`. -/
theorem Z_stoich (YF YO : ℝ) (h : S.ν * YF - YO = 0) : S.Z YF YO = S.Zst := by
  unfold Z Zst
  rw [h, zero_add]

/-- Eqs. (3.12)–(3.13): the equivalence ratio of the unburned mixture,
`φ = νY_{F,u}/Y_{O₂,u} = (Z/(1 - Z)) (1 - Z_st)/Z_st`. -/
theorem equivalence_ratio (z : ℝ) (hz1 : z ≠ 1) :
    S.ν * (S.YF1 * z) / (S.YO2 * (1 - z)) = z / (1 - z) * ((1 - S.Zst) / S.Zst) := by
  have h1 := S.YO2_pos.ne'
  have h2 := S.denom_pos.ne'
  have h3 : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  rw [S.one_sub_Zst]
  unfold Zst
  field_simp_ring

end TwoFeed

/-- A scalar transport operator `L[φ] = ρ∂φ/∂t + ρv·∇φ - ∇·(ρD∇φ)` with equal diffusivities,
abstracted as a linear map on fields that annihilates constants. -/
structure TransportOp (F : Type*) [AddCommGroup F] [Module ℝ F] where
  /-- the operator -/
  L : F →ₗ[ℝ] F
  /-- the constant field `1` -/
  one : F
  /-- constants are transported without change -/
  L_one : L one = 0

namespace TransportOp

variable {F : Type*} [AddCommGroup F] [Module ℝ F] (T : TransportOp F)

/-- Eqs. (3.18)–(3.23): if the element mass fractions `Z_j` satisfy the source-free equation
`L[Z_j] = 0`, so does every affine combination, in particular the coupling function `β`
(3.20) and the normalized mixture fraction `(β - β₂)/(β₁ - β₂)` (3.21). -/
theorem affine_conserved {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Zj : ι → F) (b : ℝ)
    (h : ∀ j ∈ s, T.L (Zj j) = 0) :
    T.L (∑ j ∈ s, a j • Zj j + b • T.one) = 0 := by
  rw [map_add, map_sum, map_smul, T.L_one, smul_zero, add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul, h j hj, smul_zero]

/-- Eqs. (3.2), (3.9), (3.23): with equal diffusivities, if `L[Y_F] = ω_F` and the oxygen
source is stoichiometrically coupled, `L[Y_{O₂}] = ν ω_F`, then the mixture fraction
`Z = (νY_F - Y_{O₂} + Y_{O₂,2})/(νY_{F,1} + Y_{O₂,2})` satisfies `L[Z] = 0`. -/
theorem mixtureFraction_conserved (S : TwoFeed) (YF YO ωF : F) (hF : T.L YF = ωF)
    (hO : T.L YO = S.ν • ωF) :
    T.L ((S.ν * S.YF1 + S.YO2)⁻¹ • (S.ν • YF - YO + S.YO2 • T.one)) = 0 := by
  simp only [map_smul, map_add, map_sub, hF, hO, T.L_one, smul_zero, add_zero, sub_self]

end TransportOp

namespace Bilger

/-- Molecular weight of the fuel `C_mH_n`. -/
def WF (m n WC WH : ℝ) : ℝ := m * WC + n * WH

/-- Coupling function (3.20) evaluated for unburned mixtures of a `C_mH_n` fuel (with
`ν'_F = 1`): `Z_C = mW_C Y_F/W_F`, `Z_H = nW_H Y_F/W_F` (3.19), and all oxygen atoms in `O₂`,
`Z_O = Y_{O₂}`. Here `νO = ν'_{O₂}`. -/
def coupling (m n WC WH νO WO2 YF YO : ℝ) : ℝ :=
  (m * WC * YF / WF m n WC WH) / (m * WC) + (n * WH * YF / WF m n WC WH) / (n * WH)
    - 2 * YO / (νO * WO2)

theorem coupling_eq (m n WC WH νO WO2 YF YO : ℝ) (hm : 0 < m) (hn : 0 < n) (hWC : 0 < WC)
    (hWH : 0 < WH) :
    coupling m n WC WH νO WO2 YF YO = 2 * YF / WF m n WC WH - 2 * YO / (νO * WO2) := by
  have hWF : WF m n WC WH ≠ 0 := by
    unfold WF
    positivity
  have h1 : m * WC ≠ 0 := by positivity
  have h2 : n * WH ≠ 0 := by positivity
  have hm' := hm.ne'
  have hn' := hn.ne'
  have hWC' := hWC.ne'
  have hWH' := hWH.ne'
  unfold coupling
  have e1 : m * WC * YF / WF m n WC WH / (m * WC) = YF / WF m n WC WH := by
    field_simp_ring
  have e2 : n * WH * YF / WF m n WC WH / (n * WH) = YF / WF m n WC WH := by
    field_simp_ring
  rw [e1, e2]
  ring

/-- Eqs. (3.19)–(3.22): normalizing the coupling function between the fuel stream
(`Y_F = Y_{F,1}`, `Y_{O₂} = 0`) and the oxidizer stream (`Y_F = 0`, `Y_{O₂} = Y_{O₂,2}`)
reproduces the mixture fraction (3.9) with `ν = ν'_{O₂}W_{O₂}/W_F`. -/
theorem normalized_eq_Z (m n WC WH νO WO2 YF YO YF1 YO2 : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hWC : 0 < WC) (hWH : 0 < WH) (hνO : 0 < νO) (hWO2 : 0 < WO2) :
    (coupling m n WC WH νO WO2 YF YO - coupling m n WC WH νO WO2 0 YO2) /
        (coupling m n WC WH νO WO2 YF1 0 - coupling m n WC WH νO WO2 0 YO2)
      = (νO * WO2 / WF m n WC WH * YF - YO + YO2) /
        (νO * WO2 / WF m n WC WH * YF1 + YO2) := by
  have hWF : WF m n WC WH ≠ 0 := by
    unfold WF
    positivity
  have hc : 2 / (νO * WO2) ≠ 0 := by positivity
  have hν' := hνO.ne'
  have hW' := hWO2.ne'
  have h1 : coupling m n WC WH νO WO2 YF YO - coupling m n WC WH νO WO2 0 YO2
      = 2 / (νO * WO2) * (νO * WO2 / WF m n WC WH * YF - YO + YO2) := by
    rw [coupling_eq m n WC WH νO WO2 YF YO hm hn hWC hWH,
      coupling_eq m n WC WH νO WO2 0 YO2 hm hn hWC hWH]
    field_simp_ring
  have h2 : coupling m n WC WH νO WO2 YF1 0 - coupling m n WC WH νO WO2 0 YO2
      = 2 / (νO * WO2) * (νO * WO2 / WF m n WC WH * YF1 + YO2) := by
    rw [coupling_eq m n WC WH νO WO2 YF1 0 hm hn hWC hWH,
      coupling_eq m n WC WH νO WO2 0 YO2 hm hn hWC hWH]
    field_simp_ring
  rw [h1, h2, mul_div_mul_left _ _ hc]

end Bilger

end PetersTC
