import PetersTC.Ch3.MixtureFraction

/-!
# The Burke–Schumann solution (Peters, Section 3.3)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

For infinitely fast one-step chemistry, fuel and oxygen cannot coexist, and the mass
fractions are piecewise linear in the mixture fraction (Eq. (3.24)); with unity Lewis
numbers the temperature is piecewise linear as well (Eqs. (3.25)–(3.27)).

## Main results

* `YF_BS`, `YO_BS` — the Burke–Schumann fuel and oxygen mass fractions, Eq. (3.24).
* `YF_BS_nonneg`, `YO_BS_nonneg`, `YF_BS_mul_YO_BS` — the profiles are nonnegative and never
  overlap.
* `Z_BS` — they reproduce the mixture fraction (3.9).
* `BS_unique` — they are the only nonnegative, non-overlapping profiles with that mixture fraction.
* `T_BS` — the Burke–Schumann temperature, the unburned temperature (3.27) plus the heat released by
  the fuel consumed.
* `T_BS_lean`, `T_BS_rich`, `T_BS_continuous_at_Zst`, `T_BS_excess_le` — Eqs. (3.25)–(3.27) and the
  peak at `Z_st`.
-/

noncomputable section

namespace PetersTC

namespace TwoFeed

variable (S : TwoFeed)

/-- Burke–Schumann fuel mass fraction, Eq. (3.24). -/
def YF_BS (z : ℝ) : ℝ := if z ≤ S.Zst then 0 else S.YF1 * (z - S.Zst) / (1 - S.Zst)

/-- Burke–Schumann oxygen mass fraction, Eq. (3.24). -/
def YO_BS (z : ℝ) : ℝ := if z ≤ S.Zst then S.YO2 * (1 - z / S.Zst) else 0

theorem YF_BS_nonneg (z : ℝ) : 0 ≤ S.YF_BS z := by
  unfold YF_BS
  split_ifs with h
  · exact le_refl 0
  · have h1 : 0 < 1 - S.Zst := by linarith [S.Zst_lt_one]
    have h2 : 0 < z - S.Zst := by linarith
    exact div_nonneg (mul_nonneg S.YF1_pos.le h2.le) h1.le

theorem YO_BS_nonneg (z : ℝ) : 0 ≤ S.YO_BS z := by
  unfold YO_BS
  split_ifs with h
  · have h1 : z / S.Zst ≤ 1 := (div_le_one S.Zst_pos).mpr h
    exact mul_nonneg S.YO2_pos.le (by linarith)
  · exact le_refl 0

/-- Fuel and oxygen do not coexist in the Burke–Schumann limit. -/
theorem YF_BS_mul_YO_BS (z : ℝ) : S.YF_BS z * S.YO_BS z = 0 := by
  unfold YF_BS YO_BS
  split_ifs <;> simp

/-- The Burke–Schumann profiles (3.24) have mixture fraction `z` in the sense of (3.9). -/
theorem Z_BS (z : ℝ) : S.Z (S.YF_BS z) (S.YO_BS z) = z := by
  have hd := S.denom_pos.ne'
  have hY := S.YO2_pos.ne'
  have hν := S.ν_pos.ne'
  have hF := S.YF1_pos.ne'
  unfold YF_BS YO_BS
  split_ifs with h
  · unfold Z Zst
    field_simp_ring
  · unfold Z
    rw [S.one_sub_Zst]
    unfold Zst
    field_simp_ring

/-- Conversely, nonnegative fuel and oxygen mass fractions that never coexist
(`Y_F Y_{O₂} = 0`) and have mixture fraction `z` are exactly the Burke–Schumann
profiles (3.24). -/
theorem BS_unique (z YF YO : ℝ) (hF : 0 ≤ YF) (hO : 0 ≤ YO) (hprod : YF * YO = 0)
    (hz : S.Z YF YO = z) : YF = S.YF_BS z ∧ YO = S.YO_BS z := by
  have hd := S.denom_pos
  have hν := S.ν_pos
  have hzdef : S.ν * YF - YO + S.YO2 = z * (S.ν * S.YF1 + S.YO2) := by
    unfold Z at hz
    rw [div_eq_iff hd.ne'] at hz
    exact hz
  have hZst := S.Zst_mul_denom
  rcases mul_eq_zero.mp hprod with h0 | h0
  · -- no fuel: the lean side `z ≤ Z_st`
    subst h0
    have hle : z ≤ S.Zst := by
      by_contra hlt
      push_neg at hlt
      have h2 := mul_lt_mul_of_pos_right hlt hd
      linarith
    rw [YF_BS, YO_BS, if_pos hle, if_pos hle]
    refine ⟨rfl, ?_⟩
    have e : S.YO2 * (1 - z / S.Zst) = S.YO2 - z * (S.ν * S.YF1 + S.YO2) := by
      have := S.YO2_pos.ne'
      have := hd.ne'
      unfold Zst
      field_simp_ring
    rw [e]
    linarith
  · -- no oxygen: the rich side `z ≥ Z_st`
    subst h0
    by_cases hle : z ≤ S.Zst
    · have h1 : S.ν * YF ≤ 0 := by
        have h2 := mul_le_mul_of_nonneg_right hle hd.le
        linarith
      have hYF0 : YF = 0 := by nlinarith
      have hzeq : z = S.Zst := by
        have h3 : z * (S.ν * S.YF1 + S.YO2) = S.Zst * (S.ν * S.YF1 + S.YO2) := by
          rw [hZst]
          rw [hYF0] at hzdef
          linarith
        exact mul_right_cancel₀ hd.ne' h3
      rw [YF_BS, YO_BS, if_pos hle, if_pos hle, hzeq, div_self S.Zst_pos.ne']
      exact ⟨hYF0, by ring⟩
    · push_neg at hle
      rw [YF_BS, YO_BS, if_neg (not_le.mpr hle), if_neg (not_le.mpr hle)]
      refine ⟨?_, rfl⟩
      have e1 : YF = (z * (S.ν * S.YF1 + S.YO2) - S.YO2) / S.ν := by
        rw [eq_div_iff hν.ne']
        linarith
      have e2 : S.YF1 * (z - S.Zst) / (1 - S.Zst) =
          (z * (S.ν * S.YF1 + S.YO2) - S.YO2) / S.ν := by
        rw [S.one_sub_Zst]
        have := S.YF1_pos.ne'
        have := hν.ne'
        have := hd.ne'
        unfold Zst
        field_simp_ring
      rw [e2]
      exact e1

/-- Unburnt temperature, linear in the mixture fraction, Eq. (3.27). -/
def Tu (T1 T2 z : ℝ) : ℝ := T2 + z * (T1 - T2)

/-- Burke–Schumann temperature: the unburned temperature plus the heat released by the fuel
consumed, `T = T_u(Z) + q_F (Y_{F,u} - Y_F)` with `q_F = Q/(c_p ν'_F W_F)` and
`Y_{F,u} = Y_{F,1} Z`. -/
def T_BS (T1 T2 qF z : ℝ) : ℝ := Tu T1 T2 z + qF * (S.YF1 * z - S.YF_BS z)

/-- Eq. (3.25): lean side. -/
theorem T_BS_lean (T1 T2 qF z : ℝ) (hz : z ≤ S.Zst) :
    S.T_BS T1 T2 qF z = Tu T1 T2 z + qF * S.YF1 * z := by
  unfold T_BS YF_BS
  rw [if_pos hz]
  ring

/-- Eq. (3.26): rich side, with `Q/(c_p ν'_{O₂} W_{O₂}) = q_F/ν`. -/
theorem T_BS_rich (T1 T2 qF z : ℝ) (hz : S.Zst < z) :
    S.T_BS T1 T2 qF z = Tu T1 T2 z + qF / S.ν * S.YO2 * (1 - z) := by
  unfold T_BS YF_BS
  rw [if_neg (not_le.mpr hz), S.one_sub_Zst]
  have := S.ν_pos.ne'
  have := S.YF1_pos.ne'
  have := S.denom_pos.ne'
  unfold Zst
  field_simp_ring

/-- The lean and rich branches (3.25)–(3.26) agree at `Z = Z_st`. -/
theorem T_BS_continuous_at_Zst (T1 T2 qF : ℝ) :
    Tu T1 T2 S.Zst + qF * S.YF1 * S.Zst = Tu T1 T2 S.Zst + qF / S.ν * S.YO2 * (1 - S.Zst) := by
  rw [S.one_sub_Zst]
  have := S.ν_pos.ne'
  have := S.denom_pos.ne'
  unfold Zst
  field_simp_ring

/-- The temperature rise above the mixing line peaks at the stoichiometric mixture. -/
theorem T_BS_excess_le (T1 T2 qF z : ℝ) (hq : 0 ≤ qF) :
    S.T_BS T1 T2 qF z - Tu T1 T2 z ≤ qF * S.YF1 * S.Zst := by
  by_cases hz : z ≤ S.Zst
  · rw [S.T_BS_lean T1 T2 qF z hz]
    have := mul_le_mul_of_nonneg_left hz (mul_nonneg hq S.YF1_pos.le)
    linarith
  · push_neg at hz
    have hc : qF * S.YF1 * S.Zst = qF / S.ν * S.YO2 * (1 - S.Zst) := by
      have := S.T_BS_continuous_at_Zst T1 T2 qF
      linarith
    rw [S.T_BS_rich T1 T2 qF z hz, hc]
    have hk : 0 ≤ qF / S.ν * S.YO2 := by
      have := S.ν_pos
      have := S.YO2_pos
      positivity
    have := mul_le_mul_of_nonneg_left (show 1 - z ≤ 1 - S.Zst by linarith) hk
    linarith

end TwoFeed

end PetersTC
