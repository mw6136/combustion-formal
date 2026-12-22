import PetersTC.Ch1.Scales

/-!
# Flame kinematics and characteristic scales (Peters, Sections 2.2–2.3, 2.5, 2.10, 2.12)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Mass balances across a thin flame front, the Gibson and related length scales, and the
Damköhler area ratio.

## Main results

* `Kinematics.expansion` — the gas expansion parameter `γ = (ρ_u - ρ_b)/ρ_u`, Eq. (2.17).
* `Kinematics.normal_velocity_burnt` — the normal velocity jump across a flame, Eqs. (2.7)–(2.9).
* `Kinematics.spherical_flame` — kinematics of a spherical flame, Eqs. (2.14)–(2.22).
* `Kinematics.velocity_jump` — the normal velocity jump in terms of the gas expansion parameter,
  Eqs. (2.86)–(2.87).
* `Kinematics.midpoint_velocity` — the burning velocity at the midpoint of the front, Eq. (2.207).
* `Kinematics.velocity_ratio_eq_area_ratio` — Damköhler's relation `s_T/s_L = A_T/A`,
  Eqs. (2.157)–(2.158).
* `Gibson.length_eq`, `Gibson.ratio`, `Gibson.bounds` — the Gibson scale, Eqs. (2.30)–(2.32).
* `Gibson.obukhov_corrsin_iff`, `Gibson.obukhov_corrsin_eq_kolmogorov` — the Obukhov–Corrsin scale,
  Eq. (2.33).
* `Gibson.mixing_length_eq` — the mixing length scale, Eq. (2.35).
-/

noncomputable section

namespace PetersTC

namespace Kinematics

/-- Gas expansion parameter `γ = (ρ_u - ρ_b)/ρ_u`, Eq. (2.17). -/
def expansion (ρu ρb : ℝ) : ℝ := (ρu - ρb) / ρu

theorem one_sub_expansion {ρu ρb : ℝ} (hρu : ρu ≠ 0) : 1 - expansion ρu ρb = ρb / ρu := by
  rw [expansion]
  field_simp_ring

theorem mul_one_sub_expansion {ρu ρb : ℝ} (hρu : ρu ≠ 0) :
    ρu * (1 - expansion ρu ρb) = ρb := by
  rw [one_sub_expansion hρu]
  field_simp_ring

theorem one_sub_expansion_ne_zero {ρu ρb : ℝ} (hρu : ρu ≠ 0) (hρb : ρb ≠ 0) :
    1 - expansion ρu ρb ≠ 0 := by
  rw [one_sub_expansion hρu]
  exact div_ne_zero hρb hρu

/-- Eqs. (2.7)–(2.9): conservation of the normal mass flux, `(ρvₙ)_u = (ρvₙ)_b`, gives
`v_{n,b} = (ρ_u/ρ_b) v_{n,u}`. -/
theorem normal_velocity_burnt {ρu ρb vnu vnb : ℝ} (hρb : ρb ≠ 0) (h : ρu * vnu = ρb * vnb) :
    vnb = ρu / ρb * vnu := by
  rw [div_mul_eq_mul_div, eq_div_iff hρb]
  linear_combination -h

/-- Eqs. (2.14)–(2.22): a spherical flame with velocity `v_u` of the unburned gas at the front
and burnt gas at rest. With propagation speed `r_f' = dr_f/dt`, the relations `r_f' = v_u + s_{L,u}`
(2.14), `r_f' = s_{L,b}` (2.15) and the mass balance (2.16) give (2.18)–(2.22) and
`ρ_u s_{L,u} = ρ_b s_{L,b}`. -/
theorem spherical_flame {ρu ρb vu rf' sLu sLb : ℝ} (hρu : ρu ≠ 0) (hρb : ρb ≠ 0)
    (h14 : rf' = vu + sLu) (h15 : rf' = 0 + sLb) (h16 : ρu * (vu - rf') = ρb * (0 - rf')) :
    expansion ρu ρb * rf' = vu ∧ (1 - expansion ρu ρb) * rf' = sLu ∧
      vu = expansion ρu ρb / (1 - expansion ρu ρb) * sLu ∧ rf' = sLb ∧
      sLb = sLu / (1 - expansion ρu ρb) ∧ ρu * sLu = ρb * sLb := by
  have hne := one_sub_expansion_ne_zero hρu hρb
  have hγ := mul_one_sub_expansion (ρb := ρb) hρu
  have h18 : expansion ρu ρb * rf' = vu := by
    rw [expansion, div_mul_eq_mul_div, div_eq_iff hρu]
    linear_combination -h16
  have h20 : (1 - expansion ρu ρb) * rf' = sLu := by linear_combination h14 - h18
  have h21 : rf' = sLb := by linear_combination h15
  refine ⟨h18, h20, ?_, h21, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination (expansion ρu ρb - 1) * h18 + expansion ρu ρb * h20
  · rw [eq_div_iff hne]
    linear_combination h20 - (1 - expansion ρu ρb) * h21
  · linear_combination -ρu * h20 + rf' * hγ + ρb * h21

section Jump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Eqs. (2.86)–(2.87): with unit normal `n` pointing into the unburned gas, burning velocity
`s_{L,u} = n·(dx_f/dt - v_u)` (Eq. (2.55)) and the normal mass balance (2.86), the normal
velocity jump is `n·(v_u - v_b) = γ/(1 - γ) s_{L,u}`. -/
theorem velocity_jump {n vu vb xf' : E} {ρu ρb sLu : ℝ} (hρu : ρu ≠ 0) (hρb : ρb ≠ 0)
    (h55 : ⟪n, xf' - vu⟫ = sLu) (h86 : ρu * ⟪n, vu - xf'⟫ = ρb * ⟪n, vb - xf'⟫) :
    ⟪n, vu - vb⟫ = expansion ρu ρb / (1 - expansion ρu ρb) * sLu := by
  have hratio : expansion ρu ρb / (1 - expansion ρu ρb) = (ρu - ρb) / ρb := by
    rw [one_sub_expansion hρu, expansion]
    field_simp_ring
  rw [hratio]
  simp only [inner_sub_right] at h55 h86 ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hρb]
  linear_combination h86 + (ρu - ρb) * h55

end Jump

/-- Eq. (2.207): the mean of the burning velocities relative to the unburned and the burnt gas,
`s_{L,u} = (1 - γ) s_{L,b}` (Eq. (2.22)), is `s_{L,b}(1 - γ/2)`. -/
theorem midpoint_velocity {γ sLb : ℝ} : ((1 - γ) * sLb + sLb) / 2 = sLb * (1 - γ / 2) := by
  ring

/-- Eqs. (2.157)–(2.158): if the mass flux through the wrinkled surface `A_T` with velocity `s_L`
equals that through the cross section `A` with velocity `s_T`, then `s_T/s_L = A_T/A`. -/
theorem velocity_ratio_eq_area_ratio {ρu sL sT AT A : ℝ} (hρu : ρu ≠ 0) (hsL : sL ≠ 0)
    (hA : A ≠ 0) (h : ρu * sL * AT = ρu * sT * A) : sT / sL = AT / A := by
  rw [div_eq_div_iff hsL hA]
  have h' : ρu * (sT * A - AT * sL) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hρu
  · linear_combination h0

end Kinematics

namespace Gibson

/-- Eq. (2.31): an eddy of size `ℓₙ` with turnover velocity `vₙ = s_L` in the inertial range,
`ε = vₙ³/ℓₙ` (Eq. (1.57)), has size `ℓ_G = s_L³/ε`. -/
theorem length_eq {ε sL ℓn vn : ℝ} (hℓ : ℓn ≠ 0) (hε0 : ε ≠ 0) (hε : ε = vn ^ 3 / ℓn)
    (hv : vn = sL) : ℓn = sL ^ 3 / ε := by
  rw [eq_div_iff hε0, hε, ← hv]
  field_simp_ring

/-- Eq. (2.32): with `ε = v'³/ℓ`, `ℓ_G/ℓ = (s_L/v')³`. -/
theorem ratio {sL v ℓ : ℝ} (hv : v ≠ 0) (hℓ : ℓ ≠ 0) :
    sL ^ 3 / (v ^ 3 / ℓ) / ℓ = (sL / v) ^ 3 := by
  field_simp_ring

/-- Eq. (2.30): if `v_η ≤ s_L ≤ v'`, the Gibson scale `s_L³/ε` lies between `η = v_η³/ε` and
`ℓ = v'³/ε`. -/
theorem bounds {sL v vη ℓ η ε : ℝ} (hε : 0 < ε) (hvη : 0 ≤ vη) (h1 : vη ≤ sL) (h2 : sL ≤ v)
    (hℓ : ℓ = v ^ 3 / ε) (hη : η = vη ^ 3 / ε) : η ≤ sL ^ 3 / ε ∧ sL ^ 3 / ε ≤ ℓ := by
  rw [hℓ, hη]
  constructor
  · apply div_le_div_of_nonneg_right _ hε.le
    exact pow_le_pow_left₀ hvη h1 3
  · apply div_le_div_of_nonneg_right _ hε.le
    exact pow_le_pow_left₀ (hvη.trans h1) h2 3

/-- Eq. (2.33): the Obukhov–Corrsin scale is the eddy size whose turnover time `tₙ`, with
`tₙ³ = ℓₙ²/ε` (Eq. (1.57)), equals the diffusion time `ℓₙ²/D`; this holds exactly when
`ℓₙ⁴ = D³/ε`. -/
theorem obukhov_corrsin_iff {ℓ D ε : ℝ} (hℓ : ℓ ≠ 0) (hD : D ≠ 0) (hε : ε ≠ 0) :
    (ℓ ^ 2 / D) ^ 3 = ℓ ^ 2 / ε ↔ ℓ ^ 4 = D ^ 3 / ε := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 3 hD) hε, eq_div_iff hε]
  constructor
  · intro h
    have h' : ℓ ^ 2 * (ℓ ^ 4 * ε - D ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hℓ
    · linear_combination h0
  · intro h
    linear_combination ℓ ^ 2 * h

/-- Eq. (2.33) with `D = ν`: the Obukhov–Corrsin scale equals the Kolmogorov scale. -/
theorem obukhov_corrsin_eq_kolmogorov {ν ε : ℝ} (K : Kolmogorov ν ε) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ℓ ^ 4 = ν ^ 3 / ε) : ℓ = K.η :=
  eq_of_pow_four_eq_of_nonneg hℓ K.η_pos.le (h.trans K.η_pow.symm)

/-- Eq. (2.35): the eddy whose turnover time equals the quench time `t_q`, with `ε = ℓₘ²/t_q³`
(Eq. (1.57); the book's text cites (1.59) here, see the corrigendum in the README), has size
`ℓₘ = (ε t_q³)^{1/2}`. -/
theorem mixing_length_eq {ε ℓ tq : ℝ} (hℓ : 0 ≤ ℓ) (htq : tq ≠ 0) (h : ε = ℓ ^ 2 / tq ^ 3) :
    ℓ = Real.sqrt (ε * tq ^ 3) := by
  apply eq_sqrt_of_sq_eq hℓ
  rw [h, div_mul_cancel₀ _ (pow_ne_zero 3 htq)]

end Gibson

end PetersTC
