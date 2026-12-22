import PetersTC.Ch1.Scales

/-!
# Scales and regimes of premixed turbulent combustion (Peters, Section 2.3)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The laminar flame is characterized by its burning velocity `s_L` and diffusivity `D`; the
turbulence by its intensity `v'` and integral length `ℓ`. With unity Schmidt number (`ν = D`)
and the inertial-range relation `ε = v'³/ℓ` taken as an equality, the Kolmogorov scales of
Section 1.4 follow, and the regime diagram (Fig. 2.8) is governed by exact algebraic
relations among the dimensionless groups.

## Main results

* `PremixedScales.ℓF`, `PremixedScales.tF`, `PremixedScales.Re`, `PremixedScales.Da` — the flame
  thickness and time and the turbulent Reynolds and Damköhler numbers, Eqs. (2.23)–(2.25).
* `PremixedScales.Ka_eq_ℓF_sq`, `PremixedScales.Ka_eq_vη_sq` — `Ka = ℓ_F²/η² = v_η²/s_L²`,
  Eq. (2.26).
* `PremixedScales.Re_eq` — `Re = Da² Ka²`, Eq. (2.27).
* `PremixedScales.Kaδ_eq` — `Ka_δ = δ² Ka`, Eq. (2.28).
* `PremixedScales.u_div_sL_eq_Re`, `PremixedScales.u_div_sL_cube` —
  `v'/s_L = Re (ℓ/ℓ_F)⁻¹ = Ka^{2/3} (ℓ/ℓ_F)^{1/3}`, Eq. (2.29).
* `PremixedScales.Ka_eq_one_iff`, `PremixedScales.Kaδ_eq_one_iff`, `PremixedScales.Kaδ_lt_one_iff` —
  regime boundaries: `Ka = 1` where `η = ℓ_F`, `Ka_δ = 1` where `η = δ ℓ_F`, and `Ka_δ < 1` exactly
  when `Ka < 100` for `δ = 0.1`.
* `PremixedScales.regime`, `PremixedScales.regime_thin_iff`,
  `PremixedScales.regime_corrugated_iff` — the classification of Fig. 2.8.
-/

noncomputable section

namespace PetersTC

/-- Laminar-flame and turbulence parameters for the premixed regime diagram. -/
structure PremixedScales where
  /-- laminar burning velocity `s_L` -/
  sL : ℝ
  /-- diffusivity `D`; with unity Schmidt number it also equals the viscosity `ν` -/
  D : ℝ
  /-- turbulence intensity `v'` -/
  u : ℝ
  /-- integral length scale `ℓ` -/
  ℓ : ℝ
  sL_pos : 0 < sL
  D_pos : 0 < D
  u_pos : 0 < u
  ℓ_pos : 0 < ℓ

namespace PremixedScales

variable (S : PremixedScales)

/-- Flame thickness `ℓ_F = D/s_L`, Eq. (2.23). -/
def ℓF : ℝ := S.D / S.sL

/-- Flame time `t_F = D/s_L²`, Eq. (2.23). -/
def tF : ℝ := S.D / S.sL ^ 2

/-- Dissipation from the inertial-range relation `ε = v'³/ℓ` (Eq. (1.55) as an equality). -/
def ε : ℝ := S.u ^ 3 / S.ℓ

/-- Turbulent Reynolds number `Re = v'ℓ/(s_L ℓ_F)`, Eq. (2.24). -/
def Re : ℝ := S.u * S.ℓ / (S.sL * S.ℓF)

/-- Turbulent Damköhler number `Da = s_L ℓ/(v' ℓ_F)`, Eq. (2.25). -/
def Da : ℝ := S.sL * S.ℓ / (S.u * S.ℓF)

theorem ℓF_pos : 0 < S.ℓF := div_pos S.D_pos S.sL_pos

theorem tF_pos : 0 < S.tF := div_pos S.D_pos (pow_pos S.sL_pos 2)

theorem ε_pos : 0 < S.ε := div_pos (pow_pos S.u_pos 3) S.ℓ_pos

/-- `s_L ℓ_F = D`, so with `ν = D` the Reynolds number (2.24) is `v'ℓ/ν`. -/
theorem sL_mul_ℓF : S.sL * S.ℓF = S.D := by
  have := S.sL_pos.ne'
  unfold ℓF
  field_simp_ring

/-- The flame time is the flame thickness divided by the burning velocity. -/
theorem tF_eq : S.tF = S.ℓF / S.sL := by
  have := S.sL_pos.ne'
  unfold tF ℓF
  field_simp_ring

variable (K : Kolmogorov S.D S.ε)

/-- Karlovitz number `Ka = t_F/t_η`, Eq. (2.26). -/
def Ka : ℝ := S.tF / K.tη

/-- Second Karlovitz number `Ka_δ = ℓ_δ²/η²` with inner-layer thickness `ℓ_δ = δ ℓ_F`,
Eq. (2.28). -/
def Kaδ (δ : ℝ) : ℝ := (δ * S.ℓF) ^ 2 / K.η ^ 2

theorem Ka_pos : 0 < S.Ka K := div_pos S.tF_pos K.tη_pos

/-- Eq. (2.26): `Ka = ℓ_F²/η²`. -/
theorem Ka_eq_ℓF_sq : S.Ka K = S.ℓF ^ 2 / K.η ^ 2 := by
  have hs := S.sL_pos.ne'
  have hD := S.D_pos.ne'
  have hε := S.ε_pos.ne'
  have hη := K.η_pos.ne'
  have ht := K.tη_pos.ne'
  apply eq_of_sq_eq_sq_of_nonneg (S.Ka_pos K).le
    (div_pos (pow_pos S.ℓF_pos 2) (pow_pos K.η_pos 2)).le
  have h1 : S.Ka K ^ 2 = S.tF ^ 2 / K.tη ^ 2 := by
    unfold Ka
    ring
  have h2 : (S.ℓF ^ 2 / K.η ^ 2) ^ 2 = S.ℓF ^ 4 / K.η ^ 4 := by ring
  rw [h1, h2, K.tη_sq, K.η_pow]
  unfold tF ℓF
  field_simp_ring

/-- Eq. (2.26): `Ka = v_η²/s_L²`. -/
theorem Ka_eq_vη_sq : S.Ka K = K.vη ^ 2 / S.sL ^ 2 := by
  have hs := S.sL_pos.ne'
  have hD := S.D_pos.ne'
  have hε := S.ε_pos.ne'
  have hη := K.η_pos.ne'
  rw [S.Ka_eq_ℓF_sq K]
  refine eq_of_sq_eq_sq_of_nonneg ?_ ?_ ?_
  · positivity
  · positivity
  have h2 : (S.ℓF ^ 2 / K.η ^ 2) ^ 2 = S.ℓF ^ 4 / K.η ^ 4 := by ring
  have h3 : (K.vη ^ 2 / S.sL ^ 2) ^ 2 = K.vη ^ 4 / S.sL ^ 4 := by ring
  rw [h2, h3, K.η_pow, K.vη_pow]
  unfold ℓF
  field_simp_ring

/-- Eq. (2.27): `Re = Da² Ka²`. -/
theorem Re_eq : S.Re = S.Da ^ 2 * S.Ka K ^ 2 := by
  have hs := S.sL_pos.ne'
  have hD := S.D_pos.ne'
  have hu := S.u_pos.ne'
  have hl := S.ℓ_pos.ne'
  have hη := K.η_pos.ne'
  rw [S.Ka_eq_ℓF_sq K]
  have h2 : (S.ℓF ^ 2 / K.η ^ 2) ^ 2 = S.ℓF ^ 4 / K.η ^ 4 := by ring
  rw [h2, K.η_pow]
  unfold Re Da ℓF ε
  field_simp_ring

/-- Eq. (2.28): `Ka_δ = δ² Ka`. -/
theorem Kaδ_eq (δ : ℝ) : S.Kaδ K δ = δ ^ 2 * S.Ka K := by
  rw [Kaδ, S.Ka_eq_ℓF_sq K]
  ring

/-- Eq. (2.29): `v'/s_L = Re (ℓ/ℓ_F)⁻¹`. -/
theorem u_div_sL_eq_Re : S.u / S.sL = S.Re * (S.ℓ / S.ℓF)⁻¹ := by
  have hs := S.sL_pos.ne'
  have hl := S.ℓ_pos.ne'
  have hF := S.ℓF_pos.ne'
  unfold Re
  field_simp_ring

/-- Eq. (2.29): `(v'/s_L)³ = Ka² (ℓ/ℓ_F)`, i.e. `v'/s_L = Ka^{2/3} (ℓ/ℓ_F)^{1/3}`. -/
theorem u_div_sL_cube : (S.u / S.sL) ^ 3 = S.Ka K ^ 2 * (S.ℓ / S.ℓF) := by
  have hs := S.sL_pos.ne'
  have hD := S.D_pos.ne'
  have hl := S.ℓ_pos.ne'
  have hu := S.u_pos.ne'
  have hη := K.η_pos.ne'
  rw [S.Ka_eq_ℓF_sq K]
  have h2 : (S.ℓF ^ 2 / K.η ^ 2) ^ 2 = S.ℓF ^ 4 / K.η ^ 4 := by ring
  rw [h2, K.η_pow]
  unfold ℓF ε
  field_simp_ring

/-- The line `Ka = 1` of the regime diagram is where the Kolmogorov scale equals the flame
thickness. -/
theorem Ka_eq_one_iff : S.Ka K = 1 ↔ K.η = S.ℓF := by
  rw [S.Ka_eq_ℓF_sq K]
  have hη := K.η_pos
  have hF := S.ℓF_pos
  have hη' := hη.ne'
  constructor
  · intro h
    have h' : S.ℓF ^ 2 = K.η ^ 2 := by
      rw [div_eq_iff (pow_ne_zero 2 hη'), one_mul] at h
      exact h
    exact (eq_of_sq_eq_sq_of_nonneg hF.le hη.le h').symm
  · intro h
    rw [h]
    exact div_self (pow_ne_zero 2 hF.ne')

/-- The line `Ka_δ = 1` is where the Kolmogorov scale equals the inner-layer thickness. -/
theorem Kaδ_eq_one_iff {δ : ℝ} (hδ : 0 < δ) : S.Kaδ K δ = 1 ↔ K.η = δ * S.ℓF := by
  have hη := K.η_pos
  have hF : 0 < δ * S.ℓF := mul_pos hδ S.ℓF_pos
  have hη' := hη.ne'
  unfold Kaδ
  constructor
  · intro h
    have h' : (δ * S.ℓF) ^ 2 = K.η ^ 2 := by
      rw [div_eq_iff (pow_ne_zero 2 hη'), one_mul] at h
      exact h
    exact (eq_of_sq_eq_sq_of_nonneg hF.le hη.le h').symm
  · intro h
    rw [h]
    exact div_self (pow_ne_zero 2 hF.ne')

/-- With `δ = 0.1`, the thin reaction zones regime `Ka_δ < 1` is `Ka < 100`. -/
theorem Kaδ_lt_one_iff : S.Kaδ K (1 / 10) < 1 ↔ S.Ka K < 100 := by
  rw [S.Kaδ_eq K, show ((1 : ℝ) / 10) ^ 2 = 1 / 100 by norm_num]
  constructor <;> intro h <;> linarith

/-- The regimes of premixed turbulent combustion (Figure 2.8). -/
inductive Regime
  | laminar
  | wrinkled
  | corrugated
  | thinReactionZones
  | brokenReactionZones
  deriving DecidableEq, Repr

/-- Classification of a point of the regime diagram by `Re`, `v'/s_L`, `Ka`, and `Ka_δ`
with `δ = 0.1`. -/
def regime : Regime :=
  if S.Re < 1 then .laminar
  else if S.u < S.sL then .wrinkled
  else if S.Ka K < 1 then .corrugated
  else if S.Kaδ K (1 / 10) < 1 then .thinReactionZones
  else .brokenReactionZones

/-- The thin reaction zones regime is `Re ≥ 1`, `v' ≥ s_L`, and `1 ≤ Ka < 100`. -/
theorem regime_thin_iff :
    S.regime K = .thinReactionZones ↔
      ¬ S.Re < 1 ∧ ¬ S.u < S.sL ∧ ¬ S.Ka K < 1 ∧ S.Ka K < 100 := by
  rw [← S.Kaδ_lt_one_iff K]
  unfold regime
  split_ifs <;> simp_all

/-- The corrugated flamelets regime is `Re ≥ 1`, `v' ≥ s_L`, and `Ka < 1`. -/
theorem regime_corrugated_iff :
    S.regime K = .corrugated ↔ ¬ S.Re < 1 ∧ ¬ S.u < S.sL ∧ S.Ka K < 1 := by
  unfold regime
  split_ifs <;> simp_all

end PremixedScales

end PetersTC
