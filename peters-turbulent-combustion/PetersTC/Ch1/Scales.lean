import PetersTC.Basic

/-!
# Turbulent scales (Peters, Sections 1.4, 1.8)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The Kolmogorov and Taylor scales, the integral time, and the scalar dissipation model. With the
inertial-range relation `ε = v'³/ℓ` (Eq. (1.55) taken as an equality, as the book does in
Section 2.3), the ratios between the integral and Kolmogorov scales are powers of the turbulent
Reynolds number.

## Main results

* `Kolmogorov` — the Kolmogorov length, time, and velocity scales, Eqs. (1.51)–(1.52).
* `Kolmogorov.nonempty` — the scales exist.
* `Kolmogorov.eps_eq_vη_sq_div_tη`, `Kolmogorov.eps_eq_vη_cube_div_η` — `ε = v_η²/t_η = v_η³/η`,
  Eq. (1.58).
* `Kolmogorov.vη_mul_η` — the Kolmogorov Reynolds number is one.
* `Kolmogorov.η_eq_vη_mul_tη`, `Kolmogorov.η_sq_div_tη` — `η = v_η t_η` and `η²/t_η = ν`, used to
  normalize the G-equation in Eq. (2.118).
* `Kolmogorov.taylor_scale` — the Taylor scale `λ = √15 v' t_η`, the exact form of Eq. (1.54).
* `Kolmogorov.ell_div_η_pow`, `Kolmogorov.time_ratio_sq`, `Kolmogorov.velocity_ratio_pow` —
  `ℓ/η = Re^{3/4}`, `t_ℓ/t_η = Re^{1/2}`, `v'/v_η = Re^{1/4}`.
* `rms_velocity`, `k_div_eps` — `v' = (2k/3)^{1/2}` for isotropic turbulence, and
  `τ = k/ε = (3/2) ℓ/v'` with `ε = v'³/ℓ`, Eqs. (1.49)–(1.50).
* `scalar_dissipation_model` — `χ̃ = c_χ (ε̃/k̃) \widetilde{ψ''²}`, Eqs. (1.112)–(1.114).

## Implementation notes

The Kolmogorov scales are specified through their defining powers, which keeps every identity
polynomial.
-/

noncomputable section

namespace PetersTC

/-- Kolmogorov length, time, and velocity scales for kinematic viscosity `ν` and
dissipation `ε`, Eqs. (1.51)–(1.52): `η = (ν³/ε)^{1/4}`, `t_η = (ν/ε)^{1/2}`,
`v_η = (νε)^{1/4}`. -/
structure Kolmogorov (ν ε : ℝ) where
  η : ℝ
  tη : ℝ
  vη : ℝ
  η_pos : 0 < η
  tη_pos : 0 < tη
  vη_pos : 0 < vη
  η_pow : η ^ 4 = ν ^ 3 / ε
  tη_sq : tη ^ 2 = ν / ε
  vη_pow : vη ^ 4 = ν * ε

namespace Kolmogorov

variable {ν ε : ℝ}

/-- The Kolmogorov scales exist for positive `ν` and `ε`. -/
theorem nonempty (hν : 0 < ν) (hε : 0 < ε) : Nonempty (Kolmogorov ν ε) := by
  have h4 : ∀ x : ℝ, 0 < x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  exact ⟨{ η := (ν ^ 3 / ε) ^ (1 / 4 : ℝ),
           tη := Real.sqrt (ν / ε),
           vη := (ν * ε) ^ (1 / 4 : ℝ),
           η_pos := Real.rpow_pos_of_pos (by positivity) _,
           tη_pos := Real.sqrt_pos.mpr (by positivity),
           vη_pos := Real.rpow_pos_of_pos (by positivity) _,
           η_pow := h4 _ (by positivity),
           tη_sq := Real.sq_sqrt (by positivity),
           vη_pow := h4 _ (by positivity) }⟩

variable (K : Kolmogorov ν ε)

/-- The Kolmogorov Reynolds number `v_η η/ν` equals one. -/
theorem vη_mul_η (hν : 0 < ν) (hε : 0 < ε) : K.vη * K.η = ν := by
  have hε' := hε.ne'
  apply eq_of_pow_four_eq_of_nonneg (mul_pos K.vη_pos K.η_pos).le hν.le
  rw [mul_pow, K.vη_pow, K.η_pow]
  field_simp_ring

/-- Eq. (1.58): `ε = v_η²/t_η`. -/
theorem eps_eq_vη_sq_div_tη (hν : 0 < ν) (hε : 0 < ε) : ε = K.vη ^ 2 / K.tη := by
  have hε' := hε.ne'
  have hν' := hν.ne'
  have htη := K.tη_pos.ne'
  have h1 : 0 < K.vη ^ 2 / K.tη := div_pos (pow_pos K.vη_pos 2) K.tη_pos
  apply eq_of_sq_eq_sq_of_nonneg hε.le h1.le
  have h2 : (K.vη ^ 2 / K.tη) ^ 2 = K.vη ^ 4 / K.tη ^ 2 := by ring
  rw [h2, K.vη_pow, K.tη_sq]
  field_simp_ring

/-- Eq. (1.58): `ε = v_η³/η`. -/
theorem eps_eq_vη_cube_div_η (hν : 0 < ν) (hε : 0 < ε) : ε = K.vη ^ 3 / K.η := by
  have hε' := hε.ne'
  have hν' := hν.ne'
  have hη := K.η_pos.ne'
  have h1 : 0 < K.vη ^ 3 / K.η := div_pos (pow_pos K.vη_pos 3) K.η_pos
  apply eq_of_pow_four_eq_of_nonneg hε.le h1.le
  have h2 : (K.vη ^ 3 / K.η) ^ 4 = (K.vη ^ 4) ^ 3 / K.η ^ 4 := by ring
  rw [h2, K.vη_pow, K.η_pow]
  field_simp_ring

/-- The Kolmogorov length is the Kolmogorov velocity times the Kolmogorov time. -/
theorem η_eq_vη_mul_tη (hν : 0 < ν) (hε : 0 < ε) : K.η = K.vη * K.tη := by
  have hε' := hε.ne'
  have hν' := hν.ne'
  apply eq_of_pow_four_eq_of_nonneg K.η_pos.le (mul_pos K.vη_pos K.tη_pos).le
  have h2 : (K.vη * K.tη) ^ 4 = K.vη ^ 4 * (K.tη ^ 2) ^ 2 := by ring
  rw [h2, K.vη_pow, K.tη_sq, K.η_pow]
  field_simp_ring

/-- `η²/t_η = ν`, used to normalize the G-equation in Eq. (2.118). -/
theorem η_sq_div_tη (hν : 0 < ν) (hε : 0 < ε) : K.η ^ 2 / K.tη = ν := by
  have htη := K.tη_pos.ne'
  have h : K.η ^ 2 / K.tη = K.vη * K.η := by
    rw [K.η_eq_vη_mul_tη hν hε]
    field_simp_ring
  rw [h, K.vη_mul_η hν hε]

/-- Eqs. (1.53)–(1.54): if the Taylor scale `lT` satisfies `ε = 15 ν v'²/lT²`, then
`lT = √15 · v' · t_η` (the book writes this as a proportionality). -/
theorem taylor_scale (hν : 0 < ν) (_hε : 0 < ε) {lT u : ℝ} (hlT : 0 < lT) (hu : 0 < u)
    (h : ε = 15 * ν * u ^ 2 / lT ^ 2) : lT = Real.sqrt 15 * u * K.tη := by
  have hν' := hν.ne'
  have hl := hlT.ne'
  have hu' := hu.ne'
  have htη := K.tη_pos
  refine eq_of_sq_eq_sq_of_nonneg hlT.le ?_ ?_
  · positivity
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 15 * u * K.tη) ^ 2 = Real.sqrt 15 ^ 2 * u ^ 2 * K.tη ^ 2 := by ring
  rw [h2, h15, K.tη_sq, h]
  field_simp_ring

/-- With `ε = v'³/ℓ` and `Re = v'ℓ/ν`: `(ℓ/η)⁴ = Re³`, i.e. `ℓ/η = Re^{3/4}`. -/
theorem ell_div_η_pow (hν : 0 < ν) {u ℓ : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ)
    (hε : ε = u ^ 3 / ℓ) : (ℓ / K.η) ^ 4 = (u * ℓ / ν) ^ 3 := by
  have hη := K.η_pos.ne'
  have hν' := hν.ne'
  have hℓ' := hℓ.ne'
  have hu' := hu.ne'
  rw [div_pow, K.η_pow, hε]
  field_simp_ring

/-- With `ε = v'³/ℓ`: `(t_ℓ/t_η)² = Re` for the turnover time `t_ℓ = ℓ/v'`. -/
theorem time_ratio_sq (hν : 0 < ν) {u ℓ : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ)
    (hε : ε = u ^ 3 / ℓ) : (ℓ / u / K.tη) ^ 2 = u * ℓ / ν := by
  have ht := K.tη_pos.ne'
  have hν' := hν.ne'
  have hℓ' := hℓ.ne'
  have hu' := hu.ne'
  rw [div_pow, K.tη_sq, hε]
  field_simp_ring

/-- With `ε = v'³/ℓ`: `(v'/v_η)⁴ = Re`, i.e. `v'/v_η = Re^{1/4}`. -/
theorem velocity_ratio_pow (hν : 0 < ν) {u ℓ : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ)
    (hε : ε = u ^ 3 / ℓ) : (u / K.vη) ^ 4 = u * ℓ / ν := by
  have hv := K.vη_pos.ne'
  have hν' := hν.ne'
  have hℓ' := hℓ.ne'
  have hu' := hu.ne'
  rw [div_pow, K.vη_pow, hε]
  field_simp_ring

end Kolmogorov

/-- Eq. (1.49): for isotropic turbulence `k = 3v'²/2`, so `v' = (2k/3)^{1/2}`. -/
theorem rms_velocity {u : ℝ} (hu : 0 ≤ u) : Real.sqrt (2 * (3 / 2 * u ^ 2) / 3) = u := by
  rw [show 2 * (3 / 2 * u ^ 2) / 3 = u ^ 2 by ring, Real.sqrt_sq hu]

/-- Eq. (1.50) with `k = 3v'²/2` and `ε = v'³/ℓ`: the integral time `τ = k/ε` equals
`(3/2) ℓ/v'`. -/
theorem k_div_eps {u ℓ : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ) :
    (3 / 2 * u ^ 2) / (u ^ 3 / ℓ) = 3 / 2 * (ℓ / u) := by
  have hu' := hu.ne'
  have hℓ' := hℓ.ne'
  field_simp_ring

/-- Eqs. (1.112)–(1.114): if the scalar time is `τᵢ = \widetilde{ψ''²}/χ̃`, it is proportional
to the flow time `τ = c_χ τᵢ`, and `τ = k̃/ε̃`, then `χ̃ = c_χ (ε̃/k̃) \widetilde{ψ''²}`. -/
theorem scalar_dissipation_model {χt var cχ kt et τ τi : ℝ} (hχ : χt ≠ 0) (hk : kt ≠ 0)
    (het : et ≠ 0) (h112 : τi = var / χt) (h113 : τ = cχ * τi) (hτ : τ = kt / et) :
    χt = cχ * (et / kt) * var := by
  have key : cχ * (var / χt) = kt / et := by rw [← h112, ← h113, hτ]
  have h2 : cχ * var * et = kt * χt := by
    field_simp at key
    linarith [key]
  field_simp
  linarith [h2]

end PetersTC
