import PopeTF.Ch05.Energy

/-!
# The scales of turbulent motion (Pope, Sections 6.1–6.3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Reynolds-number scaling of the Kolmogorov scales and the scales of the inertial subrange,
the energy of a power-law spectrum, the structure functions of the inertial subrange, the
integral lengthscales and Taylor microscales of isotropic turbulence, and Kolmogorov's 4/5 law.

## Main results

* `kolmogorov_re_scalings` — with `ε = u₀³/ℓ₀` and `Re = u₀ℓ₀/ν`, `η/ℓ₀ = Re^{−3/4}`,
  `uη/u₀ = Re^{−1/4}`, `τη/τ₀ = Re^{−1/2}`, Eqs. (6.7)–(6.9).
* `inertial_scales` — `u(ℓ) = (εℓ)^{1/3}`, `τ(ℓ) = (ℓ²/ε)^{1/3}` satisfy `u(ℓ)²/τ(ℓ) = ε`,
  Eqs. (6.10)–(6.12).
* `structure_43` — `D_NN = D_LL + (r/2) dD_LL/dr` with `D_LL = C₂(εr)^{2/3}` gives
  `D_NN = (4/3)D_LL`, Eqs. (6.28), (6.30)–(6.31).
* `DLLsimilar`, `DLLsimilar_inertial` — the similarity form `D_LL = (εr)^{2/3}D̂_LL(r/η)` of the
  first hypothesis, which is `C₂(εr)^{2/3}` exactly where `D̂_LL = C₂`, Eqs. (6.29)–(6.30).
* `g_of_f_integral`, `rg_integral` — from `g = f + (r/2)f′`, `∫₀ᴿ g = ½∫₀ᴿ f + ½Rf(R)` (so
  `L₂₂ = ½L₁₁`) and `∫₀ᴿ rg = ½R²f(R)`, Eqs. (6.46)–(6.52).
* `taylor_g_second_deriv`, `taylor_microscales` — `g″ = 2f″ + (r/2)f‴`, so `g″(0) = 2f″(0)`
  and `λg = λf/√2`, Eqs. (6.53), (6.66)–(6.68).
* `dissipation_taylor`, `microscale_relations`, `microscale_kolmogorov_relations` — the
  dissipation `ε = 15νu′²/λg²` and the relations among `λg`, `η`, `L`, `Re_L` and `R_λ`,
  Eqs. (6.56)–(6.65).
* `four_fifths_law` — Kolmogorov's 4/5 law, Eqs. (6.83), (6.87)–(6.88).
* `fivethirds_integral` — `∫_κ^∞ Aκ′^{−p} dκ′ = A κ^{−(p−1)}/(p − 1)`, Eqs. (6.16)–(6.18).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory Filter Topology

/-- Eqs. (6.7)–(6.9): if `ε = u₀³/ℓ₀` and `Re = u₀ℓ₀/ν`, the Kolmogorov scales satisfy
`η/ℓ₀ = Re^{−3/4}`, `uη/u₀ = Re^{−1/4}`, and `τη/(ℓ₀/u₀) = Re^{−1/2}`. -/
theorem kolmogorov_re_scalings (ν u0 l0 : ℝ) (hν : 0 < ν) (hu : 0 < u0) (hl : 0 < l0) :
    Ch05.etaK ν (u0 ^ 3 / l0) / l0 = (u0 * l0 / ν) ^ (-(3 / 4 : ℝ)) ∧
      Ch05.uK ν (u0 ^ 3 / l0) / u0 = (u0 * l0 / ν) ^ (-(1 / 4 : ℝ)) ∧
      Ch05.tauK ν (u0 ^ 3 / l0) / (l0 / u0) = (u0 * l0 / ν) ^ (-(1 / 2 : ℝ)) := by
  have hRe : 0 < u0 * l0 / ν := by positivity
  have hν' := hν.ne'
  have hu' := hu.ne'
  have hl' := hl.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold Ch05.etaK
    have e : ν ^ 3 / (u0 ^ 3 / l0) = l0 ^ 4 * ((u0 * l0 / ν) ^ 3)⁻¹ := by field_ring
    rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity)]
    rw [show (l0 ^ 4) = l0 ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hl.le]
    rw [show ((u0 * l0 / ν) ^ 3) = (u0 * l0 / ν) ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hRe.le,
      Real.rpow_neg hRe.le]
    norm_num
    field_ring
  · unfold Ch05.uK
    have e : u0 ^ 3 / l0 * ν = u0 ^ 4 * ((u0 * l0 / ν))⁻¹ := by field_ring
    rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hRe.le]
    rw [show (u0 ^ 4) = u0 ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hu.le, Real.rpow_neg hRe.le]
    norm_num
    field_ring
  · unfold Ch05.tauK
    have e : ν / (u0 ^ 3 / l0) = (l0 / u0) ^ 2 * ((u0 * l0 / ν))⁻¹ := by field_ring
    rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hRe.le]
    rw [show ((l0 / u0) ^ 2) = (l0 / u0) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul (by positivity), Real.rpow_neg hRe.le]
    norm_num
    field_ring

/-- Eqs. (6.10)–(6.12): the velocity and timescales of eddies of size `ℓ` in the inertial
subrange, `u(ℓ) = (εℓ)^{1/3}` and `τ(ℓ) = (ℓ²/ε)^{1/3}`, satisfy `u(ℓ)²/τ(ℓ) = ε`
(the rate of energy transfer is independent of `ℓ`). -/
theorem inertial_scales (ε l : ℝ) (hε : 0 < ε) (hl : 0 < l) :
    ((ε * l) ^ (1 / 3 : ℝ)) ^ 2 / (l ^ 2 / ε) ^ (1 / 3 : ℝ) = ε := by
  have hεl : 0 ≤ ε * l := by positivity
  have hε' := hε.ne'
  have hl' := hl.ne'
  have ha : ((ε * l) ^ (1 / 3 : ℝ)) ^ 2 = ((ε * l) ^ 2) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((ε * l) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hεl,
      ← Real.rpow_natCast (ε * l) 2, ← Real.rpow_mul hεl]
    congr 1; push_cast; ring
  rw [ha, ← Real.div_rpow (by positivity) (by positivity),
    show (ε * l) ^ 2 / (l ^ 2 / ε) = ε ^ 3 by field_ring,
    ← Real.rpow_natCast ε 3, ← Real.rpow_mul hε.le]
  norm_num

/-- Eqs. (6.28), (6.30)–(6.31): for an isotropic, solenoidal field
`D_NN = D_LL + (r/2) dD_LL/dr`; in the inertial subrange `D_LL = C₂(εr)^{2/3}` (6.30), so
`D_NN = (4/3)D_LL` (6.31). -/
theorem structure_43 (C2 ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    HasDerivAt (fun s => C2 * (ε * s) ^ (2 / 3 : ℝ))
        (C2 * (ε * (2 / 3 : ℝ) * (ε * r) ^ (2 / 3 - 1 : ℝ))) r ∧
      C2 * (ε * r) ^ (2 / 3 : ℝ) + r / 2 * (C2 * (ε * (2 / 3 : ℝ) * (ε * r) ^ (2 / 3 - 1 : ℝ)))
        = 4 / 3 * (C2 * (ε * r) ^ (2 / 3 : ℝ)) := by
  have hpos : 0 < ε * r := by positivity
  have hε' := hε.ne'
  have hr' := hr.ne'
  constructor
  · have h := (((hasDerivAt_id' r).const_mul ε).rpow_const (p := (2 / 3 : ℝ))
      (Or.inl hpos.ne')).const_mul C2
    refine h.congr_deriv ?_
    ring
  · rw [Real.rpow_sub hpos, Real.rpow_one]
    field_ring

/-- Eq. (6.29): by the first similarity hypothesis the longitudinal structure function has the
form `D_LL(r) = (εr)^{2/3} D̂_LL(r/η)`, with a universal nondimensional function `D̂_LL`. -/
def DLLsimilar (ε η : ℝ) (Dhat : ℝ → ℝ) (r : ℝ) : ℝ := (ε * r) ^ (2 / 3 : ℝ) * Dhat (r / η)

/-- Eqs. (6.29)–(6.30): in the similarity form (6.29), the inertial-subrange form
`D_LL = C₂(εr)^{2/3}` (6.30) holds at `r` exactly when `D̂_LL(r/η) = C₂`; so where (6.30) holds,
`D̂_LL` has the constant value `C₂`. -/
theorem DLLsimilar_inertial (ε η C2 r : ℝ) (Dhat : ℝ → ℝ) (hε : 0 < ε) (hr : 0 < r) :
    DLLsimilar ε η Dhat r = C2 * (ε * r) ^ (2 / 3 : ℝ) ↔ Dhat (r / η) = C2 := by
  have hp : (ε * r) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hε hr) _).ne'
  simp only [DLLsimilar]
  constructor
  · intro h
    exact mul_left_cancel₀ hp (by rw [h]; ring)
  · intro h
    rw [h]
    ring

/-- Eqs. (6.46)–(6.51): integrating `g = f + (r/2)f′` over `[0, R]` (by parts),
`∫₀ᴿ g dr = ½∫₀ᴿ f dr + ½Rf(R)`; as `R → ∞` with `Rf(R) → 0` this gives `L₂₂ = ½L₁₁`. -/
theorem g_of_f_integral (f f' : ℝ → ℝ) (R : ℝ) (hf : ∀ r, HasDerivAt f (f' r) r)
    (hcf : Continuous f) (hcf' : Continuous f') :
    ∫ r in (0 : ℝ)..R, (f r + r / 2 * f' r)
      = 1 / 2 * (∫ r in (0 : ℝ)..R, f r) + 1 / 2 * (R * f R) := by
  have hint1 : IntervalIntegrable f volume 0 R := hcf.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun r => r / 2 * f' r) volume 0 R :=
    ((continuous_id.div_const 2).mul hcf').intervalIntegrable _ _
  have hparts : ∫ r in (0 : ℝ)..R, (f r + r * f' r) = R * f R := by
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun r => r * f r) (f r + r * f' r) r := by
      intro r _
      exact ((hasDerivAt_id' r).mul (hf r)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcf.add (continuous_id.mul hcf')).intervalIntegrable _ _)]
    ring
  have hint3 : IntervalIntegrable (fun r => r * f' r) volume 0 R :=
    (continuous_id.mul hcf').intervalIntegrable _ _
  have hsplit : ∫ r in (0 : ℝ)..R, (f r + r * f' r)
      = (∫ r in (0 : ℝ)..R, f r) + 2 * ∫ r in (0 : ℝ)..R, r / 2 * f' r := by
    rw [intervalIntegral.integral_add hint1 hint3, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    (try dsimp only); ring
  rw [intervalIntegral.integral_add hint1 hint2]
  linarith

/-- Exercise 6.5, Eq. (6.52): `∫₀ᴿ r g dr = ½R²f(R)`, which vanishes as `R → ∞` when
`R²f(R) → 0`. -/
theorem rg_integral (f f' : ℝ → ℝ) (R : ℝ) (hf : ∀ r, HasDerivAt f (f' r) r)
    (hcf : Continuous f) (hcf' : Continuous f') :
    ∫ r in (0 : ℝ)..R, r * (f r + r / 2 * f' r) = 1 / 2 * (R ^ 2 * f R) := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun r => 1 / 2 * (r ^ 2 * f r)) (r * (f r + r / 2 * f' r)) r := by
    intro r _
    have h := (((hasDerivAt_id' r).pow 2).mul (hf r)).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    field_ring
  have hc : Continuous fun r => r * (f r + r / 2 * f' r) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- Eq. (6.66) (Exercise 6.6): if `g = f + (r/2)f′` and `f` has three derivatives
(`f1 = f′`, `f2 = f″`, `f3 = f‴`), then `g′ = (3/2)f′ + (r/2)f″` and `g″ = 2f″ + (r/2)f‴`, so
`g″(0) = 2f″(0)`; `taylor_microscales` turns this into `λg = λf/√2`. -/
theorem taylor_g_second_deriv (f f1 f2 f3 : ℝ → ℝ) (r : ℝ) (h1 : ∀ s, HasDerivAt f (f1 s) s)
    (h2 : ∀ s, HasDerivAt f1 (f2 s) s) (h3 : ∀ s, HasDerivAt f2 (f3 s) s) :
    (∀ s, HasDerivAt (fun s => f s + s / 2 * f1 s) (3 / 2 * f1 s + s / 2 * f2 s) s) ∧
      HasDerivAt (fun s => 3 / 2 * f1 s + s / 2 * f2 s) (2 * f2 r + r / 2 * f3 r) r ∧
      HasDerivAt (fun s => 3 / 2 * f1 s + s / 2 * f2 s) (2 * f2 0) 0 := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · have h := (h1 s).add (((hasDerivAt_id' s).div_const 2).mul (h2 s))
    refine h.congr_deriv ?_
    ring
  · have h := ((h2 r).const_mul (3 / 2)).add (((hasDerivAt_id' r).div_const 2).mul (h3 r))
    refine h.congr_deriv ?_
    ring
  · have h := ((h2 0).const_mul (3 / 2)).add (((hasDerivAt_id' 0).div_const 2).mul (h3 0))
    refine h.congr_deriv ?_
    ring

/-- The Taylor microscales, Eqs. (6.53) and (6.67): `λ² = −2/f″(0)`; Eq. (6.68):
`g″(0) = 2f″(0)` gives `λg² = λf²/2`. -/
theorem taylor_microscales (f2 : ℝ) (h : f2 < 0) :
    -2 / (2 * f2) = (-2 / f2) / 2 := by
  have : f2 ≠ 0 := h.ne
  field_ring

/-- Eqs. (6.56)–(6.58): `⟨(∂u₁/∂x₁)²⟩ = 2u′²/λf² = u′²/λg²`, so the isotropic dissipation
`ε = 15ν⟨(∂u₁/∂x₁)²⟩` (5.171) is `15νu′²/λg²`. -/
theorem dissipation_taylor (ν u2 lg : ℝ) (hl : lg ≠ 0) :
    15 * ν * (2 * u2 / (2 * lg ^ 2)) = 15 * ν * u2 / lg ^ 2 := by field_ring

/-- Eqs. (6.59)–(6.60), (6.63)–(6.65): with `k = (3/2)u′²`, `L = k^{3/2}/ε`, `Re_L = k²/(εν)`
(6.59), and `ε = 15νu′²/λg²`: `(λg/L)² = 10/Re_L` (6.60), `(λg/u′)² = 15ν/ε = 15τη²` with the
Kolmogorov time `τη = (ν/ε)^{1/2}` (6.65), and `R_λ² = (u′λg/ν)² = (20/3) Re_L` (6.63)–(6.64).
The relations involving `η` are `microscale_kolmogorov_relations`. -/
theorem microscale_relations (ν ε u2 : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hu : 0 < u2) :
    15 * ν * u2 / ε / ((3 / 2 * u2) ^ 3 / ε ^ 2) = 10 / ((3 / 2 * u2) ^ 2 / (ε * ν)) ∧
      15 * ν * u2 / ε / u2 = 15 * ν / ε ∧ 15 * ν / ε = 15 * Ch05.tauK ν ε ^ 2 ∧
      u2 * (15 * ν * u2 / ε) / ν ^ 2 = 20 / 3 * ((3 / 2 * u2) ^ 2 / (ε * ν)) := by
  have hν' := hν.ne'
  have hε' := hε.ne'
  have hu' := hu.ne'
  have htau : Ch05.tauK ν ε ^ 2 = ν / ε := by
    unfold Ch05.tauK
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨by field_ring, by field_ring, by rw [htau]; ring, by field_ring⟩

/-- Eqs. (6.61)–(6.62): with `L = k^{3/2}/ε`, `Re_L = k²/(εν)` and the Kolmogorov length
`η = (ν³/ε)^{1/4}`, `η/L = Re_L^{−3/4}` (6.61) (this is `kolmogorov_re_scalings` with
`u₀ = k^{1/2}` and `ℓ₀ = L`); and with `u′² = (2/3)k` and `λg = (15νu′²/ε)^{1/2}` (the
dissipation `ε = 15νu′²/λg²`), `λg = √10 η^{2/3}L^{1/3}` (6.62). -/
theorem microscale_kolmogorov_relations (ν ε k : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hk : 0 < k) :
    Ch05.etaK ν ε / (k ^ (3 / 2 : ℝ) / ε) = (k ^ 2 / (ε * ν)) ^ (-(3 / 4 : ℝ)) ∧
      Real.sqrt (15 * ν * (2 / 3 * k) / ε)
        = Real.sqrt 10 * Ch05.etaK ν ε ^ (2 / 3 : ℝ) * (k ^ (3 / 2 : ℝ) / ε) ^ (1 / 3 : ℝ) := by
  have hε' := hε.ne'
  have hk32 : 0 < k ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk _
  have hk32' := hk32.ne'
  have hL : 0 < k ^ (3 / 2 : ℝ) / ε := div_pos hk32 hε
  have hη : 0 < Ch05.etaK ν ε := Real.rpow_pos_of_pos (div_pos (pow_pos hν 3) hε) _
  constructor
  · have hk12 : (k ^ (1 / 2 : ℝ)) ^ 3 = k ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
      norm_num
    have hk2 : k ^ (1 / 2 : ℝ) * k ^ (3 / 2 : ℝ) = k ^ 2 := by
      rw [← Real.rpow_add hk, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
    obtain ⟨h1, -, -⟩ := kolmogorov_re_scalings ν (k ^ (1 / 2 : ℝ)) (k ^ (3 / 2 : ℝ) / ε) hν
      (Real.rpow_pos_of_pos hk _) hL
    have e1 : (k ^ (1 / 2 : ℝ)) ^ 3 / (k ^ (3 / 2 : ℝ) / ε) = ε := by
      rw [hk12]
      field_ring
    have e2 : k ^ (1 / 2 : ℝ) * (k ^ (3 / 2 : ℝ) / ε) / ν = k ^ 2 / (ε * ν) := by
      rw [← hk2]
      ring
    rw [e1, e2] at h1
    exact h1
  · have hη4 : Ch05.etaK ν ε ^ 4 = ν ^ 3 / ε := by
      unfold Ch05.etaK
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h6a : (Ch05.etaK ν ε ^ (2 / 3 : ℝ)) ^ 6 = Ch05.etaK ν ε ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_natCast]
      norm_num
    have h6b : ((k ^ (3 / 2 : ℝ) / ε) ^ (1 / 3 : ℝ)) ^ 6 = (k ^ (3 / 2 : ℝ) / ε) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_natCast]
      norm_num
    have hk3 : (k ^ (3 / 2 : ℝ)) ^ 2 = k ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le, ← Real.rpow_natCast]
      norm_num
    have h10 : Real.sqrt 10 ^ 6 = 1000 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
      calc Real.sqrt 10 ^ 6 = (Real.sqrt 10 ^ 2) ^ 3 := by ring
        _ = 1000 := by rw [h]; norm_num
    have hA : Real.sqrt (15 * ν * (2 / 3 * k) / ε) ^ 6 = (15 * ν * (2 / 3 * k) / ε) ^ 3 := by
      have h := Real.sq_sqrt (show 0 ≤ 15 * ν * (2 / 3 * k) / ε by positivity)
      calc Real.sqrt (15 * ν * (2 / 3 * k) / ε) ^ 6
          = (Real.sqrt (15 * ν * (2 / 3 * k) / ε) ^ 2) ^ 3 := by ring
        _ = (15 * ν * (2 / 3 * k) / ε) ^ 3 := by rw [h]
    have hB : 0 ≤ Real.sqrt 10 * Ch05.etaK ν ε ^ (2 / 3 : ℝ) * (k ^ (3 / 2 : ℝ) / ε) ^ (1 / 3 : ℝ) :=
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos hη _))
        (Real.rpow_pos_of_pos hL _)).le
    refine (pow_left_inj₀ (Real.sqrt_nonneg _) hB (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, h10, h6a, h6b, hη4, div_pow, hk3, hA]
    field_ring

/-- Eqs. (6.83), (6.87)–(6.88): in the inertial subrange the integrated Kármán–Howarth equation
`(3/r⁴)∫₀ʳ s⁴ ∂D_LL/∂t ds = 6ν ∂D_LL/∂r − D_LLL − (4/5)εr` has negligible unsteady and
viscous terms, leaving Kolmogorov's 4/5 law `D_LLL = −(4/5)εr`. -/
theorem four_fifths_law (Dt DLLr DLLL ε r ν : ℝ)
    (hKH : Dt = 6 * ν * DLLr - DLLL - 4 / 5 * ε * r) (hDt : Dt = 0) (hvisc : ν * DLLr = 0) :
    DLLL = -(4 / 5) * ε * r := by
  linarith

/-- Eqs. (6.16)–(6.18): the energy beyond wavenumber `κ` for a power-law spectrum,
`∫_κ^∞ Aκ′^{−p} dκ′ = A κ^{−(p−1)}/(p − 1)` (for `p > 1`). -/
theorem fivethirds_integral (A p κ : ℝ) (hp : 1 < p) (hκ : 0 < κ) :
    ∫ s in Set.Ioi κ, A * s ^ (-p) = A / (p - 1) * κ ^ (-(p - 1)) := by
  rw [integral_mul_left, integral_Ioi_rpow_of_lt (by linarith) hκ]
  have hp' : p - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
  rw [show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]
  ring

end PopeTF.Ch06
