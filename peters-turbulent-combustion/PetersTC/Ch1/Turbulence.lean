import PetersTC.Ch1.Averaging

/-!
# Stress tensors, two-point correlations, and the eddy cascade (Peters, Sections 1.3–1.4)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The viscous stress and the eddy-viscosity closure, the turbulent kinetic energy of isotropic
turbulence, the second-order structure function and the correlation coefficient, and the
relations among the eddy sizes, velocities, and times of the cascade.

## Main results

* `Stress.trace_strainRate`, `Stress.trace_viscousStress` — the viscous stress of Eqs. (1.32)–(1.33)
  is traceless.
* `Stress.trace_boussinesq`, `Stress.boussinesq_trace_consistent` — the eddy-viscosity closure
  (1.36) is consistent with the definition (1.37) of the turbulent kinetic energy.
* `Stress.tke_isotropic` — `k = (3/2) \overline{u'²}` in isotropic turbulence, Eq. (1.46).
* `Ensemble.structure_function` — second-order structure function, Eqs. (1.42)–(1.44).
* `Cascade.correlation_inertial` — correlation coefficient in the inertial range, Eq. (1.47).
* `Cascade.length`, `Cascade.length_succ`, `Cascade.rates`, `Cascade.velocity_sq`,
  `Cascade.velocity_sq_wavenumber`, `Cascade.hasDerivAt_energy` — the eddy cascade,
  Eqs. (1.56)–(1.61).

## Implementation notes

Tensors are `3 × 3` real matrices; a velocity gradient `G` has trace `∇·v`.
-/

noncomputable section

namespace PetersTC

namespace Stress

open Matrix

/-- Rate-of-strain tensor `S = (∇v + ∇vᵀ)/2` of a velocity gradient `G`, Eq. (1.33). -/
def strainRate (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- Viscous stress `τ = μ (2S - (2/3) δ ∇·v)`, Eq. (1.32). -/
def viscousStress (μ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  μ • ((2 : ℝ) • strainRate G - ((2 / 3 : ℝ) * G.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- The trace of the rate of strain is the divergence `∇·v`. -/
theorem trace_strainRate (G : Matrix (Fin 3) (Fin 3) ℝ) : (strainRate G).trace = G.trace := by
  simp only [strainRate, trace_smul, trace_add, trace_transpose, smul_eq_mul]
  ring

/-- Eqs. (1.32)–(1.33): the viscous stress is traceless. -/
theorem trace_viscousStress (μ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (viscousStress μ G).trace = 0 := by
  simp only [viscousStress, trace_smul, trace_sub, trace_strainRate, trace_one, Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

/-- Right-hand side of the eddy-viscosity closure, Eq. (1.36):
`ρ̄ νₜ (2S̃ - (2/3) δ ∇·ṽ) - (2/3) δ ρ̄ k̃`. -/
def boussinesq (ρ νt k : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ • viscousStress νt G - ((2 / 3 : ℝ) * ρ * k) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The trace of the closure (1.36) is `-2 ρ̄ k̃`. -/
theorem trace_boussinesq (ρ νt k : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (boussinesq ρ νt k G).trace = -2 * ρ * k := by
  simp only [boussinesq, trace_sub, trace_smul, trace_viscousStress, trace_one, Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

/-- Eqs. (1.36)–(1.37): if the Favre Reynolds stress `R = \widetilde{v''v''}` satisfies the
eddy-viscosity closure `-ρ̄ R = (1.36)`, then `tr R / 2 = k̃`, so the closure agrees with the
definition of the turbulent kinetic energy. -/
theorem boussinesq_trace_consistent {ρ νt k : ℝ} (hρ : ρ ≠ 0) {G R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : (-ρ) • R = boussinesq ρ νt k G) : R.trace / 2 = k := by
  have ht := congrArg Matrix.trace h
  rw [trace_boussinesq, trace_smul, smul_eq_mul] at ht
  have h2 : ρ * (R.trace - 2 * k) = 0 := by linear_combination -ht
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 hρ
  · linear_combination h0 / 2

/-- Eq. (1.46): for isotropic turbulence, `\overline{vᵢ'vⱼ'} = \overline{u'²} δᵢⱼ`, the kinetic
energy `k = tr(\overline{v'v'})/2` equals `(3/2) \overline{u'²}`. -/
theorem tke_isotropic (u2 : ℝ) : (u2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace / 2 = 3 / 2 * u2 := by
  simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

end Stress

namespace Ensemble

variable {Ω : Type*} (E : Ensemble Ω)

/-- Eqs. (1.42)–(1.44): let `a = u'(x)` and `b = u'(x + r)`. With homogeneous statistics,
`\overline{b²} = \overline{a²}`, the structure function `\overline{(a - b)²}` equals
`2 \overline{u'²} (1 - f)`, where `f = \overline{ab}/\overline{a²}` is the correlation
coefficient. -/
theorem structure_function (a b : Ω → ℝ) (hhom : E.avg (b * b) = E.avg (a * a))
    (ha : E.avg (a * a) ≠ 0) :
    E.avg ((a - b) * (a - b)) = 2 * E.avg (a * a) * (1 - E.avg (a * b) / E.avg (a * a)) := by
  have e : (a - b) * (a - b) = a * a + b * b - (2 : ℝ) • (a * b) := by
    funext ω
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_sub, map_add, map_smul, hhom, smul_eq_mul]
  field_simp_ring

end Ensemble

namespace Cascade

/-- Eq. (1.47): if the structure function `2 \overline{u'²} (1 - f)` equals the inertial-range
form `C X` with `X = (εr)^{2/3}` (Eq. (1.45)), and `k = (3/2) \overline{u'²}`, then
`f = 1 - (3C/(4k)) X`. -/
theorem correlation_inertial {u2 f C X k : ℝ} (hk : k = 3 / 2 * u2) (hk0 : k ≠ 0)
    (hF : 2 * u2 * (1 - f) = C * X) : f = 1 - 3 * C / (4 * k) * X := by
  have hu : u2 = 2 / 3 * k := by linarith
  rw [hu] at hF
  have h4 : 4 * k ≠ 0 := mul_ne_zero four_ne_zero hk0
  have h : 3 * C / (4 * k) * X = 1 - f := by
    rw [div_mul_eq_mul_div, div_eq_iff h4]
    linear_combination -3 * hF
  linarith

/-- Eddy size after `n` halvings of the integral scale, `ℓₙ = ℓ / 2ⁿ`, Eq. (1.56). -/
def length (ℓ : ℝ) (n : ℕ) : ℝ := ℓ / 2 ^ n

/-- Each cascade step halves the eddy size. -/
theorem length_succ (ℓ : ℝ) (n : ℕ) : length ℓ (n + 1) = length ℓ n / 2 := by
  rw [length, length, pow_succ, div_div]

/-- Eq. (1.57): with turnover time `tₙ = ℓₙ/vₙ`, the transfer rate `vₙ³/ℓₙ` can also be written
`vₙ²/tₙ` and `ℓₙ²/tₙ³`. -/
theorem rates {v ℓ : ℝ} (_hv : v ≠ 0) (hℓ : ℓ ≠ 0) :
    v ^ 2 / (ℓ / v) = v ^ 3 / ℓ ∧ ℓ ^ 2 / (ℓ / v) ^ 3 = v ^ 3 / ℓ := by
  constructor <;> field_simp <;> ring

/-- `(v³)^{2/3} = v²` for `v > 0`. -/
theorem cube_rpow_two_thirds {v : ℝ} (hv : 0 < v) : (v ^ 3) ^ (2 / 3 : ℝ) = v ^ 2 := by
  rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hv.le]
  have h : ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

/-- Eq. (1.60), first form: if `ε = vₙ³/ℓₙ`, then `vₙ² = (ε ℓₙ)^{2/3}`. -/
theorem velocity_sq {ε v ℓ : ℝ} (hv : 0 < v) (hℓ : 0 < ℓ) (hε : ε = v ^ 3 / ℓ) :
    v ^ 2 = (ε * ℓ) ^ (2 / 3 : ℝ) := by
  have hεℓ : ε * ℓ = v ^ 3 := by
    rw [hε]
    exact div_mul_cancel₀ _ hℓ.ne'
  rw [hεℓ, cube_rpow_two_thirds hv]

/-- Eqs. (1.59)–(1.60), second form: with wavenumber `k = 1/ℓₙ`,
`(ε ℓₙ)^{2/3} = ε^{2/3} k^{-2/3}`. -/
theorem velocity_sq_wavenumber {ε ℓ : ℝ} (hε : 0 ≤ ε) (hℓ : 0 < ℓ) :
    (ε * ℓ) ^ (2 / 3 : ℝ) = ε ^ (2 / 3 : ℝ) * (1 / ℓ) ^ (-(2 / 3) : ℝ) := by
  rw [Real.mul_rpow hε hℓ.le, one_div, Real.rpow_neg (inv_nonneg.mpr hℓ.le),
    Real.inv_rpow hℓ.le, inv_inv]

/-- Eq. (1.61): the wavenumber derivative of `ε^{2/3} k^{-2/3}` is
`-(2/3) ε^{2/3} k^{-5/3}`, so the energy spectrum scales as `ε^{2/3} k^{-5/3}`. -/
theorem hasDerivAt_energy (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k => ε ^ (2 / 3 : ℝ) * k ^ (-(2 / 3) : ℝ))
      (-(2 / 3) * ε ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)) k := by
  have h := (Real.hasDerivAt_rpow_const (p := -(2 / 3)) (Or.inl hk.ne')).const_mul
    (ε ^ (2 / 3 : ℝ))
  refine h.congr_deriv ?_
  rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]
  ring

end Cascade

end PetersTC
