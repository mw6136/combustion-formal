import PopeTF.Fields

/-!
# Turbulent-viscosity models (Pope, Chapters 8 and 10)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The turbulent-viscosity hypothesis and the algebraic, one-equation and two-equation models of
Chapter 10, with the mixing-length specification of Chapter 8 (Eq. (8.2)): the anisotropy implied
by the hypothesis, kinetic-theory estimates, the mixing-length solution of the temporal mixing
layer, the `k–ε` model in simple shear, in decaying turbulence, in the log-law region and at a
turbulent front, the relaxation model for `ω`, the cross-diffusion term of the `k–ω` model, and
the Spalart–Allmaras model in homogeneous turbulence.

## Main results

* `tvh_anisotropy`, `tvh_trace` — `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ − 2νT S̄ᵢⱼ` makes `aᵢⱼ = −2νT S̄ᵢⱼ`, and the
  trace is `2k` when `S̄ᵢᵢ = 0`, Eqs. (10.1), (10.4)–(10.5).
* `kinetic_theory_ratios` — with `ν = ½C̄λ`, `Sλ/C̄ = (a/C̄) Kn Ma`, and the ratio of the viscous
  shear stress to the pressure is `(γ/2)(C̄/a) Kn Ma`, Exercise 10.1, Eqs. (10.12)–(10.14).
* `nonlinear_viscosity_traceless` — the quadratic constitutive relation is traceless,
  Eq. (10.17).
* `shearGrad`, `mixing_length_shear` — `2S̄ᵢⱼS̄ᵢⱼ = 2Ω̄ᵢⱼΩ̄ᵢⱼ = (∂U/∂y)²`, so
  `νT = ℓm²|∂U/∂y|`, Eqs. (8.2), (10.19)–(10.21).
* `mixing_layer_profile`, `mixing_layer_root`, `mixing_layer_xi_star` — the temporal mixing
  layer with uniform mixing length: the profile `f(ξ) = ¾(ξ/ξ*) − ¼(ξ/ξ*)³` and the root
  `0.82 < ξ* < 0.823` (the printed value is `0.8450`; see the corrigendum in the README),
  Exercise 10.2, Eqs. (10.24)–(10.30).
* `one_equation_viscosity`, `one_equation_log_layer` — `νT = cC_D k²/ε`, and in the log-law
  region `c = |⟨uv⟩/k|^{1/2}`, Eqs. (10.33)–(10.34), (10.37)–(10.39) and Exercise 10.3,
  Eqs. (10.42)–(10.44).
* `keps_shear_stress`, `keps_production`, `keps_realizable_iff`, `cmu_realizability` — the
  `k–ε` model in simple shear: `|⟨uv⟩|/k = Cμ Sk/ε`, `P/ε = Cμ(Sk/ε)²`, and realizability iff
  `CμSk/ε ≤ ⅔`, Eqs. (10.47)–(10.52).
* `keps_decay` — decaying turbulence: `k ∝ t^{−n}`, `ε ∝ t^{−(n+1)}`, `n = 1/(Cε2 − 1)`,
  Eqs. (10.55)–(10.60).
* `keps_timescale`, `keps_fixed_point` — the evolution of `τ = k/ε` in homogeneous turbulence,
  stationary exactly when `P/ε = (Cε2 − 1)/(Cε1 − 1)`, Eqs. (10.61)–(10.62).
* `omega_relaxation`, `omega_relaxation_constants`, `beta_standard` — the relaxation model for
  `ω`, the `ε` equation it implies, and `4.8 < β < 4.83` with the standard constants (the
  printed value is `≈ 4.27`; see the corrigendum in the README), Eqs. (10.63)–(10.68).
* `log_layer_eps_balance`, `log_layer_relations` — the `k–ε` model in the log-law region:
  `κ² = σεCμ^{1/2}(Cε2 − Cε1)` and `L = k^{3/2}/ε = Cμ^{−3/4}κy` (the printed `L ≡ k^{−3/2}/ε` is
  a misprint; see the corrigendum in the README), Exercise 10.9, Eqs. (10.69)–(10.75).
* `front_exponents` — at a turbulent front `p = 1/(2 − σ)` with `σ = σε/σk`, and `νT ∝ x`,
  Exercise 10.10, Eqs. (10.80)–(10.84).
* `cross_diffusion` — the cross-diffusion term of the `k–ω` model, Eqs. (10.93)–(10.94).
* `z_equation` — for `Z = C_Z k^p ε^q`, `dZ/dt = C_{Z1} ZP/k − C_{Z2} Zε/k` with
  `C_{Z1} = p + qCε1` and `C_{Z2} = p + qCε2`, Exercise 10.12, Eqs. (10.95)–(10.98).
* `spalart_allmaras_homogeneous` — in homogeneous turbulence `dνT/dt = c_{b1}νTΩ`, whose
  solution grows exponentially, Eq. (10.101).

## Implementation notes

The models are stated as explicit hypotheses (closures); the theorems derive their consequences.
-/

noncomputable section

namespace PopeTF.Ch10

open Real

/-! ### The turbulent-viscosity hypothesis -/

/-- Eqs. (10.1), (10.4)–(10.5): if `⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ − νT(∂Uᵢ/∂xⱼ + ∂Uⱼ/∂xᵢ)`, then the
anisotropy `aᵢⱼ = ⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ` is `−2νT S̄ᵢⱼ`. -/
theorem tvh_anisotropy (R G : Ten) (k νT : ℝ)
    (hR : ∀ i j, R i j = 2 / 3 * k * kd i j - νT * (G i j + G j i)) (i j : Fin 3) :
    R i j - 2 / 3 * k * kd i j = -2 * νT * symPart G i j := by
  rw [hR]
  simp only [symPart]
  ring

/-- The trace of the turbulent-viscosity relation is consistent (`⟨uᵢuᵢ⟩ = 2k`) exactly when
the mean flow is solenoidal (`S̄ᵢᵢ = 0`). -/
theorem tvh_trace (R G : Ten) (k νT : ℝ)
    (hR : ∀ i j, R i j = 2 / 3 * k * kd i j - νT * (G i j + G j i)) (hG : tr G = 0) :
    tr R = 2 * k := by
  rw [tr_expand] at hG ⊢
  rw [hR, hR, hR]
  simp only [kd_0_0, kd_1_1, kd_2_2]
  linear_combination (-2 * νT) * hG

/-- Exercise 10.1, Eqs. (10.12)–(10.14): with `ν = ½C̄λ`, a shear rate `S = U/L`, the Knudsen
number `Kn = λ/L`, the Mach number `Ma = U/a`, and `p = ρa²/γ`: the normalized shear rate is
`Sλ/C̄ = (a/C̄) Kn Ma`, and the ratio of the viscous shear stress `ρνS` to the pressure is
`(γ/2)(C̄/a) Kn Ma`. -/
theorem kinetic_theory_ratios (U L lam Cbar a ρ γ : ℝ) (hL : L ≠ 0) (hC : Cbar ≠ 0)
    (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    U / L * lam / Cbar = a / Cbar * (lam / L) * (U / a) ∧
      ρ * (1 / 2 * Cbar * lam) * (U / L) / (ρ * a ^ 2 / γ)
        = γ / 2 * (Cbar / a) * (lam / L) * (U / a) := by
  refine ⟨by field_ring, by field_ring⟩

/-- Eq. (10.17): the quadratic constitutive relation
`aᵢⱼ = −2νT1S̄ᵢⱼ + νT2(S̄ᵢₖΩ̄ₖⱼ − Ω̄ᵢₖS̄ₖⱼ) + νT3(S̄ᵢₖS̄ₖⱼ − ⅓S̄ₖₗS̄ₗₖδᵢⱼ)` is traceless whenever
`S̄ᵢᵢ = 0`. -/
theorem nonlinear_viscosity_traceless (S Ω : Ten) (ν1 ν2 ν3 : ℝ) (hS : tr S = 0) :
    tr (fun i j => -2 * ν1 * S i j + ν2 * ((S * Ω) i j - (Ω * S) i j)
        + ν3 * ((S * S) i j - 1 / 3 * tr (S * S) * kd i j)) = 0 := by
  rw [tr_expand] at hS
  simp only [tr_expand, Matrix.mul_apply, Fin.sum_univ_three, kd_0_0, kd_1_1, kd_2_2]
  linear_combination (-2 * ν1) * hS

/-! ### Mixing-length models -/

/-- The velocity gradient of a simple shear flow, `∂U₁/∂x₂ = s`. -/
def shearGrad (s : ℝ) : Ten := fun i j => if i = 0 ∧ j = 1 then s else 0

/-- Eqs. (8.2), (10.19)–(10.21): in simple shear flow `2S̄ᵢⱼS̄ᵢⱼ = 2Ω̄ᵢⱼΩ̄ᵢⱼ = (∂U/∂y)²`,
so both mixing-length specifications (10.20)–(10.21) reduce to `νT = ℓm²|∂U/∂y|`, the form of
Eqs. (8.2) and (10.19). -/
theorem mixing_length_shear (s lm : ℝ) :
    2 * ddot (symPart (shearGrad s)) (symPart (shearGrad s)) = s ^ 2 ∧
      2 * ddot (antiPart (shearGrad s)) (antiPart (shearGrad s)) = s ^ 2 ∧
      lm ^ 2 * Real.sqrt (2 * ddot (symPart (shearGrad s)) (symPart (shearGrad s)))
        = lm ^ 2 * |s| := by
  have h1 : 2 * ddot (symPart (shearGrad s)) (symPart (shearGrad s)) = s ^ 2 := by
    simp [ddot, symPart, shearGrad, Fin.sum_univ_three]
    ring
  have h2 : 2 * ddot (antiPart (shearGrad s)) (antiPart (shearGrad s)) = s ^ 2 := by
    simp [ddot, antiPart, shearGrad, Fin.sum_univ_three]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, Real.sqrt_sq_eq_abs]

/-- Exercise 10.2, Eqs. (10.24)–(10.29): in the temporal mixing layer with uniform mixing
length `ℓm = αδ`, the profile `f(ξ) = ¾(ξ/ξ*) − ¼(ξ/ξ*)³` has `f(±ξ*) = ±½`,
`f'(±ξ*) = 0`, and satisfies `−Sξf' = 2α²f'f''` with the spreading rate `S = 3α²/ξ*³`. -/
theorem mixing_layer_profile (α ξs ξ : ℝ) (hξ : ξs ≠ 0) :
    HasDerivAt (fun ξ => 3 / 4 * (ξ / ξs) - 1 / 4 * (ξ / ξs) ^ 3)
      (3 / (4 * ξs) * (1 - (ξ / ξs) ^ 2)) ξ ∧
    HasDerivAt (fun ξ => 3 / (4 * ξs) * (1 - (ξ / ξs) ^ 2)) (-(3 / 2) * ξ / ξs ^ 3) ξ ∧
    -(3 * α ^ 2 / ξs ^ 3) * ξ * (3 / (4 * ξs) * (1 - (ξ / ξs) ^ 2))
      = 2 * α ^ 2 * (3 / (4 * ξs) * (1 - (ξ / ξs) ^ 2)) * (-(3 / 2) * ξ / ξs ^ 3) ∧
    3 / 4 * (ξs / ξs) - 1 / 4 * (ξs / ξs) ^ 3 = 1 / 2 ∧
    3 / 4 * (-ξs / ξs) - 1 / 4 * (-ξs / ξs) ^ 3 = -(1 / 2) ∧
    3 / (4 * ξs) * (1 - (ξs / ξs) ^ 2) = 0 ∧
    3 / (4 * ξs) * (1 - (-ξs / ξs) ^ 2) = 0 := by
  refine ⟨?_, ?_, by field_ring, by field_ring, by field_ring, by field_ring, by field_ring⟩
  · have h := (((hasDerivAt_id' ξ).div_const ξs).const_mul (3 / 4)).sub
      ((((hasDerivAt_id' ξ).div_const ξs).pow 3).const_mul (1 / 4))
    refine h.congr_deriv ?_
    field_ring
  · have h := ((hasDerivAt_const ξ (1 : ℝ)).sub
      (((hasDerivAt_id' ξ).div_const ξs).pow 2)).const_mul (3 / (4 * ξs))
    refine h.congr_deriv ?_
    field_ring

/-- The cubic root behind Eq. (10.30): if `x = 1/(2ξ*) ∈ [0, 1]` satisfies
`¾x − ¼x³ = 2/5` (i.e. `f(½) = 2/5`), then `500/823 < x < 25/41`. -/
theorem mixing_layer_root (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : 3 / 4 * x - 1 / 4 * x ^ 3 = 2 / 5) : 500 / 823 < x ∧ x < 25 / 41 := by
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 500 / 823 - x := by linarith
    nlinarith [mul_nonneg h1 h1, mul_nonneg (mul_nonneg h1 h1) hx0]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ x - 25 / 41 := by linarith
    have h2 : 0 ≤ 1 - x := by linarith
    nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) hx0]

/-- Eq. (10.30): the definition of `δ` (`f(½) = 2/5`) determines `ξ*`. With the profile (10.28),
the root satisfies `0.82 < ξ* < 0.823` (so `ξ* ≈ 0.822`; the printed value is `0.8450`). -/
theorem mixing_layer_xi_star (ξs : ℝ) (hξ : 1 / 2 ≤ ξs)
    (h : 3 / 4 * (1 / 2 / ξs) - 1 / 4 * (1 / 2 / ξs) ^ 3 = 2 / 5) :
    41 / 50 < ξs ∧ ξs < 823 / 1000 := by
  have hpos : 0 < ξs := by linarith
  have hx0 : 0 ≤ 1 / 2 / ξs := by positivity
  have hx1 : 1 / 2 / ξs ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hne := hpos.ne'
  have hxs : 1 / 2 / ξs * ξs = 1 / 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  obtain ⟨h1, h2⟩ := mixing_layer_root _ hx0 hx1 h
  constructor
  · nlinarith [mul_pos (sub_pos.2 h2) hpos]
  · nlinarith [mul_pos (sub_pos.2 h1) hpos]

/-! ### One-equation models -/

/-- Eqs. (10.33)–(10.34), (10.37)–(10.38): with `νT = c k^{1/2} ℓm` and `ε = C_D k^{3/2}/ℓm`
(here `q = k^{1/2}`), eliminating `ℓm` gives `νT = cC_D k²/ε`, i.e. `νTε/k² = cC_D` (10.39). -/
theorem one_equation_viscosity (c CD q lm : ℝ) (hq : q ≠ 0) (hD : CD ≠ 0) :
    c * q * lm = c * CD * (q ^ 2) ^ 2 / (CD * q ^ 3 / lm) := by
  field_ring

/-- Exercise 10.3, Eqs. (10.42)–(10.44): in the log-law region (`νT = κyuτ`, `ℓm = κy`,
`−⟨uv⟩ = uτ²`, `P = uτ³/(κy)`), the relation `νT = ck^{1/2}ℓm` requires
`c = uτ/k^{1/2} = |⟨uv⟩/k|^{1/2}`; then `P = ε` gives `ε = c³k^{3/2}/ℓm` and
`νT = c⁴k²/ε` (with `q = k^{1/2}`). -/
theorem one_equation_log_layer (c q κ y : ℝ) (hq : q ≠ 0) (hc : c ≠ 0) :
    (c * q) ^ 3 / (κ * y) = c ^ 3 * q ^ 3 / (κ * y) ∧
      c * q * (κ * y) = c ^ 4 * (q ^ 2) ^ 2 / ((c * q) ^ 3 / (κ * y)) := by
  refine ⟨by ring, by field_ring⟩

/-! ### The k–ε model -/

/-- Eqs. (10.47), (10.49): in simple shear flow the `k–ε` shear stress
`⟨uv⟩ = −νT S = −Cμk²S/ε` gives `|⟨uv⟩|/k = Cμ Sk/ε`. -/
theorem keps_shear_stress (Cmu k ε S : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    Cmu * k ^ 2 / ε * S / k = Cmu * (S * k / ε) := by
  field_ring

/-- Eq. (10.50): `P/ε = −⟨uv⟩S/ε = Cμ(Sk/ε)²`. -/
theorem keps_production (Cmu k ε S : ℝ) (hε : ε ≠ 0) :
    Cmu * k ^ 2 / ε * S * S / ε = Cmu * (S * k / ε) ^ 2 := by
  field_ring

/-- Eq. (10.51): with `⟨u²⟩ = ⟨v²⟩ = ⅔k` the Cauchy–Schwarz (realizability) condition
`⟨uv⟩² ≤ ⟨u²⟩⟨v²⟩` holds iff `x = CμSk/ε ≤ ⅔` (here `|⟨uv⟩| = kx`). -/
theorem keps_realizable_iff (k x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) :
    (k * x) ^ 2 ≤ (2 / 3 * k) * (2 / 3 * k) ↔ x ≤ 2 / 3 := by
  rw [sq, ← mul_self_le_mul_self_iff (mul_nonneg hk.le hx) (by positivity : (0 : ℝ) ≤ 2 / 3 * k),
    show (2 : ℝ) / 3 * k = k * (2 / 3) by ring, mul_le_mul_left hk]

/-- Eq. (10.52): `Cμ(Sk/ε) ≤ ⅔` iff `Cμ·(P/ε) ≤ 4/9`, where `P/ε = Cμ(Sk/ε)²`. -/
theorem cmu_realizability (C y : ℝ) (hC : 0 < C) (hy : 0 < y) :
    C * y ≤ 2 / 3 ↔ C * (C * y ^ 2) ≤ 4 / 9 := by
  have h1 : 0 ≤ C * y := by positivity
  rw [show C * (C * y ^ 2) = (C * y) * (C * y) by ring,
    show (4 : ℝ) / 9 = 2 / 3 * (2 / 3) by norm_num]
  exact mul_self_le_mul_self_iff h1 (by norm_num)

/-- Eqs. (10.55)–(10.60): decaying homogeneous turbulence. With `n > 0`, `t₀ = nk₀/ε₀`
(10.58) and `Cε2 = (n + 1)/n` (10.60, i.e. `n = 1/(Cε2 − 1)`, (10.59)), the power laws
`k = k₀(t/t₀)^{−n}`, `ε = ε₀(t/t₀)^{−(n+1)}` (10.57) solve `dk/dt = −ε` and
`dε/dt = −Cε2ε²/k`. -/
theorem keps_decay (k0 ε0 n t0 t : ℝ) (hk : 0 < k0) (he : 0 < ε0) (hn : 0 < n) (ht : 0 < t)
    (ht0 : t0 = n * k0 / ε0) :
    HasDerivAt (fun t => k0 * (t / t0) ^ (-n)) (-(ε0 * (t / t0) ^ (-n - 1))) t ∧
      HasDerivAt (fun t => ε0 * (t / t0) ^ (-n - 1))
        (-((n + 1) / n) * (ε0 * (t / t0) ^ (-n - 1)) ^ 2 / (k0 * (t / t0) ^ (-n))) t := by
  have hk0 := hk.ne'
  have he0 := he.ne'
  have hn0 := hn.ne'
  have ht0p : 0 < t0 := by rw [ht0]; positivity
  have hs : 0 < t / t0 := div_pos ht ht0p
  have hA : (t / t0) ^ (-n) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hinv : 1 / t0 = ε0 / (n * k0) := by rw [ht0]; field_ring
  have e1 : (t / t0) ^ (-n - 1) = (t / t0) ^ (-n) / (t / t0) := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  have e2 : (t / t0) ^ (-n - 1 - 1) = (t / t0) ^ (-n) / (t / t0) / (t / t0) := by
    rw [Real.rpow_sub hs, Real.rpow_sub hs, Real.rpow_one]
  have alg : ∀ A s : ℝ, A ≠ 0 → s ≠ 0 →
      ε0 * (ε0 / (n * k0) * (-n - 1) * (A / s / s))
        = -((n + 1) / n) * (ε0 * (A / s)) ^ 2 / (k0 * A) := by
    intro A s hA hs
    field_ring
  constructor
  · have h := (((hasDerivAt_id' t).div_const t0).rpow_const (p := -n)
      (Or.inl hs.ne')).const_mul k0
    refine h.congr_deriv ?_
    have hk' : k0 * n / t0 = ε0 := by rw [ht0]; field_ring
    linear_combination (-(t / t0) ^ (-n - 1)) * hk'
  · have h := (((hasDerivAt_id' t).div_const t0).rpow_const (p := -n - 1)
      (Or.inl hs.ne')).const_mul ε0
    refine h.congr_deriv ?_
    rw [hinv, e1, e2]
    linear_combination alg ((t / t0) ^ (-n)) (t / t0) hA hs.ne'

/-- Eq. (10.61): in homogeneous turbulence with `dk/dt = P − ε` and
`dε/dt = Cε1Pε/k − Cε2ε²/k`, the timescale `τ = k/ε` evolves by
`dτ/dt = (Cε2 − 1) − (Cε1 − 1)P/ε`. -/
theorem keps_timescale (k e : ℝ → ℝ) (P Ce1 Ce2 t : ℝ) (hk : 0 < k t) (he : 0 < e t)
    (hk' : HasDerivAt k (P - e t) t)
    (he' : HasDerivAt e (Ce1 * P * e t / k t - Ce2 * e t ^ 2 / k t) t) :
    HasDerivAt (fun t => k t / e t) ((Ce2 - 1) - (Ce1 - 1) * (P / e t)) t := by
  have hk0 := hk.ne'
  have he0 := he.ne'
  have h := hk'.div he' he0
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (10.62): `τ` is stationary exactly when `P/ε = (Cε2 − 1)/(Cε1 − 1)`. -/
theorem keps_fixed_point (Ce1 Ce2 r : ℝ) (h : Ce1 - 1 ≠ 0) :
    (Ce2 - 1) - (Ce1 - 1) * r = 0 ↔ r = (Ce2 - 1) / (Ce1 - 1) := by
  constructor
  · intro hr
    field_simp
    linarith
  · intro hr
    rw [hr]
    field_ring

/-- Eqs. (10.64), (10.67): if the turbulence frequency relaxes as
`dω/dt = −(α/2)(ω² − S²/β²)` (equivalently `dω²/dt = −αω(ω² − S²/β²)`, (10.64)) and
`dk/dt = P − ε` with `ε = ωk`, then
`dε/dt = Pε/k + αkS²/(2β²) − (1 + α/2)ε²/k` (10.67). -/
theorem omega_relaxation (k ω : ℝ → ℝ) (P S α β t : ℝ) (hk : 0 < k t)
    (hk' : HasDerivAt k (P - ω t * k t) t)
    (hω' : HasDerivAt ω (-(α / 2) * (ω t ^ 2 - S ^ 2 / β ^ 2)) t) :
    HasDerivAt (fun t => ω t ^ 2) (-α * ω t * (ω t ^ 2 - S ^ 2 / β ^ 2)) t ∧
      HasDerivAt (fun t => ω t * k t)
        (P * (ω t * k t) / k t + α * k t * S ^ 2 / (2 * β ^ 2)
          - (1 + α / 2) * (ω t * k t) ^ 2 / k t) t := by
  have hk0 := hk.ne'
  constructor
  · have h := hω'.pow 2
    refine h.congr_deriv ?_
    field_ring
  · have h := hω'.mul hk'
    refine h.congr_deriv ?_
    field_ring

/-- Eqs. (10.68), (10.65)–(10.66): using `P/ε = Cμ(Sk/ε)²` (10.50) to eliminate `S`,
`αkS²/(2β²) = (α/(2β²Cμ))Pε/k`; matching with the standard `ε` equation requires
`Cε1 = 1 + α/(2β²Cμ)` and `Cε2 = 1 + α/2`, i.e. `α = 2(Cε2 − 1)` and
`β² = (Cε2 − 1)/(Cμ(Cε1 − 1))`. -/
theorem omega_relaxation_constants (Cmu α β S k ε Ce1 Ce2 : ℝ) (hC : Cmu ≠ 0) (hβ : β ≠ 0)
    (hk : k ≠ 0) (he : ε ≠ 0) (h1 : Ce1 = 1 + α / (2 * β ^ 2 * Cmu)) (h2 : Ce2 = 1 + α / 2)
    (hα : α ≠ 0) :
    α * k * S ^ 2 / (2 * β ^ 2) = α / (2 * β ^ 2 * Cmu) * ((Cmu * S ^ 2 * k ^ 2 / ε) * ε / k) ∧
      α = 2 * (Ce2 - 1) ∧ β ^ 2 = (Ce2 - 1) / (Cmu * (Ce1 - 1)) := by
  refine ⟨by field_ring, by rw [h2]; ring, ?_⟩
  rw [h1, h2]
  field_ring

/-- Eq. (10.66) with the standard constants (10.54) `Cμ = 0.09`, `Cε1 = 1.44`, `Cε2 = 1.92`:
`β² = 0.92/(0.09 × 0.44) = 2300/99`, so `4.8 < β < 4.83`. (The printed value is `≈ 4.27`;
the formula gives `≈ 4.82`, consistent with `(P/ε)* = Cμβ² ≈ 2.1` in Eq. (10.62).) -/
theorem beta_standard :
    (1.92 - 1 : ℝ) / (0.09 * (1.44 - 1)) = 2300 / 99 ∧
      (24 / 5 : ℝ) < Real.sqrt (2300 / 99) ∧ Real.sqrt (2300 / 99) < 483 / 100 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have e : Real.sqrt ((24 / 5 : ℝ) ^ 2) = 24 / 5 := Real.sqrt_sq (by norm_num)
    calc (24 / 5 : ℝ) = Real.sqrt ((24 / 5) ^ 2) := e.symm
      _ < Real.sqrt (2300 / 99) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have e : Real.sqrt ((483 / 100 : ℝ) ^ 2) = 483 / 100 := Real.sqrt_sq (by norm_num)
    calc Real.sqrt (2300 / 99) < Real.sqrt ((483 / 100 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 483 / 100 := e

/-- Exercise 10.9, Eqs. (10.70)–(10.72): in the log-law region with `k` uniform and `P = ε`,
`ε = a/y` with `a = Cμ^{3/4}k^{3/2}/κ` satisfies the `ε` equation
`0 = d/dy[(νT/σε) dε/dy] + (Cε1 − Cε2)ε²/k` (with `νT = Cμk²/ε`, the flux is
`(νT/σε)dε/dy = −(Cμk²/σε)/y`) provided `a²(Cε2 − Cε1)σε = Cμk³`, which for this `a` is
`κ² = σεCμ^{1/2}(Cε2 − Cε1)`. -/
theorem log_layer_eps_balance (Cmu σe Ce1 Ce2 k a y : ℝ) (hk : 0 < k) (ha : 0 < a) (hy : 0 < y)
    (hσ : σe ≠ 0) (hrel : a ^ 2 * (Ce2 - Ce1) * σe = Cmu * k ^ 3) :
    Cmu * k ^ 2 / (a / y) / σe * (-a / y ^ 2) = -(Cmu * k ^ 2 / σe) / y ∧
      HasDerivAt (fun y => -(Cmu * k ^ 2 / σe) / y) ((Ce2 - Ce1) * (a / y) ^ 2 / k) y := by
  have hk0 := hk.ne'
  have ha0 := ha.ne'
  have hy0 := hy.ne'
  refine ⟨by field_ring, ?_⟩
  have hc : Cmu * k ^ 2 / σe = a ^ 2 * (Ce2 - Ce1) / k := by
    rw [div_eq_div_iff hσ hk0]
    linear_combination -hrel
  rw [hc]
  have h := (hasDerivAt_const y (-(a ^ 2 * (Ce2 - Ce1) / k))).div (hasDerivAt_id' y) hy0
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (10.72) from Exercise 10.9: with `a = r³q³/κ` (`r = Cμ^{1/4}`, `q = k^{1/2}`), the
condition `a²(Cε2 − Cε1)σε = Cμk³` is equivalent to `κ² = σε r²(Cε2 − Cε1)`. -/
theorem log_layer_kappa (r q κ σe Ce1 Ce2 : ℝ) (hr : r ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) :
    (r ^ 3 * q ^ 3 / κ) ^ 2 * (Ce2 - Ce1) * σe = r ^ 4 * (q ^ 2) ^ 3 ↔
      κ ^ 2 = σe * r ^ 2 * (Ce2 - Ce1) := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hrq : r ^ 4 * q ^ 6 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 6 hq)
  have e : (r ^ 3 * q ^ 3 / κ) ^ 2 * (Ce2 - Ce1) * σe - r ^ 4 * (q ^ 2) ^ 3
      = r ^ 4 * q ^ 6 / κ ^ 2 * (σe * r ^ 2 * (Ce2 - Ce1) - κ ^ 2) := by
    field_ring
  constructor
  · intro h
    have h0 : r ^ 4 * q ^ 6 / κ ^ 2 * (σe * r ^ 2 * (Ce2 - Ce1) - κ ^ 2) = 0 := by
      rw [← e, h, sub_self]
    have hc : r ^ 4 * q ^ 6 / κ ^ 2 ≠ 0 := div_ne_zero hrq hκ2
    have h1 := (mul_eq_zero.mp h0).resolve_left hc
    linarith
  · intro h
    have h0 : (r ^ 3 * q ^ 3 / κ) ^ 2 * (Ce2 - Ce1) * σe - r ^ 4 * (q ^ 2) ^ 3 = 0 := by
      rw [e, h]
      ring
    linarith

/-- Eqs. (10.73)–(10.75): in the log-law region with `P = ε = uτ³/(κy)` and
`Cμk² = νTε` with `νT = uτκy`, writing `Cμ = r⁴` and `k = q²` (`r, q > 0`): `uτ = rq`,
`ε = Cμ^{1/2}kuτ/(κy)` (10.74), `ε = Cμ^{3/4}k^{3/2}/(κy)` (10.71) and
`L = k^{3/2}/ε = Cμ^{−3/4}κy` (10.75). The printed Eq. (10.75) reads `L ≡ k^{−3/2}/ε`: the
exponent of `k` is a misprint for the `3/2` of the book's definition `L ≡ k^{3/2}/ε` (p. 200
and Table 10.2), and the misprint is not on Pope's list (see the corrigendum in the README). -/
theorem log_layer_relations (r q uτ κ y : ℝ) (hr : 0 < r) (hq : 0 < q) (hu : 0 < uτ)
    (hκ : 0 < κ) (hy : 0 < y) (hν : r ^ 4 * (q ^ 2) ^ 2 = uτ * κ * y * (uτ ^ 3 / (κ * y))) :
    uτ = r * q ∧ uτ ^ 3 / (κ * y) = r ^ 2 * q ^ 2 * uτ / (κ * y) ∧
      uτ ^ 3 / (κ * y) = r ^ 3 * q ^ 3 / (κ * y) ∧
      q ^ 3 / (uτ ^ 3 / (κ * y)) = κ * y / r ^ 3 := by
  have hu0 := hu.ne'
  have hκ0 := hκ.ne'
  have hy0 := hy.ne'
  have h4 : uτ ^ 4 = (r * q) ^ 4 := by
    have e : uτ * κ * y * (uτ ^ 3 / (κ * y)) = uτ ^ 4 := by field_ring
    rw [e] at hν
    linear_combination -hν
  have hsq : uτ ^ 2 = (r * q) ^ 2 := by
    have hf : (uτ ^ 2 - (r * q) ^ 2) * (uτ ^ 2 + (r * q) ^ 2) = 0 := by
      linear_combination h4
    rcases mul_eq_zero.mp hf with h | h
    · linarith
    · exfalso
      nlinarith [pow_pos hu 2, sq_nonneg (r * q)]
  have h1 : uτ = r * q := by
    have hf : (uτ - r * q) * (uτ + r * q) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hf with h | h
    · linarith
    · exfalso
      nlinarith [mul_pos hr hq]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; ring
  · rw [h1]; ring
  · rw [h1]
    have := hr.ne'
    have := hq.ne'
    field_ring

/-- Exercise 10.10, Eqs. (10.80)–(10.84): for the front solution `k ∝ x^p`, `ε ∝ x^q`, the
balance of convection and diffusion in both equations requires `q = 2p − 1` (10.80) and
`p/σk = (2p − 1)/σε` (10.81), hence `p = σk/(2σk − σε) = 1/(2 − σ)` with `σ = σε/σk`
(10.82); then `ε ∝ x^{σ/(2−σ)}`, `L = k^{3/2}/ε ∝ x^{(3/2−σ)/(2−σ)}`, `ω = ε/k ∝
x^{(σ−1)/(2−σ)}`, and `νT = Cμk²/ε ∝ x` (10.83). -/
theorem front_exponents (σk σe p : ℝ) (hk : σk ≠ 0) (he : σe ≠ 0) (hd : 2 * σk - σe ≠ 0)
    (h : p / σk = (2 * p - 1) / σe) :
    p = σk / (2 * σk - σe) ∧ p = 1 / (2 - σe / σk) ∧
      2 * p - 1 = (σe / σk) / (2 - σe / σk) ∧
      3 / 2 * p - (2 * p - 1) = (3 / 2 - σe / σk) / (2 - σe / σk) ∧
      (2 * p - 1) - p = (σe / σk - 1) / (2 - σe / σk) ∧
      2 * p - (2 * p - 1) = 1 := by
  have hp : p = σk / (2 * σk - σe) := by
    rw [div_eq_div_iff hk he] at h
    field_simp
    linarith
  have hd' : 2 - σe / σk ≠ 0 := by
    intro h0
    apply hd
    field_simp at h0
    linarith
  refine ⟨hp, ?_, ?_, ?_, ?_, by ring⟩ <;> rw [hp] <;> field_ring

/-- Eq. (10.84): with `νT = Cμk₀^{1/2}x` near the front and `U₀/k₀^{1/2} = Cμp/σk`,
`p = σk/(2σk − σε)`, the front speed is `U₀ = (dνT/dx)/(2σk − σε)`. -/
theorem front_speed (Cmu s σk σe : ℝ) (hk : σk ≠ 0) (hd : 2 * σk - σe ≠ 0) :
    Cmu * (σk / (2 * σk - σe)) / σk * s = Cmu * s / (2 * σk - σe) := by
  field_ring

/-! ### The k–ω and other two-equation models -/

section CrossDiffusion

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eqs. (10.93)–(10.94): the origin of the cross-diffusion term. For `ε = ωk`, the diffusion
term `∇·(ν∇ε)` (with `ν = νT/σ`) is `k∇·(ν∇ω) + ω∇·(ν∇k) + 2ν∇ω·∇k`; divided by `k`, the last
term is the cross-diffusion term `(2νT/(σk))∇ω·∇k` of Eq. (10.94). -/
theorem cross_diffusion (ν ω k : F) :
    ∑ i, K.dx i (ν * K.dx i (ω * k))
      = k * ∑ i, K.dx i (ν * K.dx i ω) + ω * ∑ i, K.dx i (ν * K.dx i k)
        + 2 * ν * ∑ i, K.dx i ω * K.dx i k := by
  simp only [Fin.sum_univ_three, K.dx_mul, map_add]
  ring

end CrossDiffusion

/-- Exercise 10.12, Eqs. (10.95)–(10.98): for `Z = C_Z k^p ε^q`, the homogeneous `k` and `ε`
equations imply `dZ/dt = C_{Z1} ZP/k − C_{Z2} Zε/k` with `C_{Z1} = p + qCε1` (10.97) and
`C_{Z2} = p + qCε2` (10.98). -/
theorem z_equation (k e : ℝ → ℝ) (CZ p q P Ce1 Ce2 t : ℝ) (hk : 0 < k t) (he : 0 < e t)
    (hk' : HasDerivAt k (P - e t) t)
    (he' : HasDerivAt e (Ce1 * P * e t / k t - Ce2 * e t ^ 2 / k t) t) :
    HasDerivAt (fun t => CZ * k t ^ p * e t ^ q)
      ((p + q * Ce1) * (CZ * k t ^ p * e t ^ q) * P / k t
        - (p + q * Ce2) * (CZ * k t ^ p * e t ^ q) * e t / k t) t := by
  have hk0 := hk.ne'
  have he0 := he.ne'
  have h := ((hk'.rpow_const (p := p) (Or.inl hk0)).const_mul CZ).mul
    (he'.rpow_const (p := q) (Or.inl he0))
  refine h.congr_deriv ?_
  rw [Real.rpow_sub hk, Real.rpow_sub he, Real.rpow_one, Real.rpow_one]
  field_ring

/-- Eq. (10.101): for homogeneous turbulence the Spalart–Allmaras model reduces to
`dνT/dt = c_{b1}νTΩ`, whose solution grows exponentially, `νT = νT0 exp(c_{b1}Ωt)`. -/
theorem spalart_allmaras_homogeneous (ν0 cb1 Ω t : ℝ) :
    HasDerivAt (fun t => ν0 * Real.exp (cb1 * Ω * t))
      (cb1 * (ν0 * Real.exp (cb1 * Ω * t)) * Ω) t := by
  have h := (((hasDerivAt_id' t).const_mul (cb1 * Ω)).exp).const_mul ν0
  refine h.congr_deriv ?_
  ring

end PopeTF.Ch10
