import LawCP.Basic

/-!
# Transport phenomena (Law, Sections 4.1–4.2)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes the transport coefficients of the elementary kinetic theory of Section 4.1,
built from the speed `V` of Eq. (2.2.7) and the mean free path `ℓ` of Eq. (4.1.3); the Eucken
and Hirschfelder relations for the conductivity and the Prandtl number; Wilke's mixture rule for
the viscosity; and the hard-sphere collision integrals of Problem 4.2.

## Main results

* `sqrt_speed_mul_mass`, `viscosity_eq`, `diffusivity_eq`, `rhoD_eq_viscosity`,
  `conductivity_eq` — the elementary kinetic-theory coefficients, Eqs. (4.1.2)–(4.1.8):
  `μ` and `λ` are independent of the number density, `D ∝ 1/ρ`, and `λ = c_v μ` (Eq. (4.2.16)).
* `lewis_eq` — `Le = α/D = Sc/Pr = λ/(c_p ρ D)`, Eqs. (4.1.9)–(4.1.13).
* `eucken`, `lambda_mono_eq`, `eucken_prandtl`, `prandtl_mono_di`, `eucken_mono_limit`,
  `hirschfelder_mono_limit` — the Eucken and Hirschfelder relations, Eqs. (4.2.15)–(4.2.20).
* `phiMix_self`, `muMix_eq_wilke`, `muMix_pure` — the mixture rule, Eqs. (4.2.23)–(4.2.25).
* `hardSphere_deflection`, `hardSphere_cos_deflection`, `hardSphere_Q`,
  `gaussian_moment` — the hard-sphere collision integrals of Eq. (4.2.2) (Problem 4.2).
-/

noncomputable section

namespace LawCP
namespace Transport

/-! ### Elementary kinetic theory, Section 4.1 -/

/-- The mean relative speed `V = (8k°T/(πm))^{1/2}` of Eq. (2.2.7). -/
def meanSpeed (k T m : ℝ) : ℝ := Real.sqrt (8 * k * T / (Real.pi * m))

/-- The mean free path `ℓ = 1/(nπσ²)`, Eq. (4.1.3). -/
def meanFreePath (n σ : ℝ) : ℝ := 1 / (n * Real.pi * σ ^ 2)

/-- `V m = (8mk°T/π)^{1/2}`. -/
theorem sqrt_speed_mul_mass {k T m : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    meanSpeed k T m * m = Real.sqrt (8 * m * k * T / Real.pi) := by
  unfold meanSpeed
  refine eq_sqrt_of_sq_eq (mul_nonneg (Real.sqrt_nonneg _) hm.le) ?_
  have h0 : 0 ≤ 8 * k * T / (Real.pi * m) := by positivity
  rw [mul_pow, Real.sq_sqrt h0]
  have := hm.ne'
  have := Real.pi_pos.ne'
  field_simp_ring

/-- Eqs. (4.1.4), (4.1.5), and (4.1.7): for `Γ = nm v_y` the flux `−2Vℓ dΓ/dz` is `−μ dv_y/dz`
with `μ = 2(8mk°T/π)^{1/2}/(πσ²)`, independent of the number density `n`. -/
theorem viscosity_eq {n m k T σ : ℝ} (hn : n ≠ 0) (hm : 0 < m) (hk : 0 < k) (hT : 0 < T)
    (hσ : σ ≠ 0) :
    2 * meanSpeed k T m * meanFreePath n σ * (n * m)
      = 2 * Real.sqrt (8 * m * k * T / Real.pi) / (Real.pi * σ ^ 2) := by
  rw [← sqrt_speed_mul_mass hk hT hm]
  unfold meanFreePath
  have := Real.pi_pos.ne'
  field_simp_ring

/-- Eqs. (4.1.5)–(4.1.6): for `Γ = ρᵢ` the coefficient is `D = 2Vℓ = 2(8mk°T/π)^{1/2}/(ρπσ²)`
with `ρ = nm`, so `D ∝ 1/ρ`. -/
theorem diffusivity_eq {n m k T σ : ℝ} (hn : n ≠ 0) (hm : 0 < m) (hk : 0 < k) (hT : 0 < T)
    (hσ : σ ≠ 0) :
    2 * meanSpeed k T m * meanFreePath n σ
      = 2 * Real.sqrt (8 * m * k * T / Real.pi) / (n * m * Real.pi * σ ^ 2) := by
  rw [← sqrt_speed_mul_mass hk hT hm]
  unfold meanFreePath
  have := Real.pi_pos.ne'
  have := hm.ne'
  field_simp_ring

/-- Section 4.1.2: `ρD` is independent of density; in this elementary model it equals `μ`. -/
theorem rhoD_eq_viscosity {n m k T σ : ℝ} :
    n * m * (2 * meanSpeed k T m * meanFreePath n σ)
      = 2 * meanSpeed k T m * meanFreePath n σ * (n * m) := by
  ring

/-- Eqs. (4.1.8) and (4.2.16): for `Γ = nm e(T)` with `de/dz = c_v dT/dz` the coefficient is
`λ = 2Vℓ·nm c_v = c_v μ`. -/
theorem conductivity_eq (V ℓ n m cv : ℝ) :
    2 * V * ℓ * (n * m) * cv = cv * (2 * V * ℓ * (n * m)) := by
  ring

/-- Eqs. (4.1.9)–(4.1.13): with `ν = μ/ρ` and `α_h = λ/(c_p ρ)`,
`Sc = ν/D = μ/(ρD)`, `Pr = ν/α_h = μc_p/λ`, and `Le = α_h/D = Sc/Pr = λ/(c_p ρ D)`. -/
theorem lewis_eq {μ ρ D lam cp : ℝ} (hμ : μ ≠ 0) (hρ : ρ ≠ 0) (hD : D ≠ 0) (hl : lam ≠ 0)
    (hcp : cp ≠ 0) :
    μ / ρ / D = μ / (ρ * D) ∧ μ / ρ / (lam / (cp * ρ)) = μ * cp / lam ∧
      lam / (cp * ρ) / D = (μ / ρ / D) / (μ / ρ / (lam / (cp * ρ))) ∧
      lam / (cp * ρ) / D = lam / (cp * ρ * D) := by
  refine ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-! ### Eucken and Hirschfelder relations, Eqs. (4.2.15)–(4.2.20)

`R` denotes `k°/m = c_p − c_v = (γ − 1)c_v`. -/

/-- Eq. (4.2.15): `λ_mono = (15/4)(k°/m)μ = (5/2)c_{v,mono} μ` with `c_{v,mono} = (3/2)k°/m`. -/
theorem lambda_mono_eq (R μ : ℝ) : 15 / 4 * R * μ = 5 / 2 * (3 / 2 * R) * μ := by
  ring

/-- Eqs. (4.2.17)–(4.2.18): the Eucken conductivity
`λ = (5/2)(3/2)(k°/m)μ + (c_v − (3/2)k°/m)μ` equals `((9γ − 5)/4)c_v μ`, which equals
`λ_mono(3/5 + 4/(15(γ − 1)))`. -/
theorem eucken {cv γ μ R : ℝ} (hR : R = (γ - 1) * cv) (hγ : γ ≠ 1) :
    5 / 2 * (3 / 2 * R) * μ + (cv - 3 / 2 * R) * μ = (9 * γ - 5) / 4 * cv * μ ∧
      (9 * γ - 5) / 4 * cv * μ = 15 / 4 * R * μ * (3 / 5 + 4 / (15 * (γ - 1))) := by
  subst hR
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  exact ⟨by ring, by field_simp_ring⟩

/-- Eq. (4.2.20): with the Eucken conductivity, `Pr = μc_p/λ = 4γ/(9γ − 5)`. -/
theorem eucken_prandtl {cv γ μ : ℝ} (hcv : cv ≠ 0) (hμ : μ ≠ 0) (hγ : 9 * γ - 5 ≠ 0) :
    μ * (γ * cv) / ((9 * γ - 5) / 4 * cv * μ) = 4 * γ / (9 * γ - 5) := by
  field_simp_ring

/-- Eq. (4.2.20): `Pr = 2/3` for monatomic (`γ = 5/3`) and `Pr = 14/19 ≈ 0.74` for diatomic
(`γ = 7/5`) gases. -/
theorem prandtl_mono_di :
    4 * (5 / 3 : ℝ) / (9 * (5 / 3) - 5) = 2 / 3 ∧ 4 * (7 / 5 : ℝ) / (9 * (7 / 5) - 5) = 14 / 19 ∧
      (73 : ℝ) / 100 < 14 / 19 ∧ (14 : ℝ) / 19 < 74 / 100 := by
  norm_num

/-- For a monatomic gas (`γ = 5/3`) the Eucken factor `3/5 + 4/(15(γ − 1))` is 1. -/
theorem eucken_mono_limit : (3 / 5 : ℝ) + 4 / (15 * (5 / 3 - 1)) = 1 := by
  norm_num

/-- Eq. (4.2.19): for a monatomic gas the Hirschfelder factor `0.115 + 0.354γ/(γ − 1)` is 1. -/
theorem hirschfelder_mono_limit : (115 / 1000 : ℝ) + 354 / 1000 * (5 / 3) / (5 / 3 - 1) = 1 := by
  norm_num

/-! ### Mixture rules, Eqs. (4.2.23)–(4.2.25) -/

/-- Eq. (4.2.25): `Φᵢⱼ = 8^{−1/2}(1 + Wᵢ/Wⱼ)^{−1/2}[1 + (μᵢ/μⱼ)^{1/2}(Wⱼ/Wᵢ)^{1/4}]²`. -/
def phiMix (μi μj Wi Wj : ℝ) : ℝ :=
  1 / Real.sqrt 8 / Real.sqrt (1 + Wi / Wj) *
    (1 + Real.sqrt (μi / μj) * (Wj / Wi) ^ (1 / 4 : ℝ)) ^ 2

/-- `Φᵢᵢ = 1`. -/
theorem phiMix_self {μ W : ℝ} (hμ : μ ≠ 0) (hW : W ≠ 0) : phiMix μ μ W W = 1 := by
  unfold phiMix
  rw [div_self hμ, div_self hW, Real.sqrt_one, Real.one_rpow]
  have h : Real.sqrt 8 * Real.sqrt (1 + 1) = 4 := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 8 by norm_num) (1 + 1),
      show (8 : ℝ) * (1 + 1) = 4 ^ 2 by norm_num, Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
  rw [div_div, h]
  norm_num

/-- Eq. (4.2.23): `μ_mix = Σᵢ μᵢ/(1 + (1/Xᵢ)Σ_{j≠i} Xⱼ Φᵢⱼ)`. -/
def muMix {ι : Type*} [DecidableEq ι] (s : Finset ι) (X μ : ι → ℝ) (Φ : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, μ i / (1 + 1 / X i * ∑ j ∈ s.erase i, X j * Φ i j)

/-- For positive mole fractions and `Φ ≥ 0`, Eq. (4.2.23) is Wilke's form
`Σᵢ Xᵢμᵢ/(Xᵢ + Σ_{j≠i} XⱼΦᵢⱼ)`. -/
theorem muMix_eq_wilke {ι : Type*} [DecidableEq ι] (s : Finset ι) (X μ : ι → ℝ)
    (Φ : ι → ι → ℝ) (hX : ∀ i ∈ s, 0 < X i) (hΦ : ∀ i j, 0 ≤ Φ i j) :
    muMix s X μ Φ = ∑ i ∈ s, X i * μ i / (X i + ∑ j ∈ s.erase i, X j * Φ i j) := by
  unfold muMix
  refine Finset.sum_congr rfl fun i hi => ?_
  have hXi := hX i hi
  have hS : 0 ≤ ∑ j ∈ s.erase i, X j * Φ i j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hX j (Finset.mem_of_mem_erase hj)).le (hΦ i j)
  have h1 : 1 + 1 / X i * ∑ j ∈ s.erase i, X j * Φ i j ≠ 0 := by positivity
  have h2 : X i + ∑ j ∈ s.erase i, X j * Φ i j ≠ 0 := by positivity
  have := hXi.ne'
  field_simp_ring

/-- For a pure gas (`Xᵢ₀ = 1`, all other `Xⱼ = 0`) Wilke's form gives `μ_mix = μᵢ₀`. -/
theorem muMix_pure {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ) (Φ : ι → ι → ℝ)
    {i0 : ι} (hi0 : i0 ∈ s) (X : ι → ℝ) (hX0 : X i0 = 1) (hX : ∀ j, j ≠ i0 → X j = 0) :
    ∑ i ∈ s, X i * μ i / (X i + ∑ j ∈ s.erase i, X j * Φ i j) = μ i0 := by
  rw [Finset.sum_eq_single i0]
  · have h0 : ∑ j ∈ s.erase i0, X j * Φ i0 j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hX j (Finset.ne_of_mem_erase hj), zero_mul]
    rw [h0, hX0]
    ring
  · intro b _ hb
    rw [hX b hb, zero_mul, zero_div]
  · intro h
    exact absurd hi0 h

/-! ### Hard-sphere collision integrals (Eq. (4.2.2), Problem 4.2) -/

/-- Problem 4.2(a): for a hard-sphere collision with impact parameter `b ≤ σ`, the apse angle
satisfies `sin θ_m = b/σ` and the deflection is `χ = π − 2θ_m = 2 arccos(b/σ)`. -/
theorem hardSphere_deflection {b σ θm : ℝ} (hθ0 : 0 ≤ θm) (hθ1 : θm ≤ Real.pi / 2)
    (hsin : Real.sin θm = b / σ) :
    Real.pi - 2 * θm = 2 * Real.arccos (b / σ) := by
  have hpi := Real.pi_pos
  rw [← hsin, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_sin (by linarith) hθ1]
  ring

/-- Problem 4.2(b): `cos χ = cos(2 arccos(b/σ)) = 2(b/σ)² − 1` for `0 ≤ b ≤ σ`. -/
theorem hardSphere_cos_deflection {b σ : ℝ} (hσ : 0 < σ) (hb0 : 0 ≤ b) (hb : b ≤ σ) :
    Real.cos (2 * Real.arccos (b / σ)) = 2 * (b / σ) ^ 2 - 1 := by
  have h1 : 0 ≤ b / σ := div_nonneg hb0 hσ.le
  have h2 : b / σ ≤ 1 := (div_le_one hσ).mpr hb
  rw [Real.cos_two_mul, Real.cos_arccos (by linarith) h2]

/-- Problem 4.2(b): with `cos χ = 2b²/σ² − 1` for `b ≤ σ` (and `χ = 0` beyond),
`Q⁽ᵏ⁾ = ∫₀^σ (1 − cosᵏχ) b db = (σ²/2)(1 − (1 + (−1)ᵏ)/(2(1 + k)))`. -/
theorem hardSphere_Q (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ b in (0 : ℝ)..σ, (1 - (2 * b ^ 2 / σ ^ 2 - 1) ^ k) * b =
      σ ^ 2 / 2 * (1 - (1 + (-1) ^ k) / (2 * (1 + k))) := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) σ, HasDerivAt
      (fun b : ℝ => b ^ 2 / 2 - σ ^ 2 / 4 * (2 * b ^ 2 / σ ^ 2 - 1) ^ (k + 1) / (k + 1))
      ((1 - (2 * x ^ 2 / σ ^ 2 - 1) ^ k) * x) x := by
    intro x _
    have hb2 : HasDerivAt (fun b : ℝ => b ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hu : HasDerivAt (fun b : ℝ => 2 * b ^ 2 / σ ^ 2 - 1) (2 * (2 * x) / σ ^ 2) x :=
      ((hb2.const_mul 2).div_const (σ ^ 2)).sub_const 1
    have hF := (hb2.div_const 2).sub (((hu.pow (k + 1)).const_mul (σ ^ 2 / 4)).div_const
      ((k : ℝ) + 1))
    refine hF.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    generalize 2 * x ^ 2 / σ ^ 2 - 1 = u
    field_simp_ring
  have hint : IntervalIntegrable (fun b : ℝ => (1 - (2 * b ^ 2 / σ ^ 2 - 1) ^ k) * b)
      MeasureTheory.volume 0 σ := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have e1 : 2 * σ ^ 2 / σ ^ 2 - 1 = (1 : ℝ) := by
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hσ0)]
    norm_num
  have e0 : 2 * (0 : ℝ) ^ 2 / σ ^ 2 - 1 = -1 := by norm_num
  have hm1 : ((-1 : ℝ)) ^ (k + 1) = -(-1) ^ k := by
    rw [pow_succ]
    ring
  rw [e1, e0, one_pow, hm1]
  field_simp_ring

/-- Problem 4.2(c): the speed moments of Eq. (4.2.2),
`∫₀^∞ e^{−ĝ²} ĝ^{2ℓ+3} dĝ = (ℓ + 1)!/2`, so that for hard spheres
`Ω⁽ᵏ'ℓ⁾ = (2πk°T/m)^{1/2} ((ℓ + 1)!/2) Q⁽ᵏ⁾`. -/
theorem gaussian_moment (l : ℕ) :
    ∫ g in Set.Ioi (0 : ℝ), g ^ ((2 * l + 3 : ℕ) : ℝ) * Real.exp (-g ^ (2 : ℝ))
      = (Nat.factorial (l + 1) : ℝ) / 2 := by
  have hq : -1 < ((2 * l + 3 : ℕ) : ℝ) := by
    have h : (0 : ℝ) ≤ ((2 * l + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hq]
  have e : (((2 * l + 3 : ℕ) : ℝ) + 1) / 2 = ((l + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [e, Real.Gamma_nat_eq_factorial]
  ring

end Transport
end LawCP
