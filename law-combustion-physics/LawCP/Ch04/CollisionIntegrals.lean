import LawCP.Ch04.Transport

/-!
# Fluxes, collision potentials, and the Chapman–Enskog coefficients (Law, Sections 4.1–4.2)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file complements `LawCP.Ch04.Transport` with the property flux across a plane of
Section 4.1, the intermolecular potentials and combining rules of Section 4.2.2, the fits of the
collision integrals, the Chapman–Enskog viscosity and binary diffusion coefficient of
Section 4.2.3 with their constants in practical units, and the mixture rules for the thermal
conductivity and for the diffusivity of a dilute species.

## Main results

* `planar_flux`, `flux_slope_limit` — the property flux, Eqs. (4.1.1)–(4.1.2), with and without
  the linear approximation.
* `hardSpherePotential`, `ljPotential`, `lj_properties`, `stockmayer` — the potentials,
  Eqs. (4.2.3)–(4.2.7), and the meaning of `σ` and `ε`.
* `sigmaComb`, `epsComb`, `xiPolar`, `polar_nonpolar_limit` — the combining rules,
  Eqs. (4.2.8)–(4.2.10), with the square of the reduced dipole moment in `ξ` (the book prints
  `d*_p`; see the corrigendum in the README).
* `omega11`, `omega22`, `omega11_strictAnti`, `omega22_strictAnti` — the fits of the collision
  integrals, Eqs. (4.2.11)–(4.2.12), which decrease strictly with `T*`.
* `viscosityCE`, `viscosity_practical`, `viscosity_constant_bounds` — the Chapman–Enskog
  viscosity, its form in practical units, and bounds on its constant, Eqs. (4.2.13)–(4.2.14).
* `diffusionCE`, `diffusion_practical`, `diffusion_constant_bounds` — the binary diffusion
  coefficient, its form in practical units, and bounds on its constant, Eqs. (4.2.21)–(4.2.22).
* `lambdaMix`, `lambdaMix_eq`, `lambdaMix_pure` — the mixture conductivity, Eq. (4.2.24).
* `diluteDiffusivity`, `diluteDiffusivity_uniform` — the dilute-species diffusivity,
  Eq. (4.2.26).
-/

open Real Filter Topology Set

noncomputable section

namespace LawCP
namespace Transport

/-! ### Section 4.1 -/

/-- Eqs. (4.1.1)–(4.1.2): with the linear profiles `Γ(±) = Γ₀ ± ℓ(dΓ/dz)₀` (4.1.1), the net flux
across plane 0 is `F = −V[Γ(+) − Γ(−)] = −2Vℓ(dΓ/dz)₀` (4.1.2). -/
theorem planar_flux {Γ0 Γp Γm l G V : ℝ} (hp : Γp = Γ0 + l * G) (hm : Γm = Γ0 - l * G) :
    -V * (Γp - Γm) = -2 * V * l * G := by
  rw [hp, hm]
  ring

/-- Eqs. (4.1.1)–(4.1.2) without the linear approximation: for a differentiable profile `Γ`, the
flux per unit spacing, `−V[Γ(z + ℓ) − Γ(z − ℓ)]/ℓ`, tends to `−2V Γ′(z)` as `ℓ → 0`. -/
theorem flux_slope_limit {Γ : ℝ → ℝ} {Γ' z V : ℝ} (hΓ : HasDerivAt Γ Γ' z) :
    Tendsto (fun l => -V * (Γ (z + l) - Γ (z - l)) / l) (𝓝[≠] 0) (𝓝 (-2 * V * Γ')) := by
  have hz1 : HasDerivAt Γ Γ' (z + 0) := by rwa [add_zero]
  have hz2 : HasDerivAt Γ Γ' (z - 0) := by rwa [sub_zero]
  have hp := hz1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add z)
  have hm := hz2.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub z)
  have hd : HasDerivAt (fun l => Γ (z + l) - Γ (z - l)) (2 * Γ') 0 :=
    (hp.sub hm).congr_deriv (by ring)
  rw [show -2 * V * Γ' = -V * (2 * Γ') by ring]
  refine (hd.tendsto_slope_zero.const_mul (-V)).congr' (Eventually.of_forall fun t => ?_)
  simp only [zero_add, add_zero, sub_zero, sub_self, smul_eq_mul]
  ring

/-! ### Collision potentials, Section 4.2.2 -/

/-- Eq. (4.2.3): the hard-sphere potential, infinite inside the diameter `σ` and zero outside. -/
def hardSpherePotential (σ r : ℝ) : EReal := if r < σ then ⊤ else 0

theorem hardSpherePotential_outside {σ r : ℝ} (h : σ ≤ r) : hardSpherePotential σ r = 0 := by
  simp [hardSpherePotential, not_lt.mpr h]

theorem hardSpherePotential_inside {σ r : ℝ} (h : r < σ) : hardSpherePotential σ r = ⊤ := by
  simp [hardSpherePotential, h]

/-- Eq. (4.2.4): the Lennard–Jones 6–12 potential `φ(r) = 4ε[(σ/r)¹² − (σ/r)⁶]`. -/
def ljPotential (ε σ r : ℝ) : ℝ := 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Eq. (4.2.4): `σ` is where the potential changes sign, and `ε` is the depth of its well:
`φ ≥ −ε` everywhere, with equality where `(σ/r)⁶ = 1/2`, that is, at `r = 2^{1/6}σ`. -/
theorem lj_properties {ε σ r : ℝ} (hε : 0 ≤ ε) :
    ljPotential ε σ σ = 0 ∧ -ε ≤ ljPotential ε σ r ∧
      ((σ / r) ^ 6 = 1 / 2 → ljPotential ε σ r = -ε) := by
  have h12 : (σ / r) ^ 12 = ((σ / r) ^ 6) ^ 2 := by ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold ljPotential
    rcases eq_or_ne σ 0 with h | h
    · simp [h]
    · rw [div_self h]
      ring
  · unfold ljPotential
    rw [h12]
    nlinarith [mul_nonneg hε (sq_nonneg (2 * (σ / r) ^ 6 - 1))]
  · unfold ljPotential
    rw [h12, h]
    ring

/-- Eq. (4.2.5): the reduced collision integral `Ω* = Ω/Ω_{hard sphere}`, equal to one for hard
spheres. -/
def reducedIntegral (Ω Ωhs : ℝ) : ℝ := Ω / Ωhs

/-- Eq. (4.2.5): the reduced temperature `T* = k°T/ε`. -/
def reducedTemperature (kB T ε : ℝ) : ℝ := kB * T / ε

theorem reducedIntegral_hardSphere {Ω : ℝ} (h : Ω ≠ 0) : reducedIntegral Ω Ω = 1 :=
  div_self h

/-- Eq. (4.2.6): the Stockmayer potential `φ = 4ε[(σ/r)¹² − (σ/r)⁶] − (dᵢdⱼ/r³)ζ` for polar
molecules, `ζ` being the orientation factor. -/
def stockmayer (ε σ di dj ζ r : ℝ) : ℝ := ljPotential ε σ r - di * dj / r ^ 3 * ζ

/-- Eq. (4.2.7): the polarity parameter `δ* = (d*)²/2 = d²/(2εσ³)`; Eq. (4.2.9) uses it with the
polar molecule's `d_p`, `ε_p`, `σ_p`. -/
def deltaStar (d ε σ : ℝ) : ℝ := d ^ 2 / (ε * σ ^ 3) / 2

/-- Eqs. (4.2.6)–(4.2.7): without dipole moments the Stockmayer potential is the Lennard–Jones
potential and `δ* = 0`, the nonpolar case. -/
theorem stockmayer_nonpolar (ε σ dj ζ r : ℝ) :
    stockmayer ε σ 0 dj ζ r = ljPotential ε σ r ∧ deltaStar 0 ε σ = 0 := by
  constructor
  · simp [stockmayer]
  · simp [deltaStar]

/-- Eq. (4.2.8): the combining rule `σᵢⱼ = (σᵢ + σⱼ)/2`. -/
def sigmaComb (σi σj : ℝ) : ℝ := (σi + σj) / 2

/-- Eq. (4.2.8): the combining rules `εᵢⱼ = (εᵢεⱼ)^{1/2}` and `dᵢⱼ = (dᵢdⱼ)^{1/2}`. -/
def epsComb (εi εj : ℝ) : ℝ := Real.sqrt (εi * εj)

/-- Eq. (4.2.8): for like molecules the combining rules return the molecule's own constants. -/
theorem comb_self {σ ε : ℝ} (hε : 0 ≤ ε) : sigmaComb σ σ = σ ∧ epsComb ε ε = ε := by
  refine ⟨?_, ?_⟩
  · unfold sigmaComb
    ring
  · unfold epsComb
    exact Real.sqrt_mul_self hε

/-- Eq. (4.2.10), corrected: `ξ = 1 + (1/4)α*_n d*_p² (ε_p/ε_n)^{1/2}` with
`α*_n = α_n/σ_n³` and `d*_p² = d_p²/(ε_pσ_p³)`; the book prints `d*_p` (see the corrigendum in the
README). -/
def xiPolar (αn σn dp εp σp εn : ℝ) : ℝ :=
  1 + 1 / 4 * (αn / σn ^ 3) * (dp ^ 2 / (εp * σp ^ 3)) * Real.sqrt (εp / εn)

/-- Eq. (4.2.9): `σ_{n,p} = (σ_n + σ_p)ξ^{−1/6}/2`. -/
def sigmaPolar (σn σp ξ : ℝ) : ℝ := (σn + σp) / 2 * ξ ^ (-(1 / 6 : ℝ))

/-- Eq. (4.2.9): `ε_{n,p} = (ε_nε_p)^{1/2}ξ²`. -/
def epsPolar (εn εp ξ : ℝ) : ℝ := Real.sqrt (εn * εp) * ξ ^ 2

/-- Eqs. (4.2.8)–(4.2.10): when the polar molecule has no dipole moment, `ξ = 1` and the
polar–nonpolar rules (4.2.9) reduce to (4.2.8). -/
theorem polar_nonpolar_limit (αn σn εp σp εn : ℝ) :
    xiPolar αn σn 0 εp σp εn = 1 ∧ sigmaPolar σn σp 1 = sigmaComb σn σp ∧
      epsPolar εn εp 1 = epsComb εn εp := by
  refine ⟨?_, ?_, ?_⟩
  · simp [xiPolar]
  · simp [sigmaPolar, sigmaComb]
  · simp [epsPolar, epsComb]

/-! ### The fits (4.2.11)–(4.2.12) -/

/-- Eq. (4.2.11): Monchick and Mason's fit
`Ω^(1,1)* = 1.069T*^{−0.1580} + 0.3445e^{−0.6537T*} + 1.556e^{−2.099T*} + 1.976e^{−6.488T*}`. -/
def omega11 (T : ℝ) : ℝ :=
  1069 / 1000 * T ^ (-(1580 / 10000 : ℝ)) + 3445 / 10000 * exp (-(6537 / 10000) * T)
    + 1556 / 1000 * exp (-(2099 / 1000) * T) + 1976 / 1000 * exp (-(6488 / 1000) * T)

/-- Eq. (4.2.12): `Ω^(2,2)* = 1.155T*^{−0.1462} + 0.3945e^{−0.6672T*} + 2.05e^{−2.168T*}`. -/
def omega22 (T : ℝ) : ℝ :=
  1155 / 1000 * T ^ (-(1462 / 10000 : ℝ)) + 3945 / 10000 * exp (-(6672 / 10000) * T)
    + 205 / 100 * exp (-(2168 / 1000) * T)

/-- `x^{−p}` decreases strictly for `p > 0`. -/
theorem rpow_neg_lt {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : 0 < p) :
    y ^ (-p) < x ^ (-p) := by
  rw [Real.rpow_neg (hx.trans hxy).le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_lt_rpow hx.le hxy hp)

/-- Eq. (4.2.11): the fit decreases strictly with `T*`, as the tabulated `Ω^(1,1)*` do. -/
theorem omega11_strictAnti : StrictAntiOn omega11 (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : (0 : ℝ) < x := hx
  have h1 := rpow_neg_lt hx' hxy (show (0 : ℝ) < 1580 / 10000 by norm_num)
  have e1 : exp (-(6537 / 10000) * y) < exp (-(6537 / 10000) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  have e2 : exp (-(2099 / 1000) * y) < exp (-(2099 / 1000) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  have e3 : exp (-(6488 / 1000) * y) < exp (-(6488 / 1000) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  unfold omega11
  linarith

/-- Eq. (4.2.12): the fit decreases strictly with `T*`. -/
theorem omega22_strictAnti : StrictAntiOn omega22 (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : (0 : ℝ) < x := hx
  have h1 := rpow_neg_lt hx' hxy (show (0 : ℝ) < 1462 / 10000 by norm_num)
  have e1 : exp (-(6672 / 10000) * y) < exp (-(6672 / 10000) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  have e2 : exp (-(2168 / 1000) * y) < exp (-(2168 / 1000) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  unfold omega22
  linarith

/-! ### Chapman–Enskog coefficients, Section 4.2.3 -/

/-- Eq. (4.2.13): the viscosity `μ = (5/16)(πmk°T)^{1/2}/(πσ²Ω^(2,2)*)`. -/
def viscosityCE (m kB T σ Ω : ℝ) : ℝ := 5 / 16 * Real.sqrt (π * m * kB * T) / (π * σ ^ 2 * Ω)

/-- Eq. (4.2.14): in practical units, with the molecular mass `m = W·10⁻³/N_A` [kg] (`W` in
[g/mol]) and `σ = σ_Å·10⁻¹⁰` [m], `μ = C (WT)^{1/2}/(σ_Å²Ω)` [kg/(m s)] with
`C = (5/16)·10²⁰(10⁻³k°/(πN_A))^{1/2}`. -/
theorem viscosity_practical {W T σA Ω kB NA : ℝ} (hW : 0 ≤ W) (hkB : 0 ≤ kB)
    (hNA : 0 < NA) (hσ : σA ≠ 0) (hΩ : Ω ≠ 0) :
    viscosityCE (W / 1000 / NA) kB T (σA / 10 ^ 10) Ω
      = 5 / 16 * 10 ^ 20 * Real.sqrt (kB / 1000 / (π * NA)) * Real.sqrt (W * T) / (σA ^ 2 * Ω) := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ kB / 1000 / (π * NA) :=
    div_nonneg (div_nonneg hkB (by norm_num)) (mul_pos hpi hNA).le
  have e : π * (W / 1000 / NA) * kB * T = π ^ 2 * (kB / 1000 / (π * NA)) * (W * T) := by
    have := hNA.ne'
    have := hpi.ne'
    field_simp
    ring
  unfold viscosityCE
  rw [e, Real.sqrt_mul (mul_nonneg (sq_nonneg π) hA) (W * T),
    Real.sqrt_mul (sq_nonneg π) (kB / 1000 / (π * NA)), Real.sqrt_sq hpi.le]
  have := hpi.ne'
  field_simp
  ring

/-- Eq. (4.2.14): with `k° = 1.380649 × 10⁻²³` [J/K] and `N_A = 6.02214076 × 10²³` [mol⁻¹],
`2.6690 × 10⁻⁶ < C < 2.6700 × 10⁻⁶` (`C ≈ 2.6696 × 10⁻⁶`), consistent with the book's
`2.6693 × 10⁻⁶`. -/
theorem viscosity_constant_bounds :
    26690 / 10 ^ 10 < 5 / 16 * 10 ^ 20 * Real.sqrt (1380649 / (π * (602214076 * 10 ^ 47))) ∧
      5 / 16 * 10 ^ 20 * Real.sqrt (1380649 / (π * (602214076 * 10 ^ 47))) < 26700 / 10 ^ 10 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hs1 : (85408 : ℝ) / 10 ^ 30 < Real.sqrt (1380649 / (π * (602214076 * 10 ^ 47))) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith
  have hs2 : Real.sqrt (1380649 / (π * (602214076 * 10 ^ 47))) < 85440 / 10 ^ 30 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith
  constructor <;> nlinarith

/-- Eq. (4.2.21): the binary diffusion coefficient
`Dᵢⱼ = (3/16)(2π(k°T)³/mᵢⱼ)^{1/2}/(pπσᵢⱼ²Ω^(1,1)*)`. -/
def diffusionCE (mij kB T p σ Ω : ℝ) : ℝ :=
  3 / 16 * Real.sqrt (2 * π * (kB * T) ^ 3 / mij) / (p * π * σ ^ 2 * Ω)

/-- Eq. (4.2.22): in practical units, with the reduced mass `mᵢⱼ = (WᵢWⱼ/(Wᵢ + Wⱼ))·10⁻³/N_A`,
`p = 101325 p_atm` [Pa], and `σ = σ_Å·10⁻¹⁰` [m],
`Dᵢⱼ = C_D (T³(Wᵢ + Wⱼ)/(WᵢWⱼ))^{1/2}/(p_atm σ_Å² Ω)` [m²/s] with
`C_D = (3/16)(10²⁰/101325)(2·10³k°³N_A/π)^{1/2}`. -/
theorem diffusion_practical {Wi Wj T p σA Ω kB NA : ℝ} (hWi : 0 < Wi) (hWj : 0 < Wj)
    (hT : 0 ≤ T) (hkB : 0 ≤ kB) (hNA : 0 < NA) (hp : p ≠ 0) (hσ : σA ≠ 0) (hΩ : Ω ≠ 0) :
    diffusionCE (Wi * Wj / (Wi + Wj) / 1000 / NA) kB T (101325 * p) (σA / 10 ^ 10) Ω
      = 3 / 16 * (10 ^ 20 / 101325) * Real.sqrt (2000 * kB ^ 3 * NA / π)
        * Real.sqrt (T ^ 3 * (Wi + Wj) / (Wi * Wj)) / (p * σA ^ 2 * Ω) := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ 2000 * kB ^ 3 * NA / π :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hkB 3)) hNA.le) hpi.le
  have hB : 0 ≤ T ^ 3 * (Wi + Wj) / (Wi * Wj) :=
    div_nonneg (mul_nonneg (pow_nonneg hT 3) (by linarith)) (mul_pos hWi hWj).le
  have e : 2 * π * (kB * T) ^ 3 / (Wi * Wj / (Wi + Wj) / 1000 / NA)
      = π ^ 2 * (2000 * kB ^ 3 * NA / π) * (T ^ 3 * (Wi + Wj) / (Wi * Wj)) := by
    have := hNA.ne'
    have := hpi.ne'
    have := hWi.ne'
    have := hWj.ne'
    have : Wi + Wj ≠ 0 := (by linarith : (0 : ℝ) < Wi + Wj).ne'
    field_simp
    ring
  unfold diffusionCE
  rw [e, Real.sqrt_mul (mul_nonneg (sq_nonneg π) hA), Real.sqrt_mul (sq_nonneg π),
    Real.sqrt_sq hpi.le]
  have := hpi.ne'
  field_simp
  ring

/-- Eq. (4.2.22): with the same constants, `1.8580 × 10⁻⁷ < C_D < 1.8590 × 10⁻⁷`
(`C_D ≈ 1.8588 × 10⁻⁷`), consistent with the book's `1.8583 × 10⁻⁷`; here
`2·10³k°³N_A = 2·1380649³·602214076·10⁻⁶⁹`. -/
theorem diffusion_constant_bounds :
    18580 / 10 ^ 11 < 3 / 16 * (10 ^ 20 / 101325)
        * Real.sqrt (3169791862018228058876088248 / 10 ^ 69 / π) ∧
      3 / 16 * (10 ^ 20 / 101325) * Real.sqrt (3169791862018228058876088248 / 10 ^ 69 / π)
        < 18590 / 10 ^ 11 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hs1 : (1255079 : ℝ) / 1250000000000000000000000000
      < Real.sqrt (3169791862018228058876088248 / 10 ^ 69 / π) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpi]
    nlinarith
  have hs2 : Real.sqrt (3169791862018228058876088248 / 10 ^ 69 / π)
      < 2511509 / 2500000000000000000000000000 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hpi]
    nlinarith
  constructor <;> nlinarith

/-! ### Mixture rules -/

/-- Eq. (4.2.24): the mixture conductivity `λ_mix = Σᵢ λᵢ/(1 + (1.065/Xᵢ)Σ_{j≠i} XⱼΦᵢⱼ)`. -/
def lambdaMix {ι : Type*} [DecidableEq ι] (s : Finset ι) (X lam : ι → ℝ) (Φ : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, lam i / (1 + 1065 / 1000 / X i * ∑ j ∈ s.erase i, X j * Φ i j)

/-- Eq. (4.2.24) for positive mole fractions and `Φ ≥ 0`:
`λ_mix = Σᵢ Xᵢλᵢ/(Xᵢ + 1.065 Σ_{j≠i} XⱼΦᵢⱼ)`. -/
theorem lambdaMix_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (X lam : ι → ℝ)
    (Φ : ι → ι → ℝ) (hX : ∀ i ∈ s, 0 < X i) (hΦ : ∀ i j, 0 ≤ Φ i j) :
    lambdaMix s X lam Φ
      = ∑ i ∈ s, X i * lam i / (X i + 1065 / 1000 * ∑ j ∈ s.erase i, X j * Φ i j) := by
  unfold lambdaMix
  refine Finset.sum_congr rfl fun i hi => ?_
  have hXi := hX i hi
  have hS : 0 ≤ ∑ j ∈ s.erase i, X j * Φ i j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hX j (Finset.mem_of_mem_erase hj)).le (hΦ i j)
  have h1 : 1 + 1065 / 1000 / X i * ∑ j ∈ s.erase i, X j * Φ i j ≠ 0 := by positivity
  have h2 : X i + 1065 / 1000 * ∑ j ∈ s.erase i, X j * Φ i j ≠ 0 := by positivity
  have := hXi.ne'
  field_simp_ring

/-- Eq. (4.2.24): for a pure gas (`Xᵢ₀ = 1`, all other `Xⱼ = 0`), `λ_mix = λᵢ₀`. -/
theorem lambdaMix_pure {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (Φ : ι → ι → ℝ) {i0 : ι} (hi0 : i0 ∈ s) (X : ι → ℝ) (hX0 : X i0 = 1)
    (hX : ∀ j, j ≠ i0 → X j = 0) :
    ∑ i ∈ s, X i * lam i / (X i + 1065 / 1000 * ∑ j ∈ s.erase i, X j * Φ i j) = lam i0 := by
  rw [Finset.sum_eq_single i0]
  · have h0 : ∑ j ∈ s.erase i0, X j * Φ i0 j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hX j (Finset.ne_of_mem_erase hj), zero_mul]
    rw [h0, hX0]
    ring
  · intro b _ hb
    rw [hX b hb, zero_mul, zero_div]
  · intro h
    exact absurd hi0 h

/-- Eq. (4.2.26): the diffusivity of a dilute species `i` in a mixture,
`Dᵢ = (1 − Yᵢ)/Σ_{j≠i}(Xⱼ/Dᵢⱼ)`. -/
def diluteDiffusivity {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (Y X : ι → ℝ)
    (D : ι → ι → ℝ) : ℝ :=
  (1 - Y i) / ∑ j ∈ s.erase i, X j / D i j

/-- Eq. (4.2.26): if every binary coefficient `Dᵢⱼ` equals `D` and the mole fractions sum to
one, `Dᵢ = D(1 − Yᵢ)/(1 − Xᵢ)`, which tends to `D` as species `i` becomes dilute. -/
theorem diluteDiffusivity_uniform {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι}
    (hi : i ∈ s) (Y X : ι → ℝ) {D : ℝ} (Dm : ι → ι → ℝ) (hD : ∀ j, Dm i j = D)
    (hsum : ∑ j ∈ s, X j = 1) :
    diluteDiffusivity s i Y X Dm = D * (1 - Y i) / (1 - X i) := by
  unfold diluteDiffusivity
  have h1 : ∑ j ∈ s.erase i, X j / Dm i j = (1 - X i) / D := by
    simp only [hD]
    rw [← Finset.sum_div, Finset.sum_erase_eq_sub hi, hsum]
  rw [h1, div_div_eq_mul_div]
  ring

end Transport
end LawCP
