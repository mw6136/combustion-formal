import PopeTF.Ch06.Spectra
import PopeTF.Ch03.Moments

/-!
# Kolmogorov scales, structure functions and model-spectrum relations (Pope, Chapter 6)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The Kolmogorov scales, the isotropic form of the second-order structure function and its
relation to the two-point correlation, the structure functions in the dissipation range, and
relations for the model spectrum and the lengthscales.

## Main results

* `kolmogorov_scales` — the Kolmogorov scales and `ε = ν(u_η/η)² = ν/τ_η²`, Eqs. (6.1)–(6.4).
* `isoTensor`, `isoTensor_e1` — the isotropic form of the second-order structure function and
  its components for `r` along `e₁`, Eqs. (6.25)–(6.26), (6.32)–(6.35).
* `structure_from_correlation` — `Dᵢⱼ(r) = 2Rᵢⱼ(0) − Rᵢⱼ(r) − Rⱼᵢ(r)`, Eq. (6.36).
* `dissipation_range_structure` — `D_LL = r²ε/(15ν)` and `D_NN = 2D_LL` in the dissipation
  range, Eqs. (6.39)–(6.40).
* `model_constant_cL` — `c_L ≈ (1.262C)³ ≈ 6.783` for `C = 1.5`, Eq. (6.252).
* `gamma_integral_fη` — `∫₀^∞ x^{1/3}e^{−β₀x} dx = β₀^{−4/3}Γ(4/3)`, Eq. (6.257) (in Mathlib's
  form of the Gamma-function integral).
* `lengthscale_relations`, `reT_coefficient` — `ε`, `Re_L` and `Re_T = u′L₁₁/ν` in terms of
  `k`, `L`, `L₁₁` and `R_λ`, with `Re_T ≈ 0.053R_λ²` for `L₁₁/L = 0.43`, Eqs. (6.264)–(6.266).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory

/-- Positive numbers with equal squares are equal. -/
theorem eq_of_sq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h1 | h1
  · linarith
  · linarith

/-- Positive numbers with equal fourth powers are equal. -/
theorem eq_of_pow4_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 4 = b ^ 4) : a = b := by
  have h2 : (a ^ 2) ^ 2 = (b ^ 2) ^ 2 := by linear_combination h
  exact eq_of_sq_eq ha hb (eq_of_sq_eq (by positivity) (by positivity) h2)

/-- Eqs. (6.1)–(6.4): the Kolmogorov scales `η = (ν³/ε)^{1/4}`, `u_η = (εν)^{1/4}` and
`τ_η = (ν/ε)^{1/2}` (characterized by `η⁴ = ν³/ε`, `u_η⁴ = εν`, `τ_η² = ν/ε`) satisfy
`ηu_η/ν = 1` (the Kolmogorov-scale Reynolds number is one), `ε = ν(u_η/η)² = ν/τ_η²` (6.4),
and `u_η = η/τ_η`. -/
theorem kolmogorov_scales (ν ε η uη τη : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hη : 0 < η)
    (hu : 0 < uη) (hτ : 0 < τη) (h1 : η ^ 4 = ν ^ 3 / ε) (h2 : uη ^ 4 = ε * ν)
    (h3 : τη ^ 2 = ν / ε) :
    η * uη / ν = 1 ∧ ε = ν * (uη / η) ^ 2 ∧ ε = ν / τη ^ 2 ∧ uη = η / τη := by
  have hν' := hν.ne'
  have hε' := hε.ne'
  have hη' := hη.ne'
  have hτ' := hτ.ne'
  have hx : η * uη = ν := by
    have h4 : (η * uη) ^ 4 = ν ^ 4 := by
      rw [mul_pow, h1, h2]
      field_ring
    exact eq_of_pow4_eq (mul_pos hη hu) hν h4
  have hu' : uη = ν / η := by
    rw [eq_div_iff hη']
    linarith
  have hτη : τη = η ^ 2 / ν := by
    have h5 : τη ^ 2 = (η ^ 2 / ν) ^ 2 := by
      have e4 : (η ^ 2) ^ 2 = η ^ 4 := by ring
      rw [h3, div_pow, e4, h1]
      field_ring
    exact eq_of_sq_eq hτ (by positivity) h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx, div_self hν']
  · rw [hu']
    have e : ν * (ν / η / η) ^ 2 = ν ^ 3 / η ^ 4 := by field_ring
    rw [e, h1]
    field_ring
  · rw [h3]
    field_ring
  · rw [hu', hτη]
    field_ring

/-- The isotropic form of a second-order tensor function of the separation `r`,
`Dᵢⱼ = D_NN δᵢⱼ + (D_LL − D_NN) rᵢrⱼ/r²`, Eq. (6.25) (and Eq. (6.32) in the inertial subrange). -/
def isoTensor (DNN DLL : ℝ) (r : Vec) (i j : Fin 3) : ℝ :=
  DNN * kd i j + (DLL - DNN) * r i * r j / nsq r

/-- Eqs. (6.26) and (6.33)–(6.35): for `r` along `e₁` (`r₂ = r₃ = 0`) the isotropic structure
function has `D₁₁ = D_LL`, `D₂₂ = D₃₃ = D_NN` and zero off-diagonal components. -/
theorem isoTensor_e1 (DNN DLL : ℝ) (r : Vec) (h0 : r 0 ≠ 0) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    isoTensor DNN DLL r 0 0 = DLL ∧ isoTensor DNN DLL r 1 1 = DNN ∧
      isoTensor DNN DLL r 2 2 = DNN ∧ isoTensor DNN DLL r 0 1 = 0 ∧
      isoTensor DNN DLL r 0 2 = 0 ∧ isoTensor DNN DLL r 1 2 = 0 := by
  have hn : nsq r = r 0 ^ 2 := by
    rw [nsq, dot_expand, h1, h2]
    ring
  simp only [isoTensor, hn, h1, h2, kd_0_0, kd_1_1, kd_2_2, kd_0_1, kd_0_2, kd_1_2]
  refine ⟨by field_ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Eq. (6.36): for a statistically homogeneous field, the structure function
`Dᵢⱼ(r) = ⟨(uᵢ(x + r) − uᵢ(x))(uⱼ(x + r) − uⱼ(x))⟩` equals `2Rᵢⱼ(0) − Rᵢⱼ(r) − Rⱼᵢ(r)`, where
`Rᵢⱼ(r) = ⟨uᵢ(x)uⱼ(x + r)⟩` (here `a = u(x + r)`, `b = u(x)`, with the homogeneity relations
`⟨aᵢaⱼ⟩ = ⟨bᵢbⱼ⟩ = Rᵢⱼ(0)` written as hypotheses). -/
theorem structure_from_correlation {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ch03.Expectation R) (ai aj bi bj : R) (R0 Rr Rr' : ℝ)
    (haa : P.E (ai * aj) = R0) (hbb : P.E (bi * bj) = R0) (hba : P.E (bi * aj) = Rr)
    (hab : P.E (ai * bj) = Rr') :
    P.E ((ai - bi) * (aj - bj)) = 2 * R0 - Rr - Rr' := by
  have e : (ai - bi) * (aj - bj) = ai * aj - ai * bj - bi * aj + bi * bj := by ring
  rw [e, map_add, map_sub, map_sub, haa, hab, hba, hbb]
  ring

/-- Eqs. (6.39)–(6.40): in the dissipation range, `D_LL ≈ ⟨(∂u₁/∂x₁)²⟩r²` and
`D_NN ≈ ⟨(∂u₂/∂x₁)²⟩r²`; with the isotropic relations `⟨(∂u₂/∂x₁)²⟩ = 2⟨(∂u₁/∂x₁)²⟩` and
`ε = 15ν⟨(∂u₁/∂x₁)²⟩` this gives `D_LL = r²ε/(15ν)` and `D_NN = 2r²ε/(15ν) = 2D_LL`. -/
theorem dissipation_range_structure (ν ε r g11 g21 : ℝ) (hν : ν ≠ 0)
    (hiso : g21 = 2 * g11) (heps : ε = 15 * ν * g11) :
    g11 * r ^ 2 = r ^ 2 * ε / (15 * ν) ∧ g21 * r ^ 2 = 2 * r ^ 2 * ε / (15 * ν) ∧
      g21 * r ^ 2 = 2 * (g11 * r ^ 2) := by
  subst hiso heps
  refine ⟨by field_ring, by field_ring, by ring⟩

/-- Eq. (6.252): for `C = 1.5` the high-Reynolds-number value of the model constant is
`c_L ≈ (1.262C)³ ≈ 6.783`. -/
theorem model_constant_cL : 6.78 < (1.262 * 1.5 : ℝ) ^ 3 ∧ (1.262 * 1.5 : ℝ) ^ 3 < 6.79 := by
  constructor <;> norm_num

/-- Eq. (6.257) in Mathlib's form: `∫₀^∞ x^{a−1}e^{−βx} dx = (1/β)^a Γ(a)`; with `a = 4/3` this is
`∫₀^∞ x^{1/3}e^{−β₀x} dx = β₀^{−4/3}Γ(4/3)`. -/
theorem gamma_integral_fη (β : ℝ) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ ((4 : ℝ) / 3 - 1) * exp (-(β * x))
      = (1 / β) ^ ((4 : ℝ) / 3) * Gamma (4 / 3) :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hβ

/-- Eqs. (6.264)–(6.266): with `k = q²`, `L = k^{3/2}/ε` and `L₁₁ = λL`, one has
`ε = (k^{3/2}/L₁₁)(L₁₁/L)` (6.264), `Re_L = k^{1/2}L/ν = k²/(εν)` (6.265), and with
`R_λ² = (20/3)Re_L` (Eq. (6.64)) also `Re_L = (3/20)R_λ²`; with `u′ = (2k/3)^{1/2} = √(2/3)q`,
the Reynolds number `Re_T ≡ u′L₁₁/ν` is `√(2/3)(L₁₁/L)Re_L = √(2/3)λ(3/20)R_λ²` (6.266) (see
`reT_coefficient` for the coefficient with `L₁₁/L = 0.43`). -/
theorem lengthscale_relations (q ε ν lam Rl : ℝ) (hq : q ≠ 0) (hε : ε ≠ 0) (hν : ν ≠ 0)
    (hl : lam ≠ 0) (hR : Rl ^ 2 = 20 / 3 * ((q ^ 2) ^ 2 / (ε * ν))) :
    ε = q ^ 3 / (lam * (q ^ 3 / ε)) * (lam * (q ^ 3 / ε) / (q ^ 3 / ε)) ∧
      q * (q ^ 3 / ε) / ν = (q ^ 2) ^ 2 / (ε * ν) ∧
      (q ^ 2) ^ 2 / (ε * ν) = 3 / 20 * Rl ^ 2 ∧
      Real.sqrt (2 / 3) * q * (lam * (q ^ 3 / ε)) / ν
        = Real.sqrt (2 / 3) * (lam * (q ^ 3 / ε) / (q ^ 3 / ε)) * ((q ^ 2) ^ 2 / (ε * ν)) ∧
      Real.sqrt (2 / 3) * (lam * (q ^ 3 / ε) / (q ^ 3 / ε)) * ((q ^ 2) ^ 2 / (ε * ν))
        = Real.sqrt (2 / 3) * lam * (3 / 20) * Rl ^ 2 := by
  have h3 : (q ^ 2) ^ 2 / (ε * ν) = 3 / 20 * Rl ^ 2 := by
    rw [hR]
    ring
  have e : lam * (q ^ 3 / ε) / (q ^ 3 / ε) = lam := by field_ring
  refine ⟨by field_ring, by field_ring, h3, by field_ring, ?_⟩
  rw [e, h3]
  ring

/-- Eq. (6.266): with `L₁₁/L = 0.43` (the high-Reynolds-number value of the model spectrum,
Fig. 6.24), the coefficient in `Re_T = √(2/3)(L₁₁/L)(3/20)R_λ²` is
`0.052 < √(2/3)·0.43·(3/20) < 0.053`, the book's `Re_T ∼ (1/20)R_λ²`. -/
theorem reT_coefficient :
    0.052 < Real.sqrt (2 / 3) * 0.43 * (3 / 20) ∧ Real.sqrt (2 / 3) * 0.43 * (3 / 20) < 0.053 := by
  have h1 : (0.816 : ℝ) < Real.sqrt (2 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt (2 / 3) < 0.817 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

end PopeTF.Ch06
