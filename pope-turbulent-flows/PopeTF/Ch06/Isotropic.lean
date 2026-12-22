import PopeTF.Ch06.Kolmogorov
import PopeTF.Ch03.Supplement

/-!
# Two-point statistics of homogeneous isotropic turbulence (Pope, Sections 6.1–6.3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Kolmogorov-scaled velocity differences and the energy cascade, velocity differences and
structure functions, the consequences of continuity for two-point correlations, isotropic
tensors of the separation, the isotropic two-point correlation, Taylor microscales and
velocity-derivative statistics, triple correlations and the Kármán–Howarth equation at the
origin, the Loitsyanskii integral and the final period of decay, and the isotropic sixth-order
velocity-derivative tensor.

## Main results

* `kolCoord`, `kolVelDiff` — the Kolmogorov-scaled coordinates and velocity differences,
  Eqs. (6.5)–(6.6).
* `CascadeBalance` — the rate of energy transfer equals `ε` throughout the inertial subrange,
  Eq. (6.13).
* `kBand`, `εBand`, `power_dissipation` — the energy and the dissipation in a wavenumber range,
  and the dissipation of a power-law spectrum, Eqs. (6.14)–(6.15), (6.19).
* `velDiff`, `structureFn`, `structureFn_velDiff` — velocity differences and the second-order
  structure function, Eqs. (6.20)–(6.24).
* `HomogTwoPoint`, `div_corr_second`, `div_corr_first`, `div_structure` — consequences of
  continuity for two-point correlations, Eqs. (3.170)–(3.171), (6.27).
* `RadialSetup`, `div_isoRadial`, `isoRadial_solenoidal` — the divergence of an isotropic tensor
  of the separation and the condition `G = F + ½ρF′` for it to be solenoidal,
  Eqs. (6.37)–(6.38), (6.44)–(6.46).
* `isoCorr`, `isoCorr_e1`, `isoCorr_origin` — the isotropic two-point correlation,
  Eqs. (6.41)–(6.45).
* `homogeneous_decay` — `dk/dt = −ε` in homogeneous turbulence without mean velocity gradients,
  Eq. (6.43).
* `oscParabola_eq`, `derivative_variance`, `g_second_deriv` — the osculating parabola, the
  variance `⟨(∂u₁/∂x₂)²⟩ = 2u′²/λ_g²` and `g″ = 2f″ + ½rf‴`, Eqs. (6.54)–(6.55),
  (6.66)–(6.69).
* `tripleCorr`, `kbar`, `kh_origin`, `third_derivative_skewness` — the triple correlations, the
  Kármán–Howarth equation at `r = 0`, and the velocity-derivative skewness,
  Eqs. (6.72)–(6.78), (6.85).
* `structure_LL`, `structure_LLL`, `structure_skewness_inertial` — the longitudinal structure
  functions from the correlations, and the structure-function skewness `S′ = −⅘C₂^{−3/2}` in
  the inertial subrange, Eqs. (6.79)–(6.81), (6.86), (6.89)–(6.90).
* `loitsyanskii`, `finalF`, `finalF_dt`, `finalF_dr`, `finalF_drr`, `final_period` — the
  Loitsyanskii integral and the self-similar correlation `f = exp[−r²/(8νt)]` of the final period
  of decay, Eqs. (6.92)–(6.93).
* `Hiso`, `Hiso_continuity`, `Hiso_contract`, `Hiso_coeffs`, `Hiso_111111`,
  `Hiso_iikkqq` — the isotropic sixth-order velocity-derivative tensor, its coefficients in
  terms of `a₁`, and its contractions, Eqs. (6.94)–(6.99), (6.101).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory FieldCalculus

/-! ### Kolmogorov-scaled velocity differences and the cascade -/

/-- Eq. (6.5): the nondimensional coordinates `y ≡ (x − x₀)/η`. -/
def kolCoord (η : ℝ) (x0 x : Vec) : Vec := η⁻¹ • (x - x0)

/-- Eq. (6.6): the nondimensional velocity difference `w(y) ≡ [U(x, t₀) − U(x₀, t₀)]/u_η` at
`x = x₀ + ηy`. -/
def kolVelDiff (U : Vec → Vec) (η uη : ℝ) (x0 y : Vec) : Vec := uη⁻¹ • (U (x0 + η • y) - U x0)

/-- Eqs. (6.5)–(6.6): the point `x = x₀ + ηy` has scaled coordinate `y`. -/
theorem kolCoord_spec (η : ℝ) (hη : η ≠ 0) (x0 y : Vec) : kolCoord η x0 (x0 + η • y) = y := by
  simp only [kolCoord, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hη, one_smul]

/-- Eq. (6.13): in the inertial subrange the rate of energy transfer `T(ℓ)` is independent of
`ℓ` and equal to the dissipation: `T_EI ≡ T(ℓ_EI) = T(ℓ) = T_DI ≡ T(ℓ_DI) = ε`. -/
def CascadeBalance (T : ℝ → ℝ) (lDI lEI ε : ℝ) : Prop := ∀ l, lDI ≤ l → l ≤ lEI → T l = ε

/-- Eq. (6.13): the transfer rates at the two ends of the inertial subrange are equal. -/
theorem cascade_ends {T : ℝ → ℝ} {lDI lEI ε : ℝ} (h : CascadeBalance T lDI lEI ε)
    (hl : lDI ≤ lEI) : T lEI = ε ∧ T lDI = ε :=
  ⟨h lEI hl le_rfl, h lDI le_rfl hl⟩

/-- Eq. (6.14): the energy `k(κ_a, κ_b) = ∫_{κ_a}^{κ_b} E(κ) dκ` in a wavenumber range. -/
def kBand (E : ℝ → ℝ) (κa κb : ℝ) : ℝ := ∫ κ in κa..κb, E κ

/-- Eq. (6.15): the dissipation `ε(κ_a, κ_b) = ∫_{κ_a}^{κ_b} 2νκ²E(κ) dκ` in a range. -/
def εBand (ν : ℝ) (E : ℝ → ℝ) (κa κb : ℝ) : ℝ := ∫ κ in κa..κb, 2 * ν * κ ^ 2 * E κ

/-- Eq. (6.19): for a power-law spectrum `E = Aκ^{−p}` with `p < 3`, the dissipation in
`(0, κ)` is `∫₀^κ 2νκ′²E dκ′ = 2νAκ^{3−p}/(3 − p)` (written with the integrand `2νAκ^{2−p}`). -/
theorem power_dissipation (ν A p κ : ℝ) (hp : p < 3) :
    ∫ s in (0 : ℝ)..κ, 2 * ν * A * s ^ (2 - p) = 2 * ν * A * κ ^ (3 - p) / (3 - p) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    show 2 - p + 1 = 3 - p by ring, Real.zero_rpow (sub_pos.mpr hp).ne']
  ring

/-! ### Velocity differences and structure functions -/

/-- Eqs. (6.20)–(6.21): the velocity difference `v(y) ≡ U(x⁽⁰⁾ + y) − U(x⁽⁰⁾)` relative to a
reference point. -/
def velDiff (U : Vec → Vec) (x0 y : Vec) : Vec := U (x0 + y) - U x0

/-- Eq. (6.22): differences of `v` are differences of `U`, the reference velocity canceling. -/
theorem velDiff_sub (U : Vec → Vec) (x0 y1 y2 : Vec) :
    velDiff U x0 y1 - velDiff U x0 y2 = U (x0 + y1) - U (x0 + y2) := by
  simp only [velDiff]
  abel

section Structure

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)

/-- Eq. (6.23): the second-order structure function
`Dᵢⱼ(r, x) ≡ ⟨[Uᵢ(x + r) − Uᵢ(x)][Uⱼ(x + r) − Uⱼ(x)]⟩` of a random field `u`. -/
def structureFn (u : Vec → Fin 3 → R) (i j : Fin 3) (r x : Vec) : ℝ :=
  P.E ((u (x + r) i - u x i) * (u (x + r) j - u x j))

/-- Eq. (6.24): in terms of the velocity differences `v(y) = U(x⁽⁰⁾ + y) − U(x⁽⁰⁾)`,
`Dᵢⱼ(y⁽²⁾ − y⁽¹⁾, x⁽⁰⁾ + y⁽¹⁾) = ⟨[vᵢ(y⁽²⁾) − vᵢ(y⁽¹⁾)][vⱼ(y⁽²⁾) − vⱼ(y⁽¹⁾)]⟩`. -/
theorem structureFn_velDiff (u : Vec → Fin 3 → R) (i j : Fin 3) (x0 y1 y2 : Vec) :
    structureFn P u i j (y2 - y1) (x0 + y1)
      = P.E (((u (x0 + y2) i - u x0 i) - (u (x0 + y1) i - u x0 i))
          * ((u (x0 + y2) j - u x0 j) - (u (x0 + y1) j - u x0 j))) := by
  rw [structureFn, show x0 + y1 + (y2 - y1) = x0 + y2 by abel]
  congr 1
  ring

/-- Eqs. (6.79)–(6.81): with homogeneity, the longitudinal structure functions follow from the
correlations: if `a = u₁(x + e₁r)`, `b = u₁(x)` with `⟨a²⟩ = ⟨b²⟩ = u′²`, `⟨ab⟩ = u′²f(r)`, then
`D_LL = ⟨(a − b)²⟩ = 2u′²(1 − f)`, i.e. `u′²f = u′² − ½D_LL` (6.79). -/
theorem structure_LL (a b : R) (u2 f : ℝ) (haa : P.E (a * a) = u2) (hbb : P.E (b * b) = u2)
    (hab : P.E (b * a) = u2 * f) : u2 * f = u2 - 1 / 2 * P.E ((a - b) * (a - b)) := by
  have e : (a - b) * (a - b) = a * a + b * b - (b * a + b * a) := by ring
  rw [e, map_sub, map_add, map_add, haa, hbb, hab]
  ring

/-- Eqs. (6.80)–(6.81) and (6.86): the third-order structure function
`D_LLL ≡ ⟨[u₁(x + e₁r) − u₁(x)]³⟩ = 6u′³k̄(r)`, given homogeneity (`⟨a³⟩ = ⟨b³⟩`) and the
definition (6.73) `⟨b²a⟩ = u′³k̄(r)` with `k̄` odd (`⟨ba²⟩ = −u′³k̄(r)`). -/
theorem structure_LLL (a b : R) (u3 kb : ℝ) (h3 : P.E (a * a * a) = P.E (b * b * b))
    (h1 : P.E (b * b * a) = u3 * kb) (h2 : P.E (b * a * a) = -(u3 * kb)) :
    P.E ((a - b) * (a - b) * (a - b)) = 6 * (u3 * kb) := by
  have e : (a - b) * (a - b) * (a - b)
      = (a * a * a - b * b * b) + PopeTF.Ch03.Expectation.k 3 * (b * b * a)
        - PopeTF.Ch03.Expectation.k 3 * (b * a * a) := by
    simp only [PopeTF.Ch03.Expectation.k, map_ofNat]
    ring
  rw [e, map_sub, map_add, map_sub, P.E_cst_mul, P.E_cst_mul, h3, h1, h2]
  ring

end Structure

/-! ### Two-point correlations and continuity -/

/-- A homogeneous two-point setting for a solenoidal fluctuating velocity field: derivations
`∂/∂rₖ` with respect to the separation act on `v = u(x + r)` and `w = u(x − r)` but not on
`u = u(x)`; continuity holds at the displaced points; the (Reynolds) mean `M` commutes with
`∂/∂rₖ`; and homogeneity gives `⟨uᵢ(x)uⱼ(x + r)⟩ = ⟨uᵢ(x − r)uⱼ(x)⟩` and
`⟨vᵢvⱼ⟩ = ⟨uᵢuⱼ⟩`. -/
structure HomogTwoPoint (F : Type*) [CommRing F] [Algebra ℝ F] where
  /-- Derivatives with respect to the separation `r`. -/
  dr : Fin 3 → Derivation ℝ F F
  /-- The mean. -/
  M : F →ₗ[ℝ] F
  M_dr : ∀ k f, dr k (M f) = M (dr k f)
  /-- `u(x)`, `u(x + r)`, `u(x − r)`. -/
  u : Fin 3 → F
  v : Fin 3 → F
  w : Fin 3 → F
  dr_u : ∀ k i, dr k (u i) = 0
  div_v : ∑ j, dr j (v j) = 0
  div_w : ∑ j, dr j (w j) = 0
  homog_uv : ∀ i j, M (u i * v j) = M (w i * u j)
  homog_vv : ∀ i j, M (v i * v j) = M (u i * u j)

namespace HomogTwoPoint

variable {F : Type*} [CommRing F] [Algebra ℝ F] (H : HomogTwoPoint F)

/-- Eqs. (3.160) and (3.170)–(3.171): `∂Rᵢⱼ/∂rⱼ = 0` for `Rᵢⱼ(r) = ⟨uᵢ(x)uⱼ(x + r)⟩`. -/
theorem div_corr_second (i : Fin 3) : ∑ j, H.dr j (H.M (H.u i * H.v j)) = 0 := by
  have e : ∀ j, H.dr j (H.M (H.u i * H.v j)) = H.M (H.u i * H.dr j (H.v j)) := fun j => by
    rw [H.M_dr, Derivation.leibniz, H.dr_u, smul_zero, add_zero, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ => e j, ← map_sum, ← Finset.mul_sum, H.div_v, mul_zero,
    map_zero]

/-- Eq. (3.171): `∂Rᵢⱼ/∂rᵢ = 0` as well, using homogeneity. -/
theorem div_corr_first (j : Fin 3) : ∑ i, H.dr i (H.M (H.u i * H.v j)) = 0 := by
  have e : ∀ i, H.dr i (H.M (H.u i * H.v j)) = H.M (H.u j * H.dr i (H.w i)) := fun i => by
    rw [H.homog_uv, H.M_dr, Derivation.leibniz, H.dr_u, smul_zero, zero_add, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => e i, ← map_sum, ← Finset.mul_sum, H.div_w, mul_zero,
    map_zero]

/-- The single-point means `⟨uᵢuⱼ⟩` are independent of the separation. -/
theorem dr_M_uu (k i j : Fin 3) : H.dr k (H.M (H.u i * H.u j)) = 0 := by
  simp only [H.M_dr, Derivation.leibniz, H.dr_u, smul_zero, add_zero, map_zero]

/-- Eq. (6.27): the structure function `Dᵢⱼ(r) = ⟨(vᵢ − uᵢ)(vⱼ − uⱼ)⟩` of a homogeneous
solenoidal field satisfies `∂Dᵢⱼ/∂rᵢ = 0`. -/
theorem div_structure (j : Fin 3) :
    ∑ i, H.dr i (H.M ((H.v i - H.u i) * (H.v j - H.u j))) = 0 := by
  have e : ∀ i, H.M ((H.v i - H.u i) * (H.v j - H.u j))
      = H.M (H.u i * H.u j) + H.M (H.u i * H.u j) - H.M (H.u i * H.v j)
        - H.M (H.v i * H.u j) := by
    intro i
    rw [show (H.v i - H.u i) * (H.v j - H.u j)
        = H.v i * H.v j + H.u i * H.u j - H.u i * H.v j - H.v i * H.u j by ring,
      map_sub, map_sub, map_add, H.homog_vv]
  have h1 := H.div_corr_first j
  have h2 : ∑ i, H.dr i (H.M (H.v i * H.u j)) = 0 := by
    have e3 : ∀ i, H.dr i (H.M (H.v i * H.u j)) = H.M (H.u j * H.dr i (H.v i)) := fun i => by
      rw [H.M_dr, Derivation.leibniz, H.dr_u, smul_zero, zero_add, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => e3 i, ← map_sum, ← Finset.mul_sum, H.div_v, mul_zero,
      map_zero]
  have e2 : ∀ i, H.dr i (H.M ((H.v i - H.u i) * (H.v j - H.u j)))
      = -(H.dr i (H.M (H.u i * H.v j))) - H.dr i (H.M (H.v i * H.u j)) := fun i => by
    rw [e i, map_sub, map_sub, map_add, H.dr_M_uu]
    ring
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1,
    h2]
  ring

end HomogTwoPoint

/-! ### Isotropic tensors of the separation: radial calculus -/

/-- A radial coordinate system in a field calculus: coordinate fields `xᵢ` (`∂xⱼ/∂xᵢ = δᵢⱼ`),
the radius `ρ = |x|` with `ρ² = xⱼxⱼ`, `∂ρ/∂xᵢ = xᵢ/ρ`, and `ρ⁻¹`. -/
structure RadialSetup {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) where
  x : Fin 3 → F
  ρ : F
  ρi : F
  hx : ∀ i j, K.dx i (x j) = cst (kd i j)
  hρi : ρ * ρi = 1
  hρ2 : ρ * ρ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2
  dρ : ∀ i, K.dx i ρ = x i * ρi

namespace RadialSetup

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F} (S : RadialSetup K)

/-- `∂ρ⁻¹/∂xᵢ = −xᵢ/ρ³`. -/
theorem dρi (i : Fin 3) : K.dx i S.ρi = -(S.x i * S.ρi * S.ρi * S.ρi) := by
  have h := congrArg (K.dx i) S.hρi
  rw [K.dx_mul, K.dx_one, S.dρ] at h
  linear_combination S.ρi * h - K.dx i S.ρi * S.hρi

/-- `xⱼxⱼ ρ⁻² = 1`. -/
theorem sum_sq_ρi : (S.x 0 * S.x 0 + S.x 1 * S.x 1 + S.x 2 * S.x 2) * S.ρi * S.ρi = 1 := by
  linear_combination (S.ρ * S.ρi + 1) * S.hρi - S.ρi * S.ρi * S.hρ2

/-- The isotropic tensor field `Tᵢⱼ = G δᵢⱼ + (F − G) xᵢxⱼ/ρ²` built from radial functions
`F(ρ)`, `G(ρ)` (as for `Rᵢⱼ` with `F = u′²f`, `G = u′²g`, Eq. (6.44), or for `Dᵢⱼ` with
`F = D_LL`, `G = D_NN`, Eq. (6.25)). -/
def isoRadial (Fv Gv : F) (i j : Fin 3) : F :=
  Gv * cst (kd i j) + (Fv - Gv) * S.x i * S.x j * S.ρi * S.ρi

set_option maxHeartbeats 1000000 in
/-- Eqs. (6.37)–(6.38) and (6.44)–(6.46): if `F` and `G` are radial (`∂F/∂xᵢ = F′ xᵢ/ρ`), the
divergence of the isotropic tensor is `∂Tᵢⱼ/∂xⱼ = (xᵢ/ρ)(F′ + 2(F − G)/ρ)`. -/
theorem div_isoRadial (Fv Fd Gv Gd : F) (hF : ∀ i, K.dx i Fv = Fd * K.dx i S.ρ)
    (hG : ∀ i, K.dx i Gv = Gd * K.dx i S.ρ) (i : Fin 3) :
    ∑ j, K.dx j (S.isoRadial Fv Gv i j) = S.x i * S.ρi * (Fd + 2 * (Fv - Gv) * S.ρi) := by
  have hs := S.sum_sq_ρi
  have hρi := S.dρi
  revert i
  refine fin3_ind ?_ ?_ ?_
  · simp only [isoRadial]
    field_expand
    simp only [hF, hG, S.dρ, hρi, S.hx, pope_idx, cst_one, cst_zero]
    linear_combination ((Fd - Gd) * S.x 0 * S.ρi - 2 * (Fv - Gv) * S.x 0 * S.ρi * S.ρi) * hs
  · simp only [isoRadial]
    field_expand
    simp only [hF, hG, S.dρ, hρi, S.hx, pope_idx, cst_one, cst_zero]
    linear_combination ((Fd - Gd) * S.x 1 * S.ρi - 2 * (Fv - Gv) * S.x 1 * S.ρi * S.ρi) * hs
  · simp only [isoRadial]
    field_expand
    simp only [hF, hG, S.dρ, hρi, S.hx, pope_idx, cst_one, cst_zero]
    linear_combination ((Fd - Gd) * S.x 2 * S.ρi - 2 * (Fv - Gv) * S.x 2 * S.ρi * S.ρi) * hs

/-- Eqs. (6.38) and (6.46): the isotropic tensor is solenoidal when `G = F + ½ρF′`
(`g = f + ½r ∂f/∂r` for the correlation, `D_NN = D_LL + ½r ∂D_LL/∂r` for the structure
function). -/
theorem isoRadial_solenoidal (Fv Fd Gv Gd : F) (hF : ∀ i, K.dx i Fv = Fd * K.dx i S.ρ)
    (hG : ∀ i, K.dx i Gv = Gd * K.dx i S.ρ) (hGF : Gv = Fv + cst (1 / 2) * S.ρ * Fd)
    (i : Fin 3) : ∑ j, K.dx j (S.isoRadial Fv Gv i j) = 0 := by
  rw [S.div_isoRadial Fv Fd Gv Gd hF hG i, hGF]
  have hh : (2 : F) * cst (1 / 2) = 1 := two_mul_cst_half
  linear_combination (-(S.x i * S.ρi * Fd)) * S.hρi - (S.x i * S.ρi * S.ρ * S.ρi * Fd) * hh

end RadialSetup

/-! ### The isotropic two-point correlation -/

/-- Eq. (6.44): the isotropic two-point correlation
`Rᵢⱼ(r) = u′²[g(r)δᵢⱼ + (f(r) − g(r)) rᵢrⱼ/r²]`. -/
def isoCorr (u2 : ℝ) (f g : ℝ → ℝ) (r : Vec) (i j : Fin 3) : ℝ :=
  u2 * (g (Real.sqrt (nsq r)) * kd i j
    + (f (Real.sqrt (nsq r)) - g (Real.sqrt (nsq r))) * r i * r j / nsq r)

/-- Eqs. (6.41)–(6.42): at zero separation (with `f(0) = g(0) = 1`) `Rᵢⱼ(0) = u′²δᵢⱼ`. -/
theorem isoCorr_origin (u2 : ℝ) (f g : ℝ → ℝ) (hg : g 0 = 1) (i j : Fin 3) :
    isoCorr u2 f g 0 i j = u2 * kd i j := by
  simp [isoCorr, nsq, dot, hg]

/-- Eq. (6.45): along `e₁`, `R₁₁/u′² = f(r)` and `R₂₂/u′² = g(r)`. -/
theorem isoCorr_e1 (u2 : ℝ) (f g : ℝ → ℝ) (r : Vec) (h0 : 0 < r 0) (h1 : r 1 = 0)
    (h2 : r 2 = 0) : isoCorr u2 f g r 0 0 = u2 * f (r 0) ∧ isoCorr u2 f g r 1 1 = u2 * g (r 0) := by
  have hn : nsq r = r 0 ^ 2 := by
    simp only [nsq, dot, Fin.sum_univ_three, h1, h2]
    ring
  have hr0 : r 0 ≠ 0 := h0.ne'
  simp only [isoCorr, hn, Real.sqrt_sq h0.le, h1, kd_0_0, kd_1_1]
  constructor
  · field_ring
  · ring

/-- Eq. (6.43): in homogeneous turbulence without mean velocity gradients the
turbulent-kinetic-energy equation (5.132) (no transport, no production) reduces to
`dk/dt = −ε`. -/
theorem homogeneous_decay (dkdt adv divT P ε : ℝ) (h : dkdt + adv + divT = P - ε)
    (h1 : adv = 0) (h2 : divT = 0) (h3 : P = 0) : dkdt = -ε := by
  rw [h1, h2, h3] at h
  linarith

/-! ### Taylor microscales and velocity-derivative statistics -/

/-- Eq. (6.54): the parabola osculating `f` at `r = 0`, `p(r) = 1 + ½f″(0)r² = 1 − r²/λ_f²`
with `λ_f = [−½f″(0)]^{−1/2}` (Eq. (6.53)). -/
theorem oscParabola_eq (f2 lamf r : ℝ) (hl : lamf ≠ 0) (h : lamf ^ 2 * f2 = -2) :
    1 + 1 / 2 * f2 * r ^ 2 = 1 - r ^ 2 / lamf ^ 2 := by
  have hf2 : f2 = -2 / lamf ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    linear_combination h
  rw [hf2]
  field_ring

section Derivatives

variable {R : Type*} [CommRing R] [Algebra ℝ R] {P : PopeTF.Ch03.Expectation R}

open PopeTF.Ch03

/-- Eqs. (6.55) and (6.69): in a direction of homogeneity (derivative `D`, with
`⟨dQ/ds⟩ = 0`), `⟨(Du)²⟩ = −⟨u D²u⟩`; with `⟨u D²u⟩ = u′²g″(0)` (the curvature of the
correlation) and `λ_g ≡ [−½g″(0)]^{−1/2}` (6.67), `⟨(∂u₁/∂x₂)²⟩ = 2u′²/λ_g²` (6.69). -/
theorem derivative_variance (S : StationaryAlg P) (u : R) (u2 g2 lamg : ℝ) (hl : lamg ≠ 0)
    (hcurv : P.E (u * S.D (S.D u)) = u2 * g2) (hlam : lamg ^ 2 * g2 = -2) :
    P.E (S.D u * S.D u) = -P.E (u * S.D (S.D u)) ∧ P.E (S.D u * S.D u) = 2 * u2 / lamg ^ 2 := by
  have h := S.E_D (u * S.D u)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at h
  have h1 : P.E (S.D u * S.D u) = -P.E (u * S.D (S.D u)) := by linarith
  refine ⟨h1, ?_⟩
  rw [h1, hcurv]
  have hg2 : g2 = -2 / lamg ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    linear_combination hlam
  rw [hg2]
  field_ring

/-- Eqs. (6.78) and (6.85): with `u′³k̄‴(0) = ⟨u² ∂³u/∂x³⟩` (the third derivative at the origin of
`⟨u₁(x)²u₁(x + e₁r)⟩`), stationarity in `x₁` (Eq. (3.148)) gives
`u′³k̄‴(0) = ⟨(∂u₁/∂x₁)³⟩`, which equals `S ⟨(∂u₁/∂x₁)²⟩^{3/2}` with `S` the velocity-derivative
skewness. -/
theorem third_derivative_skewness (S : StationaryAlg P) (u : R) (u3k Sk : ℝ)
    (hk : u3k = P.E (u * u * S.D (S.D (S.D u))))
    (hS : Sk = P.E (S.D u * S.D u * S.D u) / P.E (S.D u * S.D u) ^ ((3 : ℝ) / 2))
    (hpos : 0 < P.E (S.D u * S.D u)) :
    u3k = P.E (S.D u * S.D u * S.D u) ∧
      u3k = Sk * P.E (S.D u * S.D u) ^ ((3 : ℝ) / 2) := by
  have h := (stationary_third S u).2
  refine ⟨hk.trans h, ?_⟩
  have hp : P.E (S.D u * S.D u) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [hS, hk, h]
  field_ring

end Derivatives

/-- Eq. (6.66) (Exercise 6.6): differentiating `g = f + ½rf′` (Eq. (6.46)) twice,
`g″ = 2f″ + ½rf‴`. -/
theorem g_second_deriv {f f1 f2 : ℝ → ℝ} {f3 r : ℝ} (h1 : ∀ s, HasDerivAt f (f1 s) s)
    (h2 : ∀ s, HasDerivAt f1 (f2 s) s) (h3 : HasDerivAt f2 f3 r) :
    HasDerivAt (fun s => f1 s + 1 / 2 * f1 s + 1 / 2 * s * f2 s)
        (2 * f2 r + 1 / 2 * r * f3) r ∧
      ∀ s, HasDerivAt (fun s => f s + 1 / 2 * s * f1 s)
        (f1 s + 1 / 2 * f1 s + 1 / 2 * s * f2 s) s := by
  constructor
  · have h := ((h2 r).add ((h2 r).const_mul (1 / 2))).add
      (((hasDerivAt_id' r).const_mul (1 / 2)).mul h3)
    refine h.congr_deriv ?_
    ring
  · intro s
    have h := (h1 s).add (((hasDerivAt_id' s).const_mul (1 / 2)).mul (h2 s))
    refine h.congr_deriv ?_
    ring

/-- Eqs. (6.76)–(6.77): with `f″(0) = −1/λ_g²` (since `λ_g = λ_f/√2`, Eq. (6.68)), the viscous
term of the Kármán–Howarth equation at `r = 0` is `5f″(0) = −5/λ_g²`, and the equation reduces
to `du′²/dt = −10νu′²/λ_g² = −⅔ε` with `ε = 15νu′²/λ_g²` (Eq. (6.58)). -/
theorem kh_origin (ν u2 lamg ε f2 : ℝ) (hl : lamg ≠ 0) (hf : lamg ^ 2 * f2 = -1)
    (hε : ε = 15 * ν * u2 / lamg ^ 2) :
    5 * f2 = -5 / lamg ^ 2 ∧ 2 * ν * u2 * (5 * f2) = -(2 / 3) * ε := by
  have hf2 : f2 = -1 / lamg ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    linear_combination hf
  rw [hf2, hε]
  refine ⟨by field_ring, by field_ring⟩

/-- Eq. (6.72): the two-point triple correlation `S̄ᵢⱼₖ(r) ≡ ⟨uᵢ(x)uⱼ(x)uₖ(x + r)⟩`. -/
def tripleCorr {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)
    (u : Vec → Fin 3 → R) (i j k : Fin 3) (r x : Vec) : ℝ :=
  P.E (u x i * u x j * u (x + r) k)

/-- Eq. (6.73): the longitudinal triple correlation `k̄(r) = S̄₁₁₁(e₁r)/u′³`. -/
def kbar {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)
    (u : Vec → Fin 3 → R) (u3 : ℝ) (r : ℝ) (x : Vec) : ℝ :=
  tripleCorr P u 0 0 0 (fun i => if i = 0 then r else 0) x / u3

/-- Eq. (6.85): the velocity-derivative skewness `S = ⟨(∂u₁/∂x₁)³⟩/⟨(∂u₁/∂x₁)²⟩^{3/2}`. -/
def derivSkewness (m3 m2 : ℝ) : ℝ := m3 / m2 ^ ((3 : ℝ) / 2)

/-- Eq. (6.89): the structure-function skewness `S′ ≡ D_LLL/D_LL^{3/2}`. -/
def structureSkewness (DLLL DLL : ℝ) : ℝ := DLLL / DLL ^ ((3 : ℝ) / 2)

/-- Eqs. (6.89)–(6.90): in the inertial subrange, with `D_LL = C₂(εr)^{2/3}` (6.30) and the
four-fifths law `D_LLL = −⅘εr` (6.88), the structure-function skewness is the constant
`S′ = −⅘C₂^{−3/2}`, i.e. `C₂ = (−4/(5S′))^{2/3}` (6.90). -/
theorem structure_skewness_inertial (C2 ε r : ℝ) (hC : 0 < C2) (hε : 0 < ε) (hr : 0 < r) :
    structureSkewness (-(4 / 5) * (ε * r)) (C2 * (ε * r) ^ ((2 : ℝ) / 3))
      = -(4 / 5) * C2 ^ (-(3 : ℝ) / 2) := by
  have her : 0 < ε * r := mul_pos hε hr
  have h1 : (C2 * (ε * r) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = C2 ^ ((3 : ℝ) / 2) * (ε * r) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg her.le _), ← Real.rpow_mul her.le]
    norm_num
  have h2 : C2 ^ (-(3 : ℝ) / 2) = (C2 ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hC.le]
  have hp : C2 ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have her0 := her.ne'
  rw [structureSkewness, h1, h2]
  field_ring

/-! ### The Loitsyanskii integral and the final period of decay -/

/-- Eq. (6.92): the Loitsyanskii integral `B₂ ≡ ∫₀^∞ u′²r⁴f(r) dr`. -/
def loitsyanskii (u2 : ℝ) (f : ℝ → ℝ) : ℝ := ∫ r in Set.Ioi 0, u2 * r ^ 4 * f r

/-- Eq. (6.93): the self-similar correlation of the final period of decay,
`f(r, t) = exp[−r²/(8νt)]`. -/
def finalF (ν r t : ℝ) : ℝ := Real.exp (-(r ^ 2) / (8 * ν * t))

/-- The time derivative `∂f/∂t = (r²/(8νt²)) f`. -/
theorem finalF_dt (ν r t : ℝ) (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun t => finalF ν r t) (r ^ 2 / (8 * ν * t ^ 2) * finalF ν r t) t := by
  have hd : 8 * ν * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hν) ht
  have hg := (hasDerivAt_const t (-(r ^ 2))).div ((hasDerivAt_id' t).const_mul (8 * ν)) hd
  refine hg.exp.congr_deriv ?_
  simp only [finalF]
  field_ring

/-- The radial derivative `∂f/∂r = −(r/(4νt)) f`. -/
theorem finalF_dr (ν r t : ℝ) (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun r => finalF ν r t) (-(r / (4 * ν * t)) * finalF ν r t) r := by
  have hg := ((hasDerivAt_pow 2 r).neg).div_const (8 * ν * t)
  refine hg.exp.congr_deriv ?_
  simp only [finalF, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_ring

/-- The second radial derivative `∂²f/∂r² = (−1/(4νt) + r²/(16ν²t²)) f`. -/
theorem finalF_drr (ν r t : ℝ) (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun r => -(r / (4 * ν * t)) * finalF ν r t)
      ((-1 / (4 * ν * t) + r ^ 2 / (16 * ν ^ 2 * t ^ 2)) * finalF ν r t) r := by
  have h := ((hasDerivAt_id' r).div_const (4 * ν * t)).neg.mul (finalF_dr ν r t hν ht)
  refine h.congr_deriv ?_
  field_ring

/-- Eq. (6.93): in the final period of decay (inertial term of the Kármán–Howarth equation
(6.75) neglected), `f = exp[−r²/(8νt)]` with `u′² ∝ t^{−5/2}` (i.e. `du′²/dt = −(5/2t)u′²`)
satisfies `∂(u′²f)/∂t = 2νu′²(∂²f/∂r² + (4/r)∂f/∂r)`. -/
theorem final_period (ν r t u2 : ℝ) (hν : ν ≠ 0) (ht : t ≠ 0) (hr : r ≠ 0) :
    (-(5 / (2 * t)) * u2) * finalF ν r t + u2 * (r ^ 2 / (8 * ν * t ^ 2) * finalF ν r t)
      = 2 * ν * u2 * ((-1 / (4 * ν * t) + r ^ 2 / (16 * ν ^ 2 * t ^ 2)) * finalF ν r t
        + 4 / r * (-(r / (4 * ν * t)) * finalF ν r t)) := by
  field_ring

/-! ### The isotropic sixth-order velocity-derivative tensor -/

/-- Eq. (6.95): the isotropic form of `Hᵢⱼₖₚqᵣ ≡ ⟨(∂uᵢ/∂xₚ)(∂uⱼ/∂x_q)(∂uₖ/∂xᵣ)⟩` (6.94) with
the symmetries of the definition. -/
def Hiso (a1 a2 a3 a4 a5 : ℝ) (i j k p q r : Fin 3) : ℝ :=
  a1 * kd i p * kd j q * kd k r
  + a2 * (kd i p * kd j k * kd q r + kd j q * kd i k * kd p r + kd k r * kd i j * kd p q)
  + a3 * (kd i p * kd j r * kd q k + kd j q * kd i r * kd p k + kd k r * kd i q * kd p j)
  + a4 * (kd i q * kd p k * kd j r + kd i r * kd p j * kd q k)
  + a5 * (kd i j * kd p k * kd q r + kd i j * kd q k * kd p r + kd i k * kd p j * kd q r
    + kd i k * kd r j * kd p q + kd j k * kd q i * kd p r + kd j k * kd r i * kd p q)

/-- Eq. (6.96): continuity, `Hᵢⱼₖᵢqᵣ = 0`, implies `3a₁ + 2a₂ + 2a₃ = 0`, `3a₂ + 4a₅ = 0`,
`3a₃ + 2a₄ + 2a₅ = 0`. -/
theorem Hiso_continuity (a1 a2 a3 a4 a5 : ℝ)
    (h : ∀ j k q r, ∑ i, Hiso a1 a2 a3 a4 a5 i j k i q r = 0) :
    3 * a1 + 2 * a2 + 2 * a3 = 0 ∧ 3 * a2 + 4 * a5 = 0 ∧ 3 * a3 + 2 * a4 + 2 * a5 = 0 := by
  have h1 := h 0 1 0 1
  have h2 := h 0 0 1 1
  have h3 := h 0 1 1 0
  simp only [Hiso, Fin.sum_univ_three, pope_idx] at h1 h2 h3
  refine ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

set_option maxHeartbeats 2000000 in
/-- Eq. (6.97): the double contraction `Hᵢⱼₖⱼₖᵢ = 3(a₁ + 3a₂ + 9a₃ + 10a₄ + 12a₅)`, which
vanishes in homogeneous turbulence. -/
theorem Hiso_contract (a1 a2 a3 a4 a5 : ℝ) :
    ∑ i, ∑ j, ∑ k, Hiso a1 a2 a3 a4 a5 i j k j k i
      = 3 * (a1 + 3 * a2 + 9 * a3 + 10 * a4 + 12 * a5) := by
  simp only [Hiso, Fin.sum_univ_three, pope_idx]
  ring

/-- Eqs. (6.96)–(6.98): the four relations determine all coefficients in terms of `a₁`:
`a₂ = −(4/3)a₁`, `a₃ = −(1/6)a₁`, `a₄ = −(3/4)a₁`, `a₅ = a₁`. -/
theorem Hiso_coeffs (a1 a2 a3 a4 a5 : ℝ) (e1 : 3 * a1 + 2 * a2 + 2 * a3 = 0)
    (e2 : 3 * a2 + 4 * a5 = 0) (e3 : 3 * a3 + 2 * a4 + 2 * a5 = 0)
    (e4 : a1 + 3 * a2 + 9 * a3 + 10 * a4 + 12 * a5 = 0) :
    a2 = -(4 / 3) * a1 ∧ a3 = -(1 / 6) * a1 ∧ a4 = -(3 / 4) * a1 ∧ a5 = a1 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Eq. (6.99): `⟨(∂u₁/∂x₁)³⟩ = H₁₁₁₁₁₁ = a₁`. -/
theorem Hiso_111111 (a1 a2 a3 a4 a5 : ℝ) (h2 : a2 = -(4 / 3) * a1) (h3 : a3 = -(1 / 6) * a1)
    (h4 : a4 = -(3 / 4) * a1) (h5 : a5 = a1) : Hiso a1 a2 a3 a4 a5 0 0 0 0 0 0 = a1 := by
  simp only [Hiso, pope_idx, h2, h3, h4, h5]
  ring

set_option maxHeartbeats 2000000 in
/-- Eq. (6.101): `⟨(∂uᵢ/∂xₖ)(∂uᵢ/∂x_q)(∂uₖ/∂x_q)⟩ = Hᵢᵢₖₖqq = (35/2)a₁`. -/
theorem Hiso_iikkqq (a1 a2 a3 a4 a5 : ℝ) (h2 : a2 = -(4 / 3) * a1) (h3 : a3 = -(1 / 6) * a1)
    (h4 : a4 = -(3 / 4) * a1) (h5 : a5 = a1) :
    ∑ i, ∑ k, ∑ q, Hiso a1 a2 a3 a4 a5 i i k k q q = 35 / 2 * a1 := by
  simp only [Hiso, Fin.sum_univ_three, pope_idx, h2, h3, h4, h5]
  ring

end PopeTF.Ch06
