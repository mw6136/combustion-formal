import PetersTC.Erf
import PetersTC.Ch3.Flamelet

/-!
# Counterflow diffusion flame and unsteady mixing layer (Peters, Section 3.4)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

Exact solutions of the mixture-fraction equation in the two one-dimensional configurations of
Section 3.4, the counterflow (Eqs. (3.31)–(3.47)) and the unsteady mixing layer
(Eqs. (3.48)–(3.56)), built on the error function of `PetersTC.Erf`. Both use the similarity
profile `Zsim η = ½ erfc(η/√2)`, which satisfies `Z'' + η Z' = 0` (`Zsim_ode`). Constant
density is the special case `ρ ≡ ρ∞`, `D ≡ D∞`.

## Main results

* `Zsim`, `Zsim_ode` — the similarity profile of Eqs. (3.46) and (3.55) and its equation
  `Z'' + η Z' = 0`.
* `counterflow_momentum`, `counterflow_continuity` — counterflow: the potential-flow solution
  `U = a`, `P = ρ∞a²` of Eqs. (3.31), (3.32), and (3.35), with the mass flux
  `ρv = -(j+1) a y'`, `y' = ∫₀^y ρ dy`.
* `fuel_side_strain` — counterflow: the fuel-side relations (3.39)–(3.40), with
  `U₋∞ = (ρ∞/ρ₋∞)^{1/2} a`. The book prints the second relation of (3.40) as `U∞ = aρ∞/ρ₋∞`;
  see the corrigendum in the README. The printed velocity relations `v∞ = -ay` (3.39) and
  `v₋∞ = -(ρ∞/ρ₋∞)^{1/2} a y` (3.40) hold for the planar case `j = 0`; in general continuity
  (3.31) gives `v∞ = -(j+1)ay` and `v₋∞ = -(j+1)(ρ∞/ρ₋∞)^{1/2} a y` (also in the corrigendum).
* `counterflow_general_solution`, `counterflow_bc_general`, `counterflow_constants` — counterflow:
  the general solution `Z = c₁I(y) + c₂` of (3.33) and its boundary conditions, Eqs. (3.41)–(3.43).
* `counterflow_solution`, `counterflow_bc`, `counterflow_chi` — counterflow: the error-function
  solution in the Chapman approximation `ρ²D = ρ∞²D∞`, Eqs. (3.44)–(3.46), and
  `χ(Z) = (a(j+1)/π) exp(-2[erfc⁻¹(2Z)]²)`, Eq. (3.47).
* `mixing_layer_solution` — mixing layer: `ρ ∂Z/∂t = ∂(ρD ∂Z/∂x)/∂x`, Eqs. (3.48) and (3.53)–(3.55).
* `mixing_layer_bc`, `mixing_layer_initial` — mixing layer: the conditions (3.52).
* `mixing_layer_chi` — mixing layer: `χ(Z, t) = (1/(2πt)) exp(-2[erfc⁻¹(2Z)]²)`, Eq. (3.56).
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace PetersTC

namespace Flamelet

/-! ### The similarity profile -/

/-- The similarity profile `Z(η) = ½ erfc(η/√2)` of Eqs. (3.46) and (3.55). -/
def Zsim (η : ℝ) : ℝ := erfc (η / Real.sqrt 2) / 2

/-- Its derivative `Z'(η) = -(2π)^{-1/2} exp(-η²/2)`. -/
def dZsim (η : ℝ) : ℝ := -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-η ^ 2 / 2)

theorem hasDerivAt_Zsim (η : ℝ) : HasDerivAt Zsim (dZsim η) η := by
  have hs : HasDerivAt (fun η : ℝ => η / Real.sqrt 2) (1 / Real.sqrt 2) η :=
    (hasDerivAt_id η).div_const _
  have h1 : HasDerivAt (fun η => erfc (η / Real.sqrt 2))
      (-(2 / Real.sqrt Real.pi * Real.exp (-(η / Real.sqrt 2) ^ 2)) * (1 / Real.sqrt 2)) η := by
    have h2 := (hasDerivAt_erfc (η / Real.sqrt 2)).comp η hs
    exact h2
  have h : HasDerivAt Zsim
      (-(2 / Real.sqrt Real.pi * Real.exp (-(η / Real.sqrt 2) ^ 2)) * (1 / Real.sqrt 2) / 2) η :=
    h1.div_const 2
  refine h.congr_deriv ?_
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : Real.exp (-(η / Real.sqrt 2) ^ 2) = Real.exp (-η ^ 2 / 2) := by
    congr 1
    rw [div_pow, h2]
    ring
  have hsq : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hπ := sqrt_pi_pos.ne'
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  unfold dZsim
  rw [he, hsq]
  field_simp_ring

/-- `Z''(η) = -η Z'(η)`. -/
theorem hasDerivAt_dZsim (η : ℝ) : HasDerivAt dZsim (-η * dZsim η) η := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * η) η := by
    simpa using hasDerivAt_pow 2 η
  have h : HasDerivAt dZsim
      (-(Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-η ^ 2 / 2) * (-(2 * η) / 2))) η :=
    ((hp.neg.div_const 2).exp).const_mul _
  refine h.congr_deriv ?_
  unfold dZsim
  ring

theorem deriv_Zsim : deriv Zsim = dZsim := funext fun η => (hasDerivAt_Zsim η).deriv

/-- The profile solves the similarity equation `Z'' + η Z' = 0` shared by the counterflow and
the mixing layer. -/
theorem Zsim_ode (η : ℝ) : deriv (deriv Zsim) η + η * deriv Zsim η = 0 := by
  rw [deriv_Zsim, (hasDerivAt_dZsim η).deriv]
  ring

theorem tendsto_Zsim_atTop : Tendsto Zsim atTop (𝓝 0) := by
  have hs : Tendsto (fun η : ℝ => η / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h := (tendsto_erfc_atTop.comp hs).div_const 2
  rw [zero_div] at h
  exact h

theorem tendsto_Zsim_atBot : Tendsto Zsim atBot (𝓝 1) := by
  have hs : Tendsto (fun η : ℝ => η / Real.sqrt 2) atBot atBot := by
    have h := tendsto_id.const_mul_atBot (inv_pos.mpr (show (0 : ℝ) < Real.sqrt 2 by positivity))
    refine h.congr fun η => ?_
    show (Real.sqrt 2)⁻¹ * η = η / Real.sqrt 2
    ring
  have h := (tendsto_erfc_atBot.comp hs).div_const 2
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at h
  exact h

theorem two_mul_Zsim (η : ℝ) : 2 * Zsim η = erfc (η / Real.sqrt 2) := by
  unfold Zsim
  ring

theorem erfcInv_two_mul_Zsim (η : ℝ) : erfcInv (2 * Zsim η) = η / Real.sqrt 2 := by
  rw [two_mul_Zsim, erfcInv_erfc]

/-- Along the profile, `exp(-2[erfc⁻¹(2Z)]²) = exp(-η²)`: the step from the first to the second
line of (3.47) and (3.56). -/
theorem exp_erfcInv_Zsim (η : ℝ) :
    Real.exp (-2 * erfcInv (2 * Zsim η) ^ 2) = Real.exp (-η ^ 2) := by
  rw [erfcInv_two_mul_Zsim, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

theorem dZsim_sq (η : ℝ) : dZsim η ^ 2 = Real.exp (-η ^ 2) / (2 * Real.pi) := by
  have h1 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h3 : Real.exp (-η ^ 2 / 2) ^ 2 = Real.exp (-η ^ 2) := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hπ := Real.pi_pos.ne'
  unfold dZsim
  rw [mul_pow, neg_sq, inv_pow, h1, h3]
  field_simp_ring

/-! ### Counterflow: momentum and continuity -/

/-- Eqs. (3.32) and (3.35): with constant density `ρ∞` in the momentum equation, the potential
flow `U = a` satisfies `ρv dU/dy = -ρU² + P + d(μ dU/dy)/dy` with `P = ρ∞a²`, for any `v`
and viscosity `μ`. -/
theorem counterflow_momentum (ρinf a : ℝ) (v μ : ℝ → ℝ) (y : ℝ) :
    ρinf * v y * deriv (fun _ : ℝ => a) y
      = -ρinf * a ^ 2 + ρinf * a ^ 2 + deriv (fun y => μ y * deriv (fun _ : ℝ => a) y) y := by
  simp only [deriv_const, mul_zero]
  ring

/-- Eq. (3.31) with `U = a`: the mass flux `ρv = -(j+1) a y'`, with `y' = ∫₀^y ρ dy`, satisfies
`d(ρv)/dy + (j+1)ρU = 0`. -/
theorem counterflow_continuity {ρ yp : ℝ → ℝ} (j a y : ℝ) (hyp : HasDerivAt yp (ρ y) y) :
    HasDerivAt (fun y => -((j + 1) * a) * yp y) (-((j + 1) * ρ y * a)) y := by
  refine (hyp.const_mul (-((j + 1) * a))).congr_deriv ?_
  ring

/-- Eqs. (3.39)–(3.40): far into the fuel stream the density is `ρ₋∞` and `U` is constant, so
(3.32) with (3.35) reduces to `ρ₋∞U² = ρ∞a²`, which gives `U₋∞ = (ρ∞/ρ₋∞)^{1/2} a`; continuity
then gives `v₋∞ = -(ρ∞/ρ₋∞)^{1/2} a y` in the planar case, and `v₋∞ = -(j+1)(ρ∞/ρ₋∞)^{1/2} a y`
in general. (The second relation of (3.40) is printed as `U∞ = aρ∞/ρ₋∞`; the subscript should
be `₋∞`, and the momentum balance gives the square root.) -/
theorem fuel_side_strain {ρinf ρm a U : ℝ} (hρinf : 0 < ρinf) (hρm : 0 < ρm) (ha : 0 ≤ a)
    (hU : 0 ≤ U) (h : ρm * U ^ 2 = ρinf * a ^ 2) : U = Real.sqrt (ρinf / ρm) * a := by
  have hR : 0 ≤ Real.sqrt (ρinf / ρm) * a := by positivity
  have hq : 0 ≤ ρinf / ρm := div_nonneg hρinf.le hρm.le
  apply eq_of_sq_eq_sq_of_nonneg hU hR
  rw [mul_pow, Real.sq_sqrt hq, div_mul_eq_mul_div, eq_div_iff hρm.ne']
  linear_combination h

/-! ### Counterflow: the general solution (3.41)–(3.43) -/

/-- `exp(∫₀^y v/D dy)`, the integrating factor in Eq. (3.42). -/
def integratingFactor (v D : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..y, v s / D s)

/-- The integral `I(y) = ∫₀^y (ρD)⁻¹ exp(∫₀^y v/D dy) dy` of Eq. (3.42). -/
def integralI (ρ D v : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, integratingFactor v D s / (ρ s * D s)

section General

variable {ρ D v : ℝ → ℝ}

theorem hasDerivAt_integratingFactor (hv : Continuous v) (hD : Continuous D)
    (hD0 : ∀ y, D y ≠ 0) (y : ℝ) :
    HasDerivAt (integratingFactor v D) (integratingFactor v D y * (v y / D y)) y := by
  have hc : Continuous (fun s => v s / D s) := hv.div hD hD0
  have h : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, v s / D s) (v y / D y) y :=
    (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
  exact h.exp

theorem continuous_integratingFactor (hv : Continuous v) (hD : Continuous D)
    (hD0 : ∀ y, D y ≠ 0) : Continuous (integratingFactor v D) :=
  continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_integratingFactor hv hD hD0 y).continuousAt

theorem hasDerivAt_integralI (hρ : Continuous ρ) (hv : Continuous v) (hD : Continuous D)
    (hρ0 : ∀ y, ρ y ≠ 0) (hD0 : ∀ y, D y ≠ 0) (y : ℝ) :
    HasDerivAt (integralI ρ D v) (integratingFactor v D y / (ρ y * D y)) y := by
  have hc : Continuous (fun s => integratingFactor v D s / (ρ s * D s)) :=
    (continuous_integratingFactor hv hD hD0).div (hρ.mul hD) fun s =>
      mul_ne_zero (hρ0 s) (hD0 s)
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- Eqs. (3.41)–(3.42): for continuous `ρ, D > 0` and `v`, every `Z = c₁ I(y) + c₂` solves the
mixture-fraction equation (3.33), `ρv dZ/dy = d(ρD dZ/dy)/dy`. -/
theorem counterflow_general_solution (hρ : Continuous ρ) (hv : Continuous v)
    (hD : Continuous D) (hρ0 : ∀ y, 0 < ρ y) (hD0 : ∀ y, 0 < D y) (c₁ c₂ y : ℝ) :
    ρ y * v y * deriv (fun y => c₁ * integralI ρ D v y + c₂) y
      = deriv (fun y => ρ y * D y * deriv (fun y => c₁ * integralI ρ D v y + c₂) y) y := by
  have hρ' : ∀ y, ρ y ≠ 0 := fun y => (hρ0 y).ne'
  have hD' : ∀ y, D y ≠ 0 := fun y => (hD0 y).ne'
  have hZ : ∀ y, HasDerivAt (fun y => c₁ * integralI ρ D v y + c₂)
      (c₁ * (integratingFactor v D y / (ρ y * D y))) y := fun y =>
    ((hasDerivAt_integralI hρ hv hD hρ' hD' y).const_mul c₁).add_const c₂
  have hderiv : deriv (fun y => c₁ * integralI ρ D v y + c₂)
      = fun y => c₁ * (integratingFactor v D y / (ρ y * D y)) :=
    funext fun y => (hZ y).deriv
  have hflux : (fun y => ρ y * D y * deriv (fun y => c₁ * integralI ρ D v y + c₂) y)
      = fun y => c₁ * integratingFactor v D y := by
    rw [hderiv]
    funext y
    have := hρ' y
    have := hD' y
    field_simp_ring
  have hq : HasDerivAt (fun y => c₁ * integratingFactor v D y)
      (c₁ * (integratingFactor v D y * (v y / D y))) y :=
    (hasDerivAt_integratingFactor hv hD hD' y).const_mul c₁
  rw [hflux, hq.deriv, hderiv]
  have := hρ' y
  have := hD' y
  field_simp_ring

end General

/-- Eq. (3.43): if `I` has distinct limits `I(±∞)`, the boundary conditions `Z → 0` as
`y → ∞` and `Z → 1` as `y → -∞` determine the constants:
`c₁ I(y) + c₂ = (I(∞) - I(y))/(I(∞) - I(-∞))`. -/
theorem counterflow_constants {I : ℝ → ℝ} {Ip Im c₁ c₂ : ℝ} (hne : Ip ≠ Im)
    (hp : Tendsto I atTop (𝓝 Ip)) (hm : Tendsto I atBot (𝓝 Im))
    (h0 : Tendsto (fun y => c₁ * I y + c₂) atTop (𝓝 0))
    (h1 : Tendsto (fun y => c₁ * I y + c₂) atBot (𝓝 1)) (y : ℝ) :
    c₁ * I y + c₂ = (Ip - I y) / (Ip - Im) := by
  have e0 : c₁ * Ip + c₂ = 0 := tendsto_nhds_unique ((hp.const_mul c₁).add_const c₂) h0
  have e1 : c₁ * Im + c₂ = 1 := tendsto_nhds_unique ((hm.const_mul c₁).add_const c₂) h1
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination (I y - Im) * e0 + (Ip - I y) * e1

/-- Conversely, `Z = (I(∞) - I(y))/(I(∞) - I(-∞))` satisfies both boundary conditions. -/
theorem counterflow_bc_general {I : ℝ → ℝ} {Ip Im : ℝ} (hne : Ip ≠ Im)
    (hp : Tendsto I atTop (𝓝 Ip)) (hm : Tendsto I atBot (𝓝 Im)) :
    Tendsto (fun y => (Ip - I y) / (Ip - Im)) atTop (𝓝 0) ∧
      Tendsto (fun y => (Ip - I y) / (Ip - Im)) atBot (𝓝 1) := by
  have hd : Ip - Im ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => Ip) atTop (𝓝 Ip)).sub hp).div_const
      (Ip - Im)
    rw [sub_self, zero_div] at h
    exact h
  · have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => Ip) atBot (𝓝 Ip)).sub hm).div_const
      (Ip - Im)
    rw [div_self hd] at h
    exact h

/-! ### Counterflow: the error-function solution (3.44)–(3.47) -/

section Chapman

variable {ρ D yp : ℝ → ℝ} {ρinf Dinf a j k : ℝ}

/-- The similarity coordinate (3.45) is `η = k y'/ρ∞` with `y' = ∫₀^y ρ dy` and
`k = ((j+1)a/D∞)^{1/2}`; any `k` with `k²D∞ = (j+1)a` will do. -/
theorem sq_sqrt_strain (ha : 0 < a) (hj : 0 ≤ j) (hDinf : 0 < Dinf) :
    Real.sqrt ((j + 1) * a / Dinf) ^ 2 * Dinf = (j + 1) * a := by
  have h0 : 0 ≤ (j + 1) * a / Dinf := by positivity
  rw [Real.sq_sqrt h0, div_mul_cancel₀ _ hDinf.ne']

theorem counterflow_hasDerivAt (hyp : ∀ y, HasDerivAt yp (ρ y) y) (y : ℝ) :
    HasDerivAt (fun y => Zsim (k * yp y / ρinf))
      (dZsim (k * yp y / ρinf) * (k * ρ y / ρinf)) y :=
  (hasDerivAt_Zsim _).comp y (((hyp y).const_mul k).div_const ρinf)

/-- Eqs. (3.44)–(3.46). In the Chapman approximation `ρ²D = ρ∞²D∞` and with `U = a` (so that
`ρv = -(j+1) a y'`, `counterflow_continuity`), the profile `Z = ½ erfc(η/√2)` with
`η = k y'/ρ∞` solves the mixture-fraction equation (3.33),
`ρv dZ/dy = d(ρD dZ/dy)/dy`. -/
theorem counterflow_solution (hρinf : 0 < ρinf) (hk : k ^ 2 * Dinf = (j + 1) * a)
    (hyp : ∀ y, HasDerivAt yp (ρ y) y) (hchap : ∀ y, ρ y ^ 2 * D y = ρinf ^ 2 * Dinf)
    (y : ℝ) :
    -((j + 1) * a) * yp y * deriv (fun y => Zsim (k * yp y / ρinf)) y
      = deriv (fun y => ρ y * D y * deriv (fun y => Zsim (k * yp y / ρinf)) y) y := by
  have hρ' := hρinf.ne'
  have hderiv : deriv (fun y => Zsim (k * yp y / ρinf))
      = fun y => dZsim (k * yp y / ρinf) * (k * ρ y / ρinf) :=
    funext fun y => (counterflow_hasDerivAt hyp y).deriv
  have hflux : (fun y => ρ y * D y * deriv (fun y => Zsim (k * yp y / ρinf)) y)
      = fun y => dZsim (k * yp y / ρinf) * (k * ρinf * Dinf) := by
    rw [hderiv]
    funext y
    calc ρ y * D y * (dZsim (k * yp y / ρinf) * (k * ρ y / ρinf))
        = dZsim (k * yp y / ρinf) * k * (ρ y ^ 2 * D y) / ρinf := by ring
      _ = dZsim (k * yp y / ρinf) * (k * ρinf * Dinf) := by
        rw [hchap y]
        field_simp_ring
  have hq : HasDerivAt (fun y => dZsim (k * yp y / ρinf) * (k * ρinf * Dinf))
      (-(k * yp y / ρinf) * dZsim (k * yp y / ρinf) * (k * ρ y / ρinf)
        * (k * ρinf * Dinf)) y :=
    ((hasDerivAt_dZsim _).comp y (((hyp y).const_mul k).div_const ρinf)).mul_const _
  rw [hflux, hq.deriv, hderiv, ← hk]
  field_simp_ring

/-- Boundary conditions of the counterflow, `Z → 0` as `y → ∞` (oxidizer side) and `Z → 1` as
`y → -∞` (fuel side), whenever the density-weighted coordinate `y'` is unbounded both ways
(for instance when `ρ` is bounded below by a positive constant). -/
theorem counterflow_bc (hρinf : 0 < ρinf) (hk0 : 0 < k) (htop : Tendsto yp atTop atTop)
    (hbot : Tendsto yp atBot atBot) :
    Tendsto (fun y => Zsim (k * yp y / ρinf)) atTop (𝓝 0) ∧
      Tendsto (fun y => Zsim (k * yp y / ρinf)) atBot (𝓝 1) := by
  have hc : 0 < k / ρinf := div_pos hk0 hρinf
  constructor
  · refine (tendsto_Zsim_atTop.comp (htop.const_mul_atTop hc)).congr fun y => ?_
    show Zsim (k / ρinf * yp y) = Zsim (k * yp y / ρinf)
    congr 1
    ring
  · refine (tendsto_Zsim_atBot.comp (hbot.const_mul_atBot hc)).congr fun y => ?_
    show Zsim (k / ρinf * yp y) = Zsim (k * yp y / ρinf)
    congr 1
    ring

/-- Eq. (3.47): the scalar dissipation rate of the counterflow as a function of `Z`,
`χ = 2D(dZ/dy)² = (a(j+1)/π) exp(-η²) = (a(j+1)/π) exp(-2[erfc⁻¹(2Z)]²)`. The Chapman
approximation makes the density drop out. -/
theorem counterflow_chi (hρinf : 0 < ρinf) (hk : k ^ 2 * Dinf = (j + 1) * a)
    (hyp : ∀ y, HasDerivAt yp (ρ y) y) (hchap : ∀ y, ρ y ^ 2 * D y = ρinf ^ 2 * Dinf)
    (y : ℝ) :
    chi (D y) (deriv (fun y => Zsim (k * yp y / ρinf)) y)
      = (j + 1) * a / Real.pi * Real.exp (-2 * erfcInv (2 * Zsim (k * yp y / ρinf)) ^ 2) := by
  rw [(counterflow_hasDerivAt hyp y).deriv, exp_erfcInv_Zsim]
  unfold chi
  have hπ := Real.pi_pos.ne'
  have hρ' := hρinf.ne'
  calc 2 * D y * (dZsim (k * yp y / ρinf) * (k * ρ y / ρinf)) ^ 2
      = 2 * (ρ y ^ 2 * D y) * k ^ 2 * dZsim (k * yp y / ρinf) ^ 2 / ρinf ^ 2 := by ring
    _ = 2 * (ρinf ^ 2 * Dinf) * k ^ 2
          * (Real.exp (-(k * yp y / ρinf) ^ 2) / (2 * Real.pi)) / ρinf ^ 2 := by
        rw [hchap y, dZsim_sq]
    _ = (j + 1) * a / Real.pi * Real.exp (-(k * yp y / ρinf) ^ 2) := by
        rw [← hk]
        field_simp_ring

end Chapman

/-! ### The unsteady mixing layer (3.48)–(3.56) -/

section MixingLayer

variable {ρ D ξ : ℝ → ℝ} {ρinf Dinf : ℝ}

theorem mixing_layer_hasDerivAt_x (hξ : ∀ x, HasDerivAt ξ (ρ x / ρinf) x) (t x : ℝ) :
    HasDerivAt (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t)))
      (dZsim (ξ x / Real.sqrt (2 * Dinf * t)) * (ρ x / ρinf / Real.sqrt (2 * Dinf * t))) x :=
  (hasDerivAt_Zsim _).comp x ((hξ x).div_const _)

/-- Eqs. (3.48) and (3.53)–(3.55). With `ρ²D = ρ∞²D∞` and the density-weighted coordinate
`ξ(x) = ∫₀^x ρ/ρ∞ dx` (taking `ρ` independent of time), the profile `Z = ½ erfc(η/√2)` with
`η = (2D∞t)^{-1/2} ξ(x)` solves `ρ ∂Z/∂t = ∂(ρD ∂Z/∂x)/∂x` for every `t > 0`. -/
theorem mixing_layer_solution (hρinf : 0 < ρinf) (hDinf : 0 < Dinf)
    (hξ : ∀ x, HasDerivAt ξ (ρ x / ρinf) x) (hchap : ∀ x, ρ x ^ 2 * D x = ρinf ^ 2 * Dinf)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ρ x * deriv (fun t => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) t
      = deriv (fun x => ρ x * D x * deriv (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) x)
          x := by
  have hρ' := hρinf.ne'
  have hpos : 0 < 2 * Dinf * t := by positivity
  have hσne : Real.sqrt (2 * Dinf * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hderivX : deriv (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t)))
      = fun x => dZsim (ξ x / Real.sqrt (2 * Dinf * t))
          * (ρ x / ρinf / Real.sqrt (2 * Dinf * t)) :=
    funext fun x => (mixing_layer_hasDerivAt_x hξ t x).deriv
  have hflux : (fun x => ρ x * D x * deriv (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) x)
      = fun x => dZsim (ξ x / Real.sqrt (2 * Dinf * t))
          * (ρinf * Dinf / Real.sqrt (2 * Dinf * t)) := by
    rw [hderivX]
    funext x
    calc ρ x * D x * (dZsim (ξ x / Real.sqrt (2 * Dinf * t))
          * (ρ x / ρinf / Real.sqrt (2 * Dinf * t)))
        = dZsim (ξ x / Real.sqrt (2 * Dinf * t)) * (ρ x ^ 2 * D x) / ρinf
            / Real.sqrt (2 * Dinf * t) := by ring
      _ = dZsim (ξ x / Real.sqrt (2 * Dinf * t))
            * (ρinf * Dinf / Real.sqrt (2 * Dinf * t)) := by
        rw [hchap x]
        field_simp_ring
  have hq : HasDerivAt (fun x => dZsim (ξ x / Real.sqrt (2 * Dinf * t))
        * (ρinf * Dinf / Real.sqrt (2 * Dinf * t)))
      (-(ξ x / Real.sqrt (2 * Dinf * t)) * dZsim (ξ x / Real.sqrt (2 * Dinf * t))
        * (ρ x / ρinf / Real.sqrt (2 * Dinf * t)) * (ρinf * Dinf / Real.sqrt (2 * Dinf * t)))
      x :=
    ((hasDerivAt_dZsim _).comp x ((hξ x).div_const _)).mul_const _
  have h1 : HasDerivAt (fun t => 2 * Dinf * t) (2 * Dinf) t :=
    ((hasDerivAt_id t).const_mul (2 * Dinf)).congr_deriv (mul_one _)
  have hs : HasDerivAt (fun t => Real.sqrt (2 * Dinf * t))
      (2 * Dinf / (2 * Real.sqrt (2 * Dinf * t))) t := h1.sqrt hpos.ne'
  have hdiv : HasDerivAt (fun t => ξ x / Real.sqrt (2 * Dinf * t))
      ((0 * Real.sqrt (2 * Dinf * t) - ξ x * (2 * Dinf / (2 * Real.sqrt (2 * Dinf * t))))
        / Real.sqrt (2 * Dinf * t) ^ 2) t :=
    (hasDerivAt_const t (ξ x)).div hs hσne
  have hT : HasDerivAt (fun t => Zsim (ξ x / Real.sqrt (2 * Dinf * t)))
      (dZsim (ξ x / Real.sqrt (2 * Dinf * t))
        * ((0 * Real.sqrt (2 * Dinf * t) - ξ x * (2 * Dinf / (2 * Real.sqrt (2 * Dinf * t))))
          / Real.sqrt (2 * Dinf * t) ^ 2)) t :=
    (hasDerivAt_Zsim _).comp t hdiv
  rw [hflux, hq.deriv, hT.deriv]
  field_simp_ring

/-- Eq. (3.52) for `t > 0`: `Z → 1` as `x → -∞` and `Z → 0` as `x → +∞`, whenever the
density-weighted coordinate is unbounded both ways. -/
theorem mixing_layer_bc (hDinf : 0 < Dinf) (htop : Tendsto ξ atTop atTop)
    (hbot : Tendsto ξ atBot atBot) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) atTop (𝓝 0) ∧
      Tendsto (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) atBot (𝓝 1) := by
  have hσ : 0 < Real.sqrt (2 * Dinf * t) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < (Real.sqrt (2 * Dinf * t))⁻¹ := inv_pos.mpr hσ
  constructor
  · refine (tendsto_Zsim_atTop.comp (htop.const_mul_atTop hc)).congr fun x => ?_
    show Zsim ((Real.sqrt (2 * Dinf * t))⁻¹ * ξ x) = Zsim (ξ x / Real.sqrt (2 * Dinf * t))
    congr 1
    ring
  · refine (tendsto_Zsim_atBot.comp (hbot.const_mul_atBot hc)).congr fun x => ?_
    show Zsim ((Real.sqrt (2 * Dinf * t))⁻¹ * ξ x) = Zsim (ξ x / Real.sqrt (2 * Dinf * t))
    congr 1
    ring

/-- `(2D∞t)^{1/2} → 0⁺` as `t → 0⁺`. -/
theorem tendsto_sqrt_nhdsGT (hDinf : 0 < Dinf) :
    Tendsto (fun t => Real.sqrt (2 * Dinf * t)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Continuous (fun t => Real.sqrt (2 * Dinf * t)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
  have h0 : Tendsto (fun t => Real.sqrt (2 * Dinf * t)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t => Real.sqrt (2 * Dinf * t)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 * Dinf * 0))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, Real.sqrt_zero] at h
    exact h
  refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Eq. (3.52) at `t = 0`: the solution starts from the step `Z = 1` for `x < 0` and `Z = 0`
for `x > 0`. Here `ξ(0) = 0` and `ρ > 0`, so `ξ` has the sign of `x`. -/
theorem mixing_layer_initial (hρinf : 0 < ρinf) (hDinf : 0 < Dinf)
    (hξ : ∀ x, HasDerivAt ξ (ρ x / ρinf) x) (hρ : ∀ x, 0 < ρ x) (hξ0 : ξ 0 = 0) (x : ℝ) :
    (0 < x → Tendsto (fun t => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) (𝓝[>] 0) (𝓝 0)) ∧
      (x < 0 → Tendsto (fun t => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) (𝓝[>] 0) (𝓝 1)) := by
  have hmono : StrictMono ξ := strictMono_of_deriv_pos fun x => by
    rw [(hξ x).deriv]
    exact div_pos (hρ x) hρinf
  have hinv : Tendsto (fun t => (Real.sqrt (2 * Dinf * t))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_nhdsGT hDinf)
  constructor
  · intro hx
    have hpos : 0 < ξ x := hξ0 ▸ hmono hx
    refine (tendsto_Zsim_atTop.comp (hinv.const_mul_atTop hpos)).congr fun t => ?_
    show Zsim (ξ x * (Real.sqrt (2 * Dinf * t))⁻¹) = Zsim (ξ x / Real.sqrt (2 * Dinf * t))
    rw [div_eq_mul_inv]
  · intro hx
    have hneg : ξ x < 0 := hξ0 ▸ hmono hx
    refine (tendsto_Zsim_atBot.comp (hinv.const_mul_atTop_of_neg hneg)).congr fun t => ?_
    show Zsim (ξ x * (Real.sqrt (2 * Dinf * t))⁻¹) = Zsim (ξ x / Real.sqrt (2 * Dinf * t))
    rw [div_eq_mul_inv]

/-- Eq. (3.56): the scalar dissipation rate of the mixing layer,
`χ = 2D(∂Z/∂x)² = (1/(2πt)) exp(-η²) = (1/(2πt)) exp(-2[erfc⁻¹(2Z)]²)`. -/
theorem mixing_layer_chi (hρinf : 0 < ρinf) (hDinf : 0 < Dinf)
    (hξ : ∀ x, HasDerivAt ξ (ρ x / ρinf) x) (hchap : ∀ x, ρ x ^ 2 * D x = ρinf ^ 2 * Dinf)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    chi (D x) (deriv (fun x => Zsim (ξ x / Real.sqrt (2 * Dinf * t))) x)
      = 1 / (2 * Real.pi * t)
          * Real.exp (-2 * erfcInv (2 * Zsim (ξ x / Real.sqrt (2 * Dinf * t))) ^ 2) := by
  rw [(mixing_layer_hasDerivAt_x hξ t x).deriv, exp_erfcInv_Zsim]
  unfold chi
  have hpos : 0 < 2 * Dinf * t := by positivity
  have hσsq : Real.sqrt (2 * Dinf * t) ^ 2 = 2 * Dinf * t := Real.sq_sqrt hpos.le
  have hπ := Real.pi_pos.ne'
  have hρ' := hρinf.ne'
  have hD' := hDinf.ne'
  have ht' := ht.ne'
  calc 2 * D x * (dZsim (ξ x / Real.sqrt (2 * Dinf * t))
        * (ρ x / ρinf / Real.sqrt (2 * Dinf * t))) ^ 2
      = 2 * (ρ x ^ 2 * D x) * dZsim (ξ x / Real.sqrt (2 * Dinf * t)) ^ 2 / ρinf ^ 2
          / Real.sqrt (2 * Dinf * t) ^ 2 := by ring
    _ = 2 * (ρinf ^ 2 * Dinf)
          * (Real.exp (-(ξ x / Real.sqrt (2 * Dinf * t)) ^ 2) / (2 * Real.pi)) / ρinf ^ 2
          / (2 * Dinf * t) := by
        rw [hchap x, dZsim_sq, hσsq]
    _ = 1 / (2 * Real.pi * t) * Real.exp (-(ξ x / Real.sqrt (2 * Dinf * t)) ^ 2) := by
        field_simp_ring

end MixingLayer

end Flamelet

end PetersTC
