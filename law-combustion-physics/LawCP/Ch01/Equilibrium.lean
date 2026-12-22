import LawCP.Basic

/-!
# Chemical equilibrium (Law, Section 1.2)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The first and second laws, the thermodynamic functions along a path, the equilibrium criterion,
phase equilibrium and the Clapeyron relation, equilibrium constants (also with condensed
phases), element conservation, and the restricted equilibrium of the hydrogen–oxygen system.

## Main results

* `dE_le` — the first and second laws give `dE ≤ T dS − p dV`, Eqs. (1.2.1)–(1.2.4).
* `enthalpy_differential`, `helmholtz_differential`, `gibbs_differential` — the differentials of
  `H`, `A`, and `G`, Eqs. (1.2.6)–(1.2.9), along any differentiable path.
* `equilibrium_criterion` — the equilibrium criterion `∑ μᵢ (ν″ᵢ − ν′ᵢ) = 0`,
  Eqs. (1.2.12)–(1.2.17).
* `clapeyron`, `clapeyron_heat`, `clausius_clapeyron_slope` — the Clapeyron relation and its
  Clausius–Clapeyron form `dp/dT = p q̄_v/(R° T²)`, Eqs. (1.2.22)–(1.2.26).
* `hasDerivAt_vaporPressure`, `vaporPressure_unique`, `inv_boiling_temperature` — the vapor
  pressure of Eq. (1.2.28) solves Eq. (1.2.26) and is its only solution; with the normal boiling
  point as reference it gives `1/T = 1/T_b − (R°/q̄_v) ln p`.
* `equilibrium_iff_prod_eq_Kp` — for ideal gases the equilibrium criterion holds iff
  `∏ pᵢ^(ν″ᵢ − ν′ᵢ) = K_p(T)`, Eqs. (1.2.29)–(1.2.31).
* `Kp_eq_prod_formation`, `logb_Kp` — `K_p` as the product of the equilibrium constants of
  formation, Eqs. (1.2.33)–(1.2.35).
* `prod_pressure_eq`, `Kc_eq` — `K_c = K_p (R° T)^(−∑(ν″ᵢ − ν′ᵢ))`, Eq. (1.2.36).
* `equilibrium_condensed_iff` — equilibrium with condensed species, Eqs. (1.2.37)–(1.2.41).
* `element_conservation` — the compositions reached by element-conserving reactions keep their
  element totals, Eq. (1.2.44).
* `HOreactions_conserve`, `HOreactions_eq_comb`, `HOreduced_eq_comb`, `HOreduced_independent` —
  the restricted-equilibrium example of Eqs. (1.2.46)–(1.2.47): both reaction sets conserve O
  and H and span the same reactions, of which four are independent (`K = 4`, Eq. (1.2.45)).

## Notation

Stoichiometric coefficients enter through `dν = ν″ − ν′`; partial pressures are in atmospheres,
with the standard-state pressure `p° = 1` [atm].
-/

noncomputable section

namespace LawCP
namespace Equilibrium

/-! ### First and second laws, Eqs. (1.2.1)–(1.2.4) -/

/-- Eqs. (1.2.1)–(1.2.4): the first law `δQ = dE + δW` (1.2.1) with `δW = p dV`, and
`T dS ≥ δQ`, give `dE ≤ T dS − p dV`. -/
theorem dE_le {δQ dE p dV T dS : ℝ} (h1 : δQ = dE + p * dV) (h2 : δQ ≤ T * dS) :
    dE ≤ T * dS - p * dV := by
  linarith

/-! ### Thermodynamic functions along a path, Eqs. (1.2.6)–(1.2.10)

A path is parametrized by `τ`; `E, S, V, p, T` are functions of `τ` and `dS, dV, dp, dT, dNᵢ`
are their derivatives at `τ`. -/

section Potentials

variable {k : ℕ} {E S V p T : ℝ → ℝ} {μ dN : Fin k → ℝ} {τ dS dV dp dT : ℝ}

/-- Eq. (1.2.7): if `dE = T dS − p dV + ∑ μᵢ dNᵢ` (Eq. (1.2.6)), then `H = E + pV` has
`dH = T dS + V dp + ∑ μᵢ dNᵢ`. -/
theorem enthalpy_differential (hE : HasDerivAt E (T τ * dS - p τ * dV + ∑ i, μ i * dN i) τ)
    (hp : HasDerivAt p dp τ) (hV : HasDerivAt V dV τ) :
    HasDerivAt (fun t => E t + p t * V t) (T τ * dS + V τ * dp + ∑ i, μ i * dN i) τ :=
  (hE.add (hp.mul hV)).congr_deriv (by ring)

/-- Eq. (1.2.8): `A = E − TS` has `dA = −S dT − p dV + ∑ μᵢ dNᵢ`. -/
theorem helmholtz_differential (hE : HasDerivAt E (T τ * dS - p τ * dV + ∑ i, μ i * dN i) τ)
    (hT : HasDerivAt T dT τ) (hS : HasDerivAt S dS τ) :
    HasDerivAt (fun t => E t - T t * S t) (-S τ * dT - p τ * dV + ∑ i, μ i * dN i) τ :=
  (hE.sub (hT.mul hS)).congr_deriv (by ring)

/-- Eq. (1.2.9): `G = E + pV − TS` has `dG = −S dT + V dp + ∑ μᵢ dNᵢ`. -/
theorem gibbs_differential (hE : HasDerivAt E (T τ * dS - p τ * dV + ∑ i, μ i * dN i) τ)
    (hp : HasDerivAt p dp τ) (hV : HasDerivAt V dV τ) (hT : HasDerivAt T dT τ)
    (hS : HasDerivAt S dS τ) :
    HasDerivAt (fun t => E t + p t * V t - T t * S t)
      (-S τ * dT + V τ * dp + ∑ i, μ i * dN i) τ :=
  ((hE.add (hp.mul hV)).sub (hT.mul hS)).congr_deriv (by ring)

end Potentials

/-! ### The equilibrium criterion, Eqs. (1.2.11)–(1.2.17) -/

/-- Eq. (1.2.15): for the reaction (1.2.13), element conservation (1.2.14) gives
`dNᵢ = (ν″ᵢ − ν′ᵢ) dξ`, so `∑ μᵢ dNᵢ = (∑ μᵢ (ν″ᵢ − ν′ᵢ)) dξ`. -/
theorem sum_mu_dN {k : ℕ} (μ dν : Fin k → ℝ) (dξ : ℝ) :
    ∑ i, μ i * (dν i * dξ) = (∑ i, μ i * dν i) * dξ := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Eqs. (1.2.16)–(1.2.17): if `∑ μᵢ dNᵢ = 0` for a nonzero reaction increment `dξ`, then
`∑ μᵢ (ν″ᵢ − ν′ᵢ) = 0`. -/
theorem equilibrium_criterion {k : ℕ} {μ dν : Fin k → ℝ} {dξ : ℝ} (hξ : dξ ≠ 0)
    (h : ∑ i, μ i * (dν i * dξ) = 0) : ∑ i, μ i * dν i = 0 := by
  rw [sum_mu_dN] at h
  exact (mul_eq_zero.mp h).resolve_right hξ

/-! ### Phase equilibrium and the Clapeyron relation, Eqs. (1.2.18)–(1.2.28) -/

/-- Eqs. (1.2.22)–(1.2.23): if both phases obey `dμ = −s dT + v dp` (molar Gibbs–Duhem) with
the same `dμ` (Eq. (1.2.19)), then `dp/dT = (s_g − s_ℓ)/(v_g − v_ℓ)`. -/
theorem clapeyron {dμ dT dp sl sg vl vg : ℝ} (hl : dμ = -sl * dT + vl * dp)
    (hg : dμ = -sg * dT + vg * dp) (hv : vg - vl ≠ 0) (hT : dT ≠ 0) :
    dp / dT = (sg - sl) / (vg - vl) := by
  rw [div_eq_div_iff hT hv]
  linear_combination hl - hg

/-- Eq. (1.2.24): with `ḡ = h̄ − T s̄`, `s̄_g − s̄_ℓ = (h̄_g − h̄_ℓ)/T − (ḡ_g − ḡ_ℓ)/T`. -/
theorem entropy_difference {T hl hg sl sg : ℝ} (hT : T ≠ 0) :
    sg - sl = (hg - hl) / T - ((hg - T * sg) - (hl - T * sl)) / T := by
  field_simp_ring

/-- Eq. (1.2.25): at phase equilibrium `ḡ_g = ḡ_ℓ`, so `dp/dT = q̄/(T(v̄_g − v̄_ℓ))` with the heat
of transition `q̄ = h̄_g − h̄_ℓ`. -/
theorem clapeyron_heat {dμ dT dp sl sg vl vg hl hg T : ℝ} (hl' : dμ = -sl * dT + vl * dp)
    (hg' : dμ = -sg * dT + vg * dp) (hv : vg - vl ≠ 0) (hdT : dT ≠ 0) (hT : T ≠ 0)
    (hgibbs : hg - T * sg = hl - T * sl) :
    dp / dT = (hg - hl) / (T * (vg - vl)) := by
  rw [clapeyron hl' hg' hv hdT]
  have hs : sg - sl = (hg - hl) / T := by
    rw [eq_div_iff hT]
    linear_combination -hgibbs
  rw [hs, div_div]

/-- Eq. (1.2.26): neglecting the condensed-phase volume (`v̄_ℓ = 0`) and using `v̄_g = R° T/p`,
Eq. (1.2.25) becomes `dp/dT = p q̄_v/(R° T²)`. -/
theorem clausius_clapeyron_slope {q T R p : ℝ} (hT : T ≠ 0) (hR : R ≠ 0) (hp : p ≠ 0) :
    q / (T * (R * T / p - 0)) = p * q / (R * T ^ 2) := by
  field_simp_ring

/-- Eq. (1.2.28): the vapor pressure `p = p_ref exp(−(q̄_v/R°)(1/T − 1/T_ref))` for constant
`q̄_v`. -/
def vaporPressure (pref qv R Tref T : ℝ) : ℝ := pref * Real.exp (-(qv / R) * (T⁻¹ - Tref⁻¹))

theorem vaporPressure_ref (pref qv R Tref : ℝ) : vaporPressure pref qv R Tref Tref = pref := by
  unfold vaporPressure
  simp

/-- Eq. (1.2.28) solves the Clausius–Clapeyron equation (1.2.26). -/
theorem hasDerivAt_vaporPressure (pref qv R Tref : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (vaporPressure pref qv R Tref)
      (vaporPressure pref qv R Tref T * qv / (R * T ^ 2)) T := by
  unfold vaporPressure
  have h1 := (((hasDerivAt_inv hT).sub_const Tref⁻¹).const_mul (-(qv / R))).exp.const_mul pref
  refine h1.congr_deriv ?_
  ring

/-- Eq. (1.2.27) with constant `q̄_v`: every solution of `dp/dT = p q̄_v/(R° T²)` on an interval
`[T₁, T₂]` of positive temperatures is the exponential (1.2.28) through its value at `T₁`. -/
theorem vaporPressure_unique {p : ℝ → ℝ} {qv R T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂)
    (hp : ∀ T ∈ Set.Icc T₁ T₂, HasDerivAt p (p T * qv / (R * T ^ 2)) T) :
    p T₂ = vaporPressure (p T₁) qv R T₁ T₂ := by
  have hf : ∀ T ∈ Set.Icc T₁ T₂,
      HasDerivAt (fun T => p T * Real.exp ((qv / R) * (T⁻¹ - T₁⁻¹))) 0 T := by
    intro T hT
    have hT0 : T ≠ 0 := (lt_of_lt_of_le hT₁ hT.1).ne'
    have h1 := (((hasDerivAt_inv hT0).sub_const T₁⁻¹).const_mul (qv / R)).exp
    refine ((hp T hT).mul h1).congr_deriv ?_
    ring
  have h := eq_of_hasDerivAt_zero h12 hf
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  unfold vaporPressure
  rw [h, mul_assoc, ← Real.exp_add]
  have e : qv / R * (T₂⁻¹ - T₁⁻¹) + -(qv / R) * (T₂⁻¹ - T₁⁻¹) = 0 := by ring
  rw [e, Real.exp_zero, mul_one]

/-- Eq. (1.2.28) with the normal boiling point as reference (`p_ref = 1` [atm] at `T_b`): the
boiling temperature `T` at pressure `p` satisfies `1/T = 1/T_b − (R°/q̄_v) ln p`. This is the
relation used in Problem 6.14 for the boiling point of water at 5 [atm]. -/
theorem inv_boiling_temperature {p qv R Tb T : ℝ} (hqv : qv ≠ 0) (hR : R ≠ 0)
    (h : p = vaporPressure 1 qv R Tb T) :
    T⁻¹ = Tb⁻¹ - (R / qv) * Real.log p := by
  rw [h]
  unfold vaporPressure
  rw [one_mul, Real.log_exp]
  have hk : R / qv * (qv / R) = 1 := by field_simp_ring
  linear_combination (Tb⁻¹ - T⁻¹) * hk

/-! ### Equilibrium constants, Eqs. (1.2.29)–(1.2.36) -/

section Constants

variable {ι : Type*} [Fintype ι]

/-- Eq. (1.2.31): `K_p(T) = exp(−∑(ν″ᵢ − ν′ᵢ) μᵢ°(T)/(R° T))`. -/
def Kp (R T : ℝ) (dν μ0 : ι → ℝ) : ℝ := Real.exp (-(∑ i, dν i * μ0 i) / (R * T))

/-- Eqs. (1.2.29)–(1.2.30): for ideal gases with `μᵢ = μᵢ° + R° T ln pᵢ`, the equilibrium
criterion `∑(ν″ᵢ − ν′ᵢ) μᵢ = 0` holds iff `∏ pᵢ^(ν″ᵢ − ν′ᵢ) = K_p(T)`. -/
theorem equilibrium_iff_prod_eq_Kp {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {dν μ0 p : ι → ℝ}
    (hp : ∀ i, 0 < p i) :
    ∑ i, dν i * (μ0 i + R * T * Real.log (p i)) = 0 ↔ ∏ i, p i ^ dν i = Kp R T dν μ0 := by
  rw [prod_rpow_eq_exp_sum Finset.univ (fun i _ => hp i), Kp, Real.exp_eq_exp]
  have hRT : R * T ≠ 0 := by positivity
  have hsplit : ∑ i, dν i * (μ0 i + R * T * Real.log (p i))
      = ∑ i, dν i * μ0 i + R * T * ∑ i, dν i * Real.log (p i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, eq_div_iff hRT]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Eq. (1.2.33): the equilibrium constant of the formation reaction (1.2.32) of species `i` from
its elements in their standard states, `K°_{p,i} = exp(−μᵢ°/(R° T))`. -/
def Kformation (R T μ0 : ℝ) : ℝ := Real.exp (-μ0 / (R * T))

theorem Kformation_pos (R T μ0 : ℝ) : 0 < Kformation R T μ0 := Real.exp_pos _

/-- Eq. (1.2.34): `K_p = ∏ (K°_{p,i})^(ν″ᵢ − ν′ᵢ)`. -/
theorem Kp_eq_prod_formation (R T : ℝ) (dν μ0 : ι → ℝ) :
    Kp R T dν μ0 = ∏ i, Kformation R T (μ0 i) ^ dν i := by
  rw [prod_rpow_eq_exp_sum Finset.univ (fun i _ => Kformation_pos R T (μ0 i))]
  unfold Kp Kformation
  congr 1
  have e : ∀ i, dν i * Real.log (Real.exp (-μ0 i / (R * T))) = -(dν i * μ0 i) / (R * T) := by
    intro i
    rw [Real.log_exp]
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Eq. (1.2.35): `log₁₀ K_p = ∑ (ν″ᵢ − ν′ᵢ) log₁₀ K°_{p,i}`. -/
theorem logb_Kp (R T : ℝ) (dν μ0 : ι → ℝ) :
    Real.logb 10 (Kp R T dν μ0) = ∑ i, dν i * Real.logb 10 (Kformation R T (μ0 i)) := by
  rw [Kp_eq_prod_formation, Real.logb,
    log_prod_rpow Finset.univ (fun i _ => Kformation_pos R T (μ0 i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb]
  ring

/-- The worked example of Section 1.2.5: for `CO₂ + H₂ ⇌ CO + H₂O` at 1000 [K], Table 1.2 gives
`log₁₀ K_p = −20.680 − 0 + 10.459 + 10.062 = −0.159`. -/
theorem water_gas_shift_log10_Kp_1000K :
    -(20680 : ℝ) / 1000 - 0 + 10459 / 1000 + 10062 / 1000 = -159 / 1000 := by
  norm_num

/-- Eq. (1.2.36): with `pᵢ = cᵢ R° T`,
`∏ pᵢ^(ν″ᵢ − ν′ᵢ) = (∏ cᵢ^(ν″ᵢ − ν′ᵢ)) (R° T)^(∑(ν″ᵢ − ν′ᵢ))`. -/
theorem prod_pressure_eq (c dν : ι → ℝ) {RT : ℝ} (hRT : 0 < RT) (hc : ∀ i, 0 < c i) :
    ∏ i, (c i * RT) ^ dν i = (∏ i, c i ^ dν i) * RT ^ (∑ i, dν i) := by
  rw [prod_rpow_eq_exp_sum Finset.univ (fun i _ => mul_pos (hc i) hRT),
    prod_rpow_eq_exp_sum Finset.univ (fun i _ => hc i), Real.rpow_def_of_pos hRT,
    ← Real.exp_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (hc i).ne' hRT.ne']
  ring

/-- Eq. (1.2.36): `K_c = K_p (R° T)^(−∑(ν″ᵢ − ν′ᵢ))`. -/
theorem Kc_eq (c dν : ι → ℝ) {RT K : ℝ} (hRT : 0 < RT) (hc : ∀ i, 0 < c i)
    (hK : ∏ i, (c i * RT) ^ dν i = K) :
    ∏ i, c i ^ dν i = K * RT ^ (-(∑ i, dν i)) := by
  rw [← hK, prod_pressure_eq c dν hRT hc, mul_assoc, ← Real.rpow_add hRT]
  simp

/-! ### Condensed phases, Eqs. (1.2.37)–(1.2.41) -/

/-- Eqs. (1.2.37)–(1.2.41): when some species `j ∈ κ` are condensed (as solid carbon in the
example (1.2.37)), their chemical potentials
are their standard values `μⱼ°` (insensitive to pressure), so they enter `K′_p` but contribute
no partial pressure: the equilibrium criterion holds iff
`∏_{gases} pᵢ^(ν″ᵢ − ν′ᵢ) = exp(−(∑_{gases} + ∑_{condensed})(ν″ − ν′)μ°/(R° T))`. -/
theorem equilibrium_condensed_iff {κ : Type*} [Fintype κ] {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) {dν μ0 p : ι → ℝ} {dνc μc : κ → ℝ} (hp : ∀ i, 0 < p i) :
    ∑ i, dν i * (μ0 i + R * T * Real.log (p i)) + ∑ j, dνc j * μc j = 0 ↔
      ∏ i, p i ^ dν i
        = Real.exp (-(∑ i, dν i * μ0 i + ∑ j, dνc j * μc j) / (R * T)) := by
  rw [prod_rpow_eq_exp_sum Finset.univ (fun i _ => hp i), Real.exp_eq_exp]
  have hRT : R * T ≠ 0 := by positivity
  have hsplit : ∑ i, dν i * (μ0 i + R * T * Real.log (p i))
      = ∑ i, dν i * μ0 i + R * T * ∑ i, dν i * Real.log (p i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, eq_div_iff hRT]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-! ### Element conservation, Eq. (1.2.44) -/

/-- Eq. (1.2.44): if every reaction `k` conserves every element `j`,
`∑ᵢ ηᵢⱼ (ν″ᵢₖ − ν′ᵢₖ) = 0`, then every composition reachable by the reactions,
`Nᵢ = Nᵢ⁰ + ∑ₖ (ν″ᵢₖ − ν′ᵢₖ) ξₖ`, has the same element totals `∑ᵢ ηᵢⱼ Nᵢ = N_{j,0}`. -/
theorem element_conservation {κ ε : Type*} [Fintype κ] (η : ι → ε → ℝ) (dν : ι → κ → ℝ)
    (hcons : ∀ j k, ∑ i, η i j * dν i k = 0) (N0 : ι → ℝ) (ξ : κ → ℝ) (j : ε) :
    ∑ i, η i j * (N0 i + ∑ k, dν i k * ξ k) = ∑ i, η i j * N0 i := by
  have hzero : ∑ i, η i j * (∑ k, dν i k * ξ k) = 0 := by
    calc ∑ i, η i j * (∑ k, dν i k * ξ k) = ∑ i, ∑ k, η i j * dν i k * ξ k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ i, η i j * dν i k * ξ k := Finset.sum_comm
      _ = ∑ k, (∑ i, η i j * dν i k) * ξ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
      _ = 0 := by simp [hcons]
  calc ∑ i, η i j * (N0 i + ∑ k, dν i k * ξ k)
      = ∑ i, η i j * N0 i + ∑ i, η i j * (∑ k, dν i k * ξ k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, η i j * N0 i := by rw [hzero, add_zero]

end Constants

/-! ### Restricted equilibrium: the hydrogen–oxygen example, Eqs. (1.2.45)–(1.2.47)

Species are ordered `O, H, O₂, H₂, OH, H₂O`; a reaction is the vector `ν″ − ν′`. -/

/-- The five reactions of Section 1.2.9: `H₂ + O₂ ⇌ 2OH`, `2H₂ + O₂ ⇌ 2H₂O`, `H₂ ⇌ 2H`,
`O₂ ⇌ 2O`, `H + OH ⇌ H₂ + O`. -/
def HOreactions : Fin 5 → Fin 6 → ℤ :=
  ![![0, 0, -1, -1, 2, 0], ![0, 0, -1, -2, 0, 2], ![0, 2, 0, -1, 0, 0], ![2, 0, -1, 0, 0, 0],
    ![1, -1, 0, 1, -1, 0]]

/-- The equivalent set (1.2.46): `O₂ ⇌ 2O`, `H₂ ⇌ 2H`, `OH ⇌ O + H`, `H₂O ⇌ O + 2H`. -/
def HOreduced : Fin 4 → Fin 6 → ℤ :=
  ![![2, 0, -1, 0, 0, 0], ![0, 2, 0, -1, 0, 0], ![1, 1, 0, 0, -1, 0], ![1, 2, 0, 0, 0, -1]]

/-- Numbers of O and H atoms in each species (the element matrix of Eq. (1.2.47)). -/
def HOatoms : Fin 2 → Fin 6 → ℤ := ![![1, 0, 2, 0, 1, 1], ![0, 1, 0, 2, 1, 2]]

/-- Every reaction of both sets conserves O and H atoms. -/
theorem HOreactions_conserve : ∀ r j, ∑ i, HOatoms j i * HOreactions r i = 0 := by
  decide

theorem HOreduced_conserve : ∀ r j, ∑ i, HOatoms j i * HOreduced r i = 0 := by
  decide

/-- Coefficients expressing each original reaction in the reduced set. -/
def HOcomb : Fin 5 → Fin 4 → ℤ :=
  ![![1, 1, -2, 0], ![1, 2, 0, -2], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, -1, 1, 0]]

/-- Each of the five original reactions is an integer combination of the four reactions of
(1.2.46). -/
theorem HOreactions_eq_comb : ∀ r i, HOreactions r i = ∑ s, HOcomb r s * HOreduced s i := by
  decide

/-- Coefficients expressing twice each reduced reaction in the original set; for example
`2(H₂O ⇌ O + 2H) = −(2H₂ + O₂ ⇌ 2H₂O) + 2(H₂ ⇌ 2H) + (O₂ ⇌ 2O)`. -/
def HOcomb' : Fin 4 → Fin 5 → ℤ :=
  ![![0, 0, 0, 2, 0], ![0, 0, 2, 0, 0], ![0, 0, 2, 0, 2], ![0, -1, 2, 1, 0]]

/-- Each reduced reaction is a rational combination of the originals, so the two sets span the
same reactions (the matrix of the original set has rank 4). -/
theorem HOreduced_eq_comb : ∀ s i, 2 * HOreduced s i = ∑ r, HOcomb' s r * HOreactions r i := by
  decide

/-- The four reactions of (1.2.46) are linearly independent: each is the only one involving
O₂, H₂, OH, or H₂O respectively. Hence `K = 4` and, with `L = 2` elements, `N = K + L = 6`
(Eq. (1.2.45)). -/
theorem HOreduced_independent (a : Fin 4 → ℤ) (h : ∀ i, ∑ s, a s * HOreduced s i = 0) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  rw [Fin.sum_univ_four] at h2 h3 h4 h5
  have e2 : HOreduced 0 2 = -1 ∧ HOreduced 1 2 = 0 ∧ HOreduced 2 2 = 0 ∧ HOreduced 3 2 = 0 := by
    decide
  have e3 : HOreduced 0 3 = 0 ∧ HOreduced 1 3 = -1 ∧ HOreduced 2 3 = 0 ∧ HOreduced 3 3 = 0 := by
    decide
  have e4 : HOreduced 0 4 = 0 ∧ HOreduced 1 4 = 0 ∧ HOreduced 2 4 = -1 ∧ HOreduced 3 4 = 0 := by
    decide
  have e5 : HOreduced 0 5 = 0 ∧ HOreduced 1 5 = 0 ∧ HOreduced 2 5 = 0 ∧ HOreduced 3 5 = -1 := by
    decide
  rw [e2.1, e2.2.1, e2.2.2.1, e2.2.2.2] at h2
  rw [e3.1, e3.2.1, e3.2.2.1, e3.2.2.2] at h3
  rw [e4.1, e4.2.1, e4.2.2.1, e4.2.2.2] at h4
  rw [e5.1, e5.2.1, e5.2.2.1, e5.2.2.2] at h5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Equilibrium
end LawCP
