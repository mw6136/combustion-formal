import LawCP.Ch01.Equilibrium

/-!
# Phenomenological kinetics and theories of reaction rates (Law, Sections 2.1–2.2)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The law of mass action, the net rate of reversible reactions, and partial equilibrium
(Section 2.1); the Arrhenius law, collision theory, and transition-state theory (Section 2.2).

## Main results

* `massActionRate` — the law of mass action `ω = k_f ∏ cᵢ^{ν′ᵢ}`, Eq. (2.1.4).
* `net_rate_eq_Kc`, `net_rate_zero_iff` — the net rate in terms of `K_c = k_f/k_b`, and its
  vanishing, Eqs. (2.1.6)–(2.1.9).
* `element_production_zero` — net species production rates of element-conserving reactions
  conserve every element, Eq. (2.1.14).
* `partial_equilibrium_elimination` — the elimination of the rate of a reaction in partial
  equilibrium, Eqs. (2.1.19)–(2.1.21).
* `hasDerivAt_arrhenius`, `arrhenius_unique` — the Arrhenius law `k = A exp(−T_a/T)` and the
  uniqueness of the solutions of `dk/dT = k T_a/T²`, Eqs. (2.2.1)–(2.2.2).
* `hasDerivAt_log_modified_arrhenius` — `d ln k/dT = α/T + T_a/T²` for the modified Arrhenius
  form, Eq. (2.2.3).
* `arrhenius_ratio` — Eq. (2.2.4) with `k_f/k_b`: if `E_{a,b} = E_{a,f} + Q_c`, then
  `k_f/k_b = (A_f/A_b) exp(Q_c/(R° T))`.
* `normalized_arrhenius`, `normalized_arrhenius_le` — the normalized Arrhenius factor
  `exp[Ar(1 − T_max/T)]` and its smallness away from `T_max` at large `Ar`, Eq. (2.2.5) and
  Fig. 2.2.2.
* `first_order_decay_unique` — first-order decay `c(t) = c(0) e^{−kt}`, Eq. (2.2.6) at fixed
  temperature.
* `collision_frequency_factor` — the collision-theory frequency factor
  `A(T) = A° σ² (8π k°T/m)^{1/2}`, Eqs. (2.2.13)–(2.2.15).
* `transition_state_rate`, `eyring_factorization` — the transition-state rate constant
  `k = k₂ K‡_c` and the steric factor `ψ = exp(ΔS°‡/R°)`, Eqs. (2.2.21)–(2.2.35).
-/

noncomputable section

namespace LawCP
namespace Kinetics

/-! ### The law of mass action, Section 2.1 -/

section MassAction

variable {ι : Type*} [Fintype ι]

/-- Eq. (2.1.4): the law of mass action `ω = k_f ∏ cᵢ^{ν′ᵢ}` for the forward reaction (2.1.1). -/
def massActionRate (kf : ℝ) (c ν : ι → ℝ) : ℝ := kf * ∏ i, c i ^ ν i

/-- Eqs. (2.1.2)–(2.1.3): the species rates of a single reaction are `ω̂ᵢ = (ν″ᵢ − ν′ᵢ) ω`, so
`ω̂ᵢ/(ν″ᵢ − ν′ᵢ) = ω̂ⱼ/(ν″ⱼ − ν′ⱼ)`. -/
theorem species_rate_ratio {dνi dνj ω : ℝ} (hi : dνi ≠ 0) (hj : dνj ≠ 0) :
    dνi * ω / dνi = dνj * ω / dνj := by
  field_simp_ring

/-- Eqs. (2.1.6)–(2.1.9): if `k_f/k_b = K_c`, the net rate is
`ω = k_f(∏cᵢ^{ν′ᵢ} − K_c⁻¹ ∏cᵢ^{ν″ᵢ})`. -/
theorem net_rate_eq_Kc {kf kb P1 P2 : ℝ} (hkf : kf ≠ 0) :
    kf * P1 - kb * P2 = kf * (P1 - (kf / kb)⁻¹ * P2) := by
  field_simp_ring

/-- Eq. (2.1.7): the net rate vanishes iff `k_f/k_b = ∏cᵢ^{ν″ᵢ}/∏cᵢ^{ν′ᵢ}`. -/
theorem net_rate_zero_iff {kf kb P1 P2 : ℝ} (hkb : kb ≠ 0) (hP1 : P1 ≠ 0) :
    kf * P1 - kb * P2 = 0 ↔ kf / kb = P2 / P1 := by
  rw [div_eq_div_iff hkb hP1]
  constructor <;> intro h <;> linarith

/-- Eq. (2.1.14) and element conservation: if every reaction `k` conserves every element `j`,
the net production rates `ω̂ᵢ = ∑ₖ (ν″ᵢₖ − ν′ᵢₖ) ωₖ` satisfy `∑ᵢ ηᵢⱼ ω̂ᵢ = 0`. -/
theorem element_production_zero {κ ε : Type*} [Fintype κ] (η : ι → ε → ℝ) (dν : ι → κ → ℝ)
    (hcons : ∀ j k, ∑ i, η i j * dν i k = 0) (ω : κ → ℝ) (j : ε) :
    ∑ i, η i j * (∑ k, dν i k * ω k) = 0 := by
  calc ∑ i, η i j * (∑ k, dν i k * ω k) = ∑ i, ∑ k, η i j * dν i k * ω k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ i, η i j * dν i k * ω k := Finset.sum_comm
    _ = ∑ k, (∑ i, η i j * dν i k) * ω k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
    _ = 0 := by simp [hcons]

end MassAction

/-- Eqs. (2.1.19)–(2.1.21): if reaction 1 is in partial equilibrium, its rate `ω₁` is eliminated
between the equation of the species used to solve it (`dc₁/dt = Δν₁₁ ω₁ + R₁`) and that of any
other species (`dcᵢ/dt = Δνᵢ₁ ω₁ + Rᵢ`), giving `dcᵢ/dt = Rᵢ + (Δνᵢ₁/Δν₁₁)(dc₁/dt − R₁)`. -/
theorem partial_equilibrium_elimination {dc1 dci ω1 dν11 dνi1 R1 Ri : ℝ} (h11 : dν11 ≠ 0)
    (h1 : dc1 = dν11 * ω1 + R1) (hi : dci = dνi1 * ω1 + Ri) :
    dci = Ri + dνi1 / dν11 * (dc1 - R1) := by
  rw [hi, h1]
  field_simp_ring

/-! ### The Arrhenius law, Eqs. (2.2.1)–(2.2.6) -/

/-- Eq. (2.2.2): `k(T) = A exp(−T_a/T)` with the activation temperature `T_a = E_a/R°`. -/
def arrhenius (A Ta T : ℝ) : ℝ := A * Real.exp (-Ta / T)

/-- Eq. (2.2.1): the Arrhenius form satisfies `dk/dT = k T_a/T²`, i.e. `d ln k/dT = E_a/(R° T²)`. -/
theorem hasDerivAt_arrhenius (A Ta : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (arrhenius A Ta) (arrhenius A Ta T * Ta / T ^ 2) T := by
  unfold arrhenius
  have h : HasDerivAt (fun T : ℝ => -Ta / T) (Ta / T ^ 2) T := by
    have h0 := (hasDerivAt_inv hT).const_mul (-Ta)
    have e : (fun T : ℝ => -Ta / T) = fun T => -Ta * T⁻¹ := by
      funext x
      rw [div_eq_mul_inv]
    rw [e]
    exact h0.congr_deriv (by rw [neg_mul_neg, div_eq_mul_inv])
  exact (h.exp.const_mul A).congr_deriv (by ring)

/-- Eqs. (2.2.1)–(2.2.2): with a constant activation energy, every solution of
`dk/dT = k T_a/T²` on an interval of positive temperatures is of Arrhenius form,
`k(T) = A exp(−T_a/T)` with `A = k(T₁) exp(T_a/T₁)`. -/
theorem arrhenius_unique {k : ℝ → ℝ} {Ta T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂)
    (hk : ∀ T ∈ Set.Icc T₁ T₂, HasDerivAt k (k T * Ta / T ^ 2) T) :
    k T₂ = arrhenius (k T₁ * Real.exp (Ta / T₁)) Ta T₂ := by
  have hk' : ∀ T ∈ Set.Icc T₁ T₂, HasDerivAt k (k T * Ta / (1 * T ^ 2)) T := by
    intro T hT
    rw [one_mul]
    exact hk T hT
  have h := Equilibrium.vaporPressure_unique hT₁ h12 hk'
  rw [h]
  unfold Equilibrium.vaporPressure arrhenius
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Eq. (2.2.3): the modified Arrhenius form `k = B T^α exp(−T_a/T)` has
`d ln k/dT = α/T + T_a/T²`, i.e. an effective activation temperature `T_a + αT`. -/
theorem hasDerivAt_log_modified_arrhenius {B α Ta T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    HasDerivAt (fun T => Real.log (B * T ^ α * Real.exp (-Ta / T))) (α / T + Ta / T ^ 2) T := by
  have hf : HasDerivAt (fun T => Real.log B + α * Real.log T + -Ta * T⁻¹)
      (α / T + Ta / T ^ 2) T := by
    have h1 := (Real.hasDerivAt_log hT.ne').const_mul α
    have h2 := (hasDerivAt_inv hT.ne').const_mul (-Ta)
    refine ((h1.const_add (Real.log B)).add h2).congr_deriv ?_
    ring
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with y hy
  have hy' : 0 < y := hy
  have h1 : B * y ^ α ≠ 0 := by positivity
  have h2 : Real.exp (-Ta / y) ≠ 0 := (Real.exp_pos _).ne'
  have h3 : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy' α).ne'
  rw [Real.log_mul h1 h2, Real.log_mul hB.ne' h3, Real.log_rpow hy', Real.log_exp,
    div_eq_mul_inv]

/-- Eq. (2.2.4) with the Arrhenius law: if `E_{a,b} = E_{a,f} + Q_c`, then
`k_f/k_b = (A_f/A_b) exp(Q_c/(R° T))`. Combined with `k_f/k_b = K_c` (Eq. (2.1.8)), an
exothermic reaction (`Q_c > 0`) has its equilibrium shifted toward the products at low `T`. -/
theorem arrhenius_ratio {Af Ab Ef Qc R T : ℝ} (hAb : Ab ≠ 0) :
    Af * Real.exp (-Ef / (R * T)) / (Ab * Real.exp (-(Ef + Qc) / (R * T)))
      = Af / Ab * Real.exp (Qc / (R * T)) := by
  have he : Real.exp (-Ef / (R * T)) = Real.exp (-(Ef + Qc) / (R * T)) * Real.exp (Qc / (R * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have := (Real.exp_pos (-(Ef + Qc) / (R * T))).ne'
  field_simp_ring

/-- Eq. (2.2.5) and Fig. 2.2.2: with the Arrhenius number `Ar = T_a/T_max`,
`exp(−T_a/T)/exp(−T_a/T_max) = exp[Ar(1 − T_max/T)]`. -/
theorem normalized_arrhenius {Ta T Tmax : ℝ} (hTmax : Tmax ≠ 0) (hT : T ≠ 0) :
    Real.exp (-Ta / T) / Real.exp (-Ta / Tmax) = Real.exp (Ta / Tmax * (1 - Tmax / T)) := by
  rw [← Real.exp_sub]
  congr 1
  field_simp_ring

/-- Fig. 2.2.2: for `T ≤ (1 − δ) T_max` the normalized Arrhenius factor is at most
`exp(−Ar δ/(1 − δ))`, which vanishes as `Ar → ∞`: large-activation-energy reactions are frozen
until `T` approaches `T_max`. -/
theorem normalized_arrhenius_le {Ar T Tmax δ : ℝ} (hAr : 0 ≤ Ar) (hT : 0 < T)
    (hδ1 : δ < 1) (hle : T ≤ (1 - δ) * Tmax) :
    Real.exp (Ar * (1 - Tmax / T)) ≤ Real.exp (-(Ar * δ / (1 - δ))) := by
  apply Real.exp_le_exp.mpr
  have h1 : 0 < 1 - δ := by linarith
  have h1' : 1 - δ ≠ 0 := h1.ne'
  have key : 1 - Tmax / T ≤ -(δ / (1 - δ)) := by
    have h2 : Tmax / T ≥ 1 / (1 - δ) := by
      rw [ge_iff_le, div_le_div_iff₀ h1 hT]
      linarith
    have h3 : 1 - 1 / (1 - δ) = -(δ / (1 - δ)) := by
      field_simp_ring
    linarith
  have := mul_le_mul_of_nonneg_left key hAr
  have e : Ar * -(δ / (1 - δ)) = -(Ar * δ / (1 - δ)) := by ring
  linarith

/-- The normalized Arrhenius factor equals one at `T = T_max` and increases with `T`. -/
theorem normalized_arrhenius_mono {Ar T₁ T₂ Tmax : ℝ} (hAr : 0 ≤ Ar) (hTmax : 0 ≤ Tmax)
    (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    Real.exp (Ar * (1 - Tmax / T₁)) ≤ Real.exp (Ar * (1 - Tmax / T₂)) := by
  apply Real.exp_le_exp.mpr
  have h : Tmax / T₂ ≤ Tmax / T₁ := by gcongr
  have := mul_le_mul_of_nonneg_left h hAr
  linarith

/-- Eq. (2.2.6) at fixed temperature: a first-order reaction `dc/dt = −k c` decays as
`c(t) = c(0) e^{−kt}`, and this is its only solution. -/
theorem first_order_decay_unique {c : ℝ → ℝ} {k t : ℝ} (hk : k ≠ 0) (ht : 0 ≤ t)
    (hc : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (-k * c s) s) :
    c t = c 0 * Real.exp (-k * t) := by
  have hc' : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (-k * c s + 0) s := fun s hs => by
    rw [add_zero]
    exact hc s hs
  have h := linear_ode_unique (neg_ne_zero.mpr hk) ht hc'
  rw [h]
  simp

/-! ### Collision theory, Eqs. (2.2.7)–(2.2.16) -/

/-- Eqs. (2.2.13)–(2.2.15): the collision-theory frequency factor. With `Z = πσ²nᵢnⱼ V̄` and the
mean relative speed `V̄ = (8k°T/(π m))^{1/2}`, the factor `π V̄ = (8π k°T/m)^{1/2}` appears in
`A(T) = A° σ² (8π k°T/m)^{1/2}`. -/
theorem collision_frequency_factor {k T m : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (hm : 0 < m) :
    Real.pi * Real.sqrt (8 * k * T / (Real.pi * m)) = Real.sqrt (8 * Real.pi * k * T / m) := by
  have hpi := Real.pi_pos
  have hX : 0 ≤ 8 * k * T / (Real.pi * m) := by positivity
  refine eq_sqrt_of_sq_eq ?_ ?_
  · positivity
  · rw [mul_pow, Real.sq_sqrt hX]
    field_simp_ring

/-- Eq. (2.2.13): with `nᵢ = A° cᵢ` and `ω = Z*/A°`, the reaction rate is
`ω = A° σ² (π V̄) cᵢ cⱼ e^{−E_a/R°T}`. -/
theorem collision_rate {A0 σ V c1 c2 F : ℝ} (hA0 : A0 ≠ 0) :
    Real.pi * σ ^ 2 * (A0 * c1) * (A0 * c2) * V * F / A0
      = A0 * σ ^ 2 * (Real.pi * V) * c1 * c2 * F := by
  field_simp_ring

/-! ### Transition-state theory, Eqs. (2.2.17)–(2.2.35) -/

/-- Eqs. (2.2.21)–(2.2.25): with partial equilibrium `c‡ = K‡_c ∏cⱼ^{ν′ⱼ}` between the reactants
and the activated complex, the reactant consumption `dc_{Rᵢ}/dt = −ν′ᵢ k₂ c‡` has the mass-action
form with `k = k₂ K‡_c`; with `k₂ = k°T/h°` (Eqs. (2.2.26)–(2.2.27)) this is Eq. (2.2.28). -/
theorem transition_state_rate {ν k2 Kc P cdag : ℝ} (hdag : cdag = Kc * P) :
    -ν * k2 * cdag = -ν * (k2 * Kc) * P := by
  rw [hdag]
  ring

/-- Eqs. (2.2.29)–(2.2.35): writing `ΔG°‡ = ΔH°‡ − TΔS°‡`,
`exp(−ΔG°‡/(R°T)) = exp(ΔS°‡/R°) exp(−ΔH°‡/(R°T))`, which identifies `E_a = ΔH°‡` and the steric
factor `ψ = exp(ΔS°‡/R°)`. -/
theorem eyring_factorization {ΔH ΔS R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) :
    Real.exp (-(ΔH - T * ΔS) / (R * T)) = Real.exp (ΔS / R) * Real.exp (-ΔH / (R * T)) := by
  rw [← Real.exp_add]
  congr 1
  field_simp_ring

/-- Eq. (2.2.29): `(R°T)^{−(1 − n)} = (R°T)^{n − 1}`. -/
theorem rpow_neg_one_sub {RT n : ℝ} : RT ^ (-(1 - n)) = RT ^ (n - 1) := by
  congr 1
  ring

end Kinetics
end LawCP
