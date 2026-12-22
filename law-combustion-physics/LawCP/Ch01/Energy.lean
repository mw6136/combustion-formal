import LawCP.Basic

/-!
# Energy conservation and the adiabatic flame temperature (Law, Section 1.4)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Heats of formation and reaction, the van 't Hoff equation, sensible enthalpy and heat
capacities, energy conservation, and the adiabatic flame temperature, with the numerical
examples of the section checked in exact rational arithmetic.

## Main results

* `formation_energy_eq` — the heat of formation at constant volume,
  `ē° = h̄° − R° T°(1 − ∑ⱼ ν′ᵢⱼ)`, from `E = H − N R° T`, Eq. (1.4.2).
* `heatOfReaction` — the heat of reaction `q̄_p = ∑(ν″ᵢ − ν′ᵢ) h̄ᵢ°`, Eq. (1.4.3), with the
  book's numerical examples and a consistency check of Table 1.4 against Table 1.3 that finds a
  misprint in the acetylene entry (`table14_acetylene_corrigendum`; see the corrigendum in the
  README).
* `vant_hoff`, `vant_hoff_inv` — the van 't Hoff equation, `d ln K_p/dT = q̄_p/(R° T²)` or
  `R° d ln K_p/d(1/T) = −q̄_p`, Eqs. (1.4.4)–(1.4.6).
* `hasDerivAt_sensible`, `sensible_const_cp`, `cp_eq_cv_add_R` — the sensible enthalpy
  `h̄ˢ(T; T°) = ∫_{T°}^T c̄_p dT` and `c̄_p = c̄_v + R°`, Eqs. (1.4.10)–(1.4.15).
* `energy_balance_iff` — conservation of total enthalpy: the chemical heat release equals the
  gain in sensible enthalpy, Eqs. (1.4.16)–(1.4.18).
* `adiabatic_temperature_exists_unique` — the adiabatic flame temperature of a frozen product
  mixture exists and is unique (Section 1.4.6).
* `heatOfReaction_at` — the heat of reaction at another temperature (Problem 1.9).
* `CO_dissociation_Kp` — the equilibrium constant of `CO₂ ⇌ CO + ½O₂` in the products of
  `φCO + ½(O₂ + 3.76N₂)`, Eqs. (1.4.22)–(1.4.23).
* `hasDerivAt_div_logDeriv` — the linearization `δT_ad/T_ad ≈ δq_p/q_p − δc_{p,2}/c_{p,2}`
  (Section 1.4.6).
-/

noncomputable section

namespace LawCP
namespace Energy

/-! ### Heats of formation and reaction, Eqs. (1.4.1)–(1.4.3) -/

/-- Eq. (1.4.2): in the formation reaction (1.4.1) at `T°`, one mole of the gaseous species is
formed from `∑ⱼ ν′ᵢⱼ` moles of gaseous elements (condensed elements contribute no `N R° T`).
Since `E = H − N R° T` for ideal gases, the heats of formation at constant volume, `ē° = ΔE`, and
at constant pressure, `h̄° = ΔH`, satisfy `ē° = h̄° − R° T°(1 − ∑ⱼ ν′ᵢⱼ)`. -/
theorem formation_energy_eq {Ep Er Hp Hr R T0 sumν : ℝ} (hp : Ep = Hp - 1 * R * T0)
    (hr : Er = Hr - sumν * R * T0) :
    Ep - Er = (Hp - Hr) - R * T0 * (1 - sumν) := by
  rw [hp, hr]
  ring

/-- For `C(gr) + O₂ → CO₂` the work term vanishes (`1 − ∑ν′ = 0`); for `C(gr) + ½O₂ → CO` it is
`½ R° T°`. -/
theorem formation_work_terms : (1 : ℝ) - 1 = 0 ∧ (1 : ℝ) - 1 / 2 = 1 / 2 := by
  constructor <;> norm_num

variable {ι : Type*} [Fintype ι]

/-- Eq. (1.4.3): the heat of reaction `q̄_p = ∑(ν″ᵢ − ν′ᵢ) h̄ᵢ°`. -/
def heatOfReaction (dν h0 : ι → ℝ) : ℝ := ∑ i, dν i * h0 i

/-- Section 1.4.2: the bond-energy estimate for `C₂H₄ + H₂ → C₂H₆` (break C=C and H–H, form C–C
and two C–H) is `85.5 + 2(98.1) − 145.0 − 104.2 = 32.5` [kcal/mol], against
`12.5 − (−20.2) = 32.7` [kcal/mol] from the heats of formation of Table 1.3. -/
theorem ethylene_hydrogenation :
    (855 : ℝ) / 10 + 2 * (981 / 10) - 1450 / 10 - 1042 / 10 = 325 / 10 ∧
      (125 : ℝ) / 10 - (-202 / 10) = 327 / 10 := by
  constructor <;> norm_num

/-- Eqs. (1.4.19)–(1.4.20): with Table 1.3, the heats of combustion of ethane and ethylene are
`2(−94.0) + 3(−57.8) − (−20.2) = −341.2` and
`2(−94.0) + 2(−57.8) − 12.5 = −316.1` [kcal/mol]. -/
theorem ethane_ethylene_combustion :
    2 * (-(940 : ℝ) / 10) + 3 * (-578 / 10) - (-202 / 10) = -3412 / 10 ∧
      2 * (-(940 : ℝ) / 10) + 2 * (-578 / 10) - 125 / 10 = -3161 / 10 := by
  constructor <;> norm_num

/-- Table 1.4 is computed from formation enthalpies with `h̄°(CO₂) = −94.05` and
`h̄°(H₂O, g) = −57.80` [kcal/mol]; for example methane gives
`94.05 + 2(57.80) − 17.8 = 191.85` and ethylene `2(94.05) + 2(57.80) + 12.5 = 316.20`, as printed.
The same data give `2(94.05) + 57.80 + 54.5 = 300.40` [kcal/mol] for acetylene. -/
theorem table14_consistency :
    (9405 : ℝ) / 100 + 2 * (5780 / 100) - 178 / 10 = 19185 / 100 ∧
      2 * ((9405 : ℝ) / 100) + 2 * (5780 / 100) + 125 / 10 = 31620 / 100 ∧
      2 * ((9405 : ℝ) / 100) + 5780 / 100 + 545 / 10 = 30040 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **Misprint in Table 1.4.** The acetylene entry is printed as 2300.40 [kcal/mol] and
88,348.2 [cal/g]; the per-gram value is the printed molar value divided by `W = 26.04`, so the
misprint propagated. The formation enthalpies give 300.40 [kcal/mol] (above), i.e. about
11,537 [cal/g]. -/
theorem table14_acetylene_corrigendum :
    (30040 : ℝ) / 100 ≠ 230040 / 100 ∧
      11530 < (30040 : ℝ) / 100 / (26038 / 1000) * 1000 ∧
      (30040 : ℝ) / 100 / (26038 / 1000) * 1000 < 11540 ∧
      88340 < (230040 : ℝ) / 100 / (26038 / 1000) * 1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### The van 't Hoff equation, Eqs. (1.4.4)–(1.4.6) -/

/-- Eqs. (1.4.4)–(1.4.6). Write `ln K_p(T) = −∑ dνᵢ (h̄ᵢ°(T) − T s̄ᵢ°(T))/(R° T)` (Eq. (1.4.4)) and
suppose `dh̄ᵢ°/dT = T ds̄ᵢ°/dT` (constant pressure). Then
`d ln K_p/dT = q̄_p(T)/(R° T²)` with `q̄_p = ∑ dνᵢ h̄ᵢ°`. -/
theorem vant_hoff {h s : ι → ℝ → ℝ} {h' s' : ι → ℝ} {dν : ι → ℝ} {R T : ℝ} (hR : R ≠ 0)
    (hT : T ≠ 0) (hh : ∀ i, HasDerivAt (h i) (h' i) T) (hs : ∀ i, HasDerivAt (s i) (s' i) T)
    (hgibbs : ∀ i, h' i = T * s' i) :
    HasDerivAt (fun T => -(∑ i, dν i * (h i T - T * s i T)) / (R * T))
      ((∑ i, dν i * h i T) / (R * T ^ 2)) T := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun T => dν i * (h i T - T * s i T))
      (dν i * (h' i - (1 * s i T + T * s' i))) T := fun i _ =>
    ((hh i).sub ((hasDerivAt_id' T).mul (hs i))).const_mul (dν i)
  have hsum := HasDerivAt.sum hterm
  have hden : HasDerivAt (fun T => R * T) (R * 1) T := (hasDerivAt_id' T).const_mul R
  have hRT : R * T ≠ 0 := mul_ne_zero hR hT
  have hq := hsum.neg.div hden hRT
  refine hq.congr_deriv ?_
  have hF' : ∑ i, dν i * (h' i - (1 * s i T + T * s' i)) = -∑ i, dν i * s i T := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgibbs i]
    ring
  have hF : ∑ i, dν i * (h i T - T * s i T) = ∑ i, dν i * h i T - T * ∑ i, dν i * s i T := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hF', hF]
  field_simp_ring

/-- Eq. (1.4.6): equivalently, `R° d ln K_p/d(1/T) = −q̄_p`. -/
theorem vant_hoff_inv {L : ℝ → ℝ} {q R T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hL : HasDerivAt L (q / (R * T ^ 2)) T) :
    HasDerivAt (fun u => L u⁻¹) (-q / R) T⁻¹ := by
  have hL' : HasDerivAt L (q / (R * T ^ 2)) (T⁻¹)⁻¹ := by rwa [inv_inv]
  have h := hL'.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero hT))
  refine h.congr_deriv ?_
  field_simp_ring

/-! ### Sensible enthalpy and heat capacities, Eqs. (1.4.7)–(1.4.15) -/

/-- Eqs. (1.4.13)–(1.4.14): the sensible enthalpy `h̄ˢ(T; T°) = ∫_{T°}^T c̄_p dT` has derivative
`c̄_p(T)` and vanishes at `T°`. -/
theorem hasDerivAt_sensible {cp : ℝ → ℝ} (hcp : Continuous cp) (T0 T : ℝ) :
    HasDerivAt (fun T => ∫ t in T0..T, cp t) (cp T) T :=
  (hcp.integral_hasStrictDerivAt T0 T).hasDerivAt

theorem sensible_at_reference (cp : ℝ → ℝ) (T0 : ℝ) : ∫ t in T0..T0, cp t = 0 :=
  intervalIntegral.integral_same

/-- With a constant heat capacity, `h̄ˢ(T; T°) = c̄_p (T − T°)`. -/
theorem sensible_const_cp (cp T0 T : ℝ) : ∫ _ in T0..T, cp = cp * (T - T0) := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Eq. (1.4.15): for an ideal gas `h̄ˢ = ēˢ + R° T` (Eq. (1.4.11)), so `c̄_p = c̄_v + R°`. -/
theorem cp_eq_cv_add_R {es : ℝ → ℝ} {cv R T : ℝ} (he : HasDerivAt es cv T) :
    HasDerivAt (fun T => es T + R * T) (cv + R) T :=
  (he.add ((hasDerivAt_id' T).const_mul R)).congr_deriv (by ring)

/-- Section 1.4.4: a monatomic gas (`c̄_v = 3R°/2`) has `c̄_p = 5R°/2` and `γ = 5/3`; a diatomic
gas with rotation (`c̄_v = 5R°/2`) has `c̄_p = 7R°/2` and `γ = 7/5`. -/
theorem heat_capacity_ratios {R : ℝ} (hR : R ≠ 0) :
    (3 / 2 * R + R) / (3 / 2 * R) = 5 / 3 ∧ (5 / 2 * R + R) / (5 / 2 * R) = 7 / 5 := by
  constructor <;> field_simp_ring

/-! ### Energy conservation, Eqs. (1.4.16)–(1.4.18) -/

/-- Eqs. (1.4.16)–(1.4.18): with `h̄ᵢ(T; T°) = h̄ᵢ°(T°) + h̄ᵢˢ(T; T°)`, conservation of total
enthalpy `∑ Nᵢ,₁ h̄ᵢ(T₁) = ∑ Nᵢ,₂ h̄ᵢ(T₂)` says that the chemical heat release equals the gain in
sensible enthalpy. -/
theorem energy_balance_iff (N1 N2 h0 hs1 hs2 : ι → ℝ) :
    ∑ i, N1 i * (h0 i + hs1 i) = ∑ i, N2 i * (h0 i + hs2 i) ↔
      ∑ i, N1 i * h0 i - ∑ i, N2 i * h0 i = ∑ i, N2 i * hs2 i - ∑ i, N1 i * hs1 i := by
  have e1 : ∑ i, N1 i * (h0 i + hs1 i) = ∑ i, N1 i * h0 i + ∑ i, N1 i * hs1 i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, N2 i * (h0 i + hs2 i) = ∑ i, N2 i * h0 i + ∑ i, N2 i * hs2 i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- Problem 1.9: the heat of reaction at `T₁` is the standard value plus the change in sensible
enthalpy, `q̄_p(T₁) = q̄_p(T°) + ∑(ν″ᵢ − ν′ᵢ) h̄ᵢˢ(T₁; T°)`. -/
theorem heatOfReaction_at (dν h0 hs : ι → ℝ) :
    heatOfReaction dν (fun i => h0 i + hs i) = heatOfReaction dν h0 + ∑ i, dν i * hs i := by
  unfold heatOfReaction
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The adiabatic flame temperature, Section 1.4.6 -/

/-- With a constant mixture heat capacity `c_p`, `T_ad = T₁ + Q/c_p` balances a heat release
`Q`. -/
theorem adiabatic_temperature_const_cp {cp T1 Q : ℝ} (hcp : cp ≠ 0) :
    cp * ((T1 + Q / cp) - T1) = Q := by
  field_simp_ring

/-- Section 1.4.6: let the sensible enthalpy `H(T)` of the (frozen) products be continuous and
grow at least at the rate `c > 0`, i.e. `H(b) ≥ H(a) + c(b − a)` for `a ≤ b` (a positive lower
bound on the heat capacity). Then for a heat release `Q ≥ 0` the energy balance
`H(T_ad) = H(T₁) + Q` has exactly one solution `T_ad ≥ T₁`. -/
theorem adiabatic_temperature_exists_unique {H : ℝ → ℝ} {c T1 Q : ℝ} (hc : 0 < c)
    (hQ : 0 ≤ Q) (hH : Continuous H) (hmono : ∀ a b, a ≤ b → H a + c * (b - a) ≤ H b) :
    ∃! T, T1 ≤ T ∧ H T = H T1 + Q := by
  have hb : T1 ≤ T1 + Q / c := by
    have := div_nonneg hQ hc.le
    linarith
  have hHb : H T1 + Q ≤ H (T1 + Q / c) := by
    have h1 := hmono T1 (T1 + Q / c) hb
    have e : c * (T1 + Q / c - T1) = Q := by
      have := hc.ne'
      field_simp_ring
    linarith
  have hmem : H T1 + Q ∈ Set.Icc (H T1) (H (T1 + Q / c)) := ⟨by linarith, hHb⟩
  obtain ⟨T, hT, hHT⟩ := intermediate_value_Icc hb hH.continuousOn hmem
  refine ⟨T, ⟨hT.1, hHT⟩, ?_⟩
  rintro T' ⟨_, hHT'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hmono T' T hlt.le
    have h2 : 0 < c * (T - T') := mul_pos hc (by linarith)
    linarith
  · have h1 := hmono T T' hgt.le
    have h2 : 0 < c * (T' - T) := mul_pos hc (by linarith)
    linarith

/-- Section 1.4.6: since `T_ad ∼ q_p/c_{p,2}`, relative changes subtract,
`δ(q/c)/(q/c) = δq/q − δc/c`: the logarithmic derivative of a quotient. -/
theorem hasDerivAt_div_logDeriv {q c : ℝ → ℝ} {q' c' x : ℝ} (hq : HasDerivAt q q' x)
    (hc : HasDerivAt c c' x) (hq0 : q x ≠ 0) (hc0 : c x ≠ 0) :
    HasDerivAt (fun y => q y / c y) ((q x / c x) * (q' / q x - c' / c x)) x :=
  (hq.div hc hc0).congr_deriv (by field_simp_ring)

/-- Eqs. (1.4.22)–(1.4.23): the products of `φCO + ½(O₂ + 3.76N₂)` with a fraction `ε` of the
CO₂ dissociated are `a(1 − ε)CO₂ + (b + aε)CO + (c + aε/2)O₂ + 1.88N₂`. With
`pᵢ = (Nᵢ/N_t) p_t`, the equilibrium constant of `CO₂ ⇌ CO + ½O₂` is
`K_p = (b + aε) √((c + aε/2) p_t/N_t)/(a(1 − ε))`, where `N_t = a + b + c + aε/2 + 1.88`.
(Lean mixtures have `a = φ, b = 0, c = (1 − φ)/2`, so `K_p` is proportional to `ε` for small `ε`;
rich mixtures have `a = 1, b = φ − 1, c = 0`, so `K_p` is proportional to `√ε`.) -/
theorem CO_dissociation_Kp {a b c ε pt : ℝ} (hpt : 0 < pt) (ha : a ≠ 0) (hε : ε ≠ 1)
    (hNt : 0 < a + b + c + a * ε / 2 + 47 / 25) :
    ((b + a * ε) / (a + b + c + a * ε / 2 + 47 / 25) * pt)
        * Real.sqrt ((c + a * ε / 2) / (a + b + c + a * ε / 2 + 47 / 25) * pt)
        / (a * (1 - ε) / (a + b + c + a * ε / 2 + 47 / 25) * pt)
      = (b + a * ε) / (a * (1 - ε))
        * Real.sqrt ((c + a * ε / 2) * pt / (a + b + c + a * ε / 2 + 47 / 25)) := by
  have hN : a + b + c + a * ε / 2 + 47 / 25 ≠ 0 := hNt.ne'
  have hp : pt ≠ 0 := hpt.ne'
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  have e : (c + a * ε / 2) / (a + b + c + a * ε / 2 + 47 / 25) * pt
      = (c + a * ε / 2) * pt / (a + b + c + a * ε / 2 + 47 / 25) := by ring
  have key : ∀ P Q N S : ℝ, N ≠ 0 → Q ≠ 0 → P / N * pt * S / (Q / N * pt) = P / Q * S := by
    intro P Q N S hN0 hQ0
    rw [div_mul_eq_mul_div P Q S, div_eq_div_iff (mul_ne_zero (div_ne_zero hQ0 hN0) hp) hQ0]
    ring
  rw [e]
  exact key _ _ _ _ hN (mul_ne_zero ha h1ε)

end Energy
end LawCP
