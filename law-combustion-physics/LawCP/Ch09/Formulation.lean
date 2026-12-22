import LawCP.Ch09.AsymptoticStructure
import LawCP.Ch08.Governing
import LawCP.Ch07.Governing

/-!
# Formulation, matching, and the numerical correlations (Law, Chapter 9)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch09.AsymptoticStructure` with:

* the reaction-zone equations (9.1.1)–(9.1.4), the inner expansions and the exact inner equation
  (9.1.5)–(9.1.7), the outer expansion in the inner variable (9.1.9)–(9.1.12), the moment
  representation of the reaction rate (9.1.20), and the order-by-order jump conditions
  (9.1.29)–(9.1.30);
* the chambered nonpremixed flame: the boundary conditions (9.2.7)–(9.2.8), the premixed-regime
  profiles (9.2.16)–(9.2.18), the hot-boundary ignition problem (9.3.3)–(9.3.6), the outer
  expansions (9.3.12)–(9.3.17), and the matching conditions (9.3.26)–(9.3.27);
* the mixture-fraction form of the diffusion operator (9.4.1), (9.4.13)–(9.4.14);
* the numerical correlations (9.1.40), (9.3.7), (9.3.28), and (9.3.29), with the properties
  listed under Main results; for (9.3.29), three values, a lower bound at `γ = −0.3`, and its
  positivity for `−1 ≤ γ ≤ −0.3`, where the text says that it becomes negative (see the
  corrigendum in the README).

## Main results

* `premixed_inner_equation` — the exact inner equation `θ″ = (Δ/2)φ exp[−θ/(1 − εθ/T̃_f)]`, which
  is `θ″ = (Δ/2)φe^{−θ}` to leading order, Eq. (9.1.7).
* `outer_in_inner_expansion` — an outer expansion written in the inner variable is
  `(T̃₀)_{ñ_f} + ε[(T̃₁)_{ñ_f} + (∂T̃₀/∂ñ)_{ñ_f}χ] + o(ε)`, Eqs. (9.1.9)–(9.1.11).
* `matching_order_values` — matching order by order gives `(T̃₀^±)_{ñ_f} = T̃_f` and equal `O(ε)`
  terms, Eqs. (9.1.12)–(9.1.13).
* `reaction_moments` — `−w̃` acts on polynomials through its moments about `ñ_f`, Eq. (9.1.20).
* `jump_order_by_order` — the gradient of the total enthalpy does not jump across the sheet at
  any order, Eqs. (9.1.29)–(9.1.30).
* `matchFit_at_zero` — both branches of the fit vanish at `μ = 0` with slope `1.344`,
  Eq. (9.1.40).
* `matchFitPos_tendsto` — the branch of the fit for `μ > 0` tends to `−∞` as `μ → 1/2`, so that
  `−(θ̃ + η)_{−∞} → ∞`, Eq. (9.1.40).
* `chambered_from_bc` — the wall conditions give the coupling functions of the chambered flame,
  Eqs. (9.2.1) and (9.2.3)–(9.2.8).
* `premixed_regime_profiles` — the profiles of the premixed-flame regime with fuel leakage,
  Eqs. (9.2.16)–(9.2.18).
* `hot_boundary_matching` — the inner and outer problems of ignition near the hot boundary and
  their matching, Eqs. (9.3.1)–(9.3.6).
* `makinoIgnition_props` — Makino's correlation has `Δ_I(1) = 1/2` and `0 < Δ_I ≤ β²/2` for
  `0 < β ≤ 1`, Eq. (9.3.7).
* `linan_extra_matching` — the matching conditions in Liñán's variables, Eqs. (9.3.19)–(9.3.27).
* `linanExtinction_props` — the correlation `δ_E(γ)` is even, positive for `|γ| < 1`, zero at
  `|γ| = 1`, and `δ_E(0) = 0.315e`, Eq. (9.3.28).
* `leakageAtExtinction_pos` — the correlation (9.3.29) is positive for `−1 ≤ γ ≤ −0.3`, where the
  text says that it becomes negative, Eq. (9.3.29).
* `mixture_fraction_diffusion` — normal diffusion becomes `ρ(χ/2)∂²T̃/∂Z²`, Eqs. (9.4.1) and
  (9.4.13)–(9.4.14).
-/

namespace LawCP.Asymptotic

open Real Filter Topology Set LawCP.PremixedFlame

/-! ### Section 9.1: structure of premixed flames -/

/-- Eqs. (9.1.1)–(9.1.4): in the reaction zone the temporal, convective, and loss terms of (9.1.1)
and (9.1.2) are dropped (see `Limit.transport_operator_forms` for the operator), leaving
`−d²T̃/dñ² = −w̃` and `−Le⁻¹ d²Ỹ/dñ² = w̃`; so `d²T̃_in/dñ² = w̃` (9.1.3) and
`d²(T̃_in + Ỹ_in/Le)/dñ² = 0` (9.1.4). -/
theorem premixed_reaction_zone {d2T d2Y w Le : ℝ} (h1 : -d2T = -w)
    (h2 : -(1 / Le) * d2Y = w) : d2T = w ∧ d2T + d2Y / Le = 0 := by
  constructor
  · linarith
  · linear_combination -h1 - h2

/-- Eqs. (9.1.5)–(9.1.6), and the inner expansions (9.3.12), (9.3.15): with `χ = (ñ − ñ_f)/ε`,
`T̃_in = T̃_f − εθ(χ)` has `dT̃_in/dñ = −θ′(χ)` and `d²T̃_in/dñ² = −θ″(χ)/ε`. -/
theorem inner_profile_derivs {θ θ' θ'' : ℝ → ℝ} {Tf ε nf n : ℝ} (hε : ε ≠ 0)
    (h1 : HasDerivAt θ (θ' ((n - nf) / ε)) ((n - nf) / ε))
    (h2 : HasDerivAt θ' (θ'' ((n - nf) / ε)) ((n - nf) / ε)) :
    HasDerivAt (fun n => Tf - ε * θ ((n - nf) / ε)) (-θ' ((n - nf) / ε)) n ∧
      HasDerivAt (fun n => -θ' ((n - nf) / ε)) (-(θ'' ((n - nf) / ε) / ε)) n := by
  have hm : HasDerivAt (fun n : ℝ => (n - nf) / ε) (1 / ε) n :=
    ((hasDerivAt_id' n).sub_const nf).div_const ε
  have c1 : HasDerivAt (fun n => θ ((n - nf) / ε)) (θ' ((n - nf) / ε) * (1 / ε)) n := h1.comp n hm
  have c2 : HasDerivAt (fun n => θ' ((n - nf) / ε)) (θ'' ((n - nf) / ε) * (1 / ε)) n :=
    h2.comp n hm
  exact ⟨((c1.const_mul ε).const_sub Tf).congr_deriv (by field_simp_ring),
    c2.neg.congr_deriv (by ring)⟩

/-- Eq. (9.1.7), exact form: with `T̃_in = T̃_f − εθ`, `Ỹ_in = εφ`, `εT̃_a = T̃_f²`, and
`w̃ = −Da_C Ỹ e^{−T̃_a/T̃}`, Eq. (9.1.3) (`−θ″/ε = w̃`) is
`θ″ = (Δ/2)φ exp[−θ/(1 − εθ/T̃_f)]` with `Δ = 2ε²Da_C e^{−T̃_a/T̃_f}`; to leading order this is
`θ″ = (Δ/2)φe^{−θ}`. -/
theorem premixed_inner_equation {ε Da Ta Tf θ φ d2θ : ℝ} (hε : ε ≠ 0) (hTf : Tf ≠ 0)
    (hεTa : ε * Ta = Tf ^ 2) (hden : Tf - ε * θ ≠ 0) :
    -(d2θ / ε) = -Da * (ε * φ) * Real.exp (-Ta / (Tf - ε * θ)) ↔
      d2θ = (2 * ε ^ 2 * Da * Real.exp (-Ta / Tf)) / 2 * φ
        * Real.exp (-θ / (1 - ε * θ / Tf)) := by
  have hden' : Tf + ε * -θ ≠ 0 := by rwa [mul_neg, ← sub_eq_add_neg]
  have e : Real.exp (-Ta / (Tf - ε * θ)) = Real.exp (-Ta / Tf) * Real.exp (-θ / (1 - ε * θ / Tf)) := by
    have h := Limit.arrhenius_perturbation (θ := -θ) hTf hεTa hden'
    rw [show Tf - ε * θ = Tf + ε * -θ by ring, show 1 - ε * θ / Tf = 1 + ε * -θ / Tf by ring]
    exact h
  rw [e]
  generalize Real.exp (-Ta / Tf) = A
  generalize Real.exp (-θ / (1 - ε * θ / Tf)) = B
  constructor
  · intro h
    have e1 : d2θ = -ε * -(d2θ / ε) := by field_simp_ring
    rw [e1, h]
    ring
  · intro h
    rw [h]
    field_simp_ring

/-- Eqs. (9.1.9)–(9.1.11): an outer expansion `T̃₀ + εT̃₁`, written in the inner variable
`ñ = ñ_f + εχ`, is `(T̃₀)_{ñ_f} + ε[(T̃₁)_{ñ_f} + (∂T̃₀/∂ñ)_{ñ_f}χ] + o(ε)`: the scaled deviation tends
to `(∂T̃₀/∂ñ)_{ñ_f}χ + (T̃₁)_{ñ_f}` as `ε → 0`. -/
theorem outer_in_inner_expansion {T0 T1 : ℝ → ℝ} {a nf χ : ℝ} (h0 : HasDerivAt T0 a nf)
    (h1 : ContinuousAt T1 nf) :
    Tendsto (fun ε => (T0 (nf + ε * χ) + ε * T1 (nf + ε * χ) - T0 nf) / ε) (𝓝[≠] 0)
      (𝓝 (a * χ + T1 nf)) := by
  have hm : HasDerivAt (fun ε : ℝ => nf + ε * χ) χ 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const χ).const_add nf).congr_deriv (one_mul χ)
  have h0' : HasDerivAt T0 a (nf + 0 * χ) := by rw [zero_mul, add_zero]; exact h0
  have hg : HasDerivAt (fun ε => T0 (nf + ε * χ)) (a * χ) 0 := h0'.comp 0 hm
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hmap : Tendsto (fun ε : ℝ => nf + ε * χ) (𝓝[≠] 0) (𝓝 nf) := by
    have h : Tendsto (fun ε : ℝ => nf + ε * χ) (𝓝 0) (𝓝 (nf + 0 * χ)) :=
      tendsto_const_nhds.add (tendsto_id.mul_const χ)
    rw [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT1 := h1.tendsto.comp hmap
  have hsum := hslope.add hT1
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  show ε⁻¹ • (T0 (nf + (0 + ε) * χ) - T0 (nf + 0 * χ)) + T1 (nf + ε * χ)
    = (T0 (nf + ε * χ) + ε * T1 (nf + ε * χ) - T0 nf) / ε
  rw [zero_add, zero_mul, add_zero, smul_eq_mul]
  field_simp_ring

/-- Eqs. (9.1.12)–(9.1.13): matching order by order. If the inner value `T̃_f + εu` and the outer
value `(T̃₀)_{ñ_f} + εv` agree for two different `ε`, then `(T̃₀^±)_{ñ_f} = T̃_f` (9.1.12) and the
`O(ε)` terms agree, `u = v`, which gives (9.1.13). -/
theorem matching_order_values {Tf T0f u v ε1 ε2 : ℝ} (hε : ε1 ≠ ε2)
    (h1 : Tf + ε1 * u = T0f + ε1 * v) (h2 : Tf + ε2 * u = T0f + ε2 * v) : T0f = Tf ∧ u = v := by
  obtain ⟨a, b⟩ := match_order_by_order hε h1 h2
  exact ⟨a.symm, b⟩

/-- Eq. (9.1.20): the expansion `−w̃ = Σ Mᵢ δ⁽ⁱ⁾(ñ − ñ_f)` means that `−w̃` acts on smooth functions
through its moments about `ñ_f`. For a polynomial `φ(ñ) = Σᵢ cᵢ(ñ − ñ_f)ⁱ`,
`∫ −w̃ φ dñ = Σᵢ cᵢ μᵢ` with the moments `μᵢ = ∫ −w̃(ñ)(ñ − ñ_f)ⁱ dñ`; this is the pairing of
`Σ Mᵢ δ⁽ⁱ⁾` with `φ` for `Mᵢ = (−1)ⁱμᵢ/i!`, since `⟨δ⁽ⁱ⁾, φ⟩ = (−1)ⁱφ⁽ⁱ⁾(ñ_f) = (−1)ⁱ i! cᵢ`. For
`i = 1` this gives `M₁ = ∫(ñ − ñ_f)w̃ dñ`; the printed (9.1.22) has the opposite sign, which does
not matter for the closure `M₁ = 0` (`center_of_reaction`). -/
theorem reaction_moments {w : ℝ → ℝ} {a b nf : ℝ} (c : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i, IntervalIntegrable (fun n => -w n * (n - nf) ^ i) MeasureTheory.volume a b) :
    ∫ n in a..b, -w n * ∑ i ∈ Finset.range N, c i * (n - nf) ^ i
      = ∑ i ∈ Finset.range N, c i * ∫ n in a..b, -w n * (n - nf) ^ i := by
  have e : ∀ n, -w n * ∑ i ∈ Finset.range N, c i * (n - nf) ^ i
      = ∑ i ∈ Finset.range N, c i * (-w n * (n - nf) ^ i) := by
    intro n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finset_sum fun i _ => (hw i).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _

/-- Eqs. (9.1.29)–(9.1.30), order by order: the total enthalpy `T̃ + Ỹ/Le` has no reaction source, so
its gradient does not jump across the sheet at any order. If the jump `J₀ + εJ₁ + r(ε)` of the outer
expansions vanishes for all small `ε ≠ 0`, with `r(ε)/ε → 0`, then `J₀ = 0` (9.1.29) and `J₁ = 0`
(9.1.30). -/
theorem jump_order_by_order {J0 J1 : ℝ} {r : ℝ → ℝ}
    (hr : Tendsto (fun ε => r ε / ε) (𝓝[≠] 0) (𝓝 0))
    (hjump : ∀ᶠ ε in 𝓝[≠] 0, J0 + ε * J1 + r ε = 0) : J0 = 0 ∧ J1 = 0 := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr0 : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have h := hr.mul hid
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    show r ε / ε * ε = r ε
    field_simp
  have hlin : Tendsto (fun ε : ℝ => -(J0 + ε * J1)) (𝓝[≠] 0) (𝓝 (-(J0 + 0 * J1))) :=
    ((tendsto_const_nhds.add (tendsto_id.mul_const J1)).neg).mono_left nhdsWithin_le_nhds
  have e1 : Tendsto r (𝓝[≠] 0) (𝓝 (-(J0 + 0 * J1))) := by
    refine hlin.congr' ?_
    filter_upwards [hjump] with ε h
    exact (by linarith : -(J0 + ε * J1) = r ε)
  have hJ0 : J0 = 0 := by
    have := tendsto_nhds_unique hr0 e1
    linarith
  have e2 : Tendsto (fun ε : ℝ => r ε / ε) (𝓝[≠] 0) (𝓝 (-J1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hjump, self_mem_nhdsWithin] with ε h hε
    have hε' : ε ≠ 0 := hε
    show -J1 = r ε / ε
    have : r ε = -(ε * J1) := by rw [hJ0] at h; linarith
    rw [this]
    field_simp_ring
  have := tendsto_nhds_unique hr e2
  exact ⟨hJ0, by linarith⟩

/-- The fit (9.1.40) of `μ(θ̃ + η)_{−∞}` for `μ ≤ 0`. -/
noncomputable def matchFitNeg (μ : ℝ) : ℝ := -Real.log (1 - 1.344 * μ + 0.6307 * μ ^ 2)

/-- The fit (9.1.40) of `μ(θ̃ + η)_{−∞}` for `μ > 0` (the pole at `μ = 1/2` makes
`−(θ̃ + η)_{−∞} → ∞` there, `matchFitPos_tendsto`). -/
noncomputable def matchFitPos (μ : ℝ) : ℝ :=
  1.344 * μ - 4 * μ ^ 2 * (1 - μ) / (1 - 2 * μ) + 1.2 * μ ^ 2 - Real.log (1 - 4 * μ ^ 2)

/-- Eq. (9.1.40): both branches of the fit vanish at `μ = 0` and have slope `1.344` there, so they
join continuously with a common tangent and reproduce `(θ̃ + η)_{−∞} = 1.344` for nearly adiabatic
flames (small `μ`). -/
theorem matchFit_at_zero :
    matchFitNeg 0 = 0 ∧ matchFitPos 0 = 0 ∧ HasDerivAt matchFitNeg 1.344 0 ∧
      HasDerivAt matchFitPos 1.344 0 := by
  refine ⟨by simp [matchFitNeg], by simp [matchFitPos], ?_, ?_⟩
  · have hg := (((hasDerivAt_id' (0 : ℝ)).const_mul 1.344).const_sub 1).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 0.6307)
    have hl := (hg.log (by norm_num)).neg
    show HasDerivAt (fun μ : ℝ => -Real.log (1 - 1.344 * μ + 0.6307 * μ ^ 2)) 1.344 0
    exact hl.congr_deriv (by norm_num)
  · have hN := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).mul ((hasDerivAt_id' (0 : ℝ)).const_sub 1)
    have hD := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1
    have hND := hN.div hD (by norm_num)
    have hL := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_sub 1).log (by norm_num)
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul 1.344).sub hND).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 1.2)).sub hL
    show HasDerivAt (fun μ : ℝ => 1.344 * μ - 4 * μ ^ 2 * (1 - μ) / (1 - 2 * μ) + 1.2 * μ ^ 2
      - Real.log (1 - 4 * μ ^ 2)) 1.344 0
    exact h.congr_deriv (by norm_num)

/-- Eq. (9.1.40), near the pole: for `2/5 < μ < 1/2` the fit for `μ > 0` is at most
`3 − 1/(10(1 − 2μ))`. By `ln x ≤ x − 1`, `−ln(1 − 4μ²) ≤ 1/(4(1 − 4μ²)) + 2 ≤ (5/36)/(1 − 2μ) + 2`,
while `4μ²(1 − μ)/(1 − 2μ) ≥ (8/25)/(1 − 2μ)`. -/
theorem matchFitPos_le {μ : ℝ} (h1 : 2 / 5 < μ) (h2 : μ < 1 / 2) :
    matchFitPos μ ≤ 3 - (1 - 2 * μ)⁻¹ / 10 := by
  have ht : 0 < 1 - 2 * μ := by linarith
  have hp : 0 < 1 + 2 * μ := by linarith
  have hμ : 0 < μ := by linarith
  have hs : 1 - 4 * μ ^ 2 = (1 - 2 * μ) * (1 + 2 * μ) := by ring
  have hs0 : 0 < 1 - 4 * μ ^ 2 := by
    rw [hs]
    exact mul_pos ht hp
  have hμ2 : 2 / 5 * (2 / 5) < μ * μ := mul_self_lt_mul_self (by norm_num) h1
  have h7 : 8 / 25 ≤ 4 * μ ^ 2 * (1 - μ) := by
    have := mul_lt_mul_of_pos_right hμ2 (by linarith : (0 : ℝ) < 1 - μ)
    linarith
  have hsq : μ * μ ≤ μ * (1 / 2) := mul_le_mul_of_nonneg_left h2.le hμ.le
  have hlog : -Real.log (1 - 4 * μ ^ 2) ≤ (1 - 4 * μ ^ 2)⁻¹ / 4 + 2 := by
    have h4 := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hs0) (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div (inv_ne_zero hs0.ne') (by norm_num : (4 : ℝ) ≠ 0), Real.log_inv] at h4
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hinv : (1 - 4 * μ ^ 2)⁻¹ ≤ 5 / 9 * (1 - 2 * μ)⁻¹ := by
    rw [hs, mul_inv, mul_comm (5 / 9 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ht).le
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 5) (by linarith : (9 : ℝ) / 5 ≤ 1 + 2 * μ)
    rwa [show ((9 : ℝ) / 5)⁻¹ = 5 / 9 by norm_num] at this
  have hu0 : 0 < (1 - 2 * μ)⁻¹ := inv_pos.mpr ht
  unfold matchFitPos
  rw [div_eq_mul_inv (4 * μ ^ 2 * (1 - μ))]
  generalize (1 - 2 * μ)⁻¹ = u at hinv hu0 ⊢
  generalize (1 - 4 * μ ^ 2)⁻¹ = v at hinv hlog
  generalize Real.log (1 - 4 * μ ^ 2) = L at hlog ⊢
  have h8 : 8 / 25 * u ≤ 4 * μ ^ 2 * (1 - μ) * u := mul_le_mul_of_nonneg_right h7 hu0.le
  linarith

/-- Eq. (9.1.40): as `μ → 1/2` from below, the fit for `μ > 0` tends to `−∞` (`matchFitPos_le`),
so `(θ̃ + η)_{−∞} → −∞`, that is, `−(θ̃ + η)_{−∞} → ∞`, as the text states. -/
theorem matchFitPos_tendsto : Tendsto matchFitPos (𝓝[<] (1 / 2)) atBot := by
  have h0 : Tendsto (fun μ : ℝ => 1 - 2 * μ) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun μ : ℝ => 1 - 2 * μ) (𝓝 (1 / 2)) (𝓝 (1 - 2 * (1 / 2))) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).tendsto (1 / 2)
      rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      have h1 : μ < 1 / 2 := hμ
      exact Set.mem_Ioi.mpr (by linarith)
  have hu : Tendsto (fun μ : ℝ => (1 - 2 * μ)⁻¹) (𝓝[<] (1 / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h0
  rw [tendsto_atBot]
  intro b
  filter_upwards [Ioo_mem_nhdsLT (show (2 / 5 : ℝ) < 1 / 2 by norm_num),
    tendsto_atTop.1 hu (10 * (3 - b))] with μ hμ hb
  have h := matchFitPos_le hμ.1 hμ.2
  have hb' : 10 * (3 - b) ≤ (1 - 2 * μ)⁻¹ := hb
  generalize (1 - 2 * μ)⁻¹ = u at h hb'
  linarith

/-! ### Sections 9.2–9.3: the chambered nonpremixed flame -/

/-- Eqs. (9.2.1), (9.2.3)–(9.2.8): the wall conditions `T̃(0) = T̃_o` (9.2.7) and `T̃(1) = T̃_ℓ` (9.2.8),
with `Ỹ_O(0) = Ỹ_{O,o}`, `Ỹ_F(0) = 0`, `Ỹ_O(1) = 0`, `Ỹ_F(1) = 1`, give the coupling functions
(9.2.4)–(9.2.5) through `chambered_coupling`. -/
theorem chambered_from_bc {T YO YF dO dF : ℝ → ℝ} {To Tl YOo b : ℝ} (hb : b = To - Tl)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => T x + YO x) (dO x) x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dO 0 x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => T x + YF x) (dF x) x)
    (hv' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dF 0 x)
    (h7 : T 0 = To) (h8 : T 1 = Tl) (hO0 : YO 0 = YOo) (hO1 : YO 1 = 0) (hF0 : YF 0 = 0)
    (hF1 : YF 1 = 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, T x + YO x = Tl + (b + YOo) * (1 - x) ∧ T x + YF x = To + (1 - b) * x :=
  chambered_coupling (u := fun x => T x + YO x) (v := fun x => T x + YF x) hb hu hu' hv hv'
    (by show T 0 + YO 0 = To + YOo; rw [h7, hO0]) (by show T 1 + YO 1 = Tl + 0; rw [h8, hO1])
    (by show T 0 + YF 0 = To + 0; rw [h7, hF0]) (by show T 1 + YF 1 = Tl + 1; rw [h8, hF1])

/-- Eqs. (9.2.16)–(9.2.18), the premixed-flame regime with fuel leakage: on the frozen side
`T̃″ = 0` with `T̃(0) = T̃_o` and `T̃(x̃_f) = T̃_f` gives `T̃₀⁻ = T̃_o + (T̃_f − T̃_o)x̃/x̃_f` (9.2.16); on the
equilibrium side `Ỹ_O = 0` and (9.2.4) give `T̃₀⁺ = T̃_ℓ + (β + Ỹ_{O,o})(1 − x̃)` (9.2.17); continuity at the
sheet gives `T̃_f = T̃_ℓ + (β + Ỹ_{O,o})(1 − x̃_f)` (9.2.18). -/
theorem premixed_regime_profiles {T dT YO : ℝ → ℝ} {To Tl Tf YOo b xf : ℝ} (hxf : 0 < xf)
    (hT : ∀ x ∈ Icc 0 xf, HasDerivAt T (dT x) x) (hdT : ∀ x ∈ Icc 0 xf, HasDerivAt dT 0 x)
    (h0 : T 0 = To) (hf : T xf = Tf)
    (hcoup : ∀ x, xf ≤ x → T x + YO x = Tl + (b + YOo) * (1 - x))
    (hYO : ∀ x, xf ≤ x → YO x = 0) :
    (∀ x ∈ Icc 0 xf, T x = To + (Tf - To) * (x / xf)) ∧
      (∀ x, xf ≤ x → T x = Tl + (b + YOo) * (1 - x)) ∧ Tf = Tl + (b + YOo) * (1 - xf) := by
  have hplus : ∀ x, xf ≤ x → T x = Tl + (b + YOo) * (1 - x) := by
    intro x hx
    have h := hcoup x hx
    rw [hYO x hx, add_zero] at h
    exact h
  refine ⟨fun x hx => ?_, hplus, by rw [← hf]; exact hplus xf le_rfl⟩
  have h := affine_interp_of_deriv2_zero hxf hT hdT x hx
  rw [h, h0, hf, sub_zero, sub_zero]

/-- Eqs. (9.3.1)–(9.3.6), ignition near the hot boundary: with `x̃ = εχ`,
`T̃_in = T̃_o + ε(θ − βχ)` (9.3.1) satisfies `T̃_in(0) = T̃_o` exactly when `θ(0) = 0` (9.3.3); the outer
solution `T̃_out = T̃_o − βx̃ + εc₁(1 − x̃)` (9.3.4), written in `χ`, differs from `T̃_in` by
`ε(θ − c₁) + ε²c₁χ`, so matching gives `θ(∞) = c₁` (9.3.5) and `θ′(∞) = 0` (9.3.6). -/
theorem hot_boundary_matching {To b ε c1 θ θ0 χ : ℝ} (hε : ε ≠ 0) :
    (To + ε * (θ0 - b * 0) = To ↔ θ0 = 0) ∧
      (To + ε * (θ - b * χ)) - (To - b * (ε * χ) + ε * c1 * (1 - ε * χ))
        = ε * (θ - c1) + ε ^ 2 * c1 * χ := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; ring⟩, by ring⟩
  have h' : ε * θ0 = 0 := by linarith
  exact (mul_eq_zero.mp h').resolve_left hε

/-- Makino's correlation (9.3.7) for the ignition Damköhler number,
`Δ_I(β) = (β²/2)/[1 + 2.17(1 − β)/β]`. -/
noncomputable def makinoIgnition (β : ℝ) : ℝ := β ^ 2 / 2 / (1 + 2.17 * (1 - β) / β)

/-- Eq. (9.3.7): `Δ_I(1) = 1/2`; for `0 < β ≤ 1`, `Δ_I = β³/(2(2.17 − 1.17β))`, which is positive and
at most `β²/2`. -/
theorem makinoIgnition_props :
    makinoIgnition 1 = 1 / 2 ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 →
        makinoIgnition β = β ^ 3 / (2 * (2.17 - 1.17 * β)) ∧ 0 < makinoIgnition β ∧
          makinoIgnition β ≤ β ^ 2 / 2 := by
  refine ⟨by norm_num [makinoIgnition], fun β hβ hβ1 => ?_⟩
  have hβ0 : β ≠ 0 := hβ.ne'
  have hd : 0 < 2.17 - 1.17 * β := by linarith
  have hc : 1 ≤ 1 + 2.17 * (1 - β) / β := by
    have : 0 ≤ 2.17 * (1 - β) / β := div_nonneg (by linarith) hβ.le
    linarith
  have hc0 : 0 < 1 + 2.17 * (1 - β) / β := by linarith
  have e : makinoIgnition β = β ^ 3 / (2 * (2.17 - 1.17 * β)) := by
    unfold makinoIgnition
    rw [div_div, div_eq_div_iff (mul_pos two_pos hc0).ne' (mul_pos two_pos hd).ne']
    field_simp_ring
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact div_pos (pow_pos hβ 3) (mul_pos two_pos hd)
  · unfold makinoIgnition
    rw [div_le_iff₀ hc0]
    nlinarith [sq_nonneg β]

/-- Eqs. (9.3.12)–(9.3.17): the outer expansions of the premixed-flame and near-equilibrium regimes,
`T̃⁻_out = T̃_o + (T̃_f − T̃_o)x̃/x̃_f − εc₁⁻x̃` (9.3.13), `T̃⁻_out = T̃_o + (1 − β)x̃ − εc₁⁻x̃` (9.3.16), and
`T̃⁺_out = (Ỹ_{O,o} + T̃_o) − (Ỹ_{O,o} + β)x̃ − εc₁⁺(1 − x̃)` (9.3.14), (9.3.17), take the wall values
`T̃_o` at `x̃ = 0` and `T̃_ℓ` at `x̃ = 1` at every order (`β = T̃_o − T̃_ℓ`), and have the slopes
`(T̃_f − T̃_o)/x̃_f − εc₁⁻`, `1 − β − εc₁⁻`, and `−(Ỹ_{O,o} + β) + εc₁⁺`. -/
theorem chambered_outer_expansions {To Tl Tf xf YOo b ε cm cp : ℝ} (hb : b = To - Tl) (x : ℝ) :
    To + (Tf - To) * (0 / xf) - ε * cm * 0 = To ∧ To + (1 - b) * 0 - ε * cm * 0 = To ∧
      (YOo + To) - (YOo + b) * 1 - ε * cp * (1 - 1) = Tl ∧
      HasDerivAt (fun x => To + (Tf - To) * (x / xf) - ε * cm * x) ((Tf - To) / xf - ε * cm) x ∧
      HasDerivAt (fun x => To + (1 - b) * x - ε * cm * x) (1 - b - ε * cm) x ∧
      HasDerivAt (fun x => (YOo + To) - (YOo + b) * x - ε * cp * (1 - x))
        (-(YOo + b) + ε * cp) x := by
  refine ⟨by simp, by simp, by rw [hb]; ring, ?_, ?_, ?_⟩
  · exact ((((hasDerivAt_id' x).div_const xf).const_mul (Tf - To)).const_add To).sub
      ((hasDerivAt_id' x).const_mul (ε * cm)) |>.congr_deriv (by ring)
  · exact (((hasDerivAt_id' x).const_mul (1 - b)).const_add To).sub
      ((hasDerivAt_id' x).const_mul (ε * cm)) |>.congr_deriv (by ring)
  · exact (((hasDerivAt_id' x).const_mul (YOo + b)).const_sub (YOo + To)).sub
      (((hasDerivAt_id' x).const_sub 1).const_mul (ε * cp)) |>.congr_deriv (by ring)

/-- Eqs. (9.3.19)–(9.3.27): under Liñán's transformation `θ(sη) = θ̃(η) + γη` (with `χ = sη`, `s > 0`),
`θ + gχ = θ̃ + η` when `γ + gs = 1` and `θ + Gχ = θ̃ − η` when `γ + Gs = −1`. So the matching
conditions (9.3.19) `θ + (1 − β)χ → c₁⁻x̃_f` and (9.3.21) `θ − (Ỹ_{O,o} + β)χ → c₁⁺(1 − x̃_f)` become
(9.3.26) `θ̃ + η → c₁⁻x̃_f` and (9.3.27) `θ̃ − η → c₁⁺(1 − x̃_f)`. -/
theorem linan_extra_matching {θ θt : ℝ → ℝ} {s γ g G cm cp : ℝ} (hs : 0 < s)
    (hg : γ + g * s = 1) (hG : γ + G * s = -1) (hrel : ∀ η, θ (s * η) = θt η + γ * η)
    (hm : Tendsto (fun χ => θ χ + g * χ) atBot (𝓝 cm))
    (hp : Tendsto (fun χ => θ χ + G * χ) atTop (𝓝 cp)) :
    Tendsto (fun η => θt η + η) atBot (𝓝 cm) ∧ Tendsto (fun η => θt η - η) atTop (𝓝 cp) := by
  constructor
  · refine (hm.comp (tendsto_id.const_mul_atBot hs)).congr fun η => ?_
    show θ (s * η) + g * (s * η) = θt η + η
    rw [hrel η]
    linear_combination η * hg
  · refine (hp.comp (tendsto_id.const_mul_atTop hs)).congr fun η => ?_
    show θ (s * η) + G * (s * η) = θt η - η
    rw [hrel η]
    linear_combination η * hG

/-- The correlation (9.3.28) for the reduced extinction Damköhler number,
`δ_E(γ) = [(1 − |γ|) − (1 − |γ|)² + 0.26(1 − |γ|)³ + 0.055(1 − |γ|)⁴]e`. -/
noncomputable def linanExtinction (γ : ℝ) : ℝ :=
  ((1 - |γ|) - (1 - |γ|) ^ 2 + 0.26 * (1 - |γ|) ^ 3 + 0.055 * (1 - |γ|) ^ 4) * Real.exp 1

/-- Eq. (9.3.28): the correlation is even in `γ`, as the invariance of (9.3.23)–(9.3.25) under
`γ → −γ` requires; it is positive for `|γ| < 1`, vanishes at `|γ| = 1`, and `δ_E(0) = 0.315e`. -/
theorem linanExtinction_props :
    (∀ γ, linanExtinction (-γ) = linanExtinction γ) ∧
      (∀ γ, |γ| < 1 → 0 < linanExtinction γ) ∧ linanExtinction 1 = 0 ∧
      linanExtinction 0 = 0.315 * Real.exp 1 := by
  refine ⟨fun γ => by simp [linanExtinction, abs_neg], fun γ hγ => ?_, by simp [linanExtinction],
    by norm_num [linanExtinction]⟩
  unfold linanExtinction
  have hu : 0 < 1 - |γ| := by linarith
  have hu1 : 1 - |γ| ≤ 1 := by linarith [abs_nonneg γ]
  have h1 : 0 ≤ (1 - |γ|) - (1 - |γ|) ^ 2 := by nlinarith
  have h2 : 0 < 0.26 * (1 - |γ|) ^ 3 := mul_pos (by norm_num) (pow_pos hu 3)
  have h3 : 0 ≤ 0.055 * (1 - |γ|) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hu.le 4)
  exact mul_pos (by linarith) (Real.exp_pos 1)

/-- The correlation (9.3.29) of the leakage factor `(θ̃ − η)_∞` at extinction, valid for `γ ≥ −0.3`:
`−0.27 + 4.19/(1 − γ) − 0.894/(1 − γ)² + 0.117/(1 − γ)³ − 0.00545/(1 − γ)⁴`. At its pole `γ = 1`
the definition returns `−0.27` (Lean's `x/0 = 0`), which is not a value of the correlation. -/
noncomputable def leakageAtExtinction (γ : ℝ) : ℝ :=
  -0.27 + 4.19 / (1 - γ) - 0.894 / (1 - γ) ^ 2 + 0.117 / (1 - γ) ^ 3 - 0.00545 / (1 - γ) ^ 4

/-- Eq. (9.3.29): the correlation gives `3.13755` at `γ = 0` and `5.3828` at `γ = 1/2`. It has a
pole at `γ = 1`, where the book notes that extinction is not possible (Section 9.3.4). -/
theorem leakageAtExtinction_values :
    leakageAtExtinction 0 = 3.13755 ∧ leakageAtExtinction 0.5 = 5.3828 := by
  constructor <;> norm_num [leakageAtExtinction]

/-- Eq. (9.3.29): the correlation is positive for `−1 ≤ γ ≤ −0.3`; it equals `1.615784375` at
`γ = −1` and exceeds `2.47` at `γ = −0.3`. With `t = 1/(1 − γ)`, so that `1/2 ≤ t ≤ 1`, the bounds
`t² ≤ t`, `t³ ≥ 0`, and `t⁴ ≤ t` give a value of at least `−0.27 + 3.29055t > 0`. The text says
that the fit breaks down for `γ ≤ −0.3` because the leakage becomes negative there; the printed
fit does not become negative on this range (see the corrigendum in the README). -/
theorem leakageAtExtinction_pos :
    (∀ γ : ℝ, -1 ≤ γ → γ ≤ -3 / 10 → 0 < leakageAtExtinction γ) ∧
      leakageAtExtinction (-1) = 1.615784375 ∧ 2.47 < leakageAtExtinction (-0.3) := by
  refine ⟨fun γ h1 h2 => ?_, by norm_num [leakageAtExtinction], by norm_num [leakageAtExtinction]⟩
  have hd : 0 < 1 - γ := by linarith
  have ht0 : 1 / 2 ≤ (1 - γ)⁻¹ := by
    have := inv_anti₀ hd (by linarith : 1 - γ ≤ 2)
    rwa [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at this
  have ht1 : (1 - γ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  unfold leakageAtExtinction
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize (1 - γ)⁻¹ = t at ht0 ht1 ⊢
  have h2' : t ^ 2 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ t)]
  have h3' : t ^ 3 ≤ t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2)]
  have h4' : t ^ 4 ≤ t ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3)]
  have h3 : 0 ≤ t ^ 3 := pow_nonneg (by linarith) 3
  linarith

/-! ### Section 9.4: mixture-fraction formulation -/

/-- Eqs. (9.4.1), (9.4.13)–(9.4.14): for `T̃(x) = U(Z(x))` with a conserved mixture fraction
(`(ρD Z′)′ = ρD Z″ = 0`), the chain rule gives `dT̃/dx = U′(Z)Z′` and
`d(ρD dT̃/dx)/dx = ρD Z′² U″(Z) = ρ(χ/2)U″(Z)` with the scalar dissipation rate `χ = 2D Z′²` (9.4.14);
so normal diffusion becomes `ρ(χ/2)∂²T̃/∂Z²`, the term of (9.4.1) and (9.4.13). Here `k = ρD`. -/
theorem mixture_fraction_diffusion {U U' U'' Z Z' : ℝ → ℝ} {k ρ x Z'' : ℝ} (hρ : ρ ≠ 0)
    (hU : ∀ z, HasDerivAt U (U' z) z) (hU' : ∀ z, HasDerivAt U' (U'' z) z)
    (hZ : HasDerivAt Z (Z' x) x) (hZ' : HasDerivAt Z' Z'' x) (hLZ : k * Z'' = 0) :
    HasDerivAt (fun x => U (Z x)) (U' (Z x) * Z' x) x ∧
      HasDerivAt (fun x => k * (U' (Z x) * Z' x)) (k * Z' x ^ 2 * U'' (Z x)) x ∧
      k * Z' x ^ 2 = ρ * (2 * (k / ρ) * Z' x ^ 2) / 2 := by
  refine ⟨(hU (Z x)).comp x hZ, ?_, by field_simp_ring⟩
  have h1 : HasDerivAt (fun x => U' (Z x)) (U'' (Z x) * Z' x) x := (hU' (Z x)).comp x hZ
  refine ((h1.mul hZ').const_mul k).congr_deriv ?_
  linear_combination U' (Z x) * hLZ

end LawCP.Asymptotic
