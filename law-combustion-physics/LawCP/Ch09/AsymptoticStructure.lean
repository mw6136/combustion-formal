import LawCP.Ch07.FlameStructure

/-!
# Asymptotic structure of flames (Law, Chapter 9)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes exact results of Chapter 9:

* Section 9.1 (the generalized premixed flame): the local coupling function and the structure
  equation (9.1.19); the delta-function closure, in which the dipole strength `M₁` vanishes
  exactly at the center of reaction (9.1.22)–(9.1.23) and the integration by parts (9.1.25) then
  makes the `O(ε)` outer temperature continuous (9.1.26); continuity of the total enthalpy and
  its gradient (9.1.27)–(9.1.29); the source strength (9.1.28); the reduction to Liñán's
  canonical form (9.1.31)–(9.1.39); the burning-rate relation (9.1.42); the standard flame
  `LeΔ = 1` (9.1.43).
* Sections 9.2–9.3 (nonpremixed flames, chambered configuration): the coupling functions
  (9.2.4)–(9.2.6); the frozen and equilibrium profiles (9.2.9)–(9.2.11); the near-equilibrium
  sheet (9.2.14)–(9.2.15); the partial-burning location (9.2.21) and the regime boundaries
  (9.2.25)–(9.2.26); the nearly frozen profiles (9.2.22)–(9.2.24) and inner fuel concentration
  (9.3.1)–(9.3.2); the exact partial-burning reaction zone (9.3.8)–(9.3.11), including the
  location of the sheet at the temperature maximum; the premixed-flame-regime parameters
  (Section 9.3.3); Liñán's canonical form for the near-equilibrium regime (9.3.18)–(9.3.25), its
  symmetry `γ → −γ`, and the rescaling to Liñán's original form.
* Section 9.4: the reaction-sheet solution in mixture-fraction space (9.4.5)–(9.4.12) and the
  chambered flame in `Z` (9.4.15)–(9.4.17).

The numerical fits (9.1.40)–(9.1.41), (9.3.7), (9.3.28), and (9.3.29) are correlations of
computed solutions and are not formalized here. `LawCP.Ch09.Formulation` defines (9.1.40),
(9.3.7), (9.3.28), and (9.3.29) and proves these properties: the two branches of (9.1.40) vanish
at `μ = 0` with slope `1.344`, and the branch for `μ > 0` tends to `−∞` as `μ → 1/2`; (9.3.7) has
`Δ_I(1) = 1/2` and `0 < Δ_I ≤ β²/2` for `0 < β ≤ 1`; (9.3.28) is even, positive for `|γ| < 1`,
and zero at `|γ| = 1`, with `δ_E(0) = 0.315e`; (9.3.29) has checked values at `γ = 0`, `1/2`,
and `−1`, exceeds `2.47` at `γ = −0.3`, and is positive for `−1 ≤ γ ≤ −0.3`, where the text says
that it becomes negative (see the corrigendum in the README). (9.1.41) is not formalized
(`burning_rate_relation` quotes its zero-leakage range `μ < 0.15`).

## Main results

* `coupling_from_matching` — the local coupling function `φ = Le(θ + (a + b/Le)χ − c₁ + c₂/Le)`
  from the matching relations, which turns (9.1.7) into the structure equation (9.1.19),
  Eqs. (9.1.8) and (9.1.13)–(9.1.19).
* `center_of_reaction` — the dipole strength `M₁` vanishes exactly when the sheet is at the
  center of reaction, Eqs. (9.1.21)–(9.1.23).
* `delta_closure` — with the sheet at the center of reaction, the `O(ε)` outer temperatures
  agree, `(T̃₁⁻)_{ñ_f} = (T̃₁⁺)_{ñ_f}`, Eqs. (9.1.24)–(9.1.26).
* `enthalpy_continuity` — the total-enthalpy gradient and its `O(ε)` value are continuous across
  the sheet, Eqs. (9.1.27)–(9.1.29).
* `canonical_form` — the structure equation reduces to Liñán's canonical form
  `2θ̃_ηη = θ̃e^{−(θ̃ + μη)}`, Eqs. (9.1.31)–(9.1.35).
* `burning_rate_relation` — `M₀² = LeΔ exp{K + μ[(θ̃ + η)_{−∞} − (θ̃)_∞]}`, Eq. (9.1.42).
* `standard_flame_eigenvalue` — the standard laminar flame has `LeΔ = 1`, Eq. (9.1.43).
* `near_equilibrium_vs_hot_boundary` — for `Ỹ_{O,o} > 0`, `(T̃_f)_{N.E.} > T̃_o` exactly when
  `β < 1`, Eq. (9.2.14); so `T̃_o > (T̃_f)_{N.E.}` requires `β > 1`, not merely `β > 1/2` (see
  the corrigendum in the README).
* `partial_burning_bounds` — the reactant leakage `Ỹ_{O,f}`, `Ỹ_{F,f}` at the sheet and the
  boundaries of the partial-burning regime, Eqs. (9.2.25)–(9.2.26).
* `partial_burning_profile` — `θ = θ_m − 2 ln cosh[k(χ − χ_m)]` solves `θ'' = −Δe^θ` with the
  maximum `θ(χ_m) = θ_m`, Eqs. (9.3.8)–(9.3.9).
* `partial_burning_sheet_at_max` — continuity of the `O(ε)` outer temperature places the
  reaction sheet at the temperature maximum, `χ_m = 0` (Section 9.3.2).
* `linan_canonical` — Liñán's canonical form `θ̃'' = δ(θ̃ + η)(θ̃ − η)e^{−(θ̃ + γη)}`,
  Eqs. (9.3.18)–(9.3.23).
* `linan_symmetry` — the system (9.3.23)–(9.3.25) is invariant under `γ → −γ`, `η → −η`
  (Section 9.3.4).
* `mixture_fraction_sheet` — the reaction-sheet solution in mixture-fraction space,
  Eqs. (9.4.2)–(9.4.12).
-/

namespace LawCP.Asymptotic

open Real Filter Topology Set LawCP.PremixedFlame

/-! ### Section 9.1.1: the structure equation -/

/-- Eqs. (9.1.8) and (9.1.13)–(9.1.19), the local coupling function. If `(θ − φ/Le)'' = 0` and, on one
side of the reaction zone (along the filter `l`, which is `atTop` or `atBot`), the matching relations
`θ + aχ → c₁`, `θ' → −a`, `φ − bχ → c₂` and `φ' → b` hold, then
`φ = Le(θ + (a + b/Le)χ − c₁ + c₂/Le)` everywhere. On the burned side `a = (∂T̃₀⁺/∂ñ)`,
`b = (∂Ỹ₀⁺/∂ñ) = 0`, `c₁ = −(T̃₁⁺)` and `c₂ = (Ỹ₁⁺)`, so that `φ = Le[θ + (∂T̃₀⁺/∂ñ)χ + (T̃₁⁺ + Ỹ₁⁺/Le)]`;
substituted into `θ'' = (Δ/2)φe^{−θ}` (9.1.7), this is the structure equation (9.1.19). -/
theorem coupling_from_matching {θ θ' φ φ' : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] {Le a b c1 c2 : ℝ}
    (hLe : Le ≠ 0) (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hφ : ∀ χ, HasDerivAt φ (φ' χ) χ)
    (hc : ∀ χ, HasDerivAt (fun χ => θ' χ - φ' χ / Le) 0 χ)
    (m1 : Tendsto (fun χ => θ χ + a * χ) l (𝓝 c1)) (m2 : Tendsto θ' l (𝓝 (-a)))
    (m3 : Tendsto (fun χ => φ χ - b * χ) l (𝓝 c2)) (m4 : Tendsto φ' l (𝓝 b)) :
    ∀ χ, φ χ = Le * (θ χ + (a + b / Le) * χ - c1 + c2 / Le) := by
  have hB : ∀ χ, θ' χ - φ' χ / Le = θ' 0 - φ' 0 / Le := fun χ =>
    eq_of_hasDerivAt_zero' (f := fun χ => θ' χ - φ' χ / Le) hc χ 0
  have eB : θ' 0 - φ' 0 / Le = -a - b / Le :=
    tendsto_nhds_unique tendsto_const_nhds ((m2.sub (m4.div_const Le)).congr fun χ => hB χ)
  have hd : ∀ x, HasDerivAt (fun x => θ x - φ x / Le - (-a - b / Le) * x) 0 x := by
    intro x
    refine (((hθ x).sub ((hφ x).div_const Le)).sub
      ((hasDerivAt_id' x).const_mul (-a - b / Le))).congr_deriv ?_
    rw [hB x, eB]
    ring
  have hA : ∀ χ, θ χ - φ χ / Le - (-a - b / Le) * χ = θ 0 - φ 0 / Le - (-a - b / Le) * 0 :=
    fun χ => eq_of_hasDerivAt_zero' hd χ 0
  have hAl : Tendsto (fun χ => θ χ - φ χ / Le - (-a - b / Le) * χ) l (𝓝 (c1 - c2 / Le)) :=
    (m1.sub (m3.div_const Le)).congr fun χ => by ring
  have eA : θ 0 - φ 0 / Le - (-a - b / Le) * 0 = c1 - c2 / Le :=
    tendsto_nhds_unique tendsto_const_nhds (hAl.congr fun χ => hA χ)
  intro χ
  have h1 : φ χ / Le = θ χ + (a + b / Le) * χ - c1 + c2 / Le := by
    linear_combination -((hA χ).trans eA)
  rw [div_eq_iff hLe] at h1
  linear_combination h1

/-! ### Section 9.1.2: delta-function closure and jump relations -/

/-- Eqs. (9.1.27)–(9.1.29) from the inner coupling: if `(θ − φ/Le)'' = 0` and both sides satisfy the
matching relations of `coupling_from_matching` (slopes `a^±`, `b^±`, intercepts `c₁^±`, `c₂^±`), then the
total-enthalpy gradient and its `O(ε)` value are continuous across the sheet:
`a⁻ + b⁻/Le = a⁺ + b⁺/Le` and `c₁⁻ − c₂⁻/Le = c₁⁺ − c₂⁺/Le`. With `b⁺ = (∂Ỹ₀⁺/∂ñ) = 0` the first is
(9.1.29); with `c₁ = −T̃₁`, `c₂ = Ỹ₁` the second says that `T̃₁ + Ỹ₁/Le` is continuous. -/
theorem enthalpy_continuity {θ θ' φ φ' : ℝ → ℝ} {Le ap bp c1p c2p am bm c1m c2m : ℝ}
    (hLe : Le ≠ 0) (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hφ : ∀ χ, HasDerivAt φ (φ' χ) χ)
    (hc : ∀ χ, HasDerivAt (fun χ => θ' χ - φ' χ / Le) 0 χ)
    (p1 : Tendsto (fun χ => θ χ + ap * χ) atTop (𝓝 c1p)) (p2 : Tendsto θ' atTop (𝓝 (-ap)))
    (p3 : Tendsto (fun χ => φ χ - bp * χ) atTop (𝓝 c2p)) (p4 : Tendsto φ' atTop (𝓝 bp))
    (m1 : Tendsto (fun χ => θ χ + am * χ) atBot (𝓝 c1m)) (m2 : Tendsto θ' atBot (𝓝 (-am)))
    (m3 : Tendsto (fun χ => φ χ - bm * χ) atBot (𝓝 c2m)) (m4 : Tendsto φ' atBot (𝓝 bm)) :
    am + bm / Le = ap + bp / Le ∧ c1m - c2m / Le = c1p - c2p / Le := by
  have hp := coupling_from_matching hLe hθ hφ hc p1 p2 p3 p4
  have hm := coupling_from_matching hLe hθ hφ hc m1 m2 m3 m4
  have f0 := mul_left_cancel₀ hLe ((hp 0).symm.trans (hm 0))
  have f1 := mul_left_cancel₀ hLe ((hp 1).symm.trans (hm 1))
  exact ⟨by linear_combination f0 - f1, by linear_combination f0⟩

/-- Eqs. (9.1.21)–(9.1.23): the dipole strength `M₁ = −∫(ñ − ñ_f)w̃ dñ`, as printed in (9.1.22), vanishes
exactly when the sheet is at the center of reaction, `ñ_f = ∫ñw̃ dñ / ∫w̃ dñ`. With the expansion
`−w̃ = Σ Mᵢ dⁱδ(ñ − ñ_f)/dñⁱ` as written, `M₁ = +∫(ñ − ñ_f)w̃ dñ` (`reaction_moments`); the sign
does not matter here. -/
theorem center_of_reaction {w : ℝ → ℝ} {a b nf : ℝ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b)
    (hnw : IntervalIntegrable (fun n => n * w n) MeasureTheory.volume a b)
    (h0 : (∫ n in a..b, w n) ≠ 0) :
    -(∫ n in a..b, (n - nf) * w n) = 0 ↔ nf = (∫ n in a..b, n * w n) / (∫ n in a..b, w n) := by
  have e : (∫ n in a..b, (n - nf) * w n) = (∫ n in a..b, n * w n) - nf * (∫ n in a..b, w n) := by
    have hf : (fun n => (n - nf) * w n) = fun n => n * w n - nf * w n := by
      funext n
      ring
    rw [hf, intervalIntegral.integral_sub hnw (hw.const_mul nf),
      intervalIntegral.integral_const_mul]
  rw [e, eq_div_iff h0, neg_eq_zero]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- The integration by parts behind Eqs. (9.1.25)–(9.1.26): if `u + a^±χ → c^±` as `χ → ±∞`, with
`χ(u' + a^±) → 0`, then `∫_{−R}^{R} χu'' dχ → c⁻ − c⁺` as `R → ∞`. -/
theorem first_moment_tendsto {u u' u'' : ℝ → ℝ} {ap am cp cm : ℝ}
    (hu : ∀ χ, HasDerivAt u (u' χ) χ) (hu' : ∀ χ, HasDerivAt u' (u'' χ) χ) (hc : Continuous u'')
    (hp1 : Tendsto (fun χ => u χ + ap * χ) atTop (𝓝 cp))
    (hp2 : Tendsto (fun χ => χ * (u' χ + ap)) atTop (𝓝 0))
    (hm1 : Tendsto (fun χ => u χ + am * χ) atBot (𝓝 cm))
    (hm2 : Tendsto (fun χ => χ * (u' χ + am)) atBot (𝓝 0)) :
    Tendsto (fun R => ∫ χ in (-R)..R, χ * u'' χ) atTop (𝓝 (cm - cp)) := by
  have hF : ∀ χ, HasDerivAt (fun χ => χ * u' χ - u χ) (χ * u'' χ) χ := fun χ =>
    (((hasDerivAt_id' χ).mul (hu' χ)).sub (hu χ)).congr_deriv (by ring)
  have hint : ∀ R : ℝ,
      (∫ χ in (-R)..R, χ * u'' χ) = (R * u' R - u R) - (-R * u' (-R) - u (-R)) := by
    intro R
    have hF' : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun χ => χ * u' χ - u χ) (x * u'' x) x :=
      fun x _ => hF x
    have hI : IntervalIntegrable (fun χ => χ * u'' χ) MeasureTheory.volume (-R) R :=
      (continuous_id.mul hc).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF' hI
  have hR : Tendsto (fun R => R * u' R - u R) atTop (𝓝 (0 - cp)) :=
    (hp2.sub hp1).congr fun R => by ring
  have h1 : Tendsto (fun R : ℝ => -R * (u' (-R) + am) - (u (-R) + am * -R)) atTop (𝓝 (0 - cm)) :=
    (hm2.sub hm1).comp tendsto_neg_atTop_atBot
  have hmR : Tendsto (fun R : ℝ => -R * u' (-R) - u (-R)) atTop (𝓝 (0 - cm)) :=
    h1.congr fun R => by ring
  have h2 := hR.sub hmR
  rw [show (0 - cp) - (0 - cm) = cm - cp by ring] at h2
  exact h2.congr fun R => (hint R).symm

/-- Eqs. (9.1.24)–(9.1.26), the delta-function closure: with the sheet at the center of reaction,
`∫χθ'' dχ = 0` (9.1.25), and the matching relations (9.1.13)–(9.1.14) on both sides
(`θ + (∂T̃₀^±/∂ñ)χ → −(T̃₁^±)`), the `O(ε)` outer temperatures agree: `(T̃₁⁻)_{ñ_f} = (T̃₁⁺)_{ñ_f}`. The
hypotheses `χ(θ' + a^±) → 0` say that the inner profile approaches its asymptotes faster than `1/χ`,
as the exponentially converging inner solutions do. -/
theorem delta_closure {θ θ' θ'' : ℝ → ℝ} {ap am T1p T1m : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (θ'' χ) χ) (hc : Continuous θ'')
    (hp1 : Tendsto (fun χ => θ χ + ap * χ) atTop (𝓝 (-T1p)))
    (hp2 : Tendsto (fun χ => χ * (θ' χ + ap)) atTop (𝓝 0))
    (hm1 : Tendsto (fun χ => θ χ + am * χ) atBot (𝓝 (-T1m)))
    (hm2 : Tendsto (fun χ => χ * (θ' χ + am)) atBot (𝓝 0))
    (hcenter : Tendsto (fun R => ∫ χ in (-R)..R, χ * θ'' χ) atTop (𝓝 0)) :
    T1m = T1p := by
  have h := tendsto_nhds_unique (first_moment_tendsto hθ hθ' hc hp1 hp2 hm1 hm2) hcenter
  linear_combination -h

/-- Eq. (9.1.27): the continuity of `T̃₁ + Ỹ₁/Le` (`enthalpy_continuity`) and the delta-function closure
(9.1.26) give `(Ỹ₁⁻)_{ñ_f} = (Ỹ₁⁺)_{ñ_f}`. -/
theorem species_continuity {Le T1p T1m Y1p Y1m : ℝ} (hLe : Le ≠ 0)
    (hH : -T1m - Y1m / Le = -T1p - Y1p / Le) (hT : T1m = T1p) : Y1m = Y1p := by
  have h : Y1m / Le = Y1p / Le := by linear_combination -hH - hT
  have key : Y1m - Y1p = Le * (Y1m / Le - Y1p / Le) := by field_simp_ring
  rw [h, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

/-- Eq. (9.1.28) from the inner structure: with `w̃ = −θ''` (9.1.24) and `θ' → −(∂T̃₀^±/∂ñ)` as `χ → ±∞`
(9.1.14), the source strength `M₀ = −∫w̃ dñ = ∫θ'' dχ` tends to `(∂T̃₀⁻/∂ñ) − (∂T̃₀⁺/∂ñ)`, the total heat
conducted away from the sheet. -/
theorem reaction_strength {θ' θ'' : ℝ → ℝ} {ap am : ℝ} (hθ' : ∀ χ, HasDerivAt θ' (θ'' χ) χ)
    (hc : Continuous θ'') (hp : Tendsto θ' atTop (𝓝 (-ap))) (hm : Tendsto θ' atBot (𝓝 (-am))) :
    Tendsto (fun R => ∫ χ in (-R)..R, θ'' χ) atTop (𝓝 (am - ap)) := by
  have hint : ∀ R : ℝ, (∫ χ in (-R)..R, θ'' χ) = θ' R - θ' (-R) := by
    intro R
    have hF' : ∀ x ∈ uIcc (-R) R, HasDerivAt θ' (θ'' x) x := fun x _ => hθ' x
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF' (hc.intervalIntegrable _ _)
  have h1 : Tendsto (fun R : ℝ => θ' (-R)) atTop (𝓝 (-am)) := hm.comp tendsto_neg_atTop_atBot
  have h2 := hp.sub h1
  rw [show -ap - -am = am - ap by ring] at h2
  exact h2.congr fun R => (hint R).symm

/-! ### Section 9.1.3: reduction to canonical form -/

/-- Eqs. (9.1.31)–(9.1.35), reduction to canonical form. Let `θ'' = (LeΔ/2)(θ + aχ + K)e^{−θ}` (9.1.19), with
`a = (∂T̃₀⁺/∂ñ)` and `K = (T̃₁⁺ + Ỹ₁⁺/Le)`. With `μM₀ = −a` (9.1.33), `LeΔe^C = M₀²` (that is,
`C = ln[M₀²/(LeΔ)]`), `p = K − C` (9.1.34), `η = M₀χ − p/μ` (9.1.32) and `θ̃ = θ − μη + C` (9.1.31), the
reduced temperature satisfies `2θ̃_ηη = θ̃e^{−(θ̃ + μη)}` (9.1.35). Here `χ = (η + p/μ)/M₀`, and the first two
parts give `θ̃_η = θ_χ/M₀ − μ` and `θ̃_ηη = θ_χχ/M₀²`. -/
theorem canonical_form {θ θ' θ'' : ℝ → ℝ} {LΔ a K M0 μ C p : ℝ} (hM0 : M0 ≠ 0) (hμ0 : μ ≠ 0)
    (hμ : μ * M0 = -a) (hC : LΔ * Real.exp C = M0 ^ 2) (hp : p = K - C)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (θ'' χ) χ)
    (hs : ∀ χ, θ'' χ = LΔ / 2 * (θ χ + a * χ + K) * Real.exp (-θ χ)) (η : ℝ) :
    HasDerivAt (fun η => θ ((η + p / μ) / M0) - μ * η + C) (θ' ((η + p / μ) / M0) / M0 - μ) η ∧
      HasDerivAt (fun η => θ' ((η + p / μ) / M0) / M0 - μ) (θ'' ((η + p / μ) / M0) / M0 ^ 2) η ∧
      2 * (θ'' ((η + p / μ) / M0) / M0 ^ 2) = (θ ((η + p / μ) / M0) - μ * η + C) *
        Real.exp (-((θ ((η + p / μ) / M0) - μ * η + C) + μ * η)) := by
  have hx : HasDerivAt (fun η => (η + p / μ) / M0) (1 / M0) η :=
    ((hasDerivAt_id' η).add_const (p / μ)).div_const M0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun η => θ ((η + p / μ) / M0)) (θ' ((η + p / μ) / M0) * (1 / M0)) η :=
      (hθ _).comp η hx
    exact ((h1.sub ((hasDerivAt_id' η).const_mul μ)).add_const C).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun η => θ' ((η + p / μ) / M0)) (θ'' ((η + p / μ) / M0) * (1 / M0)) η :=
      (hθ' _).comp η hx
    exact ((h1.div_const M0).sub_const μ).congr_deriv (by ring)
  · have hax : a * ((η + p / μ) / M0) = -(μ * η) - p := by
      rw [show a = -(μ * M0) by linear_combination hμ]
      field_simp_ring
    have hL : LΔ = M0 ^ 2 * Real.exp (-C) := by
      rw [← hC, mul_assoc, ← Real.exp_add]
      simp
    have he : Real.exp (-((θ ((η + p / μ) / M0) - μ * η + C) + μ * η))
        = Real.exp (-θ ((η + p / μ) / M0)) * Real.exp (-C) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hs, hax, he, hL, hp]
    field_simp_ring

/-- `x ↦ (x + q)/M` tends to `±∞` with `x` when `M > 0`. -/
theorem tendsto_shift_div_atTop {q M : ℝ} (hM : 0 < M) :
    Tendsto (fun x : ℝ => (x + q) / M) atTop atTop :=
  (tendsto_atTop_add_const_right atTop q tendsto_id).atTop_div_const hM

/-- `x ↦ (x + q)/M` tends to `−∞` as `x → −∞` when `M > 0`. -/
theorem tendsto_shift_div_atBot {q M : ℝ} (hM : 0 < M) :
    Tendsto (fun x : ℝ => (x + q) / M) atBot atBot :=
  (tendsto_atBot_add_const_right atBot q tendsto_id).atBot_div_const hM

/-- Eqs. (9.1.36)–(9.1.37): if `θ' → −(∂T̃₀^±/∂ñ)` as `χ → ±∞` (9.1.14), `M₀ = (∂T̃₀⁻/∂ñ) − (∂T̃₀⁺/∂ñ) > 0`
(9.1.28) and `μM₀ = −(∂T̃₀⁺/∂ñ)` (9.1.33), then `θ̃_η → −1` as `η → −∞` and `θ̃_η → 0` as `η → ∞`. -/
theorem canonical_bc {θ' : ℝ → ℝ} {ap am M0 μ p : ℝ} (hM0 : 0 < M0) (hM : M0 = am - ap)
    (hμ : μ * M0 = -ap) (hp : Tendsto θ' atTop (𝓝 (-ap))) (hm : Tendsto θ' atBot (𝓝 (-am))) :
    Tendsto (fun η => θ' ((η + p / μ) / M0) / M0 - μ) atBot (𝓝 (-1)) ∧
      Tendsto (fun η => θ' ((η + p / μ) / M0) / M0 - μ) atTop (𝓝 0) := by
  have hM0' : M0 ≠ 0 := hM0.ne'
  have e1 : -am / M0 - μ = -1 := by
    have key : M0 * (-am / M0 - μ - -1) = -am - μ * M0 + M0 := by field_simp_ring
    have h0 : -am - μ * M0 + M0 = 0 := by rw [hμ]; linarith
    rw [h0] at key
    linear_combination (mul_eq_zero.mp key).resolve_left hM0'
  have e2 : -ap / M0 - μ = 0 := by
    have key : M0 * (-ap / M0 - μ) = -ap - μ * M0 := by field_simp_ring
    have h0 : -ap - μ * M0 = 0 := by rw [hμ]; ring
    rw [h0] at key
    exact (mul_eq_zero.mp key).resolve_left hM0'
  have hb : Tendsto (fun η => θ' ((η + p / μ) / M0) / M0 - μ) atBot (𝓝 (-am / M0 - μ)) :=
    ((hm.comp (tendsto_shift_div_atBot (q := p / μ) hM0)).div_const M0).sub_const μ
  have ht : Tendsto (fun η => θ' ((η + p / μ) / M0) / M0 - μ) atTop (𝓝 (-ap / M0 - μ)) :=
    ((hp.comp (tendsto_shift_div_atTop (q := p / μ) hM0)).div_const M0).sub_const μ
  rw [e1] at hb
  rw [e2] at ht
  exact ⟨hb, ht⟩

/-- Eqs. (9.1.38)–(9.1.39), and Problem 9.3, Eqs. (9.S.3.10)–(9.S.3.11): with the matching relations
(9.1.13), `θ + a^±χ → −(T̃₁^±)` as `χ → ±∞`, and `M₀ = a⁻ − a⁺ > 0`, the canonical variables satisfy
`θ̃ → K − (T̃₁⁺)` as `η → ∞` and `θ̃ + η → K − (T̃₁⁻) − p/μ` as `η → −∞`, where `K = (T̃₁⁺ + Ỹ₁⁺/Le)`.
With the delta-function closure `T̃₁⁻ = T̃₁⁺` these are (9.1.39) and (9.1.38); with Liñán's closure
`T̃₁⁻ = 0` they are (9.S.3.11) and (9.S.3.10). -/
theorem canonical_matching {θ : ℝ → ℝ} {ap am T1p T1m K M0 μ C p : ℝ} (hM0 : 0 < M0)
    (hM : M0 = am - ap) (hμ0 : μ ≠ 0) (hμ : μ * M0 = -ap) (hp : p = K - C)
    (h13p : Tendsto (fun χ => θ χ + ap * χ) atTop (𝓝 (-T1p)))
    (h13m : Tendsto (fun χ => θ χ + am * χ) atBot (𝓝 (-T1m))) :
    Tendsto (fun η => θ ((η + p / μ) / M0) - μ * η + C) atTop (𝓝 (K - T1p)) ∧
      Tendsto (fun η => θ ((η + p / μ) / M0) - μ * η + C + η) atBot (𝓝 (K - T1m - p / μ)) := by
  have hM0' : M0 ≠ 0 := hM0.ne'
  have hμη : ∀ η, μ * η = -(ap * ((η + p / μ) / M0)) - p := by
    intro η
    rw [show ap = -(μ * M0) by linear_combination hμ]
    field_simp_ring
  have hamx : ∀ η, am * ((η + p / μ) / M0) = η + p / μ + ap * ((η + p / μ) / M0) := by
    intro η
    rw [show am = M0 + ap by linarith]
    field_simp_ring
  have e1 : ∀ η, θ ((η + p / μ) / M0) - μ * η + C
      = θ ((η + p / μ) / M0) + ap * ((η + p / μ) / M0) + K := by
    intro η
    linear_combination -(hμη η) + hp
  have e2 : ∀ η, θ ((η + p / μ) / M0) - μ * η + C + η
      = θ ((η + p / μ) / M0) + am * ((η + p / μ) / M0) + (K - p / μ) := by
    intro η
    linear_combination e1 η - hamx η
  have g1 : Tendsto (fun η => θ ((η + p / μ) / M0) + ap * ((η + p / μ) / M0) + K) atTop
      (𝓝 (-T1p + K)) := (h13p.comp (tendsto_shift_div_atTop (q := p / μ) hM0)).add_const K
  have g2 : Tendsto (fun η => θ ((η + p / μ) / M0) + am * ((η + p / μ) / M0) + (K - p / μ)) atBot
      (𝓝 (-T1m + (K - p / μ))) :=
      (h13m.comp (tendsto_shift_div_atBot (q := p / μ) hM0)).add_const (K - p / μ)
  rw [show -T1p + K = K - T1p by ring] at g1
  rw [show -T1m + (K - p / μ) = K - T1m - p / μ by ring] at g2
  exact ⟨g1.congr fun η => (e1 η).symm, g2.congr fun η => (e2 η).symm⟩

/-- Eq. (9.1.42). By (9.1.34), `ln[M₀²/(LeΔ)] = K − p`, and by (9.1.38)–(9.1.39),
`(θ̃ + η)_{−∞} = (θ̃)_∞ − p/μ`, so `p = μ[(θ̃)_∞ − (θ̃ + η)_{−∞}]`. Hence
`M₀² = LeΔ exp{K + μ[(θ̃ + η)_{−∞} − (θ̃)_∞]}` with `K = (T̃₁⁺ + Ỹ₁⁺/Le)`, as printed. Without leakage,
`(θ̃)_∞ = 0`, as for `μ < 0.15` in (9.1.41), the exponent is `K + μ(θ̃ + η)_{−∞}`. -/
theorem burning_rate_relation {LΔ K M0 μ C p A B : ℝ} (hμ0 : μ ≠ 0)
    (hC : LΔ * Real.exp C = M0 ^ 2) (hp : p = K - C) (h38 : A = B - p / μ) :
    M0 ^ 2 = LΔ * Real.exp (K + μ * A - μ * B) := by
  have key : μ * (B - A) = p := by
    rw [h38]
    field_simp_ring
  rw [← hC]
  congr 2
  linear_combination hp + key

/-- If `f + mχ → c` as `χ → −∞` with `m > 0`, then `f → ∞` as `χ → −∞`. -/
theorem tendsto_atTop_of_linear_intercept {f : ℝ → ℝ} {m c : ℝ} (hm : 0 < m)
    (h : Tendsto (fun χ => f χ + m * χ) atBot (𝓝 c)) : Tendsto f atBot atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have h0 : ∀ᶠ y in 𝓝 c, c - 1 < y := lt_mem_nhds (by linarith)
  have h1 : ∀ᶠ χ in atBot, c - 1 < f χ + m * χ := h.eventually h0
  have h2 : ∀ᶠ χ in atBot, m * χ ≤ c - 1 - b :=
    (tendsto_id.const_mul_atBot hm).eventually (eventually_le_atBot (c - 1 - b))
  filter_upwards [h1, h2] with χ hχ1 hχ2
  linarith

/-- The structure equation with an adiabatic, unperturbed downstream, `θ'' = (Λ/2)θe^{−θ}` with
`θ, θ' → 0` as `χ → ∞` and `θ + M₀χ → c`, `θ' → −M₀` as `χ → −∞`, has the eigenvalue `Λ = M₀²`. This is
(9.1.42) with `μ = (T̃₁⁺) = (Ỹ₁⁺) = 0`, proved from the first integral of the structure equation. -/
theorem adiabatic_eigenvalue {θ θ' : ℝ → ℝ} {Λ M0 c : ℝ} (hM0 : 0 < M0)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto (fun χ => θ χ + M0 * χ) atBot (𝓝 c)) (hm1 : Tendsto θ' atBot (𝓝 (-M0))) :
    Λ = M0 ^ 2 := by
  obtain ⟨hG, hG0, hGinf⟩ := G1_props
  have h := structure_eigenvalue (g := fun u => u * Real.exp (-u))
    (G := fun u => (1 + u) * Real.exp (-u)) hθ hθ' hG hG0 hGinf hp0 hp1
    (tendsto_atTop_of_linear_intercept hM0 hm0) hm1
  linear_combination h

/-- Eq. (9.1.43): for the standard laminar flame, `T̃₀⁻ = T̃_u + e^{ñ − ñ_f}` (with `T̃_f = T̃_u + 1`) has
`M₀ = (dT̃₀⁻/dñ)_{ñ_f} = 1`, the downstream is adiabatic and unperturbed, and the structure equation then
gives `LeΔ = 1`, equivalent to (7.5.50). -/
theorem standard_flame_eigenvalue {θ θ' : ℝ → ℝ} {LΔ Tu nf c : ℝ}
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (LΔ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto (fun χ => θ χ + χ) atBot (𝓝 c)) (hm1 : Tendsto θ' atBot (𝓝 (-1))) :
    HasDerivAt (fun n => Tu + Real.exp (n - nf)) 1 nf ∧ LΔ = 1 := by
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id' nf).sub_const nf).exp.const_add Tu).congr_deriv
      (by rw [sub_self, Real.exp_zero, mul_one])
  · have hm0' : Tendsto (fun χ => θ χ + 1 * χ) atBot (𝓝 c) := hm0.congr fun χ => by ring
    have h := adiabatic_eigenvalue one_pos hθ hθ' hp0 hp1 hm0' hm1
    linear_combination h

/-! ### Section 9.2: nonpremixed flame regimes in the chambered flame -/

/-- Eqs. (9.2.1) and (9.2.3)–(9.2.6): with `T̃(0) = T̃_o`, `Ỹ_O(0) = Ỹ_{O,o}`, `Ỹ_F(0) = 0` and `T̃(1) = T̃_ℓ`,
`Ỹ_O(1) = 0`, `Ỹ_F(1) = 1`, the coupling functions `T̃ + Ỹ_O` and `T̃ + Ỹ_F` (affine by (9.2.3)) are
`T̃ + Ỹ_O = T̃_ℓ + (β + Ỹ_{O,o})(1 − x̃)` and `T̃ + Ỹ_F = T̃_o + (1 − β)x̃`, with `β = T̃_o − T̃_ℓ`. -/
theorem chambered_coupling {u u' v v' : ℝ → ℝ} {To Tl YOo b : ℝ} (hb : b = To - Tl)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x) (hu' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u' 0 x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x) (hv' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v' 0 x)
    (hu0 : u 0 = To + YOo) (hu1 : u 1 = Tl + 0) (hv0 : v 0 = To + 0) (hv1 : v 1 = Tl + 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = Tl + (b + YOo) * (1 - x) ∧ v x = To + (1 - b) * x := by
  intro x hx
  have h1 := affine_interp_of_deriv2_zero one_pos hu hu' x hx
  have h2 := affine_interp_of_deriv2_zero one_pos hv hv' x hx
  rw [hu0, hu1] at h1
  rw [hv0, hv1] at h2
  constructor
  · rw [h1, hb]
    ring
  · rw [h2, hb]
    ring

/-- Eqs. (9.2.9)–(9.2.11): in an equilibrium region with `Ỹ_O ≡ 0` the temperature is
`T̃ = (T̃_o + Ỹ_{O,o}) − (β + Ỹ_{O,o})x̃`, and with `Ỹ_F ≡ 0` it is `T̃ = T̃_o + (1 − β)x̃`; in a frozen region it is
any line `c₁ + c₂x̃` (`affine_of_deriv2_zero`). -/
theorem equilibrium_profiles {To Tl YOo b x T YO YF : ℝ} (hb : b = To - Tl)
    (hO : T + YO = Tl + (b + YOo) * (1 - x)) (hF : T + YF = To + (1 - b) * x) :
    (YO = 0 → T = (To + YOo) - (b + YOo) * x) ∧ (YF = 0 → T = To + (1 - b) * x) := by
  constructor
  · intro h
    rw [h, add_zero] at hO
    rw [hO, hb]
    ring
  · intro h
    rw [h, add_zero] at hF
    exact hF

/-- Eqs. (9.2.12)–(9.2.15), the near-equilibrium regime: the equilibrium lines `T̃ = T̃_o + (1 − β)x̃` (`Ỹ_F = 0`)
and `T̃ = T̃_ℓ + (β + Ỹ_{O,o})(1 − x̃)` (`Ỹ_O = 0`) meet exactly at `x̃_f = Ỹ_{O,o}/(1 + Ỹ_{O,o})`. -/
theorem near_equilibrium_location {To Tl YOo b xf : ℝ} (hb : b = To - Tl) (hY : 1 + YOo ≠ 0) :
    To + (1 - b) * xf = Tl + (b + YOo) * (1 - xf) ↔ xf = YOo / (1 + YOo) := by
  rw [eq_div_iff hY]
  constructor
  · intro h
    linear_combination h + hb
  · intro h
    linear_combination h - hb

/-- Eq. (9.2.14): the near-equilibrium flame temperature,
`T̃_f = T̃_o + (1 − β)Ỹ_{O,o}/(1 + Ỹ_{O,o}) = T̃_ℓ + (β + Ỹ_{O,o})/(1 + Ỹ_{O,o})`. -/
theorem near_equilibrium_temperature {To Tl YOo b : ℝ} (hb : b = To - Tl) (hY : 1 + YOo ≠ 0) :
    To + (1 - b) * (YOo / (1 + YOo)) = Tl + (b + YOo) / (1 + YOo) := by
  rw [hb]
  field_simp_ring

/-- Eq. (9.2.14) and Figures 9.2.3–9.2.5: for `Ỹ_{O,o} > 0`, the near-equilibrium flame is hotter than the
hot boundary, `(T̃_f)_{N.E.} > T̃_o`, exactly when `β < 1`. So `T̃_o > (T̃_f)_{N.E.}` requires `β > 1` (where
the ignition analysis of Section 9.3.1 breaks down), not merely `β > 1/2` (see the corrigendum in the
README). -/
theorem near_equilibrium_vs_hot_boundary {To b YOo : ℝ} (hY : 0 < YOo) :
    To < To + (1 - b) * (YOo / (1 + YOo)) ↔ b < 1 := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = YOo / (1 + YOo) := ⟨_, rfl⟩
  have hq : 0 < q := by
    rw [hqdef]
    exact div_pos hY (by linarith)
  rw [← hqdef]
  constructor
  · intro h
    by_contra hc
    have h1 : 0 ≤ (b - 1) * q := mul_nonneg (by linarith) hq.le
    nlinarith
  · intro h
    have h1 : 0 < (1 - b) * q := mul_pos (by linarith) hq
    linarith

/-- Eqs. (9.2.19)–(9.2.21), the partial-burning regime: the frozen profiles on the two sides have slopes
`(T̃_f − T̃_o)/x̃_f` and `−(T̃_f − T̃_ℓ)/(1 − x̃_f)`; equal heat conduction to the two sides (Section 9.3.2)
means `(T̃_f − T̃_o)/x̃_f = (T̃_f − T̃_ℓ)/(1 − x̃_f)`, that is, `x̃_f = (T̃_f − T̃_o)/[(T̃_f − T̃_o) + (T̃_f − T̃_ℓ)]`. -/
theorem partial_burning_location {To Tl Tf xf : ℝ} (hx0 : xf ≠ 0) (hx1 : 1 - xf ≠ 0)
    (hs : (Tf - To) + (Tf - Tl) ≠ 0) :
    (Tf - To) / xf = (Tf - Tl) / (1 - xf) ↔ xf = (Tf - To) / ((Tf - To) + (Tf - Tl)) := by
  rw [div_eq_div_iff hx0 hx1, eq_div_iff hs]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Eqs. (9.2.25)–(9.2.26) and Section 9.2.3: in the partial-burning regime, with `D = T̃_f − T̃_o > 0`,
`T̃_f > T̃_ℓ` and the sheet location (9.2.21), the coupling functions give
`Ỹ_{O,f}[(T̃_f − T̃_o) + (T̃_f − T̃_ℓ)] = (T̃_f − T̃_ℓ)(Ỹ_{O,o} − 2D)` and
`Ỹ_{F,f}[(T̃_f − T̃_o) + (T̃_f − T̃_ℓ)] = D(1 − 2β − 2D)`. Hence `Ỹ_{O,f} > 0 ⟺ Ỹ_{O,o} > 2D`,
`Ỹ_{F,f} > 0 ⟺ 1 − 2β > 2D`, the regime requires `β < 1/2`, and at its boundary with the premixed-flame
regime with fuel leakage (`Ỹ_{O,f} = 0 < Ỹ_{F,f}`), `Ỹ_{O,o} + 2β < 1`. -/
theorem partial_burning_bounds {To Tl Tf YOo b xf YOf YFf : ℝ} (hb : b = To - Tl)
    (hD : 0 < Tf - To) (hDl : 0 < Tf - Tl) (hxf : xf = (Tf - To) / ((Tf - To) + (Tf - Tl)))
    (hO : Tf + YOf = Tl + (b + YOo) * (1 - xf)) (hF : Tf + YFf = To + (1 - b) * xf) :
    (0 < YOf ↔ 2 * (Tf - To) < YOo) ∧ (0 < YFf ↔ 2 * (Tf - To) < 1 - 2 * b) ∧
      (0 < YFf → b < 1 / 2) ∧ (YOf = 0 → 0 < YFf → YOo + 2 * b < 1) := by
  have hS : 0 < (Tf - To) + (Tf - Tl) := by linarith
  have hS' : (Tf - To) + (Tf - Tl) ≠ 0 := hS.ne'
  have hx : xf * ((Tf - To) + (Tf - Tl)) = Tf - To := by
    rw [hxf]
    field_simp
  have eO : YOf * ((Tf - To) + (Tf - Tl)) = (Tf - Tl) * (YOo - 2 * (Tf - To)) := by
    linear_combination ((Tf - To) + (Tf - Tl)) * hO + (Tf - Tl) * hb - (b + YOo) * hx
  have eF : YFf * ((Tf - To) + (Tf - Tl)) = (Tf - To) * (1 - 2 * b - 2 * (Tf - To)) := by
    linear_combination ((Tf - To) + (Tf - Tl)) * hF + (Tf - To) * hb + (1 - b) * hx
  have iO : 0 < YOf ↔ 2 * (Tf - To) < YOo := by
    constructor
    · intro h
      by_contra hc
      have h1 : 0 ≤ (Tf - Tl) * (2 * (Tf - To) - YOo) := mul_nonneg hDl.le (by linarith)
      have h2 := mul_pos h hS
      nlinarith
    · intro h
      have h1 : 0 < (Tf - Tl) * (YOo - 2 * (Tf - To)) := mul_pos hDl (by linarith)
      by_contra hc
      have h2 : 0 ≤ -YOf * ((Tf - To) + (Tf - Tl)) := mul_nonneg (by linarith) hS.le
      nlinarith
  have iF : 0 < YFf ↔ 2 * (Tf - To) < 1 - 2 * b := by
    constructor
    · intro h
      by_contra hc
      have h1 : 0 ≤ (Tf - To) * (2 * (Tf - To) - (1 - 2 * b)) := mul_nonneg hD.le (by linarith)
      have h2 := mul_pos h hS
      nlinarith
    · intro h
      have h1 : 0 < (Tf - To) * (1 - 2 * b - 2 * (Tf - To)) := mul_pos hD (by linarith)
      by_contra hc
      have h2 : 0 ≤ -YFf * ((Tf - To) + (Tf - Tl)) := mul_nonneg (by linarith) hS.le
      nlinarith
  refine ⟨iO, iF, fun h => ?_, fun h0 h => ?_⟩
  · have := iF.mp h
    linarith
  · have h1 := iF.mp h
    rw [h0, zero_mul] at eO
    have h2 : YOo - 2 * (Tf - To) = 0 :=
      (mul_eq_zero.mp eO.symm).resolve_left hDl.ne'
    linarith

/-- Eqs. (9.2.22)–(9.2.24), the nearly frozen regime: the frozen line `T̃ = T̃_o + (T̃_ℓ − T̃_o)x̃ = T̃_o − βx̃`
gives, through the coupling functions, `Ỹ_F = x̃` and `Ỹ_O = (1 − x̃)Ỹ_{O,o}`. -/
theorem nearly_frozen_profiles {To Tl YOo b x T YO YF : ℝ} (hb : b = To - Tl)
    (hT : T = To + (Tl - To) * x) (hO : T + YO = Tl + (b + YOo) * (1 - x))
    (hF : T + YF = To + (1 - b) * x) :
    T = To - b * x ∧ YF = x ∧ YO = (1 - x) * YOo :=
  ⟨by linear_combination hT + x * hb, by linear_combination hF - hT - x * hb,
    by linear_combination hO - hT + (1 - x) * hb⟩

/-! ### Section 9.3: structure of nonpremixed flames -/

/-- Eqs. (9.3.1)–(9.3.2): near the hot boundary, with `x̃ = εχ` and `T̃ = T̃_o + ε(θ − βχ)`, the coupling
function (9.2.5) gives the `O(ε)` fuel concentration `Ỹ_F = ε(χ − θ)`. -/
theorem nearly_frozen_inner_fuel {To b ε χ θ T YF : ℝ} (hT : T = To + ε * (θ - b * χ))
    (hF : T + YF = To + (1 - b) * (ε * χ)) : YF = ε * (χ - θ) := by
  linear_combination hF - hT

/-- Eq. (9.3.4): the outer solution `T̃ = T̃_o − βx̃ + εc₁(1 − x̃)` satisfies `T̃'' = 0` and `T̃(1) = T̃_ℓ`. -/
theorem nearly_frozen_outer {To Tl b ε c1 : ℝ} (hb : b = To - Tl) (x : ℝ) :
    HasDerivAt (fun x => To - b * x + ε * c1 * (1 - x)) (-b - ε * c1) x ∧
      To - b * 1 + ε * c1 * (1 - 1) = Tl := by
  refine ⟨?_, by rw [hb]; ring⟩
  have h := (((hasDerivAt_id' x).const_mul b).const_sub To).add
    (((hasDerivAt_id' x).const_sub 1).const_mul (ε * c1))
  exact h.congr_deriv (by ring)

/-! ### Section 9.3.2: the partial-burning reaction zone -/

/-- Eq. (9.3.8): `θ(χ) = θ_m − ln cosh²[k(χ − χ_m)] = θ_m − 2 ln cosh[k(χ − χ_m)]`, with `2k² = Δe^{θ_m}`
(that is, `k = (Δe^{θ_m}/2)^{1/2}`), has `θ' = −2k sinh z/cosh z` and `θ'' = −2k²/cosh²z`, `z = k(χ − χ_m)`, and
solves `θ'' = −Δe^θ` with the maximum `θ(χ_m) = θ_m`, `θ'(χ_m) = 0` (9.3.9). -/
theorem partial_burning_profile {Δ θm χm k : ℝ} (hk : 2 * k ^ 2 = Δ * Real.exp θm) (χ : ℝ) :
    HasDerivAt (fun χ => θm - 2 * Real.log (Real.cosh (k * (χ - χm))))
        (-(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm)))) χ ∧
      HasDerivAt (fun χ => -(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm))))
        (-(2 * k ^ 2) / Real.cosh (k * (χ - χm)) ^ 2) χ ∧
      -(2 * k ^ 2) / Real.cosh (k * (χ - χm)) ^ 2
        = -Δ * Real.exp (θm - 2 * Real.log (Real.cosh (k * (χ - χm)))) ∧
      θm - 2 * Real.log (Real.cosh (k * (χm - χm))) = θm ∧
      -(2 * k) * (Real.sinh (k * (χm - χm)) / Real.cosh (k * (χm - χm))) = 0 := by
  have hz : HasDerivAt (fun χ => k * (χ - χm)) k χ :=
    (((hasDerivAt_id' χ).sub_const χm).const_mul k).congr_deriv (mul_one k)
  have hc : HasDerivAt (fun χ => Real.cosh (k * (χ - χm))) (Real.sinh (k * (χ - χm)) * k) χ :=
    (Real.hasDerivAt_cosh _).comp χ hz
  have hs : HasDerivAt (fun χ => Real.sinh (k * (χ - χm))) (Real.cosh (k * (χ - χm)) * k) χ :=
    (Real.hasDerivAt_sinh _).comp χ hz
  have hcpos : 0 < Real.cosh (k * (χ - χm)) := Real.cosh_pos _
  have h1 := Real.cosh_sq_sub_sinh_sq (k * (χ - χm))
  refine ⟨?_, ?_, ?_, by simp, by simp⟩
  · exact (((hc.log hcpos.ne').const_mul 2).const_sub θm).congr_deriv (by ring)
  · refine ((hs.div hc hcpos.ne').const_mul (-(2 * k))).congr_deriv ?_
    linear_combination (-(2 * k ^ 2) / Real.cosh (k * (χ - χm)) ^ 2) * h1
  · have e1 : Real.exp (θm - 2 * Real.log (Real.cosh (k * (χ - χm))))
        = Real.exp θm / Real.cosh (k * (χ - χm)) ^ 2 := by
      rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hcpos, sq]
    linear_combination (-1 / Real.cosh (k * (χ - χm)) ^ 2) * hk + Δ * e1

/-- `sinh z/cosh z → 1` as `z → ∞`: `sinh z/cosh z = (1 − e^{−2z})/(1 + e^{−2z})`. -/
theorem tendsto_sinh_div_cosh_atTop :
    Tendsto (fun z => Real.sinh z / Real.cosh z) atTop (𝓝 1) := by
  have e : ∀ z, Real.sinh z / Real.cosh z
      = (1 - Real.exp (-z) ^ 2) / (1 + Real.exp (-z) ^ 2) := by
    intro z
    have h2 : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add]
      simp
    have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have hd : 1 + Real.exp (-z) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hc hd, Real.sinh_eq, Real.cosh_eq]
    linear_combination Real.exp (-z) * h2
  have hu : Tendsto (fun z => Real.exp (-z)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h : Tendsto (fun z => (1 - Real.exp (-z) ^ 2) / (1 + Real.exp (-z) ^ 2)) atTop
      (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
    ((hu.pow 2).const_sub 1).div ((hu.pow 2).const_add 1) (by norm_num)
  rw [show ((1 : ℝ) - 0 ^ 2) / (1 + 0 ^ 2) = 1 by norm_num] at h
  exact h.congr fun z => (e z).symm

/-- `sinh z/cosh z → −1` as `z → −∞`, by oddness. -/
theorem tendsto_sinh_div_cosh_atBot :
    Tendsto (fun z => Real.sinh z / Real.cosh z) atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun z : ℝ => Real.sinh (-z) / Real.cosh (-z)) atBot (𝓝 1) :=
    tendsto_sinh_div_cosh_atTop.comp tendsto_neg_atBot_atTop
  refine h1.neg.congr fun z => ?_
  rw [Real.sinh_neg, Real.cosh_neg, neg_div, neg_neg]

/-- `χ ↦ k(χ − χ_m)` tends to `∞` with `χ` for `k > 0`. -/
theorem tendsto_scaled_atTop {k χm : ℝ} (hk : 0 < k) :
    Tendsto (fun χ : ℝ => k * (χ - χm)) atTop atTop := by
  have h0 : Tendsto (fun χ : ℝ => χ + -χm) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-χm) tendsto_id
  exact (h0.const_mul_atTop hk).congr fun χ => by ring

/-- `χ ↦ k(χ − χ_m)` tends to `−∞` as `χ → −∞` for `k > 0`. -/
theorem tendsto_scaled_atBot {k χm : ℝ} (hk : 0 < k) :
    Tendsto (fun χ : ℝ => k * (χ - χm)) atBot atBot := by
  have h0 : Tendsto (fun χ : ℝ => χ + -χm) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-χm) tendsto_id
  exact (h0.const_mul_atBot hk).congr fun χ => by ring

/-- Eq. (9.3.11): the slopes of the partial-burning profile tend to `∓(2Δe^{θ_m})^{1/2}` as `χ → ±∞`. They
have equal magnitude, so the reaction sheet loses heat to the fuel and oxidizer sides at equal rates. -/
theorem partial_burning_slopes {Δ θm χm k : ℝ} (hk0 : 0 < k) (hk : 2 * k ^ 2 = Δ * Real.exp θm) :
    Tendsto (fun χ => -(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm)))) atTop
        (𝓝 (-Real.sqrt (2 * Δ * Real.exp θm))) ∧
      Tendsto (fun χ => -(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm)))) atBot
        (𝓝 (Real.sqrt (2 * Δ * Real.exp θm))) := by
  have hsq : Real.sqrt (2 * Δ * Real.exp θm) = 2 * k := by
    rw [show 2 * Δ * Real.exp θm = (2 * k) ^ 2 by linear_combination -2 * hk]
    exact Real.sqrt_sq (by linarith)
  have ht : Tendsto (fun χ => -(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm))))
      atTop (𝓝 (-(2 * k) * 1)) :=
    (tendsto_sinh_div_cosh_atTop.comp (tendsto_scaled_atTop (χm := χm) hk0)).const_mul (-(2 * k))
  have hb : Tendsto (fun χ => -(2 * k) * (Real.sinh (k * (χ - χm)) / Real.cosh (k * (χ - χm))))
      atBot (𝓝 (-(2 * k) * -1)) :=
    (tendsto_sinh_div_cosh_atBot.comp (tendsto_scaled_atBot (χm := χm) hk0)).const_mul (-(2 * k))
  rw [hsq]
  rw [show -(2 * k) * 1 = -(2 * k) by ring] at ht
  rw [show -(2 * k) * -1 = 2 * k by ring] at hb
  exact ⟨ht, hb⟩

/-- `2 ln cosh z = 2z + 2 ln(1 + e^{−2z}) − ln 4`. -/
theorem two_log_cosh (z : ℝ) :
    2 * Real.log (Real.cosh z) = 2 * z + 2 * Real.log (1 + Real.exp (-z) ^ 2) - Real.log 4 := by
  have h : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add]
    simp
  have hc : Real.cosh z = Real.exp z * (1 + Real.exp (-z) ^ 2) / 2 := by
    rw [Real.cosh_eq]
    linear_combination (-(Real.exp (-z) / 2)) * h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hpos : 0 < 1 + Real.exp (-z) ^ 2 := by positivity
  have hprod : Real.exp z * (1 + Real.exp (-z) ^ 2) ≠ 0 := by positivity
  rw [hc, Real.log_div hprod (by norm_num : (2 : ℝ) ≠ 0), Real.log_mul (Real.exp_pos z).ne' hpos.ne',
    Real.log_exp, h4]
  ring

/-- Eq. (9.3.10): `θ − [θ_m − 2k(χ − χ_m) + ln 4] → 0` as `χ → ∞` and `θ − [θ_m + 2k(χ − χ_m) + ln 4] → 0` as
`χ → −∞`, with `2k = (2Δe^{θ_m})^{1/2}`. -/
theorem partial_burning_asymptotes {θm χm k : ℝ} (hk0 : 0 < k) :
    Tendsto (fun χ => θm - 2 * Real.log (Real.cosh (k * (χ - χm)))
        - (θm - 2 * k * (χ - χm) + Real.log 4)) atTop (𝓝 0) ∧
      Tendsto (fun χ => θm - 2 * Real.log (Real.cosh (k * (χ - χm)))
        - (θm + 2 * k * (χ - χm) + Real.log 4)) atBot (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ => -2 * Real.log (1 + u ^ 2)) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + u ^ 2) (𝓝 0) (𝓝 (1 + 0 ^ 2)) :=
      (tendsto_id.pow 2).const_add 1
    rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num] at h1
    have h2 : Tendsto (fun u : ℝ => -2 * Real.log (1 + u ^ 2)) (𝓝 0) (𝓝 (-2 * Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (-2)
    rw [Real.log_one, mul_zero] at h2
    exact h2
  have hut : Tendsto (fun χ => Real.exp (-(k * (χ - χm)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_scaled_atTop (χm := χm) hk0)
  have hub : Tendsto (fun χ => Real.exp (k * (χ - χm))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_scaled_atBot (χm := χm) hk0)
  constructor
  · have h1 : Tendsto (fun χ => -2 * Real.log (1 + Real.exp (-(k * (χ - χm))) ^ 2)) atTop (𝓝 0) :=
      hlim.comp hut
    refine h1.congr fun χ => ?_
    have h := two_log_cosh (k * (χ - χm))
    linear_combination h
  · have h1 : Tendsto (fun χ => -2 * Real.log (1 + Real.exp (k * (χ - χm)) ^ 2)) atBot (𝓝 0) :=
      hlim.comp hub
    refine h1.congr fun χ => ?_
    have h := two_log_cosh (-(k * (χ - χm)))
    rw [Real.cosh_neg, neg_neg] at h
    linear_combination h

/-- Section 9.3.2: by (9.3.10) the asymptotes of the profile meet `χ = 0` at `θ_m ± 2kχ_m + ln 4`
(`θ + 2kχ → θ_m + 2kχ_m + ln 4` as `χ → ∞`, `θ − 2kχ → θ_m − 2kχ_m + ln 4` as `χ → −∞`). Continuity of the
`O(ε)` outer temperature at the sheet, which the delta-function closure (9.1.26) guarantees, requires
these to coincide, which places the reaction sheet at the temperature maximum: `χ_m = 0`. -/
theorem partial_burning_sheet_at_max {θm χm k cp cm : ℝ} (hk0 : 0 < k)
    (hp : Tendsto (fun χ => θm - 2 * Real.log (Real.cosh (k * (χ - χm))) + 2 * k * χ) atTop (𝓝 cp))
    (hm : Tendsto (fun χ => θm - 2 * Real.log (Real.cosh (k * (χ - χm))) - 2 * k * χ) atBot (𝓝 cm))
    (hclosure : cp = cm) : χm = 0 := by
  obtain ⟨h1, h2⟩ := partial_burning_asymptotes (θm := θm) (χm := χm) hk0
  have e1 : cp = θm + 2 * k * χm + Real.log 4 := by
    have h := h1.add_const (θm + 2 * k * χm + Real.log 4)
    rw [zero_add] at h
    exact tendsto_nhds_unique hp (h.congr fun χ => by ring)
  have e2 : cm = θm - 2 * k * χm + Real.log 4 := by
    have h := h2.add_const (θm - 2 * k * χm + Real.log 4)
    rw [zero_add] at h
    exact tendsto_nhds_unique hm (h.congr fun χ => by ring)
  have h4 : (4 * k) * χm = 0 := by linear_combination e2 - e1 + hclosure
  rcases mul_eq_zero.mp h4 with h | h
  · linarith
  · exact h

/-! ### Section 9.3.3: the premixed-flame regime -/

/-- Section 9.3.3: in the premixed-flame regime, (9.1.28) and (9.1.33) with the outer gradients
`(dT̃₀⁻/dx̃)_{x̃_f} = (T̃_f − T̃_o)/x̃_f` and `(dT̃₀⁺/dx̃)_{x̃_f} = −(Ỹ_{O,o} + β)` give
`M₀ = (T̃_f − T̃_o)/x̃_f + (Ỹ_{O,o} + β)` and `μM₀ = Ỹ_{O,o} + β`, so that
`1/μ = 1 + (T̃_f − T̃_o)/[x̃_f(Ỹ_{O,o} + β)]` and `M₀ = (Ỹ_{O,o} + β)/μ`. -/
theorem premixed_regime_parameters {To Tf xf YOo b M0 μ : ℝ} (hxf : xf ≠ 0) (hA : YOo + b ≠ 0)
    (hM0 : M0 = (Tf - To) / xf - -(YOo + b)) (hμ : μ * M0 = -(-(YOo + b))) :
    1 / μ = 1 + (Tf - To) / (xf * (YOo + b)) ∧ M0 = (YOo + b) / μ := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hA
    linear_combination -hμ
  constructor
  · have e : 1 + (Tf - To) / (xf * (YOo + b)) = M0 / (YOo + b) := by
      rw [hM0]
      field_simp_ring
    rw [e, div_eq_div_iff hμ0 hA]
    linear_combination -hμ
  · rw [eq_div_iff hμ0]
    linear_combination hμ

/-! ### Section 9.3.4: the near-equilibrium regime and Liñán's canonical form -/

/-- Eqs. (9.3.18)–(9.3.23), Liñán's canonical form. Let `θ'' = D(θ + h₁ + gχ)(θ + h₂ + Gχ)e^{−θ}`. If
`gs = 1 − γ`, `Gs = −(1 + γ)`, `h₁ + gχ₀ = −c`, `h₂ + Gχ₀ = −c` and `δ = s²De^{−c}`, then
`θ̃(η) = θ(sη + χ₀) − γη − c` satisfies `θ̃'' = δ(θ̃ + η)(θ̃ − η)e^{−(θ̃ + γη)}` (9.3.23). The first two parts
give `θ̃' = sθ'(sη + χ₀) − γ` and `θ̃'' = s²θ''(sη + χ₀)`. For the chambered flame `h₁ = h₂ = 0`,
`g = 1 − β`, `G = −(Ỹ_{O,o} + β)`, `s = 2/(1 + Ỹ_{O,o})` (`chambered_linan_parameters`); Problem 9.4 is the
general case (`linan_parameters`). -/
theorem linan_canonical {θ θ' θ'' : ℝ → ℝ} {D h1 h2 g G s γ χ0 c δ : ℝ}
    (hg : g * s = 1 - γ) (hG : G * s = -(1 + γ)) (h1c : h1 + g * χ0 = -c) (h2c : h2 + G * χ0 = -c)
    (hδ : δ = s ^ 2 * D * Real.exp (-c))
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (θ'' χ) χ)
    (heq : ∀ χ, θ'' χ = D * (θ χ + h1 + g * χ) * (θ χ + h2 + G * χ) * Real.exp (-θ χ)) (η : ℝ) :
    HasDerivAt (fun η => θ (s * η + χ0) - γ * η - c) (s * θ' (s * η + χ0) - γ) η ∧
      HasDerivAt (fun η => s * θ' (s * η + χ0) - γ) (s ^ 2 * θ'' (s * η + χ0)) η ∧
      s ^ 2 * θ'' (s * η + χ0) = δ * ((θ (s * η + χ0) - γ * η - c) + η) *
        ((θ (s * η + χ0) - γ * η - c) - η) *
          Real.exp (-((θ (s * η + χ0) - γ * η - c) + γ * η)) := by
  have hx : HasDerivAt (fun η => s * η + χ0) s η :=
    (((hasDerivAt_id' η).const_mul s).add_const χ0).congr_deriv (mul_one s)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun η => θ (s * η + χ0)) (θ' (s * η + χ0) * s) η := (hθ _).comp η hx
    exact ((h1.sub ((hasDerivAt_id' η).const_mul γ)).sub_const c).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun η => θ' (s * η + χ0)) (θ'' (s * η + χ0) * s) η := (hθ' _).comp η hx
    exact ((h1.const_mul s).sub_const γ).congr_deriv (by ring)
  · have e1 : θ (s * η + χ0) + h1 + g * (s * η + χ0) = (θ (s * η + χ0) - γ * η - c) + η := by
      linear_combination η * hg + h1c
    have e2 : θ (s * η + χ0) + h2 + G * (s * η + χ0) = (θ (s * η + χ0) - γ * η - c) - η := by
      linear_combination η * hG + h2c
    have e3 : Real.exp (-θ (s * η + χ0))
        = Real.exp (-c) * Real.exp (-((θ (s * η + χ0) - γ * η - c) + γ * η)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq, e1, e2, e3, hδ]
    ring

/-- The parameters of Liñán's transformation (Problem 9.4(c)): for `g ≠ G`, `s = 2/(g − G)`,
`γ = −(g + G)/(g − G)`, `χ₀ = (h₂ − h₁)/(g − G)` and `c = −[(1 + γ)/2]h₁ − [(1 − γ)/2]h₂` satisfy the four
relations required by `linan_canonical`; then `δ = s²De^{−c} = 4D(g − G)^{−2}exp{[(1 + γ)/2]h₁ + [(1 − γ)/2]h₂}`. -/
theorem linan_parameters {g G h1 h2 D : ℝ} (hgG : g - G ≠ 0) :
    g * (2 / (g - G)) = 1 - (-(g + G) / (g - G)) ∧
      G * (2 / (g - G)) = -(1 + (-(g + G) / (g - G))) ∧
      h1 + g * ((h2 - h1) / (g - G))
        = -(-((1 + (-(g + G) / (g - G))) / 2) * h1 - (1 - (-(g + G) / (g - G))) / 2 * h2) ∧
      h2 + G * ((h2 - h1) / (g - G))
        = -(-((1 + (-(g + G) / (g - G))) / 2) * h1 - (1 - (-(g + G) / (g - G))) / 2 * h2) ∧
      (2 / (g - G)) ^ 2 * D *
          Real.exp (-(-((1 + (-(g + G) / (g - G))) / 2) * h1 - (1 - (-(g + G) / (g - G))) / 2 * h2))
        = 4 * D / (g - G) ^ 2 * Real.exp ((1 + (-(g + G) / (g - G))) / 2 * h1
            + (1 - (-(g + G) / (g - G))) / 2 * h2) := by
  refine ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring, by field_simp_ring, ?_⟩
  rw [show -(-((1 + (-(g + G) / (g - G))) / 2) * h1 - (1 - (-(g + G) / (g - G))) / 2 * h2)
      = (1 + (-(g + G) / (g - G))) / 2 * h1 + (1 - (-(g + G) / (g - G))) / 2 * h2 by ring]
  rw [div_pow]
  ring

/-- Eq. (9.3.23) for the chambered flame: with `g = 1 − β`, `G = −(Ỹ_{O,o} + β)` and `h₁ = h₂ = 0`, the
parameters are `s = 2/(1 + Ỹ_{O,o})`, `γ = 1 − 2(1 − β)/(1 + Ỹ_{O,o}) = 2(Ỹ_{O,o} + β)/(1 + Ỹ_{O,o}) − 1`,
`χ₀ = c = 0` and `δ = 4Δ/(1 + Ỹ_{O,o})²`. The book prints `δ = 4Δ/(1 + Ỹ_{O,o}²)` after (9.3.22), a
misprint: the square belongs on `1 + Ỹ_{O,o}`, since `δ = s²Δ` (see the corrigendum in the README). -/
theorem chambered_linan_parameters {b YOo Δ : ℝ} (hY : 1 + YOo ≠ 0) :
    (1 - b) - -(YOo + b) = 1 + YOo ∧
      -((1 - b) + -(YOo + b)) / ((1 - b) - -(YOo + b)) = 1 - 2 * (1 - b) / (1 + YOo) ∧
      1 - 2 * (1 - b) / (1 + YOo) = 2 * (YOo + b) / (1 + YOo) - 1 ∧
      (2 / (1 + YOo)) ^ 2 * Δ * Real.exp (-0) = 4 * Δ / (1 + YOo) ^ 2 := by
  have h1 : (1 - b) - -(YOo + b) = 1 + YOo := by ring
  refine ⟨h1, ?_, by field_simp_ring, ?_⟩
  · rw [h1]
    field_simp_ring
  · rw [neg_zero, Real.exp_zero, mul_one, div_pow]
    ring

/-- Eqs. (9.3.20), (9.3.22) → (9.3.24)–(9.3.25): with `s > 0`, `θ' → −g` as `χ → −∞` and `θ' → −G` as
`χ → ∞` give `θ̃' → −1` and `θ̃' → 1`. -/
theorem linan_bc {θ' : ℝ → ℝ} {g G s γ χ0 : ℝ} (hs : 0 < s) (hg : g * s = 1 - γ)
    (hG : G * s = -(1 + γ)) (hm : Tendsto θ' atBot (𝓝 (-g))) (hp : Tendsto θ' atTop (𝓝 (-G))) :
    Tendsto (fun η => s * θ' (s * η + χ0) - γ) atBot (𝓝 (-1)) ∧
      Tendsto (fun η => s * θ' (s * η + χ0) - γ) atTop (𝓝 1) := by
  have hxt : Tendsto (fun η : ℝ => s * η + χ0) atTop atTop :=
    tendsto_atTop_add_const_right atTop χ0 (tendsto_id.const_mul_atTop hs)
  have hxb : Tendsto (fun η : ℝ => s * η + χ0) atBot atBot :=
    tendsto_atBot_add_const_right atBot χ0 (tendsto_id.const_mul_atBot hs)
  have h1 : Tendsto (fun η => s * θ' (s * η + χ0) - γ) atBot (𝓝 (s * -g - γ)) :=
    ((hm.comp hxb).const_mul s).sub_const γ
  have h2 : Tendsto (fun η => s * θ' (s * η + χ0) - γ) atTop (𝓝 (s * -G - γ)) :=
    ((hp.comp hxt).const_mul s).sub_const γ
  rw [show s * -g - γ = -1 by linear_combination -hg] at h1
  rw [show s * -G - γ = 1 by linear_combination -hG] at h2
  exact ⟨h1, h2⟩

/-- Section 9.3.4: the system (9.3.23)–(9.3.25) is invariant under `γ → −γ`, `η → −η`: if `θ̃` solves it with
`γ`, then `η ↦ θ̃(−η)` solves it with `−γ`. -/
theorem linan_symmetry {Θ Θ' Θ'' : ℝ → ℝ} {δ γ : ℝ} (hΘ : ∀ η, HasDerivAt Θ (Θ' η) η)
    (hΘ' : ∀ η, HasDerivAt Θ' (Θ'' η) η)
    (heq : ∀ η, Θ'' η = δ * (Θ η + η) * (Θ η - η) * Real.exp (-(Θ η + γ * η)))
    (hm : Tendsto Θ' atBot (𝓝 (-1))) (hp : Tendsto Θ' atTop (𝓝 1)) (η : ℝ) :
    HasDerivAt (fun η => Θ (-η)) (-Θ' (-η)) η ∧ HasDerivAt (fun η => -Θ' (-η)) (Θ'' (-η)) η ∧
      Θ'' (-η) = δ * (Θ (-η) + η) * (Θ (-η) - η) * Real.exp (-(Θ (-η) + -γ * η)) ∧
      Tendsto (fun η => -Θ' (-η)) atBot (𝓝 (-1)) ∧ Tendsto (fun η => -Θ' (-η)) atTop (𝓝 1) := by
  have hn : HasDerivAt (fun η : ℝ => -η) (-1) η := (hasDerivAt_id' η).neg
  have h1 : HasDerivAt (fun η => Θ (-η)) (Θ' (-η) * -1) η := (hΘ _).comp η hn
  have h2 : HasDerivAt (fun η => Θ' (-η)) (Θ'' (-η) * -1) η := (hΘ' _).comp η hn
  have l1 : Tendsto (fun η : ℝ => Θ' (-η)) atBot (𝓝 1) := hp.comp tendsto_neg_atBot_atTop
  have l2 : Tendsto (fun η : ℝ => Θ' (-η)) atTop (𝓝 (-1)) := hm.comp tendsto_neg_atTop_atBot
  have l2' := l2.neg
  rw [neg_neg] at l2'
  refine ⟨h1.congr_deriv (by ring), h2.neg.congr_deriv (by ring), ?_, l1.neg, l2'⟩
  rw [heq (-η), show Θ (-η) + γ * -η = Θ (-η) + -γ * η by ring]
  ring

/-- Liñán's original scaling: if `θ̃'' = δ(θ̃ + η)(θ̃ − η)e^{−(θ̃ + γη)}` and `a³ = δ`, then `φ(ξ) = aθ̃(ξ/a)`
satisfies `φ'' = (φ² − ξ²)exp[−(φ + γξ)/a]`, the form used in the solution of Problem 9.4. -/
theorem linan_original_scaling {Θ Θ' Θ'' : ℝ → ℝ} {δ γ a : ℝ} (ha : a ≠ 0) (hδ : a ^ 3 = δ)
    (hΘ : ∀ η, HasDerivAt Θ (Θ' η) η) (hΘ' : ∀ η, HasDerivAt Θ' (Θ'' η) η)
    (heq : ∀ η, Θ'' η = δ * (Θ η + η) * (Θ η - η) * Real.exp (-(Θ η + γ * η))) (ξ : ℝ) :
    HasDerivAt (fun ξ => a * Θ (ξ / a)) (Θ' (ξ / a)) ξ ∧
      HasDerivAt (fun ξ => Θ' (ξ / a)) (Θ'' (ξ / a) / a) ξ ∧
      Θ'' (ξ / a) / a = ((a * Θ (ξ / a)) ^ 2 - ξ ^ 2) * Real.exp (-(a * Θ (ξ / a) + γ * ξ) / a) := by
  have hx : HasDerivAt (fun ξ => ξ / a) (1 / a) ξ := (hasDerivAt_id' ξ).div_const a
  have h1 : HasDerivAt (fun ξ => Θ (ξ / a)) (Θ' (ξ / a) * (1 / a)) ξ := (hΘ _).comp ξ hx
  have h2 : HasDerivAt (fun ξ => Θ' (ξ / a)) (Θ'' (ξ / a) * (1 / a)) ξ := (hΘ' _).comp ξ hx
  refine ⟨(h1.const_mul a).congr_deriv (by field_simp_ring), h2.congr_deriv (by ring), ?_⟩
  have e : -(a * Θ (ξ / a) + γ * ξ) / a = -(Θ (ξ / a) + γ * (ξ / a)) := by field_simp_ring
  rw [heq, e, ← hδ]
  field_simp_ring

/-! ### Section 9.4: mixture-fraction formulation -/

/-- Eqs. (9.4.2)–(9.4.12): in mixture-fraction space the reaction-sheet solution is `Ỹ_F = 0`,
`T̃ = T̃_o + (1 − β)Z`, `Ỹ_O = Ỹ_{O,o} − (1 + Ỹ_{O,o})Z` on the oxidizer side and `Ỹ_O = 0`,
`T̃ = (T̃_o + Ỹ_{O,o}) − (β + Ỹ_{O,o})Z`, `Ỹ_F = −Ỹ_{O,o} + (1 + Ỹ_{O,o})Z` on the fuel side. -/
theorem mixture_fraction_sheet {To YOo b Z T YO YF : ℝ}
    (hO : T + YO = (To + YOo) - (b + YOo) * Z) (hF : T + YF = To + (1 - b) * Z) :
    (YF = 0 → T = To + (1 - b) * Z ∧ YO = YOo - (1 + YOo) * Z) ∧
      (YO = 0 → T = (To + YOo) - (b + YOo) * Z ∧ YF = -YOo + (1 + YOo) * Z) := by
  constructor
  · intro h
    rw [h, add_zero] at hF
    exact ⟨hF, by linear_combination hO - hF⟩
  · intro h
    rw [h, add_zero] at hO
    exact ⟨hO, by linear_combination hF - hO⟩

/-- Eqs. (9.4.11)–(9.4.12): both reactant profiles of `mixture_fraction_sheet` vanish at
`Z_f = Z_st = Ỹ_{O,o}/(1 + Ỹ_{O,o})`, where `T̃_f = T̃_o + (1 − β)Z_f`; this is (9.2.15) with `Z = x̃`. -/
theorem mixture_fraction_stoichiometric {YOo : ℝ} (hY : 1 + YOo ≠ 0) :
    YOo - (1 + YOo) * (YOo / (1 + YOo)) = 0 ∧ -YOo + (1 + YOo) * (YOo / (1 + YOo)) = 0 := by
  constructor <;> field_simp_ring

/-- Eqs. (9.4.15)–(9.4.17) for the chambered flame of width `ℓ`: `Z = x/ℓ` satisfies `Z(0) = 0`, `Z(ℓ) = 1`
and has the constant gradient `1/ℓ`, so `X = 2ρD(dZ/dx)² = 2ρD/ℓ²`; for `T(x) = U(Z(x))`,
`ρD T'' = (X/2)U''(Z)`, so (9.4.17) is (9.2.2) written in `Z`. -/
theorem chambered_mixture_fraction {U U' U'' : ℝ → ℝ} {l ρD : ℝ} (hl : l ≠ 0)
    (hU : ∀ z, HasDerivAt U (U' z) z) (hU' : ∀ z, HasDerivAt U' (U'' z) z) (x : ℝ) :
    (0 : ℝ) / l = 0 ∧ l / l = 1 ∧ HasDerivAt (fun x => x / l) (1 / l) x ∧
      HasDerivAt (fun x => U (x / l)) (U' (x / l) / l) x ∧
      HasDerivAt (fun x => U' (x / l) / l) (U'' (x / l) / l ^ 2) x ∧
      ρD * (U'' (x / l) / l ^ 2) = 2 * ρD * (1 / l) ^ 2 / 2 * U'' (x / l) := by
  have hx : HasDerivAt (fun x => x / l) (1 / l) x := (hasDerivAt_id' x).div_const l
  refine ⟨zero_div l, div_self hl, hx, ?_, ?_, by field_simp_ring⟩
  · exact ((hU _).comp x hx).congr_deriv (by ring)
  · exact (((hU' _).comp x hx).div_const l).congr_deriv (by ring)

end LawCP.Asymptotic
