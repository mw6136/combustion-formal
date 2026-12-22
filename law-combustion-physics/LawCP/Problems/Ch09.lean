import LawCP.Ch08.LimitPhenomena
import LawCP.Ch09.AsymptoticStructure

/-!
# Asymptotic structure of flames (Law, Problems of Chapter 9)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 9.1–9.4.

## Main results

* `p1_preheat`, `p1_eigenvalue`, `p1_specialization` — Problem 9.1: the generalized premixed
  flame reduces to the flame with volumetric heat loss of Section 8.4: the preheat profile gives
  `M₀ = f̃`, and the structure equation with `μ = 0` and `K = −L̃_v/f̃²` gives
  `f̃² ln f̃² = −L̃_v`, Eq. (8.4.9).
* `p2_gradient`, `p2_eigenvalue` — Problem 9.2: the flat-burner flame of Section 8.6.1:
  `M₀ = f̃(T̃_f − T̃_s)e^{f̃x̃_f}/(e^{f̃x̃_f} − 1)` and `Δ = M₀²`.
* `p3_linan_matching` — Problem 9.3: Liñán's closure `T̃₁⁻ = Ỹ₁⁻ = 0` leaves the canonical
  equation unchanged and changes only the matching condition, Eq. (9.S.3.10).
* `p4_inner_equation`, `p4_canonical` — Problem 9.4: the near-equilibrium chambered flame with
  `Le_i ≠ 1`: the inner equation, Eq. (9.P.1), from the two coupling functions, with the fuel
  factor carrying the oxidizer-side gradient (see the corrigendum in the README), and its
  reduction to Liñán's canonical form with the parameters of part (c).
-/

namespace LawCP.Problems.Ch09

open Real Filter Topology Set LawCP.Asymptotic LawCP.Limit

/-! ### Problem 9.1 -/

/-- Problem 9.1, Eqs. (9.S.1.1) and (9.S.1.9): the leading-order preheat profile `T̃₀⁻ = T̃_u + e^{f̃x̃}` (with
`T̃_f − T̃_u = 1`) satisfies `dT̃₀⁻/dx̃ = f̃(T̃₀⁻ − T̃_u)`, and its gradient at the sheet `x̃ = 0` is `f̃`; with
`dT̃₀⁺/dx̃ = O(ε)` this gives `M₀ = f̃ + O(ε)` and `μ = O(ε)` (9.S.1.10). -/
theorem p1_preheat {f Tu : ℝ} (x : ℝ) :
    HasDerivAt (fun x => Tu + Real.exp (f * x)) (f * ((Tu + Real.exp (f * x)) - Tu)) x ∧
      HasDerivAt (fun x => Tu + Real.exp (f * x)) f 0 := by
  constructor
  · exact ((hasDerivAt_exp_mul f x).const_add Tu).congr_deriv (by ring)
  · exact ((hasDerivAt_exp_mul f 0).const_add Tu).congr_deriv
      (by rw [mul_zero, Real.exp_zero, mul_one])

/-- Problem 9.1, Eqs. (9.S.1.10)–(9.S.1.11): with `μ = 0` and the downstream perturbation `K = (T̃₁⁺ + Ỹ₁⁺/Le)`,
the structure equation (9.1.19) is `θ'' = (Λ/2)(θ + K)e^{−θ}`, `Λ = LeΔ`. With `θ → −K`, `θ' → 0` as `χ → ∞` and
`θ + M₀χ → c` as `χ → −∞`, the shifted temperature `θ + K` solves the adiabatic problem, so `Λe^K = M₀²`:
this is (9.1.42) with `μ = 0`. -/
theorem p1_eigenvalue {θ θ' : ℝ → ℝ} {Λ K M0 c : ℝ} (hM0 : 0 < M0)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Λ / 2 * ((θ χ + K) * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 (-K))) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto (fun χ => θ χ + M0 * χ) atBot (𝓝 c)) (hm1 : Tendsto θ' atBot (𝓝 (-M0))) :
    Λ * Real.exp K = M0 ^ 2 := by
  have hφ : ∀ χ, HasDerivAt (fun χ => θ χ + K) (θ' χ) χ := fun χ => (hθ χ).add_const K
  have hφ' : ∀ χ, HasDerivAt θ' (Λ * Real.exp K / 2 * ((θ χ + K) * Real.exp (-(θ χ + K)))) χ := by
    intro χ
    refine (hθ' χ).congr_deriv ?_
    have e : Real.exp (-θ χ) = Real.exp K * Real.exp (-(θ χ + K)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hp0' : Tendsto (fun χ => θ χ + K) atTop (𝓝 0) := by
    have h := hp0.add_const K
    rw [show -K + K = 0 by ring] at h
    exact h
  have hm0' : Tendsto (fun χ => θ χ + K + M0 * χ) atBot (𝓝 (c + K)) :=
    (hm0.add_const K).congr fun χ => by ring
  exact adiabatic_eigenvalue hM0 hφ hφ' hp0' hp1 hm0' hm1

/-- Problem 9.1, Eq. (9.S.1.12): with `Λ = LeΔ° = 1`, `M₀ = f̃` and `K = (T̃₁⁺) = −L̃_v/f̃²`, the eigenvalue relation
`Λe^K = M₀²` is `f̃² = e^{−L̃_v/f̃²}`, that is, `f̃² ln f̃² = −L̃_v`: the result (8.4.9) of Section 8.4. -/
theorem p1_specialization {θ θ' : ℝ → ℝ} {f L c : ℝ} (hf : 0 < f)
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (1 / 2 * ((θ χ + -L / f ^ 2) * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 (-(-L / f ^ 2)))) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto (fun χ => θ χ + f * χ) atBot (𝓝 c)) (hm1 : Tendsto θ' atBot (𝓝 (-f))) :
    f ^ 2 * Real.log (f ^ 2) = -L := by
  have h := p1_eigenvalue hf hθ hθ' hp0 hp1 hm0 hm1
  rw [one_mul] at h
  exact (extinction_relation hf h.symm).1

/-! ### Problem 9.2 -/

/-- Problem 9.2, Eqs. (9.S.2.3)–(9.S.2.7): the preheat profile of the flat-burner flame,
`T̃₀⁻ = T̃_s + (T̃_f − T̃_s)(e^{f̃x̃} − 1)/(e^{f̃x̃_f} − 1)`, has the gradient
`M₀ = (dT̃₀⁻/dx̃)_{x̃_f} = f̃e^{f̃x̃_f}(T̃_f − T̃_s)/(e^{f̃x̃_f} − 1)` at the sheet; downstream `T̃₀⁺ = T̃_f`, so
`μM₀ = 0` (9.S.2.8). -/
theorem p2_gradient {f Ts Tf xf : ℝ} (hden : Real.exp (f * xf) - 1 ≠ 0) :
    HasDerivAt (fun x => Ts + (Tf - Ts) * ((Real.exp (f * x) - 1) / (Real.exp (f * xf) - 1)))
      (f * Real.exp (f * xf) * (Tf - Ts) / (Real.exp (f * xf) - 1)) xf :=
  (flat_burner_profile hden xf).1.congr_deriv (by ring)

/-- Problem 9.2, Eqs. (9.S.2.9)–(9.S.2.13): with an adiabatic, unperturbed downstream
(`μ = T̃₁⁺ = Ỹ₁⁺ = 0`), the structure equation `θ'' = (Δ/2)θe^{−θ}` (`Le = 1`) with `θ' → −M₀` upstream gives
`Δ = M₀² = [f̃e^{f̃x̃_f}(T̃_f − T̃_s)/(e^{f̃x̃_f} − 1)]²`, which with (8.6.4) and (8.6.6) determines `T̃_f`, `L̃_s` and
`x̃_f`. -/
theorem p2_eigenvalue {θ θ' : ℝ → ℝ} {Δ f Ts Tf xf c : ℝ}
    (hM0 : 0 < f * Real.exp (f * xf) * (Tf - Ts) / (Real.exp (f * xf) - 1))
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hθ' : ∀ χ, HasDerivAt θ' (Δ / 2 * (θ χ * Real.exp (-θ χ))) χ)
    (hp0 : Tendsto θ atTop (𝓝 0)) (hp1 : Tendsto θ' atTop (𝓝 0))
    (hm0 : Tendsto (fun χ => θ χ + f * Real.exp (f * xf) * (Tf - Ts) / (Real.exp (f * xf) - 1) * χ)
      atBot (𝓝 c))
    (hm1 : Tendsto θ' atBot (𝓝 (-(f * Real.exp (f * xf) * (Tf - Ts) / (Real.exp (f * xf) - 1))))) :
    Δ = (f * Real.exp (f * xf) * (Tf - Ts) / (Real.exp (f * xf) - 1)) ^ 2 :=
  adiabatic_eigenvalue hM0 hθ hθ' hp0 hp1 hm0 hm1

/-! ### Problem 9.3 -/

/-- Problem 9.3, Eqs. (9.S.3.4)–(9.S.3.11): Liñán's closure suppresses the perturbations on the unburned
side, `(T̃₁⁻)_{ñ_f} = (Ỹ₁⁻)_{ñ_f} = 0`. The transformation (9.1.31)–(9.1.34) still gives the canonical equation
(`canonical_form`, which does not use the closure) with the same boundary conditions (`canonical_bc`), while
the matching conditions become `(θ̃)_∞ = Ỹ₁⁺/Le` (9.S.3.11) and `(θ̃ + η)_{−∞} = T̃₁⁺ + Ỹ₁⁺/Le − p/μ` (9.S.3.10),
which differs from (9.1.38) by the term `(T̃₁⁺)`. Here `θ̃ = θ − μη + C`, with `C = ln(M₀²/(LeΔ))` as in
(9.1.31) and `p = T̃₁⁺ + Ỹ₁⁺/Le − C`. The manual's (9.S.3.6) prints `θ̃ = θ − μη − p`, which is this `θ̃`
minus `T̃₁⁺ + Ỹ₁⁺/Le`; the printed (9.S.3.8)–(9.S.3.11) hold for the form (9.1.31) (see the corrigendum
in the README). -/
theorem p3_linan_matching {θ : ℝ → ℝ} {ap am T1p Y1p Le M0 μ C p : ℝ} (hM0 : 0 < M0)
    (hM : M0 = am - ap) (hμ0 : μ ≠ 0) (hμ : μ * M0 = -ap) (hp : p = (T1p + Y1p / Le) - C)
    (h13p : Tendsto (fun χ => θ χ + ap * χ) atTop (𝓝 (-T1p)))
    (h13m : Tendsto (fun χ => θ χ + am * χ) atBot (𝓝 0)) :
    Tendsto (fun η => θ ((η + p / μ) / M0) - μ * η + C) atTop (𝓝 (Y1p / Le)) ∧
      Tendsto (fun η => θ ((η + p / μ) / M0) - μ * η + C + η) atBot
        (𝓝 (T1p + Y1p / Le - p / μ)) := by
  have h13m' : Tendsto (fun χ => θ χ + am * χ) atBot (𝓝 (-0)) := by
    rw [neg_zero]
    exact h13m
  obtain ⟨h1, h2⟩ := canonical_matching hM0 hM hμ0 hμ hp h13p h13m'
  rw [show T1p + Y1p / Le - T1p = Y1p / Le by ring] at h1
  rw [show T1p + Y1p / Le - 0 - p / μ = T1p + Y1p / Le - p / μ by ring] at h2
  exact ⟨h1, h2⟩

/-! ### Problem 9.4 -/

/-- Problem 9.4(b), Eqs. (9.S.4.9)–(9.S.4.13): in the reaction zone of the near-equilibrium chambered flame
with `Le_i ≠ 1`, `(θ − y_i/Le_i)'' = 0` for `i = F, O`. Matching the fuel on the oxidizer side (`χ → −∞`, where
`Ỹ_{F,0}⁻ ≡ 0`: `θ + gχ → c_F`, `θ' → −g`, `y_F → Ỹ_{F,1}⁻`, `g = dT̃₀⁻/dx̃`) and the oxidizer on the fuel side
(`χ → ∞`: `θ + Gχ → c_O`, `θ' → −G`, `y_O → Ỹ_{O,1}⁺`, `G = dT̃₀⁺/dx̃`) gives `y_F = Le_F(θ + h_F + gχ)` and
`y_O = Le_O(θ + h_O + Gχ)`, with `h_F = −c_F + Ỹ_{F,1}⁻/Le_F` and `h_O = −c_O + Ỹ_{O,1}⁺/Le_O` (`c = −T̃₁`
when the outer temperature is expanded as `T̃₀ + εT̃₁`, as in (9.1.9) and (9.1.13); this gives the manual's
`h_F = T̃₁⁻ + Ỹ_{F,1}⁻/Le_F` and `h_O = T̃₁⁺ + Ỹ_{O,1}⁺/Le_O`. The manual itself expands `T̃₀ − εT̃₁`, for which
(9.S.4.5) gives `c = T̃₁`, and the `T̃₁` terms of its `c₁` and `c₃` change sign). The reaction term
`Da y_F y_O e^{−θ}` is therefore `Da Le_F Le_O(θ + h_F + gχ)(θ + h_O + Gχ)e^{−θ}`: Eq. (9.P.1) with the fuel
factor carrying the oxidizer-side gradient (see the corrigendum in the README). -/
theorem p4_inner_equation {θ θ' yF yF' yO yO' : ℝ → ℝ} {LeF LeO g G cF cO YF1 YO1 Da : ℝ}
    (hLeF : LeF ≠ 0) (hLeO : LeO ≠ 0) (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hyF : ∀ χ, HasDerivAt yF (yF' χ) χ) (hyO : ∀ χ, HasDerivAt yO (yO' χ) χ)
    (hcF : ∀ χ, HasDerivAt (fun χ => θ' χ - yF' χ / LeF) 0 χ)
    (hcO : ∀ χ, HasDerivAt (fun χ => θ' χ - yO' χ / LeO) 0 χ)
    (mF1 : Tendsto (fun χ => θ χ + g * χ) atBot (𝓝 cF)) (mF2 : Tendsto θ' atBot (𝓝 (-g)))
    (mF3 : Tendsto yF atBot (𝓝 YF1)) (mF4 : Tendsto yF' atBot (𝓝 0))
    (mO1 : Tendsto (fun χ => θ χ + G * χ) atTop (𝓝 cO)) (mO2 : Tendsto θ' atTop (𝓝 (-G)))
    (mO3 : Tendsto yO atTop (𝓝 YO1)) (mO4 : Tendsto yO' atTop (𝓝 0)) (χ : ℝ) :
    yF χ = LeF * (θ χ + (-cF + YF1 / LeF) + g * χ) ∧
      yO χ = LeO * (θ χ + (-cO + YO1 / LeO) + G * χ) ∧
      Da * yF χ * yO χ * Real.exp (-θ χ) = Da * LeF * LeO * (θ χ + (-cF + YF1 / LeF) + g * χ) *
        (θ χ + (-cO + YO1 / LeO) + G * χ) * Real.exp (-θ χ) := by
  have mF3' : Tendsto (fun χ => yF χ - 0 * χ) atBot (𝓝 YF1) := mF3.congr fun χ => by ring
  have mO3' : Tendsto (fun χ => yO χ - 0 * χ) atTop (𝓝 YO1) := mO3.congr fun χ => by ring
  have hF := coupling_from_matching hLeF hθ hyF hcF mF1 mF2 mF3' mF4 χ
  have hO := coupling_from_matching hLeO hθ hyO hcO mO1 mO2 mO3' mO4 χ
  have eF : yF χ = LeF * (θ χ + (-cF + YF1 / LeF) + g * χ) := by
    rw [hF]
    ring
  have eO : yO χ = LeO * (θ χ + (-cO + YO1 / LeO) + G * χ) := by
    rw [hO]
    ring
  refine ⟨eF, eO, ?_⟩
  rw [eF, eO]
  ring

/-- Problem 9.4(c): for `θ'' = Da Le_F Le_O(θ + h_F + gχ)(θ + h_O + Gχ)e^{−θ}` with `g = dT̃₀⁻/dx̃ > G = dT̃₀⁺/dx̃`,
`θ' → −g` as `χ → −∞` and `θ' → −G` as `χ → ∞`, the parameters
`γ = (G + g)/(G − g)`, `δ = 4Le_F Le_O Da(G − g)^{−2}exp{[(1 + γ)/2]h_F + [(1 − γ)/2]h_O}`, with
`s = 2/(g − G)`, `χ₀ = (h_O − h_F)/(g − G)` and `c = −[(1 + γ)/2]h_F − [(1 − γ)/2]h_O`, bring the problem to
Liñán's canonical form (9.3.23)–(9.3.25) for `θ̃(η) = θ(sη + χ₀) − γη − c`. -/
theorem p4_canonical {θ θ' θ'' : ℝ → ℝ} {Da LeF LeO hF hO g G s γ χ0 c δ : ℝ} (hgG : G < g)
    (hs : s = 2 / (g - G)) (hγ : γ = (G + g) / (G - g)) (hχ0 : χ0 = (hO - hF) / (g - G))
    (hc : c = -((1 + γ) / 2) * hF - (1 - γ) / 2 * hO)
    (hδ : δ = 4 * Da * LeF * LeO / (G - g) ^ 2 * Real.exp ((1 + γ) / 2 * hF + (1 - γ) / 2 * hO))
    (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ) (hθ' : ∀ χ, HasDerivAt θ' (θ'' χ) χ)
    (heq : ∀ χ, θ'' χ = Da * LeF * LeO * (θ χ + hF + g * χ) * (θ χ + hO + G * χ) * Real.exp (-θ χ))
    (hm : Tendsto θ' atBot (𝓝 (-g))) (hp : Tendsto θ' atTop (𝓝 (-G))) :
    (∀ η, HasDerivAt (fun η => θ (s * η + χ0) - γ * η - c) (s * θ' (s * η + χ0) - γ) η ∧
      HasDerivAt (fun η => s * θ' (s * η + χ0) - γ) (s ^ 2 * θ'' (s * η + χ0)) η ∧
      s ^ 2 * θ'' (s * η + χ0) = δ * ((θ (s * η + χ0) - γ * η - c) + η) *
        ((θ (s * η + χ0) - γ * η - c) - η) *
          Real.exp (-((θ (s * η + χ0) - γ * η - c) + γ * η))) ∧
      Tendsto (fun η => s * θ' (s * η + χ0) - γ) atBot (𝓝 (-1)) ∧
      Tendsto (fun η => s * θ' (s * η + χ0) - γ) atTop (𝓝 1) := by
  have hgG' : g - G ≠ 0 := (sub_pos.mpr hgG).ne'
  have hGg' : G - g ≠ 0 := (sub_neg.mpr hgG).ne
  have hspos : 0 < s := by
    rw [hs]
    exact div_pos two_pos (sub_pos.mpr hgG)
  have r1 : g * s = 1 - γ := by
    rw [hs, hγ]
    field_simp_ring
  have r2 : G * s = -(1 + γ) := by
    rw [hs, hγ]
    field_simp_ring
  have r3 : hF + g * χ0 = -c := by
    rw [hχ0, hc, hγ]
    field_simp_ring
  have r4 : hO + G * χ0 = -c := by
    rw [hχ0, hc, hγ]
    field_simp_ring
  have hδ' : δ = s ^ 2 * (Da * LeF * LeO) * Real.exp (-c) := by
    rw [hδ, hs, hc, show -(-((1 + γ) / 2) * hF - (1 - γ) / 2 * hO)
      = (1 + γ) / 2 * hF + (1 - γ) / 2 * hO by ring]
    field_simp_ring
  obtain ⟨b1, b2⟩ := linan_bc (χ0 := χ0) hspos r1 r2 hm hp
  exact ⟨fun η => linan_canonical r1 r2 r3 r4 hδ' hθ hθ' heq η, b1, b2⟩

end LawCP.Problems.Ch09
