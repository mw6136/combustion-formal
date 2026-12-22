import LawCP.Ch05.Conservation

/-!
# Conservation equations (Law, Problems of Chapter 5)

Problem and equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University
Press, 2006), and its solution manual.

Problems 5.1, 5.3, and 5.6 are formalized in `LawCP.Ch05.Conservation`: Problem 5.1 is
`Conservation.trace_species_diffusion` (the exact trace limit), Problem 5.3 is
`Conservation.stefan_maxwell_matrix_form`, and Problem 5.6 is
`Conservation.nonpremixed_sheet_temperature`, which allows different `λ` and `ρD` on the two
sides of the flame sheet. Problem 5.2 asks for order-of-magnitude conditions (`Σ bⱼ ≪ 1`, …) and
is not formalized. This file has Problems 5.4 and 5.5.

## Main results

* `methane_air_scaled_fractions` — Problem 5.4: for stoichiometric methane–air all the scaled
  mass fractions have the same magnitude, `16/290.56 ≈ 0.0551`.
* `coupling_function_count` — Problem 5.5(c): the number of coupling functions is `N + 1 − K`
  for `K` independent reactions among `N` species plus enthalpy.
* `chlorine_hydrogen_coupling` — Problem 5.5(b): the four coupling functions of
  `Cl + H₂ → HCl + H`, `H + Cl₂ → HCl + Cl`.
-/

noncomputable section

namespace LawCP
namespace Problems.Ch05

/-- Problem 5.4: for stoichiometric methane–air, `CH₄ + 2(O₂ + 3.76N₂) → CO₂ + 2H₂O + 7.52N₂`,
the mixture mass is `16 + 64 + 7.52·28 = 290.56`. With the fuel as reference (`Y_{F,B} = 1`),
`σ_O₂ = 4`, `σ_CO₂ = −44/16`, `σ_H₂O = −36/16`, and all the scaled fractions have the same
magnitude, `Ỹ_CH₄ = Ỹ_O₂ = −Ỹ_CO₂ = −Ỹ_H₂O = 16/290.56 ≈ 0.0551`, while
`Y_CH₄ ≈ 0.0551`, `Y_O₂ ≈ 0.220`, `Y_CO₂ ≈ 0.151`, `Y_H₂O ≈ 0.124`. -/
theorem methane_air_scaled_fractions :
    (16 : ℝ) + 2 * 32 + 752 / 100 * 28 = 29056 / 100 ∧
      (64 : ℝ) / (29056 / 100) / 4 = 16 / (29056 / 100) ∧
      (44 : ℝ) / (29056 / 100) / (-(44 : ℝ) / 16) = -(16 / (29056 / 100)) ∧
      (36 : ℝ) / (29056 / 100) / (-(36 : ℝ) / 16) = -(16 / (29056 / 100)) ∧
      550 / 10000 < (16 : ℝ) / (29056 / 100) ∧ (16 : ℝ) / (29056 / 100) < 551 / 10000 ∧
      2202 / 10000 < (64 : ℝ) / (29056 / 100) ∧ (64 : ℝ) / (29056 / 100) < 2203 / 10000 ∧
      1514 / 10000 < (44 : ℝ) / (29056 / 100) ∧ (44 : ℝ) / (29056 / 100) < 1515 / 10000 ∧
      1238 / 10000 < (36 : ℝ) / (29056 / 100) ∧ (36 : ℝ) / (29056 / 100) < 1240 / 10000 := by
  norm_num

/-- Problem 5.5(c): the species and enthalpy equations read `L(u) = A ω` with
`A : (N + 1) × K`. A coupling function is a combination `cᵀu` with `cᵀA = 0`, i.e. an element of
the kernel of `Aᵀ`; if the `K` reactions are independent (`rank A = K`), there are exactly
`N + 1 − K` independent coupling functions (rank–nullity). -/
theorem coupling_function_count {N K : ℕ} (A : Matrix (Fin (N + 1)) (Fin K) ℝ)
    (hA : A.rank = K) :
    Module.finrank ℝ (LinearMap.ker A.transpose.mulVecLin) = N + 1 - K := by
  have h := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [Module.finrank_fin_fun] at h
  have h2 : Module.finrank ℝ (LinearMap.range A.transpose.mulVecLin) = K := by
    have := Matrix.rank_transpose A
    rw [hA] at this
    exact this
  omega

section ChlorineHydrogen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Problem 5.5(b): for `Cl + H₂ → HCl + H` (rate `ω₁`, heat `Q₁`) and `H + Cl₂ → HCl + Cl`
(`ω₂`, `Q₂`) with `Le = 1`, the molar species fields `u = Y/W` satisfy
`L(u_H₂) = −ω₁`, `L(u_Cl₂) = −ω₂`, `L(u_Cl) = ω₂ − ω₁`, `L(u_H) = ω₁ − ω₂`, `L(u_HCl) = ω₁ + ω₂`, and
`L(hˢ) = −Q₁ω₁ − Q₂ω₂`. The two rates have rank 2, and the `6 − 2 = 4` coupling functions
`u_Cl + u_H`, `u_HCl + u_H₂ + u_Cl₂`, `u_Cl − u_H₂ + u_Cl₂`, and `hˢ − Q₁u_H₂ − Q₂u_Cl₂` are
conserved scalars. -/
theorem chlorine_hydrogen_coupling (L : E →ₗ[ℝ] E) {uH2 uCl2 uCl uH uHCl h w1 w2 : E} {Q1 Q2 : ℝ}
    (hH2 : L uH2 = -w1) (hCl2 : L uCl2 = -w2) (hCl : L uCl = w2 - w1) (hH : L uH = w1 - w2)
    (hHCl : L uHCl = w1 + w2) (hh : L h = -(Q1 • w1) - Q2 • w2) :
    L (uCl + uH) = 0 ∧ L (uHCl + uH2 + uCl2) = 0 ∧ L (uCl - uH2 + uCl2) = 0 ∧
      L (h - Q1 • uH2 - Q2 • uCl2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hCl, hH]
    abel
  · rw [map_add, map_add, hHCl, hH2, hCl2]
    abel
  · rw [map_add, map_sub, hCl, hH2, hCl2]
    abel
  · rw [map_sub, map_sub, map_smul, map_smul, hh, hH2, hCl2, smul_neg, smul_neg]
    abel

end ChlorineHydrogen

end Problems.Ch05
end LawCP
