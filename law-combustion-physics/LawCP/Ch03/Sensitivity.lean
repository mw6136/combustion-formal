import LawCP.Ch03.Reduction
import LawCP.Ch03.Oxidation

/-!
# Matrix forms, sensitivity analysis, and computational singular perturbation (Law, Chapter 3)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Results of Sections 3.6, 3.11, and 3.12, alongside `LawCP.Ch03.Reduction` and
`LawCP.Ch03.Oxidation` (which this file imports): the element balance of the H-abstraction
reactions, the matrix forms of the hydrogen–oxygen reduction, the sensitivity equation, and the
modes of computational singular perturbation.

## Main results

* `h_abstraction_balance` — the H-abstraction reactions `RH + X → R + XH` (`X = H, O, OH`)
  conserve C, H, and O, Eq. (3.6.1).
* `skeletal_matrix_form`, `semiglobal_matrix_form`, `normal_equations` — the matrix forms of the
  hydrogen–oxygen reduction, Eqs. (3.11.9)–(3.11.11) and (3.11.21)–(3.11.22).
* `sensitivity_equation` — the sensitivity equation `∂E/∂t = J·E + ∂g/∂a`,
  Eqs. (3.12.1)–(3.12.3), from the symmetry of second derivatives.
* `csp_g_derivative`, `csp_modes`, `csp_fast_slow` — computational singular perturbation:
  `dg/dt = J·g`, the mode equation `df/dt = Λ·f`, and the split into fast and slow modes,
  Eqs. (3.12.6)–(3.12.8) and (3.12.10).
-/

open Real

noncomputable section

namespace LawCP
namespace Reduction

/-! ### Section 3.6 -/

/-- Atom counts `(C, H, O)` of a species. -/
def atoms (c h o : ℤ) : Fin 3 → ℤ := ![c, h, o]

/-- Eq. (3.6.1): the H-abstraction reactions `RH + X → R + XH` with `X = H, O, OH` conserve C, H,
and O for any alkyl radical `R = C_cH_h` (`RH + H → R + H₂`, `RH + O → R + OH`,
`RH + OH → R + H₂O`). -/
theorem h_abstraction_balance (c h : ℤ) :
    atoms c (h + 1) 0 + atoms 0 1 0 = atoms c h 0 + atoms 0 2 0 ∧
      atoms c (h + 1) 0 + atoms 0 0 1 = atoms c h 0 + atoms 0 1 1 ∧
      atoms c (h + 1) 0 + atoms 0 1 1 = atoms c h 0 + atoms 0 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [atoms] <;> ring

/-! ### Section 3.11 in matrix form -/

/-- The rate vector `ω₁₂ₓ₁` of (3.11.9), in the order of (3.11.12). -/
def Skeletal.vec (w : Skeletal) : Fin 12 → ℝ :=
  ![w.w1, w.w2, w.w3, w.w5b, w.w7f, w.w8f, w.w9f, w.w10, w.w11f, w.w14f, w.w15f, w.w17b]

/-- Eq. (3.11.10): the production-rate vector `L₈ₓ₁ = (L(H₂), L(O₂), L(H₂O), L(H), L(O), L(OH),
L(HO₂), L(H₂O₂))ᵀ`. -/
def Skeletal.Lvec (w : Skeletal) : Fin 8 → ℝ :=
  ![w.LH2, w.LO2, w.LH2O, w.LH, w.LO, w.LOH, w.LHO2, w.LH2O2]

/-- Eq. (3.11.11): the stoichiometric matrix `s₈ₓ₁₂` of the skeletal mechanism. -/
def sSkel : Fin 8 → Fin 12 → ℝ :=
  ![![0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, -1],
    ![-1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, -2, -1, -1, -1, -1, -1, 0, 0, 1],
    ![1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, -1, 0, 1, -1, 0, 0, 2, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, -1, -2, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1]]

/-- Eqs. (3.11.9)–(3.11.11): `L₈ₓ₁ = s₈ₓ₁₂ · ω₁₂ₓ₁` reproduces (3.11.1)–(3.11.8). -/
theorem skeletal_matrix_form (w : Skeletal) : ∀ i, ∑ j, sSkel i j * w.vec j = w.Lvec i := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.sum_univ_succ,
    Fin.sum_univ_zero, sSkel, Skeletal.vec, Skeletal.Lvec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Skeletal.LH2, Skeletal.LO2, Skeletal.LH2O, Skeletal.LH, Skeletal.LO, Skeletal.LOH,
      Skeletal.LHO2, Skeletal.LH2O2] <;>
    ring

/-- The semiglobal rate vector `Ω₆ₓ₁ = (I, II, III, IV, V, VI)ᵀ`. -/
def Semiglobal.vec (W : Semiglobal) : Fin 6 → ℝ := ![W.I, W.II, W.III, W.IV, W.V, W.VI]

/-- The production rates (3.11.13)–(3.11.20) as a vector. -/
def Semiglobal.Lvec (W : Semiglobal) : Fin 8 → ℝ :=
  ![W.LH2, W.LO2, W.LH2O, W.LH, W.LO, W.LOH, W.LHO2, W.LH2O2]

/-- The stoichiometric matrix `S₈ₓ₆` of the semiglobal steps I–VI. -/
def SSemi : Fin 8 → Fin 6 → ℝ :=
  ![![-1, 0, -1, 0, 0, 0], ![-1, -1, 0, -1, 1, 0], ![0, 0, 1, 0, 0, 0], ![1, -1, 1, -1, 0, 0],
    ![0, 1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 2], ![1, 0, 0, 1, -2, 0], ![0, 0, 0, 0, 1, -1]]

/-- Eqs. (3.11.13)–(3.11.20) in matrix form: `L = S₈ₓ₆ Ω₆ₓ₁`. -/
theorem semiglobal_matrix_form (W : Semiglobal) : ∀ i, ∑ r, SSemi i r * W.vec r = W.Lvec i := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.sum_univ_succ,
    Fin.sum_univ_zero, SSemi, Semiglobal.vec, Semiglobal.Lvec, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Semiglobal.LH2, Semiglobal.LO2, Semiglobal.LH2O, Semiglobal.LH, Semiglobal.LO,
      Semiglobal.LOH, Semiglobal.LHO2, Semiglobal.LH2O2] <;>
    ring

/-- The lumped rates (3.11.24)–(3.11.29) reproduce the production-rate vector. -/
theorem toSemiglobal_Lvec (w : Skeletal) : (toSemiglobal w).Lvec = w.Lvec := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := toSemiglobal_spec w
  funext i
  fin_cases i <;> simp [Semiglobal.Lvec, Skeletal.Lvec, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Eqs. (3.11.21)–(3.11.22): premultiplying `S₈ₓ₆ Ω₆ₓ₁ = s₈ₓ₁₂ ω₁₂ₓ₁` (3.11.21) by `Sᵀ` gives the
normal equations `SᵀS Ω = Sᵀ s ω` (3.11.22), which the lumped rates (3.11.24)–(3.11.29) satisfy. -/
theorem normal_equations (w : Skeletal) :
    ∀ k, ∑ i, SSemi i k * ∑ r, SSemi i r * (toSemiglobal w).vec r
      = ∑ i, SSemi i k * ∑ j, sSkel i j * w.vec j := by
  intro k
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [semiglobal_matrix_form, skeletal_matrix_form, toSemiglobal_Lvec]

/-! ### Section 3.12 -/

/-- Eqs. (3.12.1)–(3.12.3): the sensitivity equation. Let `y(t, a)` solve `∂y/∂t = g(y, a)`
(3.12.1) for every value of a parameter `a`, with `y` differentiable (`y′`) and `y′`
differentiable at `z` (`y″`). The sensitivity `E = ∂y/∂a = y′ (0, 1)` (3.12.2) then has
`∂E/∂t = y″ (1, 0) (0, 1) = Lg (E, 1) = J·E + ∂g/∂a` (3.12.3), where `Lg` is the Fréchet
derivative of `g` at `(y, a)`, so that `J·E = Lg (E, 0)` and `∂g/∂a = Lg (0, 1)`. The step
`∂²y/∂t∂a = ∂²y/∂a∂t` is the symmetry of second derivatives. -/
theorem sensitivity_equation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℝ × ℝ → F} {y' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)} {y'' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] F}
    {g : F × ℝ → F} {Lg : F × ℝ →L[ℝ] F} {z : ℝ × ℝ}
    (hy : ∀ w, HasFDerivAt y (y' w) w) (hy' : HasFDerivAt y' y'' z)
    (hode : ∀ w, y' w (1, 0) = g (y w, w.2)) (hg : HasFDerivAt g Lg (y z, z.2)) :
    y'' (1, 0) (0, 1) = Lg (y' z (0, 1), 1) := by
  have hA : HasFDerivAt ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))) ∘ y')
      ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).comp y'') z :=
    (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp z hy'
  have hB : HasFDerivAt (fun w => g (y w, w.2))
      (Lg.comp ((y' z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
    hg.comp z ((hy z).prod hasFDerivAt_snd)
  have heq : (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))) ∘ y' = fun w => g (y w, w.2) := by
    funext w
    simp [hode w]
  rw [heq] at hA
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] F => L ((0 : ℝ), (1 : ℝ))) (hA.unique hB)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd'] at h1
  rw [second_derivative_symmetric hy hy' (1, 0) (0, 1)]
  exact h1

/-- Eqs. (3.12.6)–(3.12.7): along a solution of `dy/dt = g(y)` (3.12.6), `dg/dt = J·g` (3.12.7),
with `J` the Jacobian (Fréchet derivative) of `g` at `y(t)`. -/
theorem csp_g_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : ℝ → E}
    {g : E → E} {J : E →L[ℝ] E} {t : ℝ} (hy : HasDerivAt y (g (y t)) t)
    (hg : HasFDerivAt g J (y t)) : HasDerivAt (fun s => g (y s)) (J (g (y t))) t :=
  hg.comp_hasDerivAt t hy

/-- Eq. (3.12.8), parts (3.12.8a)–(3.12.8c): the modes `f = B·g` (3.12.8b), with `dg/dt = J·g` (3.12.7) and
`A = B⁻¹` at time `t`, satisfy `df/dt = Λ·f` with `Λ = (dB/dt + B·J)·A` (3.12.8a), (3.12.8c). -/
theorem csp_modes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → (E →L[ℝ] E)} {B' A J : E →L[ℝ] E} {g : ℝ → E} {t : ℝ}
    (hB : HasDerivAt B B' t) (hg : HasDerivAt g (J (g t)) t) (hAB : ∀ v, A (B t v) = v) :
    HasDerivAt (fun s => B s (g s)) (((B' + (B t).comp J).comp A) (B t (g t))) t := by
  refine (hB.clm_apply hg).congr_deriv ?_
  simp [hAB]

/-- Eq. (3.12.10): with `g = A·f`, the production rate `dyᵢ/dt = Σₖ aᵢₖ fₖ` splits into its fast
and slow parts, and once the fast modes are exhausted (`f_fast = 0`) only the slow part remains. -/
theorem csp_fast_slow {n : ℕ} (a f : Fin n → ℝ) (fast : Fin n → Prop) [DecidablePred fast] :
    ∑ k, a k * f k = ∑ k ∈ Finset.univ.filter fast, a k * f k
        + ∑ k ∈ Finset.univ.filter (fun k => ¬fast k), a k * f k ∧
      ((∀ k, fast k → f k = 0) →
        ∑ k, a k * f k = ∑ k ∈ Finset.univ.filter (fun k => ¬fast k), a k * f k) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ fast fun k => a k * f k).symm
  refine ⟨hsplit, fun h => ?_⟩
  rw [hsplit]
  have h0 : ∑ k ∈ Finset.univ.filter fast, a k * f k = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [h k (Finset.mem_filter.mp hk).2, mul_zero]
  rw [h0, zero_add]

end Reduction
end LawCP
