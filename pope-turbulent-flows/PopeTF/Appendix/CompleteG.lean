import PopeTF.Appendix.Spectra
import PopeTF.Ch12.PhaseSpace

/-!
# The remaining results (Pope, Appendices G–J)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The constants of the Kolmogorov spectrum and structure function (Appendix G); the PDF of the
fluctuating velocity, and fine-grained PDF identities in weak form (Appendix H); the
characteristic function of a sum (Appendix I); and increments, sign changes of the sampled
Wiener process, and the speed of three Langevin processes (Appendix J).

## Main results

* `gamma_five_thirds_bounds`, `spectrum_structure_ratio_two_thirds` — Eq. (G.26):
  `0.85 < Γ(5/3) < 0.923`, hence `0.23 < C₁/C₂ < 0.26` for `q = 2/3`.
* `fluct_pdf_eq` — Exercise H.1, Eqs. (H.17)–(H.18): the transport equation for the PDF
  `g(v; x, t)` of the fluctuating velocity.
* `fluctuation_pdf_shift` — Exercise H.2, Eq. (H.19): `g(v) = f(⟨U⟩ + v)` is the PDF of the
  fluctuation `u = U − ⟨U⟩` (in weak form).
* `fine_grained_pressure` — Exercise H.3, Eq. (H.21) in weak form: the product and chain rules
  for `Q(u)p`.
* `fine_grained_second_chain` — Exercise H.4, Eq. (H.23) in weak form: the second-order chain
  rule for `Q(u)`.
* `charfun_shift_series` — Exercise I.4, Eq. (I.23): `e^{is(U+Q)} = Σₙ ((is)ⁿ/n!)Qⁿe^{isU}`.
* `incrementPdf`, `increment_pdf_eq`, `chapman_kolmogorov_increments` — Eqs. (J.7)–(J.8): the
  PDF of the increment `Δ_hU(t)`, and the Chapman–Kolmogorov equation in terms of it.
* `arctan_ge_cubic`, `sign_change_probability_bound` — Exercise J.2(d), Eq. (J.65):
  `(1/π)tan⁻¹(1/√n) ≥ 1/(4√n)`, so the expected number of sign changes diverges.
* `speed_partials`, `speed_ito_coefficients` — Exercise J.5, Eq. (J.73): Itô's lemma for the
  speed `q = (UᵢUᵢ)^{1/2}`, `dq = (2σ²/q − q)dt/T + (2σ²/T)^{1/2}dW`.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix G: the constants of the Kolmogorov spectrum and structure function -/

/-- Bounds on `Γ(5/3)` from the logarithmic convexity of `Γ` (Bohr–Mollerup) and
`Γ(3/2) = √π/2`: `Γ(5/3) ≤ Γ(3/2)^{2/3}Γ(2)^{1/3}` and `Γ(3/2) ≤ Γ(1)^{1/4}Γ(5/3)^{3/4}` give
`π²/16 ≤ Γ(5/3)³ ≤ π/4`, so `0.85 < Γ(5/3) < 0.923` (the value is `0.9027`). -/
theorem gamma_five_thirds_bounds : 0.85 < Real.Gamma (5 / 3) ∧ Real.Gamma (5 / 3) < 0.923 := by
  have hc : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hc0 : 0 < Real.sqrt π / 2 := by positivity
  have hg0 : 0 < Real.Gamma (5 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hπ2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  -- upper bound: `5/3 = (2/3)(3/2) + (1/3)·2`
  have hu := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 3 / 2) (t := 2)
    (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 / 3 : ℝ) * (3 / 2) + 1 / 3 * 2 = 5 / 3 by norm_num, Real.Gamma_two, Real.one_rpow,
    mul_one, hc] at hu
  have hu3 : Real.Gamma (5 / 3) ^ 3 ≤ π / 4 := by
    calc Real.Gamma (5 / 3) ^ 3 ≤ ((Real.sqrt π / 2) ^ (2 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hg0.le hu 3
      _ = (Real.sqrt π / 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_natCast]
          congr 1
          norm_num
      _ = π / 4 := by
          rw [div_pow, hπ2]
          norm_num
  -- lower bound: `3/2 = (1/4)·1 + (3/4)(5/3)`
  have hl := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 5 / 3)
    (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) * 1 + 3 / 4 * (5 / 3) = 3 / 2 by norm_num, Real.Gamma_one, Real.one_rpow,
    one_mul, hc] at hl
  have hl3 : π ^ 2 / 16 ≤ Real.Gamma (5 / 3) ^ 3 := by
    calc π ^ 2 / 16 = (Real.sqrt π / 2) ^ 4 := by
          rw [div_pow, show Real.sqrt π ^ 4 = (Real.sqrt π ^ 2) ^ 2 by ring, hπ2]
          norm_num
      _ ≤ (Real.Gamma (5 / 3) ^ (3 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hc0.le hl 4
      _ = Real.Gamma (5 / 3) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hg0.le, ← Real.rpow_natCast]
          congr 1
          norm_num
  constructor
  · by_contra h
    push_neg at h
    have h3 := pow_le_pow_left₀ hg0.le h 3
    nlinarith [Real.pi_gt_d6]
  · by_contra h
    push_neg at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    nlinarith [Real.pi_lt_d6]

/-- Eq. (G.26): for `q = 2/3` the ratio (G.25) is
`C₁/C₂ = (1/π)Γ(5/3)sin(π/3) = 0.2489 ≈ 1/4`; with the bounds on `Γ(5/3)`,
`0.23 < C₁/C₂ < 0.26`. -/
theorem spectrum_structure_ratio_two_thirds :
    0.23 < 1 / π * (Real.Gamma (1 + 2 / 3) * Real.sin (π * (2 / 3) / 2)) ∧
      1 / π * (Real.Gamma (1 + 2 / 3) * Real.sin (π * (2 / 3) / 2)) < 0.26 := by
  rw [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num, show π * (2 / 3) / 2 = π / 3 by ring,
    Real.sin_pi_div_three]
  obtain ⟨hg1, hg2⟩ := gamma_five_thirds_bounds
  have h3a : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3b : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  rw [one_div_mul_eq_div]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith

/-! ### Appendix H: the PDF of the fluctuating velocity -/

/-- Exercise H.1, Eqs. (H.17)–(H.18): in the phase-space calculus (the sample variable `v` of the
fluctuating velocity `u`), the PDF `g(v; x, t)` of `u` obeys (H.17)
`∂g/∂t + (⟨Uᵢ⟩ + vᵢ)∂g/∂xᵢ = −∂(g⟨Duᵢ/Dt|v⟩)/∂vᵢ` (`A`). With Eq. (5.138) conditioned on `u = v`,
`⟨Duⱼ/Dt|v⟩ = −vᵢ∂⟨Uⱼ⟩/∂xᵢ + ∂⟨uᵢuⱼ⟩/∂xᵢ + ⟨ν∇²uⱼ − ρ⁻¹∂p′/∂xⱼ|v⟩` (`B` the last term), mean
continuity `∂⟨Uᵢ⟩/∂xᵢ = 0`, and `⟨U⟩`, `⟨uᵢuⱼ⟩` independent of `v`, this is (H.18):
`∂g/∂t + (⟨Uᵢ⟩ + vᵢ)∂g/∂xᵢ = vᵢ(∂⟨Uⱼ⟩/∂xᵢ)∂g/∂vⱼ − (∂⟨uᵢuⱼ⟩/∂xᵢ)∂g/∂vⱼ
− ∂(g⟨ν∇²uⱼ − ρ⁻¹∂p′/∂xⱼ|v⟩)/∂vⱼ`. -/
theorem fluct_pdf_eq {F : Type*} [CommRing F] [Algebra ℝ F] (P : Ch12.PhaseCalculus F)
    (g : F) (Ub B A : Fin 3 → F) (R : Fin 3 → Fin 3 → F)
    (hU : ∀ j, P.VInd (Ub j)) (hR : ∀ i j, P.VInd (R i j))
    (hcont : ∑ i, P.dx i (Ub i) = 0)
    (hA : ∀ j, A j = -∑ i, P.V i * P.dx i (Ub j) + ∑ i, P.dx i (R i j) + B j)
    (h17 : P.dt g + ∑ i, (Ub i + P.V i) * P.dx i g = -∑ j, P.dv j (g * A j)) :
    P.dt g + ∑ i, (Ub i + P.V i) * P.dx i g
      = ∑ i, ∑ j, P.V i * P.dx i (Ub j) * P.dv j g - ∑ i, ∑ j, P.dx i (R i j) * P.dv j g
        - ∑ j, P.dv j (g * B j) := by
  have h1 : ∀ i j k, P.dv k (P.dx i (Ub j)) = 0 := fun i j k => P.vind_dx (hU j) i k
  have h2 : ∀ i j k, P.dv k (P.dx i (R i j)) = 0 := fun i j k => P.vind_dx (hR i j) i k
  rw [h17]
  simp only [hA, Fin.sum_univ_three] at hcont ⊢
  simp only [mul_add, mul_neg, map_add, map_neg, Derivation.leibniz, smul_eq_mul, P.dv_V, h1, h2,
    pope_idx, cst_one, cst_zero]
  linear_combination g * hcont

/-- Exercise H.2, Eq. (H.19) in weak form: if `g(v) = f(⟨U⟩ + v)`, then for every test function
`Q`, `∫ Q(v)g(v) dv = ∫ Q(V − ⟨U⟩)f(V) dV`: `g` is the PDF of the fluctuation `u = U − ⟨U⟩`. -/
theorem fluctuation_pdf_shift (f Q : Vec → ℝ) (Ub : Vec) :
    ∫ v, Q v * f (Ub + v) = ∫ V, Q (V - Ub) * f V := by
  have h := integral_add_left_eq_self (μ := (volume : Measure Vec))
    (fun V => Q (V - Ub) * f V) Ub
  simp only [add_sub_cancel_left] at h
  exact h

/-- Exercise H.3, Eq. (H.21) in weak form: against a test function `Q(v)` the fine-grained PDF
`g′ = δ(u − v)` gives `∫ Q g′ dv = Q(u)` and `∫ Q ∂g′/∂vⱼ dv = −(∂Q/∂vⱼ)(u)`, so (H.21),
`g′∂p/∂xᵢ = ∂(g′p)/∂xᵢ + p(∂g′/∂vⱼ)∂uⱼ/∂xᵢ`, states
`Q(u)∂p/∂xᵢ = ∂[Q(u)p]/∂xᵢ − p(∂Q/∂vⱼ)(u)∂uⱼ/∂xᵢ`: the product and chain rules along `xᵢ`
(the variable `s` below). -/
theorem fine_grained_pressure (Q : Vec → ℝ) (Q' : Vec →L[ℝ] ℝ) (u : ℝ → Vec) (u' : Vec)
    (p : ℝ → ℝ) (p' x : ℝ) (hQ : HasFDerivAt Q Q' (u x)) (hu : HasDerivAt u u' x)
    (hp : HasDerivAt p p' x) :
    HasDerivAt (fun s => Q (u s) * p s)
      (Q (u x) * p' + p x * ∑ j, Q' (Cartesian.basis j) * u' j) x := by
  have h1 := fine_grained_chain Q Q' u u' x hQ hu
  refine (h1.mul hp).congr_deriv ?_
  ring

/-- Exercise H.4, Eq. (H.23) in weak form: `∫ Q ∂²g′/∂vⱼ∂vₖ dv = (∂²Q/∂vⱼ∂vₖ)(u)`, so (H.23),
`∇²g′ = (∂²g′/∂vⱼ∂vₖ)(∂uⱼ/∂xᵢ)(∂uₖ/∂xᵢ) − (∂g′/∂vⱼ)∇²uⱼ`, states the second-order chain rule
`∂²Q(u)/∂xᵢ∂xᵢ = (∂²Q/∂vⱼ∂vₖ)(u)(∂uⱼ/∂xᵢ)(∂uₖ/∂xᵢ) + (∂Q/∂vⱼ)(u)∇²uⱼ`; shown here for one
direction `xᵢ` (the variable `s`), the Laplacian being the sum of three such terms. -/
theorem fine_grained_second_chain (Q : Vec → ℝ) (DQ : Vec → Vec →L[ℝ] ℝ)
    (D2Q : Vec →L[ℝ] Vec →L[ℝ] ℝ) (u du : ℝ → Vec) (d2u : Vec) (x : ℝ)
    (hQ : ∀ v, HasFDerivAt Q (DQ v) v) (hDQ : HasFDerivAt DQ D2Q (u x))
    (hu : ∀ s, HasDerivAt u (du s) s) (hdu : HasDerivAt du d2u x) :
    HasDerivAt (fun s => Q (u s)) (∑ j, DQ (u x) (Cartesian.basis j) * du x j) x ∧
    HasDerivAt (fun s => DQ (u s) (du s))
      (∑ j, ∑ k, D2Q (Cartesian.basis j) (Cartesian.basis k) * du x j * du x k
        + ∑ j, DQ (u x) (Cartesian.basis j) * d2u j) x := by
  refine ⟨fine_grained_chain Q (DQ (u x)) u (du x) x (hQ (u x)) (hu x), ?_⟩
  have h1 : HasDerivAt (fun s => DQ (u s)) (D2Q (du x)) x := hDQ.comp_hasDerivAt x (hu x)
  have h2 := h1.clm_apply hdu
  refine h2.congr_deriv ?_
  have e1 : D2Q (du x) (du x)
      = ∑ j, ∑ k, D2Q (Cartesian.basis j) (Cartesian.basis k) * du x j * du x k := by
    have hv := Cartesian.vec_expansion (du x)
    have step1 : ∀ w : Vec, D2Q (du x) w = ∑ j, du x j * D2Q (Cartesian.basis j) w := by
      intro w
      conv_lhs => rw [hv]
      rw [map_sum, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have step2 : ∀ j, D2Q (Cartesian.basis j) (du x)
        = ∑ k, du x k * D2Q (Cartesian.basis j) (Cartesian.basis k) := by
      intro j
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [step1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [step2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have e2 : DQ (u x) d2u = ∑ j, DQ (u x) (Cartesian.basis j) * d2u j := by
    conv_lhs => rw [Cartesian.vec_expansion d2u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]

/-! ### Appendix I: the characteristic function of a sum -/

/-- Exercise I.4, Eq. (I.23): for every outcome, `e^{is(U+Q)} = Σₙ ((is)ⁿ/n!)Qⁿe^{isU}` (the
exponential series of `e^{isQ}`); taking expectations term by term gives
`⟨e^{is(U+Q)}⟩ = Σₙ ((is)ⁿ/n!)⟨Qⁿe^{isU}⟩`. -/
theorem charfun_shift_series (U Q s : ℝ) :
    HasSum (fun n : ℕ => (Complex.I * s) ^ n / (n.factorial : ℂ)
        * ((Q : ℂ) ^ n * Complex.exp (Complex.I * s * U)))
      (Complex.exp (Complex.I * s * (U + Q))) := by
  have h : HasSum (fun n : ℕ => (Complex.I * s * Q) ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.I * s * Q)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ _
  have h2 := h.mul_right (Complex.exp (Complex.I * s * U))
  rw [← Complex.exp_add] at h2
  convert h2 using 1
  · funext n
    ring
  · congr 1
    ring

/-! ### Appendix J: increments, sign changes and the speed of a Langevin process -/

/-- The PDF `g(V̂; h, V, t)` of the increment `Δ_hU(t)` conditional on `U(t) = V`, in terms of the
transition density `p(V′|V)` of `U(t + h)` given `U(t) = V`: `g(V̂; V) = p(V + V̂|V)`. -/
def incrementPdf (p : ℝ → ℝ → ℝ) (Vh V : ℝ) : ℝ := p (V + Vh) V

/-- Eq. (J.7): `f₁(V₃; t₂ + h|V₃ − V̂, t₂) = g(V̂; h, V₃ − V̂, t₂)`. -/
theorem increment_pdf_eq (p : ℝ → ℝ → ℝ) (V3 Vh : ℝ) :
    p V3 (V3 - Vh) = incrementPdf p Vh (V3 - Vh) := by
  simp only [incrementPdf, sub_add_cancel]

/-- Eqs. (J.3), (J.8): substituting `V₂ = V − V̂` in the Chapman–Kolmogorov equation
`f₁(V; t₂ + h|V₁, t₁) = ∫ f₁(V; t₂ + h|V₂, t₂)f₁(V₂; t₂|V₁, t₁) dV₂` gives
`f₁(V; t₂ + h|V₁, t₁) = ∫ g(V̂; h, V − V̂, t₂)f₁(V − V̂; t₂|V₁, t₁) dV̂`. -/
theorem chapman_kolmogorov_increments (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (f V : ℝ)
    (hCK : f = ∫ V2, p V V2 * q V2) :
    f = ∫ Vh, incrementPdf p Vh (V - Vh) * q (V - Vh) := by
  rw [hCK, ← integral_sub_left_eq_self (fun V2 => p V V2 * q V2) volume V]
  congr 1
  funext Vh
  simp only [incrementPdf, sub_add_cancel]

/-- `tan⁻¹x ≥ x − x³/3` for `x ≥ 0`: the difference vanishes at `0` and has derivative
`x⁴/(1 + x²) ≥ 0`. -/
theorem arctan_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.arctan y - (y - y ^ 3 / 3))
      (y ^ 4 / (1 + y ^ 2)) y := by
    intro y
    have h1 := (Real.hasDerivAt_arctan y).sub
      ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3))
    refine h1.congr_deriv ?_
    have : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_ring
  have hmono : Monotone fun y => Real.arctan y - (y - y ^ 3 / 3) :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
      (fun y => by rw [(hd y).deriv]; positivity)
  have h := hmono hx
  norm_num [Real.arctan_zero] at h
  linarith

/-- Exercise J.2(d), Eq. (J.65) (the inequality): `(1/π)tan⁻¹(1/√n) ≥ 1/(4√n)` for `n ≥ 1`, so the
expected number of sign changes `Σₙ P(Cₙ)` of the sampled Wiener process diverges. -/
theorem sign_change_probability_bound (n : ℕ) (hn : 1 ≤ n) :
    1 / (4 * Real.sqrt n) ≤ 1 / π * Real.arctan (1 / Real.sqrt n) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one, Real.arctan_one]
    apply le_of_eq
    field_ring
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
    have hx0 : 0 ≤ 1 / Real.sqrt n := by positivity
    have hx2 : (1 / Real.sqrt n) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, one_pow, hsq]
      exact one_div_le_one_div_of_le (by norm_num) hn2
    have ha := arctan_ge_cubic hx0
    have h1 : 5 / 6 * (1 / Real.sqrt n) ≤ Real.arctan (1 / Real.sqrt n) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx2)]
    have e : 1 / (4 * Real.sqrt n) = 1 / Real.sqrt n / 4 := by
      rw [div_div, mul_comm]
    rw [e, one_div_mul_eq_div, le_div_iff₀ Real.pi_pos]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr Real.pi_lt_d4.le)]

/-- Exercise J.5: the partial derivatives of the speed `q = (c + t²)^{1/2}` with respect to one
velocity component `t` (`c` the sum of the squares of the others): `∂q/∂t = t/q` and
`∂(t/q)/∂t = 1/q − t²/q³`. -/
theorem speed_partials (c t : ℝ) (hc : 0 < c + t ^ 2) :
    HasDerivAt (fun t => Real.sqrt (c + t ^ 2)) (t / Real.sqrt (c + t ^ 2)) t ∧
    HasDerivAt (fun t => t / Real.sqrt (c + t ^ 2))
      (1 / Real.sqrt (c + t ^ 2) - t ^ 2 / Real.sqrt (c + t ^ 2) ^ 3) t := by
  have hs : 0 < Real.sqrt (c + t ^ 2) := Real.sqrt_pos.mpr hc
  have hs0 := hs.ne'
  have h1 : HasDerivAt (fun t => c + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add c
  have h2 : HasDerivAt (fun t => Real.sqrt (c + t ^ 2))
      (2 * t / (2 * Real.sqrt (c + t ^ 2))) t := h1.sqrt hc.ne'
  refine ⟨h2.congr_deriv (by field_ring), ?_⟩
  have h3 := (hasDerivAt_id' t).div h2 hs0
  refine h3.congr_deriv ?_
  have key : ∀ s : ℝ, s ≠ 0 →
      (1 * s - t * (2 * t / (2 * s))) / s ^ 2 = 1 / s - t ^ 2 / s ^ 3 := by
    intro s hs
    field_ring
  exact key _ hs0

/-- Exercise J.5, Eq. (J.73): Itô's lemma for the speed `q = (UᵢUᵢ)^{1/2}` of three independent
Langevin processes `dUᵢ = −Uᵢdt/T + (2σ²/T)^{1/2}dWᵢ` (Eq. (J.71)). With `∂q/∂Uᵢ = Uᵢ/q` and
`∂²q/∂Uᵢ² = 1/q − Uᵢ²/q³` (`speed_partials`), the drift is
`(Uᵢ/q)(−Uᵢ/T) + ½(2σ²/T)Σᵢ∂²q/∂Uᵢ² = (2σ²/q − q)/T`, and the diffusion
`(2σ²/T)^{1/2}(Uᵢ/q)dWᵢ` is that of a single Wiener process because `Σᵢ(Uᵢ/q)² = 1`; hence
`dq = (2σ²/q − q)dt/T + (2σ²/T)^{1/2}dW`. -/
theorem speed_ito_coefficients (U : Fin 3 → ℝ) (q σ T : ℝ) (hq : q ^ 2 = ∑ i, U i ^ 2)
    (hq0 : q ≠ 0) (hT : T ≠ 0) :
    ∑ i, U i / q * (-(U i) / T) + 1 / 2 * (2 * σ ^ 2 / T) * ∑ i, (1 / q - U i ^ 2 / q ^ 3)
      = (2 * σ ^ 2 / q - q) / T ∧ ∑ i, (U i / q) ^ 2 = 1 := by
  have e1 : U 0 / q * (-(U 0) / T) + U 1 / q * (-(U 1) / T) + U 2 / q * (-(U 2) / T)
      = -(U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) / (q * T) := by
    field_ring
  have e2 : (1 / q - U 0 ^ 2 / q ^ 3) + (1 / q - U 1 ^ 2 / q ^ 3) + (1 / q - U 2 ^ 2 / q ^ 3)
      = 3 / q - (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) / q ^ 3 := by
    field_ring
  have e3 : (U 0 / q) ^ 2 + (U 1 / q) ^ 2 + (U 2 / q) ^ 2
      = (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) / q ^ 2 := by
    field_ring
  simp only [Fin.sum_univ_three] at hq ⊢
  rw [e1, e2, e3, ← hq]
  constructor
  · field_ring
  · field_ring

end PopeTF.Appendix
