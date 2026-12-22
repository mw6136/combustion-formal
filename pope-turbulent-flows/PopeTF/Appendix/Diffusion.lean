import PopeTF.Ch12.PDFMethods
import PopeTF.Ch03.Processes

/-!
# Diffusion processes (Pope, Appendix J)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Diffusion processes, here the Wiener process and the Ornstein–Uhlenbeck (OU) process, are
represented through their Fokker–Planck equations and moments.

## Main results

* `wiener_pdf` — Eqs. (J.22)–(J.24): the Wiener-process PDF `N(V₁, t − t₁)` solves
  `∂f/∂t = ½∂²f/∂V²`.
* `ou_zero_flux` — Eqs. (J.19)–(J.21), (J.36)–(J.37): the stationary OU PDF `N(0, σ²)` makes
  the probability flux `af − ½d(b²f)/dV` vanish.
* `ou_mean`, `ou_variance` — Eqs. (J.31), (J.35), (J.41), (J.68)–(J.69): the transition mean
  `V₁e^{−(t−t₁)/T}` and variance `σ²(1 − e^{−2(t−t₁)/T})`.
* `ou_transition_fp` — Eqs. (J.40)–(J.41): the Gaussian transition PDF solves the OU
  Fokker–Planck equation.
* `ou_structure_function` — Eq. (J.46): `D(s)/s → 2σ²/T` as `s ↓ 0`.
* `ou_spectrum` — Eq. (J.47): `E(ω) = (2/π)σ²T/(1 + T²ω²)`.
* `ito_square` — Eqs. (J.48)–(J.53): Itô's transformation for `q = U²` of the OU process.
* `wiener_scaling` — Exercise J.2(e), Eq. (J.66): `Ŵ(t̂) = c^{−1/2}W(ct̂)` is again a Wiener
  process.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory PopeTF.Ch12

/-- Eqs. (J.22)–(J.24): the PDF of `W(t)` given `W(t₁) = V₁` is Gaussian with variance
`t − t₁`; with `x = V − V₁` it satisfies `∂f/∂t = ½∂²f/∂x²`. -/
theorem wiener_pdf (t1 x t : ℝ) (ht : t1 < t) :
    ∃ ft fxx : ℝ, HasDerivAt (fun t => gaussVar (t - t1) x) ft t ∧
      HasDerivAt (fun y => -(y / (t - t1)) * gaussVar (t - t1) y) fxx x ∧ ft = 1 / 2 * fxx := by
  have hS : HasDerivAt (fun t => t - t1) (2 * (1 / 2)) t := by
    refine ((hasDerivAt_id' t).sub_const t1).congr_deriv ?_
    norm_num
  exact gaussVar_diffusion (fun t => t - t1) (1 / 2) x t (sub_pos.mpr ht) hS

/-- Eqs. (J.19)–(J.21), (J.36)–(J.37): for the OU process (`a = −V/T`, `b² = 2σ²/T`) the
stationary PDF `f = N(0, σ²)` has zero probability flux: `af = ½ d(b²f)/dV`. -/
theorem ou_zero_flux (σ2 T V : ℝ) (hσ : 0 < σ2) (hT : T ≠ 0) :
    HasDerivAt (fun V => 1 / 2 * (2 * σ2 / T) * gaussVar σ2 V)
      (-(V / T) * gaussVar σ2 V) V := by
  have hσ0 := hσ.ne'
  refine (((gaussVar_x σ2 V hσ).1).const_mul (1 / 2 * (2 * σ2 / T))).congr_deriv ?_
  field_ring

/-- Eq. (J.31): the conditional mean `m(t) = V₁e^{−(t−t₁)/T}` obeys `dm/dt = ⟨a⟩ = −m/T`. -/
theorem ou_mean (V1 T t1 t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t => V1 * Real.exp (-(t - t1) / T))
      (-(V1 * Real.exp (-(t - t1) / T)) / T) t := by
  refine ((((hasDerivAt_id' t).sub_const t1).neg.div_const T).exp.const_mul V1).congr_deriv ?_
  field_ring

/-- Eqs. (J.35), (J.68)–(J.69): the conditional variance `Σ² = σ²(1 − e^{−2(t−t₁)/T})` obeys
`dΣ²/dt = 2σ²/T − 2Σ²/T` (from `d⟨U²⟩/dt = 2⟨Ua⟩ + ⟨b²⟩`). -/
theorem ou_variance (σ2 T t1 t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t => σ2 * (1 - Real.exp (-(2 * (t - t1)) / T)))
      (2 * σ2 / T - 2 * (σ2 * (1 - Real.exp (-(2 * (t - t1)) / T))) / T) t := by
  refine (((hasDerivAt_const t (1 : ℝ)).sub
    (((((hasDerivAt_id' t).sub_const t1).const_mul 2).neg.div_const T).exp)).const_mul σ2).congr_deriv
    ?_
  field_ring

/-- Eqs. (J.40)–(J.41): the Gaussian transition PDF `f = N(m(t), S(t))` with `dm/dt = −m/T`
and `dS/dt = 2σ²/T − 2S/T` satisfies the OU Fokker–Planck equation
`∂f/∂t = (1/T)∂(Vf)/∂V + (σ²/T)∂²f/∂V²`; with `x = V − m`, `∂f/∂V = −(x/S)f` and
`∂²f/∂V² = (x²/S² − 1/S)f`, this reads `∂f/∂t = (1/T)(f + V∂f/∂V) + (σ²/T)∂²f/∂V²`. -/
theorem ou_transition_fp (m S : ℝ → ℝ) (σ2 T V t : ℝ) (hS : 0 < S t) (hT : T ≠ 0)
    (hm : HasDerivAt m (-(m t) / T) t) (hS' : HasDerivAt S (2 * σ2 / T - 2 * S t / T) t) :
    HasDerivAt (fun t => gaussVar (S t) (V - m t))
      (1 / T * (gaussVar (S t) (V - m t)
          + V * (-((V - m t) / S t) * gaussVar (S t) (V - m t)))
        + σ2 / T * (((V - m t) ^ 2 / S t ^ 2 - 1 / S t) * gaussVar (S t) (V - m t))) t := by
  have hS0 := hS.ne'
  have hA := hS'.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hS0)
  have hE := ((((hasDerivAt_const t V).sub hm).pow 2).neg.div (hS'.const_mul 2)
    (mul_ne_zero two_ne_zero hS0)).exp
  have h := (hA.const_mul ((2 * π) ^ (-(1 / 2 : ℝ)))).mul hE
  refine h.congr_deriv ?_
  simp only [gaussVar]
  rw [Real.rpow_sub hS, Real.rpow_one]
  field_ring

/-- Eq. (J.46): the OU structure function `D(s) = 2σ²(1 − e^{−|s|/T})`, for `s > 0` equal to
`2σ²(1 − e^{−s/T}) = 2σ²s/T + O(s²)`: `D(s)/s → 2σ²/T` as `s ↓ 0`. -/
theorem ou_structure_function (σ2 T : ℝ) (hT : T ≠ 0) :
    Filter.Tendsto (fun s => 2 * σ2 * (1 - Real.exp (-s / T)) / s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * σ2 / T)) := by
  have hd : HasDerivAt (fun s => 2 * σ2 * (1 - Real.exp (-s / T))) (2 * σ2 / T) 0 := by
    refine (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id' (0 : ℝ)).neg.div_const T).exp)).const_mul (2 * σ2)).congr_deriv ?_
    simp only [neg_zero, zero_div, Real.exp_zero]
    field_ring
  refine (hd.tendsto_slope_zero.congr' ?_).mono_left
    (nhdsWithin_mono _ fun s (hs : 0 < s) => Set.mem_compl_singleton_iff.mpr hs.ne')
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
  simp only [smul_eq_mul, zero_add, neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero,
    sub_zero]
  field_ring

/-- Eq. (J.47): the frequency spectrum of the OU process (twice the Fourier transform of
`R(s) = σ²e^{−|s|/T}`) is `E(ω) = (2/π)∫₀^∞R(s)cos(ωs)ds = (2/π)σ²T/(1 + T²ω²)`. -/
theorem ou_spectrum (σ2 T ω : ℝ) (hT : 0 < T) :
    2 / π * (σ2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / T) * s) * Real.cos (ω * s))
      = 2 / π * σ2 * T / (1 + T ^ 2 * ω ^ 2) := by
  rw [PopeTF.Ch03.integral_exp_cos T ω hT]
  have h1 : 1 + ω ^ 2 * T ^ 2 ≠ 0 := by positivity
  have h2 : 1 + T ^ 2 * ω ^ 2 ≠ 0 := by positivity
  have hπ := Real.pi_pos.ne'
  field_ring

/-- Eqs. (J.48)–(J.53): Itô's transformation `a_q = Q'a + ½Q''b²`, `b_q = Q'b` for `q = U²` of
the OU process (`a = −U/T`, `b² = 2σ²/T`) gives `a_q = (2/T)(σ² − U²)`, hence
`d⟨U²⟩/dt = (2/T)(σ² − ⟨U²⟩)` (J.35), and `b_q² = 4U²(2σ²/T)`. -/
theorem ito_square (U σ2 T : ℝ) (hT : T ≠ 0) :
    2 * U * (-U / T) + 1 / 2 * 2 * (2 * σ2 / T) = 2 / T * (σ2 - U ^ 2) ∧
      (2 * U) ^ 2 * (2 * σ2 / T) = 4 * U ^ 2 * (2 * σ2 / T) := by
  refine ⟨by field_ring, by ring⟩

/-- Exercise J.2(e), Eq. (J.66): `Ŵ(t̂) = c^{−1/2}W(ct̂)` has variance `ct̂/c = t̂`, so it is again
a Wiener process (with `q = c^{1/2}`). Pope writes the right-hand side as `c^{−1/2}W(ct)` with
`t̂ = ct`; it is read as `Ŵ(t) = c^{−1/2}W(ct)` for every `t`, that is, `Ŵ(t̂) = c^{−1/2}W(ct̂)`. -/
theorem wiener_scaling (q tt : ℝ) (hq : q ≠ 0) : (1 / q) ^ 2 * (q ^ 2 * tt) = tt := by
  field_ring

end PopeTF.Appendix
