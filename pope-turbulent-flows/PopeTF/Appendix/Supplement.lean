import PopeTF.Appendix.Stochastic
import PopeTF.Appendix.Cartesian

/-!
# Delta-function derivatives, spectra, PDFs and characteristic functions (Pope, Appendices C, G–I)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Delta-function derivatives (Appendix C), power-law spectra (Appendix G), fine-grained PDFs
(Appendix H) and characteristic functions (Appendix I): the derivative of the Gaussian delta
sequence and the Heaviside sequence; the variance and the spectrum of the derivative in terms of
the spectrum, and the constants of a power-law spectrum and structure function; the fine-grained
PDF in weak form; and the PDF, moments and derivatives of a characteristic function.

## Main results

* `deltaSeq`, `deltaSeqDeriv`, `deltaSeq_hasDerivAt` — Eq. (C.19): the Gaussian delta sequence
  of Eq. (C.4) and its derivative `D⁽¹⁾_{n+1}(x) = −(n + 1)²xD_{n+1}(x)`.
* `delta_deriv_ibp`, `delta_deriv_limit` — Eqs. (C.20)–(C.21): `∫δ⁽¹⁾g = −g′(0)`.
* `deltaSeqDeriv_odd`, `deltaSeqDeriv_antisymm` — Eq. (C.22): `D⁽¹⁾_{n+1}` is odd, and
  `δ⁽¹⁾(x − a) = −δ⁽¹⁾(a − x)`.
* `heavisideSeq`, `integral_lower_limit_deriv` — Eqs. (C.31), (C.34): the Heaviside sequence
  `S_{n+1}(x) = ∫_{−∞}^x D_{n+1}(y) dy`, and `d/dy ∫_y^b g(x) dx = −g(y)`.
* `variance_from_spectrum`, `derivative_spectrum` — Eqs. (G.7)–(G.10): `⟨u²⟩ = ∫₀^∞ E(ω) dω`,
  and the derivative `du/dt` has the spectrum `ω²E(ω)`.
* `spectrum_structure_constants` — Exercise G.1, Eq. (G.25):
  `C₁/C₂ = (1/π)Γ(1 + q)sin(πq/2)`.
* `fine_grained_chain` — Eqs. (H.9)–(H.12) (weak form): the evolution of the fine-grained PDF
  `f′ = δ(U(t) − V)` reduces to the chain rule for `Q(U(t))`.
* `pdfFromCharFun`, `fineCharFun` — Eqs. (I.3)–(I.4), (I.14): the PDF as the Fourier transform
  of the characteristic function, and the fine-grained characteristic function `Ψ′(s) ≡ e^{isU}`.
* `charfun_deriv_step`, `moment_from_charfun` — Eqs. (I.6)–(I.7): the derivatives
  `Ψ⁽ᵏ⁾(s) = ⟨(iU)ᵏe^{iUs}⟩` and the moments `⟨Uᵏ⟩ = (−i)ᵏΨ⁽ᵏ⁾(0)`.
* `charfun_derivative`, `charfun_second_derivative` — Eq. (I.17): `F⁻¹{dg/dV} = −isF⁻¹{g}` and
  `F⁻¹{d²f/dV²} = −s²Ψ(s)`.

## Implementation notes

The Lean index `n` of `deltaSeq`, `deltaSeqDeriv` and `heavisideSeq` is Pope's `n + 1`, so that
`n = 0` is allowed: `deltaSeq n` is `D_{n+1}`, and `heavisideSeq n` is `S_{n+1}`.
-/

noncomputable section

namespace PopeTF.Appendix

open Real MeasureTheory Filter Topology

/-! ### Appendix C: derivatives of the delta function -/

/-- Eq. (C.4): the Gaussian delta sequence `D_{n+1}(x) = (n + 1)(2π)^{−1/2}e^{−(n+1)²x²/2}`. -/
def deltaSeq (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) / Real.sqrt (2 * π) * Real.exp (-(((n : ℝ) + 1) ^ 2 / 2) * x ^ 2)

/-- Eq. (C.19): the derivative of the delta sequence, `D⁽¹⁾_{n+1}(x) = −(n + 1)²xD_{n+1}(x)`. -/
def deltaSeqDeriv (n : ℕ) (x : ℝ) : ℝ := -(((n : ℝ) + 1) ^ 2 * x) * deltaSeq n x

/-- Eq. (C.19): `D⁽¹⁾_{n+1} = dD_{n+1}/dx`. -/
theorem deltaSeq_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (deltaSeq n) (deltaSeqDeriv n x) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (-(((n : ℝ) + 1) ^ 2 / 2))).exp).const_mul
    (((n : ℝ) + 1) / Real.sqrt (2 * π))
  refine h.congr_deriv ?_
  simp only [deltaSeqDeriv, deltaSeq, Nat.cast_ofNat, pow_one]
  ring

/-- Eq. (C.20): integration by parts, `∫ D⁽¹⁾_{n+1}(x)g(x) dx = −∫ D_{n+1}(x)g′(x) dx` (for test
functions for which the integrals converge). -/
theorem delta_deriv_ibp (n : ℕ) (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h1 : Integrable fun x => deltaSeq n x * g' x)
    (h2 : Integrable fun x => deltaSeqDeriv n x * g x)
    (h3 : Integrable fun x => deltaSeq n x * g x) :
    ∫ x, deltaSeqDeriv n x * g x = -∫ x, deltaSeq n x * g' x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x => deltaSeq_hasDerivAt n x) hg
    h1 h2 h3
  rw [h, neg_neg]

/-- Eq. (C.21): `∫ δ⁽¹⁾(x)g(x) dx = lim ∫ D⁽¹⁾_{n+1}(x)g(x) dx = −g′(0)` (for a bounded continuous
derivative `g′`). -/
theorem delta_deriv_limit (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (C : ℝ) (hC : ∀ x, |g' x| ≤ C) (h1 : ∀ n, Integrable fun x => deltaSeq n x * g' x)
    (h2 : ∀ n, Integrable fun x => deltaSeqDeriv n x * g x)
    (h3 : ∀ n, Integrable fun x => deltaSeq n x * g x) :
    Tendsto (fun n : ℕ => ∫ x, deltaSeqDeriv n x * g x) atTop (𝓝 (-g' 0)) := by
  have hl := (delta_sequence_limit g' hg' C hC).neg
  refine hl.congr fun n => ?_
  beta_reduce
  rw [delta_deriv_ibp n g g' hg (h1 n) (h2 n) (h3 n)]
  rfl

/-- Eq. (C.22): `D⁽¹⁾_{n+1}` is odd. -/
theorem deltaSeqDeriv_odd (n : ℕ) (x : ℝ) : deltaSeqDeriv n (-x) = -deltaSeqDeriv n x := by
  simp only [deltaSeqDeriv, deltaSeq, neg_sq]
  ring

/-- Eq. (C.22): `δ⁽¹⁾` is antisymmetric, `δ⁽¹⁾(x − a) = −δ⁽¹⁾(a − x)` (for the sequence). -/
theorem deltaSeqDeriv_antisymm (n : ℕ) (x a : ℝ) :
    deltaSeqDeriv n (x - a) = -deltaSeqDeriv n (a - x) := by
  rw [show a - x = -(x - a) by ring, deltaSeqDeriv_odd, neg_neg]

/-- Eq. (C.31): the Heaviside sequence `S_{n+1}(x) = ∫_{−∞}^x D_{n+1}(y) dy`. -/
def heavisideSeq (n : ℕ) (x : ℝ) : ℝ := ∫ y in Set.Iic x, deltaSeq n y

/-- Eq. (C.34): `d/dy ∫_y^b g(x) dx = −g(y)` for continuous `g` (the lower-limit form used for
`∫_y^∞ g dx`). -/
theorem integral_lower_limit_deriv (g : ℝ → ℝ) (hg : Continuous g) (b y : ℝ) :
    HasDerivAt (fun u => ∫ x in u..b, g x) (-g y) y :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-! ### Appendix G: power-law spectra -/

/-- Eq. (G.7): with `R(s) = ∫₀^∞ E(ω)cos(ωs) dω` (Eq. (G.2)), the variance is
`⟨u²⟩ = R(0) = ∫₀^∞ E(ω) dω`. -/
theorem variance_from_spectrum (E : ℝ → ℝ) :
    (fun s => ∫ ω in Set.Ioi (0 : ℝ), E ω * Real.cos (ω * s)) 0 = ∫ ω in Set.Ioi (0 : ℝ), E ω := by
  simp

/-- Eqs. (G.8)–(G.10): for the autocovariance `R(s) = ∑ₖ Eₖcos(ωₖs)`, `R′(s) = −∑ₖ ωₖEₖsin(ωₖs)`
and `−R″(s) = ∑ₖ ωₖ²Eₖcos(ωₖs)`: the autocovariance `R₁ = −R″` of the derivative `du/dt` has the
spectrum `E₁(ω) = ω²E(ω)` (the case `n = 1`; higher `n` follow by iteration). -/
theorem derivative_spectrum {ι : Type*} (S : Finset ι) (E ω : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ k ∈ S, E k * Real.cos (ω k * s))
        (∑ k ∈ S, -(E k * ω k * Real.sin (ω k * s))) s ∧
      HasDerivAt (fun s => ∑ k ∈ S, -(E k * ω k * Real.sin (ω k * s)))
        (-∑ k ∈ S, (ω k ^ 2 * E k) * Real.cos (ω k * s)) s := by
  constructor
  · refine HasDerivAt.sum fun k _ => ?_
    refine ((((hasDerivAt_id' s).const_mul (ω k)).cos).const_mul (E k)).congr_deriv ?_
    ring
  · have h : ∀ k ∈ S, HasDerivAt (fun s => -(E k * ω k * Real.sin (ω k * s)))
        (-((ω k ^ 2 * E k) * Real.cos (ω k * s))) s := by
      intro k _
      refine ((((hasDerivAt_id' s).const_mul (ω k)).sin).const_mul (E k * ω k)).neg.congr_deriv
        ?_
      ring
    have h' := HasDerivAt.sum h
    rw [Finset.sum_neg_distrib] at h'
    exact h'

/-- Exercise G.1, Eq. (G.25): if the power-law spectrum `E ≈ C₁ω^{−(1+q)}` (G.23) gives the
structure function `D ≈ C₂s^q` (G.24) with `C₂ = 2C₁Γ(1 − q)cos(πq/2)/q` (from
`∫₀^∞ (1 − cos x)x^{−1−q} dx = Γ(1 − q)cos(πq/2)/q`), then by the reflection formula
`C₁/C₂ = (1/π)Γ(1 + q)sin(πq/2)`. -/
theorem spectrum_structure_constants (q C1 C2 : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hC1 : C1 ≠ 0)
    (h : C2 = 2 * C1 * Real.Gamma (1 - q) * Real.cos (π * q / 2) / q) :
    C1 / C2 = 1 / π * (Real.Gamma (1 + q) * Real.sin (π * q / 2)) := by
  have hΓ := Real.Gamma_mul_Gamma_one_sub q
  have hs : Real.sin (π * q) = 2 * Real.sin (π * q / 2) * Real.cos (π * q / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hsin : 0 < Real.sin (π * q) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (π * q / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc2 : 0 < Real.cos (π * q / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG1 : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hadd : Real.Gamma (1 + q) = q * Real.Gamma q := by
    rw [add_comm, Real.Gamma_add_one hq0.ne']
  have hπ : π = Real.Gamma q * Real.Gamma (1 - q)
      * (2 * Real.sin (π * q / 2) * Real.cos (π * q / 2)) := by
    rw [hΓ, ← hs, div_mul_cancel₀ _ hsin.ne']
  rw [h, hadd]
  set s := Real.sin (π * q / 2)
  set c := Real.cos (π * q / 2)
  have hq := hq0.ne'
  have hs0 := hs2.ne'
  have hc0 := hc2.ne'
  have hG0 := hG.ne'
  have hG10 := hG1.ne'
  rw [hπ]
  field_ring

/-! ### Appendix H: the fine-grained PDF -/

/-- Eqs. (H.9)–(H.12) in weak form: against a test function `Q(V)` the fine-grained PDF
`f′ = δ(U(t) − V)` gives `∫ Q f′ dV = Q(U(t))`, and
`dQ(U)/dt = (∂Q/∂Vᵢ)(U)dUᵢ/dt = ∫ (∂Q/∂Vᵢ)f′ dUᵢ/dt dV`; integrating by parts in `V` this is
`∂f′/∂t = −∂[f′∂Uᵢ/∂t]/∂Vᵢ` (H.9). The same chain rule in `xⱼ` gives (H.10), and along a fluid
particle `Df′/Dt = −∂[f′DUᵢ/Dt]/∂Vᵢ` (H.11)–(H.12). -/
theorem fine_grained_chain (Q : Vec → ℝ) (Q' : Vec →L[ℝ] ℝ) (U : ℝ → Vec) (U' : Vec) (t : ℝ)
    (hQ : HasFDerivAt Q Q' (U t)) (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s => Q (U s)) (∑ i, Q' (Cartesian.basis i) * U' i) t := by
  have h := hQ.comp_hasDerivAt t hU
  refine h.congr_deriv ?_
  conv_lhs => rw [Cartesian.vec_expansion U']
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

/-! ### Appendix I: characteristic functions -/

/-- Eqs. (I.3)–(I.4): the PDF as the Fourier transform of the characteristic function,
`f(V) = (1/2π)∫ Ψ(s)e^{−iVs} ds`, i.e. `Ψ = F⁻¹{f}`. -/
def pdfFromCharFun (Ψ : ℝ → ℂ) (V : ℝ) : ℂ :=
  1 / (2 * π) * ∫ s, Ψ s * Complex.exp (-(Complex.I * V * s))

/-- Eq. (I.14): the fine-grained characteristic function `Ψ′(s) ≡ e^{isU}`. -/
def fineCharFun (U s : ℝ) : ℂ := Complex.exp (Complex.I * s * U)

/-- Eq. (I.6): for a distribution with weights `pₙ` at the values `uₙ`, the characteristic
function `Ψ(s) = ∑ pₙe^{iuₙs}` has derivatives `Ψ⁽ᵏ⁾(s) = ⟨(iU)ᵏe^{iUs}⟩`: differentiating
`∑ pₙ(iuₙ)ᵏe^{iuₙs}` gives `∑ pₙ(iuₙ)^{k+1}e^{iuₙs}`. -/
theorem charfun_deriv_step {ι : Type*} (S : Finset ι) (p u : ι → ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ n ∈ S, (p n : ℂ) * (Complex.I * u n) ^ k
        * Complex.exp (Complex.I * u n * s))
      (∑ n ∈ S, (p n : ℂ) * (Complex.I * u n) ^ (k + 1) * Complex.exp (Complex.I * u n * s)) s := by
  refine HasDerivAt.sum fun n _ => ?_
  have h := (Prob.hasDerivAt_mode (Complex.I * u n) s).const_mul
    ((p n : ℂ) * (Complex.I * u n) ^ k)
  refine h.congr_deriv ?_
  ring

/-- Eq. (I.7): the moments follow from the derivatives at the origin,
`⟨Uᵏ⟩ = (−i)ᵏΨ⁽ᵏ⁾(0)`. -/
theorem moment_from_charfun {ι : Type*} (S : Finset ι) (p u : ι → ℝ) (k : ℕ) :
    ((∑ n ∈ S, p n * u n ^ k : ℝ) : ℂ)
      = (-Complex.I) ^ k * ∑ n ∈ S, (p n : ℂ) * (Complex.I * u n) ^ k
          * Complex.exp (Complex.I * u n * (0 : ℝ)) := by
  have hI : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow, show (-Complex.I) ^ k * ((p n : ℂ) * (Complex.I ^ k * (u n : ℂ) ^ k))
      = (p n : ℂ) * (-Complex.I * Complex.I) ^ k * (u n : ℂ) ^ k by ring, hI, one_pow, mul_one]

/-- Eq. (I.17) (one derivative): integrating by parts,
`∫ e^{isV}g′(V) dV = −is∫ e^{isV}g(V) dV` (for `g` with the integrals converging), i.e.
`F⁻¹{dg/dV} = −isF⁻¹{g}`. -/
theorem charfun_derivative (g g' : ℝ → ℂ) (s : ℝ) (hg : ∀ V, HasDerivAt g (g' V) V)
    (h1 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * g' V)
    (h2 : Integrable fun V : ℝ => Complex.I * s * Complex.exp (Complex.I * s * V) * g V)
    (h3 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * g V) :
    ∫ V : ℝ, Complex.exp (Complex.I * s * V) * g' V
      = -(Complex.I * s) * ∫ V : ℝ, Complex.exp (Complex.I * s * V) * g V := by
  have hu : ∀ V : ℝ, HasDerivAt (fun V : ℝ => Complex.exp (Complex.I * s * V))
      (Complex.I * s * Complex.exp (Complex.I * s * V)) V := fun V => Prob.hasDerivAt_mode _ V
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable hu hg h1 h2 h3, neg_mul,
    ← integral_mul_left]
  congr 1
  congr 1
  funext V
  ring

/-- Eq. (I.17): applying the previous identity twice, `F⁻¹{d²f/dV²} = −s²Ψ(s)`. -/
theorem charfun_second_derivative (g g' g'' : ℝ → ℂ) (s : ℝ) (hg : ∀ V, HasDerivAt g (g' V) V)
    (hg' : ∀ V, HasDerivAt g' (g'' V) V)
    (h1 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * g'' V)
    (h2 : Integrable fun V : ℝ => Complex.I * s * Complex.exp (Complex.I * s * V) * g' V)
    (h3 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * g' V)
    (h4 : Integrable fun V : ℝ => Complex.I * s * Complex.exp (Complex.I * s * V) * g V)
    (h5 : Integrable fun V : ℝ => Complex.exp (Complex.I * s * V) * g V) :
    ∫ V : ℝ, Complex.exp (Complex.I * s * V) * g'' V
      = -(s : ℂ) ^ 2 * ∫ V : ℝ, Complex.exp (Complex.I * s * V) * g V := by
  rw [charfun_derivative g' g'' s hg' h1 h2 h3, charfun_derivative g g' s hg h3 h4 h5]
  linear_combination ((s : ℂ) ^ 2 * ∫ V : ℝ, Complex.exp (Complex.I * s * V) * g V)
    * Complex.I_mul_I

end PopeTF.Appendix
