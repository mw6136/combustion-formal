import PopeTF.Ch06.Fourier
import PopeTF.Appendix.CompleteG

/-!
# The remaining results on the scales of turbulent motion (Pope, Chapter 6)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The results of Chapter 6 not formalized in the other files of the chapter: the correlation of
the Fourier coefficients of a statistically homogeneous field in a periodic box (in one
dimension), and the ratio of the structure-function constant to the spectrum constant (via
Appendix G).

## Main results

* `box_correlation_coefficients` — in one dimension, `⟨û(κ′)û(κ)⟩ = F_κ{R}δ_{κ,−κ′}` for a
  statistically homogeneous field in a periodic interval, Exercise 6.18, Eq. (6.165).
* `structure_spectrum_constants` — `C₂ ≈ 4C₁` (`3.8 < C₂/C₁ < 4.4`) and, with `C = 1.5`,
  `C₂ ≈ 2.0` (`1.88 < C₂ < 2.14`), Eq. (6.245).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory

/-- Exercise 6.18, Eq. (6.165), in one dimension (each Cartesian direction of the periodic box
contributes in the same way): for a statistically homogeneous field in the periodic interval
`[0, L)`, `⟨u(x′)u(x)⟩ = R(x − x′)` with `R` `L`-periodic, and the Fourier coefficients
`û(κ) = (1/L)∫₀ᴸ u(x)e^{−iκx} dx` (`κ = 2πn/L`) satisfy
`⟨û(κ′)û(κ)⟩ = (1/L²)∫₀ᴸ∫₀ᴸ R(x − x′)e^{−i(κ′x′ + κx)} dx dx′ = F_κ{R}δ_{κ,−κ′}`: substituting
`x = x′ + r`, the inner integral is `e^{−i(κ+κ′)x′}∫₀ᴸ R(r)e^{−iκr} dr` by periodicity, and the
outer integral of `e^{−i(κ+κ′)x′}` is `Lδ_{κ,−κ′}` (Eq. (E.22)). -/
theorem box_correlation_coefficients (L : ℝ) (hL : 0 < L) (R : ℝ → ℂ)
    (hR : Function.Periodic R L) (n m : ℤ) :
    1 / (L : ℂ) ^ 2 * ∫ x' in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L,
        R (x - x') * Complex.exp (-(2 * π * Complex.I * m / L * x'))
          * Complex.exp (-(2 * π * Complex.I * n / L * x))
      = (1 / (L : ℂ) * ∫ r in (0 : ℝ)..L, R r * Complex.exp (-(2 * π * Complex.I * n / L * r)))
        * if -m = n then 1 else 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  -- the integrand of the transform of `R` is periodic
  have hg : Function.Periodic
      (fun r : ℝ => R r * Complex.exp (-(2 * π * Complex.I * n / L * r))) L := by
    intro r
    show R (r + L) * Complex.exp (-(2 * π * Complex.I * n / L * ((r + L : ℝ) : ℂ)))
      = R r * Complex.exp (-(2 * π * Complex.I * n / L * (r : ℂ)))
    have e1 : -(2 * π * Complex.I * n / L * (L : ℂ)) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      field_ring
    rw [hR r, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add, e1,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have inner : ∀ x' : ℝ, (∫ x in (0 : ℝ)..L,
      R (x - x') * Complex.exp (-(2 * π * Complex.I * m / L * x'))
        * Complex.exp (-(2 * π * Complex.I * n / L * x)))
      = Complex.exp (2 * π * Complex.I * ((-m - n : ℤ) : ℂ) / L * x')
        * ∫ r in (0 : ℝ)..L, R r * Complex.exp (-(2 * π * Complex.I * n / L * r)) := by
    intro x'
    have hsplit : ∀ x : ℝ, R (x - x') * Complex.exp (-(2 * π * Complex.I * m / L * x'))
          * Complex.exp (-(2 * π * Complex.I * n / L * x))
        = Complex.exp (2 * π * Complex.I * ((-m - n : ℤ) : ℂ) / L * x')
          * (R (x - x') * Complex.exp (-(2 * π * Complex.I * n / L * ((x - x' : ℝ) : ℂ)))) := by
      intro x
      have e : Complex.exp (2 * π * Complex.I * ((-m - n : ℤ) : ℂ) / L * x')
            * Complex.exp (-(2 * π * Complex.I * n / L * ((x - x' : ℝ) : ℂ)))
          = Complex.exp (-(2 * π * Complex.I * m / L * x'))
            * Complex.exp (-(2 * π * Complex.I * n / L * x)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (-R (x - x')) * e
    have hs : ∫ x in (0 : ℝ)..L,
          R (x - x') * Complex.exp (-(2 * π * Complex.I * n / L * ((x - x' : ℝ) : ℂ)))
        = ∫ r in (0 - x')..(L - x'), R r * Complex.exp (-(2 * π * Complex.I * n / L * r)) :=
      intervalIntegral.integral_comp_sub_right
        (fun r : ℝ => R r * Complex.exp (-(2 * π * Complex.I * n / L * r))) x'
    have hp : ∫ r in (0 - x')..(L - x'), R r * Complex.exp (-(2 * π * Complex.I * n / L * r))
        = ∫ r in (0 : ℝ)..L, R r * Complex.exp (-(2 * π * Complex.I * n / L * r)) := by
      have h := hg.intervalIntegral_add_eq (0 - x') 0
      rw [show (0 : ℝ) - x' + L = L - x' by ring, zero_add] at h
      exact h
    simp only [hsplit]
    rw [intervalIntegral.integral_const_mul, hs, hp]
  simp only [inner]
  rw [intervalIntegral.integral_mul_const, ← Appendix.fourier_mode_average L hL (-m) n]
  ring

/-- Eq. (6.245): with the relation (G.25) at `q = 2/3` between the one-dimensional spectrum
constant `C₁` (Eq. (6.240)) and the structure-function constant `C₂` (Eq. (6.244)),
`C₁/C₂ = (1/π)Γ(5/3)sin(π/3) ≈ 1/4` (Eq. (G.26)), so `C₂ ≈ 4C₁` (`3.8 < C₂/C₁ < 4.4`); and with
`C₁ = (18/55)C` (Eq. (6.242)) and `C = 1.5`, `C₂ ≈ 2.0` (`1.88 < C₂ < 2.14`). -/
theorem structure_spectrum_constants (C C1 C2 : ℝ) (hC : C = 1.5) (h1 : C1 = 18 / 55 * C)
    (hG : C1 / C2 = 1 / π * (Real.Gamma (1 + 2 / 3) * Real.sin (π * (2 / 3) / 2))) :
    3.8 < C2 / C1 ∧ C2 / C1 < 4.4 ∧ 1.88 < C2 ∧ C2 < 2.14 := by
  obtain ⟨hb1, hb2⟩ := Appendix.spectrum_structure_ratio_two_thirds
  rw [← hG] at hb1 hb2
  subst hC
  subst h1
  have hc : (0 : ℝ) < 18 / 55 * 1.5 := by norm_num
  have hC2 : 0 < C2 := by
    rcases lt_trichotomy C2 0 with h | h | h
    · have := div_neg_of_pos_of_neg hc h
      linarith
    · rw [h, div_zero] at hb1
      norm_num at hb1
    · exact h
  rw [lt_div_iff₀ hC2] at hb1
  rw [div_lt_iff₀ hC2] at hb2
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [lt_div_iff₀ hc]
    linarith
  · rw [div_lt_iff₀ hc]
    linarith

end PopeTF.Ch06
