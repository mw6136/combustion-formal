import PopeTF.Ch10.ViscosityModels

/-!
# Pope's published corrections, checked (Pope, Exercises 5.22 and 7.6)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Pope's list of corrections (last updated November 19, 2017) covers all printings. The text used
for this formalization is the 10th printing (2013), which already contains every listed
correction to the text and equations except three: the two that apply to the 9th (2012)
printing, Exercise 5.22 and Exercise 7.6, stated here in corrected form, and the one to
Eq. (13.143), whose numerator should be `18Cν_r` (stated in corrected form as
`PopeTF.Ch13.pao_width_viscosity`). The statements here show why the printed versions needed
correcting. Equations elsewhere in the formalization follow the corrected forms (for example
Eqs. (5.257) (`PopeTF.Ch05.axiWake_similarity`), (6.97), (6.258), (10.75), (11.133),
(12.121)–(12.122), (12.288), (12.338)–(12.339), (12.341)). Some corrections to the bibliography
and the author index are not applied either: the reference is still printed as Reynolds, O.
(1894), "... viscous flows ...", 123–161 instead of (1895), "... viscous fluids ...", 123–164,
and the author index lists Gardiner at p. 715 instead of 713, and Launder at pp. 425, 426 and 428
instead of 425–428. More generally, the author index of the 10th printing gives most Chapter 13
pages 1 too high and the appendix pages 2 too high, the opposite of the list's correction for the
2000 printing.

Further apparent errors are not on Pope's list:

* Eq. (3.33): for `Q = a + bU`, `sdev(Q) = |b| sdev(U)` (`PopeTF.Ch03.Expectation.sdev_affine`
  in `PopeTF/Ch03/Moments.lean`), not the printed `b sdev(U)`, which fails for `b < 0`.
* Eq. (6.103): `Ê = ½⟨û*·û⟩`, as in the definition (6.158); the printed form omits the `½`
  (`PopeTF.Ch06.modeEnergy` in `PopeTF/Ch06/Fourier.lean` has it).
* Eq. (6.199): the leading term is `(2/3)πκ⁴Φ⁽²⁾ᵢᵢₖₖ` (`PopeTF.Ch06.low_wavenumber_spectrum` in
  `PopeTF/Ch06/Shells.lean`), not the printed `(4/3)πκ⁴Φ⁽²⁾ᵢⱼₖₖ`, which has a stray index and
  is twice too large.
* Eq. (7.206): the printed Fourier modes are orthogonal on `[0, 𝓛]` but not normalized as
  (7.204) requires; with a factor `√2` on every mode with `n ≥ 2` they are orthonormal
  (`PopeTF.Ch07.fourierMode_orthonormal` in `PopeTF/Ch07/WallFlows.lean`).
* Eq. (10.30): with the profile (10.28) and the definition `f(½) = 2/5`, the root is
  `0.82 < ξ* < 0.823` (`PopeTF.Ch10.mixing_layer_xi_star` in
  `PopeTF/Ch10/ViscosityModels.lean`), not `0.8450`.
* Eq. (10.66): with the standard constants (10.54), `4.80 < β < 4.83`
  (`PopeTF.Ch10.beta_standard` in `PopeTF/Ch10/ViscosityModels.lean`), not `4.27`; the value
  `β ≈ 4.82` is the one consistent with `(P/ε)* = Cμβ² ≈ 2.1`, Eq. (10.62).
* Eq. (10.75): the printed `L ≡ k^{−3/2}/ε` is a misprint for the book's definition
  `L ≡ k^{3/2}/ε` (p. 200, Table 10.2); only then does `L = Cμ^{−3/4}κy` follow from Eq. (10.71)
  (`PopeTF.Ch10.log_layer_relations` in `PopeTF/Ch10/ViscosityModels.lean`). Pope's list
  corrects only the exponent of `Cμ` here.
* Eq. (11.211): the coefficient is `C_L²κ²/C_μ^{3/2}` (`PopeTF.Ch11.elliptic_relaxation_loglaw`
  in `PopeTF/Ch11/Complete.lean`), not the printed `C_L²κ²/C_μ³`; with `C_L = 0.2`, `κ = 0.41`,
  `C_μ = 0.09` and Durbin's `p = q = 0` the printed form would give `R⁽ᵉ⁾ ≈ −0.06R̄` instead of
  `≈ 2.0R̄`.
* Eq. (13.81): the printed first line ends in `Δ^{−3/4}`, a misprint for `Δ^{−4/3}`;
  `PopeTF.Ch13.strain_cauchy_exponential` in `PopeTF/Ch13/Analysis.lean` states the corrected
  form.
* Eq. (13.183): `ν_r/ν = (C_SΔ/δ_ν)²` (`PopeTF.Ch13.smagorinsky_near_wall` in
  `PopeTF/Ch13/Analysis.lean`); the printed `C_SΔ/δ_ν` lacks the square.
* Table D.1, last row: the Fourier transform of `(b² + t²)^{−(ν+½)}` is
  `[1/(√π Γ(ν + ½))](|ω|/(2b))^ν K_ν(b|ω|)` (not formalized); the printed row has a coefficient
  `2π` times too large and the argument of `K_ν` inverted.
* Eq. (F.15): the inner exponent is printed `2πinj`; it must be `2πinj/N`, and the corrected
  aliasing formula is `PopeTF.Appendix.dft_aliasing` in `PopeTF/Appendix/CompleteD.lean`.
* Eq. (G.20): for `ν > 1` the coefficient of `(½αs)²` is `2/(ν − 1)`, not the printed `2(ν − 1)`;
  for `ν = 3/2`, `D(s)/(½αs)² → 4` (`PopeTF.Appendix.structure_function_three_halves` in
  `PopeTF/Appendix/Spectra.lean`).

See also the corrigendum in the README.

## Main results

* `jet_temperature_excess` — Exercise 5.22, with Pope's correction to the 9th printing: the
  maximum temperature excess of a round jet is `¼Ma²(γ − 1)`, not `Ma²/(4(γ − 1))` as printed.
* `channel_production_max` — Exercise 7.6, Eqs. (7.69)–(7.71): at a given `y`, regarded as a
  function of `S`, the production `P = (τ/ρ)S − νS²` is largest where the viscous and Reynolds
  stresses are equal, and its largest value satisfies `νP̌/u_τ⁴ = ¼(τ/τ_w)² ≤ ¼`.
* `channel_peak_production` — Exercise 7.6 as corrected by Pope (9th printing): the peak of
  `P(y)` over `y` is only close to that point; the Reynolds stress there differs from the
  viscous stress by `(τ/ρ − νS) − νS = (τ_w/(ρδ))S/S′` (negative in channel flow, where `S > 0`
  and `S′ < 0`), which vanishes only at high Reynolds number.
-/

noncomputable section

namespace PopeTF.Corrigendum

/-- Exercise 5.22, with Pope's correction to the 9th printing. The dissipative-heating estimate
`(T₀ − T∞)/T∞ ≈ (U_J U₀ − U₀²)/(c_p T∞)` is largest at `U₀ = U_J/2`, where `U_J U₀ − U₀² = U_J²/4`;
for an ideal gas (`c_p = γR/(γ − 1)`, sound speed `a² = γRT∞`, Mach number `Ma = U_J/a`) the
maximum excess is `¼Ma²(γ − 1)`, not `Ma²/(4(γ − 1))` as printed. -/
theorem jet_temperature_excess (UJ U0 R γ Tinf : ℝ) (hR : 0 < R) (hγ : 1 < γ) (hT : 0 < Tinf) :
    UJ * U0 - U0 ^ 2 ≤ UJ ^ 2 / 4 ∧
      (UJ * (UJ / 2) - (UJ / 2) ^ 2) / (γ * R / (γ - 1) * Tinf)
        = 1 / 4 * (UJ ^ 2 / (γ * R * Tinf)) * (γ - 1) := by
  constructor
  · nlinarith [sq_nonneg (U0 - UJ / 2)]
  · have h1 : γ - 1 ≠ 0 := by
      have : 0 < γ - 1 := by linarith
      exact this.ne'
    have h2 : γ ≠ 0 := by
      have : 0 < γ := by linarith
      exact this.ne'
    have h3 : R ≠ 0 := hR.ne'
    have h4 : Tinf ≠ 0 := hT.ne'
    field_ring

/-- Exercise 7.6, Eqs. (7.69)–(7.71). In fully developed channel flow the total shear stress is
`τ(y) = τ_w(1 − y/δ)`, so `−⟨uv⟩ = τ/ρ − νS` (7.69) and `P = −⟨uv⟩S = (τ/ρ)S − νS²` (7.70).
At a given `y`, regarded as a function of `S`, `P` is largest when `νS = τ/(2ρ)`, where the
viscous stress `ρνS` equals the Reynolds stress `−ρ⟨uv⟩ = τ − ρνS`; the largest value satisfies
`νP̌/u_τ⁴ = ¼(τ/τ_w)² ≤ ¼` with `u_τ² = τ_w/ρ` (7.71). -/
theorem channel_production_max (τ τw ρ ν S : ℝ) (hρ : 0 < ρ) (hν : 0 < ν) (hτ : 0 ≤ τ)
    (hτw : τ ≤ τw) (hw : 0 < τw) :
    τ / ρ * S - ν * S ^ 2 ≤ τ ^ 2 / (4 * ρ ^ 2 * ν) ∧
      τ / ρ * (τ / (2 * ρ * ν)) - ν * (τ / (2 * ρ * ν)) ^ 2 = τ ^ 2 / (4 * ρ ^ 2 * ν) ∧
      ν * (τ / (2 * ρ * ν)) = τ / ρ - ν * (τ / (2 * ρ * ν)) ∧
      ν * (τ ^ 2 / (4 * ρ ^ 2 * ν)) / (τw / ρ) ^ 2 = 1 / 4 * (τ / τw) ^ 2 ∧
      1 / 4 * (τ / τw) ^ 2 ≤ 1 / 4 := by
  have hρ' := hρ.ne'
  have hν' := hν.ne'
  have hw' := hw.ne'
  have key : τ ^ 2 / (4 * ρ ^ 2 * ν) - (τ / ρ * S - ν * S ^ 2)
      = ν * (S - τ / (2 * ρ * ν)) ^ 2 := by
    field_ring
  refine ⟨?_, by field_ring, by field_ring, by field_ring, ?_⟩
  · nlinarith [mul_nonneg hν.le (sq_nonneg (S - τ / (2 * ρ * ν)))]
  · have h0 : 0 ≤ τ / τw := div_nonneg hτ hw.le
    have h1 : τ / τw ≤ 1 := (div_le_one hw).mpr hτw
    nlinarith

/-- Exercise 7.6 as corrected by Pope (9th printing): the peak of `P(y) = (τ(y)/ρ)S(y) − νS(y)²`
over `y` is only *close to* the point where the viscous and Reynolds stresses are equal. If
`dP/dy = 0` at `y` (with `τ = τ_w(1 − y/δ)` and `S′ ≠ 0`), the Reynolds stress there differs
from the viscous stress by `(τ/ρ − νS) − νS = (τ_w/(ρδ))S/S′` (negative in channel flow, where
`S > 0` and `S′ < 0`), which vanishes only in the limit `δ → ∞`, i.e. at high Reynolds number. -/
theorem channel_peak_production (τw ρ δ ν y S' : ℝ) (S : ℝ → ℝ) (hS : HasDerivAt S S' y)
    (hS' : S' ≠ 0)
    (hpeak : HasDerivAt (fun y => τw * (1 - y / δ) / ρ * S y - ν * S y ^ 2) 0 y) :
    (τw * (1 - y / δ) / ρ - ν * S y) - ν * S y = τw / (ρ * δ) * S y / S' := by
  have h1 := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).div_const δ)).const_mul
    τw).div_const ρ
  have h2 := (h1.mul hS).sub ((hS.pow 2).const_mul ν)
  have huniq := h2.unique hpeak
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at huniq
  rw [eq_div_iff hS']
  linear_combination huniq

end PopeTF.Corrigendum
