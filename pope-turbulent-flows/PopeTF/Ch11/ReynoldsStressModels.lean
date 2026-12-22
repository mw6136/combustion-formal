import PopeTF.Ch07.WallFlows

/-!
# Reynolds-stress and related models (Pope, Chapter 11)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The consequences of the Reynolds-stress closures of Chapter 11: return to isotropy and Rotta's
model, the invariants of the anisotropy tensor and Lumley's `F`, rapid-distortion theory for
Fourier modes and for isotropic turbulence, algebraic stress models, and models for transport,
near-wall effects and elliptic relaxation.

## Main results

* `anisotropy_evolution`, `rotta_return` — `dbᵢⱼ/dt = Rᵢⱼ/(2k) + (ε/k)bᵢⱼ`, and Rotta's model
  gives `dbᵢⱼ/dt = −(C_R − 1)(ε/k)bᵢⱼ`, Eqs. (11.21)–(11.25).
* `anisotropy_evolution_exact`, `anisotropy_evolution_proportional`,
  `rotta_return_proportional` — the exact equation for `bᵢⱼ` with a general dissipation tensor,
  and, for `εᵢⱼ = (ε/k)⟨uᵢuⱼ⟩`, `dbᵢⱼ/dt = Rᵢⱼ/(2k)`, in which Rotta's model gives
  `dbᵢⱼ/dt = −C_R(ε/k)bᵢⱼ`, Exercise 11.3, Eqs. (11.26)–(11.27).
* `invariants_principal`, `invariants_axisymmetric`, `invariant_fourth` — the invariants `η`,
  `ξ` and the principal invariants of the anisotropy in principal axes, Eqs. (11.28)–(11.33),
  (11.58)–(11.61).
* `lumley_F`, `lumley_F_principal`, `two_component_curve` —
  `F = det(δᵢⱼ + 3bᵢⱼ) = 1 − (9/2)bᵢᵢ² + 9bᵢᵢ³ = 1 − 27η² + 54ξ³`, Eqs. (11.34)–(11.36).
* `return_invariants` — under Rotta's model `dη/dt = −cη` and `dξ/dt = −cξ`,
  Eqs. (11.37)–(11.39).
* `model_traceless` — the general model `Rᵢⱼ/ε = f⁽¹⁾bᵢⱼ + f⁽²⁾(bᵢₖbₖⱼ − ⅓bₖₗbₗₖδᵢⱼ)` is
  traceless, Eqs. (11.46)–(11.51).
* `invariant_rates` — for `dbᵢⱼ/dt ∝ αbᵢⱼ + β(bᵢₖbₖⱼ − ⅓bₖₖ²δᵢⱼ)`, `η dη/dt ∝ αη² + βξ³` and
  `ξ² dξ/dt ∝ αξ³ + βη⁴`, Eqs. (11.62)–(11.64).
* `phase_convected`, `rdt_continuity` — the wavevector of a mode convected by a uniform mean
  gradient, and the preservation of `κ̂ · û = 0`, Eqs. (11.77)–(11.83).
* `wavenumber_exponential`, `wavenumber_shear` — the wavenumber under irrotational straining and
  in homogeneous shear, Eqs. (11.117), (11.122), (11.124).
* `Miso`, `isotropic_M_coefficients` — the isotropic form of `Mᵢⱼₖₗ`, with `α = 4/15` and
  `β = γ = −1/15`, Exercise 11.18, Eqs. (11.109)–(11.111).
* `rapidPS`, `rapid_isotropic`, `production_isotropic` — for isotropic turbulence
  `R⁽ʳ⁾ᵢⱼ = (4/5)kS̄ᵢⱼ = −(3/5)Pᵢⱼ`, Eqs. (11.112)–(11.116).
* `lrr_equilibrium` — the LRR-IP model under weak equilibrium gives
  `⟨uᵢuⱼ⟩/k = ⅔δᵢⱼ + Θ(Pᵢⱼ − ⅔Pδᵢⱼ)/P`, Eqs. (11.128)–(11.132).
* `asm_shear_b12` — in homogeneous shear `b₁₂ = −(Θ(1 − Θ)/6)^{1/2}`, Eqs. (11.133)–(11.134).
* `asm_cmu`, `asm_cmu_theta` — the coefficient `Cμ = 4b₁₂²/(P/ε)` of the algebraic stress model,
  Exercise 11.31, Eqs. (11.219)–(11.222).
* `pressure_transport_model` — Lumley's model makes the pressure transport of `k` equal to
  `−2/5` of the turbulent convection, Eqs. (11.142)–(11.145).
* `fmu_limit` — the damping function `fμ` tends to `1` at high Reynolds number, Eq. (11.156).
* `wall_dissipation_numerator`, `wall_dissipation_ratio` — the Launder–Reynolds wall
  dissipation model has trace `2ε`, Eqs. (11.165)–(11.169).
* `elliptic_kernel` — the kernel `e^{−r/L}/r` of the elliptic-relaxation operator,
  Eq. (11.208).
* `weak_equilibrium` — weak equilibrium gives `D⟨uᵢuⱼ⟩/Dt = (⟨uᵢuⱼ⟩/k)(P − ε)`,
  Eqs. (11.214)–(11.216).

## Implementation notes

Models are explicit hypotheses; the theorems derive their consequences. In principal axes the
anisotropy is `b = diag(λ₁, λ₂, −λ₁ − λ₂)`, with `λ₁`, `λ₂` written `l1`, `l2`.
-/

noncomputable section

namespace PopeTF.Ch11

open Real

/-! ### Return to isotropy -/

/-- Eqs. (11.21)–(11.23): in homogeneous turbulence without mean velocity gradients and with
isotropic dissipation, `d⟨uᵢuⱼ⟩/dt = Rᵢⱼ − ⅔εδᵢⱼ` and `dk/dt = −ε`; then the anisotropy
`bᵢⱼ = ⟨uᵢuⱼ⟩/(2k) − δᵢⱼ/3` evolves by `dbᵢⱼ/dt = Rᵢⱼ/(2k) + (ε/k)bᵢⱼ` (here `r = ⟨uᵢuⱼ⟩`,
`q = k`, `d = δᵢⱼ`). -/
theorem anisotropy_evolution (r q : ℝ → ℝ) (Rij ε d t : ℝ) (hq : 0 < q t)
    (hr : HasDerivAt r (Rij - 2 / 3 * ε * d) t) (hk : HasDerivAt q (-ε) t) :
    HasDerivAt (fun t => r t / (2 * q t) - d / 3)
      (Rij / (2 * q t) + ε / q t * (r t / (2 * q t) - d / 3)) t := by
  have hq0 := hq.ne'
  have h := (hr.div (hk.const_mul 2) (mul_ne_zero two_ne_zero hq0)).sub_const (d / 3)
  refine h.congr_deriv ?_
  field_ring

/-- Eqs. (11.24)–(11.25): Rotta's model `Rᵢⱼ = −2C_Rεbᵢⱼ` turns Eq. (11.23) into
`dbᵢⱼ/dt = −(C_R − 1)(ε/k)bᵢⱼ`. -/
theorem rotta_return (CR ε q b : ℝ) (hq : q ≠ 0) :
    -2 * CR * ε * b / (2 * q) + ε / q * b = -(CR - 1) * (ε / q) * b := by
  field_ring

/-- Exercise 11.3, Eq. (11.26): in decaying homogeneous turbulence with a general dissipation
tensor, `d⟨uᵢuⱼ⟩/dt = Rᵢⱼ − εᵢⱼ` and `dk/dt = −ε` give the exact equation
`dbᵢⱼ/dt = (ε/k)(bᵢⱼ + Rᵢⱼ/(2ε) + ⅓δᵢⱼ − εᵢⱼ/(2ε))` (here `r = ⟨uᵢuⱼ⟩`, `q = k`, `d = δᵢⱼ`,
`εij = εᵢⱼ`); `anisotropy_evolution` is the isotropic case `εᵢⱼ = ⅔εδᵢⱼ`. -/
theorem anisotropy_evolution_exact (r q : ℝ → ℝ) (Rij εij ε d t : ℝ) (hq : 0 < q t)
    (hε : ε ≠ 0) (hr : HasDerivAt r (Rij - εij) t) (hk : HasDerivAt q (-ε) t) :
    HasDerivAt (fun t => r t / (2 * q t) - d / 3)
      (ε / q t * (r t / (2 * q t) - d / 3 + Rij / (2 * ε) + 1 / 3 * d - εij / (2 * ε))) t := by
  have hq0 := hq.ne'
  have h := (hr.div (hk.const_mul 2) (mul_ne_zero two_ne_zero hq0)).sub_const (d / 3)
  refine h.congr_deriv ?_
  field_ring

/-- Exercise 11.3, Eq. (11.27): if instead the dissipation is proportional to the stresses,
`εᵢⱼ = (ε/k)⟨uᵢuⱼ⟩`, the anisotropy evolves by `dbᵢⱼ/dt = Rᵢⱼ/(2k)` (here `r = ⟨uᵢuⱼ⟩`,
`q = k`, `d = δᵢⱼ`). -/
theorem anisotropy_evolution_proportional (r q : ℝ → ℝ) (Rij ε d t : ℝ) (hq : 0 < q t)
    (hr : HasDerivAt r (Rij - ε / q t * r t) t) (hk : HasDerivAt q (-ε) t) :
    HasDerivAt (fun t => r t / (2 * q t) - d / 3) (Rij / (2 * q t)) t := by
  have hq0 := hq.ne'
  have h := (hr.div (hk.const_mul 2) (mul_ne_zero two_ne_zero hq0)).sub_const (d / 3)
  refine h.congr_deriv ?_
  field_ring

/-- Exercise 11.3, Eqs. (11.24), (11.25) and (11.27): Rotta's model `Rᵢⱼ = −2C_Rεbᵢⱼ` turns
Eq. (11.27) into `dbᵢⱼ/dt = −C_R(ε/k)bᵢⱼ`, Eq. (11.25) with `C_R` in place of `C_R − 1`. -/
theorem rotta_return_proportional (CR ε q b : ℝ) (hq : q ≠ 0) :
    -2 * CR * ε * b / (2 * q) = -CR * (ε / q) * b := by
  field_ring

/-! ### Invariants of the anisotropy tensor -/

/-- Eqs. (11.28)–(11.32), (11.58)–(11.60): in principal axes `b = diag(λ₁, λ₂, −λ₁ − λ₂)`,
`6η² = bᵢᵢ²` and `6ξ³ = bᵢᵢ³` give `η² = (λ₁² + λ₁λ₂ + λ₂²)/3` and
`ξ³ = −½λ₁λ₂(λ₁ + λ₂)`; the principal invariants are `I_b = 0`, `II_b = −½bᵢᵢ² = −3η²`,
`III_b = ⅓bᵢᵢ³ = 2ξ³`. -/
theorem invariants_principal (l1 l2 : ℝ) :
    (l1 ^ 2 + l2 ^ 2 + (-l1 - l2) ^ 2) / 6 = (l1 ^ 2 + l1 * l2 + l2 ^ 2) / 3 ∧
      (l1 ^ 3 + l2 ^ 3 + (-l1 - l2) ^ 3) / 6 = -(1 / 2) * l1 * l2 * (l1 + l2) ∧
      l1 + l2 + (-l1 - l2) = 0 ∧
      l1 * l2 + l2 * (-l1 - l2) + (-l1 - l2) * l1
        = -(1 / 2) * (l1 ^ 2 + l2 ^ 2 + (-l1 - l2) ^ 2) ∧
      l1 * l2 * (-l1 - l2) = 1 / 3 * (l1 ^ 3 + l2 ^ 3 + (-l1 - l2) ^ 3) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Eq. (11.33): for axisymmetric anisotropy (`λ₁ = λ₂`), `η² = λ₁²` and `ξ³ = −λ₁³`. -/
theorem invariants_axisymmetric (l1 : ℝ) :
    (l1 ^ 2 + l1 * l1 + l1 ^ 2) / 3 = l1 ^ 2 ∧ -(1 / 2) * l1 * l1 * (l1 + l1) = -l1 ^ 3 := by
  refine ⟨by ring, by ring⟩

/-- Eq. (11.61): for a traceless (principal-axes) anisotropy, `bᵢᵢ⁴ = ½(bᵢᵢ²)² = 18η⁴`. -/
theorem invariant_fourth (l1 l2 : ℝ) :
    l1 ^ 4 + l2 ^ 4 + (-l1 - l2) ^ 4 = 1 / 2 * (l1 ^ 2 + l2 ^ 2 + (-l1 - l2) ^ 2) ^ 2 ∧
      1 / 2 * (l1 ^ 2 + l2 ^ 2 + (-l1 - l2) ^ 2) ^ 2
        = 18 * ((l1 ^ 2 + l1 * l2 + l2 ^ 2) / 3) ^ 2 := by
  refine ⟨by ring, by ring⟩

/-- Eqs. (11.34)–(11.35): Lumley's `F`, the determinant of the normalized Reynolds-stress
tensor `⟨uᵢuⱼ⟩/(⅓⟨uₖuₖ⟩) = δᵢⱼ + 3bᵢⱼ`, is `1 − (9/2)bᵢᵢ² + 9bᵢᵢ³` for every traceless `b`
(Cayley–Hamilton). -/
theorem lumley_F (b : Ten) (hb : tr b = 0) :
    Matrix.det (fun i j => kd i j + 3 * b i j : Ten)
      = 1 - 9 / 2 * tr (b * b) + 9 * tr (b * b * b) := by
  rw [Matrix.det_fin_three]
  rw [tr_expand] at hb
  have h22 : b 2 2 = -b 0 0 - b 1 1 := by linarith
  simp only [tr_expand, Matrix.mul_apply, Fin.sum_univ_three, pope_idx]
  rw [h22]
  ring

/-- Eq. (11.35) in principal axes: `F = (1 + 3λ₁)(1 + 3λ₂)(1 − 3λ₁ − 3λ₂) = 1 − 27η² + 54ξ³`. -/
theorem lumley_F_principal (l1 l2 : ℝ) :
    (1 + 3 * l1) * (1 + 3 * l2) * (1 - 3 * l1 - 3 * l2)
      = 1 - 27 * ((l1 ^ 2 + l1 * l2 + l2 ^ 2) / 3) + 54 * (-(1 / 2) * l1 * l2 * (l1 + l2)) := by
  ring

/-- Eq. (11.36): the two-component limit `F = 0` is the curve `η² = 1/27 + 2ξ³`. -/
theorem two_component_curve (η2 ξ3 : ℝ) : 1 - 27 * η2 + 54 * ξ3 = 0 ↔ η2 = 1 / 27 + 2 * ξ3 := by
  constructor <;> intro h <;> linarith

/-- Eqs. (11.37)–(11.39): if the principal anisotropies decay as `dλ/dt = −cλ` (Rotta, with
`c = (C_R − 1)ε/k`), then `d(η²)/dt = −2cη²` and `d(ξ³)/dt = −3cξ³`, i.e. `dη/dt = −cη` and
`dξ/dt = −cξ`. -/
theorem return_invariants (l1 l2 : ℝ → ℝ) (c t : ℝ) (h1 : HasDerivAt l1 (-c * l1 t) t)
    (h2 : HasDerivAt l2 (-c * l2 t) t) :
    HasDerivAt (fun t => (l1 t ^ 2 + l1 t * l2 t + l2 t ^ 2) / 3)
      (-2 * c * ((l1 t ^ 2 + l1 t * l2 t + l2 t ^ 2) / 3)) t ∧
    HasDerivAt (fun t => -(1 / 2) * l1 t * l2 t * (l1 t + l2 t))
      (-3 * c * (-(1 / 2) * l1 t * l2 t * (l1 t + l2 t))) t := by
  constructor
  · have h := (((h1.pow 2).add (h1.mul h2)).add (h2.pow 2)).div_const 3
    refine h.congr_deriv ?_
    field_ring
  · have h := (((h1.const_mul (-(1 / 2))).mul h2).mul (h1.add h2))
    refine h.congr_deriv ?_
    field_ring

/-- Eqs. (11.46)–(11.51): the general model `Rᵢⱼ/ε = f⁽¹⁾bᵢⱼ + f⁽²⁾(bᵢₖbₖⱼ − ⅓bₖₗbₗₖδᵢⱼ)` is
traceless for traceless `b`. -/
theorem model_traceless (b : Ten) (f1 f2 : ℝ) (hb : tr b = 0) :
    tr (fun i j => f1 * b i j + f2 * ((b * b) i j - 1 / 3 * tr (b * b) * kd i j)) = 0 := by
  rw [tr_expand] at hb
  simp only [tr_expand, Matrix.mul_apply, Fin.sum_univ_three, pope_idx]
  linear_combination f1 * hb

/-- The sum of squares `bᵢᵢ² = λ₁² + λ₂² + λ₃²` of a traceless principal-axes anisotropy. -/
def principalSq (l1 l2 : ℝ) : ℝ := l1 ^ 2 + l2 ^ 2 + (-l1 - l2) ^ 2

/-- The rate `αλ + β(λ² − ⅓bₖₖ²)` of a principal anisotropy under the model of
Eqs. (11.50)–(11.51). -/
def principalRate (α β l1 l2 l : ℝ) : ℝ := α * l + β * (l ^ 2 - 1 / 3 * principalSq l1 l2)

/-- Eqs. (11.62)–(11.64): for `dbᵢⱼ/dt ∝ αbᵢⱼ + β(bᵢₖbₖⱼ − ⅓bₖₖ²δᵢⱼ)` (with `α = 1 + ½f⁽¹⁾`,
`β = ½f⁽²⁾`), in principal axes `bᵢⱼḃⱼᵢ = α·6η² + β·6ξ³` and `bᵢⱼbⱼₖḃₖᵢ = α·6ξ³ + β·6η⁴`,
whence `η dη/dt ∝ αη² + βξ³` and `ξ² dξ/dt ∝ αξ³ + βη⁴`. -/
theorem invariant_rates (l1 l2 α β : ℝ) :
    l1 * principalRate α β l1 l2 l1 + l2 * principalRate α β l1 l2 l2
        + (-l1 - l2) * principalRate α β l1 l2 (-l1 - l2)
      = α * principalSq l1 l2 + β * (l1 ^ 3 + l2 ^ 3 + (-l1 - l2) ^ 3) ∧
    l1 ^ 2 * principalRate α β l1 l2 l1 + l2 ^ 2 * principalRate α β l1 l2 l2
        + (-l1 - l2) ^ 2 * principalRate α β l1 l2 (-l1 - l2)
      = α * (l1 ^ 3 + l2 ^ 3 + (-l1 - l2) ^ 3) + β * (1 / 6 * principalSq l1 l2 ^ 2) := by
  simp only [principalRate, principalSq]
  refine ⟨by ring, by ring⟩

/-! ### Rapid-distortion theory -/

/-- Eqs. (11.77)–(11.80): for the uniform mean gradient `Uⱼ = Aⱼₗxₗ`, the phase
`θ = κ̂ₗ(t)xₗ` of a Fourier mode is convected by the mean flow (`∂θ/∂t + Uⱼ∂θ/∂xⱼ = 0`) when
`dκ̂ₗ/dt = −κ̂ⱼAⱼₗ`. -/
theorem phase_convected (κ x : Vec) (A : Ten) :
    ∑ l, (-∑ j, κ j * A j l) * x l + ∑ j, (∑ l, A j l * x l) * κ j = 0 := by
  simp only [Fin.sum_univ_three]
  ring

/-- Eqs. (11.80), (11.83): with `dκ̂ₗ/dt = −κ̂ⱼAⱼₗ` and
`dûⱼ/dt = −ûₖAₗₖ(δⱼₗ − 2κ̂ⱼκ̂ₗ/κ̂²)`, the rate of change of `κ̂ · û` vanishes identically, so the
continuity condition `κ̂ · û = 0` is preserved. -/
theorem rdt_continuity (κ u : Vec) (A : Ten) (hκ : nsq κ ≠ 0) :
    ∑ j, ((-∑ l, κ l * A l j) * u j
      + κ j * (-∑ k, ∑ l, u k * A l k * (kd j l - 2 * κ j * κ l / nsq κ))) = 0 := by
  simp only [nsq, dot, Fin.sum_univ_three, pope_idx] at hκ ⊢
  field_ring

/-- Eqs. (11.117), (11.122): for irrotational straining the wavenumber components evolve
exponentially, `κ̂ = κ̂⁰ exp(ct)` solves `dκ̂/dt = cκ̂` (with `c = −Sλ`, `½Sλ`, `Sλ`). -/
theorem wavenumber_exponential (k0 c t : ℝ) :
    HasDerivAt (fun t => k0 * Real.exp (c * t)) (c * (k0 * Real.exp (c * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul c).exp).const_mul k0
  refine h.congr_deriv ?_
  ring

/-- Eq. (11.124): in homogeneous shear `dκ̂₂/dt = −κ̂₁S` with `κ̂₁` constant, so
`κ̂₂ = κ̂₂⁰ − κ̂₁⁰St`. -/
theorem wavenumber_shear (k1 k2 S t : ℝ) :
    HasDerivAt (fun t => k2 - k1 * S * t) (-(k1 * S)) t := by
  have h := (hasDerivAt_const t k2).sub ((hasDerivAt_id' t).const_mul (k1 * S))
  refine h.congr_deriv ?_
  ring

/-- Eq. (11.110): the general isotropic form of `Mᵢⱼₖₗ`. -/
def Miso (q α β γ : ℝ) (i j k l : Fin 3) : ℝ :=
  q * (α * kd i j * kd k l + β * kd i k * kd j l + γ * kd i l * kd j k)

/-- Exercise 11.18, Eqs. (11.109)–(11.111): the conditions `Mᵢⱼₖₖ = ⟨uᵢuⱼ⟩ = ⅔kδᵢⱼ`,
`Mᵢⱼⱼₗ = 0` and `Mᵢⱼᵢₗ = 0` determine `α = 4/15`, `β = γ = −1/15`. -/
theorem isotropic_M_coefficients (q α β γ : ℝ) (hq : q ≠ 0)
    (h1 : ∀ i j, ∑ k, Miso q α β γ i j k k = 2 / 3 * q * kd i j)
    (h2 : ∀ i l, ∑ j, Miso q α β γ i j j l = 0)
    (h3 : ∀ j l, ∑ i, Miso q α β γ i j i l = 0) :
    α = 4 / 15 ∧ β = -1 / 15 ∧ γ = -1 / 15 := by
  have e1 := h1 0 0
  have e2 := h2 0 0
  have e3 := h3 0 0
  simp only [Miso, Fin.sum_univ_three, pope_idx] at e1 e2 e3
  have a1 : 3 * α + β + γ = 2 / 3 := by
    apply mul_left_cancel₀ hq
    linear_combination e1
  have a2 : α + β + 3 * γ = 0 := by
    apply mul_left_cancel₀ hq
    linear_combination e2
  have a3 : α + 3 * β + γ = 0 := by
    apply mul_left_cancel₀ hq
    linear_combination e3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The rapid pressure–rate-of-strain tensor `R⁽ʳ⁾ᵢⱼ = 2(∂Uₗ/∂xₖ)(Mₖⱼᵢₗ + Mᵢₖⱼₗ)`
(Eq. (11.100)), with `A l k = ∂Uₗ/∂xₖ`. -/
def rapidPS (A : Ten) (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  2 * ∑ k, ∑ l, A l k * (M k j i l + M i k j l)

set_option maxHeartbeats 1000000 in
/-- Eqs. (11.113)–(11.115): for isotropic turbulence (Eq. (11.114)) and a solenoidal mean
gradient, `R⁽ʳ⁾ᵢⱼ = (4/5)kS̄ᵢⱼ`. -/
theorem rapid_isotropic (A : Ten) (q : ℝ) (hA : tr A = 0) (i j : Fin 3) :
    rapidPS A (Miso q (4 / 15) (-1 / 15) (-1 / 15)) i j = 4 / 5 * q * symPart A i j := by
  rw [tr_expand] at hA
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [rapidPS, Miso, symPart, Fin.sum_univ_three, pope_idx] <;>
    first
    | ring1
    | linear_combination (-(4 / 15) * q) * hA

set_option maxHeartbeats 1000000 in
/-- Eqs. (11.112)–(11.113), (11.116): for isotropic Reynolds stresses `⅔kδᵢⱼ` the production is
`Pᵢⱼ = −(4/3)kS̄ᵢⱼ`, so `R⁽ʳ⁾ᵢⱼ = (4/5)kS̄ᵢⱼ = −(3/5)Pᵢⱼ`. -/
theorem production_isotropic (A : Ten) (q : ℝ) (i j : Fin 3) :
    PopeTF.Ch07.production (fun a b => 2 / 3 * q * kd a b) A i j = -(4 / 3) * q * symPart A i j ∧
      4 / 5 * q * symPart A i j
        = -(3 / 5) * PopeTF.Ch07.production (fun a b => 2 / 3 * q * kd a b) A i j := by
  have hP : PopeTF.Ch07.production (fun a b => 2 / 3 * q * kd a b) A i j
      = -(4 / 3) * q * symPart A i j := by
    revert i j
    refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
      simp only [PopeTF.Ch07.production, symPart, Fin.sum_univ_three, pope_idx] <;>
      ring
  refine ⟨hP, ?_⟩
  rw [hP]
  ring

/-! ### Algebraic stress models -/

/-- Eqs. (11.128)–(11.132): with the LRR-IP model
`Rᵢⱼ = −C_R(ε/k)(⟨uᵢuⱼ⟩ − ⅔kδᵢⱼ) − C₂(Pᵢⱼ − ⅔Pδᵢⱼ)` and the weak-equilibrium assumption
`d⟨uᵢuⱼ⟩/dt = (⟨uᵢuⱼ⟩/k)(P − ε)`, the normalized stresses `r = ⟨uᵢuⱼ⟩/k` satisfy
`r = ⅔δᵢⱼ + Θ(Pᵢⱼ − ⅔Pδᵢⱼ)/P` with `Θ = (1 − C₂)P/(P + (C_R − 1)ε)`. -/
theorem lrr_equilibrium (r Pij d P ε CR C2 : ℝ) (hP : P ≠ 0) (hD : P + (CR - 1) * ε ≠ 0)
    (h : r * (P - ε) = Pij - CR * ε * (r - 2 / 3 * d) - C2 * (Pij - 2 / 3 * P * d)
      - 2 / 3 * ε * d) :
    r = 2 / 3 * d + (1 - C2) * P / (P + (CR - 1) * ε) * (Pij - 2 / 3 * P * d) / P := by
  have h1 : r = (2 / 3 * d * (P + (CR - 1) * ε) + (1 - C2) * (Pij - 2 / 3 * P * d))
      / (P + (CR - 1) * ε) := by
    rw [eq_div_iff hD]
    linear_combination h
  rw [h1]
  field_ring

/-- Eqs. (11.133)–(11.134): in homogeneous shear, `b₂₂ = −Θ/3` and
`b₁₂ = ½Θ P₁₂/P = ½Θ(b₂₂ + ⅓)/b₁₂`; for `b₁₂ < 0` this gives `b₁₂ = −(Θ(1 − Θ)/6)^{1/2}`. -/
theorem asm_shear_b12 (Θ b12 : ℝ) (hb : b12 < 0)
    (h : b12 = 1 / 2 * Θ * (1 / 3 * (1 - Θ)) / b12) :
    b12 = -Real.sqrt (Θ * (1 - Θ) / 6) := by
  have hb0 := hb.ne
  have hmul : b12 * b12 = 1 / 2 * Θ * (1 / 3 * (1 - Θ)) := (eq_div_iff hb0).mp h
  have hsq : b12 ^ 2 = Θ * (1 - Θ) / 6 := by linear_combination hmul
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]

/-- Exercise 11.31, Eqs. (11.219), (11.222): with `⟨uv⟩ = 2kb₁₂`, `−⟨uv⟩ = Cμ(k²/ε)S` and
`P = −⟨uv⟩S`, the coefficient is `Cμ = 4b₁₂²/(P/ε)`. -/
theorem asm_cmu (k ε S b12 : ℝ) (hk : k ≠ 0) (hS : S ≠ 0) (hb : b12 ≠ 0) :
    -(2 * k * b12) * ε / (k ^ 2 * S) = 4 * b12 ^ 2 / (-(2 * k * b12) * S / ε) := by
  field_ring

/-- Eq. (11.220): with `b₁₂² = Θ(1 − Θ)/6` and `Θ = (1 − C₂)x/(C_R − 1 + x)` (`x = P/ε`),
`Cμ = 4b₁₂²/x = ⅔(1 − C₂)(C_R − 1 + C₂x)/(C_R − 1 + x)²`. -/
theorem asm_cmu_theta (C2 CR x : ℝ) (hx : x ≠ 0) (hD : CR - 1 + x ≠ 0) :
    4 * ((1 - C2) * x / (CR - 1 + x) * (1 - (1 - C2) * x / (CR - 1 + x)) / 6) / x
      = 2 / 3 * (1 - C2) * (CR - 1 + C2 * x) / (CR - 1 + x) ^ 2 := by
  field_ring

/-! ### Transport and near-wall modeling -/

/-- Eqs. (11.142)–(11.145): Lumley's model `⟨uᵢp⟩/ρ = −(1/5)⟨uᵢuⱼuⱼ⟩` makes the pressure
transport of `k`, `½T⁽ᵖ⁾ₖᵢᵢ = ⟨uₖp⟩/ρ`, equal to `−2/5` of the turbulent convection
`½⟨uₖuᵢuᵢ⟩`. -/
theorem pressure_transport_model (T : ℝ) : -(1 / 5) * T = -(2 / 5) * (1 / 2 * T) := by
  ring

/-- Eq. (11.156): the damping function `fμ = exp(−2.5/(1 + Re_L/50))` tends to `1` at high
Reynolds number. -/
theorem fmu_limit :
    Filter.Tendsto (fun R : ℝ => Real.exp (-(5 / 2) / (R / 50 + 1))) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun R : ℝ => R / 50) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 50) Filter.tendsto_id
  have h1 : Filter.Tendsto (fun R : ℝ => R / 50 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 h0
  have h2 : Filter.Tendsto (fun R : ℝ => -(5 / 2) / (R / 50 + 1)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h1
  exact Real.tendsto_exp_nhds_zero_nhds_one.comp h2

/-- Eqs. (11.167)–(11.169): the numerator of the Launder–Reynolds wall dissipation model
`ε*ᵢⱼ ∝ ⟨uᵢuⱼ⟩ + nⱼnₗ⟨uᵢuₗ⟩ + nᵢnₗ⟨uₗuⱼ⟩ + δᵢⱼnₗnₘ⟨uₗuₘ⟩` has trace `2k + 5nₗnₘ⟨uₗuₘ⟩`. -/
theorem wall_dissipation_numerator (R : Ten) (n : Vec) (q : ℝ) (hR : tr R = 2 * q) :
    ∑ i, (R i i + ∑ l, n i * n l * R i l + ∑ l, n i * n l * R l i
        + kd i i * ∑ l, ∑ m, n l * n m * R l m)
      = 2 * q + 5 * ∑ l, ∑ m, n l * n m * R l m := by
  rw [tr_expand] at hR
  simp only [Fin.sum_univ_three, pope_idx]
  linear_combination hR

/-- Eqs. (11.168)–(11.169): hence `ε*ᵢᵢ = ε(2k + 5X)/k/(1 + 5X/(2k)) = 2ε` (`X = nₗnₘ⟨uₗuₘ⟩`), and
any blend `fₛε*ᵢⱼ + (1 − fₛ)⅔εδᵢⱼ` also has trace `2ε`. -/
theorem wall_dissipation_ratio (ε q X fs : ℝ) (hq : q ≠ 0) (hD : q + 5 / 2 * X ≠ 0) :
    ε * (2 * q + 5 * X) / q / (1 + 5 / 2 * X / q) = 2 * ε ∧
      fs * (2 * ε) + (1 - fs) * (2 / 3 * ε * 3) = 2 * ε := by
  constructor
  · rw [div_div, show q * (1 + 5 / 2 * X / q) = q + 5 / 2 * X by field_ring,
      div_eq_iff hD]
    ring
  · ring

/-- Eq. (11.208): the kernel of the elliptic-relaxation operator. For `g(r) = e^{−r/L}/r` the
radial Laplacian is `∇²g = (rg)''/r`, and `(rg)'' = e^{−r/L}/L²`, so `(1 − L²∇²)g = 0` for
`r > 0`. -/
theorem elliptic_kernel (L r : ℝ) (hL : L ≠ 0) :
    HasDerivAt (fun r => Real.exp (-r / L)) (-(Real.exp (-r / L)) / L) r ∧
      HasDerivAt (fun r => -(Real.exp (-r / L)) / L) (Real.exp (-r / L) / L ^ 2) r := by
  have hexp : HasDerivAt (fun r => Real.exp (-r / L)) (Real.exp (-r / L) * (-1 / L)) r :=
    ((hasDerivAt_id' r).neg.div_const L).exp
  constructor
  · refine hexp.congr_deriv ?_
    field_ring
  · have h := (hexp.neg).div_const L
    refine h.congr_deriv ?_
    field_ring

/-- Eqs. (11.214)–(11.216): if `⟨uᵢuⱼ⟩/k` is constant (weak equilibrium), then
`D⟨uᵢuⱼ⟩/Dt = (⟨uᵢuⱼ⟩/k)Dk/Dt = (⟨uᵢuⱼ⟩/k)(P − ε)` (here `r = ⟨uᵢuⱼ⟩/k`). -/
theorem weak_equilibrium (q : ℝ → ℝ) (r P ε t : ℝ) (hq : HasDerivAt q (P - ε) t) :
    HasDerivAt (fun t => q t * r) (r * (P - ε)) t := by
  have h := hq.mul_const r
  refine h.congr_deriv ?_
  ring

end PopeTF.Ch11
