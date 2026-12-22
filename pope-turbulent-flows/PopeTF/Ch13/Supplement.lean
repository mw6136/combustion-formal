import PopeTF.Ch13.LES
import PopeTF.Ch11.Supplement

/-!
# Large-eddy simulation: further relations (Pope, Chapter 13)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Filters act on Fourier coefficients through their transfer functions; residual-stress models are
definitions and their properties are theorems. The file covers:

* filtering and transfer functions — Eqs. (13.1)–(13.22);
* projections and spectra — Eqs. (13.28)–(13.58), (13.60)–(13.62);
* resolution and the Smagorinsky model — Eqs. (13.63)–(13.98), (13.113)–(13.120),
  (13.122)–(13.127), (13.146)–(13.148), (13.166)–(13.183);
* spectral LES — Eqs. (13.191)–(13.233);
* test filters and dynamic models — Eqs. (13.242)–(13.278);
* other residual-stress models — Eqs. (13.279)–(13.292).

## Main results

* `filtered` — Eqs. (13.1)–(13.2) and (13.9): the filtered field `Ū(x) = ∫ G(r, x)U(x − r) dr`
  for a one-dimensional filter kernel.
* `transfer_relations` — Eqs. (13.10)–(13.18): in wavenumber space filtering multiplies the
  coefficients by the transfer function `Ĝ`.
* `projection_orthogonal` — Eqs. (13.28)–(13.32), in discrete form: the residual of the
  projection onto a basis is orthogonal to every basis function.
* `filtered_spectrum` — Eqs. (13.37), (13.42) and (13.62): the filtered spectrum is `|Ĝ|²E`.
* `resolution_estimate` — Eq. (13.67): with `C = 1.5`, resolving 80% of the energy requires
  `κ_cL ≈ 38`.
* `sharp_af` — Eqs. (13.75)–(13.78): `a_f = (3/2)π^{4/3}` for the sharp spectral filter.
* `fdf_residual` — Eqs. (13.113)–(13.116): the residual stress computed from a normalized
  filtered density function.
* `smagorinsky_wall` — Eqs. (13.177)–(13.182): the Smagorinsky stress does not vanish at the
  wall.
* `eddy_transfer` — Eq. (13.217): with a spectral eddy viscosity the residual transfer is
  `T_r = −2ν_eκ²Ě`.
* `backscatter_split` — Eqs. (13.218)–(13.220): the residual production splits into forward
  scatter and backscatter.
* `gaussian_compose` — Eqs. (13.245) and (13.247): Gaussian filters compose.
* `mixed_model_trace` — Eqs. (13.272)–(13.274): the mixed model is traceless.
* `one_equation_constants` — Eqs. (13.288) and (13.290): with `C = 1.5`, `C_ε ≈ 0.93` and
  `C_ν ≈ 0.094`.
-/

noncomputable section

namespace PopeTF.Ch13

open Real MeasureTheory

/-! ### Filtering -/

/-- Eqs. (13.1)–(13.2) and (13.9): the filtered field `Ū(x) = ∫ G(r, x)U(x − r) dr` for a
one-dimensional filter kernel. -/
def filtered (G : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r, G r x * U (x - r)

/-- Eq. (13.2): a normalized filter preserves constants. -/
theorem filtered_const (G : ℝ → ℝ → ℝ) (c x : ℝ) (h : ∫ r, G r x = 1) :
    filtered G (fun _ => c) x = c := by
  simp only [filtered]
  rw [integral_mul_right, h, one_mul]

/-- Eqs. (13.3)–(13.5): the residual field `u′ = U − Ū`. -/
def residual (U Ub : ℝ → ℝ) (x : ℝ) : ℝ := U x - Ub x

/-- Eqs. (13.5), (13.18) and (13.279): the filtered residual `ū′ = Ū − Ū̄` need not vanish; for
a homogeneous filter it is the difference between the filtered and doubly filtered fields. -/
theorem filtered_residual {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F}
    (G : FilterOp K) (U : F) : G.flt (U - G.flt U) = G.flt U - G.flt (G.flt U) := by
  rw [map_sub]

/-- Eqs. (13.6) and (13.8) for a homogeneous filter (`∂G/∂x = 0`, so that the integral in (13.8)
vanishes): filtering commutes with time and space differentiation. These are the axioms
`flt_dt` and `flt_dx` of `FilterOp`. -/
theorem filter_commutes {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F}
    (G : FilterOp K) (U : F) (i : Fin 3) :
    G.flt (K.dt U) = K.dt (G.flt U) ∧ G.flt (K.dx i U) = K.dx i (G.flt U) :=
  ⟨G.flt_dt U, G.flt_dx i U⟩

/-- Eq. (13.7), in one dimension: filtering and taking the mean commute,
`\overline{⟨U⟩} = ⟨Ū⟩`. The random field is `U(ω, x)` and the mean is the integral
`⟨Q⟩ = ∫ Q(ω) dμ(ω)` over the sample space; the filter `G(r, x)` may be non-uniform. The
hypothesis is that `G(r, x)U(ω, x − r)` is integrable in `(ω, r)`. -/
theorem filtered_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : ℝ → ℝ → ℝ) (U : Ω → ℝ → ℝ) (x : ℝ)
    (h : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) => G r x * U ω (x - r))
      (μ.prod volume)) :
    filtered G (fun y => ∫ ω, U ω y ∂μ) x = ∫ ω, filtered G (U ω) x ∂μ := by
  simp only [filtered]
  rw [integral_integral_swap h]
  congr 1
  funext r
  rw [integral_mul_left]

/-- Eq. (13.12): the transfer function `Ĝ(κ) = ∫ G(r)e^{−iκr} dr`. -/
def transfer (G : ℝ → ℝ) (κ : ℝ) : ℂ := ∫ r, (G r : ℂ) * Complex.exp (-(κ * r) * Complex.I)

/-- Eqs. (13.10)–(13.18): in wavenumber space filtering multiplies by `Ĝ`: if the filtered
coefficient is `ĜÛ`, then the residual has coefficient `(1 − Ĝ)Û` (13.15), the filtered residual
`Ĝ(1 − Ĝ)Û` (13.16), the doubly filtered field `Ĝ²Û` (13.17), and indeed
`ū′ = Ū − Ū̄` (13.18). -/
theorem transfer_relations (G Uh : ℂ) :
    Uh - G * Uh = (1 - G) * Uh ∧ G * ((1 - G) * Uh) = G * Uh - G * (G * Uh) ∧
      G * (G * Uh) = G ^ 2 * Uh := by
  refine ⟨by ring, by ring, by ring⟩

/-- Eq. (13.14): the cutoff wavenumber `κ_c ≡ π/Δ`. -/
def cutoffWavenumber (Δ : ℝ) : ℝ := π / Δ

/-- Eq. (13.22): the Gaussian filter `G(r) = (6/(πΔ²))^{1/2} exp(−6r²/Δ²)`. -/
def gaussianKernel (Δ r : ℝ) : ℝ := Real.sqrt (6 / (π * Δ ^ 2)) * Real.exp (-(6 * r ^ 2 / Δ ^ 2))

/-- Eqs. (13.245) and (13.247): Gaussian filters compose: `Ĝ(κ; Δ)Ĝ(κ; Δ̃) = Ĝ(κ; (Δ² + Δ̃²)^{1/2})`. -/
theorem gaussian_compose (κ Δ Δt : ℝ) :
    Real.exp (-(κ ^ 2 * Δ ^ 2 / 24)) * Real.exp (-(κ ^ 2 * Δt ^ 2 / 24))
      = Real.exp (-(κ ^ 2 * Real.sqrt (Δ ^ 2 + Δt ^ 2) ^ 2 / 24)) := by
  rw [Real.sq_sqrt (by positivity), ← Real.exp_add]
  congr 1
  ring

/-! ### Projections, periodic domains and spectra -/

/-- Eqs. (13.28)–(13.32), in discrete form: for the projection `Ū = Σₙ aₙφₙ` onto a basis, the
normal equations `Σₙ Bₘₙaₙ = vₘ` (13.30) with `Bₘₙ = Σₓ φₘφₙ` (13.31) and `vₘ = Σₓ φₘU` (13.32)
make the residual orthogonal to every basis function. -/
theorem projection_orthogonal {M P : ℕ} (φ : Fin M → Fin P → ℝ) (U : Fin P → ℝ) (a : Fin M → ℝ)
    (h : ∀ m, ∑ n, (∑ x, φ m x * φ n x) * a n = ∑ x, φ m x * U x) (m : Fin M) :
    ∑ x, φ m x * (U x - ∑ n, a n * φ n x) = 0 := by
  have e : ∑ x, φ m x * (U x - ∑ n, a n * φ n x)
      = ∑ x, φ m x * U x - ∑ n, (∑ x, φ m x * φ n x) * a n := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e, h m, sub_self]

/-- Eq. (13.31): the projection matrix is symmetric. -/
theorem projection_symm {M P : ℕ} (φ : Fin M → Fin P → ℝ) (m n : Fin M) :
    ∑ x, φ m x * φ n x = ∑ x, φ n x * φ m x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Eqs. (13.43)–(13.46): on a periodic domain of length `L` with `N_max` modes, `κₙ = 2πn/L`
(13.44), the highest wavenumber `κ_max = κ_{N_max/2} = πN_max/L` (13.45), and the grid spacing
`L/N_max = π/κ_max` (13.46). -/
theorem periodic_wavenumbers (L Nmax : ℝ) (hL : L ≠ 0) (hN : Nmax ≠ 0) :
    2 * π * (Nmax / 2) / L = π * Nmax / L ∧ L / Nmax = π / (π * Nmax / L) := by
  have hπ := Real.pi_ne_zero
  constructor <;> field_ring

/-- Eqs. (13.48)–(13.53): filtering a Fourier series multiplies the coefficients by `Ĝ(κₙ)`; for
`Ĝ(κₙ) ≠ 0` the coefficients are recovered as `cₙ = c̄ₙ/Ĝ(κₙ)` (13.53). -/
theorem coefficient_recovery (G c : ℂ) (hG : G ≠ 0) : G * c / G = c := by
  rw [mul_comm, mul_div_assoc, div_self hG, mul_one]

/-- Eqs. (13.49)–(13.52) and (13.55): with `N ≡ κ_cL/π` modes retained, the grid spacing is
`h ≡ L/N = π/κ_c` (13.52) and the highest resolved wavenumber is `κ_r = κ_{N/2} = π/h` (13.55). -/
theorem sharp_grid (κc L : ℝ) (hκ : κc ≠ 0) (hL : L ≠ 0) :
    L / (κc * L / π) = π / κc ∧ 2 * π * (κc * L / π / 2) / L = π / (π / κc) := by
  have hπ := Real.pi_ne_zero
  constructor <;> field_ring

/-- Eq. (13.50): the sharp spectral filter keeps the modes with `|n| < N/2`. -/
def sharpCoeff (N : ℝ) (n : ℤ) (c : ℂ) : ℂ := if |(n : ℝ)| < N / 2 then c else 0

/-- Eqs. (13.56) and (13.61): the central difference `D_hũ(x) = [ũ(x + h/2) − ũ(x − h/2)]/h`
(13.56) acts on `e^{iκx}` as multiplication by
`(e^{iκh/2} − e^{−iκh/2})/h = 2i sin(κh/2)/h = i sin(½κh)/(½h)`, the factor of `F{ũ}` in (13.61)
(using the shift theorem `fourier_shift`). -/
theorem central_difference_symbol (θ : ℂ) :
    Complex.exp (θ * Complex.I) - Complex.exp (-θ * Complex.I) = 2 * Complex.I * Complex.sin θ := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Eqs. (13.57) and (13.61): the modified wavenumber of the central difference,
`κ_eff = sin(κh/2)/(h/2)`. By (13.61), `F{D_hũ} = iκ_eff F{ũ} = (κ_eff/κ)F{dũ/dx}`, so the
spectrum of `D_hũ` is `D̃_h(κ) = (κ_eff/κ)²κ²Ẽ₁₁(κ)` (13.57). -/
def modifiedWavenumber (κ h : ℝ) : ℝ := Real.sin (κ * h / 2) / (h / 2)

/-- Exercise 13.8, Eq. (13.58): for the Gaussian filter (`|Ĝ|² = exp(−κ²Δ²/12)` with
`Δ = π/κc`) and the Kolmogorov spectrum `E₁₁ = C₁ε^{2/3}κ^{−5/3}` (Eq. (6.240)), the spectrum of
`dū/dx` is `κ²Ē₁₁(κ) = κ²|Ĝ|²E₁₁ = C₁ε^{2/3}κ^{1/3}exp(−π²κ²/(12κc²))`. -/
theorem derivative_spectrum_gaussian (C1 ε κ κc : ℝ) (hκ : 0 < κ) (hκc : κc ≠ 0) :
    κ ^ 2 * (Real.exp (-(κ ^ 2 * (π / κc) ^ 2 / 12)) * (C1 * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ)))
      = C1 * ε ^ (2 / 3 : ℝ) * κ ^ (1 / 3 : ℝ) * Real.exp (-(π ^ 2 * κ ^ 2 / (12 * κc ^ 2))) := by
  have h1 : κ ^ (1 / 3 : ℝ) = κ ^ 2 * κ ^ (-(5 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hκ]
    norm_num
  have h2 : κ ^ 2 * (π / κc) ^ 2 / 12 = π ^ 2 * κ ^ 2 / (12 * κc ^ 2) := by
    field_ring
  rw [h1, h2]
  ring

/-- Exercise 13.9, Eq. (13.60): the shift theorem `F{ũ(x + ½h)} = e^{iκh/2}F{ũ(x)}`, here for a
shift `a` and the transform `∫ u(x)e^{−iκx} dx` (Pope's `F` has the further factor `1/(2π)`,
which multiplies both sides). -/
theorem fourier_shift (u : ℝ → ℂ) (κ a : ℝ) :
    ∫ x, u (x + a) * Complex.exp (-(κ * x) * Complex.I)
      = Complex.exp ((κ * a) * Complex.I) * ∫ x, u x * Complex.exp (-(κ * x) * Complex.I) := by
  have hexp : ∀ x : ℝ, Complex.exp (-(κ * x) * Complex.I)
      = Complex.exp ((κ * a) * Complex.I) * Complex.exp (-(κ * ((x + a : ℝ) : ℂ)) * Complex.I) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e : ∀ x : ℝ, u (x + a) * Complex.exp (-(κ * x) * Complex.I)
      = Complex.exp ((κ * a) * Complex.I)
        * (u (x + a) * Complex.exp (-(κ * ((x + a : ℝ) : ℂ)) * Complex.I)) := by
    intro x
    rw [hexp x]
    ring
  simp_rw [e]
  rw [integral_mul_left]
  congr 1
  exact integral_add_right_eq_self (fun x : ℝ => u x * Complex.exp (-(κ * x) * Complex.I)) a

/-- Eqs. (13.37), (13.42) and (13.62): the filtered spectrum is `|Ĝ|²E`, with `ĜĜ* = |Ĝ|²`. -/
theorem filtered_spectrum (G : ℂ) (E : ℝ) :
    (G * (starRingEnd ℂ) G).re * E = Complex.normSq G * E := by
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- Eqs. (13.35)–(13.38): the integral scale of the one-dimensional field,
`L₁₁ = ⟨u²⟩⁻¹∫₀^∞ R(r) dr`. -/
def integralScale1D (R : ℝ → ℝ) (u2 : ℝ) : ℝ := (∫ r in Set.Ioi 0, R r) / u2

/-- Eqs. (13.63)–(13.64): the box filter of the finite-volume method on a cell
`hᵢ`, `G(r) = Πᵢ H(½hᵢ − |rᵢ|)/hᵢ`. -/
def boxKernel3 (h : Vec) (r : Vec) : ℝ := ∏ i, (if |r i| ≤ h i / 2 then 1 / h i else 0)

/-! ### Resolution, the filtered strain rate and the Smagorinsky model -/

/-- Eq. (13.67): with `C = 1.5`, resolving 80% of the energy requires `κ_cL = (15C/2)^{3/2} ≈ 38`;
here `(15 · 1.5/2)^{3/2} = 11.25√11.25 ∈ (37, 38)`. -/
theorem resolution_estimate : 37 < (11.25 : ℝ) * Real.sqrt 11.25 ∧ (11.25 : ℝ) * Real.sqrt 11.25 < 38 := by
  have h1 : (3.35 : ℝ) < Real.sqrt 11.25 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 11.25 < 3.36 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> nlinarith

/-- Eq. (13.70): `I₀ ≡ ∫₀^∞ (1 − e^{−x})x^{−4/3} dx`. -/
def I0 : ℝ := ∫ x in Set.Ioi 0, (1 - Real.exp (-x)) * x ^ (-(4 / 3 : ℝ))

/-- Eqs. (13.73)–(13.74): the filtered rate of strain and its magnitude `S̄ = (2S̄ᵢⱼS̄ᵢⱼ)^{1/2}`. -/
def filteredStrainMag (A : Ten) : ℝ := Ch11.strainMag A

/-- Eqs. (13.75)–(13.78): in the inertial range `⟨S̄²⟩ = 2∫κ²|Ĝ|²E dκ = a_fCε^{2/3}Δ^{−4/3}`
with `a_f = 2∫(κΔ)^{1/3}|Ĝ|²Δ dκ`; for the sharp spectral filter (`κΔ = x ∈ [0, π]`)
`a_f = 2∫₀^π x^{1/3} dx = (3/2)π^{4/3}` (13.78). -/
theorem sharp_af : 2 * ∫ x in (0 : ℝ)..π, x ^ (1 / 3 : ℝ) = 3 / 2 * π ^ (4 / 3 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num, Real.zero_rpow (by norm_num)]
  ring

/-- Eq. (13.84): the Pao filter `Ĝ(κ) = exp(−(π^{2/3}/24)(κΔ)^{4/3})`. -/
def paoFilter (κ Δ : ℝ) : ℝ := Real.exp (-(π ^ (2 / 3 : ℝ) / 24 * (κ * Δ) ^ (4 / 3 : ℝ)))

/-- Eq. (13.84): the Pao filter is a contraction, `0 < Ĝ ≤ 1` for `κΔ ≥ 0`. -/
theorem paoFilter_le_one (κ Δ : ℝ) (h : 0 ≤ κ * Δ) : 0 < paoFilter κ Δ ∧ paoFilter κ Δ ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [paoFilter, Real.exp_le_one_iff]
  have h1 : 0 ≤ π ^ (2 / 3 : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
  have h2 : 0 ≤ (κ * Δ) ^ (4 / 3 : ℝ) := Real.rpow_nonneg h _
  nlinarith

section Fields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- Eq. (13.96): the filtered material derivative `D̄/D̄t ≡ ∂/∂t + Ū·∇`. -/
def filteredMatD (Ub : Fin 3 → F) (f : F) : F := K.matD Ub f

end Fields

/-- Eqs. (13.93) and (13.98): the residual stress splits as `τᴿᵢⱼ = τʳᵢⱼ + ⅔k_rδᵢⱼ` with
`k_r = ½τᴿₖₖ` and the deviatoric `τʳ`. -/
theorem residual_split (τR : Ten) (i j : Fin 3) :
    τR i j = devPart τR i j + 2 / 3 * (tr τR / 2) * kd i j := by
  simp only [devPart]
  ring

/-- Eqs. (13.113)–(13.116): the filtered density function `f(V; x) = ∫ G(r)δ(U(x − r) − V) dr`
gives `Ū = ∫ V f dV`, `\overline{UᵢUⱼ} = ∫ VᵢVⱼ f dV` and `τᴿᵢⱼ = ∫ (Vᵢ − Ūᵢ)(Vⱼ − Ūⱼ) f dV`; for a
normalized FDF the last is the difference of the first two. -/
theorem fdf_residual (f : Vec → ℝ) (i j : Fin 3) (hf : Integrable f)
    (hi : Integrable fun V : Vec => V i * f V) (hj : Integrable fun V : Vec => V j * f V)
    (hij : Integrable fun V : Vec => V i * V j * f V) (h1 : ∫ V, f V = 1) :
    ∫ V, (V i - ∫ W, W i * f W) * (V j - ∫ W, W j * f W) * f V
      = (∫ V, V i * V j * f V) - (∫ V, V i * f V) * (∫ V, V j * f V) := by
  have e : (fun V : Vec => (V i - ∫ W, W i * f W) * (V j - ∫ W, W j * f W) * f V)
      = fun V => V i * V j * f V - (∫ W, W j * f W) * (V i * f V) - (∫ W, W i * f W) * (V j * f V)
        + (∫ W, W i * f W) * (∫ W, W j * f W) * f V := by
    funext V
    ring
  have i1 : Integrable fun V : Vec => V i * V j * f V - (∫ W, W j * f W) * (V i * f V) :=
    hij.sub (hi.const_mul _)
  have i2 : Integrable fun V : Vec =>
      V i * V j * f V - (∫ W, W j * f W) * (V i * f V) - (∫ W, W i * f W) * (V j * f V) :=
    i1.sub (hj.const_mul _)
  have i3 : Integrable fun V : Vec => (∫ W, W i * f W) * (∫ W, W j * f W) * f V :=
    hf.const_mul _
  rw [e, integral_add i2 i3, integral_sub i1 (hj.const_mul _), integral_sub hij (hi.const_mul _),
    integral_mul_left, integral_mul_left, integral_mul_left, h1]
  ring

/-- Eqs. (13.117)–(13.120): `Ē = E_f + k_r` with `E ≡ ½U·U`, `E_f ≡ ½Ū·Ū` and `k_r ≡ ½τᴿᵢᵢ`,
since `τᴿᵢⱼ ≡ \overline{UᵢUⱼ} − ŪᵢŪⱼ`. -/
theorem filtered_energy_split (UU : Ten) (Ub : Vec) :
    (UU 0 0 + UU 1 1 + UU 2 2) / 2
      = (Ub 0 * Ub 0 + Ub 1 * Ub 1 + Ub 2 * Ub 2) / 2
        + ((UU 0 0 - Ub 0 * Ub 0) + (UU 1 1 - Ub 1 * Ub 1) + (UU 2 2 - Ub 2 * Ub 2)) / 2 := by
  ring

/-- Eq. (13.122): the dissipation by the resolved field `ε_f ≡ 2νS̄ᵢⱼS̄ᵢⱼ`. -/
def resolvedDissipation (ν : ℝ) (S : Ten) : ℝ := 2 * ν * ∑ i, ∑ j, S i j * S i j

/-- Eq. (13.123): the residual production `P_r ≡ −τʳᵢⱼS̄ᵢⱼ`, the rate of transfer of energy to
the residual motions. -/
def residualProduction (τr S : Ten) : ℝ := -∑ i, ∑ j, τr i j * S i j

/-- Eqs. (13.127)–(13.130): for the eddy-viscosity model `τʳᵢⱼ = −2ν_rS̄ᵢⱼ`, `P_r = ν_rS̄²`. -/
theorem eddy_viscosity_production (νr : ℝ) (S : Ten) :
    residualProduction (fun i j => -2 * νr * S i j) S = νr * (2 * ∑ i, ∑ j, S i j * S i j) := by
  simp only [residualProduction, Fin.sum_univ_three]
  ring

/-- Eq. (13.146): the Smagorinsky viscosity with the mean strain, `ν_r = (C_SΔ)²⟨S̄²⟩^{1/2}`. -/
def smagorinskyMean (CS Δ S2 : ℝ) : ℝ := (CS * Δ) ^ 2 * Real.sqrt S2

/-- Eqs. (13.147)–(13.148): the parameter `γ ≡ π^{2/3}/(18C)`. -/
def gammaLES (C : ℝ) : ℝ := π ^ (2 / 3 : ℝ) / (18 * C)

/-- Eq. (13.166): van Driest damping of the Smagorinsky lengthscale, `ℓ_S = C_SΔ[1 − e^{−y⁺/A⁺}]`. -/
def vanDriestLength (CS Δ yp Ap : ℝ) : ℝ := CS * Δ * (1 - Real.exp (-(yp / Ap)))

/-- Eq. (13.166): the damped lengthscale vanishes at the wall. -/
theorem vanDriestLength_wall (CS Δ Ap : ℝ) : vanDriestLength CS Δ 0 Ap = 0 := by
  simp [vanDriestLength]

/-- Eqs. (13.167)–(13.171): grid specifications, e.g. `Δy = min[max(aδ, by), cδ]`. -/
def gridSpacingLES (a b c δ y : ℝ) : ℝ := min (max (a * δ) (b * y)) (c * δ)

/-- Eq. (13.172): the number of nodes `N_xyz = ∫∫∫ dx dy dz/(ΔxΔyΔz)` for spacings uniform in
`x` and `z`: `N_xyz = (L_xL_z/(ΔxΔz))∫ dy/Δy`. -/
theorem node_count (Lx Lz Δx Δz Ny : ℝ) : Lx / Δx * (Lz / Δz) * Ny = Lx * Lz / (Δx * Δz) * Ny := by
  ring

/-- Eqs. (13.177)–(13.182): near the wall `Ū₁ = āy`, `Ū₂ = b̄y²`, `Ū₃ = c̄y`, so at `y = 0` the
filtered strain-rate magnitude is `S̄ = (ā² + c̄²)^{1/2}` and the Smagorinsky stress is
`τʳ₁₂ = −2(C_SΔ)²S̄S̄₁₂ = −(C_SΔ)²(ā² + c̄²)^{1/2}ā`, which does not vanish at the wall, whereas
`τᴿ₁₂ = O(y³)` (13.181). -/
theorem smagorinsky_wall (CS Δ a c : ℝ) (A : Ten) (h00 : A 0 0 = 0) (h02 : A 0 2 = 0)
    (h10 : A 1 0 = 0) (h11 : A 1 1 = 0) (h12 : A 1 2 = 0) (h20 : A 2 0 = 0) (h22 : A 2 2 = 0)
    (ha : A 0 1 = a) (hc : A 2 1 = c) :
    2 * ∑ i, ∑ j, ((A i j + A j i) / 2) ^ 2 = a ^ 2 + c ^ 2 ∧
      -2 * (CS * Δ) ^ 2 * Real.sqrt (a ^ 2 + c ^ 2) * ((A 0 1 + A 1 0) / 2)
        = -((CS * Δ) ^ 2 * Real.sqrt (a ^ 2 + c ^ 2) * a) := by
  constructor
  · rw [Ch07.wall_strain A h00 h02 h10 h11 h12 h20 h22, ha, hc]
  · rw [ha, h10]
    ring

/-! ### Spectral LES -/

/-- Eqs. (13.192)–(13.193): the sharp spectral filter `ū̂(κ) = H(κ_c − |κ|)û(κ)`. -/
def sharpSpectral (κc κ : ℝ) (u : ℂ) : ℂ := if κ < κc then u else 0

/-- Eqs. (13.192)–(13.193): the sharp spectral filter is a projection. -/
theorem sharpSpectral_idem (κc κ : ℝ) (u : ℂ) :
    sharpSpectral κc κ (sharpSpectral κc κ u) = sharpSpectral κc κ u := by
  unfold sharpSpectral
  split_ifs <;> rfl

/-- Eq. (13.194): with `N³` modes on a periodic box, `κ_c = ½Nκ₀`. -/
def spectralCutoff (N κ0 : ℝ) : ℝ := 1 / 2 * N * κ0

/-- Eq. (13.208): the modal energy `Ě(κ) ≡ ½û*ⱼûⱼ`. -/
def modalEnergy (u : Fin 3 → ℂ) : ℝ := 1 / 2 * ∑ j, Complex.normSq (u j)

/-- Eqs. (13.209)–(13.211): `dĚ/dt = −2νκ²Ě + T_f + T_r` with `T = ½(û*ⱼFⱼ + ûⱼF*ⱼ) = Re(û*ⱼFⱼ)`. -/
def modalTransfer (u Fv : Fin 3 → ℂ) : ℝ := ∑ j, ((starRingEnd ℂ) (u j) * Fv j).re

/-- Eqs. (13.214)–(13.216): the Chollet–Lesieur spectral eddy viscosity
`ν_e(κ|κ_c) = ν_e⁺(κ/κ_c)(E(κ_c)/κ_c)^{1/2}` with
`ν_e⁺ = C^{−3/2}[0.441 + 15.2 exp(−3.03κ_c/κ)]` (`C` the Kolmogorov constant). -/
def cholletLesieur (C κ κc Ec : ℝ) : ℝ :=
  C ^ (-(3 / 2 : ℝ)) * (0.441 + 15.2 * Real.exp (-(3.03 * κc / κ))) * Real.sqrt (Ec / κc)

/-- Eq. (13.217): with `F> = −ν_eκ²û`, the residual transfer is `T_r = −2ν_eκ²Ě`. -/
theorem eddy_transfer (νe κ : ℝ) (u : Fin 3 → ℂ) :
    modalTransfer u (fun j => ((-(νe * κ ^ 2) : ℝ) : ℂ) * u j) = -2 * νe * κ ^ 2 * modalEnergy u := by
  simp only [modalTransfer, modalEnergy, Fin.sum_univ_three]
  have e : ∀ z : ℂ, ((starRingEnd ℂ) z * (((-(νe * κ ^ 2) : ℝ) : ℂ) * z)).re
      = -(νe * κ ^ 2) * Complex.normSq z := fun z => by
    rw [show (starRingEnd ℂ) z * (((-(νe * κ ^ 2) : ℝ) : ℂ) * z)
        = ((-(νe * κ ^ 2) : ℝ) : ℂ) * (z * (starRingEnd ℂ) z) by ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e, e, e]
  ring

/-- Eqs. (13.218)–(13.220): the residual production splits into forward scatter and backscatter,
`P_r = P_rf − P_rb` with `P_rf = −Σ T_rH(−T_r)` and `P_rb = Σ T_rH(T_r)`; hence `P_r = −Σ T_r`. -/
theorem backscatter_split {ι : Type*} (s : Finset ι) (T : ι → ℝ) :
    -(∑ n ∈ s, T n * (if T n < 0 then 1 else 0)) - ∑ n ∈ s, T n * (if 0 < T n then 1 else 0)
      = -∑ n ∈ s, T n := by
  rw [← neg_add', ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases lt_trichotomy (T n) 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

/-- Eqs. (13.221)–(13.224): the projection `Pⱼₖ = δⱼₖ − κⱼκₖ/κ²` satisfies `PⱼₖPⱼₖ = 2`, so the
stochastic forcing `PⱼₖdWₖ` has `⟨PⱼₖdWₖPⱼₗdWₗ⟩ = 2dt` (13.224). -/
theorem projection_trace (κ : Vec) (h : nsq κ ≠ 0) :
    ∑ j, ∑ k, (kd j k - κ j * κ k / nsq κ) ^ 2 = 2 := by
  have h' := h
  simp only [nsq, dot, Fin.sum_univ_three] at h' ⊢
  simp only [pope_idx]
  field_ring

/-- Eqs. (13.226)–(13.229): the optimal model replaces the unclosed term by its conditional
expectation `B(v, t) ≡ ⟨A(t)|u(t) = v⟩`, and the mean-field ODE `dû/dt = B(û)`. -/
def OptimalModel (B : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop := ∀ t, HasDerivAt u (B (u t) t) t

/-- Eqs. (13.232)–(13.233): the filtered and unfiltered coefficients are related by
`ū̂ = Ĝû`, inverted as `û = ū̂/Ĝ`. -/
theorem spectral_deconvolution (G u : ℂ) (hG : G ≠ 0) : G * u / G = u := by
  rw [mul_comm, mul_div_assoc, div_self hG, mul_one]

/-! ### Test filters and dynamic models -/

/-- Eqs. (13.248)–(13.249): `U = Ū̃ + (Ū − Ū̃) + u′`. -/
theorem test_filter_split (U Ub Ubt : ℝ) : U = Ubt + (Ub - Ubt) + (U - Ub) := by
  ring

/-- Eq. (13.253): the dynamic Smagorinsky deviatoric stress `τʳᵢⱼ = −2c_SΔ²S̄S̄ᵢⱼ`. -/
def dynamicStress (cS Δ Smag : ℝ) (S : Ten) : Ten := fun i j => -2 * cS * Δ ^ 2 * Smag * S i j

/-- Eqs. (13.254)–(13.256): `Lˢᵢⱼ = Tᵈᵢⱼ − τ̃ʳᵢⱼ = c_SMᵢⱼ` with
`Mᵢⱼ = −2Δ̄̃²S̄̃S̄̃ᵢⱼ + 2Δ̄²\widetilde{S̄S̄ᵢⱼ}`, where `Δ̄̃` is the double-filter width and `S̄̃`,
`S̄̃ᵢⱼ` are formed from the doubly filtered velocity `Ū̃`. -/
theorem germano_model (cS Δ Δt St : ℝ) (Stij SbSij : ℝ) :
    -2 * cS * Δt ^ 2 * St * Stij - (-2 * cS * Δ ^ 2 * SbSij)
      = cS * (-2 * Δt ^ 2 * St * Stij + 2 * Δ ^ 2 * SbSij) := by
  ring

/-- Eq. (13.257): the deviatoric part `Lᵈᵢⱼ ≡ Lᵢⱼ − ⅓Lₖₖδᵢⱼ` of the resolved stress `Lᵢⱼ`
(13.252) is traceless. -/
theorem leonard_deviatoric_trace (L : Ten) : tr (devPart L) = 0 :=
  Ch11.aniso_trace L

/-- Eq. (13.265): the least-squares dynamic coefficient `c_S = ⟨MᵢⱼLᵢⱼ⟩/⟨MₖₗMₖₗ⟩`. -/
def dynamicCoefficient (ML MM : ℝ) : ℝ := ML / MM

/-- Eqs. (13.268)–(13.271): in the Lagrangian dynamic model `c_S = J_LM/J_MM`, where
`DJ_MM/Dt = −(J_MM − MᵢⱼMᵢⱼ)/T`; the relaxation of `J` toward its target is exponential. -/
theorem lagrangian_relaxation (J0 target T t : ℝ) :
    HasDerivAt (fun t => target + (J0 - target) * Real.exp (-(t / T)))
      (-((target + (J0 - target) * Real.exp (-(t / T)) - target) / T)) t := by
  have h := ((((hasDerivAt_id' t).div_const T).neg.exp).const_mul (J0 - target)).const_add target
  refine h.congr_deriv ?_
  ring

/-- Eq. (13.271): the indicator `I₀ ≡ 1 − H(−J_LM)H(−MᵢⱼLᵢⱼ)` that clips negative coefficients. -/
def clipIndicator (JLM ML : ℝ) : ℝ := 1 - (if JLM < 0 then 1 else 0) * (if ML < 0 then 1 else 0)

/-- Eqs. (13.272)–(13.274): the Leonard stress `L°ᵢⱼ ≡ \overline{ŪᵢŪⱼ} − Ū̄ᵢŪ̄ⱼ` and the mixed
model `τʳᵢⱼ = (L°ᵢⱼ − ⅓L°ₖₖδᵢⱼ) − 2c_SΔ²S̄S̄ᵢⱼ` (traceless). -/
theorem mixed_model_trace (L : Ten) (cS Δ Smag : ℝ) (S : Ten) (hS : tr S = 0) :
    tr (fun i j => devPart L i j + dynamicStress cS Δ Smag S i j) = 0 := by
  simp only [tr_expand, devPart, dynamicStress, pope_idx] at hS ⊢
  linear_combination (-2 * cS * Δ ^ 2 * Smag) * hS

/-- Eqs. (13.275)–(13.276): Clark's approximation of the Leonard stress,
`Lᶜᵢⱼ ≡ (Δ̄²/12)(∂Ūᵢ/∂xₖ)(∂Ūⱼ/∂xₖ)` (13.275), whose deviatoric part is the Clark-model term of
the mixed model (13.276); symmetric in `i, j`. -/
def gradientModel (Δ : ℝ) (A : Ten) (i j : Fin 3) : ℝ := Δ ^ 2 / 12 * ∑ k, A i k * A j k

/-- Eq. (13.275): the gradient model is symmetric and has nonnegative trace. -/
theorem gradientModel_props (Δ : ℝ) (A : Ten) (i j : Fin 3) :
    gradientModel Δ A i j = gradientModel Δ A j i ∧
      0 ≤ gradientModel Δ A 0 0 + gradientModel Δ A 1 1 + gradientModel Δ A 2 2 := by
  constructor
  · simp only [gradientModel, Fin.sum_univ_three]
    ring
  · simp only [gradientModel, Fin.sum_univ_three]
    have h : 0 ≤ Δ ^ 2 / 12 := by positivity
    nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 1 0),
      sq_nonneg (A 1 1), sq_nonneg (A 1 2), sq_nonneg (A 2 0), sq_nonneg (A 2 1), sq_nonneg (A 2 2),
      mul_nonneg h (add_nonneg (add_nonneg (add_nonneg (sq_nonneg (A 0 0)) (sq_nonneg (A 0 1)))
        (add_nonneg (sq_nonneg (A 0 2)) (sq_nonneg (A 1 0))))
        (add_nonneg (add_nonneg (sq_nonneg (A 1 1)) (sq_nonneg (A 1 2)))
          (add_nonneg (sq_nonneg (A 2 0)) (add_nonneg (sq_nonneg (A 2 1)) (sq_nonneg (A 2 2))))))]

/-- Eqs. (13.277)–(13.278): `ν_r = Δq_r` with `q_r = c_SΔS̄` is the Smagorinsky viscosity
`c_SΔ²S̄`. -/
theorem velocity_scale_form (cS Δ S : ℝ) : Δ * (cS * Δ * S) = cS * Δ ^ 2 * S := by
  ring

/-- Eq. (13.280): Bardina's velocity scale `q_r = c_q|Ū·Ū − Ū̄·Ū̄|^{1/2}` (with `UbUb = Ū·Ū` and
`UbbUbb = Ū̄·Ū̄`). -/
def bardinaVelocityScale (cq UbUb UbbUbb : ℝ) : ℝ := cq * Real.sqrt |UbUb - UbbUbb|

/-- Eqs. (13.277), (13.281)–(13.282): the residual viscosity of the structure-function model,
`ν_r = Δ̄q_r` with `q_r = c_qF̄₂^{1/2}` and `F̄₂ = (4πΔ̄²)⁻¹∮|Ū(x + r) − Ū(x)|² dS(Δ̄)`. -/
def structureFnModel (cq F2 Δ : ℝ) : ℝ := Δ * (cq * Real.sqrt F2)

/-- Eqs. (13.285)–(13.286): the one-equation model `ε_r = C_εk_r^{3/2}/Δ`, `ν_r = C_νk_r^{1/2}Δ`. -/
def oneEquationModel (Cε Cν kr Δ : ℝ) : ℝ × ℝ := (Cε * kr ^ (3 / 2 : ℝ) / Δ, Cν * Real.sqrt kr * Δ)

/-- Eqs. (13.288) and (13.290): with `C = 1.5`, `(3C/2)^{−3/2} = 8/27`, so
`C_ε = π(3C/2)^{−3/2} = 8π/27 ≈ 0.93` and `C_ν = (3C/2)^{−3/2}/π = 8/(27π) ≈ 0.094`. -/
theorem one_equation_constants :
    ((3 / 2 * 1.5 : ℝ) ^ (-(3 / 2 : ℝ)) = 8 / 27) ∧
      0.93 < 8 * π / 27 ∧ 8 * π / 27 < 0.94 ∧ 0.094 < 8 / (27 * π) ∧ 8 / (27 * π) < 0.095 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hpos : 0 < π := Real.pi_pos
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · have e : (3 / 2 * 1.5 : ℝ) = (1.5 : ℝ) ^ ((2 : ℕ) : ℝ) := by norm_num
    rw [e, ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- Eq. (13.289): `ε ≈ P_r = ν_rS̄² ≈ C_νΔk_r^{1/2}S̄²` (with `ν_r = C_νk_r^{1/2}Δ`). -/
theorem one_equation_production (Cν kr Δ S : ℝ) :
    Cν * Real.sqrt kr * Δ * S ^ 2 = Cν * Δ * Real.sqrt kr * S ^ 2 := by
  ring

/-- Eq. (13.292): the numerical dissipation `ε_num ≡ −τʰᵢⱼS̄ᵢⱼ` of an implicit residual stress. -/
def numericalDissipation (τh S : Ten) : ℝ := residualProduction τh S

end PopeTF.Ch13
