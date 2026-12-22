import PopeTF.Ch06.Fourier
import PopeTF.Ch06.Isotropic
import PopeTF.Ch06.Spectra

/-!
# Fourier modes, spherical shells and one-dimensional spectra (Pope, Sections 6.2–6.7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Spectra in wavenumber space: the Taylor series of the triple correlation and the
vortex-stretching correlation, conjugate symmetry and triad interactions of Fourier modes, the
velocity-spectrum tensor of a periodic field, continuous spectra and integration over spherical
shells, the spectrum at low wavenumbers, one-dimensional spectra and wavenumber ranges,
criteria for local isotropy in shear flows, and the contribution of the tails of the PDF to
the velocity-derivative moments.

## Main results

* `odd_taylor` — the longitudinal triple correlation `k̄(r)` is odd, so `k̄(0) = 0`, `k̄′` is
  even and `k̄″(0) = 0`, Eq. (6.74).
* `Hiso_vorticity_stretching`, `skewness_vorticity` — the vortex-stretching correlation
  `⟨ωᵢωⱼ∂uᵢ/∂xⱼ⟩ = −(35/2)a₁` and its relation to the velocity-derivative skewness,
  Eqs. (6.84), (6.100).
* `fourierCoeff3_conj` — `ĝ(−κ) = ĝ*(κ)` for a real field, Eqs. (6.114), (6.121) (conjugate
  symmetry).
* `triad_conv`, `IsSpectralNSConv`, `triad_initial` — the convolution sum of a product of
  Fourier series, the Navier–Stokes equations in wavenumber space, and a single triad,
  Eqs. (6.145)–(6.148).
* `specTensorAction`, `specTensor_correlation`, `specTensor_reynolds`,
  `kinetic_energy_modes` — the velocity-spectrum tensor of a periodic field and its properties,
  Eqs. (6.153)–(6.157), (6.159).
* `fourier_sum_deriv`, `dissipation_modes` — `ε = ∑_κ 2νκ²Ê(κ)` from the Fourier series of the
  correlation, Eq. (6.160).
* `mode_energy_equation`, `transferRate` — the energy equation `dÊ/dt = T − 2νκ²Ê` of a mode and
  the transfer `T(κ)`, Eqs. (6.161)–(6.162).
* `box_average_correlation`, `coefficient_product` — the two-point correlation of a periodic
  field in terms of its Fourier coefficients, Eqs. (6.164)–(6.168).
* `specTensorFT`, `correlationFT`, `reynolds_from_spectrum`, `spectralDissipation` — the
  velocity-spectrum tensor as the Fourier transform of the correlation, the Reynolds stresses
  and the dissipation, Eqs. (6.178)–(6.180), (6.185), (6.187).
* `radial_integral`, `shell_integrals` — the shell of radius `κ` has area `4πκ²`, and
  `k = ∫₀^∞ E dκ` and `ε = ∫₀^∞ 2νκ²E dκ`, Eqs. (6.189)–(6.191), (6.194) (integration over
  spherical shells).
* `zero_order_vanishes`, `linear_term_vanishes`, `low_wavenumber_spectrum` — the spectrum near
  the origin, `E(κ) ≈ (4/3)πκ⁴·(½Φ⁽²⁾ᵢᵢₖₖ) = (2/3)πκ⁴Φ⁽²⁾ᵢᵢₖₖ` (the printed Eq. (6.199) is twice
  as large), Eqs. (6.198)–(6.199).
* `E11_integrand`, `one_dim_from_tensor`, `transform_unique`, `one_dim_spectrum_from_tensor` —
  one-dimensional spectra from the velocity-spectrum tensor, and
  `E₂₂(κ₁) = 2∫∫Φ₂₂ dκ₂dκ₃` from the two forms of `R₂₂(e₁r₁)` by Fourier inversion,
  Eqs. (6.210), (6.214), (6.219)–(6.220).
* `inertial_range_kη` — the universal equilibrium range and the inertial subrange in terms of
  `κη`, Eqs. (6.236)–(6.238).
* `model_spectrum_energy` — the energy of the model spectrum at very high Reynolds number,
  Eq. (6.250).
* `corrsinParameter`, `shear_isotropy_parameter`, `IsLocallyIsotropicWavenumber`,
  `production_split`, `tailMoment` — criteria and definitions, Eqs. (6.270), (6.274), (6.279),
  (6.286)–(6.287), (6.311).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory

/-- Integrals over `(a, ∞)` only see the integrand on `(a, ∞)`. -/
theorem setIntegral_Ioi_congr {f g : ℝ → ℝ} (a : ℝ) (h : ∀ x, a < x → f x = g x) :
    ∫ x in Set.Ioi a, f x = ∫ x in Set.Ioi a, g x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h x hx

/-! ### Two-point correlations and velocity-derivative statistics -/

/-- Eq. (6.74): the longitudinal triple correlation `k̄(r)` is odd, so `k̄(0) = 0`, its
derivative is even and its second derivative vanishes at the origin; with `k̄′(0) = 0` (from
continuity) the Taylor series is `k̄(r) = k̄‴r³/3! + k̄ᵛr⁵/5! + …`. -/
theorem odd_taylor (k : ℝ → ℝ) (hk : ∀ r, k (-r) = -k r) :
    k 0 = 0 ∧ (∀ r, deriv k (-r) = deriv k r) ∧ deriv (deriv k) 0 = 0 := by
  have h0 : k 0 = 0 := by
    have := hk 0
    rw [neg_zero] at this
    linarith
  have heven : ∀ r, deriv k (-r) = deriv k r := by
    intro r
    have h1 : deriv (fun x => k (-x)) r = -deriv k (-r) := deriv_comp_neg k r
    have h2 : (fun x => k (-x)) = fun x => -k x := funext hk
    rw [h2, deriv.neg] at h1
    linarith
  have hodd : ∀ r, deriv (deriv k) (-r) = -deriv (deriv k) r := by
    intro r
    have h1 : deriv (fun x => deriv k (-x)) r = -deriv (deriv k) (-r) :=
      deriv_comp_neg (deriv k) r
    have h2 : (fun x => deriv k (-x)) = deriv k := funext heven
    rw [h2] at h1
    linarith
  refine ⟨h0, heven, ?_⟩
  have := hodd 0
  rw [neg_zero] at this
  linarith

set_option maxHeartbeats 4000000 in
/-- Eq. (6.100): with the isotropic sixth-order tensor (6.95) and the relations (6.96)–(6.98),
the vortex-stretching correlation is `⟨ωᵢωⱼ∂uᵢ/∂xⱼ⟩ = εᵢₚq εⱼᵣₛ H_qsipᵣⱼ = −(35/2)a₁`
(`ωᵢ = εᵢₚq∂u_q/∂xₚ`, `H_qsipᵣⱼ = ⟨(∂u_q/∂xₚ)(∂uₛ/∂xᵣ)(∂uᵢ/∂xⱼ)⟩`). -/
theorem Hiso_vorticity_stretching (a1 a2 a3 a4 a5 : ℝ) (h2 : a2 = -(4 / 3) * a1)
    (h3 : a3 = -(1 / 6) * a1) (h4 : a4 = -(3 / 4) * a1) (h5 : a5 = a1) :
    ∑ i, ∑ j, ∑ p, ∑ q, ∑ r, ∑ s, eps i p q * eps j r s * Hiso a1 a2 a3 a4 a5 q s i p r j
      = -(35 / 2) * a1 := by
  simp only [Fin.sum_univ_three, pope_idx, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    mul_one, neg_mul, mul_neg, neg_neg, neg_zero]
  simp only [Hiso, pope_idx, h2, h3, h4, h5]
  ring

/-- Eq. (6.84): with `⟨(∂u₁/∂x₁)³⟩ = a₁ = S(ε/(15ν))^{3/2}` and Eq. (6.100), the skewness is
related to vortex stretching by `S(ε/(15ν))^{3/2} = −(2/35)⟨ωᵢωⱼ∂uᵢ/∂xⱼ⟩`. -/
theorem skewness_vorticity (a1 X S q : ℝ) (hX : X = -(35 / 2) * a1)
    (hS : a1 = S * (q * Real.sqrt q)) : S * (q * Real.sqrt q) = -(2 / 35) * X := by
  rw [hX, ← hS]
  ring

/-! ### Fourier modes -/

/-- Conjugation commutes with interval integrals. -/
theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, starRingEnd ℂ (f x) = starRingEnd ℂ (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- Eqs. (6.114) and (6.121): the Fourier coefficients of a real field satisfy conjugate
symmetry, `ĝ(−κ) = ĝ*(κ)`. -/
theorem fourierCoeff3_conj (L : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Vec) :
    fourierCoeff3 L (fun x1 x2 x3 => (g x1 x2 x3 : ℂ)) (-κ)
      = starRingEnd ℂ (fourierCoeff3 L (fun x1 x2 x3 => (g x1 x2 x3 : ℂ)) κ) := by
  simp only [fourierCoeff3, map_mul, map_pow, map_div₀, map_one, Complex.conj_ofReal,
    ← intervalIntegral_conj, ← Complex.exp_conj, map_neg, Complex.conj_I, Pi.neg_apply]
  congr 1
  refine intervalIntegral.integral_congr fun x3 _ => ?_
  refine intervalIntegral.integral_congr fun x2 _ => ?_
  refine intervalIntegral.integral_congr fun x1 _ => ?_
  beta_reduce
  congr 2
  push_cast
  ring

/-- Eq. (6.145): the coefficient of `e^{iκ·x}` in a product of Fourier series,
`∑_{κ′,κ″} δ_{κ,κ′+κ″}f(κ′)g(κ″) = ∑_{κ′} f(κ′)g(κ − κ′)` (the convolution). -/
def convSum (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ) (f g : (Fin 3 → ℤ) → ℂ) : ℂ :=
  ∑ p ∈ S, if n - p ∈ S then f p * g (n - p) else 0

/-- Eq. (6.145): the triad sum is the convolution. -/
theorem triad_conv (S : Finset (Fin 3 → ℤ)) (n : Fin 3 → ℤ) (f g : (Fin 3 → ℤ) → ℂ) :
    ∑ p ∈ S, ∑ q ∈ S, (if n = p + q then f p * g q else 0) = convSum S n f g := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ∀ q, (n = p + q) ↔ (q = n - p) := fun q =>
    ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  simp only [h]
  rw [Finset.sum_ite_eq']

/-- Eq. (6.146): the Navier–Stokes equations in wavenumber space,
`(d/dt + νκ²)ûⱼ(κ) = −iκ_ℓPⱼₖ(κ)∑_{κ′} ûₖ(κ′)û_ℓ(κ − κ′)`, for the modes `κ = κ₀n`, `n ∈ S`. -/
def IsSpectralNSConv (S : Finset (Fin 3 → ℤ)) (L ν : ℝ) (u : ℝ → (Fin 3 → ℤ) → Fin 3 → ℂ) :
    Prop :=
  ∀ t, ∀ n ∈ S, ∀ j, HasDerivAt (fun t => u t n j)
    (-((ν * nsq (waveVec L n) : ℝ) : ℂ) * u t n j
      - Complex.I * ∑ l, ∑ k, ((waveVec L n l : ℝ) : ℂ) * (proj (waveVec L n) j k : ℂ)
        * convSum S n (fun p => u t p k) (fun q => u t q l)) t

/-- Exercise 6.17, Eqs. (6.147)–(6.148): if the only modes are `±κa`, `±κb`, `±κc` with
`κa + κb + κc = 0` (and the only triads giving `κa` are `(−κb, −κc)` and `(−κc, −κb)`), the
convolution at `κa` is `f(−κb)g(−κc) + f(−κc)g(−κb)`; with `û(−κ) = û*(κ)` this is the
term `b*ₖc*ₗ + c*ₖb*ₗ` of Eq. (6.148). -/
theorem triad_initial (S : Finset (Fin 3 → ℤ)) (a b c : Fin 3 → ℤ) (habc : a + b + c = 0)
    (hpairs : ∀ p ∈ S, ∀ q ∈ S, a = p + q → (p = -b ∧ q = -c) ∨ (p = -c ∧ q = -b))
    (hb : -b ∈ S) (hc : -c ∈ S) (hbc : b ≠ c) (f g : (Fin 3 → ℤ) → ℂ) :
    ∑ p ∈ S, ∑ q ∈ S, (if a = p + q then f p * g q else 0)
      = f (-b) * g (-c) + f (-c) * g (-b) := by
  rw [triad_conv]
  unfold convSum
  have hbc' : -b ≠ -c := fun h => hbc (neg_injective h)
  have e1 : a - -b = -c := by
    rw [sub_neg_eq_add]
    exact eq_neg_of_add_eq_zero_left habc
  have e2 : a - -c = -b := by
    rw [sub_neg_eq_add]
    have : a + c + b = 0 := by rw [add_right_comm]; exact habc
    exact eq_neg_of_add_eq_zero_left this
  rw [Finset.sum_eq_add_of_mem (-b) (-c) hb hc hbc', e1, e2, if_pos hc, if_pos hb]
  intro p hp hne
  rw [if_neg]
  intro hm
  rcases hpairs p hp (a - p) hm (by abel) with ⟨h, -⟩ | ⟨h, -⟩
  · exact hne.1 h
  · exact hne.2 h

/-! ### The velocity-spectrum tensor of a periodic field -/

/-- Eq. (6.155): the velocity-spectrum tensor of a periodic field,
`Φᵢⱼ(κ̄) = ∑_κ δ(κ̄ − κ)R̂ᵢⱼ(κ)`, through its action `∫ Φᵢⱼ(κ̄)h(κ̄) dκ̄ = ∑_κ R̂ᵢⱼ(κ)h(κ)`. -/
def specTensorAction (S : Finset (Fin 3 → ℤ)) (L : ℝ) (Rh : (Fin 3 → ℤ) → ℂ)
    (h : Vec → ℂ) : ℂ :=
  ∑ n ∈ S, Rh n * h (waveVec L n)

/-- Eqs. (6.153)–(6.154) and (6.156): with the Fourier coefficients `R̂ᵢⱼ(κ) = F_κ{Rᵢⱼ}` of the
two-point correlation, `Rᵢⱼ(r) = ∑_κ R̂ᵢⱼ(κ)e^{iκ·r} = ∫ Φᵢⱼ(κ̄)e^{iκ̄·r} dκ̄`. -/
theorem specTensor_correlation (S : Finset (Fin 3 → ℤ)) (L : ℝ) (Rh : (Fin 3 → ℤ) → ℂ)
    (r : Vec) :
    specTensorAction S L Rh (fun κ => Complex.exp (Complex.I * (dot κ r : ℝ)))
      = fourierSum3 S L Rh r := rfl

/-- Eq. (6.157): `⟨uᵢuⱼ⟩ = Rᵢⱼ(0) = ∑_κ R̂ᵢⱼ(κ) = ∫ Φᵢⱼ(κ̄) dκ̄`. -/
theorem specTensor_reynolds (S : Finset (Fin 3 → ℤ)) (L : ℝ) (Rh : (Fin 3 → ℤ) → ℂ) :
    fourierSum3 S L Rh 0 = ∑ n ∈ S, Rh n ∧
      specTensorAction S L Rh (fun _ => 1) = ∑ n ∈ S, Rh n := by
  constructor
  · simp [fourierSum3, dot]
  · simp [specTensorAction]

/-- Eqs. (6.158)–(6.159): with `Ê(κ) = ½R̂ᵢᵢ(κ)`, the kinetic energy is
`k = ½⟨uᵢuᵢ⟩ = ∑_κ Ê(κ) = ∫ ½Φᵢᵢ(κ̄) dκ̄`. -/
theorem kinetic_energy_modes (S : Finset (Fin 3 → ℤ)) (L : ℝ) (Rh : Fin 3 → (Fin 3 → ℤ) → ℂ) :
    1 / 2 * ∑ i, specTensorAction S L (Rh i) (fun _ => 1)
      = ∑ n ∈ S, 1 / 2 * ∑ i, Rh i n := by
  simp only [specTensorAction, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The derivative of a finite Fourier series term by term:
`d/ds ∑ₙ Rₙe^{iκₙs} = ∑ₙ Rₙ(iκₙ)e^{iκₙs}`. -/
theorem fourier_sum_deriv {ι : Type*} (S : Finset ι) (R : ι → ℂ) (κ : ι → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ n ∈ S, R n * Complex.exp (Complex.I * κ n * s))
      (∑ n ∈ S, R n * (Complex.I * κ n) * Complex.exp (Complex.I * κ n * r)) r := by
  have h : ∀ n ∈ S, HasDerivAt (fun s : ℝ => R n * Complex.exp (Complex.I * κ n * s))
      (R n * (Complex.I * κ n) * Complex.exp (Complex.I * κ n * r)) r := by
    intro n _
    have h1 := (Prob.hasDerivAt_mode (Complex.I * κ n) r).const_mul (R n)
    rw [← mul_assoc] at h1
    exact h1
  exact HasDerivAt.sum h

/-- Eq. (6.160) (along each coordinate direction): differentiating the series
`R(r) = ∑ₙ R̂ₙe^{iκₙr}` twice gives `−d²R/dr²(0) = ∑ₙ κₙ²R̂ₙ`, so that
`ε = −ν∂²Rⱼⱼ/∂r_k∂r_k(0) = ∑_κ 2νκ²Ê(κ)`. -/
theorem dissipation_modes {ι : Type*} (S : Finset ι) (R : ι → ℂ) (κ : ι → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ n ∈ S, R n * (Complex.I * κ n)
        * Complex.exp (Complex.I * κ n * s))
      (-∑ n ∈ S, ((κ n ^ 2 : ℝ) : ℂ) * R n) 0 := by
  have h := fourier_sum_deriv S (fun n => R n * (Complex.I * κ n)) κ 0
  refine h.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  linear_combination (R n * (κ n : ℂ) ^ 2) * Complex.I_mul_I

/-- Eq. (6.161): if `dûⱼ/dt = −νκ²ûⱼ + Nⱼ` (with `c = νκ²`), the mode energy
`Ê = ½û*ⱼûⱼ` evolves by `dÊ/dt = T − 2νκ²Ê` with `T = ½(û*ⱼNⱼ + ûⱼN*ⱼ)`. -/
theorem mode_energy_equation (u N : Fin 3 → ℝ → ℂ) (c t : ℝ)
    (hu : ∀ j, HasDerivAt (u j) (-(c : ℂ) * u j t + N j t) t) :
    HasDerivAt (fun s => 1 / 2 * ∑ j, star (u j s) * u j s)
      (1 / 2 * ∑ j, (star (u j t) * N j t + u j t * star (N j t))
        - 2 * c * (1 / 2 * ∑ j, star (u j t) * u j t)) t := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun s => star (u j s) * u j s)
      (star (-(c : ℂ) * u j t + N j t) * u j t + star (u j t) * (-(c : ℂ) * u j t + N j t)) t :=
    fun j _ => (hu j).star.mul (hu j)
  have hs := (HasDerivAt.sum h).const_mul (1 / 2 : ℂ)
  refine hs.congr_deriv ?_
  simp only [Fin.sum_univ_three, star_add, star_mul', star_neg, Complex.star_def, map_add,
    map_mul, map_neg, Complex.conj_ofReal]
  ring

/-- Eq. (6.162): the transfer `T(κ) = κ_ℓPⱼₖ(κ)ℜ{i∑_{κ′} ûⱼ(κ)û*ₖ(κ′)û*_ℓ(κ − κ′)}`. -/
def transferRate (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (n : Fin 3 → ℤ) : ℝ :=
  ∑ l, ∑ j, ∑ k, waveVec L n l * proj (waveVec L n) j k
    * (Complex.I * ∑ p ∈ S, if n - p ∈ S then
        u n j * starRingEnd ℂ (u p k) * starRingEnd ℂ (u (n - p) l) else 0).re

/-- Eq. (6.164) (in one dimension): the product of two Fourier coefficients is the double box
integral `F_{κ′}{u}F_κ{v} = L⁻²∫∫ u(x′)v(x)e^{−i(κ′x′+κx)} dx′ dx`. -/
theorem coefficient_product (L : ℝ) (u v : ℝ → ℂ) (k1 k2 : ℝ) :
    (1 / (L : ℂ) * ∫ x' in (0 : ℝ)..L, u x' * Complex.exp (-(Complex.I * k1 * x')))
        * (1 / (L : ℂ) * ∫ x in (0 : ℝ)..L, v x * Complex.exp (-(Complex.I * k2 * x)))
      = 1 / (L : ℂ) ^ 2 * ∫ x' in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L,
          u x' * v x * Complex.exp (-(Complex.I * (k1 * x' + k2 * x))) := by
  have e : ∀ x' : ℝ,
      (∫ x in (0 : ℝ)..L, u x' * v x * Complex.exp (-(Complex.I * (k1 * x' + k2 * x))))
      = u x' * Complex.exp (-(Complex.I * k1 * x'))
        * ∫ x in (0 : ℝ)..L, v x * Complex.exp (-(Complex.I * k2 * x)) := by
    intro x'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [show -(Complex.I * (k1 * x' + k2 * x)) = -(Complex.I * k1 * x') + -(Complex.I * k2 * x)
      by ring, Complex.exp_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_mul_const]
  ring

/-- Exercise 6.19, Eqs. (6.166)–(6.168) (in one dimension): for the series
`u(x) = ∑ₙ cₙe^{iκₙx}` and `v(x) = ∑ₘ dₘe^{iκₘx}` (`κₙ = 2πn/L`), the box average of
`u*(x)v(x + r)` is `∑_κ e^{iκr}c*(κ)d(κ)` (by orthogonality, Eq. (6.111)); for a homogeneous
field this is the two-point correlation `Rᵢⱼ(r) = ∑_κ e^{iκ·r}û*ᵢ(κ)ûⱼ(κ)`, whose Fourier
coefficients are `R̂ᵢⱼ = û*ᵢûⱼ` (Eq. (6.153)). -/
theorem box_average_correlation (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c d : ℤ → ℂ) (r : ℝ) :
    1 / (L : ℂ) * ∫ x in (0 : ℝ)..L,
        starRingEnd ℂ (∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n / L * x))
          * ∑ m ∈ S, d m * Complex.exp (2 * π * Complex.I * m / L * ((x + r : ℝ) : ℂ))
      = ∑ n ∈ S, starRingEnd ℂ (c n) * d n * Complex.exp (2 * π * Complex.I * n / L * r) := by
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hconj : ∀ (n : ℤ) (x : ℝ), starRingEnd ℂ (Complex.exp (2 * π * Complex.I * n / L * x))
      = Complex.exp (-(2 * π * Complex.I * n / L * x)) := by
    intro n x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      map_ofNat]
    ring
  have e : ∀ x : ℝ, starRingEnd ℂ (∑ n ∈ S, c n * Complex.exp (2 * π * Complex.I * n / L * x))
        * ∑ m ∈ S, d m * Complex.exp (2 * π * Complex.I * m / L * ((x + r : ℝ) : ℂ))
      = ∑ n ∈ S, ∑ m ∈ S, (starRingEnd ℂ (c n) * d m
          * Complex.exp (2 * π * Complex.I * m / L * r))
          * Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x) := by
    intro x
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hconj]
    have h1 : Complex.exp (2 * π * Complex.I * m / L * ((x + r : ℝ) : ℂ))
        = Complex.exp (2 * π * Complex.I * m / L * r) * Complex.exp (2 * π * Complex.I * m / L * x)
      := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x)
        = Complex.exp (-(2 * π * Complex.I * n / L * x))
          * Complex.exp (2 * π * Complex.I * m / L * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    ring
  have hint : ∀ (n m : ℤ), IntervalIntegrable (fun x : ℝ => (starRingEnd ℂ (c n) * d m
      * Complex.exp (2 * π * Complex.I * m / L * r))
      * Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x)) volume 0 L := by
    intro n m
    exact (by fun_prop : Continuous fun x : ℝ => (starRingEnd ℂ (c n) * d m
      * Complex.exp (2 * π * Complex.I * m / L * r))
      * Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x)).intervalIntegrable 0 L
  simp only [e]
  have hsum : ∀ n : ℤ, IntervalIntegrable (fun x : ℝ => ∑ m ∈ S, (starRingEnd ℂ (c n) * d m
      * Complex.exp (2 * π * Complex.I * m / L * r))
      * Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x)) volume 0 L := by
    intro n
    have h := IntervalIntegrable.sum S (fun m _ => hint n m)
    simpa only [Finset.sum_fn] using h
  rw [intervalIntegral.integral_finset_sum (fun n _ => hsum n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finset_sum (fun m _ => hint n m), Finset.mul_sum]
  have hterm : ∀ m ∈ S, 1 / (L : ℂ) * ∫ x in (0 : ℝ)..L, (starRingEnd ℂ (c n) * d m
        * Complex.exp (2 * π * Complex.I * m / L * r))
        * Complex.exp (2 * π * Complex.I * ((m - n : ℤ) : ℂ) / L * x)
      = if n = m then starRingEnd ℂ (c n) * d m * Complex.exp (2 * π * Complex.I * m / L * r)
        else 0 := by
    intro m _
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      Appendix.fourier_mode_average L hL m n]
    by_cases h : n = m
    · rw [if_pos h.symm, if_pos h]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S n, if_pos hn]

/-! ### Continuous spectra and spherical shells -/

/-- Eqs. (6.179)–(6.180): the velocity-spectrum tensor is the Fourier transform of the two-point
correlation, `Φᵢⱼ(κ) = (2π)⁻³∫ Rᵢⱼ(r)e^{−iκ·r} dr`. -/
def specTensorFT (R : Vec → ℂ) (κ : Vec) : ℂ :=
  1 / (2 * π) ^ 3 * ∫ r, R r * Complex.exp (-(Complex.I * (dot κ r : ℝ)))

/-- Eq. (6.180): the inverse transform `Rᵢⱼ(r) = ∫ Φᵢⱼ(κ)e^{iκ·r} dκ`. -/
def correlationFT (Φ : Vec → ℂ) (r : Vec) : ℂ :=
  ∫ κ, Φ κ * Complex.exp (Complex.I * (dot κ r : ℝ))

/-- Eq. (6.185): `⟨uᵢuⱼ⟩ = Rᵢⱼ(0) = ∫ Φᵢⱼ(κ) dκ`. -/
theorem reynolds_from_spectrum (Φ : Vec → ℂ) : correlationFT Φ 0 = ∫ κ, Φ κ := by
  simp [correlationFT, dot]

/-- Eqs. (6.178) and (6.187): the dissipation `ε = ∫ 2ν|κ|²·½Φᵢᵢ(κ) dκ`. -/
def spectralDissipation (ν : ℝ) (Φii : Vec → ℝ) : ℝ := ∫ κ, 2 * ν * nsq κ * (1 / 2 * Φii κ)

/-- Eq. (6.194) in integrated form: integration over spherical shells in three-dimensional
wavenumber space, for a radial integrand, `∫ f(|κ|) dκ = ∫₀^∞ 4πκ²f(κ) dκ` (the shell of radius
`κ` has area `∮dS = 4πκ²`). -/
theorem radial_integral (f : ℝ → ℝ) :
    ∫ κ : EuclideanSpace ℝ (Fin 3), f ‖κ‖ = ∫ r in Set.Ioi (0 : ℝ), 4 * π * r ^ 2 * f r := by
  have hΓ : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt π := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = 4 / 3 * π := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
    rw [hΓ, ENNReal.toReal_ofReal (by positivity), div_eq_iff (by positivity),
      show Real.sqrt π ^ 3 = Real.sqrt π ^ 2 * Real.sqrt π by ring, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [integral_fun_norm_addHaar volume f, hball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat]
  have e : (fun r : ℝ => 4 * π * r ^ 2 * f r) = fun r => (4 * π) * (r ^ 2 * f r) := by
    funext r
    ring
  rw [e, integral_mul_left]
  ring

/-- Eqs. (6.189)–(6.191): in isotropic turbulence `½Φᵢᵢ(κ) = E(|κ|)/(4π|κ|²)` (so that the
integral of `½Φᵢᵢ` over the shell of radius `κ` is `E(κ)`, Eq. (6.189)); integrating over
spherical shells, `k = ∫ ½Φᵢᵢ dκ = ∫₀^∞ E(κ) dκ` (6.190) and
`ε = ∫ 2ν|κ|²·½Φᵢᵢ dκ = ∫₀^∞ 2νκ²E(κ) dκ` (6.191). -/
theorem shell_integrals (E : ℝ → ℝ) (ν : ℝ) :
    ∫ κ : EuclideanSpace ℝ (Fin 3), E ‖κ‖ / (4 * π * ‖κ‖ ^ 2)
        = ∫ r in Set.Ioi (0 : ℝ), E r ∧
      ∫ κ : EuclideanSpace ℝ (Fin 3), 2 * ν * ‖κ‖ ^ 2 * (E ‖κ‖ / (4 * π * ‖κ‖ ^ 2))
        = ∫ r in Set.Ioi (0 : ℝ), 2 * ν * r ^ 2 * E r := by
  have hπ := Real.pi_pos.ne'
  constructor
  · rw [radial_integral (fun r => E r / (4 * π * r ^ 2))]
    refine setIntegral_Ioi_congr 0 fun r hr => ?_
    have := hr.ne'
    field_ring
  · rw [radial_integral (fun r => 2 * ν * r ^ 2 * (E r / (4 * π * r ^ 2)))]
    refine setIntegral_Ioi_congr 0 fun r hr => ?_
    have := hr.ne'
    field_ring

/-- Exercise 6.26, Eq. (6.198): incompressibility `κᵢΦᵢⱼ(κ) = 0` applied to the zeroth-order
term of the expansion `Φᵢⱼ(κ) = Φ⁽⁰⁾ᵢⱼ + …` forces `Φ⁽⁰⁾ᵢⱼ = 0`. -/
theorem zero_order_vanishes (Φ0 : Ten) (h : ∀ κ : Vec, ∀ j, ∑ i, κ i * Φ0 i j = 0) :
    Φ0 = 0 := by
  ext i j
  have := h (fun l => kd l i) j
  simp only [Fin.sum_univ_three] at this
  fin_cases i <;> simpa [pope_idx] using this

/-- Exercise 6.26, Eq. (6.198): positive semi-definiteness kills the linear term. If
`at + bt² ≥ 0` for all `t` (a component `vᵢΦᵢⱼvⱼ` along the ray `κ = te`), then `a = 0`. -/
theorem linear_term_vanishes (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2) : a = 0 := by
  have hc : 0 < |b| + 1 := by positivity
  have h1 := h (-a / (|b| + 1))
  have h2 : a * (-a / (|b| + 1)) + b * (-a / (|b| + 1)) ^ 2
      = a ^ 2 * (b - (|b| + 1)) / (|b| + 1) ^ 2 := by
    have := hc.ne'
    field_ring
  rw [h2, le_div_iff₀ (by positivity), zero_mul] at h1
  have h3 : b - (|b| + 1) ≤ -1 := by linarith [le_abs_self b]
  have h4 : a ^ 2 * (b - (|b| + 1)) ≤ -a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a)]
  have ha2 : a ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg a)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp ha2

/-- Exercise 6.26, Eq. (6.199): with `Φᵢⱼ(κ) ≈ Φ⁽²⁾ᵢⱼₖₗκₖκₗ` near the origin, the shell average
of `κₖκₗ` over `|κ| = κ` is isotropic, `aδₖₗ`, with trace `κ²` (so `a = κ²/3`); hence
`E(κ) = 4πκ²·½Φ⁽²⁾ᵢᵢₖₗ⟨κₖκₗ⟩ = (4/3)πκ⁴·(½Φ⁽²⁾ᵢᵢₖₖ)`. This is `(2/3)πκ⁴Φ⁽²⁾ᵢᵢₖₖ`. The printed
Eq. (6.199), `(4/3)πκ⁴Φ⁽²⁾ᵢⱼₖₖ`, has the index typo `ijkk` for `iikk` and is too large by a
factor 2: it drops the `½` of `E = ∮½Φᵢᵢ dS`, Eq. (6.188). This is not on Pope's list of
corrections (see the corrigendum in the README). -/
theorem low_wavenumber_spectrum (Φ2 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Ten) (κ a : ℝ)
    (hiso : ∀ k l, A k l = a * kd k l) (htr : ∑ k, A k k = κ ^ 2) :
    4 * π * κ ^ 2 * (1 / 2 * ∑ i, ∑ k, ∑ l, Φ2 i i k l * A k l)
      = 4 / 3 * π * κ ^ 4 * (1 / 2 * ∑ i, ∑ k, Φ2 i i k k) := by
  have ha : a = κ ^ 2 / 3 := by
    simp only [hiso, Fin.sum_univ_three, pope_idx] at htr
    linarith
  simp only [hiso, ha, Fin.sum_univ_three, pope_idx]
  ring

/-! ### One-dimensional spectra and wavenumber ranges -/

/-- Eq. (6.214): with the isotropic spectrum tensor (6.193),
`2Φ₁₁(κ) = E(κ)/(2πκ²)(1 − κ₁²/κ²)`, the integrand of `E₁₁(κ₁) = 2∫∫Φ₁₁ dκ₂dκ₃`. -/
theorem E11_integrand (E κ κ1 : ℝ) :
    2 * (E / (4 * π * κ ^ 2) * (1 - κ1 ^ 2 / κ ^ 2)) = E / (2 * π * κ ^ 2) * (1 - κ1 ^ 2 / κ ^ 2)
    := by
  have hπ := Real.pi_pos.ne'
  by_cases hκ : κ = 0
  · subst hκ
    simp
  · field_ring

/-- Exercise 6.27, Eqs. (6.219)–(6.220): at `r = e₁r₁` the Fourier factor depends only on `κ₁`,
so `R₂₂(e₁r₁) = ∫(∫∫Φ₂₂ dκ₂dκ₃)e^{iκ₁r₁} dκ₁` (6.219); and with `E₂₂(κ₁) = 2∫∫Φ₂₂ dκ₂dκ₃`
(Eq. (6.210), taken here as a hypothesis; `one_dim_spectrum_from_tensor` derives it),
`R₂₂(e₁r₁) = ∫ ½E₂₂(κ₁)e^{iκ₁r₁} dκ₁` (6.220), the exponential form of the inversion formula
(6.208). -/
theorem one_dim_from_tensor (Φ22 : ℝ → ℝ → ℝ → ℂ) (E22 : ℝ → ℂ)
    (hE : ∀ κ1, E22 κ1 = 2 * ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3) (r1 : ℝ) :
    ∫ κ1 : ℝ, ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3 * Complex.exp (Complex.I * (κ1 * r1 : ℝ))
      = ∫ κ1 : ℝ, 1 / 2 * E22 κ1 * Complex.exp (Complex.I * (κ1 * r1 : ℝ)) := by
  congr 1
  funext κ1
  rw [hE]
  have e : ∀ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3 * Complex.exp (Complex.I * (κ1 * r1 : ℝ))
      = (∫ κ3 : ℝ, Φ22 κ1 κ2 κ3) * Complex.exp (Complex.I * (κ1 * r1 : ℝ)) :=
    fun κ2 => integral_mul_right _ _
  simp only [e]
  rw [integral_mul_right]
  ring

/-- A function is determined by its transform: if `F` and `G` are continuous and integrable on
`ℝ`, with integrable Fourier transforms, and `∫ F(κ)e^{iκr} dκ = ∫ G(κ)e^{iκr} dκ` for every
`r`, then `F = G` (Mathlib's Fourier inversion theorem, for its transform
`𝓕f(w) = ∫ f(κ)e^{−2πiκw} dκ`). -/
theorem transform_unique {F G : ℝ → ℂ} (hFc : Continuous F) (hGc : Continuous G)
    (hFi : Integrable F) (hGi : Integrable G) (hFt : Integrable (Real.fourierIntegral F))
    (hGt : Integrable (Real.fourierIntegral G))
    (h : ∀ r : ℝ, ∫ κ : ℝ, F κ * Complex.exp (Complex.I * (κ * r : ℝ))
      = ∫ κ : ℝ, G κ * Complex.exp (Complex.I * (κ * r : ℝ))) : F = G := by
  have e : ∀ (H : ℝ → ℂ) (w : ℝ), Real.fourierIntegral H w
      = ∫ κ : ℝ, H κ * Complex.exp (Complex.I * (κ * (-2 * π * w) : ℝ)) := by
    intro H w
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
    congr 1
    funext κ
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hFG : Real.fourierIntegral F = Real.fourierIntegral G := by
    funext w
    rw [e F w, e G w]
    exact h (-2 * π * w)
  calc F = Real.fourierIntegralInv (Real.fourierIntegral F) :=
        (hFc.fourier_inversion hFi hFt).symm
    _ = Real.fourierIntegralInv (Real.fourierIntegral G) := by rw [hFG]
    _ = G := hGc.fourier_inversion hGi hGt

/-- Exercise 6.27, Eq. (6.210): if `R₂₂(e₁r₁) = ∫(∫∫Φ₂₂ dκ₂dκ₃)e^{iκ₁r₁} dκ₁` (Eq. (6.219)) and
`R₂₂(e₁r₁) = ∫ ½E₂₂(κ₁)e^{iκ₁r₁} dκ₁` (Eq. (6.220)) for every `r₁`, then
`E₂₂(κ₁) = 2∫∫Φ₂₂ dκ₂dκ₃`. Comparing the two transforms uses the Fourier inversion theorem
(`transform_unique`), so `E₂₂` and `∫∫Φ₂₂ dκ₂dκ₃` are taken continuous and integrable, with
integrable Fourier transforms. -/
theorem one_dim_spectrum_from_tensor (Φ22 : ℝ → ℝ → ℝ → ℂ) (E22 R22 : ℝ → ℂ)
    (hc : Continuous fun κ1 => ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3) (hcE : Continuous E22)
    (hi : Integrable fun κ1 => ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3) (hiE : Integrable E22)
    (ht : Integrable (Real.fourierIntegral fun κ1 => ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3))
    (htE : Integrable (Real.fourierIntegral E22))
    (h219 : ∀ r1 : ℝ, R22 r1 = ∫ κ1 : ℝ, (∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3)
      * Complex.exp (Complex.I * (κ1 * r1 : ℝ)))
    (h220 : ∀ r1 : ℝ,
      R22 r1 = ∫ κ1 : ℝ, 1 / 2 * E22 κ1 * Complex.exp (Complex.I * (κ1 * r1 : ℝ)))
    (κ1 : ℝ) : E22 κ1 = 2 * ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3 := by
  have hlin : Real.fourierIntegral (fun κ => 1 / 2 * E22 κ)
      = fun w => 1 / 2 * Real.fourierIntegral E22 w := by
    funext w
    rw [Real.fourierIntegral_real_eq_integral_exp_smul,
      Real.fourierIntegral_real_eq_integral_exp_smul, ← integral_mul_left]
    congr 1
    funext κ
    simp only [smul_eq_mul]
    ring
  have hht : Integrable (Real.fourierIntegral fun κ => 1 / 2 * E22 κ) := by
    rw [hlin]
    exact htE.const_mul _
  have huniq := transform_unique (F := fun κ => 1 / 2 * E22 κ)
    (G := fun κ1 => ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3) (continuous_const.mul hcE) hc
    (hiE.const_mul _) hi hht ht (fun r => by beta_reduce; rw [← h220 r, h219 r])
  have h1 : 1 / 2 * E22 κ1 = ∫ κ2 : ℝ, ∫ κ3 : ℝ, Φ22 κ1 κ2 κ3 := congrFun huniq κ1
  rw [← h1]
  ring

/-- Eqs. (6.236)–(6.238): in terms of `κη` the ranges of Fig. 6.12 are: the universal
equilibrium range `κ > κ_EI = 2π/ℓ_EI` is `κη > 2πη/ℓ_EI` (6.236), and the inertial subrange
`κ_EI < κ < κ_DI` is `κ_EIη < κη < κ_DIη = 2πη/ℓ_DI` (6.237)–(6.238). -/
theorem inertial_range_kη (κ η ℓEI ℓDI : ℝ) (hη : 0 < η) :
    (2 * π / ℓEI < κ ↔ 2 * π * η / ℓEI < κ * η) ∧
      (2 * π / ℓEI < κ ∧ κ < 2 * π / ℓDI ↔
        2 * π / ℓEI * η < κ * η ∧ κ * η < 2 * π * η / ℓDI) := by
  have e1 : 2 * π * η / ℓEI = 2 * π / ℓEI * η := by ring
  have e2 : 2 * π * η / ℓDI = 2 * π / ℓDI * η := by ring
  rw [e1, e2]
  constructor
  · exact (mul_lt_mul_right hη).symm
  · rw [mul_lt_mul_right hη, mul_lt_mul_right hη]

/-- Exercise 6.32, Eq. (6.250): at very high Reynolds number (`f_η = 1`) the integral of the
model spectrum `E = Cε^{2/3}κ^{−5/3}f_L(κL)` is `k = C(εL)^{2/3}∫₀^∞ x^{−5/3}f_L(x) dx`
(substituting `x = κL`). -/
theorem model_spectrum_energy (C ε L : ℝ) (f : ℝ → ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ∫ κ in Set.Ioi (0 : ℝ), C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ) * f (κ * L)
      = C * (ε * L) ^ (2 / 3 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), x ^ (-(5 / 3) : ℝ) * f x := by
  have h : ∫ κ in Set.Ioi (0 : ℝ), (L * κ) ^ (-(5 / 3) : ℝ) * f (L * κ)
      = L⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (-(5 / 3) : ℝ) * f x := by
    have h0 := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ (-(5 / 3) : ℝ) * f x) 0 hL
    rw [mul_zero, smul_eq_mul] at h0
    exact h0
  have hL53 : L ^ (5 / 3 : ℝ) ≠ 0 := by positivity
  have e : ∀ κ : ℝ, 0 < κ → C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ) * f (κ * L)
      = C * ε ^ (2 / 3 : ℝ) * L ^ (5 / 3 : ℝ) * ((L * κ) ^ (-(5 / 3) : ℝ) * f (L * κ)) := by
    intro κ hκ
    rw [Real.mul_rpow hL.le hκ.le, mul_comm L κ, Real.rpow_neg hL.le]
    field_ring
  have e2 : L ^ (5 / 3 : ℝ) * L⁻¹ = L ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.rpow_add hL, Real.rpow_one]
    have := hL.ne'
    field_ring
  rw [setIntegral_Ioi_congr 0 e, integral_mul_left, h, Real.mul_rpow hε.le hL.le, ← e2]
  ring

/-- Eq. (6.270): Corrsin's criterion for the isotropy of the smallest scales, `Sτ_η ≪ 1`
(here: the parameter `Sτ_η`). -/
def corrsinParameter (S τη : ℝ) : ℝ := S * τη

/-- Eqs. (6.271)–(6.274): with `L_S = ε^{1/2}S^{−3/2}` the isotropy criterion at wavenumber
`κ` is `Sτ(κ) = Sκ^{−2/3}ε^{−1/3} = (κL_S)^{−2/3}`; the locally isotropic part of the inertial
subrange is `L_S⁻¹ ≪ κ ≪ η⁻¹` (6.274). -/
theorem shear_isotropy_parameter (S ε κ : ℝ) (hS : 0 < S) (hε : 0 < ε) (hκ : 0 < κ) :
    S * κ ^ (-(2 / 3) : ℝ) * ε ^ (-(1 / 3) : ℝ)
      = (κ * (ε ^ (1 / 2 : ℝ) * S ^ (-(3 / 2) : ℝ))) ^ (-(2 / 3) : ℝ) := by
  rw [Real.mul_rpow hκ.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hε.le, ← Real.rpow_mul hS.le,
    show (1 / 2 : ℝ) * -(2 / 3) = -(1 / 3) by norm_num,
    show -(3 / 2 : ℝ) * -(2 / 3) = 1 by norm_num, Real.rpow_one]
  ring

/-- Eq. (6.279): the criterion `κ₁L_S > 3` (Saddoughi and Veeravalli) for the locally isotropic
part of the spectrum. -/
def IsLocallyIsotropicWavenumber (κ1 LS : ℝ) : Prop := 3 < κ1 * LS

/-- Eqs. (6.285)–(6.287): the production in the wavenumber range `(κa, κb)` is
`P(κa, κb) = ∫_{κa}^{κb} P_κ dκ`, and `P = P(0, ∞) = P(0, κ_EI) + P(κ_EI, ∞)`; if the
anisotropy is confined to the energy-containing range, `P(κ_EI, ∞)/P ≪ 1`. -/
theorem production_split (Pκ : ℝ → ℝ) (κEI κmax : ℝ)
    (h1 : IntervalIntegrable Pκ volume 0 κEI) (h2 : IntervalIntegrable Pκ volume κEI κmax) :
    ∫ κ in (0 : ℝ)..κmax, Pκ κ = (∫ κ in (0 : ℝ)..κEI, Pκ κ) + ∫ κ in κEI..κmax, Pκ κ :=
  (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- Eq. (6.311): the contribution of the tails `|Z| > 5` to the moments,
`M⁽⁵⁾ₙ ≡ 2∫₅^∞ zⁿf_Z(z) dz`. -/
def tailMoment (fZ : ℝ → ℝ) (n : ℕ) : ℝ := 2 * ∫ z in Set.Ioi (5 : ℝ), z ^ n * fZ z

end PopeTF.Ch06
