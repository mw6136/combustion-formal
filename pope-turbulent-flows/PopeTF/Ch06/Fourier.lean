import PopeTF.Ch06.Spectra
import PopeTF.Prob.Spectral
import PopeTF.Appendix.Analysis

/-!
# Fourier modes and velocity spectra (Pope, Sections 6.4–6.5)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Fourier modes in a periodic box and the Fourier coefficients of derivatives, the Navier–Stokes
equations in wavenumber space, the covariance of Fourier coefficients and the isotropic
spectrum tensor, and Taylor's hypothesis of frozen turbulence.

## Main results

* `kappa0`, `waveVec`, `mode_product`, `mode_periodic`, `dot_along` — the wavenumbers and Fourier
  modes of a periodic box, Eqs. (6.104)–(6.110).
* `mode_orthogonality_3d` — the Fourier modes are orthonormal over the box,
  Eqs. (6.111)–(6.112).
* `fourier_deriv_1d` — `F_κ{dg/dx} = iκ F_κ{g}`, Eq. (6.118) (integration by parts for a
  periodic function).
* `lap_transform`, `curl_transform`, `helmholtz_fourier`, `zero_mode`, `div_transform` — the
  Fourier coefficients of the Laplacian, the curl and the divergence, the Helmholtz
  decomposition, and the zero mode, Eqs. (6.123)–(6.127).
* `FourierNS`, `pressure_fourier`, `ns_fourier_projected` — the Navier–Stokes equations in
  wavenumber space, the pressure `κ²p̂ = iκⱼĜⱼ`, and the projected equation
  `dûⱼ/dt = −νκ²ûⱼ − PⱼₖĜₖ`, Eqs. (6.134)–(6.143).
* `specCov`, `specCov_hermitian`, `specCov_diag`, `specCov_energy_neg`, `specCov_solenoidal`,
  `specCov_psd` — the covariance `R̂ᵢⱼ = ⟨û*ᵢûⱼ⟩` of Fourier coefficients is Hermitian, has a
  real nonnegative diagonal (and trace), gives `Ê(−κ) = Ê(κ)` for a real field, is solenoidal
  and is positive semi-definite, Eqs. (6.151)–(6.152), (6.158), (6.169)–(6.175),
  (6.181)–(6.184).
* `isoSpectrum_B`, `isoSpectrum_E` — the isotropic spectrum tensor, with `B = −A/κ²` and, given
  the sphere integrals of Exercise 6.24, `E = 4πκ²A`, Eqs. (6.192), (6.196)–(6.197).
* `probePos`, `probeVel`, `taylor_autocov` — a moving probe and Taylor's hypothesis: for frozen
  turbulence, statistically homogeneous along the probe path, the temporal autocovariance of
  the probe signal is the spatial autocovariance, Eqs. (6.200)–(6.205).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory Complex

/-! ### Fourier modes in a periodic box -/

/-- Eq. (6.106): the lowest wavenumber `κ₀ ≡ 2π/L` of a periodic box of side `L`. -/
def kappa0 (L : ℝ) : ℝ := 2 * π / L

/-- Eq. (6.108): the wavenumber vector `κ = κ₀n` for an integer vector `n`. -/
def waveVec (L : ℝ) (n : Fin 3 → ℤ) : Vec := fun i => kappa0 L * n i

/-- Eqs. (6.105), (6.107), (6.109): the Fourier mode `e^{iκ·x}` is the product of the
one-dimensional modes `e^{iκ₀nₖxₖ}`. -/
theorem mode_product (L : ℝ) (n : Fin 3 → ℤ) (x : Vec) :
    Complex.exp (Complex.I * (dot (waveVec L n) x : ℝ))
      = Complex.exp (Complex.I * (waveVec L n 0 * x 0 : ℝ))
        * Complex.exp (Complex.I * (waveVec L n 1 * x 1 : ℝ))
        * Complex.exp (Complex.I * (waveVec L n 2 * x 2 : ℝ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dot, Fin.sum_univ_three]
  push_cast
  ring

/-- Eqs. (6.104)–(6.107): each one-dimensional mode `e^{iκ₀nx}` (with `κ₀ = 2π/L`) is periodic
with period `L`, so a sum of such modes satisfies `u(x + L) = u(x)`. -/
theorem mode_periodic (L : ℝ) (hL : L ≠ 0) (n : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * (kappa0 L * n * (x + L) : ℝ))
      = Complex.exp (Complex.I * (kappa0 L * n * x : ℝ)) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have e : Complex.I * (kappa0 L * n * (x + L) : ℝ)
      = Complex.I * (kappa0 L * n * x : ℝ) + (n : ℂ) * (2 * π * Complex.I) := by
    simp only [kappa0]
    push_cast
    field_ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Eq. (6.110): for a wavenumber vector `κ = κe` along the unit vector `e`, `κ · x = κs` with
`s = e · x` the coordinate in the direction of `e`. -/
theorem dot_along (κ : ℝ) (e x : Vec) : dot (κ • e) x = κ * dot e x := by
  simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Eqs. (6.111)–(6.112): the Fourier modes are orthonormal over the periodic box,
`⟨e^{iκ·x}e^{−iκ′·x}⟩_L = δ_{κ,κ′}` (written with `κ = κ₀n`, `κ′ = κ₀m`; the box average of the
product mode factorizes into one-dimensional averages). -/
theorem mode_orthogonality_3d (L : ℝ) (hL : 0 < L) (n m : Fin 3 → ℤ) :
    (1 / (L : ℂ)) ^ 3 * ∫ x3 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, ∫ x1 in (0 : ℝ)..L,
        Complex.exp (2 * π * Complex.I * ((n 0 - m 0 : ℤ) : ℂ) / L * x1)
          * Complex.exp (2 * π * Complex.I * ((n 1 - m 1 : ℤ) : ℂ) / L * x2)
          * Complex.exp (2 * π * Complex.I * ((n 2 - m 2 : ℤ) : ℂ) / L * x3)
      = (if n 0 = m 0 then 1 else 0) * (if n 1 = m 1 then 1 else 0)
          * (if n 2 = m 2 then 1 else 0) := by
  have hA := Appendix.fourier_mode_average L hL (n 0) (m 0)
  have hB := Appendix.fourier_mode_average L hL (n 1) (m 1)
  have hC := Appendix.fourier_mode_average L hL (n 2) (m 2)
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [← hA, ← hB, ← hC]
  ring

/-- Eq. (6.118) in one dimension: for an `L`-periodic differentiable `g`, integration by parts
gives `∫₀ᴸ e^{−iκx} g′(x) dx = iκ ∫₀ᴸ e^{−iκx} g(x) dx` for `κ = 2πn/L`, i.e.
`F_κ{dg/dx} = iκ F_κ{g}`. -/
theorem fourier_deriv_1d (L : ℝ) (hL : L ≠ 0) (n : ℤ) {g g' : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g') (hper : g L = g 0) :
    ∫ x in (0 : ℝ)..L, Complex.exp (-(Complex.I * Prob.freq L n) * x) * g' x
      = Complex.I * Prob.freq L n *
          ∫ x in (0 : ℝ)..L, Complex.exp (-(Complex.I * Prob.freq L n) * x) * g x := by
  set k : ℂ := -(Complex.I * Prob.freq L n) with hk
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have he : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (k * y)) (k * Complex.exp (k * x)) x :=
    fun x => Prob.hasDerivAt_mode k x
  have hcont : Continuous fun x : ℝ => Complex.exp (k * x) := by fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := L)
    (fun x _ => he x) (fun x _ => hg x)
    ((continuous_const.mul hcont).intervalIntegrable 0 L) (hg'c.intervalIntegrable 0 L)
  have hkL : k * (L : ℂ) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [hk]
    simp only [Prob.freq]
    push_cast
    linear_combination (-(2 * (π : ℂ) * (n : ℂ) * Complex.I)) * mul_inv_cancel₀ hLc
  have heL : Complex.exp (k * (L : ℂ)) = 1 := by
    rw [hkL]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have he0 : Complex.exp (k * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [heL, he0, hper, one_mul, sub_self, zero_sub] at hparts
  have e2 : ∫ x in (0 : ℝ)..L, k * Complex.exp (k * x) * g x
      = k * ∫ x in (0 : ℝ)..L, Complex.exp (k * x) * g x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [hparts, e2, hk]
  ring

/-! ### Fourier coefficients of derivatives -/

/-- Eq. (6.123) (Exercise 6.13): with `F_κ{∂g/∂xⱼ} = iκⱼĝ` (6.118), the Laplacian transforms as
`F_κ{∇²g} = Σⱼ (iκⱼ)²ĝ = −κ²ĝ`. -/
theorem lap_transform (κ : Vec) (gh : ℂ) :
    ∑ j, (Complex.I * κ j) * ((Complex.I * κ j) * gh) = -((nsq κ : ℝ) : ℂ) * gh := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [nsq, dot, Fin.sum_univ_three]
  push_cast
  linear_combination (((κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2) * gh) * hI

/-- The cross product of a real wavenumber with a complex vector, `(κ × û)ᵢ = εᵢⱼₖκⱼûₖ`. -/
def crossC (κ : Vec) (a : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j, ∑ k, (eps i j k : ℂ) * κ j * a k

/-- Eq. (6.125) (Exercise 6.15): with `F_κ{∂uₖ/∂xⱼ} = iκⱼûₖ`, the vorticity transforms as
`ω̂ = F_κ{∇ × u} = iκ × û`. -/
theorem curl_transform (κ : Vec) (uh : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, ∑ k, (eps i j k : ℂ) * (Complex.I * κ j * uh k) = Complex.I * crossC κ uh i := by
  simp only [crossC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Eq. (6.127): continuity `∇ · u = 0` transforms to `iκ · û = 0`, i.e. `κ · û = 0`. -/
theorem div_transform (κ : Vec) (uh : Fin 3 → ℂ) (h : ∑ j, Complex.I * κ j * uh j = 0) :
    ∑ j, (κ j : ℂ) * uh j = 0 := by
  have e : ∑ j, Complex.I * κ j * uh j = Complex.I * ∑ j, (κ j : ℂ) * uh j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Eq. (6.126) (Exercise 6.16): every Fourier coefficient is the sum of a potential and a
solenoidal part, `û = iκφ̂ + iκ × B̂` with `φ̂ = −iκ · û/κ²` and `B̂ = iκ × û/κ²`, where
`κ · B̂ = 0` (`u = ∇φ + ∇ × B`, `∇ · B = 0`); stated multiplied through by `κ²`. -/
theorem helmholtz_fourier (κ : Vec) (uh : Fin 3 → ℂ) (i : Fin 3) :
    ((nsq κ : ℝ) : ℂ) * uh i
      = Complex.I * κ i * (-Complex.I * ∑ j, (κ j : ℂ) * uh j)
        + Complex.I * crossC κ (fun m => Complex.I * crossC κ uh m) i ∧
      ∑ m, (κ m : ℂ) * (Complex.I * crossC κ uh m) = 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · revert i
    refine fin3_ind ?_ ?_ ?_ <;> simp only [crossC, nsq, dot, Fin.sum_univ_three, pope_idx]
    all_goals push_cast
    · linear_combination (((κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2) * uh 0) * hI
    · linear_combination (((κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2) * uh 1) * hI
    · linear_combination (((κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2) * uh 2) * hI
  · simp only [crossC, Fin.sum_univ_three, pope_idx]
    push_cast
    ring

/-! ### Fourier coefficients in the periodic box -/

/-- Eqs. (6.102), (6.113), and (6.119): a field represented by finitely many Fourier modes,
`g(x) = Σ_κ e^{iκ·x} ĝ(κ)` with `κ = κ₀n`. -/
def fourierSum3 (S : Finset (Fin 3 → ℤ)) (L : ℝ) (gh : (Fin 3 → ℤ) → ℂ) (x : Vec) : ℂ :=
  ∑ n ∈ S, gh n * Complex.exp (Complex.I * (dot (waveVec L n) x : ℝ))

/-- Eqs. (6.116)–(6.117) and (6.120): the Fourier coefficient
`ĝ(κ) = F_κ{g} ≡ L⁻³ ∫∫∫ g(x)e^{−iκ·x} dx` over the periodic box. -/
def fourierCoeff3 (L : ℝ) (g : ℝ → ℝ → ℝ → ℂ) (κ : Vec) : ℂ :=
  (1 / (L : ℂ)) ^ 3 * ∫ x3 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, ∫ x1 in (0 : ℝ)..L,
    g x1 x2 x3 * Complex.exp (-(Complex.I * ((κ 0 * x1 + κ 1 * x2 + κ 2 * x3 : ℝ) : ℂ)))

/-- Eq. (6.124) (Exercise 6.14): the coefficient of the zero mode is the box average, so a field
with zero mean has `ĝ(0) = 0`. -/
theorem zero_mode (L : ℝ) (g : ℝ → ℝ → ℝ → ℂ)
    (hmean : ∫ x3 in (0 : ℝ)..L, ∫ x2 in (0 : ℝ)..L, ∫ x1 in (0 : ℝ)..L, g x1 x2 x3 = 0) :
    fourierCoeff3 L g 0 = 0 := by
  simp only [fourierCoeff3, Pi.zero_apply, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
    neg_zero, Complex.exp_zero, mul_one, hmean]

/-- Eqs. (6.103), (6.158): the kinetic energy of one realization of the mode at wavenumber `κ`,
`Ê(κ) = ½û*(κ) · û(κ)` (real and nonnegative); Pope's (6.103) omits the `½` of his definition
(6.158) (see the corrigendum in the README). -/
def modeEnergy (uh : Fin 3 → ℂ) : ℝ := 1 / 2 * ∑ j, Complex.normSq (uh j)

/-- Eqs. (6.103), (6.158): `Ê(κ) ≥ 0`. -/
theorem modeEnergy_nonneg (uh : Fin 3 → ℂ) : 0 ≤ modeEnergy uh := by
  unfold modeEnergy
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-! ### The Navier–Stokes equations in wavenumber space -/

/-- Eqs. (6.134)–(6.139): the Navier–Stokes equations transformed term by term at wavenumber
`κ`: `F_κ{∂uⱼ/∂t} = dûⱼ/dt` (6.135), `F_κ{ν∇²uⱼ} = −νκ²ûⱼ` (6.136),
`F_κ{(1/ρ)∂p/∂xⱼ} = iκⱼp̂` (6.137), `F_κ{∂(uⱼuₖ)/∂xₖ} = Ĝⱼ` (6.138), so that
`dûⱼ/dt + νκ²ûⱼ = −iκⱼp̂ − Ĝⱼ` (6.139); with continuity `κ · û = 0` (6.128) at all times. -/
structure FourierNS (ν : ℝ) (κ : Vec) (uh duh Gh : Fin 3 → ℂ) (ph : ℂ) : Prop where
  mom : ∀ j, duh j + (ν : ℂ) * ((nsq κ : ℝ) : ℂ) * uh j = -(Complex.I * κ j * ph) - Gh j
  cont : ∑ j, (κ j : ℂ) * uh j = 0
  cont_dt : ∑ j, (κ j : ℂ) * duh j = 0

/-- Eq. (6.140): contracting (6.139) with `κ`, continuity gives `κ²p̂ = iκⱼĜⱼ`. -/
theorem pressure_fourier {ν : ℝ} {κ : Vec} {uh duh Gh : Fin 3 → ℂ} {ph : ℂ}
    (h : FourierNS ν κ uh duh Gh ph) :
    ((nsq κ : ℝ) : ℂ) * ph = Complex.I * ∑ j, (κ j : ℂ) * Gh j := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hnsq : ((nsq κ : ℝ) : ℂ) = (κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2 := by
    simp only [nsq, dot, Fin.sum_univ_three]
    push_cast
    ring
  have m0 := h.mom 0
  have m1 := h.mom 1
  have m2 := h.mom 2
  have hc := h.cont
  have hct := h.cont_dt
  simp only [Fin.sum_univ_three] at hc hct ⊢
  linear_combination (-Complex.I) * ((κ 0 : ℂ) * m0 + (κ 1 : ℂ) * m1 + (κ 2 : ℂ) * m2)
    + Complex.I * hct + Complex.I * (ν : ℂ) * ((nsq κ : ℝ) : ℂ) * hc
    + (ph * ((κ 0 : ℂ) * κ 0 + (κ 1 : ℂ) * κ 1 + (κ 2 : ℂ) * κ 2)) * hI + ph * hnsq

/-- Eqs. (6.141)–(6.143): the pressure term is the component of `−Ĝ` along `κ`,
`−iκⱼp̂ = κⱼκₖĜₖ/κ²` (6.142), so that `dûⱼ/dt = −νκ²ûⱼ − PⱼₖĜₖ` with the projection
`Pⱼₖ = δⱼₖ − κⱼκₖ/κ²` (6.133). -/
theorem ns_fourier_projected {ν : ℝ} {κ : Vec} {uh duh Gh : Fin 3 → ℂ} {ph : ℂ}
    (h : FourierNS ν κ uh duh Gh ph) (hκ : nsq κ ≠ 0) (j : Fin 3) :
    -(Complex.I * κ j * ph) = (κ j : ℂ) * (∑ k, (κ k : ℂ) * Gh k) / ((nsq κ : ℝ) : ℂ) ∧
      duh j = -((ν : ℂ) * ((nsq κ : ℝ) : ℂ) * uh j)
        - (Gh j - (κ j : ℂ) * (∑ k, (κ k : ℂ) * Gh k) / ((nsq κ : ℝ) : ℂ)) := by
  have hp := pressure_fourier h
  have hn : ((nsq κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : -(Complex.I * κ j * ph) = (κ j : ℂ) * (∑ k, (κ k : ℂ) * Gh k) / ((nsq κ : ℝ) : ℂ) := by
    rw [eq_div_iff hn]
    linear_combination (-(Complex.I * κ j)) * hp - ((κ j : ℂ) * ∑ k, (κ k : ℂ) * Gh k) * hI
  refine ⟨h1, ?_⟩
  have m := h.mom j
  rw [← h1]
  linear_combination m

/-! ### Spectra of Fourier coefficients -/

/-- Eqs. (6.151)–(6.152): the covariance of Fourier coefficients `R̂ᵢⱼ = ⟨û*ᵢûⱼ⟩`, the mean
being taken over an ensemble of realizations `û⁽ⁿ⁾` with weights `wₙ`. -/
def specCov {N : ℕ} (w : Fin N → ℝ) (uh : Fin N → Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  ∑ n, (w n : ℂ) * (starRingEnd ℂ (uh n i) * uh n j)

/-- Eqs. (6.171) and (6.181): `R̂ᵢⱼ = R̂*ⱼᵢ` (Hermitian). -/
theorem specCov_hermitian {N : ℕ} (w : Fin N → ℝ) (uh : Fin N → Fin 3 → ℂ) (i j : Fin 3) :
    specCov w uh i j = starRingEnd ℂ (specCov w uh j i) := by
  simp only [specCov, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Eqs. (6.158), (6.169)–(6.170) and (6.184): the diagonal components (and hence the trace
and `Ê = ½R̂ᵢᵢ`) are real and nonnegative. -/
theorem specCov_diag {N : ℕ} (w : Fin N → ℝ) (hw : ∀ n, 0 ≤ w n) (uh : Fin N → Fin 3 → ℂ)
    (i : Fin 3) :
    specCov w uh i i = ((∑ n, w n * Complex.normSq (uh n i) : ℝ) : ℂ) ∧
      0 ≤ ∑ n, w n * Complex.normSq (uh n i) := by
  constructor
  · simp only [specCov, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum,
      Complex.ofReal_mul]
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (Complex.normSq_nonneg _)

/-- Exercise 6.22, Eq. (6.175): for a real velocity field every realization has
`û(−κ) = û*(κ)` (Eq. (6.121)), so `R̂ᵢᵢ(−κ) = R̂ᵢᵢ(κ)` and `Ê(−κ) = ½R̂ᵢᵢ(−κ) = Ê(κ)` (here
`uhm` are the coefficients at `−κ` and `uh` those at `κ`). -/
theorem specCov_energy_neg {N : ℕ} (w : Fin N → ℝ) (uh uhm : Fin N → Fin 3 → ℂ)
    (hreal : ∀ n i, uhm n i = starRingEnd ℂ (uh n i)) :
    1 / 2 * ∑ i, specCov w uhm i i = 1 / 2 * ∑ i, specCov w uh i i := by
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [specCov, hreal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Eqs. (6.172) and (6.182): if every realization is solenoidal, `κ · û⁽ⁿ⁾ = 0`, then
`κᵢR̂ᵢⱼ = 0`. -/
theorem specCov_solenoidal {N : ℕ} (w : Fin N → ℝ) (uh : Fin N → Fin 3 → ℂ) (κ : Vec)
    (hs : ∀ n, ∑ i, (κ i : ℂ) * uh n i = 0) (j : Fin 3) :
    ∑ i, (κ i : ℂ) * specCov w uh i j = 0 := by
  have h : ∀ n, ∑ i, (κ i : ℂ) * starRingEnd ℂ (uh n i) = 0 := fun n => by
    have e := congrArg (starRingEnd ℂ) (hs n)
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using e
  calc ∑ i, (κ i : ℂ) * specCov w uh i j
      = ∑ n, (w n : ℂ) * uh n j * ∑ i, (κ i : ℂ) * starRingEnd ℂ (uh n i) := by
        simp only [specCov, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by simp only [h, mul_zero, Finset.sum_const_zero]

/-- Eqs. (6.173)–(6.174) and (6.183): `YᵢYⱼR̂ᵢⱼ = ⟨ĝ*ĝ⟩ ≥ 0` with `ĝ = Y · û`, so `R̂ᵢⱼ` (and
`Φᵢⱼ`) is positive semi-definite. -/
theorem specCov_psd {N : ℕ} (w : Fin N → ℝ) (hw : ∀ n, 0 ≤ w n) (uh : Fin N → Fin 3 → ℂ)
    (Y : Vec) :
    ∑ i, ∑ j, (Y i : ℂ) * Y j * specCov w uh i j
        = specCov w (fun n _ => ∑ i, (Y i : ℂ) * uh n i) 0 0 ∧
      0 ≤ ∑ n, w n * Complex.normSq (∑ i, (Y i : ℂ) * uh n i) := by
  constructor
  · simp only [specCov, Fin.sum_univ_three, map_add, map_mul, Complex.conj_ofReal,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (Complex.normSq_nonneg _)

/-! ### Isotropic spectrum tensor -/

/-- Eq. (6.192): in isotropic turbulence `Φᵢⱼ(κ) = A(κ)δᵢⱼ + B(κ)κᵢκⱼ`. -/
def isoPhi (A B : ℝ) (κ : Vec) (i j : Fin 3) : ℝ := A * kd i j + B * κ i * κ j

/-- `κᵢΦᵢⱼ = κⱼ(A + Bκ²)`. -/
theorem isoPhi_contract (A B : ℝ) (κ : Vec) (j : Fin 3) :
    ∑ i, κ i * isoPhi A B κ i j = κ j * (A + B * nsq κ) := by
  revert j
  refine fin3_ind ?_ ?_ ?_ <;> simp only [isoPhi, nsq, dot, Fin.sum_univ_three, pope_idx]
  all_goals ring

/-- Eq. (6.196): incompressibility, `κᵢΦᵢⱼ = 0`, requires `B = −A/κ²`. -/
theorem isoSpectrum_B (A B : ℝ) (κ : Vec) (hκ : nsq κ ≠ 0) (j : Fin 3) (hj : κ j ≠ 0)
    (h : ∑ i, κ i * isoPhi A B κ i j = 0) : B = -A / nsq κ := by
  rw [isoPhi_contract] at h
  have h2 : A + B * nsq κ = 0 := (mul_eq_zero.mp h).resolve_left hj
  rw [eq_div_iff hκ]
  linarith

/-- Eqs. (6.196)–(6.197) (Exercise 6.25): taking as hypotheses the sphere integrals of
Exercise 6.24, `∮dS = 4πκ²` and the trace `∮κᵢκᵢ dS = 4πκ⁴` of `∮κᵢκⱼ dS = (4/3)πκ⁴δᵢⱼ`,
`E(κ) = ∮½Φᵢᵢ dS = 6πκ²A + 2πκ⁴B` (6.197); with `B = −A/κ²` (6.196) this is `E = 4πκ²A`,
i.e. Eq. (6.193). -/
theorem isoSpectrum_E (A B κ S0 Sii : ℝ) (hS0 : S0 = 4 * π * κ ^ 2) (hSii : Sii = 4 * π * κ ^ 4) :
    1 / 2 * (3 * A * S0 + B * Sii) = 6 * π * κ ^ 2 * A + 2 * π * κ ^ 4 * B ∧
      (κ ≠ 0 → B = -A / κ ^ 2 → 6 * π * κ ^ 2 * A + 2 * π * κ ^ 4 * B = 4 * π * κ ^ 2 * A) := by
  refine ⟨by rw [hS0, hSii]; ring, fun hκ hB => ?_⟩
  rw [hB]
  field_ring

/-! ### Taylor's hypothesis -/

/-- Eq. (6.200): the position `X(t) ≡ x₀ + e Vt` of a probe moving with speed `V` along `e`. -/
def probePos (x0 e : Vec) (V t : ℝ) : Vec := x0 + (V * t) • e

/-- Eq. (6.201): the velocity measured by the probe, `U⁽ᵐ⁾(t) = U(X(t), t) − eV`. -/
def probeVel (U : Vec → ℝ → Vec) (x0 e : Vec) (V t : ℝ) : Vec := U (probePos x0 e V t) t - V • e

/-- Eq. (6.202): `X(t + s) = X(t) + e r₁` with `r₁ = Vs`. -/
theorem probePos_shift (x0 e : Vec) (V t s : ℝ) :
    probePos x0 e V (t + s) = probePos x0 e V t + (V * s) • e := by
  simp only [probePos, mul_add, add_smul]
  abel

/-- Eqs. (6.202)–(6.205): if the turbulence is frozen during the measurement
(`u(x, t) = u(x, 0)`) and statistically homogeneous along `e`, the temporal autocovariance of the
probe signal is the spatial autocovariance, `R⁽ᵐ⁾ᵢⱼ(s) = Rᵢⱼ(e r₁, x₀, 0)` with `r₁ = Vs`
(the measured `R₁₁` and `R₂₂` then give `f` and `g`, Eqs. (6.204)–(6.205)). -/
theorem taylor_autocov {R : Type*} [CommRing R] [Algebra ℝ R] (P : PopeTF.Ch03.Expectation R)
    (u : Vec → ℝ → Fin 3 → R) (x0 e : Vec) (V t s : ℝ) (i j : Fin 3)
    (hfrozen : ∀ x τ, u x τ = u x 0)
    (hhom : ∀ (c r1 : ℝ), P.E (u (x0 + c • e) 0 i * u (x0 + c • e + r1 • e) 0 j)
      = P.E (u x0 0 i * u (x0 + r1 • e) 0 j)) :
    P.E (u (probePos x0 e V t) t i * u (probePos x0 e V (t + s)) (t + s) j)
      = P.E (u x0 0 i * u (x0 + (V * s) • e) 0 j) := by
  rw [hfrozen (probePos x0 e V t) t, hfrozen (probePos x0 e V (t + s)) (t + s),
    probePos_shift]
  exact hhom (V * t) (V * s)

end PopeTF.Ch06
