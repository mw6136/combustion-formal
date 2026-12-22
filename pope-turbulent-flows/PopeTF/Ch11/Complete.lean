import PopeTF.Ch11.Supplement

/-!
# The remaining results on Reynolds-stress models (Pope, Chapter 11)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The remaining equations of Chapter 11: the rapid and slow pressure–rate-of-strain tensors and
the pressure fields, rapid-distortion theory in the Fourier-mode representation (single modes,
fields of modes, their spectra and the evolution of both), elliptic relaxation in the log-law
region, and nonlinear viscosity models for two-dimensional flows. The spectrum of a field of
modes is a finite sum of delta functions acting on test functions (`specIntegral`), and its
evolution is stated in weak form (`rdt_spectrum_transport`).

## Main results

Pressure fields:

* `rapidPressureStrain`, `rapidPressureStrain_trace` — the rapid pressure–rate-of-strain tensor,
  traceless for a solenoidal fluctuation, Eq. (11.13).
* `rapid_ps_mode` — the contribution of one mode to
  `⟨(p⁽ʳ⁾/ρ)∂uᵢ/∂xⱼ⟩ = 2(∂⟨Uₗ⟩/∂xₖ)Mₖᵢₗⱼ`, Eqs. (11.14), (11.101) (in the Fourier-mode
  representation).
* `IsSlowPSModel` — the general form `R⁽ˢ⁾ᵢⱼ = F⁽¹⁾ᵢⱼ(⟨uₖuₗ⟩, ε, ν)` of a model for the slow
  pressure–rate-of-strain tensor, Eq. (11.45).
* `lumleyF`, `lumleyB`, `lumleyF_eq` — Lumley's `F = 1 − (9/2)bᵢⱼbⱼᵢ + 9bᵢⱼbⱼₖbₖᵢ`,
  Eq. (11.52).
* `rdt_scaled_poisson` — the scaled rapid-pressure Poisson equation `∇²p̃ = −2Ĝᵢⱼ∂uⱼ/∂xᵢ`,
  Eq. (11.74).
* `IsMSource`, `mSource_contraction` — the Poisson equation for `mᵢⱼₖₗ`, whose contraction
  differs from `Rᵢⱼ` by a harmonic function, Eq. (11.105).
* `inertial_pressure_poisson` — the inertial pressure `p⁽ⁱ⁾ = p − p⁽ʰ⁾` obeys `∇²p⁽ⁱ⁾ = S`,
  Eq. (11.176).

Rapid-distortion theory:

* `rdtMode`, `rdtMode_initial`, `rdt_mode_material` — a Fourier mode in a uniform mean gradient
  has `D̄u/D̄t = e^{iκ̂·x} dû/dt`, Eqs. (11.76), (11.81)–(11.82), (11.92).
* `rdt_pressure_gradient` — the rapid pressure gradient of a mode,
  `−(1/ρ)(iκ̂ⱼp̂) = 2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²`, Eq. (11.91).
* `rdt_mode_evolution` — `dûⱼ/dt = −ûₖAⱼₖ + 2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²`, Exercise 11.13, Eq. (11.93).
* `rdtField` — the field as a sum of independently evolving modes, Eqs. (11.94)–(11.95).
* `specIntegral`, `specIntegral_total` — the velocity-spectrum tensor of a field of modes, whose
  integral is `Σ⟨ûᵢ*ûⱼ⟩`, Eqs. (11.96)–(11.98).
* `M_mode_direction` — `κ̂ₖκ̂ₗ/κ̂² = êₖêₗ`, Eq. (11.101).
* `rdt_spectrum_transport`, `rdt_amplitude` — the evolution of the spectrum (in weak form) and
  of the amplitude `⟨ûᵢ*ûⱼ⟩` of each mode, Exercise 11.15, Eqs. (11.99), (11.102)–(11.104).
* `axi_expansion_balance` — at large times in axisymmetric expansion
  `⟨u₁²⟩ = 2⟨u₂²⟩ = 2⟨u₃²⟩` and `R⁽ʳ⁾ᵢⱼ = −(9/10)(Pᵢⱼ − ⅔Pδᵢⱼ)`, Eqs. (11.118),
  (11.120)–(11.121).

Elliptic relaxation and nonlinear viscosity models:

* `elliptic_relaxation_loglaw` — in the log-law region
  `R⁽ᵉ⁾ᵢⱼ = R̄ᵢⱼ/[1 − (C_L²κ²/C_μ^{3/2})(q − 1)(p + q − 2)]` (the printed `C_μ³` is a misprint;
  see the corrigendum in the README), Exercise 11.29, Eqs. (11.210)–(11.211).
* `lrrIPCmu` — the LRR-IP coefficient `C_μ ≡ (2/3)λ/(1 − (2/3)λ²Ŝ²ᵢᵢ − 2λ²Ω̂²ᵢᵢ)`,
  Eq. (11.232).
* `popeCoeffs`, `popeCoeffs_lrrIP` — Pope's (1975) coefficients, which reproduce the LRR-IP
  coefficients (11.230)–(11.231), Exercise 11.36, Eq. (11.239).
* `planar_strain_square`, `planar_T3` — in a statistically two-dimensional flow
  `S²ᵢⱼ = ½δ⁽²⁾ᵢⱼS²ₖₖ` and `T⁽³⁾ᵢⱼ = −S²ₖₖT⁽⁰⁾ᵢⱼ`, Exercise 11.33, Eqs. (11.233), (11.235).
* `T3_divergence_2d` — the divergence of the `T⁽³⁾` term is a gradient, which can be absorbed
  into the modified pressure, Exercise 11.34, Eqs. (11.237)–(11.238).
-/

noncomputable section

namespace PopeTF.Ch11

open Real FieldCalculus Filter Topology

/-! ### Pressure fields -/

section Fields

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

/-- `∇²(cf) = c∇²f` for a constant `c`. -/
theorem lap_cst_mul' (c : ℝ) (f : F) : K.lap (cst c * f) = cst c * K.lap f := by
  simp only [FieldCalculus.lap, K.dx_cst_mul, Finset.mul_sum]

/-- The Laplacian is additive. -/
theorem lap_add' (f g : F) : K.lap (f + g) = K.lap f + K.lap g := by
  simp only [FieldCalculus.lap, map_add, Finset.sum_add_distrib]

/-- Eq. (11.13): the rapid pressure–rate-of-strain tensor
`R⁽ʳ⁾ᵢⱼ ≡ ⟨(p⁽ʳ⁾/ρ)(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ)⟩`. -/
def rapidPressureStrain (A : ReynoldsAvg K) (ρ : ℝ) (pr : F) (u : Fin 3 → F) (i j : Fin 3) : F :=
  A.avg (Ch07.pressStrain K ρ u pr i j)

/-- Eq. (11.13): for a solenoidal fluctuation the rapid pressure–rate-of-strain tensor is
traceless, `R⁽ʳ⁾ᵢᵢ = 0`. -/
theorem rapidPressureStrain_trace (A : ReynoldsAvg K) (ρ : ℝ) (pr : F) (u : Fin 3 → F)
    (hu : K.div u = 0) :
    rapidPressureStrain K A ρ pr u 0 0 + rapidPressureStrain K A ρ pr u 1 1
      + rapidPressureStrain K A ρ pr u 2 2 = 0 := by
  simp only [rapidPressureStrain]
  rw [← map_add, ← map_add, Ch07.pressStrain_trace K ρ u pr hu, map_zero]

/-- Eq. (11.74): for a uniform mean gradient `∂⟨Uᵢ⟩/∂xⱼ = S Ĝᵢⱼ`, the rapid-pressure Poisson
equation (11.69), `∇²p⁽ʳ⁾ = −2ρ(∂⟨Uᵢ⟩/∂xⱼ)(∂uⱼ/∂xᵢ)`, divided by `ρS`, is the scaled equation
`∇²p̃ = −2Ĝᵢⱼ∂uⱼ/∂xᵢ` for `p̃ = p⁽ʳ⁾/(ρS)` (11.72). -/
theorem rdt_scaled_poisson (ρ S : ℝ) (hρ : ρ ≠ 0) (hS : S ≠ 0) (Ub u : Fin 3 → F) (pr : F)
    (G : Ten) (hG : ∀ i j, K.dx j (Ub i) = cst (S * G i j))
    (hp : K.lap pr = cst ρ * rapidSource K Ub u) :
    K.lap (cst (ρ * S)⁻¹ * pr) = -(2 * ∑ i, ∑ j, cst (G i j) * K.dx i (u j)) := by
  have hc : ∀ i j, cst (ρ * S)⁻¹ * (cst ρ * cst (S * G i j)) = (cst (G i j) : F) := by
    intro i j
    rw [← cst_mul, ← cst_mul]
    congr 1
    field_ring
  rw [lap_cst_mul', hp]
  simp only [rapidSource, hG, Fin.sum_univ_three]
  linear_combination (-2 : F) * (K.dx 0 (u 0) * hc 0 0 + K.dx 0 (u 1) * hc 0 1
    + K.dx 0 (u 2) * hc 0 2 + K.dx 1 (u 0) * hc 1 0 + K.dx 1 (u 1) * hc 1 1
    + K.dx 1 (u 2) * hc 1 2 + K.dx 2 (u 0) * hc 2 0 + K.dx 2 (u 1) * hc 2 1
    + K.dx 2 (u 2) * hc 2 2)

/-- Eq. (11.105): `mᵢⱼₖₗ(r)` is the solution of the Poisson equation
`∂²mᵢⱼₖₗ/∂r_q∂r_q = ∂²Rᵢⱼ/∂rₖ∂rₗ` (here for one component `Rᵢⱼ`, written `R`). -/
def IsMSource (m : Fin 3 → Fin 3 → F) (R : F) : Prop := ∀ k l, K.lap (m k l) = K.dx k (K.dx l R)

/-- Eq. (11.105): contracting `k = l`, `∇²(mₖₖ − R) = 0`: the contraction differs from `Rᵢⱼ` by a
harmonic function (which vanishes for decaying correlations, giving `Mᵢⱼₖₖ = Rᵢⱼ(0)`). -/
theorem mSource_contraction (m : Fin 3 → Fin 3 → F) (R : F) (h : IsMSource K m R) :
    K.lap (m 0 0 + m 1 1 + m 2 2 - R) = 0 := by
  have e : K.lap (m 0 0 + m 1 1 + m 2 2 - R)
      = K.lap (m 0 0) + K.lap (m 1 1) + K.lap (m 2 2) - K.lap R := by
    simp only [FieldCalculus.lap, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e, h 0 0, h 1 1, h 2 2]
  simp only [FieldCalculus.lap, Fin.sum_univ_three]
  ring

/-- Eq. (11.176): the inertial pressure `p⁽ⁱ⁾ ≡ p⁽ʳ⁾ + p⁽ˢ⁾ = p − p⁽ʰ⁾` (11.175) obeys the Poisson
equation `∇²p⁽ⁱ⁾ = S` with the full source `S = S⁽ʳ⁾ + S⁽ˢ⁾`, as does `p` itself (`p⁽ʰ⁾` being
harmonic). -/
theorem inertial_pressure_poisson (p ph pr ps Sr Ss : F) (hr : K.lap pr = Sr) (hs : K.lap ps = Ss)
    (hh : K.lap ph = 0) (hp : p = pr + ps + ph) :
    K.lap (p - ph) = Sr + Ss ∧ K.lap p = Sr + Ss := by
  subst hp
  refine ⟨?_, ?_⟩
  · rw [show pr + ps + ph - ph = pr + ps by ring, lap_add', hr, hs]
  · rw [lap_add', lap_add', hr, hs, hh, add_zero]

end Fields

/-- Eqs. (11.14) and (11.101), in the Fourier-mode representation: for a mode with velocity
coefficient `û`, wavenumber `κ̂` and rapid pressure `p̂ = 2iρκ̂ₗAₗₖûₖ/κ̂²` (Eq. (11.90),
`Aₗₖ = ∂⟨Uₗ⟩/∂xₖ`), the contribution `(p̂*/ρ)(iκ̂ⱼûᵢ)` to `⟨(p⁽ʳ⁾/ρ)∂uᵢ/∂xⱼ⟩` (with `v = û*`,
`q = p̂* = −2iρκ̂ₗAₗₖvₖ/κ̂²`) is `2Aₗₖ vₖûᵢ κ̂ₗκ̂ⱼ/κ̂²`; summed over modes this is
`⟨(p⁽ʳ⁾/ρ)∂uᵢ/∂xⱼ⟩ = 2(∂⟨Uₗ⟩/∂xₖ)Mₖᵢₗⱼ` with `Mᵢⱼₖₗ = Σ⟨ûᵢ*ûⱼ⟩κ̂ₖκ̂ₗ/κ̂²` (11.101). -/
theorem rapid_ps_mode (ρ : ℝ) (hρ : ρ ≠ 0) (κ : Vec) (κ2 : ℝ) (A : Ten) (u v : Fin 3 → ℂ) (q : ℂ)
    (hq : q = -(Complex.I * 2 * ρ * (∑ l, ∑ k, (κ l : ℂ) * A l k * v k) / κ2)) (i j : Fin 3) :
    q / ρ * (Complex.I * κ j * u i)
      = 2 * ∑ k, ∑ l, (A l k : ℂ) * (v k * u i) * (κ l * κ j / κ2) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have e : ∀ X : ℂ, -(Complex.I * 2 * ρ * X / κ2) / ρ * (Complex.I * κ j * u i)
      = -(Complex.I * Complex.I) * (2 * X * κ j * u i / κ2) * ((ρ : ℂ) * (ρ : ℂ)⁻¹) := by
    intro X
    ring
  rw [hq, e, Complex.I_mul_I, mul_inv_cancel₀ hρ']
  simp only [Fin.sum_univ_three]
  ring

/-- Eq. (11.45): the general form of a model for the slow pressure–rate-of-strain tensor in
decaying anisotropic turbulence, `R⁽ˢ⁾ᵢⱼ = F⁽¹⁾ᵢⱼ(⟨uₖuₗ⟩, ε, ν)`: a (local) tensor function of the
Reynolds stresses, the dissipation and the viscosity only — by Galilean invariance it cannot
depend on `⟨U⟩`. -/
def IsSlowPSModel (F1 : Ten → ℝ → ℝ → Ten) (Rs R : Ten) (ε ν : ℝ) : Prop := Rs = F1 R ε ν

/-- Eq. (11.52): Lumley's `F ≡ det(⟨uᵢuⱼ⟩/(⅓⟨uₖuₖ⟩))`. -/
def lumleyF (R : Ten) : ℝ := Matrix.det (fun i j => R i j / (tr R / 3) : Ten)

/-- Eq. (11.52): the normalized anisotropy `bᵢⱼ = ⟨uᵢuⱼ⟩/⟨uₖuₖ⟩ − ⅓δᵢⱼ` (cf. Eq. (4.26)) as a
`Ten`, so that `b * b` is the matrix product `bᵢₖbₖⱼ`. -/
def lumleyB (R : Ten) : Ten := fun i j => R i j / tr R - kd i j / 3

/-- Eq. (11.52): with `bᵢⱼ = ⟨uᵢuⱼ⟩/⟨uₖuₖ⟩ − ⅓δᵢⱼ`, `⟨uᵢuⱼ⟩/(⅓⟨uₖuₖ⟩) = δᵢⱼ + 3bᵢⱼ`, so
`F = 1 − (9/2)bᵢⱼbⱼᵢ + 9bᵢⱼbⱼₖbₖᵢ` (by Eqs. (11.34)–(11.35)): `F = 1` for isotropic turbulence and
`F = 0` on the two-component line. -/
theorem lumleyF_eq (R : Ten) (hR : tr R ≠ 0) :
    lumleyF R = 1 - 9 / 2 * tr (lumleyB R * lumleyB R)
      + 9 * tr (lumleyB R * lumleyB R * lumleyB R) := by
  have hT : R 0 0 + R 1 1 + R 2 2 = tr R := (tr_expand R).symm
  have hb : tr (lumleyB R) = 0 := by
    have e : R 0 0 / tr R + R 1 1 / tr R + R 2 2 / tr R = 1 := by
      rw [← add_div, ← add_div, hT, div_self hR]
    rw [tr_expand]
    simp only [lumleyB, pope_idx]
    linear_combination e
  rw [← lumley_F _ hb]
  unfold lumleyF
  congr 1
  funext i j
  simp only [lumleyB]
  rw [div_div_eq_mul_div]
  ring

/-! ### Rapid-distortion theory: Fourier modes -/

/-- Eqs. (11.76), (11.81)–(11.82): a Fourier mode `ûe^{iκ̂·x}` (velocity component or rapid
pressure `p̂e^{iκ̂·x}`). -/
def rdtMode (uhat : ℂ) (κ x : Vec) : ℂ :=
  uhat * Complex.exp (Complex.I * ((∑ m, κ m * x m : ℝ) : ℂ))

/-- Eq. (11.76): the initial single mode `u(x, 0) = û(0)e^{iκ°·x}` is `rdtMode` at `t = 0`. -/
theorem rdtMode_initial (uh : ℝ → ℂ) (κ : ℝ → Vec) (κ0 x : Vec) (h0 : κ 0 = κ0) :
    rdtMode (uh 0) (κ 0) x = uh 0 * Complex.exp (Complex.I * ((∑ m, κ0 m * x m : ℝ) : ℂ)) := by
  subst h0
  rfl

/-- Exercise 11.13, Eqs. (11.81) and (11.92): for the uniform mean gradient `⟨Uₗ⟩ = Aₗₘxₘ` and
the wavenumber evolution `dκ̂ₗ/dt = −κ̂ₘAₘₗ` (11.80), the mode `u = û(t)e^{iκ̂(t)·x}` (11.81) has
`D̄u/D̄t = ∂u/∂t + ⟨Uₗ⟩∂u/∂xₗ = e^{iκ̂·x} dû/dt`, since `∂u/∂xₗ = iκ̂ₗu`. -/
theorem rdt_mode_material (A : Ten) (κ : ℝ → Vec) (uh : ℝ → ℂ) (uh' : ℂ) (x : Vec) (t : ℝ)
    (hκ : HasDerivAt κ (fun l => -∑ m, κ t m * A m l) t) (hu : HasDerivAt uh uh' t) :
    ∃ d, HasDerivAt (fun s => rdtMode (uh s) (κ s) x) d t ∧
      d + ∑ l, ((∑ m, A l m * x m : ℝ) : ℂ) * (Complex.I * κ t l * rdtMode (uh t) (κ t) x)
        = Complex.exp (Complex.I * ((∑ m, κ t m * x m : ℝ) : ℂ)) * uh' := by
  have hc : ∀ m, HasDerivAt (fun s => κ s m) (-∑ j, κ t j * A j m) t := fun m =>
    (hasDerivAt_pi.mp hκ) m
  have hθ : HasDerivAt (fun s => ∑ m, κ s m * x m) (∑ m, (-∑ j, κ t j * A j m) * x m) t :=
    HasDerivAt.sum fun m _ => (hc m).mul_const (x m)
  have hE := ((hθ.ofReal_comp).const_mul Complex.I).cexp
  refine ⟨_, hu.mul hE, ?_⟩
  unfold rdtMode
  simp only [Fin.sum_univ_three]
  push_cast
  ring

/-- Eqs. (11.90)–(11.91): with `p̂ = 2iρκ̂ₗAₗₖûₖ/κ̂²` (`S` = `κ̂ₗAₗₖûₖ`), the rapid pressure
gradient coefficient is `−(1/ρ)(iκ̂ⱼp̂) = 2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²`. -/
theorem rdt_pressure_gradient (ρ : ℝ) (hρ : ρ ≠ 0) (κj κ2 : ℝ) (S : ℂ) :
    -(1 / (ρ : ℂ)) * (Complex.I * κj * (Complex.I * 2 * ρ * S / κ2)) = 2 * κj * S / κ2 := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  calc -(1 / (ρ : ℂ)) * (Complex.I * κj * (Complex.I * 2 * ρ * S / κ2))
      = -(Complex.I * Complex.I) * (2 * κj * S / κ2) * ((ρ : ℂ) * (ρ : ℂ)⁻¹) := by ring
    _ = 2 * κj * S / κ2 := by rw [Complex.I_mul_I, mul_inv_cancel₀ hρ']; ring

/-- Exercise 11.13, Eq. (11.93): with (11.91)–(11.92), the rapid-distortion equation
`D̄uⱼ/D̄t = −uₖAⱼₖ − (1/ρ)∂p⁽ʳ⁾/∂xⱼ` for the mode is `e^{iκ̂·x}dûⱼ/dt = (−ûₖAⱼₖ +
2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²)e^{iκ̂·x}`; canceling the (nonzero) exponential,
`dûⱼ/dt = −ûₖAⱼₖ + 2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²`. -/
theorem rdt_mode_evolution (E : ℂ) (hE : E ≠ 0) (A : Ten) (κ : Vec) (κ2 : ℝ) (u : Fin 3 → ℂ)
    (du : ℂ) (j : Fin 3)
    (h : E * du
      = -(∑ k, u k * E * A j k) + 2 * κ j * (∑ l, ∑ k, (κ l : ℂ) * A l k * u k) / κ2 * E) :
    du = -(∑ k, u k * A j k) + 2 * κ j * (∑ l, ∑ k, (κ l : ℂ) * A l k * u k) / κ2 := by
  apply mul_left_cancel₀ hE
  rw [h]
  simp only [Fin.sum_univ_three]
  ring

/-- Eqs. (11.94)–(11.95): the field as a sum of independently evolving modes,
`u(x, t) = Σ_{κ°} e^{iκ̂(t)·x}û(κ°, t)` (at `t = 0`, `κ̂ = κ°`). -/
def rdtField {ι : Type*} (s : Finset ι) (uh : ι → ℂ) (κ : ι → Vec) (x : Vec) : ℂ :=
  ∑ n ∈ s, rdtMode (uh n) (κ n) x

/-- Eqs. (11.96)–(11.97): the velocity-spectrum tensor of a field of modes,
`Φᵢⱼ(κ) = Σ δ(κ − κ̂)⟨ûᵢ*ûⱼ⟩` (or with `κ°` in place of `κ̂`, `Φ°ᵢⱼ`), acting on a test function:
`∫ g(κ)Φᵢⱼ(κ) dκ = Σ g(κ̂)⟨ûᵢ*ûⱼ⟩` (`M n` = `⟨ûᵢ*ûⱼ⟩` for mode `n`). -/
def specIntegral {ι : Type*} (s : Finset ι) (κ : ι → Vec) (M : ι → ℂ) (g : Vec → ℂ) : ℂ :=
  ∑ n ∈ s, g (κ n) * M n

/-- Eq. (11.98): `∫Φᵢⱼ dκ = ∫Φ°ᵢⱼ dκ = Σ⟨ûᵢ*ûⱼ⟩` — the integral does not depend on where the
delta functions sit. -/
theorem specIntegral_total {ι : Type*} (s : Finset ι) (κhat κ0 : ι → Vec) (M : ι → ℂ) :
    specIntegral s κhat M (fun _ => 1) = specIntegral s κ0 M (fun _ => 1) ∧
      specIntegral s κhat M (fun _ => 1) = ∑ n ∈ s, M n := by
  simp [specIntegral]

/-- Eq. (11.101): with `κ̂ = |κ̂|ê`, `κ̂ₖκ̂ₗ/κ̂² = êₖêₗ`, so
`Mᵢⱼₖₗ = ∫Φᵢⱼκₖκₗ/κ² dκ = Σ⟨ûᵢ*ûⱼκ̂ₖκ̂ₗ/κ̂²⟩ = Σ⟨ûᵢ*ûⱼêₖêₗ⟩`. -/
theorem M_mode_direction (κ e : Vec) (s : ℝ) (hs : s ≠ 0) (he : ∀ i, κ i = s * e i)
    (hn : nsq e = 1) (k l : Fin 3) : κ k * κ l / nsq κ = e k * e l := by
  have hκ : nsq κ = s ^ 2 := by
    simp only [nsq, dot, Fin.sum_univ_three] at hn ⊢
    rw [he 0, he 1, he 2]
    linear_combination s ^ 2 * hn
  rw [hκ, he k, he l]
  field_ring

/-- Exercise 11.15, Eqs. (11.102)–(11.103), in weak form: for a test function `g` of the
wavenumber, the delta function of a mode moves with `κ̂(t)`, `dκ̂ₗ/dt = −κ̂ₘAₘₗ` (11.80), so
`d/dt[g(κ̂)M] = (∂g/∂κₗ)(dκ̂ₗ/dt)M + g dM/dt` — the term `Aₘₗ ∂(κₘΦᵢⱼ)/∂κₗ` of (11.99) after
integration by parts (`Aₘₘ = 0`). -/
theorem rdt_spectrum_transport (A : Ten) (g : Vec → ℂ) (g' : Vec →L[ℝ] ℂ) (κ : ℝ → Vec)
    (M : ℝ → ℂ) (M' : ℂ) (t : ℝ) (hg : HasFDerivAt g g' (κ t))
    (hκ : HasDerivAt κ (fun l => -∑ m, κ t m * A m l) t) (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s => g (κ s) * M s)
      (g' (fun l => -∑ m, κ t m * A m l) * M t + g (κ t) * M') t :=
  (hg.comp_hasDerivAt t hκ).mul hM

/-- Exercise 11.15, Eqs. (11.99) and (11.104): if `dûⱼ/dt = −ûₖAⱼₖ + 2κ̂ⱼκ̂ₗAₗₖûₖ/κ̂²` (11.93)
for `û` and its conjugate `v = û*` (the coefficients being real), the amplitude
`⟨ûᵢ*ûⱼ⟩` of each delta function evolves by the local terms of (11.99):
`d(vᵢuⱼ)/dt = −Aᵢₖvₖuⱼ − Aⱼₖvᵢuₖ + 2Aₗₖ(κᵢκₗvₖuⱼ + κⱼκₗvᵢuₖ)/κ²`. -/
theorem rdt_amplitude (A : Fin 3 → Fin 3 → ℂ) (κ : Fin 3 → ℂ) (κ2 : ℂ) (u v u' v' : Fin 3 → ℂ)
    (hu : ∀ j, u' j = -∑ k, u k * A j k + 2 * κ j * (∑ l, ∑ k, κ l * A l k * u k) / κ2)
    (hv : ∀ j, v' j = -∑ k, v k * A j k + 2 * κ j * (∑ l, ∑ k, κ l * A l k * v k) / κ2)
    (i j : Fin 3) :
    v' i * u j + v i * u' j
      = -(∑ k, A i k * (v k * u j)) - ∑ k, A j k * (v i * u k)
        + 2 * ∑ l, ∑ k, A l k * (κ i * κ l / κ2 * (v k * u j) + κ j * κ l / κ2 * (v i * u k)) := by
  rw [hu, hv]
  simp only [Fin.sum_univ_three]
  ring

/-- Eqs. (11.118)–(11.121): for axisymmetric-expansion rapid distortion, at large times the
stresses are in the proportions `⟨u₁²⟩ = 2⟨u₂²⟩ = 2⟨u₃²⟩` (11.118), each growing as `e^{S_λt}`;
with `k = ⟨u₁²⟩` and the productions `P₁₁ = 4⟨u₁²⟩S_λ`, `P₂₂ = −2⟨u₂²⟩S_λ`, the balance
`d⟨uᵢuⱼ⟩/dt = Pᵢⱼ + R⁽ʳ⁾ᵢⱼ` (11.119) divided by `S_λk` is `diag(1, ½) = diag(4, −1) + diag(−3, 3/2)`
(11.120), and `R⁽ʳ⁾ᵢⱼ = −(9/10)(Pᵢⱼ − ⅔Pδᵢⱼ)` (11.121) with `P = ½Pᵢᵢ = S_λk`. -/
theorem axi_expansion_balance (a Sl t : ℝ) (ha : a ≠ 0) (hS : Sl ≠ 0) :
    HasDerivAt (fun t => a * Real.exp (Sl * t)) (Sl * (a * Real.exp (Sl * t))) t ∧
      ∀ E k : ℝ, E = Real.exp (Sl * t) → k = (2 * a * E + a * E + a * E) / 2 →
        Sl * (2 * a * E) / (Sl * k) = 1 ∧ Sl * (a * E) / (Sl * k) = 1 / 2 ∧
        4 * (2 * a * E) * Sl / (Sl * k) = 4 ∧ -2 * (a * E) * Sl / (Sl * k) = -1 ∧
        (Sl * (2 * a * E) - 4 * (2 * a * E) * Sl) / (Sl * k) = -3 ∧
        (Sl * (a * E) - -2 * (a * E) * Sl) / (Sl * k) = 3 / 2 ∧
        Sl * (2 * a * E) - 4 * (2 * a * E) * Sl
          = -(9 / 10) * (4 * (2 * a * E) * Sl
            - 2 / 3 * ((4 * (2 * a * E) * Sl + -2 * (a * E) * Sl + -2 * (a * E) * Sl) / 2)) ∧
        Sl * (a * E) - -2 * (a * E) * Sl
          = -(9 / 10) * (-2 * (a * E) * Sl
            - 2 / 3 * ((4 * (2 * a * E) * Sl + -2 * (a * E) * Sl + -2 * (a * E) * Sl) / 2)) := by
  refine ⟨?_, fun E k hE hk => ?_⟩
  · refine (((hasDerivAt_id' t).const_mul Sl).exp.const_mul a).congr_deriv ?_
    ring
  · have hE0 : E ≠ 0 := by
      rw [hE]
      exact (Real.exp_pos _).ne'
    have hk' : k = 2 * a * E := by
      rw [hk]
      ring
    subst hk'
    refine ⟨by field_ring, by field_ring, by field_ring, by field_ring, by field_ring,
      by field_ring, by ring, by ring⟩

/-! ### Elliptic relaxation in the log-law region -/

/-- Exercise 11.29, Eqs. (11.210)–(11.211): in the log-law region `L_D = cy` (with
`c² = C_L²κ²/C_μ^{3/2}`), `k` uniform, and the self-similar forms `R⁽ᵉ⁾ᵢⱼ = A/y`, `R̄ᵢⱼ = B/y`.
Then `L^q R⁽ᵉ⁾ = Ac^q y^{q−1}` has derivative `Ac^q(q − 1)y^{q−2}`;
`L^p` times it has derivative `Ac^{p+q}(q − 1)(p + q − 2)y^{p+q−3}`; and the model equation
`R⁽ᵉ⁾ − L^{2−p−q}∇·(L^p∇(L^qR⁽ᵉ⁾)) = R̄` (11.210) holds when
`A(1 − c²(q − 1)(p + q − 2)) = B`, i.e. `R⁽ᵉ⁾ᵢⱼ = R̄ᵢⱼ/[1 − (C_L²κ²/C_μ^{3/2})(q − 1)(p + q − 2)]`
(11.211). The printed Eq. (11.211) has `C_μ³` in place of `C_μ^{3/2}`, a misprint not on
Pope's list (see the corrigendum in the README): with `L_D = C_L L` and the log-law value
`L = k^{3/2}/ε = C_μ^{−3/4}κy`, `L_D² = (C_L²κ²/C_μ^{3/2})y²`; with Pope's `C_L = 0.2`,
`κ = 0.41`, `C_μ = 0.09` and Durbin's `p = q = 0`, the printed form would give
`R⁽ᵉ⁾ ≈ −0.06R̄` instead of `R⁽ᵉ⁾ ≈ 2.0R̄`. -/
theorem elliptic_relaxation_loglaw (A B c p q y : ℝ) (hy : 0 < y) (hc : 0 < c)
    (hsol : A * (1 - c ^ 2 * (q - 1) * (p + q - 2)) = B) :
    HasDerivAt (fun y => (c * y) ^ q * (A / y)) (A * c ^ q * (q - 1) * y ^ (q - 2)) y ∧
      HasDerivAt (fun y => (c * y) ^ p * (A * c ^ q * (q - 1) * y ^ (q - 2)))
        (A * c ^ (p + q) * (q - 1) * (p + q - 2) * y ^ (p + q - 3)) y ∧
      A / y - (c * y) ^ (2 - p - q) * (A * c ^ (p + q) * (q - 1) * (p + q - 2) * y ^ (p + q - 3))
        = B / y := by
  have hy0 : y ≠ 0 := hy.ne'
  have e1 : ∀ z, 0 < z → (c * z) ^ q * (A / z) = A * c ^ q * z ^ (q - 1) := by
    intro z hz
    rw [Real.mul_rpow hc.le hz.le, Real.rpow_sub_one hz.ne']
    ring
  have e2 : ∀ z, 0 < z → (c * z) ^ p * (A * c ^ q * (q - 1) * z ^ (q - 2))
      = A * c ^ (p + q) * (q - 1) * z ^ (p + q - 2) := by
    intro z hz
    rw [Real.mul_rpow hc.le hz.le, Real.rpow_add hc, show p + q - 2 = p + (q - 2) by ring,
      Real.rpow_add hz]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun y => (c * y) ^ q * (A / y)) =ᶠ[𝓝 y] fun z => A * c ^ q * z ^ (q - 1) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact e1 z hz
    have d1 := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hy0)).const_mul (A * c ^ q)
    refine (d1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]
    ring
  · have hev : (fun y => (c * y) ^ p * (A * c ^ q * (q - 1) * y ^ (q - 2)))
        =ᶠ[𝓝 y] fun z => A * c ^ (p + q) * (q - 1) * z ^ (p + q - 2) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact e2 z hz
    have d2 := (Real.hasDerivAt_rpow_const (p := p + q - 2) (Or.inl hy0)).const_mul
      (A * c ^ (p + q) * (q - 1))
    refine (d2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show p + q - 2 - 1 = p + q - 3 by ring]
    ring
  · have hc2 : c ^ (2 - p - q) * c ^ (p + q) = c ^ 2 := by
      rw [← Real.rpow_add hc, show 2 - p - q + (p + q) = (2 : ℝ) by ring, Real.rpow_two]
    have hy1 : y ^ (2 - p - q) * y ^ (p + q - 3) = y⁻¹ := by
      rw [← Real.rpow_add hy, show 2 - p - q + (p + q - 3) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    have e3 : (c * y) ^ (2 - p - q) * (A * c ^ (p + q) * (q - 1) * (p + q - 2) * y ^ (p + q - 3))
        = A * c ^ 2 * (q - 1) * (p + q - 2) / y := by
      rw [Real.mul_rpow hc.le hy.le]
      calc c ^ (2 - p - q) * y ^ (2 - p - q)
            * (A * c ^ (p + q) * (q - 1) * (p + q - 2) * y ^ (p + q - 3))
          = A * (c ^ (2 - p - q) * c ^ (p + q)) * (q - 1) * (p + q - 2)
            * (y ^ (2 - p - q) * y ^ (p + q - 3)) := by ring
        _ = A * c ^ 2 * (q - 1) * (p + q - 2) / y := by
          rw [hc2, hy1]
          ring
    rw [e3, ← hsol]
    ring

/-! ### Nonlinear viscosity models for two-dimensional flows -/

/-- Eq. (11.232): the LRR-IP coefficient
`C_μ ≡ (2/3)λ/(1 − (2/3)λ²Ŝ²ᵢᵢ − 2λ²Ω̂²ᵢᵢ)` (`S2` = `Ŝ²ᵢᵢ`, `W2` = `Ω̂²ᵢᵢ`). -/
def lrrIPCmu (lam S2 W2 : ℝ) : ℝ := 2 / 3 * lam / (1 - 2 / 3 * lam ^ 2 * S2 - 2 * lam ^ 2 * W2)

/-- Exercise 11.36, Eq. (11.239): Pope's (1975) coefficients `G⁽¹⁾ = −C_μ`, `G⁽²⁾ = −C_μgγ₃`,
`G⁽³⁾ = 2C_μgγ₂` (`G⁽⁴⁻¹⁰⁾ = 0`) of the nonlinear viscosity model corresponding to (11.223). -/
def popeCoeffs (Cμ g γ2 γ3 : ℝ) : ℝ × ℝ × ℝ := (-Cμ, -Cμ * g * γ3, 2 * Cμ * g * γ2)

/-- Exercise 11.36: with the LRR-IP entries of Table 11.5 (`g⁻¹ = C_R − 1 + P/ε`,
`γ₂ = γ₃ = 1 − C₂`), Eq. (11.239) reproduces the coefficients (11.230)–(11.231). -/
theorem popeCoeffs_lrrIP (Cμ C2 CR Pe : ℝ) :
    popeCoeffs Cμ (1 / (CR - 1 + Pe)) (1 - C2) (1 - C2) = lrrIPCoeffs Cμ C2 CR Pe := by
  unfold popeCoeffs lrrIPCoeffs
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- Exercise 11.33, Eq. (11.233): for a statistically two-dimensional flow the (normalized) mean
rate of strain has `S₁₃ = S₂₃ = S₃₃ = 0` and `S₁₁ + S₂₂ = 0`; then `S²ᵢⱼ = ½δ⁽²⁾ᵢⱼS²ₖₖ`
(`δ⁽²⁾ = diag(1, 1, 0)`, Eq. (11.234)). -/
theorem planar_strain_square (S : Ten) (h10 : S 1 0 = S 0 1) (h02 : S 0 2 = 0) (h20 : S 2 0 = 0)
    (h12 : S 1 2 = 0) (h21 : S 2 1 = 0) (h22 : S 2 2 = 0) (h11 : S 1 1 = -S 0 0) (i j : Fin 3) :
    ∑ k, S i k * S k j = 1 / 2 * kd2 i j * ∑ k, ∑ l, S k l * S l k := by
  have k00 : kd2 0 0 = 1 := if_pos ⟨rfl, by decide⟩
  have k11 : kd2 1 1 = 1 := if_pos ⟨rfl, by decide⟩
  have k22 : kd2 2 2 = 0 := if_neg fun h => h.2 rfl
  have k01 : kd2 0 1 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k02 : kd2 0 2 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k10 : kd2 1 0 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k12 : kd2 1 2 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k20 : kd2 2 0 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k21 : kd2 2 1 = 0 := if_neg fun h => absurd h.1 (by decide)
  revert i j
  refine fin3_ind ?_ ?_ ?_ <;> refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, h10, h02, h20, h12, h21, h22, h11, k00, k11, k22, k01, k02,
      k10, k12, k20, k21] <;> ring

/-- Exercise 11.33, Eqs. (11.235)–(11.236): hence the basis tensor
`T⁽³⁾ᵢⱼ = S²ᵢⱼ − ⅓S²ₖₖδᵢⱼ` equals `−S²ₖₖT⁽⁰⁾ᵢⱼ` with `T⁽⁰⁾ᵢⱼ ≡ ⅓δᵢⱼ − ½δ⁽²⁾ᵢⱼ`. -/
theorem planar_T3 (S : Ten) (h10 : S 1 0 = S 0 1) (h02 : S 0 2 = 0) (h20 : S 2 0 = 0)
    (h12 : S 1 2 = 0) (h21 : S 2 1 = 0) (h22 : S 2 2 = 0) (h11 : S 1 1 = -S 0 0) (i j : Fin 3) :
    ∑ k, S i k * S k j - 1 / 3 * (∑ k, ∑ l, S k l * S l k) * kd i j
      = -(∑ k, ∑ l, S k l * S l k) * (1 / 3 * kd i j - 1 / 2 * kd2 i j) := by
  rw [planar_strain_square S h10 h02 h20 h12 h21 h22 h11 i j]
  ring

/-- Exercise 11.34, Eqs. (11.237)–(11.238): with `T⁽³⁾ᵢⱼ = −S²ₖₖT⁽⁰⁾ᵢⱼ` and `T⁽⁰⁾` constant, the
divergence `∂(2kG⁽³⁾T⁽³⁾ᵢⱼ)/∂xᵢ` is `Σᵢ 2(−T⁽⁰⁾ᵢⱼ)gᵢ` with `gᵢ = ∂(kG⁽³⁾S²ₖₖ)/∂xᵢ`; in a
two-dimensional flow (`g₃ = 0`) this is `⅓gⱼ`, i.e. `∂(⅓kG⁽³⁾S²ₖₖ)/∂xⱼ` — a gradient, which can be
absorbed into the modified pressure. -/
theorem T3_divergence_2d (g : Vec) (hg : g 2 = 0) (j : Fin 3) :
    ∑ i, 2 * (-(1 / 3 * kd i j - 1 / 2 * kd2 i j)) * g i = 1 / 3 * g j := by
  have k00 : kd2 0 0 = 1 := if_pos ⟨rfl, by decide⟩
  have k11 : kd2 1 1 = 1 := if_pos ⟨rfl, by decide⟩
  have k22 : kd2 2 2 = 0 := if_neg fun h => h.2 rfl
  have k01 : kd2 0 1 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k02 : kd2 0 2 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k10 : kd2 1 0 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k12 : kd2 1 2 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k20 : kd2 2 0 = 0 := if_neg fun h => absurd h.1 (by decide)
  have k21 : kd2 2 1 = 0 := if_neg fun h => absurd h.1 (by decide)
  revert j
  refine fin3_ind ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, pope_idx, k00, k11, k22, k01, k02, k10, k12, k20, k21, hg] <;>
    ring

end PopeTF.Ch11
