import PopeTF.Ch06.Scales

/-!
# Fourier modes and velocity spectra (Pope, Sections 6.4–6.7)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The orthogonality of Fourier modes, the projection tensor, the viscous decay of a Fourier mode,
the isotropic spectrum tensor, one-dimensional and power-law spectra, the one-dimensional
Kolmogorov spectrum, the model spectrum, and the scaling exponents of refined similarity.

## Main results

* `fourier_orthogonal` — `∫₀ᴸ e^{2πinx/L} dx = L` for `n = 0` and `0` otherwise, Eq. (6.122).
* `proj`, `proj_kappa`, `proj_idem`, `proj_trace`, `proj_solenoidal` — the projection
  `Pⱼₖ = δⱼₖ − κⱼκₖ/κ²` onto the plane normal to `κ`, Eqs. (6.128)–(6.133).
* `mode_viscous_decay` — `û(κ, t) = û(κ, 0)e^{−νκ²t}`, Eq. (6.144).
* `iso_spectrum_trace` — for `Φᵢⱼ = E/(4πκ²) Pᵢⱼ`, `½Φᵢᵢ = E/(4πκ²)`, Eq. (6.193).
* `L11_of_E11` — `L₁₁ = πE₁₁(0)/(2u₁²)`, Eq. (6.213).
* `powerLaw_E`, `powerLaw_E22` — for `E₁₁ = C₁Aκ^{−p}`, `E = ½p(2 + p)C₁Aκ^{−p}` and
  `E₂₂ = ½(1 + p)C₁Aκ^{−p}`, Eqs. (6.217)–(6.218), (6.228)–(6.232).
* `E11_of_kolmogorov` — the `−5/3` spectrum gives `E₁₁ = (18/55)Cε^{2/3}κ₁^{−5/3}`, i.e.
  `C₁ = (18/55)C`, and `C₁′ = (4/3)C₁ = (24/55)C`, Eqs. (6.216), (6.239)–(6.243).
* `modelSpectrum`, `fEta_zero`, `fEta_exponential`, `fL_tendsto_one` — the model spectrum, with
  `f_η(0) = 1`, `f_η = exp(−βκη)` for `c_η = 0`, and `f_L(κL) → 1` as `κL → ∞`,
  Eqs. (6.246)–(6.249).
* `zeta`, `zeta_three`, `zeta_six` — the scaling exponents of the log-normal refined similarity
  model, `ζₙ = n/3 − μn(n − 3)/18` (Section 6.7.4), Eq. (6.323).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory Filter Topology

/-- Eq. (6.122): orthogonality of Fourier modes on `[0, L]`. -/
theorem fourier_orthogonal (L : ℝ) (hL : L ≠ 0) (n : ℤ) :
    ∫ x in (0 : ℝ)..L, Complex.exp (2 * π * Complex.I * n * x / L) = if n = 0 then (L : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * π * Complex.I * n / L : ℂ) ≠ 0 := by
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ)
        Complex.I_ne_zero) hn') hL'
    have h := integral_exp_mul_complex (a := 0) (b := L) hc
    have e : ∀ x : ℝ, 2 * π * Complex.I * n * x / L = 2 * π * Complex.I * n / L * x := by
      intro x; ring
    simp only [e, h]
    have e2 : 2 * π * Complex.I * n / L * (L : ℂ) = n * (2 * π * Complex.I) := by
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
      field_simp; ring
    rw [e2, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-! ### The projection tensor -/

/-- Eq. (6.133): the projection tensor `Pⱼₖ ≡ δⱼₖ − κⱼκₖ/κ²` (so that `Ĝ⊥ⱼ = PⱼₖĜₖ`,
Eqs. (6.130)–(6.132)). -/
noncomputable def proj (κ : Vec) : Ten := fun j k => kd j k - κ j * κ k / nsq κ

/-- `Pⱼₖκₖ = 0`: the projection annihilates the wavevector. -/
theorem proj_kappa (κ : Vec) (hκ : nsq κ ≠ 0) (j : Fin 3) : ∑ k, proj κ j k * κ k = 0 := by
  have hS : κ 0 * κ 0 + κ 1 * κ 1 + κ 2 * κ 2 = nsq κ := by rw [nsq, dot_expand]
  have hI : nsq κ * (nsq κ)⁻¹ = 1 := mul_inv_cancel₀ hκ
  have e2 : kd j 0 * κ 0 + kd j 1 * κ 1 + kd j 2 * κ 2 = κ j := by
    rw [← sum_kd_mul j κ, Fin.sum_univ_three]
  simp only [proj, Fin.sum_univ_three, div_eq_mul_inv]
  linear_combination e2 - (κ j * (nsq κ)⁻¹) * hS - κ j * hI

/-- `PⱼₖPₖₗ = Pⱼₗ`: the projection is idempotent. -/
theorem proj_idem (κ : Vec) (hκ : nsq κ ≠ 0) (j l : Fin 3) :
    ∑ k, proj κ j k * proj κ k l = proj κ j l := by
  have hS : κ 0 * κ 0 + κ 1 * κ 1 + κ 2 * κ 2 = nsq κ := by rw [nsq, dot_expand]
  have hI : nsq κ * (nsq κ)⁻¹ = 1 := mul_inv_cancel₀ hκ
  have e1 : kd j 0 * kd 0 l + kd j 1 * kd 1 l + kd j 2 * kd 2 l = kd j l := by
    rw [← sum_kd_kd j l, Fin.sum_univ_three]
  have e2 : kd j 0 * κ 0 + kd j 1 * κ 1 + kd j 2 * κ 2 = κ j := by
    rw [← sum_kd_mul j κ, Fin.sum_univ_three]
  have e3 : κ 0 * kd 0 l + κ 1 * kd 1 l + κ 2 * kd 2 l = κ l := by
    rw [← sum_mul_kd l κ, Fin.sum_univ_three]
  simp only [proj, Fin.sum_univ_three, div_eq_mul_inv]
  linear_combination e1 - ((nsq κ)⁻¹ * κ l) * e2 - ((nsq κ)⁻¹ * κ j) * e3
    + ((nsq κ)⁻¹ ^ 2 * κ j * κ l) * hS + (κ j * κ l * (nsq κ)⁻¹) * hI

/-- `Pⱼⱼ = 2`. -/
theorem proj_trace (κ : Vec) (hκ : nsq κ ≠ 0) : tr (proj κ) = 2 := by
  have e : nsq κ = κ 0 * κ 0 + κ 1 * κ 1 + κ 2 * κ 2 := by rw [nsq, dot_expand]
  simp only [tr_expand, proj, kd_0_0, kd_1_1, kd_2_2]
  rw [e] at hκ ⊢; field_ring

/-- Eqs. (6.128)–(6.132): if `κ · û = 0` (continuity, (6.128)) then `Pⱼₖûₖ = ûⱼ`. -/
theorem proj_solenoidal (κ u : Vec) (hu : dot κ u = 0) (j : Fin 3) :
    ∑ k, proj κ j k * u k = u j := by
  have e : ∑ k, proj κ j k * u k = u j - κ j * dot κ u / nsq κ := by
    simp only [proj, dot, sub_mul, Finset.sum_sub_distrib, sum_kd_mul]
    rw [Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [e, hu]; ring

/-- Eq. (6.144): in the absence of nonlinear transfer a Fourier mode decays as
`û(κ, t) = û(κ, 0)e^{−νκ²t}`, solving `dû/dt = −νκ²û`. -/
theorem mode_viscous_decay (u0 ν κ2 t : ℝ) :
    HasDerivAt (fun t => u0 * exp (-ν * κ2 * t)) (-ν * κ2 * (u0 * exp (-ν * κ2 * t))) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-ν * κ2))).exp).const_mul u0
  refine h.congr_deriv ?_
  ring

/-- Eq. (6.193): in isotropic turbulence `Φᵢⱼ = (E/(4πκ²))Pᵢⱼ`, whose half-trace is
`E/(4πκ²)` (so that integrating over the sphere `|κ| = κ` returns `E(κ)`, Eq. (6.188)). -/
theorem iso_spectrum_trace (κ : Vec) (hκ : nsq κ ≠ 0) (E : ℝ) :
    1 / 2 * tr (fun i j => E / (4 * π * nsq κ) * proj κ i j) = E / (4 * π * nsq κ) := by
  have h := proj_trace κ hκ
  rw [tr_expand] at h ⊢
  rw [show E / (4 * π * nsq κ) * proj κ 0 0 + E / (4 * π * nsq κ) * proj κ 1 1
      + E / (4 * π * nsq κ) * proj κ 2 2
      = E / (4 * π * nsq κ) * (proj κ 0 0 + proj κ 1 1 + proj κ 2 2) by ring, h]
  ring

/-- Eq. (6.213): with `E₁₁(κ₁) = (2/π)∫₀^∞ R₁₁(r) cos(κ₁r) dr` and `R₁₁ = u₁²f`, at `κ₁ = 0`
`E₁₁(0) = (2/π)u₁²L₁₁`, i.e. `L₁₁ = πE₁₁(0)/(2u₁²)`. -/
theorem L11_of_E11 (u2 L11 : ℝ) (hu : u2 ≠ 0) :
    L11 = π * (2 / π * (u2 * L11)) / (2 * u2) := by
  have hπ := Real.pi_ne_zero
  field_ring

/-! ### Power-law spectra -/

/-- Eqs. (6.217) and (6.228)–(6.230): for the one-dimensional spectrum `E₁₁ = C₁Aκ^{−p}`, the
energy spectrum `E = ½κ³ d/dκ(κ⁻¹ dE₁₁/dκ)` is `½p(2 + p)C₁Aκ^{−p}`. -/
theorem powerLaw_E (C1 A p κ : ℝ) (hκ : 0 < κ) :
    HasDerivAt (fun s => s⁻¹ * (-p * C1 * A * s ^ (-p - 1)))
        (p * (p + 2) * C1 * A * κ ^ (-p - 3)) κ ∧
      1 / 2 * κ ^ 3 * (p * (p + 2) * C1 * A * κ ^ (-p - 3)) = 1 / 2 * p * (2 + p) * C1 * A * κ ^ (-p) := by
  have hκ' := hκ.ne'
  constructor
  · have h := (hasDerivAt_inv hκ').mul
      (((hasDerivAt_id' κ).rpow_const (p := -p - 1) (Or.inl hκ')).const_mul (-p * C1 * A))
    refine h.congr_deriv ?_
    rw [show -p - 1 - 1 = -p - 3 + 1 by ring, Real.rpow_add hκ, Real.rpow_one,
      show -p - 1 = -p - 3 + 2 by ring, Real.rpow_add hκ, Real.rpow_two]
    field_ring
  · have e : κ ^ (-p) = κ ^ (-p - 3) * κ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hκ]; congr 1; push_cast; ring
    rw [e]; ring

/-- Eqs. (6.218) and (6.231)–(6.232): `E₂₂ = ½(E₁₁ − κ dE₁₁/dκ)` is `½(1 + p)C₁Aκ^{−p}` for
`E₁₁ = C₁Aκ^{−p}`; for `p = 5/3` this is `C₁′ = (4/3)C₁` (6.243). -/
theorem powerLaw_E22 (C1 A p κ : ℝ) (hκ : 0 < κ) :
    1 / 2 * (C1 * A * κ ^ (-p) - κ * (C1 * A * (-p * κ ^ (-p - 1))))
      = 1 / 2 * (1 + p) * C1 * A * κ ^ (-p) := by
  rw [show -p - 1 = -p + -1 by ring, Real.rpow_add hκ, Real.rpow_neg_one]
  have hκ' := hκ.ne'
  field_ring

theorem C1prime_43 (C1 : ℝ) : 1 / 2 * (1 + 5 / 3) * C1 = 4 / 3 * C1 := by ring

/-- Eqs. (6.216) and (6.239)–(6.242): for the Kolmogorov spectrum `E = Cκ^{−5/3}` (with
`ε^{2/3}` absorbed in `C`), `E₁₁(κ₁) = ∫_{κ₁}^∞ (E/κ)(1 − κ₁²/κ²) dκ = (18/55)Cκ₁^{−5/3}`. -/
theorem E11_of_kolmogorov (C κ1 : ℝ) (hκ1 : 0 < κ1) :
    ∫ κ in Set.Ioi κ1, C * κ ^ (-(5 / 3) : ℝ) / κ * (1 - κ1 ^ 2 / κ ^ 2)
      = 18 / 55 * C * κ1 ^ (-(5 / 3) : ℝ) := by
  have hfun : Set.EqOn (fun κ => C * κ ^ (-(5 / 3) : ℝ) / κ * (1 - κ1 ^ 2 / κ ^ 2))
      (fun κ => C * κ ^ (-(8 / 3) : ℝ) - C * κ1 ^ 2 * κ ^ (-(14 / 3) : ℝ)) (Set.Ioi κ1) := by
    intro κ hκ
    have hκ0 : 0 < κ := lt_trans hκ1 hκ
    have h1 : κ ^ (-(8 / 3) : ℝ) = κ ^ (-(5 / 3) : ℝ) / κ := by
      rw [show (-(8 / 3) : ℝ) = -(5 / 3) - 1 by norm_num, Real.rpow_sub hκ0, Real.rpow_one]
    have h3 : κ ^ (3 : ℝ) = κ ^ 3 := by exact_mod_cast Real.rpow_natCast κ 3
    have h2 : κ ^ (-(14 / 3) : ℝ) = κ ^ (-(5 / 3) : ℝ) / κ ^ 3 := by
      rw [show (-(14 / 3) : ℝ) = -(5 / 3) - 3 by norm_num, Real.rpow_sub hκ0, h3]
    show C * κ ^ (-(5 / 3) : ℝ) / κ * (1 - κ1 ^ 2 / κ ^ 2)
      = C * κ ^ (-(8 / 3) : ℝ) - C * κ1 ^ 2 * κ ^ (-(14 / 3) : ℝ)
    rw [h1, h2]
    have hκ0' := hκ0.ne'
    field_ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have i1 : IntegrableOn (fun κ : ℝ => κ ^ (-(8 / 3) : ℝ)) (Set.Ioi κ1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hκ1
  have i2 : IntegrableOn (fun κ : ℝ => κ ^ (-(14 / 3) : ℝ)) (Set.Ioi κ1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hκ1
  rw [integral_sub (i1.const_mul C) (i2.const_mul (C * κ1 ^ 2)), integral_mul_left,
    integral_mul_left, integral_Ioi_rpow_of_lt (by norm_num) hκ1,
    integral_Ioi_rpow_of_lt (by norm_num) hκ1]
  have e1 : κ1 ^ (-(8 / 3) + 1 : ℝ) = κ1 ^ (-(5 / 3) : ℝ) := by norm_num
  have e2 : κ1 ^ (-(14 / 3) + 1 : ℝ) = κ1 ^ (-(5 / 3) : ℝ) / κ1 ^ 2 := by
    rw [show (-(14 / 3) + 1 : ℝ) = -(5 / 3) - 2 by norm_num, Real.rpow_sub hκ1, Real.rpow_two]
  rw [e1, e2]
  have := hκ1.ne'
  field_ring

/-! ### The model spectrum -/

/-- The large-scale function of the model spectrum, Eq. (6.247). -/
noncomputable def fL (cL p0 x : ℝ) : ℝ := (x / Real.sqrt (x ^ 2 + cL)) ^ (5 / 3 + p0)

/-- The dissipation-range function of the model spectrum, Eq. (6.248). -/
noncomputable def fEta (β cη x : ℝ) : ℝ := exp (-β * ((x ^ 4 + cη ^ 4) ^ (1 / 4 : ℝ) - cη))

/-- The model spectrum, Eq. (6.246): `E = Cε^{2/3}κ^{−5/3} f_L(κL) f_η(κη)`. -/
noncomputable def modelSpectrum (C ε L η cL p0 β cη κ : ℝ) : ℝ :=
  C * ε ^ (2 / 3 : ℝ) * κ ^ (-(5 / 3) : ℝ) * fL cL p0 (κ * L) * fEta β cη (κ * η)

/-- `f_η(0) = 1` (for `c_η ≥ 0`). -/
theorem fEta_zero (β cη : ℝ) (hc : 0 ≤ cη) : fEta β cη 0 = 1 := by
  unfold fEta
  rw [show (0 : ℝ) ^ 4 + cη ^ 4 = cη ^ 4 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

/-- Eq. (6.249): for `c_η = 0` the dissipation-range function is `exp(−βκη)` (for `κη ≥ 0`). -/
theorem fEta_exponential (β x : ℝ) (hx : 0 ≤ x) : fEta β 0 x = exp (-β * x) := by
  unfold fEta
  rw [show x ^ 4 + (0 : ℝ) ^ 4 = x ^ 4 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `f_L(κL) → 1` as `κL → ∞`: the model spectrum reduces to the Kolmogorov spectrum at
wavenumbers large compared with `1/L`. -/
theorem fL_tendsto_one (cL p0 : ℝ) (hc : 0 ≤ cL) : Tendsto (fL cL p0) atTop (𝓝 1) := by
  have key : ∀ x : ℝ, 0 < x → x / Real.sqrt (x ^ 2 + cL) = 1 / Real.sqrt (1 + cL * (x⁻¹) ^ 2) := by
    intro x hx
    have h1 : Real.sqrt (x ^ 2 + cL) = x * Real.sqrt (1 + cL * x⁻¹ ^ 2) := by
      have e : x * Real.sqrt (1 + cL * x⁻¹ ^ 2) = Real.sqrt (x ^ 2 * (1 + cL * x⁻¹ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
      rw [e]
      have hx' := hx.ne'
      congr 1; field_ring
    rw [h1]
    have hs : 0 < Real.sqrt (1 + cL * x⁻¹ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_ring
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun x : ℝ => 1 / Real.sqrt (1 + cL * x⁻¹ ^ 2)) atTop
      (𝓝 (1 / Real.sqrt (1 + cL * 0 ^ 2))) :=
    (tendsto_const_nhds.div ((tendsto_const_nhds.add ((hinv.pow 2).const_mul cL)).sqrt)
      (by norm_num))
  have h3 := h2.rpow_const (p := 5 / 3 + p0) (Or.inl (by norm_num))
  have hval : (1 / Real.sqrt (1 + cL * (0 : ℝ) ^ 2)) ^ (5 / 3 + p0) = 1 := by simp
  rw [hval] at h3
  refine h3.congr' (eventually_gt_atTop 0 |>.mono fun x hx => ?_)
  unfold fL
  rw [key x hx]

/-! ### Refined similarity -/

/-- Eq. (6.323): the scaling exponents of the structure functions in the log-normal model of
Kolmogorov's refined similarity hypotheses (Section 6.7.4): `⟨(Δ_r u)ⁿ⟩ ∼ r^{ζₙ}` with
`ζₙ = n/3 − μn(n − 3)/18`. -/
noncomputable def zeta (μ n : ℝ) : ℝ := n / 3 - μ * n * (n - 3) / 18

/-- The 4/5 law fixes `ζ₃ = 1`, independent of the intermittency exponent `μ`. -/
theorem zeta_three (μ : ℝ) : zeta μ 3 = 1 := by unfold zeta; ring

/-- `ζ₆ = 2 − μ`: the intermittency exponent `μ` measures the departure of the sixth-order
exponent from Kolmogorov's value `2`. -/
theorem zeta_six (μ : ℝ) : zeta μ 6 = 2 - μ := by unfold zeta; ring

/-- `ζₙ = n/3 + τ_{n/3}` with `τ_q = −μq(q − 1)/2` the exponent of `⟨ε_r^q⟩ ∝ r^{τ_q}` for
log-normal `ε_r`. -/
theorem zeta_lognormal (μ n : ℝ) : zeta μ n = n / 3 + -(μ * (n / 3) * (n / 3 - 1) / 2) := by
  unfold zeta; ring

end PopeTF.Ch06
