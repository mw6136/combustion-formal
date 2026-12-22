import LawCP.Ch11.TurbulentCombustion

/-!
# Statistics, the averaged equations, and the closure models (Law, Chapter 11)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch11.TurbulentCombustion` with:

* the statistics of Section 11.1: the mean of a function (11.1.3) and the central moments
  (11.1.4) from a pdf, the marginal and conditional pdfs (11.1.7)–(11.1.8), the Favre average
  from the joint pdf of density and velocity (11.1.13), the bounds on the two-point correlation
  (11.1.16) from the Cauchy–Schwarz inequality, the integral scale of an exponential correlation
  (11.1.17), and the isotropic kinetic energy (11.1.18);
* the conservation equations (11.2.1)–(11.2.5): the material derivative and the viscous stress;
* the averaged equations (11.2.6)–(11.2.10), derived for an ensemble average, which commutes with
  differentiation, together with the Favre splitting of the convective flux, and the moment
  equations (11.2.20) and (11.2.25)–(11.2.27) through the product rule for the material derivative
  and the trace of the Reynolds-stress production (the printed (11.2.27) has the wrong sign on the
  production term and lacks the factor 2 on the reaction term; see the corrigendum in the README);
* the closure models (11.2.11), (11.2.21)–(11.2.24), (11.2.35), (11.2.42)–(11.2.45),
  (11.3.41)–(11.3.42), and (11.4.13)–(11.4.15), with the properties that the text attributes to
  them, the definition (11.2.18) of the dissipation rate (with the molecular viscosity, where the
  book prints the turbulent one; see the corrigendum in the README), and the zeroth moment of the
  pdf equations (11.2.38)–(11.2.39);
* the LES filter (11.2.28), the sharp cutoff filter (11.2.31), and the filtered momentum flux
  (11.2.32);
* the progress variable (11.3.27), its equation (11.3.30), the BML pdf (11.3.32)–(11.3.33) and the
  mean reaction rate (11.3.40), and the mixture-fraction equations (11.4.11)–(11.4.12).

## Main results

* `pdfMean` — the mean `ḡ = ∫ g(u)P(u) du` of a function of a random variable with pdf `P`,
  Eq. (11.1.3).
* `correlation_bounds` — the normalized two-point correlation has `R₁₁(0) = 1` and, for
  homogeneous turbulence, `|R₁₁(r)| ≤ 1`, Eq. (11.1.16).
* `material_derivative` — by the product rule and continuity (11.2.1), the conservative
  derivatives `∂(ρφ)/∂t` and `∂(ρu_αφ)/∂x_α` add up to `ρ∂φ/∂t + ρu_α∂φ/∂x_α`,
  Eqs. (11.2.1)–(11.2.4).
* `viscousStress_symm_trace` — the viscous stress `viscousStress` is symmetric and traceless,
  Eq. (11.2.5).
* `averaged_continuity` — if every realization satisfies continuity, the ensemble average
  `ensembleMean` gives `∂ρ̄/∂t + ∂(ρ̄ũ_α)/∂x_α = 0`, Eq. (11.2.6).
* `averaged_balance` — the averaged balance laws, with the Reynolds flux beside the molecular
  flux, Eqs. (11.2.7)–(11.2.9), (11.3.30), and (11.4.11).
* `gradient_transport` — a gradient-transport flux `−(μ_T/σ)∇φ̃` points down the gradient,
  Eqs. (11.2.11), (11.2.21), and (11.4.13)–(11.4.14).
* `boussinesq_production` — the production `P_k = −R_αβ∂ũ_β/∂x_α` under the Boussinesq closure,
  Eqs. (11.2.22)–(11.2.23).
* `les_convective_split` — the filtered convective flux is the resolved part plus the subgrid
  stress, Eqs. (11.2.32)–(11.2.33).
* `eddy_dissipation` — the eddy-dissipation rate is nonnegative, bounded by each of its three
  rates, and zero when there is no product, Eq. (11.2.43).
* `flamelet_crossing_rate` — the flamelet rate `w̄ = ρ_us_LI₀c̃(1 − c̃)/ℓ_crossing` is at most its
  value at `c̃ = 1/2`, Eqs. (11.2.44)–(11.2.45) and (11.3.41)–(11.3.42).
* `bml_pdf` — the normalized BML pdf has `α + β + γ = 1` and `w̄ = γ∫₀¹w(c)f(c) dc`,
  Eqs. (11.3.32)–(11.3.33) and (11.3.40).
* `scalar_variance_decay` — in homogeneous mixing the Favre variance of the mixture fraction
  decays exponentially, Eq. (11.4.15).
-/

open Real Filter Topology MeasureTheory Set

namespace LawCP.Turbulent

/-! ### Section 11.1: statistics from probability density functions -/

/-- Eq. (11.1.3): the mean `ḡ = ∫ g(u)P(u) du` of a function of a random variable with pdf `P`. -/
noncomputable def pdfMean (P g : ℝ → ℝ) : ℝ := ∫ u, g u * P u

/-- Eq. (11.1.3): the mean is linear in `g`. -/
theorem pdfMean_linear {P g h : ℝ → ℝ} (a b : ℝ) (hg : Integrable fun u => g u * P u)
    (hh : Integrable fun u => h u * P u) :
    pdfMean P (fun u => a * g u + b * h u) = a * pdfMean P g + b * pdfMean P h := by
  show ∫ u, (a * g u + b * h u) * P u = a * (∫ u, g u * P u) + b * ∫ u, h u * P u
  have e : (fun u => (a * g u + b * h u) * P u) = fun u => a * (g u * P u) + b * (h u * P u) := by
    funext u
    ring
  rw [e, integral_add (hg.const_mul a) (hh.const_mul b), integral_mul_left, integral_mul_left]

/-- Eq. (11.1.4): the `n`th central moment is a combination of the moments (11.1.2),
`∫(u − m)ⁿP du = Σₖ C(n, k)(−m)^{n−k}∫uᵏP du`. -/
theorem central_moment_expansion {P : ℝ → ℝ} {m : ℝ} (n : ℕ)
    (hP : ∀ k ∈ Finset.range (n + 1), Integrable fun u => u ^ k * P u) :
    ∫ u, (u - m) ^ n * P u
      = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-m) ^ (n - k) * ∫ u, u ^ k * P u := by
  have e : (fun u => (u - m) ^ n * P u)
      = fun u => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-m) ^ (n - k) * (u ^ k * P u) := by
    funext u
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_left]
  · intro k hk
    exact (hP k hk).const_mul _

/-- Eq. (11.1.7): the marginal pdf `P(u) = ∫P(u, v) dv` carries the total probability of the joint
pdf, `∫P(u) du = ∫∫P(u, v) du dv` (Fubini). -/
theorem marginal_pdf_total {P : ℝ × ℝ → ℝ} (hP : Integrable P (volume.prod volume)) :
    ∫ u, (∫ v, P (u, v)) = ∫ z, P z ∂(volume.prod volume) :=
  (integral_prod P hP).symm

/-- Eq. (11.1.8): with the marginal `P(v) = ∫P(u, v) du ≠ 0`, the conditional pdf
`P(u | v) = P(u, v)/P(v)` gives `P(u, v) = P(u | v)P(v)` and is itself normalized. -/
theorem conditional_pdf {P : ℝ × ℝ → ℝ} {v : ℝ} (hv : ∫ u, P (u, v) ≠ 0) :
    (∀ u, P (u, v) = P (u, v) / (∫ u, P (u, v)) * ∫ u, P (u, v)) ∧
      ∫ u, P (u, v) / (∫ u, P (u, v)) = 1 := by
  refine ⟨fun u => by field_simp_ring, ?_⟩
  rw [integral_div, div_self hv]

/-- Eq. (11.1.13): with the joint pdf `P(ρ, u)`, `ρ̄ = ∫∫ρP` and `ρ̄g̃ = ∫∫ρg(u)P`; then the density-weighted
fluctuation `g − g̃` has zero density-weighted mean, `∫∫ρ(g − g̃)P = 0`, which is (11.1.12). -/
theorem favre_joint_pdf {P : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {ρbar gt : ℝ}
    (h1 : Integrable (fun z : ℝ × ℝ => z.1 * P z) (volume.prod volume))
    (h2 : Integrable (fun z : ℝ × ℝ => z.1 * g z.2 * P z) (volume.prod volume))
    (hρ : ρbar = ∫ z, z.1 * P z ∂(volume.prod volume))
    (hg : ρbar * gt = ∫ z, z.1 * g z.2 * P z ∂(volume.prod volume)) :
    ∫ z, z.1 * (g z.2 - gt) * P z ∂(volume.prod volume) = 0 := by
  have e : (fun z : ℝ × ℝ => z.1 * (g z.2 - gt) * P z)
      = fun z => z.1 * g z.2 * P z - gt * (z.1 * P z) := by
    funext z
    ring
  rw [e, integral_sub h2 (h1.const_mul gt), integral_mul_left, ← hρ, ← hg]
  ring

section Correlation

variable {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ)

/-- The Cauchy–Schwarz inequality for a positive linear mean: `⟨fg⟩² ≤ ⟨f²⟩⟨g²⟩`. -/
theorem mean_cauchy_schwarz (hpos : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ M f) (f g : Ω → ℝ) :
    M (fun ω => f ω * g ω) ^ 2 ≤ M (fun ω => f ω ^ 2) * M (fun ω => g ω ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ M (fun ω => g ω ^ 2) * t * t + 2 * M (fun ω => f ω * g ω) * t
      + M (fun ω => f ω ^ 2) := by
    intro t
    have e : (fun ω => (f ω + t * g ω) ^ 2) = (fun ω => f ω ^ 2)
        + (2 * t) • (fun ω => f ω * g ω) + (t * t) • (fun ω => g ω ^ 2) := by
      funext ω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := hpos (fun ω => (f ω + t * g ω) ^ 2) fun ω => sq_nonneg _
    rw [e, map_add, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul] at h
    linarith
  have hd : discrim (M (fun ω => g ω ^ 2)) (2 * M (fun ω => f ω * g ω)) (M (fun ω => f ω ^ 2))
      ≤ 0 := discrim_le_zero fun x => by nlinarith [hq x]
  unfold discrim at hd
  nlinarith [hd]

/-- Eq. (11.1.16): the normalized two-point correlation `R₁₁(r) = ⟨u′(x)u′(x + r)⟩/⟨u′(x)²⟩` satisfies
`R₁₁(0) = 1` and, for homogeneous turbulence (`⟨u′(x + r)²⟩ = ⟨u′(x)²⟩`), `|R₁₁(r)| ≤ 1`. -/
theorem correlation_bounds (hpos : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ M f) (u0 ur : Ω → ℝ)
    (hvar : 0 < M (fun ω => u0 ω ^ 2))
    (hhom : M (fun ω => ur ω ^ 2) = M (fun ω => u0 ω ^ 2)) :
    M (fun ω => u0 ω * u0 ω) / M (fun ω => u0 ω ^ 2) = 1 ∧
      |M (fun ω => u0 ω * ur ω) / M (fun ω => u0 ω ^ 2)| ≤ 1 := by
  constructor
  · have e : (fun ω => u0 ω * u0 ω) = fun ω => u0 ω ^ 2 := funext fun ω => (sq _).symm
    rw [e, div_self hvar.ne']
  · have hcs := mean_cauchy_schwarz M hpos u0 ur
    rw [hhom] at hcs
    rw [abs_div, abs_of_pos hvar, div_le_one hvar]
    have hx := sq_abs (M (fun ω => u0 ω * ur ω))
    have ha := abs_nonneg (M (fun ω => u0 ω * ur ω))
    nlinarith

end Correlation

/-- Eq. (11.1.17): for the exponential correlation `R₁₁(r) = e^{−r/L}`, the integral scale
`ℓ₀ = ∫₀^∞ R₁₁ dr` is `L`. -/
theorem integral_scale_exponential {L : ℝ} (hL : 0 < L) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(L⁻¹ * r)) = L := by
  have h : ∫ x in Ioi (0 : ℝ), Real.exp (-(L⁻¹ * x))
      = (L⁻¹)⁻¹ • ∫ x in Ioi (L⁻¹ * 0), Real.exp (-x) :=
    integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 (inv_pos.mpr hL)
  rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, inv_inv, mul_one] at h
  exact h

/-- Eq. (11.1.18): `k = (u′² + v′² + w′²)/2` is `3u₀′²/2` for isotropic fluctuations. -/
theorem kinetic_energy_isotropic {u2 v2 w2 u0 : ℝ} (hu : u2 = u0 ^ 2) (hv : v2 = u0 ^ 2)
    (hw : w2 = u0 ^ 2) : (u2 + v2 + w2) / 2 = 3 * u0 ^ 2 / 2 := by
  rw [hu, hv, hw]
  ring

/-! ### Section 11.2: the conservation equations and their averages -/

/-- Eqs. (11.2.1)–(11.2.4), the material derivative `D/Dt ≡ ρ∂/∂t + ρu_α∂/∂x_α`. Along the time line and
the three coordinate lines through a point (with `m_α = ρu_α` along the `x_α`-line and `φ` any of
`uᵢ`, `h_s`, `Y`), the product rule gives the conservative derivatives `∂(ρφ)/∂t` and `∂(ρu_αφ)/∂x_α`,
and by continuity (11.2.1) their sum is `ρ∂φ/∂t + ρu_α∂φ/∂x_α`. The momentum, energy, and species
equations (11.2.2)–(11.2.4) are of the form `Dφ/Dt = −∂J_α/∂x_α + S`. -/
theorem material_derivative {ρT φT : ℝ → ℝ} {mX φX : Fin 3 → ℝ → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    {ρt φt : ℝ} {mx φx : Fin 3 → ℝ}
    (hρ : HasDerivAt ρT ρt t) (hφ : HasDerivAt φT φt t)
    (hm : ∀ α, HasDerivAt (mX α) (mx α) (x α)) (hφx : ∀ α, HasDerivAt (φX α) (φx α) (x α))
    (hpt : ∀ α, φX α (x α) = φT t) (hcont : ρt + ∑ α, mx α = 0) :
    HasDerivAt (fun s => ρT s * φT s) (ρt * φT t + ρT t * φt) t ∧
      (∀ α, HasDerivAt (fun s => mX α s * φX α s) (mx α * φT t + mX α (x α) * φx α) (x α)) ∧
      (ρt * φT t + ρT t * φt) + ∑ α, (mx α * φT t + mX α (x α) * φx α)
        = ρT t * φt + ∑ α, mX α (x α) * φx α := by
  refine ⟨hρ.mul hφ, fun α => ?_, ?_⟩
  · have h := (hm α).mul (hφx α)
    rw [hpt α] at h
    exact h
  · have e : ∑ α, (mx α * φT t + mX α (x α) * φx α)
        = (∑ α, mx α) * φT t + ∑ α, mX α (x α) * φx α := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [e]
    linear_combination φT t * hcont

/-- Eq. (11.2.5): the viscous stress `σᵢⱼ = μ(∂uᵢ/∂xⱼ + ∂uⱼ/∂xᵢ − (2/3)(∂u_α/∂x_α)δᵢⱼ)`, written with the
velocity-gradient matrix `G i j = ∂uᵢ/∂xⱼ`. -/
noncomputable def viscousStress (μ : ℝ) (G : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  μ * (G i j + G j i - 2 / 3 * (∑ a, G a a) * if i = j then 1 else 0)

/-- Eq. (11.2.5): the viscous stress is symmetric and traceless. -/
theorem viscousStress_symm_trace (μ : ℝ) (G : Fin 3 → Fin 3 → ℝ) :
    (∀ i j, viscousStress μ G i j = viscousStress μ G j i) ∧ ∑ i, viscousStress μ G i i = 0 := by
  constructor
  · intro i j
    unfold viscousStress
    by_cases h : i = j
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  · simp [viscousStress, Fin.sum_univ_three]
    ring

/-- The ensemble average over finitely many realizations with weights `w`, as a linear map. -/
noncomputable def ensembleMean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ ω, w ω * f ω
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring

/-- The ensemble average commutes with differentiation. -/
theorem hasDerivAt_ensembleMean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {F : Ω → ℝ → ℝ}
    {F' : Ω → ℝ} {t : ℝ} (hF : ∀ ω, HasDerivAt (F ω) (F' ω) t) :
    HasDerivAt (fun t => ensembleMean w (fun ω => F ω t)) (ensembleMean w F') t := by
  show HasDerivAt (fun t => ∑ ω, w ω * F ω t) (∑ ω, w ω * F' ω) t
  exact HasDerivAt.sum fun ω _ => (hF ω).const_mul (w ω)

/-- Eq. (11.2.6): if every realization satisfies continuity (11.2.1) at a point, then the averaged
density `ρ̄` and the averaged mass flux `ρ̄ũ_α = (ρu_α)‾` (the Favre average (11.1.11)) satisfy
`∂ρ̄/∂t + ∂(ρ̄ũ_α)/∂x_α = 0` there. -/
theorem averaged_continuity {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {ρT : Ω → ℝ → ℝ}
    {mX : Fin 3 → Ω → ℝ → ℝ} {t : ℝ} {x : Fin 3 → ℝ} {ρt : Ω → ℝ} {mx : Fin 3 → Ω → ℝ}
    (hρ : ∀ ω, HasDerivAt (ρT ω) (ρt ω) t) (hm : ∀ α ω, HasDerivAt (mX α ω) (mx α ω) (x α))
    (hcont : ∀ ω, ρt ω + ∑ α, mx α ω = 0) :
    HasDerivAt (fun t => ensembleMean w (fun ω => ρT ω t)) (ensembleMean w ρt) t ∧
      (∀ α, HasDerivAt (fun s => ensembleMean w (fun ω => mX α ω s)) (ensembleMean w (mx α))
        (x α)) ∧
      ensembleMean w ρt + ∑ α, ensembleMean w (mx α) = 0 := by
  refine ⟨hasDerivAt_ensembleMean w hρ, fun α => hasDerivAt_ensembleMean w (hm α), ?_⟩
  show ∑ ω, w ω * ρt ω + ∑ α, ∑ ω, w ω * mx α ω = 0
  have c : ∑ α, ∑ ω, w ω * mx α ω = ∑ ω, ∑ α, w ω * mx α ω := Finset.sum_comm
  rw [c, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [← Finset.mul_sum, ← mul_add, hcont ω, mul_zero]

/-- Eqs. (11.2.7)–(11.2.9), and with `Y = c` and `Y = Z` also (11.3.30) and (11.4.11). Suppose every
realization satisfies a balance law in conservative form at a point,
`∂(ρφ)/∂t + ∂(ρu_αφ)/∂x_α = ∂Γ_α/∂x_α + S`, with the time derivative `A` of `ρφ`, the derivatives `B_α` of
`ρu_αφ` along the coordinate lines, the molecular fluxes `Γ_α` (`σ_iα − pδ_iα`, `(λ/c_p)∂h_s/∂x_α`, or
`ρD∂Y/∂x_α`), and the source `S`. If the averaged convective flux splits as
`(ρu_αφ)‾ = ρ̄ũ_αφ̃ + (ρu_α″φ″)‾` (`favre_decomposition`) along each line, then the averages satisfy
`∂(ρ̄φ̃)/∂t + ∂(ρ̄ũ_αφ̃)/∂x_α = ∂[Γ̄_α − (ρu_α″φ″)‾]/∂x_α + S̄`: the Reynolds flux appears beside the molecular
flux. With (11.2.6), `material_derivative` turns the left side into `D̃φ̃/D̃t`. -/
theorem averaged_balance {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {aT : Ω → ℝ → ℝ}
    {bX gX : Fin 3 → Ω → ℝ → ℝ} {cX rX : Fin 3 → ℝ → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    {At S : Ω → ℝ} {Bx Gx : Fin 3 → Ω → ℝ} {dC dR : Fin 3 → ℝ}
    (ha : ∀ ω, HasDerivAt (aT ω) (At ω) t) (hb : ∀ α ω, HasDerivAt (bX α ω) (Bx α ω) (x α))
    (hg : ∀ α ω, HasDerivAt (gX α ω) (Gx α ω) (x α))
    (hbal : ∀ ω, At ω + ∑ α, Bx α ω = ∑ α, Gx α ω + S ω)
    (hsplit : ∀ α s, ensembleMean w (fun ω => bX α ω s) = cX α s + rX α s)
    (hc : ∀ α, HasDerivAt (cX α) (dC α) (x α)) (hr : ∀ α, HasDerivAt (rX α) (dR α) (x α)) :
    HasDerivAt (fun t => ensembleMean w (fun ω => aT ω t)) (ensembleMean w At) t ∧
      (∀ α, HasDerivAt (fun s => ensembleMean w (fun ω => gX α ω s)) (ensembleMean w (Gx α))
        (x α)) ∧
      ensembleMean w At + ∑ α, dC α
        = ∑ α, (ensembleMean w (Gx α) - dR α) + ensembleMean w S := by
  refine ⟨hasDerivAt_ensembleMean w ha, fun α => hasDerivAt_ensembleMean w (hg α), ?_⟩
  have hMB : ∀ α, ensembleMean w (Bx α) = dC α + dR α := by
    intro α
    have h1 := hasDerivAt_ensembleMean w (hb α)
    have e : (fun s => ensembleMean w (fun ω => bX α ω s)) = fun s => cX α s + rX α s :=
      funext (hsplit α)
    rw [e] at h1
    exact h1.unique ((hc α).add (hr α))
  have havg : ensembleMean w At + ∑ α, ensembleMean w (Bx α)
      = ∑ α, ensembleMean w (Gx α) + ensembleMean w S := by
    show ∑ ω, w ω * At ω + ∑ α, ∑ ω, w ω * Bx α ω = ∑ α, ∑ ω, w ω * Gx α ω + ∑ ω, w ω * S ω
    have c1 : ∑ α, ∑ ω, w ω * Bx α ω = ∑ ω, ∑ α, w ω * Bx α ω := Finset.sum_comm
    have c2 : ∑ α, ∑ ω, w ω * Gx α ω = ∑ ω, ∑ α, w ω * Gx α ω := Finset.sum_comm
    rw [c1, c2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add, hbal ω]
  have e2 : ∑ α, ensembleMean w (Bx α) = ∑ α, dC α + ∑ α, dR α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => hMB α
  have e3 : ∑ α, (ensembleMean w (Gx α) - dR α) = ∑ α, ensembleMean w (Gx α) - ∑ α, dR α :=
    Finset.sum_sub_distrib
  rw [e3]
  linarith

/-- Eq. (11.2.10): the Reynolds average of the viscous stress (constant `μ`) is the stress of the
averaged velocity gradients, `σ̄ᵢⱼ = μ(∂ūᵢ/∂xⱼ + ∂ūⱼ/∂xᵢ − (2/3)(∂ū_α/∂x_α)δᵢⱼ)`. -/
theorem averaged_stress {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ) (μ : ℝ) (G : Fin 3 → Fin 3 → Ω → ℝ)
    (i j : Fin 3) :
    M (fun ω => viscousStress μ (fun a b => G a b ω) i j) = viscousStress μ (fun a b => M (G a b)) i j := by
  have e : (fun ω => viscousStress μ (fun a b => G a b ω) i j)
      = μ • (G i j + G j i - ((2 / 3 * if i = j then (1 : ℝ) else 0) • ∑ a, G a a)) := by
    funext ω
    simp only [viscousStress, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    ring
  rw [e, _root_.map_smul, map_sub, map_add, _root_.map_smul, map_sum]
  simp only [viscousStress, smul_eq_mul]
  ring

/-- Eqs. (11.2.11), (11.2.21), and (11.4.13)–(11.4.14), gradient transport: a modeled flux
`−(μ_T/σ)∇φ̃` with `μ_T ≥ 0`, `σ > 0` points down the gradient, `flux·∇φ̃ = −(μ_T/σ)|∇φ̃|² ≤ 0`. -/
theorem gradient_transport {μT σ : ℝ} (hμ : 0 ≤ μT) (hσ : 0 < σ) (grad flux : Fin 3 → ℝ)
    (hflux : ∀ i, flux i = -(μT / σ * grad i)) :
    ∑ i, flux i * grad i = -(μT / σ * ∑ i, grad i ^ 2) ∧ ∑ i, flux i * grad i ≤ 0 := by
  have e : ∑ i, flux i * grad i = -(μT / σ * ∑ i, grad i ^ 2) := by
    simp only [hflux, Fin.sum_univ_three]
    ring
  refine ⟨e, ?_⟩
  rw [e, neg_nonpos]
  exact mul_nonneg (div_nonneg hμ hσ.le) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Eq. (11.2.18): the dissipation `ε̃ = ν⟨(∂u″_α/∂x_β)(∂u″_α/∂x_β)⟩`, with the molecular
kinematic viscosity `ν ≥ 0`, is nonnegative for a positive mean. The book prints the turbulent
viscosity `ν_T`, which would make `ε̃` depend on itself through `ν_T = C_μk̃²/ε̃` (see the
corrigendum in the README). -/
theorem dissipation_nonneg {Ω : Type*} (M : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ M f) {ν : ℝ} (hν : 0 ≤ ν)
    (D : Fin 3 → Fin 3 → Ω → ℝ) : 0 ≤ ν * M (fun ω => ∑ a, ∑ b, D a b ω ^ 2) :=
  mul_nonneg hν (hpos _ fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)

/-- Eqs. (11.2.20), (11.2.25)–(11.2.27), and (11.4.12): the material derivative obeys the product
rule, `D(ab)/Dt = a Db/Dt + b Da/Dt`. Multiplying the momentum equation by `u_j` and the scalar
equation by `φ` and adding is this identity; averaging it gives the second-moment equations. For
the variance `(φ″²)~` (the scalar equation multiplied by `2φ″`) the production is
`−2ρ̄(u″_αφ″)~∂φ̃/∂x_α`, as in (11.4.12), and the reaction term is `2(φ″w)‾`; the printed (11.2.27)
has `+2ρ̄(u″_αφ″)~∂φ̃/∂x_α` and `(φ″w)‾` (see the corrigendum in the README). -/
theorem material_derivative_product {ρ a b at' bt : ℝ} {u ax bx : Fin 3 → ℝ} :
    ρ * (at' * b + a * bt) + ∑ α, ρ * u α * (ax α * b + a * bx α)
      = a * (ρ * bt + ∑ α, ρ * u α * bx α) + b * (ρ * at' + ∑ α, ρ * u α * ax α) := by
  simp only [Fin.sum_univ_three]
  ring

/-- Eq. (11.2.20): the kinetic energy `|u|²/2` of a realization has time derivative `Σᵢuᵢ∂uᵢ/∂t`, so that
`D(|u|²/2)/Dt = Σᵢuᵢ Duᵢ/Dt` by `material_derivative_product`. -/
theorem kinetic_energy_derivative {U : Fin 3 → ℝ → ℝ} {ut : Fin 3 → ℝ} {t : ℝ}
    (hU : ∀ i, HasDerivAt (U i) (ut i) t) :
    HasDerivAt (fun t => ∑ i, U i t ^ 2 / 2) (∑ i, U i t * ut i) t := by
  have h : HasDerivAt (fun t => ∑ i ∈ Finset.univ, U i t ^ 2 / 2)
      (∑ i ∈ Finset.univ, (2 * U i t * ut i) / 2) t :=
    HasDerivAt.sum fun i _ => (((hU i).pow 2).congr_deriv (by norm_num)).div_const 2
  refine h.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  ring

/-- Eq. (11.2.25): the trace of the Reynolds-stress equation is twice the `k`-equation (11.2.20). With
`R_αβ = (ρu″_αu″_β)‾` and `G i α = ∂ũᵢ/∂x_α`, the production `−(R_αⱼGᵢ_α + R_αᵢGⱼ_α)` at `i = j`, summed, is
`2·(−R_αβG_βα)`, twice the production of (11.2.20); the gravity terms `ū″ⱼgᵢ + ū″ᵢgⱼ` and the pressure
terms `−(ū″ⱼ∂p/∂xᵢ + ū″ᵢ∂p/∂xⱼ)` likewise give twice their counterparts. -/
theorem reynolds_stress_trace (R G : Fin 3 → Fin 3 → ℝ) (ug g dp : Fin 3 → ℝ) :
    ∑ i, -(∑ a, (R a i * G i a + R a i * G i a)) = 2 * -(∑ a, ∑ b, R a b * G b a) ∧
      ∑ i, (ug i * g i + ug i * g i) = 2 * ∑ i, ug i * g i ∧
      ∑ i, -(ug i * dp i + ug i * dp i) = 2 * -(∑ i, ug i * dp i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_three] <;> ring

/-- Eqs. (11.2.22)–(11.2.23): with the Boussinesq closure (11.2.13),
`R_αβ = −μ_T(G_αβ + G_βα) + (2/3)(μ_T∂ũ_γ/∂x_γ + ρ̄k̃)δ_αβ` (`G_αβ = ∂ũ_α/∂x_β`), the production
`P_k = −R_αβ∂ũ_β/∂x_α` is `μ_T(∂ũ_α/∂x_β + ∂ũ_β/∂x_α)∂ũ_α/∂x_β − (2/3)(μ_T∂ũ_β/∂x_β + ρ̄k̃)∂ũ_α/∂x_α`. -/
theorem boussinesq_production (R G : Fin 3 → Fin 3 → ℝ) {μT ρk : ℝ}
    (hR : ∀ i j, R i j = -(μT * (G i j + G j i))
      + 2 / 3 * (μT * (∑ a, G a a) + ρk) * (if i = j then 1 else 0)) :
    -(∑ a, ∑ b, R a b * G b a)
      = μT * ∑ a, ∑ b, (G a b + G b a) * G a b - 2 / 3 * (μT * (∑ b, G b b) + ρk) * ∑ a, G a a := by
  simp [hR, Fin.sum_univ_three]
  ring

/-- Eqs. (11.2.22) and (11.2.24) in decaying homogeneous turbulence (no production, no transport):
`dk̃/dt = −ε̃` and `dε̃/dt = −C₂ε̃²/k̃` give `d(k̃/ε̃)/dt = C₂ − 1`, so the turbulence time `k̃/ε̃` grows
linearly. -/
theorem k_epsilon_decay {k ε : ℝ → ℝ} {C2 t : ℝ} (hk : HasDerivAt k (-ε t) t)
    (hε : HasDerivAt ε (-(C2 * ε t ^ 2 / k t)) t) (hk0 : k t ≠ 0) (hε0 : ε t ≠ 0) :
    HasDerivAt (fun t => k t / ε t) (C2 - 1) t := by
  refine (hk.div hε hε0).congr_deriv ?_
  field_simp_ring

/-- Eqs. (11.2.38)–(11.2.39): a velocity-space divergence integrates to zero, `∫∂Q/∂u du = 0`, when
`Q → 0` as `u → ±∞`; integrating the pdf equations over velocity therefore removes the `∇_u` terms,
and the zeroth moment is closed. -/
theorem velocity_divergence_integral {Q Q' : ℝ → ℝ} (hQ : ∀ u, HasDerivAt Q (Q' u) u)
    (hint : Integrable Q') (hbot : Tendsto Q atBot (𝓝 0)) (htop : Tendsto Q atTop (𝓝 0)) :
    ∫ u, Q' u = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto hQ hint hbot htop, sub_self]

/-- Eq. (11.2.28): the filter `ū = ∫G(r)u(x − r) dr` is linear, and with `∫G = 1` (11.2.29) it leaves
constants unchanged. -/
theorem filter_linear_constant {G u v : ℝ → ℝ} {x : ℝ} (hG : ∫ r, G r = 1)
    (hu : Integrable fun r => G r * u (x - r)) (hv : Integrable fun r => G r * v (x - r))
    (a b c : ℝ) :
    ∫ r, G r * (a * u (x - r) + b * v (x - r))
        = a * (∫ r, G r * u (x - r)) + b * ∫ r, G r * v (x - r) ∧
      ∫ r, G r * c = c := by
  constructor
  · have e : (fun r => G r * (a * u (x - r) + b * v (x - r)))
        = fun r => a * (G r * u (x - r)) + b * (G r * v (x - r)) := by
      funext r
      ring
    rw [e, integral_add (hu.const_mul a) (hv.const_mul b), integral_mul_left, integral_mul_left]
  · rw [integral_mul_right, hG, one_mul]

/-- Eq. (11.2.31): the sharp cutoff filter `sin(πx/Δ)/(πx)` is even and tends to `1/Δ` as `x → 0`. -/
theorem sharp_cutoff_filter {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (∀ x, Real.sin (π * -x / Δ) / (π * -x) = Real.sin (π * x / Δ) / (π * x)) ∧
      Tendsto (fun x => Real.sin (π * x / Δ) / (π * x)) (𝓝[≠] 0) (𝓝 (1 / Δ)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨fun x => ?_, ?_⟩
  · rw [show π * -x / Δ = -(π * x / Δ) by ring, Real.sin_neg, show π * -x = -(π * x) by ring,
      neg_div_neg_eq]
  · have hd : HasDerivAt (fun x => Real.sin (π * x / Δ)) (Real.cos (π * 0 / Δ) * (π * 1 / Δ)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul π).div_const Δ).sin
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).div_const π
    have e : Real.cos (π * 0 / Δ) * (π * 1 / Δ) / π = 1 / Δ := by
      rw [mul_zero, zero_div, Real.cos_zero]
      field_simp_ring
    rw [e] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    show t⁻¹ • (Real.sin (π * (0 + t) / Δ) - Real.sin (π * 0 / Δ)) / π
      = Real.sin (π * t / Δ) / (π * t)
    rw [zero_add, mul_zero, zero_div, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp_ring

/-- Eqs. (11.2.32)–(11.2.33): with the Favre-filtered velocities `ũᵢ = (ρuᵢ)‾/ρ̄` and
`(uᵢuⱼ)~ = (ρuᵢuⱼ)‾/ρ̄`, the filtered convective flux splits into the resolved part and the subgrid stress,
`(ρuᵢuⱼ)‾ = ρ̄ũᵢũⱼ + τᵢⱼ` with `τᵢⱼ = ρ̄[(uᵢuⱼ)~ − ũᵢũⱼ]`. -/
theorem les_convective_split {ρbar fi fj fij : ℝ} (hρ : ρbar ≠ 0) :
    fij = ρbar * (fi / ρbar) * (fj / ρbar) + ρbar * (fij / ρbar - fi / ρbar * (fj / ρbar)) := by
  field_simp_ring

/-- Eq. (11.2.35): the Smagorinsky viscosity `ν_t = C_sΔ²|S̃|` is nonnegative for `C_s ≥ 0` and grows
fourfold when the filter width doubles (as for the test filter `Δ̂ = 2Δ`). -/
theorem smagorinsky_viscosity {Cs : ℝ} (hCs : 0 ≤ Cs) (Δ S : ℝ) :
    0 ≤ Cs * Δ ^ 2 * |S| ∧ Cs * (2 * Δ) ^ 2 * |S| = 4 * (Cs * Δ ^ 2 * |S|) :=
  ⟨mul_nonneg (mul_nonneg hCs (sq_nonneg _)) (abs_nonneg _), by ring⟩

/-- Eq. (11.2.42), the eddy-breakup rate `w̄_F = ρ̄C_EBU(ε̃/k̃)(Y_F″²)^{1/2}`: it is nonnegative and vanishes
exactly when the fuel fluctuations do. -/
theorem ebu_rate {ρ C ε k V : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hε : 0 < ε) (hk : 0 < k)
    (hV : 0 ≤ V) :
    0 ≤ ρ * C * (ε / k) * Real.sqrt V ∧ (ρ * C * (ε / k) * Real.sqrt V = 0 ↔ V = 0) := by
  have hc : 0 < ρ * C * (ε / k) := mul_pos (mul_pos hρ hC) (div_pos hε hk)
  refine ⟨mul_nonneg hc.le (Real.sqrt_nonneg V), ?_⟩
  rw [mul_eq_zero, Real.sqrt_eq_zero hV]
  exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩

/-- Eq. (11.2.43), the eddy-dissipation rate, the least of the fuel, oxidizer, and product rates
`ρ̄A(ε̃/k̃)min(Ȳ_F, Ȳ_O/σ_O, BȲ_P/(1 + σ_O))`: it is nonnegative, bounded by each of the three, and zero
when there is no product (so the model needs product to start the reaction). -/
theorem eddy_dissipation {c YF YO YP σO B : ℝ} (hc : 0 ≤ c) (hF : 0 ≤ YF) (hO : 0 ≤ YO)
    (hσ : 0 < σO) (hB : 0 ≤ B) (hP : 0 ≤ YP) :
    0 ≤ c * min YF (min (YO / σO) (B * YP / (1 + σO))) ∧
      c * min YF (min (YO / σO) (B * YP / (1 + σO))) ≤ c * YF ∧
      c * min YF (min (YO / σO) (B * YP / (1 + σO))) ≤ c * (YO / σO) ∧
      c * min YF (min (YO / σO) (B * YP / (1 + σO))) ≤ c * (B * YP / (1 + σO)) ∧
      c * min YF (min (YO / σO) (B * 0 / (1 + σO))) = 0 := by
  have hσ1 : 0 < 1 + σO := by linarith
  have hm : 0 ≤ min YF (min (YO / σO) (B * YP / (1 + σO))) :=
    le_min hF (le_min (div_nonneg hO hσ.le) (div_nonneg (mul_nonneg hB hP) hσ1.le))
  refine ⟨mul_nonneg hc hm, mul_le_mul_of_nonneg_left (min_le_left _ _) hc,
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc,
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc, ?_⟩
  have h0 : min YF (min (YO / σO) (B * 0 / (1 + σO))) = 0 := by
    rw [mul_zero, zero_div]
    exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
      (le_min hF (le_min (div_nonneg hO hσ.le) le_rfl))
  rw [h0, mul_zero]

/-- Eqs. (11.2.44)–(11.2.45) and (11.3.41)–(11.3.42), the flamelet rate: `w̄ = w_LΣ` with `w_L = ρ_us_LI₀`
and, counting flame crossings, `Σ = (c″²)~/ℓ_crossing`. With the BML variance `(c″²)~ = c̃(1 − c̃)`
(11.3.35), `w̄ = ρ_us_LI₀c̃(1 − c̃)/ℓ_crossing`, which is nonnegative for `0 ≤ c̃ ≤ 1`, vanishes at `c̃ = 0, 1`,
and is at most `ρ_us_LI₀/(4ℓ_crossing)`, the value at `c̃ = 1/2`. -/
theorem flamelet_crossing_rate {wL l c V : ℝ} (hl : 0 < l) (hw : 0 ≤ wL) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hV : V = c * (1 - c)) :
    wL * (V / l) = wL * (c * (1 - c)) / l ∧ 0 ≤ wL * (c * (1 - c)) / l ∧
      wL * (c * (1 - c)) / l ≤ wL / (4 * l) ∧ wL * ((1 / 2) * (1 - 1 / 2)) / l = wL / (4 * l) ∧
      wL * (0 * (1 - 0)) / l = 0 ∧ wL * (1 * (1 - 1)) / l = 0 := by
  have hl0 : l ≠ 0 := hl.ne'
  have hq : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
  refine ⟨by rw [hV]; field_simp_ring,
    div_nonneg (mul_nonneg hw (mul_nonneg hc0 (by linarith))) hl.le, ?_, by field_simp_ring,
    by simp, by simp⟩
  rw [div_le_div_iff₀ hl (by linarith : (0 : ℝ) < 4 * l)]
  nlinarith [mul_le_mul_of_nonneg_left hq hw]

/-! ### Section 11.3: the progress variable and the BML pdf -/

/-- Eq. (11.3.27): the progress variable `c = Y_P/Y_{P,b}` lies in `[0, 1]`. -/
theorem progress_variable_bounds {YP YPb : ℝ} (hb : 0 < YPb) (h0 : 0 ≤ YP) (h1 : YP ≤ YPb) :
    0 ≤ YP / YPb ∧ YP / YPb ≤ 1 :=
  ⟨div_nonneg h0 hb.le, (div_le_one hb).mpr h1⟩

/-- Eq. (11.3.32): the BML pdf `P(c) = αδ(c) + βδ(1 − c) + γf(c)` acting on a function `g` of `c`. -/
noncomputable def bmlPdfMean (α β γ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  α * g 0 + β * g 1 + γ * ∫ c in (0 : ℝ)..1, g c * f c

/-- Eqs. (11.3.32)–(11.3.33) and (11.3.40): if `∫₀¹f dc = 1` and the BML pdf is normalized, then
`α + β + γ = 1`; and since the reaction rate vanishes in the unburned and burned states,
`w̄ = ∫w(c)P(c) dc = γ∫₀¹w(c)f(c) dc`. -/
theorem bml_pdf {α β γ : ℝ} {f w : ℝ → ℝ} (hf : ∫ c in (0 : ℝ)..1, f c = 1)
    (hnorm : bmlPdfMean α β γ f (fun _ => 1) = 1) (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    α + β + γ = 1 ∧ bmlPdfMean α β γ f w = γ * ∫ c in (0 : ℝ)..1, w c * f c := by
  unfold bmlPdfMean at hnorm ⊢
  simp only [one_mul, mul_one, hf] at hnorm
  refine ⟨hnorm, ?_⟩
  rw [hw0, hw1]
  ring

/-! ### Section 11.4: the mixture-fraction variance -/

/-- Eq. (11.4.15): in homogeneous mixing without production, the Favre variance obeys
`d(Z″²)~/dt = −χ̃` with `χ̃ = C_χ(ε̃/k̃)(Z″²)~`, so at constant `ε̃/k̃` it decays as
`(Z″²)~ = (Z″²)~₀ exp(−C_χ(ε̃/k̃)t)`. -/
theorem scalar_variance_decay {V : ℝ → ℝ} {C ε k t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(C * (ε / k) * V s)) s) :
    V t = V 0 * Real.exp (-(C * (ε / k)) * t) := by
  have h := linear_ode_homog ht (show ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt V (-(C * (ε / k)) * V s) s from fun s hs => (hV s hs).congr_deriv (by ring))
  rw [sub_zero] at h
  exact h

end LawCP.Turbulent
