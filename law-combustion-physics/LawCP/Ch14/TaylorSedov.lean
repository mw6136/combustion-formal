import LawCP.Ch14.Fields

/-!
# The exact strong blast (Law, Section 14.7)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

Section 14.7 solves the strong blast approximately (Chernyi) and quotes the "rigorous solution"
(Taylor's) for comparison. This file formalizes the exact theory: Taylor's similarity reduction of
the Euler equations, Sedov's energy integral and the total energy, and Sedov's closed-form solution
for the spherical blast (Landau and Lifshitz, *Fluid Mechanics*, §106), in terms of a parameter
`V ∈ (1/γ, 2/(γ + 1))`, with the behavior at the center shown in Fig. 14.7.2: the density vanishes
there while the pressure stays finite.

## Main results

* `euler_similarity` — with `η = r/R(t)`, `u = Ṙφ(η)`, `ρ = ρ₁ψ(η)`, `p = ρ₁Ṙ²f(η)`, the Euler
  equations with planar, cylindrical, or spherical symmetry (`j = 0, 1, 2`) at `(t, r)` are
  multiples of Taylor's ordinary differential equations at `η`.
* `power_law_radius` — `R = Kt^α` makes the coefficient `RR̈/Ṙ²` the constant `(α − 1)/α`.
* `blast_exponent_coefficient` — `(α − 1)/α = −(j + 1)/2` for `α = 2/(j + 3)`.
* `strong_shock_values` — the strong-shock jump conditions at `η = 1`.
* `energy_integral_deriv` — Sedov's first integral `φ(ε + f) = ηε` (`ε = ψφ²/2 + f/(γ − 1)`) in
  differential form, from Taylor's equations.
* `energy_integral` — Sedov's first integral on the whole interval, from Taylor's equations and
  the shock values.
* `energy_similarity` — the change of variables `r = Rη`, `∫₀^R g(r/R) dr = R ∫₀¹ g(η) dη`.
* `energy_similarity_power` — the total energy `E = σ_jρ₁Ṙ²R^{j+1}∫₀¹ εη^j dη`.
* `sedov_equations` — Sedov's closed form satisfies Taylor's equations written with `ln η` as
  independent variable.
* `sedov_profiles_solve_taylor` — the closed form gives profiles `φ, ψ, f` that satisfy Taylor's
  equations in `η`.
* `sedov_shock` — the shock values at `V = 2/(γ + 1)`.
* `sedov_center_eta` — at the center of the blast (`V → 1/γ⁺`), `η → 0` (Fig. 14.7.2).
* `sedov_center_density` — the density vanishes at the center (Fig. 14.7.2).
* `sedov_pressure_regular` — the pressure stays finite at the center (Fig. 14.7.2).

## References

* Landau and Lifshitz, *Fluid Mechanics*, §106: Sedov's closed-form solution for the spherical
  blast.
-/

open Real Filter Topology Set

namespace LawCP.Blast

/-! ### Similarity reduction -/

/-- The partial derivatives of a similarity field `A(t)Φ(r/R(t))`. -/
theorem similarity_partials {A Rf Φ : ℝ → ℝ} {t r A' V Φ' : ℝ} (hR0 : Rf t ≠ 0)
    (hA : HasDerivAt A A' t) (hR : HasDerivAt Rf V t) (hΦ : HasDerivAt Φ Φ' (r / Rf t)) :
    HasDerivAt (fun s => A s * Φ (r / Rf s))
        (A' * Φ (r / Rf t) + A t * (Φ' * (-(r / Rf t) * V / Rf t))) t ∧
      HasDerivAt (fun y => A t * Φ (y / Rf t)) (A t * (Φ' / Rf t)) r := by
  have hη : HasDerivAt (fun s => r / Rf s) ((0 * Rf t - r * V) / Rf t ^ 2) t :=
    (hasDerivAt_const t r).div hR hR0
  have hc : HasDerivAt (fun s => Φ (r / Rf s)) (Φ' * ((0 * Rf t - r * V) / Rf t ^ 2)) t :=
    hΦ.comp t hη
  have hx : HasDerivAt (fun y => y / Rf t) (1 / Rf t) r := (hasDerivAt_id' r).div_const (Rf t)
  have hcx : HasDerivAt (fun y => Φ (y / Rf t)) (Φ' * (1 / Rf t)) r := hΦ.comp r hx
  constructor
  · exact (hA.mul hc).congr_deriv (by ring)
  · exact (hcx.const_mul (A t)).congr_deriv (by ring)

set_option maxHeartbeats 400000 in
/-- Section 14.7, Taylor's similarity reduction. With `η = r/R(t)`, `V = Ṙ`, `W = R̈`, and
`u = Ṙφ(η)`, `ρ = ρ₁ψ(η)`, `p = ρ₁Ṙ²f(η)`, the mass, momentum, and entropy equations
`ρ_t + uρ_r + ρu_r + jρu/r = 0`, `u_t + uu_r + p_r/ρ = 0`,
`p_t + up_r − (γp/ρ)(ρ_t + uρ_r) = 0` at `(t, r)` are `ρ₁V/R`, `V²/R`, and `ρ₁V³/R` times Taylor's
equations at `η`:
`(φ − η)ψ′ + ψ(φ′ + jφ/η) = 0`, `cφ + (φ − η)φ′ + f′/ψ = 0`, and
`2cf + (φ − η)(f′ − γfψ′/ψ) = 0`, where `c = RR̈/Ṙ²`. -/
theorem euler_similarity {Rf Vf φ ψ f : ℝ → ℝ} {t r η V W c ρ1 γ j φ' ψ' f' : ℝ}
    {ut ur ρt ρr pt pr : ℝ} (hR0 : Rf t ≠ 0) (hρ1 : ρ1 ≠ 0) (hψ0 : ψ η ≠ 0)
    (hη : r / Rf t = η) (hR : HasDerivAt Rf V t) (hV : HasDerivAt Vf W t) (hVt : Vf t = V)
    (hc : Rf t * W = c * V ^ 2) (hφ : HasDerivAt φ φ' η) (hψ : HasDerivAt ψ ψ' η)
    (hf : HasDerivAt f f' η)
    (hut : HasDerivAt (fun s => Vf s * φ (r / Rf s)) ut t)
    (hur : HasDerivAt (fun y => Vf t * φ (y / Rf t)) ur r)
    (hρt : HasDerivAt (fun s => ρ1 * ψ (r / Rf s)) ρt t)
    (hρr : HasDerivAt (fun y => ρ1 * ψ (y / Rf t)) ρr r)
    (hpt : HasDerivAt (fun s => ρ1 * Vf s ^ 2 * f (r / Rf s)) pt t)
    (hpr : HasDerivAt (fun y => ρ1 * Vf t ^ 2 * f (y / Rf t)) pr r) :
    ρt + V * φ η * ρr + ρ1 * ψ η * ur + j * (ρ1 * ψ η) * (V * φ η) / r
        = ρ1 * V / Rf t * ((φ η - η) * ψ' + ψ η * (φ' + j * φ η / η)) ∧
      ut + V * φ η * ur + pr / (ρ1 * ψ η)
        = V ^ 2 / Rf t * (c * φ η + (φ η - η) * φ' + f' / ψ η) ∧
      pt + V * φ η * pr - γ * (ρ1 * V ^ 2 * f η) / (ρ1 * ψ η) * (ρt + V * φ η * ρr)
        = ρ1 * V ^ 3 / Rf t * (2 * c * f η + (φ η - η) * (f' - γ * f η * ψ' / ψ η)) := by
  subst hη
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * Vf t) (Vf t) := by
    simpa using hasDerivAt_pow 2 (Vf t)
  have hV2 : HasDerivAt (fun s => Vf s ^ 2) (2 * Vf t * W) t := hsq.comp t hV
  obtain ⟨hut', hur'⟩ := similarity_partials hR0 hV hR hφ
  obtain ⟨hρt', hρr'⟩ := similarity_partials hR0 (hasDerivAt_const t ρ1) hR hψ
  obtain ⟨hpt', hpr'⟩ := similarity_partials hR0 (hV2.const_mul ρ1) hR hf
  rw [hut.unique hut', hur.unique hur', hρt.unique hρt', hρr.unique hρr', hpt.unique hpt',
    hpr.unique hpr', hVt]
  generalize φ (r / Rf t) = Φ0
  generalize hΨ : ψ (r / Rf t) = Ψ0 at hψ0 ⊢
  generalize f (r / Rf t) = F0
  generalize hRt : Rf t = Rt at hR0 hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(j * ρ1 * Ψ0 * V * Φ0 * r⁻¹)) * mul_inv_cancel₀ (inv_ne_zero hR0)
  · linear_combination (Φ0 * Rt⁻¹) * hc + (-W * Φ0) * mul_inv_cancel₀ hR0
      + (V ^ 2 * f' * Rt⁻¹ * Ψ0⁻¹) * mul_inv_cancel₀ hρ1
  · linear_combination (2 * ρ1 * V * F0 * Rt⁻¹) * hc + (-2 * ρ1 * V * F0 * W) * mul_inv_cancel₀ hR0
      + (γ * F0 * V ^ 3 * ψ' * Ψ0⁻¹ * ρ1 * Rt⁻¹ * (r * Rt⁻¹ - Φ0)) * mul_inv_cancel₀ hρ1

/-- For `R(t) = Kt^α` (`t > 0`): `Ṙ = αR/t`, `R̈ = α(α − 1)R/t²`, and `RR̈ = ((α − 1)/α)Ṙ²`. -/
theorem power_law_radius {K α t : ℝ} (ht : 0 < t) (hα : α ≠ 0) :
    HasDerivAt (fun s => K * s ^ α) (α * (K * t ^ α) / t) t ∧
      HasDerivAt (fun s => α * (K * s ^ α) / s) (α * (α - 1) * (K * t ^ α) / t ^ 2) t ∧
      K * t ^ α * (α * (α - 1) * (K * t ^ α) / t ^ 2)
        = (α - 1) / α * (α * (K * t ^ α) / t) ^ 2 := by
  have ht0 := ht.ne'
  have hp : HasDerivAt (fun s => s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  refine ⟨?_, ?_, by field_simp_ring⟩
  · refine (hp.const_mul K).congr_deriv ?_
    rw [Real.rpow_sub_one ht0]
    ring
  · refine (((hp.const_mul K).const_mul α).div (hasDerivAt_id' t) ht0).congr_deriv ?_
    rw [Real.rpow_sub_one ht0]
    field_simp_ring

/-- For the blast exponent `α = 2/(j + 3)` of (14.7.1) and Problem 14.9, `(α − 1)/α = −(j + 1)/2`
(`−3/2` for the spherical blast). -/
theorem blast_exponent_coefficient {j : ℝ} (hj : j + 3 ≠ 0) :
    (2 / (j + 3) - 1) / (2 / (j + 3)) = -(j + 1) / 2 := by
  field_simp_ring

/-- The strong-shock jump (14.5.14) at the front: behind a shock moving at `Ṙ` into gas at rest
with density `ρ₁` and negligible pressure, `u = 2Ṙ/(γ + 1)`, `ρ = ρ₁(γ + 1)/(γ − 1)`, and
`p = 2ρ₁Ṙ²/(γ + 1)` conserve mass, momentum, and energy, so `φ(1) = 2/(γ + 1)`,
`ψ(1) = (γ + 1)/(γ − 1)`, and `f(1) = 2/(γ + 1)`. -/
theorem strong_shock_values {γ ρ1 V : ℝ} (hγ : γ - 1 ≠ 0) (hγ1 : γ + 1 ≠ 0) (hρ1 : ρ1 ≠ 0) :
    ρ1 * (γ + 1) / (γ - 1) * (V - 2 * V / (γ + 1)) = ρ1 * V ∧
      2 * ρ1 * V ^ 2 / (γ + 1) + ρ1 * (γ + 1) / (γ - 1) * (V - 2 * V / (γ + 1)) ^ 2
        = ρ1 * V ^ 2 ∧
      γ / (γ - 1) * (2 * ρ1 * V ^ 2 / (γ + 1)) / (ρ1 * (γ + 1) / (γ - 1))
          + (V - 2 * V / (γ + 1)) ^ 2 / 2 = V ^ 2 / 2 := by
  refine ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-! ### Sedov's energy integral -/

/-- `j · η^(j − 1) = j · η^j/η` for natural `j` and `η ≠ 0`. -/
theorem natCast_mul_pow_pred {η : ℝ} (hη : η ≠ 0) (j : ℕ) :
    (j : ℝ) * η ^ (j - 1) = j * η ^ j / η := by
  cases j with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp_ring

/-- Sedov's energy integral, differential form: for `α = 2/(j + 3)` (`c = −(j + 1)/2`), Taylor's
equations at `η` make `η^j(φ(ε + f) − ηε)` stationary there, `ε = ψφ²/2 + f/(γ − 1)`. This is
total-energy conservation in similarity form. -/
theorem energy_integral_deriv {φ ψ f : ℝ → ℝ} {γ η φ' ψ' f' : ℝ} (j : ℕ) (hγ : γ - 1 ≠ 0)
    (hη : η ≠ 0) (hψ0 : ψ η ≠ 0) (hφ : HasDerivAt φ φ' η) (hψ : HasDerivAt ψ ψ' η)
    (hf : HasDerivAt f f' η)
    (hC : (φ η - η) * ψ' + ψ η * (φ' + j * φ η / η) = 0)
    (hM : -((j + 1) / 2) * φ η + (φ η - η) * φ' + f' / ψ η = 0)
    (hE : 2 * (-((j + 1) / 2)) * f η + (φ η - η) * (f' - γ * f η * ψ' / ψ η) = 0) :
    HasDerivAt (fun x => x ^ j * (φ x * (ψ x * φ x ^ 2 / 2 + f x / (γ - 1) + f x)
      - x * (ψ x * φ x ^ 2 / 2 + f x / (γ - 1)))) 0 η := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * φ η) (φ η) := by
    simpa using hasDerivAt_pow 2 (φ η)
  have hφ2 : HasDerivAt (fun x => φ x ^ 2) (2 * φ η * φ') η := hsq.comp η hφ
  have hε := ((hψ.mul hφ2).div_const 2).add (hf.div_const (γ - 1))
  have hB := (hφ.mul (hε.add hf)).sub ((hasDerivAt_id' η).mul hε)
  refine ((hasDerivAt_pow j η).mul hB).congr_deriv ?_
  rw [natCast_mul_pow_pred hη j]
  linear_combination (norm := field_simp_ring)
    (η ^ j * (φ η ^ 2 / 2 + γ * f η / ((γ - 1) * ψ η))) * hC + (η ^ j * (ψ η * φ η)) * hM
      + (η ^ j / (γ - 1)) * hE

/-- Sedov's energy integral: if Taylor's equations hold on `[η₀, 1]` (`η₀ > 0`) with
`c = −(j + 1)/2`, and the strong-shock values hold at `η = 1`, then `φ(ε + f) = ηε` on the whole
interval. The constant of integration is fixed by the shock, consistently with regularity at the
center. -/
theorem energy_integral {φ ψ f φ' ψ' f' : ℝ → ℝ} {γ η0 : ℝ} (j : ℕ) (hγ : 1 < γ)
    (hη0 : 0 < η0) (hη1 : η0 ≤ 1) (hφ : ∀ x ∈ Icc η0 1, HasDerivAt φ (φ' x) x)
    (hψ : ∀ x ∈ Icc η0 1, HasDerivAt ψ (ψ' x) x) (hf : ∀ x ∈ Icc η0 1, HasDerivAt f (f' x) x)
    (hψ0 : ∀ x ∈ Icc η0 1, ψ x ≠ 0)
    (hC : ∀ x ∈ Icc η0 1, (φ x - x) * ψ' x + ψ x * (φ' x + j * φ x / x) = 0)
    (hM : ∀ x ∈ Icc η0 1, -((j + 1) / 2) * φ x + (φ x - x) * φ' x + f' x / ψ x = 0)
    (hE : ∀ x ∈ Icc η0 1,
      2 * (-((j + 1) / 2)) * f x + (φ x - x) * (f' x - γ * f x * ψ' x / ψ x) = 0)
    (h1φ : φ 1 = 2 / (γ + 1)) (h1ψ : ψ 1 = (γ + 1) / (γ - 1)) (h1f : f 1 = 2 / (γ + 1)) :
    φ η0 * (ψ η0 * φ η0 ^ 2 / 2 + f η0 / (γ - 1) + f η0)
      = η0 * (ψ η0 * φ η0 ^ 2 / 2 + f η0 / (γ - 1)) := by
  have hγ0 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hG : ∀ x ∈ Icc η0 1, HasDerivAt (fun x => x ^ j * (φ x * (ψ x * φ x ^ 2 / 2
      + f x / (γ - 1) + f x) - x * (ψ x * φ x ^ 2 / 2 + f x / (γ - 1)))) 0 x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hη0 hx.1).ne'
    exact energy_integral_deriv j hγ0 hx0 (hψ0 x hx) (hφ x hx) (hψ x hx) (hf x hx) (hC x hx)
      (hM x hx) (hE x hx)
  have h := LawCP.eq_of_hasDerivAt_zero hη1 hG
  have hG1 : (1 : ℝ) ^ j * (φ 1 * (ψ 1 * φ 1 ^ 2 / 2 + f 1 / (γ - 1) + f 1)
      - 1 * (ψ 1 * φ 1 ^ 2 / 2 + f 1 / (γ - 1))) = 0 := by
    rw [h1φ, h1ψ, h1f, one_pow]
    field_simp_ring
  rw [hG1] at h
  have hpow : η0 ^ j ≠ 0 := pow_ne_zero j hη0.ne'
  have h2 := (mul_eq_zero.mp h).resolve_left hpow
  linarith

/-! ### The total energy -/

/-- The change of variables `r = Rη`: `∫₀^R g(r/R) dr = R ∫₀¹ g(η) dη`. -/
theorem energy_similarity (g : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) :
    ∫ r in (0 : ℝ)..R, g (r / R) = R * ∫ η in (0 : ℝ)..1, g η := by
  have h := intervalIntegral.integral_comp_div g hR (a := 0) (b := R)
  rw [zero_div, div_self hR, smul_eq_mul] at h
  exact h

/-- The total energy of the similarity solution,
`E = ∫₀^R σ_jr^j(ρu²/2 + p/(γ − 1)) dr = σ_jρ₁Ṙ²R^{j+1}∫₀¹ ε(η)η^j dη` (`σ₂ = 4π`), the exact
counterpart of Chernyi's (14.7.10)–(14.7.13). -/
theorem energy_similarity_power {ε : ℝ → ℝ} {R : ℝ} (hR : R ≠ 0) (j : ℕ) (σ ρ1 V : ℝ) :
    ∫ r in (0 : ℝ)..R, σ * r ^ j * (ρ1 * V ^ 2 * ε (r / R))
      = σ * ρ1 * V ^ 2 * R ^ (j + 1) * ∫ η in (0 : ℝ)..1, ε η * η ^ j := by
  have e : ∀ r : ℝ, σ * r ^ j * (ρ1 * V ^ 2 * ε (r / R))
      = σ * ρ1 * V ^ 2 * R ^ j * (ε (r / R) * (r / R) ^ j) := by
    intro r
    rw [div_pow]
    field_simp_ring
  have h' : ∫ r in (0 : ℝ)..R, ε (r / R) * (r / R) ^ j = R * ∫ η in (0 : ℝ)..1, ε η * η ^ j :=
    energy_similarity (fun η => ε η * η ^ j) hR
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h']
  ring

/-! ### Sedov's closed-form solution -/

/-- The exponents of Sedov's solution (Landau and Lifshitz §106). -/
noncomputable def sedovNu1 (γ : ℝ) : ℝ := -(13 * γ ^ 2 - 7 * γ + 12) / ((3 * γ - 1) * (2 * γ + 1))
noncomputable def sedovNu2 (γ : ℝ) : ℝ := 5 * (γ - 1) / (2 * γ + 1)
noncomputable def sedovNu3 (γ : ℝ) : ℝ := 3 / (2 * γ + 1)
noncomputable def sedovNu4 (γ : ℝ) : ℝ := -sedovNu1 γ / (2 - γ)
noncomputable def sedovNu5 (γ : ℝ) : ℝ := -2 / (2 - γ)

/-- `ln η` as a function of the parameter `V`:
`η⁵ = [(γ + 1)V/2]⁻² [(γ + 1)(5 − (3γ − 1)V)/(7 − γ)]^{ν₁} [(γ + 1)(γV − 1)/(γ − 1)]^{ν₂}`. -/
noncomputable def sedovLogEta (γ V : ℝ) : ℝ :=
  (-2 * Real.log ((γ + 1) / 2 * V)
    + sedovNu1 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V))
    + sedovNu2 γ * Real.log ((γ + 1) / (γ - 1) * (γ * V - 1))) / 5

/-- `ln G` (`G = ρ/ρ₁`) as a function of `V`. -/
noncomputable def sedovLogG (γ V : ℝ) : ℝ :=
  Real.log ((γ + 1) / (γ - 1)) + sedovNu3 γ * Real.log ((γ + 1) / (γ - 1) * (γ * V - 1))
    + sedovNu4 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V))
    + sedovNu5 γ * Real.log ((γ + 1) / (γ - 1) * (1 - V))

/-- `Z = c²/(Ṙη)²` from the energy integral: `Z = γ(γ − 1)(1 − V)V²/(2(γV − 1))`. -/
noncomputable def sedovZ (γ V : ℝ) : ℝ := γ * (γ - 1) * (1 - V) * V ^ 2 / (2 * (γ * V - 1))

/-- `d(ln η)/dV`. -/
noncomputable def sedovDX (γ V : ℝ) : ℝ :=
  (-2 / V + sedovNu1 γ * (-(3 * γ - 1)) / (5 - (3 * γ - 1) * V)
    + sedovNu2 γ * γ / (γ * V - 1)) / 5

/-- `d(ln G)/dV`. -/
noncomputable def sedovDlnG (γ V : ℝ) : ℝ :=
  sedovNu3 γ * γ / (γ * V - 1) + sedovNu4 γ * (-(3 * γ - 1)) / (5 - (3 * γ - 1) * V)
    + sedovNu5 γ * (-1) / (1 - V)

/-- `dZ/dV`. -/
noncomputable def sedovDZ (γ V : ℝ) : ℝ :=
  γ * (γ - 1) / 2 * ((2 * V - 3 * V ^ 2) * (γ * V - 1) - (1 - V) * V ^ 2 * γ) / (γ * V - 1) ^ 2

/-- The signs used throughout: for `1 < γ < 2` and `1/γ < V < 2/(γ + 1)`, the arguments of the
logarithms are positive. -/
theorem sedov_signs {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V) (hV2 : V < 2 / (γ + 1)) :
    0 < V ∧ 0 < γ * V - 1 ∧ 0 < 5 - (3 * γ - 1) * V ∧ 0 < 1 - V ∧ 0 < 2 - γ ∧
      0 < 3 * γ - 1 ∧ 0 < 2 * γ + 1 ∧ 0 < 7 - γ := by
  have hγ0 : 0 < γ := by linarith
  have hV0 : 0 < V := lt_trans (by positivity) hV1
  have hA : 0 < γ * V - 1 := by
    have : 1 < γ * V := by rwa [div_lt_iff₀ hγ0, mul_comm] at hV1
    linarith
  have hVb : V * (γ + 1) < 2 := by rwa [lt_div_iff₀ (by linarith)] at hV2
  refine ⟨hV0, hA, by nlinarith, by nlinarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sedovLogEta_hasDerivAt {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) : HasDerivAt (fun W => sedovLogEta γ W) (sedovDX γ V) V := by
  obtain ⟨hV0, hA, hB, -, -, h3, h2, h7⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  have hc1 : 0 < (γ + 1) / 2 := by linarith
  have hc2 : 0 < (γ + 1) / (7 - γ) := div_pos (by linarith) h7
  have hc3 : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  have h1 := ((hasDerivAt_id' V).const_mul ((γ + 1) / 2)).log (mul_pos hc1 hV0).ne'
  have h2' := (((hasDerivAt_const V (5 : ℝ)).sub ((hasDerivAt_id' V).const_mul (3 * γ - 1))).const_mul
    ((γ + 1) / (7 - γ))).log (mul_pos hc2 hB).ne'
  have h3' := ((((hasDerivAt_id' V).const_mul γ).sub (hasDerivAt_const V (1 : ℝ))).const_mul
    ((γ + 1) / (γ - 1))).log (mul_pos hc3 hA).ne'
  have hsum := (((h1.const_mul (-2)).add (h2'.const_mul (sedovNu1 γ))).add
    (h3'.const_mul (sedovNu2 γ))).div_const 5
  simp only [sedovLogEta]
  refine hsum.congr_deriv ?_
  have hV0' := hV0.ne'
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hγ0 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h7' := h7.ne'
  unfold sedovDX
  field_simp_ring

theorem sedovLogG_hasDerivAt {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) : HasDerivAt (fun W => sedovLogG γ W) (sedovDlnG γ V) V := by
  obtain ⟨-, hA, hB, h1V, -, -, -, h7⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  have hc2 : 0 < (γ + 1) / (7 - γ) := div_pos (by linarith) h7
  have hc3 : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  have h2' := (((hasDerivAt_const V (5 : ℝ)).sub ((hasDerivAt_id' V).const_mul (3 * γ - 1))).const_mul
    ((γ + 1) / (7 - γ))).log (mul_pos hc2 hB).ne'
  have h3' := ((((hasDerivAt_id' V).const_mul γ).sub (hasDerivAt_const V (1 : ℝ))).const_mul
    ((γ + 1) / (γ - 1))).log (mul_pos hc3 hA).ne'
  have h4' := (((hasDerivAt_const V (1 : ℝ)).sub (hasDerivAt_id' V)).const_mul
    ((γ + 1) / (γ - 1))).log (mul_pos hc3 h1V).ne'
  have hsum := (((hasDerivAt_const V (Real.log ((γ + 1) / (γ - 1)))).add
    (h3'.const_mul (sedovNu3 γ))).add (h2'.const_mul (sedovNu4 γ))).add (h4'.const_mul (sedovNu5 γ))
  simp only [sedovLogG]
  refine hsum.congr_deriv ?_
  have hA' := hA.ne'
  have hB' := hB.ne'
  have h1V' := h1V.ne'
  have hγ0 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h7' := h7.ne'
  unfold sedovDlnG
  field_simp_ring

theorem sedovZ_hasDerivAt {γ V : ℝ} (hA : γ * V - 1 ≠ 0) :
    HasDerivAt (fun W => sedovZ γ W) (sedovDZ γ V) V := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * V) V := by simpa using hasDerivAt_pow 2 V
  have hN := (((hasDerivAt_const V (1 : ℝ)).sub (hasDerivAt_id' V)).const_mul (γ * (γ - 1))).mul hsq
  have hD := (((hasDerivAt_id' V).const_mul γ).sub (hasDerivAt_const V (1 : ℝ))).const_mul (2 : ℝ)
  have h2 : (2 : ℝ) * (γ * V - 1) ≠ 0 := mul_ne_zero two_ne_zero hA
  simp only [sedovZ]
  refine (hN.div hD h2).congr_deriv ?_
  unfold sedovDZ
  field_simp_ring

/-- Sedov's solution satisfies Taylor's equations. With `x = ln η`, `φ = ηV`, `ψ = G`, and
`f = η²ZG/γ`, the equations of `euler_similarity` for the spherical blast (`j = 2`, `c = −3/2`)
become, after multiplication by `dx/dV`,
`(V − 1) d(ln G)/dV + 1 + 3V dx/dV = 0`,
`−(3/2)V x′ + (V − 1)(Vx′ + 1) + (2Zx′ + Z′ + Z d(ln G)/dV)/γ = 0`, and
`−3Zx′ + (V − 1)(2Zx′ + Z′ − (γ − 1)Z d(ln G)/dV) = 0`;
the closed form satisfies all three identically. -/
theorem sedov_equations {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) :
    (V - 1) * sedovDlnG γ V + 1 + 3 * V * sedovDX γ V = 0 ∧
      -(3 / 2) * V * sedovDX γ V + (V - 1) * (V * sedovDX γ V + 1)
        + (2 * sedovZ γ V * sedovDX γ V + sedovDZ γ V + sedovZ γ V * sedovDlnG γ V) / γ = 0 ∧
      2 * (-(3 / 2)) * sedovZ γ V * sedovDX γ V + (V - 1) * (2 * sedovZ γ V * sedovDX γ V
        + sedovDZ γ V - (γ - 1) * sedovZ γ V * sedovDlnG γ V) = 0 := by
  obtain ⟨hV0, hA, hB, h1V, h2γ, h3, h2, -⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hV0' := hV0.ne'
  have hA' := hA.ne'
  have hB' := hB.ne'
  have h1V' := h1V.ne'
  have h2γ' := h2γ.ne'
  have h3' := h3.ne'
  have h2' := h2.ne'
  simp only [sedovDX, sedovDlnG, sedovDZ, sedovZ, sedovNu4, sedovNu1, sedovNu2, sedovNu3,
    sedovNu5]
  refine ⟨by field_simp_ring, by field_simp_ring, by field_simp_ring⟩

/-- `d(ln η)/dV > 0` on `(1/γ, 2/(γ + 1))`: `η` increases with `V`, so `V` parametrizes the
profiles. -/
theorem sedovDX_pos {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) : 0 < sedovDX γ V := by
  obtain ⟨hV0, hA, hB, -, -, h3, h2, -⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  have hγ0 : 0 < γ := by linarith
  have hVb : V * (γ + 1) < 2 := by rwa [lt_div_iff₀ (by linarith)] at hV2
  have hgV : 1 < γ * V := by linarith
  -- `−2/V > −2γ`
  have t1 : -(2 * γ) < -2 / V := by
    rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hV0]
    linarith
  -- the `ν₁` term is positive
  have hn1 : 0 < 13 * γ ^ 2 - 7 * γ + 12 := by nlinarith [sq_nonneg (γ - 1)]
  have t2 : 0 < sedovNu1 γ * (-(3 * γ - 1)) / (5 - (3 * γ - 1) * V) := by
    unfold sedovNu1
    refine div_pos ?_ hB
    rw [neg_div, neg_mul_neg]
    exact mul_pos (div_pos hn1 (mul_pos h3 h2)) h3
  -- the `ν₂` term exceeds `5γ(γ + 1)/(2γ + 1)`
  have t3 : 5 * γ * (γ + 1) / (2 * γ + 1) < sedovNu2 γ * γ / (γ * V - 1) := by
    unfold sedovNu2
    rw [div_lt_div_iff₀ h2 hA]
    have : 5 * γ * (γ + 1) * (γ * V - 1) < 5 * (γ - 1) / (2 * γ + 1) * γ * (2 * γ + 1) := by
      have e : 5 * (γ - 1) / (2 * γ + 1) * γ * (2 * γ + 1) = 5 * (γ - 1) * γ := by
        have := h2.ne'
        field_simp_ring
      rw [e]
      nlinarith [mul_pos (mul_pos hγ0 hγ0) (sub_pos.mpr hVb)]
    linarith
  unfold sedovDX
  have key : 0 < γ * (γ + 3) / (2 * γ + 1) := by positivity
  have e2 : -(2 * γ) + 5 * γ * (γ + 1) / (2 * γ + 1) = γ * (γ + 3) / (2 * γ + 1) := by
    have := h2.ne'
    field_simp_ring
  have : 0 < -2 / V + sedovNu1 γ * (-(3 * γ - 1)) / (5 - (3 * γ - 1) * V)
      + sedovNu2 γ * γ / (γ * V - 1) := by linarith
  exact div_pos this (by norm_num)

/-- The profiles of Sedov's solution satisfy Taylor's equations. Let `η(V) = exp(ln η(V))` and
suppose profiles `φ, ψ, f`, differentiable at `η(V)`, coincide near `V` with the parametric forms
`φ(η(W)) = η(W)W`, `ψ(η(W)) = G(W)`, `f(η(W)) = η(W)²Z(W)G(W)/γ`. Then the spherical-blast
equations of `euler_similarity` (`j = 2`, `c = −3/2`) hold at `η(V)`. -/
theorem sedov_profiles_solve_taylor {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) {φ ψ f : ℝ → ℝ} {φ' ψ' f' : ℝ}
    (hφ : HasDerivAt φ φ' (Real.exp (sedovLogEta γ V)))
    (hψ : HasDerivAt ψ ψ' (Real.exp (sedovLogEta γ V)))
    (hf : HasDerivAt f f' (Real.exp (sedovLogEta γ V)))
    (hpar : ∀ᶠ W in 𝓝 V, φ (Real.exp (sedovLogEta γ W)) = Real.exp (sedovLogEta γ W) * W ∧
      ψ (Real.exp (sedovLogEta γ W)) = Real.exp (sedovLogG γ W) ∧
      f (Real.exp (sedovLogEta γ W))
        = Real.exp (sedovLogEta γ W) ^ 2 * sedovZ γ W * Real.exp (sedovLogG γ W) / γ) :
    (φ (Real.exp (sedovLogEta γ V)) - Real.exp (sedovLogEta γ V)) * ψ'
        + ψ (Real.exp (sedovLogEta γ V))
          * (φ' + 2 * φ (Real.exp (sedovLogEta γ V)) / Real.exp (sedovLogEta γ V)) = 0 ∧
      -(3 / 2) * φ (Real.exp (sedovLogEta γ V))
        + (φ (Real.exp (sedovLogEta γ V)) - Real.exp (sedovLogEta γ V)) * φ'
        + f' / ψ (Real.exp (sedovLogEta γ V)) = 0 ∧
      2 * (-(3 / 2)) * f (Real.exp (sedovLogEta γ V))
        + (φ (Real.exp (sedovLogEta γ V)) - Real.exp (sedovLogEta γ V))
          * (f' - γ * f (Real.exp (sedovLogEta γ V)) * ψ' / ψ (Real.exp (sedovLogEta γ V)))
        = 0 := by
  obtain ⟨-, hA, -, -, -, -, -, -⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  obtain ⟨hCV, hMV, hEV⟩ := sedov_equations hγ1 hγ2 hV1 hV2
  have hX := sedovLogEta_hasDerivAt hγ1 hγ2 hV1 hV2
  have hGl := sedovLogG_hasDerivAt hγ1 hγ2 hV1 hV2
  have hZ := sedovZ_hasDerivAt (γ := γ) hA.ne'
  have hη' : HasDerivAt (fun W => Real.exp (sedovLogEta γ W))
      (Real.exp (sedovLogEta γ V) * sedovDX γ V) V := hX.exp
  have hG' : HasDerivAt (fun W => Real.exp (sedovLogG γ W))
      (Real.exp (sedovLogG γ V) * sedovDlnG γ V) V := hGl.exp
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * Real.exp (sedovLogEta γ V))
      (Real.exp (sedovLogEta γ V)) := by
    simpa using hasDerivAt_pow 2 (Real.exp (sedovLogEta γ V))
  have hη2 : HasDerivAt (fun W => Real.exp (sedovLogEta γ W) ^ 2)
      (2 * Real.exp (sedovLogEta γ V) * (Real.exp (sedovLogEta γ V) * sedovDX γ V)) V := by
    have h := hsq.comp V hη'
    exact h
  -- the chain rule on the parametric identities
  have e1 : φ' * (Real.exp (sedovLogEta γ V) * sedovDX γ V)
      = Real.exp (sedovLogEta γ V) * sedovDX γ V * V + Real.exp (sedovLogEta γ V) * 1 :=
    (hφ.comp V hη').unique ((hη'.mul (hasDerivAt_id' V)).congr_of_eventuallyEq
      (hpar.mono fun W hW => hW.1))
  have e2 : ψ' * (Real.exp (sedovLogEta γ V) * sedovDX γ V)
      = Real.exp (sedovLogG γ V) * sedovDlnG γ V :=
    (hψ.comp V hη').unique (hG'.congr_of_eventuallyEq (hpar.mono fun W hW => hW.2.1))
  have e3 : f' * (Real.exp (sedovLogEta γ V) * sedovDX γ V)
      = ((2 * Real.exp (sedovLogEta γ V) * (Real.exp (sedovLogEta γ V) * sedovDX γ V)
            * sedovZ γ V + Real.exp (sedovLogEta γ V) ^ 2 * sedovDZ γ V)
          * Real.exp (sedovLogG γ V)
          + Real.exp (sedovLogEta γ V) ^ 2 * sedovZ γ V
            * (Real.exp (sedovLogG γ V) * sedovDlnG γ V)) / γ :=
    (hf.comp V hη').unique ((((hη2.mul hZ).mul hG').div_const γ).congr_of_eventuallyEq
      (hpar.mono fun W hW => hW.2.2))
  obtain ⟨hφη, hψη, hfη⟩ := hpar.self_of_nhds
  rw [hφη, hψη, hfη]
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hη0 : Real.exp (sedovLogEta γ V) ≠ 0 := (Real.exp_pos _).ne'
  have hG0 : Real.exp (sedovLogG γ V) ≠ 0 := (Real.exp_pos _).ne'
  have hX0 : sedovDX γ V ≠ 0 := (sedovDX_pos hγ1 hγ2 hV1 hV2).ne'
  set η := Real.exp (sedovLogEta γ V) with hηdef
  set G := Real.exp (sedovLogG γ V) with hGdef
  set Xp := sedovDX γ V with hXdef
  set Gl := sedovDlnG γ V with hGldef
  set Zp := sedovDZ γ V with hZpdef
  set Z := sedovZ γ V with hZdef
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := field_simp_ring) (G / (η * Xp)) * e1 + ((V - 1) / Xp) * e2
      + (G / Xp) * hCV
  · linear_combination (norm := field_simp_ring) ((V - 1) / Xp) * e1 + (1 / (G * η * Xp)) * e3
      + (η / Xp) * hMV
  · linear_combination (norm := field_simp_ring) ((V - 1) / Xp) * e3
      - (η ^ 2 * (V - 1) * Z / Xp) * e2 + (η ^ 2 * G / (γ * Xp)) * hEV

/-- The shock: at `V = 2/(γ + 1)` every logarithm vanishes except `ln((γ + 1)/(γ − 1))`, so
`η = 1`, `G = (γ + 1)/(γ − 1)`, `Z = 2γ(γ − 1)/(γ + 1)²`, `φ = ηV = 2/(γ + 1)`, and
`f = η²ZG/γ = 2/(γ + 1)`: the strong-shock values of `strong_shock_values`. -/
theorem sedov_shock {γ : ℝ} (hγ1 : 1 < γ) (hγ7 : γ < 7) :
    sedovLogEta γ (2 / (γ + 1)) = 0 ∧
      sedovLogG γ (2 / (γ + 1)) = Real.log ((γ + 1) / (γ - 1)) ∧
      sedovZ γ (2 / (γ + 1)) = 2 * γ * (γ - 1) / (γ + 1) ^ 2 ∧
      Real.exp (sedovLogEta γ (2 / (γ + 1))) * (2 / (γ + 1)) = 2 / (γ + 1) ∧
      Real.exp (sedovLogEta γ (2 / (γ + 1))) ^ 2 * sedovZ γ (2 / (γ + 1))
        * Real.exp (sedovLogG γ (2 / (γ + 1))) / γ = 2 / (γ + 1) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγ1' : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h7 : 7 - γ ≠ 0 := (by linarith : (0 : ℝ) < 7 - γ).ne'
  have e1 : (γ + 1) / 2 * (2 / (γ + 1)) = 1 := by field_simp_ring
  have e2 : (γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * (2 / (γ + 1))) = 1 := by field_simp_ring
  have e3 : (γ + 1) / (γ - 1) * (γ * (2 / (γ + 1)) - 1) = 1 := by field_simp_ring
  have e4 : (γ + 1) / (γ - 1) * (1 - 2 / (γ + 1)) = 1 := by field_simp_ring
  have e5 : γ * (2 / (γ + 1)) - 1 = (γ - 1) / (γ + 1) := by field_simp_ring
  have hE : sedovLogEta γ (2 / (γ + 1)) = 0 := by
    simp only [sedovLogEta]
    rw [e1, e2, e3]
    simp
  have hG : sedovLogG γ (2 / (γ + 1)) = Real.log ((γ + 1) / (γ - 1)) := by
    simp only [sedovLogG]
    rw [e2, e3, e4]
    simp
  have hZ : sedovZ γ (2 / (γ + 1)) = 2 * γ * (γ - 1) / (γ + 1) ^ 2 := by
    simp only [sedovZ]
    rw [e5]
    field_simp_ring
  refine ⟨hE, hG, hZ, ?_, ?_⟩
  · rw [hE, Real.exp_zero, one_mul]
  · rw [hE, hG, hZ, Real.exp_zero, Real.exp_log (div_pos (by linarith) (by linarith))]
    field_simp_ring

/-! ### The center of the blast (Fig. 14.7.2) -/

/-- `A(V) + k ln(c(γV − 1)) → −∞` as `V → 1/γ⁺`, for `A` continuous at `1/γ`, `c > 0`, `k > 0`. -/
theorem tendsto_log_singular_atBot {γ c k : ℝ} {A : ℝ → ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hk : 0 < k) (hA : ContinuousAt A (1 / γ)) :
    Tendsto (fun V => A V + k * Real.log (c * (γ * V - 1))) (𝓝[>] (1 / γ)) atBot := by
  have hγ' := hγ.ne'
  have hB : Tendsto (fun V => c * (γ * V - 1)) (𝓝[>] (1 / γ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun V : ℝ => c * (γ * V - 1)) := by fun_prop
      have h := hcont.tendsto (1 / γ)
      rw [mul_one_div_cancel hγ', sub_self, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with V hV
      rw [Set.mem_Ioi, div_lt_iff₀ hγ] at hV
      exact mul_pos hc (by linarith)
  have hlog := (LawCP.log_tendsto_atBot_zero_right.comp hB).const_mul_atBot hk
  exact (hA.tendsto.mono_left nhdsWithin_le_nhds).add_atBot hlog

/-- At the center of the blast (`V → 1/γ⁺`), `η → 0`. -/
theorem sedov_center_eta {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    Tendsto (fun V => Real.exp (sedovLogEta γ V)) (𝓝[>] (1 / γ)) (𝓝 0) := by
  have hγ0 : 0 < γ := by linarith
  have e : 5 - (3 * γ - 1) * (1 / γ) = (2 * γ + 1) / γ := by
    have := hγ0.ne'
    field_simp_ring
  have h1 : (γ + 1) / 2 * (1 / γ) ≠ 0 :=
    (mul_pos (by linarith : (0 : ℝ) < (γ + 1) / 2) (one_div_pos.mpr hγ0)).ne'
  have h2 : (γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * (1 / γ)) ≠ 0 := by
    rw [e]
    exact (mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) hγ0)).ne'
  have hA : ContinuousAt (fun V => (-2 * Real.log ((γ + 1) / 2 * V)
      + sedovNu1 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V))) / 5) (1 / γ) :=
    ((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).log h1)).add
      (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id))).log h2))).div_const 5
  have hk : 0 < sedovNu2 γ / 5 := by
    unfold sedovNu2
    exact div_pos (div_pos (by linarith) (by linarith)) (by norm_num)
  have hc : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  have h := tendsto_log_singular_atBot hγ0 hc hk hA
  have hL : Tendsto (fun V => sedovLogEta γ V) (𝓝[>] (1 / γ)) atBot := by
    refine h.congr fun V => ?_
    simp only [sedovLogEta]
    ring
  exact Real.tendsto_exp_atBot.comp hL

/-- At the center of the blast the density vanishes: `G = ρ/ρ₁ → 0` as `V → 1/γ⁺`. -/
theorem sedov_center_density {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    Tendsto (fun V => Real.exp (sedovLogG γ V)) (𝓝[>] (1 / γ)) (𝓝 0) := by
  have hγ0 : 0 < γ := by linarith
  have e : 5 - (3 * γ - 1) * (1 / γ) = (2 * γ + 1) / γ := by
    have := hγ0.ne'
    field_simp_ring
  have e' : 1 - 1 / γ = (γ - 1) / γ := by
    have := hγ0.ne'
    field_simp_ring
  have h2 : (γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * (1 / γ)) ≠ 0 := by
    rw [e]
    exact (mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) hγ0)).ne'
  have h4 : (γ + 1) / (γ - 1) * (1 - 1 / γ) ≠ 0 := by
    rw [e']
    exact (mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) hγ0)).ne'
  have hA : ContinuousAt (fun V => Real.log ((γ + 1) / (γ - 1))
      + sedovNu4 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V))
      + sedovNu5 γ * Real.log ((γ + 1) / (γ - 1) * (1 - V))) (1 / γ) :=
    (continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).log h2))).add
      (continuousAt_const.mul ((continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)).log h4))
  have hk : 0 < sedovNu3 γ := by
    unfold sedovNu3
    exact div_pos (by norm_num) (by linarith)
  have hc : 0 < (γ + 1) / (γ - 1) := div_pos (by linarith) (by linarith)
  have h := tendsto_log_singular_atBot hγ0 hc hk hA
  have hL : Tendsto (fun V => sedovLogG γ V) (𝓝[>] (1 / γ)) atBot := by
    refine h.congr fun V => ?_
    simp only [sedovLogG]
    ring
  exact Real.tendsto_exp_atBot.comp hL

/-- The regular part of `ln f` at the center. -/
noncomputable def sedovC (γ V : ℝ) : ℝ :=
  2 / 5 * (-2 * Real.log ((γ + 1) / 2 * V)
      + sedovNu1 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V)))
    + Real.log ((γ + 1) / (γ - 1))
    + sedovNu4 γ * Real.log ((γ + 1) / (7 - γ) * (5 - (3 * γ - 1) * V))
    + sedovNu5 γ * Real.log ((γ + 1) / (γ - 1) * (1 - V))

/-- The pressure stays finite at the center: in `f = η²ZG/γ` the factor `γV − 1`, which vanishes
at the center, enters `η²G` with the exponent `2ν₂/5 + ν₃ = 1` and `Z` with the exponent `−1`, so
`f = e^{C(V)}(γ + 1)(1 − V)V²/2` with `C` regular at `V = 1/γ`. -/
theorem sedov_pressure_regular {γ V : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV1 : 1 / γ < V)
    (hV2 : V < 2 / (γ + 1)) :
    Real.exp (sedovLogEta γ V) ^ 2 * sedovZ γ V * Real.exp (sedovLogG γ V) / γ
      = Real.exp (sedovC γ V) * ((γ + 1) * (1 - V) * V ^ 2 / 2) := by
  obtain ⟨-, hA, -, -, -, -, h2, -⟩ := sedov_signs hγ1 hγ2 hV1 hV2
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hB : 0 < (γ + 1) / (γ - 1) * (γ * V - 1) :=
    mul_pos (div_pos (by linarith) (by linarith)) hA
  have hexp : 2 * sedovLogEta γ V + sedovLogG γ V
      = sedovC γ V + Real.log ((γ + 1) / (γ - 1) * (γ * V - 1)) := by
    have hν : 2 * sedovNu2 γ / 5 + sedovNu3 γ = 1 := by
      unfold sedovNu2 sedovNu3
      have := h2.ne'
      field_simp_ring
    simp only [sedovLogEta, sedovLogG, sedovC]
    linear_combination Real.log ((γ + 1) / (γ - 1) * (γ * V - 1)) * hν
  have e1 : Real.exp (sedovLogEta γ V) ^ 2 * Real.exp (sedovLogG γ V)
      = Real.exp (sedovC γ V) * ((γ + 1) / (γ - 1) * (γ * V - 1)) := by
    rw [← Real.exp_log hB, ← Real.exp_add, ← hexp, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (sedovLogEta γ V) ^ 2 * sedovZ γ V * Real.exp (sedovLogG γ V) / γ
      = Real.exp (sedovLogEta γ V) ^ 2 * Real.exp (sedovLogG γ V) * sedovZ γ V / γ := by ring
    _ = Real.exp (sedovC γ V) * ((γ + 1) / (γ - 1) * (γ * V - 1)) * sedovZ γ V / γ := by rw [e1]
    _ = Real.exp (sedovC γ V) * ((γ + 1) * (1 - V) * V ^ 2 / 2) := by
        have hA' := hA.ne'
        unfold sedovZ
        field_simp_ring
