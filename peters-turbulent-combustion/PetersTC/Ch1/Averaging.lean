import PetersTC.Basic

/-!
# Reynolds and Favre averaging (Peters, Sections 1.2–1.3, 1.7, 3.7–3.8)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

An `Ensemble Ω` is any linear functional on real random variables over a sample space `Ω`
that returns constants unchanged. Expectation on a finite sample space is the standard example
(for a general probability measure the expectation is linear only on integrable variables and
must first be extended to all functions); every identity below uses only linearity and
normalization, so it holds for any such averaging operator.

## Main results

* `Ensemble.avg_fluct` — Reynolds fluctuations have zero mean, Eq. (1.12).
* `Ensemble.variance_eq` — variance identity, Eq. (1.13).
* `Ensemble.avg_fluct_mul_fluct_eq_zero` — uncorrelated variables have uncorrelated fluctuations,
  the consequence of Eq. (1.17) noted in the text.
* `Ensemble.avg_rho_ffluct`, `Ensemble.avg_rho_mul` — `\overline{ρu''} = 0` and
  `\overline{ρu} = ρ̄ ũ`, Eqs. (1.20)–(1.22).
* `Ensemble.avg_rho_mul_mul_reynolds` — five-term expansion of `ρuv`, Eq. (1.23).
* `Ensemble.avg_rho_mul_mul_favre` — Favre decomposition, Eqs. (1.24)–(1.25).
* `Ensemble.avg_mul_eq` — Reynolds decomposition of a mean product, Eq. (1.26).
* `Ensemble.favre_sub_avg`, `Ensemble.avg_ffluct` — `ũ - ū = \overline{ρ'u'}/ρ̄` and
  `\overline{u''} = -\overline{ρ'u'}/ρ̄`.
* `Ensemble.favre_continuity`, `Ensemble.favre_momentum` — Favre-averaged balance equations,
  Eqs. (1.34)–(1.35), for derivative operators that commute with averaging.
* `Ensemble.favre_scalar`, `Ensemble.favre_scalar_convective` — the Favre-averaged scalar equation,
  Eq. (1.103), in conservative and convective form.
* `Ensemble.favre_mixtureFraction` — the Favre-averaged mixture fraction equation, Eq. (3.74).
* `Ensemble.favre_affine` — Favre means of affine relations, Eqs. (3.81)–(3.82).
* `Ensemble.favre_inv_rho` — Favre mean of the specific volume, Eq. (3.88).

## Implementation notes

The averaged balance equations take the derivative operators as linear maps on fields that
commute with averaging (`Ensemble.Commutes`); the convective forms also assume the product rule
for the products of mean fields they use. They do not assume it for all pairs of fields: a
linear map on all fields that obeys the product rule for every pair is zero.
-/

noncomputable section

namespace PetersTC

/-- An ensemble (statistical) average of real random variables over a sample space `Ω`. -/
structure Ensemble (Ω : Type*) where
  /-- The averaging operator `u ↦ ū`. -/
  avg : (Ω → ℝ) →ₗ[ℝ] ℝ
  /-- Averaging a constant returns the constant. -/
  avg_const : ∀ c : ℝ, avg (fun _ => c) = c

namespace Ensemble

variable {Ω : Type*} (E : Ensemble Ω)

/-- Reynolds fluctuation `u' = u - ū`, Eq. (1.12). -/
def fluct (u : Ω → ℝ) : Ω → ℝ := fun ω => u ω - E.avg u

/-- Favre (density-weighted) mean `ũ = \overline{ρu}/ρ̄`, Eq. (1.22). -/
def favre (ρ u : Ω → ℝ) : ℝ := E.avg (ρ * u) / E.avg ρ

/-- Favre fluctuation `u'' = u - ũ`, Eq. (1.19). -/
def ffluct (ρ u : Ω → ℝ) : Ω → ℝ := fun ω => u ω - E.favre ρ u

/-- Eq. (1.12): the Reynolds fluctuation has zero mean. -/
theorem avg_fluct (u : Ω → ℝ) : E.avg (E.fluct u) = 0 := by
  have h : E.fluct u = u - (fun _ => E.avg u) := by
    funext ω
    simp [fluct]
  rw [h, map_sub, E.avg_const, sub_self]

/-- Mean of a product of fluctuations: `\overline{u'v'} = \overline{uv} - ū v̄`. -/
theorem avg_fluct_mul_fluct (u v : Ω → ℝ) :
    E.avg (E.fluct u * E.fluct v) = E.avg (u * v) - E.avg u * E.avg v := by
  have h : E.fluct u * E.fluct v =
      u * v - E.avg v • u - E.avg u • v + (fun _ => E.avg u * E.avg v) := by
    funext ω
    simp only [fluct, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, E.avg_const]
  ring

/-- Eq. (1.13): `\overline{u'²} = \overline{u²} - ū²`. -/
theorem variance_eq (u : Ω → ℝ) :
    E.avg (E.fluct u * E.fluct u) = E.avg (u * u) - E.avg u ^ 2 := by
  rw [E.avg_fluct_mul_fluct u u, sq]

/-- Eq. (1.26): `\overline{uv} = ū v̄ + \overline{u'v'}`. -/
theorem avg_mul_eq (u v : Ω → ℝ) :
    E.avg (u * v) = E.avg u * E.avg v + E.avg (E.fluct u * E.fluct v) := by
  rw [E.avg_fluct_mul_fluct u v]
  ring

/-- Uncorrelated variables have uncorrelated fluctuations (the consequence of Eq. (1.17)
noted in the text, with independence replaced by the weaker `\overline{uv} = ū v̄`). -/
theorem avg_fluct_mul_fluct_eq_zero (u v : Ω → ℝ) (h : E.avg (u * v) = E.avg u * E.avg v) :
    E.avg (E.fluct u * E.fluct v) = 0 := by
  rw [E.avg_fluct_mul_fluct u v, h, sub_self]

/-- Mean of a triple product of Reynolds fluctuations. -/
theorem avg_fluct_mul_fluct_mul_fluct (ρ u v : Ω → ℝ) :
    E.avg (E.fluct ρ * E.fluct u * E.fluct v) =
      E.avg (ρ * u * v) - E.avg ρ * E.avg (u * v) - E.avg u * E.avg (ρ * v)
        - E.avg v * E.avg (ρ * u) + 2 * (E.avg ρ * E.avg u * E.avg v) := by
  have h : E.fluct ρ * E.fluct u * E.fluct v =
      ρ * u * v - E.avg ρ • (u * v) - E.avg u • (ρ * v) - E.avg v • (ρ * u)
        + (E.avg ρ * E.avg u) • v + (E.avg ρ * E.avg v) • u + (E.avg u * E.avg v) • ρ
        - (fun _ => E.avg ρ * E.avg u * E.avg v) := by
    funext ω
    simp only [fluct, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, E.avg_const]
  ring

/-- Eq. (1.23): the mean of `ρuv` in Reynolds averages has five terms. -/
theorem avg_rho_mul_mul_reynolds (ρ u v : Ω → ℝ) :
    E.avg (ρ * u * v) =
      E.avg ρ * E.avg u * E.avg v + E.avg ρ * E.avg (E.fluct u * E.fluct v)
        + E.avg (E.fluct ρ * E.fluct u) * E.avg v + E.avg (E.fluct ρ * E.fluct v) * E.avg u
        + E.avg (E.fluct ρ * E.fluct u * E.fluct v) := by
  rw [E.avg_fluct_mul_fluct_mul_fluct, E.avg_fluct_mul_fluct u v, E.avg_fluct_mul_fluct ρ u,
    E.avg_fluct_mul_fluct ρ v]
  ring

/-- Eq. (1.20): `\overline{ρu''} = 0`. -/
theorem avg_rho_ffluct (ρ u : Ω → ℝ) (hρ : E.avg ρ ≠ 0) :
    E.avg (ρ * E.ffluct ρ u) = 0 := by
  have h : ρ * E.ffluct ρ u = ρ * u - E.favre ρ u • ρ := by
    funext ω
    simp only [ffluct, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, map_sub, map_smul, smul_eq_mul, favre, div_mul_cancel₀ _ hρ, sub_self]

/-- Eq. (1.21): `\overline{ρu} = ρ̄ ũ`. -/
theorem avg_rho_mul (ρ u : Ω → ℝ) (hρ : E.avg ρ ≠ 0) :
    E.avg (ρ * u) = E.avg ρ * E.favre ρ u := by
  rw [favre, mul_comm (E.avg ρ), div_mul_cancel₀ _ hρ]

/-- Eqs. (1.24)–(1.25): `\overline{ρuv} = ρ̄ ũ ṽ + \overline{ρ u'' v''}`. The book's (1.24) prints
an accent on `u''` in the first line and the cross terms as `ρu''v̄ + ρv''ū`; by (1.19) they are
`ρu''ṽ + ρv''ũ`, whose means vanish by (1.20), so (1.25) is unaffected (a typesetting slip; see
the corrigendum in the README). -/
theorem avg_rho_mul_mul_favre (ρ u v : Ω → ℝ) (hρ : E.avg ρ ≠ 0) :
    E.avg (ρ * u * v) =
      E.avg ρ * E.favre ρ u * E.favre ρ v + E.avg (ρ * E.ffluct ρ u * E.ffluct ρ v) := by
  have h : ρ * E.ffluct ρ u * E.ffluct ρ v =
      ρ * u * v - E.favre ρ v • (ρ * u) - E.favre ρ u • (ρ * v)
        + (E.favre ρ u * E.favre ρ v) • ρ := by
    funext ω
    simp only [ffluct, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [E.avg_rho_mul ρ u hρ, E.avg_rho_mul ρ v hρ]
  ring

/-- Favre and Reynolds means differ by the density–velocity correlation:
`ũ - ū = \overline{ρ'u'}/ρ̄`. -/
theorem favre_sub_avg (ρ u : Ω → ℝ) (hρ : E.avg ρ ≠ 0) :
    E.favre ρ u - E.avg u = E.avg (E.fluct ρ * E.fluct u) / E.avg ρ := by
  rw [E.avg_fluct_mul_fluct ρ u, favre, eq_div_iff hρ, sub_mul, div_mul_cancel₀ _ hρ]
  ring

/-- The Reynolds mean of a Favre fluctuation: `\overline{u''} = -\overline{ρ'u'}/ρ̄`. -/
theorem avg_ffluct (ρ u : Ω → ℝ) (hρ : E.avg ρ ≠ 0) :
    E.avg (E.ffluct ρ u) = -(E.avg (E.fluct ρ * E.fluct u) / E.avg ρ) := by
  have h : E.ffluct ρ u = u - (fun _ => E.favre ρ u) := by
    funext ω
    simp [ffluct]
  rw [h, map_sub, E.avg_const, ← E.favre_sub_avg ρ u hρ]
  ring

/-- Eq. (3.88): the Favre mean of the specific volume is `1/ρ̄`. -/
theorem favre_inv_rho (ρ : Ω → ℝ) (hρω : ∀ ω, ρ ω ≠ 0) :
    E.favre ρ (fun ω => (ρ ω)⁻¹) = (E.avg ρ)⁻¹ := by
  have h : ρ * (fun ω => (ρ ω)⁻¹) = fun _ => (1 : ℝ) := by
    funext ω
    simp only [Pi.mul_apply]
    exact mul_inv_cancel₀ (hρω ω)
  rw [favre, h, E.avg_const, one_div]

/-! ### Averaged balance equations

Random fields are functions `Ω → X → ℝ` (a realization, then a point of space–time).
Averaging is applied pointwise. A linear operator on fields, standing in for `∂/∂t` or `∂/∂xₖ`
(finite differences are genuine examples), *commutes with averaging* if the mean of its action
is its action on the mean.
-/

variable {X : Type*}

/-- Pointwise ensemble mean of a random field, Eq. (1.8). -/
def mean (f : Ω → X → ℝ) : X → ℝ := fun x => E.avg (fun ω => f ω x)

/-- Pointwise Favre mean of a random field. -/
def fmean (ρ u : Ω → X → ℝ) : X → ℝ := fun x => E.favre (fun ω => ρ ω x) (fun ω => u ω x)

/-- Pointwise Favre fluctuation of a random field. -/
def ffl (ρ u : Ω → X → ℝ) : Ω → X → ℝ := fun ω x => u ω x - E.fmean ρ u x

/-- A linear operator on fields commutes with ensemble averaging. -/
def Commutes (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  ∀ f : Ω → X → ℝ, L (E.mean f) = E.mean (fun ω => L (f ω))

theorem mean_add (f g : Ω → X → ℝ) :
    E.mean (fun ω => f ω + g ω) = E.mean f + E.mean g := by
  funext x
  simp only [mean, Pi.add_apply]
  exact map_add E.avg (fun ω => f ω x) (fun ω => g ω x)

theorem mean_neg (f : Ω → X → ℝ) : E.mean (fun ω => -f ω) = -E.mean f := by
  funext x
  simp only [mean, Pi.neg_apply]
  exact map_neg E.avg (fun ω => f ω x)

theorem mean_smul (c : ℝ) (f : Ω → X → ℝ) : E.mean (fun ω => c • f ω) = c • E.mean f := by
  funext x
  simp only [mean, Pi.smul_apply, smul_eq_mul]
  exact map_smul E.avg c (fun ω => f ω x)

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → X → ℝ) :
    E.mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E.mean (f i) := by
  funext x
  simp only [mean, Finset.sum_apply]
  have h : (fun ω => ∑ i ∈ s, f i ω x) = ∑ i ∈ s, (fun ω => f i ω x) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [h, map_sum]

theorem mean_zero : E.mean (fun _ : Ω => (0 : X → ℝ)) = 0 := by
  funext x
  simp only [mean, Pi.zero_apply]
  exact E.avg_const 0

/-- Pointwise form of Eq. (1.21): `ρ̄ ũ = \overline{ρu}`. -/
theorem mean_mul_fmean (ρ u : Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0) :
    E.mean ρ * E.fmean ρ u = E.mean (fun ω => ρ ω * u ω) := by
  funext x
  have h : E.avg (fun ω => ρ ω x * u ω x) =
      E.avg (fun ω => ρ ω x) * E.favre (fun ω => ρ ω x) (fun ω => u ω x) :=
    E.avg_rho_mul (fun ω => ρ ω x) (fun ω => u ω x) (hρ x)
  simp only [Pi.mul_apply, mean, fmean]
  exact h.symm

/-- Pointwise form of Eq. (1.25): `ρ̄ ũ ṽ = \overline{ρuv} - \overline{ρu''v''}`. -/
theorem mean_rho_mul_mul_favre (ρ u v : Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0) :
    E.mean ρ * E.fmean ρ u * E.fmean ρ v =
      E.mean (fun ω => ρ ω * u ω * v ω)
        - E.mean (fun ω => ρ ω * E.ffl ρ u ω * E.ffl ρ v ω) := by
  funext x
  have h : E.avg (fun ω => ρ ω x * u ω x * v ω x) =
      E.avg (fun ω => ρ ω x) * E.favre (fun ω => ρ ω x) (fun ω => u ω x)
          * E.favre (fun ω => ρ ω x) (fun ω => v ω x)
        + E.avg (fun ω => ρ ω x * (u ω x - E.favre (fun ω => ρ ω x) (fun ω => u ω x))
            * (v ω x - E.favre (fun ω => ρ ω x) (fun ω => v ω x))) :=
    E.avg_rho_mul_mul_favre (fun ω => ρ ω x) (fun ω => u ω x) (fun ω => v ω x) (hρ x)
  simp only [Pi.mul_apply, Pi.sub_apply, mean, fmean, ffl]
  rw [h]
  ring

/-- Eq. (1.34): Favre-averaged continuity equation. Each realization satisfies
`∂ρ/∂t + ∑ₖ ∂(ρvₖ)/∂xₖ = 0` (Eq. (1.30)); averaging gives
`∂ρ̄/∂t + ∑ₖ ∂(ρ̄ṽₖ)/∂xₖ = 0`. -/
theorem favre_continuity {d : ℕ} (Dt : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Dx : Fin d → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDt : E.Commutes Dt) (hDx : ∀ k, E.Commutes (Dx k))
    (ρ : Ω → X → ℝ) (v : Fin d → Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0)
    (hcont : ∀ ω, Dt (ρ ω) + ∑ k, Dx k (ρ ω * v k ω) = 0) :
    Dt (E.mean ρ) + ∑ k, Dx k (E.mean ρ * E.fmean ρ (v k)) = 0 := by
  have hDt' : ∀ f : Ω → X → ℝ, Dt (E.mean f) = E.mean (fun ω => Dt (f ω)) := fun f => hDt f
  have hDx' : ∀ k (f : Ω → X → ℝ), Dx k (E.mean f) = E.mean (fun ω => Dx k (f ω)) :=
    fun k f => hDx k f
  have hρv : ∀ k, E.mean ρ * E.fmean ρ (v k) = E.mean (fun ω => ρ ω * v k ω) :=
    fun k => E.mean_mul_fmean ρ (v k) hρ
  simp only [hρv, hDt', hDx']
  rw [← E.mean_sum, ← E.mean_add]
  simp only [hcont, E.mean_zero]

/-- Eq. (1.35): Favre-averaged momentum equation for component `i`. Each realization satisfies
`∂(ρvᵢ)/∂t + ∑ₖ ∂(ρvₖvᵢ)/∂xₖ = -∂p/∂xᵢ + ∑ₖ ∂τₖᵢ/∂xₖ + ρg` (Eq. (1.31)), with `τ k` the
stress component `τₖᵢ`. Averaging gives the mean equation with the Reynolds stress
`\overline{ρ v''ₖ v''ᵢ}`. -/
theorem favre_momentum {d : ℕ} (Dt : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Dx : Fin d → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDt : E.Commutes Dt) (hDx : ∀ k, E.Commutes (Dx k))
    (ρ p : Ω → X → ℝ) (v τ : Fin d → Ω → X → ℝ) (g : ℝ) (i : Fin d)
    (hρ : ∀ x, E.mean ρ x ≠ 0)
    (hmom : ∀ ω, Dt (ρ ω * v i ω) + ∑ k, Dx k (ρ ω * v k ω * v i ω)
        = -Dx i (p ω) + ∑ k, Dx k (τ k ω) + g • ρ ω) :
    Dt (E.mean ρ * E.fmean ρ (v i))
        + ∑ k, Dx k (E.mean ρ * E.fmean ρ (v k) * E.fmean ρ (v i))
      = -Dx i (E.mean p) + ∑ k, Dx k (E.mean (τ k))
        - ∑ k, Dx k (E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ (v i) ω))
        + g • E.mean ρ := by
  have hDt' : ∀ f : Ω → X → ℝ, E.mean (fun ω => Dt (f ω)) = Dt (E.mean f) :=
    fun f => (hDt f).symm
  have hDx' : ∀ k (f : Ω → X → ℝ), E.mean (fun ω => Dx k (f ω)) = Dx k (E.mean f) :=
    fun k f => (hDx k f).symm
  have hAvg : E.mean (fun ω => Dt (ρ ω * v i ω) + ∑ k, Dx k (ρ ω * v k ω * v i ω))
      = E.mean (fun ω => -Dx i (p ω) + ∑ k, Dx k (τ k ω) + g • ρ ω) := by
    exact congrArg E.mean (funext hmom)
  simp only [E.mean_add, E.mean_neg, E.mean_smul, E.mean_sum, hDt', hDx'] at hAvg
  have hfav : ∀ k, E.mean ρ * E.fmean ρ (v k) * E.fmean ρ (v i)
      = E.mean (fun ω => ρ ω * v k ω * v i ω)
        - E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ (v i) ω) :=
    fun k => E.mean_rho_mul_mul_favre ρ (v k) (v i) hρ
  rw [E.mean_mul_fmean ρ (v i) hρ]
  simp only [hfav, map_sub, Finset.sum_sub_distrib]
  linear_combination hAvg

/-- Favre-averaged balance equation of a reactive scalar in conservative form. Each realization
satisfies `∂(ρψ)/∂t + ∑ₖ ∂(ρvₖψ)/∂xₖ = ∑ₖ ∂Jₖ/∂xₖ + ω` (Eq. (1.81) with continuity), where
`J k` is the molecular flux component `ρDᵢ ∂ψ/∂xₖ`. Averaging gives the mean equation with the
turbulent flux `\overline{ρ v''ₖ ψ''}`. -/
theorem favre_scalar {d : ℕ} (Dt : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Dx : Fin d → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDt : E.Commutes Dt) (hDx : ∀ k, E.Commutes (Dx k))
    (ρ ψ w : Ω → X → ℝ) (v J : Fin d → Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0)
    (hψ : ∀ ω, Dt (ρ ω * ψ ω) + ∑ k, Dx k (ρ ω * v k ω * ψ ω) = ∑ k, Dx k (J k ω) + w ω) :
    Dt (E.mean ρ * E.fmean ρ ψ) + ∑ k, Dx k (E.mean ρ * E.fmean ρ (v k) * E.fmean ρ ψ)
      = ∑ k, Dx k (E.mean (J k))
        - ∑ k, Dx k (E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ ψ ω))
        + E.mean w := by
  have hDt' : ∀ f : Ω → X → ℝ, E.mean (fun ω => Dt (f ω)) = Dt (E.mean f) :=
    fun f => (hDt f).symm
  have hDx' : ∀ k (f : Ω → X → ℝ), E.mean (fun ω => Dx k (f ω)) = Dx k (E.mean f) :=
    fun k f => (hDx k f).symm
  have hAvg : E.mean (fun ω => Dt (ρ ω * ψ ω) + ∑ k, Dx k (ρ ω * v k ω * ψ ω))
      = E.mean (fun ω => ∑ k, Dx k (J k ω) + w ω) := by
    exact congrArg E.mean (funext hψ)
  simp only [E.mean_add, E.mean_sum, hDt', hDx'] at hAvg
  have hfav : ∀ k, E.mean ρ * E.fmean ρ (v k) * E.fmean ρ ψ
      = E.mean (fun ω => ρ ω * v k ω * ψ ω)
        - E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ ψ ω) :=
    fun k => E.mean_rho_mul_mul_favre ρ (v k) ψ hρ
  rw [E.mean_mul_fmean ρ ψ hρ]
  simp only [hfav, map_sub, Finset.sum_sub_distrib]
  linear_combination hAvg

/-- Eq. (1.103): Favre-averaged balance equation of a reactive scalar in convective form,
`ρ̄ ∂ψ̃/∂t + ρ̄ ṽ·∇ψ̃ = ∇·\overline{ρD∇ψ} - ∇·(ρ̄ \widetilde{v''ψ''}) + \overline{ω}`. It follows
from `favre_scalar` and the mean continuity equation when the derivative operators obey the
product rule for the products `ρ̄ψ̃` and `(ρ̄ṽₖ)ψ̃` of mean fields. -/
theorem favre_scalar_convective {d : ℕ} (Dt : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Dx : Fin d → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDt : E.Commutes Dt) (hDx : ∀ k, E.Commutes (Dx k))
    (ρ ψ w : Ω → X → ℝ) (v J : Fin d → Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0)
    (hLt : Dt (E.mean ρ * E.fmean ρ ψ)
      = E.mean ρ * Dt (E.fmean ρ ψ) + E.fmean ρ ψ * Dt (E.mean ρ))
    (hLx : ∀ k, Dx k (E.mean ρ * E.fmean ρ (v k) * E.fmean ρ ψ)
      = E.mean ρ * E.fmean ρ (v k) * Dx k (E.fmean ρ ψ)
        + E.fmean ρ ψ * Dx k (E.mean ρ * E.fmean ρ (v k)))
    (hcont : ∀ ω, Dt (ρ ω) + ∑ k, Dx k (ρ ω * v k ω) = 0)
    (hψ : ∀ ω, Dt (ρ ω * ψ ω) + ∑ k, Dx k (ρ ω * v k ω * ψ ω) = ∑ k, Dx k (J k ω) + w ω) :
    E.mean ρ * Dt (E.fmean ρ ψ) + ∑ k, E.mean ρ * E.fmean ρ (v k) * Dx k (E.fmean ρ ψ)
      = ∑ k, Dx k (E.mean (J k))
        - ∑ k, Dx k (E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ ψ ω))
        + E.mean w := by
  have hc := E.favre_continuity Dt Dx hDt hDx ρ v hρ hcont
  have hs := E.favre_scalar Dt Dx hDt hDx ρ ψ w v J hρ hψ
  have hfac : ∑ k, E.fmean ρ ψ * Dx k (E.mean ρ * E.fmean ρ (v k))
      = E.fmean ρ ψ * ∑ k, Dx k (E.mean ρ * E.fmean ρ (v k)) :=
    (Finset.mul_sum _ _ _).symm
  rw [hLt] at hs
  simp only [hLx] at hs
  rw [Finset.sum_add_distrib, hfac] at hs
  linear_combination hs - E.fmean ρ ψ * hc

/-- Eq. (3.74): the Favre-averaged mixture fraction equation. The mixture fraction has no source,
and its molecular flux is neglected against the turbulent flux, so
`ρ̄ ∂Z̃/∂t + ρ̄ ṽ·∇Z̃ = -∇·(ρ̄ \widetilde{v''Z''})`. As in `favre_scalar_convective`, the derivative
operators obey the product rule for the products `ρ̄Z̃` and `(ρ̄ṽₖ)Z̃` of mean fields. -/
theorem favre_mixtureFraction {d : ℕ} (Dt : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Dx : Fin d → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDt : E.Commutes Dt) (hDx : ∀ k, E.Commutes (Dx k))
    (ρ Z : Ω → X → ℝ) (v : Fin d → Ω → X → ℝ) (hρ : ∀ x, E.mean ρ x ≠ 0)
    (hLt : Dt (E.mean ρ * E.fmean ρ Z)
      = E.mean ρ * Dt (E.fmean ρ Z) + E.fmean ρ Z * Dt (E.mean ρ))
    (hLx : ∀ k, Dx k (E.mean ρ * E.fmean ρ (v k) * E.fmean ρ Z)
      = E.mean ρ * E.fmean ρ (v k) * Dx k (E.fmean ρ Z)
        + E.fmean ρ Z * Dx k (E.mean ρ * E.fmean ρ (v k)))
    (hcont : ∀ ω, Dt (ρ ω) + ∑ k, Dx k (ρ ω * v k ω) = 0)
    (hZ : ∀ ω, Dt (ρ ω * Z ω) + ∑ k, Dx k (ρ ω * v k ω * Z ω) = 0) :
    E.mean ρ * Dt (E.fmean ρ Z) + ∑ k, E.mean ρ * E.fmean ρ (v k) * Dx k (E.fmean ρ Z)
      = -∑ k, Dx k (E.mean (fun ω => ρ ω * E.ffl ρ (v k) ω * E.ffl ρ Z ω)) := by
  have hψ : ∀ ω, Dt (ρ ω * Z ω) + ∑ k, Dx k (ρ ω * v k ω * Z ω)
      = ∑ k, Dx k ((fun (_ : Fin d) (_ : Ω) => (0 : X → ℝ)) k ω)
        + (fun (_ : Ω) => (0 : X → ℝ)) ω := by
    intro ω
    simp only [map_zero, Finset.sum_const_zero, add_zero]
    exact hZ ω
  have h := E.favre_scalar_convective Dt Dx hDt hDx ρ Z (fun _ => 0) v
    (fun _ _ => 0) hρ hLt hLx hcont hψ
  have h0 : E.mean (fun (_ : Ω) => (0 : X → ℝ)) = 0 := E.mean_zero
  simp only [h0, map_zero, Finset.sum_const_zero, zero_sub, add_zero] at h
  exact h

/-- Eqs. (3.81)–(3.82): an affine relation `h = h₂ + Z (h₁ - h₂)` between enthalpy and mixture
fraction carries over to Favre means, `h̃ = h₂ + Z̃ (h₁ - h₂)`. -/
theorem favre_affine (ρ Z : Ω → ℝ) (a b : ℝ) (hρ : E.avg ρ ≠ 0) :
    E.favre ρ (fun ω => a + Z ω * b) = a + E.favre ρ Z * b := by
  have e : ρ * (fun ω => a + Z ω * b) = a • ρ + b • (ρ * Z) := by
    funext ω
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [favre]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp_ring

end Ensemble

end PetersTC
