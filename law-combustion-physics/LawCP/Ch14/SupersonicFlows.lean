import LawCP.Ch07.RankineHugoniot
import LawCP.Ch08.LimitPhenomena

/-!
# Combustion in Supersonic Flows (Law, Sections 14.1–14.8)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file formalizes Sections 14.1–14.8 of Chapter 14:

* Section 14.1: entropy production, the frozen and equilibrium sound speeds, and the acoustic
  wave equation of a relaxing gas.
* Section 14.2: dispersion and absorption of sound (the complex mode equation, its roots, the
  equilibrium and frozen limits, and the high-frequency damping constant), and Mach angles.
* Section 14.3: the area–velocity relations, frozen and nonequilibrium, and the linearized nozzle
  flow with its memory integral, including the frozen and equilibrium limits.
* Section 14.4: the characteristic directions and compatibility relations of unsteady
  one-dimensional and steady two-dimensional flows, Riemann invariants, and streamline
  coordinates.
* Section 14.5: the strong Chapman–Jouguet limits, Taylor expansion waves, normal-shock
  relations and their strong-shock limits, the steady detonation frame, and the thermicity.
* Section 14.6: the pulsating-instability criterion and the oblique-shock relations.
* Section 14.7: the similarity exponents of strong blast waves and Chernyi's thin-layer solution.
* Section 14.8: curvature-induced quenching of detonations and the critical initiation energy.

The field-level statements are in `LawCP.Ch14.Fields`, the results read off the figures and
Section 14.9 in `LawCP.Ch14.Structure`, and the exact strong blast in `LawCP.Ch14.TaylorSedov`.

## Main results

* `entropy_production` — `Ds/Dt = (ρT)⁻¹ ∑ (μ̄ᵢ/Wᵢ) wᵢ`, Eq. (14.1.9).
* `equilibrium_sound_speed` — the equilibrium sound speed `a_e²` from the Gibbs relation and the
  equilibrium composition, Eq. (14.1.18).
* `acoustic_wave_equation` — the acoustic wave equation of a relaxing gas at a point,
  Eqs. (14.1.30)–(14.1.33).
* `dispersion_solution` — the damping and wavenumber coefficients `δ` and `λ` give the root
  `c = −(δ + iλ)` of the dispersion relation, Eq. (14.2.7); the damping constant stays finite at
  high frequency (`high_frequency_damping`, Eq. (14.2.9)).
* `linearized_nozzle_solution` — the linearized nozzle flow with its memory integral
  `nozzleMemory`, Eqs. (14.3.11)–(14.3.13), with the frozen and equilibrium limits (14.3.14) and
  (14.3.15) in `nozzleMemory_frozen_limit` and `nozzleMemory_equilibrium_limit`.
* `riemann_invariant` — the Riemann invariants `J± = 2a/(γ − 1) ± u` of an isentropic perfect gas
  are constant on the characteristics, Eq. (14.4.24).
* `steady_compatibility` — the compatibility relations of steady two-dimensional reacting flow,
  with the source term entering with a minus sign (see the corrigendum in the README),
  Eqs. (14.4.47)–(14.4.48).
* `strong_cj_limits` — the strong-wave limit `q̂_c → ∞` of the CJ detonation of Section 7.1,
  Eq. (14.5.1).
* `normal_shock` — the normal-shock jump conditions, Eqs. (14.5.10)–(14.5.12).
* `thermicity_master` — `(1 − M²) du/dχ = Φ`, Eqs. (14.5.25)–(14.5.26), from the steady equations
  (14.5.22)–(14.5.24) of `steady_detonation_frame`, with the right side of (14.5.24) corrected to
  `D²m/2 − Df + g` (see the corrigendum in the README).
* `instability_criterion` — the pulsating-instability criterion with the strong-shock temperature
  of (14.5.14), Eq. (14.6.2).
* `oblique_shock_deflection` — the deflection angle of an oblique shock, written with `M₁` (see the
  corrigendum in the README), Eq. (14.6.4).
* `chernyi_energy` — the blast energy of Chernyi's thin-layer solution, Eqs. (14.7.9)–(14.7.10);
  its constancy forces `α = 1/2` (`chernyi_alpha`, Eq. (14.7.11)).
* `critical_radius` — the critical radius `R_{s,cr}/ℓ_{ig,CJ} = 16eβγ²/(γ² − 1)` at the turning
  point of the quenching relation `(2βΔ)e^{−2βΔ} = K` (`quenching_relation`), Eqs. (14.8.27) and
  (14.8.29).

## Notation

Equation numbers of the form (14.S.4.2) are those of the book's solution manual.

## Implementation notes

Partial derivatives at a point are real numbers related by the book's equations; derivatives of
profiles are `HasDerivAt` statements.
-/

open Real Filter Topology Set

namespace LawCP.Supersonic

/-! ### Section 14.1: frozen and equilibrium flows -/

/-- Eq. (14.1.9): substituting the energy equation `ρ Dh/Dt = Dp/Dt` (14.1.3) and the species
equations `ρ DYᵢ/Dt = wᵢ` (14.1.4) into the Gibbs relation (14.1.8),
`T Ds/Dt = Dh/Dt − (1/ρ)Dp/Dt + ∑ (μ̄ᵢ/Wᵢ) DYᵢ/Dt`, gives `Ds/Dt = (ρT)⁻¹ ∑ (μ̄ᵢ/Wᵢ) wᵢ`. Here `T` is
the temperature of the state, `T(p, ρ, Yᵢ)` (14.1.6). -/
theorem entropy_production {ι : Type*} (s : Finset ι) {T ρ Ds Dh Dp : ℝ} {μW DY w : ι → ℝ}
    (hT : T ≠ 0) (hρ : ρ ≠ 0)
    (hgibbs : T * Ds = Dh - Dp / ρ + ∑ i ∈ s, μW i * DY i)
    (henergy : ρ * Dh = Dp) (hspecies : ∀ i ∈ s, ρ * DY i = w i) :
    Ds = (∑ i ∈ s, μW i * w i) / (ρ * T) := by
  have hsum : ∑ i ∈ s, μW i * DY i = (∑ i ∈ s, μW i * w i) / ρ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hspecies i hi]
    field_simp_ring
  have hDh : Dh = Dp / ρ := by
    rw [eq_div_iff hρ]
    linear_combination henergy
  rw [hsum, hDh, sub_self, zero_add, eq_div_iff hρ] at hgibbs
  rw [eq_div_iff (mul_ne_zero hρ hT)]
  linear_combination hgibbs

/-- Eqs. (14.1.10)–(14.1.11): in a frozen flow (`wᵢ = 0`) the entropy of a fluid element is
constant. -/
theorem entropy_frozen {ι : Type*} (s : Finset ι) {T ρ Ds Dh Dp : ℝ} {μW DY w : ι → ℝ}
    (hT : T ≠ 0) (hρ : ρ ≠ 0)
    (hgibbs : T * Ds = Dh - Dp / ρ + ∑ i ∈ s, μW i * DY i)
    (henergy : ρ * Dh = Dp) (hspecies : ∀ i ∈ s, ρ * DY i = w i) (hw : ∀ i ∈ s, w i = 0) :
    Ds = 0 := by
  have h0 : ∑ i ∈ s, μW i * w i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hw i hi, mul_zero]
  rw [entropy_production s hT hρ hgibbs henergy hspecies, h0, zero_div]

/-- Eq. (14.1.12): in an equilibrium flow (`∑ (μ̄ᵢ/Wᵢ) wᵢ = 0`) the entropy of a fluid element is
also constant. -/
theorem entropy_equilibrium {ι : Type*} (s : Finset ι) {T ρ Ds Dh Dp : ℝ} {μW DY w : ι → ℝ}
    (hT : T ≠ 0) (hρ : ρ ≠ 0)
    (hgibbs : T * Ds = Dh - Dp / ρ + ∑ i ∈ s, μW i * DY i)
    (henergy : ρ * Dh = Dp) (hspecies : ∀ i ∈ s, ρ * DY i = w i)
    (heq : ∑ i ∈ s, μW i * w i = 0) : Ds = 0 := by
  rw [entropy_production s hT hρ hgibbs henergy hspecies, heq, zero_div]

/-- Eq. (14.1.14): substituting `dh = h_p dp + h_ρ dρ + ∑ h_{Yᵢ} dYᵢ` (14.1.13) into the Gibbs
relation (14.1.7). Here `Hp`, `Hρ` and `HY i` are the partial derivatives of `h(p, ρ, Yᵢ)`, the
equation of state (14.1.5). -/
theorem gibbs_p_rho {ι : Type*} (s : Finset ι) {T ds dh dp dρ ρ Hp Hρ : ℝ} {μW HY dY : ι → ℝ}
    (h7 : T * ds = dh - dp / ρ + ∑ i ∈ s, μW i * dY i)
    (h13 : dh = Hp * dp + Hρ * dρ + ∑ i ∈ s, HY i * dY i) :
    T * ds = (Hp - 1 / ρ) * dp + Hρ * dρ + ∑ i ∈ s, (HY i + μW i) * dY i := by
  rw [h7, h13]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Eq. (14.1.15): for sound propagation in a frozen flow, `ds = 0` and `dYᵢ = 0` in (14.1.14),
so `a_f² = (∂p/∂ρ)_{s,Yᵢ} = −h_ρ/(h_p − 1/ρ)`. -/
theorem frozen_sound_speed {ρ Hp Hρ dp dρ : ℝ} (hden : Hp - 1 / ρ ≠ 0) (hdρ : dρ ≠ 0)
    (h : (Hp - 1 / ρ) * dp + Hρ * dρ = 0) : dp / dρ = -Hρ / (Hp - 1 / ρ) := by
  rw [div_eq_div_iff hdρ hden]
  linear_combination h

/-- Eq. (14.1.15) for a perfect gas, `h = γ p/((γ − 1)ρ)`: the partial derivatives are
`h_p = γ/((γ − 1)ρ)` and `h_ρ = −γp/((γ − 1)ρ²)`, and the frozen sound speed is `a_f² = γp/ρ`. -/
theorem frozen_sound_speed_ideal {γ p ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    HasDerivAt (fun p => γ / (γ - 1) * p / ρ) (γ / ((γ - 1) * ρ)) p ∧
      HasDerivAt (fun ρ => γ / (γ - 1) * p / ρ) (-(γ * p / ((γ - 1) * ρ ^ 2))) ρ ∧
      -(-(γ * p / ((γ - 1) * ρ ^ 2))) / (γ / ((γ - 1) * ρ) - 1 / ρ) = γ * p / ρ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  refine ⟨?_, ?_, ?_⟩
  · exact (((hasDerivAt_id' p).const_mul (γ / (γ - 1))).div_const ρ).congr_deriv
      (by field_simp_ring)
  · have e : (fun ρ => γ / (γ - 1) * p / ρ) = fun y => γ / (γ - 1) * p * y⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    rw [e]
    exact ((hasDerivAt_inv hρ).const_mul (γ / (γ - 1) * p)).congr_deriv (by field_simp_ring)
  · have e : γ / ((γ - 1) * ρ) - 1 / ρ = 1 / ((γ - 1) * ρ) := by field_simp_ring
    rw [e]
    field_simp_ring

/-- Eq. (14.1.18): for sound propagation in an equilibrium flow, `ds = 0`, the equilibrium
condition `∑ (μ̄ᵢ/Wᵢ) dYᵢ = 0`, and `dYᵢ = (∂Y_{i,e}/∂p) dp + (∂Y_{i,e}/∂ρ) dρ` ((14.1.16)–(14.1.17)) in
(14.1.14) give `a_e² = −(h_ρ + ∑ h_{Yᵢ} ∂_ρY_{i,e})/(h_p − 1/ρ + ∑ h_{Yᵢ} ∂_pY_{i,e})`. -/
theorem equilibrium_sound_speed {ι : Type*} (s : Finset ι) {T ρ Hp Hρ dp dρ : ℝ}
    {μW HY dY Yp Yρ : ι → ℝ} (hdρ : dρ ≠ 0)
    (hden : Hp - 1 / ρ + ∑ i ∈ s, HY i * Yp i ≠ 0)
    (h14 : T * 0 = (Hp - 1 / ρ) * dp + Hρ * dρ + ∑ i ∈ s, (HY i + μW i) * dY i)
    (hequil : ∑ i ∈ s, μW i * dY i = 0)
    (hY : ∀ i ∈ s, dY i = Yp i * dp + Yρ i * dρ) :
    dp / dρ = -(Hρ + ∑ i ∈ s, HY i * Yρ i) / (Hp - 1 / ρ + ∑ i ∈ s, HY i * Yp i) := by
  have hs : ∑ i ∈ s, (HY i + μW i) * dY i
      = (∑ i ∈ s, HY i * Yp i) * dp + (∑ i ∈ s, HY i * Yρ i) * dρ := by
    simp only [add_mul, Finset.sum_add_distrib, hequil, add_zero]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hY i hi]
    ring
  rw [hs, mul_zero] at h14
  rw [div_eq_div_iff hdρ hden]
  linear_combination -h14

/-- Eqs. (14.1.28)–(14.1.29): eliminating `∂h′/∂t` and `∂ρ′/∂t` from (14.1.28) with the linearized
equations (14.1.23) and (14.1.25), and using the frozen sound speed in the form
`a_f²(h_p − 1/ρ) = −h_ρ`, gives `∂Y′/∂t = (h_ρ/h_Y)((1/a_f²)∂p′/∂t + ρₒ∇·v)`. -/
theorem acoustic_reaction_rate {ρo af2 Hp Hρ HY Yt ht pt ρt divv : ℝ} (hρo : ρo ≠ 0)
    (haf : af2 ≠ 0) (hHY : HY ≠ 0) (hf : af2 * (Hp - 1 / ρo) = -Hρ)
    (h28 : HY * Yt = ht - Hp * pt - Hρ * ρt) (h23 : ρt + ρo * divv = 0)
    (h25 : ρo * ht = pt) :
    Yt = Hρ / HY * (pt / af2 + ρo * divv) := by
  linear_combination (norm := field_simp_ring) (1 / HY) * h28 - (Hρ / HY) * h23
    + (1 / (HY * ρo)) * h25 - (pt / (HY * af2)) * hf

/-- Eqs. (14.1.30)–(14.1.33): the acoustic wave equation at a point. With `p′ = −ρₒ ∂φ/∂t` and
`v = ∇φ` (14.1.31), write `P = ∂²φ/∂t²` and `L = ∇²φ` as functions of time. Then (14.1.29) reads
`∂Y′/∂t = G(−ρₒP/a_f² + ρₒL)` with `G = h_ρ/h_Y`, (14.1.30) reads
`∂Y′_e/∂t = −ρₒ(∂_pY_e)P − ρₒ(∂_ρY_e)L`, and the time derivative (14.1.27) of the rate equation
gives `τ̃ₒ ∂/∂t(P/a_f² − L) + (P/a_e² − L) = 0` with `τ̃ₒ = τₒG/(G + ∂_ρY_e)`, where
`a_e²(G/a_f² − ∂_pY_e) = G + ∂_ρY_e` is (14.1.18). -/
theorem acoustic_wave_equation {P L Yt : ℝ → ℝ} {P' L' Ytt t τo ρo G Yp Yρ af2 ae2 : ℝ}
    (hρo : ρo ≠ 0) (hGY : G + Yρ ≠ 0) (haf : af2 ≠ 0) (hae : ae2 ≠ 0)
    (hae2 : ae2 * (G / af2 - Yp) = G + Yρ)
    (hP : HasDerivAt P P' t) (hL : HasDerivAt L L' t)
    (hYt : ∀ s, Yt s = G * (-(ρo * P s) / af2 + ρo * L s))
    (hYtt : HasDerivAt Yt Ytt t)
    (hrelax : τo * Ytt + (Yt t - (Yp * (-(ρo * P t)) - Yρ * (ρo * L t))) = 0) :
    τo * G / (G + Yρ) * (P' / af2 - L') + (P t / ae2 - L t) = 0 := by
  have hd : HasDerivAt Yt (G * (-(ρo * P') / af2 + ρo * L')) t := by
    have e : Yt = fun s => G * (-(ρo * P s) / af2 + ρo * L s) := funext hYt
    rw [e]
    exact (((hP.const_mul ρo).neg.div_const af2).add (hL.const_mul ρo)).const_mul G
  rw [hYtt.unique hd, hYt t] at hrelax
  linear_combination (norm := field_simp_ring) (-1 / (ρo * (G + Yρ))) * hrelax
    - (P t / (ae2 * (G + Yρ))) * hae2

/-- Eq. (14.1.33): with `G = h_ρ/h_Y`, the effective relaxation time is
`τ̃ₒ = τₒ G/(G + ∂_ρY_e) = [1 + h_Y(∂_ρY_e)/h_ρ]⁻¹ τₒ`. -/
theorem effective_relaxation_time {τo Hρ HY Yρ : ℝ} (hHρ : Hρ ≠ 0) (hHY : HY ≠ 0)
    (hsum : Hρ + HY * Yρ ≠ 0) :
    τo * (Hρ / HY) / (Hρ / HY + Yρ) = (1 + HY * Yρ / Hρ)⁻¹ * τo := by
  have e1 : Hρ / HY + Yρ = (Hρ + HY * Yρ) / HY := by field_simp_ring
  have e2 : 1 + HY * Yρ / Hρ = (Hρ + HY * Yρ) / Hρ := by field_simp_ring
  rw [e1, e2]
  field_simp_ring

/-! ### Section 14.2: dynamics of weakly perturbed flows -/

/-- Eqs. (14.2.2)–(14.2.4): for `ũ = f(x̃)E(t̃)` with `E = e^{it̃}` (so `∂ũ/∂t̃ = iũ`,
`∂²ũ/∂t̃² = −ũ`, `∂³ũ/∂t̃³ = −iũ`), the left side of (14.2.2) equals
`−E[(1 + ik) f″ + (α + ik) f]`. -/
theorem acoustic_mode_identity (k α : ℝ) (f f2 E : ℂ) :
    (k : ℂ) * ((-Complex.I) * f * E - Complex.I * f2 * E) + ((α : ℂ) * (-(f * E)) - f2 * E)
      = -E * ((1 + Complex.I * k) * f2 + (α + Complex.I * k) * f) := by
  ring

/-- The time factor `E(t̃) = e^{it̃}` of (14.2.3) satisfies `dE/dt̃ = iE`. -/
theorem hasDerivAt_exp_I_mul (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) (Complex.I * Complex.exp (t * Complex.I))
      t := by
  have h : HasDerivAt (fun w : ℂ => Complex.exp (w * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.congr_deriv (by simp)
  exact h.comp_ofReal.congr_deriv (mul_comm _ _)

/-- Eq. (14.2.4): since `E ≠ 0` and `1 + ik ≠ 0`, the harmonic solution (14.2.3) satisfies (14.2.2)
exactly when `f″ + (α + ik)/(1 + ik) f = 0`. -/
theorem acoustic_mode_equation_iff {k α : ℝ} {f f2 E : ℂ} (hE : E ≠ 0) :
    (k : ℂ) * ((-Complex.I) * f * E - Complex.I * f2 * E) + ((α : ℂ) * (-(f * E)) - f2 * E) = 0 ↔
      f2 + (α + Complex.I * k) / (1 + Complex.I * k) * f = 0 := by
  have h1 : (1 + Complex.I * k) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  rw [acoustic_mode_identity]
  constructor
  · intro h
    have h2 : (1 + Complex.I * k) * f2 + (α + Complex.I * k) * f = 0 := by
      rcases mul_eq_zero.mp h with h3 | h3
      · exact absurd (neg_eq_zero.mp h3) hE
      · exact h3
    linear_combination (norm := field_simp_ring) (1 / (1 + Complex.I * k)) * h2
  · intro h
    linear_combination (norm := field_simp_ring) (-E * (1 + Complex.I * k)) * h

/-- Eqs. (14.2.5)–(14.2.7): writing the root as `c = −(δ + iλ)`, the relation
`c² = −(α + ik)/(1 + ik)` (in the form `c²(1 + ik) = −(α + ik)`) holds whenever
`δ² − λ² = −(α + k²)/(1 + k²)` and `2δλ = k(α − 1)/(1 + k²)`. -/
theorem dispersion_relation {α k δ l : ℝ}
    (h1 : δ ^ 2 - l ^ 2 = -(α + k ^ 2) / (1 + k ^ 2))
    (h2 : 2 * δ * l = k * (α - 1) / (1 + k ^ 2)) :
    (-((δ : ℂ) + l * Complex.I)) ^ 2 * (1 + k * Complex.I) = -((α : ℂ) + k * Complex.I) := by
  have hk : (1 : ℝ) + k ^ 2 ≠ 0 := by positivity
  have e1 : δ ^ 2 - l ^ 2 - k * (2 * δ * l) + α = 0 := by
    rw [h1, h2]
    field_simp_ring
  have e2 : k * (δ ^ 2 - l ^ 2) + 2 * δ * l + k = 0 := by
    rw [h1, h2]
    field_simp_ring
  have key : (-((δ : ℂ) + l * Complex.I)) ^ 2 * (1 + k * Complex.I) + ((α : ℂ) + k * Complex.I)
      = ((δ ^ 2 - l ^ 2 - k * (2 * δ * l) + α : ℝ) : ℂ)
        + ((k * (δ ^ 2 - l ^ 2) + 2 * δ * l + k : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((l : ℂ) ^ 2 + 2 * (k : ℂ) * (δ : ℂ) * (l : ℂ)
      + (k : ℂ) * (l : ℂ) ^ 2 * Complex.I) * Complex.I_sq
  rw [e1, e2, Complex.ofReal_zero, zero_mul, add_zero] at key
  linear_combination key

/-- The damping coefficient `δ` of Eq. (14.2.7). -/
noncomputable def dampingCoeff (α k : ℝ) : ℝ :=
  Real.sqrt ((-(α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)))

/-- The wavenumber coefficient `λ` of Eq. (14.2.7); the phase velocity is `a_{f,o}/λ`. -/
noncomputable def phaseCoeff (α k : ℝ) : ℝ :=
  Real.sqrt (((α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)))

/-- The radicand of `δ` in (14.2.7) is nonnegative: `α + k² ≤ √((1 + k²)(α² + k²))`, because
`(1 + k²)(α² + k²) − (α + k²)² = k²(α − 1)²`. -/
theorem dispersion_root_bound {α : ℝ} (hα : 0 ≤ α) (k : ℝ) :
    α + k ^ 2 ≤ Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) := by
  have h0 : 0 ≤ α + k ^ 2 := by positivity
  calc α + k ^ 2 = Real.sqrt ((α + k ^ 2) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k * (α - 1))])

theorem dampingCoeff_sq {α : ℝ} (hα : 0 ≤ α) (k : ℝ) :
    dampingCoeff α k ^ 2
      = (-(α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)) := by
  unfold dampingCoeff
  have h := dispersion_root_bound hα k
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

theorem phaseCoeff_sq {α : ℝ} (hα : 0 ≤ α) (k : ℝ) :
    phaseCoeff α k ^ 2
      = ((α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)) := by
  unfold phaseCoeff
  exact Real.sq_sqrt (div_nonneg (by positivity) (by positivity))

theorem phaseCoeff_pos {α : ℝ} (hα : 0 < α) (k : ℝ) : 0 < phaseCoeff α k := by
  unfold phaseCoeff
  exact Real.sqrt_pos.mpr (by positivity)

/-- Eq. (14.2.7): `δ` and `λ` solve `δ² − λ² = −(α + k²)/(1 + k²)` and
`2δλ = k(α − 1)/(1 + k²)`, so by `dispersion_relation` the root `c = −(δ + iλ)` of
`c² = −(α + ik)/(1 + ik)` gives the right-running wave. -/
theorem dispersion_solution {α k : ℝ} (hα : 1 ≤ α) (hk : 0 ≤ k) :
    dampingCoeff α k ^ 2 - phaseCoeff α k ^ 2 = -(α + k ^ 2) / (1 + k ^ 2) ∧
      2 * dampingCoeff α k * phaseCoeff α k = k * (α - 1) / (1 + k ^ 2) := by
  have hα0 : 0 ≤ α := by linarith
  have hk1 : (1 : ℝ) + k ^ 2 ≠ 0 := by positivity
  have hd2 := dampingCoeff_sq hα0 k
  have hl2 := phaseCoeff_sq hα0 k
  have hS2 : Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) ^ 2 = (1 + k ^ 2) * (α ^ 2 + k ^ 2) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) := ⟨_, rfl⟩
  rw [← hS] at hd2 hl2 hS2
  constructor
  · rw [hd2, hl2]
    field_simp_ring
  · have hprod : (dampingCoeff α k * phaseCoeff α k) ^ 2
        = (k * (α - 1) / (2 * (1 + k ^ 2))) ^ 2 := by
      rw [mul_pow, hd2, hl2]
      linear_combination (norm := field_simp_ring) (1 / (4 * (1 + k ^ 2) ^ 2)) * hS2
    have hnn : 0 ≤ dampingCoeff α k * phaseCoeff α k := by
      unfold dampingCoeff phaseCoeff
      positivity
    have hnn2 : 0 ≤ k * (α - 1) / (2 * (1 + k ^ 2)) :=
      div_nonneg (mul_nonneg hk (by linarith)) (by positivity)
    have h := LawCP.eq_of_sq_eq_sq_of_nonneg hnn hnn2 hprod
    rw [mul_assoc, h]
    field_simp_ring

/-- Eq. (14.2.5): the mode `f(x̃) = e^{cx̃}` has `df/dx̃ = c f`. -/
theorem hasDerivAt_exp_mode (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (c * Complex.exp (c * x)) x := by
  have h : HasDerivAt (fun w : ℂ => Complex.exp (c * w)) (Complex.exp (c * x) * c) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).const_mul c).cexp.congr_deriv (by simp)
  exact h.comp_ofReal.congr_deriv (mul_comm _ _)

/-- Eq. (14.2.4) for the mode: `d/dx̃ (c e^{cx̃}) = c² e^{cx̃}`, so `f = e^{cx̃}` (with `f(0) = 1`, the
piston condition (14.2.1) in scaled form)
solves `f″ + (α + ik)/(1 + ik) f = 0` whenever `c²(1 + ik) = −(α + ik)`. -/
theorem exp_mode_solves {c : ℂ} {α k : ℝ} (hc : c ^ 2 * (1 + k * Complex.I) = -((α : ℂ) + k * Complex.I))
    (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * Complex.exp (c * x)) (c ^ 2 * Complex.exp (c * x)) x ∧
      (1 + Complex.I * k) * (c ^ 2 * Complex.exp (c * x)) + (α + Complex.I * k) * Complex.exp (c * x)
        = 0 := by
  refine ⟨((hasDerivAt_exp_mode c x).const_mul c).congr_deriv (by ring), ?_⟩
  linear_combination Complex.exp (c * x) * hc

/-- Eq. (14.2.6): with `c = −(δ + iλ)`, the physical disturbance is
`ũ = Re{e^{cx̃} e^{it̃}} = e^{−δx̃} cos(t̃ − λx̃)`. -/
theorem acoustic_wave_profile (δ l x t : ℝ) :
    (Complex.exp (-((δ : ℂ) + l * Complex.I) * x) * Complex.exp (t * Complex.I)).re
      = Real.exp (-δ * x) * Real.cos (t - l * x) := by
  rw [← Complex.exp_add]
  have e : -((δ : ℂ) + l * Complex.I) * x + t * Complex.I
      = ((-δ * x : ℝ) : ℂ) + ((t - l * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hre : (((-δ * x : ℝ) : ℂ) + ((t - l * x : ℝ) : ℂ) * Complex.I).re = -δ * x := by simp
  have him : (((-δ * x : ℝ) : ℂ) + ((t - l * x : ℝ) : ℂ) * Complex.I).im = t - l * x := by simp
  rw [e, Complex.exp_re, hre, him]

/-- The equilibrium limit after Eq. (14.2.8): as `k → 0`, `δ → 0` and `λ → √α = a_{f,o}/a_{e,o}`,
so the wave propagates undamped at the equilibrium sound speed. -/
theorem dispersion_equilibrium_limit {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (dampingCoeff α) (𝓝 0) (𝓝 0) ∧
      Tendsto (phaseCoeff α) (𝓝 0) (𝓝 (Real.sqrt α)) := by
  have hden : Continuous fun k : ℝ => 2 * (1 + k ^ 2) := by fun_prop
  have hS0 : Real.sqrt ((1 + (0 : ℝ) ^ 2) * (α ^ 2 + (0 : ℝ) ^ 2)) = α := by
    rw [show (1 + (0 : ℝ) ^ 2) * (α ^ 2 + (0 : ℝ) ^ 2) = α ^ 2 by ring]
    exact Real.sqrt_sq hα
  constructor
  · have hnum : Continuous fun k : ℝ =>
        -(α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) := by fun_prop
    have hc : Continuous (dampingCoeff α) := by
      show Continuous fun k : ℝ =>
        Real.sqrt ((-(α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)))
      exact (hnum.div hden fun k => by positivity).sqrt
    have h0 : dampingCoeff α 0 = 0 := by
      unfold dampingCoeff
      rw [hS0, show (-(α + (0 : ℝ) ^ 2) + α) / (2 * (1 + (0 : ℝ) ^ 2)) = 0 by ring,
        Real.sqrt_zero]
    have h := hc.tendsto 0
    rwa [h0] at h
  · have hnum : Continuous fun k : ℝ =>
        (α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) := by fun_prop
    have hc : Continuous (phaseCoeff α) := by
      show Continuous fun k : ℝ =>
        Real.sqrt (((α + k ^ 2) + Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2))) / (2 * (1 + k ^ 2)))
      exact (hnum.div hden fun k => by positivity).sqrt
    have h0 : phaseCoeff α 0 = Real.sqrt α := by
      unfold phaseCoeff
      rw [hS0, show ((α + (0 : ℝ) ^ 2) + α) / (2 * (1 + (0 : ℝ) ^ 2)) = α by ring]
    have h := hc.tendsto 0
    rwa [h0] at h

/-- `λ` in terms of `u = k⁻²`, for `k ≠ 0`; used for the frozen limit `k → ∞`. -/
theorem phaseCoeff_eq_inv {α k : ℝ} (hk : k ≠ 0) :
    phaseCoeff α k = Real.sqrt ((α * (k⁻¹) ^ 2 + 1
      + Real.sqrt (((k⁻¹) ^ 2 + 1) * (α ^ 2 * (k⁻¹) ^ 2 + 1))) / (2 * ((k⁻¹) ^ 2 + 1))) := by
  unfold phaseCoeff
  congr 1
  have hk2 : 0 < k ^ 2 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (((k⁻¹) ^ 2 + 1) * (α ^ 2 * (k⁻¹) ^ 2 + 1)) := ⟨_, rfl⟩
  have hroot : Real.sqrt ((1 + k ^ 2) * (α ^ 2 + k ^ 2)) = k ^ 2 * S := by
    rw [hS, show (1 + k ^ 2) * (α ^ 2 + k ^ 2)
        = (k ^ 2) ^ 2 * (((k⁻¹) ^ 2 + 1) * (α ^ 2 * (k⁻¹) ^ 2 + 1)) by field_simp_ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk2.le]
  rw [hroot, ← hS]
  have h1 : (1 : ℝ) + k ^ 2 ≠ 0 := by positivity
  have h2 : (k⁻¹) ^ 2 + 1 ≠ 0 := by positivity
  field_simp_ring

/-- The frozen limit after Eq. (14.2.8) and Eq. (14.2.9): as `k → ∞`, `λ → 1` (propagation at the
frozen sound speed), `kδ → (α − 1)/2`, and `δ → 0`. -/
theorem dispersion_frozen_limit {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (phaseCoeff α) atTop (𝓝 1) ∧
      Tendsto (fun k => k * dampingCoeff α k) atTop (𝓝 ((α - 1) / 2)) ∧
      Tendsto (dampingCoeff α) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hu : Tendsto (fun k : ℝ => (k⁻¹) ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using h.pow 2
  have hnum : Continuous fun u : ℝ => α * u + 1 + Real.sqrt ((u + 1) * (α ^ 2 * u + 1)) := by
    fun_prop
  have hden : Continuous fun u : ℝ => 2 * (u + 1) := by fun_prop
  have hcont : ContinuousAt (fun u : ℝ => Real.sqrt ((α * u + 1
      + Real.sqrt ((u + 1) * (α ^ 2 * u + 1))) / (2 * (u + 1)))) 0 :=
    (hnum.continuousAt.div hden.continuousAt (by norm_num)).sqrt
  have hg : Tendsto (fun u : ℝ => Real.sqrt ((α * u + 1
      + Real.sqrt ((u + 1) * (α ^ 2 * u + 1))) / (2 * (u + 1)))) (𝓝 0) (𝓝 1) := by
    have h : Tendsto (fun u : ℝ => Real.sqrt ((α * u + 1
        + Real.sqrt ((u + 1) * (α ^ 2 * u + 1))) / (2 * (u + 1)))) (𝓝 0)
        (𝓝 (Real.sqrt ((α * 0 + 1 + Real.sqrt ((0 + 1) * (α ^ 2 * 0 + 1))) / (2 * (0 + 1))))) :=
      hcont.tendsto
    have hval : Real.sqrt ((α * 0 + 1 + Real.sqrt ((0 + 1) * (α ^ 2 * 0 + 1))) / (2 * (0 + 1)))
        = (1 : ℝ) := by norm_num
    rwa [hval] at h
  have hl : Tendsto (phaseCoeff α) atTop (𝓝 1) := by
    refine (hg.comp hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    simp only [Function.comp_apply, phaseCoeff_eq_inv hk.ne']
  have hkd : Tendsto (fun k => k * dampingCoeff α k) atTop (𝓝 ((α - 1) / 2)) := by
    have hden2 : Tendsto (fun k : ℝ => 2 * ((k⁻¹) ^ 2 + 1) * phaseCoeff α k) atTop
        (𝓝 (2 * (0 + 1) * 1)) := ((hu.add_const 1).const_mul 2).mul hl
    have h := (hden2.inv₀ (by norm_num)).const_mul (α - 1)
    rw [show (α - 1) * (2 * (0 + 1) * 1 : ℝ)⁻¹ = (α - 1) / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    obtain ⟨-, h2⟩ := dispersion_solution hα hk.le
    have hl0 : phaseCoeff α k ≠ 0 := (phaseCoeff_pos hα0 k).ne'
    have hk0 : k ≠ 0 := hk.ne'
    have hk1 : (1 : ℝ) + k ^ 2 ≠ 0 := by positivity
    have hk2 : (k⁻¹) ^ 2 + 1 ≠ 0 := by positivity
    have hδ : dampingCoeff α k = k * (α - 1) / (1 + k ^ 2) / (2 * phaseCoeff α k) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hl0)]
      linear_combination h2
    rw [hδ]
    field_simp_ring
  refine ⟨hl, hkd, ?_⟩
  have h := hkd.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [mul_comm k, mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]

/-- Eq. (14.2.9): the damping constant `ωδ/a_{f,o}` stays finite at high frequency,
`ωδ/a_{f,o} → (a_{f,o}²/a_{e,o}² − 1)/(2a_{f,o}τ̃ₒ)` as `ω → ∞` (here `k = ωτ̃ₒ`,
`α = a_{f,o}²/a_{e,o}²`). -/
theorem high_frequency_damping {α τ af : ℝ} (hα : 1 ≤ α) (hτ : 0 < τ) (haf : 0 < af) :
    Tendsto (fun ω => ω * dampingCoeff α (ω * τ) / af) atTop (𝓝 ((α - 1) / (2 * af * τ))) := by
  have hτ0 := hτ.ne'
  have haf0 := haf.ne'
  have hk : Tendsto (fun ω : ℝ => ω * τ) atTop atTop := tendsto_id.atTop_mul_const hτ
  have h1 : Tendsto (fun ω : ℝ => ω * τ * dampingCoeff α (ω * τ)) atTop (𝓝 ((α - 1) / 2)) :=
    (dispersion_frozen_limit hα).2.1.comp hk
  have h2 := h1.div_const (τ * af)
  rw [show (α - 1) / 2 / (τ * af) = (α - 1) / (2 * af * τ) by field_simp_ring] at h2
  refine h2.congr fun ω => ?_
  field_simp_ring

/-- Eq. (14.2.12): the Mach cone swept by a disturbance moving at `U > a`:
`at/√((Ut)² − (at)²) = 1/√(M² − 1)` with `M = U/a`. -/
theorem mach_cone_half_angle {a U t : ℝ} (ha : 0 < a) (ht : 0 < t) (hU : a < U) :
    a * t / Real.sqrt ((U * t) ^ 2 - (a * t) ^ 2) = 1 / Real.sqrt ((U / a) ^ 2 - 1) := by
  have ha0 := ha.ne'
  have ht0 := ht.ne'
  have hM : 0 < (U / a) ^ 2 - 1 := by
    have : 1 < U / a := by rw [lt_div_iff₀ ha]; linarith
    nlinarith
  have e : (U * t) ^ 2 - (a * t) ^ 2 = (a * t) ^ 2 * ((U / a) ^ 2 - 1) := by field_simp_ring
  have hs0 : Real.sqrt ((U / a) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  linear_combination (Real.sqrt ((U / a) ^ 2 - 1))⁻¹ * (t * t⁻¹) * mul_inv_cancel₀ ha0
    + (Real.sqrt ((U / a) ^ 2 - 1))⁻¹ * mul_inv_cancel₀ ht0

/-- Eqs. (14.2.12)–(14.2.13): the Mach angle `μ = tan⁻¹(1/√(M² − 1))` satisfies `sin μ = 1/M`. -/
theorem sin_mach_angle {M : ℝ} (hM : 1 < M) :
    Real.sin (Real.arctan (1 / Real.sqrt (M ^ 2 - 1))) = 1 / M := by
  have h1 : 0 < M ^ 2 - 1 := by nlinarith
  have hs : 0 < Real.sqrt (M ^ 2 - 1) := Real.sqrt_pos.mpr h1
  have hs2 : Real.sqrt (M ^ 2 - 1) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt h1.le
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (M ^ 2 - 1) := ⟨_, rfl⟩
  rw [← hsdef] at hs hs2 ⊢
  have hs0 := hs.ne'
  have hM0 : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
  rw [Real.sin_arctan]
  have e : 1 + (1 / s) ^ 2 = (M / s) ^ 2 := by
    linear_combination (norm := field_simp_ring) (1 / s ^ 2) * hs2
  rw [e, Real.sqrt_sq (div_nonneg (by linarith) hs.le)]
  field_simp_ring

/-- After Eq. (14.2.13): since `a_{f,∞} > a_{e,∞}`, the frozen Mach angle exceeds the equilibrium
one. -/
theorem frozen_mach_angle_gt {ae af U : ℝ} (hae : 0 < ae) (haf : ae < af) (hU : af < U) :
    Real.arctan (1 / Real.sqrt ((U / ae) ^ 2 - 1))
      < Real.arctan (1 / Real.sqrt ((U / af) ^ 2 - 1)) := by
  apply Real.arctan_lt_arctan
  have hafp : 0 < af := by linarith
  have hUp : 0 < U := by linarith
  have h1 : 1 < U / af := by rw [lt_div_iff₀ hafp]; linarith
  have h2 : U / af < U / ae := by
    rw [div_lt_div_iff₀ hafp hae]
    nlinarith
  have h3 : 0 < (U / af) ^ 2 - 1 := by nlinarith
  have h4 : (U / af) ^ 2 - 1 < (U / ae) ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr h2) (by linarith : (0 : ℝ) < U / ae + U / af)]
  apply one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr h3)
  exact Real.sqrt_lt_sqrt h3.le h4

/-! ### Section 14.3: steady, quasi-one-dimensional flows -/

/-- Eq. (14.3.6) (multiplied out): from `dρ/ρ + du/u + dA/A = 0` (14.3.2), `ρu du + dp = 0`
(14.3.3) and `dp = (dp/dρ) dρ`, `(du/u)(u²/(dp/dρ) − 1) = dA/A`. -/
theorem area_velocity' {ρ u A dρ du dA dp c2 : ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0)
    (hc : c2 ≠ 0) (h2 : dρ / ρ + du / u + dA / A = 0) (h3 : ρ * u * du + dp = 0)
    (hs : dp = c2 * dρ) :
    du / u * (u ^ 2 / c2 - 1) = dA / A := by
  linear_combination (norm := field_simp_ring) -h2 + (1 / (ρ * c2)) * h3 - (1 / (ρ * c2)) * hs

/-- Eqs. (14.3.6)–(14.3.7): `du/u = (dA/A)/(u²/(dp/dρ) − 1)`; for frozen or equilibrium (isentropic)
flow `dp/dρ = a²` and this is `du/u = (dA/A)/(M² − 1)`. -/
theorem area_velocity {ρ u A dρ du dA dp c2 : ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0)
    (hc : c2 ≠ 0) (hM : u ^ 2 / c2 - 1 ≠ 0) (h2 : dρ / ρ + du / u + dA / A = 0)
    (h3 : ρ * u * du + dp = 0) (hs : dp = c2 * dρ) :
    du / u = (dA / A) / (u ^ 2 / c2 - 1) := by
  rw [eq_div_iff hM]
  exact area_velocity' hρ hu hA hc h2 h3 hs

/-- After Eq. (14.3.7): at a throat (`dA = 0`) of a continuously accelerating flow (`du ≠ 0`),
`u² = dp/dρ`, that is, `M = 1`. -/
theorem throat_sonic {ρ u A dρ du dA dp c2 : ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0)
    (hc : c2 ≠ 0) (hdu : du ≠ 0) (hdA : dA = 0) (h2 : dρ / ρ + du / u + dA / A = 0)
    (h3 : ρ * u * du + dp = 0) (hs : dp = c2 * dρ) :
    u ^ 2 = c2 := by
  have h := area_velocity' hρ hu hA hc h2 h3 hs
  rw [hdA, zero_div] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd ((div_eq_zero_iff.mp h1).resolve_right hu) hdu
  · rw [sub_eq_zero, div_eq_one_iff_eq hc] at h1
    exact h1

/-- Eq. (14.3.8) (multiplied out): eliminating `dρ`, `dp` and `dh` from (14.1.13) with
(14.3.2)–(14.3.4) and the frozen sound speed `a_f²(h_p − 1/ρ) = −h_ρ` gives
`(du/u)(M_f² − 1) = dA/A − (ρh_ρ)⁻¹ ∑ h_{Yᵢ} dYᵢ`. -/
theorem area_velocity_nonequilibrium {ι : Type*} (s : Finset ι) {ρ u A dρ du dA dp dh af2 Hp Hρ : ℝ}
    {HY dY : ι → ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0) (haf : af2 ≠ 0) (hHρ : Hρ ≠ 0)
    (h2 : dρ / ρ + du / u + dA / A = 0) (h3 : ρ * u * du + dp = 0) (h4 : u * du + dh = 0)
    (h13 : dh = Hp * dp + Hρ * dρ + ∑ i ∈ s, HY i * dY i)
    (hf : af2 * (Hp - 1 / ρ) = -Hρ) :
    du / u * (u ^ 2 / af2 - 1) = dA / A - (ρ * Hρ)⁻¹ * ∑ i ∈ s, HY i * dY i := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ s, HY i * dY i := ⟨_, rfl⟩
  rw [← hS] at h13 ⊢
  linear_combination (norm := field_simp_ring) -h2 - (Hp / (ρ * Hρ)) * h3 + (1 / (ρ * Hρ)) * h4
    - (1 / (ρ * Hρ)) * h13 + (u * du / (af2 * Hρ)) * hf

/-- The memory integral of the linearized nozzle flow, Eq. (14.3.13), written as
`I(x) = e^{−βx/L} ∫₀ˣ A′(η) e^{βη/L} dη / L` with `β = (M_{e,o}² − 1)/(M_{f,o}² − 1)` and relaxation
length `L = τ̃ₒuₒ`. -/
noncomputable def nozzleMemory (a : ℝ → ℝ) (β L x : ℝ) : ℝ :=
  Real.exp (-(β * x / L)) * (∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)) / L

/-- The memory integral is `I(x) = (1/L) ∫₀ˣ A′(η) exp(−β(x − η)/L) dη`, Eq. (14.3.13). -/
theorem nozzleMemory_eq (a : ℝ → ℝ) (β L x : ℝ) :
    nozzleMemory a β L x = (∫ η in (0 : ℝ)..x, a η * Real.exp (-(β * (x - η) / L))) / L := by
  unfold nozzleMemory
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun η _ => ?_
  have h : Real.exp (-(β * x / L)) * Real.exp (β * η / L) = Real.exp (-(β * (x - η) / L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show Real.exp (-(β * x / L)) * (a η * Real.exp (β * η / L))
    = a η * Real.exp (-(β * (x - η) / L))
  linear_combination a η * h

theorem nozzleMemory_zero (a : ℝ → ℝ) (β L : ℝ) : nozzleMemory a β L 0 = 0 := by
  simp [nozzleMemory]

/-- `dI/dx = A′(x)/L − (β/L) I(x)`. -/
theorem nozzleMemory_hasDerivAt {a : ℝ → ℝ} (ha : Continuous a) (β L x : ℝ) :
    HasDerivAt (fun x => nozzleMemory a β L x) (a x / L - β / L * nozzleMemory a β L x) x := by
  have hc : Continuous fun η => a η * Real.exp (β * η / L) := by fun_prop
  have hF : HasDerivAt (fun x => ∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L))
      (a x * Real.exp (β * x / L)) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hE : HasDerivAt (fun x => Real.exp (-(β * x / L)))
      (Real.exp (-(β * x / L)) * -(β * 1 / L)) x :=
    (((hasDerivAt_id' x).const_mul β).div_const L).neg.exp
  have he : Real.exp (-(β * x / L)) * Real.exp (β * x / L) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  show HasDerivAt
    (fun x => Real.exp (-(β * x / L)) * (∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)) / L)
    (a x / L - β / L
      * (Real.exp (-(β * x / L)) * (∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)) / L)) x
  refine ((hE.mul hF).div_const L).congr_deriv ?_
  linear_combination (a x / L) * he

/-- Eqs. (14.3.11)–(14.3.13): `u′(x) = uₒ/((M_{f,o}² − 1)Aₒ) [A′(x) − (β − 1) I(x)]` solves the
once-integrated linearized nozzle equation
`τ̃ₒuₒ[(M_{f,o}² − 1)du′/dx − (uₒ/Aₒ)dA′/dx] + [(M_{e,o}² − 1)u′ − (uₒ/Aₒ)A′] = 0`. -/
theorem linearized_nozzle_solution {a a' : ℝ → ℝ} {uo Ao Mf2 Me2 L : ℝ} (ha : Continuous a)
    (ha' : ∀ x, HasDerivAt a (a' x) x) (hMf : Mf2 - 1 ≠ 0) (hAo : Ao ≠ 0) (hL : L ≠ 0) (x : ℝ) :
    ∃ du, HasDerivAt (fun x => uo / ((Mf2 - 1) * Ao) * (a x - ((Me2 - 1) / (Mf2 - 1) - 1)
        * nozzleMemory a ((Me2 - 1) / (Mf2 - 1)) L x)) du x ∧
      L * ((Mf2 - 1) * du - uo * a' x / Ao) + ((Me2 - 1) * (uo / ((Mf2 - 1) * Ao)
        * (a x - ((Me2 - 1) / (Mf2 - 1) - 1) * nozzleMemory a ((Me2 - 1) / (Mf2 - 1)) L x))
        - uo * a x / Ao) = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = (Me2 - 1) / (Mf2 - 1) := ⟨_, rfl⟩
  rw [← hβ]
  have hI := nozzleMemory_hasDerivAt ha β L x
  refine ⟨_, ((ha' x).sub (hI.const_mul (β - 1))).const_mul (uo / ((Mf2 - 1) * Ao)), ?_⟩
  have hMe : Me2 - 1 = β * (Mf2 - 1) := by
    rw [hβ]
    field_simp_ring
  rw [hMe]
  field_simp_ring

/-- `|η| ≤ |x|` for `η` between `0` and `x`. -/
theorem abs_le_of_mem_uIcc_zero {η x : ℝ} (h : η ∈ uIcc 0 x) : |η| ≤ |x| := by
  rcases Set.mem_uIcc.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

/-- Eq. (14.3.14): in the frozen limit `τ̃ₒ → ∞` (relaxation length `L → ∞`) the memory integral
vanishes, `I(x) → 0`, so `u′(x) = uₒA′(x)/((M_{f,o}² − 1)Aₒ)` depends only on the local area. -/
theorem nozzleMemory_frozen_limit {a : ℝ → ℝ} (ha : Continuous a) (β x : ℝ) :
    Tendsto (fun L => nozzleMemory a β L x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_uIcc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (|β| * |x|) := ⟨_, rfl⟩
  have hbound : ∀ L : ℝ, L ≥ 1 → ‖nozzleMemory a β L x‖ ≤ B * (C * B * |x - 0|) / L := by
    intro L hL
    have hL0 : 0 < L := by linarith
    have h1 : Real.exp (-(β * x / L)) ≤ B := by
      rw [hB]
      apply Real.exp_le_exp.mpr
      have h2 : |β * x / L| ≤ |β| * |x| := by
        rw [abs_div, abs_mul, abs_of_pos hL0]
        exact div_le_self (by positivity) hL
      linarith [neg_le_abs (β * x / L)]
    have h3 : ‖∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)‖ ≤ C * B * |x - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro η hη
      have hη' : η ∈ uIcc (0 : ℝ) x := Set.uIoc_subset_uIcc hη
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h4 : Real.exp (β * η / L) ≤ B := by
        rw [hB]
        apply Real.exp_le_exp.mpr
        have h5 : |β * η / L| ≤ |β| * |x| := by
          rw [abs_div, abs_mul, abs_of_pos hL0]
          calc |β| * |η| / L ≤ |β| * |η| := div_le_self (by positivity) hL
            _ ≤ |β| * |x| :=
              mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hη') (abs_nonneg β)
        linarith [le_abs_self (β * η / L)]
      exact mul_le_mul (hC η hη') h4 (Real.exp_pos _).le ((norm_nonneg _).trans (hC η hη'))
    have key : ‖nozzleMemory a β L x‖
        = Real.exp (-(β * x / L)) * ‖∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)‖ / L := by
      rw [nozzleMemory, norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg hL0.le]
    rw [key]
    have hB0 : 0 ≤ B := by rw [hB]; exact (Real.exp_pos _).le
    have h6 : Real.exp (-(β * x / L)) * ‖∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)‖
        ≤ B * (C * B * |x - 0|) :=
      mul_le_mul h1 h3 (norm_nonneg _) hB0
    calc Real.exp (-(β * x / L)) * ‖∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)‖ / L
        = (Real.exp (-(β * x / L)) * ‖∫ η in (0 : ℝ)..x, a η * Real.exp (β * η / L)‖) * L⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ (B * (C * B * |x - 0|)) * L⁻¹ := mul_le_mul_of_nonneg_right h6 (inv_nonneg.mpr hL0.le)
      _ = B * (C * B * |x - 0|) / L := (div_eq_mul_inv _ _).symm
  have hlim : Tendsto (fun L : ℝ => B * (C * B * |x - 0|) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbound⟩) hlim

/-- Integration by parts in the memory integral:
`I(x) = A′(x)/β − A′(0)e^{−βx/L}/β − (e^{−βx/L}/β) ∫₀ˣ (dA′/dη) e^{βη/L} dη`. -/
theorem nozzleMemory_ibp {a a' : ℝ → ℝ} {β L : ℝ} (hβ : β ≠ 0) (hL : L ≠ 0)
    (ha : ∀ x, HasDerivAt a (a' x) x) (ha' : Continuous a') (x : ℝ) :
    nozzleMemory a β L x = a x / β - a 0 * Real.exp (-(β * x / L)) / β
      - Real.exp (-(β * x / L)) * (∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L)) / β := by
  have hv : ∀ η, HasDerivAt (fun η => L / β * Real.exp (β * η / L)) (Real.exp (β * η / L)) η := by
    intro η
    refine ((((hasDerivAt_id' η).const_mul β).div_const L).exp.const_mul (L / β)).congr_deriv ?_
    field_simp_ring
  have hexp : Continuous fun η => Real.exp (β * η / L) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := x)
    (fun η _ => ha η) (fun η _ => hv η) (ha'.intervalIntegrable 0 x) (hexp.intervalIntegrable 0 x)
  have hJ : ∫ η in (0 : ℝ)..x, a' η * (L / β * Real.exp (β * η / L))
      = L / β * ∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ => ?_
    show a' η * (L / β * Real.exp (β * η / L)) = L / β * (a' η * Real.exp (β * η / L))
    ring
  have he0 : Real.exp (β * 0 / L) = 1 := by simp
  rw [hJ, he0] at hibp
  have he1 : Real.exp (-(β * x / L)) * Real.exp (β * x / L) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [nozzleMemory, hibp]
  linear_combination (norm := field_simp_ring) (a x / β) * he1

/-- Eq. (14.3.15): in the equilibrium limit `τ̃ₒ → 0` (relaxation length `L → 0⁺`), for `x > 0`
and a continuously differentiable area perturbation, `I(x) → A′(x)/β`, so that
`u′(x) = uₒA′(x)/((M_{e,o}² − 1)Aₒ)`. The error is bounded by `M L/β²` with `M = max |dA′/dx|`. -/
theorem nozzleMemory_equilibrium_limit {a a' : ℝ → ℝ} {β x : ℝ} (hβ : 0 < β) (hx : 0 < x)
    (ha : ∀ x, HasDerivAt a (a' x) x) (ha' : Continuous a') :
    Tendsto (fun L => nozzleMemory a β L x) (𝓝[>] 0) (𝓝 (a x / β)) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_uIcc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn ha'.continuousOn
  have hβ0 := hβ.ne'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hE : Tendsto (fun L : ℝ => Real.exp (-(β * x / L))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => β * x * L⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hβ hx)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun L => ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
  have hbound : ∀ᶠ L in 𝓝[>] (0 : ℝ), ‖Real.exp (-(β * x / L))
      * (∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L)) / β‖ ≤ M * L / β ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    have hL0 : (0 : ℝ) < L := hL
    have hexp : Continuous fun η => Real.exp (β * η / L) := by fun_prop
    have hint : ∫ η in (0 : ℝ)..x, M * Real.exp (β * η / L)
        = M * (L / β) * (Real.exp (β * x / L) - 1) := by
      have hF : ∀ η ∈ uIcc (0 : ℝ) x, HasDerivAt (fun η => M * (L / β) * Real.exp (β * η / L))
          (M * Real.exp (β * η / L)) η := by
        intro η _
        refine ((((hasDerivAt_id' η).const_mul β).div_const L).exp.const_mul
          (M * (L / β))).congr_deriv ?_
        field_simp_ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.mul hexp).intervalIntegrable 0 x)]
      simp only [mul_zero, zero_div, Real.exp_zero]
      ring
    have hJ : |∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L)|
        ≤ M * (L / β) * (Real.exp (β * x / L) - 1) := by
      rw [← hint]
      refine (intervalIntegral.abs_integral_le_integral_abs hx.le).trans ?_
      apply intervalIntegral.integral_mono_on hx.le
      · exact ((ha'.mul hexp).abs).intervalIntegrable 0 x
      · exact (continuous_const.mul hexp).intervalIntegrable 0 x
      · intro η hη
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := hM η (Set.Icc_subset_uIcc hη)
        rw [Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hEpos := Real.exp_pos (-(β * x / L))
    have hprod : Real.exp (-(β * x / L)) * Real.exp (β * x / L) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [norm_div, norm_mul, Real.norm_of_nonneg hEpos.le, Real.norm_of_nonneg hβ.le,
      Real.norm_eq_abs, div_le_iff₀ hβ]
    have hML : 0 ≤ M * (L / β) := by positivity
    calc Real.exp (-(β * x / L)) * |∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L)|
        ≤ Real.exp (-(β * x / L)) * (M * (L / β) * (Real.exp (β * x / L) - 1)) :=
          mul_le_mul_of_nonneg_left hJ hEpos.le
      _ = M * (L / β) * (1 - Real.exp (-(β * x / L))) := by
          linear_combination (M * (L / β)) * hprod
      _ ≤ M * (L / β) := by nlinarith
      _ = M * L / β ^ 2 * β := by field_simp_ring
  have hlim : Tendsto (fun L : ℝ => M * L / β ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun L : ℝ => M * L / β ^ 2) (𝓝 0) (𝓝 (M * 0 / β ^ 2)) :=
      ((continuous_const.mul continuous_id).div_const (β ^ 2)).tendsto 0
    rw [mul_zero, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hR := squeeze_zero_norm' hbound hlim
  have hmain : Tendsto (fun L => a x / β - a 0 * Real.exp (-(β * x / L)) / β
      - Real.exp (-(β * x / L)) * (∫ η in (0 : ℝ)..x, a' η * Real.exp (β * η / L)) / β)
      (𝓝[>] 0) (𝓝 (a x / β - a 0 * 0 / β - 0)) :=
    (tendsto_const_nhds.sub ((hE.const_mul (a 0)).div_const β)).sub hR
  rw [show a x / β - a 0 * 0 / β - 0 = a x / β by ring] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hL0 : (0 : ℝ) < L := hL
  rw [nozzleMemory_ibp hβ0 hL0.ne' ha ha' x]

/-! ### Section 14.4: method of characteristics -/

/-- Eq. (14.4.20): with the coefficients (14.4.19), the determinant (14.4.10) is
`(ρa)⁻¹[(ζ − u)² − a²]`. -/
theorem unsteady_characteristic_det {ζ u a ρ : ℝ} (hρ : ρ ≠ 0) (ha : a ≠ 0) :
    (ζ - u) * (ζ / (ρ * a) - u / (ρ * a)) - (-a) * (-(1 / ρ))
      = (ρ * a)⁻¹ * ((ζ - u) ^ 2 - a ^ 2) := by
  field_simp_ring

/-- Eq. (14.4.21): the characteristic directions are `ζ± = dx/dt = u ± a`. -/
theorem unsteady_characteristics {ζ u a ρ : ℝ} (hρ : ρ ≠ 0) (ha : a ≠ 0) :
    (ρ * a)⁻¹ * ((ζ - u) ^ 2 - a ^ 2) = 0 ↔ ζ = u + a ∨ ζ = u - a := by
  rw [mul_eq_zero, or_iff_right (inv_ne_zero (mul_ne_zero hρ ha))]
  constructor
  · intro h
    have h2 : (ζ - (u + a)) * (ζ - (u - a)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- Eqs. (14.4.22)–(14.4.23): the compatibility relations `du ± dp/(ρa) = 0` on `ζ± = u ± a`. -/
theorem unsteady_compatibility {ζ u a ρ du dp : ℝ} (hρ : ρ ≠ 0) (ha : a ≠ 0)
    (hdet : (ζ - u) * (1 / (ρ * a) * dp) - (-a) * du = 0) :
    (ζ = u + a → du + dp / (ρ * a) = 0) ∧ (ζ = u - a → du - dp / (ρ * a) = 0) := by
  constructor
  · intro h
    rw [h] at hdet
    linear_combination (norm := field_simp_ring) (1 / a) * hdet
  · intro h
    rw [h] at hdet
    linear_combination (norm := field_simp_ring) (1 / a) * hdet

/-- Eq. (14.4.24): for an isentropic perfect gas, `p = Kρ^γ` and `a = √(γK) ρ^{(γ−1)/2}`. Then
`a² = γp/ρ`, `dp/dρ = a²`, and `d/dρ (2a/(γ − 1)) = a/ρ`, so that along `ζ±`,
`du ± dp/(ρa) = du ± (a/ρ) dρ = d(u ± 2a/(γ − 1))`: the Riemann invariants `J± = 2a/(γ − 1) ± u`
are constant on the characteristics. -/
theorem riemann_invariant {K γ ρ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hρ : 0 < ρ) :
    (Real.sqrt (γ * K) * ρ ^ ((γ - 1) / 2)) ^ 2 = γ * (K * ρ ^ γ) / ρ ∧
      HasDerivAt (fun ρ => K * ρ ^ γ) ((Real.sqrt (γ * K) * ρ ^ ((γ - 1) / 2)) ^ 2) ρ ∧
      HasDerivAt (fun ρ => 2 * (Real.sqrt (γ * K) * ρ ^ ((γ - 1) / 2)) / (γ - 1))
        (Real.sqrt (γ * K) * ρ ^ ((γ - 1) / 2) / ρ) ρ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hρ0 := hρ.ne'
  have hsq : (Real.sqrt (γ * K) * ρ ^ ((γ - 1) / 2)) ^ 2 = γ * K * ρ ^ (γ - 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (ρ ^ ((γ - 1) / 2)) 2,
      ← Real.rpow_mul hρ.le, show (γ - 1) / 2 * ((2 : ℕ) : ℝ) = γ - 1 by push_cast; ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, Real.rpow_sub_one hρ0]
    field_simp_ring
  · rw [hsq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hρ0)).const_mul K).congr_deriv (by ring)
  · refine ((((Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hρ0)).const_mul
      (Real.sqrt (γ * K))).const_mul 2).div_const (γ - 1)).congr_deriv ?_
    rw [Real.rpow_sub_one hρ0]
    field_simp_ring

/-- Eq. (14.4.34): in streamline coordinates, `∂/∂x = cos θ ∂/∂s − sin θ ∂/∂n` and
`∂/∂y = sin θ ∂/∂s + cos θ ∂/∂n` (14.4.33), so `v·∇ = u∂/∂x + v∂/∂y = q ∂/∂s` with
`u = q cos θ`, `v = q sin θ` (14.4.32). -/
theorem streamline_convection (q θ fs fn : ℝ) :
    q * Real.cos θ * (Real.cos θ * fs - Real.sin θ * fn)
      + q * Real.sin θ * (Real.sin θ * fs + Real.cos θ * fn) = q * fs := by
  linear_combination (q * fs) * Real.sin_sq_add_cos_sq θ

/-- Eqs. (14.4.38)–(14.4.41): combining the transformed momentum equations gives
`ρq ∂q/∂s + ∂p/∂s = 0` and `ρq² ∂θ/∂s + ∂p/∂n = 0`. -/
theorem streamline_momentum {ρ q θ qs θs ps pn : ℝ}
    (h38 : ρ * q * Real.cos θ * qs - ρ * q ^ 2 * Real.sin θ * θs
      = -(Real.cos θ * ps) + Real.sin θ * pn)
    (h39 : ρ * q * Real.sin θ * qs + ρ * q ^ 2 * Real.cos θ * θs
      = -(Real.sin θ * ps) - Real.cos θ * pn) :
    ρ * q * qs + ps = 0 ∧ ρ * q ^ 2 * θs + pn = 0 := by
  constructor
  · linear_combination Real.cos θ * h38 + Real.sin θ * h39
      - (ρ * q * qs + ps) * Real.sin_sq_add_cos_sq θ
  · linear_combination -(Real.sin θ * h38 - Real.cos θ * h39)
      - (ρ * q ^ 2 * θs + pn) * Real.sin_sq_add_cos_sq θ

/-- Eq. (14.4.43): differentiating `h(p, ρ, Yᵢ)` along the streamline (14.4.42) and eliminating
`∂h/∂s`, `∂ρ/∂s`, `∂Yᵢ/∂s` and `∂q/∂s` with (14.4.35)–(14.4.37) and (14.4.40) gives
`(q²/a_f² − 1)∂p/∂s + ρq² ∂θ/∂n − q ∑ αᵢ(wᵢ/ρ) = 0`, with `αᵢ = h_{Yᵢ}/h_ρ` and
`a_f²(h_p − 1/ρ) = −h_ρ`. -/
theorem streamline_pressure {ι : Type*} (s : Finset ι) {ρ q a2 Hp Hρ hs ps ρs qs θn : ℝ}
    {HY Ys w : ι → ℝ} (hρ : ρ ≠ 0) (hq : q ≠ 0) (ha2 : a2 ≠ 0) (hHρ : Hρ ≠ 0)
    (hf : a2 * (Hp - 1 / ρ) = -Hρ)
    (h42 : hs = Hp * ps + Hρ * ρs + ∑ i ∈ s, HY i * Ys i)
    (h35 : hs + q * qs = 0) (h37 : ρs / ρ + qs / q + θn = 0)
    (h36 : ∀ i ∈ s, q * Ys i = w i / ρ) (h40 : ρ * q * qs + ps = 0) :
    (q ^ 2 / a2 - 1) * ps + ρ * q ^ 2 * θn - q * ∑ i ∈ s, HY i / Hρ * (w i / ρ) = 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ s, HY i * Ys i := ⟨_, rfl⟩
  rw [← hS] at h42
  have hsum : ∑ i ∈ s, HY i / Hρ * (w i / ρ) = q / Hρ * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← h36 i hi]
    ring
  rw [hsum]
  have eq1 : q * qs = -(ps / ρ) := by
    have h : ps = -(ρ * q * qs) := by linear_combination h40
    rw [h]
    field_simp_ring
  have eq2 : Hρ * ρs = -(Hp * ps) - S + ps / ρ := by linear_combination -h42 + h35 - eq1
  have hp' : Hp = 1 / ρ - Hρ / a2 := by
    have h : Hp - 1 / ρ = -Hρ / a2 := by
      rw [eq_div_iff ha2]
      linear_combination hf
    linear_combination h
  have e1 : ρs = ps / a2 - S / Hρ := by
    have h : ρs = (-(Hp * ps) - S + ps / ρ) / Hρ := by
      rw [eq_div_iff hHρ]
      linear_combination eq2
    rw [h, hp']
    field_simp_ring
  have e2 : qs = -(ps / (ρ * q)) := by
    linear_combination (norm := field_simp_ring) (1 / (ρ * q)) * h40
  have e3 : θn = -(ρs / ρ) - qs / q := by linear_combination h37
  rw [e3, e2, e1]
  field_simp_ring

/-- Eqs. (14.4.45)–(14.4.46): with the coefficients (14.4.44), the determinant (14.4.10) is
`ρq²[1 − (M_f² − 1)ζ²]`, so the characteristics are `ζ± = dn/ds = ±(M_f² − 1)^{−1/2}`. -/
theorem steady_characteristic_det (ζ ρ q Mf2 : ℝ) :
    (-1) * (-(ρ * q ^ 2)) - (Mf2 - 1) * ζ * (ρ * q ^ 2 * ζ) = ρ * q ^ 2 * (1 - (Mf2 - 1) * ζ ^ 2) := by
  ring

theorem steady_characteristics {ζ ρ q Mf2 : ℝ} (hρq : ρ * q ^ 2 ≠ 0) (hM : 1 < Mf2) :
    ρ * q ^ 2 * (1 - (Mf2 - 1) * ζ ^ 2) = 0 ↔
      ζ = 1 / Real.sqrt (Mf2 - 1) ∨ ζ = -(1 / Real.sqrt (Mf2 - 1)) := by
  have hpos : 0 < Mf2 - 1 := by linarith
  have hpos0 := hpos.ne'
  have hs : 0 < Real.sqrt (Mf2 - 1) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (Mf2 - 1) ^ 2 = Mf2 - 1 := Real.sq_sqrt hpos.le
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (Mf2 - 1) := ⟨_, rfl⟩
  rw [← hsdef] at hs hs2 ⊢
  have hs0 := hs.ne'
  rw [mul_eq_zero, or_iff_right hρq]
  constructor
  · intro h
    have h2 : (ζ - 1 / s) * (ζ + 1 / s) = 0 := by
      linear_combination (norm := field_simp_ring) (-(1 / (Mf2 - 1))) * h
        + (1 / (s ^ 2 * (Mf2 - 1))) * hs2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h) <;> rw [h] <;>
      linear_combination (norm := field_simp_ring) (1 / s ^ 2) * hs2

/-- Eqs. (14.4.47)–(14.4.48): the compatibility relations of steady two-dimensional reacting flow,
`(M_f² − 1)^{1/2} dp ± ρq² dθ − q(M_f² − 1)^{−1/2} ∑ αᵢ(wᵢ/ρ) ds = 0` on `ζ±`
(here `Q = ∑ αᵢ wᵢ/ρ`). The source term enters with a minus sign; see the corrigendum in the README. -/
theorem steady_compatibility {ζ ρ q Mf2 dp dθ ds Q : ℝ} (hM : 1 < Mf2)
    (hdet : (-1) * ((Mf2 - 1) * dp - q * Q * ds) - (Mf2 - 1) * ζ * (ρ * q ^ 2 * dθ) = 0) :
    (ζ = 1 / Real.sqrt (Mf2 - 1) →
        Real.sqrt (Mf2 - 1) * dp + ρ * q ^ 2 * dθ - q / Real.sqrt (Mf2 - 1) * Q * ds = 0) ∧
      (ζ = -(1 / Real.sqrt (Mf2 - 1)) →
        Real.sqrt (Mf2 - 1) * dp - ρ * q ^ 2 * dθ - q / Real.sqrt (Mf2 - 1) * Q * ds = 0) := by
  have hpos : 0 < Mf2 - 1 := by linarith
  have hs : 0 < Real.sqrt (Mf2 - 1) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (Mf2 - 1) ^ 2 = Mf2 - 1 := Real.sq_sqrt hpos.le
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (Mf2 - 1) := ⟨_, rfl⟩
  rw [← hsdef] at hs hs2 ⊢
  have hs0 := hs.ne'
  constructor
  · intro h
    rw [h] at hdet
    linear_combination (norm := field_simp_ring) (-(1 / s)) * hdet
      + (dp / s + ρ * q ^ 2 * dθ / s ^ 2) * hs2
  · intro h
    rw [h] at hdet
    linear_combination (norm := field_simp_ring) (-(1 / s)) * hdet
      + (dp / s - ρ * q ^ 2 * dθ / s ^ 2) * hs2

/-! ### Section 14.5: steady one-dimensional detonations -/

/-- The upper Chapman–Jouguet root of Eq. (7.1.19), `s = √(1 + 2γ/((γ² − 1)q̂))`, written with
`q̂⁻¹` so that it is defined for every `q̂`. -/
noncomputable def cjRoot (γ q : ℝ) : ℝ := Real.sqrt (1 + 2 * γ / (γ ^ 2 - 1) * q⁻¹)

/-- The upper CJ Mach number squared, `M_{u,CJ}² = 1 + (γ² − 1)q̂/γ · (1 + s)` (Eq. (7.1.19)). -/
noncomputable def cjMach2 (γ q : ℝ) : ℝ := 1 + (γ ^ 2 - 1) * q / γ * (1 + cjRoot γ q)

theorem cjRoot_sq {γ q : ℝ} (hγ : 1 < γ) (hq : 0 < q) :
    cjRoot γ q ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q) := by
  have hg : 0 < γ ^ 2 - 1 := by nlinarith
  have hγ0 : 0 < γ := by linarith
  have hg0 := hg.ne'
  have hq0 := hq.ne'
  unfold cjRoot
  rw [Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (div_nonneg (by linarith) hg.le)
    (inv_nonneg.mpr hq.le)))]
  field_simp_ring

/-- `cjMach2` is the CJ Mach number of Chapter 7: it satisfies Eq. (7.1.12) with zero radicand
(`LawCP.RankineHugoniot.cj_mach`). -/
theorem cjMach2_eq {γ q : ℝ} (hγ : 1 < γ) (hq : 0 < q) :
    γ * (1 - cjMach2 γ q) ^ 2 = 2 * (γ ^ 2 - 1) * q * cjMach2 γ q :=
  LawCP.RankineHugoniot.cj_mach hγ hq (cjRoot_sq hγ hq) rfl

/-- Eq. (14.5.1): the strong-wave limit `q̂_c = q_cρ_u/p_u → ∞` of the CJ detonation of Section 7.1.
With `D_CJ² = M_{u,CJ}² γp_u/ρ_u` and the CJ states (7.1.20)–(7.1.21),
`D_CJ²/(2(γ² − 1)q_c) → 1`, `p_CJ/(ρ_uD_CJ²) → 1/(γ + 1)`, `v_CJ/D_CJ = 1 − v̂ → 1/(γ + 1)` and
`a_CJ²/D_CJ² = p̂v̂/M_{u,CJ}² → (γ/(γ + 1))²`. -/
theorem strong_cj_limits {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun q => γ * cjMach2 γ q / (2 * (γ ^ 2 - 1) * q)) atTop (𝓝 1) ∧
      Tendsto (fun q => (1 + q * (γ - 1) * (1 + cjRoot γ q)) / (γ * cjMach2 γ q)) atTop
        (𝓝 (1 / (γ + 1))) ∧
      Tendsto (fun q => -(q * (γ - 1) / γ * (1 - cjRoot γ q))) atTop (𝓝 (1 / (γ + 1))) ∧
      Tendsto (fun q => (1 + q * (γ - 1) * (1 + cjRoot γ q))
        * (1 + q * (γ - 1) / γ * (1 - cjRoot γ q)) / cjMach2 γ q) atTop
        (𝓝 ((γ / (γ + 1)) ^ 2)) := by
  have hγ0 : 0 < γ := by linarith
  have hg : 0 < γ ^ 2 - 1 := by nlinarith
  have hγ0' := hγ0.ne'
  have hg' := hg.ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hs : Tendsto (cjRoot γ) atTop (𝓝 1) := by
    have h : Tendsto (fun q : ℝ => Real.sqrt (1 + 2 * γ / (γ ^ 2 - 1) * q⁻¹)) atTop
        (𝓝 (Real.sqrt (1 + 2 * γ / (γ ^ 2 - 1) * 0))) :=
      ((tendsto_inv_atTop_zero.const_mul (2 * γ / (γ ^ 2 - 1))).const_add 1).sqrt
    rw [mul_zero, add_zero, Real.sqrt_one] at h
    exact h
  have hq1s : Tendsto (fun q => q * (1 - cjRoot γ q)) atTop (𝓝 (-(γ / (γ ^ 2 - 1)))) := by
    have h : Tendsto (fun q => -(2 * γ / (γ ^ 2 - 1)) * (1 + cjRoot γ q)⁻¹) atTop
        (𝓝 (-(2 * γ / (γ ^ 2 - 1)) * (1 + 1)⁻¹)) :=
      ((hs.const_add 1).inv₀ (by norm_num)).const_mul _
    rw [show -(2 * γ / (γ ^ 2 - 1)) * (1 + 1 : ℝ)⁻¹ = -(γ / (γ ^ 2 - 1)) by field_simp_ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hs2 := cjRoot_sq hγ hq
    have h1s : 1 + cjRoot γ q ≠ 0 := by
      have : 0 ≤ cjRoot γ q := Real.sqrt_nonneg _
      exact (by linarith : (0 : ℝ) < 1 + cjRoot γ q).ne'
    have hq0 := hq.ne'
    linear_combination (norm := field_simp_ring) (q / (1 + cjRoot γ q)) * hs2
  have hyq : Tendsto (fun q => q⁻¹ + (γ ^ 2 - 1) / γ * (1 + cjRoot γ q)) atTop
      (𝓝 (0 + (γ ^ 2 - 1) / γ * (1 + 1))) :=
    tendsto_inv_atTop_zero.add ((hs.const_add 1).const_mul _)
  have hpq : Tendsto (fun q => q⁻¹ + (γ - 1) * (1 + cjRoot γ q)) atTop
      (𝓝 (0 + (γ - 1) * (1 + 1))) :=
    tendsto_inv_atTop_zero.add ((hs.const_add 1).const_mul _)
  have hvq : Tendsto (fun q => 1 + (γ - 1) / γ * (q * (1 - cjRoot γ q))) atTop
      (𝓝 (1 + (γ - 1) / γ * -(γ / (γ ^ 2 - 1)))) :=
    (hq1s.const_mul _).const_add 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hyq.const_mul (γ / (2 * (γ ^ 2 - 1)))
    rw [show γ / (2 * (γ ^ 2 - 1)) * (0 + (γ ^ 2 - 1) / γ * (1 + 1)) = 1 by field_simp_ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hq0 := hq.ne'
    unfold cjMach2
    field_simp_ring
  · have hne : γ * (0 + (γ ^ 2 - 1) / γ * (1 + 1)) ≠ 0 := by
      rw [zero_add]
      exact mul_ne_zero hγ0' (mul_ne_zero (div_ne_zero hg' hγ0') (by norm_num : (1 : ℝ) + 1 ≠ 0))
    have h := hpq.mul ((hyq.const_mul γ).inv₀ hne)
    rw [show (0 + (γ - 1) * (1 + 1)) * (γ * (0 + (γ ^ 2 - 1) / γ * (1 + 1)))⁻¹ = 1 / (γ + 1) by
      field_simp_ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hq0 := hq.ne'
    have e1 : 1 + q * (γ - 1) * (1 + cjRoot γ q) = q * (q⁻¹ + (γ - 1) * (1 + cjRoot γ q)) := by
      field_simp_ring
    have e2 : cjMach2 γ q = q * (q⁻¹ + (γ ^ 2 - 1) / γ * (1 + cjRoot γ q)) := by
      unfold cjMach2
      field_simp_ring
    rw [e1, e2, mul_left_comm γ q, mul_div_mul_left _ _ hq0]
    exact (div_eq_mul_inv _ _).symm
  · have h := hq1s.const_mul (-((γ - 1) / γ))
    rw [show -((γ - 1) / γ) * -(γ / (γ ^ 2 - 1)) = 1 / (γ + 1) by field_simp_ring] at h
    refine h.congr fun q => ?_
    ring
  · have hne : (0 + (γ ^ 2 - 1) / γ * (1 + 1)) ≠ 0 := by
      rw [zero_add]
      exact mul_ne_zero (div_ne_zero hg' hγ0') (by norm_num : (1 : ℝ) + 1 ≠ 0)
    have h := (hpq.mul (hyq.inv₀ hne)).mul hvq
    rw [show (0 + (γ - 1) * (1 + 1)) * (0 + (γ ^ 2 - 1) / γ * (1 + 1))⁻¹
        * (1 + (γ - 1) / γ * -(γ / (γ ^ 2 - 1))) = (γ / (γ + 1)) ^ 2 by field_simp_ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hq0 := hq.ne'
    have e1 : 1 + q * (γ - 1) * (1 + cjRoot γ q) = q * (q⁻¹ + (γ - 1) * (1 + cjRoot γ q)) := by
      field_simp_ring
    have e2 : cjMach2 γ q = q * (q⁻¹ + (γ ^ 2 - 1) / γ * (1 + cjRoot γ q)) := by
      unfold cjMach2
      field_simp_ring
    have e3 : 1 + q * (γ - 1) / γ * (1 - cjRoot γ q)
        = 1 + (γ - 1) / γ * (q * (1 - cjRoot γ q)) := by ring
    rw [e1, e2, e3, mul_assoc q, mul_div_mul_left _ _ hq0]
    ring

/-- Eqs. (14.5.2)–(14.5.5) and (14.S.4.2): in the Taylor expansion wave the `ζ⁻` Riemann invariant
`2a/(γ − 1) − v` is uniform (14.5.2) and the `ζ⁺` characteristics are the rays `x/t = v + a`
(14.5.4). With `D_CJ = v_CJ + a_CJ`,
`v/a_CJ = (γ − 1)/(γ + 1) · D_CJ/a_CJ − 1 + 2/(γ + 1) · x/(ta_CJ)` and
`a/a_CJ = 1 + (γ − 1)/(γ + 1) · (x/(ta_CJ) − D_CJ/a_CJ)`. -/
theorem taylor_wave {γ a aCJ v vCJ D x t : ℝ} (hγ : γ + 1 ≠ 0) (hγ1 : γ - 1 ≠ 0) (ht : t ≠ 0)
    (haCJ : aCJ ≠ 0) (hJ : 2 * a / (γ - 1) - v = 2 * aCJ / (γ - 1) - vCJ)
    (hchar : x / t = v + a) (hD : D = vCJ + aCJ) :
    v / aCJ = (γ - 1) / (γ + 1) * (D / aCJ) - 1 + 2 / (γ + 1) * (x / (t * aCJ)) ∧
      a / aCJ = 1 + (γ - 1) / (γ + 1) * (x / (t * aCJ) - D / aCJ) := by
  constructor
  · linear_combination (norm := field_simp_ring) (-(γ - 1) / ((γ + 1) * aCJ)) * hJ
      - ((γ - 1) / ((γ + 1) * aCJ)) * hD - (2 / ((γ + 1) * aCJ)) * hchar
  · linear_combination (norm := field_simp_ring) ((γ - 1) / ((γ + 1) * aCJ)) * hJ
      - ((γ - 1) / ((γ + 1) * aCJ)) * hchar + ((γ - 1) / ((γ + 1) * aCJ)) * hD

/-- Eq. (14.5.6): the trailing edge `A` of the expansion, where `v = v_p`, is
`x/(ta_CJ) = (γ + 1)/2 · v_p/a_CJ − (γ − 1)/2 · D_CJ/a_CJ + (γ + 1)/2`. -/
theorem taylor_wave_tail {γ V R X : ℝ} (hγ : γ + 1 ≠ 0)
    (hv : V = (γ - 1) / (γ + 1) * R - 1 + 2 / (γ + 1) * X) :
    X = (γ + 1) / 2 * V - (γ - 1) / 2 * R + (γ + 1) / 2 := by
  linear_combination (norm := field_simp_ring) (-(γ + 1) / 2) * hv

/-- Eq. (14.5.3) and the remark after Eq. (14.5.6): expansion to zero pressure (`a = 0`) in (14.5.2)
gives the piston velocity `v_p = v_CJ − 2a_CJ/(γ − 1)` of case (d), and for this `v_p` the trailing
edge (14.5.6) coincides with the piston path `x/(ta_CJ) = v_p/a_CJ`. -/
theorem free_expansion_piston {γ aCJ vCJ vp D : ℝ} (hγ1 : γ - 1 ≠ 0) (haCJ : aCJ ≠ 0)
    (hJ : 2 * 0 / (γ - 1) - vp = 2 * aCJ / (γ - 1) - vCJ) (hD : D = vCJ + aCJ) :
    vp = vCJ - 2 * aCJ / (γ - 1) ∧
      (γ + 1) / 2 * (vp / aCJ) - (γ - 1) / 2 * (D / aCJ) + (γ + 1) / 2 = vp / aCJ := by
  have hvp : vp = vCJ - 2 * aCJ / (γ - 1) := by linear_combination -hJ
  refine ⟨hvp, ?_⟩
  rw [hvp, hD]
  field_simp_ring

/-- Eq. (14.5.7): along an isentrope `p/p_CJ = r^γ` and `(a/a_CJ)² = (p/p_CJ)/(ρ/ρ_CJ)` with
`r = ρ/ρ_CJ`; then `(p/p_CJ)^{(γ−1)/(2γ)} = r^{(γ−1)/2} = a/a_CJ`. -/
theorem isentropic_ratios {γ r P A : ℝ} (hγ : γ ≠ 0) (hr : 0 < r) (hA : 0 ≤ A)
    (hP : P = r ^ γ) (hA2 : A ^ 2 = P / r) :
    P ^ ((γ - 1) / (2 * γ)) = r ^ ((γ - 1) / 2) ∧ A = r ^ ((γ - 1) / 2) := by
  constructor
  · rw [hP, ← Real.rpow_mul hr.le]
    congr 1
    field_simp_ring
  · have h1 : (r ^ ((γ - 1) / 2)) ^ 2 = r ^ (γ - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    have h2 : A ^ 2 = r ^ (γ - 1) := by rw [hA2, hP, Real.rpow_sub_one hr.ne']
    exact LawCP.eq_of_sq_eq_sq_of_nonneg hA (by positivity) (h2.trans h1.symm)

/-- Eq. (14.5.8): the pressure at the piston (and in the uniform region behind the weak
discontinuity `A`) is `p_p/p_CJ = [1 − (γ − 1)/2 · (v_CJ − v_p)/a_CJ]^{2γ/(γ−1)}`. -/
theorem piston_pressure {γ r P A a aCJ vp vCJ : ℝ} (hγ1 : γ - 1 ≠ 0) (hr : 0 < r)
    (haCJ : aCJ ≠ 0) (hP : P = r ^ γ) (hA : A = r ^ ((γ - 1) / 2)) (hAa : A = a / aCJ)
    (hJ : 2 * a / (γ - 1) - vp = 2 * aCJ / (γ - 1) - vCJ) :
    P = (1 - (γ - 1) / 2 * ((vCJ - vp) / aCJ)) ^ (2 * γ / (γ - 1)) := by
  have hbase : 1 - (γ - 1) / 2 * ((vCJ - vp) / aCJ) = A := by
    rw [hAa]
    linear_combination (norm := field_simp_ring) (-(γ - 1) / (2 * aCJ)) * hJ
  rw [hbase, hA, ← Real.rpow_mul hr.le, hP]
  congr 1
  field_simp_ring

/-- Eq. (14.5.9): for a closed end (`v_p = 0`) and the strong-wave CJ state (14.5.1),
`v_CJ = D_CJ/(γ + 1)` and `a_CJ = γD_CJ/(γ + 1)`, the base of (14.5.8) is `(γ + 1)/(2γ)`, so
`p_p/p_CJ = [(γ + 1)/(2γ)]^{2γ/(γ−1)}`. -/
theorem pressure_plateau {γ D vCJ aCJ : ℝ} (hγ : 1 < γ) (hD : D ≠ 0) (hv : vCJ = D / (γ + 1))
    (ha : aCJ = γ * D / (γ + 1)) :
    1 - (γ - 1) / 2 * ((vCJ - 0) / aCJ) = (γ + 1) / (2 * γ) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  rw [hv, ha]
  field_simp_ring

/-- Eqs. (14.5.10)–(14.5.12): the normal-shock jump conditions. Mass, momentum and energy
conservation across the shock, `ρ_Nu_N = ρ_uu_u`, `p_N + ρ_Nu_N² = p_u + ρ_uu_u²` and
`γ/(γ − 1) p/ρ + u²/2` continuous, with `M_u² = ρ_uu_u²/(γp_u)` and a nontrivial jump
(`u_N ≠ u_u`), give `ρ_N/ρ_u = (γ + 1)M_u²/((γ − 1)M_u² + 2)` and
`p_N/p_u = 1 + 2γ/(γ + 1) · (M_u² − 1)`. -/
theorem normal_shock {γ ρu uu pu ρN uN pN M2 : ℝ} (hγ : 1 < γ) (hρu : 0 < ρu) (hpu : 0 < pu)
    (huu : uu ≠ 0) (hρN : ρN ≠ 0) (hne : uN ≠ uu) (hM : γ * pu * M2 = ρu * uu ^ 2)
    (hmass : ρN * uN = ρu * uu) (hmom : pN + ρN * uN ^ 2 = pu + ρu * uu ^ 2)
    (hen : γ / (γ - 1) * (pN / ρN) + uN ^ 2 / 2 = γ / (γ - 1) * (pu / ρu) + uu ^ 2 / 2) :
    ρN / ρu = (γ + 1) * M2 / ((γ - 1) * M2 + 2) ∧ pN / pu = 1 + 2 * γ / (γ + 1) * (M2 - 1) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hρu0 := hρu.ne'
  have hM2 : 0 < M2 := by
    have h1 : 0 < γ * pu * M2 := by rw [hM]; positivity
    exact right_pos_of_mul_pos (by positivity) h1
  have huN : uN ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hmass
    exact mul_ne_zero hρu0 huu hmass.symm
  have hpN : pN = pu + ρu * uu * (uu - uN) := by linear_combination hmom - uN * hmass
  have hen' : 2 * γ * pN * ρu + (γ - 1) * ρN * ρu * uN ^ 2 - 2 * γ * pu * ρN
      - (γ - 1) * ρN * ρu * uu ^ 2 = 0 := by
    have e : 2 * γ * pN * ρu + (γ - 1) * ρN * ρu * uN ^ 2 - 2 * γ * pu * ρN
        - (γ - 1) * ρN * ρu * uu ^ 2
        = 2 * (γ - 1) * ρN * ρu * ((γ / (γ - 1) * (pN / ρN) + uN ^ 2 / 2)
          - (γ / (γ - 1) * (pu / ρu) + uu ^ 2 / 2)) := by
      field_simp_ring
    rw [e, hen, sub_self, mul_zero]
  have hfac : ρu * (uN - uu) * (2 * γ * pu - ρu * uu * ((γ + 1) * uN - (γ - 1) * uu)) = 0 := by
    linear_combination uN * hen'
      - ((γ - 1) * ρu * uN ^ 2 - 2 * γ * pu - (γ - 1) * ρu * uu ^ 2) * hmass
      - (2 * γ * ρu * uN) * hpN
  have h2 : 2 * γ * pu - ρu * uu * ((γ + 1) * uN - (γ - 1) * uu) = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hρu0
      · exact absurd (sub_eq_zero.mp h') hne
    · exact h
  have hs : (γ + 1) * M2 * uN = ((γ - 1) * M2 + 2) * uu := by
    have h3 : γ * pu * ((γ + 1) * M2 * uN - ((γ - 1) * M2 + 2) * uu) = 0 := by
      linear_combination ((γ + 1) * uN - (γ - 1) * uu) * hM - uu * h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (by positivity)
    · linear_combination h
  have hB : 0 < (γ - 1) * M2 + 2 := by
    have := mul_pos (sub_pos.mpr hγ) hM2
    linarith
  constructor
  · rw [div_eq_div_iff hρu0 hB.ne']
    have h4 : uN * (ρN * ((γ - 1) * M2 + 2) - (γ + 1) * M2 * ρu) = 0 := by
      linear_combination ((γ - 1) * M2 + 2) * hmass - ρu * hs
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h huN
    · linear_combination h
  · rw [div_eq_iff hpu.ne']
    have h5 : M2 * ((γ + 1) * (pN - pu) - 2 * γ * pu * (M2 - 1)) = 0 := by
      linear_combination (γ + 1) * M2 * hpN - ρu * uu * hs - (2 * M2 - 2) * hM
    rcases mul_eq_zero.mp h5 with h | h
    · exact absurd h hM2.ne'
    · linear_combination (norm := field_simp_ring) (1 / (γ + 1)) * h

/-- Eq. (14.5.13) in factored form: `1 + 2(γ − 1)/(γ + 1)² · (γN + 1)(N − 1)/N
= (2γN − (γ − 1))((γ − 1)N + 2)/((γ + 1)²N)`. -/
theorem temperature_ratio_factored {γ N : ℝ} (hN : N ≠ 0) (hγ : γ + 1 ≠ 0) :
    1 + 2 * (γ - 1) / (γ + 1) ^ 2 * (γ * N + 1) / N * (N - 1)
      = (2 * γ * N - (γ - 1)) * ((γ - 1) * N + 2) / ((γ + 1) ^ 2 * N) := by
  field_simp_ring

/-- Eqs. (14.5.10) and (14.5.13): with `r = ρ_N/ρ_u` and `P = p_N/p_u` from `normal_shock`, the
temperature ratio is `T_N/T_u = P/r = 1 + 2(γ − 1)/(γ + 1)² · (γM_u² + 1)(M_u² − 1)/M_u²` and the
downstream Mach number `M_N² = ρ_Nu_N²/(γp_N) = M_u²/(rP)` is
`(2 + (γ − 1)M_u²)/(2γM_u² − (γ − 1))`. -/
theorem normal_shock_temperature_mach {γ M2 r P : ℝ} (hγ : 1 < γ) (hM : 1 ≤ M2)
    (hr : r = (γ + 1) * M2 / ((γ - 1) * M2 + 2)) (hP : P = 1 + 2 * γ / (γ + 1) * (M2 - 1)) :
    P / r = 1 + 2 * (γ - 1) / (γ + 1) ^ 2 * (γ * M2 + 1) / M2 * (M2 - 1) ∧
      M2 / (r * P) = (2 + (γ - 1) * M2) / (2 * γ * M2 - (γ - 1)) := by
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hM0 : M2 ≠ 0 := (by linarith : (0 : ℝ) < M2).ne'
  have hB : (γ - 1) * M2 + 2 ≠ 0 := by
    have := mul_nonneg (sub_pos.mpr hγ).le (by linarith : (0 : ℝ) ≤ M2)
    exact (by linarith : (0 : ℝ) < (γ - 1) * M2 + 2).ne'
  have hA : 2 * γ * M2 - (γ - 1) ≠ 0 := by
    have : γ * 1 ≤ γ * M2 := mul_le_mul_of_nonneg_left hM (by linarith)
    exact (by linarith : (0 : ℝ) < 2 * γ * M2 - (γ - 1)).ne'
  have hP' : P = (2 * γ * M2 - (γ - 1)) / (γ + 1) := by
    rw [hP]
    field_simp_ring
  rw [hr, hP']
  constructor
  · rw [temperature_ratio_factored hM0 hγp]
    field_simp_ring
  · field_simp_ring

/-- A ratio of affine functions tends to the ratio of the leading coefficients. -/
theorem tendsto_affine_ratio {a b c d : ℝ} (hc : c ≠ 0) :
    Tendsto (fun M : ℝ => (a * M + b) / (c * M + d)) atTop (𝓝 (a / c)) := by
  have h : Tendsto (fun M : ℝ => (a + b * M⁻¹) / (c + d * M⁻¹)) atTop
      (𝓝 ((a + b * 0) / (c + d * 0))) :=
    ((tendsto_inv_atTop_zero.const_mul b).const_add a).div
      ((tendsto_inv_atTop_zero.const_mul d).const_add c) (by simpa using hc)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hM0 := hM.ne'
  rw [← mul_div_mul_right (a + b * M⁻¹) (c + d * M⁻¹) hM0]
  congr 1 <;> field_simp_ring

/-- Eq. (14.5.14): the strong-shock limits `M_u → ∞` of the normal-shock relations:
`ρ_N/ρ_u → (γ + 1)/(γ − 1)`, `M_N² → (γ − 1)/(2γ)`, `u_N/u_u → (γ − 1)/(γ + 1)`,
`v_N/u_u = 1 − u_N/u_u → 2/(γ + 1)`, `p_N/(ρ_uu_u²) = P/(γM_u²) → 2/(γ + 1)` and
`c_pT_N/u_u² = (T_N/T_u)/((γ − 1)M_u²) → 2γ/(γ + 1)²`. -/
theorem strong_shock_limits {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun M2 : ℝ => (γ + 1) * M2 / ((γ - 1) * M2 + 2)) atTop (𝓝 ((γ + 1) / (γ - 1))) ∧
      Tendsto (fun M2 : ℝ => (2 + (γ - 1) * M2) / (2 * γ * M2 - (γ - 1))) atTop
        (𝓝 ((γ - 1) / (2 * γ))) ∧
      Tendsto (fun M2 : ℝ => ((γ - 1) * M2 + 2) / ((γ + 1) * M2)) atTop
        (𝓝 ((γ - 1) / (γ + 1))) ∧
      Tendsto (fun M2 : ℝ => (2 * M2 - 2) / ((γ + 1) * M2)) atTop (𝓝 (2 / (γ + 1))) ∧
      Tendsto (fun M2 : ℝ => (2 * γ * M2 - (γ - 1)) / (γ * (γ + 1) * M2)) atTop
        (𝓝 (2 / (γ + 1))) ∧
      Tendsto (fun M2 : ℝ => (2 * γ * M2 - (γ - 1)) / ((γ + 1) * M2)
        * (((γ - 1) * M2 + 2) / ((γ + 1) * (γ - 1) * M2))) atTop (𝓝 (2 * γ / (γ + 1) ^ 2)) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h1 := tendsto_affine_ratio (a := γ + 1) (b := 0) (d := 2) hγm
  have h2 := tendsto_affine_ratio (a := γ - 1) (b := 2) (d := -(γ - 1))
    (mul_ne_zero two_ne_zero hγ0)
  have h3 := tendsto_affine_ratio (a := γ - 1) (b := 2) (d := 0) hγp
  have h4 := tendsto_affine_ratio (a := 2) (b := -2) (d := 0) hγp
  have h5 := tendsto_affine_ratio (a := 2 * γ) (b := -(γ - 1)) (d := 0) (mul_ne_zero hγ0 hγp)
  rw [show 2 * γ / (γ * (γ + 1)) = 2 / (γ + 1) by field_simp_ring] at h5
  have h6 := tendsto_affine_ratio (a := γ - 1) (b := 2) (d := 0) (mul_ne_zero hγp hγm)
  have h8 := tendsto_affine_ratio (a := 2 * γ) (b := -(γ - 1)) (d := 0) hγp
  refine ⟨h1.congr fun M => by ring, h2.congr fun M => by ring, h3.congr fun M => by ring,
    h4.congr fun M => by ring, h5.congr fun M => by ring, ?_⟩
  have h7 := h8.mul h6
  rw [show 2 * γ / (γ + 1) * ((γ - 1) / ((γ + 1) * (γ - 1))) = 2 * γ / (γ + 1) ^ 2 by
    field_simp_ring] at h7
  refine h7.congr fun M => ?_
  ring

/-- Eqs. (14.5.17)–(14.5.24) with the transformation (14.5.21): for a profile steady in the frame
of the wave, `F(x, t) = F(Dt − x)` has `∂F/∂t = D F′` and `∂F/∂x = −F′`. -/
theorem traveling_wave_partials {F : ℝ → ℝ} {F' D x t : ℝ} (hF : HasDerivAt F F' (D * t - x)) :
    HasDerivAt (fun t => F (D * t - x)) (D * F') t ∧
      HasDerivAt (fun x => F (D * t - x)) (-F') x := by
  constructor
  · have h := hF.comp t (((hasDerivAt_id' t).const_mul D).sub_const x)
    exact h.congr_deriv (by ring)
  · have h := hF.comp x ((hasDerivAt_id' x).const_sub (D * t))
    exact h.congr_deriv (by ring)

/-- Eqs. (14.5.22)–(14.5.24): the lab-frame balances (14.5.17)–(14.5.19) with sources `m`, `f`, `g`,
evaluated on a steady wave profile (`∂/∂t = D d/dχ`, `∂/∂x = −d/dχ`), become
`d(ρu)/dχ = m`, `d(p + ρu²)/dχ = Dm − f` and `d[ρu(h + u²/2)]/dχ = D²m/2 − Df + g` with
`u = D − v`. (The book prints the last right side as `D²m − Df/2 + g`; see the corrigendum in the
README.) -/
theorem steady_detonation_frame {ρ v p h : ℝ → ℝ} {ρ' v' p' h' D m f g χ : ℝ}
    (hρ : HasDerivAt ρ ρ' χ) (hv : HasDerivAt v v' χ) (hp : HasDerivAt p p' χ)
    (hh : HasDerivAt h h' χ)
    (hmass : D * ρ' - (ρ' * v χ + ρ χ * v') = m)
    (hmom : D * (ρ' * v χ + ρ χ * v') - (p' + (ρ' * v χ ^ 2 + ρ χ * (2 * v χ * v'))) = f)
    (hen : D * (ρ' * (h χ + v χ ^ 2 / 2) + ρ χ * (h' + v χ * v'))
      - ((ρ' * v χ + ρ χ * v') * (h χ + v χ ^ 2 / 2) + ρ χ * v χ * (h' + v χ * v'))
      - D * p' = g) :
    HasDerivAt (fun χ => ρ χ * (D - v χ)) m χ ∧
      HasDerivAt (fun χ => p χ + ρ χ * (D - v χ) ^ 2) (D * m - f) χ ∧
      HasDerivAt (fun χ => ρ χ * (D - v χ) * (h χ + (D - v χ) ^ 2 / 2))
        (D ^ 2 * m / 2 - D * f + g) χ := by
  have hw : HasDerivAt (fun χ => D - v χ) (-v') χ := hv.const_sub D
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * (D - v χ)) (D - v χ) := by
    simpa using hasDerivAt_pow 2 (D - v χ)
  have hw2 : HasDerivAt (fun χ => (D - v χ) ^ 2) (2 * (D - v χ) * -v') χ := by
    have h := hsq.comp χ hw
    exact h
  refine ⟨(hρ.mul hw).congr_deriv ?_, (hp.add (hρ.mul hw2)).congr_deriv ?_,
    ((hρ.mul hw).mul (hh.add (hw2.div_const 2))).congr_deriv ?_⟩
  · linear_combination hmass
  · linear_combination D * hmass - hmom
  · linear_combination (D ^ 2 / 2) * hmass - D * hmom + hen

/-- The thermicity `Φ` of Eq. (14.5.26). -/
noncomputable def thermicity (γ ρ u a2 D h m f g qc dlam : ℝ) : ℝ :=
  ((γ - 1) * (g - ρ * u * qc * dlam) + m * ((γ - 1) * (D ^ 2 / 2 - (h + u ^ 2 / 2)) + a2
    - γ * u * (D - u)) + f * (γ * u - (γ - 1) * D)) / (ρ * a2)

/-- Eqs. (14.5.25)–(14.5.26): with `h = γp/((γ − 1)ρ) + λq_c` (14.5.20) and `a² = γp/ρ`, the steady
equations (14.5.22)–(14.5.24) give `(1 − M²) du/dχ = Φ`, `M = u/a`. -/
theorem thermicity_master {γ ρ u p h ρ' u' p' h' dlam m f g D qc a2 : ℝ} (hρ : ρ ≠ 0)
    (hu : u ≠ 0) (hp : p ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (ha2 : a2 = γ * p / ρ)
    (h22 : ρ' * u + ρ * u' = m)
    (h23 : p' + ρ' * u ^ 2 + ρ * (2 * u * u') = D * m - f)
    (h24 : m * (h + u ^ 2 / 2) + ρ * u * (h' + u * u') = D ^ 2 * m / 2 - D * f + g)
    (h20 : h' = γ / (γ - 1) * (p' / ρ - p * ρ' / ρ ^ 2) + qc * dlam) :
    (1 - u ^ 2 / a2) * u' = thermicity γ ρ u a2 D h m f g qc dlam := by
  have eρ : ρ' = (m - ρ * u') / u := by
    rw [eq_div_iff hu]
    linear_combination h22
  have ep : p' = D * m - f - ρ' * u ^ 2 - 2 * ρ * u * u' := by linear_combination h23
  rw [h20, ep, eρ] at h24
  rw [thermicity, ha2]
  linear_combination (norm := field_simp_ring) ((γ - 1) / (ρ * (γ * p / ρ))) * h24

/-! ### Section 14.6: unsteady three-dimensional detonations -/

/-- Eq. (14.6.1): with `ℓ_ig = u_Nτ_ig` (14.5.15), `τ_ig ∼ ρ_N/(p_N^n e^{−T_a/T_N})` (14.5.16),
`u_N ∼ D`, `ρ_N ∼` const, `p_N ∼ D²` and `T_N = KD²`, `ln ℓ_ig = ln C + (1 − 2n)ln D + T_a/(KD²)`.
As a function of `s = ln D` its derivative, `d ln ℓ_ig/d ln D`, is `1 − 2n − 2T_a/(KD²)`. -/
theorem induction_length_elasticity {C n Ta K D : ℝ} (hD : 0 < D) (hK : K ≠ 0) :
    HasDerivAt (fun s => Real.log C + (1 - 2 * n) * s + Ta / K * Real.exp (-(2 * s)))
      (1 - 2 * n - 2 * Ta / (K * D ^ 2)) (Real.log D) := by
  have hD0 := hD.ne'
  have h := (((hasDerivAt_id' (Real.log D)).const_mul (1 - 2 * n)).const_add (Real.log C)).add
    ((((hasDerivAt_id' (Real.log D)).const_mul 2).neg.exp).const_mul (Ta / K))
  refine h.congr_deriv ?_
  have hlog2 : Real.log (D ^ 2) = 2 * Real.log D := by exact_mod_cast Real.log_pow D 2
  have he : Real.exp (-(2 * Real.log D)) = (D ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← hlog2, Real.exp_log (by positivity)]
  rw [he]
  field_simp_ring

/-- Eq. (14.6.2): with the strong-shock temperature `T_N = 2γD_CJ²/((γ + 1)²c_p)` of (14.5.14) and
`D_CJ² = 2(γ² − 1)q_c` (14.5.1), the instability criterion `d ln ℓ_ig/d ln D_CJ < 0` is
`8γ(γ − 1)/(γ + 1) · (E_a/(R°T_N))(q_c/(c_pT_N)) + 2n > 1`. -/
theorem instability_criterion {γ n Ta TN D qc cp : ℝ} (hγ : 1 < γ) (hqc : 0 < qc) (hcp : 0 < cp)
    (hTN : TN = 2 * γ / (γ + 1) ^ 2 * D ^ 2 / cp) (hD : D ^ 2 = 2 * (γ ^ 2 - 1) * qc) :
    1 - 2 * n - 2 * Ta / TN < 0 ↔
      8 * γ * (γ - 1) / (γ + 1) * (Ta / TN) * (qc / (cp * TN)) + 2 * n > 1 := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have hqc0 := hqc.ne'
  have hcp0 := hcp.ne'
  have hkey : 8 * γ * (γ - 1) / (γ + 1) * (qc / (cp * TN)) = 2 := by
    rw [hTN, hD]
    field_simp_ring
  have e : 8 * γ * (γ - 1) / (γ + 1) * (Ta / TN) * (qc / (cp * TN)) = 2 * Ta / TN := by
    linear_combination (Ta / TN) * hkey
  rw [e]
  constructor <;> intro h <;> linarith

/-- Eq. (14.6.3): for an oblique shock at angle `θ` to a flow of Mach number `M₁`, the normal Mach
number is `N^{1/2}` with `N = M₁²sin²θ`; the normal component obeys (14.5.10), the tangential
velocity is continuous and `T₂/T₁` is (14.5.13). Then
`M₂² = (2 + (γ − 1)M₁²)/(2γN − (γ − 1)) + 2M₁²cos²θ/(2 + (γ − 1)N)`. -/
theorem oblique_shock_mach {γ M1 s c M2n2 M2t2 τ : ℝ} (hγ : γ + 1 ≠ 0) (hM1 : M1 ≠ 0)
    (hs : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1)
    (hA : 2 * γ * (M1 ^ 2 * s ^ 2) - (γ - 1) ≠ 0) (hB : (γ - 1) * (M1 ^ 2 * s ^ 2) + 2 ≠ 0)
    (hn : M2n2 = (2 + (γ - 1) * (M1 ^ 2 * s ^ 2)) / (2 * γ * (M1 ^ 2 * s ^ 2) - (γ - 1)))
    (hτ : τ = 1 + 2 * (γ - 1) / (γ + 1) ^ 2 * (γ * (M1 ^ 2 * s ^ 2) + 1) / (M1 ^ 2 * s ^ 2)
      * (M1 ^ 2 * s ^ 2 - 1))
    (ht : M2t2 = M1 ^ 2 * c ^ 2 / τ) :
    M2n2 + M2t2 = (2 + (γ - 1) * M1 ^ 2) / (2 * γ * (M1 ^ 2 * s ^ 2) - (γ - 1))
      + 2 * M1 ^ 2 * c ^ 2 / (2 + (γ - 1) * (M1 ^ 2 * s ^ 2)) := by
  have hN : M1 ^ 2 * s ^ 2 ≠ 0 := by positivity
  have hB' : 2 + (γ - 1) * (M1 ^ 2 * s ^ 2) ≠ 0 := by rwa [add_comm]
  rw [temperature_ratio_factored hN hγ] at hτ
  rw [hn, ht, hτ]
  linear_combination (norm := field_simp_ring)
    ((γ - 1) * M1 ^ 2 / (2 * γ * (M1 ^ 2 * s ^ 2) - (γ - 1))) * hsc

/-- The deflection relation `tan(θ − δ) = tan θ/r` (with `r = ρ₂/ρ₁`) in cleared form:
`(t − T)/(1 + tT) = t/r` implies `T(r + t²) = t(r − 1)` for `t = tan θ`, `T = tan δ`. -/
theorem deflection_cleared {t T r : ℝ} (h1 : 1 + t * T ≠ 0) (hr : r ≠ 0)
    (h : (t - T) / (1 + t * T) = t / r) : T * (r + t ^ 2) = t * (r - 1) := by
  rw [div_eq_div_iff h1 hr] at h
  linear_combination -h

/-- Eq. (14.6.4): with `r = (γ + 1)N/((γ − 1)N + 2)`, `N = M₁²sin²θ`, the deflection angle satisfies
`cot δ = tan θ [(γ + 1)M₁²/(2(N − 1)) − 1]` (written with `M₁`; see the corrigendum in the README). -/
theorem oblique_shock_deflection {γ M s c tδ : ℝ} (hs : s ≠ 0) (hc : c ≠ 0)
    (htδ : tδ ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hN : M ^ 2 * s ^ 2 - 1 ≠ 0)
    (hB : (γ - 1) * (M ^ 2 * s ^ 2) + 2 ≠ 0)
    (hdefl : tδ * ((γ + 1) * (M ^ 2 * s ^ 2) / ((γ - 1) * (M ^ 2 * s ^ 2) + 2) + (s / c) ^ 2)
      = s / c * ((γ + 1) * (M ^ 2 * s ^ 2) / ((γ - 1) * (M ^ 2 * s ^ 2) + 2) - 1)) :
    1 / tδ = s / c * ((γ + 1) * M ^ 2 / (2 * (M ^ 2 * s ^ 2 - 1)) - 1) := by
  linear_combination (norm := field_simp_ring)
    (-(((γ - 1) * (M ^ 2 * s ^ 2) + 2) * c / (2 * tδ * s * (M ^ 2 * s ^ 2 - 1)))) * hdefl
    + ((γ + 1) * M ^ 2 * s / (2 * c * (M ^ 2 * s ^ 2 - 1))) * hsc

/-- Eq. (14.6.5): `p₂/p₁ = (2γN − (γ − 1))/(γ + 1)`, which is (14.5.12) with `M_u² = N`. -/
theorem oblique_shock_pressure {γ N : ℝ} (hγ : γ + 1 ≠ 0) :
    (2 * γ * N - (γ - 1)) / (γ + 1) = 1 + 2 * γ / (γ + 1) * (N - 1) := by
  field_simp_ring

/-! ### Section 14.7: propagation of strong blast waves -/

/-- Eq. (14.7.1), generalized as in Problem 14.9: with `[E] = ML^jT⁻²` (`j = 0, 1, 2` for planar,
cylindrical and spherical blasts) and `[ρ₁] = ML⁻³`, the product `r E^b ρ₁^c t^d` is dimensionless
(mass, length and time exponents zero) only for `b = −1/(j + 3)`, `c = 1/(j + 3)`,
`d = −2/(j + 3)`. -/
theorem blast_similarity_exponents {j b c d : ℝ} (hj : j + 3 ≠ 0) (hmass : b + c = 0)
    (hlength : 1 + j * b - 3 * c = 0) (htime : -2 * b + d = 0) :
    b = -1 / (j + 3) ∧ c = 1 / (j + 3) ∧ d = -2 / (j + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hj]
    linear_combination hlength + 3 * hmass
  · rw [eq_div_iff hj]
    linear_combination j * hmass - hlength
  · rw [eq_div_iff hj]
    linear_combination (j + 3) * htime + 2 * (hlength + 3 * hmass)

/-- Eqs. (14.7.2)–(14.7.3): for `R_s = K t^{2/5}`, the shock velocity is
`D = dR_s/dt = (2/5)R_s/t = (2/5)K t^{−3/5}`. -/
theorem blast_radius_velocity {K t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => K * t ^ (2 / 5 : ℝ)) (2 / 5 * (K * t ^ (2 / 5 : ℝ)) / t) t ∧
      2 / 5 * (K * t ^ (2 / 5 : ℝ)) / t = 2 / 5 * K * t ^ (-(3 / 5) : ℝ) := by
  have ht0 := ht.ne'
  have hpow : t ^ ((2 / 5 : ℝ) - 1) = t ^ (2 / 5 : ℝ) / t := Real.rpow_sub_one ht0 _
  constructor
  · refine ((Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul K).congr_deriv ?_
    rw [hpow]
    field_simp_ring
  · rw [show (-(3 / 5) : ℝ) = (2 / 5 : ℝ) - 1 by norm_num, hpow]
    ring

/-- Eq. (14.7.4): the mass `(4π/3)R_s³ρ₁` swept up by the blast is contained in a layer of
thickness `δ` and density `ρ₂`: `δ/R_s = (1/3)ρ₁/ρ₂`. -/
theorem chernyi_layer_thickness {Rs δ ρ1 ρ2 : ℝ} (hR : Rs ≠ 0) (hρ2 : ρ2 ≠ 0)
    (h : 4 * π / 3 * Rs ^ 3 * ρ1 = 4 * π * Rs ^ 2 * δ * ρ2) :
    δ / Rs = 1 / 3 * (ρ1 / ρ2) := by
  have hπ := Real.pi_ne_zero
  linear_combination (norm := field_simp_ring) (-1 / (4 * π * Rs ^ 3 * ρ2)) * h

/-- Eq. (14.7.4) with the strong-shock density ratio `ρ₂/ρ₁ = (γ + 1)/(γ − 1)`: for `γ = 1.4`,
`δ/R_s = (1/3)(γ − 1)/(γ + 1) = 1/18 ≈ 0.0556`. -/
theorem chernyi_layer_value : 1 / 3 * ((7 / 5 - 1) / (7 / 5 + 1) : ℝ) = 1 / 18 := by norm_num

/-- Eqs. (14.7.5)–(14.7.6): Newton's law `d(mv₂)/dt = 4πR_s²p_c` for the layer of mass
`m = (4π/3)R_s³ρ₁`, with `v₂ = 2D/(γ + 1)` and `p_c = αp₂ = α·2ρ₁D²/(γ + 1)`, is
`(1/3) d(R_s³D)/dt = αR_s²D²`. -/
theorem chernyi_momentum {Rs D : ℝ → ℝ} {t γ α ρ1 : ℝ} (hγ : γ + 1 ≠ 0) (hρ1 : ρ1 ≠ 0)
    (h : HasDerivAt (fun t => 4 * π / 3 * Rs t ^ 3 * ρ1 * (2 * D t / (γ + 1)))
      (4 * π * Rs t ^ 2 * (α * (2 * ρ1 * D t ^ 2 / (γ + 1)))) t) :
    HasDerivAt (fun t => Rs t ^ 3 * D t / 3) (α * Rs t ^ 2 * D t ^ 2) t := by
  have hπ := Real.pi_ne_zero
  have e : (fun t => Rs t ^ 3 * D t / 3)
      = fun t => (γ + 1) / (8 * π * ρ1) * (4 * π / 3 * Rs t ^ 3 * ρ1 * (2 * D t / (γ + 1))) := by
    funext t
    field_simp_ring
  rw [e]
  exact (h.const_mul ((γ + 1) / (8 * π * ρ1))).congr_deriv (by field_simp_ring)

/-- Eq. (14.7.6) with `d/dt = D d/dR_s`: writing `D = G(R_s)`,
`(1/3) d(R³G)/dR · G = αR²G²` reduces to `R dG/dR = 3(α − 1)G`. -/
theorem chernyi_velocity_ode {R G G' α : ℝ} (hR : R ≠ 0) (hG : G ≠ 0)
    (h : 1 / 3 * (3 * R ^ 2 * G + R ^ 3 * G') * G = α * R ^ 2 * G ^ 2) :
    R * G' = 3 * (α - 1) * G := by
  have h2 : R ^ 2 * G * (R * G' - 3 * (α - 1) * G) = 0 := by linear_combination 3 * h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (by positivity)
  · linear_combination h3

/-- Eq. (14.7.7): `D = cR_s^{3(α−1)}` solves `R dD/dR = 3(α − 1)D`. -/
theorem chernyi_velocity_solution {c α R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun R => c * R ^ (3 * (α - 1))) (3 * (α - 1) * (c * R ^ (3 * (α - 1))) / R) R := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hR.ne')).const_mul c).congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  field_simp_ring

/-- Eq. (14.7.7), uniqueness: every solution of `R dG/dR = 3(α − 1)G` on `[R₀, R₁]` (`R₀ > 0`) has
`G R^{−3(α−1)}` constant, so `G = cR^{3(α−1)}`. -/
theorem chernyi_velocity_unique {G G' : ℝ → ℝ} {α R0 R1 : ℝ} (hR0 : 0 < R0) (h01 : R0 ≤ R1)
    (hG : ∀ R ∈ Icc R0 R1, HasDerivAt G (G' R) R)
    (hode : ∀ R ∈ Icc R0 R1, R * G' R = 3 * (α - 1) * G R) :
    G R1 * R1 ^ (-(3 * (α - 1))) = G R0 * R0 ^ (-(3 * (α - 1))) := by
  have hd : ∀ R ∈ Icc R0 R1, HasDerivAt (fun R => G R * R ^ (-(3 * (α - 1)))) 0 R := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR0 hR.1
    have hR0' := hRpos.ne'
    have h1 := (hG R hR).mul (Real.hasDerivAt_rpow_const (p := -(3 * (α - 1))) (Or.inl hR0'))
    refine h1.congr_deriv ?_
    rw [Real.rpow_sub_one hR0']
    have h2 := hode R hR
    obtain ⟨X, hX⟩ : ∃ X, X = R ^ (-(3 * (α - 1))) := ⟨_, rfl⟩
    rw [← hX]
    linear_combination (norm := field_simp_ring) (X / R) * h2
  exact (LawCP.eq_of_hasDerivAt_zero h01 hd).symm

/-- Eq. (14.7.8): `R_s(t) = [(4 − 3α)ct]^{1/(4−3α)}` solves `dR_s/dt = cR_s^{3(α−1)}` (14.7.7). -/
theorem chernyi_radius_time {α c t : ℝ} (hk : 0 < (4 - 3 * α) * c) (ht : 0 < t) :
    HasDerivAt (fun t => ((4 - 3 * α) * c * t) ^ (1 / (4 - 3 * α)))
      (c * (((4 - 3 * α) * c * t) ^ (1 / (4 - 3 * α))) ^ (3 * (α - 1))) t := by
  have hα : 4 - 3 * α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hk
    exact lt_irrefl 0 hk
  have hpos : 0 < (4 - 3 * α) * c * t := mul_pos hk ht
  have h := ((hasDerivAt_id' t).const_mul ((4 - 3 * α) * c)).rpow_const
    (p := 1 / (4 - 3 * α)) (Or.inl hpos.ne')
  refine h.congr_deriv ?_
  rw [← Real.rpow_mul hpos.le,
    show 1 / (4 - 3 * α) * (3 * (α - 1)) = 1 / (4 - 3 * α) - 1 by field_simp_ring]
  field_simp_ring

/-- Eqs. (14.7.9)–(14.7.10): the blast energy is the kinetic energy `mv₂²/2` of the layer plus the
internal energy `(4π/3)R_s³p_c/(γ − 1)` of the core; with `D = cR_s^{3(α−1)}`,
`E = (4π/3)ρ₁c²[2/(γ + 1)² + 2α/(γ² − 1)] R_s^{3(2α−1)}`. -/
theorem chernyi_energy {γ α ρ1 c R D E : ℝ} (hR : 0 < R) (hγ : 1 < γ)
    (hD : D = c * R ^ (3 * (α - 1)))
    (hE : E = 4 * π / 3 * R ^ 3 * ρ1 * (2 * D / (γ + 1)) ^ 2 / 2
      + 4 * π / 3 * R ^ 3 * (α * (2 * ρ1 * D ^ 2 / (γ + 1))) / (γ - 1)) :
    E = 4 * π / 3 * ρ1 * c ^ 2 * (2 / (γ + 1) ^ 2 + 2 * α / (γ ^ 2 - 1))
      * R ^ (3 * (2 * α - 1)) := by
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have hRD : D ^ 2 * R ^ 3 = c ^ 2 * R ^ (3 * (2 * α - 1)) := by
    rw [hD, mul_pow, ← Real.rpow_natCast (R ^ (3 * (α - 1))) 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R 3, mul_assoc, ← Real.rpow_add hR,
      show 3 * (α - 1) * ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) = 3 * (2 * α - 1) by push_cast; ring]
  rw [hE]
  linear_combination (norm := field_simp_ring)
    (4 * π / 3 * ρ1 * (2 / (γ + 1) ^ 2 + 2 * α / (γ ^ 2 - 1))) * hRD

/-- Eq. (14.7.11): since `E` is constant, the exponent of `R_s` in (14.7.10) must vanish:
`α = 1/2`. -/
theorem chernyi_alpha {α K R1 R2 : ℝ} (hK : K ≠ 0) (hR1 : 0 < R1) (hR2 : 0 < R2) (hne : R1 ≠ R2)
    (h : K * R1 ^ (3 * (2 * α - 1)) = K * R2 ^ (3 * (2 * α - 1))) : α = 1 / 2 := by
  have h1 : R1 ^ (3 * (2 * α - 1)) = R2 ^ (3 * (2 * α - 1)) := mul_left_cancel₀ hK h
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow hR1, Real.log_rpow hR2] at h2
  have h3 : (3 * (2 * α - 1)) * (Real.log R1 - Real.log R2) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exfalso
    apply hne
    have h5 : Real.log R1 = Real.log R2 := by linarith
    calc R1 = Real.exp (Real.log R1) := (Real.exp_log hR1).symm
      _ = Real.exp (Real.log R2) := by rw [h5]
      _ = R2 := Real.exp_log hR2

/-- Eq. (14.7.12): with `α = 1/2` the bracket of (14.7.10) is `(3γ − 1)/((γ + 1)²(γ − 1))`. -/
theorem chernyi_half_bracket {γ : ℝ} (hγ : 1 < γ) :
    2 / (γ + 1) ^ 2 + 2 * (1 / 2) / (γ ^ 2 - 1) = (3 * γ - 1) / ((γ + 1) ^ 2 * (γ - 1)) := by
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  field_simp_ring

/-- Eq. (14.7.12): `c = [3/(4π) · (γ − 1)(γ + 1)²/(3γ − 1)]^{1/2}(E/ρ₁)^{1/2}`, in squared form. -/
theorem chernyi_constant {γ ρ1 c E : ℝ} (hγ : 1 < γ) (hρ1 : ρ1 ≠ 0)
    (hE : E = 4 * π / 3 * ρ1 * c ^ 2 * ((3 * γ - 1) / ((γ + 1) ^ 2 * (γ - 1)))) :
    c ^ 2 = 3 / (4 * π) * ((γ - 1) * (γ + 1) ^ 2 / (3 * γ - 1)) * (E / ρ1) := by
  have hπ := Real.pi_ne_zero
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have h3 : 3 * γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < 3 * γ - 1).ne'
  rw [hE]
  field_simp_ring

/-- Eq. (14.7.13): with `α = 1/2`, `D = cR_s^{−3/2}` and
`E = [4π/3 · (3γ − 1)/((γ − 1)(γ + 1)²)] ρ₁D²R_s³`. -/
theorem blast_energy_relation {γ ρ1 c E D R : ℝ} (hR : 0 < R) (hγ : 1 < γ)
    (hE : E = 4 * π / 3 * ρ1 * c ^ 2 * ((3 * γ - 1) / ((γ + 1) ^ 2 * (γ - 1))))
    (hD : D = c * R ^ (-(3 / 2) : ℝ)) :
    E = 4 * π / 3 * ((3 * γ - 1) / ((γ - 1) * (γ + 1) ^ 2)) * ρ1 * D ^ 2 * R ^ 3 := by
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hDR : D ^ 2 * R ^ 3 = c ^ 2 := by
    rw [hD, mul_pow, ← Real.rpow_natCast (R ^ (-(3 / 2) : ℝ)) 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R 3, mul_assoc, ← Real.rpow_add hR,
      show (-(3 / 2) : ℝ) * ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero, mul_one]
  rw [hE]
  linear_combination (norm := field_simp_ring)
    (-(4 * π / 3 * ((3 * γ - 1) / ((γ - 1) * (γ + 1) ^ 2)) * ρ1)) * hDR

/-- After Eq. (14.7.13): for `γ = 1.4` the coefficient `4π/3 · (3γ − 1)/((γ − 1)(γ + 1)²) = 50π/27`
is `5.8177…`, the book's 5.82. -/
theorem blast_energy_coefficient :
    5.817 < 4 * π / 3 * ((3 * (7 / 5 : ℝ) - 1) / ((7 / 5 - 1) * (7 / 5 + 1) ^ 2)) ∧
      4 * π / 3 * ((3 * (7 / 5 : ℝ) - 1) / ((7 / 5 - 1) * (7 / 5 + 1) ^ 2)) < 5.818 := by
  have e : 4 * π / 3 * ((3 * (7 / 5 : ℝ) - 1) / ((7 / 5 - 1) * (7 / 5 + 1) ^ 2)) = 50 / 27 * π := by
    ring
  rw [e]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- After Eq. (14.7.13): with `α = 1/2`, `R_s = (5ct/2)^{2/5}` and `D = cR_s^{−3/2} = c^{2/5}(5t/2)^{−3/5}`,
so `D ∝ c^{2/5} ∝ E^{1/5}` and the overpressure `p₂ ∝ D² ∝ E^{2/5}` at a given time. -/
theorem blast_velocity_energy {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    c * ((5 / 2 * c * t) ^ (2 / 5 : ℝ)) ^ (-(3 / 2) : ℝ) = c ^ (2 / 5 : ℝ) * (5 / 2 * t) ^ (-(3 / 5) : ℝ) := by
  have h1 : 0 < 5 / 2 * c * t := by positivity
  rw [← Real.rpow_mul h1.le, show (2 / 5 : ℝ) * (-(3 / 2)) = -(3 / 5) by norm_num,
    show 5 / 2 * c * t = c * (5 / 2 * t) by ring, Real.mul_rpow hc.le (by positivity)]
  rw [← mul_assoc]
  congr 1
  rw [show (2 / 5 : ℝ) = 1 + -(3 / 5) by norm_num, Real.rpow_add hc, Real.rpow_one]

/-! ### Section 14.8: direct detonation initiation -/

/-- Eq. (14.8.5): with `h = γp/((γ − 1)ρ) + λq_c` (14.5.20), `λ_u = 1` and `λ_b = 0`,
`h_b − h_u = −q_c + γ/(γ − 1) · (p_b/ρ_b − p_u/ρ_u)`. -/
theorem enthalpy_jump (γ pb ρb pu ρu qc : ℝ) :
    (γ / (γ - 1) * (pb / ρb) + 0 * qc) - (γ / (γ - 1) * (pu / ρu) + 1 * qc)
      = -qc + γ / (γ - 1) * (pb / ρb - pu / ρu) := by
  ring

/-- Eqs. (14.8.9)–(14.8.12): the curvature terms of the quasi-steady, quasi-planar spherical wave
are sources of the generic form (14.5.22)–(14.5.24) with `m = −2ρ(D − u)/R_s`,
`f = −2ρ(D − u)²/R_s` (so that `Dm − f = −2ρu(D − u)/R_s`, Eq. (14.8.10)) and, since
`d(h + u²/2)/dχ = 0` (14.8.11), `g = m(h + u²/2) − D²m/2 + Df`. -/
theorem curvature_sources {ρ u D Rs m f : ℝ} (hRs : Rs ≠ 0) (hm : m = -2 * ρ * (D - u) / Rs)
    (hf : f = -2 * ρ * (D - u) ^ 2 / Rs) :
    D * m - f = -2 * ρ * u * (D - u) / Rs := by
  rw [hm, hf]
  field_simp_ring

/-- Eq. (14.8.12): with these sources the thermicity (14.5.26) is
`Φ = −2(D − u)/R_s − (γ − 1)(u/a²) q_c dλ/dχ`. -/
theorem curvature_thermicity {γ ρ u a2 D h qc dlam Rs m f g : ℝ} (hρ : ρ ≠ 0) (ha2 : a2 ≠ 0)
    (hRs : Rs ≠ 0) (hm : m = -2 * ρ * (D - u) / Rs) (hf : f = -2 * ρ * (D - u) ^ 2 / Rs)
    (hg : g = m * (h + u ^ 2 / 2) - D ^ 2 * m / 2 + D * f) :
    thermicity γ ρ u a2 D h m f g qc dlam = -2 * (D - u) / Rs - (γ - 1) * u * qc * dlam / a2 := by
  rw [thermicity, hg, hm, hf]
  field_simp_ring

/-- Eq. (14.8.14): integrating `d(ρ̂û)/dχ̂ = −2ρ̂(D̂ − û)` (Eq. (14.8.9) in nondimensional form)
from the shock, where `ρ̂ = 1` and `û = D̂`, to the end `ℓ̂` of the structure (the end states
(14.8.13)) gives
`ρ̂_bû_b = D̂ − 2∫₀^ℓ̂ ρ̂(D̂ − û) dχ̂`. -/
theorem curved_mass_integral {ρ u : ℝ → ℝ} {D l : ℝ}
    (hF : ∀ χ ∈ uIcc 0 l, HasDerivAt (fun χ => ρ χ * u χ) (-2 * (ρ χ * (D - u χ))) χ)
    (hc : ContinuousOn (fun χ => ρ χ * (D - u χ)) (uIcc 0 l)) (h0 : ρ 0 = 1) (hu0 : u 0 = D) :
    ρ l * u l = D - 2 * ∫ χ in (0 : ℝ)..l, ρ χ * (D - u χ) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuousOn_const.mul hc).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, h0, hu0] at hint
  linear_combination -hint

/-- Eq. (14.8.15): integrating `d(γρ̂û² + p̂)/dχ̂ = −2γρ̂û(D̂ − û)` (Eq. (14.8.10) divided by `p_u`)
from the shock state `ρ̂ = p̂ = 1`, `û = D̂` gives
`γρ̂_bû_b² + p̂_b = (γD̂² + 1) − 2γ∫₀^ℓ̂ ρ̂û(D̂ − û) dχ̂`. (The book prints `γD̂² − 1`; see the corrigendum in
the README.) -/
theorem curved_momentum_integral {ρ u p : ℝ → ℝ} {γ D l : ℝ}
    (hF : ∀ χ ∈ uIcc 0 l, HasDerivAt (fun χ => γ * ρ χ * u χ ^ 2 + p χ)
      (-2 * γ * (ρ χ * u χ * (D - u χ))) χ)
    (hc : ContinuousOn (fun χ => ρ χ * u χ * (D - u χ)) (uIcc 0 l)) (h0 : ρ 0 = 1)
    (hu0 : u 0 = D) (hp0 : p 0 = 1) :
    γ * ρ l * u l ^ 2 + p l = (γ * D ^ 2 + 1) - 2 * γ * ∫ χ in (0 : ℝ)..l, ρ χ * u χ * (D - u χ) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuousOn_const.mul hc).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, h0, hu0, hp0] at hint
  linear_combination -hint

/-- Eq. (14.8.16): `h + u²/2` is conserved across the structure (14.8.11); with the enthalpy jump
(14.8.5), `p̂ = p/p_u`, `ρ̂ = ρ/ρ_u`, `û = u/a_u` (`a_u² = γp_u/ρ_u`) and
`q̂_c = q_cρ_u/p_u = q_cγ/(c_p(γ − 1)T_u)`, this is
`γ/(γ − 1) · p̂_b/ρ̂_b + γû_b²/2 = γ/(γ − 1) + γD̂²/2 + q̂_c`. -/
theorem curved_energy {γ ub D qc pb ρb pu ρu hb hu : ℝ} (hγ1 : γ - 1 ≠ 0) (hγ : γ ≠ 0)
    (hpu : pu ≠ 0) (hρu : ρu ≠ 0) (hρb : ρb ≠ 0)
    (hen : hb + ub ^ 2 / 2 = hu + D ^ 2 / 2)
    (hjump : hb - hu = -qc + γ / (γ - 1) * (pb / ρb - pu / ρu)) :
    γ / (γ - 1) * ((pb / pu) / (ρb / ρu)) + 1 / 2 * γ * (ub ^ 2 / (γ * pu / ρu))
      = γ / (γ - 1) + 1 / 2 * γ * (D ^ 2 / (γ * pu / ρu)) + qc * ρu / pu := by
  linear_combination (norm := field_simp_ring) (ρu / pu) * hen - (ρu / pu) * hjump

/-- Eqs. (14.8.17)–(14.8.18): in the square-wave model the induction zone has `ρ̂ = ρ̂_N` and
`ρ̂û = D̂` (the planar result), so `∫₀^ℓ̂ ρ̂(D̂ − û) = D̂(ρ̂_N − 1)ℓ̂` and
`∫₀^ℓ̂ ρ̂û(D̂ − û) = D̂²(1 − 1/ρ̂_N)ℓ̂`; with the strong-shock `ρ̂_N = (γ + 1)/(γ − 1)` the curvature
terms are `4D̂ℓ̂/(γ − 1)` and `4D̂²ℓ̂/(γ + 1)`. -/
theorem square_wave_integrals {ρ u : ℝ → ℝ} {D ρN l γ : ℝ} (hγ : 1 < γ)
    (hρ : ∀ χ ∈ uIcc 0 l, ρ χ = ρN) (hflux : ∀ χ ∈ uIcc 0 l, ρ χ * u χ = D)
    (hN : ρN = (γ + 1) / (γ - 1)) :
    2 * ∫ χ in (0 : ℝ)..l, ρ χ * (D - u χ) = 4 / (γ - 1) * D * l ∧
      2 * ∫ χ in (0 : ℝ)..l, ρ χ * u χ * (D - u χ) = 4 / (γ + 1) * D ^ 2 * l := by
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hρN : ρN ≠ 0 := by rw [hN]; exact div_ne_zero hγp hγm
  have e1 : ∫ χ in (0 : ℝ)..l, ρ χ * (D - u χ) = ∫ _ in (0 : ℝ)..l, (ρN * D - D) := by
    refine intervalIntegral.integral_congr fun χ hχ => ?_
    show ρ χ * (D - u χ) = ρN * D - D
    rw [mul_sub, hflux χ hχ, hρ χ hχ]
  have e2 : ∫ χ in (0 : ℝ)..l, ρ χ * u χ * (D - u χ) = ∫ _ in (0 : ℝ)..l, (D * D - D * (D / ρN)) := by
    refine intervalIntegral.integral_congr fun χ hχ => ?_
    show ρ χ * u χ * (D - u χ) = D * D - D * (D / ρN)
    have hu : u χ = D / ρN := by
      rw [eq_div_iff hρN, mul_comm, ← hρ χ hχ]
      exact hflux χ hχ
    rw [hflux χ hχ, hu]
    ring
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul, hN]
  constructor <;> field_simp_ring

/-- Eqs. (14.8.19)–(14.8.20): at the sonic (CJ) end of the structure `u_b = a_b`, so
`p̂_b/ρ̂_b = û_b²`; then (14.8.15) with (14.8.18) gives `(γ + 1)ρ̂_bû_b² = (γD̂² + 1) − 4γD̂²ℓ̂/(γ + 1)`
and (14.8.16) gives `(γ + 1)/(2(γ − 1)) û_b² = 1/(γ − 1) + D̂²/2 + q̂_c/γ`. -/
theorem sonic_burned_state {γ ρb ub pb D l qc : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hρb : ρb ≠ 0)
    (hsonic : pb / ρb = ub ^ 2)
    (h15 : γ * ρb * ub ^ 2 + pb = (γ * D ^ 2 + 1) - γ * (4 / (γ + 1) * D ^ 2 * l))
    (h16 : γ / (γ - 1) * (pb / ρb) + 1 / 2 * γ * ub ^ 2 = γ / (γ - 1) + 1 / 2 * γ * D ^ 2 + qc) :
    (γ + 1) * ρb * ub ^ 2 = (γ * D ^ 2 + 1) - 4 * γ / (γ + 1) * D ^ 2 * l ∧
      (γ + 1) / (2 * (γ - 1)) * ub ^ 2 = 1 / (γ - 1) + 1 / 2 * D ^ 2 + qc / γ := by
  have hpb : pb = ρb * ub ^ 2 := by
    rw [div_eq_iff hρb] at hsonic
    linear_combination hsonic
  constructor
  · rw [hpb] at h15
    linear_combination h15
  · rw [hsonic] at h16
    linear_combination (norm := field_simp_ring) (1 / γ) * h16

/-- Before Eq. (14.8.21): dividing `(γ + 1)ρ̂_bû_b² = γD̂²(1 − aℓ̂)` by `ρ̂_bû_b = D̂(1 − bℓ̂)`
(the large-`D̂` forms of (14.8.19) and (14.8.14), `a = 4/(γ + 1)`, `b = 4/(γ − 1)`) gives
`(γ + 1)û_b = γD̂(1 − aℓ̂)/(1 − bℓ̂)`; and `(1 − aℓ̂)/(1 − bℓ̂) = 1 + (b − a)ℓ̂ + b(b − a)ℓ̂²/(1 − bℓ̂)`
exactly, with `b − a = 8/(γ² − 1)`, which yields the factor `(1 + 8ℓ̂/(γ² − 1))²` of (14.8.21) to
first order. -/
theorem curved_velocity_quotient {γ ρb ub D a b l : ℝ} (hD : D ≠ 0) (hbl : 1 - b * l ≠ 0)
    (h19 : (γ + 1) * ρb * ub ^ 2 = γ * D ^ 2 * (1 - a * l)) (h14 : ρb * ub = D * (1 - b * l)) :
    (γ + 1) * ub = γ * D * ((1 - a * l) / (1 - b * l)) ∧
      (1 - a * l) / (1 - b * l) = 1 + (b - a) * l + b * (b - a) * l ^ 2 / (1 - b * l) := by
  constructor
  · rw [← mul_div_assoc, eq_div_iff hbl]
    have h : D * ((γ + 1) * ub * (1 - b * l) - γ * D * (1 - a * l)) = 0 := by
      linear_combination h19 - (γ + 1) * ub * h14
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hD
    · linear_combination h1
  · field_simp_ring

theorem eight_over_gamma_sq {γ : ℝ} (hγ : 1 < γ) : 4 / (γ - 1) - 4 / (γ + 1) = 8 / (γ ^ 2 - 1) := by
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  field_simp_ring

/-- Eq. (14.8.22): at leading order (`ℓ̂ = 0`), (14.8.21) reads
`γ²D̂²/(2(γ² − 1)) = 1/(γ − 1) + D̂²/2 + q̂_c/γ`, that is,
`D̂_CJ² = 2(γ + 1) + 2(γ² − 1)q̂_c/γ`. (The book prints `D̂_CJ` on the left; see the corrigendum in
the README.) -/
theorem cj_mach_leading {γ D q : ℝ} (hγ : 1 < γ) :
    γ ^ 2 / (2 * (γ ^ 2 - 1)) * D ^ 2 = 1 / (γ - 1) + 1 / 2 * D ^ 2 + q / γ ↔
      D ^ 2 = 2 * (γ + 1) + 2 * (γ ^ 2 - 1) * q / γ := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγp : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  constructor
  · intro h
    linear_combination (norm := field_simp_ring) (2 * (γ ^ 2 - 1)) * h
  · intro h
    linear_combination (norm := field_simp_ring) (1 / (2 * (γ ^ 2 - 1))) * h

/-- The residual of Eq. (14.8.21) with `D̂ = D̂_CJ(1 − Δ)`. -/
noncomputable def curvatureResidual (γ q D Δ l : ℝ) : ℝ :=
  γ ^ 2 / (2 * (γ ^ 2 - 1)) * D ^ 2 * (1 - Δ) ^ 2 * (1 + 8 / (γ ^ 2 - 1) * l) ^ 2
    - (1 / (γ - 1) + D ^ 2 * (1 - Δ) ^ 2 / 2 + q / γ)

/-- Eq. (14.8.23): with `D̂_CJ` from (14.8.22) in its corrected form
`D̂_CJ² = 2(γ + 1) + 2(γ² − 1)q̂_c/γ` (`cj_mach_leading`), the residual of (14.8.21) is
`(D̂_CJ²/(γ² − 1))(8γ²ℓ̂/(γ² − 1) − Δ)` plus terms of second order in `(Δ, ℓ̂)`; the first-order
balance is `Δ = 8γ²ℓ̂/(γ² − 1)`. -/
theorem curvature_residual_expansion {γ q D Δ l : ℝ} (hγ : 1 < γ)
    (hD2 : D ^ 2 = 2 * (γ + 1) + 2 * (γ ^ 2 - 1) * q / γ) :
    curvatureResidual γ q D Δ l
      = D ^ 2 / (γ ^ 2 - 1) * (8 * γ ^ 2 * l / (γ ^ 2 - 1) - Δ)
        + (D ^ 2 * Δ ^ 2 / (2 * (γ ^ 2 - 1)) + γ ^ 2 * D ^ 2 / (2 * (γ ^ 2 - 1))
          * ((1 - Δ) ^ 2 * (2 * (8 / (γ ^ 2 - 1)) * l + (8 / (γ ^ 2 - 1)) ^ 2 * l ^ 2)
            - 2 * (8 / (γ ^ 2 - 1)) * l)) := by
  have hγ0 : γ ≠ 0 := (by linarith : (0 : ℝ) < γ).ne'
  have hγm : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  rw [curvatureResidual]
  linear_combination (norm := field_simp_ring) (1 / (2 * (γ ^ 2 - 1))) * hD2

/-- Eqs. (14.8.24)–(14.8.25): `ℓ_ig/ℓ_{ig,CJ} = e^{T_a/T_N}/e^{T_a/T_{N,CJ}}
= exp(T_a(T_{N,CJ} − T_N)/(T_NT_{N,CJ}))`, and with `T_N ∝ D̂²`, `D̂ = D̂_CJ(1 − Δ)`,
`(T_{N,CJ} − T_N)/T_{N,CJ} = 2Δ − Δ² ≈ 2Δ`. -/
theorem induction_ratio {Ta TN TNcj K D Dcj Δ : ℝ} (hTN : TN ≠ 0) (hTNcj : TNcj ≠ 0)
    (hK : K ≠ 0) (hDcj : Dcj ≠ 0) (h1 : TN = K * D ^ 2) (h2 : TNcj = K * Dcj ^ 2)
    (hD : D = Dcj * (1 - Δ)) :
    Real.exp (Ta / TN) / Real.exp (Ta / TNcj) = Real.exp (Ta * (TNcj - TN) / (TN * TNcj)) ∧
      (TNcj - TN) / TNcj = 2 * Δ - Δ ^ 2 := by
  constructor
  · rw [← Real.exp_sub]
    congr 1
    field_simp_ring
  · rw [h1, h2, hD]
    field_simp_ring

/-- Eq. (14.8.27): eliminating `ℓ̂_ig = ℓ_{ig,CJ}e^{2βΔ}/R_s` ((14.8.26), corrected; the book
prints `≈ 2βΔ`, see the corrigendum in the README) from `Δ = 8γ²ℓ̂_ig/(γ² − 1)` (14.8.23) gives
`(2βΔ)e^{−2βΔ} = K` with `K = 16βγ²ℓ_{ig,CJ}/((γ² − 1)R_s)`. -/
theorem quenching_relation {β Δ γ l Rs : ℝ} (hγ : 1 < γ) (hRs : Rs ≠ 0)
    (hΔ : Δ = 8 * γ ^ 2 / (γ ^ 2 - 1) * (l * Real.exp (2 * β * Δ)) / Rs) :
    2 * β * Δ * Real.exp (-(2 * β * Δ)) = 16 * β * γ ^ 2 * l / ((γ ^ 2 - 1) * Rs) := by
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have e : Real.exp (2 * β * Δ) * Real.exp (-(2 * β * Δ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨Ep, hEp⟩ : ∃ E, E = Real.exp (2 * β * Δ) := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ E, E = Real.exp (-(2 * β * Δ)) := ⟨_, rfl⟩
  rw [← hEp] at hΔ e
  rw [← hEm] at e ⊢
  linear_combination (norm := field_simp_ring) (2 * β * Em) * hΔ
    + (16 * β * γ ^ 2 * l / ((γ ^ 2 - 1) * Rs)) * e

/-- Eq. (14.8.28): `xe^{−x} ≤ e^{−1}`, with equality only at `x = 1`; hence there is no solution of
(14.8.27) for `K > K_cr = e^{−1}`, and at the turning point `(2βΔ)_cr = 1`, `Δ_cr = 1/(2β)`. -/
theorem quenching_turning_point (x : ℝ) :
    x * Real.exp (-x) ≤ Real.exp (-1) ∧ (x * Real.exp (-x) = Real.exp (-1) ↔ x = 1) :=
  ⟨LawCP.Limit.mul_exp_neg_le x, LawCP.Limit.mul_exp_neg_eq_iff⟩

/-- Figure 14.8.1: for `0 < K < e^{−1}` the C-curve `xe^{−x} = K` has two solutions, one on the
lower branch `0 < x < 1` (the physical one, which tends to the CJ solution as `K → 0`) and one on
the upper branch `x > 1`. -/
theorem quenching_dual_solutions {K : ℝ} (hK0 : 0 < K) (hK : K < Real.exp (-1)) :
    (∃ x ∈ Ioo (0 : ℝ) 1, x * Real.exp (-x) = K) ∧ ∃ x, 1 < x ∧ x * Real.exp (-x) = K := by
  have hcont : Continuous fun x : ℝ => x * Real.exp (-x) := by fun_prop
  constructor
  · have hmem : K ∈ Ioo ((fun x : ℝ => x * Real.exp (-x)) 0) ((fun x : ℝ => x * Real.exp (-x)) 1) := by
      rw [Set.mem_Ioo]
      refine ⟨?_, ?_⟩
      · show 0 * Real.exp (-0) < K
        rw [zero_mul]
        exact hK0
      · show K < 1 * Real.exp (-1)
        rw [one_mul]
        exact hK
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo zero_le_one hcont.continuousOn hmem
    exact ⟨x, hx, hfx⟩
  · have hlim : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hev : ∀ᶠ x in atTop, x * Real.exp (-x) < K ∧ 1 < x :=
      (hlim.eventually (gt_mem_nhds hK0)).and (eventually_gt_atTop (1 : ℝ))
    obtain ⟨M, hMK, hM1⟩ := hev.exists
    have hmem : K ∈ Ioo ((fun x : ℝ => x * Real.exp (-x)) M) ((fun x : ℝ => x * Real.exp (-x)) 1) := by
      rw [Set.mem_Ioo]
      refine ⟨hMK, ?_⟩
      · show K < 1 * Real.exp (-1)
        rw [one_mul]
        exact hK
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hM1.le hcont.continuousOn hmem
    exact ⟨x, hx.1, hfx⟩

/-- Eq. (14.8.29): at the turning point `K = e^{−1}`, so
`R_{s,cr}/ℓ_{ig,CJ} = 16eβγ²/(γ² − 1)`. -/
theorem critical_radius {β γ l Rs : ℝ} (hγ : 1 < γ) (hRs : Rs ≠ 0) (hl : l ≠ 0)
    (h : Real.exp (-1) = 16 * β * γ ^ 2 * l / ((γ ^ 2 - 1) * Rs)) :
    Rs / l = 16 * Real.exp 1 * β * γ ^ 2 / (γ ^ 2 - 1) := by
  have hg2 : γ ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < γ ^ 2 - 1).ne'
  have e : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨E1, hE1⟩ : ∃ E, E = Real.exp 1 := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ E, E = Real.exp (-1) := ⟨_, rfl⟩
  rw [← hE1, ← hEm] at e
  rw [← hEm] at h
  rw [← hE1]
  linear_combination (norm := field_simp_ring) (E1 * Rs / l) * h - (Rs / l) * e

/-- After Eq. (14.8.29): for `γ = 1.4` the factor `16eγ²/(γ² − 1) = 98e/3 ≈ 88.8` ("about 90"). -/
theorem critical_radius_coefficient :
    88.7 < 16 * Real.exp 1 * (7 / 5 : ℝ) ^ 2 / ((7 / 5) ^ 2 - 1) ∧
      16 * Real.exp 1 * (7 / 5 : ℝ) ^ 2 / ((7 / 5) ^ 2 - 1) < 88.9 := by
  have e : 16 * Real.exp 1 * (7 / 5 : ℝ) ^ 2 / ((7 / 5) ^ 2 - 1) = 98 / 3 * Real.exp 1 := by ring
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- Eqs. (14.8.1) and (14.8.30): with `E_j = k_jρ₁D_CJ²R^{j+1}` (Eq. (14.7.13) for `j = 2`),
the Zel'dovich energy uses `R = ℓ_ig`; the curvature-limited energy uses `R_{s,cr} = Fℓ_ig` with
`F = 8jeβγ²/(γ² − 1)`, which is larger by the factor `F^{j+1}`. -/
theorem critical_energy_ratio (k ρ1 D F l : ℝ) (j : ℕ) :
    k * ρ1 * D ^ 2 * (F * l) ^ (j + 1) = F ^ (j + 1) * (k * ρ1 * D ^ 2 * l ^ (j + 1)) := by
  rw [mul_pow]
  ring

end LawCP.Supersonic
