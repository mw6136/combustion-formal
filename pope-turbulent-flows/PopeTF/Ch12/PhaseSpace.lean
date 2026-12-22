import PopeTF.Ch12.Supplement

/-!
# PDF methods in phase space (Pope, Chapter 12)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

A PDF transport equation is a linear partial differential equation in physical space `x`, time
`t` and the velocity sample space `V`. Its moment equations follow by multiplying by a
polynomial in `V` and integrating over velocity space. These derivations use only the product
rule, `∂Vⱼ/∂Vᵢ = δᵢⱼ`, the commutation of the derivatives, and `∫ ∂(·)/∂Vᵢ dV = 0` for PDFs that
decay at large `|V|` (Exercise 12.1). `PhaseCalculus` packages exactly these facts, so each
moment equation below is a theorem for every PDF equation of the stated form.

## Main results

* `PhaseCalculus` — derivatives in `(x, t)` and in `V`, the coordinates `Vᵢ`, and the velocity
  integral `I f = ∫ f dV`.
* `integrable_limit_zero` — Eqs. (12.11)–(12.13): an integrable radial profile with a limit has
  limit zero, so the surface terms `Qᵢⱼ` vanish.
* `I_ibp` — Eqs. (12.10), (12.14)–(12.15): integration by parts in velocity space.
* `I_V_dv` — Eq. (12.14) with `B = Vⱼ`: `∫ Vⱼ ∂h/∂Vᵢ dV = −δᵢⱼ ∫ h dV`.
* `I_uu_dvdv_sum` — Exercise 12.5, Eqs. (12.23)–(12.24): the first and second velocity moments
  of `∂²(gHᵢⱼ)/∂vᵢ∂vⱼ`.
* `fluct` — Eq. (12.16): the sample-space velocity fluctuation `vᵢ = Vᵢ − ⟨Uᵢ⟩`.
* `I_fluct` — Eq. (12.18): the fluctuation has zero mean.
* `convection_identity` — Eq. (12.17): the convection term splits into mean convection,
  turbulent transport and (after integration) production.
* `glm_homogeneous_forms` — Eqs. (12.27), (12.49)–(12.50), (12.63): three equivalent forms of
  the drift and production terms of the GLM equation in homogeneous turbulence.
* `slm_drift` — Eq. (12.35): the drift term of the simplified Langevin model, `α ∂(gvᵢ)/∂vᵢ`.
* `glm_flux_form` — Eqs. (12.119)–(12.121): the GLM equation has the form of the PDF equation of
  a deterministic model.
* `fpOp` — the Fokker–Planck operator of Eqs. (12.214), (12.221).
* `position_density` — Eqs. (12.214), (12.218)–(12.219), Exercise 12.37: the conservation
  equation of the particle-position density.
* `position_density_mean` — Eqs. (12.217)–(12.219): the position-density equation in terms of
  the conditional mean velocity `⟨U*ᵢ|x⟩`.
* `uniform_density_continuity` — Eqs. (12.210)–(12.211), (12.215), (12.217): a uniform and
  constant particle-position density makes the particle mean velocity solenoidal.
* `conditional_pdf_eq` — Exercise 12.38, Eq. (12.220): the equation of the joint PDF written as
  `f*_L = f*_X f*`.
* `conditional_fp` — Eq. (12.221): for a uniform and constant position density, the conditional
  velocity PDF obeys the same Fokker–Planck equation as the joint PDF.
* `mean_momentum` — Eqs. (12.222)–(12.223): the particle mean-momentum equation.
* `glm_mean_drift` — Eqs. (12.223), (12.225), (12.228), Exercise 12.40: the conditional mean of
  the generalized Langevin drift is `Āⱼ`.
* `particle_pressure_poisson` — Eqs. (12.224)–(12.227): the Poisson equation for the particle
  pressure. Together with `mean_momentum` and `glm_mean_drift`, this covers observation (i)
  following Eq. (12.27).
* `glm_reynolds_stress` — Eqs. (12.57), (12.117), (12.228)–(12.229), Exercises 12.25 and 12.40:
  the Reynolds-stress equation implied by the generalized Langevin model.
* `viscous_mean_momentum` — Eqs. (12.274), (12.282), Exercises 12.50–12.51: with molecular
  diffusion of the particle positions, the first moment is the Reynolds equation including the
  viscous term.
-/

noncomputable section

namespace PopeTF.Ch12

open Filter Topology MeasureTheory

/-- A *phase-space calculus*. `F` is a commutative `ℝ`-algebra of functions of `(V, x, t)`
with the derivatives `∂/∂t`, `∂/∂xᵢ` (the parent `FieldCalculus`), the sample-space
derivatives `dv i = ∂/∂Vᵢ`, the coordinate functions `V i`, and integration over velocity space
`I f = ∫ f dV`. The axioms are the facts used in deriving moment equations:

* `∂Vⱼ/∂Vᵢ = δᵢⱼ`, and `Vⱼ` does not depend on `x` or `t`;
* sample-space derivatives commute with `∂/∂xⱼ` and `∂/∂t`;
* `∫ ∂f/∂Vᵢ dV = 0` (Gauss's theorem for functions that decay at large `|V|`, Exercise 12.1);
* `∫ c f dV = c ∫ f dV` when `c` does not depend on `V`; the integral does not depend on `V`;
  and integration over `V` commutes with `∂/∂xᵢ` and `∂/∂t`.

A model is the algebra of sums `p + s`, with `p` a polynomial in `V` and `s` rapidly decreasing
in `V`, both depending smoothly on `(x, t)`, and `I (p + s) = ∫ s dV`. -/
structure PhaseCalculus (F : Type*) [CommRing F] [Algebra ℝ F] extends FieldCalculus F where
  /-- The sample-space derivatives `∂/∂Vᵢ`. -/
  dv : Fin 3 → Derivation ℝ F F
  /-- The sample-space coordinates `Vᵢ`. -/
  V : Fin 3 → F
  dv_V : ∀ i j, dv i (V j) = cst (kd i j)
  dx_V : ∀ i j, dx i (V j) = 0
  dt_V : ∀ j, dt (V j) = 0
  dv_dx : ∀ i j f, dv i (dx j f) = dx j (dv i f)
  dv_dt : ∀ i f, dv i (dt f) = dt (dv i f)
  /-- Integration over velocity space, `f ↦ ∫ f dV`. -/
  I : F →ₗ[ℝ] F
  I_dv : ∀ i f, I (dv i f) = 0
  I_mul : ∀ c f, (∀ i, dv i c = 0) → I (c * f) = c * I f
  dv_I : ∀ i f, dv i (I f) = 0
  I_dx : ∀ i f, I (dx i f) = dx i (I f)
  I_dt : ∀ f, I (dt f) = dt (I f)

/-- The substitution rule `∑ₖ δₖⱼ Yₖ = Yⱼ` for fields. -/
theorem sum_cst_kd_mul {F : Type*} [CommRing F] [Algebra ℝ F] (j : Fin 3) (Y : Fin 3 → F) :
    ∑ k, (cst (kd k j) : F) * Y k = Y j := by
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- Eqs. (12.11)–(12.13): if `g ≥ 0` is integrable over `(0, ∞)` — as
`V ↦ 4πV²{f|A|}_S(V)` is when the mean `⟨|A|⟩ = ∫₀^∞ 4πV²{f|A|}_S dV` exists — and `g(V)` has a
limit as `V → ∞`, then the limit is zero. Hence the bound `|Qᵢⱼ| ≤ lim 4πV²{f|A|}_S` gives
`Qᵢⱼ = 0`. -/
theorem integrable_limit_zero (g : ℝ → ℝ) (L : ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hL : Tendsto g atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  have hpos : 0 < |L| / 2 := by have := abs_pos.mpr hne; positivity
  have hev : ∀ᶠ V in atTop, |L| / 2 < |g V| :=
    hL.abs.eventually (lt_mem_nhds (by linarith [abs_pos.mpr hne]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsub : Set.Ioi (max N 0) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (le_max_right N 0)
  have hint : IntegrableOn (fun _ => |L| / 2) (Set.Ioi (max N 0)) := by
    refine Integrable.mono' (hg.mono_set hsub).norm aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (fun V hV => ?_))
    show ‖|L| / 2‖ ≤ ‖g V‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    exact (hN V (le_trans (le_max_left N 0) (Set.mem_Ioi.mp hV).le)).le
  rcases integrableOn_const.1 hint with h | h
  · linarith
  · rw [Real.volume_Ioi] at h
    exact absurd h (lt_irrefl _)

namespace PhaseCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (P : PhaseCalculus F)

/-- `c` does not depend on the sample-space variable `V`. -/
def VInd (c : F) : Prop := ∀ i, P.dv i c = 0

theorem vind_cst (a : ℝ) : P.VInd (cst a) := fun i => Derivation.map_algebraMap (P.dv i) a

theorem vind_I (f : F) : P.VInd (P.I f) := fun i => P.dv_I i f

theorem vind_add {a b : F} (ha : P.VInd a) (hb : P.VInd b) : P.VInd (a + b) := fun i => by
  rw [map_add, ha i, hb i, add_zero]

theorem vind_neg {a : F} (ha : P.VInd a) : P.VInd (-a) := fun i => by
  rw [map_neg, ha i, neg_zero]

theorem vind_mul {a b : F} (ha : P.VInd a) (hb : P.VInd b) : P.VInd (a * b) := fun i => by
  rw [Derivation.leibniz, ha i, hb i, smul_zero, smul_zero, add_zero]

theorem vind_dx {a : F} (ha : P.VInd a) (j : Fin 3) : P.VInd (P.dx j a) := fun i => by
  rw [P.dv_dx, ha i, map_zero]

theorem vind_dt {a : F} (ha : P.VInd a) : P.VInd (P.dt a) := fun i => by
  rw [P.dv_dt, ha i, map_zero]

/-! ### Integration by parts in velocity space -/

/-- Eqs. (12.10), (12.14)–(12.15): integration by parts in velocity space,
`∫ p ∂h/∂Vᵢ dV = −∫ (∂p/∂Vᵢ) h dV`; e.g. `∫ B ∂(fA)/∂Vᵢ dV = −⟨A B,ᵢ⟩`. -/
theorem I_ibp (i : Fin 3) (p h : F) : P.I (p * P.dv i h) = -P.I (P.dv i p * h) := by
  have e := P.I_dv i (p * h)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at e
  rw [mul_comm (P.dv i p) h]
  linear_combination e

/-- The product rule under the velocity integral, for `∂/∂xⱼ`. -/
theorem I_mul_dx (j : Fin 3) (w f : F) :
    P.I (w * P.dx j f) = P.dx j (P.I (w * f)) - P.I (f * P.dx j w) := by
  rw [← P.I_dx, FieldCalculus.dx_mul, map_add]
  ring

/-- The product rule under the velocity integral, for `∂/∂t`. -/
theorem I_mul_dt (w f : F) : P.I (w * P.dt f) = P.dt (P.I (w * f)) - P.I (f * P.dt w) := by
  rw [← P.I_dt, FieldCalculus.dt_mul, map_add]
  ring

/-- Eq. (12.14) with `B = Vⱼ`: `∫ Vⱼ ∂h/∂Vᵢ dV = −δᵢⱼ ∫ h dV`. -/
theorem I_V_dv (j i : Fin 3) (h : F) : P.I (P.V j * P.dv i h) = -(cst (kd i j) * P.I h) := by
  rw [P.I_ibp, P.dv_V, P.I_mul _ _ (P.vind_cst _)]

/-! ### Velocity fluctuations and their moments -/

/-- Eq. (12.16): the sample-space velocity fluctuation `vᵢ = Vᵢ − ⟨Uᵢ⟩`. -/
def fluct (Ub : Fin 3 → F) (l : Fin 3) : F := P.V l - Ub l

/-- The second moments `⟨uᵢuⱼ⟩ = ∫ vᵢvⱼ f dV`. -/
def mom2 (Ub : Fin 3 → F) (f : F) (i j : Fin 3) : F := P.I (P.fluct Ub i * P.fluct Ub j * f)

/-- The third moments `⟨uᵢuⱼuₖ⟩ = ∫ vᵢvⱼvₖ f dV`. -/
def mom3 (Ub : Fin 3 → F) (f : F) (i j k : Fin 3) : F :=
  P.I (P.fluct Ub i * P.fluct Ub j * P.fluct Ub k * f)

theorem mom2_symm (Ub : Fin 3 → F) (f : F) (i j : Fin 3) : P.mom2 Ub f i j = P.mom2 Ub f j i := by
  unfold mom2
  rw [mul_comm (P.fluct Ub i) (P.fluct Ub j)]

theorem dv_fluct (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (k l : Fin 3) :
    P.dv k (P.fluct Ub l) = cst (kd k l) := by
  rw [fluct, map_sub, P.dv_V, hU l k, sub_zero]

theorem dx_fluct (Ub : Fin 3 → F) (k l : Fin 3) : P.dx k (P.fluct Ub l) = -P.dx k (Ub l) := by
  rw [fluct, map_sub, P.dx_V, zero_sub]

theorem dt_fluct (Ub : Fin 3 → F) (l : Fin 3) : P.dt (P.fluct Ub l) = -P.dt (Ub l) := by
  rw [fluct, map_sub, P.dt_V, zero_sub]

/-- Eq. (12.18): if `∫ f dV = 1` and `⟨Uₗ⟩ = ∫ Vₗ f dV`, the fluctuation has zero mean,
`∫ vₗ f dV = 0`. -/
theorem I_fluct (Ub : Fin 3 → F) (f : F) (h1 : P.I f = 1) (hU : ∀ l, Ub l = P.I (P.V l * f))
    (l : Fin 3) : P.I (P.fluct Ub l * f) = 0 := by
  have hc : P.VInd (Ub l) := by rw [hU l]; exact P.vind_I _
  rw [fluct, sub_mul, map_sub, P.I_mul (Ub l) f hc, h1, mul_one, ← hU l, sub_self]

/-- Eq. (12.17): the convection term `Vᵢvⱼvₖ ∂f/∂xᵢ` is
`∂(Vᵢvⱼvₖf)/∂xᵢ + fVᵢ(vₖ ∂⟨Uⱼ⟩/∂xᵢ + vⱼ ∂⟨Uₖ⟩/∂xᵢ)`: mean convection and turbulent transport,
and (after integration) production. -/
theorem convection_identity (Ub : Fin 3 → F) (f : F) (i j k : Fin 3) :
    P.V i * P.fluct Ub j * P.fluct Ub k * P.dx i f
      = P.dx i (P.V i * P.fluct Ub j * P.fluct Ub k * f)
        + f * P.V i * (P.fluct Ub k * P.dx i (Ub j) + P.fluct Ub j * P.dx i (Ub k)) := by
  simp only [FieldCalculus.dx_mul, P.dx_fluct, P.dx_V]
  ring

theorem I_u_dv (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (l k : Fin 3) (h : F) :
    P.I (P.fluct Ub l * P.dv k h) = -(cst (kd k l) * P.I h) := by
  rw [P.I_ibp, P.dv_fluct Ub hU, P.I_mul _ _ (P.vind_cst _)]

theorem I_uu_dv (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (i j k : Fin 3) (h : F) :
    P.I (P.fluct Ub i * P.fluct Ub j * P.dv k h)
      = -(cst (kd k j) * P.I (P.fluct Ub i * h) + cst (kd k i) * P.I (P.fluct Ub j * h)) := by
  rw [P.I_ibp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, P.dv_fluct Ub hU, P.dv_fluct Ub hU,
    add_mul, map_add,
    show P.fluct Ub i * cst (kd k j) * h = cst (kd k j) * (P.fluct Ub i * h) by ring,
    show P.fluct Ub j * cst (kd k i) * h = cst (kd k i) * (P.fluct Ub j * h) by ring,
    P.I_mul _ _ (P.vind_cst _), P.I_mul _ _ (P.vind_cst _)]

theorem I_uu_dvdv (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (i j k : Fin 3) (h : F) :
    P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (P.dv k h))
      = 2 * (cst (kd k i) * cst (kd k j)) * P.I h := by
  rw [P.I_uu_dv Ub hU i j k, P.I_u_dv Ub hU i k, P.I_u_dv Ub hU j k]
  ring

/-- Exercise 12.5, Eqs. (12.23)–(12.24): `∫ vₖ ∂²(gHᵢⱼ)/∂vᵢ∂vⱼ dv = 0` and
`∫ vₖvₗ ∂²(gHᵢⱼ)/∂vᵢ∂vⱼ dv = ⟨Hₖₗ + Hₗₖ⟩` (here `H i j` stands for `gHᵢⱼ`). -/
theorem I_uu_dvdv_sum (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (k l : Fin 3)
    (H : Fin 3 → Fin 3 → F) :
    (∀ i j, P.I (P.fluct Ub k * P.dv i (P.dv j (H i j))) = 0)
      ∧ ∑ i, ∑ j, P.I (P.fluct Ub k * P.fluct Ub l * P.dv i (P.dv j (H i j)))
        = P.I (H k l) + P.I (H l k) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [P.I_u_dv Ub hU k i, P.I_dv, mul_zero, neg_zero]
  have e : ∀ i j, P.I (P.fluct Ub k * P.fluct Ub l * P.dv i (P.dv j (H i j)))
      = cst (kd j k) * (cst (kd i l) * P.I (H i j))
        + cst (kd j l) * (cst (kd i k) * P.I (H i j)) := by
    intro i j
    rw [P.I_uu_dv Ub hU k l i, P.I_u_dv Ub hU k j, P.I_u_dv Ub hU l j]
    ring
  simp only [e, Finset.sum_add_distrib, sum_cst_kd_mul]
  ring

theorem sum_I_uu_dv (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (i j : Fin 3) (h : Fin 3 → F) :
    ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (h k))
      = -(P.I (P.fluct Ub i * h j) + P.I (P.fluct Ub j * h i)) := by
  rw [Finset.sum_congr rfl (fun k _ => P.I_uu_dv Ub hU i j k (h k))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_cst_kd_mul]

theorem sum_I_uu_dv' (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (i j : Fin 3) (f : F)
    (a : Fin 3 → F) :
    ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (f * a k))
      = -(P.I (P.fluct Ub i * (f * a j)) + P.I (P.fluct Ub j * (f * a i))) :=
  P.sum_I_uu_dv Ub hU i j (fun k => f * a k)

theorem sum_I_uu_dvdv (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (i j : Fin 3) (h : F) :
    ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (P.dv k h)) = 2 * cst (kd i j) * P.I h := by
  rw [Finset.sum_congr rfl (fun k _ => P.I_uu_dvdv Ub hU i j k h)]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

theorem I_uu_dt (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (f : F)
    (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0) (i j : Fin 3) :
    P.I (P.fluct Ub i * P.fluct Ub j * P.dt f) = P.dt (P.mom2 Ub f i j) := by
  rw [P.I_mul_dt, FieldCalculus.dt_mul, P.dt_fluct, P.dt_fluct,
    show f * (P.fluct Ub i * -P.dt (Ub j) + P.fluct Ub j * -P.dt (Ub i))
      = -(P.dt (Ub j) * (P.fluct Ub i * f)) - P.dt (Ub i) * (P.fluct Ub j * f) by ring,
    map_sub, map_neg, P.I_mul _ _ (P.vind_dt (hU j)), P.I_mul _ _ (P.vind_dt (hU i)), h0, h0]
  simp only [mul_zero, neg_zero, sub_zero, mom2]

theorem I_V_fluct (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (f : F)
    (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0) (k l : Fin 3) :
    P.I (P.V k * P.fluct Ub l * f) = P.mom2 Ub f k l := by
  have e : P.V k * P.fluct Ub l * f
      = P.fluct Ub k * P.fluct Ub l * f + Ub k * (P.fluct Ub l * f) := by
    simp only [fluct]; ring
  rw [e, map_add, P.I_mul _ _ (hU k), h0 l, mul_zero, add_zero]
  rfl

theorem I_uu_V_dx (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (f : F)
    (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0) (i j k : Fin 3) :
    P.I (P.fluct Ub i * P.fluct Ub j * (P.V k * P.dx k f))
      = P.dx k (P.mom3 Ub f k i j) + Ub k * P.dx k (P.mom2 Ub f i j)
        + P.mom2 Ub f i j * P.dx k (Ub k)
        + (P.dx k (Ub j) * P.mom2 Ub f k i + P.dx k (Ub i) * P.mom2 Ub f k j) := by
  have e1 : P.fluct Ub i * P.fluct Ub j * (P.V k * P.dx k f)
      = P.V k * P.fluct Ub i * P.fluct Ub j * P.dx k f := by ring
  have e2 : P.I (P.V k * P.fluct Ub i * P.fluct Ub j * f)
      = P.mom3 Ub f k i j + Ub k * P.mom2 Ub f i j := by
    have e : P.V k * P.fluct Ub i * P.fluct Ub j * f
        = P.fluct Ub k * P.fluct Ub i * P.fluct Ub j * f
          + Ub k * (P.fluct Ub i * P.fluct Ub j * f) := by
      simp only [fluct]; ring
    rw [e, map_add, P.I_mul _ _ (hU k)]
    rfl
  have e3 : P.dx k (P.V k * P.fluct Ub i * P.fluct Ub j)
      = -(P.dx k (Ub j) * (P.V k * P.fluct Ub i)) - P.dx k (Ub i) * (P.V k * P.fluct Ub j) := by
    simp only [FieldCalculus.dx_mul, P.dx_fluct, P.dx_V]
    ring
  have e4 : P.I (f * P.dx k (P.V k * P.fluct Ub i * P.fluct Ub j))
      = -(P.dx k (Ub j) * P.mom2 Ub f k i) - P.dx k (Ub i) * P.mom2 Ub f k j := by
    rw [e3, show f * (-(P.dx k (Ub j) * (P.V k * P.fluct Ub i))
          - P.dx k (Ub i) * (P.V k * P.fluct Ub j))
        = -(P.dx k (Ub j) * (P.V k * P.fluct Ub i * f))
          - P.dx k (Ub i) * (P.V k * P.fluct Ub j * f) by ring,
      map_sub, map_neg, P.I_mul _ _ (P.vind_dx (hU j) k), P.I_mul _ _ (P.vind_dx (hU i) k),
      P.I_V_fluct Ub hU f h0 k i, P.I_V_fluct Ub hU f h0 k j]
  rw [e1, P.I_mul_dx, e2, e4, map_add, FieldCalculus.dx_mul]
  ring

theorem sum_I_uu_V_dx (Ub : Fin 3 → F) (hU : ∀ l, P.VInd (Ub l)) (f : F)
    (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0) (hc : ∑ k, P.dx k (Ub k) = 0) (i j : Fin 3) :
    ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * (P.V k * P.dx k f))
      = ∑ k, P.dx k (P.mom3 Ub f k i j) + ∑ k, Ub k * P.dx k (P.mom2 Ub f i j)
        + ∑ k, (P.dx k (Ub j) * P.mom2 Ub f k i + P.dx k (Ub i) * P.mom2 Ub f k j) := by
  rw [Finset.sum_congr rfl (fun k _ => P.I_uu_V_dx Ub hU f h0 i j k)]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hc, mul_zero, add_zero]

/-- The conditional mean of a drift of generalized-Langevin form
`aₙ = Āₙ + Gₙₗvₗ`: `∫ vₘ f aₙ dV = Gₙₗ⟨uₘuₗ⟩`. -/
theorem I_u_drift (Ub : Fin 3 → F) (f : F) (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0)
    (a Abar : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (hA : ∀ n, P.VInd (Abar n)) (hG : ∀ n l, P.VInd (G n l))
    (ha : ∀ n, a n = Abar n + ∑ l, G n l * P.fluct Ub l) (m n : Fin 3) :
    P.I (P.fluct Ub m * (f * a n)) = ∑ l, G n l * P.mom2 Ub f m l := by
  have e : P.fluct Ub m * (f * a n)
      = Abar n * (P.fluct Ub m * f) + ∑ l, G n l * (P.fluct Ub m * P.fluct Ub l * f) := by
    rw [ha n]
    simp only [Fin.sum_univ_three]
    ring
  rw [e, map_add, map_sum, P.I_mul _ _ (hA n), h0 m, mul_zero, zero_add]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [P.I_mul _ _ (hG n l)]
  rfl

/-! ### Homogeneous turbulence: forms of the GLM equation -/

/-- Eqs. (12.27), (12.49)–(12.50), (12.63): in homogeneous turbulence the drift and production
terms of the GLM equation for the PDF `g(v; t)` of the velocity fluctuation can be written in
three equivalent ways (given the mean continuity `∂⟨Uᵢ⟩/∂xᵢ = 0`; here `V` is the sample
variable `v`, `dU i j = ∂⟨Uᵢ⟩/∂xⱼ`, and the common diffusion term `½C₀ε ∂²g/∂vᵢ∂vᵢ` is omitted):
`vᵢ(∂⟨Uⱼ⟩/∂xᵢ)∂g/∂vⱼ − ∂(gGᵢⱼvⱼ)/∂vᵢ = Aⱼᵢ ∂(gvⱼ)/∂vᵢ = −∂[g(Gᵢⱼ − ∂⟨Uᵢ⟩/∂xⱼ)vⱼ]/∂vᵢ`,
with `Aⱼᵢ = −Gᵢⱼ + ∂⟨Uᵢ⟩/∂xⱼ`. -/
theorem glm_homogeneous_forms (g : F) (G dU : Ten) (hc : dU 0 0 + dU 1 1 + dU 2 2 = 0) :
    (∑ i, ∑ j, cst (dU j i) * (P.V i * P.dv j g) - ∑ i, P.dv i (g * ∑ j, cst (G i j) * P.V j)
      = ∑ i, ∑ j, cst (-G i j + dU i j) * P.dv i (g * P.V j))
    ∧ ∑ i, ∑ j, cst (-G i j + dU i j) * P.dv i (g * P.V j)
      = -∑ i, P.dv i (g * ∑ j, cst (G i j - dU i j) * P.V j) := by
  have hcF : (cst (dU 0 0) : F) + cst (dU 1 1) + cst (dU 2 2) = 0 := by
    have h := congrArg (algebraMap ℝ F) hc
    simpa only [map_add, map_zero] using h
  constructor
  · simp only [Fin.sum_univ_three, map_add, map_neg, map_sub, Derivation.leibniz, smul_eq_mul,
      P.dv_V, Derivation.map_algebraMap, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2, kd_2_0,
      kd_2_1, kd_2_2, map_one, map_zero]
    linear_combination (-g) * hcF
  · simp only [Fin.sum_univ_three, map_add, map_neg, map_sub, Derivation.leibniz, smul_eq_mul,
      P.dv_V, Derivation.map_algebraMap, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2, kd_2_0,
      kd_2_1, kd_2_2, map_one, map_zero]
    ring

/-- Eq. (12.35): with the simplified Langevin model `Gᵢⱼ = −αδᵢⱼ` (`α = (½ + ¾C₀)ε/k`) the
drift term is `−∂(gGᵢⱼvⱼ)/∂vᵢ = α ∂(gvᵢ)/∂vᵢ`. -/
theorem slm_drift (g : F) (α : ℝ) :
    -∑ i, P.dv i (g * ∑ j, cst (-(α * kd i j)) * P.V j) = cst α * ∑ i, P.dv i (g * P.V i) := by
  simp only [Fin.sum_univ_three, kd_0_0, kd_0_1, kd_0_2, kd_1_0, kd_1_1, kd_1_2, kd_2_0, kd_2_1,
    kd_2_2, map_add, map_neg, map_mul, map_one, map_zero, Derivation.leibniz, smul_eq_mul,
    P.dv_V, Derivation.map_algebraMap]
  ring

/-- Eqs. (12.119)–(12.121): the GLM equation has the form `−∂(f Āᵢ)/∂Vᵢ` of the PDF equation of
the deterministic model `DUᵢ/Dt = −ρ⁻¹∂⟨p⟩/∂xᵢ + Āᵢ`, with
`fĀᵢ = fGᵢⱼ(Vⱼ − ⟨Uⱼ⟩) − ½C₀ε ∂f/∂Vᵢ` (i.e. `Āᵢ = Gᵢⱼ(Vⱼ − ⟨Uⱼ⟩) − ½C₀ε ∂ln f/∂Vᵢ`). -/
theorem glm_flux_form (f q : F) (Ub : Fin 3 → F) (G : Fin 3 → Fin 3 → F) (hq : P.VInd q) :
    -∑ i, P.dv i (f * ∑ j, G i j * (P.V j - Ub j)) + cst (1 / 2) * q * ∑ i, P.dv i (P.dv i f)
      = -∑ i, P.dv i (f * ∑ j, G i j * (P.V j - Ub j) - cst (1 / 2) * q * P.dv i f) := by
  have e : ∀ i, P.dv i (cst (1 / 2) * q * P.dv i f) = cst (1 / 2) * q * P.dv i (P.dv i f) := by
    intro i
    rw [Derivation.leibniz, (P.vind_mul (P.vind_cst (1 / 2)) hq) i, smul_zero, add_zero,
      smul_eq_mul]
  simp only [map_sub, e, Fin.sum_univ_three]
  ring

/-! ### The Fokker–Planck equation and the particle-position density -/

/-- The Fokker–Planck operator of Eqs. (12.214), (12.221):
`𝓛g = ∂g/∂t + Vᵢ ∂g/∂xᵢ + ∂(g aᵢ)/∂Vᵢ − ½b² ∂²g/∂Vᵢ∂Vᵢ`. -/
def fpOp (b2 : F) (a : Fin 3 → F) (g : F) : F :=
  P.dt g + ∑ k, P.V k * P.dx k g + ∑ k, P.dv k (g * a k)
    - cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k g)

theorem fpOp_eq_zero_iff (b2 : F) (a : Fin 3 → F) (g : F) :
    P.fpOp b2 a g = 0 ↔ P.dt g + ∑ k, P.V k * P.dx k g
      = -∑ k, P.dv k (g * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k g) := by
  unfold fpOp
  constructor <;> intro h <;> linear_combination h

/-- The Fokker–Planck operator is linear under scaling by a constant. -/
theorem fpOp_cst_mul (b2 : F) (a : Fin 3 → F) (c : ℝ) (g : F) :
    P.fpOp b2 a (cst c * g) = cst c * P.fpOp b2 a g := by
  have hv : ∀ k h, P.dv k (cst c * h) = cst c * P.dv k h := fun k h => by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  simp only [fpOp, FieldCalculus.dt_cst_mul, FieldCalculus.dx_cst_mul, mul_assoc, hv,
    Fin.sum_univ_three]
  ring

/-- Eqs. (12.214), (12.218)–(12.219), Exercise 12.37: integrating the Fokker–Planck equation
for the joint PDF `f*_L(V, x; t)` of particle position and velocity over velocity space gives
the conservation equation `∂f*_X/∂t + ∂(∫ Vᵢ f*_L dV)/∂xᵢ = 0` for the particle-position
density `f*_X = ∫ f*_L dV`. -/
theorem position_density (fL b2 : F) (a : Fin 3 → F) (hb : P.VInd b2)
    (hfp : P.dt fL + ∑ k, P.V k * P.dx k fL
      = -∑ k, P.dv k (fL * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k fL)) :
    P.dt (P.I fL) + ∑ k, P.dx k (P.I (P.V k * fL)) = 0 := by
  have h : P.I (P.dt fL + ∑ k, P.V k * P.dx k fL)
      = P.I (-∑ k, P.dv k (fL * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k fL)) := by
    rw [hfp]
  have e1 : ∀ k, P.I (P.V k * P.dx k fL) = P.dx k (P.I (P.V k * fL)) := by
    intro k
    rw [P.I_mul_dx, P.dx_V, mul_zero, map_zero, sub_zero]
  rw [map_add, map_add, map_neg, P.I_dt, map_sum, map_sum, Finset.sum_congr rfl (fun k _ => e1 k),
    P.I_mul _ _ (P.vind_mul (P.vind_cst _) hb), map_sum] at h
  simp only [P.I_dv, Finset.sum_const_zero, neg_zero, mul_zero, add_zero] at h
  exact h

/-- Eqs. (12.217)–(12.219): with the conditional mean velocity defined by
`∫ Vᵢ f*_L dV = f*_X⟨U*ᵢ|x⟩` (Eq. (12.218)), the position density obeys
`∂f*_X/∂t + ∂(f*_X⟨U*ᵢ|x⟩)/∂xᵢ = 0` (Eq. (12.219)), i.e.
`(∂/∂t + ⟨U*ᵢ|x⟩∂/∂xᵢ) f*_X = −f*_X ∂⟨U*ᵢ|x⟩/∂xᵢ` (Eq. (12.217) multiplied by `f*_X`). -/
theorem position_density_mean (fL b2 : F) (a Ub : Fin 3 → F) (hb : P.VInd b2)
    (hfp : P.dt fL + ∑ k, P.V k * P.dx k fL
      = -∑ k, P.dv k (fL * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k fL))
    (hX : ∀ k, P.I (P.V k * fL) = P.I fL * Ub k) :
    P.dt (P.I fL) + ∑ k, P.dx k (P.I fL * Ub k) = 0
      ∧ P.dt (P.I fL) + ∑ k, Ub k * P.dx k (P.I fL) = -(P.I fL * ∑ k, P.dx k (Ub k)) := by
  have h := P.position_density fL b2 a hb hfp
  simp only [hX] at h
  refine ⟨h, ?_⟩
  simp only [FieldCalculus.dx_mul, Fin.sum_univ_three] at h ⊢
  linear_combination h

/-- Eqs. (12.210)–(12.211), (12.215), (12.217): if the particle-position density is uniform and
constant, `f*_X = V⁻¹` (`= c ≠ 0`), then the particle mean velocity is solenoidal,
`∇·⟨U*|x⟩ = 0`, as the mean continuity equation of the fluid requires. -/
theorem uniform_density_continuity (fL b2 : F) (a Ub : Fin 3 → F) (hb : P.VInd b2)
    (hfp : P.dt fL + ∑ k, P.V k * P.dx k fL
      = -∑ k, P.dv k (fL * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k fL))
    (hX : ∀ k, P.I (P.V k * fL) = P.I fL * Ub k) (c : ℝ) (hc : c ≠ 0) (hunif : P.I fL = cst c) :
    ∑ k, P.dx k (Ub k) = 0 := by
  have h := (P.position_density_mean fL b2 a Ub hb hfp hX).2
  rw [hunif, FieldCalculus.dt_cst] at h
  simp only [FieldCalculus.dx_cst, mul_zero, Finset.sum_const_zero, add_zero] at h
  have h' : (cst c : F) * ∑ k, P.dx k (Ub k) = 0 := by linear_combination h
  linear_combination (cst c⁻¹ : F) * h' - (∑ k, P.dx k (Ub k)) * cst_mul_inv (F := F) hc

/-- Exercise 12.38, Eq. (12.220): writing the joint PDF as `f*_L = f*_X f*` (with `f*` the PDF of
velocity conditional on position) and using `∂f*_X/∂t = −⟨U*ᵢ|x⟩∂f*_X/∂xᵢ` (Eq. (12.217) with
the particle mean continuity satisfied),
`∂f*_L/∂t + Vᵢ∂f*_L/∂xᵢ = f*_X(∂f*/∂t + Vᵢ∂f*/∂xᵢ) + (Vᵢ − ⟨U*ᵢ|x⟩)f* ∂f*_X/∂xᵢ`. The last term
(Eq. (12.216)) has no counterpart in the fluid system, and it vanishes if and only if `f*_X`
is uniform. -/
theorem conditional_pdf_eq (fX fc : F) (Ub : Fin 3 → F)
    (hX : P.dt fX = -∑ k, Ub k * P.dx k fX) :
    P.dt (fX * fc) + ∑ k, P.V k * P.dx k (fX * fc)
      = fX * (P.dt fc + ∑ k, P.V k * P.dx k fc) + ∑ k, (P.V k - Ub k) * fc * P.dx k fX := by
  simp only [FieldCalculus.dt_mul, FieldCalculus.dx_mul, hX, Fin.sum_univ_three]
  ring

/-- Eq. (12.221): if the particle-position density is uniform and constant, `f*_X = c ≠ 0`,
the conditional velocity PDF `f* = f*_L/f*_X` obeys the same Fokker–Planck equation as the joint
PDF `f*_L = c f*`. -/
theorem conditional_fp (fc b2 : F) (a : Fin 3 → F) (c : ℝ) (hc : c ≠ 0)
    (hfp : P.fpOp b2 a (cst c * fc) = 0) : P.fpOp b2 a fc = 0 := by
  rw [P.fpOp_cst_mul] at hfp
  linear_combination (cst c⁻¹ : F) * hfp - P.fpOp b2 a fc * cst_mul_inv (F := F) hc

/-! ### Moment equations -/

/-- Eqs. (12.222)–(12.223): multiplying the Fokker–Planck equation for the conditional PDF `f*`
(normalized, `∫ f* dV = 1`) by `Vⱼ` and integrating gives the particle mean-momentum equation
`∂⟨U*ⱼ|x⟩/∂t + ∂⟨U*ᵢU*ⱼ|x⟩/∂xᵢ = Aⱼ`, where `Aⱼ = ∫ aⱼ f* dV` is the conditional mean drift. -/
theorem mean_momentum (f b2 : F) (a : Fin 3 → F) (hb : P.VInd b2)
    (hfp : P.dt f + ∑ k, P.V k * P.dx k f
      = -∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f)) (j : Fin 3) :
    P.dt (P.I (P.V j * f)) + ∑ i, P.dx i (P.I (P.V i * P.V j * f)) = P.I (f * a j) := by
  have h : P.I (P.V j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.I (P.V j * (-∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f))) := by
    rw [hfp]
  have eL : P.I (P.V j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.dt (P.I (P.V j * f)) + ∑ i, P.dx i (P.I (P.V i * P.V j * f)) := by
    rw [mul_add, map_add, P.I_mul_dt, P.dt_V, mul_zero, map_zero, sub_zero, Finset.mul_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show P.V j * (P.V i * P.dx i f) = P.V i * P.V j * P.dx i f by ring, P.I_mul_dx,
      FieldCalculus.dx_mul, P.dx_V, P.dx_V, mul_zero, mul_zero, add_zero, mul_zero, map_zero,
      sub_zero]
  have eR : P.I (P.V j * (-∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f)))
      = P.I (f * a j) := by
    rw [mul_add, map_add, mul_neg, map_neg, Finset.mul_sum, map_sum,
      Finset.sum_congr rfl (fun k _ => P.I_V_dv j k (f * a k)),
      show P.V j * (cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f))
        = cst (1 / 2) * b2 * (P.V j * ∑ k, P.dv k (P.dv k f)) by ring,
      P.I_mul _ _ (P.vind_mul (P.vind_cst _) hb), Finset.mul_sum, map_sum,
      Finset.sum_congr rfl (fun k _ => P.I_V_dv j k (P.dv k f))]
    simp only [P.I_dv, mul_zero, neg_zero, Finset.sum_const_zero, Finset.sum_neg_distrib, neg_neg,
      add_zero, sum_cst_kd_mul]
  rw [eL, eR] at h
  exact h

/-- Eqs. (12.223), (12.225), (12.228), Exercise 12.40: for the generalized Langevin drift
`aⱼ = Āⱼ + Gⱼₗ(Vₗ − ⟨U*ₗ|x⟩)` the conditional mean drift is `Āⱼ`; with
`Āⱼ = −ρ⁻¹∂P/∂xⱼ` this is `A = −∇P/ρ`, the particle-pressure gradient. -/
theorem glm_mean_drift (f : F) (Ub Abar : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (hA : ∀ n, P.VInd (Abar n)) (hG : ∀ n l, P.VInd (G n l)) (h1 : P.I f = 1)
    (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0) (j : Fin 3) :
    P.I (f * (Abar j + ∑ l, G j l * P.fluct Ub l)) = Abar j := by
  rw [mul_add, map_add, mul_comm f (Abar j), P.I_mul _ _ (hA j), h1, mul_one, Finset.mul_sum,
    map_sum, Finset.sum_congr rfl (fun l _ => show P.I (f * (G j l * P.fluct Ub l)) = 0 by
      rw [show f * (G j l * P.fluct Ub l) = G j l * (P.fluct Ub l * f) by ring,
        P.I_mul _ _ (hG j l), h0 l, mul_zero]),
    Finset.sum_const_zero, add_zero]

/-- Eqs. (12.57), (12.117), (12.228)–(12.229), Exercises 12.25 and 12.40: the Reynolds-stress
equation implied by the generalized Langevin model. Let the normalized PDF `f` obey
`∂f/∂t + Vₖ∂f/∂xₖ = −∂(f aₖ)/∂Vₖ + ½C₀ε ∂²f/∂Vₖ∂Vₖ` (Eqs. (12.117), (12.221)) with the drift
`aₖ = Āₖ + Gₖₗ(Vₗ − ⟨Uₗ⟩)` (Eq. (12.228), `Āₖ = −ρ⁻¹∂⟨p⟩/∂xₖ`), the mean velocity solenoidal,
and `b2 = C₀ε`. Then the second moments `Rᵢⱼ = ⟨uᵢuⱼ⟩` obey
`D̄Rᵢⱼ/D̄t + ∂⟨uᵢuⱼuₖ⟩/∂xₖ + Rᵢₖ ∂⟨Uⱼ⟩/∂xₖ + Rⱼₖ ∂⟨Uᵢ⟩/∂xₖ = GᵢₖRⱼₖ + GⱼₖRᵢₖ + C₀εδᵢⱼ`:
mean convection, turbulent transport and production are exact, and the model terms are those
of Eq. (12.58). (`mom2` is symmetric, `mom2_symm`.) -/
theorem glm_reynolds_stress (f b2 : F) (Ub a Abar : Fin 3 → F) (G : Fin 3 → Fin 3 → F)
    (hb : P.VInd b2) (hU : ∀ l, P.VInd (Ub l)) (hA : ∀ n, P.VInd (Abar n))
    (hG : ∀ n l, P.VInd (G n l)) (h1 : P.I f = 1) (h0 : ∀ l, P.I (P.fluct Ub l * f) = 0)
    (hc : ∑ k, P.dx k (Ub k) = 0) (ha : ∀ n, a n = Abar n + ∑ l, G n l * P.fluct Ub l)
    (hfp : P.dt f + ∑ k, P.V k * P.dx k f
      = -∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f))
    (i j : Fin 3) :
    P.dt (P.mom2 Ub f i j) + ∑ k, Ub k * P.dx k (P.mom2 Ub f i j)
      + ∑ k, P.dx k (P.mom3 Ub f k i j)
      + ∑ k, (P.mom2 Ub f k i * P.dx k (Ub j) + P.mom2 Ub f k j * P.dx k (Ub i))
      = ∑ k, G i k * P.mom2 Ub f j k + ∑ k, G j k * P.mom2 Ub f i k + b2 * cst (kd i j) := by
  have h : P.I (P.fluct Ub i * P.fluct Ub j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.I (P.fluct Ub i * P.fluct Ub j
        * (-∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f))) := by
    rw [hfp]
  have eL : P.I (P.fluct Ub i * P.fluct Ub j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.I (P.fluct Ub i * P.fluct Ub j * P.dt f)
        + ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * (P.V k * P.dx k f)) := by
    rw [mul_add, map_add, Finset.mul_sum, map_sum]
  have eR : P.I (P.fluct Ub i * P.fluct Ub j
        * (-∑ k, P.dv k (f * a k) + cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f)))
      = -∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (f * a k))
        + cst (1 / 2) * b2 * ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (P.dv k f)) := by
    rw [mul_add, map_add, mul_neg, map_neg, Finset.mul_sum, map_sum,
      show P.fluct Ub i * P.fluct Ub j * (cst (1 / 2) * b2 * ∑ k, P.dv k (P.dv k f))
        = cst (1 / 2) * b2 * (P.fluct Ub i * P.fluct Ub j * ∑ k, P.dv k (P.dv k f)) by ring,
      P.I_mul _ _ (P.vind_mul (P.vind_cst _) hb), Finset.mul_sum, map_sum]
  have hdrift : ∑ k, P.I (P.fluct Ub i * P.fluct Ub j * P.dv k (f * a k))
      = -(∑ l, G j l * P.mom2 Ub f i l + ∑ l, G i l * P.mom2 Ub f j l) := by
    rw [P.sum_I_uu_dv' Ub hU i j f a, P.I_u_drift Ub f h0 a Abar G hA hG ha i j,
      P.I_u_drift Ub f h0 a Abar G hA hG ha j i]
  rw [eL, eR, P.I_uu_dt Ub hU f h0 i j, P.sum_I_uu_V_dx Ub hU f h0 hc i j, hdrift,
    P.sum_I_uu_dvdv Ub hU i j f, h1] at h
  simp only [Fin.sum_univ_three] at h ⊢
  linear_combination h + b2 * cst (kd i j) * two_mul_cst_half (F := F)

/-- Eqs. (12.274), (12.282), Exercises 12.50–12.51: with molecular diffusion of the particle
positions (Eq. (12.275)) and the extended GLM (Eq. (12.278)), the model PDF equation contains the
exact viscous transport `ν∇²f`, plus the terms `Dᵢₗ ∂²f/∂xᵢ∂Vₗ` with `Dᵢₗ = 2ν ∂⟨Uₗ⟩/∂xᵢ`,
`Eᵢₗ ∂²f/∂Vᵢ∂Vₗ` with `Eᵢₗ = ν (∂⟨Uᵢ⟩/∂xₖ)(∂⟨Uₗ⟩/∂xₖ)`, and the GLM diffusion `q ∂²f/∂Vₖ∂Vₖ`
(`q = ½C₀ε`); all these coefficients are independent of `V`. Whatever their values, the first
moment is the Reynolds equation including the viscous term,
`∂⟨Uⱼ⟩/∂t + ∂⟨UᵢUⱼ⟩/∂xᵢ = ⟨aⱼ⟩ + ν∇²⟨Uⱼ⟩` (the drift `a` carries the mean pressure gradient and
the GLM drift). -/
theorem viscous_mean_momentum (f q : F) (ν : ℝ) (a : Fin 3 → F) (Dm E : Fin 3 → Fin 3 → F)
    (hq : P.VInd q) (hD : ∀ i l, P.VInd (Dm i l)) (hE : ∀ i l, P.VInd (E i l)) (h1 : P.I f = 1)
    (hfp : P.dt f + ∑ k, P.V k * P.dx k f
      = ∑ k, cst ν * P.dx k (P.dx k f) - ∑ k, P.dv k (f * a k)
        + ∑ i, ∑ l, Dm i l * P.dv l (P.dx i f) + ∑ i, ∑ l, E i l * P.dv i (P.dv l f)
        + ∑ k, q * P.dv k (P.dv k f)) (j : Fin 3) :
    P.dt (P.I (P.V j * f)) + ∑ i, P.dx i (P.I (P.V i * P.V j * f))
      = P.I (f * a j) + ∑ k, cst ν * P.dx k (P.dx k (P.I (P.V j * f))) := by
  have t1 : ∀ k, P.I (P.V j * (cst ν * P.dx k (P.dx k f)))
      = cst ν * P.dx k (P.dx k (P.I (P.V j * f))) := by
    intro k
    rw [show P.V j * (cst ν * P.dx k (P.dx k f)) = cst ν * (P.V j * P.dx k (P.dx k f)) by ring,
      P.I_mul _ _ (P.vind_cst _), P.I_mul_dx, P.dx_V, mul_zero, map_zero, sub_zero, P.I_mul_dx,
      P.dx_V, mul_zero, map_zero, sub_zero]
  have t3 : ∀ i l, P.I (P.V j * (Dm i l * P.dv l (P.dx i f))) = 0 := by
    intro i l
    rw [show P.V j * (Dm i l * P.dv l (P.dx i f)) = Dm i l * (P.V j * P.dv l (P.dx i f)) by ring,
      P.I_mul _ _ (hD i l), P.I_V_dv, P.I_dx, h1, FieldCalculus.dx_one, mul_zero, neg_zero,
      mul_zero]
  have t4 : ∀ i l, P.I (P.V j * (E i l * P.dv i (P.dv l f))) = 0 := by
    intro i l
    rw [show P.V j * (E i l * P.dv i (P.dv l f)) = E i l * (P.V j * P.dv i (P.dv l f)) by ring,
      P.I_mul _ _ (hE i l), P.I_V_dv, P.I_dv, mul_zero, neg_zero, mul_zero]
  have t5 : ∀ k, P.I (P.V j * (q * P.dv k (P.dv k f))) = 0 := by
    intro k
    rw [show P.V j * (q * P.dv k (P.dv k f)) = q * (P.V j * P.dv k (P.dv k f)) by ring,
      P.I_mul _ _ hq, P.I_V_dv, P.I_dv, mul_zero, neg_zero, mul_zero]
  have hL : P.I (P.V j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.dt (P.I (P.V j * f)) + ∑ i, P.dx i (P.I (P.V i * P.V j * f)) := by
    rw [mul_add, map_add, P.I_mul_dt, P.dt_V, mul_zero, map_zero, sub_zero, Finset.mul_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show P.V j * (P.V i * P.dx i f) = P.V i * P.V j * P.dx i f by ring, P.I_mul_dx,
      FieldCalculus.dx_mul, P.dx_V, P.dx_V, mul_zero, mul_zero, add_zero, mul_zero, map_zero,
      sub_zero]
  have h : P.I (P.V j * (P.dt f + ∑ k, P.V k * P.dx k f))
      = P.I (P.V j * (∑ k, cst ν * P.dx k (P.dx k f) - ∑ k, P.dv k (f * a k)
        + ∑ i, ∑ l, Dm i l * P.dv l (P.dx i f) + ∑ i, ∑ l, E i l * P.dv i (P.dv l f)
        + ∑ k, q * P.dv k (P.dv k f))) := by
    rw [hfp]
  rw [hL] at h
  simp only [mul_add, mul_sub, map_add, map_sub, Finset.mul_sum, map_sum, t1, P.I_V_dv j, t3, t4,
    t5, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, sub_neg_eq_add,
    sum_cst_kd_mul] at h
  linear_combination h

end PhaseCalculus

/-- Eqs. (12.224)–(12.227): taking the divergence of the particle mean-momentum equation
`∂⟨U*ⱼ⟩/∂t + ∂⟨U*ᵢU*ⱼ⟩/∂xᵢ = −ρ⁻¹∂P/∂xⱼ` (Eqs. (12.222), (12.225)) and using the particle
mean continuity `∂⟨U*ⱼ⟩/∂xⱼ = 0` gives the Poisson equation for the particle pressure,
`∇²P = −ρ ∂²⟨U*ᵢU*ⱼ⟩/∂xᵢ∂xⱼ`, the counterpart of Eq. (4.13). -/
theorem particle_pressure_poisson {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)
    (ρ : ℝ) (hρ : ρ ≠ 0) (Ub : Fin 3 → F) (M : Fin 3 → Fin 3 → F) (Pp : F)
    (hm : ∀ j, K.dt (Ub j) + ∑ i, K.dx i (M i j) = -(cst ρ⁻¹ * K.dx j Pp))
    (hc : ∑ j, K.dx j (Ub j) = 0) :
    K.lap Pp = -(cst ρ * ∑ i, ∑ j, K.dx i (K.dx j (M i j))) := by
  have h0 := congrArg (K.dx 0) (hm 0)
  have h1 := congrArg (K.dx 1) (hm 1)
  have h2 := congrArg (K.dx 2) (hm 2)
  have hc' := congrArg K.dt hc
  field_expand at h0 h1 h2 hc' ⊢
  linear_combination (cst ρ : F) * (h0 + h1 + h2) - (cst ρ : F) * hc'
    - (K.dx 0 (K.dx 0 Pp) + K.dx 1 (K.dx 1 Pp) + K.dx 2 (K.dx 2 Pp)) * cst_mul_inv (F := F) hρ

end PopeTF.Ch12
