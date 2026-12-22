import LawCP.Ch10.FlameAerodynamics
import LawCP.Ch09.Formulation

/-!
# G-equation, kinematics of stretch, counterflow flame, and stability problem (Law, Chapter 10)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch10.FlameAerodynamics` with:

* the G-equation (10.2.1)–(10.2.10) in a real inner product space, with its density-weighted,
  reaction-sheet, and scaled forms; the shape equation (10.2.11) of a quiescent flame; and the speed
  and area element (10.2.24) of a three-dimensional wrinkled flame;
* the kinematics of stretch (10.2.25)–(10.2.34): the area element and its rate of change for an
  orthonormal surface frame, the surface divergence, the tangential velocity `n × (v × n)`, the
  normal derivative of a tangential field, and the identity `∇·(a × b) = b·(∇ × a) − a·(∇ × b)`;
  the curvature of spheres and cylinders (10.2.37); and the forms of the Karlovitz number (10.2.41);
* the streamtube relations (10.4.1)–(10.4.4), the stretch parameters (10.4.22)–(10.4.25), the
  weak-stretch fluxes (10.4.30)–(10.4.31) by implicit differentiation, diffusion along streamlines
  (10.4.32)–(10.4.33), and the spherical flame (10.4.34)–(10.4.35);
* the counterflow flame with the explicit function `I(ỹ; Le) = −∫_ỹ^∞ e^{−Le s²/2} ds` (`cfI`):
  the boundary conditions (10.4.44)–(10.4.45), the inner equation (10.4.50), the perturbed outer
  solutions and their matching (10.4.54)–(10.4.60), the downstream flux (10.4.63), the
  weak-stretch flame temperature (10.4.64) from rigorous bounds on the Gaussian tail, and the
  quartic (10.4.65);
* the upstream Markstein length (10.6.4); the curvature-corrected G-equation and its Burgers limit
  (10.7.1)–(10.7.3); and the base state, linearization, jump conditions, and normal modes of the
  flamefront stability problem (10.9.1)–(10.9.26), from which the dispersion relation (10.9.27)
  is derived with a corrected `ω̂` coefficient (`normal_mode_dispersion`,
  `dispersion_constant_term`; see the corrigendum in the README).

## Main results

* `g_equation` — the kinematic condition and the definition of `s_u` give the G-equation
  `∂G/∂t + v·∇G = s_u|∇G|`, Eqs. (10.2.1)–(10.2.5).
* `landau_shape_equation` — the shape equation `∂f̂/∂t̂ = −[1 + (∂f̂/∂x̂)²]^{1/2}` of a quiescent
  flame, Eq. (10.2.11).
* `stretch_rate_frame` — for an orthonormal surface frame, `κ = e_p·∂V_f/∂p + e_q·∂V_f/∂q`,
  Eq. (10.2.28).
* `stretch_surface_divergence` — `κ = ∇_t·V_f + (V_f·n)(∇·n)`, Eq. (10.2.29).
* `weak_stretch_flux` — `df̃_u/dσ° = 1` at `σ° = 0`, so `f̃_u ≈ 1 + σ°`, Eq. (10.4.30).
* `counterflow_matching_expansions` — the outer solutions written in the inner variable and
  their matching with the inner profiles, Eqs. (10.4.56)–(10.4.57) and (10.4.59).
* `mills_ratio_expansion` — `∫_ỹ^∞ e^{−bs²/2} ds = [e^{−bỹ²/2}/(bỹ)][1 − 1/(bỹ²) + ⋯]`, from the
  bounds `gauss_tail_lower` and `gauss_tail_upper`.
* `counterflow_weak_stretch_temperature` — for weak stretch, `T̃_f − T̃_u ≈ 1 + (1/Le − 1)/ỹ_f²`,
  Eq. (10.4.64).
* `counterflow_flux_quartic` — the branch `f̃_b` of the quartic has `df̃_b/dKa° = −C/2` at
  `Ka° = 0`, which reproduces (10.4.31) exactly when `C = 2(1 − Ma°)`, Eq. (10.4.65).
* `corner_broadening_equation` — the curvature-corrected slope equation
  `ĝ_t + [ĝ/(1 + ĝ²)^{1/2}]ĝ_x = ∂[ℓ̂_T°ĝ_x/(1 + ĝ²)]/∂x̂`, Eq. (10.7.2).
* `linearized_jumps` — the linearized flame speed and jump conditions, Eqs. (10.9.14)–(10.9.18).
* `normal_mode_dispersion` — the dispersion relation derived from the stability problem; its `ω̂`
  coefficient has the factor `1 + k̂L`, `L = (1 − Ma°)ℓ̂_T°`, which the printed Eq. (10.9.27)
  omits (see the corrigendum in the README).
* `dispersion_constant_term` — the constant term of the derived dispersion relation agrees with
  that of the printed Eq. (10.9.27).
-/

namespace LawCP.Aerodynamics

open Real Filter Topology Set LawCP.Limit LawCP.Asymptotic

/-! ### Section 10.2.1: the G-equation -/

section GEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Eqs. (10.2.1)–(10.2.5), the G-equation. Let the flame be the level set `G(x, t) = 0` (10.2.1),
with `G < 0` in the unburned gas, and let `g = ∇G ≠ 0` there, so that the unit normal pointing
upstream is `n = −∇G/|∇G|` (10.2.2). The kinematic condition `∂G/∂t + V_f·∇G = 0` (10.2.3) and the
definition `s_u = (V_f − v)·n` of the flame speed (10.2.4) give `∂G/∂t + v·∇G = s_u|∇G|` (10.2.5). -/
theorem g_equation {g Vf v : E} {Gt su : ℝ} (hg : g ≠ 0)
    (h3 : Gt + (inner Vf g : ℝ) = 0) (h4 : su = (inner (Vf - v) (-(‖g‖⁻¹ • g)) : ℝ)) :
    Gt + (inner v g : ℝ) = su * ‖g‖ := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [h4, inner_neg_right, inner_smul_right, inner_sub_left]
  have e : -(‖g‖⁻¹ * ((inner Vf g : ℝ) - inner v g)) * ‖g‖ = -((inner Vf g : ℝ) - inner v g) := by
    field_simp_ring
  rw [e]
  linear_combination h3

/-- Eq. (10.2.6), the density-weighted G-equation: multiplying (10.2.5) by `ρ_u` gives
`ρ_u ∂G/∂t + (ρ_u v)·∇G = ρ_u s_u|∇G|`. -/
theorem g_equation_density_weighted {g v : E} {Gt su ρ : ℝ}
    (h : Gt + (inner v g : ℝ) = su * ‖g‖) :
    ρ * Gt + (inner (ρ • v) g : ℝ) = ρ * su * ‖g‖ := by
  rw [real_inner_smul_left]
  linear_combination ρ * h

/-- Eqs. (10.2.7)–(10.2.8): the same derivation for the reaction sheet, with the downstream speed
`s_b = (V_f − v)·n`, gives `∂G/∂t + v·∇G = s_b|∇G|` and `ρ_b ∂G/∂t + (ρ_b v)·∇G = ρ_b s_b|∇G|`. -/
theorem g_equation_reaction_sheet {g Vf v : E} {Gt sb ρb : ℝ} (hg : g ≠ 0)
    (h3 : Gt + (inner Vf g : ℝ) = 0) (h4 : sb = (inner (Vf - v) (-(‖g‖⁻¹ • g)) : ℝ)) :
    Gt + (inner v g : ℝ) = sb * ‖g‖ ∧ ρb * Gt + (inner (ρb • v) g : ℝ) = ρb * sb * ‖g‖ := by
  have h := g_equation hg h3 h4
  exact ⟨h, g_equation_density_weighted h⟩

/-- Eq. (10.2.5) in the scaled variables: with `x = Hx̂`, `t = (H/s_u°)t̂`, `v = s_u°ṽ`, and `s_u = s_u°s̃_u`, so
that `∂G/∂t = (s_u°/H)∂Ĝ/∂t̂` and `∇G = H⁻¹∇̂Ĝ`, the dimensional G-equation becomes
`∂Ĝ/∂t̂ + ṽ·∇̂Ĝ = s̃_u|∇̂Ĝ|`. -/
theorem g_equation_scaled {gh vt : E} {Gth sut s0 H : ℝ} (hs0 : 0 < s0) (hH : 0 < H)
    (h : s0 / H * Gth + (inner (s0 • vt) (H⁻¹ • gh) : ℝ) = s0 * sut * ‖H⁻¹ • gh‖) :
    Gth + (inner vt gh : ℝ) = sut * ‖gh‖ := by
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hH)] at h
  have hk : s0 / H ≠ 0 := (div_pos hs0 hH).ne'
  have key : s0 / H * (Gth + (inner vt gh : ℝ) - sut * ‖gh‖) = 0 := by
    linear_combination h
  have h2 := (mul_eq_zero.mp key).resolve_left hk
  linarith

/-- Eqs. (10.2.9)–(10.2.10): in Landau propagation (`s̃_u = 1`) the G-equation is
`∂Ĝ/∂t̂ + ṽ·∇̂Ĝ = |∇̂Ĝ|`, and in a quiescent flow (`ṽ = 0`) it is `∂Ĝ/∂t̂ = |∇̂Ĝ|`. -/
theorem g_equation_landau {g Vf : E} {Gt : ℝ} (hg : g ≠ 0) (h3 : Gt + (inner Vf g : ℝ) = 0)
    (h4 : (1 : ℝ) = (inner (Vf - 0) (-(‖g‖⁻¹ • g)) : ℝ)) :
    Gt + (inner (0 : E) g : ℝ) = 1 * ‖g‖ ∧ Gt = ‖g‖ := by
  have h := g_equation hg h3 h4
  refine ⟨h, ?_⟩
  rw [inner_zero_left, add_zero, one_mul] at h
  exact h

end GEquation

/-- Eq. (10.2.11): for the unfolded flame `Ĝ = ŷ − f̂(x̂, t̂)`, the partial derivatives of `Ĝ` are
`∂Ĝ/∂t̂ = −∂f̂/∂t̂`, `∂Ĝ/∂x̂ = −∂f̂/∂x̂`, and `∂Ĝ/∂ŷ = 1`, so that (10.2.10), `∂Ĝ/∂t̂ = |∇̂Ĝ|`, is
`∂f̂/∂t̂ = −[1 + (∂f̂/∂x̂)²]^{1/2}`. -/
theorem landau_shape_equation {f : ℝ → ℝ → ℝ} {x y t fx ft : ℝ}
    (hx : HasDerivAt (fun x => f x t) fx x) (ht : HasDerivAt (fun t => f x t) ft t) :
    HasDerivAt (fun t => y - f x t) (-ft) t ∧ HasDerivAt (fun x => y - f x t) (-fx) x ∧
      HasDerivAt (fun y => y - f x t) 1 y ∧
      (-ft = Real.sqrt ((-fx) ^ 2 + 1 ^ 2) ↔ ft = -Real.sqrt (1 + fx ^ 2)) := by
  refine ⟨ht.const_sub y, hx.const_sub y, (hasDerivAt_id' y).sub_const (f x t), ?_⟩
  have e : (-fx) ^ 2 + 1 ^ 2 = 1 + fx ^ 2 := by ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- Eq. (10.2.24): for a three-dimensional unfolded flame `Ĝ = ẑ − f̂(x̂, ŷ, t̂)` in Landau propagation,
`−∂f̂/∂t̂ = |∇̂Ĝ| = [1 + |∇̂f̂|²]^{1/2} = s̃_T`; this is the area of the surface element spanned by
`(1, 0, f̂_x)` and `(0, 1, f̂_y)`, whose cross product is `(−f̂_x, −f̂_y, 1)`. -/
theorem wrinkled_flame_speed_3d {fx fy ft : ℝ}
    (hG : -ft = Real.sqrt ((-fx) ^ 2 + (-fy) ^ 2 + 1 ^ 2)) :
    -ft = Real.sqrt (1 + (fx ^ 2 + fy ^ 2)) ∧
      crossProduct ![1, 0, fx] ![0, 1, fy] = ![-fx, -fy, 1] := by
  refine ⟨by rw [hG]; congr 1; ring, ?_⟩
  ext i
  fin_cases i <;> simp [cross_apply]

/-! ### Section 10.2.4: the kinematics of stretch -/

/-- Eq. (10.2.25): the stretch rate `κ = (1/A)dA/dt` is the time derivative of `ln A`. -/
theorem stretch_rate_log {A : ℝ → ℝ} {A' t : ℝ} (hA : HasDerivAt A A' t) (hpos : 0 < A t) :
    HasDerivAt (fun t => Real.log (A t)) (1 / A t * A') t :=
  (hA.log hpos.ne').congr_deriv (by ring)

/-- The product rule for the dot product `u·v = Σᵢ uᵢvᵢ` of two vector functions of one variable. -/
theorem hasDerivAt_dot3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun x => ∑ i, u x i * v x i) (∑ i, u' i * v x i + ∑ i, u x i * v' i) x := by
  have hu' := hasDerivAt_pi.mp hu
  have hv' := hasDerivAt_pi.mp hv
  have h : HasDerivAt (fun x => ∑ i ∈ Finset.univ, u x i * v x i)
      (∑ i ∈ Finset.univ, (u' i * v x i + u x i * v' i)) x :=
    HasDerivAt.sum fun i _ => (hu' i).mul (hv' i)
  rw [Finset.sum_add_distrib] at h
  exact h

/-- Eq. (10.2.26): the area element `(e_p dp) × (e_q dq) = (dp dq)(e_p × e_q)`. -/
theorem area_element (eP eQ : Fin 3 → ℝ) (dp dq : ℝ) :
    crossProduct (dp • eP) (dq • eQ) = (dp * dq) • crossProduct eP eQ := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Eq. (10.2.27): the displaced element `(e_p + δ∂V_f/∂p) × (e_q + δ∂V_f/∂q)`, projected on
`e_p × e_q`, is a quadratic in `δ`; its coefficients are written with the Lagrange identity
`(a × b)·(c × d) = (a·c)(b·d) − (a·d)(b·c)`. -/
theorem cross_area_expansion (eP eQ a b : Fin 3 → ℝ) (δ : ℝ) :
    ∑ i, crossProduct (eP + δ • a) (eQ + δ • b) i * crossProduct eP eQ i
      = (∑ i, eP i * eP i) * (∑ i, eQ i * eQ i) - (∑ i, eP i * eQ i) ^ 2
        + δ * ((∑ i, eP i * eP i) * (∑ i, b i * eQ i) - (∑ i, eP i * eQ i) * (∑ i, b i * eP i)
          + (∑ i, a i * eP i) * (∑ i, eQ i * eQ i) - (∑ i, a i * eQ i) * (∑ i, eP i * eQ i))
        + δ ^ 2 * ∑ i, crossProduct a b i * crossProduct eP eQ i := by
  simp [cross_apply, Fin.sum_univ_three]
  ring

/-- Eq. (10.2.28): for an orthonormal frame `e_p`, `e_q` with `n = e_p × e_q`, the relative rate of
change of the area element, `(1/A) lim_{δt→0}[A(t + δt) − A(t)]/δt`, is
`κ = e_p·∂V_f/∂p + e_q·∂V_f/∂q`: the projected area `A(δ)·n` has derivative `e_p·a + e_q·b` at `δ = 0`,
where `a = ∂V_f/∂p` and `b = ∂V_f/∂q`. -/
theorem stretch_rate_frame {eP eQ a b : Fin 3 → ℝ} (hP : ∑ i, eP i * eP i = 1)
    (hQ : ∑ i, eQ i * eQ i = 1) (hPQ : ∑ i, eP i * eQ i = 0) :
    HasDerivAt (fun δ : ℝ => ∑ i, crossProduct (eP + δ • a) (eQ + δ • b) i * crossProduct eP eQ i)
      (∑ i, a i * eP i + ∑ i, b i * eQ i) 0 := by
  have e : (fun δ : ℝ => ∑ i, crossProduct (eP + δ • a) (eQ + δ • b) i * crossProduct eP eQ i)
      = fun δ => 1 + δ * (∑ i, a i * eP i + ∑ i, b i * eQ i)
          + δ ^ 2 * ∑ i, crossProduct a b i * crossProduct eP eQ i := by
    funext δ
    rw [cross_area_expansion, hP, hQ, hPQ]
    ring
  rw [e]
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (∑ i, a i * eP i + ∑ i, b i * eQ i)).const_add
    1).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ i, crossProduct a b i * crossProduct eP eQ i))
  exact h.congr_deriv (by norm_num)

/-- Eq. (10.2.29). Along the coordinate lines through a point of the surface, let `e_p(p)`, `e_q(q)`
be the unit tangents and `V_p(p)`, `V_q(q)` the surface velocity, equal to `V_f` at the point. The
surface divergence is `∇_t·V_f = ∂(e_p·V_f)/∂p + ∂(e_q·V_f)/∂q`; by the product rule and
`∂e_p/∂p + ∂e_q/∂q = −(∇·n)n`, the stretch rate (10.2.28) is
`κ = e_p·∂V_f/∂p + e_q·∂V_f/∂q = ∇_t·V_f + (V_f·n)(∇·n)`. -/
theorem stretch_surface_divergence {eP VP eQ VQ : ℝ → Fin 3 → ℝ} {eP' VP' eQ' VQ' n : Fin 3 → ℝ}
    {p q divn dP dQ : ℝ}
    (hep : HasDerivAt eP eP' p) (hVp : HasDerivAt VP VP' p)
    (heq : HasDerivAt eQ eQ' q) (hVq : HasDerivAt VQ VQ' q) (hV : VQ q = VP p)
    (hdP : HasDerivAt (fun p => ∑ i, eP p i * VP p i) dP p)
    (hdQ : HasDerivAt (fun q => ∑ i, eQ q i * VQ q i) dQ q)
    (hgeom : ∀ i, eP' i + eQ' i = -(divn * n i)) :
    ∑ i, eP p i * VP' i + ∑ i, eQ q i * VQ' i = dP + dQ + (∑ i, VP p i * n i) * divn := by
  have h1 := hdP.unique (hasDerivAt_dot3 hep hVp)
  have h2 := hdQ.unique (hasDerivAt_dot3 heq hVq)
  rw [hV] at h2
  have h3 : ∑ i, eP' i * VP p i + ∑ i, eQ' i * VP p i = -((∑ i, VP p i * n i) * divn) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination VP p i * hgeom i
  linear_combination -h1 - h2 - h3

/-- Eqs. (10.2.30)–(10.2.31): if the tangential velocity of the surface is that of the flow,
`V_{f,t} = v_{s,t}` (the tangential components `e_p·V_f = e_p·v_s` and `e_q·V_f = e_q·v_s` agree along the
coordinate lines), then the surface divergence in (10.2.29) is that of the flow,
`κ = ∇_t·v_{s,t} + (V_f·n)(∇·n)`. -/
theorem stretch_flow_divergence {eP VP vP eQ VQ vQ : ℝ → Fin 3 → ℝ}
    {eP' VP' eQ' VQ' n : Fin 3 → ℝ} {p q divn dP dQ : ℝ}
    (hep : HasDerivAt eP eP' p) (hVp : HasDerivAt VP VP' p)
    (heq : HasDerivAt eQ eQ' q) (hVq : HasDerivAt VQ VQ' q) (hV : VQ q = VP p)
    (htP : ∀ p, ∑ i, eP p i * VP p i = ∑ i, eP p i * vP p i)
    (htQ : ∀ q, ∑ i, eQ q i * VQ q i = ∑ i, eQ q i * vQ q i)
    (hdP : HasDerivAt (fun p => ∑ i, eP p i * vP p i) dP p)
    (hdQ : HasDerivAt (fun q => ∑ i, eQ q i * vQ q i) dQ q)
    (hgeom : ∀ i, eP' i + eQ' i = -(divn * n i)) :
    ∑ i, eP p i * VP' i + ∑ i, eQ q i * VQ' i = dP + dQ + (∑ i, VP p i * n i) * divn := by
  have hP : (fun p => ∑ i, eP p i * VP p i) = fun p => ∑ i, eP p i * vP p i := funext htP
  have hQ : (fun q => ∑ i, eQ q i * VQ q i) = fun q => ∑ i, eQ q i * vQ q i := funext htQ
  rw [← hP] at hdP
  rw [← hQ] at hdQ
  exact stretch_surface_divergence hep hVp heq hVq hV hdP hdQ hgeom

/-- Eq. (10.2.32): `n × (v × n) = (n·n)v − (n·v)n`; for a unit normal this is the tangential
component `v − (v·n)n` of `v`. -/
theorem tangential_component (n v : Fin 3 → ℝ) :
    crossProduct n (crossProduct v n) = (∑ i, n i * n i) • v - (∑ i, n i * v i) • n := by
  ext i
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

/-- The tangential component `v − (v·n)n` is orthogonal to a unit normal `n`. -/
theorem tangential_component_orthogonal {n v : Fin 3 → ℝ} (hn : ∑ i, n i * n i = 1) :
    ∑ i, (v i - (∑ j, n j * v j) * n i) * n i = 0 := by
  have e : ∑ i, (v i - (∑ j, n j * v j) * n i) * n i
      = ∑ i, n i * v i - (∑ j, n j * v j) * ∑ i, n i * n i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, hn]
  ring

/-- Eq. (10.2.33), the normal derivative of a tangential field. If `w(s)·n(s) = 0` along the normal
line `x + sn` and `n` is constant along it (`∂n/∂s = 0`, as for the gradient of a distance function),
then the normal component of the normal derivative vanishes, `n·∂w/∂n = 0`; this is `∇_n·v_{s,t} = 0`. -/
theorem normal_derivative_tangential {w nn : ℝ → Fin 3 → ℝ} {w' : Fin 3 → ℝ}
    (hw : HasDerivAt w w' 0) (hn : HasDerivAt nn 0 0) (ht : ∀ s, ∑ i, w s i * nn s i = 0) :
    ∑ i, w' i * nn 0 i = 0 := by
  have h1 := hasDerivAt_dot3 hw hn
  have e : (fun s => ∑ i, w s i * nn s i) = fun _ => (0 : ℝ) := funext ht
  rw [e] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa using h2

/-- Eq. (10.2.33): writing `∇ = ∇_t + ∇_n` and using `∇_n·v_{s,t} = 0` (`normal_derivative_tangential`),
(10.2.31) becomes `κ = ∇·v_{s,t} + (V_f·n)(∇·n)`. -/
theorem stretch_full_divergence {κ divt div nd Vn divn : ℝ} (h31 : κ = divt + Vn * divn)
    (hsplit : div = divt + nd) (hnd : nd = 0) : κ = div + Vn * divn := by
  rw [h31, hsplit, hnd, add_zero]

/-- The curl of a vector field whose Jacobian matrix at a point is `J i j = ∂aᵢ/∂xⱼ`. -/
noncomputable def curlOf (J : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- Eq. (10.2.34), the identity `∇·(a × b) = b·(∇ × a) − a·(∇ × b)` at a point. With the Jacobian
matrices `J_a` and `J_b`, the derivative of `a × b` along `xⱼ` is `(∂ⱼa) × b + a × (∂ⱼb)` (the product
rule), and the sum of the `j`-th components of these is `b·curl a − a·curl b`. -/
theorem div_cross (a b : Fin 3 → ℝ) (Ja Jb : Fin 3 → Fin 3 → ℝ) :
    ∑ j, (crossProduct (fun i => Ja i j) b j + crossProduct a (fun i => Jb i j) j)
      = ∑ i, b i * curlOf Ja i - ∑ i, a i * curlOf Jb i := by
  simp [cross_apply, curlOf, Fin.sum_univ_three]
  ring

/-- Eq. (10.2.34), the two forms of the flow term: with `a = n` and `b = v_s × n`,
`∇·[n × (v_s × n)] = (v_s × n)·(∇ × n) − n·∇ × (v_s × n)`, which is `−n·∇ × (v_s × n)` when
`(v_s × n)·(∇ × n) = 0` (for example, when `n` is irrotational, as for the gradient of a distance
function). -/
theorem stretch_curl_form (n w : Fin 3 → ℝ) (Jn Jw : Fin 3 → Fin 3 → ℝ)
    (hcurl : ∑ i, w i * curlOf Jn i = 0) :
    ∑ j, (crossProduct (fun i => Jn i j) w j + crossProduct n (fun i => Jw i j) j)
      = -∑ i, n i * curlOf Jw i := by
  rw [div_cross, hcurl, zero_sub]

/-- The derivative of `t/(t² + c)^{1/2}`: it is `c/(t² + c)^{3/2}`. -/
theorem hasDerivAt_div_sqrt {c t : ℝ} (h : 0 < t ^ 2 + c) :
    HasDerivAt (fun t => t / Real.sqrt (t ^ 2 + c)) (c / Real.sqrt (t ^ 2 + c) ^ 3) t := by
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const c
  have hs : HasDerivAt (fun t => Real.sqrt (t ^ 2 + c)) (2 * t / (2 * Real.sqrt (t ^ 2 + c))) t :=
    hq.sqrt h.ne'
  have hspos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr h
  refine ((hasDerivAt_id' t).div hs hspos.ne').congr_deriv ?_
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (t ^ 2 + c) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = t ^ 2 + c := by
    rw [hsdef]
    exact Real.sq_sqrt h.le
  have hs0 : s ≠ 0 := by
    rw [hsdef]
    exact hspos.ne'
  rw [← hsdef]
  have e1 : (1 * s - t * (2 * t / (2 * s))) / s ^ 2 = (s ^ 2 - t ^ 2) / s ^ 3 := by
    field_simp_ring
  rw [e1, hs2]
  ring

/-- Eq. (10.2.37) for a sphere: the outward normal `n = x/|x|` has `∇·n = ∂_x(x/r) + ∂_y(y/r) + ∂_z(z/r)
= 2/r = 1/R₁ + 1/R₂` with `R₁ = R₂ = r`. -/
theorem sphere_normal_divergence {x y z : ℝ} (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    HasDerivAt (fun x' => x' / Real.sqrt (x' ^ 2 + (y ^ 2 + z ^ 2)))
        ((y ^ 2 + z ^ 2) / Real.sqrt (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 3) x ∧
      HasDerivAt (fun y' => y' / Real.sqrt (y' ^ 2 + (x ^ 2 + z ^ 2)))
        ((x ^ 2 + z ^ 2) / Real.sqrt (y ^ 2 + (x ^ 2 + z ^ 2)) ^ 3) y ∧
      HasDerivAt (fun z' => z' / Real.sqrt (z' ^ 2 + (x ^ 2 + y ^ 2)))
        ((x ^ 2 + y ^ 2) / Real.sqrt (z ^ 2 + (x ^ 2 + y ^ 2)) ^ 3) z ∧
      (y ^ 2 + z ^ 2) / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3
        + (x ^ 2 + z ^ 2) / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3
        + (x ^ 2 + y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 3
        = 1 / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) + 1 / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  refine ⟨hasDerivAt_div_sqrt (by linarith), hasDerivAt_div_sqrt (by linarith),
    hasDerivAt_div_sqrt (by linarith), ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    rw [hr]
    exact Real.sq_sqrt h.le
  have hr0 : r ≠ 0 := by
    rw [hr]
    exact (Real.sqrt_pos.mpr h).ne'
  rw [← hr]
  have key : ((y ^ 2 + z ^ 2) + (x ^ 2 + z ^ 2) + (x ^ 2 + y ^ 2)) * r = (1 + 1) * r ^ 3 := by
    rw [show r ^ 3 = r * r ^ 2 by ring, hr2]
    ring
  rw [div_add_div_same, div_add_div_same, div_add_div_same, div_eq_div_iff (pow_ne_zero 3 hr0) hr0]
  exact key

/-- Eq. (10.2.37) for a cylinder: the normal `n = (x, y)/ρ` has `∇·n = 1/ρ = 1/R₁ + 1/R₂` with
`R₁ = ρ` and `R₂ = ∞`. -/
theorem cylinder_normal_divergence {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun x' => x' / Real.sqrt (x' ^ 2 + y ^ 2)) (y ^ 2 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3) x ∧
      HasDerivAt (fun y' => y' / Real.sqrt (y' ^ 2 + x ^ 2)) (x ^ 2 / Real.sqrt (y ^ 2 + x ^ 2) ^ 3) y ∧
      y ^ 2 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + x ^ 2 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3
        = 1 / Real.sqrt (x ^ 2 + y ^ 2) := by
  refine ⟨hasDerivAt_div_sqrt h, hasDerivAt_div_sqrt (by linarith), ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (x ^ 2 + y ^ 2) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hr]
    exact Real.sq_sqrt h.le
  have hr0 : r ≠ 0 := by
    rw [hr]
    exact (Real.sqrt_pos.mpr h).ne'
  rw [← hr]
  have key : (y ^ 2 + x ^ 2) * r = 1 * r ^ 3 := by
    rw [show r ^ 3 = r * r ^ 2 by ring, hr2]
    ring
  rw [div_add_div_same, div_eq_div_iff (pow_ne_zero 3 hr0) hr0]
  exact key

/-- Eq. (10.2.41), the forms of the Karlovitz number: with `f_u = ρ_us_u`, `f_uℓ_T = λ/c_p`, and
`f_u² = (λ/c_p)w_f`, `Ka = (ℓ_T/s_u)κ = (ℓ_T/f_u)(ρ_uκ) = [(λ/c_p)/f_u²](ρ_uκ) = ρ_uκ/w_f`. -/
theorem karlovitz_forms {lT su κ ρu fu k wf : ℝ} (hsu : su ≠ 0) (hρ : ρu ≠ 0) (hk : k ≠ 0)
    (hf : fu = ρu * su) (hl : fu * lT = k) (hw : fu ^ 2 = k * wf) :
    lT / su * κ = lT / fu * (ρu * κ) ∧ lT / fu * (ρu * κ) = k / fu ^ 2 * (ρu * κ) ∧
      k / fu ^ 2 * (ρu * κ) = ρu * κ / wf := by
  have hfu : fu ≠ 0 := by
    rw [hf]
    exact mul_ne_zero hρ hsu
  have hfu2 : fu ^ 2 ≠ 0 := pow_ne_zero 2 hfu
  have hwf : wf ≠ 0 := by
    rintro rfl
    apply hfu2
    rw [hw, mul_zero]
  have hlT : lT = k / fu := by
    rw [eq_div_iff hfu]
    linear_combination hl
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    field_simp_ring
  · rw [hlT]
    field_simp_ring
  · rw [hw]
    field_simp_ring

/-! ### Section 10.4.1: the streamtube relations and the stretch parameters -/

/-- Eqs. (10.4.1)–(10.4.4): continuity `d(fA)/dx = 0` makes the flow rate `m = f_uA_u = f_bA_b`
constant along the streamtube; and since the energy (10.4.2) and species (10.4.3) equations have the
sources `A_bq_cw` and `−A_bw`, the total enthalpy flux `A(fc_pT − λdT/dx) + q_cA(fY − ρDdY/dx)` is
constant as well. -/
theorem streamtube_conservation {f A En Sp w : ℝ → ℝ} {Ab qc : ℝ}
    (h1 : ∀ x, HasDerivAt (fun x => f x * A x) 0 x)
    (h2 : ∀ x, HasDerivAt En (Ab * qc * w x) x) (h3 : ∀ x, HasDerivAt Sp (-(Ab * w x)) x)
    (a b : ℝ) :
    f a * A a = f b * A b ∧ En a + qc * Sp a = En b + qc * Sp b := by
  refine ⟨eq_of_hasDerivAt_zero' h1 a b, ?_⟩
  have h : ∀ x, HasDerivAt (fun x => En x + qc * Sp x) 0 x := fun x =>
    ((h2 x).add ((h3 x).const_mul qc)).congr_deriv (by ring)
  exact eq_of_hasDerivAt_zero' h a b

/-- Eqs. (10.4.22)–(10.4.25): with the stretch–nonequidiffusion parameter `S° = (1/Le − 1)Ka°`
(10.4.22), its chemical weighting `σ° = (Ze°/2)S°` (10.4.23), and the Markstein number
`Ma° = (Ze°/2)(1/Le − 1)` (10.4.24), `σ° = Ma°Ka°` (10.4.25). -/
theorem markstein_number_relations {S σ Ma Ze Le Ka : ℝ} (hS : S = (1 / Le - 1) * Ka)
    (hσ : σ = Ze / 2 * S) (hMa : Ma = Ze / 2 * (1 / Le - 1)) : σ = Ma * Ka := by
  linear_combination hσ + Ze / 2 * hS - Ka * hMa

/-- Eq. (10.4.30), by implicit differentiation: if `f̃_u(σ°)` satisfies `f̃_u² ln f̃_u² = 2σ°` near
`σ° = 0` (10.4.21), with `f̃_u(0) = 1`, then `df̃_u/dσ° = 1` at `σ° = 0`, so `f̃_u ≈ 1 + σ°`. -/
theorem weak_stretch_flux {fu : ℝ → ℝ} {d : ℝ} (h0 : fu 0 = 1) (hd : HasDerivAt fu d 0)
    (hrel : ∀ᶠ σ in 𝓝 0, fu σ ^ 2 * Real.log (fu σ ^ 2) = 2 * σ) : d = 1 := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) 2 1 :=
    (hasDerivAt_pow 2 (1 : ℝ)).congr_deriv (by norm_num)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x ^ 2)) (2 / 1 ^ 2) 1 := hsq.log (by norm_num)
  have hF : HasDerivAt (fun x : ℝ => x ^ 2 * Real.log (x ^ 2)) 2 (fu 0) := by
    rw [h0]
    exact (hsq.mul hlog).congr_deriv (by norm_num)
  have hc : HasDerivAt (fun σ => fu σ ^ 2 * Real.log (fu σ ^ 2)) (2 * d) 0 := hF.comp 0 hd
  have h2 : HasDerivAt (fun σ : ℝ => 2 * σ) 2 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul 2).congr_deriv (mul_one 2)
  have hc2 : HasDerivAt (fun σ => fu σ ^ 2 * Real.log (fu σ ^ 2)) 2 0 :=
    h2.congr_of_eventuallyEq (hrel.mono fun σ hσ => hσ)
  have h := hc.unique hc2
  linarith

/-- Eq. (10.4.31): with `σ° = Ma°Ka°` and `f̃_b = f̃_u(1 − Ka°)` (10.4.29), if `f̃_u(0) = 1` and
`df̃_u/dσ° = 1` (`weak_stretch_flux`), then `df̃_b/dKa° = Ma° − 1` at `Ka° = 0`, so
`f̃_b ≈ 1 + σ° − Ka°`. -/
theorem weak_stretch_downstream {fu : ℝ → ℝ} {Ma : ℝ} (h0 : fu 0 = 1) (hd : HasDerivAt fu 1 0) :
    HasDerivAt (fun Ka => fu (Ma * Ka) * (1 - Ka)) (Ma - 1) 0 := by
  have hd' : HasDerivAt fu 1 (Ma * 0) := by
    rw [mul_zero]
    exact hd
  have hc : HasDerivAt (fun Ka => fu (Ma * Ka)) (1 * (Ma * 1)) 0 :=
    hd'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul Ma)
  have hl : HasDerivAt (fun Ka : ℝ => 1 - Ka) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
  refine (hc.mul hl).congr_deriv ?_
  rw [mul_zero, h0]
  ring

/-- Eqs. (10.4.32)–(10.4.33): when diffusion follows the streamlines, the reaction sheet burns at the
planar value `f_b = f°`, and continuity `f_uA_u = f_bA_b` gives `f̃_u = A_b/A_u` and `f̃_b = 1`. -/
theorem streamline_diffusion_flux {fu fb Au Ab f0 : ℝ} (hAu : Au ≠ 0) (hf0 : f0 ≠ 0)
    (hm : fu * Au = fb * Ab) (hb : fb = f0) : fu / f0 = Ab / Au ∧ fb / f0 = 1 := by
  refine ⟨?_, by rw [hb, div_self hf0]⟩
  rw [div_eq_div_iff hf0 hAu]
  rw [hb] at hm
  linear_combination hm

/-- Eqs. (10.4.34)–(10.4.35): for the stationary spherical flame, the energy and species balances
`mc_p(T_b − T_u) = A_bq_cI` and `mY_u = A_bI`, with `I = B_C∫Ye^{−T_a/T}dr` over the reaction zone,
give `c_p(T_b − T_u) = q_cY_u`: the flame is adiabatic. -/
theorem spherical_flame_adiabatic {m cp Tb Tu Ab qc I Yu : ℝ} (hm : m ≠ 0)
    (h34 : m * cp * (Tb - Tu) = Ab * qc * I) (h35 : m * Yu = Ab * I) :
    cp * (Tb - Tu) = qc * Yu := by
  have key : m * (cp * (Tb - Tu) - qc * Yu) = 0 := by linear_combination h34 - qc * h35
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hm)

/-! ### Section 10.4.4: the counterflow flame with the explicit function `I(ỹ; Le)` -/

/-- `I(ỹ; Le) = ∫_∞^ỹ e^{−Le s²/2} ds`, written as `∫₀^ỹ e^{−Le s²/2} ds − ∫₀^∞ e^{−Le s²/2} ds`. -/
noncomputable def cfI (Le y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y, Real.exp (-(Le / 2) * s ^ 2))
    - ∫ s in Ioi (0 : ℝ), Real.exp (-(Le / 2) * s ^ 2)

/-- `dI(ỹ; Le)/dỹ = e^{−Le ỹ²/2}`. -/
theorem hasDerivAt_cfI (Le y : ℝ) : HasDerivAt (cfI Le) (Real.exp (-(Le / 2) * y ^ 2)) y := by
  have hc : Continuous fun s : ℝ => Real.exp (-(Le / 2) * s ^ 2) := by
    fun_prop
  have h := ((hc.integral_hasStrictDerivAt 0 y).hasDerivAt).sub_const
    (∫ s in Ioi (0 : ℝ), Real.exp (-(Le / 2) * s ^ 2))
  exact h

/-- `I(ỹ; Le) → 0` as `ỹ → ∞`. -/
theorem cfI_tendsto_atTop {Le : ℝ} (hLe : 0 < Le) : Tendsto (cfI Le) atTop (𝓝 0) := by
  have hint : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(Le / 2) * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (half_pos hLe)).integrableOn
  have h := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id).sub_const
    (∫ s in Ioi (0 : ℝ), Real.exp (-(Le / 2) * s ^ 2))
  rw [sub_self] at h
  exact h

/-- `I(ỹ; Le) < 0`: `I` is strictly increasing and tends to `0`. -/
theorem cfI_neg {Le : ℝ} (hLe : 0 < Le) (y : ℝ) : cfI Le y < 0 := by
  have hmono : StrictMono (cfI Le) := strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_cfI Le x).deriv]
    exact Real.exp_pos _
  have hle : cfI Le (y + 1) ≤ 0 := hmono.monotone.ge_of_tendsto (cfI_tendsto_atTop hLe) (y + 1)
  have hlt : cfI Le y < cfI Le (y + 1) := hmono (by linarith)
  linarith

/-- The derivative of the Gaussian `e^{−bỹ²/2}`. -/
theorem hasDerivAt_gauss (b y : ℝ) :
    HasDerivAt (fun y => Real.exp (-(b / 2) * y ^ 2)) (-(b * y) * Real.exp (-(b / 2) * y ^ 2)) y := by
  have hq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  exact ((hq.const_mul (-(b / 2))).exp).congr_deriv (by ring)

/-- Eqs. (10.4.44)–(10.4.45): the outer profiles `T̃₀⁺ = T̃_u + (T̃_f − T̃_u)I(ỹ; 1)/I(ỹ_f; 1)` and
`Ỹ₀⁺ = 1 − I(ỹ; Le)/I(ỹ_f; Le)` meet the upstream conditions `T̃ → T̃_u`, `Ỹ → 1` as `ỹ → ∞`; on the
burned side the uniform state `T̃ = T̃_f`, `Ỹ = 0` satisfies (10.4.42)–(10.4.43), whose reaction term
vanishes with `Ỹ`, and the downstream condition (10.4.45). -/
theorem counterflow_boundary_conditions {Le Tu Tf yf Da Ta : ℝ} (hLe : 0 < Le) :
    Tendsto (fun y => Tu + (Tf - Tu) * (cfI 1 y / cfI 1 yf)) atTop (𝓝 Tu) ∧
      Tendsto (fun y => 1 - cfI Le y / cfI Le yf) atTop (𝓝 1) ∧
      (∀ y : ℝ, (0 : ℝ) + y * 0 = -(Da * 0 * Real.exp (-Ta / Tf)) ∧
        1 / Le * 0 + y * 0 = Da * 0 * Real.exp (-Ta / Tf)) := by
  refine ⟨?_, ?_, fun y => ⟨by ring, by ring⟩⟩
  · have h := (((cfI_tendsto_atTop one_pos).div_const (cfI 1 yf)).const_mul (Tf - Tu)).const_add Tu
    rw [zero_div, mul_zero, add_zero] at h
    exact h
  · have h := ((cfI_tendsto_atTop hLe).div_const (cfI Le yf)).const_sub 1
    rw [zero_div, sub_zero] at h
    exact h

/-- Eq. (10.4.50): with `T̃_in = T̃_f − εθ(χ)`, `Ỹ_in = εφ(χ)`, `χ = (ỹ − ỹ_f)/ε`, and `ε = T̃_f²/T̃_a`, so that
`dT̃/dỹ = −θ′` and `d²T̃/dỹ² = −θ″/ε` (`Asymptotic.inner_profile_derivs`), the energy equation (10.4.42)
`T̃″ + ỹT̃′ = −Da_CỸe^{−T̃_a/T̃}` is exactly `θ″ + εỹθ′ = (Δ/2)φ exp[−θ/(1 − εθ/T̃_f)]` with
`Δ = 2ε²Da_C e^{−T̃_a/T̃_f}`; to leading order this is (10.4.51). -/
theorem counterflow_inner_equation {ε Da Ta Tf θ φ d2θ dθ y : ℝ} (hε : ε ≠ 0) (hTf : Tf ≠ 0)
    (hεTa : ε * Ta = Tf ^ 2) (hden : Tf - ε * θ ≠ 0) :
    -(d2θ / ε) + y * -dθ = -Da * (ε * φ) * Real.exp (-Ta / (Tf - ε * θ)) ↔
      d2θ + ε * y * dθ = (2 * ε ^ 2 * Da * Real.exp (-Ta / Tf)) / 2 * φ
        * Real.exp (-θ / (1 - ε * θ / Tf)) := by
  have hden' : Tf + ε * -θ ≠ 0 := by rwa [mul_neg, ← sub_eq_add_neg]
  have e : Real.exp (-Ta / (Tf - ε * θ))
      = Real.exp (-Ta / Tf) * Real.exp (-θ / (1 - ε * θ / Tf)) := by
    have h := Limit.arrhenius_perturbation (θ := -θ) hTf hεTa hden'
    rw [show Tf - ε * θ = Tf + ε * -θ by ring, show 1 - ε * θ / Tf = 1 + ε * -θ / Tf by ring]
    exact h
  rw [e]
  generalize Real.exp (-Ta / Tf) = A
  generalize Real.exp (-θ / (1 - ε * θ / Tf)) = B
  constructor
  · intro h
    have e1 : d2θ + ε * y * dθ = -ε * (-(d2θ / ε) + y * -dθ) := by field_simp_ring
    rw [e1, h]
    ring
  · intro h
    have e1 : d2θ = 2 * ε ^ 2 * Da * A / 2 * φ * B - ε * y * dθ := by linear_combination h
    rw [e1]
    field_simp_ring

/-- Eqs. (10.4.54)–(10.4.55): the perturbed outer solutions `T̃⁺_out = T̃₀⁺ − εc₁I(ỹ; 1)/I(ỹ_f; 1)` and
`Ỹ⁺_out = Ỹ₀⁺ + εc₂I(ỹ; Le)/I(ỹ_f; Le)` (in the statement, `c₁` and `c₂` stand for `εc₁` and `εc₂`)
satisfy the reaction-free equations `T̃″ + ỹT̃′ = 0` and `Le⁻¹Ỹ″ + ỹỸ′ = 0` (the second derivatives
are `−ỹT̃′` and `−LeỹỸ′`) and the upstream conditions (10.4.44). -/
theorem counterflow_outer_perturbed {Le Tu Tf yf c1 c2 : ℝ} (hLe : 0 < Le) (y : ℝ) :
    HasDerivAt (fun y => Tu + (Tf - Tu - c1) * (cfI 1 y / cfI 1 yf))
        ((Tf - Tu - c1) * (Real.exp (-(1 / 2) * y ^ 2) / cfI 1 yf)) y ∧
      HasDerivAt (fun y => (Tf - Tu - c1) * (Real.exp (-(1 / 2) * y ^ 2) / cfI 1 yf))
        (-(1 * y) * ((Tf - Tu - c1) * (Real.exp (-(1 / 2) * y ^ 2) / cfI 1 yf))) y ∧
      HasDerivAt (fun y => 1 + (c2 - 1) * (cfI Le y / cfI Le yf))
        ((c2 - 1) * (Real.exp (-(Le / 2) * y ^ 2) / cfI Le yf)) y ∧
      HasDerivAt (fun y => (c2 - 1) * (Real.exp (-(Le / 2) * y ^ 2) / cfI Le yf))
        (-(Le * y) * ((c2 - 1) * (Real.exp (-(Le / 2) * y ^ 2) / cfI Le yf))) y ∧
      Tendsto (fun y => Tu + (Tf - Tu - c1) * (cfI 1 y / cfI 1 yf)) atTop (𝓝 Tu) ∧
      Tendsto (fun y => 1 + (c2 - 1) * (cfI Le y / cfI Le yf)) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_cfI 1 y).div_const (cfI 1 yf)).const_mul (Tf - Tu - c1)).const_add Tu
  · exact (((hasDerivAt_gauss 1 y).div_const (cfI 1 yf)).const_mul (Tf - Tu - c1)).congr_deriv
      (by ring)
  · exact (((hasDerivAt_cfI Le y).div_const (cfI Le yf)).const_mul (c2 - 1)).const_add 1
  · exact (((hasDerivAt_gauss Le y).div_const (cfI Le yf)).const_mul (c2 - 1)).congr_deriv
      (by ring)
  · have h := (((cfI_tendsto_atTop one_pos).div_const (cfI 1 yf)).const_mul (Tf - Tu - c1)).const_add
      Tu
    rw [zero_div, mul_zero, add_zero] at h
    exact h
  · have h := (((cfI_tendsto_atTop hLe).div_const (cfI Le yf)).const_mul (c2 - 1)).const_add 1
    rw [zero_div, mul_zero, add_zero] at h
    exact h

/-- Eq. (10.4.56), exactly: `I(ỹ_f + χ; Le) = I(ỹ_f; Le) + e^{−Le ỹ_f²/2}∫₀^χ e^{−Le(ỹ_f s + s²/2)} ds`. -/
theorem cfI_shift (Le yf χ : ℝ) :
    cfI Le (yf + χ) = cfI Le yf
      + Real.exp (-(Le / 2) * yf ^ 2) * ∫ s in (0 : ℝ)..χ, Real.exp (-(Le * (yf * s + s ^ 2 / 2))) := by
  have hc : Continuous fun s : ℝ => Real.exp (-(Le / 2) * s ^ 2) := by
    fun_prop
  have h1 : (∫ s in (0 : ℝ)..(yf + χ), Real.exp (-(Le / 2) * s ^ 2))
      - ∫ s in (0 : ℝ)..yf, Real.exp (-(Le / 2) * s ^ 2)
      = ∫ s in yf..(yf + χ), Real.exp (-(Le / 2) * s ^ 2) :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have h2 : (∫ s in (0 : ℝ)..χ, Real.exp (-(Le / 2) * (yf + s) ^ 2))
      = ∫ s in (yf + 0)..(yf + χ), Real.exp (-(Le / 2) * s ^ 2) :=
    intervalIntegral.integral_comp_add_left (fun s => Real.exp (-(Le / 2) * s ^ 2)) yf
  have h3 : (fun s => Real.exp (-(Le / 2) * (yf + s) ^ 2))
      = fun s => Real.exp (-(Le / 2) * yf ^ 2) * Real.exp (-(Le * (yf * s + s ^ 2 / 2))) := by
    funext s
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, intervalIntegral.integral_const_mul, add_zero] at h2
  simp only [cfI]
  linear_combination h1 - h2

/-- Eqs. (10.4.56)–(10.4.57) and (10.4.59): the outer solutions written in the inner variable
`ỹ = ỹ_f + εχ`. The scaled deviation of `T̃⁺_out = T̃₀⁺ + εT̃₁` (with `T̃₁ = −c₁I(ỹ; 1)/I(ỹ_f; 1)`) from `T̃_f`
tends to `(dT̃₀⁺/dỹ)_f χ − c₁`, and that of `Ỹ⁺_out = Ỹ₀⁺ + εc₂I(ỹ; Le)/I(ỹ_f; Le)` from `0` tends to
`(dỸ₀⁺/dỹ)_f χ + c₂`. Matching with `T̃_in = T̃_f − εθ` and `Ỹ_in = εφ` gives `θ ∼ c₁ − (dT̃₀⁺/dỹ)_f χ` and
`φ ∼ c₂ + (dỸ₀⁺/dỹ)_f χ` as `χ → ∞`. -/
theorem counterflow_matching_expansions {Le Tu Tf yf c1 c2 χ : ℝ} (h1 : cfI 1 yf ≠ 0)
    (hL : cfI Le yf ≠ 0) :
    Tendsto (fun ε => (Tu + (Tf - Tu) * (cfI 1 (yf + ε * χ) / cfI 1 yf)
        + ε * (-c1 * (cfI 1 (yf + ε * χ) / cfI 1 yf)) - Tf) / ε) (𝓝[≠] 0)
      (𝓝 ((Tf - Tu) * (Real.exp (-(1 / 2) * yf ^ 2) / cfI 1 yf) * χ - c1)) ∧
    Tendsto (fun ε => (1 - cfI Le (yf + ε * χ) / cfI Le yf
        + ε * (c2 * (cfI Le (yf + ε * χ) / cfI Le yf)) - 0) / ε) (𝓝[≠] 0)
      (𝓝 (-(Real.exp (-(Le / 2) * yf ^ 2) / cfI Le yf) * χ + c2)) := by
  constructor
  · have hT0 : HasDerivAt (fun y => Tu + (Tf - Tu) * (cfI 1 y / cfI 1 yf))
        ((Tf - Tu) * (Real.exp (-(1 / 2) * yf ^ 2) / cfI 1 yf)) yf :=
      (((hasDerivAt_cfI 1 yf).div_const (cfI 1 yf)).const_mul (Tf - Tu)).const_add Tu
    have hT1 : ContinuousAt (fun y => -c1 * (cfI 1 y / cfI 1 yf)) yf :=
      continuousAt_const.mul ((hasDerivAt_cfI 1 yf).continuousAt.div_const (cfI 1 yf))
    have h := outer_in_inner_expansion (χ := χ) hT0 hT1
    have e1 : Tu + (Tf - Tu) * (cfI 1 yf / cfI 1 yf) = Tf := by
      rw [div_self h1]
      ring
    have e2 : -c1 * (cfI 1 yf / cfI 1 yf) = -c1 := by
      rw [div_self h1]
      ring
    rw [e1, e2] at h
    convert h using 2
  · have hY0 : HasDerivAt (fun y => 1 - cfI Le y / cfI Le yf)
        (-(Real.exp (-(Le / 2) * yf ^ 2) / cfI Le yf)) yf :=
      ((hasDerivAt_cfI Le yf).div_const (cfI Le yf)).const_sub 1
    have hY1 : ContinuousAt (fun y => c2 * (cfI Le y / cfI Le yf)) yf :=
      continuousAt_const.mul ((hasDerivAt_cfI Le yf).continuousAt.div_const (cfI Le yf))
    have h := outer_in_inner_expansion (χ := χ) hY0 hY1
    have e1 : 1 - cfI Le yf / cfI Le yf = 0 := by
      rw [div_self hL]
      ring
    have e2 : c2 * (cfI Le yf / cfI Le yf) = c2 := by
      rw [div_self hL]
      ring
    rw [e1, e2] at h
    exact h

/-- Eqs. (10.4.57)–(10.4.60): if the inner profile matches the outer one, `θ(χ) + aχ → c₁` as `χ → ∞`,
and its slope has a limit, then the slope is `(dθ/dχ)_∞ = −a`; with `a = (dT̃₀⁺/dỹ)_f
= (T̃_f − T̃_u)e^{−ỹ_f²/2}/I(ỹ_f; 1)` this is (10.4.58), and with `θ → φ`, `a → −(dỸ₀⁺/dỹ)_f` it is (10.4.60). -/
theorem counterflow_matching_slope {θ θ' : ℝ → ℝ} {a c1 s : ℝ} (hθ : ∀ χ, HasDerivAt θ (θ' χ) χ)
    (hm : Tendsto (fun χ => θ χ + a * χ) atTop (𝓝 c1)) (hs : Tendsto θ' atTop (𝓝 s)) :
    s = -a := by
  have hf : ∀ χ, HasDerivAt (fun χ => θ χ + a * χ) (θ' χ + a) χ := fun χ =>
    ((hθ χ).add ((hasDerivAt_id' χ).const_mul a)).congr_deriv (by ring)
  have h := PremixedFlame.deriv_tendsto_zero_of_tendsto hf hm (hs.add_const a)
  linarith

/-- Eq. (10.4.63): the burned gas leaves the reaction sheet with the flow `v = −aỹ`, so
`f_b = ρ(−v)_f = ρay_f`; with `ỹ_f = y_f/[(λ/c_p)/ρa]^{1/2}` and `Ka° = (λ/c_p)(ρa)/(f°)²`,
`(f_b/f°)² = Ka°ỹ_f²`. -/
theorem counterflow_downstream_flux {ρ a yf k f0 : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hk : 0 < k)
    (hf0 : f0 ≠ 0) :
    ρ * -(-(a * yf)) = ρ * a * yf ∧
      (ρ * a * yf / f0) ^ 2 = k * (ρ * a) / f0 ^ 2 * (yf / Real.sqrt (k / (ρ * a))) ^ 2 := by
  refine ⟨by ring, ?_⟩
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hk0 : k ≠ 0 := hk.ne'
  rw [div_pow yf (Real.sqrt (k / (ρ * a))) 2,
    Real.sq_sqrt (div_nonneg hk.le (mul_pos hρ ha).le)]
  field_simp_ring

/-! ### Eq. (10.4.64): the Gaussian tail and the weakly stretched counterflow flame -/

/-- The limits `1/(bỹ)`, `1/(b²ỹ³)`, `3/(b³ỹ⁵) → 0` as `ỹ → ∞`. -/
theorem tendsto_gauss_poly {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℝ => 1 / (b * z)) atTop (𝓝 0) ∧
      Tendsto (fun z : ℝ => 1 / (b ^ 2 * z ^ 3)) atTop (𝓝 0) ∧
      Tendsto (fun z : ℝ => 3 / (b ^ 3 * z ^ 5)) atTop (𝓝 0) :=
  ⟨tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hb),
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (pow_pos hb 2)),
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (pow_pos hb 3))⟩

/-- `e^{−bỹ²/2} → 0` as `ỹ → ∞`. -/
theorem tendsto_gauss_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y => Real.exp (-(b / 2) * y ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => b / 2 * y ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos hb)
  have h2 : Tendsto (fun y : ℝ => -(b / 2) * y ^ 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp h1).congr fun y => by
      show -(b / 2 * y ^ 2) = -(b / 2) * y ^ 2
      ring
  exact Real.tendsto_exp_atBot.comp h2

/-- The derivative of the lower comparison function `e^{−bỹ²/2}[1/(bỹ) − 1/(b²ỹ³)]` is
`e^{−bỹ²/2}[3/(b²ỹ⁴) − 1]`. -/
theorem hasDerivAt_gauss_lower {b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun y => Real.exp (-(b / 2) * y ^ 2) * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3)))
      (Real.exp (-(b / 2) * x ^ 2) * (3 / (b ^ 2 * x ^ 4) - 1)) x := by
  have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hA : HasDerivAt (fun y => 1 / (b * y)) ((0 * (b * x) - 1 * (b * 1)) / (b * x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_mul b) (mul_ne_zero hb hx)
  have hB : HasDerivAt (fun y => 1 / (b ^ 2 * y ^ 3))
      ((0 * (b ^ 2 * x ^ 3) - 1 * (b ^ 2 * (3 * x ^ 2))) / (b ^ 2 * x ^ 3) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div (hp3.const_mul (b ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 3 hx))
  refine ((hasDerivAt_gauss b x).mul (hA.sub hB)).congr_deriv ?_
  field_simp_ring

/-- The derivative of the upper comparison function
`e^{−bỹ²/2}[1/(bỹ) − 1/(b²ỹ³) + 3/(b³ỹ⁵)]` is `e^{−bỹ²/2}[−1 − 15/(b³ỹ⁶)]`. -/
theorem hasDerivAt_gauss_upper {b x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun y => Real.exp (-(b / 2) * y ^ 2)
        * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3) + 3 / (b ^ 3 * y ^ 5)))
      (Real.exp (-(b / 2) * x ^ 2) * (-1 - 15 / (b ^ 3 * x ^ 6))) x := by
  have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hp5 : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have hA : HasDerivAt (fun y => 1 / (b * y)) ((0 * (b * x) - 1 * (b * 1)) / (b * x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_mul b) (mul_ne_zero hb hx)
  have hB : HasDerivAt (fun y => 1 / (b ^ 2 * y ^ 3))
      ((0 * (b ^ 2 * x ^ 3) - 1 * (b ^ 2 * (3 * x ^ 2))) / (b ^ 2 * x ^ 3) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div (hp3.const_mul (b ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 3 hx))
  have hC : HasDerivAt (fun y => 3 / (b ^ 3 * y ^ 5))
      ((0 * (b ^ 3 * x ^ 5) - 3 * (b ^ 3 * (5 * x ^ 4))) / (b ^ 3 * x ^ 5) ^ 2) x :=
    (hasDerivAt_const x (3 : ℝ)).div (hp5.const_mul (b ^ 3))
      (mul_ne_zero (pow_ne_zero 3 hb) (pow_ne_zero 5 hx))
  refine ((hasDerivAt_gauss b x).mul ((hA.sub hB).add hC)).congr_deriv ?_
  field_simp_ring

/-- The lower comparison function plus `I(ỹ; b)` tends to `0` as `ỹ → ∞`. -/
theorem tendsto_gauss_lower_sum {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z => cfI b z + Real.exp (-(b / 2) * z ^ 2) * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3)))
      atTop (𝓝 0) := by
  obtain ⟨h1, h2, -⟩ := tendsto_gauss_poly hb
  have h := (cfI_tendsto_atTop hb).add ((tendsto_gauss_atTop hb).mul (h1.sub h2))
  rw [show (0 : ℝ) + 0 * (0 - 0) = 0 by ring] at h
  exact h

/-- The upper comparison function plus `I(ỹ; b)` tends to `0` as `ỹ → ∞`. -/
theorem tendsto_gauss_upper_sum {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z => cfI b z + Real.exp (-(b / 2) * z ^ 2)
      * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3) + 3 / (b ^ 3 * z ^ 5))) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := tendsto_gauss_poly hb
  have h := (cfI_tendsto_atTop hb).add ((tendsto_gauss_atTop hb).mul ((h1.sub h2).add h3))
  rw [show (0 : ℝ) + 0 * (0 - 0 + 0) = 0 by ring] at h
  exact h

/-- The lower bound on the Gaussian tail: for `ỹ > 0`,
`∫_ỹ^∞ e^{−bs²/2} ds ≥ e^{−bỹ²/2}[1/(bỹ) − 1/(b²ỹ³)]`. -/
theorem gauss_tail_lower {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    Real.exp (-(b / 2) * y ^ 2) * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3)) ≤ -cfI b y := by
  have hmono : ∀ z, y ≤ z →
      cfI b y + Real.exp (-(b / 2) * y ^ 2) * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3))
        ≤ cfI b z + Real.exp (-(b / 2) * z ^ 2) * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3)) := by
    intro z hz
    refine le_of_hasDerivAt_nonneg
      (f := fun z => cfI b z + Real.exp (-(b / 2) * z ^ 2) * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3)))
      (f' := fun x => Real.exp (-(b / 2) * x ^ 2)
        + Real.exp (-(b / 2) * x ^ 2) * (3 / (b ^ 2 * x ^ 4) - 1)) hz ?_ ?_
    · intro x hx
      exact (hasDerivAt_cfI b x).add (hasDerivAt_gauss_lower hb.ne' (lt_of_lt_of_le hy hx.1).ne')
    · intro x hx
      have hx0 : 0 < x := lt_trans hy hx.1
      show 0 ≤ Real.exp (-(b / 2) * x ^ 2)
        + Real.exp (-(b / 2) * x ^ 2) * (3 / (b ^ 2 * x ^ 4) - 1)
      have e : Real.exp (-(b / 2) * x ^ 2)
          + Real.exp (-(b / 2) * x ^ 2) * (3 / (b ^ 2 * x ^ 4) - 1)
          = Real.exp (-(b / 2) * x ^ 2) * (3 / (b ^ 2 * x ^ 4)) := by ring
      rw [e]
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg b) (pow_nonneg hx0.le 4)))
  have h : cfI b y + Real.exp (-(b / 2) * y ^ 2) * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3)) ≤ 0 :=
    ge_of_tendsto (tendsto_gauss_lower_sum hb) (Filter.eventually_atTop.mpr ⟨y, hmono⟩)
  linarith

/-- The upper bound on the Gaussian tail: for `ỹ > 0`,
`∫_ỹ^∞ e^{−bs²/2} ds ≤ e^{−bỹ²/2}[1/(bỹ) − 1/(b²ỹ³) + 3/(b³ỹ⁵)]`. -/
theorem gauss_tail_upper {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    -cfI b y ≤ Real.exp (-(b / 2) * y ^ 2)
      * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3) + 3 / (b ^ 3 * y ^ 5)) := by
  have hmono : ∀ z, y ≤ z →
      -(cfI b y + Real.exp (-(b / 2) * y ^ 2)
          * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3) + 3 / (b ^ 3 * y ^ 5)))
        ≤ -(cfI b z + Real.exp (-(b / 2) * z ^ 2)
          * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3) + 3 / (b ^ 3 * z ^ 5))) := by
    intro z hz
    refine le_of_hasDerivAt_nonneg
      (f := fun z => -(cfI b z + Real.exp (-(b / 2) * z ^ 2)
        * (1 / (b * z) - 1 / (b ^ 2 * z ^ 3) + 3 / (b ^ 3 * z ^ 5))))
      (f' := fun x => -(Real.exp (-(b / 2) * x ^ 2)
        + Real.exp (-(b / 2) * x ^ 2) * (-1 - 15 / (b ^ 3 * x ^ 6)))) hz ?_ ?_
    · intro x hx
      exact ((hasDerivAt_cfI b x).add
        (hasDerivAt_gauss_upper hb.ne' (lt_of_lt_of_le hy hx.1).ne')).neg
    · intro x hx
      have hx0 : 0 < x := lt_trans hy hx.1
      show 0 ≤ -(Real.exp (-(b / 2) * x ^ 2)
        + Real.exp (-(b / 2) * x ^ 2) * (-1 - 15 / (b ^ 3 * x ^ 6)))
      have e : -(Real.exp (-(b / 2) * x ^ 2)
          + Real.exp (-(b / 2) * x ^ 2) * (-1 - 15 / (b ^ 3 * x ^ 6)))
          = Real.exp (-(b / 2) * x ^ 2) * (15 / (b ^ 3 * x ^ 6)) := by ring
      rw [e]
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (by norm_num) (mul_nonneg (pow_nonneg hb.le 3) (pow_nonneg hx0.le 6)))
  have h : 0 ≤ cfI b y + Real.exp (-(b / 2) * y ^ 2)
      * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3) + 3 / (b ^ 3 * y ^ 5)) :=
    le_of_tendsto (tendsto_gauss_upper_sum hb) (Filter.eventually_atTop.mpr ⟨y, fun z hz => by
      have := hmono z hz
      linarith⟩)
  linarith

/-- The expansion of the Mills ratio used for (10.4.64): with `R_b(ỹ) = bỹe^{bỹ²/2}∫_ỹ^∞ e^{−bs²/2} ds`,
`ỹ²[R_b(ỹ) − 1] → −1/b` as `ỹ → ∞`, that is, `∫_ỹ^∞ e^{−bs²/2} ds = [e^{−bỹ²/2}/(bỹ)][1 − 1/(bỹ²) + ⋯]`. -/
theorem mills_ratio_expansion {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y => y ^ 2 * (-cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1)) atTop
      (𝓝 (-(1 / b))) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hup_lim : Tendsto (fun y : ℝ => -(1 / b) + 3 / (b ^ 2 * y ^ 2)) atTop (𝓝 (-(1 / b))) := by
    have h0 : Tendsto (fun y : ℝ => 3 / (b ^ 2 * y ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (pow_pos hb 2))
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => -(1 / b)) atTop (𝓝 (-(1 / b)))).add h0
    rw [add_zero] at h
    exact h
  have hlow : ∀ᶠ y in atTop,
      -(1 / b) ≤ y ^ 2 * (-cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy0 : y ≠ 0 := hy.ne'
    have hE : Real.exp (-(b / 2) * y ^ 2) * Real.exp (b / 2 * y ^ 2) = 1 := by
      rw [← Real.exp_add, show -(b / 2) * y ^ 2 + b / 2 * y ^ 2 = 0 by ring, Real.exp_zero]
    have hP : 0 ≤ b * y * Real.exp (b / 2 * y ^ 2) := (mul_pos (mul_pos hb hy) (Real.exp_pos _)).le
    have h1 := mul_le_mul_of_nonneg_right (gauss_tail_lower hb hy) hP
    have e1 : Real.exp (-(b / 2) * y ^ 2) * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3))
          * (b * y * Real.exp (b / 2 * y ^ 2))
        = Real.exp (-(b / 2) * y ^ 2) * Real.exp (b / 2 * y ^ 2) * (1 - 1 / (b * y ^ 2)) := by
      field_simp_ring
    rw [e1, hE, one_mul] at h1
    have e2 : y ^ 2 * (1 - 1 / (b * y ^ 2) - 1) = -(1 / b) := by field_simp_ring
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    calc -(1 / b) = y ^ 2 * (1 - 1 / (b * y ^ 2) - 1) := e2.symm
      _ ≤ y ^ 2 * (-cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hy2
        have e3 : -cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2)
            = -cfI b y * (b * y * Real.exp (b / 2 * y ^ 2)) := by ring
        rw [e3]
        linarith
  have hup : ∀ᶠ y in atTop,
      y ^ 2 * (-cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1) ≤ -(1 / b) + 3 / (b ^ 2 * y ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy0 : y ≠ 0 := hy.ne'
    have hE : Real.exp (-(b / 2) * y ^ 2) * Real.exp (b / 2 * y ^ 2) = 1 := by
      rw [← Real.exp_add, show -(b / 2) * y ^ 2 + b / 2 * y ^ 2 = 0 by ring, Real.exp_zero]
    have hP : 0 ≤ b * y * Real.exp (b / 2 * y ^ 2) := (mul_pos (mul_pos hb hy) (Real.exp_pos _)).le
    have h1 := mul_le_mul_of_nonneg_right (gauss_tail_upper hb hy) hP
    have e1 : Real.exp (-(b / 2) * y ^ 2)
          * (1 / (b * y) - 1 / (b ^ 2 * y ^ 3) + 3 / (b ^ 3 * y ^ 5))
          * (b * y * Real.exp (b / 2 * y ^ 2))
        = Real.exp (-(b / 2) * y ^ 2) * Real.exp (b / 2 * y ^ 2)
          * (1 - 1 / (b * y ^ 2) + 3 / (b ^ 2 * y ^ 4)) := by
      field_simp_ring
    rw [e1, hE, one_mul] at h1
    have e2 : y ^ 2 * (1 - 1 / (b * y ^ 2) + 3 / (b ^ 2 * y ^ 4) - 1)
        = -(1 / b) + 3 / (b ^ 2 * y ^ 2) := by
      field_simp_ring
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    calc y ^ 2 * (-cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2) - 1)
        ≤ y ^ 2 * (1 - 1 / (b * y ^ 2) + 3 / (b ^ 2 * y ^ 4) - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hy2
          have e3 : -cfI b y * (b * y) * Real.exp (b / 2 * y ^ 2)
              = -cfI b y * (b * y * Real.exp (b / 2 * y ^ 2)) := by ring
          rw [e3]
          linarith
      _ = -(1 / b) + 3 / (b ^ 2 * y ^ 2) := e2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hlow hup

/-- Eq. (10.4.64): for weak stretch (`ỹ_f → ∞`), the flame temperature (10.4.61),
`T̃_f − T̃_u = e^{(1−Le)ỹ_f²/2}I(ỹ_f; 1)/[Le I(ỹ_f; Le)]`, satisfies
`ỹ_f²(T̃_f − T̃_u − 1) → 1/Le − 1`, that is, `T̃_f − T̃_u ≈ 1 + (1/Le − 1)/ỹ_f²`. -/
theorem counterflow_weak_stretch_temperature {Le : ℝ} (hLe : 0 < Le) :
    Tendsto (fun y => y ^ 2 * (Real.exp ((1 - Le) * y ^ 2 / 2) * cfI 1 y / (Le * cfI Le y) - 1))
      atTop (𝓝 (1 / Le - 1)) := by
  have h1 := mills_ratio_expansion (one_pos : (0 : ℝ) < 1)
  have hL := mills_ratio_expansion hLe
  have hRL : Tendsto (fun y => -cfI Le y * (Le * y) * Real.exp (Le / 2 * y ^ 2)) atTop (𝓝 1) := by
    have h0 := hL.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h2 := h0.add_const 1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
    show y ^ 2 * (-cfI Le y * (Le * y) * Real.exp (Le / 2 * y ^ 2) - 1) / y ^ 2 + 1
      = -cfI Le y * (Le * y) * Real.exp (Le / 2 * y ^ 2)
    field_simp_ring
  have hlim := (h1.sub hL).div hRL one_ne_zero
  have e : (-(1 / 1) - -(1 / Le)) / 1 = 1 / Le - 1 := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hy0 : y ≠ 0 := hy.ne'
  have hLe0 : Le ≠ 0 := hLe.ne'
  have hA : cfI 1 y ≠ 0 := (cfI_neg one_pos y).ne
  have hB : cfI Le y ≠ 0 := (cfI_neg hLe y).ne
  have hE1 : Real.exp (1 / 2 * y ^ 2)
      = Real.exp ((1 - Le) * y ^ 2 / 2) * Real.exp (Le / 2 * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEL : Real.exp (Le / 2 * y ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  show (y ^ 2 * (-cfI 1 y * (1 * y) * Real.exp (1 / 2 * y ^ 2) - 1)
      - y ^ 2 * (-cfI Le y * (Le * y) * Real.exp (Le / 2 * y ^ 2) - 1))
      / (-cfI Le y * (Le * y) * Real.exp (Le / 2 * y ^ 2))
    = y ^ 2 * (Real.exp ((1 - Le) * y ^ 2 / 2) * cfI 1 y / (Le * cfI Le y) - 1)
  rw [hE1]
  field_simp_ring

/-- Eq. (10.4.65): with `ỹ_f² = f̃_b²/Ka°` (from (10.4.63)), the quartic `Ka°ỹ_f⁴ − ỹ_f² + C = 0` is
`f̃_b⁴ − f̃_b² + CKa° = 0`. -/
theorem counterflow_quartic_scaling {Ka y fb C : ℝ} (hKa : Ka ≠ 0) (hy : y ^ 2 = fb ^ 2 / Ka) :
    Ka * y ^ 4 - y ^ 2 + C = 0 ↔ fb ^ 4 - fb ^ 2 + C * Ka = 0 := by
  have e : Ka * y ^ 4 - y ^ 2 + C = (fb ^ 4 - fb ^ 2 + C * Ka) / Ka := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    field_simp_ring
  rw [e, div_eq_zero_iff]
  simp [hKa]

/-- Eq. (10.4.65): the branch `f̃_b = {[1 + (1 − 4CKa°)^{1/2}]/2}^{1/2}` solves the quartic, and it has
`df̃_b/dKa° = −C/2` at `Ka° = 0`; this reproduces (10.4.31), `f̃_b ≈ 1 + (Ma° − 1)Ka°`, exactly when
`C = 2(1 − Ma°)`. -/
theorem counterflow_flux_quartic {C K Ma : ℝ} (h : 0 ≤ 1 - 4 * C * K) :
    Real.sqrt ((1 + Real.sqrt (1 - 4 * C * K)) / 2) ^ 4
        - Real.sqrt ((1 + Real.sqrt (1 - 4 * C * K)) / 2) ^ 2 + C * K = 0 ∧
      HasDerivAt (fun K => Real.sqrt ((1 + Real.sqrt (1 - 4 * C * K)) / 2)) (-(C / 2)) 0 ∧
      (-(C / 2) = Ma - 1 ↔ C = 2 * (1 - Ma)) := by
  refine ⟨?_, ?_, by constructor <;> intro h <;> linarith⟩
  · have hs := Real.sq_sqrt h
    have hnn : 0 ≤ (1 + Real.sqrt (1 - 4 * C * K)) / 2 := by positivity
    have hF := Real.sq_sqrt hnn
    have e : Real.sqrt ((1 + Real.sqrt (1 - 4 * C * K)) / 2) ^ 4
        = (Real.sqrt ((1 + Real.sqrt (1 - 4 * C * K)) / 2) ^ 2) ^ 2 := by ring
    rw [e, hF]
    linear_combination hs / 4
  · have hg : HasDerivAt (fun K : ℝ => 1 - 4 * C * K) (-(4 * C * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (4 * C)).const_sub 1
    have hs : HasDerivAt (fun K : ℝ => Real.sqrt (1 - 4 * C * K))
        (-(4 * C * 1) / (2 * Real.sqrt (1 - 4 * C * 0))) 0 := hg.sqrt (by norm_num)
    have hh : HasDerivAt (fun K : ℝ => (1 + Real.sqrt (1 - 4 * C * K)) / 2)
        (-(4 * C * 1) / (2 * Real.sqrt (1 - 4 * C * 0)) / 2) 0 := (hs.const_add 1).div_const 2
    have h0 : Real.sqrt (1 - 4 * C * 0) = 1 := by norm_num
    have h1 : Real.sqrt ((1 + Real.sqrt (1 - 4 * C * 0)) / 2) = 1 := by
      rw [h0]
      norm_num
    have hF := hh.sqrt (by rw [h0]; norm_num)
    refine hF.congr_deriv ?_
    rw [h1, h0]
    ring

/-! ### Section 10.6: the upstream Markstein length -/

/-- Eq. (10.6.4): with `f̃_u = 1 + σ° = 1 + Ma°Ka°` (10.4.30), `Ka° = ℓ_T°κ/s_u°`, and `s_u = s_u°f̃_u`, the
upstream flame speed is linear in the stretch rate, `s_u = s_u° + L_uκ`, with `L_u = Ma°ℓ_T°`. -/
theorem upstream_markstein_length {su su0 fut Ma Ka lT κ : ℝ} (hsu : su0 ≠ 0)
    (hfu : fut = 1 + Ma * Ka) (hKa : Ka = lT * κ / su0) (hs : su = su0 * fut) :
    su = su0 + Ma * lT * κ := by
  rw [hs, hfu, hKa]
  field_simp_ring

/-! ### Section 10.7.1: curvature-induced corner broadening -/

/-- Eq. (10.7.1): the curvature-corrected flame speed `f̃_u = 1 − ∇·ñ` (10.4.40), with the flame-scale
curvature `∇·ñ = ℓ̂_T°∇̂·n` written in the hydrodynamic scale, is `s̃_u = 1 − ℓ̂_T°∇̂·n`. -/
theorem curvature_flame_speed {su divnt lT divn : ℝ} (h40 : su = 1 - divnt)
    (hscale : divnt = lT * divn) : su = 1 - lT * divn := by
  rw [h40, hscale]

/-- Eq. (10.7.2), the curvature of the front `ŷ = f̂(x̂)`: with `ĝ = df̂/dx̂` and the upstream normal
`n = (ĝ, −1)/(1 + ĝ²)^{1/2}`, `∇·n = d[ĝ/(1 + ĝ²)^{1/2}]/dx̂ = (dĝ/dx̂)/(1 + ĝ²)^{3/2}`. -/
theorem curvature_of_graph {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => g x / Real.sqrt (1 + g x ^ 2))
      (g' / ((1 + g x ^ 2) * Real.sqrt (1 + g x ^ 2))) x :=
  ((hasDerivAt_char_speed (g x)).comp x hg).congr_deriv (by ring)

/-- Eq. (10.7.2), the flame-speed equation: with `s̃_u = 1 − ℓ̂_T°∇̂·n` and `∇̂·n = ĝ_x/[(1 + ĝ²)(1 + ĝ²)^{1/2}]`,
the G-equation `−∂f̂/∂t̂ = s̃_u(1 + ĝ²)^{1/2}` (quiescent flow) is
`∂f̂/∂t̂ = −(1 + ĝ²)^{1/2} + ℓ̂_T°ĝ_x/(1 + ĝ²)`. -/
theorem corner_broadening_speed {ft g gx lT : ℝ}
    (hG : -ft = (1 - lT * (gx / ((1 + g ^ 2) * Real.sqrt (1 + g ^ 2)))) * Real.sqrt (1 + g ^ 2)) :
    ft = -Real.sqrt (1 + g ^ 2) + lT * gx / (1 + g ^ 2) := by
  have hpos : 0 < 1 + g ^ 2 := by positivity
  have hs0 : Real.sqrt (1 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hp0 : 1 + g ^ 2 ≠ 0 := hpos.ne'
  have e : (1 - lT * (gx / ((1 + g ^ 2) * Real.sqrt (1 + g ^ 2)))) * Real.sqrt (1 + g ^ 2)
      = Real.sqrt (1 + g ^ 2) - lT * gx / (1 + g ^ 2) := by
    field_simp_ring
  rw [e] at hG
  linarith

/-- Eq. (10.7.2), differentiated in `x̂`: if `∂f̂/∂t̂ = −(1 + ĝ²)^{1/2} + ℓ̂_T°ĝ_x/(1 + ĝ²)` and `ĝ_t` is the
`x̂`-derivative of `∂f̂/∂t̂`, then `ĝ_t + [ĝ/(1 + ĝ²)^{1/2}]ĝ_x = ∂[ℓ̂_T°ĝ_x/(1 + ĝ²)]/∂x̂`. -/
theorem corner_broadening_equation {g g' ft : ℝ → ℝ} {lT x gt D : ℝ}
    (hg : HasDerivAt g (g' x) x)
    (hft : ∀ x, ft x = -Real.sqrt (1 + g x ^ 2) + lT * g' x / (1 + g x ^ 2))
    (hgt : HasDerivAt ft gt x) (hD : HasDerivAt (fun x => lT * g' x / (1 + g x ^ 2)) D x) :
    gt + g x / Real.sqrt (1 + g x ^ 2) * g' x = D := by
  have hpos : 0 < 1 + g x ^ 2 := by positivity
  have h2 : HasDerivAt (fun x => 1 + g x ^ 2) (2 * g x * g' x) x :=
    ((hg.pow 2).const_add 1).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun x => -Real.sqrt (1 + g x ^ 2))
      (-(g x / Real.sqrt (1 + g x ^ 2) * g' x)) x :=
    (h2.sqrt hpos.ne').neg.congr_deriv (by ring)
  have hsum := hs.add hD
  have e : ft = fun x => -Real.sqrt (1 + g x ^ 2) + lT * g' x / (1 + g x ^ 2) := funext hft
  rw [e] at hgt
  have h := hgt.unique hsum
  linarith

/-- Eq. (10.7.3), the weakly wrinkled limit: `|ĝ/(1 + ĝ²)^{1/2} − ĝ| ≤ |ĝ|³/2` and
`0 ≤ 1 − 1/(1 + ĝ²) ≤ ĝ²`, so that for `|ĝ| ≪ 1` Eq. (10.7.2) reduces to Burgers' equation
`ĝ_t + ĝĝ_x = ℓ̂_T°ĝ_xx`. -/
theorem weak_wrinkle_bounds (g : ℝ) :
    |g / Real.sqrt (1 + g ^ 2) - g| ≤ |g| ^ 3 / 2 ∧ 0 ≤ 1 - 1 / (1 + g ^ 2) ∧
      1 - 1 / (1 + g ^ 2) ≤ g ^ 2 := by
  have hpos : 0 < 1 + g ^ 2 := by positivity
  have hp0 : 1 + g ^ 2 ≠ 0 := hpos.ne'
  have hs1 : 1 ≤ Real.sqrt (1 + g ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + g ^ 2 by nlinarith [sq_nonneg g])
    rwa [Real.sqrt_one] at h
  have hsu : Real.sqrt (1 + g ^ 2) ≤ 1 + g ^ 2 / 2 := by
    have h := Real.sqrt_le_sqrt (show 1 + g ^ 2 ≤ (1 + g ^ 2 / 2) ^ 2 by nlinarith [sq_nonneg (g ^ 2)])
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ 1 + g ^ 2 / 2 by positivity)] at h
  have e2 : 1 - 1 / (1 + g ^ 2) = g ^ 2 / (1 + g ^ 2) := by field_simp_ring
  refine ⟨?_, by rw [e2]; positivity, ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + g ^ 2) := ⟨_, rfl⟩
    rw [← hs] at hs1 hsu ⊢
    have hspos : 0 < s := by linarith
    have hs0 : s ≠ 0 := hspos.ne'
    have e : g / s - g = -(g * (s - 1) / s) := by field_simp_ring
    rw [e, abs_neg, abs_div, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - 1),
      abs_of_pos hspos]
    have hg2 : |g| ^ 2 = g ^ 2 := sq_abs g
    calc |g| * (s - 1) / s ≤ |g| * (s - 1) :=
          div_le_self (mul_nonneg (abs_nonneg g) (by linarith)) hs1
      _ ≤ |g| * (|g| ^ 2 / 2) := mul_le_mul_of_nonneg_left (by rw [hg2]; linarith) (abs_nonneg g)
      _ = |g| ^ 3 / 2 := by ring
  · rw [e2]
    exact div_le_self (sq_nonneg g) (by nlinarith [sq_nonneg g])

/-! ### Section 10.9: the flamefront stability problem -/

/-- Eq. (10.9.1): the burned-to-unburned density ratio `α° = 1/(1 + q̃_c)` lies in `(0, 1)` for `q̃_c > 0`. -/
theorem density_ratio_bounds {q : ℝ} (hq : 0 < q) : 0 < 1 / (1 + q) ∧ 1 / (1 + q) < 1 := by
  have hq1 : (0 : ℝ) < 1 + q := by linarith
  refine ⟨div_pos one_pos hq1, ?_⟩
  rw [div_lt_one hq1]
  linarith

/-- Eqs. (10.9.2)–(10.9.6) and (10.9.8), the base state. With `ρ̂_− = 1` and `ρ̂_+ = α° = 1/(1 + q̃_c)`, the
uniform velocities `ṽ_− = 1`, `ṽ_+ = 1 + q̃_c` satisfy continuity, and the pressures `p̃_− = −ĝŷ` and
`p̃_+ = −q̃_c − ĝŷ/(1 + q̃_c)` satisfy the steady Euler equation `0 = −dp̃/dŷ − ρ̂ĝ` (gravity along `−ŷ`). At
the planar front `ŷ = 0` (`V_f = 0`, `n = (0, −1)`) the mass flux `ρ̂ṽ` (10.9.4) and the normal momentum
`ρ̂ṽ² + p̃` (10.9.5) are continuous, and the tangential velocities vanish (10.9.6). -/
theorem flame_base_state {q g y : ℝ} (hq : 0 < q) :
    HasDerivAt (fun y => -g * y) (-g) y ∧ (0 : ℝ) = -(-g) - 1 * g ∧
      HasDerivAt (fun y => -q - g * y / (1 + q)) (-(g / (1 + q))) y ∧
      (0 : ℝ) = -(-(g / (1 + q))) - 1 / (1 + q) * g ∧
      1 / (1 + q) * (1 + q) = 1 * 1 ∧
      1 / (1 + q) * (1 + q) * (1 + q) + (-q - g * 0 / (1 + q)) = 1 * 1 * 1 + -g * 0 := by
  have hq1 : 1 + q ≠ 0 := by linarith
  refine ⟨((hasDerivAt_id' y).const_mul (-g)).congr_deriv (mul_one _), by ring, ?_,
    by field_simp_ring, by field_simp_ring, by field_simp_ring⟩
  exact ((((hasDerivAt_id' y).const_mul g).div_const (1 + q)).const_sub (-q)).congr_deriv (by ring)

/-- Eq. (10.9.7): the stretched flame speed `f̃_u = 1 − ∇·ñ + σ°` (10.4.41), with `∇·ñ = ℓ̂_T°∇̂·n` and
`σ° = Ma°Ka° = Ma°ℓ̂_T°K̂a°`, is `s̃_u = 1 + ℓ̂_T°(−∇̂·n + Ma°K̂a°)` in the hydrodynamic scale. -/
theorem stability_flame_speed {fu divnt σ lT divn Ma Ka : ℝ}
    (h41 : fu = 1 - divnt + σ) (hdiv : divnt = lT * divn) (hσ : σ = Ma * (lT * Ka)) :
    fu = 1 + lT * (-divn + Ma * Ka) := by
  rw [h41, hdiv, hσ]
  ring

/-- Eqs. (10.9.9)–(10.9.12), the linearization. About the base flow `(0, V)` with `ρ̂V = 1`, the
convective term of a perturbation is `V∂ṽ′/∂ŷ`, so `ρ̂(∂ṽ′/∂t̂ + V∂ṽ′/∂ŷ) = ρ̂∂ṽ′/∂t̂ + ∂ṽ′/∂ŷ` in each
component; a product of perturbations, `(V + εv)(εw)`, contributes only `Vw` at first order in `ε`. -/
theorem linearized_euler {ρ V ut uy v w : ℝ} (hm : ρ * V = 1) :
    ρ * (ut + V * uy) = ρ * ut + uy ∧
      HasDerivAt (fun ε : ℝ => (V + ε * v) * (ε * w)) (V * w) 0 := by
  refine ⟨by linear_combination uy * hm, ?_⟩
  have h1 : HasDerivAt (fun ε : ℝ => V + ε * v) (1 * v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add V
  have h2 : HasDerivAt (fun ε : ℝ => ε * w) (1 * w) 0 := (hasDerivAt_id' (0 : ℝ)).mul_const w
  exact (h1.mul h2).congr_deriv (by ring)

/-- Eq. (10.9.13): differentiating (10.9.11) in `x̂` and (10.9.12) in `ŷ`, adding, and using continuity
`∂ũ′/∂x̂ + ∂ṽ′/∂ŷ = 0` (10.9.9), differentiated in `t̂` and `ŷ`, with symmetric mixed partial derivatives:
`∂²p̃′/∂x̂² + ∂²p̃′/∂ŷ² = 0`. -/
theorem pressure_laplace {ρ uxt vyt uxy vyy pxx pyy utx uyx vty : ℝ}
    (h11x : ρ * utx + uyx = -pxx) (h12y : ρ * vty + vyy = -pyy)
    (hct : uxt + vyt = 0) (hcy : uxy + vyy = 0) (hs1 : utx = uxt) (hs2 : uyx = uxy)
    (hs3 : vty = vyt) : pxx + pyy = 0 := by
  linear_combination h11x + h12y - ρ * hs1 - hs2 - ρ * hs3 - ρ * hct - hcy

/-- Eqs. (10.9.14)–(10.9.18): the linearized normal `n = (f̂_x, −1)/(1 + f̂_x²)^{1/2}` and front speed
`V_f·n = −f̂_t/(1 + f̂_x²)^{1/2}` differ from `(f̂_x, −1)` and `−f̂_t` only at second order in the
amplitude `δ` of the disturbance (`f̂_x = δa`, `f̂_t = δb`). -/
theorem front_normal_linearization (a b : ℝ) :
    HasDerivAt (fun δ : ℝ => δ * a / Real.sqrt (1 + (δ * a) ^ 2)) a 0 ∧
      HasDerivAt (fun δ : ℝ => -1 / Real.sqrt (1 + (δ * a) ^ 2)) 0 0 ∧
      HasDerivAt (fun δ : ℝ => -(δ * b) / Real.sqrt (1 + (δ * a) ^ 2)) (-b) 0 := by
  have hq : HasDerivAt (fun δ : ℝ => 1 + (δ * a) ^ 2) 0 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).mul_const a).pow 2).const_add 1).congr_deriv (by simp)
  have hs1 : Real.sqrt (1 + (0 * a) ^ 2) = 1 := by norm_num
  have hne : Real.sqrt (1 + (0 * a) ^ 2) ≠ 0 := by
    rw [hs1]
    exact one_ne_zero
  have hs : HasDerivAt (fun δ : ℝ => Real.sqrt (1 + (δ * a) ^ 2)) 0 0 :=
    (hq.sqrt (by norm_num)).congr_deriv (zero_div _)
  refine ⟨(((hasDerivAt_id' (0 : ℝ)).mul_const a).div hs hne).congr_deriv ?_,
    ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div hs hne).congr_deriv ?_,
    ((((hasDerivAt_id' (0 : ℝ)).mul_const b).neg).div hs hne).congr_deriv ?_⟩
  · rw [hs1]
    ring
  · rw [hs1]
    ring
  · rw [hs1]
    ring

/-- Eqs. (10.9.14)–(10.9.18), the linearized flame speed and jump conditions. With the linearized
geometry `∇·n = f̂_xx`, `K̂a = f̂_xx` in (10.9.7); the G-equation at `ŷ = 0⁻`, `−f̂_t + 1 + ṽ′_− = s̃_u`; the
mass jump (10.9.4) `1·(1 + ṽ′_− − f̂_t) = α°(1 + q̃_c + ṽ′_+ − f̂_t)` with `α°(1 + q̃_c) = 1`; the
normal-momentum jump (10.9.5) linearized about the base state, with the base pressures evaluated at
`ŷ = f̂`; and the tangential jump (10.9.6) `−[ũ′] − [ṽ_o]f̂_x = 0`:
`s̃_u = 1 − (1 − Ma°)ℓ̂f̂_xx` (10.9.14), `ṽ′_−(0) = f̂_t − (1 − Ma°)ℓ̂f̂_xx` (10.9.15),
`[ṽ′] = −q̃_c(1 − Ma°)ℓ̂f̂_xx` (10.9.16), `[p̃′] = 2q̃_c(1 − Ma°)ℓ̂f̂_xx − ĝq̃_cf̂/(1 + q̃_c)` (10.9.17), and
`q̃_cf̂_x + [ũ′] = 0` (10.9.18). -/
theorem linearized_jumps {q Ma l fxx ft fx f g α su vm vp pm pp um up : ℝ} (hq : 1 + q ≠ 0)
    (hα : α * (1 + q) = 1)
    (h14 : su = 1 + l * (-fxx + Ma * fxx))
    (hG : -ft + 1 + vm = su)
    (h4 : 1 * (1 + vm - ft) = α * (1 + q + vp - ft))
    (h5 : (q + (vp - vm) + q * (vm - ft)) + ((-q - g * f / (1 + q)) - -(g * f)) + (pp - pm) = 0)
    (h6 : -(up - um) - q * fx = 0) :
    su = 1 - (1 - Ma) * l * fxx ∧ vm = ft - (1 - Ma) * l * fxx ∧
      vp - vm = -q * (1 - Ma) * l * fxx ∧
      pp - pm = 2 * q * (1 - Ma) * l * fxx - g * q * f / (1 + q) ∧
      q * fx + (up - um) = 0 := by
  have e15 : vm = ft - (1 - Ma) * l * fxx := by linear_combination hG + h14
  have e4 : vp - vm = q * (vm - ft) := by
    linear_combination -(1 + q) * h4 - (1 + q + vp - ft) * hα
  have hpo : (-q - g * f / (1 + q)) - -(g * f) = -q + g * q * f / (1 + q) := by
    field_simp_ring
  refine ⟨by rw [h14]; ring, e15, ?_, ?_, by linear_combination -h6⟩
  · rw [e4, e15]
    ring
  · linear_combination h5 - hpo - e4 - 2 * q * e15

/-- Eqs. (10.9.19)–(10.9.20): the normal mode `exp(ω̂t̂ + ik̂x̂)` has `∂/∂x̂ = ik̂` and `∂/∂t̂ = ω̂` times
itself. -/
theorem normal_mode_exp_derivs (ω : ℂ) (k t x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (ω * t + Complex.I * k * x))
        (Complex.I * k * Complex.exp (ω * t + Complex.I * k * x)) x ∧
      HasDerivAt (fun t : ℝ => Complex.exp (ω * t + Complex.I * k * x))
        (ω * Complex.exp (ω * t + Complex.I * k * x)) t := by
  constructor
  · have h := ((((hasDerivAt_id' x).ofReal_comp).const_mul (Complex.I * k)).const_add (ω * t)).cexp
    refine h.congr_deriv ?_
    rw [Complex.ofReal_one]
    ring
  · have h := ((((hasDerivAt_id' t).ofReal_comp).const_mul ω).add_const (Complex.I * k * x)).cexp
    refine h.congr_deriv ?_
    rw [Complex.ofReal_one]
    ring

/-- Eqs. (10.9.20)–(10.9.22): substituting `ũ′ = ū(ŷ)E`, `ṽ′ = v̄(ŷ)E`, `p̃′ = p̄(ŷ)E` with
`E = exp(ω̂t̂ + ik̂x̂) ≠ 0` into continuity (10.9.9), the `ŷ`-momentum equation (10.9.12), and the Laplace
equation (10.9.13), and canceling `E`: `dv̄/dŷ = −ik̂ū`, `dv̄/dŷ + ρ̂ω̂v̄ = −dp̄/dŷ`, and
`d²p̄/dŷ² = k̂²p̄`. -/
theorem normal_mode_odes {E ω ubar vbar vbar' pbar' pbar pbar'' ρ : ℂ} {k : ℝ} (hE : E ≠ 0)
    (h9 : ubar * (Complex.I * k * E) + vbar' * E = 0)
    (h12 : ρ * (vbar * (ω * E)) + vbar' * E = -(pbar' * E))
    (h13 : pbar * ((Complex.I * k) ^ 2 * E) + pbar'' * E = 0) :
    vbar' = -(Complex.I * k * ubar) ∧ vbar' + ρ * ω * vbar = -pbar' ∧
      pbar'' = (k : ℂ) ^ 2 * pbar := by
  refine ⟨mul_right_cancel₀ hE ?_, mul_right_cancel₀ hE ?_, mul_right_cancel₀ hE ?_⟩
  · linear_combination h9
  · linear_combination h12
  · linear_combination h13 - (k : ℂ) ^ 2 * pbar * E * Complex.I_sq

/-- Eqs. (10.9.23)–(10.9.26): with `f̂ = ÂE`, so that `f̂_t = ω̂ÂE`, `f̂_x = ik̂ÂE`, and `f̂_xx = (ik̂)²ÂE`, the
jump conditions (10.9.15)–(10.9.18), after canceling `E`, are `v̄_−(0) = [ω̂ + k̂²(1 − Ma°)ℓ̂]Â`,
`[v̄] = k̂²q̃_c(1 − Ma°)ℓ̂Â`, `[p̄] = [−2k̂²q̃_c(1 − Ma°)ℓ̂ − ĝq̃_c/(1 + q̃_c)]Â`, and `[ū] = −ik̂q̃_cÂ`. -/
theorem normal_mode_jumps {E A ω vm0 vjump pjump ujump : ℂ} {k q Ma l g : ℝ} (hE : E ≠ 0)
    (h15 : vm0 * E = ω * (A * E) - (1 - Ma) * l * ((Complex.I * k) ^ 2 * (A * E)))
    (h16 : vjump * E = -q * (1 - Ma) * l * ((Complex.I * k) ^ 2 * (A * E)))
    (h17 : pjump * E = 2 * q * (1 - Ma) * l * ((Complex.I * k) ^ 2 * (A * E))
      - g * q * (A * E) / (1 + q))
    (h18 : q * (Complex.I * k * (A * E)) + ujump * E = 0) :
    vm0 = (ω + k ^ 2 * (1 - Ma) * l) * A ∧ vjump = k ^ 2 * q * (1 - Ma) * l * A ∧
      pjump = (-2 * k ^ 2 * q * (1 - Ma) * l - g * q / (1 + q)) * A ∧
      ujump = -(Complex.I * k * q * A) := by
  refine ⟨mul_right_cancel₀ hE ?_, mul_right_cancel₀ hE ?_, mul_right_cancel₀ hE ?_,
    mul_right_cancel₀ hE ?_⟩
  · linear_combination h15 - (1 - (Ma : ℂ)) * l * (k : ℂ) ^ 2 * A * E * Complex.I_sq
  · linear_combination h16 - (q : ℂ) * (1 - (Ma : ℂ)) * l * (k : ℂ) ^ 2 * A * E * Complex.I_sq
  · linear_combination h17 + 2 * (q : ℂ) * (1 - (Ma : ℂ)) * l * (k : ℂ) ^ 2 * A * E * Complex.I_sq
  · linear_combination h18

/-- The derivative of a complex normal-mode profile `C e^{sŷ}` in the real variable `ŷ`. -/
theorem hasDerivAt_mode (C s : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => C * Complex.exp (s * y)) (s * (C * Complex.exp (s * y))) y := by
  have h := ((((hasDerivAt_id' y).ofReal_comp).const_mul s).cexp).const_mul C
  refine h.congr_deriv ?_
  rw [Complex.ofReal_one]
  ring

/-- Eqs. (10.9.21)–(10.9.22) for the bounded profiles: with `p̄ = Pe^{sŷ}` (so that `d²p̄/dŷ² = s²p̄`, and
boundedness selects `s = k̂` for `ŷ < 0` and `s = −k̂` for `ŷ > 0`) and the potential part `v̄ = Ve^{sŷ}`
(`hasDerivAt_mode` gives the derivatives), `dv̄/dŷ + ρ̂ω̂v̄ = −dp̄/dŷ` holds exactly when
`(s + ρ̂ω̂)V = −sP`; the vortical part `We^{−ρ̂ω̂ŷ}`, admissible only downstream, satisfies the
homogeneous equation. -/
theorem normal_mode_profiles (ρ ω s P V W : ℂ) (y : ℝ) :
    (s * (V * Complex.exp (s * y)) + ρ * ω * (V * Complex.exp (s * y))
        = -(s * (P * Complex.exp (s * y))) ↔ (s + ρ * ω) * V = -(s * P)) ∧
      -(ρ * ω) * (W * Complex.exp (-(ρ * ω) * y)) + ρ * ω * (W * Complex.exp (-(ρ * ω) * y)) = 0 := by
  have hE : Complex.exp (s * y) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨⟨fun h => mul_right_cancel₀ hE ?_, fun h => ?_⟩, by ring⟩
  · linear_combination h
  · linear_combination Complex.exp (s * y) * h

/-- Eq. (10.9.27), derived. Upstream (`ρ̂ = 1`) the bounded solution is `p̄_− = P_−e^{k̂ŷ}`,
`v̄_− = V_−e^{k̂ŷ}` with `(ω̂ + k̂)V_− = −k̂P_−`; downstream (`ρ̂ = α°`, `α°(1 + q̃_c) = 1`) it is
`p̄_+ = P_+e^{−k̂ŷ}`, `v̄_+ = V_+e^{−k̂ŷ} + We^{−α°ω̂ŷ}` with `(α°ω̂ − k̂)V_+ = k̂P_+` (`normal_mode_profiles`).
Continuity (10.9.20) gives `ū = (i/k̂)dv̄/dŷ`, so `ū_−(0) = iV_−` and `k̂ū_+(0) = −i(k̂V_+ + α°ω̂W)`. If these
satisfy the jump conditions (10.9.23)–(10.9.26), written with `L = (1 − Ma°)ℓ̂_T°`, then
`Â[(2 + q̃_c)ω̂² + 2(1 + q̃_c)k̂(1 + k̂L)ω̂ − q̃_c(1 + q̃_c)k̂² + 2(1 + q̃_c)²Lk̂³ + q̃_cĝk̂] = 0`, so a disturbance
`Â ≠ 0` requires this dispersion relation (Markstein's, with the body force). Its ω̂ coefficient has the
factor `1 + k̂L`, which the printed (10.9.27) omits; the constant term, which alone decides when
`ω̂ = 0` is a root, agrees with the printed one (`dispersion_constant_term`). -/
theorem normal_mode_dispersion {k q L g α ω A Pm Pp W Vm Vp um0 up0 : ℂ}
    (hVm : (ω + k) * Vm = -(k * Pm)) (hVp : (α * ω - k) * Vp = k * Pp) (hα : α * (1 + q) = 1)
    (h20m : um0 = Complex.I * Vm)
    (h20p : up0 * k = -(Complex.I * (k * Vp)) - Complex.I * (α * ω * W))
    (h23 : Vm = (ω + k ^ 2 * L) * A) (h24 : Vp + W - Vm = k ^ 2 * q * L * A)
    (h25 : Pp - Pm = (-2 * k ^ 2 * q * L - g * q * α) * A)
    (h26 : up0 - um0 = -(Complex.I * k * q * A)) :
    A * ((2 + q) * ω ^ 2 + 2 * (1 + q) * k * (1 + k * L) * ω - q * (1 + q) * k ^ 2
      + 2 * (1 + q) ^ 2 * L * k ^ 3 + q * g * k) = 0 := by
  have hf : k * (Vp + Vm) + α * ω * W = k ^ 2 * q * A := by
    linear_combination Complex.I * (k * h26 - h20p + k * h20m)
      + (k * (Vp + Vm) + α * ω * W - k ^ 2 * q * A) * Complex.I_sq
  linear_combination (1 + q) * (hf - α * ω * h24 + k * h25 + hVp + hVm - ((1 + α) * ω + 2 * k) * h23)
    - A * (ω ^ 2 + ω * k ^ 2 * L * (1 + q) + k * g * q) * hα

/-- The constant term of the dispersion relation in the printed form of (10.9.27):
`−q̃_c(1 + q̃_c)k̂² + 2(1 + q̃_c)²Lk̂³ + q̃_cĝk̂ = −q̃_c(1 + q̃_c)k̂[k̂ − 2L(1 + q̃_c)k̂²/q̃_c − ĝ/(1 + q̃_c)]`. -/
theorem dispersion_constant_term {q k L g : ℝ} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) :
    -q * (1 + q) * k ^ 2 + 2 * (1 + q) ^ 2 * L * k ^ 3 + q * g * k
      = -(q * (1 + q) * k * (k - 2 * L * (1 + q) / q * k ^ 2 - g / (1 + q))) := by
  field_simp_ring

end LawCP.Aerodynamics
