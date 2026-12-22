import LawCP.Ch14.SupersonicFlows

/-!
# The partial differential equations (Law, Chapter 14)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The field-level statements behind Sections 14.1–14.5 and 14.8. A field is a function
`F : ℝ × ℝ → ℝ` of time and one space coordinate; where it has the Fréchet derivative `L` at
`(t, x)`, its partial derivatives are `∂F/∂t = L (1, 0)` and `∂F/∂x = L (0, 1)`
(`hasDerivAt_partial_t`, `hasDerivAt_partial_x`), and the chain rule along a curve
`x = X(t)` gives the derivative following the curve, `∂F/∂t + X′ ∂F/∂x` (`hasDerivAt_along`):
the material derivative `D/Dt` on particle paths and `D±/Dt` on characteristics.

* Section 14.1: the equilibrium sound speed as a chain rule along the equilibrium composition
  ((14.1.19)–(14.1.20)); the inequality `a_e ≤ a_f` from thermodynamic stability; the velocity
  potential and the momentum equation (14.1.31), (14.1.24) through the symmetry of second
  derivatives; and the frozen and equilibrium limits (14.1.34)–(14.1.36) with the relaxation
  equation (14.1.26).
* Section 14.2: the change to body-attached coordinates in (14.2.10) and its steady form (14.2.11).
* Section 14.3: the mass flow `ρuA` (14.3.1)–(14.3.2), the species equations (14.3.5) in the
  area–velocity relation, and the integration of the linearized nozzle equation (14.3.9) to
  (14.3.11).
* Section 14.4: the general method of characteristics (14.4.1)–(14.4.11) for `n` equations,
  including the determinant condition (14.4.8); the one-dimensional isentropic equations
  (14.4.12)–(14.4.19) and the constancy of the Riemann invariants along characteristics; the
  Taylor expansion wave (14.5.5) as an exact solution of the isentropic equations; and, for steady
  two-dimensional flow, (14.4.25)–(14.4.30) (the derivative along a streamline,
  `hasDerivAt_streamline`, and the constancy of `h + q²/2` on it) and the rotated coordinates
  (14.4.31), (14.4.33).
* Section 14.8: the transformation (14.8.2)–(14.8.4) → (14.8.6)–(14.8.8) to the frame of the shock,
  and its quasi-steady form (14.8.9)–(14.8.11).

## Main results

* `hasDerivAt_along` — the chain rule along a curve `x = X(t)`:
  `d/dt F(t, X(t)) = ∂F/∂t + X′ ∂F/∂x`.
* `hasDerivAt_shock_frame` — coordinates attached to a moving front (Section 14.8): for
  `f(t, r) = F(t, R(t) − r)` with `R′ = D`, `∂f/∂t = F_τ + DF_χ` and `∂f/∂r = −F_χ`.
* `equilibrium_sound_speed_chain` — `a_e² = a_f² + d` by the chain rule along the equilibrium
  composition, Eqs. (14.1.19)–(14.1.20).
* `equilibrium_compressibility_le_frozen` — the equilibrium compressibility is at most the frozen
  one, so `a_e ≤ a_f`, Section 14.1.3.
* `potential_momentum` — `p′ = −ρₒ∂φ/∂t` and `v = ∂φ/∂x` satisfy the linearized momentum
  equation, Eqs. (14.1.31) and (14.1.24).
* `relaxation_limits` — the linearized relaxation model in the frozen and equilibrium limits,
  Eq. (14.1.26).
* `nozzle_linear_integrated` — the linearized nozzle equation (14.3.9) integrated once,
  Eqs. (14.3.9)–(14.3.11).
* `characteristic_det` — nontrivial multipliers exist exactly at the roots `ζ` of the
  characteristic determinant `det(ζA − B) = 0`, Eqs. (14.4.7)–(14.4.9).
* `riemann_invariant_const` — in one-dimensional isentropic flow of a perfect gas the Riemann
  invariants are constant along the characteristics, Section 14.4.2.
* `total_enthalpy_streamline` — `h + q²/2` is constant along a streamline, Eq. (14.4.30).
* `taylor_wave_solves` — the Taylor expansion wave is an exact solution of the isentropic
  equations, Eq. (14.5.5).
* `shock_frame_equations` — the laboratory equations hold exactly when the shock-frame equations
  do, Eqs. (14.8.2)–(14.8.8).
* `quasi_steady_shock_frame` — the quasi-steady form of the shock-frame equations,
  Eqs. (14.8.9)–(14.8.11).
-/

open Real Filter Topology Set

namespace LawCP.Fields

/-! ### Calculus on fields -/

/-- The chain rule along a curve `x = X(t)`: if `F` has the Fréchet derivative `L` at `(t, X t)` and
`X′(t) = c`, then `d/dt F(t, X(t)) = ∂F/∂t + c ∂F/∂x`. -/
theorem hasDerivAt_along {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {X : ℝ → ℝ} {t c : ℝ}
    (hF : HasFDerivAt F L (t, X t)) (hX : HasDerivAt X c t) :
    HasDerivAt (fun s => F (s, X s)) (L (1, 0) + c * L (0, 1)) t := by
  have hγ : HasDerivAt (fun s => (s, X s)) ((1 : ℝ), c) t := (hasDerivAt_id' t).prod hX
  have h := hF.comp_hasDerivAt t hγ
  have e : ((1 : ℝ), c) = ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul] at h
  exact h

/-- The time derivative at fixed position is `L (1, 0)`. -/
theorem hasDerivAt_partial_t {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t x : ℝ}
    (hF : HasFDerivAt F L (t, x)) : HasDerivAt (fun s => F (s, x)) (L (1, 0)) t := by
  have h := hasDerivAt_along (X := fun _ => x) hF (hasDerivAt_const t x)
  simpa using h

/-- The space derivative at fixed time is `L (0, 1)`. -/
theorem hasDerivAt_partial_x {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t x : ℝ}
    (hF : HasFDerivAt F L (t, x)) : HasDerivAt (fun y => F (t, y)) (L (0, 1)) x := by
  have hγ : HasDerivAt (fun y => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prod (hasDerivAt_id' x)
  exact hF.comp_hasDerivAt x hγ

/-- Coordinates attached to a moving front at `R(t)` with `R′ = D` (Section 14.8): if
`f(t, r) = F(t, R(t) − r)`, then `∂f/∂t = F_τ + D F_χ` and `∂f/∂r = −F_χ`. -/
theorem hasDerivAt_shock_frame {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Rs : ℝ → ℝ} {t r D : ℝ}
    (hF : HasFDerivAt F L (t, Rs t - r)) (hR : HasDerivAt Rs D t) :
    HasDerivAt (fun s => F (s, Rs s - r)) (L (1, 0) + D * L (0, 1)) t ∧
      HasDerivAt (fun y => F (t, Rs t - y)) (-L (0, 1)) r := by
  constructor
  · exact hasDerivAt_along (X := fun s => Rs s - r) hF (hR.sub_const r)
  · have hγ : HasDerivAt (fun y => (t, Rs t - y)) ((0 : ℝ), (0 : ℝ) - 1) r :=
      (hasDerivAt_const r t).prod ((hasDerivAt_const r (Rs t)).sub (hasDerivAt_id' r))
    have h := hF.comp_hasDerivAt r hγ
    have e : ((0 : ℝ), (0 : ℝ) - 1) = (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_smul, smul_eq_mul] at h
    simpa using h

/-- Body-attached coordinates `x̂ = x + Ut` (Section 14.2.2): if `φ(t, x) = Φ(t, x + Ut)`, then
`∂φ/∂t = Φ_t̂ + UΦ_x̂` and `∂φ/∂x = Φ_x̂`, so `∂/∂t` becomes `∂/∂t̂ + U∂/∂x̂` as in (14.2.10). -/
theorem hasDerivAt_galilean {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t x U : ℝ}
    (hF : HasFDerivAt F L (t, x + U * t)) :
    HasDerivAt (fun s => F (s, x + U * s)) (L (1, 0) + U * L (0, 1)) t ∧
      HasDerivAt (fun y => F (t, y + U * t)) (L (0, 1)) x := by
  constructor
  · exact hasDerivAt_along (X := fun s => x + U * s) hF
      ((((hasDerivAt_id' t).const_mul U).const_add x).congr_deriv (mul_one U))
  · have hγ : HasDerivAt (fun y => (t, y + U * t)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prod ((hasDerivAt_id' x).add_const (U * t))
    exact hF.comp_hasDerivAt x hγ

/-- The derivative of a steady field `F(x, y)` along a streamline `σ ↦ X(σ)` with
`X′(σ) = (u, v)(X(σ))` is `v·∇F = u ∂F/∂x + v ∂F/∂y`. -/
theorem hasDerivAt_streamline {F u v : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {X : ℝ → ℝ × ℝ} {σ : ℝ}
    (hF : HasFDerivAt F L (X σ)) (hX : HasDerivAt X (u (X σ), v (X σ)) σ) :
    HasDerivAt (fun s => F (X s)) (u (X σ) * L (1, 0) + v (X σ) * L (0, 1)) σ := by
  have h := hF.comp_hasDerivAt σ hX
  have e : (u (X σ), v (X σ)) = u (X σ) • ((1 : ℝ), (0 : ℝ)) + v (X σ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

/-- Eqs. (14.4.31) and (14.4.33): in coordinates `s = x cos θ + y sin θ`, `n = −x sin θ + y cos θ`
rotated by the local flow angle `θ` (14.4.31), a field `F(x, y) = G(s, n)` has
`∂F/∂x = cos θ ∂G/∂s − sin θ ∂G/∂n` and `∂F/∂y = sin θ ∂G/∂s + cos θ ∂G/∂n` (14.4.33). -/
theorem rotated_partials {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {θ x y : ℝ}
    (hG : HasFDerivAt G L (x * cos θ + y * sin θ, -(x * sin θ) + y * cos θ)) :
    HasDerivAt (fun x' => G (x' * cos θ + y * sin θ, -(x' * sin θ) + y * cos θ))
        (cos θ * L (1, 0) - sin θ * L (0, 1)) x ∧
      HasDerivAt (fun y' => G (x * cos θ + y' * sin θ, -(x * sin θ) + y' * cos θ))
        (sin θ * L (1, 0) + cos θ * L (0, 1)) y := by
  constructor
  · have h1 := ((hasDerivAt_id' x).mul_const (cos θ)).add_const (y * sin θ)
    have h2 := ((hasDerivAt_id' x).mul_const (sin θ)).neg.add_const (y * cos θ)
    have hc : HasDerivAt (fun x' => (x' * cos θ + y * sin θ, -(x' * sin θ) + y * cos θ))
        (cos θ, -sin θ) x := (h1.prod h2).congr_deriv (by simp)
    have h := hG.comp_hasDerivAt x hc
    have e : ((cos θ, -sin θ) : ℝ × ℝ)
        = cos θ • ((1 : ℝ), (0 : ℝ)) + (-sin θ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  · have h1 := ((hasDerivAt_id' y).mul_const (sin θ)).const_add (x * cos θ)
    have h2 := ((hasDerivAt_id' y).mul_const (cos θ)).const_add (-(x * sin θ))
    have hc : HasDerivAt (fun y' => (x * cos θ + y' * sin θ, -(x * sin θ) + y' * cos θ))
        (sin θ, cos θ) y := (h1.prod h2).congr_deriv (by simp)
    have h := hG.comp_hasDerivAt y hc
    have e : ((sin θ, cos θ) : ℝ × ℝ)
        = sin θ • ((1 : ℝ), (0 : ℝ)) + cos θ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h

/-! ### Section 14.1 -/

/-- Eqs. (14.1.19)–(14.1.20): with `p = P(ρ, Y)` at fixed entropy and the equilibrium composition
`Y = Y_e(ρ)` ((14.1.16) at fixed entropy), the chain rule gives `(∂p/∂ρ)_{s,eq} = (∂p/∂ρ)_{s,Y} + (∂p/∂Y)_{s,ρ}(dY_e/dρ)_s`,
that is, `a_e² = a_f² + d`. -/
theorem equilibrium_sound_speed_chain {P : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Ye : ℝ → ℝ}
    {ρ Ye' af2 d : ℝ} (hP : HasFDerivAt P L (ρ, Ye ρ)) (hY : HasDerivAt Ye Ye' ρ)
    (haf : af2 = L (1, 0)) (hd : d = L (0, 1) * Ye') :
    HasDerivAt (fun r => P (r, Ye r)) (af2 + d) ρ := by
  rw [haf, hd]
  exact (hasDerivAt_along hP hY).congr_deriv (by ring)

/-- Section 14.1.3, `a_f > a_e`. Write the internal energy at fixed entropy as `E(v, Y)`, so that
`p = −∂E/∂v` and the affinity is `∂E/∂Y`, which vanishes on the equilibrium curve `Y = Y_e(v)`.
Let `Ev = ∂E/∂v` and `EY = ∂E/∂Y` have the Fréchet derivatives `Lv` and `LY`. With the Maxwell
relation `∂²E/∂Y∂v = ∂²E/∂v∂Y` and stability `∂²E/∂Y² > 0`, the equilibrium compressibility
`−(dp/dv)_{s,eq} = E_vv − E_vY²/E_YY` is at most the frozen one, `−(∂p/∂v)_{s,Y} = E_vv`, and
strictly smaller when `E_vY ≠ 0`. Since `a² = −v²(∂p/∂v)_s`, this gives `a_e ≤ a_f`. -/
theorem equilibrium_compressibility_le_frozen {Ev EY : ℝ × ℝ → ℝ} {Lv LY : ℝ × ℝ →L[ℝ] ℝ}
    {Ye : ℝ → ℝ} {v Ye' eqslope : ℝ} (hEv : HasFDerivAt Ev Lv (v, Ye v))
    (hEY : HasFDerivAt EY LY (v, Ye v)) (hY : HasDerivAt Ye Ye' v)
    (hequil : ∀ w, EY (w, Ye w) = 0) (hmax : Lv (0, 1) = LY (1, 0)) (hstab : 0 < LY (0, 1))
    (hslope : HasDerivAt (fun w => -Ev (w, Ye w)) eqslope v) :
    -eqslope = Lv (1, 0) - Lv (0, 1) ^ 2 / LY (0, 1) ∧ -eqslope ≤ Lv (1, 0) ∧
      (Lv (0, 1) ≠ 0 → -eqslope < Lv (1, 0)) := by
  have h0 : HasDerivAt (fun w => EY (w, Ye w)) (LY (1, 0) + Ye' * LY (0, 1)) v :=
    hasDerivAt_along hEY hY
  have hz : HasDerivAt (fun w => EY (w, Ye w)) 0 v := by
    have e : (fun w => EY (w, Ye w)) = fun _ => (0 : ℝ) := funext hequil
    rw [e]
    exact hasDerivAt_const v 0
  have hYe : LY (1, 0) + Ye' * LY (0, 1) = 0 := h0.unique hz
  have h1 : HasDerivAt (fun w => -Ev (w, Ye w)) (-(Lv (1, 0) + Ye' * Lv (0, 1))) v :=
    (hasDerivAt_along hEv hY).neg
  have heq : eqslope = -(Lv (1, 0) + Ye' * Lv (0, 1)) := hslope.unique h1
  have hne : LY (0, 1) ≠ 0 := hstab.ne'
  have hYe' : Ye' = -LY (1, 0) / LY (0, 1) := by
    rw [eq_div_iff hne]
    linear_combination hYe
  have key : -eqslope = Lv (1, 0) - Lv (0, 1) ^ 2 / LY (0, 1) := by
    rw [heq, hYe', hmax]
    ring
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    have : 0 ≤ Lv (0, 1) ^ 2 / LY (0, 1) := div_nonneg (sq_nonneg _) hstab.le
    linarith
  · intro hv
    rw [key]
    have : 0 < Lv (0, 1) ^ 2 / LY (0, 1) := div_pos (by positivity) hstab
    linarith

/-- Eqs. (14.1.31) and (14.1.24): for a potential `φ` with first derivative `φ′` everywhere and
second derivative `φ″` at `(t, x)`, the fields `p′ = −ρₒ∂φ/∂t` and `v = ∂φ/∂x` satisfy the
linearized momentum equation `ρₒ∂v/∂t = −∂p′/∂x`, because the mixed second derivatives of `φ`
agree (`second_derivative_symmetric`). -/
theorem potential_momentum {φ : ℝ × ℝ → ℝ} {φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    {φ'' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {t x ρo vt px : ℝ}
    (hφ : ∀ q, HasFDerivAt φ (φ' q) q) (hφ' : HasFDerivAt φ' φ'' (t, x))
    (hv : HasDerivAt (fun s => φ' (s, x) (0, 1)) vt t)
    (hp : HasDerivAt (fun y => -(ρo * φ' (t, y) (1, 0))) px x) :
    ρo * vt = -px := by
  have hA : ∀ w : ℝ × ℝ, HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ w) ∘ φ')
      ((ContinuousLinearMap.apply ℝ ℝ w).comp φ'') (t, x) :=
    fun w => (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (t, x) hφ'
  have h1 := hasDerivAt_partial_t (hA (0, 1))
  have h2 := hasDerivAt_partial_x (hA (1, 0))
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at h1 h2
  have hsym := second_derivative_symmetric hφ hφ' (1, 0) (0, 1)
  have e1 : vt = φ'' (1, 0) (0, 1) := hv.unique h1
  have e2 : px = -(ρo * φ'' (0, 1) (1, 0)) := hp.unique (h2.const_mul ρo).neg
  rw [e1, e2, hsym]
  ring

/-- Eqs. (14.1.34)–(14.1.35): in the frozen limit the wave equation reduces to
`∂W/∂t = 0` with `W = (1/a_f²)∂²φ/∂t² − ∇²φ`, so `W` keeps its initial value at each point
(`fn(x)`); if the disturbance vanishes at some time, `W = 0` afterwards, the classical wave
equation with the frozen sound speed. -/
theorem frozen_limit_wave {W : ℝ → ℝ} {t0 t : ℝ} (h : t0 ≤ t)
    (hW : ∀ s ∈ Icc t0 t, HasDerivAt W 0 s) (h0 : W t0 = 0) : W t = 0 :=
  (LawCP.eq_of_hasDerivAt_zero h hW).symm.trans h0

/-- Eq. (14.1.36): with `τ̃ₒ = 0` the wave equation (14.1.32) is the classical one with the
equilibrium sound speed. -/
theorem equilibrium_limit_wave {Wf' We : ℝ} (h : 0 * Wf' + We = 0) : We = 0 := by
  linarith

/-- Eq. (14.1.26), the linearized relaxation model (14.1.21) with the relaxation time `τₒ` of
(14.1.22), in the two limits. If `τₒ∂Y′/∂t = −(Y′ − Y′_e)` and `|Y′ − Y′_e| ≤ M`, then
`|∂Y′/∂t| ≤ M/τₒ`, which vanishes as `τₒ → ∞` (frozen flow, `Y′` constant); if instead
`|∂Y′/∂t| ≤ M`, then `|Y′ − Y′_e| ≤ τₒM`, which vanishes as `τₒ → 0` (equilibrium flow,
`Y′ → Y′_e`). -/
theorem relaxation_limits {τ Yt dev M : ℝ} (hτ : 0 < τ) (h : τ * Yt = -dev) :
    (|dev| ≤ M → |Yt| ≤ M / τ) ∧ (|Yt| ≤ M → |dev| ≤ τ * M) := by
  have hd : dev = -(τ * Yt) := by linarith
  have habs : |dev| = τ * |Yt| := by
    rw [hd, abs_neg, abs_mul, abs_of_pos hτ]
  constructor
  · intro hM
    rw [le_div_iff₀ hτ]
    nlinarith
  · intro hM
    rw [habs]
    exact mul_le_mul_of_nonneg_left hM hτ.le

/-! ### Section 14.2 -/

/-- Eq. (14.2.10) for steady flow: with `∂/∂t̂ = 0`, `(∂/∂t̂ + U∞∂/∂x̂)²φ = U∞²φ_x̂x̂`, so
`(1/a²)U∞²φ_x̂x̂ − ∇̂²φ = (M² − 1)φ_x̂x̂ − φ_ŷŷ − φ_ẑẑ` with `M = U∞/a`; this applied with the frozen
and the equilibrium sound speeds gives the steady form (14.2.11) of (14.2.10). -/
theorem steady_slender_operator {U a φxx φyy φzz : ℝ} (ha : a ≠ 0) :
    1 / a ^ 2 * (U ^ 2 * φxx) - φxx - φyy - φzz = ((U / a) ^ 2 - 1) * φxx - φyy - φzz := by
  field_simp_ring

/-! ### Section 14.3 -/

/-- Eqs. (14.3.1)–(14.3.2): if the mass flow `ρuA` is constant along the duct, then
`ρ′/ρ + u′/u + A′/A = 0`. -/
theorem quasi1d_mass {ρ u A : ℝ → ℝ} {ρ' u' A' x : ℝ} (hρ : HasDerivAt ρ ρ' x)
    (hu : HasDerivAt u u' x) (hA : HasDerivAt A A' x) (hρ0 : ρ x ≠ 0) (hu0 : u x ≠ 0)
    (hA0 : A x ≠ 0) (hconst : HasDerivAt (fun y => ρ y * u y * A y) 0 x) :
    ρ' / ρ x + u' / u x + A' / A x = 0 := by
  have e := ((hρ.mul hu).mul hA).unique hconst
  linear_combination (norm := field_simp_ring) e / (ρ x * u x * A x)

/-- Eq. (14.3.8) with the species equations (14.3.5), `ρu dYᵢ/dx = wᵢ`: per unit length,
`(1/u)(du/dx)(M_f² − 1) = (1/A)(dA/dx) − (ρh_ρ)⁻¹(ρu)⁻¹ Σᵢ h_{Yᵢ}wᵢ`. -/
theorem area_velocity_rates {ι : Type*} (s : Finset ι) {ρ u A ρx ux Ax px hx af2 Hp Hρ : ℝ}
    {HY Yx w : ι → ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0) (haf : af2 ≠ 0) (hHρ : Hρ ≠ 0)
    (h2 : ρx / ρ + ux / u + Ax / A = 0) (h3 : ρ * u * ux + px = 0) (h4 : u * ux + hx = 0)
    (h13 : hx = Hp * px + Hρ * ρx + ∑ i ∈ s, HY i * Yx i)
    (hf : af2 * (Hp - 1 / ρ) = -Hρ) (h5 : ∀ i ∈ s, ρ * u * Yx i = w i) :
    ux / u * (u ^ 2 / af2 - 1)
      = Ax / A - (ρ * Hρ)⁻¹ * ((ρ * u)⁻¹ * ∑ i ∈ s, HY i * w i) := by
  have hsum : ∑ i ∈ s, HY i * Yx i = (ρ * u)⁻¹ * ∑ i ∈ s, HY i * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← h5 i hi]
    field_simp_ring
  rw [LawCP.Supersonic.area_velocity_nonequilibrium s hρ hu hA haf hHρ h2 h3 h4 h13 hf, hsum]

/-- Eqs. (14.3.9)–(14.3.11): integrating the linearized nozzle equation (14.3.9) once, with
`u′ = A′ = du′/dx = dA′/dx = 0` at `x = 0`, gives (14.3.11). Here `u1 = du′/dx`, `A1 = dA′/dx`,
`u2 = d²u′/dx²`, `A2 = d²A′/dx²`, `κ = τ̃ₒuₒ`, `F = M_{f,o}² − 1`, `E = M_{e,o}² − 1`, and
`c = uₒ/Aₒ`. Equation (14.3.9) is the two-dimensional form (14.3.10) of (14.2.11) with `∂v′/∂y`
replaced by `(uₒ/Aₒ)dA′/dx`. -/
theorem nozzle_linear_integrated {u A u1 A1 u2 A2 : ℝ → ℝ} {κ F E c x : ℝ} (hx : 0 ≤ x)
    (hu : ∀ y, HasDerivAt u (u1 y) y) (hA : ∀ y, HasDerivAt A (A1 y) y)
    (hu1 : ∀ y, HasDerivAt u1 (u2 y) y) (hA1 : ∀ y, HasDerivAt A1 (A2 y) y)
    (h9 : ∀ y, κ * (F * u2 y - c * A2 y) + (E * u1 y - c * A1 y) = 0)
    (h0u : u 0 = 0) (h0A : A 0 = 0) (h0u1 : u1 0 = 0) (h0A1 : A1 0 = 0) :
    κ * (F * u1 x - c * A1 x) + (E * u x - c * A x) = 0 := by
  have hd : ∀ y ∈ Icc 0 x,
      HasDerivAt (fun y => κ * (F * u1 y - c * A1 y) + (E * u y - c * A y)) 0 y := by
    intro y _
    have h := ((((hu1 y).const_mul F).sub ((hA1 y).const_mul c)).const_mul κ).add
      (((hu y).const_mul E).sub ((hA y).const_mul c))
    rw [h9 y] at h
    exact h
  have h1 : κ * (F * u1 0 - c * A1 0) + (E * u 0 - c * A 0)
      = κ * (F * u1 x - c * A1 x) + (E * u x - c * A x) := LawCP.eq_of_hasDerivAt_zero hx hd
  rw [h0u, h0A, h0u1, h0A1] at h1
  linear_combination -h1

/-! ### Section 14.4 -/

/-- Eqs. (14.4.1)–(14.4.5): for the system `Σₖ(aᵢₖ ∂uₖ/∂x + bᵢₖ ∂uₖ/∂y) + cᵢ = 0`, multipliers
`λᵢ` with `Σᵢ λᵢ(aᵢₖζ − bᵢₖ) = 0` (14.4.7) turn `Σᵢ λᵢLᵢ` into derivatives along the direction
`dy/dx = ζ`: on a curve `σ ↦ (x(σ), y(σ))` with `y′ = ζx′`, where
`duₖ/dσ = x′ ∂uₖ/∂x + y′ ∂uₖ/∂y` (14.4.3), `Σᵢ λᵢ(Σₖ aᵢₖ duₖ/dσ + cᵢ dx/dσ) = 0`. -/
theorem characteristic_combination {n : ℕ} (a b : Fin n → Fin n → ℝ)
    (c l ux uy du : Fin n → ℝ) (ζ xσ yσ : ℝ)
    (hpde : ∀ i, ∑ k, (a i k * ux k + b i k * uy k) + c i = 0)
    (hl : ∀ k, ∑ i, l i * (a i k * ζ - b i k) = 0) (hy : yσ = ζ * xσ)
    (hdu : ∀ k, du k = xσ * ux k + yσ * uy k) :
    ∑ i, l i * (∑ k, a i k * du k + c i * xσ) = 0 := by
  have per_i : ∀ i, l i * (∑ k, a i k * du k + c i * xσ)
      = xσ * ∑ k, uy k * (l i * (a i k * ζ - b i k)) := by
    intro i
    have h1 : l i * ∑ k, a i k * du k
        = xσ * (l i * ∑ k, (a i k * ux k + b i k * uy k))
          + xσ * ∑ k, uy k * (l i * (a i k * ζ - b i k)) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdu k, hy]
      ring
    linear_combination h1 + (xσ * l i) * hpde i
  calc ∑ i, l i * (∑ k, a i k * du k + c i * xσ)
      = ∑ i, xσ * ∑ k, uy k * (l i * (a i k * ζ - b i k)) :=
        Finset.sum_congr rfl fun i _ => per_i i
    _ = xσ * ∑ k, uy k * ∑ i, l i * (a i k * ζ - b i k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by simp [hl]

/-- Eq. (14.4.6): the same combination in terms of `bᵢₖ`. Multiplying (14.4.5) by `ζ` and using
(14.4.7), `Σᵢ λᵢ(Σₖ bᵢₖ duₖ/dσ + cᵢ dy/dσ) = 0`. -/
theorem characteristic_combination_alt {n : ℕ} (a b : Fin n → Fin n → ℝ)
    (c l ux uy du : Fin n → ℝ) (ζ xσ yσ : ℝ)
    (hpde : ∀ i, ∑ k, (a i k * ux k + b i k * uy k) + c i = 0)
    (hl : ∀ k, ∑ i, l i * (a i k * ζ - b i k) = 0) (hy : yσ = ζ * xσ)
    (hdu : ∀ k, du k = xσ * ux k + yσ * uy k) :
    ∑ i, l i * (∑ k, b i k * du k + c i * yσ) = 0 := by
  have h5 := characteristic_combination a b c l ux uy du ζ xσ yσ hpde hl hy hdu
  have e1 : ∀ i, l i * (∑ k, b i k * du k + c i * yσ)
      = ζ * (l i * (∑ k, a i k * du k + c i * xσ))
        - ∑ k, du k * (l i * (a i k * ζ - b i k)) := by
    intro i
    have h : ∑ k, du k * (l i * (a i k * ζ - b i k))
        = ζ * (l i * ∑ k, a i k * du k) - l i * ∑ k, b i k * du k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h, hy]
    ring
  calc ∑ i, l i * (∑ k, b i k * du k + c i * yσ)
      = ∑ i, (ζ * (l i * (∑ k, a i k * du k + c i * xσ))
          - ∑ k, du k * (l i * (a i k * ζ - b i k))) :=
        Finset.sum_congr rfl fun i _ => e1 i
    _ = ζ * ∑ i, l i * (∑ k, a i k * du k + c i * xσ)
          - ∑ k, du k * ∑ i, l i * (a i k * ζ - b i k) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        rw [h5]
        simp [hl]

/-- Eqs. (14.4.7)–(14.4.9): nontrivial multipliers `λ` with `Σᵢ λᵢ(ζaᵢₖ − bᵢₖ) = 0` for every `k`
exist exactly when `ζ` is a root of the characteristic determinant `det(ζA − B) = 0`; these roots
are the characteristic directions `ζ = dy/dx` (14.4.9). -/
theorem characteristic_det {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ) :
    (∃ l : Fin n → ℝ, l ≠ 0 ∧ ∀ k, ∑ i, l i * (ζ * A i k - B i k) = 0) ↔
      (ζ • A - B).det = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    funext k
    show ∑ i, l i * (ζ * A i k - B i k) = 0
    exact h k
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, fun k => ?_⟩
    have hk := congrFun h k
    exact hk

/-- Eqs. (14.4.10)–(14.4.11) for two equations: if `(λ₁, λ₂) ≠ 0` satisfies the first equation of
(14.4.7), `λ₁m₁ + λ₂m₂ = 0` with `mᵢ = aᵢ₁ζ − bᵢ₁`, and the compatibility combination (14.4.5),
`λ₁E₁ + λ₂E₂ = 0` with `Eᵢ = Σₖ aᵢₖ duₖ/dσ + cᵢ dx/dσ`, then the determinant (14.4.11)
`m₁E₂ − m₂E₁` vanishes. -/
theorem compatibility_det_two {l1 l2 m1 m2 E1 E2 : ℝ} (hl : (l1, l2) ≠ (0, 0))
    (h7 : l1 * m1 + l2 * m2 = 0) (h5 : l1 * E1 + l2 * E2 = 0) : m1 * E2 - m2 * E1 = 0 := by
  have h1 : l1 * (m1 * E2 - m2 * E1) = 0 := by linear_combination E2 * h7 - m2 * h5
  have h2 : l2 * (m1 * E2 - m2 * E1) = 0 := by linear_combination -E1 * h7 + m1 * h5
  by_contra hne
  have ha : l1 = 0 := (mul_eq_zero.mp h1).resolve_right hne
  have hb : l2 = 0 := (mul_eq_zero.mp h2).resolve_right hne
  exact hl (by rw [ha, hb])

/-- Eqs. (14.4.12)–(14.4.19): the continuity and momentum equations (14.4.12)–(14.4.13) (the
one-dimensional forms of (14.1.1)–(14.1.2)), with `∂p/∂t = a²∂ρ/∂t` and `∂p/∂x = a²∂ρ/∂x` in
isentropic flow (14.4.14), are equivalent to the forms (14.4.18) and (14.4.17) in the unknowns
`u₁ = u`, `u₂ = p`, whose coefficients are (14.4.19). -/
theorem isentropic_system_forms {ρ u a ρt ρx ut ux pt px : ℝ} (hρ : ρ ≠ 0) (ha : a ≠ 0)
    (hpt : pt = a ^ 2 * ρt) (hpx : px = a ^ 2 * ρx) :
    (ρt + ρ * ux + u * ρx = 0 ↔ 1 / (ρ * a) * pt + a * ux + u / (ρ * a) * px = 0) ∧
      (ρ * ut + ρ * u * ux + px = 0 ↔ ut + u * ux + 1 / ρ * px = 0) := by
  subst hpt hpx
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · linear_combination (norm := field_simp_ring) (a / ρ) * h
  · linear_combination (norm := field_simp_ring) (ρ / a) * h
  · linear_combination (norm := field_simp_ring) (1 / ρ) * h
  · linear_combination (norm := field_simp_ring) ρ * h

/-- Eqs. (14.4.14)–(14.4.16): in isentropic flow `p = P(ρ)` with `P′(ρ) = a²` (14.4.14). Along a
curve `x = X(t)` with `X′ = c`, `d/dt p(t, X(t)) = a² d/dt ρ(t, X(t))`; on the particle paths
`X′ = u` (14.4.16) this is `Dp/Dt = a²Dρ/Dt` (14.4.15). -/
theorem isentropic_material {P : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {X : ℝ → ℝ}
    {t c a2 : ℝ} (hP : HasDerivAt P a2 (ρ (t, X t))) (hρ : HasFDerivAt ρ L (t, X t))
    (hX : HasDerivAt X c t) :
    HasDerivAt (fun s => P (ρ (s, X s))) (a2 * (L (1, 0) + c * L (0, 1))) t :=
  hP.comp t (hasDerivAt_along hρ hX)

/-- Eq. (14.4.25): `∇·(ρv) = ρ∇·v + v·∇ρ`. With Fréchet derivatives `Lρ`, `Lu`, `Lv` of `ρ`, `u`,
`v` at `(x, y)`, the partial derivatives of `ρu` in `x` and of `ρv` in `y` add up to
`ρ(∂u/∂x + ∂v/∂y) + (u ∂ρ/∂x + v ∂ρ/∂y)`. -/
theorem divergence_product {ρ u v : ℝ × ℝ → ℝ} {Lρ Lu Lv : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ}
    (hρ : HasFDerivAt ρ Lρ (x, y)) (hu : HasFDerivAt u Lu (x, y))
    (hv : HasFDerivAt v Lv (x, y)) :
    HasDerivAt (fun x' => ρ (x', y) * u (x', y)) (Lρ (1, 0) * u (x, y) + ρ (x, y) * Lu (1, 0)) x ∧
      HasDerivAt (fun y' => ρ (x, y') * v (x, y'))
        (Lρ (0, 1) * v (x, y) + ρ (x, y) * Lv (0, 1)) y ∧
      (Lρ (1, 0) * u (x, y) + ρ (x, y) * Lu (1, 0)) + (Lρ (0, 1) * v (x, y) + ρ (x, y) * Lv (0, 1))
        = ρ (x, y) * (Lu (1, 0) + Lv (0, 1)) + (u (x, y) * Lρ (1, 0) + v (x, y) * Lρ (0, 1)) :=
  ⟨(hasDerivAt_partial_t hρ).mul (hasDerivAt_partial_t hu),
    (hasDerivAt_partial_x hρ).mul (hasDerivAt_partial_x hv), by ring⟩

/-- Eqs. (14.4.26)–(14.4.28): in steady two-dimensional flow, the energy equation
`ρv·∇h = v·∇p` ((14.1.3)) and the momentum equations (14.4.26)–(14.4.27) ((14.1.2)) give
`ρv·∇(h + q²/2) = 0`, where `∂(q²/2)/∂x = u ∂u/∂x + v ∂v/∂x` and `∂(q²/2)/∂y = u ∂u/∂y + v ∂v/∂y`. -/
theorem steady_total_enthalpy {ρ u v hx hy ux uy vx vy px py : ℝ}
    (hE : ρ * (u * hx + v * hy) = u * px + v * py)
    (hMx : ρ * (u * ux + v * uy) = -px) (hMy : ρ * (u * vx + v * vy) = -py) :
    ρ * (u * (hx + (u * ux + v * vx)) + v * (hy + (u * uy + v * vy))) = 0 := by
  linear_combination hE + u * hMx + v * hMy

/-- Eq. (14.4.30): `H = h + q²/2` is constant along a streamline. Let `H` have the Fréchet
derivative `L z` at the points `z` of a streamline `σ ↦ X(σ)`, `X′(σ) = (u, v)(X(σ))`, on which
(14.4.28) holds, `ρ(u ∂H/∂x + v ∂H/∂y) = 0`, with `ρ ≠ 0`. -/
theorem total_enthalpy_streamline {H u v ρ : ℝ × ℝ → ℝ} {L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    {X : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : ∀ σ ∈ Icc a b, HasFDerivAt H (L (X σ)) (X σ))
    (hX : ∀ σ ∈ Icc a b, HasDerivAt X (u (X σ), v (X σ)) σ)
    (hρ : ∀ σ ∈ Icc a b, ρ (X σ) ≠ 0)
    (h28 : ∀ σ ∈ Icc a b,
      ρ (X σ) * (u (X σ) * L (X σ) (1, 0) + v (X σ) * L (X σ) (0, 1)) = 0) :
    H (X a) = H (X b) := by
  refine LawCP.eq_of_hasDerivAt_zero (f := fun s => H (X s)) hab fun σ hσ => ?_
  have h := hasDerivAt_streamline (hH σ hσ) (hX σ hσ)
  have h0 : u (X σ) * L (X σ) (1, 0) + v (X σ) * L (X σ) (0, 1) = 0 :=
    (mul_eq_zero.mp (h28 σ hσ)).resolve_left (hρ σ hσ)
  rw [h0] at h
  exact h

/-- Eq. (14.4.29) along a streamline: if `ρv·∇Yᵢ = wᵢ`, then `dYᵢ/dσ = wᵢ/ρ` on the streamline
`X′ = (u, v)`. With (14.4.28) this shows that the streamline is a characteristic. -/
theorem species_streamline {Y u v : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {X : ℝ → ℝ × ℝ}
    {σ ρ w : ℝ} (hρ : ρ ≠ 0) (hY : HasFDerivAt Y L (X σ))
    (hX : HasDerivAt X (u (X σ), v (X σ)) σ)
    (h29 : ρ * (u (X σ) * L (1, 0) + v (X σ) * L (0, 1)) = w) :
    HasDerivAt (fun s => Y (X s)) (w / ρ) σ := by
  refine (hasDerivAt_streamline hY hX).congr_deriv ?_
  rw [eq_div_iff hρ]
  linear_combination h29

/-- Section 14.4.2: in one-dimensional isentropic flow of a perfect gas,
`∂a/∂t + u∂a/∂x + ((γ − 1)/2)a∂u/∂x = 0` and `∂u/∂t + u∂u/∂x + (2/(γ − 1))a∂a/∂x = 0`, the Riemann
invariant `J = u + σ(2/(γ − 1))a` (`σ = ±1`, (14.4.24)) is constant along every characteristic
`dX/dt = u + σa`. -/
theorem riemann_invariant_const {u a : ℝ × ℝ → ℝ} {Lu La : ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {X : ℝ → ℝ}
    {γ σ t0 t1 : ℝ} (hγ : γ - 1 ≠ 0) (hσ : σ ^ 2 = 1) (h01 : t0 ≤ t1)
    (hu : ∀ s ∈ Icc t0 t1, HasFDerivAt u (Lu s) (s, X s))
    (ha : ∀ s ∈ Icc t0 t1, HasFDerivAt a (La s) (s, X s))
    (hX : ∀ s ∈ Icc t0 t1, HasDerivAt X (u (s, X s) + σ * a (s, X s)) s)
    (hcont : ∀ s ∈ Icc t0 t1,
      La s (1, 0) + u (s, X s) * La s (0, 1) + (γ - 1) / 2 * a (s, X s) * Lu s (0, 1) = 0)
    (hmom : ∀ s ∈ Icc t0 t1,
      Lu s (1, 0) + u (s, X s) * Lu s (0, 1) + 2 / (γ - 1) * a (s, X s) * La s (0, 1) = 0) :
    u (t1, X t1) + σ * (2 / (γ - 1)) * a (t1, X t1)
      = u (t0, X t0) + σ * (2 / (γ - 1)) * a (t0, X t0) := by
  have hJ : ∀ s ∈ Icc t0 t1,
      HasDerivAt (fun r => u (r, X r) + σ * (2 / (γ - 1)) * a (r, X r)) 0 s := by
    intro s hs
    have h1 := hasDerivAt_along (hu s hs) (hX s hs)
    have h2 := hasDerivAt_along (ha s hs) (hX s hs)
    refine (h1.add (h2.const_mul (σ * (2 / (γ - 1))))).congr_deriv ?_
    linear_combination (norm := field_simp_ring) hmom s hs + σ * (2 / (γ - 1)) * hcont s hs
      + (2 / (γ - 1) * a (s, X s) * La s (0, 1)) * hσ
  exact (LawCP.eq_of_hasDerivAt_zero h01 hJ).symm

/-- The flow velocity in the Taylor expansion wave (14.5.5), as a field of `(t, x)`. -/
noncomputable def taylorU (γ aCJ R t x : ℝ) : ℝ :=
  aCJ * ((γ - 1) / (γ + 1) * R - 1) + 2 / (γ + 1) * (x / t)

/-- The sound speed in the Taylor expansion wave (14.5.5), as a field of `(t, x)`. -/
noncomputable def taylorA (γ aCJ R t x : ℝ) : ℝ :=
  aCJ * (1 - (γ - 1) / (γ + 1) * R) + (γ - 1) / (γ + 1) * (x / t)

/-- Eq. (14.5.5): the Taylor expansion wave is an exact solution of the isentropic equations of
Section 14.4.2 for `t ≠ 0`: the partial derivatives are as stated and both equations hold. -/
theorem taylor_wave_solves {γ aCJ R t x : ℝ} (hγ : γ + 1 ≠ 0) (hγ1 : γ - 1 ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun s => taylorU γ aCJ R s x) (-(2 / (γ + 1) * (x / t ^ 2))) t ∧
      HasDerivAt (fun y => taylorU γ aCJ R t y) (2 / (γ + 1) / t) x ∧
      HasDerivAt (fun s => taylorA γ aCJ R s x) (-((γ - 1) / (γ + 1) * (x / t ^ 2))) t ∧
      HasDerivAt (fun y => taylorA γ aCJ R t y) ((γ - 1) / (γ + 1) / t) x ∧
      -(2 / (γ + 1) * (x / t ^ 2)) + taylorU γ aCJ R t x * (2 / (γ + 1) / t)
        + 2 / (γ - 1) * taylorA γ aCJ R t x * ((γ - 1) / (γ + 1) / t) = 0 ∧
      -((γ - 1) / (γ + 1) * (x / t ^ 2)) + taylorU γ aCJ R t x * ((γ - 1) / (γ + 1) / t)
        + (γ - 1) / 2 * taylorA γ aCJ R t x * (2 / (γ + 1) / t) = 0 := by
  have hq : HasDerivAt (fun s : ℝ => x / s) ((0 * t - x * 1) / t ^ 2) t :=
    (hasDerivAt_const t x).div (hasDerivAt_id' t) ht
  have hr : HasDerivAt (fun y : ℝ => y / t) (1 / t) x := (hasDerivAt_id' x).div_const t
  unfold taylorU taylorA
  refine ⟨?_, ?_, ?_, ?_, by field_simp_ring, by field_simp_ring⟩
  · exact ((hq.const_mul (2 / (γ + 1))).const_add (aCJ * ((γ - 1) / (γ + 1) * R - 1))).congr_deriv
      (by ring)
  · exact ((hr.const_mul (2 / (γ + 1))).const_add (aCJ * ((γ - 1) / (γ + 1) * R - 1))).congr_deriv
      (by ring)
  · exact ((hq.const_mul ((γ - 1) / (γ + 1))).const_add
      (aCJ * (1 - (γ - 1) / (γ + 1) * R))).congr_deriv (by ring)
  · exact ((hr.const_mul ((γ - 1) / (γ + 1))).const_add
      (aCJ * (1 - (γ - 1) / (γ + 1) * R))).congr_deriv (by ring)

/-! ### Section 14.8 -/

/-- The laboratory mass equation (14.8.2), `∂ρ/∂t + ∂(ρv)/∂r + 2ρv/r`, in expanded form. -/
noncomputable def labMass (ρ v r ρt ρr vr : ℝ) : ℝ := ρt + v * ρr + ρ * vr + 2 * ρ * v / r

/-- The laboratory momentum equation (14.8.3), `∂(ρv)/∂t + ∂(ρv² + p)/∂r + 2ρv²/r`, in expanded
form. -/
noncomputable def labMomentum (ρ v r ρt ρr vt vr pr : ℝ) : ℝ :=
  ρt * v + ρ * vt + ρr * v ^ 2 + 2 * ρ * v * vr + pr + 2 * ρ * v ^ 2 / r

/-- The laboratory energy equation (14.8.4), `∂(ρH)/∂t + ∂(ρvH)/∂r + 2ρvH/r − ∂p/∂t` with
`H = h + v²/2`, in expanded form. -/
noncomputable def labEnergy (ρ v h r ρt ρr vt vr ht hr pt : ℝ) : ℝ :=
  ρt * (h + v ^ 2 / 2) + ρ * (ht + v * vt) + ρr * v * (h + v ^ 2 / 2) + ρ * vr * (h + v ^ 2 / 2)
    + ρ * v * (hr + v * vr) + 2 * ρ * v * (h + v ^ 2 / 2) / r - pt

/-- Eqs. (14.8.2)–(14.8.8): the transformation to the frame of the shock, `τ = t`,
`χ = R_s − r`, `u = D − v`, `D = dR_s/dt`. By `hasDerivAt_shock_frame`, a laboratory field
`f(t, r) = F(τ, R_s(t) − r)` has `f_t = F_τ + DF_χ` and `f_r = −F_χ`, and `v = D − u` has
`v_t = dD/dτ − (u_τ + Du_χ)` and `v_r = u_χ`. With these, the shock-frame equations
(14.8.6)–(14.8.8) in expanded form are `S₆ = L₂`, `S₇ = DL₂ − L₃`, and
`S₈ = L₄ − DL₃ + (Dv − H)L₂`, where `L₂`, `L₃`, `L₄` are the laboratory equations (with the flux
`ρv(h + v²/2)` in (14.8.4); see the corrigendum in the README) and `H = h + v²/2`; so each system holds exactly when
the other does. -/
theorem shock_frame_equations {ρ u h D D' Rs χ ρτ ρχ uτ uχ pτ pχ hτ hχ : ℝ}
    {r v ρt ρr pt pr ht hr vt vr : ℝ} (hr' : r = Rs - χ) (hv : v = D - u)
    (hρt : ρt = ρτ + D * ρχ) (hρr : ρr = -ρχ) (hpt : pt = pτ + D * pχ) (hpr : pr = -pχ)
    (hht : ht = hτ + D * hχ) (hhr : hr = -hχ) (hvt : vt = D' - (uτ + D * uχ)) (hvr : vr = uχ) :
    ρτ + ρχ * u + ρ * uχ + 2 * ρ * (D - u) / (Rs - χ) = labMass ρ v r ρt ρr vr ∧
      ρτ * u + ρ * uτ + ρχ * u ^ 2 + 2 * ρ * u * uχ + pχ + 2 * ρ * u * (D - u) / (Rs - χ)
          - ρ * D'
        = D * labMass ρ v r ρt ρr vr - labMomentum ρ v r ρt ρr vt vr pr ∧
      ρ * (hτ + u * uτ) + ρ * u * (hχ + u * uχ) - pτ - ρ * u * D'
        = labEnergy ρ v h r ρt ρr vt vr ht hr pt - D * labMomentum ρ v r ρt ρr vt vr pr
          + (D * v - (h + v ^ 2 / 2)) * labMass ρ v r ρt ρr vr := by
  unfold labMass labMomentum labEnergy
  subst hr' hv hρt hρr hpt hpr hht hhr hvt hvr
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Eqs. (14.8.9)–(14.8.11): for a quasi-steady wave (`∂/∂τ = 0`, `dD/dτ = 0`), the shock-frame
equations reduce to `d(ρu)/dχ = −2ρ(D − u)/(R_s − χ)`,
`d(ρu² + p)/dχ = −2ρu(D − u)/(R_s − χ)`, and `d(h + u²/2)/dχ = 0` (for `ρu ≠ 0`); the book then
takes `R_s − χ ≈ R_s`. -/
theorem quasi_steady_shock_frame {ρ u D Rs χ ρχ uχ pχ hχ : ℝ} (hρu : ρ * u ≠ 0)
    (h6 : 0 + ρχ * u + ρ * uχ + 2 * ρ * (D - u) / (Rs - χ) = 0)
    (h7 : 0 * u + ρ * 0 + ρχ * u ^ 2 + 2 * ρ * u * uχ + pχ + 2 * ρ * u * (D - u) / (Rs - χ)
      - ρ * 0 = 0)
    (h8 : ρ * (0 + u * 0) + ρ * u * (hχ + u * uχ) - 0 - ρ * u * 0 = 0) :
    ρχ * u + ρ * uχ = -(2 * ρ * (D - u) / (Rs - χ)) ∧
      ρχ * u ^ 2 + 2 * ρ * u * uχ + pχ = -(2 * ρ * u * (D - u) / (Rs - χ)) ∧
      hχ + u * uχ = 0 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have h : ρ * u * (hχ + u * uχ) = 0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left hρu

end LawCP.Fields
