import LawCP.Ch14.SupersonicFlows

/-!
# Results read off the figures, and Section 14.9 (Law, Chapter 14)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The statements that Chapter 14 reads off its figures (Figs. 14.2.2, 14.5.2, and 14.6.6), the
ordering of shock strengths of Section 14.6.2 and Eq. (14.6.6), and the spontaneous ignition waves
of Section 14.9.

## Main results

* `phaseCoeff_between` — Fig. 14.2.2: for `k ≠ 0` the phase speed `a_f/λ` lies strictly between
  the equilibrium and the frozen sound speeds; the two limits are `dispersion_equilibrium_limit`
  and `dispersion_frozen_limit` of `LawCP.Ch14.SupersonicFlows`.
* `znd_stays_on_branch` — Fig. 14.5.2: a ZND path that starts at the Neumann state stays on the
  subsonic root of the Rayleigh–Hugoniot quadratic, so it ends at the strong point, never at the
  weak one, unless it passes the sonic (CJ) point.
* `znd_quadratic_sonic` — Fig. 14.5.2: the detonation quadratic, on which the flow is subsonic
  exactly below the vertex.
* `polar_branches` — Fig. 14.6.6, the shock polar: in terms of `s = sin²θ`, the deflection
  vanishes at the Mach wave and at the normal shock, has a maximum in between, and every smaller
  deflection is reached on two branches.
* `polar_pressure_mono` — Fig. 14.6.6: the pressure increases with the wave angle, so the larger
  pressure is on the upper branch.
* `polarMach2_strictAnti` — Fig. 14.6.6: the downstream Mach number decreases along the polar from
  `M₁` to a subsonic value.
* `polar_sonic_point` — Fig. 14.6.6: the polar has exactly one sonic point.
* `mach_stem_stronger` — Section 14.6.2: a shock with a larger angle of incidence is stronger.
* `shock_temperature_increasing` — Section 14.6.2: the stronger shock has the higher temperature.
* `induction_time_decreasing` — Section 14.6.2: the hotter shock-heated state has the shorter
  induction time.
* `triple_shock_ordering` — Eq. (14.6.6): the ordering `TI < TM = T′I < T′M` of the shock
  strengths.
* `spontaneous_wave_speed` — Section 14.9.1: the speed `U_spon = 1/|dτ_ig/dx|` of a spontaneous
  ignition wave.
* `induction_gradient` — Section 14.9: the gradient of an Arrhenius induction time along a
  temperature gradient.
* `zeldovich_regimes` — Section 14.9.1: Zel'dovich's regimes of the spontaneous-wave speed.
* `compression_waves_meet` — Section 14.9.2: the coalescence of compression waves.

## Implementation notes

Features of the figures that are not formalized are named in the docstrings: the monotonic
variation of `λ` with `k` in Fig. 14.2.2, and the position of the sonic point just below the point
of maximum deflection in Fig. 14.6.6.
-/

open Real Filter Topology Set LawCP.Supersonic

namespace LawCP.Structure

/-! ### Fig. 14.2.2 -/

/-- Fig. 14.2.2: for `α = (a_f/a_e)² > 1` and `k ≠ 0`, `1 < λ < √α`, so the phase speed `a_f/λ`
lies strictly between `a_e = a_f/√α` and `a_f`. The figure also shows `λ` varying monotonically
with `k` between these limits; that is not formalized. -/
theorem phaseCoeff_between {α k : ℝ} (hα : 1 < α) (hk : k ≠ 0) :
    1 < phaseCoeff α k ∧ phaseCoeff α k < Real.sqrt α := by
  have hK : 0 < k ^ 2 := by positivity
  unfold phaseCoeff
  set K := k ^ 2 with hKdef
  have hP : 0 ≤ (1 + K) * (α ^ 2 + K) := by positivity
  set S := Real.sqrt ((1 + K) * (α ^ 2 + K)) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (1 + K) * (α ^ 2 + K) := Real.sq_sqrt hP
  have hα1 : 0 < α - 1 := by linarith
  have hlow : 2 + K - α < S := by
    rcases lt_or_le (2 + K - α) 0 with h | h
    · linarith
    · nlinarith [mul_pos (mul_pos hα1 (by linarith : (0 : ℝ) < α + 3)) hK]
  have hA : 0 < α + (2 * α - 1) * K := by nlinarith
  have hup : S < α + (2 * α - 1) * K := by
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 3 * α + 1) hα1) hK,
      mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (by linarith : (0 : ℝ) < α)) hα1)
        (mul_pos hK hK)]
  have hden : 0 < 2 * (1 + K) := by positivity
  have hQ1 : 1 < (α + K + S) / (2 * (1 + K)) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hQα : (α + K + S) / (2 * (1 + K)) < α := by
    rw [div_lt_iff₀ hden]
    nlinarith
  constructor
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((α + K + S) / (2 * (1 + K))) := Real.sqrt_lt_sqrt zero_le_one hQ1
  · exact Real.sqrt_lt_sqrt (by linarith) hQα

/-! ### Fig. 14.5.2: the ZND path and the weak point -/

/-- Section 14.5.4: let the state behind the shock follow a continuous path `u(λ)`,
`λ ∈ [0, 1]`, on the Rayleigh–Hugoniot quadratic `Au² − Bu + C(λ) = 0` (`A > 0`) whose
discriminant stays positive. If the path starts below the vertex, `u(0) < B/(2A)` (the Neumann
state, subsonic), it ends below the vertex (the strong point, not the weak one). -/
theorem znd_stays_on_branch {u C : ℝ → ℝ} {A B : ℝ} (hA : 0 < A)
    (hu : ContinuousOn u (Icc 0 1)) (hq : ∀ l ∈ Icc (0 : ℝ) 1, A * u l ^ 2 - B * u l + C l = 0)
    (hdisc : ∀ l ∈ Icc (0 : ℝ) 1, 0 < B ^ 2 - 4 * A * C l) (h0 : u 0 < B / (2 * A)) :
    u 1 < B / (2 * A) := by
  by_contra h1
  push_neg at h1
  have hc : ContinuousOn (fun l => u l - B / (2 * A)) (Icc 0 1) := hu.sub continuousOn_const
  have hlo : u 0 - B / (2 * A) ≤ 0 := by linarith
  have hhi : 0 ≤ u 1 - B / (2 * A) := by linarith
  obtain ⟨l, hl, hl0⟩ := intermediate_value_Icc zero_le_one hc (Set.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hl0' : u l - B / (2 * A) = 0 := hl0
  have hul : u l = B / (2 * A) := by linarith
  have hq' := hq l hl
  rw [hul] at hq'
  have e : B ^ 2 - 4 * A * C l
      = -(4 * A) * (A * (B / (2 * A)) ^ 2 - B * (B / (2 * A)) + C l) := by
    have := hA.ne'
    field_simp_ring
  rw [hq', mul_zero] at e
  linarith [hdisc l hl]

/-- The detonation quadratic and its vertex: in the wave frame, with `m = ρu`, `p = p₀ + m(D − u)`,
and `h = γp/((γ − 1)ρ)`, the energy residual `h + u²/2 − E` (`E = h₀ + D²/2 + λq`) is
`−(Au² − Bu + E)` with `A = (γ + 1)/(2(γ − 1))` and `B = γ(p₀/m + D)/(γ − 1)`, and the flow is
subsonic, `u² < γp/ρ`, exactly below the vertex `B/(2A) = γ(p₀/m + D)/(γ + 1)`. -/
theorem znd_quadratic_sonic {γ m p0 D u E p ρ : ℝ} (hγ : 1 < γ) (hm : 0 < m) (hu : 0 < u)
    (hρ : ρ * u = m) (hp : p = p0 + m * (D - u)) :
    γ / (γ - 1) * p / ρ + u ^ 2 / 2 - E
        = -((γ + 1) / (2 * (γ - 1)) * u ^ 2 - γ / (γ - 1) * (p0 / m + D) * u + E) ∧
      (u ^ 2 < γ * p / ρ ↔ u < γ * (p0 / m + D) / (γ + 1)) := by
  have hρpos : 0 < ρ := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hγ1 : γ - 1 ≠ 0 := (by linarith : (0 : ℝ) < γ - 1).ne'
  have hρ0 := hρpos.ne'
  have hm0 := hm.ne'
  have hu0 := hu.ne'
  subst hρ hp
  constructor
  · field_simp_ring
  · have e : γ * (p0 + ρ * u * (D - u)) / ρ - u ^ 2
        = u * (γ * (p0 / (ρ * u) + D) - (γ + 1) * u) := by
      field_simp_ring
    rw [← sub_pos, e, lt_div_iff₀ (by linarith : (0 : ℝ) < γ + 1)]
    constructor
    · intro h
      have := right_pos_of_mul_pos hu h
      linarith
    · intro h
      exact mul_pos hu (by linarith)

/-! ### Fig. 14.6.6: the shock polar -/

/-- `tan²δ` behind an oblique shock in terms of `s = sin²θ` (`m = M₁²`): from
`tan δ = 2cot θ (M₁²sin²θ − 1)/(M₁²(γ + cos 2θ) + 2)`,
`tan²δ = 4(1 − s)(ms − 1)²/(s(m(γ + 1 − 2s) + 2)²)`. -/
noncomputable def polarTanSq (γ m s : ℝ) : ℝ :=
  4 * (1 - s) * (m * s - 1) ^ 2 / (s * (m * (γ + 1 - 2 * s) + 2) ^ 2)

/-- The downstream Mach number squared of (14.6.3) in terms of `s = sin²θ`. -/
noncomputable def polarMach2 (γ m s : ℝ) : ℝ :=
  (2 + (γ - 1) * m) / (2 * γ * m * s - (γ - 1)) + 2 * m * (1 - s) / (2 + (γ - 1) * m * s)

theorem polar_ends {γ m : ℝ} (hm : m ≠ 0) : polarTanSq γ m (1 / m) = 0 ∧ polarTanSq γ m 1 = 0 := by
  unfold polarTanSq
  constructor
  · rw [mul_one_div_cancel hm, sub_self]
    simp
  · simp

theorem polar_pos {γ m s : ℝ} (hγ : 1 < γ) (hm : 1 < m) (hs1 : 1 / m < s) (hs2 : s < 1) :
    0 < polarTanSq γ m s := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < s := lt_trans (one_div_pos.mpr hm0) hs1
  have hms : 0 < m * s - 1 := by
    rw [div_lt_iff₀ hm0] at hs1
    linarith
  have hD : 0 < m * (γ + 1 - 2 * s) + 2 := by nlinarith
  unfold polarTanSq
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hms 2))
    (mul_pos hs0 (pow_pos hD 2))

theorem polar_continuousOn {γ m : ℝ} (hγ : 1 < γ) (hm : 1 < m) :
    ContinuousOn (polarTanSq γ m) (Icc (1 / m) 1) := by
  have hm0 : 0 < m := by linarith
  show ContinuousOn (fun s => 4 * (1 - s) * (m * s - 1) ^ 2 / (s * (m * (γ + 1 - 2 * s) + 2) ^ 2)) _
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  have hs0 : 0 < s := lt_of_lt_of_le (one_div_pos.mpr hm0) hs.1
  have hD : 0 < m * (γ + 1 - 2 * s) + 2 := by nlinarith [hs.2]
  exact mul_ne_zero hs0.ne' (pow_ne_zero 2 hD.ne')

/-- Fig. 14.6.6: the deflection has a maximum `δ_max` at an interior wave angle `s₀`, and every
smaller positive deflection is reached at two wave angles, one on each side of `s₀`. -/
theorem polar_branches {γ m : ℝ} (hγ : 1 < γ) (hm : 1 < m) :
    ∃ s₀ ∈ Ioo (1 / m) 1, (∀ s ∈ Icc (1 / m) 1, polarTanSq γ m s ≤ polarTanSq γ m s₀) ∧
      ∀ τ, 0 < τ → τ < polarTanSq γ m s₀ →
        ∃ sa sb, 1 / m < sa ∧ sa < s₀ ∧ s₀ < sb ∧ sb < 1 ∧
          polarTanSq γ m sa = τ ∧ polarTanSq γ m sb = τ := by
  have hm0 : 0 < m := by linarith
  have h1m : 1 / m < 1 := by
    rw [div_lt_one hm0]
    exact hm
  obtain ⟨hend0, hend1⟩ := polar_ends (γ := γ) hm0.ne'
  have hcont := polar_continuousOn hγ hm
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h1m.le) hcont
  have hmax' := isMaxOn_iff.mp hmax
  have hmid : (1 / m + 1) / 2 ∈ Icc (1 / m) 1 := ⟨by linarith, by linarith⟩
  have hpos0 : 0 < polarTanSq γ m s₀ :=
    lt_of_lt_of_le (polar_pos hγ hm (by linarith) (by linarith)) (hmax' _ hmid)
  have hs₀1 : s₀ ≠ 1 := by
    rintro rfl
    rw [hend1] at hpos0
    exact lt_irrefl _ hpos0
  have hs₀m : s₀ ≠ 1 / m := by
    rintro rfl
    rw [hend0] at hpos0
    exact lt_irrefl _ hpos0
  refine ⟨s₀, ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hs₀m), lt_of_le_of_ne hs₀.2 hs₀1⟩, hmax', ?_⟩
  intro τ hτ0 hτ
  obtain ⟨sa, hsa, hsaτ⟩ := intermediate_value_Icc hs₀.1
    (hcont.mono (Icc_subset_Icc le_rfl hs₀.2)) (Set.mem_Icc.mpr ⟨by rw [hend0]; linarith, hτ.le⟩)
  obtain ⟨sb, hsb, hsbτ⟩ := intermediate_value_Icc' hs₀.2
    (hcont.mono (Icc_subset_Icc hs₀.1 le_rfl)) (Set.mem_Icc.mpr ⟨by rw [hend1]; linarith, hτ.le⟩)
  have hsa0 : sa ≠ 1 / m := by
    rintro rfl
    rw [hend0] at hsaτ
    linarith
  have hsa1 : sa ≠ s₀ := by
    rintro rfl
    linarith
  have hsb0 : sb ≠ s₀ := by
    rintro rfl
    linarith
  have hsb1 : sb ≠ 1 := by
    rintro rfl
    rw [hend1] at hsbτ
    linarith
  exact ⟨sa, sb, lt_of_le_of_ne hsa.1 (Ne.symm hsa0), lt_of_le_of_ne hsa.2 hsa1,
    lt_of_le_of_ne hsb.1 (Ne.symm hsb0), lt_of_le_of_ne hsb.2 hsb1, hsaτ, hsbτ⟩

/-- Along the polar the pressure ratio `p₂/p₁ = 1 + 2γ(ms − 1)/(γ + 1)` (14.6.5) increases with
the wave angle, so of the two solutions for a given deflection the upper one is stronger. -/
theorem polar_pressure_mono {γ m s1 s2 : ℝ} (hγ : 0 < γ) (hm : 0 < m) (hs : s1 < s2) :
    1 + 2 * γ / (γ + 1) * (m * s1 - 1) < 1 + 2 * γ / (γ + 1) * (m * s2 - 1) := by
  have hc : 0 < 2 * γ / (γ + 1) := by positivity
  have h1 : m * s1 < m * s2 := mul_lt_mul_of_pos_left hs hm
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 1) hc
  linarith

theorem polarMach2_values {γ m : ℝ} (hγ : 1 < γ) (hm : 1 < m) :
    polarMach2 γ m (1 / m) = m ∧ polarMach2 γ m 1 < 1 := by
  have hm0 : m ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hγ1 : γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < γ + 1).ne'
  unfold polarMach2
  constructor
  · rw [show 2 * γ * m * (1 / m) - (γ - 1) = γ + 1 by field_simp_ring,
      show 2 + (γ - 1) * m * (1 / m) = γ + 1 by field_simp_ring]
    field_simp_ring
  · rw [sub_self, mul_zero, zero_div, add_zero, div_lt_one (by nlinarith)]
    nlinarith

/-- The downstream Mach number squared decreases strictly along the polar, from `M₁²` at the Mach
wave to a subsonic value at the normal shock. -/
theorem polarMach2_strictAnti {γ m s1 s2 : ℝ} (hγ : 1 < γ) (hm : 1 < m) (h1 : 1 / m ≤ s1)
    (h12 : s1 < s2) : polarMach2 γ m s2 < polarMach2 γ m s1 := by
  have hm0 : 0 < m := by linarith
  have hγ0 : 0 < γ := by linarith
  have hms1 : 1 ≤ m * s1 := by
    rw [div_le_iff₀ hm0] at h1
    linarith
  have hms12 : m * s1 < m * s2 := mul_lt_mul_of_pos_left h12 hm0
  have hd1 : 0 < 2 * γ * m * s1 - (γ - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hms1 (by linarith : (0 : ℝ) ≤ 2 * γ)]
  have hd2 : 0 < 2 * γ * m * s2 - (γ - 1) := by
    nlinarith [mul_lt_mul_of_pos_left hms12 (by linarith : (0 : ℝ) < 2 * γ)]
  have he1 : 0 < 2 + (γ - 1) * m * s1 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < γ - 1) (by linarith : (0 : ℝ) < m * s1)]
  have he2 : 0 < 2 + (γ - 1) * m * s2 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < γ - 1) (by linarith : (0 : ℝ) < m * s2)]
  have hN : 0 < 2 + (γ - 1) * m := by nlinarith
  unfold polarMach2
  have hT1 : (2 + (γ - 1) * m) / (2 * γ * m * s2 - (γ - 1))
      < (2 + (γ - 1) * m) / (2 * γ * m * s1 - (γ - 1)) := by
    rw [div_lt_div_iff₀ hd2 hd1]
    exact mul_lt_mul_of_pos_left (by nlinarith) hN
  have hT2 : 2 * m * (1 - s2) / (2 + (γ - 1) * m * s2)
      < 2 * m * (1 - s1) / (2 + (γ - 1) * m * s1) := by
    rw [div_lt_div_iff₀ he2 he1]
    nlinarith [mul_pos (mul_pos hm0 (sub_pos.mpr h12)) hN]
  linarith

theorem polarMach2_continuousOn {γ m : ℝ} (hγ : 1 < γ) (hm : 1 < m) :
    ContinuousOn (polarMach2 γ m) (Icc (1 / m) 1) := by
  have hm0 : 0 < m := by linarith
  show ContinuousOn (fun s => (2 + (γ - 1) * m) / (2 * γ * m * s - (γ - 1))
    + 2 * m * (1 - s) / (2 + (γ - 1) * m * s)) _
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_).add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_)
  · have hms : 1 ≤ m * s := by
      have := hs.1
      rw [div_le_iff₀ hm0] at this
      linarith
    exact (show (0 : ℝ) < 2 * γ * m * s - (γ - 1) by
      nlinarith [mul_le_mul_of_nonneg_left hms (by linarith : (0 : ℝ) ≤ 2 * γ)]).ne'
  · have hms : 1 ≤ m * s := by
      have := hs.1
      rw [div_le_iff₀ hm0] at this
      linarith
    exact (show (0 : ℝ) < 2 + (γ - 1) * m * s by
      nlinarith [mul_le_mul_of_nonneg_left hms (by linarith : (0 : ℝ) ≤ γ - 1)]).ne'

/-- Fig. 14.6.6: there is exactly one sonic point on the polar; the flow behind the shock is
subsonic for larger wave angles and supersonic for smaller ones. That the sonic point lies just
below the point of maximum deflection, as drawn, is not formalized. -/
theorem polar_sonic_point {γ m : ℝ} (hγ : 1 < γ) (hm : 1 < m) :
    ∃ ss ∈ Ioo (1 / m) 1, polarMach2 γ m ss = 1 ∧
      (∀ s ∈ Icc (1 / m) 1, ss < s → polarMach2 γ m s < 1) ∧
      ∀ s ∈ Icc (1 / m) 1, s < ss → 1 < polarMach2 γ m s := by
  have hm0 : 0 < m := by linarith
  have h1m : 1 / m ≤ 1 := by
    rw [div_le_one hm0]
    linarith
  obtain ⟨hv0, hv1⟩ := polarMach2_values hγ hm
  obtain ⟨ss, hss, hssv⟩ := intermediate_value_Icc' h1m (polarMach2_continuousOn hγ hm)
    (Set.mem_Icc.mpr ⟨hv1.le, by rw [hv0]; linarith⟩)
  have hss0 : ss ≠ 1 / m := by
    rintro rfl
    rw [hv0] at hssv
    linarith
  have hss1 : ss ≠ 1 := by
    rintro rfl
    linarith
  refine ⟨ss, ⟨lt_of_le_of_ne hss.1 (Ne.symm hss0), lt_of_le_of_ne hss.2 hss1⟩, hssv, ?_, ?_⟩
  · intro s _ hs
    rw [← hssv]
    exact polarMach2_strictAnti hγ hm hss.1 hs
  · intro s hs hs'
    rw [← hssv]
    exact polarMach2_strictAnti hγ hm hs.1 hs'

/-! ### Section 14.6.2 and Eq. (14.6.6) -/

/-- A shock with a larger angle of incidence has the larger normal Mach number `M sin θ` and the
larger pressure ratio (14.6.5): the Mach stem (`θ_M > θ_I`) is stronger than the incident shock. -/
theorem mach_stem_stronger {γ M θI θM : ℝ} (hγ : 0 < γ) (hM : 0 < M) (h0 : 0 < θI)
    (hIM : θI < θM) (hM2 : θM ≤ π / 2) :
    M * Real.sin θI < M * Real.sin θM ∧
      1 + 2 * γ / (γ + 1) * ((M * Real.sin θI) ^ 2 - 1)
        < 1 + 2 * γ / (γ + 1) * ((M * Real.sin θM) ^ 2 - 1) := by
  have hs : Real.sin θI < Real.sin θM :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hM2 hIM
  have hs0 : 0 < Real.sin θI :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have h1 : M * Real.sin θI < M * Real.sin θM := mul_lt_mul_of_pos_left hs hM
  have h1' : 0 < M * Real.sin θI := mul_pos hM hs0
  have h2 : (M * Real.sin θI) ^ 2 < (M * Real.sin θM) ^ 2 := by nlinarith
  have hc : 0 < 2 * γ / (γ + 1) := by positivity
  refine ⟨h1, ?_⟩
  have h3 := mul_lt_mul_of_pos_left (sub_lt_sub_right h2 1) hc
  linarith

/-- The temperature ratio of (14.5.13),
`T₂/T₁ = (2γx − (γ − 1))((γ − 1)x + 2)/((γ + 1)²x)` with `x` the normal Mach number squared,
increases with `x`. -/
theorem shock_temperature_increasing {γ x1 x2 : ℝ} (hγ : 1 < γ) (h1 : 0 < x1) (h12 : x1 < x2) :
    (2 * γ * x1 - (γ - 1)) * ((γ - 1) * x1 + 2) / ((γ + 1) ^ 2 * x1)
      < (2 * γ * x2 - (γ - 1)) * ((γ - 1) * x2 + 2) / ((γ + 1) ^ 2 * x2) := by
  have hγ1 : 0 < γ + 1 := by linarith
  have h2 : 0 < x2 := by linarith
  rw [div_lt_div_iff₀ (mul_pos (pow_pos hγ1 2) h1) (mul_pos (pow_pos hγ1 2) h2)]
  have hQ : 0 < 2 * γ * (γ - 1) * x1 * x2 + 2 * (γ - 1) := by
    have := mul_pos (mul_pos (mul_pos (by linarith : (0 : ℝ) < 2 * γ) (by linarith : (0 : ℝ) < γ - 1)) h1) h2
    nlinarith
  nlinarith [mul_pos (mul_pos (pow_pos hγ1 2) (sub_pos.mpr h12)) hQ]

/-- A hotter shock-heated state has a shorter induction time `τ ∝ exp(T_a/T)` (14.5.16). -/
theorem induction_time_decreasing {Ta T1 T2 : ℝ} (hTa : 0 < Ta) (h1 : 0 < T1) (h12 : T1 < T2) :
    Real.exp (Ta / T2) < Real.exp (Ta / T1) := by
  apply Real.exp_lt_exp.mpr
  rw [div_lt_div_iff₀ (by linarith) h1]
  nlinarith

/-- Eq. (14.6.6): with the incidence angles ordered `θ_I < θ_M = θ′_I < θ′_M ≤ π/2` (the `T′I`
shock is the former Mach stem), the shock strengths are ordered `TI < TM = T′I < T′M`. -/
theorem triple_shock_ordering {γ M θI θM θI' θM' : ℝ} (hγ : 0 < γ) (hM : 0 < M) (h0 : 0 < θI)
    (h1 : θI < θM) (h2 : θM = θI') (h3 : θI' < θM') (h4 : θM' ≤ π / 2) :
    1 + 2 * γ / (γ + 1) * ((M * Real.sin θI) ^ 2 - 1)
        < 1 + 2 * γ / (γ + 1) * ((M * Real.sin θM) ^ 2 - 1) ∧
      1 + 2 * γ / (γ + 1) * ((M * Real.sin θM) ^ 2 - 1)
        = 1 + 2 * γ / (γ + 1) * ((M * Real.sin θI') ^ 2 - 1) ∧
      1 + 2 * γ / (γ + 1) * ((M * Real.sin θI') ^ 2 - 1)
        < 1 + 2 * γ / (γ + 1) * ((M * Real.sin θM') ^ 2 - 1) := by
  subst h2
  exact ⟨(mach_stem_stronger hγ hM h0 h1 (by linarith)).2, rfl,
    (mach_stem_stronger hγ hM (by linarith) h3 h4).2⟩

/-! ### Section 14.9 -/

/-- Section 14.9.1: if ignition occurs at `x = X(t)` where the local induction time is reached,
`τ_ig(X(t)) = t`, then the spontaneous wave moves at `X′ = 1/τ_ig′`, so `U_spon = 1/|dτ_ig/dx|`. -/
theorem spontaneous_wave_speed {τig X : ℝ → ℝ} {t τ' : ℝ} (hX : ContinuousAt X t)
    (hτ : HasDerivAt τig τ' (X t)) (hτ0 : τ' ≠ 0) (hign : ∀ᶠ s in 𝓝 t, τig (X s) = s) :
    HasDerivAt X τ'⁻¹ t :=
  HasDerivAt.of_local_left_inverse hX hτ hτ0 hign

/-- For an Arrhenius induction time `τ_ig = A e^{T_a/T(x)}` along a temperature gradient,
`dτ_ig/dx = −A T_a T′ e^{T_a/T}/T²`. -/
theorem induction_gradient {T : ℝ → ℝ} {A Ta x T' : ℝ} (hT : HasDerivAt T T' x)
    (hT0 : T x ≠ 0) :
    HasDerivAt (fun y => A * Real.exp (Ta / T y))
      (-(A * Ta * T' * Real.exp (Ta / T x) / T x ^ 2)) x := by
  have h := (((hasDerivAt_const x Ta).div hT hT0).exp).const_mul A
  refine h.congr_deriv ?_
  ring

/-- Section 14.9.1, Zel'dovich's regimes (named for the ordering `s_L < a < D`): every
spontaneous-wave speed falls in one of the regimes (a) `U > D`, (b) `a < U < D` (synchronized
initiation), (c) `s_L < U < a`, (d) `U < s_L`, or on one of their boundaries. -/
theorem zeldovich_regimes {sL a D U : ℝ} :
    D < U ∨ (a < U ∧ U < D) ∨ (sL < U ∧ U < a) ∨ U < sL ∨ U = sL ∨ U = a ∨ U = D := by
  rcases lt_trichotomy U D with h | h | h
  · rcases lt_trichotomy U a with h' | h' | h'
    · rcases lt_trichotomy U sL with h'' | h'' | h''
      · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h''))))
      · exact Or.inr (Or.inr (Or.inl ⟨h'', h'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inl ⟨h', h⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inl h

/-- Section 14.9.2: compression waves coalesce. Two right-running characteristics
`x = ξ₁ + c₁t` and `x = ξ₂ + c₂t` with `ξ₁ < ξ₂` and the later, faster one behind
(`c₁ > c₂`) meet at the positive time `t = (ξ₂ − ξ₁)/(c₁ − c₂)`, where a shock forms. -/
theorem compression_waves_meet {ξ1 ξ2 c1 c2 : ℝ} (hξ : ξ1 < ξ2) (hc : c2 < c1) :
    0 < (ξ2 - ξ1) / (c1 - c2) ∧
      ξ1 + c1 * ((ξ2 - ξ1) / (c1 - c2)) = ξ2 + c2 * ((ξ2 - ξ1) / (c1 - c2)) := by
  have h := sub_pos.mpr hc
  refine ⟨div_pos (sub_pos.mpr hξ) h, ?_⟩
  have := h.ne'
  field_simp_ring

end LawCP.Structure
