import LawCP.Ch06.Nonpremixed
import LawCP.Ch01.Equilibrium

/-!
# The flame problems: governing equations, boundary conditions, and series (Law, Sections 6.1–6.5)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

This file completes `LawCP.Ch06.Nonpremixed` with the governing equations and boundary
conditions of Sections 6.1–6.5: the chambered flame, the Burke–Schumann flame (with the partial
sums and the absolute convergence of its series), the Stefan problem, droplets, and the
counterflow flame.

## Main results

* `chambered_source_elimination`, `chambered_coupling_from_bc` — the chambered flame: the source
  elimination, Eqs. (6.1.2)–(6.1.3), and the boundary-value problem, Eqs. (6.1.1)–(6.1.6).
* `sheet_region_profiles`, `sheet_product_profiles` — the two-region problem,
  Eqs. (6.1.23)–(6.1.28), and the product profiles, Eqs. (6.1.31)–(6.1.32).
* `mixture_fraction_sheet`, `mixture_fraction_coordinate`, `hydrogen_oxygen_balance` — the sheet
  in `Z`-space, Eqs. (6.1.34)–(6.1.35), `Z = x̃`, Eqs. (6.1.40)–(6.1.41), and the balance of
  `2H₂ + O₂ → 2H₂O`, Eq. (6.1.42).
* `bs_mass_flux_x_only`, `bs_nondimensional` — the Burke–Schumann flame: `ρv = ρv(x)`,
  Eqs. (6.2.1)–(6.2.2), and the scaling, Eqs. (6.2.3)–(6.2.4).
* `bs_partial_sum`, `bs_inlet_coupling`, `bs_partial_sum_walls`, `bs_partial_sum_bounded`,
  `bs_partial_sum_inlet` — the partial sums of the series of Eq. (6.2.17) with their boundary
  values, Eqs. (6.2.5)–(6.2.9) and (6.2.18).
* `bsG`, `bs_partial_sum_G`, `bsG_summable` — `Gₙ`, Eq. (6.2.24), the partial sums of
  Eq. (6.2.23), and the absolute convergence of the series for `ỹ > 0`.
* `stefan_flux_uniform`, `stefan_species_first_integral`, `stefan_noncondensable`,
  `vapor_pressure_boiling_ref` — the Stefan problem, Eqs. (6.3.1)–(6.3.6), and the
  Clausius–Clapeyron relation, Eq. (6.3.19).
* `spherical_mass_flow_constant`, `droplet_dimensional_rate`, `droplet_first_integral`,
  `droplet_surface_constants`, `droplet_far_field` — droplets: Eqs. (6.4.1), (6.4.9)–(6.4.10),
  and (6.4.17)–(6.4.23).
* `boiling_point_underestimates`, `burning_constant_scaling` — the boiling-point approximation,
  Eq. (6.4.33), and the order of magnitude of the burning-rate constant, Eq. (6.4.44).
* `counterflow_strain_rates`, `counterflow_scaling`, `counterflow_boundary_values` — the
  counterflow flame: the strain rates, Eq. (6.5.1), the scaling, Eqs. (6.5.2)–(6.5.3), and the
  boundary values, Eq. (6.5.4).
-/

namespace LawCP.Nonpremixed

open Real Filter Topology Set

/-! ### Section 6.1: the chambered flame -/

/-- Eqs. (6.1.2)–(6.1.3): with `Le = 1`, the energy equation `(λ/c_p) d²T̃/dx² = w_F` (6.1.3) and
the fuel equation `(λ/c_p) d²Ỹ_F/dx² = −w_F` add up to the source-free equation
`d²β_F/dx² = 0` (6.1.2) for `β_F = T̃ + Ỹ_F`. Here `k = λ/c_p`. -/
theorem chambered_source_elimination {dT dYF : ℝ → ℝ} {k x d2T d2YF w : ℝ} (hk : k ≠ 0)
    (hT : HasDerivAt dT d2T x) (hY : HasDerivAt dYF d2YF x)
    (hTe : k * d2T = w) (hYe : k * d2YF = -w) :
    HasDerivAt (fun x => dT x + dYF x) 0 x := by
  have h : k * (d2T + d2YF) = 0 := by linear_combination hTe + hYe
  have h' : d2T + d2YF = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hk
    · exact h1
  exact (hT.add hY).congr_deriv h'

/-- Eqs. (6.1.1) and (6.1.4)–(6.1.6): the wall conditions (6.1.1), `Ỹ_F = Ỹ_{F,o}`, `Ỹ_O = 0`,
`T̃ = T̃_o` at `x̃ = 0` and `Ỹ_F = 0`, `Ỹ_O = Ỹ_{O,ℓ}`, `T̃ = T̃_ℓ` at `x̃ = 1`, applied to coupling
functions with `d²β/dx̃² = 0`, give the profiles (6.1.5) and (6.1.6). -/
theorem chambered_coupling_from_bc {T YF YO dβF dβO : ℝ → ℝ} {To Tl YFo YOl : ℝ}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => T x + YF x) (dβF x) x)
    (hF' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dβF 0 x)
    (hO : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => T x + YO x) (dβO x) x)
    (hO' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dβO 0 x)
    (hF0 : YF 0 = YFo) (hO0 : YO 0 = 0) (hT0 : T 0 = To)
    (hF1 : YF 1 = 0) (hO1 : YO 1 = YOl) (hT1 : T 1 = Tl) :
    ∀ x ∈ Icc (0 : ℝ) 1, T x + YF x = (YFo + To) + (Tl - To - YFo) * x ∧
      T x + YO x = To + (Tl - To + YOl) * x := by
  intro x hx
  have a : T x + YF x = (T 0 + YF 0) + ((T 1 + YF 1) - (T 0 + YF 0)) * x :=
    coupling_linear hF hF' x hx
  have b : T x + YO x = (T 0 + YO 0) + ((T 1 + YO 1) - (T 0 + YO 0)) * x :=
    coupling_linear hO hO' x hx
  constructor
  · linear_combination a + (1 - x) * (hT0 + hF0) + x * (hT1 + hF1)
  · linear_combination b + (1 - x) * (hT0 + hO0) + x * (hT1 + hO1)

/-- A function with `u'' = 0` on `[a, b]` is the linear interpolation of its end values. -/
theorem linear_interp_between {u u' : ℝ → ℝ} {a b ua ub : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hu' : ∀ x ∈ Icc a b, HasDerivAt u' 0 x)
    (ha : u a = ua) (hb : u b = ub) :
    ∀ x ∈ Icc a b, u x = ua + (ub - ua) * ((x - a) / (b - a)) := by
  intro x hx
  rw [affine_interp_of_deriv2_zero hab hu hu' x hx, ha, hb]

/-- `(1 − x)/(1 − x_f) = 1 − (x − x_f)/(1 − x_f)` for `x_f ≠ 1`. -/
theorem chamber_one_sub_div {x xf : ℝ} (h : 1 - xf ≠ 0) :
    (1 - x) / (1 - xf) = 1 - (x - xf) / (1 - xf) := by
  rw [eq_sub_iff_add_eq, div_add_div_same, show 1 - x + (x - xf) = 1 - xf by ring, div_self h]

/-- Section 6.1.2, Eqs. (6.1.23)–(6.1.28): in the reaction-sheet formulation each region is
nonreactive, `d²Ỹ_F/dx̃² = d²T̃⁻/dx̃² = 0` on `[0, x̃_f]` (6.1.23) and
`d²Ỹ_O/dx̃² = d²T̃⁺/dx̃² = 0` on `[x̃_f, 1]` (6.1.24). With the wall values and `Ỹ_F = Ỹ_O = 0`,
`T̃⁻ = T̃⁺ = T̃_f` at the sheet, the solutions are `Ỹ_F = Ỹ_{F,o}(1 − x̃/x̃_f)` (6.1.25),
`T̃⁻ = T̃_o + (T̃_f − T̃_o) x̃/x̃_f` (6.1.26), `Ỹ_O = Ỹ_{O,ℓ}(x̃ − x̃_f)/(1 − x̃_f)` (6.1.27), and
`T̃⁺ = T̃_f − (T̃_f − T̃_ℓ)(x̃ − x̃_f)/(1 − x̃_f)` (6.1.28). -/
theorem sheet_region_profiles {YF dYF YO dYO Tm dTm Tp dTp : ℝ → ℝ} {YFo YOl To Tl Tf xf : ℝ}
    (hx0 : 0 < xf) (hx1 : xf < 1)
    (hYF : ∀ x ∈ Icc 0 xf, HasDerivAt YF (dYF x) x) (hYF' : ∀ x ∈ Icc 0 xf, HasDerivAt dYF 0 x)
    (hTm : ∀ x ∈ Icc 0 xf, HasDerivAt Tm (dTm x) x) (hTm' : ∀ x ∈ Icc 0 xf, HasDerivAt dTm 0 x)
    (hYO : ∀ x ∈ Icc xf 1, HasDerivAt YO (dYO x) x) (hYO' : ∀ x ∈ Icc xf 1, HasDerivAt dYO 0 x)
    (hTp : ∀ x ∈ Icc xf 1, HasDerivAt Tp (dTp x) x) (hTp' : ∀ x ∈ Icc xf 1, HasDerivAt dTp 0 x)
    (hF0 : YF 0 = YFo) (hFf : YF xf = 0) (hT0 : Tm 0 = To) (hTmf : Tm xf = Tf)
    (hOf : YO xf = 0) (hO1 : YO 1 = YOl) (hTpf : Tp xf = Tf) (hT1 : Tp 1 = Tl) :
    (∀ x ∈ Icc 0 xf, YF x = YFo * (1 - x / xf) ∧ Tm x = To + (Tf - To) * (x / xf)) ∧
      (∀ x ∈ Icc xf 1, YO x = YOl * ((x - xf) / (1 - xf)) ∧
        Tp x = Tf - (Tf - Tl) * ((x - xf) / (1 - xf))) := by
  constructor
  · intro x hx
    have a := linear_interp_between hx0 hYF hYF' hF0 hFf x hx
    have b := linear_interp_between hx0 hTm hTm' hT0 hTmf x hx
    simp only [sub_zero] at a b
    exact ⟨by rw [a]; ring, by rw [b]⟩
  · intro x hx
    have a := linear_interp_between hx1 hYO hYO' hOf hO1 x hx
    have b := linear_interp_between hx1 hTp hTp' hTpf hT1 x hx
    exact ⟨by rw [a]; ring, by rw [b]; ring⟩

/-- Eqs. (6.1.31)–(6.1.32): the product satisfies `d²Y_P/dx̃² = 0` in each nonreactive region,
with `Y_P = 0` at both walls (6.1.1) and `Y_P = Y_{P,f}` at the sheet, so
`Y_P⁻ = Y_{P,f} x̃/x̃_f` and `Y_P⁺ = Y_{P,f}(1 − x̃)/(1 − x̃_f)`. -/
theorem sheet_product_profiles {Ym dYm Yp dYp : ℝ → ℝ} {YPf xf : ℝ} (hx0 : 0 < xf)
    (hx1 : xf < 1)
    (hm : ∀ x ∈ Icc 0 xf, HasDerivAt Ym (dYm x) x) (hm' : ∀ x ∈ Icc 0 xf, HasDerivAt dYm 0 x)
    (hp : ∀ x ∈ Icc xf 1, HasDerivAt Yp (dYp x) x) (hp' : ∀ x ∈ Icc xf 1, HasDerivAt dYp 0 x)
    (hm0 : Ym 0 = 0) (hmf : Ym xf = YPf) (hpf : Yp xf = YPf) (hp1 : Yp 1 = 0) :
    (∀ x ∈ Icc 0 xf, Ym x = YPf * (x / xf)) ∧
      (∀ x ∈ Icc xf 1, Yp x = YPf * ((1 - x) / (1 - xf))) := by
  have h1x : 1 - xf ≠ 0 := (sub_pos.mpr hx1).ne'
  constructor
  · intro x hx
    have a := linear_interp_between hx0 hm hm' hm0 hmf x hx
    simp only [sub_zero] at a
    rw [a]
    ring
  · intro x hx
    have a := linear_interp_between hx1 hp hp' hpf hp1 x hx
    rw [a, chamber_one_sub_div h1x]
    ring

/-- Section 6.1.3, Eqs. (6.1.34)–(6.1.35): at the sheet `Ỹ_O = Ỹ_F = 0`, so Eq. (5.4.44),
`Ỹ_O − Ỹ_F = −Ỹ_{F,o} + (Ỹ_{F,o} + Ỹ_{O,ℓ}) Z`, gives `Z_f = Ỹ_{F,o}/(Ỹ_{F,o} + Ỹ_{O,ℓ}) = Φ*`
(6.1.34), and Eq. (5.4.46), `T̃ + Ỹ_O = T̃_o + (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Z`, gives
`T̃_f − T̃_o = (T̃_ℓ − T̃_o + Ỹ_{O,ℓ}) Z_f` (6.1.35). -/
theorem mixture_fraction_sheet {YFo YOl To Tl Zf Tf : ℝ} (hF : 0 < YFo) (hO : 0 < YOl)
    (h44 : (0 : ℝ) - 0 = -YFo + (YFo + YOl) * Zf)
    (h46 : Tf + 0 = To + (Tl - To + YOl) * Zf) :
    Zf = YFo / (YFo + YOl) ∧ Zf = (YFo / YOl) / (1 + YFo / YOl) ∧
      Tf - To = (Tl - To + YOl) * Zf := by
  have hsum : YFo + YOl ≠ 0 := by positivity
  have hZ : Zf = YFo / (YFo + YOl) := by
    rw [eq_div_iff hsum]
    linear_combination -h44
  refine ⟨hZ, ?_, by linear_combination h46⟩
  rw [hZ, normalized_equivalence_ratio hF hO]

/-- Eqs. (6.1.40)–(6.1.41): `L_D(Z) = 0` is `d²Z/dx̃² = 0` (6.1.40), and with `Z(0) = 0`,
`Z(1) = 1` its solution is `Z = x̃` (6.1.41). -/
theorem mixture_fraction_coordinate {Z dZ : ℝ → ℝ}
    (hZ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Z (dZ x) x)
    (hZ' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt dZ 0 x) (h0 : Z 0 = 0) (h1 : Z 1 = 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, Z x = x := by
  intro x hx
  rw [coupling_linear hZ hZ' x hx, h0, h1]
  ring

/-- Eq. (6.1.42): `2H₂ + O₂ → 2H₂O` conserves H and O (rows H, O; columns H₂, O₂, H₂O; the
vector is `ν″ − ν′`) and, with `W = 2, 32, 18`, mass. -/
theorem hydrogen_oxygen_balance :
    (∀ j : Fin 2, ∑ i : Fin 3, (![![2, 0, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → ℤ) j i
        * (![-2, -1, 2] : Fin 3 → ℤ) i = 0) ∧
      ∑ i : Fin 3, (![2, 32, 18] : Fin 3 → ℤ) i * (![-2, -1, 2] : Fin 3 → ℤ) i = 0 := by
  decide

/-! ### Section 6.2: the Burke–Schumann flame -/

/-- Eqs. (6.2.1)–(6.2.2): with `ρu = 0`, steady continuity is `∂(ρv)/∂y = 0` (6.2.1); if
`y ↦ ρv(x, y)` has zero derivative everywhere, then `ρv(x, y) = ρv(x, 0)`, a function of `x` only.
The book then takes this function to be a constant (6.2.2). -/
theorem bs_mass_flux_x_only {G : ℝ → ℝ → ℝ} (hG : ∀ x y, HasDerivAt (G x) 0 y) (x y : ℝ) :
    G x y = G x 0 :=
  eq_of_hasDerivAt_zero' (hG x) y 0

/-- Eqs. (6.2.5)–(6.2.6) and (6.2.19)–(6.2.20): at the slot exit `ỹ = 0`, the fuel stream
(`0 < x̃ < x̃_in`) has `Ỹ_F = Ỹ_{F,o}`, `Ỹ_O = 0`, `T̃ = T̃_o` (6.2.5), and the oxidizer stream
(`x̃_in < x̃ < 1`) has `Ỹ_O = Ỹ_{O,o}`, `Ỹ_F = 0`, `T̃ = T̃_o` (6.2.6); so `β_F = T̃ + Ỹ_F` is
`T̃_o + Ỹ_{F,o}` and then `T̃_o` (6.2.19), and `β_O = T̃ + Ỹ_O` is `T̃_o` and then `T̃_o + Ỹ_{O,o}`
(6.2.20). -/
theorem bs_inlet_coupling {T YF YO : ℝ → ℝ} {To YFo YOo xin : ℝ}
    (hfuel : ∀ x, 0 < x → x < xin → YF x = YFo ∧ YO x = 0 ∧ T x = To)
    (hox : ∀ x, xin < x → x < 1 → YO x = YOo ∧ YF x = 0 ∧ T x = To) :
    (∀ x, 0 < x → x < xin → T x + YF x = To + YFo ∧ T x + YO x = To) ∧
      (∀ x, xin < x → x < 1 → T x + YF x = To ∧ T x + YO x = To + YOo) := by
  constructor
  · intro x h0 h1
    obtain ⟨a, b, c⟩ := hfuel x h0 h1
    exact ⟨by rw [a, c], by rw [b, c, add_zero]⟩
  · intro x h0 h1
    obtain ⟨a, b, c⟩ := hox x h0 h1
    exact ⟨by rw [b, c, add_zero], by rw [a, c]⟩

/-- Eqs. (6.2.2)–(6.2.4): with `ρv = m` and `λ/c_p = k` constant, Eq. (6.2.3) reads
`m ∂β/∂y − k(∂²β/∂x² + ∂²β/∂y²) = 0`. In `x̃ = x/x_out`, `ỹ = y/x_out` (here `L = x_out`) the
derivatives scale as `∂β/∂y = B_ỹ/L` and `∂²β/∂x² = B_x̃x̃/L²` (`scaled_coordinate_deriv`), and then
`m B_ỹ/L − k(B_x̃x̃ + B_ỹỹ)/L² = (k/L²)[Pe B_ỹ − (B_x̃x̃ + B_ỹỹ)]` with `Pe = mL/k`, so Eq. (6.2.3)
is equivalent to Eq. (6.2.4). -/
theorem bs_nondimensional {m k L By Bxx Byy : ℝ} (hk : k ≠ 0) (hL : L ≠ 0) :
    m * (By / L) - k * (Bxx / L ^ 2 + Byy / L ^ 2)
      = k / L ^ 2 * (m * L / k * By - (Bxx + Byy)) := by
  field_simp_ring

/-- Eqs. (6.2.9) and (6.2.15)–(6.2.16): boundedness as `ỹ → ∞` removes the growing exponential.
If `d₁ e^{λ₊ỹ} + d₂ e^{λ₋ỹ}` is bounded on `ỹ ≥ 0`, with `λ₊ > 0` and `λ₋ ≤ 0`, then `d₁ = 0`. -/
theorem bs_boundedness {d1 d2 lp lm M : ℝ} (hlp : 0 < lp) (hlm : lm ≤ 0)
    (hb : ∀ y : ℝ, 0 ≤ y → |d1 * Real.exp (lp * y) + d2 * Real.exp (lm * y)| ≤ M) : d1 = 0 := by
  by_contra hd
  have hd' : 0 < |d1| := abs_pos.mpr hd
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 le_rfl)
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, y0 = (M + |d2|) / (|d1| * lp) := ⟨_, rfl⟩
  have hden : 0 < |d1| * lp := mul_pos hd' hlp
  have hy0nn : 0 ≤ y0 := by
    rw [hy0]
    exact div_nonneg (add_nonneg hM (abs_nonneg _)) hden.le
  have h1 := abs_le.mp (hb y0 hy0nn)
  have hlmy : lm * y0 ≤ 0 := by nlinarith
  have hem : Real.exp (lm * y0) ≤ 1 := by
    have h := Real.exp_le_exp.mpr hlmy
    rwa [Real.exp_zero] at h
  have hm : |d2 * Real.exp (lm * y0)| ≤ |d2| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hem
  have hm' := abs_le.mp hm
  have h2 : |d1 * Real.exp (lp * y0)| ≤ M + |d2| :=
    abs_le.mpr ⟨by linarith [h1.1, hm'.2], by linarith [h1.2, hm'.1]⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
  have hep : 1 + lp * y0 ≤ Real.exp (lp * y0) := by
    have := Real.add_one_le_exp (lp * y0)
    linarith
  have key : |d1| * (1 + lp * y0) = |d1| + (M + |d2|) := by
    rw [hy0]
    have hd0 : |d1| ≠ 0 := hd'.ne'
    have hl0 : lp ≠ 0 := hlp.ne'
    field_simp_ring
  have h3 : |d1| * (1 + lp * y0) ≤ |d1| * Real.exp (lp * y0) :=
    mul_le_mul_of_nonneg_left hep (abs_nonneg _)
  linarith

/-- The decaying exponent of mode `n` in Eq. (6.2.17), `λₙ = (Pe − √(Pe² + 4π²n²))/2`. -/
noncomputable def bsLam (Pe : ℝ) (n : ℕ) : ℝ := (Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) / 2

/-- The separated mode `cos(nπx̃) exp(λₙỹ)` of Eq. (6.2.17). -/
noncomputable def bsMode (Pe : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.cos (n * π * x) * Real.exp (bsLam Pe n * y)

/-- `λₙ² − Pe λₙ − (nπ)² = 0`, Eq. (6.2.13) with `k = nπ`. -/
theorem bsLam_root (Pe : ℝ) (n : ℕ) : bsLam Pe n ^ 2 - Pe * bsLam Pe n - ((n : ℝ) * π) ^ 2 = 0 := by
  have h := bs_exponent_root Pe ((n : ℝ) * π)
  have e : Pe ^ 2 + 4 * ((n : ℝ) * π) ^ 2 = Pe ^ 2 + 4 * π ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [e] at h
  unfold bsLam
  exact h

/-- `λₙ ≤ 0`: every mode is bounded for `ỹ ≥ 0`, as Eq. (6.2.9) requires. -/
theorem bsLam_nonpos (Pe : ℝ) (n : ℕ) : bsLam Pe n ≤ 0 := by
  unfold bsLam
  have h1 : Real.sqrt (Pe ^ 2) ≤ Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * (n : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [Real.sqrt_sq_eq_abs] at h1
  have h2 := le_abs_self Pe
  linarith

/-- `λₙ ≤ Pe/2 − πn`, from `√(Pe² + 4π²n²) ≥ 2πn`. -/
theorem bsLam_le (Pe : ℝ) (n : ℕ) : bsLam Pe n ≤ Pe / 2 - π * n := by
  unfold bsLam
  have e : 4 * π ^ 2 * (n : ℝ) ^ 2 = (2 * π * n) ^ 2 := by ring
  have h0 : 0 ≤ 2 * π * (n : ℝ) := by positivity
  have hs : 2 * π * (n : ℝ) ≤ Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * (n : ℝ) ^ 2) := by
    rw [e]
    calc 2 * π * (n : ℝ) = Real.sqrt ((2 * π * n) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (Pe ^ 2 + (2 * π * n) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg Pe))
  linarith

theorem bsMode_deriv_y (Pe : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => bsMode Pe n x y) (bsLam Pe n * bsMode Pe n x y) y := by
  unfold bsMode
  exact ((hasDerivAt_exp_mul (bsLam Pe n) y).const_mul (Real.cos (n * π * x))).congr_deriv
    (by ring)

theorem bsMode_deriv_yy (Pe : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => bsLam Pe n * bsMode Pe n x y) (bsLam Pe n ^ 2 * bsMode Pe n x y) y :=
  ((bsMode_deriv_y Pe n x y).const_mul (bsLam Pe n)).congr_deriv (by ring)

theorem bsMode_deriv_x (Pe : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun x => bsMode Pe n x y)
      (-((n : ℝ) * π) * Real.sin (n * π * x) * Real.exp (bsLam Pe n * y)) x := by
  unfold bsMode
  exact (((hasDerivAt_id' x).const_mul ((n : ℝ) * π)).cos.mul_const
    (Real.exp (bsLam Pe n * y))).congr_deriv (by ring)

theorem bsMode_deriv_xx (Pe : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun x => -((n : ℝ) * π) * Real.sin (n * π * x) * Real.exp (bsLam Pe n * y))
      (-((n : ℝ) * π) ^ 2 * bsMode Pe n x y) x := by
  unfold bsMode
  exact ((((hasDerivAt_id' x).const_mul ((n : ℝ) * π)).sin.const_mul (-((n : ℝ) * π))).mul_const
    (Real.exp (bsLam Pe n * y))).congr_deriv (by ring)

/-- `|cos(nπx̃) e^{λₙỹ}| ≤ 1` for `ỹ ≥ 0`. -/
theorem bsMode_abs_le (Pe : ℝ) (n : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : |bsMode Pe n x y| ≤ 1 := by
  unfold bsMode
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.abs_cos_le_one (n * π * x)
  have hly : bsLam Pe n * y ≤ 0 := by nlinarith [bsLam_nonpos Pe n]
  have h2 : Real.exp (bsLam Pe n * y) ≤ 1 := by
    have h := Real.exp_le_exp.mpr hly
    rwa [Real.exp_zero] at h
  have h3 : 0 ≤ |Real.cos (n * π * x)| := abs_nonneg _
  have h4 : 0 < Real.exp (bsLam Pe n * y) := Real.exp_pos _
  nlinarith

/-- Eqs. (6.2.4) and (6.2.17): every partial sum `β_N = c₀ + Σ_{n=1}^{N} cₙ cos(nπx̃) e^{λₙỹ}` of the
series (6.2.17) solves Eq. (6.2.4), `Pe ∂β/∂ỹ − (∂²β/∂x̃² + ∂²β/∂ỹ²) = 0`; the four partial
derivatives are given by `HasDerivAt`. -/
theorem bs_partial_sum (Pe c0 : ℝ) (c : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => c0 + ∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x y)
        (∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n * bsMode Pe n x y)) y ∧
      HasDerivAt (fun y => ∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n * bsMode Pe n x y))
        (∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n ^ 2 * bsMode Pe n x y)) y ∧
      HasDerivAt (fun x => c0 + ∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x y)
        (∑ n ∈ Finset.Icc 1 N,
          c n * (-((n : ℝ) * π) * Real.sin (n * π * x) * Real.exp (bsLam Pe n * y))) x ∧
      HasDerivAt (fun x => ∑ n ∈ Finset.Icc 1 N,
          c n * (-((n : ℝ) * π) * Real.sin (n * π * x) * Real.exp (bsLam Pe n * y)))
        (∑ n ∈ Finset.Icc 1 N, c n * (-((n : ℝ) * π) ^ 2 * bsMode Pe n x y)) x ∧
      Pe * (∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n * bsMode Pe n x y))
        - (∑ n ∈ Finset.Icc 1 N, c n * (-((n : ℝ) * π) ^ 2 * bsMode Pe n x y)
          + ∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n ^ 2 * bsMode Pe n x y)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : HasDerivAt (fun y => ∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x y)
        (∑ n ∈ Finset.Icc 1 N, c n * (bsLam Pe n * bsMode Pe n x y)) y :=
      HasDerivAt.sum fun n _ => (bsMode_deriv_y Pe n x y).const_mul (c n)
    exact h.const_add c0
  · exact HasDerivAt.sum fun n _ => (bsMode_deriv_yy Pe n x y).const_mul (c n)
  · have h : HasDerivAt (fun x => ∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x y)
        (∑ n ∈ Finset.Icc 1 N,
          c n * (-((n : ℝ) * π) * Real.sin (n * π * x) * Real.exp (bsLam Pe n * y))) x :=
      HasDerivAt.sum fun n _ => (bsMode_deriv_x Pe n x y).const_mul (c n)
    exact h.const_add c0
  · exact HasDerivAt.sum fun n _ => (bsMode_deriv_xx Pe n x y).const_mul (c n)
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun n _ => ?_
    linear_combination (-(c n * bsMode Pe n x y)) * bsLam_root Pe n

/-- Eqs. (6.2.7)–(6.2.8): the partial sums satisfy `∂β/∂x̃ = 0` at `x̃ = 0` (symmetry) and at
`x̃ = 1` (adiabatic wall), because `sin 0 = sin nπ = 0`. -/
theorem bs_partial_sum_walls (Pe : ℝ) (c : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.Icc 1 N,
        c n * (-((n : ℝ) * π) * Real.sin (n * π * 0) * Real.exp (bsLam Pe n * y)) = 0 ∧
      ∑ n ∈ Finset.Icc 1 N,
        c n * (-((n : ℝ) * π) * Real.sin (n * π * 1) * Real.exp (bsLam Pe n * y)) = 0 := by
  constructor
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [mul_zero, Real.sin_zero]
    ring
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [mul_one, Real.sin_nat_mul_pi]
    ring

/-- Eq. (6.2.18): at `ỹ = 0` the partial sums reduce to the cosine sums `c₀ + Σ cₙ cos(nπx̃)`. -/
theorem bs_partial_sum_inlet (Pe c0 : ℝ) (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    c0 + ∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x 0
      = c0 + ∑ n ∈ Finset.Icc 1 N, c n * Real.cos (n * π * x) := by
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold bsMode
  rw [mul_zero, Real.exp_zero, mul_one]

/-- Eq. (6.2.9): for `ỹ ≥ 0` the partial sums stay within `Σ|cₙ|` of `c₀`. -/
theorem bs_partial_sum_bounded (Pe : ℝ) (c : ℕ → ℝ) (N : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |∑ n ∈ Finset.Icc 1 N, c n * bsMode Pe n x y| ≤ ∑ n ∈ Finset.Icc 1 N, |c n| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bsMode_abs_le Pe n x hy)

/-- Eq. (6.2.24): `Gₙ(x̃, ỹ; Pe) = (sin(nπx̃_in)/(nπ)) cos(nπx̃) exp[(Pe − √(Pe² + 4π²n²)) ỹ/2]`. -/
noncomputable def bsG (xin Pe : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sin (n * π * xin) / (n * π) * Real.cos (n * π * x) *
    Real.exp ((Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) * y / 2)

/-- Eqs. (6.2.21)–(6.2.24): with the coefficients `c₀ = T̃_o + x̃_in Ỹ_{F,o}` (6.2.21) and
`cₙ = 2Ỹ_{F,o} sin(nπx̃_in)/(nπ)` (6.2.22), each partial sum of (6.2.17) is
`T̃_o + x̃_in Ỹ_{F,o} + 2Ỹ_{F,o} Σ_{n=1}^{N} Gₙ`, the partial sums of Eq. (6.2.23). -/
theorem bs_partial_sum_G (Pe To YFo xin : ℝ) (N : ℕ) (x y : ℝ) :
    (To + xin * YFo) + ∑ n ∈ Finset.Icc 1 N,
        2 * YFo * Real.sin (n * π * xin) / (n * π) * bsMode Pe n x y
      = To + xin * YFo + 2 * YFo * ∑ n ∈ Finset.Icc 1 N, bsG xin Pe n x y := by
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold bsMode bsLam bsG
  have e : (Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * (n : ℝ) ^ 2)) / 2 * y
      = (Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * (n : ℝ) ^ 2)) * y / 2 := by ring
  rw [e]
  ring

/-- `|Gₙ(x̃, ỹ)| ≤ e^{Pe ỹ/2} (e^{−πỹ})ⁿ` for `ỹ ≥ 0`. -/
theorem bsG_abs_le (xin Pe x : ℝ) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    |bsG xin Pe n x y| ≤ Real.exp (Pe * y / 2) * Real.exp (-π * y) ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : bsG xin Pe 0 x y = 0 := by simp [bsG]
    rw [h0, abs_zero]
    positivity
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpi : 1 ≤ (n : ℝ) * π := by nlinarith [Real.pi_gt_three]
    have hnpi0 : 0 < (n : ℝ) * π := by linarith
    unfold bsG
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hnpi0, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.sin (n * π * xin)| / (n * π) ≤ 1 := by
      rw [div_le_one hnpi0]
      exact (Real.abs_sin_le_one _).trans hnpi
    have h2 := Real.abs_cos_le_one (n * π * x)
    have h3 : Real.exp ((Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) * y / 2)
        ≤ Real.exp (Pe * y / 2) * Real.exp (-π * y) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl := bsLam_le Pe n
      unfold bsLam at hl
      linarith [mul_le_mul_of_nonneg_right hl hy]
    have h4 : 0 ≤ |Real.sin (n * π * xin)| / (n * π) := by positivity
    have h5 : 0 ≤ |Real.cos (n * π * x)| := abs_nonneg _
    have h6 : 0 < Real.exp ((Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) * y / 2) :=
      Real.exp_pos _
    have h7 : |Real.sin (n * π * xin)| / (n * π) * |Real.cos (n * π * x)| ≤ 1 := by
      nlinarith
    have h8 : 0 ≤ |Real.sin (n * π * xin)| / (n * π) * |Real.cos (n * π * x)| := by positivity
    calc |Real.sin (n * π * xin)| / (n * π) * |Real.cos (n * π * x)|
          * Real.exp ((Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) * y / 2)
        ≤ 1 * Real.exp ((Pe - Real.sqrt (Pe ^ 2 + 4 * π ^ 2 * n ^ 2)) * y / 2) :=
          mul_le_mul_of_nonneg_right h7 h6.le
      _ ≤ Real.exp (Pe * y / 2) * Real.exp (-π * y) ^ n := by rw [one_mul]; exact h3

/-- Eq. (6.2.23): for `ỹ > 0` the series `Σ Gₙ(x̃, ỹ; Pe)` converges absolutely, being dominated
by the geometric series `e^{Pe ỹ/2} Σ (e^{−πỹ})ⁿ`. -/
theorem bsG_summable (xin Pe x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => bsG xin Pe n x y) := by
  have hr0 : 0 ≤ Real.exp (-π * y) := (Real.exp_pos _).le
  have hr1 : Real.exp (-π * y) < 1 := by
    have h : Real.exp (-π * y) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hgeo : Summable (fun n : ℕ => Real.exp (Pe * y / 2) * Real.exp (-π * y) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_norm_bounded _ hgeo fun n => ?_
  rw [Real.norm_eq_abs]
  exact bsG_abs_le xin Pe x hy.le n

/-! ### Section 6.3: the Stefan problem -/

/-- Eq. (6.3.1): continuity `d(ρu)/dx = 0` on `[0, ℓ]` makes the mass flux `ρu = f` uniform. -/
theorem stefan_flux_uniform {G : ℝ → ℝ} {l : ℝ} (hG : ∀ x ∈ Icc 0 l, HasDerivAt G 0 x) :
    ∀ x ∈ Icc 0 l, G x = G 0 := fun _ hx =>
  (eq_of_hasDerivAt_zero hx.1 fun s hs => hG s ⟨hs.1, hs.2.trans hx.2⟩).symm

/-- Eqs. (6.3.2)–(6.3.3): integrating `f dYᵢ/dx − d(ρD dYᵢ/dx)/dx = 0` once, the species flux
`f Yᵢ − ρD dYᵢ/dx` is a constant `fᵢ` (its value at `x = 0`). -/
theorem stefan_species_first_integral {Y dY d2Y : ℝ → ℝ} {f ρD l : ℝ}
    (hY : ∀ x ∈ Icc 0 l, HasDerivAt Y (dY x) x) (hdY : ∀ x ∈ Icc 0 l, HasDerivAt dY (d2Y x) x)
    (heq : ∀ x ∈ Icc 0 l, f * dY x - ρD * d2Y x = 0) :
    ∀ x ∈ Icc 0 l, f * Y x - ρD * dY x = f * Y 0 - ρD * dY 0 := by
  intro x hx
  have hg : ∀ s ∈ Icc 0 x, HasDerivAt (fun s => f * Y s - ρD * dY s) 0 s := by
    intro s hs
    have hs' : s ∈ Icc 0 l := ⟨hs.1, hs.2.trans hx.2⟩
    exact (((hY s hs').const_mul f).sub ((hdY s hs').const_mul ρD)).congr_deriv (heq s hs')
  exact (eq_of_hasDerivAt_zero (f := fun s => f * Y s - ρD * dY s) hx.1 hg).symm

/-- Eqs. (6.3.4)–(6.3.6): the noncondensable species has no net flux, `f₂ = 0` (6.3.4), so
`f Y₂ − ρD dY₂/dx = 0` (6.3.5); with `Y₁ + Y₂ = 1` this is `f Y₁ − ρD dY₁/dx = f` (6.3.6), and the
flux of species 1 is the total, `f₁ = f`. -/
theorem stefan_noncondensable {f ρD Y1 Y2 dY1 dY2 f1 : ℝ} (hsum : Y1 + Y2 = 1)
    (hdsum : dY1 + dY2 = 0) (h2 : f * Y2 - ρD * dY2 = 0) (h1 : f * Y1 - ρD * dY1 = f1) :
    f * Y1 - ρD * dY1 = f ∧ f1 = f := by
  have e : f * Y1 - ρD * dY1 = f := by linear_combination f * hsum - h2 - ρD * hdsum
  exact ⟨e, h1.symm.trans e⟩

/-- Eqs. (6.3.18)–(6.3.19): equilibrium of the phase change `M(liquid) ⇌ M(gas)` (6.3.18) gives
the Clausius–Clapeyron vapor pressure (1.2.28) with the boiling point `T_{b,n}` at `p_n` as
reference, `p_i(T) = p_n exp[(Q_v/R°)(1/T_{b,n} − 1/T)]` (6.3.19); it equals `p_n` at `T_{b,n}`
and obeys `dp_i/dT = p_i Q_v/(R° T²)`. (The equality of the chemical potentials of the two
phases is `phase_equilibrium`, Eq. (1.2.18).) -/
theorem vapor_pressure_boiling_ref (pn Qv R Tb T : ℝ) (hT : T ≠ 0) :
    pn * Real.exp (Qv / R * (1 / Tb - 1 / T)) = Equilibrium.vaporPressure pn Qv R Tb T ∧
      Equilibrium.vaporPressure pn Qv R Tb Tb = pn ∧
      HasDerivAt (Equilibrium.vaporPressure pn Qv R Tb)
        (Equilibrium.vaporPressure pn Qv R Tb T * Qv / (R * T ^ 2)) T := by
  refine ⟨?_, Equilibrium.vaporPressure_ref pn Qv R Tb,
    Equilibrium.hasDerivAt_vaporPressure pn Qv R Tb hT⟩
  unfold Equilibrium.vaporPressure
  congr 2
  ring

/-! ### Section 6.4: droplets -/

/-- Eqs. (6.4.1) and (6.4.17): continuity `d(r²ρu)/dr = 0` makes `m = 4πr²ρu` the same at every
radius. Here `F(r) = r²ρu`. -/
theorem spherical_mass_flow_constant {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ r ∈ Icc a b, HasDerivAt F 0 r) : 4 * π * F a = 4 * π * F b := by
  rw [eq_of_hasDerivAt_zero hab hF]

/-- Eqs. (6.4.9)–(6.4.10): with `m̃_v = m_v/(4π(λ/c_p)r_s) = ln(1 + B_{h,v})` (6.4.7), the
dimensional rate is `m_v = 4π(λ/c_p) r_s ln(1 + B_{h,v})` (6.4.9), and the surface mass flux is
`f_{v,s} = m_v/(4πr_s²) = ((λ/c_p)/r_s) ln(1 + B_{h,v})` (6.4.10), the form of Eq. (6.3.14) with
`ℓ = r_s`. Here `k = λ/c_p`. -/
theorem droplet_dimensional_rate {mv k rs B : ℝ} (hk : 0 < k) (hrs : 0 < rs)
    (h : mv / (4 * π * k * rs) = Real.log (1 + B)) :
    mv = 4 * π * k * rs * Real.log (1 + B) ∧
      mv / (4 * π * rs ^ 2) = k / rs * Real.log (1 + B) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hk0 : k ≠ 0 := hk.ne'
  have hrs0 : rs ≠ 0 := hrs.ne'
  have hden : 4 * π * k * rs ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hpi) hk0) hrs0
  have hm : mv = 4 * π * k * rs * Real.log (1 + B) := by
    rw [← h]
    field_simp_ring
  refine ⟨hm, ?_⟩
  rw [hm]
  field_simp_ring

/-- Eqs. (6.4.18)–(6.4.19): with `r = r_s r̃`, `4πr²ρu = m_c`, `dβ/dr = (dβ/dr̃)/r_s`, and
`m̃_c = m_c/(4π(λ/c_p)r_s)`, the flux of Eq. (6.4.18), `r²ρuβ − (λ/c_p) r² dβ/dr`, is `(λ/c_p) r_s`
times the flux `m̃_c β − r̃² dβ/dr̃` of Eq. (6.4.19). Here `k = λ/c_p`. -/
theorem droplet_flux_scaling {mc k rs rt B dB : ℝ} (hk : k ≠ 0) (hrs : rs ≠ 0) :
    mc / (4 * π) * B - k * (rs * rt) ^ 2 * (dB / rs) =
      k * rs * (mc / (4 * π * k * rs) * B - rt ^ 2 * dB) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp_ring

/-- Eqs. (6.4.19)–(6.4.20): if the flux `m̃_c β − r̃² dβ/dr̃` has zero derivative on `[1, R]`
(Eq. (6.4.19)), it equals its value `c₁` at `r̃ = 1`, which is the first integral (6.4.20),
`r̃² dβ/dr̃ = −c₁ + m̃_c β`. -/
theorem droplet_first_integral {β dβ : ℝ → ℝ} {m R : ℝ}
    (hΦ : ∀ r ∈ Icc 1 R, HasDerivAt (fun r => m * β r - r ^ 2 * dβ r) 0 r) :
    ∀ r ∈ Icc 1 R, r ^ 2 * dβ r = -(m * β 1 - 1 ^ 2 * dβ 1) + m * β r := by
  intro r hr
  have h : m * β 1 - 1 ^ 2 * dβ 1 = m * β r - r ^ 2 * dβ r :=
    eq_of_hasDerivAt_zero (f := fun r => m * β r - r ^ 2 * dβ r) hr.1
      fun s hs => hΦ s ⟨hs.1, hs.2.trans hr.2⟩
  linear_combination h

/-- Eq. (6.4.21): `β = c₁/m̃_c + c₂ e^{−m̃_c/r̃}` satisfies the first integral (6.4.20),
`r̃² dβ/dr̃ = −c₁ + m̃_c β` (`m̃_c ≠ 0`, `r̃ ≠ 0`). -/
theorem droplet_second_integral {m c1 c2 r : ℝ} (hm : m ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun r => c1 / m + c2 * Real.exp (-m / r))
        (c2 * (m / r ^ 2 * Real.exp (-m / r))) r ∧
      r ^ 2 * (c2 * (m / r ^ 2 * Real.exp (-m / r)))
        = -c1 + m * (c1 / m + c2 * Real.exp (-m / r)) := by
  refine ⟨((hasDerivAt_exp_neg_div m hr).const_mul c2).const_add (c1 / m), ?_⟩
  field_simp_ring

/-- Eqs. (6.4.22)–(6.4.23), the surface conditions: `m̃_c Ỹ_{O,s} − (dỸ_O/dr̃)₁ = 0` (no oxidizer
enters the liquid), `m̃_c Ỹ_{F,s} − (dỸ_F/dr̃)₁ = m̃_c` (the fuel flux is the gasification rate),
and `(dT̃/dr̃)₁ = m̃_c q̃_v` (the heat conducted gasifies the fuel). With `T̃(1) = T̃_s` they fix the
first-integral constants `c_{1,O} = m̃_c β_O(1) − β_O′(1) = m̃_c(T̃_s − q̃_v)` and
`c_{1,F} = m̃_c(T̃_s − q̃_v + 1)`. -/
theorem droplet_surface_constants {m YOs dYO YFs dYF dT Ts qv : ℝ}
    (hO : m * YOs - dYO = 0) (hF : m * YFs - dYF = m) (hT : dT = m * qv) :
    m * (Ts + YOs) - (dT + dYO) = m * (Ts - qv) ∧
      m * (Ts + YFs) - (dT + dYF) = m * (Ts - qv + 1) := by
  constructor
  · linear_combination hO - hT
  · linear_combination hF - hT

/-- Eq. (6.4.22), the far field: if `β = c₁/m̃_c + c₂ e^{−m̃_c/r̃}` tends to `β_∞` as `r̃ → ∞`, then
`c₂ = β_∞ − c₁/m̃_c`. With `β_{O,∞} = T̃_∞ + Ỹ_{O,∞}`, `β_{F,∞} = T̃_∞`, and the constants of
`droplet_surface_constants`, this gives the profiles (6.4.24)–(6.4.25). -/
theorem droplet_far_field {m c1 c2 binf : ℝ}
    (h : Tendsto (fun r => c1 / m + c2 * Real.exp (-m / r)) atTop (𝓝 binf)) :
    c2 = binf - c1 / m := by
  have h0 : Tendsto (fun r : ℝ => -m / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun r : ℝ => c1 / m + c2 * Real.exp (-m / r)) atTop
      (𝓝 (c1 / m + c2 * Real.exp 0)) :=
    (((Real.continuous_exp.tendsto 0).comp h0).const_mul c2).const_add (c1 / m)
  have e := tendsto_nhds_unique h h1
  rw [Real.exp_zero, mul_one] at e
  linarith

/-- Eq. (6.4.33): the boiling-point approximation `T_s = T_b`. Since the surface never actually
reaches boiling (`T_s < T_b`) and `B_{h,c} = (T̃_∞ − T̃_s + Ỹ_{O,∞})/q̃_v` decreases with `T̃_s`, the
approximation slightly underestimates the burning rate `m̃_c = ln(1 + B_{h,c})`. -/
theorem boiling_point_underestimates {Ts Tb Tinf YOinf qv : ℝ} (hqv : 0 < qv) (hTs : Ts < Tb)
    (hB : 0 < 1 + (Tinf - Tb + YOinf) / qv) :
    Real.log (1 + (Tinf - Tb + YOinf) / qv) < Real.log (1 + (Tinf - Ts + YOinf) / qv) := by
  apply Real.log_lt_log hB
  have h : (Tinf - Tb + YOinf) / qv < (Tinf - Ts + YOinf) / qv :=
    (div_lt_div_iff_of_pos_right hqv).mpr (by linarith)
  linarith

/-- Eq. (6.4.44): with `(λ/c_p)_g = (ρD)_g` (unity Lewis number), Eq. (6.4.41) gives
`K_c/D_g = 2 ln(1 + B_{h,c}) ρ_g/ρ_ℓ`, and for `1 ≤ B_{h,c} ≤ 10` the factor `2 ln(1 + B_{h,c})`
lies between `1` and `5`, so `K_c/D_g ∼ ρ_g/ρ_ℓ`. -/
theorem burning_constant_scaling {ρg Dg ρl B : ℝ} (hDg : 0 < Dg) (hρl : 0 < ρl) (hB1 : 1 ≤ B)
    (hB10 : B ≤ 10) :
    2 * (ρg * Dg) / ρl * Real.log (1 + B) / Dg = 2 * Real.log (1 + B) * (ρg / ρl) ∧
      1 < 2 * Real.log (1 + B) ∧ 2 * Real.log (1 + B) < 5 := by
  have hD0 : Dg ≠ 0 := hDg.ne'
  have hl0 : ρl ≠ 0 := hρl.ne'
  refine ⟨by field_simp_ring, ?_, ?_⟩
  · have h2 : Real.log 2 ≤ Real.log (1 + B) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  · have h11 : Real.log (1 + B) ≤ Real.log 11 := Real.log_le_log (by linarith) (by linarith)
    have hl : Real.log 11 < 5 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have e : Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      have h1 := Real.exp_one_gt_d9
      have h3 : 7.38 < Real.exp 1 * Real.exp 1 := by nlinarith
      have h4 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp (1 / 2)
      have h5 : 0 < Real.exp 1 * Real.exp 1 := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5.le
      rw [e]
      linarith
    linarith

/-- After Eq. (6.4.44): with `D_g = 10⁰` [cm²/s], `ρ_g/ρ_ℓ` between `10⁻³` and `10⁻²`, and the factor
`2 ln(1 + B_{h,c})` between `1` and `5`, `K_c` lies between `10⁻³` and `5 × 10⁻²` [cm²/s], the order
`10⁻³ ∼ 10⁻²` [cm²/s] of measured burning-rate constants. -/
theorem burning_constant_magnitude {r L : ℝ} (hr1 : 1 / 1000 ≤ r) (hr2 : r ≤ 1 / 100)
    (hL1 : 1 < L) (hL2 : L < 5) : 1 / 1000 < 1 * L * r ∧ 1 * L * r < 5 / 100 := by
  constructor <;> nlinarith

/-! ### Section 6.5: the counterflow flame -/

/-- Eq. (6.5.1), the strain rates `a_O = (U_O/L)(1 + U_F√ρ_F/(U_O√ρ_O))` and
`a_F = (U_F/L)(1 + U_O√ρ_O/(U_F√ρ_F))`: both sides carry the same
`√ρ a = (U_O√ρ_O + U_F√ρ_F)/L`, and for equal densities `a_O = (U_O + U_F)/L`, the simplest
estimate quoted before Eq. (6.5.1). -/
theorem counterflow_strain_rates {UO UF L ρO ρF : ℝ} (hUO : 0 < UO) (hUF : 0 < UF) (hL : 0 < L)
    (hρO : 0 < ρO) (hρF : 0 < ρF) :
    Real.sqrt ρO * (UO / L * (1 + UF * Real.sqrt ρF / (UO * Real.sqrt ρO)))
        = (UO * Real.sqrt ρO + UF * Real.sqrt ρF) / L ∧
      Real.sqrt ρF * (UF / L * (1 + UO * Real.sqrt ρO / (UF * Real.sqrt ρF)))
        = (UO * Real.sqrt ρO + UF * Real.sqrt ρF) / L ∧
      (ρO = ρF → UO / L * (1 + UF * Real.sqrt ρF / (UO * Real.sqrt ρO)) = (UO + UF) / L) := by
  have hsO0 : Real.sqrt ρO ≠ 0 := (Real.sqrt_pos.mpr hρO).ne'
  have hsF0 : Real.sqrt ρF ≠ 0 := (Real.sqrt_pos.mpr hρF).ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hUO0 : UO ≠ 0 := hUO.ne'
  have hUF0 : UF ≠ 0 := hUF.ne'
  refine ⟨by field_simp_ring, by field_simp_ring, fun h => ?_⟩
  rw [h]
  field_simp_ring

/-- Eq. (6.5.1): equal `√ρ a` on the two sides is the momentum balance `ρ_O a_O² = ρ_F a_F²`. -/
theorem counterflow_momentum_balance {ρO ρF aO aF : ℝ} (hρO : 0 ≤ ρO) (hρF : 0 ≤ ρF)
    (h : Real.sqrt ρO * aO = Real.sqrt ρF * aF) : ρO * aO ^ 2 = ρF * aF ^ 2 := by
  have h1 := Real.sq_sqrt hρO
  have h2 := Real.sq_sqrt hρF
  calc ρO * aO ^ 2 = (Real.sqrt ρO * aO) ^ 2 := by rw [mul_pow, h1]
    _ = (Real.sqrt ρF * aF) ^ 2 := by rw [h]
    _ = ρF * aF ^ 2 := by rw [mul_pow, h2]

/-- Eqs. (6.5.2)–(6.5.3): with `v = −ay` and `ỹ = y/ℓ`, `ℓ² = (λ/c_p)/(ρa)`, the derivatives scale
as `dβ/dy = B′/ℓ`, `d²β/dy² = B″/ℓ²` (`scaled_coordinate_deriv`), and Eq. (6.5.2),
`ρay dβ/dy + (λ/c_p) d²β/dy² = 0`, becomes `ρa(ỹ B′ + B″) = 0`, which is Eq. (6.5.3). Here
`k = λ/c_p` and `ρa > 0`. -/
theorem counterflow_scaling {ρa k ℓ yt dB d2B : ℝ} (hρa : 0 < ρa) (hℓ : ℓ ≠ 0)
    (hℓ2 : ℓ ^ 2 = k / ρa) :
    ρa * (ℓ * yt) * (dB / ℓ) + k * (d2B / ℓ ^ 2) = ρa * (yt * dB + d2B) := by
  have hρa0 : ρa ≠ 0 := hρa.ne'
  have hk : k = ρa * ℓ ^ 2 := by
    rw [hℓ2]
    field_simp_ring
  rw [hk]
  field_simp_ring

/-- `J(−ỹ) = −J(ỹ)`: the Gaussian integral from `0` is odd. -/
theorem cfJ_neg (y : ℝ) : cfJ (-y) = -cfJ y := by
  unfold cfJ
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y)
    (f := fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm (0 : ℝ) (-y), neg_neg]

/-- `J(ỹ) → −√(2π)/2` as `ỹ → −∞`. -/
theorem cfJ_tendsto_atBot : Tendsto cfJ atBot (𝓝 (-(Real.sqrt (2 * π) / 2))) := by
  have h : Tendsto (fun y => cfJ (-y)) atBot (𝓝 (Real.sqrt (2 * π) / 2)) :=
    cfJ_tendsto.comp tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun y => -cfJ (-y)) atBot (𝓝 (-(Real.sqrt (2 * π) / 2))) := h.neg
  refine h2.congr fun y => ?_
  show -cfJ (-y) = cfJ y
  rw [cfJ_neg, neg_neg]

/-- `I(ỹ)/I(∞) = 1/2 + J(ỹ)/√(2π) → 0` as `ỹ → −∞`. -/
theorem counterflow_ratio_tendsto_atBot :
    Tendsto (fun y => 1 / 2 + cfJ y / Real.sqrt (2 * π)) atBot (𝓝 0) := by
  have hs : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := (cfJ_tendsto_atBot.div_const (Real.sqrt (2 * π))).const_add (1 / 2)
  have e : 1 / 2 + -(Real.sqrt (2 * π) / 2) / Real.sqrt (2 * π) = (0 : ℝ) := by field_simp_ring
  rw [e] at h
  exact h

/-- Eqs. (6.5.4)–(6.5.6): `s(ỹ) = I(ỹ)/I(∞) = 1/2 + J(ỹ)/√(2π)` runs from `0` at `ỹ → −∞` to `1` at
`ỹ → ∞`, so a coupling function `β = c₁ + c₂ s` (the general solution of Eq. (6.5.3)) takes the
boundary values (6.5.4), `β_{−∞}` and `β_∞`, exactly when `c₁ = β_{−∞}` and
`c₂ = β_∞ − β_{−∞}`, which is (6.5.5)–(6.5.6). -/
theorem counterflow_boundary_values (c1 c2 bm bp : ℝ)
    (hm : Tendsto (fun y => c1 + c2 * (1 / 2 + cfJ y / Real.sqrt (2 * π))) atBot (𝓝 bm))
    (hp : Tendsto (fun y => c1 + c2 * (1 / 2 + cfJ y / Real.sqrt (2 * π))) atTop (𝓝 bp)) :
    c1 = bm ∧ c2 = bp - bm := by
  have h1 : Tendsto (fun y => c1 + c2 * (1 / 2 + cfJ y / Real.sqrt (2 * π))) atBot
      (𝓝 (c1 + c2 * 0)) :=
    (counterflow_ratio_tendsto_atBot.const_mul c2).const_add c1
  have h2 : Tendsto (fun y => c1 + c2 * (1 / 2 + cfJ y / Real.sqrt (2 * π))) atTop
      (𝓝 (c1 + c2 * 1)) :=
    (counterflow_ratio_tendsto.const_mul c2).const_add c1
  have e1 := tendsto_nhds_unique hm h1
  have e2 := tendsto_nhds_unique hp h2
  constructor <;> linarith

end LawCP.Nonpremixed
