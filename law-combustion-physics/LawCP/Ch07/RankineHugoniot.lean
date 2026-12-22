import LawCP.Basic

/-!
# Combustion waves in premixtures (Law, Section 7.1)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The Rankine–Hugoniot relations of Section 7.1, from the conservation laws across a steady
one-dimensional wave to the Chapman–Jouguet points.

## Main results

* `rayleigh_line`, `rayleigh_nondim`, `mach_downstream` — the Rayleigh line,
  Eqs. (7.1.4)–(7.1.6).
* `hugoniot_relation`, `hugoniot_nondim`, `hugoniot_curve` — the Hugoniot relation and curve,
  Eqs. (7.1.7)–(7.1.11).
* `rh_quadratic`, `rh_solutions`, `detonation_min_pressure`, `deflagration_volume_bounds` — the
  two solutions, Eqs. (7.1.12)–(7.1.13), for given `(γ, q̂_c, M_u)`, and the bounds of the
  detonation and deflagration branches.
* `hugoniot_slope`, `cj_slope_identity`, `cj_slope_iff` — the slopes, Eqs. (7.1.14)–(7.1.15),
  and the equivalence, Eqs. (7.1.16)–(7.1.18), between the slope comparison and `M_b² ≷ 1`.
* `cj_mach`, `cj_mach_bounds`, `cj_states`, `cj_sonic` — the Chapman–Jouguet Mach numbers and
  states, Eqs. (7.1.19)–(7.1.21), and the sonic condition `M_b = 1` at the CJ points.

## Notation

`p` and `v` denote `p̂ = p_b/p_u` and `v̂ = v_b/v_u`; `M2` denotes `M_u²`; `q` denotes
`q̂_c = (ρ_u/p_u) q_c`. Throughout, `g = (γ − 1)/(γ + 1)`.
-/

namespace LawCP.RankineHugoniot

/-! ### Rayleigh line -/

/-- Eq. (7.1.4): mass and momentum conservation give the Rayleigh line
`p_b − p_u = −f²(v_b − v_u)` with `v = 1/ρ`. -/
theorem rayleigh_line {ρu ρb uu ub pu pb f : ℝ} (hρu : ρu ≠ 0) (hρb : ρb ≠ 0)
    (hmu : ρu * uu = f) (hmb : ρb * ub = f)
    (hmom : ρu * uu ^ 2 + pu = ρb * ub ^ 2 + pb) :
    pb - pu = -f ^ 2 * (1 / ρb - 1 / ρu) := by
  have e1 : ρu * uu ^ 2 = f ^ 2 / ρu := by rw [← hmu]; field_simp_ring
  have e2 : ρb * ub ^ 2 = f ^ 2 / ρb := by rw [← hmb]; field_simp_ring
  linear_combination -hmom + e1 - e2

/-- Eq. (7.1.5): in nondimensional form, with `γM_u² = f²v_u/p_u`, `p̂ − 1 = −γM_u²(v̂ − 1)`. -/
theorem rayleigh_nondim {pu pb vu vb f γ M2 : ℝ} (hpu : pu ≠ 0) (hvu : vu ≠ 0)
    (hγM : γ * M2 = f ^ 2 * vu / pu) (h : pb - pu = -f ^ 2 * (vb - vu)) :
    pb / pu - 1 = -(γ * M2) * (vb / vu - 1) := by
  have e : pb / pu - 1 = (pb - pu) / pu := by field_simp_ring
  rw [e, h, hγM]
  field_simp_ring

/-- Eq. (7.1.5), solved for the Mach number: `M_u² = −(p̂ − 1)/(γ(v̂ − 1))`. -/
theorem rayleigh_mach {p v γ M2 : ℝ} (hγ : γ ≠ 0) (hv : v ≠ 1)
    (h : p - 1 = -(γ * M2) * (v - 1)) : M2 = -(p - 1) / (γ * (v - 1)) := by
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv
  rw [eq_div_iff (mul_ne_zero hγ hv1)]
  linear_combination h

/-- Eq. (7.1.6): `M_b² = M_u² v̂/p̂`, where `M² = u²ρ/(γp)` on either side and `ρ_u u_u = ρ_b u_b`. -/
theorem mach_downstream {ρu ρb uu ub pu pb γ : ℝ} (hρb : ρb ≠ 0) (hpu : pu ≠ 0)
    (hpb : pb ≠ 0) (hγ : γ ≠ 0) (hm : ρu * uu = ρb * ub) :
    ub ^ 2 * ρb / (γ * pb) = uu ^ 2 * ρu / (γ * pu) * (ρu / ρb) / (pb / pu) := by
  have hub : ub = ρu * uu / ρb := by rw [eq_div_iff hρb]; linear_combination -hm
  rw [hub]
  field_simp_ring

/-- Eq. (7.1.6) combined with (7.1.5): `M_b² = −(p̂ − 1)v̂/(γ(v̂ − 1)p̂)`. -/
theorem mach_downstream' {p v γ M2 : ℝ} (hγ : γ ≠ 0) (hv : v ≠ 1) (hp : p ≠ 0)
    (h : p - 1 = -(γ * M2) * (v - 1)) : M2 * v / p = -(p - 1) * v / (γ * (v - 1) * p) := by
  rw [rayleigh_mach hγ hv h]
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv
  field_simp_ring

/-! ### Hugoniot relation and curve -/

/-- Eqs. (7.1.7)–(7.1.8): with `u = fv` on both sides, energy conservation and the Rayleigh line
give the Hugoniot relation `h_b − h_u = (v_b + v_u)(p_b − p_u)/2`. -/
theorem hugoniot_relation {hu hb uu ub vu vb pu pb f : ℝ} (huu : uu = f * vu) (hub : ub = f * vb)
    (hen : hu + uu ^ 2 / 2 = hb + ub ^ 2 / 2) (hR : pb - pu = -f ^ 2 * (vb - vu)) :
    hb - hu = (vb + vu) * (pb - pu) / 2 := by
  subst huu hub
  linear_combination -hen - (vb + vu) / 2 * hR

/-- Eqs. (7.1.9)–(7.1.10) with (7.1.8), in nondimensional form: for an ideal gas with
`h_b − h_u = −q_c + (γ/(γ − 1))(p_b v_b − p_u v_u)`,
`−q̂ + (γ/(γ − 1))(p̂v̂ − 1) = (v̂ + 1)(p̂ − 1)/2`, with `q̂ = q_c/(p_u v_u)`. -/
theorem hugoniot_nondim {hu hb qc γ pu pb vu vb : ℝ} (hpu : pu ≠ 0) (hvu : vu ≠ 0)
    (hγ : γ - 1 ≠ 0)
    (h1 : hb - hu = -qc + γ / (γ - 1) * (pb * vb - pu * vu))
    (h2 : hb - hu = (vb + vu) * (pb - pu) / 2) :
    -(qc / (pu * vu)) + γ / (γ - 1) * (pb / pu * (vb / vu) - 1)
      = (vb / vu + 1) * (pb / pu - 1) / 2 := by
  have h : -qc + γ / (γ - 1) * (pb * vb - pu * vu) = (vb + vu) * (pb - pu) / 2 := h1.symm.trans h2
  calc -(qc / (pu * vu)) + γ / (γ - 1) * (pb / pu * (vb / vu) - 1)
      = (-qc + γ / (γ - 1) * (pb * vb - pu * vu)) / (pu * vu) := by field_simp_ring
    _ = (vb + vu) * (pb - pu) / 2 / (pu * vu) := by rw [h]
    _ = (vb / vu + 1) * (pb / pu - 1) / 2 := by
      linear_combination (1 / 2 * (-vb * vu⁻¹ - vu * vu⁻¹)) * mul_inv_cancel₀ hpu
        + (1 / 2 * (pb * pu⁻¹ - 1)) * mul_inv_cancel₀ hvu

/-- The Hugoniot curve, Eq. (7.1.11), in cleared form:
`((γ + 1)p̂ + (γ − 1))((γ + 1)v̂ − (γ − 1)) = 4γ + 2q̂(γ − 1)(γ + 1)`. -/
theorem hugoniot_curve_cleared {p v q γ : ℝ} (hγ1 : γ - 1 ≠ 0)
    (h : -q + γ / (γ - 1) * (p * v - 1) = (v + 1) * (p - 1) / 2) :
    ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1) := by
  have h2 : 2 * (γ - 1) * (-q + γ / (γ - 1) * (p * v - 1)) = 2 * (γ - 1) * ((v + 1) * (p - 1) / 2) := by
    rw [h]
  have e1 : 2 * (γ - 1) * (-q + γ / (γ - 1) * (p * v - 1)) = -2 * (γ - 1) * q + 2 * γ * (p * v - 1) := by
    field_simp_ring
  rw [e1] at h2
  linear_combination (γ + 1) * h2

/-- Eq. (7.1.11): the Hugoniot curve is the hyperbola
`(p̂ + g)(v̂ − g) = 4γ/(γ + 1)² + 2q̂g`, `g = (γ − 1)/(γ + 1)`. -/
theorem hugoniot_curve {p v q γ : ℝ} (hγ : γ + 1 ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (h : -q + γ / (γ - 1) * (p * v - 1) = (v + 1) * (p - 1) / 2) :
    (p + (γ - 1) / (γ + 1)) * (v - (γ - 1) / (γ + 1))
      = 4 * γ / (γ + 1) ^ 2 + 2 * q * ((γ - 1) / (γ + 1)) := by
  have hc := hugoniot_curve_cleared hγ1 h
  have e1 : (p + (γ - 1) / (γ + 1)) * (v - (γ - 1) / (γ + 1))
      = ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) / (γ + 1) ^ 2 := by field_simp_ring
  have e2 : 4 * γ / (γ + 1) ^ 2 + 2 * q * ((γ - 1) / (γ + 1))
      = (4 * γ + 2 * q * (γ - 1) * (γ + 1)) / (γ + 1) ^ 2 := by field_simp_ring
  rw [e1, e2, hc]

/-- The cleared Hugoniot curve follows from the hyperbola form (the converse of
`hugoniot_curve`). -/
theorem hugoniot_cleared_of_curve {p v q γ : ℝ} (hγ : γ + 1 ≠ 0)
    (h : (p + (γ - 1) / (γ + 1)) * (v - (γ - 1) / (γ + 1))
      = 4 * γ / (γ + 1) ^ 2 + 2 * q * ((γ - 1) / (γ + 1))) :
    ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1) := by
  have e1 : ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1))
      = (γ + 1) ^ 2 * ((p + (γ - 1) / (γ + 1)) * (v - (γ - 1) / (γ + 1))) := by field_simp_ring
  have e2 : 4 * γ + 2 * q * (γ - 1) * (γ + 1)
      = (γ + 1) ^ 2 * (4 * γ / (γ + 1) ^ 2 + 2 * q * ((γ - 1) / (γ + 1))) := by field_simp_ring
  rw [e1, e2, h]

/-- After Eq. (7.1.11): the hyperbola has asymptotes `p̂ = −g` and `v̂ = g`; with `q̂ = 0` it passes
through `(p̂, v̂) = (1, 1)`. -/
theorem hugoniot_through_origin {γ : ℝ} :
    ((γ + 1) * 1 + (γ - 1)) * ((γ + 1) * 1 - (γ - 1)) = 4 * γ + 2 * 0 * (γ - 1) * (γ + 1) := by
  ring

/-! ### The two solutions for given `(γ, q̂, M_u)` -/

/-- Eqs. (7.1.12)–(7.1.13), the quadratic: the Rayleigh line `p̂ − 1 = −γM_u²(v̂ − 1)` and the
cleared Hugoniot curve give `(γ + 1)γM_u²(v̂ − 1)² − 2γ(1 − M_u²)(v̂ − 1) + 2q̂(γ − 1) = 0`. -/
theorem rh_quadratic {p v q γ M2 : ℝ} (hγ : γ + 1 ≠ 0) (hR : p - 1 = -(γ * M2) * (v - 1))
    (hH : ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1)) :
    (γ + 1) * γ * M2 * (v - 1) ^ 2 - 2 * γ * (1 - M2) * (v - 1) + 2 * q * (γ - 1) = 0 := by
  have h : (γ + 1) * ((γ + 1) * γ * M2 * (v - 1) ^ 2 - 2 * γ * (1 - M2) * (v - 1) + 2 * q * (γ - 1))
      = 0 := by
    linear_combination -hH + (γ + 1) * (2 + (γ + 1) * (v - 1)) * hR
  exact (mul_eq_zero.mp h).resolve_left hγ

/-- The converse of `rh_quadratic`: a root of the quadratic on the Rayleigh line lies on the
Hugoniot curve. -/
theorem rh_on_hugoniot {p v q γ M2 : ℝ} (hR : p - 1 = -(γ * M2) * (v - 1))
    (hQ : (γ + 1) * γ * M2 * (v - 1) ^ 2 - 2 * γ * (1 - M2) * (v - 1) + 2 * q * (γ - 1) = 0) :
    ((γ + 1) * p + (γ - 1)) * ((γ + 1) * v - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1) := by
  linear_combination -(γ + 1) * hQ + (γ + 1) * (2 + (γ + 1) * (v - 1)) * hR

/-- Eqs. (7.1.12)–(7.1.13): with `s² = 1 − 2(γ² − 1)M_u²q̂/(γ(1 − M_u²)²)` (stated in cleared form;
`s` and `−s` give the two solutions),
`v̂ − 1 = (1 − M_u²)(1 + s)/((γ + 1)M_u²)` solves the quadratic, and then
`p̂ − 1 = −γ(1 − M_u²)(1 + s)/(γ + 1)`. -/
theorem rh_solutions {q γ M2 s : ℝ} (hγ : γ + 1 ≠ 0) (hM : M2 ≠ 0)
    (hs : γ * (1 - M2) ^ 2 * s ^ 2 = γ * (1 - M2) ^ 2 - 2 * (γ ^ 2 - 1) * M2 * q) :
    (γ + 1) * γ * M2 * ((1 - M2) * (1 + s) / ((γ + 1) * M2)) ^ 2
        - 2 * γ * (1 - M2) * ((1 - M2) * (1 + s) / ((γ + 1) * M2)) + 2 * q * (γ - 1) = 0 ∧
      -(γ * M2) * ((1 - M2) * (1 + s) / ((γ + 1) * M2)) = -(γ * (1 - M2) * (1 + s) / (γ + 1)) := by
  constructor
  · have key : (γ + 1) * M2 * ((γ + 1) * γ * M2 * ((1 - M2) * (1 + s) / ((γ + 1) * M2)) ^ 2
          - 2 * γ * (1 - M2) * ((1 - M2) * (1 + s) / ((γ + 1) * M2)) + 2 * q * (γ - 1))
        = γ * (1 - M2) ^ 2 * (s ^ 2 - 1) + 2 * q * (γ - 1) * (γ + 1) * M2 := by
      field_simp_ring
    have h0 : γ * (1 - M2) ^ 2 * (s ^ 2 - 1) + 2 * q * (γ - 1) * (γ + 1) * M2 = 0 := by
      linear_combination hs
    rw [h0] at key
    exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero hγ hM)
  · field_simp_ring

/-- Bounds after Eq. (7.1.13), detonation branch: on the Hugoniot curve, `v̂ = 1` gives
`p̂ = 1 + (γ − 1)q̂`, the smallest pressure jump of a detonation. -/
theorem detonation_min_pressure {p q γ : ℝ} (hγ : γ + 1 ≠ 0)
    (hH : ((γ + 1) * p + (γ - 1)) * ((γ + 1) * 1 - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1)) :
    p = 1 + (γ - 1) * q := by
  have h : 2 * ((γ + 1) * (p - (1 + (γ - 1) * q))) = 0 := by linear_combination hH
  have h2 := (mul_eq_zero.mp h).resolve_left two_ne_zero
  have h3 := (mul_eq_zero.mp h2).resolve_left hγ
  linarith

/-- Bounds after Eq. (7.1.13), deflagration branch: `p̂ = 1` gives `v̂ = 1 + q̂(γ − 1)/γ` and `p̂ = 0`
gives `v̂ = 2q̂ + (γ + 1)/(γ − 1)`. -/
theorem deflagration_volume_bounds {v1 v0 q γ : ℝ} (hγ0 : γ ≠ 0) (hγ : γ + 1 ≠ 0)
    (hγ1 : γ - 1 ≠ 0)
    (h1 : ((γ + 1) * 1 + (γ - 1)) * ((γ + 1) * v1 - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1))
    (h0 : ((γ + 1) * 0 + (γ - 1)) * ((γ + 1) * v0 - (γ - 1)) = 4 * γ + 2 * q * (γ - 1) * (γ + 1)) :
    v1 = 1 + q * (γ - 1) / γ ∧ v0 = 2 * q + (γ + 1) / (γ - 1) := by
  constructor
  · have h : 2 * γ * ((γ + 1) * (v1 - (1 + q * (γ - 1) / γ))) = 0 := by
      have e : 2 * γ * ((γ + 1) * (v1 - (1 + q * (γ - 1) / γ)))
          = 2 * γ * ((γ + 1) * v1) - 2 * γ * (γ + 1) - 2 * q * (γ - 1) * (γ + 1) := by
        field_simp_ring
      rw [e]
      linear_combination h1
    have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hγ0)
    have h3 := (mul_eq_zero.mp h2).resolve_left hγ
    linarith
  · have h : (γ - 1) * ((γ + 1) * (v0 - (2 * q + (γ + 1) / (γ - 1)))) = 0 := by
      have e : (γ - 1) * ((γ + 1) * (v0 - (2 * q + (γ + 1) / (γ - 1))))
          = (γ - 1) * ((γ + 1) * v0) - 2 * q * (γ - 1) * (γ + 1) - (γ + 1) ^ 2 := by
        field_simp_ring
      rw [e]
      linear_combination h0
    have h2 := (mul_eq_zero.mp h).resolve_left hγ1
    have h3 := (mul_eq_zero.mp h2).resolve_left hγ
    linarith

/-! ### Slopes and the Chapman–Jouguet condition -/

/-- Eq. (7.1.15): on the Hugoniot hyperbola `p̂(v̂) = K/(v̂ − g) − g`, the slope is
`dp̂/dv̂ = −K/(v̂ − g)² = −(p̂ + g)/(v̂ − g)`. -/
theorem hugoniot_slope {K g v : ℝ} (hv : v - g ≠ 0) :
    HasDerivAt (fun v => K / (v - g) - g) (-K / (v - g) ^ 2) v ∧
      -K / (v - g) ^ 2 = -((K / (v - g) - g) + g) / (v - g) := by
  constructor
  · have h := ((hasDerivAt_const v K).div ((hasDerivAt_id' v).sub_const g) hv).sub_const g
    refine h.congr_deriv ?_
    field_simp_ring
  · field_simp_ring

/-- Eq. (7.1.15), the book's form: `−(p̂ + g)/(v̂ − g) = −[(γ + 1)/(γ − 1)p̂ + 1]/[(γ + 1)/(γ − 1)v̂ − 1]`. -/
theorem hugoniot_slope_book {p v γ : ℝ} (hγ : γ + 1 ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (hv : v - (γ - 1) / (γ + 1) ≠ 0) :
    -(p + (γ - 1) / (γ + 1)) / (v - (γ - 1) / (γ + 1))
      = -((γ + 1) / (γ - 1) * p + 1) / ((γ + 1) / (γ - 1) * v - 1) := by
  have hw : (γ + 1) * v - (γ - 1) ≠ 0 := by
    intro h0
    apply hv
    have e2 : v - (γ - 1) / (γ + 1) = ((γ + 1) * v - (γ - 1)) / (γ + 1) := by field_simp_ring
    rw [e2, h0, zero_div]
  have e3 : v - (γ - 1) / (γ + 1) = ((γ + 1) * v - (γ - 1)) / (γ + 1) := by field_simp_ring
  have e4 : (γ + 1) / (γ - 1) * v - 1 = ((γ + 1) * v - (γ - 1)) / (γ - 1) := by field_simp_ring
  have e5 : p + (γ - 1) / (γ + 1) = ((γ + 1) * p + (γ - 1)) / (γ + 1) := by field_simp_ring
  have e6 : (γ + 1) / (γ - 1) * p + 1 = ((γ + 1) * p + (γ - 1)) / (γ - 1) := by field_simp_ring
  rw [e3, e4, e5, e6]
  field_simp_ring

/-- Eqs. (7.1.14), (7.1.16)–(7.1.18): the Hugoniot slope minus the Rayleigh slope equals
`2γp̂/((γ + 1)(v̂ − g))` times `M_b² − 1`, where `M_b² = (p̂ − 1)v̂/(γ(1 − v̂)p̂)` by Eq. (7.1.6). -/
theorem cj_slope_identity {p v γ : ℝ} (hγ0 : γ ≠ 0) (hγ : γ + 1 ≠ 0) (hp : p ≠ 0) (hv1 : v ≠ 1)
    (hvg : v - (γ - 1) / (γ + 1) ≠ 0) :
    -(p + (γ - 1) / (γ + 1)) / (v - (γ - 1) / (γ + 1)) - (p - 1) / (v - 1)
      = 2 * γ * p / ((γ + 1) * (v - (γ - 1) / (γ + 1))) *
        ((p - 1) * v / (γ * (1 - v) * p) - 1) := by
  have h1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have h2 : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have hw : (γ + 1) * v - (γ - 1) ≠ 0 := by
    intro h0
    apply hvg
    have e2 : v - (γ - 1) / (γ + 1) = ((γ + 1) * v - (γ - 1)) / (γ + 1) := by field_simp_ring
    rw [e2, h0, zero_div]
  have e3 : v - (γ - 1) / (γ + 1) = ((γ + 1) * v - (γ - 1)) / (γ + 1) := by field_simp_ring
  have e5 : p + (γ - 1) / (γ + 1) = ((γ + 1) * p + (γ - 1)) / (γ + 1) := by field_simp_ring
  rw [e3, e5]
  field_simp_ring

/-- Eqs. (7.1.16)–(7.1.18): for `p̂ > 0` and `v̂ > g`, the Hugoniot curve is steeper than the
Rayleigh line exactly when `M_b² > 1`. -/
theorem cj_slope_iff {p v γ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hv1 : v ≠ 1)
    (hvg : (γ - 1) / (γ + 1) < v) :
    (p - 1) / (v - 1) < -(p + (γ - 1) / (γ + 1)) / (v - (γ - 1) / (γ + 1)) ↔
      1 < (p - 1) * v / (γ * (1 - v) * p) := by
  have hγ1 : γ + 1 ≠ 0 := by positivity
  have hvg' : v - (γ - 1) / (γ + 1) ≠ 0 := (sub_pos.mpr hvg).ne'
  have hk : 0 < 2 * γ * p / ((γ + 1) * (v - (γ - 1) / (γ + 1))) := by
    have : 0 < v - (γ - 1) / (γ + 1) := sub_pos.mpr hvg
    positivity
  have key := cj_slope_identity hγ.ne' hγ1 hp.ne' hv1 hvg'
  constructor
  · intro h
    have h0 : 0 < -(p + (γ - 1) / (γ + 1)) / (v - (γ - 1) / (γ + 1)) - (p - 1) / (v - 1) := by
      linarith
    rw [key] at h0
    have := right_pos_of_mul_pos hk h0
    linarith
  · intro h
    have h0 : 0 < 2 * γ * p / ((γ + 1) * (v - (γ - 1) / (γ + 1))) *
        ((p - 1) * v / (γ * (1 - v) * p) - 1) := mul_pos hk (by linarith)
    rw [← key] at h0
    linarith

/-- Eq. (7.1.19): with `B = (γ² − 1)q̂/γ` and `s² = 1 + 2γ/((γ² − 1)q̂)`, `y = 1 + B(1 + s)` makes the
radicand of (7.1.12) vanish, `γ(1 − y)² = 2(γ² − 1)q̂ y`; `s = ±√(1 + 2γ/((γ² − 1)q̂))` give the upper
and lower Chapman–Jouguet Mach numbers `(M_{u,CJ})±² = y`. -/
theorem cj_mach {γ q s y : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hs : s ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q)) (hy : y = 1 + (γ ^ 2 - 1) * q / γ * (1 + s)) :
    γ * (1 - y) ^ 2 = 2 * (γ ^ 2 - 1) * q * y := by
  have hγ0 : γ ≠ 0 := by positivity
  have hg2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hgq : (γ ^ 2 - 1) * q ≠ 0 := (mul_pos hg2 hq).ne'
  have hs' : (γ ^ 2 - 1) * q * (s ^ 2 - 1) = 2 * γ := by rw [hs]; field_simp_ring
  have key : γ * (γ * (1 - y) ^ 2 - 2 * (γ ^ 2 - 1) * q * y)
      = (γ ^ 2 - 1) * q * ((γ ^ 2 - 1) * q * (s ^ 2 - 1) - 2 * γ) := by
    rw [hy]
    field_simp_ring
  rw [hs', sub_self, mul_zero] at key
  have := (mul_eq_zero.mp key).resolve_left hγ0
  linarith

/-- Eq. (7.1.19): `(M_{u,CJ})₊² > 1` and `0 < (M_{u,CJ})₋² < 1`; the two are reciprocal. -/
theorem cj_mach_bounds {γ q t : ℝ} (hγ : 1 < γ) (hq : 0 < q) (ht0 : 0 ≤ t)
    (ht : t ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q)) :
    1 < 1 + (γ ^ 2 - 1) * q / γ * (1 + t) ∧ 1 + (γ ^ 2 - 1) * q / γ * (1 - t) < 1 ∧
      (1 + (γ ^ 2 - 1) * q / γ * (1 + t)) * (1 + (γ ^ 2 - 1) * q / γ * (1 - t)) = 1 ∧
      0 < 1 + (γ ^ 2 - 1) * q / γ * (1 - t) := by
  have hγ0 : 0 < γ := by linarith
  have hg2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hB : 0 < (γ ^ 2 - 1) * q / γ := by positivity
  have hpos : 0 < 2 * γ / ((γ ^ 2 - 1) * q) := by positivity
  have ht1 : 1 < t := by nlinarith
  have hprod : (1 + (γ ^ 2 - 1) * q / γ * (1 + t)) * (1 + (γ ^ 2 - 1) * q / γ * (1 - t)) = 1 := by
    have hgq : (γ ^ 2 - 1) * q ≠ 0 := (mul_pos hg2 hq).ne'
    have hs' : (γ ^ 2 - 1) * q * (t ^ 2 - 1) = 2 * γ := by rw [ht]; field_simp_ring
    have key : γ ^ 2 * ((1 + (γ ^ 2 - 1) * q / γ * (1 + t)) * (1 + (γ ^ 2 - 1) * q / γ * (1 - t)) - 1)
        = -((γ ^ 2 - 1) * q * ((γ ^ 2 - 1) * q * (t ^ 2 - 1) - 2 * γ)) := by
      field_simp_ring
    rw [hs', sub_self, mul_zero, neg_zero] at key
    have := (mul_eq_zero.mp key).resolve_left (by positivity)
    linarith
  have hup : 1 < 1 + (γ ^ 2 - 1) * q / γ * (1 + t) := by
    have := mul_pos hB (show (0 : ℝ) < 1 + t by linarith)
    linarith
  have hdown : 1 + (γ ^ 2 - 1) * q / γ * (1 - t) < 1 := by
    have := mul_neg_of_pos_of_neg hB (show 1 - t < 0 by linarith)
    linarith
  refine ⟨hup, hdown, hprod, ?_⟩
  by_contra hneg
  push_neg at hneg
  nlinarith

/-- Eqs. (7.1.20)–(7.1.21): at the CJ points (radicand of (7.1.12) zero), `v̂ − 1 = (1 − y)/((γ + 1)y)`
equals `q̂(γ − 1)/γ · (1 − s)`, and `p̂ − 1 = −γy(v̂ − 1)` equals `q̂(γ − 1)(1 + s)`; `s = ±√(…)` give the
upper and lower states with the signs `∓` and `±` of the book. -/
theorem cj_states {γ q s y : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hs : s ^ 2 = 1 + 2 * γ / ((γ ^ 2 - 1) * q)) (hy : y = 1 + (γ ^ 2 - 1) * q / γ * (1 + s))
    (hy0 : y ≠ 0) :
    (1 - y) / ((γ + 1) * y) = q * (γ - 1) / γ * (1 - s) ∧
      -(γ * y) * ((1 - y) / ((γ + 1) * y)) = q * (γ - 1) * (1 + s) := by
  have hγ0 : γ ≠ 0 := by positivity
  have hγ1 : γ + 1 ≠ 0 := by positivity
  have hg2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hgq : (γ ^ 2 - 1) * q ≠ 0 := (mul_pos hg2 hq).ne'
  have hs' : (γ ^ 2 - 1) * q * (s ^ 2 - 1) = 2 * γ := by rw [hs]; field_simp_ring
  have h1 : (1 - y) / ((γ + 1) * y) = q * (γ - 1) / γ * (1 - s) := by
    rw [div_eq_iff (mul_ne_zero hγ1 hy0)]
    have key : γ ^ 2 * ((1 - y) - q * (γ - 1) / γ * (1 - s) * ((γ + 1) * y))
        = (γ ^ 2 - 1) * q * ((γ ^ 2 - 1) * q * (s ^ 2 - 1) - 2 * γ) := by
      rw [hy]
      field_simp_ring
    rw [hs', sub_self, mul_zero] at key
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hγ0)
    linarith
  refine ⟨h1, ?_⟩
  rw [h1]
  have key2 : γ * (-(γ * y) * (q * (γ - 1) / γ * (1 - s)) - q * (γ - 1) * (1 + s))
      = (γ - 1) * q * ((γ ^ 2 - 1) * q * (s ^ 2 - 1) - 2 * γ) := by
    rw [hy]
    field_simp_ring
  rw [hs', sub_self, mul_zero] at key2
  have := (mul_eq_zero.mp key2).resolve_left hγ0
  linarith

/-- After Eq. (7.1.21): substituting the CJ states into Eq. (7.1.6) gives the sonic condition
`M_b² = y(1 + X)/(1 + P) = 1` whenever `X = (1 − y)/((γ + 1)y)` and `P = −γyX`. -/
theorem cj_sonic {γ y X P : ℝ} (hγ : γ + 1 ≠ 0) (hy : y ≠ 0) (h1P : 1 + P ≠ 0)
    (hX : X = (1 - y) / ((γ + 1) * y)) (hP : P = -(γ * y) * X) :
    y * (1 + X) / (1 + P) = 1 := by
  rw [div_eq_one_iff_eq h1P, hP, hX]
  field_simp_ring

end LawCP.RankineHugoniot
