import PetersTC.Basic

/-!
# Level-set (G-equation) kinematics (Peters, Sections 2.5–2.7, 2.11, 3.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The kinematics of a front described as a level set of a scalar `G`: the unit normal, the
G-equation and its invariance under relabeling, the displacement speed and the G-equation of
the thin reaction zones regime, its normalization with the Kolmogorov scales, the ratio of front
length to cross-section for a two-dimensional front, and the splitting of the diffusion term
into curvature and normal parts.

## Main results

* `normal`, `inner_normal`, `norm_normal` — the unit normal (2.54).
* `gEquation_iff` — kinematic balance (2.55)–(2.56) ⟺ G-equation (2.57).
* `neg_inner_normal` — normal displacement, Eqs. (2.58)–(2.60).
* `gEquation_comp_monotone`, `normal_smul_pos` — invariance of the G-equation under monotone
  relabeling `G ↦ f(G)`.
* `displacement_speed` — the displacement speed `s_d = (𝒟 + ω_T)/(ρ|∇T|)` of an iso-surface,
  Eqs. (2.105)–(2.108).
* `thin_reaction_zones_gEquation` — the G-equation of the thin reaction zones regime,
  `∂G/∂t + v·∇G = (s_n + s_r)|∇G| - Dκ|∇G|`, Eqs. (2.111)–(2.116).
* `kolmogorov_scaling` — the level-set equation `∂G/∂t + v·∇G = s|∇G| - Dκ|∇G|` normalized with the
  Kolmogorov scales, Eqs. (2.117)–(2.118).
* `sigma_eq_inv_abs_cos` — `σ = 1/|cos β|`, Eqs. (2.177)–(2.180).
* `inner_normal_smul_normal`, `diffusion_decomposition` — the splitting of the diffusion term into
  curvature and normal parts, Eq. (3.141).

## Implementation notes

All statements are pointwise at a point of the front `G(x, t) = G₀`: `g` stands for `∇G`,
`Gt` for `∂G/∂t`, and `v` for the flow velocity, all in a real inner product space `E`
(physically `ℝ³`).
-/

noncomputable section

namespace PetersTC

namespace LevelSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Unit normal pointing toward the unburned gas, `n = -∇G/|∇G|`, Eq. (2.54). -/
def normal (g : E) : E := (-‖g‖⁻¹) • g

theorem norm_normal (g : E) (hg : g ≠ 0) : ‖normal g‖ = 1 := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [normal, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]

/-- `∇G · n = -|∇G|`. -/
theorem inner_normal (g : E) (hg : g ≠ 0) : ⟪g, normal g⟫ = -‖g‖ := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [normal, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp_ring

/-- Eqs. (2.58)–(2.60): the displacement normal to the front, `dxₙ = -n·dx`, equals
`∇G·dx/|∇G| = dG/|∇G|`. -/
theorem neg_inner_normal (g dx : E) : -⟪normal g, dx⟫ = ⟪g, dx⟫ / ‖g‖ := by
  rw [normal, real_inner_smul_left]
  ring

/-- Eqs. (2.55)–(2.57). The front moves with the flow velocity plus a displacement speed
`s_d` along the normal (Eq. (2.55) with `s_d = s_L`). Differentiating `G(x_f(t), t) = G₀`
along the front gives `∂G/∂t + ∇G·(v + s_d n) = 0` (Eq. (2.56)), which is equivalent to the
G-equation `∂G/∂t + v·∇G = s_d |∇G|` (Eq. (2.57)). -/
theorem gEquation_iff (g v : E) (Gt sd : ℝ) (hg : g ≠ 0) :
    Gt + ⟪g, v + sd • normal g⟫ = 0 ↔ Gt + ⟪v, g⟫ = sd * ‖g‖ := by
  rw [inner_add_right, real_inner_smul_right, inner_normal g hg, real_inner_comm v g]
  constructor <;> intro h <;> linarith

/-- Relabeling invariance (Section 2.5): if `G` satisfies the G-equation and `F = f(G)` with
`f' > 0`, so that `∂F/∂t = f' ∂G/∂t` and `∇F = f' ∇G`, then `F` satisfies it too. -/
theorem gEquation_comp_monotone (g v : E) (Gt sL f' : ℝ) (hf : 0 < f')
    (hG : Gt + ⟪v, g⟫ = sL * ‖g‖) :
    f' * Gt + ⟪v, f' • g⟫ = sL * ‖f' • g‖ := by
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hf]
  linear_combination f' * hG

/-- Relabeling by an increasing function does not change the front normal. -/
theorem normal_smul_pos (g : E) {c : ℝ} (hc : 0 < c) : normal (c • g) = normal g := by
  rw [normal, normal, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  by_cases hg : g = 0
  · subst hg
    simp
  · have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    have hc' := hc.ne'
    field_simp_ring

/-- Eqs. (2.105)–(2.108). If a scalar `T` satisfies `ρ(∂T/∂t + v·∇T) = 𝒟 + ω_T` at a point of
the iso-surface `T = T₀` (Eq. (2.105), with `𝒟 = ∇·(ρD∇T)`), and the surface moves with
velocity `v + s_d n` (Eqs. (2.106)–(2.107)), then its displacement speed is
`s_d = (𝒟 + ω_T)/(ρ|∇T|)` (Eq. (2.108)). -/
theorem displacement_speed (g v : E) (ρ Tt diff ωT sd : ℝ) (hρ : 0 < ρ) (hg : g ≠ 0)
    (hT : ρ * (Tt + ⟪v, g⟫) = diff + ωT) (hkin : Tt + ⟪g, v + sd • normal g⟫ = 0) :
    sd = (diff + ωT) / (ρ * ‖g‖) := by
  have h1 := (gEquation_iff g v Tt sd hg).mp hkin
  have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hρg : ρ * ‖g‖ ≠ 0 := (mul_pos hρ hn).ne'
  rw [eq_div_iff hρg]
  linear_combination hT - ρ * h1

/-- Eqs. (2.111)–(2.116). Write the diffusion term at the surface as
`𝒟 = -ρD|∇T|κ + N` (Eq. (2.111), with curvature `κ = ∇·n` and `N = n·∇(ρD n·∇T)`), and set
`s_n = N/(ρ|∇T|)` (Eq. (2.113)) and `s_r = ω_T/(ρ|∇T|)` (Eq. (2.114)). Then any level-set
field `G` whose front `G = G₀` moves with the same velocity as `T = T₀` satisfies
`∂G/∂t + v·∇G = (s_n + s_r)|∇G| - Dκ|∇G|` (Eq. (2.116), with `s_{L,s} = s_n + s_r`,
Eq. (2.115)). -/
theorem thin_reaction_zones_gEquation (gT gG v : E) (ρ D κ N ωT Tt Gt sd : ℝ) (hρ : 0 < ρ)
    (hgT : gT ≠ 0) (hgG : gG ≠ 0)
    (hT : ρ * (Tt + ⟪v, gT⟫) = (-ρ * D * ‖gT‖ * κ + N) + ωT)
    (hkinT : Tt + ⟪gT, v + sd • normal gT⟫ = 0)
    (hkinG : Gt + ⟪gG, v + sd • normal gG⟫ = 0) :
    Gt + ⟪v, gG⟫ = (N / (ρ * ‖gT‖) + ωT / (ρ * ‖gT‖)) * ‖gG‖ - D * κ * ‖gG‖ := by
  have hsd := displacement_speed gT v ρ Tt _ ωT sd hρ hgT hT hkinT
  have hG := (gEquation_iff gG v Gt sd hgG).mp hkinG
  have hn : 0 < ‖gT‖ := norm_pos_iff.mpr hgT
  have hρ' := hρ.ne'
  have hn' := hn.ne'
  rw [hG, hsd]
  field_simp_ring

/-- Eqs. (2.117)–(2.118): normalizing with the Kolmogorov scales. With `t* = t/t_η`,
`x* = x/η`, `v* = v/v_η`, `κ* = ηκ` (so `∂G/∂t* = t_η ∂G/∂t` and `∇*G = η∇G`), and the
relations `η = v_η t_η`, `η²/t_η = ν`, the equation `∂G/∂t + v·∇G = s|∇G| - Dκ|∇G|` becomes
`∂G/∂t* + v*·∇*G = (s/v_η)|∇*G| - (D/ν)κ*|∇*G|`. -/
theorem kolmogorov_scaling (g v : E) (Gt s D κ ν η tη vη : ℝ) (hη : 0 < η) (htη : 0 < tη)
    (hvη : 0 < vη) (_hν : 0 < ν) (h1 : η = vη * tη) (h2 : η ^ 2 / tη = ν)
    (hG : Gt + ⟪v, g⟫ = s * ‖g‖ - D * κ * ‖g‖) :
    tη * Gt + ⟪vη⁻¹ • v, η • g⟫ = s / vη * ‖η • g‖ - D / ν * (η * κ) * ‖η • g‖ := by
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hvη' := hvη.ne'
  have htη' := htη.ne'
  have hη' := hη.ne'
  have e1 : vη⁻¹ * (η * ⟪v, g⟫) = tη * ⟪v, g⟫ := by
    rw [h1]
    field_simp_ring
  have e2 : s / vη * (η * ‖g‖) = tη * (s * ‖g‖) := by
    rw [h1]
    field_simp_ring
  have e3 : D / ν * (η * κ) * (η * ‖g‖) = tη * (D * κ * ‖g‖) := by
    rw [← h2]
    field_simp_ring
  linear_combination tη * hG + e1 - e2 + e3

/-- Eqs. (2.177)–(2.180): for a front `G - G₀ = x + F(y)` in two dimensions with
`∂F/∂y = tan β`, the gradient magnitude `σ = (1 + (∂F/∂y)²)^{1/2}` equals `1/|cos β|`,
the ratio `dS/dy` of front length to cross-section. -/
theorem sigma_eq_inv_abs_cos (β : ℝ) (hc : Real.cos β ≠ 0) :
    Real.sqrt (1 + Real.tan β ^ 2) = 1 / |Real.cos β| := by
  have hc2 : Real.cos β ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h1 : 1 + Real.tan β ^ 2 = (1 / |Real.cos β|) ^ 2 := by
    rw [div_pow, one_pow, sq_abs, Real.tan_eq_sin_div_cos, div_pow, eq_div_iff hc2, add_mul,
      div_mul_cancel₀ _ hc2, one_mul]
    linarith [Real.sin_sq_add_cos_sq β]
  have hnn : 0 ≤ 1 / |Real.cos β| := by positivity
  rw [h1, Real.sqrt_sq hnn]

/-- A nonzero vector equals its normal component times the unit normal: `(n·g) n = g`. -/
theorem inner_normal_smul_normal (g : E) (hg : g ≠ 0) : ⟪normal g, g⟫ • normal g = g := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [real_inner_comm, inner_normal g hg, normal, smul_smul, neg_mul_neg, mul_inv_cancel₀ hn,
    one_smul]

/-- Eq. (3.141) (Eq. (2.111) for the mixture fraction): with `g = ∇Z ≠ 0` and unit normal `n`,
the diffusive flux is `ρD∇Z = f n` with `f = ρD n·∇Z = -ρD|∇Z|`. Given the product rule
`∇·(f n) = f κ + N`, where `κ = ∇·n` and `N = n·∇(ρD n·∇Z)`, the diffusion term is
`∇·(ρD∇Z) = -ρD|∇Z|κ + N`. -/
theorem diffusion_decomposition (g : E) (hg : g ≠ 0) (ρD κ N divF : ℝ)
    (hprod : divF = ρD * ⟪normal g, g⟫ * κ + N) :
    (ρD * ⟪normal g, g⟫) • normal g = ρD • g ∧ divF = -ρD * ‖g‖ * κ + N := by
  constructor
  · rw [← smul_smul, inner_normal_smul_normal g hg]
  · rw [real_inner_comm, inner_normal g hg] at hprod
    linear_combination hprod

end LevelSet

end PetersTC
