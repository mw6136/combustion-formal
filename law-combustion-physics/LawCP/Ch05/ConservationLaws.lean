import LawCP.Ch05.Conservation

/-!
# The conservation laws and their forms (Law, Sections 5.1–5.6)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The control-volume derivation of Section 5.1 is formalized in one space dimension: a control
volume is an interval `[a, b]`, its surface the two end points, the divergence theorem the
fundamental theorem of calculus (`flux_divergence_1d`), and "the control volume is arbitrary" the
statement that a continuous function with zero integral over every interval vanishes
(`localization`, `balance_with_flux`). The interface conditions, Eqs. (5.1.27)–(5.1.30), are the
limit of a shrinking control volume (`interface_jump`). The remaining forms of Sections 5.1–5.6
are stated pointwise, with partial derivatives as numbers obeying the product rule, or for linear
operators on a space of fields, as in `LawCP.Ch05.Conservation`.

## Main results

* `diffusion_velocity_sum` — the diffusion velocities satisfy `Σ ρᵢVᵢ = 0`, Eqs. (5.1.1)–(5.1.3).
* `flux_divergence_1d`, `localization`, `balance_with_flux` — the control-volume derivation: the
  divergence theorem, Eqs. (5.1.4)–(5.1.5), the arbitrary control volume, Eqs. (5.1.6)–(5.1.7),
  and the pointwise species, momentum, and energy equations, Eqs. (5.1.8)–(5.1.10),
  (5.1.14)–(5.1.16), and (5.1.18)–(5.1.24).
* `internal_energy_equation` — the kinetic-energy and internal-energy equations,
  Eqs. (5.1.24)–(5.1.26).
* `interface_jump` — the normal fluxes of mass, species, momentum, and energy are continuous
  across an interface, Eqs. (5.1.27)–(5.1.30).
* `stefan_maxwell_sum` — the right-hand sides of the Stefan–Maxwell equations sum to zero,
  Eq. (5.2.5).
* `stressTensor`, `stressTensor_symm`, `stressTensor_trace` — the stress tensor, its symmetry,
  and its mean normal stress `p − κ∇·v`, Eq. (5.2.6).
* `low_mach_orders` — the low-Mach-number expansion, order by order: `dp̂₀/dx = 0` and, with the
  dynamic pressure written `M²p̂₁′`, `γρ̂û dû/dx = −dp̂₁′/dx`, Eqs. (5.2.18)–(5.2.23).
* `sensible_enthalpy_form` — the sensible-enthalpy equation `A(hˢ) + Div(G) = dp/dt − Σhᵢ°wᵢ`,
  Eq. (5.3.5).
* `scaled_energy_source` — the reaction term of the scaled energy equation is `−w̃ₙ`, where `w̃ₙ`
  is the common source of the scaled species, Eqs. (5.4.11)–(5.4.13) and (5.4.19).
* `element_mixture_fraction` — the element-based mixture fraction of Eq. (5.4.54) is oriented
  opposite to Eq. (5.4.39): it is one minus the mixture fraction of Eq. (5.4.39) built from `Z_k`
  (see the corrigendum in the README).
* `sheet_jump_unscaled` — the reaction-sheet jump relations in unscaled form,
  Eqs. (5.5.8)–(5.5.12).
* `nondimensional_form` — the nondimensional form of the conservation equations,
  Eqs. (5.6.1)–(5.6.2) and (5.6.5)–(5.6.7).
-/

open Real Filter Topology Set

noncomputable section

namespace LawCP
namespace ConservationLaws

/-! ### Section 5.1: control-volume derivation -/

/-- Eqs. (5.1.1)–(5.1.3): with the mass-weighted velocity `ρv = Σ ρᵢvᵢ` (5.1.1), `ρ = Σ ρᵢ`, and the
diffusion velocities `Vᵢ = vᵢ − v` (5.1.2), `Σ ρᵢVᵢ = 0` (5.1.3). -/
theorem diffusion_velocity_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset ι)
    (ρi : ι → ℝ) (vi : ι → E) (ρ : ℝ) (v : E) (hρ : ρ = ∑ i ∈ S, ρi i)
    (h1 : ρ • v = ∑ i ∈ S, ρi i • vi i) : ∑ i ∈ S, ρi i • (vi i - v) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [← h1, ← Finset.sum_smul, ← hρ, sub_self]

/-- Eqs. (5.1.4)–(5.1.5) in one dimension: for the control volume `[a, b]`, whose surface is the
two end points with outward normals `∓1`, the net outflow `ψv|_b − ψv|_a` is the volume integral
of `∂(ψv)/∂x` (the divergence theorem). The same step turns the surface terms of (5.1.9), (5.1.15),
and (5.1.19)–(5.1.21) into volume integrals. -/
theorem flux_divergence_1d {F F' : ℝ → ℝ} {a b : ℝ} (hF : ∀ x ∈ uIcc a b, HasDerivAt F (F' x) x)
    (hint : IntervalIntegrable F' MeasureTheory.volume a b) :
    F b - F a = ∫ x in a..b, F' x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint).symm

/-- Eqs. (5.1.6)–(5.1.7): the control volume is arbitrary. If a continuous `f` integrates to zero
over every interval, `f = 0`; applied to `f = ∂ρ/∂t + ∂(ρv)/∂x` this turns the integral balance
(5.1.6) into the continuity equation (5.1.7), (5.2.1). -/
theorem localization {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ a b, ∫ x in a..b, f x = 0)
    (x : ℝ) : f x = 0 := by
  have hd : HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, f y) (f x) x :=
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hz : (fun u => ∫ y in (0 : ℝ)..u, f y) = fun _ => 0 := funext fun u => h 0 u
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const x 0)

/-- Two continuous densities with equal integrals over every interval are equal. -/
theorem balance_localized {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b, ∫ x in a..b, f x = ∫ x in a..b, g x) (x : ℝ) : f x = g x := by
  have h0 := localization (hf.sub hg) (fun a b => by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      h a b, sub_self]) x
  exact sub_eq_zero.mp h0

/-- Eqs. (5.1.8)–(5.1.10), (5.1.14)–(5.1.16), and (5.1.18)–(5.1.24): if for every control volume
`[a, b]` the rate of change `∫A` equals a volume source `∫B` minus the net outflow `F(b) − F(a)`
through the surface, with `A`, `B`, `F′` continuous, then `A = B − ∂F/∂x` pointwise. For species,
`A = ∂ρᵢ/∂t + ∂(ρᵢv)/∂x` (5.1.8), `B = wᵢ`, `F = ρᵢVᵢ` (5.1.9), giving (5.1.10), (5.2.2); for
momentum, `A = ∂(ρv)/∂t + ∂(ρvv)/∂x` (5.1.14), `B = Σρᵢfᵢ`, `F = P` (5.1.15), giving (5.1.16); for
energy, `A = ∂ρ(e + v²/2)/∂t + ∂ρv(e + v²/2)/∂x` (5.1.18), `B = Σ(v + Vᵢ)ρᵢfᵢ` (5.1.22), and
`F = q + vP` (5.1.19)–(5.1.21), so that `δE/δt = Q + W_S + W_V` (5.1.23) gives (5.1.24). -/
theorem balance_with_flux {A B F F' : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (h : ∀ a b, ∫ x in a..b, A x = (∫ x in a..b, B x) - (F b - F a)) (x : ℝ) :
    A x = B x - F' x := by
  refine balance_localized hA (hB.sub hF') (fun a b => ?_) x
  rw [h a b, intervalIntegral.integral_sub (hB.intervalIntegrable _ _)
    (hF'.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
      (hF'.intervalIntegrable _ _)]

/-- Eqs. (5.1.11)–(5.1.13), (5.2.2), and (5.3.4): with `ρᵢ = ρYᵢ`, the species equation (5.1.10) is
`∂(ρYᵢ)/∂t + ∂[ρ(v + Vᵢ)Yᵢ]/∂x = wᵢ` (5.1.11); with continuity (5.1.7) and `D/Dt = ∂/∂t + v∂/∂x`
(5.1.13) it is `ρDYᵢ/Dt = −∂(ρVᵢYᵢ)/∂x + wᵢ` (5.1.12). Here `dρY = ρ_tY + ρY_t` and
`dρvY = (ρv)_xY + ρvY_x` are the product rules, and `(ρv)_x = ρ_xv + ρv_x`. -/
theorem species_material_form {ρ Y v ρt Yt ρx Yx vx dρY dρvY FV w : ℝ}
    (hpt : dρY = ρt * Y + ρ * Yt) (hpx : dρvY = (ρx * v + ρ * vx) * Y + ρ * v * Yx)
    (hcont : ρt + (ρx * v + ρ * vx) = 0) :
    dρY + dρvY + FV = w ↔ ρ * (Yt + v * Yx) = -FV + w := by
  rw [hpt, hpx]
  constructor
  · intro h
    linear_combination h - Y * hcont
  · intro h
    linear_combination h + Y * hcont

/-- The body force: with `ρᵢ = ρYᵢ`, `Σ ρᵢfᵢ = ρΣ Yᵢfᵢ`, the force term of (5.1.15)–(5.1.17). -/
theorem body_force_sum {ι : Type*} (S : Finset ι) (ρ : ℝ) (Y f : ι → ℝ) :
    ∑ i ∈ S, ρ * Y i * f i = ρ * ∑ i ∈ S, Y i * f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Eqs. (5.1.16)–(5.1.17), (5.2.3): with continuity, the conservative momentum equation
`∂(ρv)/∂t + ∂(ρvv)/∂x = −∂P/∂x + F` is `ρDv/Dt = −∂P/∂x + F`. -/
theorem momentum_material_form {ρ v ρt vt ρx vx dρv dρvv divP F : ℝ}
    (hpt : dρv = ρt * v + ρ * vt) (hpx : dρvv = (ρx * v + ρ * vx) * v + ρ * v * vx)
    (hcont : ρt + (ρx * v + ρ * vx) = 0) :
    dρv + dρvv = -divP + F ↔ ρ * (vt + v * vx) = -divP + F := by
  rw [hpt, hpx]
  constructor
  · intro h
    linear_combination h - v * hcont
  · intro h
    linear_combination h + v * hcont

/-- Eqs. (5.1.24)–(5.1.26), (5.2.4), in one dimension: write `De` and `Dv` for the material
derivatives, so that `D(v²/2)/Dt = v Dv/Dt`, and `(vP)_x = v_xP + vP_x`. The kinetic-energy
equation `ρD(v²/2)/Dt = −vP_x + ρvΣYᵢfᵢ` (5.1.25) is `v` times (5.1.17); subtracting it from the
total-energy equation (5.1.24) gives `ρDe/Dt = −q_x − Pv_x + ρΣYᵢfᵢVᵢ` (5.1.26). -/
theorem internal_energy_equation {ι : Type*} (S : Finset ι) {ρ v De Dv P qx Px vx vPx : ℝ}
    {Y f V : ι → ℝ} (hvP : vPx = vx * P + v * Px)
    (h24 : ρ * (De + v * Dv) = -qx - vPx + ∑ i ∈ S, (v + V i) * (ρ * Y i * f i))
    (h17 : ρ * Dv = -Px + ρ * ∑ i ∈ S, Y i * f i) :
    ρ * (v * Dv) = -(v * Px) + ρ * v * ∑ i ∈ S, Y i * f i ∧
      ρ * De = -qx - P * vx + ρ * ∑ i ∈ S, Y i * f i * V i := by
  have hs : ∑ i ∈ S, (v + V i) * (ρ * Y i * f i)
      = v * (ρ * ∑ i ∈ S, Y i * f i) + ρ * ∑ i ∈ S, Y i * f i * V i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · linear_combination v * h17
  · linear_combination h24 - v * h17 + hs - hvP

/-- Eqs. (5.1.27)–(5.1.30): the interface conditions. Let `J(ε) = F(ε) − F(−ε)` be the net outflow
through the two faces of a control volume `[−ε, ε]` straddling the interface, equal to a volume
integral bounded by `2εM` (accumulation and production with bounded densities). If the face values
tend to the one-sided values `J⁺` and `J⁻` as `ε → 0⁺`, then `J⁺ = J⁻`: the normal flux of mass,
species, momentum, or energy is continuous across the interface. -/
theorem interface_jump {F : ℝ → ℝ} {Jp Jm M : ℝ}
    (hlim : Tendsto (fun ε => F ε - F (-ε)) (𝓝[>] 0) (𝓝 (Jp - Jm)))
    (hbound : ∀ ε, 0 < ε → |F ε - F (-ε)| ≤ 2 * ε * M) : Jp = Jm := by
  have h2 : Tendsto (fun ε : ℝ => 2 * ε * M) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => 2 * ε * M) (𝓝 0) (𝓝 (2 * 0 * M)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
    rw [mul_zero, zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have h0 : Tendsto (fun ε => F ε - F (-ε)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.norm_eq_abs]
    exact hbound ε hε
  have := tendsto_nhds_unique hlim h0
  linarith

/-! ### Section 5.2: the governing equations and auxiliary relations -/

/-- If `a` is symmetric, `Σᵢ Σⱼ aᵢⱼ(bⱼ − bᵢ) = 0`. -/
theorem antisymm_double_sum {ι : Type*} (S : Finset ι) (a : ι → ι → ℝ) (b : ι → ℝ)
    (ha : ∀ i j, a i j = a j i) : ∑ i ∈ S, ∑ j ∈ S, a i j * (b j - b i) = 0 := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, a i j * b j = ∑ i ∈ S, ∑ j ∈ S, a i j * b i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ha]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]

/-- Eq. (5.2.5): the right-hand sides of the Stefan–Maxwell equations sum to zero over the species,
as they must since `Σ∇Xᵢ = 0`: with symmetric `Dᵢⱼ`, the diffusion, body-force, and
thermal-diffusion terms are antisymmetric in `(i, j)`, and `Σ(Yᵢ − Xᵢ) = 0`. Here `gp` stands for
`∇p/p` and `gT` for `∇T/T` (one component). -/
theorem stefan_maxwell_sum {ι : Type*} (S : Finset ι) (X Y V DT f : ι → ℝ) (D : ι → ι → ℝ)
    (hD : ∀ i j, D i j = D j i) (gp gT ρ p : ℝ) (hX : ∑ i ∈ S, X i = 1)
    (hY : ∑ i ∈ S, Y i = 1) :
    ∑ i ∈ S, (∑ j ∈ S, X i * X j / D i j * (V j - V i) + (Y i - X i) * gp
      + ρ / p * ∑ j ∈ S, Y i * Y j * (f i - f j)
      + ∑ j ∈ S, X i * X j / (ρ * D i j) * (DT j / Y j - DT i / Y i) * gT) = 0 := by
  have t1 : ∑ i ∈ S, ∑ j ∈ S, X i * X j / D i j * (V j - V i) = 0 :=
    antisymm_double_sum S (fun i j => X i * X j / D i j) V
      (fun i j => by dsimp only; rw [hD, mul_comm (X i)])
  have t3 : ∑ i ∈ S, ∑ j ∈ S, Y i * Y j * (f j - f i) = 0 :=
    antisymm_double_sum S (fun i j => Y i * Y j) f (fun i j => mul_comm _ _)
  have t4 : ∑ i ∈ S, ∑ j ∈ S, X i * X j / (ρ * D i j) * gT * (DT j / Y j - DT i / Y i) = 0 :=
    antisymm_double_sum S (fun i j => X i * X j / (ρ * D i j) * gT) (fun i => DT i / Y i)
      (fun i j => by dsimp only; rw [hD, mul_comm (X i)])
  have t2 : ∑ i ∈ S, (Y i - X i) * gp = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hX, hY, sub_self, zero_mul]
  have e3 : ∑ i ∈ S, ρ / p * ∑ j ∈ S, Y i * Y j * (f i - f j)
      = -(ρ / p) * ∑ i ∈ S, ∑ j ∈ S, Y i * Y j * (f j - f i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ i ∈ S, ∑ j ∈ S, X i * X j / (ρ * D i j) * (DT j / Y j - DT i / Y i) * gT
      = ∑ i ∈ S, ∑ j ∈ S, X i * X j / (ρ * D i j) * gT * (DT j / Y j - DT i / Y i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3, e4, t1, t2,
    t3, t4]
  ring

/-- Eq. (5.2.6): the stress tensor `P = [p + (2μ/3 − κ)(∇·v)]U − μ[∇v + (∇v)ᵀ]`, with `G = ∇v`. -/
noncomputable def stressTensor (p μ κ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (p + (2 / 3 * μ - κ) * G.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - μ • (G + G.transpose)

/-- Eq. (5.2.6): the stress tensor is symmetric. -/
theorem stressTensor_symm (p μ κ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (stressTensor p μ κ G).transpose = stressTensor p μ κ G := by
  unfold stressTensor
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm G.transpose G]

/-- Eq. (5.2.6): the mean normal stress is `trace P/3 = p − κ∇·v`, which is the pressure `p` under
Stokes's hypothesis `κ = 0`. -/
theorem stressTensor_trace (p μ κ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (stressTensor p μ κ G).trace = 3 * (p - κ * G.trace) := by
  unfold stressTensor
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_add, Matrix.trace_transpose]
  simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Eqs. (5.2.6) and (5.3.1): for an inviscid fluid (`μ = κ = 0`) the stress is `P = pU`, and the
work term of (5.1.26) is `P : ∇v = p(∇·v)`. -/
theorem inviscid_work (p : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    stressTensor p 0 0 G = p • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ∑ i, ∑ j, stressTensor p 0 0 G i j * G i j = p * G.trace := by
  have hP : stressTensor p 0 0 G = p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp [stressTensor]
  refine ⟨hP, ?_⟩
  rw [hP, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne' hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Eq. (5.2.7), one component: the heat flux
`q = −λ∂T + ρΣhᵢYᵢVᵢ + R°TΣᵢΣⱼ(XⱼD_{T,i}/(WᵢDᵢⱼ))(Vᵢ − Vⱼ) + q_R`. -/
def heatFlux {ι : Type*} (S : Finset ι) (lam gT ρ R T qR : ℝ) (h Y V X DT W : ι → ℝ)
    (D : ι → ι → ℝ) : ℝ :=
  -lam * gT + ρ * ∑ i ∈ S, h i * Y i * V i
    + R * T * ∑ i ∈ S, ∑ j ∈ S, X j * DT i / (W i * D i j) * (V i - V j) + qR

/-- Eqs. (5.2.7) and (5.3.2): without thermal diffusion (`D_{T,i} = 0`) and radiation the heat
flux is `q = −λ∇T + ρΣhᵢYᵢVᵢ`. -/
theorem heatFlux_reduces {ι : Type*} (S : Finset ι) (lam gT ρ R T : ℝ) (h Y V X DT W : ι → ℝ)
    (D : ι → ι → ℝ) (hDT : ∀ i, DT i = 0) :
    heatFlux S lam gT ρ R T 0 h Y V X DT W D = -lam * gT + ρ * ∑ i ∈ S, h i * Y i * V i := by
  simp [heatFlux, hDT]

/-- Eq. (5.2.8): `wᵢ = Wᵢ Σₖ (ν″ᵢₖ − ν′ᵢₖ) ωₖ` with the rates
`ωₖ = BₖT^{αₖ}e^{−E_{a,k}/R°T}∏cⱼ^{ν′ⱼₖ}`; if every reaction conserves mass,
`Σᵢ Wᵢ(ν″ᵢₖ − ν′ᵢₖ) = 0`, then `Σᵢ wᵢ = 0`, whatever the rates. -/
theorem reaction_mass_conservation {ι κ : Type*} [Fintype ι] [Fintype κ] (W : ι → ℝ)
    (dν : ι → κ → ℝ) (ω : κ → ℝ) (hm : ∀ k, ∑ i, W i * dν i k = 0) :
    ∑ i, W i * ∑ k, dν i k * ω k = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have e : ∑ i, W i * (dν i k * ω k) = (∑ i, W i * dν i k) * ω k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hm k, zero_mul]

/-- Eq. (5.2.9): `p = ρR°T/ΣXᵢWᵢ = ρR°TΣ(Yᵢ/Wᵢ)`, with `Yᵢ = XᵢWᵢ/ΣXⱼWⱼ` and `ΣXᵢ = 1`. -/
theorem ideal_gas_forms {ι : Type*} [Fintype ι] (X W : ι → ℝ) (hW : ∀ i, W i ≠ 0)
    (hX : ∑ i, X i = 1) (hm : ∑ i, X i * W i ≠ 0) (ρ R T : ℝ) :
    ρ * R * T / ∑ i, X i * W i
      = ρ * R * T * ∑ i, X i * W i / (∑ j, X j * W j) / W i := by
  have hs : ∑ i, X i * W i / (∑ j, X j * W j) / W i = 1 / ∑ j, X j * W j := by
    calc ∑ i, X i * W i / (∑ j, X j * W j) / W i = ∑ i, X i / ∑ j, X j * W j :=
          Finset.sum_congr rfl fun i _ => by
            have := hW i
            field_simp_ring
      _ = 1 / ∑ j, X j * W j := by rw [← Finset.sum_div, hX]
  rw [hs]
  ring

/-- Eqs. (5.2.9)–(5.2.10): for ideal gases, `hᵢ = eᵢ + R°T/Wᵢ`, and with (5.2.9),
`h = ΣYᵢhᵢ = ΣYᵢeᵢ + p/ρ = e + p/ρ`. -/
theorem enthalpy_energy {ι : Type*} (S : Finset ι) (Y e W : ι → ℝ) {R T ρ p : ℝ} (hρ : ρ ≠ 0)
    (hp : p = ρ * R * T * ∑ i ∈ S, Y i / W i) :
    ∑ i ∈ S, Y i * (e i + R * T / W i) = ∑ i ∈ S, Y i * e i + p / ρ := by
  have h1 : ∑ i ∈ S, Y i * (e i + R * T / W i)
      = ∑ i ∈ S, Y i * e i + R * T * ∑ i ∈ S, Y i / W i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hp]
  field_simp_ring

/-- Eqs. (5.2.11)–(5.2.12): the caloric equation of state. If `hᵢ(T)` has the continuous derivative
`c_{p,i}` and `hᵢ(T°) = hᵢ°`, then `hᵢ(T) = hᵢ° + ∫_{T°}^{T} c_{p,i} dT`. -/
theorem caloric_state {h cp : ℝ → ℝ} {T0 h0 : ℝ} (hd : ∀ t, HasDerivAt h (cp t) t)
    (hc : Continuous cp) (h00 : h T0 = h0) (T : ℝ) : h T = h0 + ∫ t in T0..T, cp t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _), h00]
  ring

/-- Eq. (5.2.17): if the mean molecular weight is uniform, `∇ln Xᵢ = ∇ln Yᵢ`, because
`Xᵢ = YᵢW̄/Wᵢ`; so the trace-species law `Vᵢ = −D_{i,N}∇ln Xᵢ` (`trace_species_diffusion`) is
`Vᵢ = −D_{i,N}∇ln Yᵢ`. -/
theorem log_mole_eq_log_mass {Y Wbar : ℝ → ℝ} {Wi z Y' : ℝ} (hY : 0 < Y z) (hW : 0 < Wbar z)
    (hWi : 0 < Wi) (hY' : HasDerivAt Y Y' z) (hWc : HasDerivAt Wbar 0 z) :
    HasDerivAt (fun y => Real.log (Y y * Wbar y / Wi)) (Y' / Y z) z := by
  have hpos : Y z * Wbar z / Wi ≠ 0 := (div_pos (mul_pos hY hW) hWi).ne'
  have h := ((hY'.mul hWc).div_const Wi).log hpos
  refine h.congr_deriv ?_
  have := hY.ne'
  have := hW.ne'
  have := hWi.ne'
  field_simp_ring

/-- Eqs. (5.2.18)–(5.2.23): in scaled form the inviscid momentum equation (5.2.18) reads
`γM²ρ̂û dû/dx = −dp̂/dx` (5.2.20). Write the dynamic pressure of (5.2.21), `p̂₁ = O(M²)`, as
`M²p̂₁′`, so `p̂ = p̂₀ + M²p̂₁′`. If the equation holds for every `M`, then `dp̂₀/dx = 0` (5.2.22)
and `γρ̂û dû/dx = −dp̂₁′/dx`, which is (5.2.23), `γM²ρ̂û dû/dx = −dp̂₁/dx`, divided by `M²`. -/
theorem low_mach_orders {γ ρu p0' p1' : ℝ}
    (h : ∀ M : ℝ, γ * M ^ 2 * ρu = -(p0' + M ^ 2 * p1')) : p0' = 0 ∧ γ * ρu = -p1' := by
  have h0 := h 0
  have h1 := h 1
  have hp0 : p0' = 0 := by linarith
  exact ⟨hp0, by linarith⟩

/-- Eq. (5.2.24): `∂p̂₀/∂x = 0` everywhere means `p₀ = p₀(t)`. -/
theorem background_pressure_uniform {p0 : ℝ × ℝ → ℝ} {t : ℝ}
    (h : ∀ x, HasDerivAt (fun y => p0 (t, y)) 0 x) (a b : ℝ) : p0 (t, a) = p0 (t, b) :=
  LawCP.eq_of_hasDerivAt_zero' (f := fun y => p0 (t, y)) h a b

/-- Eq. (5.2.25): with `ρR°T/W̄ = p = p₀ + p₁` and `|p₁| ≤ CM²p₀`, the equation of state
`ρR°T/W̄ ≈ p₀(t)` holds to relative order `M²`. -/
theorem low_mach_state {ρRT p0 p1 C M : ℝ} (hp0 : 0 < p0) (h : ρRT = p0 + p1)
    (hp1 : |p1| ≤ C * M ^ 2 * p0) : |ρRT / p0 - 1| ≤ C * M ^ 2 := by
  have hp0' := hp0.ne'
  rw [h, show (p0 + p1) / p0 - 1 = p1 / p0 by field_simp_ring, abs_div, abs_of_pos hp0,
    div_le_iff₀ hp0]
  exact hp1

/-! ### Section 5.3: forms of the energy equation -/

/-- Eqs. (5.3.1)–(5.3.3): with `h = e + p/ρ` and a spatially uniform `p(t)`,
`∂(ρh)/∂t = ∂(ρe)/∂t + dp/dt` and `∂(ρvh)/∂x = ∂(ρve)/∂x + p∂v/∂x`, so the energy equation
`∂(ρe)/∂t + ∂(ρve)/∂x = −∂q/∂x − p∂v/∂x` (5.3.1) is the enthalpy equation
`∂(ρh)/∂t + ∂(ρvh)/∂x + ∂q/∂x = dp/dt` (5.3.3), with `q` from (5.3.2). -/
theorem enthalpy_form {dρe dρve dρh dρvh qx p pt vx : ℝ} (hh : dρh = dρe + pt)
    (hv : dρvh = dρve + p * vx) :
    dρe + dρve = -qx - p * vx ↔ dρh + dρvh + qx = pt := by
  rw [hh, hv]
  constructor <;> intro h <;> linarith

/-- Eqs. (5.3.11)–(5.3.12): with distinct diffusivities but equal specific heats, `hˢᵢ = hˢ` for
every species, so `ρΣhˢᵢYᵢVᵢ = ρhˢΣYᵢVᵢ = 0` and (5.3.5) loses its third term (5.3.11); with
`∇hˢ = c_p∇T`, `λ∇T = (λ/c_p)∇hˢ` (5.3.12). -/
theorem equal_cp_flux {ι : Type*} (S : Finset ι) (ρ hs lam cp gT ghs : ℝ) (Y V : ι → ℝ)
    (hYV : ∑ i ∈ S, Y i * V i = 0) (hcp : cp ≠ 0) (hg : ghs = cp * gT) :
    ρ * ∑ i ∈ S, hs * Y i * V i = 0 ∧ lam * gT = lam / cp * ghs := by
  constructor
  · have e : ∑ i ∈ S, hs * Y i * V i = hs * ∑ i ∈ S, Y i * V i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hYV, mul_zero, mul_zero]
  · rw [hg]
    field_simp_ring

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Eq. (5.3.5): let `A(φ) = ∂(ρφ)/∂t + ∇·(ρvφ)` and the divergence `Div` act linearly on fields.
With `h = hˢ + Σhᵢ°Yᵢ`, the enthalpy equation (5.3.3)
`A(h) + Div(Σhᵢ°ρYᵢVᵢ + G) = dp/dt` (`G = ρΣhˢᵢYᵢVᵢ − λ∇T`), minus `Σhᵢ°` times the species equations
(5.3.4) `A(Yᵢ) + Div(ρYᵢVᵢ) = wᵢ`, is `A(hˢ) + Div(G) = dp/dt − Σhᵢ°wᵢ` (5.3.5). -/
theorem sensible_enthalpy_form {ι : Type*} (S : Finset ι) (A Div : E →ₗ[ℝ] E)
    (h hs G dpdt : E) (Y F w : ι → E) (h0 : ι → ℝ) (hh : h = hs + ∑ i ∈ S, h0 i • Y i)
    (h3 : A h + Div (∑ i ∈ S, h0 i • F i + G) = dpdt)
    (h4 : ∀ i ∈ S, A (Y i) + Div (F i) = w i) :
    A hs + Div G = dpdt - ∑ i ∈ S, h0 i • w i := by
  have hw : ∑ i ∈ S, h0 i • w i = ∑ i ∈ S, h0 i • A (Y i) + ∑ i ∈ S, h0 i • Div (F i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [← h4 i hi, smul_add]
  rw [hh, map_add, map_add, map_sum, map_sum] at h3
  simp only [map_smul] at h3
  rw [hw, ← h3]
  abel

/-- Eqs. (5.3.9)–(5.3.10) and (5.3.13)–(5.3.14): substituting a diffusive flux. If the species flux is
Fickian, `ρYᵢVᵢ = −ρDᵢ∇Yᵢ`, the species equation (5.3.4) becomes
`A(Yᵢ) − Div(ρDᵢ∇Yᵢ) = wᵢ` ((5.3.10) for `Dᵢ = D`, (5.3.14) in general); likewise, substituting the
enthalpy flux of `enthalpy_flux_identity` into (5.3.3) gives (5.3.9). -/
theorem fickian_form (A Div : E →ₗ[ℝ] E) {Y F J w : E} (hF : F = -J)
    (h : A Y + Div F = w) : A Y - Div J = w := by
  rw [hF, map_neg] at h
  rw [← h]
  abel

/-- Eqs. (5.4.23)–(5.4.24): in a reaction zone dominated by diffusion,
`Div((λ/c_p)∇hˢ) = Σhᵢ°wᵢ` (5.4.23) and `Div(ρDᵢ∇Yᵢ) = −wᵢ` (5.4.24); hence
`Div((λ/c_p)∇hˢ + Σhᵢ°ρDᵢ∇Yᵢ) = 0`, so the total diffusive enthalpy flux is continuous through it. -/
theorem reaction_zone_coupling {ι : Type*} (S : Finset ι) (Div : E →ₗ[ℝ] E) (Hs : E)
    (J w : ι → E) (h0 : ι → ℝ) (h23 : Div Hs = ∑ i ∈ S, h0 i • w i)
    (h24 : ∀ i ∈ S, Div (J i) = -w i) : Div (Hs + ∑ i ∈ S, h0 i • J i) = 0 := by
  rw [map_add, map_sum, h23, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, h24 i hi, smul_neg]
  abel

/-- Eqs. (5.4.4)–(5.4.5): if `L(Yᵢ) = Wᵢ(ν″ᵢ − ν′ᵢ)ω` (5.4.4) for every species and
`Ỹᵢ = Yᵢ/(σᵢₙY_{n,B})` with `σᵢₙ = Wᵢ(ν″ᵢ − ν′ᵢ)/(Wₙ(ν″ₙ − ν′ₙ))` (5.4.5), then all the scaled
species have the same source, `L(Ỹᵢ) = Wₙ(ν″ₙ − ν′ₙ)ω/Y_{n,B}`. -/
theorem scaled_species_source (L : E →ₗ[ℝ] E) {Y ω : E} {Wi dνi Wn dνn YnB : ℝ}
    (hi : Wi * dνi ≠ 0) (h : L Y = (Wi * dνi) • ω) :
    L ((1 / (Wi * dνi / (Wn * dνn) * YnB)) • Y) = (Wn * dνn / YnB) • ω := by
  rw [map_smul, h, smul_smul]
  congr 1
  rcases eq_or_ne (Wn * dνn) 0 with h0 | h0
  · rw [h0]
    simp
  rcases eq_or_ne YnB 0 with h1 | h1
  · rw [h1]
    simp
  field_simp_ring

end Linear

/-! ### Section 5.4: one-step reaction, energy, and mixture fractions -/

/-- Eqs. (5.4.1)–(5.4.3): for the one-step reaction (5.4.1), `wᵢ = Wᵢ(ν″ᵢ − ν′ᵢ)ω` with the
species-independent rate `ω = BT^α e^{−E_a/R°T}∏cⱼ^{ν′ⱼ}` (5.4.3), so `ω = wᵢ/(Wᵢ(ν″ᵢ − ν′ᵢ))`
(5.4.2) for every species `i` that takes part. -/
theorem one_step_rate {wi Wi dνi ω : ℝ} (hi : Wi * dνi ≠ 0) (h : wi = Wi * dνi * ω) :
    ω = wi / (Wi * dνi) := by
  rw [h]
  field_simp_ring

/-- Eqs. (5.4.11)–(5.4.13) and (5.4.19): with `Le = 1`, `L(hˢ) = dp/dt − Σhᵢ°wᵢ` (5.4.11), and
`wᵢ = Wᵢ(ν″ᵢ − ν′ᵢ)ω` gives `L(hˢ) = dp/dt − (ΣWᵢ(ν″ᵢ − ν′ᵢ)hᵢ°)ω` (5.4.12). Define
`q_{c,n} = ΣWᵢ(ν″ᵢ − ν′ᵢ)hᵢ°/(Wₙ(ν″ₙ − ν′ₙ))`, the heat release per unit mass of `n` reacted
(positive for an exothermic reaction with `n` a reactant), and `h̃ˢ = hˢ/(Y_{n,B}q_{c,n})` (5.4.13).
Then `Σhᵢ°wᵢ/(Y_{n,B}q_{c,n}) = w̃ₙ` with `w̃ₙ = Wₙ(ν″ₙ − ν′ₙ)ω/Y_{n,B}`, the common source of the
scaled species, so `L(h̃ˢ) = (dp/dt)/(Y_{n,B}q_{c,n}) − w̃ₙ`. For an open flame (`dp/dt = 0`) this
is `L(h̃ˢ) = −w̃ₙ` (5.4.19). -/
theorem scaled_energy_source {ι : Type*} (S : Finset ι) (W dν h0 : ι → ℝ) {ω Wn dνn YnB : ℝ}
    (hY : YnB ≠ 0) (hq : ∑ i ∈ S, W i * dν i * h0 i ≠ 0) :
    (∑ i ∈ S, h0 i * (W i * dν i * ω))
        / (YnB * ((∑ i ∈ S, W i * dν i * h0 i) / (Wn * dνn)))
      = Wn * dνn * ω / YnB := by
  have e : ∑ i ∈ S, h0 i * (W i * dν i * ω) = (∑ i ∈ S, W i * dν i * h0 i) * ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp_ring

/-- Eqs. (5.4.20)–(5.4.22): for `ν_F F + ν_O O → ν_P P`, with the fuel as reference species, the
stoichiometric mass ratios are `σᵢ = Wᵢ(ν″ᵢ − ν′ᵢ)/(W_F(ν″_F − ν′_F))` (5.4.21), so `σ_F = 1`, and the
scaled variables are `Ỹ_F = Y_F/Y_{F,B}`, `Ỹ_O = Y_O/(σ_OY_{F,B})`, `T̃ = c_pT/(Y_{F,B}q_c)` (5.4.22).
The reaction changes species `i` by `σᵢ` times the change of the fuel, so the scaled changes are
equal. -/
theorem stoichiometric_scaling {WF dνF Wi dνi YFB dYF : ℝ} (hF : WF * dνF ≠ 0)
    (hi : Wi * dνi ≠ 0) :
    WF * dνF / (WF * dνF) = 1 ∧
      Wi * dνi / (WF * dνF) * dYF / (Wi * dνi / (WF * dνF) * YFB) = dYF / YFB := by
  refine ⟨div_self hF, ?_⟩
  have hσ : Wi * dνi / (WF * dνF) ≠ 0 := div_ne_zero hi hF
  rw [mul_div_mul_left dYF YFB hσ]

/-- Eq. (5.4.39): the mixture fraction `Z = (β − β_{B−})/(β_{B+} − β_{B−})`, which is 0 at the fuel
boundary `B−` and 1 at the oxidizer boundary `B+`. -/
def mixtureFraction (β βm βp : ℝ) : ℝ := (β - βm) / (βp - βm)

theorem mixtureFraction_boundaries {βm βp : ℝ} (h : βp - βm ≠ 0) :
    mixtureFraction βm βm βp = 0 ∧ mixtureFraction βp βm βp = 1 := by
  unfold mixtureFraction
  exact ⟨by rw [sub_self, zero_div], div_self h⟩

/-- Eq. (5.4.54): the element-based mixture fraction `Z = (Z_k − Z_{k,B+})/(Z_{k,B−} − Z_{k,B+})` is 1
at the fuel boundary `B−` and 0 at `B+`, the opposite of (5.4.39); it equals one minus the
mixture fraction of (5.4.39) built from `Z_k`. -/
theorem element_mixture_fraction {Zk Zm Zp : ℝ} (h : Zm - Zp ≠ 0) :
    (Zm - Zp) / (Zm - Zp) = 1 ∧ (Zp - Zp) / (Zm - Zp) = 0 ∧
      (Zk - Zp) / (Zm - Zp) = 1 - mixtureFraction Zk Zm Zp := by
  have h' : Zp - Zm ≠ 0 := by
    intro h0
    exact h (by linarith)
  refine ⟨div_self h, by rw [sub_self, zero_div], ?_⟩
  unfold mixtureFraction
  field_simp_ring

/-! ### Section 5.5: reaction-sheet relations -/

/-- Eqs. (5.5.8)–(5.5.12): the scaled jump relations in unscaled form. With `Ỹᵢ = Yᵢ/(σᵢY_{n,B})`, the
equality of the jumps of `ρDᵢ∂Ỹᵢ/∂n` and `ρDⱼ∂Ỹⱼ/∂n` (5.5.4)–(5.5.7), (5.5.10) is
`[ρDᵢ∂Yᵢ/∂n] = σᵢⱼ[ρDⱼ∂Yⱼ/∂n]` with `σᵢⱼ = σᵢ/σⱼ` (5.5.8); and with `h̃ˢ = c_pT/(Y_{n,B}q_c)` the energy
relation `[ρDᵢ∂Ỹᵢ/∂n] = −[(λ/c_p)∂h̃ˢ/∂n]` (5.5.11) is `[ρDᵢ∂Yᵢ/∂n] = −(σᵢ/q_c)[λ∂T/∂n]` ((5.5.9) with
`σᵢ/q_c` absorbed). For a deficient fuel, `Ỹ_{F,f} = 0` (5.5.12). -/
theorem sheet_jump_unscaled {σi σj YnB q cp ji jj jT : ℝ} (hσi : σi ≠ 0) (hσj : σj ≠ 0)
    (hY : YnB ≠ 0) (hq : q ≠ 0) (hcp : cp ≠ 0) :
    (ji / (σi * YnB) = jj / (σj * YnB) ↔ ji = σi / σj * jj) ∧
      (ji / (σi * YnB) = -(1 / cp * (cp * jT / (YnB * q))) ↔ ji = -(σi / q) * jT) := by
  constructor
  · rw [div_eq_div_iff (mul_ne_zero hσi hY) (mul_ne_zero hσj hY)]
    constructor
    · intro h
      have h' : (ji * σj - jj * σi) * YnB = 0 := by linear_combination h
      have h'' : ji * σj = jj * σi := by
        have := (mul_eq_zero.mp h').resolve_right hY
        linarith
      have e : ji = jj * σi / σj := by
        rw [eq_div_iff hσj]
        exact h''
      rw [e]
      ring
    · intro h
      rw [h]
      field_simp_ring
  · have e : -(1 / cp * (cp * jT / (YnB * q))) = -jT / (YnB * q) := by field_simp_ring
    rw [e, div_eq_div_iff (mul_ne_zero hσi hY) (mul_ne_zero hY hq)]
    constructor
    · intro h
      have h' : (ji * q + jT * σi) * YnB = 0 := by linear_combination h
      have h'' : ji * q = -(jT * σi) := by
        have := (mul_eq_zero.mp h').resolve_right hY
        linarith
      have e2 : ji = -(jT * σi) / q := by
        rw [eq_div_iff hq]
        exact h''
      rw [e2]
      ring
    · intro h
      rw [h]
      field_simp_ring

/-- Eqs. (5.5.16)–(5.5.18): on each side of the sheet, with equal diffusivities,
unity Lewis number, and no heat loss or pressure change, `L(h̃ˢ) = 0` (5.5.16) and `L(Ỹᵢ) = 0`
(5.5.17); since `L(1) = 0` by continuity, `h̃ˢ = c₁ + c₂Ỹᵢ` (5.5.18) is a solution. -/
theorem sheet_linear_solution {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E)
    (one Y : E) (c1 c2 : ℝ) (h1 : L one = 0) (hY : L Y = 0) : L (c1 • one + c2 • Y) = 0 :=
  Conservation.linear_in_mixture_fraction L one Y c1 c2 h1 hY

/-! ### Section 5.6: nondimensional form -/

/-- Eq. (5.6.5): a field `f(x) = F(x/ℓ₀)` has `df/dx = F′(x̃)/ℓ₀`. -/
theorem scaled_derivative {F : ℝ → ℝ} {F' x l : ℝ} (hF : HasDerivAt F F' (x / l)) :
    HasDerivAt (fun y => F (y / l)) (F' / l) x := by
  have h := hF.comp x ((hasDerivAt_id' x).div_const l)
  exact h.congr_deriv (by ring)

/-- Eqs. (5.6.1)–(5.6.2) and (5.6.5)–(5.6.7): with `x = ℓ₀x̃`, `t = (ρ₀ℓ₀²/k)t̃`, `v = (k/(ρ₀ℓ₀))ṽ`,
`ρ = ρ₀ρ̃`, and `k = λ/c_p`, the terms of `∂(ρφ)/∂t + ∂(ρvφ)/∂x − k ∂²φ/∂x² = s` scale as
`(k/ℓ₀²)` times their tilde counterparts, so the equation is
`∂(ρ̃φ)/∂t̃ + ∂(ρ̃ṽφ)/∂x̃ − ∂²φ/∂x̃² = s̃` with `s̃ = sℓ₀²/k` (5.6.6)–(5.6.7); for the species the
diffusion term carries `1/Leᵢ`. -/
theorem nondimensional_form {k l a1 a2 a3 b1 b2 b3 s Le : ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hLe : Le ≠ 0) (h1 : a1 = k / l ^ 2 * b1) (h2 : a2 = k / l ^ 2 * b2)
    (h3 : a3 = b3 / l ^ 2) :
    a1 + a2 - k / Le * a3 = s ↔ b1 + b2 - 1 / Le * b3 = s * l ^ 2 / k := by
  rw [h1, h2, h3]
  constructor
  · intro h
    rw [← h]
    field_simp_ring
  · intro h
    have e : s = (b1 + b2 - 1 / Le * b3) * k / l ^ 2 := by
      rw [h]
      field_simp_ring
    rw [e]
    field_simp_ring

/-- Eqs. (5.6.8)–(5.6.11): the scaled reaction rate is `w̃_F = −Da_C Ỹ_O^{ν_O} Ỹ_F^{ν_F} e^{−T̃_a/T̃}`
(5.6.8); `Da_C = (ℓ₀²/(λ/c_pρ₀))/(ρ₀/B_C)` (5.6.9) is a diffusion time over a collision time (5.6.10),
and in a nondiffusive flow the flow time `ℓ₀/u₀` takes the place of the diffusion time (5.6.11). -/
theorem damkohler_flow {l u ρ B lam cp : ℝ} (hu : u ≠ 0) (hρ : ρ ≠ 0) (hlam : lam ≠ 0) :
    (l ^ 2 / (lam / (cp * ρ))) / (ρ / B) = l ^ 2 * B / (lam / cp) ∧
      (l / u) / (ρ / B) = l * B / (u * ρ) := by
  constructor
  · field_simp_ring
  · field_simp_ring

end ConservationLaws
end LawCP
