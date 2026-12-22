import PetersTC.Basic

/-!
# Flamelet transformation and scalar dissipation (Peters, Sections 3.4–3.6, 3.11)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The flamelet equations follow from the balance equations by using the mixture fraction as
an independent coordinate. In one spatial dimension this transformation is exact whenever
the reactive scalar depends on position only through `Z`, `ψ(y, t) = Φ(Z(y, t), t)`. The
exact solutions for the counterflow and the mixing layer are in `PetersTC.Ch3.Counterflow`.

## Main results

* `chi` — the scalar dissipation rate `χ = 2D|∇Z|²` in one dimension, Eq. (3.29).
* `flamelet_equation` — exact 1-D flamelet equation with a constant Lewis number; the 1-D content of
  Eqs. (3.36)–(3.38), (3.48)–(3.51), and (3.139)–(3.140).
* `flamelet_equation_unity_Le` — the classical form (3.38)/(3.51)/(3.134).
* `diffusion_in_Z`, `dZ_const_rho2D`, `flamelet_equation_3_140` — the differential diffusion term in
  mixture-fraction space, Eqs. (3.139)–(3.140).
* `hasDerivAt_comp_Z`, `hasDerivAt_flux` — the chain and product rules behind (3.36)–(3.37).
* `deltaZ_F` — diffusion thickness in mixture-fraction space, Eqs. (3.59)–(3.61).

## Implementation notes

The theorems are stated pointwise in terms of derivative values; the chain-rule identities
that link them are proved separately from Mathlib's derivatives.
-/

noncomputable section

namespace PetersTC

namespace Flamelet

/-- Scalar dissipation rate `χ = 2D|∇Z|²` in one dimension, Eq. (3.29). -/
def chi (D Zy : ℝ) : ℝ := 2 * D * Zy ^ 2

/-- Exact one-dimensional flamelet transformation.

In physical coordinates the mixture fraction and a reactive scalar with Lewis number `Le`
satisfy (at a point)
`ρ(∂Z/∂t + u ∂Z/∂y) = 𝒟_Z` with `𝒟_Z = ∂(ρD ∂Z/∂y)/∂y` (Eq. (3.23)), and
`ρ(∂ψ/∂t + u ∂ψ/∂y) = 𝒟_ψ + ω` (Eq. (1.81)). If `ψ(y,t) = Φ(Z(y,t), τ = t)`, the chain rule
(Eq. (3.50)) gives `∂ψ/∂y = Φ_Z ∂Z/∂y`, `∂ψ/∂t = Φ_τ + Φ_Z ∂Z/∂t`, and
`𝒟_ψ = (Φ_Z 𝒟_Z + ρD (∂Z/∂y)² Φ_ZZ)/Le`. Then
`ρΦ_τ + (1 - 1/Le) 𝒟_Z Φ_Z = (ρχ/(2Le)) Φ_ZZ + ω`. -/
theorem flamelet_equation (ρ u D Le ω Zt Zy dZ ψt ψy dψ Φτ ΦZ ΦZZ : ℝ)
    (hZ : ρ * (Zt + u * Zy) = dZ)
    (hψ : ρ * (ψt + u * ψy) = dψ + ω)
    (hy : ψy = ΦZ * Zy)
    (ht : ψt = Φτ + ΦZ * Zt)
    (hdiff : dψ = (ΦZ * dZ + ρ * D * Zy ^ 2 * ΦZZ) / Le) :
    ρ * Φτ + (1 - 1 / Le) * dZ * ΦZ = ρ * chi D Zy / (2 * Le) * ΦZZ + ω := by
  unfold chi
  subst hy ht hdiff
  linear_combination hψ - ΦZ * hZ

/-- The classical flamelet equation for unity Lewis number,
`ρ ∂Φ/∂τ = ρ (χ/2) ∂²Φ/∂Z² + ω`: Eqs. (3.38) (steady), (3.51), and (3.134). -/
theorem flamelet_equation_unity_Le (ρ u D ω Zt Zy dZ ψt ψy dψ Φτ ΦZ ΦZZ : ℝ)
    (hZ : ρ * (Zt + u * Zy) = dZ) (hψ : ρ * (ψt + u * ψy) = dψ + ω)
    (hy : ψy = ΦZ * Zy) (ht : ψt = Φτ + ΦZ * Zt)
    (hdiff : dψ = ΦZ * dZ + ρ * D * Zy ^ 2 * ΦZZ) :
    ρ * Φτ = ρ * chi D Zy / 2 * ΦZZ + ω := by
  have h := flamelet_equation ρ u D 1 ω Zt Zy dZ ψt ψy dψ Φτ ΦZ ΦZZ hZ hψ hy ht
    (by rw [hdiff, div_one])
  linear_combination h

/-- One-dimensional form of Eq. (3.139). With `q = ρD ∂Z/∂y`, the identity
`ρ²Dχ = 2q²` gives `d(ρ²Dχ)/dy = 4q ∂q/∂y` (product rule), while `ρ²Dχ` viewed as a function
`G(Z)` gives `d(ρ²Dχ)/dy = G_Z ∂Z/∂y` (chain rule). Where `∂Z/∂y ≠ 0` this yields
`∂q/∂y = G_Z/(4ρD)`. -/
theorem diffusion_in_Z (ρ D Zy qy GZ dG : ℝ) (hρD : ρ * D ≠ 0) (hZy : Zy ≠ 0)
    (hchain : dG = GZ * Zy) (hprod : dG = 4 * (ρ * D * Zy) * qy) :
    qy = GZ / (4 * (ρ * D)) := by
  have h4 : 4 * (ρ * D) ≠ 0 := mul_ne_zero four_ne_zero hρD
  rw [eq_div_iff h4]
  have h : qy * (4 * (ρ * D)) * Zy = GZ * Zy := by
    rw [← hchain, hprod]
    ring
  exact mul_right_cancel₀ hZy h

/-- Eq. (3.139) with `ρ²D` constant (`G = ρ²D χ`, so `G_Z = ρ²D χ_Z`): `∂q/∂y = ρ χ_Z/4`. -/
theorem dZ_const_rho2D (ρ D Zy qy χZ dG : ℝ) (hρ : 0 < ρ) (hD : 0 < D) (hZy : Zy ≠ 0)
    (hchain : dG = ρ ^ 2 * D * χZ * Zy) (hprod : dG = 4 * (ρ * D * Zy) * qy) :
    qy = ρ * χZ / 4 := by
  have hρD : ρ * D ≠ 0 := (mul_pos hρ hD).ne'
  have h := diffusion_in_Z ρ D Zy qy (ρ ^ 2 * D * χZ) dG hρD hZy hchain hprod
  have hρ' := hρ.ne'
  have hD' := hD.ne'
  rw [h]
  field_simp_ring

/-- Eq. (3.140), one-dimensional: with `𝒟_Z = ρχ_Z/4` the flamelet equation with differential
diffusion reads `ρΦ_τ + ¼(1 - 1/Le) ρ χ_Z Φ_Z = (ρχ/(2Le)) Φ_ZZ + ω`. -/
theorem flamelet_equation_3_140 (ρ u D Le ω Zt Zy dZ ψt ψy dψ Φτ ΦZ ΦZZ χZ : ℝ)
    (hZ : ρ * (Zt + u * Zy) = dZ) (hψ : ρ * (ψt + u * ψy) = dψ + ω)
    (hy : ψy = ΦZ * Zy) (ht : ψt = Φτ + ΦZ * Zt)
    (hdiff : dψ = (ΦZ * dZ + ρ * D * Zy ^ 2 * ΦZZ) / Le) (hdZ : dZ = ρ * χZ / 4) :
    ρ * Φτ + 1 / 4 * (1 - 1 / Le) * ρ * χZ * ΦZ = ρ * chi D Zy / (2 * Le) * ΦZZ + ω := by
  have h := flamelet_equation ρ u D Le ω Zt Zy dZ ψt ψy dψ Φτ ΦZ ΦZZ hZ hψ hy ht hdiff
  rw [hdZ] at h
  linear_combination h

/-- First transformation rule of (3.36)/(3.50): if `ψ(y) = Φ(Z(y))`, then
`∂ψ/∂y = Φ_Z ∂Z/∂y`. -/
theorem hasDerivAt_comp_Z {Φ Z : ℝ → ℝ} {ΦZ Zy y : ℝ} (hΦ : HasDerivAt Φ ΦZ (Z y))
    (hZ : HasDerivAt Z Zy y) : HasDerivAt (fun y => Φ (Z y)) (ΦZ * Zy) y :=
  hΦ.comp y hZ

/-- The diffusive flux of `ψ = Φ(Z)` is `ρD ∂ψ/∂y = q Φ'(Z)` with `q = ρD ∂Z/∂y`; its
derivative is `(∂q/∂y) Φ_Z + q Φ_ZZ ∂Z/∂y`, i.e. `Φ_Z 𝒟_Z + ρD (∂Z/∂y)² Φ_ZZ` — the
identity used in (3.37) and in `flamelet_equation`. -/
theorem hasDerivAt_flux {Φ' Z q : ℝ → ℝ} {ΦZZ Zy qy y : ℝ}
    (hΦ' : HasDerivAt Φ' ΦZZ (Z y)) (hZ : HasDerivAt Z Zy y) (hq : HasDerivAt q qy y) :
    HasDerivAt (fun y => q y * Φ' (Z y)) (qy * Φ' (Z y) + q y * (ΦZZ * Zy)) y :=
  hq.mul (hΦ'.comp y hZ)

/-- Eqs. (3.59)–(3.61): with the diffusion thickness `ℓ_D = (D/a)^{1/2}` and
`(ΔZ)_F = |∇Z|_st ℓ_D`, the definition `χ_st = 2D|∇Z|²_st` gives
`(ΔZ)_F = (χ_st/(2a))^{1/2}`. -/
theorem deltaZ_F (D a g : ℝ) (ha : 0 < a) (hg : 0 ≤ g) :
    g * Real.sqrt (D / a) = Real.sqrt (chi D g / (2 * a)) := by
  have ha' := ha.ne'
  have e : chi D g / (2 * a) = g ^ 2 * (D / a) := by
    unfold chi
    field_simp_ring
  rw [e, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg]

end Flamelet

end PetersTC
