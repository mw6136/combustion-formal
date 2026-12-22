import LawCP.Basic

/-!
# Conservation equations and conserved scalars (Law, Sections 5.2–5.6)

Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).

The partial differential equations of Chapter 5 are linear in the operators `L(·)`, `L_D(·)`,
`L_λ(·)`, and `∇²`. Their algebraic content is formalized here for an arbitrary linear operator
`L : E →ₗ[ℝ] E` on a real vector space `E` of fields, so the results hold whatever the geometry.
One-dimensional calculus identities are stated with `HasDerivAt`.

## Main results

* `fick_from_stefan_maxwell` — equal binary diffusivities give Fick's law `Vᵢ = −D∇ln Yᵢ`,
  Eqs. (5.2.14)–(5.2.16).
* `stefan_maxwell_matrix_form` — the matrix form `AV = B` of the Stefan–Maxwell relations,
  Eq. (5.2.14), Problem 5.3.
* `low_mach_scaling` — `ρ₀u₀²/p₀ = γM₀²`, Eqs. (5.2.19)–(5.2.20).
* `enthalpy_flux_identity` — with Fick's law the enthalpy flux is `−ρD∇hˢ + λ(1/Le − 1)∇T`,
  Eqs. (5.3.6)–(5.3.8).
* `species_coupling`, `enthalpy_coupling`, `element_coupling`, `local_coupling`,
  `near_equidiffusion`, `expansion_orders`, `progress_variable` — conserved scalars for a linear
  transport operator, Section 5.4.
* `mixture_fraction_conserved`, `linear_in_mixture_fraction`, `coupling_vs_mixture_fraction`,
  `mixture_fraction_transform` — the mixture fraction, Section 5.4.5.
* `flux_jump`, `premixed_sheet_temperature`, `nonpremixed_sheet_temperature`,
  `nonpremixed_sheet_dimensional`, `nonpremixed_flame_enthalpy` — the reaction-sheet formulation
  and the flame temperatures, Section 5.5.
* `damkohler_forms`, `arrhenius_split`, `arrhenius_exponent`, `zeldovich_premixed`,
  `reaction_rate_scaled` — the nondimensional numbers and the scaled reaction rate, Section 5.6.
-/

noncomputable section

namespace LawCP
namespace Conservation

open Finset

/-! ### Diffusion velocities, Section 5.2.4.1 -/

/-- Eqs. (5.2.15)–(5.2.16): with equal binary diffusivities the Stefan–Maxwell relation is
`D gᵢ = A − Vᵢ` with `gᵢ = ∇ln Xᵢ` and `A = Σⱼ XⱼVⱼ` common to all species. Using
`Σ YᵢVᵢ = 0`, `Σ Yᵢ = 1`, `∇ln Xᵢ = ∇ln Yᵢ − ∇ln(Σ Yₖ/Wₖ)` (`gᵢ = yᵢ − s`, from Eq. (5.2.13)), and
`Σ Yᵢ yᵢ = Σ ∇Yᵢ = 0`, every species obeys Fick's law `Vᵢ = −D yᵢ = −D∇ln Yᵢ`. -/
theorem fick_from_stefan_maxwell {ι : Type*} (S : Finset ι) (D A s : ℝ) (Y V g y : ι → ℝ)
    (hSM : ∀ i ∈ S, D * g i = A - V i) (hYV : ∑ i ∈ S, Y i * V i = 0)
    (hY1 : ∑ i ∈ S, Y i = 1) (hg : ∀ i ∈ S, g i = y i - s) (hYy : ∑ i ∈ S, Y i * y i = 0) :
    ∀ i ∈ S, V i = -D * y i := by
  have hA : A = -D * s := by
    have h1 : ∑ i ∈ S, Y i * (D * g i) = ∑ i ∈ S, Y i * (A - V i) :=
      sum_congr rfl fun i hi => by rw [hSM i hi]
    have h2 : ∑ i ∈ S, Y i * (D * g i) = D * (∑ i ∈ S, Y i * y i) - D * s * ∑ i ∈ S, Y i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i hi => by rw [hg i hi]; ring
    have h3 : ∑ i ∈ S, Y i * (A - V i) = A * ∑ i ∈ S, Y i - ∑ i ∈ S, Y i * V i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h2, h3, hYy, hY1, hYV] at h1
    linarith
  intro i hi
  have := hSM i hi
  rw [hg i hi, hA] at this
  linarith

/-- Problem 5.3: `Σⱼ (Xⱼ/Dᵢⱼ)(Vⱼ − Vᵢ) = Σ_{j≠i} αᵢⱼVⱼ + αᵢᵢVᵢ` with `αᵢⱼ = Xⱼ/Dᵢⱼ` and
`αᵢᵢ = −Σ_{j≠i} Xⱼ/Dᵢⱼ`, so the Stefan–Maxwell relations (5.2.14) read `AV = B` with
`B = (∇ln Xᵢ)`. -/
theorem stefan_maxwell_matrix_form {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    (V : ι → ℝ) {i : ι} (hi : i ∈ S) :
    ∑ j ∈ S, c j * (V j - V i)
      = ∑ j ∈ S.erase i, c j * V j + (-∑ j ∈ S.erase i, c j) * V i := by
  rw [← add_sum_erase S _ hi, sub_self, mul_zero, zero_add, neg_mul, sum_mul, ← sub_eq_add_neg,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Problem 5.1, in the trace limit: if species `N` is the only one present (`X_N = Y_N = 1`,
`Xⱼ = Yⱼ = 0` otherwise), then `Σ YⱼVⱼ = 0` forces `V_N = 0`, and the Stefan–Maxwell relation for
species `i ≠ N` reduces to `∇ln Xᵢ = (V_N − Vᵢ)/D_{iN}`, i.e. `Vᵢ = −D_{iN}∇ln Xᵢ`. -/
theorem trace_species_diffusion {ι : Type*} [DecidableEq ι] (S : Finset ι) {i N : ι}
    (hN : N ∈ S) (X Y V : ι → ℝ) (Dcoef : ι → ℝ) (g : ℝ) (hD : Dcoef N ≠ 0)
    (hXN : X N = 1) (hYN : Y N = 1) (hX : ∀ j, j ≠ N → X j = 0) (hY : ∀ j, j ≠ N → Y j = 0)
    (hYV : ∑ j ∈ S, Y j * V j = 0) (hSM : g = ∑ j ∈ S, X j / Dcoef j * (V j - V i)) :
    V i = -Dcoef N * g := by
  have hVN : V N = 0 := by
    rw [sum_eq_single N (fun j _ hj => by rw [hY j hj, zero_mul]) (fun h => absurd hN h),
      hYN, one_mul] at hYV
    exact hYV
  rw [sum_eq_single N (fun j _ hj => by rw [hX j hj, zero_div, zero_mul])
    (fun h => absurd hN h), hXN, hVN] at hSM
  rw [hSM]
  field_simp_ring

/-! ### The isobaric approximation, Section 5.2.4.3 -/

/-- Eqs. (5.2.19)–(5.2.20): with `a₀² = γp₀/ρ₀` and `M₀ = u₀/a₀`, `ρ₀u₀²/p₀ = γM₀²`. -/
theorem low_mach_scaling {ρ0 u0 p0 γ a0 : ℝ} (hp : p0 ≠ 0) (hγ : γ ≠ 0)
    (ha2 : a0 ^ 2 = γ * p0 / ρ0) :
    ρ0 * u0 ^ 2 / p0 = γ * (u0 / a0) ^ 2 := by
  rw [div_pow, ha2]
  field_simp_ring

/-! ### Energy conservation with diffusive enthalpy flux, Section 5.3.2 -/

/-- Eqs. (5.3.6)–(5.3.8), componentwise along any direction: with Fick's law `YᵢVᵢ = −D∇Yᵢ`,
`∇hˢ = Σ hˢᵢ∇Yᵢ + c_p∇T`, and `Le = λ/(c_pρD)`, the enthalpy flux
`ρΣ Yᵢhˢᵢ Vᵢ − λ∇T` equals `−ρD∇hˢ + λ(1/Le − 1)∇T`. -/
theorem enthalpy_flux_identity {ι : Type*} (S : Finset ι) (ρ D lam cp GT Ghs : ℝ)
    (hs YV GY : ι → ℝ) (hD : ρ * D ≠ 0) (hl : lam ≠ 0)
    (hFick : ∀ i ∈ S, YV i = -D * GY i) (hGhs : Ghs = ∑ i ∈ S, hs i * GY i + cp * GT) :
    ρ * ∑ i ∈ S, hs i * YV i - lam * GT
      = -(ρ * D) * Ghs + lam * (1 / (lam / (cp * ρ * D)) - 1) * GT := by
  have h1 : ∑ i ∈ S, hs i * YV i = -D * ∑ i ∈ S, hs i * GY i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hFick i hi]; ring
  rw [h1, hGhs]
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hD
  have hD' : D ≠ 0 := right_ne_zero_of_mul hD
  field_simp_ring

/-! ### Conserved scalars for a linear transport operator, Section 5.4 -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Eqs. (5.4.6)–(5.4.10): if `L_D(Ỹᵢ) = L_D(Ỹⱼ) = wₙ` then `βᵢⱼ = Ỹᵢ − Ỹⱼ` satisfies
`L_D(βᵢⱼ) = 0`. -/
theorem species_coupling (L : E →ₗ[ℝ] E) {Yi Yj w : E} (hi : L Yi = w) (hj : L Yj = w) :
    L (Yi - Yj) = 0 := by
  rw [map_sub, hi, hj, sub_self]

/-- Eqs. (5.4.14)–(5.4.18): with `Le = 1`, `L(h̃ˢ) = (1 − 1/γ)dp̃/dt − wₙ` and `L(Ỹᵢ) = wₙ` give
`L(h̃ˢ + Ỹᵢ) = (1 − 1/γ)dp̃/dt`, which vanishes for an open flame. -/
theorem enthalpy_coupling (L : E →ₗ[ℝ] E) {h Yi w P : E} (hh : L h = P - w) (hi : L Yi = w) :
    L (h + Yi) = P := by
  rw [map_add, hh, hi, sub_add_cancel]

/-- Eqs. (5.4.36)–(5.4.38): if elements are conserved, `Σᵢ μᵢₖwᵢ = 0`, the element mass fraction
`Zₖ = Σᵢ μᵢₖYᵢ` satisfies `L_D(Zₖ) = 0` whenever `L_D(Yᵢ) = wᵢ`. -/
theorem element_coupling {ι : Type*} (S : Finset ι) (L : E →ₗ[ℝ] E) (μ : ι → ℝ) (Y w : ι → E)
    (hY : ∀ i ∈ S, L (Y i) = w i) (hcons : ∑ i ∈ S, μ i • w i = 0) :
    L (∑ i ∈ S, μ i • Y i) = 0 := by
  rw [map_sum]
  rw [← hcons]
  exact sum_congr rfl fun i hi => by rw [map_smul, hY i hi]

/-- Eqs. (5.4.25)–(5.4.28): in the reaction zone `∇²h̃ˢ = (c_p/λ)wₙ` and `∇²(Ỹᵢ/Leᵢ) = −(c_p/λ)wₙ`,
so the local coupling function `βᵢ = h̃ˢ + Ỹᵢ/Leᵢ` satisfies `∇²βᵢ = 0`. -/
theorem local_coupling (Δ : E →ₗ[ℝ] E) {h Yi w : E} {Le k : ℝ} (hh : Δ h = k • w)
    (hi : Δ ((1 / Le) • Yi) = -(k • w)) : Δ (h + (1 / Le) • Yi) = 0 := by
  rw [map_add, hh, hi]
  abel

/-- Eqs. (5.4.29)–(5.4.33): write the species operator as `L_λ + (1 − 1/Leᵢ)M` with
`M = ∇·((λ/c_p)∇)`. Then `L_λ(Ỹᵢ) = wₙ + (1/Leᵢ − 1)M(Ỹᵢ)` (Eq. (5.4.31)), and with
`L_λ(h̃ˢ) = −wₙ` the scalar `βᵢ = h̃ˢ + Ỹᵢ` satisfies `L_λ(βᵢ) = (1/Leᵢ − 1)M(Ỹᵢ)`
(Eq. (5.4.33)): nonequidiffusion acts as a source of the conserved scalar. -/
theorem near_equidiffusion (Llam M : E →ₗ[ℝ] E) {h Yi w : E} {Le : ℝ}
    (hY : Llam Yi + (1 - 1 / Le) • M Yi = w) (hh : Llam h = -w) :
    Llam Yi = w + (1 / Le - 1) • M Yi ∧ Llam (h + Yi) = (1 / Le - 1) • M Yi := by
  have e : (1 / Le - 1) • M Yi = -((1 - 1 / Le) • M Yi) := by
    rw [← neg_smul, neg_sub]
  have h1 : Llam Yi = w + (1 / Le - 1) • M Yi := by
    rw [e, ← hY]
    abel
  refine ⟨h1, ?_⟩
  rw [map_add, hh, h1]
  abel

/-- Eqs. (5.4.34)–(5.4.35), coefficient matching: if `a + δb = δc + δ²d` for every `δ`, then
`a = 0`, `b = c`, and `d = 0`. With `a = L_λ(βᵢ,₀)`, `b = L_λ(βᵢ,₁)`, `c = M(Ỹᵢ,₀)` this gives
`L_λ(βᵢ,₀) = 0` and `L_λ(βᵢ,₁) = ∇·[(λ/c_p)∇Ỹᵢ,₀]`. -/
theorem expansion_orders {a b c d : E} (h : ∀ δ : ℝ, a + δ • b = δ • c + δ ^ 2 • d) :
    a = 0 ∧ b = c ∧ d = 0 := by
  have h0 : a = 0 := by simpa using h 0
  have h1 : b = c + d := by simpa [h0] using h 1
  have hm : -b = -c + d := by simpa [h0] using h (-1)
  have hd : (2 : ℝ) • d = 0 := by
    rw [two_smul]
    calc d + d = (c + d) + (-c + d) := by abel
      _ = b + -b := by rw [hm, h1]
      _ = 0 := by abel
  have hd0 : d = 0 := by
    rcases smul_eq_zero.mp hd with h2 | h2
    · norm_num at h2
    · exact h2
  exact ⟨h0, by rw [h1, hd0, add_zero], hd0⟩

/-- Eqs. (5.4.55)–(5.4.56): with `Y_P = c Y_{P,b}`, `L_D(Y_P) = wₙ` gives
`L_D(c) = wₙ/Y_{P,b}`. -/
theorem progress_variable (L : E →ₗ[ℝ] E) {c w : E} {YPb : ℝ} (hY : YPb ≠ 0)
    (h : L (YPb • c) = w) : L c = (1 / YPb) • w := by
  rw [← h, map_smul, smul_smul, one_div, inv_mul_cancel₀ hY, one_smul]

/-- Eq. (5.4.40): the mixture fraction `Z = (β − β_{B−})/(β_{B+} − β_{B−})` satisfies
`L_D(Z) = 0`; constants are annihilated because of continuity, `L_D(1) = ∂ρ/∂t + ∇·(ρv) = 0`. -/
theorem mixture_fraction_conserved (L : E →ₗ[ℝ] E) (one β : E) (bm bp : ℝ)
    (h1 : L one = 0) (hβ : L β = 0) :
    L ((1 / (bp - bm)) • (β - bm • one)) = 0 := by
  rw [map_smul, map_sub, map_smul, h1, hβ, smul_zero, sub_zero, smul_zero]

/-- Eq. (5.4.42): any `c₁ + c₂Z` (with `L_D(Z) = 0` and `L_D(1) = 0`) is a solution, as needed for
coupling functions such as `β_{i,F} = Ỹᵢ − Ỹ_F` with `L_D(β_{i,F}) = 0` (5.4.41). -/
theorem linear_in_mixture_fraction (L : E →ₗ[ℝ] E) (one Z : E) (c1 c2 : ℝ)
    (h1 : L one = 0) (hZ : L Z = 0) : L (c1 • one + c2 • Z) = 0 := by
  rw [map_add, map_smul, map_smul, h1, hZ, smul_zero, smul_zero, add_zero]

end Linear

/-- Eqs. (5.4.42)–(5.4.48): a coupling function linear in `Z` is fixed by its boundary values at
`Z = 0` (`B−`) and `Z = 1` (`B+`): `f(Z) = f(0) + (f(1) − f(0))Z`. With `Ỹ_{F,B+} = 0` and
`Ỹ_{O,B−} = 0` this gives `Ỹᵢ − Ỹ_F = (Ỹ_{i,B−} − Ỹ_{F,B−}) + (Ỹ_{F,B−} + Ỹ_{i,B+} − Ỹ_{i,B−})Z`
(Eq. (5.4.43)), `Ỹ_O − Ỹ_F = −Ỹ_{F,B−} + (Ỹ_{F,B−} + Ỹ_{O,B+})Z` (Eq. (5.4.44)), and, for frozen
flow, `Ỹ_F = Ỹ_{F,B−}(1 − Z)`, `Ỹ_O = Ỹ_{O,B+}Z` (Eq. (5.4.48)). -/
theorem coupling_vs_mixture_fraction {c1 c2 f0 f1 : ℝ} (h0 : c1 + c2 * 0 = f0)
    (h1 : c1 + c2 * 1 = f1) (Z : ℝ) : c1 + c2 * Z = f0 + (f1 - f0) * Z := by
  have e1 : c1 = f0 := by linarith
  have e2 : c2 = f1 - f0 := by linarith
  rw [e1, e2]

/-- Eq. (5.4.43) in the book's form. -/
theorem mixture_fraction_species {YiBm YFBm YiBp Z : ℝ} :
    (YiBm - YFBm) + ((YiBp - 0) - (YiBm - YFBm)) * Z
      = (YiBm - YFBm) + (YFBm + YiBp - YiBm) * Z := by
  ring

/-- Eqs. (5.4.49)–(5.4.52), the diffusion term of the energy equation (5.4.49) in mixture-fraction
form, Eq. (5.4.51) in one dimension: if `h̃ˢ = H(Z(z))`, then
`d/dz(ρD dh̃ˢ/dz) = ρD (dZ/dz)² H''(Z) + H'(Z) d/dz(ρD dZ/dz)`. With `L_D(Z) = 0` the last term is
convective by the mixture-fraction equation (5.4.52) and cancels against the convection of
`h̃ˢ` (the expansion (5.4.50)), leaving `ρD|∇Z|² ∂²h̃ˢ/∂Z²` in
Eq. (5.4.53). -/
theorem mixture_fraction_transform {H' H'' Z Z' k : ℝ → ℝ} {f' z : ℝ}
    (hH : HasDerivAt H' (H'' (Z z)) (Z z)) (hZ : HasDerivAt Z (Z' z) z)
    (hf : HasDerivAt (fun y => k y * Z' y) f' z) :
    HasDerivAt (fun y => k y * (H' (Z y) * Z' y))
      (k z * Z' z ^ 2 * H'' (Z z) + H' (Z z) * f') z := by
  have e : (fun y => k y * (H' (Z y) * Z' y)) = fun y => (H' ∘ Z) y * (k y * Z' y) := by
    funext y
    simp only [Function.comp_apply]
    ring
  rw [e]
  exact ((hH.comp z hZ).mul hf).congr_deriv (by simp only [Function.comp_apply]; ring)

/-! ### Reaction-sheet formulation, Section 5.5 -/

/-- Eqs. (5.5.1)–(5.5.7): subtracting the species equation (5.5.3) from (5.5.2) (with (5.5.1) the
energy equation) removes the reaction term. If the total flux `G` of `Ỹᵢ − Ỹⱼ` has no source across
the reaction zone (zero derivative on `[n⁻, n⁺]`), it takes the same value on both sides; if moreover the
convective parts are continuous, the jumps of the diffusive fluxes are equal. -/
theorem flux_jump {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G 0 x)
    {convA convB diffiA diffiB diffjA diffjB : ℝ}
    (hA : G a = convA - (diffiA - diffjA)) (hB : G b = convB - (diffiB - diffjB))
    (hconv : convA = convB) :
    diffiB - diffiA = diffjB - diffjA := by
  have h := eq_of_hasDerivAt_zero hab hG
  rw [hA, hB, hconv] at h
  linarith

/-- Eqs. (5.5.19)–(5.5.22), premixed reaction sheet: on the reactant side
`h̃ˢ = h̃ˢ_f + c₂Ỹ_F` (Ỹ_F = 0 at the sheet), so `h̃ˢ' = c₂Ỹ_F'`; the energy jump (5.5.13) with an
adiabatic downstream and `Le = 1`, `k Ỹ_F' = 0 − k h̃ˢ'`, forces `c₂ = −1`, and the flame
temperature is the adiabatic flame temperature `h̃ˢ_f = h̃ˢ_u + Ỹ_{F,u}`. -/
theorem premixed_sheet_temperature {hu hf YFu c2 k YF' h' : ℝ} (hk : k ≠ 0) (hY' : YF' ≠ 0)
    (hlin : hu = hf + c2 * YFu) (hgrad : h' = c2 * YF') (hjump : k * YF' = 0 - k * h') :
    hf = hu + YFu := by
  have h1 : k * YF' * (1 + c2) = 0 := by linear_combination hjump - k * hgrad
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (mul_ne_zero hk hY')
  · have : c2 = -1 := by linarith
    rw [this] at hlin
    linarith

/-- Eqs. (5.5.23)–(5.5.26) and Problem 5.6, nonpremixed reaction sheet: on the fuel side
`h̃ˢ = h̃ˢ_f − ((h̃ˢ_f − h̃ˢ_{B−})/Ỹ_{F,B−})Ỹ_F`, on the oxidizer side
`h̃ˢ = h̃ˢ_f − ((h̃ˢ_f − h̃ˢ_{B+})/Ỹ_{O,B+})Ỹ_O`. With unity Lewis numbers on each side but possibly
different diffusivities `k_F = (ρD)⁻ = (λ/c_p)⁻` and `k_O = (ρD)⁺ = (λ/c_p)⁺`, the jump relations
(5.5.13)–(5.5.14) give `(h̃ˢ_f − h̃ˢ_{B−})/Ỹ_{F,B−} + (h̃ˢ_f − h̃ˢ_{B+})/Ỹ_{O,B+} = 1`: the flame
temperature is the adiabatic one even if `λ⁺ ≠ λ⁻` and `(ρD)⁺ ≠ (ρD)⁻`. -/
theorem nonpremixed_sheet_temperature {hf hBm hBp YFBm YOBp kF kO YF' YO' hm' hp' : ℝ}
    (hkF : kF ≠ 0) (hY' : YF' ≠ 0)
    (hm : hm' = -((hf - hBm) / YFBm) * YF') (hp : hp' = -((hf - hBp) / YOBp) * YO')
    (hjF : kF * YF' = -(kO * YO')) (hjE : kF * YF' = kO * hp' - kF * hm') :
    (hf - hBm) / YFBm + (hf - hBp) / YOBp = 1 := by
  subst hm hp
  have h1 : kF * YF' * (1 - ((hf - hBm) / YFBm + (hf - hBp) / YOBp)) = 0 := by
    linear_combination hjE - ((hf - hBp) / YOBp) * hjF
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (mul_ne_zero hkF hY')
  · linarith

/-- Eqs. (5.5.26)–(5.5.28) in dimensional form: with `h̃ˢ = hˢ/(Y_{F,B−}q_c)`, `Ỹ_{F,B−} = 1`, and
`Ỹ_{O,B+} = Y_{O,B+}/(σ_O Y_{F,B−})`,
`Y_{F,B−}q_c = (hˢ_f − hˢ_{B−}) + φ*(hˢ_f − hˢ_{B+})` with `φ* = σ_O Y_{F,B−}/Y_{O,B+}`. -/
theorem nonpremixed_sheet_dimensional {hf hBm hBp YF YO σO q : ℝ} (hYF : YF ≠ 0)
    (hYO : YO ≠ 0) (hq : q ≠ 0)
    (h : (hf / (YF * q) - hBm / (YF * q)) / 1 + (hf / (YF * q) - hBp / (YF * q)) / (YO / (σO * YF))
      = 1) :
    YF * q = (hf - hBm) + YF / YO * σO * (hf - hBp) := by
  have key : (hf - hBm) + YF / YO * σO * (hf - hBp) = YF * q *
      ((hf / (YF * q) - hBm / (YF * q)) / 1
        + (hf / (YF * q) - hBp / (YF * q)) / (YO / (σO * YF))) := by
    field_simp_ring
  rw [h, mul_one] at key
  linarith

/-- Eqs. (5.5.27)–(5.5.30): solving for the flame enthalpy,
`hˢ_f = (hˢ_{B−} + φ* hˢ_{B+} + Y_{F,B−}q_c)/(1 + φ*)`, i.e., with the normalized equivalence ratio
`Φ* = φ*/(1 + φ*)`, `hˢ_f = (1 − Φ*)(hˢ_{B−} + Y_{F,B−}q_c) + Φ* hˢ_{B+}`. -/
theorem nonpremixed_flame_enthalpy {hf hBm hBp YFq φs : ℝ} (hφ : 0 ≤ φs)
    (h : YFq = (hf - hBm) + φs * (hf - hBp)) :
    hf = (hBm + φs * hBp + YFq) / (1 + φs) ∧
      hf = (1 - φs / (1 + φs)) * (hBm + YFq) + φs / (1 + φs) * hBp := by
  have h1 : 1 + φs ≠ 0 := by positivity
  have e1 : hf = (hBm + φs * hBp + YFq) / (1 + φs) := by
    rw [eq_div_iff h1]
    linarith
  refine ⟨e1, ?_⟩
  rw [e1]
  field_simp_ring

/-! ### Nondimensional numbers, Section 5.6 -/

/-- Eqs. (5.6.9a)–(5.6.9b): `Da_C = ℓ₀²B_C/(λ/c_p) = (ℓ₀²/(λ/(c_pρ₀)))/(ρ₀/B_C)`, the ratio of the
diffusion time to the collision time. -/
theorem damkohler_forms {l B lam cp ρ : ℝ} (hl : lam ≠ 0) (hρ : ρ ≠ 0) :
    l ^ 2 * B / (lam / cp) = l ^ 2 / (lam / (cp * ρ)) / (ρ / B) := by
  field_simp_ring

/-- Eqs. (5.6.12)–(5.6.14): with `Ar = T̃_a/T̃_max` and `Da = Da_C e^{−Ar}`,
`Da_C e^{−T̃_a/T̃} = Da · e^{Ar(1 − T̃_max/T̃)}`. -/
theorem arrhenius_split {DaC Ta Tmax T : ℝ} (hmax : Tmax ≠ 0) (hT : T ≠ 0) :
    DaC * Real.exp (-Ta / T)
      = DaC * Real.exp (-(Ta / Tmax)) * Real.exp (Ta / Tmax * (1 - Tmax / T)) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp_ring

/-- Eqs. (5.6.15)–(5.6.16): with `Ze = Ar/T̃_max`, the Arrhenius exponent is exactly
`Ar(1 − T̃_max/T̃) = −Ze (T̃_max − T̃)(T̃_max/T̃)`, so it is `O(1)` only where
`T̃_max − T̃ = O(Ze⁻¹)`. -/
theorem arrhenius_exponent {Ar Tmax T : ℝ} (hmax : Tmax ≠ 0) (hT : T ≠ 0) :
    Ar * (1 - Tmax / T) = -(Ar / Tmax) * (Tmax - T) * (Tmax / T) := by
  field_simp_ring

/-- Eqs. (5.6.16)–(5.6.17), premixed flames: with `T̃_b − T̃_u = 1` and `α = T̃_u/T̃_b`,
`T̃_b = 1/(1 − α)`, `T̃_u = α/(1 − α)`, and `Ze = Ar/T̃_b = (1 − α)Ar`. -/
theorem zeldovich_premixed {Tb Tu α Ar : ℝ} (hTb : Tb ≠ 0) (h1 : Tb - Tu = 1)
    (hα : α = Tu / Tb) :
    Tb = 1 / (1 - α) ∧ Tu = α / (1 - α) ∧ Ar / Tb = (1 - α) * Ar := by
  have h1α : 1 - α = 1 / Tb := by
    rw [hα]
    field_simp
    linarith
  have hne : 1 - α ≠ 0 := by
    rw [h1α]
    exact one_div_ne_zero hTb
  refine ⟨?_, ?_, ?_⟩
  · rw [h1α, one_div_one_div]
  · rw [h1α, hα]
    field_simp_ring
  · rw [h1α]
    field_simp_ring

/-- Eqs. (5.6.3)–(5.6.4): with `T = (Y_{F,B}q_c/c_p)T̃` and the molar concentrations
`c_O = p W̄ σ_O Y_{F,B}Ỹ_O/(R°T W_O)`, `c_F = p W̄ Y_{F,B}Ỹ_F/(R°T W_F)`, the scaled rate
`(Bν_F W_F/Y_{F,B}) c_O^{ν_O} c_F^{ν_F} T^α` equals `B_C Ỹ_O^{ν_O} Ỹ_F^{ν_F} T̃^{α − (ν_F + ν_O)}`
with the density-weighted collision factor `B_C` of Eq. (5.6.4). -/
theorem reaction_rate_scaled {A YFB q cp σO pW R WO WF νO νF α YtO YtF Tt : ℝ}
    (hYFB : 0 < YFB) (hq : 0 < q) (hcp : 0 < cp) (hσ : 0 < σO) (hpW : 0 < pW) (hR : 0 < R)
    (hWO : 0 < WO) (hWF : 0 < WF) (hYO : 0 < YtO) (hYF : 0 < YtF) (hT : 0 < Tt) :
    A * (pW * (σO * YFB * YtO) / (R * (YFB * q / cp * Tt) * WO)) ^ νO
        * (pW * (YFB * YtF) / (R * (YFB * q / cp * Tt) * WF)) ^ νF * (YFB * q / cp * Tt) ^ α
      = A * (σO * pW / (R * WO) / (q / cp)) ^ νO * (pW / (R * WF) / (q / cp)) ^ νF
          * (YFB * q / cp) ^ α * YtO ^ νO * YtF ^ νF * Tt ^ (α - (νF + νO)) := by
  have hO : pW * (σO * YFB * YtO) / (R * (YFB * q / cp * Tt) * WO)
      = σO * pW / (R * WO) / (q / cp) * YtO * Tt⁻¹ := by
    field_simp_ring
  have hF : pW * (YFB * YtF) / (R * (YFB * q / cp * Tt) * WF)
      = pW / (R * WF) / (q / cp) * YtF * Tt⁻¹ := by
    field_simp_ring
  have hKO : 0 < σO * pW / (R * WO) / (q / cp) := by positivity
  have hKF : 0 < pW / (R * WF) / (q / cp) := by positivity
  have hK : 0 < YFB * q / cp := by positivity
  rw [hO, hF, Real.mul_rpow (mul_pos hKO hYO).le (inv_pos.mpr hT).le,
    Real.mul_rpow hKO.le hYO.le, Real.mul_rpow (mul_pos hKF hYF).le (inv_pos.mpr hT).le,
    Real.mul_rpow hKF.le hYF.le, Real.mul_rpow hK.le hT.le, Real.inv_rpow hT.le,
    Real.inv_rpow hT.le]
  have hsplit : Tt ^ (α - (νF + νO)) = Tt ^ α * (Tt ^ νO)⁻¹ * (Tt ^ νF)⁻¹ := by
    rw [Real.rpow_sub hT, Real.rpow_add hT]
    field_simp_ring
  rw [hsplit]
  ring

end Conservation
end LawCP
