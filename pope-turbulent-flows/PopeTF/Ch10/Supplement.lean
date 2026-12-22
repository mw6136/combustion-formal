import PopeTF.Ch10.ViscosityModels

/-!
# Turbulent-viscosity models: further relations (Pope, Chapters 8 and 10)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Further relations of Chapter 10: the turbulent viscosity and diffusivity as products of
velocity, length and time scales, the kinetic-theory viscosity and the ratio of molecular to
flow time scales, uniform-viscosity and mixing-length models of free shear flows, the model `k`
and `ε` equations and their consequences for one-equation and `k–ε` models in simple shear, in
channel flow, at turbulent fronts and in the self-similar mixing layer, the RNG constants, and
the Spalart–Allmaras equation.

## Main results

* `shearStress` — in simple shear `⟨uv⟩ = −ν_T∂⟨U⟩/∂y` with `ν_T = u*ℓ*`, Eqs. (8.1),
  (10.2)–(10.3) and (10.31).
* `kineticViscosity` — the kinetic-theory viscosity `ν ≈ ½C̄λ`, Eqs. (10.6)–(10.7).
* `gradientFlux`, `prandtl_from_scales` — the gradient-diffusion hypothesis `⟨uφ⟩ = −Γ_T∇⟨φ⟩`
  with `Γ_T = u*²T*` (Eqs. (10.9)–(10.11)), and the turbulent Prandtl number
  `ν_T/Γ_T = ℓ*/(u*T*)` (Eqs. (10.3) and (10.11)).
* `mixing_length_layer` — with `ℓ_m = αδ` the Reynolds equation becomes
  `∂⟨U⟩/∂t = 2α²δ²(∂⟨U⟩/∂y)(∂²⟨U⟩/∂y²)`, Eqs. (10.19), (10.22)–(10.23).
* `kFlux`, `kEquationRHS`, `epsSourceStd` — the gradient-diffusion flux `T′ = −(ν_T/σ_k)∇k` and
  the model `k` equation (Eqs. (10.40)–(10.41)), and the source `C_ε1Pε/k − C_ε2ε²/k` of the
  standard dissipation equation (Eq. (10.53)).
* `one_equation_scale` — in the one-equation model `ck^{1/2} = ℓ_mS(P/ε)^{−1/2}`,
  Eqs. (10.44)–(10.46).
* `kEps_shear_stress` — in the `k–ε` model `(|⟨uv⟩|/k)² = C_μP/ε`, Eqs. (10.47)–(10.48).
* `channelKResidual` — the model `k` equation for fully developed channel flow, Eq. (10.69).
* `frontResiduals`, `frontSolution`, `front_viscosity` — the `k–ε` equations at a turbulent front
  (Eqs. (10.76)–(10.77)) and their power-law solutions `k = k₀(x/δ₀)^p`, `ε = ε₀(x/δ₀)^q`, for
  which `ν_T ∝ (x/δ₀)^{2p−q}` (Eqs. (10.78)–(10.79)), Exercise 10.10.
* `mixingLayerResiduals`, `mixingLayerScaled`, `mixingLayerSimilarityResiduals`,
  `mixing_layer_time_derivs`, `mixing_layer_space_derivs`, `mixing_layer_similarity` — the
  `k–ε` equations of the temporal mixing layer, the similarity variables, and the derivation of
  the similarity equations, Exercise 10.11, Eqs. (10.85)–(10.89).
* `edge_variable` — the distance from the edge `x ≡ ξ_e − ξ`, Eqs. (10.90)–(10.91).
* `rngConstants`, `rng_difference` — the RNG constants, with `C_ε2 − C_ε1 = 0.26`, Eq. (10.92).
* `nuT_growth` — in homogeneous shear `dν_T/dt = c_b1ν_TΩ`, whose solution grows exponentially,
  Eq. (10.101).

## Implementation notes

Model specifications are definitions; their consequences are theorems.
-/

noncomputable section

namespace PopeTF.Ch10

open Real

/-- Eqs. (8.1), (10.2)–(10.3) and (10.31): in simple shear `⟨uv⟩ = −ν_T∂⟨U⟩/∂y`, with the
turbulent viscosity the product of velocity and length scales, `ν_T = u*ℓ*`. -/
def shearStress (u ℓ dUdy : ℝ) : ℝ := -(u * ℓ) * dUdy

/-- Eqs. (10.6)–(10.7): the Newtonian stress law `−(τᵢⱼ + Pδᵢⱼ)/ρ = −2νSᵢⱼ`, with the kinetic-theory
viscosity `ν ≈ ½C̄λ` (mean molecular speed `C̄`, mean free path `λ`). -/
def kineticViscosity (Cbar lam : ℝ) : ℝ := 1 / 2 * Cbar * lam

/-- Eqs. (10.8) and (10.16): the ratio of molecular to flow time scales `(λ/L)(C̄/U)⁻¹`, of order
`Kn Ma`. -/
def molecularScaleRatio (lam L U Cbar : ℝ) : ℝ := lam / L * (U / Cbar)

/-- Eqs. (10.9)–(10.11): the gradient-diffusion hypothesis `⟨uφ⟩ = −Γ_T∇⟨φ⟩` (10.9), in simple shear
`⟨vφ⟩ = −Γ_T∂⟨φ⟩/∂y` (10.10), with `Γ_T = u*²T*` (10.11). -/
def gradientFlux (u T : ℝ) (dφ : Vec) : Vec := fun i => -(u ^ 2 * T) * dφ i

/-- Eqs. (10.3) and (10.11): with `ν_T = u*ℓ*` and `Γ_T = u*²T*`, the turbulent Prandtl number is
`ν_T/Γ_T = ℓ*/(u*T*)`. -/
theorem prandtl_from_scales (u ℓ T : ℝ) (hu : u ≠ 0) (hT : T ≠ 0) :
    u * ℓ / (u ^ 2 * T) = ℓ / (u * T) := by
  field_ring

/-- Eq. (10.18): the uniform turbulent viscosity for a planar free shear flow,
`ν_T = U₀(x)δ(x)/R_T`. -/
def uniformViscosity (U0 δ RT : ℝ) : ℝ := U0 * δ / RT

/-- Eqs. (10.19), (10.22)–(10.23): with the mixing length `ℓ_m = αδ`, `⟨uv⟩ = −ℓ_m²(∂⟨U⟩/∂y)²` (for
`∂⟨U⟩/∂y > 0`), so the Reynolds equation `∂⟨U⟩/∂t = −∂⟨uv⟩/∂y` becomes
`∂⟨U⟩/∂t = 2α²δ²(∂⟨U⟩/∂y)(∂²⟨U⟩/∂y²)`. -/
theorem mixing_length_layer (α δ : ℝ) (Uy : ℝ → ℝ) (Uyy y : ℝ) (h : HasDerivAt Uy Uyy y) :
    HasDerivAt (fun y => α ^ 2 * δ ^ 2 * Uy y ^ 2) (2 * α ^ 2 * δ ^ 2 * Uy y * Uyy) y := by
  have h2 := (h.pow 2).const_mul (α ^ 2 * δ ^ 2)
  refine h2.congr_deriv ?_
  field_ring

/-- Eqs. (10.40)–(10.41): the gradient-diffusion flux of kinetic energy `T′ = −(ν_T/σ_k)∇k` and the
model k equation `D̄k/D̄t = ∇·((ν_T/σ_k)∇k) + P − ε` (right-hand side, given the divergence `D`). -/
def kFlux (νT σk : ℝ) (dk : Vec) : Vec := fun i => -(νT / σk) * dk i

/-- Eq. (10.41): the right-hand side of the model k equation. -/
def kEquationRHS (D P ε : ℝ) : ℝ := D + P - ε

/-- Eqs. (10.44)–(10.46): for the one-equation model `ν_T = ck^{1/2}ℓ_m` with `ε = c³k^{3/2}/ℓ_m`
and `P = ν_TS²`, one has `(ck^{1/2})²(P/ε) = (ℓ_mS)²`, i.e. `ck^{1/2} = ℓ_mS(P/ε)^{−1/2}`. -/
theorem one_equation_scale (c kh ℓ S : ℝ) (hc : c ≠ 0) (hk : kh ≠ 0) :
    (c * kh) ^ 2 * (c * kh * ℓ * S ^ 2 / (c ^ 3 * kh ^ 3 / ℓ)) = (ℓ * S) ^ 2 := by
  field_ring

/-- Eqs. (10.47)–(10.48): in the k–ε model `ν_T = C_μk²/ε`, `|⟨uv⟩| = ν_TS` and `P = ν_TS²` give
`(|⟨uv⟩|/k)² = C_μP/ε`. -/
theorem kEps_shear_stress (Cμ k ε S : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    (Cμ * k ^ 2 / ε * S / k) ^ 2 = Cμ * (Cμ * k ^ 2 / ε * S ^ 2) / ε := by
  field_ring

/-- Eq. (10.53): the source of the standard model dissipation equation,
`C_ε1Pε/k − C_ε2ε²/k`. -/
def epsSourceStd (Cε1 Cε2 P ε k : ℝ) : ℝ := Cε1 * P * ε / k - Cε2 * ε ^ 2 / k

/-- Eq. (10.63): the overly simple specification `ω = S/β`. -/
def omegaSimple (S β : ℝ) : ℝ := S / β

/-- Eq. (10.69): the model `k` equation for fully developed channel flow,
`0 = d(ν_T/σ_k dk/dy)/dy + P − ε`, as a residual (given the diffusion term `Dk`). -/
def channelKResidual (Dk P ε : ℝ) : ℝ := Dk + P - ε

/-- Exercise 10.10, Eqs. (10.76)–(10.77): the `k–ε` equations for a statistically stationary
one-dimensional flow without turbulence production (a turbulent front),
`U₀ dk/dx = d(ν_T/σ_k dk/dx)/dx − ε` and `U₀ dε/dx = d(ν_T/σ_ε dε/dx)/dx − C_ε2ε²/k`, as
residuals (given the derivatives `dkdx`, `dεdx` and the diffusion terms `Dk`, `Dε`). -/
def frontResiduals (U0 dkdx dεdx Dk Dε Cε2 k ε : ℝ) : ℝ × ℝ :=
  (U0 * dkdx - (Dk - ε), U0 * dεdx - (Dε - Cε2 * ε ^ 2 / k))

/-- Eqs. (10.78)–(10.79): the power-law front solutions `k = k₀(x/δ₀)^p`, `ε = ε₀(x/δ₀)^q`. -/
def frontSolution (k0 ε0 δ0 p q x : ℝ) : ℝ × ℝ := (k0 * (x / δ0) ^ p, ε0 * (x / δ0) ^ q)

/-- Eqs. (10.78)–(10.79): for the front solutions `ν_T = C_μk²/ε ∝ (x/δ₀)^{2p−q}`. -/
theorem front_viscosity (Cμ k0 ε0 δ0 p q x : ℝ) (hx : 0 < x / δ0) (hε : ε0 ≠ 0) :
    Cμ * (k0 * (x / δ0) ^ p) ^ 2 / (ε0 * (x / δ0) ^ q) = Cμ * k0 ^ 2 / ε0 * (x / δ0) ^ (2 * p - q) := by
  have h1 : ((x / δ0) ^ p) ^ 2 = (x / δ0) ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have h2 : (x / δ0) ^ (2 * p - q) = (x / δ0) ^ (2 * p) / (x / δ0) ^ q := Real.rpow_sub hx _ _
  have hq : (x / δ0) ^ q ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [h2, mul_pow, h1]
  field_ring

/-- Exercise 10.11, Eqs. (10.85)–(10.86): the `k–ε` model equations applied to the temporal
mixing layer, `∂k/∂t = ∂(C_μk²/(σ_kε) ∂k/∂y)/∂y − ε(1 − P/ε)` and
`∂ε/∂t = ∂(C_μk²/(σ_εε) ∂ε/∂y)/∂y − (ε²/k)(C_ε2 − C_ε1P/ε)`, as residuals (given the time
derivatives `dkdt`, `dεdt`, the diffusion terms `Dk`, `Dε` and `Pe = P/ε`). -/
def mixingLayerResiduals (dkdt dεdt Dk Dε Cε1 Cε2 Pe k ε : ℝ) : ℝ × ℝ :=
  (dkdt - (Dk - ε * (1 - Pe)), dεdt - (Dε - ε ^ 2 / k * (Cε2 - Cε1 * Pe)))

/-- Eq. (10.87): the self-similar mixing-layer variables `k̂(ξ) = k/U_s²`, `ε̂(ξ) = εδ/U_s³`, at
`ξ = y/δ`. -/
def mixingLayerScaled (k ε δ Us : ℝ) : ℝ × ℝ := (k / Us ^ 2, ε * δ / Us ^ 3)

/-- Exercise 10.11, Eqs. (10.88)–(10.89): the similarity equations of the temporal mixing layer,
`−Sξ dk̂/dξ = d(C_μk̂²/(σ_kε̂) dk̂/dξ)/dξ − ε̂(1 − P/ε)` and
`−S(ε̂ + ξ dε̂/dξ) = d(C_μk̂²/(σ_εε̂) dε̂/dξ)/dξ − (ε̂²/k̂)(C_ε2 − C_ε1P/ε)`, as residuals (given
`dkh = dk̂/dξ`, `dεh = dε̂/dξ`, the diffusion terms `Dk`, `Dε` and `Pe = P/ε`). -/
def mixingLayerSimilarityResiduals (S ξ dkh dεh Dk Dε Cε1 Cε2 Pe kh εh : ℝ) : ℝ × ℝ :=
  (-(S * ξ * dkh) - (Dk - εh * (1 - Pe)),
    -(S * (εh + ξ * dεh)) - (Dε - εh ^ 2 / kh * (Cε2 - Cε1 * Pe)))

/-- Exercise 10.11, Eqs. (10.85)–(10.89), the time derivatives: with the similarity variables
(10.87), `k = U_s²k̂(ξ)` and `ε = U_s³ε̂(ξ)/δ` at `ξ = y/δ(t)`, and the spreading rate
`S = U_s⁻¹dδ/dt`, the time derivatives at fixed `y` are `∂k/∂t = −(U_s³/δ)Sξ dk̂/dξ` and
`∂ε/∂t = −(U_s⁴/δ²)S(ε̂ + ξ dε̂/dξ)`: `U_s³/δ` and `U_s⁴/δ²` times the left-hand sides of
(10.88)–(10.89). -/
theorem mixing_layer_time_derivs (K E δ : ℝ → ℝ) (dK dE Us S y t : ℝ) (hδ : δ t ≠ 0)
    (hd : HasDerivAt δ (S * Us) t) (hK : HasDerivAt K dK (y / δ t))
    (hE : HasDerivAt E dE (y / δ t)) :
    HasDerivAt (fun t => Us ^ 2 * K (y / δ t)) (-(Us ^ 3 / δ t) * (S * (y / δ t) * dK)) t ∧
      HasDerivAt (fun t => Us ^ 3 * E (y / δ t) / δ t)
        (-(Us ^ 4 / δ t ^ 2) * (S * (E (y / δ t) + y / δ t * dE))) t := by
  have hξ : HasDerivAt (fun t => y / δ t) (-(y * (S * Us)) / δ t ^ 2) t := by
    refine ((hasDerivAt_const t y).div hd hδ).congr_deriv ?_
    ring
  have hKc : HasDerivAt (fun t => K (y / δ t)) (dK * (-(y * (S * Us)) / δ t ^ 2)) t :=
    hK.comp t hξ
  have hEc : HasDerivAt (fun t => E (y / δ t)) (dE * (-(y * (S * Us)) / δ t ^ 2)) t :=
    hE.comp t hξ
  constructor
  · refine (hKc.const_mul (Us ^ 2)).congr_deriv ?_
    field_ring
  · refine ((hEc.const_mul (Us ^ 3)).div hd hδ).congr_deriv ?_
    field_ring

/-- Exercise 10.11, Eqs. (10.85)–(10.89), the diffusion terms: with `k = U_s²k̂(ξ)` and
`ε = U_s³ε̂(ξ)/δ` at `ξ = y/δ` (10.87), at a fixed time, `∂k/∂y = (U_s²/δ) dk̂/dξ` and
`∂ε/∂y = (U_s³/δ²) dε̂/dξ`; so at every `y` the fluxes are `C_μk²/(σ_kε) ∂k/∂y = U_s³Ĝ_k(ξ)` and
`C_μk²/(σ_εε) ∂ε/∂y = (U_s⁴/δ)Ĝ_ε(ξ)`, with the similarity fluxes
`Ĝ_k = C_μk̂²/(σ_kε̂) dk̂/dξ` and `Ĝ_ε = C_μk̂²/(σ_εε̂) dε̂/dξ`, and the diffusion terms of
(10.85)–(10.86), their `y`-derivatives, are `U_s³/δ` and `U_s⁴/δ²` times the diffusion terms
`dĜ_k/dξ`, `dĜ_ε/dξ` of (10.88)–(10.89). -/
theorem mixing_layer_space_derivs (K E Gk Ge : ℝ → ℝ) (dK dE dGk dGe Cμ σk σe Us δ y : ℝ)
    (hδ : δ ≠ 0) (hU : Us ≠ 0) (hσk : σk ≠ 0) (hσe : σe ≠ 0) (hE0 : E (y / δ) ≠ 0)
    (hK : HasDerivAt K dK (y / δ)) (hE : HasDerivAt E dE (y / δ))
    (hGk : HasDerivAt Gk dGk (y / δ)) (hGe : HasDerivAt Ge dGe (y / δ)) :
    HasDerivAt (fun y => Us ^ 2 * K (y / δ)) (Us ^ 2 / δ * dK) y ∧
      HasDerivAt (fun y => Us ^ 3 * E (y / δ) / δ) (Us ^ 3 / δ ^ 2 * dE) y ∧
      Cμ * (Us ^ 2 * K (y / δ)) ^ 2 / (σk * (Us ^ 3 * E (y / δ) / δ)) * (Us ^ 2 / δ * dK)
        = Us ^ 3 * (Cμ * K (y / δ) ^ 2 / (σk * E (y / δ)) * dK) ∧
      Cμ * (Us ^ 2 * K (y / δ)) ^ 2 / (σe * (Us ^ 3 * E (y / δ) / δ)) * (Us ^ 3 / δ ^ 2 * dE)
        = Us ^ 4 / δ * (Cμ * K (y / δ) ^ 2 / (σe * E (y / δ)) * dE) ∧
      HasDerivAt (fun y => Us ^ 3 * Gk (y / δ)) (Us ^ 3 / δ * dGk) y ∧
      HasDerivAt (fun y => Us ^ 4 / δ * Ge (y / δ)) (Us ^ 4 / δ ^ 2 * dGe) y := by
  have hξ : HasDerivAt (fun y => y / δ) (1 / δ) y := (hasDerivAt_id' y).div_const δ
  have hKc : HasDerivAt (fun y => K (y / δ)) (dK * (1 / δ)) y := hK.comp y hξ
  have hEc : HasDerivAt (fun y => E (y / δ)) (dE * (1 / δ)) y := hE.comp y hξ
  have hGkc : HasDerivAt (fun y => Gk (y / δ)) (dGk * (1 / δ)) y := hGk.comp y hξ
  have hGec : HasDerivAt (fun y => Ge (y / δ)) (dGe * (1 / δ)) y := hGe.comp y hξ
  refine ⟨?_, ?_, by field_ring, by field_ring, ?_, ?_⟩
  · refine (hKc.const_mul (Us ^ 2)).congr_deriv ?_
    ring
  · refine ((hEc.const_mul (Us ^ 3)).div_const δ).congr_deriv ?_
    field_ring
  · refine (hGkc.const_mul (Us ^ 3)).congr_deriv ?_
    ring
  · refine (hGec.const_mul (Us ^ 4 / δ)).congr_deriv ?_
    field_ring

/-- Exercise 10.11, Eqs. (10.85)–(10.89): with the scalings of `mixing_layer_time_derivs` and
`mixing_layer_space_derivs` (`k = U_s²k̂`, `ε = (U_s³/δ)ε̂`), the residuals of the model equations
(10.85)–(10.86) are `U_s³/δ` and `U_s⁴/δ²` times those of the similarity equations
(10.88)–(10.89); so (10.85)–(10.86) hold at `(y, t)` exactly when (10.88)–(10.89) hold at
`ξ = y/δ`. -/
theorem mixing_layer_similarity (S ξ dkh dεh Dk Dε Cε1 Cε2 Pe kh εh Us δ : ℝ) (hδ : δ ≠ 0)
    (hU : Us ≠ 0) (hk : kh ≠ 0) :
    mixingLayerResiduals (-(Us ^ 3 / δ) * (S * ξ * dkh)) (-(Us ^ 4 / δ ^ 2) * (S * (εh + ξ * dεh)))
        (Us ^ 3 / δ * Dk) (Us ^ 4 / δ ^ 2 * Dε) Cε1 Cε2 Pe (Us ^ 2 * kh) (Us ^ 3 / δ * εh)
      = (Us ^ 3 / δ * (mixingLayerSimilarityResiduals S ξ dkh dεh Dk Dε Cε1 Cε2 Pe kh εh).1,
        Us ^ 4 / δ ^ 2 *
          (mixingLayerSimilarityResiduals S ξ dkh dεh Dk Dε Cε1 Cε2 Pe kh εh).2) := by
  simp only [mixingLayerResiduals, mixingLayerSimilarityResiduals, Prod.mk.injEq]
  constructor <;> field_ring

/-- Eqs. (10.90)–(10.91): with the distance from the edge `x ≡ ξ_e − ξ`, if `k̂(ξ) = K(ξ_e − ξ)`
then `−Sξ dk̂/dξ = S(ξ_e − x) dK/dx`. -/
theorem edge_variable (K : ℝ → ℝ) (K' S ξ ξe : ℝ) (h : HasDerivAt K K' (ξe - ξ)) :
    HasDerivAt (fun ξ => K (ξe - ξ)) (-K') ξ ∧ -(S * ξ) * -K' = S * (ξe - (ξe - ξ)) * K' := by
  constructor
  · have h2 := h.comp ξ ((hasDerivAt_id' ξ).const_sub ξe)
    refine h2.congr_deriv ?_
    ring
  · ring

/-- Eq. (10.92): the RNG constants `C_μ = 0.0845`, `C_ε1 = 1.42`, `C_ε2 = 1.68`,
`σ_k = σ_ε = 0.72`. -/
def rngConstants : ℝ × ℝ × ℝ × ℝ := (0.0845, 1.42, 1.68, 0.72)

/-- Eq. (10.92): the RNG value of `C_ε2 − C_ε1`. -/
theorem rng_difference : (1.68 : ℝ) - 1.42 = 0.26 := by
  norm_num

/-- Eq. (10.100): the Spalart–Allmaras-type viscosity equation
`Dν_T/Dt = ∇·((ν_T/σ_ν)∇ν_T) + S_ν` (right-hand side, given the divergence `D`). -/
def nuTEquationRHS (D Sν : ℝ) : ℝ := D + Sν

/-- Eq. (10.101): in homogeneous shear `dν_T/dt = c_b1ν_TΩ`, whose solution grows exponentially. -/
theorem nuT_growth (ν0 cb1 Ω t : ℝ) :
    HasDerivAt (fun t => ν0 * Real.exp (cb1 * Ω * t)) (cb1 * (ν0 * Real.exp (cb1 * Ω * t)) * Ω) t := by
  have h := ((hasDerivAt_id' t).const_mul (cb1 * Ω)).exp.const_mul ν0
  refine h.congr_deriv ?_
  ring

end PopeTF.Ch10
