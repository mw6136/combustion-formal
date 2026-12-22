import PopeTF.Ch02.Supplement

/-!
# The volume of a material volume (Pope, Exercise 2.3)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Eqs. (2.20)–(2.21) and Exercise 2.3: the volume `V(t)` of a material volume changes at the rate
`dV/dt = ∮ U · n dA` (2.20), which equals the volume integral `∫ ∇ · U dx` of the dilatation
(2.21). The file proves the equality of the two integrals over a box by the divergence theorem,
and the rate `dV/dt = ∫ ∇ · U dx` directly from the Jacobian of the particle map.

## Main results

* `box_flux_eq_dilatation` — Eqs. (2.20)–(2.21): over a box the outward flux `∮ U · n dA` equals
  `∫ ∇ · U dx` (the divergence theorem step of Exercise 2.3).
* `material_volume_rate` — Eq. (2.21): `dV/dt = ∫_{V(t)} ∇ · U dx` for a material volume, from the
  Jacobian of the particle map.
-/

noncomputable section

namespace PopeTF.Ch02

open MeasureTheory

/-- Eqs. (2.20)–(2.21) (Exercise 2.3): for a region that is, at the instant considered, a box
`[a, b] ⊂ ℝⁿ⁺¹` (`n + 1 = 3` for physical space), the volume integral of the dilatation
`∇ · U = Σᵢ ∂Uᵢ/∂xᵢ` equals the outward flux `∮ U · n dA`: on the two faces normal to `eᵢ` the
outward normal is `±eᵢ`, so the flux is the integral of `Uᵢ` over the front face minus that over
the back face. Hence the geometric rate `dV/dt = ∮ U · n dA` (2.20) and its volume form
`dV/dt = ∫ ∇ · U dx` (2.21) agree. -/
theorem box_flux_eq_dilatation {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (U : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (U' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hc : ∀ i, ContinuousOn (U i) (Set.Icc a b))
    (hd : ∀ x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (U i) (U' i x) x)
    (hi : IntegrableOn (fun x => ∑ i, U' i x (Pi.single i 1)) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, ∑ i, U' i x (Pi.single i 1))
      = ∑ i : Fin (n + 1),
        ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), U i (i.insertNth (b i) x))
          - ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), U i (i.insertNth (a i) x)) :=
  integral_divergence_of_hasFDerivWithinAt_off_countable' (a := a) (b := b) (hle := hle)
    (f := U) (f' := U') (s := ∅) (hs := Set.countable_empty) (Hc := hc)
    (Hd := fun x hx i => hd x hx.1 i) (Hi := hi)

/-- Eq. (2.21) (Exercise 2.3): the volume of a material volume. Label the fluid particles by
their positions `Y ∈ V₀` at a reference time; the material volume occupies `X⁺(t, V₀)` and has
volume `V(t) = ∫_{V₀} J(t, Y) dY`, `J = det(∂X⁺/∂Y)` being the Jacobian (2.23). With Euler's
expansion formula `∂J/∂t = J (∇ · U)(X⁺(t, Y))` (Eq. (2.22), the factor `D t Y` here) and the
domination needed to differentiate under the integral, at time `t₀` (where the particle map is
`X`, injective on `V₀` with derivative `X′` and `J(t₀) = |det X′|`)
`dV/dt = ∫_{V₀} J (∇ · U)(X⁺) dY = ∫_{V(t₀)} ∇ · U dx`. -/
theorem material_volume_rate (V0 : Set (Fin 3 → ℝ)) (hV0 : MeasurableSet V0)
    (J D : ℝ → (Fin 3 → ℝ) → ℝ) (X : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (X' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (divU : (Fin 3 → ℝ) → ℝ)
    (t0 ε : ℝ) (hε : 0 < ε) (bound : (Fin 3 → ℝ) → ℝ)
    (hJmeas : ∀ t, AEStronglyMeasurable (J t) (volume.restrict V0))
    (hJint : Integrable (J t0) (volume.restrict V0))
    (hJDmeas : AEStronglyMeasurable (fun Y => J t0 Y * D t0 Y) (volume.restrict V0))
    (hbound : ∀ Y, ∀ t ∈ Metric.ball t0 ε, ‖J t Y * D t Y‖ ≤ bound Y)
    (hbi : Integrable bound (volume.restrict V0))
    (hEuler : ∀ Y, ∀ t ∈ Metric.ball t0 ε, HasDerivAt (fun s => J s Y) (J t Y * D t Y) t)
    (hX : ∀ Y ∈ V0, HasFDerivWithinAt X (X' Y) V0 Y) (hinj : Set.InjOn X V0)
    (hJdet : ∀ Y, J t0 Y = |(X' Y).det|) (hD : ∀ Y, D t0 Y = divU (X Y)) :
    HasDerivAt (fun t => ∫ Y in V0, J t Y) (∫ x in X '' V0, divU x) t0 := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t Y => J t Y * D t Y)
    hε (Filter.Eventually.of_forall hJmeas) hJint hJDmeas (ae_of_all _ hbound) hbi
    (ae_of_all _ hEuler)).2
  rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hV0 hX hinj divU]
  have e : (fun Y => |(X' Y).det| • divU (X Y)) = fun Y => J t0 Y * D t0 Y := by
    funext Y
    rw [hJdet, hD, smul_eq_mul]
  rw [e]
  exact h

end PopeTF.Ch02
