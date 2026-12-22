import PopeTF.Basic

/-!
# Fields with commuting derivatives, averages, and filters (Pope, Chapters 2, 4 and 13)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

Most derivations in the book (the Poisson equation for pressure, the vorticity equation, the
Reynolds equations, the kinetic-energy and Reynolds-stress equations, the filtered equations)
use only these facts: partial derivatives are linear, obey the product rule, and commute with
each other; and averaging or filtering is linear and commutes with differentiation. This file
packages exactly these facts, so that each derivation becomes a theorem that holds for any
fields satisfying them (smooth functions of `(x, t)` being the motivating example).

## Main results

* `FieldCalculus` — a commutative `ℝ`-algebra `F` of fields (`FieldCalculus F`) with derivations
  `dt` (`∂/∂t`) and `dx i` (`∂/∂xᵢ`) that commute.
* `div`, `lap`, `adv`, `matD` — the divergence, the Laplacian, the convective derivative, and the
  material derivative `Df/Dt = ∂f/∂t + U · ∇f`, Eq. (2.12).
* `curl`, `strain`, `rot` — the curl (Eq. (A.61); the vorticity, Eq. (2.59)), the rate of strain
  (Eq. (2.70)), and the rate of rotation (Eq. (2.71)).
* `IsNS` — the incompressible Navier–Stokes equations, Eqs. (2.19) and (2.35).
* `IsEuler`, `IsScalar` — the Euler equations, Eq. (2.39), and a conserved passive scalar,
  Eq. (2.54).
* `ReynoldsAvg` — a Reynolds averaging operator `⟨·⟩` (Section 4.1; Eqs. (3.26)–(3.28),
  (3.157)–(3.158), (4.1)).
* `avg_matD_conservative` — the mean of the substantial derivative of a solenoidal velocity,
  `⟨DUⱼ/Dt⟩ = ∂⟨Uⱼ⟩/∂t + ∂⟨UᵢUⱼ⟩/∂xᵢ`, Eq. (4.7).
* `avg_mul` — the mean of a product, `⟨fg⟩ = ⟨f⟩⟨g⟩ + ⟨f'g'⟩`, Eq. (4.8).
* `FilterOp` — a linear filter that commutes with differentiation (Section 13.2).

## Implementation notes

The simp set `pope_field` expands derivatives of products and constants and orders mixed
derivatives as `dx 0 (dx 1 (dx 2 (dt f)))`, so that after `simp only [pope_field, ...]` two
expressions that agree by the product rule and the symmetry of mixed derivatives are equal as
polynomials, and `ring` or `linear_combination` can finish. The tactic `field_expand` combines
this simp set with writing out the sums over `Fin 3`, unfolding the differential operators, and
evaluating `kd` and `eps` at numerals; it is used as `field_expand at h₁ h₂ ⊢` before
`linear_combination`.
-/

noncomputable section

namespace PopeTF

section Constants

variable {F : Type*} [CommRing F] [Algebra ℝ F]

/-- A real constant viewed as a uniform field. -/
abbrev cst (c : ℝ) : F := algebraMap ℝ F c

theorem cst_add (a b : ℝ) : (cst (a + b) : F) = cst a + cst b := map_add _ a b

theorem cst_sub (a b : ℝ) : (cst (a - b) : F) = cst a - cst b := map_sub _ a b

theorem cst_mul (a b : ℝ) : (cst (a * b) : F) = cst a * cst b := map_mul _ a b

theorem cst_neg (a : ℝ) : (cst (-a) : F) = -cst a := map_neg _ a

theorem cst_one : (cst 1 : F) = 1 := map_one _

theorem cst_zero : (cst 0 : F) = 0 := map_zero _

theorem cst_mul_inv {c : ℝ} (h : c ≠ 0) : (cst c : F) * cst c⁻¹ = 1 := by
  rw [← cst_mul, mul_inv_cancel₀ h, cst_one]

theorem cst_ofNat (n : ℕ) [n.AtLeastTwo] : (cst (OfNat.ofNat n) : F) = OfNat.ofNat n :=
  map_ofNat (algebraMap ℝ F) n

/-- `2 · ½ = 1` for the constant field `½`; `ring` treats `cst (1/2)` as an atom, so proofs
supply this relation to `linear_combination`. -/
theorem two_mul_cst_half : (2 : F) * cst (1 / 2) = 1 := by
  rw [← cst_ofNat 2, ← cst_mul]; norm_num

/-- `3 · ⅓ = 1` for the constant field `⅓`. -/
theorem three_mul_cst_third : (3 : F) * cst (1 / 3) = 1 := by
  rw [← cst_ofNat 3, ← cst_mul]; norm_num

end Constants

/-- A *field calculus*: a commutative `ℝ`-algebra `F` of space–time fields with the time
derivative `dt = ∂/∂t` and the spatial derivatives `dx i = ∂/∂xᵢ`. All four are derivations
(linear, with the product rule) and they commute pairwise, as partial derivatives of smooth
fields do. -/
structure FieldCalculus (F : Type*) [CommRing F] [Algebra ℝ F] where
  /-- The time derivative `∂/∂t`. -/
  dt : Derivation ℝ F F
  /-- The spatial derivatives `∂/∂xᵢ`. -/
  dx : Fin 3 → Derivation ℝ F F
  /-- Mixed spatial derivatives commute. -/
  dx_comm : ∀ (i j : Fin 3) (f : F), dx i (dx j f) = dx j (dx i f)
  /-- Time and space derivatives commute. -/
  dt_dx : ∀ (i : Fin 3) (f : F), dt (dx i f) = dx i (dt f)

namespace FieldCalculus

variable {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F)

@[pope_field] theorem dx_mul (i : Fin 3) (f g : F) :
    K.dx i (f * g) = f * K.dx i g + g * K.dx i f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

@[pope_field] theorem dt_mul (f g : F) : K.dt (f * g) = f * K.dt g + g * K.dt f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

@[pope_field] theorem dx_cst (i : Fin 3) (c : ℝ) : K.dx i (cst c : F) = 0 :=
  Derivation.map_algebraMap (K.dx i) c

@[pope_field] theorem dt_cst (c : ℝ) : K.dt (cst c : F) = 0 :=
  Derivation.map_algebraMap K.dt c

@[pope_field] theorem dx_one (i : Fin 3) : K.dx i (1 : F) = 0 :=
  Derivation.map_one_eq_zero (K.dx i)

@[pope_field] theorem dt_one : K.dt (1 : F) = 0 :=
  Derivation.map_one_eq_zero K.dt

/-- Numerals are constant fields. -/
@[pope_field] theorem dx_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    K.dx i (no_index (OfNat.ofNat n : F)) = 0 := by
  have h := Derivation.map_algebraMap (K.dx i) (OfNat.ofNat n : ℝ)
  rwa [map_ofNat (algebraMap ℝ F) n] at h

@[pope_field] theorem dt_ofNat (n : ℕ) [n.AtLeastTwo] :
    K.dt (no_index (OfNat.ofNat n : F)) = 0 := by
  have h := Derivation.map_algebraMap K.dt (OfNat.ofNat n : ℝ)
  rwa [map_ofNat (algebraMap ℝ F) n] at h

@[pope_field] theorem dx_two (i : Fin 3) : K.dx i (2 : F) = 0 := K.dx_ofNat i 2

@[pope_field] theorem dt_two : K.dt (2 : F) = 0 := K.dt_ofNat 2

@[pope_field] theorem dx_1_0 (f : F) : K.dx 1 (K.dx 0 f) = K.dx 0 (K.dx 1 f) := K.dx_comm 1 0 f

@[pope_field] theorem dx_2_0 (f : F) : K.dx 2 (K.dx 0 f) = K.dx 0 (K.dx 2 f) := K.dx_comm 2 0 f

@[pope_field] theorem dx_2_1 (f : F) : K.dx 2 (K.dx 1 f) = K.dx 1 (K.dx 2 f) := K.dx_comm 2 1 f

@[pope_field] theorem dt_dx' (i : Fin 3) (f : F) : K.dt (K.dx i f) = K.dx i (K.dt f) :=
  K.dt_dx i f

theorem dx_cst_mul (i : Fin 3) (c : ℝ) (f : F) : K.dx i (cst c * f) = cst c * K.dx i f := by
  rw [dx_mul, dx_cst, mul_zero, add_zero]

theorem dt_cst_mul (c : ℝ) (f : F) : K.dt (cst c * f) = cst c * K.dt f := by
  rw [dt_mul, dt_cst, mul_zero, add_zero]

/-- `½ ∂(UⱼUⱼ)/∂xᵢ = Uⱼ ∂Uⱼ/∂xᵢ`. -/
theorem half_dx_dot (i : Fin 3) (U : Fin 3 → F) :
    cst (1 / 2) * K.dx i (∑ j, U j * U j) = ∑ j, U j * K.dx i (U j) := by
  have h : K.dx i (∑ j, U j * U j) = 2 * ∑ j, U j * K.dx i (U j) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [dx_mul]; ring)
  rw [h, ← mul_assoc, mul_comm (cst (1 / 2) : F) 2, two_mul_cst_half, one_mul]

/-- `½ ∂(UⱼUⱼ)/∂t = Uⱼ ∂Uⱼ/∂t`. -/
theorem half_dt_dot (U : Fin 3 → F) :
    cst (1 / 2) * K.dt (∑ j, U j * U j) = ∑ j, U j * K.dt (U j) := by
  have h : K.dt (∑ j, U j * U j) = 2 * ∑ j, U j * K.dt (U j) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [dt_mul]; ring)
  rw [h, ← mul_assoc, mul_comm (cst (1 / 2) : F) 2, two_mul_cst_half, one_mul]

/-! ### Differential operators -/

/-- The divergence `∇ · U = ∂Uᵢ/∂xᵢ`. -/
def div (U : Fin 3 → F) : F := ∑ i, K.dx i (U i)

/-- The Laplacian `∇²f = ∂²f/∂xᵢ∂xᵢ`. -/
def lap (f : F) : F := ∑ i, K.dx i (K.dx i f)

/-- The convective derivative `U · ∇f = Uᵢ ∂f/∂xᵢ`. -/
def adv (U : Fin 3 → F) (f : F) : F := ∑ i, U i * K.dx i f

/-- The material derivative `Df/Dt = ∂f/∂t + U · ∇f`, Eq. (2.12). -/
def matD (U : Fin 3 → F) (f : F) : F := K.dt f + K.adv U f

/-- The curl, Eq. (A.61): `(∇ × U)ᵢ = εᵢⱼₖ ∂Uₖ/∂xⱼ`; applied to the velocity it is the vorticity
`ω = ∇ × U`, Eq. (2.59) (and Eq. (2.99) in the coordinates of a rotating frame). -/
def curl (U : Fin 3 → F) (i : Fin 3) : F := ∑ j, ∑ k, cst (eps i j k) * K.dx j (U k)

/-- The rate of strain `Sᵢⱼ = ½(∂Uᵢ/∂xⱼ + ∂Uⱼ/∂xᵢ)`, Eq. (2.70). -/
def strain (U : Fin 3 → F) (i j : Fin 3) : F := cst (1 / 2) * (K.dx j (U i) + K.dx i (U j))

/-- The rate of rotation `Ωᵢⱼ = ½(∂Uᵢ/∂xⱼ − ∂Uⱼ/∂xᵢ)`, Eq. (2.71). -/
def rot (U : Fin 3 → F) (i j : Fin 3) : F := cst (1 / 2) * (K.dx j (U i) - K.dx i (U j))

theorem div_expand (U : Fin 3 → F) : K.div U = K.dx 0 (U 0) + K.dx 1 (U 1) + K.dx 2 (U 2) := by
  simp only [div, Fin.sum_univ_three]

theorem lap_expand (f : F) :
    K.lap f = K.dx 0 (K.dx 0 f) + K.dx 1 (K.dx 1 f) + K.dx 2 (K.dx 2 f) := by
  simp only [lap, Fin.sum_univ_three]

theorem adv_expand (U : Fin 3 → F) (f : F) :
    K.adv U f = U 0 * K.dx 0 f + U 1 * K.dx 1 f + U 2 * K.dx 2 f := by
  simp only [adv, Fin.sum_univ_three]

theorem curl_zero (U : Fin 3 → F) : K.curl U 0 = K.dx 1 (U 2) - K.dx 2 (U 1) := by
  simp only [curl, Fin.sum_univ_three, pope_idx, cst, map_zero, map_one, map_neg]; ring

theorem curl_one (U : Fin 3 → F) : K.curl U 1 = K.dx 2 (U 0) - K.dx 0 (U 2) := by
  simp only [curl, Fin.sum_univ_three, pope_idx, cst, map_zero, map_one, map_neg]; ring

theorem curl_two (U : Fin 3 → F) : K.curl U 2 = K.dx 0 (U 1) - K.dx 1 (U 0) := by
  simp only [curl, Fin.sum_univ_three, pope_idx, cst, map_zero, map_one, map_neg]; ring

/-! ### The Navier–Stokes and Euler equations -/

/-- The incompressible Navier–Stokes equations for constant density `ρ` and kinematic viscosity
`ν`: the continuity equation Eq. (2.19), `∇ · U = 0`, and the momentum equation Eq. (2.35),
`DUⱼ/Dt = −(1/ρ) ∂p/∂xⱼ + ν∇²Uⱼ`. -/
structure IsNS (ν ρ : ℝ) (U : Fin 3 → F) (p : F) : Prop where
  cont : K.div U = 0
  mom : ∀ j, K.matD U (U j) = -(cst ρ⁻¹ * K.dx j p) + cst ν * K.lap (U j)

/-- The Euler equations, Eq. (2.39): the inviscid case `ν = 0`. -/
def IsEuler (ρ : ℝ) (U : Fin 3 → F) (p : F) : Prop := K.IsNS 0 ρ U p

/-- A conserved passive scalar, Eq. (2.54): `Dφ/Dt = Γ∇²φ`. -/
def IsScalar (Γ : ℝ) (U : Fin 3 → F) (φ : F) : Prop := K.matD U φ = cst Γ * K.lap φ

/-- Eq. (4.6): with `∇ · U = 0` the convective term is a divergence, `Uᵢ ∂f/∂xᵢ = ∂(Uᵢf)/∂xᵢ`
(for `f = Uⱼ`, the conservative form of `DUⱼ/Dt`). -/
theorem adv_conservative (U : Fin 3 → F) (hU : K.div U = 0) (f : F) :
    K.adv U f = ∑ i, K.dx i (U i * f) := by
  have h : ∑ i, K.dx i (U i * f) = K.adv U f + f * K.div U := by
    simp only [adv, div, dx_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h, hU, mul_zero, add_zero]

end FieldCalculus

/-- `field_expand` writes out every sum over `Fin 3`, unfolds the differential operators of a
`FieldCalculus`, evaluates Kronecker deltas and alternating symbols at numerals, and expands
derivatives of sums, products, and constants, ordering mixed derivatives canonically. Use it as
`field_expand at h₁ h₂ ⊢` before `linear_combination`. -/
syntax "field_expand" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| field_expand $[$loc]?) =>
    `(tactic| simp only [Fin.sum_univ_three, Fin.isValue, pope_idx, pope_field, map_add, map_sub,
        map_neg, map_zero, map_one, cst_zero, cst_one, FieldCalculus.div, FieldCalculus.lap,
        FieldCalculus.adv, FieldCalculus.matD, FieldCalculus.curl, FieldCalculus.strain,
        FieldCalculus.rot] $[$loc]?)

/-! ### Reynolds averaging -/

/-- A Reynolds averaging operator `⟨·⟩` for a field calculus `K` (Section 4.1): it is linear,
`⟨1⟩ = 1`, `⟨⟨f⟩g⟩ = ⟨f⟩⟨g⟩` (Eq. (3.28): a mean is a deterministic factor), and it commutes with
differentiation, `⟨∂Uᵢ/∂t⟩ = ∂⟨Uᵢ⟩/∂t` and `⟨∂Uᵢ/∂xⱼ⟩ = ∂⟨Uᵢ⟩/∂xⱼ`, Eqs. (3.157)–(3.158). The
ensemble mean of Chapter 3 has all these properties. -/
structure ReynoldsAvg {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) where
  /-- The mean `⟨f⟩`. -/
  avg : F →ₗ[ℝ] F
  avg_one : avg 1 = 1
  avg_mul_avg : ∀ f g, avg (avg f * g) = avg f * avg g
  avg_dt : ∀ f, avg (K.dt f) = K.dt (avg f)
  avg_dx : ∀ i f, avg (K.dx i f) = K.dx i (avg f)

namespace ReynoldsAvg

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F} (A : ReynoldsAvg K)

/-- The fluctuation `f' = f − ⟨f⟩`, Eq. (4.1). -/
def fl (f : F) : F := f - A.avg f

/-- The mean of a mean is the mean. -/
theorem avg_avg (f : F) : A.avg (A.avg f) = A.avg f := by
  have h := A.avg_mul_avg f 1
  rwa [mul_one, A.avg_one, mul_one] at h

/-- `⟨g⟨f⟩⟩ = ⟨g⟩⟨f⟩`. -/
theorem avg_mul_avg' (f g : F) : A.avg (g * A.avg f) = A.avg g * A.avg f := by
  rw [mul_comm g, A.avg_mul_avg, mul_comm]

/-- The mean of a constant is the constant. -/
theorem avg_cst (c : ℝ) : A.avg (cst c) = cst c := by
  have h : (cst c : F) = c • (1 : F) := Algebra.algebraMap_eq_smul_one c
  rw [h, map_smul, A.avg_one]

/-- Constants factor out of means. -/
theorem avg_cst_mul (c : ℝ) (f : F) : A.avg (cst c * f) = cst c * A.avg f := by
  rw [show (cst c : F) * f = c • f from (Algebra.smul_def c f).symm, map_smul,
    Algebra.smul_def]

/-- Eq. (3.29): the mean fluctuation is zero, `⟨f'⟩ = 0`. -/
theorem avg_fl (f : F) : A.avg (A.fl f) = 0 := by
  rw [fl, map_sub, A.avg_avg, sub_self]

/-- The fluctuation of zero is zero. -/
theorem fl_zero : A.fl 0 = 0 := by
  rw [fl, map_zero, sub_zero]

/-- The fluctuation of a mean is zero. -/
theorem fl_avg (f : F) : A.fl (A.avg f) = 0 := by
  rw [fl, A.avg_avg, sub_self]

/-- A mean times a fluctuation averages to zero. -/
theorem avg_avg_mul_fl (f g : F) : A.avg (A.avg f * A.fl g) = 0 := by
  rw [A.avg_mul_avg, A.avg_fl, mul_zero]

theorem fl_add (f g : F) : A.fl (f + g) = A.fl f + A.fl g := by
  simp only [fl, map_add]; ring

theorem fl_sub (f g : F) : A.fl (f - g) = A.fl f - A.fl g := by
  simp only [fl, map_sub]; ring

theorem fl_cst_mul (c : ℝ) (f : F) : A.fl (cst c * f) = cst c * A.fl f := by
  simp only [fl, A.avg_cst_mul]; ring

/-- Fluctuations commute with differentiation. -/
theorem fl_dx (i : Fin 3) (f : F) : A.fl (K.dx i f) = K.dx i (A.fl f) := by
  simp only [fl, map_sub, A.avg_dx]

theorem fl_dt (f : F) : A.fl (K.dt f) = K.dt (A.fl f) := by
  simp only [fl, map_sub, A.avg_dt]

/-- Eq. (4.7): for a solenoidal velocity field the mean of the substantial derivative is
`⟨DUⱼ/Dt⟩ = ∂⟨Uⱼ⟩/∂t + ∂⟨UᵢUⱼ⟩/∂xᵢ`, the mean of its conservative form (`adv_conservative`). -/
theorem avg_matD_conservative {U : Fin 3 → F} (hU : K.div U = 0) (j : Fin 3) :
    A.avg (K.matD U (U j)) = K.dt (A.avg (U j)) + ∑ i, K.dx i (A.avg (U i * U j)) := by
  rw [FieldCalculus.matD, K.adv_conservative U hU, map_add, map_sum, A.avg_dt]
  simp only [A.avg_dx]

/-- The decomposition of the mean of a product, Eq. (4.8): `⟨fg⟩ = ⟨f⟩⟨g⟩ + ⟨f'g'⟩`. -/
theorem avg_mul (f g : F) : A.avg (f * g) = A.avg f * A.avg g + A.avg (A.fl f * A.fl g) := by
  have h1 : A.avg (A.fl f * A.fl g) = A.avg (f * g) - A.avg (A.avg g * f) - A.avg (A.avg f * g)
      + A.avg (A.avg f * A.avg g) := by
    rw [show A.fl f * A.fl g = f * g - A.avg g * f - A.avg f * g + A.avg f * A.avg g by
      simp only [fl]; ring]
    simp only [map_add, map_sub]
  have e1 := A.avg_mul_avg g f
  have e2 := A.avg_mul_avg f g
  have e3 := A.avg_mul_avg f (A.avg g)
  have e4 := A.avg_avg g
  rw [h1]
  linear_combination e1 + e2 - e3 - A.avg f * e4

/-- The covariance `⟨f'g'⟩ = ⟨fg⟩ − ⟨f⟩⟨g⟩`. -/
theorem avg_fl_mul_fl (f g : F) : A.avg (A.fl f * A.fl g) = A.avg (f * g) - A.avg f * A.avg g := by
  rw [A.avg_mul f g]; ring

/-- The mean of a fluctuation times a field: `⟨f'g⟩ = ⟨f'g'⟩`. -/
theorem avg_fl_mul (f g : F) : A.avg (A.fl f * g) = A.avg (A.fl f * A.fl g) := by
  have : A.fl f * g = A.fl f * A.fl g + A.avg g * A.fl f := by simp only [fl]; ring
  rw [this, map_add, A.avg_avg_mul_fl, add_zero]

end ReynoldsAvg

/-! ### Filters -/

/-- A spatial filter for large-eddy simulation (Section 13.2): a linear operation `f ↦ f̄` that
preserves constants (the normalization (13.2)) and commutes with differentiation (a homogeneous
filter, Eqs. (13.6) and (13.8)). Unlike a Reynolds average, `f̄̄ ≠ f̄` in general. -/
structure FilterOp {F : Type*} [CommRing F] [Algebra ℝ F] (K : FieldCalculus F) where
  /-- The filtered field `f̄`. -/
  flt : F →ₗ[ℝ] F
  flt_one : flt 1 = 1
  flt_dt : ∀ f, flt (K.dt f) = K.dt (flt f)
  flt_dx : ∀ i f, flt (K.dx i f) = K.dx i (flt f)

namespace FilterOp

variable {F : Type*} [CommRing F] [Algebra ℝ F] {K : FieldCalculus F} (G : FilterOp K)

theorem flt_cst (c : ℝ) : G.flt (cst c) = cst c := by
  have h : (cst c : F) = c • (1 : F) := Algebra.algebraMap_eq_smul_one c
  rw [h, map_smul, G.flt_one]

theorem flt_cst_mul (c : ℝ) (f : F) : G.flt (cst c * f) = cst c * G.flt f := by
  rw [show (cst c : F) * f = c • f from (Algebra.smul_def c f).symm, map_smul,
    Algebra.smul_def]

end FilterOp

end PopeTF
