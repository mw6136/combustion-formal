import PopeTF.Ch06.Shells
import PopeTF.Ch06.Dynamics
import PopeTF.Ch06.Cascade

/-!
# Energy transfer among Fourier modes and further spectral relations (Pope, Chapters 6 and 13)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The conservation of energy by the nonlinear transfer among Fourier modes, the energy spectrum
in terms of the one-dimensional spectrum `E₂₂`, the lifetime of the energy cascade, and (in the
namespace `PopeTF.Ch13`) the resolution of a large-eddy simulation with the sharp spectral
filter.

## Main results

* `proj_solenoidal_complex`, `triadTerm`, `triadTerm_conj`, `transferRate_eq`,
  `transfer_sum_zero` — for a real, solenoidal velocity field represented by the modes `S`
  (closed under `κ ↦ −κ`), the transfer `T(κ)` of Eq. (6.162) sums to zero, Eq. (6.163);
  applied to the resolved modes of a filtered field this is Eq. (13.212).
* `E_from_E22` — `E(κ)` in terms of `E₂₂` and its derivative, Exercise 6.31, Eq. (6.227).
* `cascade_lifetime` — the time for energy to pass through the inertial subrange is about a
  tenth of `τ = k/ε` (between `0.10τ` and `0.11τ`), Eq. (6.295).
* `les_resolution_ratio` — the ratio `κ_max/κ₀ ≈ 19` of the largest to the smallest resolved
  wavenumber, Exercise 13.34, Eq. (13.198).
-/

noncomputable section

namespace PopeTF.Ch06

open Real MeasureTheory Filter Topology

/-! ### Conservation of energy by the nonlinear transfer -/

/-- Exchanging a triple sum over components with a sum over modes. -/
theorem sum4_comm {α β : Type*} [AddCommMonoid β] (S : Finset α)
    (F : Fin 3 → Fin 3 → Fin 3 → α → β) :
    ∑ l, ∑ j, ∑ k, ∑ p ∈ S, F l j k p = ∑ p ∈ S, ∑ l, ∑ j, ∑ k, F l j k p := by
  calc ∑ l, ∑ j, ∑ k, ∑ p ∈ S, F l j k p = ∑ l, ∑ j, ∑ p ∈ S, ∑ k, F l j k p :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ p ∈ S, ∑ j, ∑ k, F l j k p := Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ p ∈ S, ∑ l, ∑ j, ∑ k, F l j k p := Finset.sum_comm

/-- The substitution rule `∑ⱼ δⱼₖaⱼ = aₖ` for complex coefficients. -/
theorem sum_kd_mul_complex (k : Fin 3) (a : Fin 3 → ℂ) : ∑ j, ((kd j k : ℝ) : ℂ) * a j = a k := by
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- The projection leaves a solenoidal complex vector unchanged, `Pⱼₖ(κ)âⱼ = âₖ` when
`κⱼâⱼ = 0`. -/
theorem proj_solenoidal_complex (κ : Vec) (a : Fin 3 → ℂ) (ha : ∑ j, ((κ j : ℝ) : ℂ) * a j = 0)
    (k : Fin 3) : ∑ j, ((proj κ j k : ℝ) : ℂ) * a j = a k := by
  have e : ∀ j, ((proj κ j k : ℝ) : ℂ) * a j
      = ((kd j k : ℝ) : ℂ) * a j - ((κ k / nsq κ : ℝ) : ℂ) * (((κ j : ℝ) : ℂ) * a j) := by
    intro j
    simp only [proj]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, sum_kd_mul_complex,
    ← Finset.mul_sum, ha, mul_zero, sub_zero]

/-- The complex triad term `c(κ, κ′) = ∑ₗ∑ₖ κₗûₖ(κ)û*ₖ(κ′)û*ₗ(κ − κ′)` (zero unless `κ − κ′` is a
retained mode). -/
def triadTerm (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (n p : Fin 3 → ℤ) : ℂ :=
  if n - p ∈ S then ∑ l, ∑ k, ((waveVec L n l : ℝ) : ℂ) * u n k * starRingEnd ℂ (u p k)
    * starRingEnd ℂ (u (n - p) l) else 0

/-- For a real (`û(−κ) = û*(κ)`) solenoidal field on a mode set closed under negation,
`c(κ, κ′)* = c(κ′, κ)`: the difference is `∑ₖû*ₖ(κ)ûₖ(κ′) (κ − κ′)ₗûₗ(κ − κ′) = 0`. -/
theorem triadTerm_conj (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (hS : ∀ q ∈ S, -q ∈ S) (hreal : ∀ q j, u (-q) j = starRingEnd ℂ (u q j))
    (hdiv : ∀ q, ∑ j, ((waveVec L q j : ℝ) : ℂ) * u q j = 0) (n p : Fin 3 → ℤ) :
    starRingEnd ℂ (triadTerm S L u n p) = triadTerm S L u p n := by
  unfold triadTerm
  have hiff : p - n ∈ S ↔ n - p ∈ S :=
    ⟨fun h => by simpa using hS _ h, fun h => by simpa using hS _ h⟩
  by_cases hc : n - p ∈ S
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
    have hu : ∀ l, u (p - n) l = starRingEnd ℂ (u (n - p) l) := fun l => by
      rw [show p - n = -(n - p) by abel, hreal]
    have hκ : ∀ l, ((waveVec L (n - p) l : ℝ) : ℂ)
        = ((waveVec L n l : ℝ) : ℂ) - ((waveVec L p l : ℝ) : ℂ) := by
      intro l
      simp only [waveVec, Pi.sub_apply, Int.cast_sub]
      push_cast
      ring
    have hd := hdiv (n - p)
    simp only [hκ] at hd
    simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal, hu]
    simp only [Fin.sum_univ_three] at hd ⊢
    linear_combination (starRingEnd ℂ (u n 0) * u p 0 + starRingEnd ℂ (u n 1) * u p 1
      + starRingEnd ℂ (u n 2) * u p 2) * hd
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h)), map_zero]

/-- Eq. (6.162) for a solenoidal field: since `Pⱼₖ(κ)ûⱼ(κ) = ûₖ(κ)`, the transfer is
`T(κ) = ℜ{i∑_{κ′} c(κ, κ′)}`. -/
theorem transferRate_eq (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (hdiv : ∀ q, ∑ j, ((waveVec L q j : ℝ) : ℂ) * u q j = 0) (n : Fin 3 → ℤ) :
    transferRate S L u n = (Complex.I * ∑ p ∈ S, triadTerm S L u n p).re := by
  have h1 : transferRate S L u n = (∑ l, ∑ j, ∑ k,
      ((waveVec L n l * proj (waveVec L n) j k : ℝ) : ℂ)
        * (Complex.I * ∑ p ∈ S, if n - p ∈ S then
          u n j * starRingEnd ℂ (u p k) * starRingEnd ℂ (u (n - p) l) else 0)).re := by
    simp only [transferRate, Complex.re_sum, Complex.re_ofReal_mul]
  rw [h1]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold triadTerm
  split_ifs with hc
  · have e : ∀ l k, ∑ j, ((waveVec L n l * proj (waveVec L n) j k : ℝ) : ℂ)
          * (Complex.I * (u n j * starRingEnd ℂ (u p k) * starRingEnd ℂ (u (n - p) l)))
        = Complex.I * (((waveVec L n l : ℝ) : ℂ) * u n k * starRingEnd ℂ (u p k)
          * starRingEnd ℂ (u (n - p) l)) := by
      intro l k
      have e2 : ∀ j, ((waveVec L n l * proj (waveVec L n) j k : ℝ) : ℂ)
            * (Complex.I * (u n j * starRingEnd ℂ (u p k) * starRingEnd ℂ (u (n - p) l)))
          = (Complex.I * ((waveVec L n l : ℝ) : ℂ) * starRingEnd ℂ (u p k)
            * starRingEnd ℂ (u (n - p) l)) * (((proj (waveVec L n) j k : ℝ) : ℂ) * u n j) := by
        intro j
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun j _ => e2 j), ← Finset.mul_sum,
        proj_solenoidal_complex _ _ (hdiv n)]
      ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => e l k
  · simp

/-- Eq. (6.163): for a real solenoidal velocity field represented by the modes `S` (closed under
`κ ↦ −κ`), the nonlinear transfer conserves energy, `∑_κ T(κ, t) = 0`: the double sum
`∑_κ∑_{κ′} c(κ, κ′)` equals its complex conjugate, so `ℜ{i∑∑c} = 0`. Applied to the resolved
modes of a filtered field (triad interactions among resolved modes), this is Eq. (13.212). -/
theorem transfer_sum_zero (S : Finset (Fin 3 → ℤ)) (L : ℝ) (u : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (hS : ∀ q ∈ S, -q ∈ S) (hreal : ∀ q j, u (-q) j = starRingEnd ℂ (u q j))
    (hdiv : ∀ q, ∑ j, ((waveVec L q j : ℝ) : ℂ) * u q j = 0) :
    ∑ n ∈ S, transferRate S L u n = 0 := by
  have hW : starRingEnd ℂ (∑ n ∈ S, ∑ p ∈ S, triadTerm S L u n p)
      = ∑ n ∈ S, ∑ p ∈ S, triadTerm S L u n p := by
    simp only [map_sum, triadTerm_conj S L u hS hreal hdiv]
    exact Finset.sum_comm
  have him : (∑ n ∈ S, ∑ p ∈ S, triadTerm S L u n p).im = 0 := Complex.conj_eq_iff_im.mp hW
  simp only [transferRate_eq S L u hdiv]
  rw [← Complex.re_sum, ← Finset.mul_sum, Complex.I_mul_re, him, neg_zero]

/-! ### Isotropic one-dimensional spectra -/

/-- Exercise 6.31, Eq. (6.227): with `E₂₂ = ½(I₁ + κ₁²I₃)` (Eq. (6.226)), `dI₁/dκ₁ = −E/κ₁`,
`dI₃/dκ₁ = −E/κ₁³` and `κ₁I₃(κ₁) → 0` at infinity,
`E(κ) = −κ[dE₂₂(κ)/dκ + ∫_κ^∞ κ₁⁻¹(dE₂₂(κ₁)/dκ₁) dκ₁]`, where
`dE₂₂/dκ₁ = −E/κ₁ + κ₁I₃` (the integrand is `d(κ₁I₃)/dκ₁`). -/
theorem E_from_E22 (E I1 I3 : ℝ → ℝ) (κ : ℝ) (hκ : 0 < κ) (hI1 : HasDerivAt I1 (-(E κ / κ)) κ)
    (hI3 : ∀ x, 0 < x → HasDerivAt I3 (-(E x / x ^ 3)) x)
    (hint : IntegrableOn (fun x => 1 / x * (-(E x / x) + x * I3 x)) (Set.Ioi κ))
    (hlim : Tendsto (fun x => x * I3 x) atTop (𝓝 0)) :
    HasDerivAt (E22iso I1 I3) (-(E κ / κ) + κ * I3 κ) κ
      ∧ E κ = -κ * ((-(E κ / κ) + κ * I3 κ)
        + ∫ x in Set.Ioi κ, 1 / x * (-(E x / x) + x * I3 x)) := by
  have hκ0 := hκ.ne'
  constructor
  · refine (((hI1.add ((hasDerivAt_pow 2 κ).mul (hI3 κ hκ))).const_mul (1 / 2))).congr_deriv ?_
    field_ring
  · have hd : ∀ x ∈ Set.Ici κ, HasDerivAt (fun x => x * I3 x)
        (1 / x * (-(E x / x) + x * I3 x)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hκ hx
      have hx0' := hx0.ne'
      refine ((hasDerivAt_id' x).mul (hI3 x hx0)).congr_deriv ?_
      field_ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    rw [h]
    field_ring

/-! ### The cascade timescale -/

/-- Eq. (6.295): with `C = 3/2`, `κ_EI = 2π/ℓ_EI`, `ℓ_EI = L₁₁/6` and `L₁₁ = 0.4L`,
`κ_EI L = 30π`, and the time for energy to pass from `κ_EI` through the inertial subrange,
`t(κ_EI, ∞) = τ(3/2)C(κ_EI L)^{−2/3}` (Eq. (6.294)), is about a tenth of `τ = k/ε`:
`0.10τ < t < 0.11τ` (`t ≈ 0.109τ`). -/
theorem cascade_lifetime (L L11 : ℝ) (hL : 0 < L) (h11 : L11 = 2 / 5 * L) :
    2 * π / (L11 / 6) * L = 30 * π
      ∧ 1 / 10 < 3 / 2 * (3 / 2 : ℝ) * (30 * π) ^ (-(2 : ℝ) / 3)
      ∧ 3 / 2 * (3 / 2 : ℝ) * (30 * π) ^ (-(2 : ℝ) / 3) < 11 / 100 := by
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  have hL0 := hL.ne'
  have hp : 0 < 30 * π := by positivity
  have h1 : (30 * π) ^ (-(2 : ℝ) / 3) = ((30 * π) ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hp.le]
  have h2 : ((30 * π) ^ ((2 : ℝ) / 3)) ^ 3 = (30 * π) ^ 2 := by
    rw [pow_three, ← Real.rpow_add hp, ← Real.rpow_add hp,
      show (2 : ℝ) / 3 + ((2 : ℝ) / 3 + (2 : ℝ) / 3) = 2 by norm_num, Real.rpow_two]
  have hpos : 0 < (30 * π) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hp _
  -- `20.46 < (30π)^{2/3} < 22.5`, by comparing cubes with `(30π)²` (`3.14 < π < 3.15`)
  have hlo : 1023 / 50 < (30 * π) ^ ((2 : ℝ) / 3) := by
    by_contra hc
    push_neg at hc
    have h4 := pow_le_pow_left₀ hpos.le hc 3
    rw [h2] at h4
    nlinarith [Real.pi_gt_d2, mul_self_nonneg (π - 3.14)]
  have hhi : (30 * π) ^ ((2 : ℝ) / 3) < 45 / 2 := by
    by_contra hc
    push_neg at hc
    have h4 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h2] at h4
    nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_d2) Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [h11]
    field_ring
  · rw [h1, ← div_eq_mul_inv, lt_div_iff₀ hpos]
    linarith
  · rw [h1, ← div_eq_mul_inv, div_lt_iff₀ hpos]
    linarith

end PopeTF.Ch06

namespace PopeTF.Ch13

open Real

/-- Exercise 13.34, Eq. (13.198): for LES with the sharp spectral filter in a box `L = 8L₁₁`
with cutoff `κ_c L₁₁ = 15` (`κ_max = κ_c`), the ratio of the largest to the smallest resolved
wavenumber is `κ_max/κ₀ = κ_c L/(2π) = 15/(π/4) ≈ 19` (a `38³` simulation). -/
theorem les_resolution_ratio (L L11 κc : ℝ) (hL11 : 0 < L11) (hL : L = 8 * L11)
    (hc : κc * L11 = 15) :
    κc / (2 * π / L) = 15 / (π / 4) ∧ 19 < 15 / (π / 4) ∧ 15 / (π / 4) < 19.2 := by
  have hπ := Real.pi_pos
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  have h11 := hL11.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hκ : κc = 15 / L11 := by
      rw [eq_div_iff h11]
      exact hc
    rw [hL, hκ]
    field_ring
  · rw [lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_d2]

end PopeTF.Ch13
