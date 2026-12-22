import PopeTF.Basic

/-!
# Direct numerical simulation: resolution and cost (Pope, Chapter 9)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The resolution requirements and the cost of a direct numerical simulation in a periodic box: the
largest wavenumber and the grid spacing, the box size and the number of modes, the number of
time steps, and the growth of the cost with the Reynolds number. The estimates are identities
between the parameters; the scalings with the Reynolds number are stated with `s = Re_L^{1/4}`,
so that `L/η = s³` (`dns_cost_scaling`).

## Main results

* `dns_wavenumbers` — `κmax = ½Nκ₀ = πN/L`, `Δx = L/N = π/κmax`, Eqs. (9.2)–(9.4).
* `dns_box` — `L = 8L₁₁` gives `κ₀L₁₁ = π/4`, Eq. (9.5).
* `dns_grid` — `κmaxη = 1.5` gives `Δx/η = π/1.5`, Eq. (9.6).
* `dns_modes` — `N = 2κmax/κ₀ = (12/π)(L₁₁/L)(L/η)`, Eq. (9.7).
* `dns_steps` — `M = 4τ/Δt = 80L/Δx = (120/π)(L/η)`, Eqs. (9.10)–(9.11).
* `dns_cost_scaling` — with `L/η = Re_L^{3/4}` and `Re_L = (3/20)R_λ²`,
  `N ∝ Re_L^{3/4} ∝ R_λ^{3/2}`, `N³ ∝ R_λ^{9/2}`, and `N³M ∝ Re_L³ ∝ R_λ⁶`,
  Eqs. (9.8), (9.9), (9.12).
* `dns_steps_kolmogorov` — `Δt = 0.1τη` gives `M = 4√15 R_λ`, Exercise 9.1,
  Eqs. (9.14)–(9.15).
-/

noncomputable section

namespace PopeTF.Ch09

open Real

/-- Eqs. (9.2)–(9.4): with `κ₀ = 2π/L` and `N` modes in each direction, the largest wavenumber
is `κmax = ½Nκ₀ = πN/L`, and the grid spacing is `Δx = L/N = π/κmax`. -/
theorem dns_wavenumbers (L N : ℝ) (hL : L ≠ 0) (hN : N ≠ 0) :
    1 / 2 * N * (2 * π / L) = π * N / L ∧ L / N = π / (π * N / L) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨by field_ring, by field_ring⟩

/-- Eq. (9.5): a periodic box of side `L = 8L₁₁` has `κ₀L₁₁ = π/4`. -/
theorem dns_box (L11 : ℝ) (h : L11 ≠ 0) : 2 * π / (8 * L11) * L11 = π / 4 := by
  field_ring

/-- Eq. (9.6): the resolution requirement `κmaxη = 1.5` gives `Δx/η = (π/κmax)/η = π/1.5`. -/
theorem dns_grid (kmax η : ℝ) (hk : kmax ≠ 0) (hη : η ≠ 0) (h : kmax * η = 3 / 2) :
    π / kmax / η = π / (3 / 2) := by
  rw [← h]
  field_ring

/-- Eq. (9.7): with `κmaxη = 1.5` and `κ₀L₁₁ = π/4`,
`N = 2κmax/κ₀ = (2κmaxη/(κ₀L₁₁))(L₁₁/L)(L/η) = (12/π)(L₁₁/L)(L/η)`. -/
theorem dns_modes (kmax k0 η L11 Lk : ℝ) (hη : η ≠ 0) (hL11 : L11 ≠ 0)
    (hLk : Lk ≠ 0) (h1 : kmax * η = 3 / 2) (h2 : k0 * L11 = π / 4) :
    2 * kmax / k0 = 12 / π * (L11 / Lk) * (Lk / η) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e1 : kmax = 3 / 2 / η := (eq_div_iff hη).mpr h1
  have e2 : k0 = π / 4 / L11 := (eq_div_iff hL11).mpr h2
  rw [e1, e2]
  field_ring

/-- Eqs. (9.10)–(9.11): with the Courant condition `k^{1/2}Δt/Δx = 1/20` (written with
`q = k^{1/2}`), `τ = k/ε`, `L = k^{3/2}/ε`, and `Δx = πη/1.5`, the number of time steps for a
duration `4τ` is `M = 4τ/Δt = 80L/Δx = (120/π)(L/η)`. -/
theorem dns_steps (q ε Δx η : ℝ) (hε : ε ≠ 0) (hx : Δx ≠ 0) (hη : η ≠ 0) :
    4 * (q ^ 2 / ε) / (Δx / (20 * q)) = 80 * (q ^ 3 / ε) / Δx ∧
      80 * (q ^ 3 / ε) / (π * η / (3 / 2)) = 120 / π * ((q ^ 3 / ε) / η) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨by field_ring, by field_ring⟩

/-- Eqs. (9.8), (9.9), (9.12): write `s = Re_L^{1/4}` (so `L/η = s³ = Re_L^{3/4}`) and suppose
`N = c s³`, `M = d s³`. Then `N³M = c³d Re_L³`; with `Re_L = (3/20)R_λ²` this is
`c³d (3/20)³ R_λ⁶`, while `N⁴ = c⁴(3/20)³R_λ⁶` (i.e. `N ∝ R_λ^{3/2}`) and
`(N³)⁴ = c¹²(3/20)⁹R_λ¹⁸` (i.e. `N³ ∝ R_λ^{9/2}`). -/
theorem dns_cost_scaling (s c d Rlam : ℝ) (hRe : s ^ 4 = 3 / 20 * Rlam ^ 2) :
    (c * s ^ 3) ^ 3 * (d * s ^ 3) = c ^ 3 * d * (s ^ 4) ^ 3 ∧
      c ^ 3 * d * (s ^ 4) ^ 3 = c ^ 3 * d * (3 / 20) ^ 3 * Rlam ^ 6 ∧
      (c * s ^ 3) ^ 4 = c ^ 4 * (3 / 20) ^ 3 * Rlam ^ 6 ∧
      ((c * s ^ 3) ^ 3) ^ 4 = c ^ 12 * (3 / 20) ^ 9 * Rlam ^ 18 := by
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [hRe]; ring
  · calc (c * s ^ 3) ^ 4 = c ^ 4 * (s ^ 4) ^ 3 := by ring
      _ = c ^ 4 * (3 / 20) ^ 3 * Rlam ^ 6 := by rw [hRe]; ring
  · calc ((c * s ^ 3) ^ 3) ^ 4 = c ^ 12 * (s ^ 4) ^ 9 := by ring
      _ = c ^ 12 * (3 / 20) ^ 9 * Rlam ^ 18 := by rw [hRe]; ring

/-- Exercise 9.1, Eqs. (9.14)–(9.15): with `Δt = 0.1τη`, `τ/τη = Re_L^{1/2}` and
`Re_L = (3/20)R_λ²`, the number of steps `M = 4τ/Δt = 40 Re_L^{1/2}` is `M = 4√15 R_λ`. -/
theorem dns_steps_kolmogorov (Rlam : ℝ) (hR : 0 ≤ Rlam) :
    40 * Real.sqrt (3 / 20 * Rlam ^ 2) = 4 * Real.sqrt 15 * Rlam := by
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have e : 3 / 20 * Rlam ^ 2 = (Real.sqrt 15 / 10 * Rlam) ^ 2 := by
    linear_combination (-(Rlam ^ 2) / 100) * h15
  rw [e, Real.sqrt_sq (by positivity)]
  ring

end PopeTF.Ch09
