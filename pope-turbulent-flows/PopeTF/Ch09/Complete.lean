import PopeTF.Ch09.DNS
import PopeTF.Appendix.Analysis

/-!
# The remaining results on direct numerical simulation (Pope, Chapter 9)

Equation numbers refer to S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000).

The remaining equations of Chapter 9: the finite Fourier representation of a velocity field in a
periodic cube, the computing time of a simulation (with time steps set by the Kolmogorov
timescale in Exercise 9.1), and the Fourier–Chebyshev representation of channel flow (Kim, Moin
and Moser 1987). The Chebyshev polynomials are defined on `[−1, 1]` by `Tₙ(cos θ) = cos nθ`, and
the recurrence `T_{n+2} = 2ξT_{n+1} − Tₙ` shows that they are polynomials.

## Main results

* `dnsField`, `dnsField_periodic` — the representation `u(x, t) = Σ_κ e^{iκ·x}û(κ, t)` in the
  periodic cube of side `L`, and its periodicity, Eq. (9.1).
* `dns_cpu_days` — the simulation time at 1 [gigaflop], `T_G = Re_L³/(5.4 × 10⁸)` [days],
  which is `R_λ⁶/(1.6 × 10¹¹)` [days] for `Re_L = (3/20)R_λ²`, Eq. (9.13).
* `dns_kolmogorov_cost` — with `Δt/τη = 0.1`, the cost is `N³M ≈ 0.93R_λ^{11/2}` and the time
  `T_G ≈ 1.08(R_λ/100)^{11/2}` [days], Exercise 9.1, Eqs. (9.16)–(9.17).
* `chebT`, `chebT_zero`, `chebT_one`, `chebT_succ_succ`, `chebT_ends`, `channelMode`,
  `channel_coordinate` — the Chebyshev polynomials and the basis modes of the channel-flow
  representation, with `ξ = 2y/h − 1` mapping `[0, h]` onto `[−1, 1]`, Eq. (9.18).
-/

noncomputable section

namespace PopeTF.Ch09

open Real

/-- Eq. (9.1): the finite Fourier representation of a velocity component in the periodic cube of
side `L`, `u(x, t) = Σ_κ e^{iκ·x}û(κ, t)` with `κ = 2πn/L`, `n ∈ S ⊂ ℤ³`. -/
def dnsField (L : ℝ) (S : Finset (Fin 3 → ℤ)) (uhat : (Fin 3 → ℤ) → ℂ) (x : Vec) : ℂ :=
  ∑ n ∈ S, Complex.exp (Complex.I * ((∑ j, 2 * π / L * n j * x j : ℝ) : ℂ)) * uhat n

/-- Eq. (9.1): the representation is periodic: shifting `x` by `L` in the direction `eₖ` leaves
`u` unchanged. -/
theorem dnsField_periodic (L : ℝ) (hL : L ≠ 0) (S : Finset (Fin 3 → ℤ))
    (uhat : (Fin 3 → ℤ) → ℂ) (x x' : Vec) (k : Fin 3)
    (hx' : ∀ j, x' j = x j + if j = k then L else 0) :
    dnsField L S uhat x' = dnsField L S uhat x := by
  simp only [dnsField, hx']
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∑ j, 2 * π / L * (n j : ℝ) * (x j + if j = k then L else 0)
      = ∑ j, 2 * π / L * (n j : ℝ) * x j + 2 * π * (n k : ℝ) := by
    rw [show (fun j => 2 * π / L * (n j : ℝ) * (x j + if j = k then L else 0))
        = fun j => 2 * π / L * (n j : ℝ) * x j + if j = k then 2 * π / L * (n j : ℝ) * L else 0
        from funext fun j => by split_ifs <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k),
      show 2 * π / L * (n k : ℝ) * L = 2 * π * (n k : ℝ) * (L / L) by ring, div_self hL, mul_one]
  have h1 : Complex.exp (Complex.I * ((2 * π * (n k : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * π * (n k : ℝ) : ℝ) : ℂ) = (n k : ℂ) * (2 * π * Complex.I) by
      push_cast
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I (n k)
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add, h1, mul_one]

/-- Eq. (9.13): with `N³M ∼ 160Re_L³` (9.12) floating-point operations per mode-step taken as
`10³`, at 1 [gigaflop] the simulation takes
`T_G = 10³N³M/(10⁹ × 60 × 60 × 24) = Re_L³/(5.4 × 10⁸)` [days], which lies between `(Re_L/815)³`
and `(Re_L/810)³` (≈ `(Re_L/800)³`); with `Re_L = (3/20)R_λ²` it is `R_λ⁶/(1.6 × 10¹¹)`, between
`(R_λ/75)⁶` and `(R_λ/70)⁶`. -/
theorem dns_cpu_days (ReL Rlam : ℝ) (hR : ReL = 3 / 20 * Rlam ^ 2) :
    10 ^ 3 * (160 * ReL ^ 3) / (10 ^ 9 * 60 * 60 * 24) = ReL ^ 3 / 540000000 ∧
      ReL ^ 3 / 540000000 = Rlam ^ 6 / 160000000000 ∧
      (ReL / 815) ^ 3 ≤ ReL ^ 3 / 540000000 ∧ ReL ^ 3 / 540000000 ≤ (ReL / 810) ^ 3 ∧
      (Rlam / 75) ^ 6 ≤ Rlam ^ 6 / 160000000000 ∧ Rlam ^ 6 / 160000000000 ≤ (Rlam / 70) ^ 6 := by
  have h3 : 0 ≤ ReL ^ 3 := by
    rw [hR]
    positivity
  have h6 : 0 ≤ Rlam ^ 6 := by positivity
  refine ⟨by ring, by rw [hR]; ring, ?_, ?_, ?_, ?_⟩
  · rw [show (ReL / 815) ^ 3 = ReL ^ 3 / 541343375 by ring]
    linarith
  · rw [show (ReL / 810) ^ 3 = ReL ^ 3 / 531441000 by ring]
    linarith
  · rw [show (Rlam / 75) ^ 6 = Rlam ^ 6 / 177978515625 by ring]
    linarith
  · rw [show (Rlam / 70) ^ 6 = Rlam ^ 6 / 117649000000 by ring]
    linarith

/-- Exercise 9.1, Eqs. (9.16)–(9.17): with `Δt/τη = 0.1`, `M = 4√15 R_λ` (9.15) and
`N³ ≈ 0.06R_λ^{9/2}` (9.9); writing `s = R_λ^{1/2}`, the cost is
`N³M ∼ 0.24√15 R_λ^{11/2} ≈ 0.93R_λ^{11/2}` (9.16), and the time at 1 [gigaflop] is
`T_G = 10³N³M/(10⁹ × 60 × 60 × 24) = (5/18)√15 (R_λ/100)^{11/2} ≈ 1.08(R_λ/100)^{11/2}` [days]
(9.17). -/
theorem dns_kolmogorov_cost (s : ℝ) :
    0.06 * s ^ 9 * (4 * Real.sqrt 15 * s ^ 2) = 0.24 * Real.sqrt 15 * s ^ 11 ∧
      0.92 < 0.24 * Real.sqrt 15 ∧ 0.24 * Real.sqrt 15 < 0.94 ∧
      10 ^ 3 * (0.24 * Real.sqrt 15 * s ^ 11) / (10 ^ 9 * 60 * 60 * 24)
        = 5 / 18 * Real.sqrt 15 * (s / 10) ^ 11 ∧
      1 < 5 / 18 * Real.sqrt 15 ∧ 5 / 18 * Real.sqrt 15 < 1.1 := by
  have h1 : (3.87 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 15 < 3.88 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by ring, by linarith, by linarith, by ring, by linarith, by linarith⟩

/-! ### Chebyshev polynomials and the channel-flow representation -/

/-- The Chebyshev polynomial `Tₙ(ξ)` on `[−1, 1]`, `Tₙ(cos θ) = cos nθ`. -/
def chebT (n : ℕ) (ξ : ℝ) : ℝ := Real.cos (n * Real.arccos ξ)

/-- `T₀ = 1`. -/
theorem chebT_zero (ξ : ℝ) : chebT 0 ξ = 1 := by
  simp [chebT]

/-- `T₁(ξ) = ξ` on `[−1, 1]`. -/
theorem chebT_one {ξ : ℝ} (h1 : -1 ≤ ξ) (h2 : ξ ≤ 1) : chebT 1 ξ = ξ := by
  simp [chebT, Real.cos_arccos h1 h2]

/-- The Chebyshev recurrence `T_{n+2} = 2ξT_{n+1} − Tₙ` on `[−1, 1]`: `chebT n` is the
polynomial `Tₙ`. -/
theorem chebT_succ_succ (n : ℕ) {ξ : ℝ} (h1 : -1 ≤ ξ) (h2 : ξ ≤ 1) :
    chebT (n + 2) ξ = 2 * ξ * chebT (n + 1) ξ - chebT n ξ := by
  have hc := Real.cos_arccos h1 h2
  unfold chebT
  have e1 : ((n + 2 : ℕ) : ℝ) * Real.arccos ξ
      = ((n + 1 : ℕ) : ℝ) * Real.arccos ξ + Real.arccos ξ := by
    push_cast
    ring
  have e2 : (n : ℝ) * Real.arccos ξ = ((n + 1 : ℕ) : ℝ) * Real.arccos ξ - Real.arccos ξ := by
    push_cast
    ring
  rw [e1, e2, Real.cos_add, Real.cos_sub, hc]
  ring

/-- `Tₙ(1) = 1` and `Tₙ(−1) = (−1)ⁿ`: the values at the walls `y = h` and `y = 0`. -/
theorem chebT_ends (n : ℕ) : chebT n 1 = 1 ∧ chebT n (-1) = (-1) ^ n := by
  refine ⟨?_, ?_⟩
  · simp [chebT, Real.arccos_one]
  · rw [chebT, Real.arccos_neg_one]
    exact Appendix.cos_nat_mul_pi n

/-- Eq. (9.18): a basis mode of the channel-flow representation (Kim, Moin and Moser 1987),
`exp(2πiₙₓx/Lₓ) T_{n_y}(2y/h − 1) exp(2πin_zz/L_z)`: Fourier modes in the periodic directions and
a Chebyshev polynomial across the channel `0 ≤ y ≤ h`. -/
def channelMode (Lx Lz h : ℝ) (nx nz : ℤ) (ny : ℕ) (x y z : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * nx * x / Lx) * (chebT ny (2 * y / h - 1) : ℂ)
    * Complex.exp (2 * π * Complex.I * nz * z / Lz)

/-- Eq. (9.18): the cross-stream coordinate `ξ = 2y/h − 1` maps the channel `[0, h]` onto the
Chebyshev interval `[−1, 1]`. -/
theorem channel_coordinate (h y : ℝ) (hh : 0 < h) (hy : 0 ≤ y) (hyh : y ≤ h) :
    -1 ≤ 2 * y / h - 1 ∧ 2 * y / h - 1 ≤ 1 := by
  have h1 : 0 ≤ 2 * y / h := by positivity
  have h2 : 2 * y / h ≤ 2 := by
    rw [div_le_iff₀ hh]
    linarith
  constructor <;> linarith

end PopeTF.Ch09
