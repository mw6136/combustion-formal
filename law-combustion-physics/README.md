# LawCP: a Lean 4 formalization of Law, *Combustion Physics*

This folder formalizes the exact mathematical results of C. K. Law, *Combustion Physics*
(Cambridge University Press, 2006), and of its solution manual, in Lean 4 with Mathlib.
Modeling assumptions (unity Lewis number, flame-sheet chemistry, quasi-steadiness, and so on)
appear as explicit hypotheses; what is proved is that the book's equations follow from them.

> **Status.** Every chapter of the book and of the solution manual has formalized results.
> `EQUATIONS.md` maps each equation number to the theorems that formalize it and ends with a
> coverage table: every one of the book's 1771 numbered equations is cited by at least one theorem.
> Where an equation is exact, a theorem proves it from the stated hypotheses; where it is a
> definition, a postulated model, an approximation, or a numerical fit, the theorems prove what can
> be stated exactly about it (its consequences, limits, bounds, or the properties the text claims),
> and "Not formalized" below lists what remains. The sources have not yet been compiled (see
> "Building" below), so the first CI run may report errors that need a fix.

## Building

The project is pinned to Lean `v4.15.0` and Mathlib `v4.15.0` (`lean-toolchain`,
`lakefile.toml`).

### On GitHub

This folder is one book in the `combustion-formal` repository. The repository's shared
workflow, `.github/workflows/build.yml` at the top of the repository, finds every top-level
folder that contains a lakefile and builds each in its own job. For this folder it rejects any
`sorry`, `admit`, or `axiom`, installs the toolchain pinned in `lean-toolchain`, downloads the
prebuilt Mathlib cache, and runs `lake build`. The resolved `lake-manifest.json` is attached to
the run as the artifact `lake-manifest-law-combustion-physics`; commit it to this folder after
the first successful build to make later builds reproducible.

Lake never compiles a file whose imports failed, so a failed `lake build` shows only the first
broken file in each import chain. When the build fails, the workflow therefore runs
`scripts/all_errors.py`, which keeps rebuilding on the runner: after each attempt it replaces
the proof of every declaration with an error by `sorry` (or blanks out a declaration whose
statement has an error), keeping the line numbers, until everything that can compile has
compiled. Its report, `build-errors.txt`, lists every error with the committed line numbers and
is attached to the run as the artifact `build-errors-law-combustion-physics`. The rewrites exist
only on the runner; the job still fails.

### Locally

```bash
# install elan: https://github.com/leanprover/elan
cd law-combustion-physics
lake exe cache get   # downloads Mathlib's compiled files (several GB)
lake build
```

`scripts/gen_root.py` regenerates `LawCP.lean` (the root file that imports every module).
`scripts/all_errors.py` lists every compilation error in one pass, as described above; run it from
this folder after a failed `lake build`, on a copy you don't mind having rewritten.
`scripts/check_ch06.py` evaluates the transcendental numbers quoted in the Chapter 6 problems.
`scripts/eq_map.py` regenerates `EQUATIONS.md` from the docstrings; `scripts/book_equations.txt`
lists the book's equation numbers for its coverage table.

## Layout

| Path | Contents |
| --- | --- |
| `LawCP/Basic.lean` | Shared lemmas: square roots, quadratic roots, the mean value theorem, linear ODE uniqueness, `d²u/dx² = 0 ⇒ u` affine, and a criterion for two equations to be equivalent |
| `LawCP/Ch01/` | Mixtures, stoichiometry, chemical equilibrium, energy conservation and adiabatic flame temperature. `Thermodynamics.lean` has the relations of Sections 1.2–1.4: the total differential, the Euler and Gibbs–Duhem relations, phase and multiple-reaction equilibria, the CHON system, and the sensible enthalpy as an integral |
| `LawCP/Ch02/` | Reaction rates, Lindemann/RRK/Troe falloff, steady states, chain branching and explosion limits. `RateEquations.lean` has the reversible and global rates, the steady-state and partial-equilibrium relations, collision theory, and transition-state theory of Sections 2.1–2.4 |
| `LawCP/Ch03/` | Hydrogen oxidation limits, reduced mechanisms (Section 3.11), computational singular perturbation. `Sensitivity.lean` has the matrix forms of the reduction, the sensitivity equation from the symmetry of second derivatives, and the fast and slow CSP modes |
| `LawCP/Ch04/` | Kinetic theory of transport, Eucken and Wilke relations, hard-sphere collision integrals. `CollisionIntegrals.lean` has the property fluxes, the intermolecular potentials and combining rules, the collision-integral fits, and the Chapman–Enskog coefficients with their practical units |
| `LawCP/Ch05/` | Conservation equations, coupling functions, mixture fraction, reaction-sheet jump relations. `ConservationLaws.lean` derives the conservation laws on a one-dimensional control volume (the divergence theorem, localization, and the interface jumps) and states their other forms |
| `LawCP/Ch06/` | Chambered, Burke–Schumann, droplet, and counterflow flames; Stefan flow; the d²-law. `FlameProblems.lean` has the governing equations and boundary conditions of Sections 6.1–6.5, the partial sums and absolute convergence of the Burke–Schumann series, and the droplet and counterflow formulations |
| `LawCP/Ch07/` | Rankine–Hugoniot relations and CJ waves; premixed flame structure, the integral and Frank-Kamenetskii analyses, the asymptotic eigenvalue, burning-velocity measurement relations, overall order and activation energy. `Governing.lean` has the jump conditions, the formulation (7.3.1)–(7.3.14), and the outer and inner problems of the asymptotic analysis with their matching |
| `LawCP/Ch08/` | Minimum ignition energy, thermal explosion and the Semenov criterion, the well-stirred reactor S-curve and its turning points, hot-surface ignition, extinction through volumetric heat loss, flammability limits (Le Chatelier), the flat-burner flame. `Governing.lean` has the nondimensional formulations, the asymptotic turning points (8.1.25)–(8.1.28), hot-surface ignition, the heat-loss analysis, and the flame-base stability condition |
| `LawCP/Ch09/` | Asymptotic structure: the generalized premixed reaction zone (coupling function, delta-function closure, jump relations, Liñán's canonical form, burning-rate relation), nonpremixed flame regimes in the chambered flame, the exact partial-burning reaction zone, the near-equilibrium canonical form and its symmetry, the mixture-fraction formulation. `Formulation.lean` has the reaction-zone equations, the matching conditions, the chambered-flame formulation, and the properties of the numerical fits |
| `LawCP/Ch10/` | Aerodynamics of laminar flames: the method of characteristics and corner formation, flame-surface wrinkling, stretch rates of model flames, the integral analysis of stretched and curved flames (temperature, burning fluxes, extinction), the asymptotic counterflow flame, Markstein length, Bunsen-flame configurations, and the flame-front dispersion relation with its stability thresholds. `Formulation.lean` has the G-equation, the kinematics of stretch, the counterflow flame with the explicit function I(ỹ; Le) and the Gaussian-tail bounds behind (10.4.64), and the linear stability problem from the base state to the dispersion relation |
| `LawCP/Ch11/` | Turbulent combustion: pdf moments and Reynolds/Favre averaging (for densities and for an abstract linear average), Kolmogorov scalings and the cost of DNS, the Boussinesq, `k`–`ε`, Smagorinsky, and Germano relations, the averaged Arrhenius factor, the premixed regime diagram, turbulent burning velocities (reaction-sheet, vector, fractal, and dynamic descriptions, with the bending of the last), the Bray–Moss–Libby relations and counter-gradient diffusion, and the nonpremixed scales and beta-pdf parameters. `Equations.lean` has the pdf relations of Section 11.1 (moments, marginal and conditional pdfs, the correlation bounds, and the integral scale), the governing equations and their averages for an abstract linear ensemble mean, the moment equations and the closure models (gradient transport, Boussinesq, `k`–`ε`, Smagorinsky, eddy breakup, and eddy dissipation) with their stated properties, the filtering relations of large-eddy simulation, and the Bray–Moss–Libby pdf and the decay of the scalar variance |
| `LawCP/Ch12/` | Boundary-layer flows: the Falkner–Skan and stagnation-flow similarity conditions, coupling-function solutions and the coordinate changes that remove transverse convection, the ablating flat plate (flame sheet, transfer number, local and average burning rates), the mixing layer, the round jet (similarity solution, momentum and fuel integrals, flame shape and height, lifted flame and blowout), the supersonic flat plate and the maximum ignition distance, and the natural-convection similarity exponents. `Equations.lean` has the order-of-magnitude reduction to the boundary-layer equations, the operator `L_b` and the Howarth–Dorodnitzyn transformation with the chain rule for `f(s, η)`, the Blasius bounds, the inner problems of stagnation-point, flat-plate, and mixing-layer ignition (with the Gaussian-tail asymptotics of the mixing layer), the jet balances and the similarity reduction of the fuel equation, the supersonic dissipation and recovery terms, and the natural-convection pressure, wall, and energy relations |
| `LawCP/Ch13/` | Two-phase flows: droplet heating and the distillation limit, fuel-vapor accumulation, variable-property droplet burning (13.2.6)–(13.2.8), the quasi-steady radius, the limits of the convection correlations, droplet interaction through a velocity potential, the ξ coordinate of droplet ignition and extinction, multicomponent and slurry droplets (the d³-law), carbon particles (frozen, detached-flame, attached-flame, and diffusion-limited rates, the d-law, and the two resistances), the minimum droplet size and inter-droplet spacing, the Sauter mean diameter and the chi-square size moments, adiabatic spray vaporization, and heterogeneous laminar flames. `Equations.lean` has the reference-temperature rules; the boundary conditions, frozen solution, inner structure, and extinction Damköhler number of droplet ignition and extinction; liquid-phase diffusion and Raoult's law; the carbon-particle formulation and its surface-reaction limit; the exchanges of number, mass, momentum, energy, and species between droplets and gas in the spray equations; the saturation criterion and the chamber function of spray vaporization; and the energy equation and the temperature–gas-fraction equation of heterogeneous flames |
| `LawCP/Ch14/` | Combustion in supersonic flows: entropy production and the frozen and equilibrium sound speeds, the acoustic dispersion relation with its equilibrium, frozen, and high-frequency limits, Mach angles, the area–velocity relation and the nonequilibrium nozzle (the memory integral and its frozen and equilibrium limits), characteristics and compatibility relations for unsteady and steady flows, strong CJ detonations and the Taylor expansion wave, normal and oblique shocks and their strong-shock limits, the steady ZND equations and the thermicity, the pulsating-instability criterion, the Chernyi strong blast, and curved detonations (the quenching turning point, the dual solutions, and the critical initiation energy). `Fields.lean` states the partial differential equations for fields of `(t, x)` or `(x, y)`: the material derivative and the derivative along streamlines, `a_e ≤ a_f`, the velocity potential, the general method of characteristics for `n` equations, Riemann invariants, the Taylor wave as an exact solution, steady two-dimensional flow along streamlines, and the change to the shock frame. `TaylorSedov.lean` has Taylor's exact strong blast: the similarity reduction, Sedov's energy integral, and Sedov's closed-form solution with its behavior at the center. `Structure.lean` has the results read off Figs. 14.2.2, 14.5.2, and 14.6.6 and the statements of Section 14.9 |
| `LawCP/Problems/ChNN.lean` | Solution-manual problems for Chapter NN |
| `EQUATIONS.md` | The map from equation numbers to theorems, with the coverage table, generated by `scripts/eq_map.py` |

## Conventions

* Scaled variables (`T̃`, `Ỹ_i`, `x̃`) are written without tildes in Lean; docstrings say which
  quantities are scaled.
* Derivatives are stated with `HasDerivAt`, integrals with Mathlib's interval and Bochner
  integrals, and limits with `Filter.Tendsto`.
* Each theorem's docstring cites the equation numbers it formalizes, for example "Eqs.
  (6.4.28)–(6.4.31)".

## Errata found so far

### Book

* Table 1.4, acetylene: the heat of combustion should read 300.40 [kcal/mol] (≈ 11,537
  [cal/g]), not 2300.40 [kcal/mol] and 88,348.2 [cal/g].
* Table 2.1, Br row: the values use Br₂(l) as the reference state and differ from the
  gas-phase values of Table 1.3 by 7.4 [kcal/mol].
* Section 3.11.3.1: "IV′ = −IV" should read IV′ = −V (`fourStep_rate_IV_erratum` gives a
  counterexample to the printed form).
* Eq. (3.12.4): the numerator index should be ν_{A,k}, not ν_{A,i}.
* Problem 3.6: the exponent of [H₂O] should be +0.5, not −0.5 (the manual uses +0.5).
* Problem 3.7: the book and the manual state different rate constants (ω₁ and ω₂ are
  interchanged, and "R ⇌ F" versus "R ⇌ P"); both lead to the same characteristic polynomial.
* Section 6.4.3, after Eq. (6.4.35): the alternate boundary conditions set Ỹ_{F,s} = 1 and
  write φ* = Ỹ_{F,s}/Ỹ_{O,∞} = 1/Ỹ_{O,∞}, but Ỹ_{F,s} is given by Eq. (6.4.32). With the general
  Ỹ_{F,s}, Eq. (6.4.36) and Eq. (6.4.29) describe the same sheet (`droplet_alt_consistent`).
* Eq. (8.2.17): by the chain rule, ∂T̃_in/∂ñ = +β dθ/dχ, not −β dθ/dχ. The printed sign is
  inconsistent with Eq. (8.2.18), which follows from the + sign and the negative root
  θ′(0) = −(1 − Δ)^{1/2} (`hot_surface_wall_gradient`).
* Section 8.5.1, after Eq. (8.5.1): with a lean flammability limit of 5.0 percent and a heat of
  combustion of 192 [kcal/mol] for methane, the constant is C = 5.0 × 192 = 960, not 920 (920
  corresponds to a limit of about 4.8 percent).
* Eq. (9.1.42): the last term of the exponent should be −μ(θ̃)_∞, not −(θ̃)_∞. From (9.1.34),
  ln[M₀²/(LeΔ)] = (T̃₁⁺ + Ỹ₁⁺/Le) − p, and (9.1.38)–(9.1.39) give p = μ[(θ̃)_∞ − (θ̃ + η)_{−∞}], so
  M₀² = LeΔ exp[(T̃₁⁺ + Ỹ₁⁺/Le) + μ(θ̃ + η)_{−∞} − μ(θ̃)_∞] (`burning_rate_relation`). The two forms
  agree when there is no leakage, (θ̃)_∞ = 0, as for μ < 0.15 in (9.1.41), and in the standard flame
  (9.1.43).
* Section 9.2.3, discussion of Figure 9.2.5 (β > 1/2): the statement T̃_o > (T̃_f)_{N.E.} holds only
  for β > 1. By Eq. (9.2.14), (T̃_f)_{N.E.} − T̃_o = (1 − β)Ỹ_{O,o}/(1 + Ỹ_{O,o}), which is positive for
  1/2 < β < 1 (`near_equilibrium_vs_hot_boundary`); β > 1 is also where Section 9.3.1 notes that
  the ignition analysis breaks down.
* Problem 9.4: with T̃_in = T̃_f − εθ, the boundary conditions (9.P.2) need minus signs,
  (dθ/dχ)_{χ→∓∞} = −dT̃₀^∓(x̃_f)/dx̃, as in (9.3.20) and (9.3.22). In (9.P.1) the fuel factor carries the
  oxidizer-side gradient dT̃₀⁻/dx̃ (as in (9.3.18)) and the oxidizer factor carries dT̃₀⁺/dx̃; the
  printed equation has them interchanged relative to the printed h_F = T̃₁⁺ + Ỹ_{F,1}⁺/Le_F and
  h_O = T̃₁⁻ + Ỹ_{F,1}⁻/Le_O (whose second term should be an oxidizer quantity). The solution
  manual's Eq. (9.S.4.13) has the consistent pairing (θ + h_F + (dT̃₀⁻/dx̃)χ)(θ + h_O + (dT̃₀⁺/dx̃)χ),
  with h_F = T̃₁⁻ + Ỹ_{F,1}⁻/Le_F and h_O = T̃₁⁺ + Ỹ_{O,1}⁺/Le_O; with it, the exponent of δ in part (c)
  is [(1 + γ)/2]h_F + [(1 − γ)/2]h_O (`p4_inner_equation`, `p4_canonical`).
* Eq. (10.9.27): eliminating the amplitudes from (10.9.20)–(10.9.26), with the bounded solutions
  of (10.9.20)–(10.9.22), gives
  (2 + q̃_c)ω̂² + 2(1 + q̃_c)k̂[1 + (1 − Ma°)ℓ̂_T°k̂]ω̂ − q̃_c(1 + q̃_c)k̂[k̂ − 2(1 − Ma°)ℓ̂_T°(1 + q̃_c)k̂²/q̃_c − ĝ/(1 + q̃_c)] = 0,
  which is Markstein's dispersion relation with the body force (`normal_mode_dispersion`). The
  printed ω̂ coefficient 2(1 + q̃_c)k̂ drops the term in ℓ̂_T°, which is of the same order as the
  ℓ̂_T° term that the constant keeps; correspondingly, (10.9.28) should read
  ω̂ = [(1 + q̃_c)/(2 + q̃_c)]{−k̂[1 + (1 − Ma°)ℓ̂_T°k̂] + [D + 2(1 − Ma°)ℓ̂_T°k̂³ + (1 − Ma°)²ℓ̂_T°²k̂⁴]^{1/2}},
  with D the printed radicand. The stability boundaries are unchanged, because ω̂ = 0 is a root
  exactly when the constant term vanishes (`dispersion_constant_term`), so the cutoffs k̂_g and
  k̂_n and the conclusions of Section 10.9.2 stand.
* Eq. (11.3.35): the first relation should read c̄ = β(x, t) (the Reynolds mean, which is the
  probability of the burned state), not c̃ = β. By (11.3.34) the Favre mean is
  c̃ = β/(1 + q̂(1 − β)), which is smaller than β whenever q̂ > 0 and 0 < β < 1
  (`bml_favre_vs_reynolds`). The other two relations of (11.3.35) are correct (`bml_variance`,
  `bml_skewness`).
* Eq. (12.4.24): the factor in the denominator should be squared, (1 + kη_f²/4)², because
  u ∝ (1 + kη²/4)⁻² by Eq. (12.4.19) (`jet_flame_shape`). Setting η_f = 0 still gives Eq. (12.4.25).
* Section 12.6, after Eq. (12.6.14): with 4m − 1 = 0, the fourth term decays as
  s^{5m−2} = s^{−3/4}, not s^{−3/2} (`natural_convection_exponents`); the conclusion m = 1/4 is
  unchanged.
* Section 13.4.3: the C–CO₂ surface reaction is listed as C + 2CO₂ → 2CO; it is C + CO₂ → 2CO, as in
  (C3) and as used in (13.4.5)–(13.4.7) (`carbon_coupling`).
* Eq. (13.7.6): the last source term should carry a minus sign, −∫∫ρ_ℓ4πr_s²ṙ_s(u − v)f dr_s du. The
  gas receives the gasified mass −∫∫ρ_ℓ4πr_s²ṙ_sf dr_s du of (13.7.5) with the droplet velocity u, so in
  the nonconservative form the source is that mass flux times u − v. With the printed plus sign, the
  total momentum of gas and droplets would change at twice that rate (`spray_momentum_balance`).
* Eq. (13.8.17): the right-hand side should be −ln(1 + B_v), from (13.8.16) with d/dt = u d/dx. With
  this sign the chamber function (13.8.19), an integral from R_s to 1, is positive
  (`spray_transport`, `chamber_function`).
* Eq. (14.4.48): the reaction term enters the compatibility relations with a minus sign,
  (M_f² − 1)^{1/2}dp/dσ ± ρq²dθ/dσ − q(M_f² − 1)^{−1/2}Σᵢαᵢ(wᵢ/ρ)ds/dσ = 0, as follows from
  (14.4.44) and (14.4.11) (`steady_compatibility`).
* Eq. (14.5.24): the right-hand side should be (1/2)D²m − Df + g, not D²m − (1/2)Df + g; Eq.
  (14.5.26) follows from the corrected form (`steady_detonation_frame`, `thermicity_master`).
* Section 14.6.1: the estimate T_N ≈ 2γ(γ − 1)D²/((γ + 1)²c_p) has an extra factor γ − 1. The
  strong-shock temperature (14.5.14) is T_N = 2γD²/((γ + 1)²c_p), which is the form that (14.6.2)
  uses (`instability_criterion`).
* Eqs. (14.6.4)–(14.6.5): M_I should be M₁ = M_I/sin θ_I, as in (14.6.3) (`oblique_shock_deflection`,
  `oblique_shock_pressure`).
* Eq. (14.8.4): the flux and the geometric term carry ρu(h + v²/2); they should carry ρv(h + v²/2),
  with the laboratory velocity v of (14.8.2)–(14.8.3) (u = D − v is the shock-frame velocity,
  introduced afterwards). The shock-frame equation (14.8.8) follows from the corrected form
  (`shock_frame_equations`).
* Eq. (14.8.15): the factor (γD̂² − 1) should be (γD̂² + 1), consistent with Eq. (14.8.19)
  (`curved_momentum_integral`, `sonic_burned_state`).
* Section 14.8, after Eq. (14.8.20): "dividing Eq. (14.8.19) by Eq. (14.8.16)" should refer to Eq.
  (14.8.14) (`curved_velocity_quotient`).
* Problem 14.4: the exponent of (γ + 1)/(2γ) should be −(γ + 1)/(2(γ − 1)). As printed, t_C < 2L/D_CJ,
  which is impossible because t_C = 2t_B > 2t_A = 2L/D_CJ; the solution manual's (14.S.4.10) has the
  negative exponent (`p4_total_time_strong`).
* Problem 14.7: the exponential factor of λ* should be exp(E_a(γ + 1)²/(nγD²)), not
  exp(−E_a(γ + 1)²/(nγD)), with E_a per unit mass (the Arrhenius factor is e^{−E_a/(RT)}) and
  RT* = γD²/(γ + 1)²; the manual's (14.S.7.10) agrees with the correction (`p7_sonic_lambda`).
* Problem 14.8: with the strong-shock sound speed a_N = √(2γ(γ − 1))D/(γ + 1) of (14.5.14), the period
  is (2γ + √(2γ(γ − 1)))/(γ + 1) · t_ig, about 1.61t_ig for γ = 1.4. The printed
  (2 + √(2(γ − 1)))/(3 − γ) · t_ig, about 1.81t_ig, follows from a = √(2(γ − 1))D/(γ + 1), which lacks
  the factor √γ (`p8_period`, `p8_period_book_form`).

### Remarks

* Eq. (1.4.21): with h̄°(C₂H₂) = 54.5 [kcal/mol] from Table 1.3, q̄_p = −54.5 [kcal/mol]; the
  printed −54.2 [kcal/mol] is the JANAF value 54.19 (`acetylene_decomposition`).
* Eq. (5.4.54) is oriented opposite to Eq. (5.4.39): it is 1 at the fuel boundary B− and 0 at B+.
  With the orientation of (5.4.39), it reads (Z_k − Z_{k,B−})/(Z_{k,B+} − Z_{k,B−}), which is one
  minus the printed form (`element_mixture_fraction`).
* The book has no Eq. (5.5.15); the numbering goes from (5.5.14) to (5.5.16).
* Eqs. (7.8.3)–(7.8.4) are approximations. Differentiating `(f°)² ∝ [(T_b° − T₀)/(T_b° − T_u)]⁴`
  exactly gives `E_a/(R°T_b°) = 4T_b°(T₀ − T_u)/((T_b° − T₀)(T_b° − T_u))` and
  `Ze = 4(T₀ − T_u)/(T_b° − T₀)`; the printed forms replace `T₀ − T_u` by `T_b° − T_u`, which
  changes `Ze` by exactly 4 (`two_step_activation`).
* Eq. (8.2.26): with χ = βx̃/ε and β = T̃_s(1 − α), the exponents are ±T̃_s(1 − α)x̃/ε; the printed
  ±(1 − α)x̃/ε is the case T̃_s = 1, the value of Fig. 8.2.5 (`composite_solution`).
* Eq. (9.1.40): the fit for μ > 0 is read as 1.344μ − 4μ²(1 − μ)/(1 − 2μ) + 1.2μ² − ln(1 − 4μ²),
  whose pole at μ = 1/2 makes −(θ̃ + η)_{−∞} → ∞ there (`matchFitPos`). Both branches vanish at μ = 0
  with slope 1.344 (`matchFit_at_zero`).
* Eqs. (10.2.33)–(10.2.34) depend on how n is continued off the flame. The step ∇_n·v_{s,t} = 0
  needs n to be constant along the normal, and the second form of (10.2.34) needs
  (v_s × n)·(∇ × n) = 0; both hold when n is the gradient of a distance function
  (`normal_derivative_tangential`, `div_cross`, `stretch_curl_form`).
* Eq. (10.4.65): the book does not give the expansion of (10.4.62) that produces the quartic. With
  ỹ_f² = f̃_b²/Ka° (from (10.4.63)), a quartic Ka°ỹ_f⁴ − ỹ_f² + C = 0 gives f̃_b ≈ 1 − (C/2)Ka°, so the
  stated agreement with (10.4.31) requires C = 2(1 − Ma°) (`counterflow_quartic_scaling`,
  `counterflow_flux_quartic`).
* Eq. (10.4.16) is a geometric approximation; `stretched_flame_response` takes it as an equality and
  then derives A_u/A_M = 1 + (1/Le − 1)Ka and c_p(T_b − T_u) = (1 + S°)Y_uq_c exactly.
* Problem 10.3(a): the planar form of (10.2.39), κ = −sin(α/2) d[w cos(α/2)]/dx, gives
  κ = (x_f/a²)u_o sin α for x_f > 0 and κ = −(x_f/a²)u_o sin α for x_f < 0 (the solution manual
  finds the same), so the stretch is positive on both sides; the printed −(x_f/a²)u_o sin α is the
  value for x_f < 0 (`p3_slot_stretch`).
* Problem 10.4: the tip term R(1 − sin α)/sin α measures α from the axis (as in s_u° = u_o sin α),
  and with that convention the apex height is a/tan α, not a tan α (`p4_bunsen_tip`).
* Problem 10.5 defines L_b by s_b = s_b° − L_bκ, the opposite sign convention from (10.6.1); with
  (10.6.1) the result reads r − 2L_b ln r = s_b°t + const.
* Eq. (11.2.40) keeps only the leading part of the second-order coefficient. The exact
  coefficient of (T′/T̄)² in the expansion of B e^{−T_a/T} is ½[(T_a/T̄)² − 2T_a/T̄], which reduces to
  the printed ½(T_a/T̄)² for T_a ≫ T̄ (`hasDerivAt_arrhenius_deriv`, `arrhenius_mean_expansion`).
* Eq. (11.2.37): with τ_ij and T_ij defined with the factor ρ̄ as in (11.2.33) and (11.2.36), the
  left side of the Germano identity carries the same factor (for a uniform ρ̄); the printed form
  is the identity with ρ̄ = 1 (`germano_identity`).
* Problem 11.2(b): with the manual's numbers, Ka_L runs from about 0.63 (ℓ₀ = 1 [m]) to 2
  (ℓ₀ = 0.1 [m]), so the case straddles the corrugated-flamelet and reaction-sheet regimes; the
  manual lists only the reaction-sheet regime (`p2_case_b`).
* Problem 11.5: the manual's σ² = Z̄(1 − Z̄)/c is the large-c form of the exact beta-pdf variance
  Z̄(1 − Z̄)/(c + 1) that (11.4.10) inverts (`beta_parameters`); the limit is the same.
* Eq. (12.3.25) uses erfc(z) = (2/√π)∫_{−∞}^z e^{−t²}dt, which is the standard erfc(−z) = 1 + erf(z);
  with this definition, erfc(z) ∼ −e^{−z²}/(√πz) as z → −∞ (`gaussian_left_tail`).
* Eqs. (13.2.28) and (13.2.33): the derivation from (13.2.22), and the factor
  [m̃_{v,0}/(T̃_∞²/T̃_a)]² in (13.2.31), give the factors χ⁻⁴ in (13.2.28) and [ln(1 + Ỹ_{O,∞})]⁻⁴ in
  (13.2.33). The text extraction used here shows both exponents without the minus sign, as it does
  for other superscripts (`droplet_ignition_inner`, `droplet_ignition_geometry`,
  `droplet_extinction_damkohler`).
* Section 13.6.1: with the quoted values (B_v = 0.5, ρ_g/ρ_ℓ = 10⁻³, λ/(c_pρ_g) = 100 [cm²/s], and
  s_u° = 40 [cm/s]), Eq. (13.6.3) gives d_{s,o,min} > 0.12 [cm], not ≈ 10 [μm]. The stated size
  corresponds to λ/(c_pρ_g) ≈ 1 [cm²/s], which gives 12–16 [μm]
  (`min_droplet_size_book_values`, `min_droplet_size_unit_diffusivity`).
* Section 13.6.1: with the gas density raised 15-fold, Eq. (13.6.4) gives d_g/d_s ≈ 11, not ≈ 15
  (`interdroplet_spacing_values`).
* Eq. (14.7.13) is Chernyi's thin-layer approximation. For γ = 1.4, its coefficient is
  50π/27 ≈ 5.818 (`blast_energy_coefficient`), about 10% above the 5.31 of Taylor's exact solution,
  as the book notes. For the same γ, the factor 16eγ²/(γ² − 1) in Eq. (14.8.29) is 98e/3 ≈ 88.8, the
  book's "about 90" (`critical_radius_coefficient`).

### Solution manual

* Problem 1.7(a): the large-m limit is ≈ −10.49 [kcal/g], not −10.84 [kcal/g].
* Problem 1.11: the table labels 1800 and 1900 K should be 2000 and 2100 K; interpolation gives
  ≈ 2016 K, not 2035 K.
* Problem 2.1: a factor of 2 is missing in the ODE; the final answer is correct.
* Problem 3.8: the cited equations "(12.38)… (12.32)–(12.37)" should be the (3.11.x) equations.
* Problem 4.3: the final X_{N₂} is 0.7550 (stated 0.756).
* Problem 6.15: the intake and compression strokes at 1000 [rpm] take one revolution, 0.06 [s]
  (the manual uses 0.03 [s]); the initial radius is then √(K_v τ) ≈ 0.0163 [cm] ≈ 163 [μm],
  not 115 [μm].
* Problem 6.14: at 5 [atm] the burning-rate parameter is ln(1.0233) = 0.0231 (stated 0.0230).
* Problem 8.7: the solution defines r̂_f = r_f/r_{f,ad} but then writes r̂² ln r̂² = −L̃_v°. With that
  definition, (8.S.20) and (8.S.25) give ln y = yL̃_v° for y = r̂²; the form of (8.4.9) holds for
  r̂ = r_{f,ad}/r_f. The critical radius r_f = e^{1/2}r_{f,ad} is unaffected (`p7_critical_radius`).
* Problem 11.1(f): the column header of the last table should be τ_c [s] (the time for convection
  over a Kolmogorov scale), not l_K [m].
* Problem 12.3: "Thus, Eq. (12.S.47) yields" should refer to Eq. (12.S.37).
* Problem 12.4: the transverse convection term that ξ = f′/(xη) suppresses is in Eq. (12.S.74), not
  Eq. (12.S.59); and "Eq. (12.S.91) in the reaction zone" should refer to Eq. (12.S.81).
* Problem 12.5: the last sentence should cite Eqs. (12.S.85)–(12.S.86) and the boundary conditions
  (12.S.87), not "(12.S.95)–(10.S.96)" and (12.S.97).
* Problem 13.7: the product is formed at the flame, so the source-free product coupling function is
  T̃ − Ỹ_P, not T̃ + Ỹ_P. With T̃ + Ỹ_P, Eqs. (13.S.7.15)–(13.S.7.20) give a negative condensation
  rate m_P and a burning rate that falls as the condensation heat q_{v,P} rises. With T̃ − Ỹ_P,
  e^{m̃_c} = 1 + (T̃_∞ − T̃_s)/(q̃_v − m̃_P/(σ_Pm̃_c)), so that m̃_P/m̃_c = σ_PỸ_{O,∞}q̃_{v,F}/D,
  q̃_v = q̃_{v,F}(T̃_∞ − T̃_s + Ỹ_{O,∞})/D, and m̃_c = ln(1 + D/q̃_{v,F}), where
  D = T̃_∞ − T̃_s + Ỹ_{O,∞} − σ_PỸ_{O,∞}(q̃_{v,F} − q̃_{v,P}) (`p7_product_coupling`,
  `p7_condensation`). The two versions agree when q_{v,P} = q_{v,F}.
* Problem 14.2: the solution evaluates the entropy along the Hugoniot of a fixed static initial
  state, on which the CJ detonation is a minimum and the CJ deflagration a maximum
  (`p2_cj_classification`), and concludes that the entropy at the CJ detonation is the smaller
  one. The problem asks for a fixed upstream stagnation state, for which the conclusion is the
  opposite. That analysis, which the manual does not give, is formalized: the entropy rise is
  (γ/(γ − 1))ln(T_t2/T_t1) − ln(p_t2/p_t1) (`stagnation_entropy`, `p2_stagnation_pressure_ratio`);
  every stagnation-temperature ratio 1 < T_t2/T_t1 < γ²/(γ² − 1) is reached by a CJ deflagration
  and by a CJ detonation (`p2_cj_pair_exists`, `p2_cj_detonation_bound`); the detonation has the
  higher entropy (`p2_stagnation_cj_entropy`, `p2_stagnation_summary`); and constant-pressure
  combustion has the least (`p2_min_entropy`).
* Problem 14.7: the deficit relation (14.S.7.25) has the form δ = Ae^{θδ}, with
  δ = (D_CJ² − D²)/D_CJ², A = q_Lx*_∞ν_u/(D_CJq_c), and θ = E_a/(RT_s). It has a solution only if
  θA ≤ e⁻¹ (`p7_heat_necessity`, `p7_heat_existence`), so the maximum heat loss (14.S.7.26) carries
  a factor 1/e: q_{L,max}x*_∞ν_u/(D_CJq_c) = RT_s/(eE_a), not RT_s/E_a.
* Problem 14.8: Eq. (14.S.8.3) takes the induction-zone sound speed as √(2(γ − 1))D/(γ + 1); behind a
  strong shock it is √(2γ(γ − 1))D/(γ + 1) (`p8_post_shock`). This is the source of the book's
  period (see "Book" above).

## Not formalized (so far)

The coverage table at the end of `EQUATIONS.md` shows that every book equation is cited. The items
below are what remains: parts of the book that are not exact mathematical results (definitions,
postulated equations, approximations, numerical results), equations formalized only through their
consequences, and steps that need tools Mathlib lacks.

* Problem 4.3(b–d), table lookups; Problem 5.2, which is stated with ≪ conditions.
* Eqs. (6.2.17)–(6.2.25): that the Burke–Schumann series is the solution, which needs the
  completeness of the cosine basis. The integrals, the orthogonality relations, the coefficients,
  the partial sums with their boundary values, and the absolute convergence for ỹ > 0 are
  formalized.
* Problem 6.9: the axisymmetric Burke–Schumann flame needs Bessel functions, which Mathlib
  does not have.
* Problem 6.19: the asymptotic expansion of erfc.
* Problem 7.5: the exact inflection condition is formalized, and so is the identity that
  makes `T̃_b − T̃_infl = θT̃²/T̃_a` with `θ = 2 + O(T̃/T̃_a)`. Selecting the inflection root and
  the resulting limit `ℓ_R°/ℓ_D° = O(ε)` are not.
* Chapter 8: Section 8.3, which is computational; the double integral (8.S.18) of Problem 8.7.
* Chapter 9: the numerical solutions behind Figures 9.1.3 and 9.3.1–9.3.3, from which the fits
  (9.1.40)–(9.1.41), (9.3.7), (9.3.28), and (9.3.29) were made (the properties of the fits that the
  text states are formalized); the O(ε²) partial-burning analysis, which the book does not give;
  the integrated loss (9.S.1.4)–(9.S.1.8) of Problem 9.1, a change of variables in an improper
  integral.
* Chapter 10: Sections 10.3, 10.5, and 10.8, which are phenomenological or computational; the
  differential geometry behind ∂e_p/∂p + ∂e_q/∂q = −(∇·n)n, which enters (10.2.29) as a hypothesis;
  Sivashinsky's pulsating-instability criterion itself (only the value 4(1 + √3) is checked); the
  elliptic-integral form (10.S.2.3); the small-ỹ_f expansions (10.S.6.17)–(10.S.6.18) and the
  closed-form extinction Damköhler number of Problem 10.6.
* Chapter 11: the closure models (11.2.11), (11.2.21)–(11.2.24), (11.2.35), (11.2.42)–(11.2.45),
  (11.3.41)–(11.3.42), and (11.4.13)–(11.4.15) are postulates, so only their stated properties and
  consequences are proved; the averaged equations are proved for an abstract linear ensemble mean,
  not for a probability space of flow fields; the normalization of the sharp cutoff filter (11.2.31),
  an improper Dirichlet integral (its evenness and its value at the origin are formalized); the
  renormalization theories of Section 11.3.2.5; the normalization constant of the beta pdf in
  Problem 11.5 (the limit is proved for its logarithm, which fixes the Gaussian shape); the
  order-of-magnitude estimates of Problems 11.1(c)–(f) and 11.3 beyond the inequalities that are
  checked.
* Chapter 12: the boundary-layer equations as partial differential equations on a domain (the
  order-of-magnitude reduction is formalized as limits of the scaled equations, and the
  transformation pointwise through the chain rule for f(s, η)); the numerical Blasius solutions
  behind Figure 12.2.2 and the values of f(0) and f″(0); the local similarity behind (12.3.13),
  (12.3.14), and (12.3.32), an approximation that is formalized as the vanishing of the streamwise
  coefficient; the derivation of the transformed natural-convection equations (12.6.12) and
  (12.6.19) (the conditions on their powers of s and the nonsimilarity of the reaction term are
  formalized); Problem 12.2(a), the integral momentum relation (12.P.8), and 12.2(d); the inner
  structure equations of Problems 12.3 and 12.4, (12.S.43)–(12.S.45) and (12.S.82)–(12.S.84); the
  similarity equations (12.S.85)–(12.S.87) of Problem 12.5.
* Chapter 13: the internal-circulation problem (13.2.2)–(13.2.3) and the liquid-phase diffusion
  problem (13.3.2)–(13.3.5) as partial differential equations (their volume integrals, an exact
  polynomial solution, and the summed surface condition are formalized); the transient gas-phase
  analysis behind Section 13.2.4; the phenomenology of microexplosion and collision; the numerical
  solution of the ignition problem (13.2.28)–(13.2.30) and the fitted criterion (13.2.32) beyond its
  blow-up as β_v → 1; the numerical results of Figure 13.4.2; the spray equation (13.7.1) and the
  conservation equations (13.7.4)–(13.7.9) as partial differential equations (their exchange terms
  are checked for a spatially uniform spray of discrete size classes, in which number, mass,
  momentum, and energy are conserved); the moments of the generalized Rosin–Rammler distribution
  (13.7.3) for s ≠ 1 (the chi-square case s = 1 is formalized); the eigenvalue problem (13.9.28) for
  the burning flux; Problem 13.2(a)–(b) beyond the factor δ² on the unsteady terms; the inner fuel
  profile of Problem 13.1, which (13.2.6)–(13.2.8) do not need.
* Chapter 14: the linearization (14.1.23)–(14.1.26) itself, an approximation (the linearized
  equations enter the theorems as hypotheses); the impulsively started piston of Fig. 14.2.3, whose
  Laplace-transform solution the book does not give, and the monotonic variation of λ with k drawn
  in Fig. 14.2.2 (the bounds and both limits are formalized); the numerical ZND profiles of Figs.
  14.5.3–14.5.4, and the scalings (14.5.15)–(14.5.16) as approximations (they enter (14.6.1) as
  definitions); the position of the sonic point just below the maximum deflection on the shock
  polar (Fig. 14.6.6); the cellular structure of Sections 14.6.2–14.6.4 and the phenomenology of
  Section 14.9 beyond the statements in `Structure.lean`; the coefficient 5.31 of Taylor's exact
  solution, which needs the numerical value of Sedov's energy integral; the asymptotic steps of
  Section 14.8 as asymptotic statements (the exact identities behind them are formalized) and the
  C-curves of Figs. 14.8.1–14.8.2 beyond the turning point and the dual solutions; the uniqueness
  of the CJ pair in Problem 14.2 (its existence is formalized); and the large-activation-energy
  expansion (14.S.7.13)–(14.S.7.22) of Problem 14.7 beyond the runaway equation θ′ = Ae^θ − B.
