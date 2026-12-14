# PetersTC: a Lean 4 formalization of Peters, *Turbulent Combustion*

This is a Lean 4 + Mathlib formalization of the exact mathematical content of
N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000). Equation numbers in
the docstrings refer to the book. The development is independent and contains no text from
the book.

Most of the book is physical modelling: closure hypotheses, scaling arguments, asymptotic
analyses, and comparisons with experiments. Those parts don't have theorems to prove. What
is formalized here is everything that follows *exactly* from stated definitions and
assumptions: averaging identities, relations among scales and dimensionless groups, exact
solutions, coordinate transformations, and the algebra behind the model formulas. Modelling
assumptions are never axioms. They appear as explicit hypotheses of the theorems that use
them.

## Building

### On GitHub

This folder is one project in a repository that can hold several books. The repository's
shared workflow, `.github/workflows/build.yml` at the top of the repository, builds every
book folder on each push. For this folder, it installs the pinned toolchain, downloads the
prebuilt Mathlib cache, and runs `lake build`. It also fails the build if any `sorry`,
`admit`, or `axiom` appears in the sources. After the first successful run, the resolved
`lake-manifest.json` is attached to the run as the artifact
`lake-manifest-peters-turbulent-combustion`. Commit it to this folder to make later builds
reproducible.

### Locally

```sh
# install elan: https://github.com/leanprover/elan
cd peters-turbulent-combustion
lake exe cache get   # downloads Mathlib's compiled files (several GB)
lake build
```

### Versions

`lean-toolchain` pins Lean `v4.15.0`, and `lakefile.toml` pins Mathlib to the matching
tag `v4.15.0` (December 2024). If `lake exe cache get` cannot find prebuilt files for that
release, `lake build` compiles Mathlib from source, which takes hours. To move to a newer
release, change both pins to the same version and run `lake update`. Newer Mathlib
releases rename lemmas from time to time, so expect a few small fixes.

**Status:** the whole project builds with Lean `v4.15.0` and Mathlib `v4.15.0`, with no
`sorry`, no `axiom`, and no compiler warnings. The repository's CI rebuilds it on every push,
and `lake-manifest.json` pins every dependency to an exact commit.

## Layout

| File | Book sections | Contents |
|---|---|---|
| `PetersTC/Basic.lean` | — | helper lemmas, the `field_simp_ring` tactic macro |
| `PetersTC/Erf.lean` | 3.4 | the error function `erf`, `erfc`, `erfcInv`, and `erfInv`, built from the Gaussian integral |
| `PetersTC/Divergence.lean` | — | the divergence as the trace of the derivative; Mathlib-only, written to be upstreamed |
| `PetersTC/VectorCalculus.lean` | 1.7, 2.6, 2.11, 3.11 | product and chain rules for the divergence, curvature (2.64), heat-flux and diffusion-term expansions |
| `PetersTC/Ch1/Averaging.lean` | 1.2–1.3, 1.7, 3.7 | Reynolds and Favre averaging, averaged balance equations |
| `PetersTC/Ch1/Pdf.lean` | 1.2 | densities, distribution functions, moments, joint and Favre pdfs |
| `PetersTC/Ch1/Turbulence.lean` | 1.3–1.4 | stress tensors, structure function, eddy cascade |
| `PetersTC/Ch1/Scalars.lean` | 1.5–1.7 | diffusive and heat fluxes, temperature equation, Arrhenius expansion |
| `PetersTC/Ch1/Mixing.lean` | 1.10–1.11 | IEM and coalescence–dispersion mixing, integration by parts in `Z` |
| `PetersTC/Ch1/PdfTransport.lean` | 1.10–1.11 | the mixing term of the pdf equation; weak form ⇔ strong form (1.146)–(1.147) |
| `PetersTC/Ch1/Scales.lean` | 1.3–1.4, 1.8 | Kolmogorov and Taylor scales, scale ratios, scalar dissipation model |
| `PetersTC/Ch1/Chemistry.lean` | 1.5–1.6, 3.2 | mixture relations, source terms, heat release, element conservation, Arrhenius rates |
| `PetersTC/Ch2/Regimes.lean` | 2.3 | premixed scales, `Re = Da² Ka²`, regime diagram |
| `PetersTC/Ch2/LevelSet.lean` | 2.5–2.7, 2.11, 3.11 | G-equation kinematics, displacement speed, thin reaction zones, Kolmogorov scaling, diffusion-term splitting |
| `PetersTC/Ch2/Kinematics.lean` | 2.1–2.3, 2.10, 2.12 | mass balances across flames, Gibson and related scales, area ratio |
| `PetersTC/Ch2/GSolutions.lean` | 2.5, 2.9, 2.12–2.13 | exact G-equation solutions, flame brush thickness, two-scale chain rules |
| `PetersTC/Ch2/BML.lean` | 2.4 | Bray–Moss–Libby bimodal relations |
| `PetersTC/Ch2/BurningVelocity.lean` | 2.10–2.11, 4.6 | turbulent burning velocity formula and its limits, Table 2.1 |
| `PetersTC/Ch2/PresumedPdf.lean` | 2.15 | presumed Gaussian pdf |
| `PetersTC/Ch2/FlameSpeed.lean` | 2 (model) | the burning velocity as an eigenvalue: existence and uniqueness for a model flame |
| `PetersTC/Ch2/Sivashinsky.lean` | 2.15 | Sivashinsky's integral (2.213), (2.218) as a Fourier multiplier; dispersion relation of (2.217) |
| `PetersTC/Ch3/MixtureFraction.lean` | 3.2 | mixture fraction, stoichiometry, conserved scalars, Bilger's definition |
| `PetersTC/Ch3/BurkeSchumann.lean` | 3.3 | Burke–Schumann solution, uniqueness, temperature |
| `PetersTC/Ch3/Flamelet.lean` | 3.4–3.6, 3.11 | scalar dissipation rate, flamelet transformation, differential diffusion |
| `PetersTC/Ch3/Counterflow.lean` | 3.4 | exact solutions for the counterflow diffusion flame and the mixing layer |
| `PetersTC/Ch3/Turbulent.lean` | 3.6, 3.9, 3.12 | nonpremixed regimes, turbulent jet flame, conditional scalar dissipation |
| `PetersTC/Ch3/BetaPdf.lean` | 3.8 | presumed beta pdf parameters |
| `PetersTC/Ch4/LiftOff.lean` | 4.5–4.6 | averaged burning velocity, lift-off height scaling |

## What is formalized

### Chapter 1

| Equations | Statement | Lean |
|---|---|---|
| (1.1)–(1.4) | distribution function, interval probabilities, `dF/dU = P` | `Density.cdf`, `Density.cdf_sub_cdf`, `Density.cdf_mono`, `Density.hasDerivAt_cdf` |
| (1.7)–(1.11) | moments, `∫(u - ū)P du = 0`, variance identity | `Density.moment`, `Density.integral_sub_mean_mul`, `Density.variance_eq` |
| (1.14)–(1.17) | marginal and conditional densities, Bayes, independence gives zero covariance | `Density.marginal_prod`, `integral_conditional`, `conditional_mul_marginal`, `Density.covariance_prod` |
| (1.27)–(1.29) | Favre pdf: normalisation, first moment, conditional form | `JointDensity.integral_favrePdf`, `JointDensity.integral_mul_favrePdf`, `JointDensity.favrePdf_eq_conditional` |
| (1.12) | Reynolds fluctuations have zero mean | `Ensemble.avg_fluct` |
| (1.13) | variance identity | `Ensemble.variance_eq` |
| (1.15), (1.17) | correlation of fluctuations; uncorrelated variables | `Ensemble.avg_fluct_mul_fluct`, `Ensemble.avg_fluct_mul_fluct_eq_zero` |
| (1.19)–(1.22) | Favre mean and fluctuation, `\overline{ρu''} = 0`, `\overline{ρu} = ρ̄ũ` | `Ensemble.favre`, `Ensemble.avg_rho_ffluct`, `Ensemble.avg_rho_mul` |
| (1.23) | five-term Reynolds expansion of `\overline{ρuv}` | `Ensemble.avg_rho_mul_mul_reynolds` |
| (1.24)–(1.25) | Favre expansion of `\overline{ρuv}` | `Ensemble.avg_rho_mul_mul_favre` |
| (1.26) | constant-density form | `Ensemble.avg_mul_eq` |
| — | `ũ - ū = \overline{ρ'u'}/ρ̄`, `\overline{u''} = -\overline{ρ'u'}/ρ̄` | `Ensemble.favre_sub_avg`, `Ensemble.avg_ffluct` |
| (1.34) | Favre-averaged continuity | `Ensemble.favre_continuity` |
| (1.35) | Favre-averaged momentum with the Reynolds stress | `Ensemble.favre_momentum` |
| (1.32)–(1.33) | the viscous stress is traceless | `Stress.trace_strainRate`, `Stress.trace_viscousStress` |
| (1.36)–(1.37) | the eddy-viscosity closure is consistent with `k̃ = tr R/2` | `Stress.trace_boussinesq`, `Stress.boussinesq_trace_consistent` |
| (1.42)–(1.44) | structure function `2\overline{u'²}(1 - f)` | `Ensemble.structure_function` |
| (1.46) | `k = (3/2)\overline{u'²}` for isotropic turbulence | `Stress.tke_isotropic` |
| (1.47) | correlation coefficient in the inertial range | `Cascade.correlation_inertial` |
| (1.49)–(1.50) | `v' = (2k/3)^{1/2}`, `τ = k/ε = (3/2)ℓ/v'` | `rms_velocity`, `k_div_eps` |
| (1.51)–(1.52) | Kolmogorov scales exist | `Kolmogorov.nonempty` |
| (1.53)–(1.54) | Taylor scale `λ = √15 v' t_η` | `Kolmogorov.taylor_scale` |
| (1.56)–(1.57) | eddy sizes `ℓ/2ⁿ`; `vₙ³/ℓₙ = vₙ²/tₙ = ℓₙ²/tₙ³` | `Cascade.length`, `Cascade.length_succ`, `Cascade.rates` |
| (1.58) | `ε = v_η²/t_η = v_η³/η` | `Kolmogorov.eps_eq_vη_sq_div_tη`, `Kolmogorov.eps_eq_vη_cube_div_η` |
| (1.59)–(1.61) | `vₙ² = (εℓₙ)^{2/3} = ε^{2/3}k^{-2/3}` and its `k`-derivative | `Cascade.velocity_sq`, `Cascade.velocity_sq_wavenumber`, `Cascade.hasDerivAt_energy` |
| (1.63) | equal diffusivities: binary fluxes sum to zero | `Scalars.sum_flux_eq_zero` |
| (1.64)–(1.65) | Lewis number | `Scalars.lewis_eq` |
| — | `v_η η = ν`, `η = v_η t_η`, `η²/t_η = ν` | `Kolmogorov.vη_mul_η`, `Kolmogorov.η_eq_vη_mul_tη`, `Kolmogorov.η_sq_div_tη` |
| — | with `ε = v'³/ℓ` (1.55): `ℓ/η = Re^{3/4}`, `t_ℓ/t_η = Re^{1/2}`, `v'/v_η = Re^{1/4}` | `Kolmogorov.ell_div_η_pow`, `Kolmogorov.time_ratio_sq`, `Kolmogorov.velocity_ratio_pow` |
| (1.66)–(1.68), (1.74) | `dh = c_p dT + ∑ hᵢ dYᵢ` | `Mixture.hasDerivAt_enthalpy` |
| (1.72)–(1.73) | mole and mass fractions, mean molecular weight | `Mixture.sum_massFrac`, `Mixture.meanWeight_eq_inv` |
| (1.70), (1.75) | heat flux in terms of `∇h`; unit Lewis numbers | `Scalars.heatFlux_eq`, `Scalars.heatFlux_unity_lewis` |
| (1.76)–(1.78) | temperature equation and its simplified form | `Scalars.temperature_equation`, `Scalars.temperature_equation_reduced` |
| (1.84)–(1.85) | species sources sum to zero | `Mixture.sum_source` |
| (1.76) | temperature equation for fields, with the heat-flux divergence expanded | `VectorCalculus.divergence_heatFlux`, `VectorCalculus.temperature_equation_fields` |
| (1.86)–(1.88) | heat release rate | `Mixture.heat_release`, `Mixture.omegaT_eq` |
| Section 1.6 | Arrhenius rate is positive and increasing | `Mixture.arrhenius_pos`, `Mixture.arrhenius_mono` |
| (1.103) | Favre-averaged scalar equation, conservative and convective forms | `Ensemble.favre_scalar`, `Ensemble.favre_scalar_convective` |
| (1.104)–(1.106) | Arrhenius heat release about the mean temperature (exact form and derivative) | `Scalars.arrheniusSource_shift`, `Scalars.hasDerivAt_activation` |
| (1.112)–(1.114) | scalar dissipation model | `scalar_dissipation_model` |
| (1.133) | IEM keeps the mean; variance obeys `dσ²/dt = -(2/τ)σ²` and decays exponentially | `Mixing.iem_mean`, `Mixing.iem_variance`, `Mixing.iem_variance_exp` |
| (1.134) | pair mixing keeps the mean and lowers `∑ψ²` by `(ψ_p - ψ_q)²/2` | `Mixing.curlMix_sum`, `Mixing.curlMix_sum_sq` |
| (1.149) | double integration by parts in `Z` | `integral_mul_deriv_deriv` |
| (1.146)–(1.147) | pdf transport equation: the mixing term pointwise, then weak form ⇔ strong form via the fundamental lemma | `PdfTransport.mixing_term_chi`, `PdfTransport.strong_form_of_weak`, `PdfTransport.weak_form_of_strong` |

### Chapter 2

| Equations | Statement | Lean |
|---|---|---|
| (2.7)–(2.9) | normal velocity jump from mass conservation | `Kinematics.normal_velocity_burnt` |
| (2.14)–(2.22) | spherical flame: `γ ṙ_f = v_u`, `(1 - γ)ṙ_f = s_{L,u}`, `s_{L,b} = s_{L,u}/(1 - γ)` | `Kinematics.expansion`, `Kinematics.spherical_flame` |
| (2.23)–(2.25) | flame scales, `Re`, `Da` | `PremixedScales.ℓF`, `tF`, `Re`, `Da`, `sL_mul_ℓF`, `tF_eq` |
| (2.26) | `Ka = t_F/t_η = ℓ_F²/η² = v_η²/s_L²` | `PremixedScales.Ka_eq_ℓF_sq`, `Ka_eq_vη_sq` |
| (2.27) | `Re = Da² Ka²` | `PremixedScales.Re_eq` |
| (2.28) | `Ka_δ = δ² Ka` | `PremixedScales.Kaδ_eq` |
| (2.29) | `v'/s_L = Re(ℓ/ℓ_F)⁻¹ = Ka^{2/3}(ℓ/ℓ_F)^{1/3}` | `PremixedScales.u_div_sL_eq_Re`, `u_div_sL_cube` |
| Figure 2.8 | regime boundaries and classification | `Ka_eq_one_iff`, `Kaδ_eq_one_iff`, `Kaδ_lt_one_iff`, `regime`, `regime_thin_iff`, `regime_corrugated_iff` |
| (2.30)–(2.32) | Gibson scale `s_L³/ε`, `ℓ_G/ℓ = (s_L/v')³`, and `η ≤ ℓ_G ≤ ℓ` | `Gibson.length_eq`, `Gibson.ratio`, `Gibson.bounds` |
| (2.33) | Obukhov–Corrsin scale; equals `η` when `D = ν` | `Gibson.obukhov_corrsin_iff`, `Gibson.obukhov_corrsin_eq_kolmogorov` |
| (2.35) | mixing length `(ε t_q³)^{1/2}` | `Gibson.mixing_length_eq` |
| (2.39)–(2.44) | BML density and progress-variable relations | `BML.density_ratio`, `ρbar_div_ρu`, `ctilde_eq'`, `cbar_eq`, `ρbar_div_ρu'` |
| (2.46)–(2.47) | Favre velocity and counter-gradient flux | `BML.utilde_eq`, `BML.flux_eq` |
| — | bimodal Favre variance `c̃(1 - c̃)` | `BML.favre_variance` |
| (2.54) | unit normal | `LevelSet.normal`, `norm_normal`, `inner_normal` |
| (2.55)–(2.57) | kinematics ⟺ G-equation | `LevelSet.gEquation_iff` |
| (2.58)–(2.60) | normal displacement | `LevelSet.neg_inner_normal` |
| Section 2.5 | invariance under `G ↦ f(G)`, `f' > 0` | `LevelSet.gEquation_comp_monotone`, `normal_smul_pos` |
| (2.69)–(2.73) | slot-burner G-field solves the steady G-equation | `SlotBurner.G`, `SlotBurner.hasDerivAt_x`, `SlotBurner.hasDerivAt_y_pos`, `SlotBurner.hasDerivAt_y_neg`, `SlotBurner.gEquation_slope` |
| (2.74)–(2.77) | flame surface, tip, `tan α`, `sin α = s_L/u` | `SlotBurner.G_eq_G₀_iff`, `SlotBurner.tip_ratio`, `SlotBurner.sin_angle` |
| (2.78) | curvature of the flame contour | `SlotBurner.hasDerivAt_unit_slope` |
| (2.80)–(2.82) | the `|∇G| = 1` field has the same flame surface | `SlotBurner.G₂`, `SlotBurner.unitGradient_x`, `SlotBurner.unitGradient_norm`, `SlotBurner.G₂_eq_G₀_iff` |
| (2.86)–(2.87) | normal velocity jump `γ/(1 - γ) s_{L,u}` | `Kinematics.velocity_jump` |
| (2.92)–(2.93) | spherical flame with Markstein length: implicit solution | `spherical_markstein` |
| (2.94)–(2.101) | strained flames in an oscillating counterflow | `Strained.sigma`, `Strained.disp`, `Strained.hasDerivAt_sigma`, `Strained.hasDerivAt_disp`, `Strained.gEquation`, `Strained.G_eq_G₀_iff` |
| (2.102)–(2.104) | front equation `dD/dt + aD = s_L`; constant strain | `Strained.hasDerivAt_front`, `Strained.constant_front` |
| (2.105)–(2.108) | displacement speed | `LevelSet.displacement_speed` |
| (2.111)–(2.116) | thin reaction zones G-equation | `LevelSet.thin_reaction_zones_gEquation` |
| (2.117)–(2.118) | Kolmogorov scaling of the G-equation | `LevelSet.kolmogorov_scaling` |
| (2.129)–(2.132) | variance of `G` equals variance of the flame position | `Ensemble.flame_position_variance` |
| (2.154)–(2.156) | flame brush thickness: ODE, initial value, long-time limit | `Brush.thicknessSq`, `Brush.hasDerivAt_thicknessSq`, `Brush.thicknessSq_zero`, `Brush.tendsto_thicknessSq`, `Brush.sqrt_thicknessSq_zero_init` |
| (2.157)–(2.158) | `s_T/s_L = A_T/A` | `Kinematics.velocity_ratio_eq_area_ratio` |
| (2.177)–(2.180) | `σ = 1/|cos β|` | `LevelSet.sigma_eq_inv_abs_cos` |
| (2.188)–(2.189) | `b₁b₂c₂ = a₄c₁` | `BurningVelocity.b1b2c2` |
| (2.191) | thin reaction zones limit | `BurningVelocity.tendsto_root_small_L` |
| (2.64) | curvature of the level sets, `κ = ∇·n = -(∇²G - n·∇(n·∇G))/|∇G|` | `VectorCalculus.divergence_normalField` |
| (2.111) | `∇·(ρD∇G)` split into curvature and normal terms (also (3.141)) | `VectorCalculus.divergence_diffusion` |
| (2.193)–(2.195) | burning velocity is the unique positive root | `BurningVelocity.root_spec`, `root_pos`, `root_unique` |
| (2.196) | `v'`-normalized form depends on `Da` only | `BurningVelocity.root_mul_ratio` |
| Table 2.1 | constant relations and numerical consistency | `BurningVelocity.a3_eq`, `table_2_1` |
| (2.207) | midpoint burning velocity `s_{L,b}(1 - γ/2)` | `Kinematics.midpoint_velocity` |
| (2.213), (2.218) | Sivashinsky's integral is the Fourier multiplier by `|k|`, in one and two dimensions | `Sivashinsky.sivashinskyIntegral`, `Sivashinsky.fourier_sivashinskyIntegral`, `Sivashinsky.norm_symbol_eq_abs` |
| (2.216) | `|∇G| ≈ 1 + |∇F|²/2` with error at most `|∇F|⁴/8` | `sqrt_one_add_le`, `le_sqrt_one_add` |
| (2.217) | dispersion relation `ω = s_L(γ|k|/2 - ℒk²)`: unstable band, fastest mode, ill-posedness for `ℒ < 0`, modal evolution | `Sivashinsky.fourier_deriv_deriv`, `Sivashinsky.growthRate_pos_iff`, `Sivashinsky.growthRate_le`, `Sivashinsky.growthRate_max`, `Sivashinsky.not_bddAbove_growthRate`, `Sivashinsky.fourier_mode_evolution` |
| Chapter 2 (model) | the burning velocity as an eigenvalue: a front exists iff `c = (1 - θ)√(A/θ)` | `FlameSpeed.speed_eigenvalue`, `FlameSpeed.front_isSolution`, `FlameSpeed.front_unique` |
| (2.272)–(2.273) | chain rules for the short variables `ζ`, `τ` (also (3.128)) | `hasDerivAt_twoScale`, `hasFDerivAt_twoScale` |
| (2.293) | presumed Gaussian pdf, normalized | `PresumedPdf.gaussian_eq`, `integral_gaussian` |

### Chapter 3

| Equations | Statement | Lean |
|---|---|---|
| (3.2)–(3.3) | `Z` invariant under stoichiometric reaction | `TwoFeed.Z_reaction_invariant` |
| (3.7)–(3.9) | unburnt mixture has mixture fraction `Z` | `TwoFeed.Z_unburnt` |
| (3.10)–(3.11) | stoichiometric mixture fraction | `TwoFeed.Z_stoich`, `Zst_eq`, `Zst_pos`, `Zst_lt_one` |
| (3.12)–(3.13) | equivalence ratio | `TwoFeed.equivalence_ratio` |
| (3.15)–(3.17) | element mass fractions have no source | `Mixture.elementSource_eq_zero` |
| (3.18)–(3.23) | affine combinations of conserved scalars are conserved; `Z` is conserved | `TransportOp.affine_conserved`, `TransportOp.mixtureFraction_conserved` |
| (3.19)–(3.22) | Bilger's definition reduces to (3.9) | `Bilger.normalized_eq_Z` |
| (3.24) | Burke–Schumann profiles: nonnegative, disjoint, consistent, unique | `TwoFeed.YF_BS_nonneg`, `YO_BS_nonneg`, `YF_BS_mul_YO_BS`, `Z_BS`, `BS_unique` |
| (3.25)–(3.27) | Burke–Schumann temperature, continuity, peak at `Z_st` | `TwoFeed.T_BS_lean`, `T_BS_rich`, `T_BS_continuous_at_Zst`, `T_BS_excess_le` |
| (3.29) | scalar dissipation rate | `Flamelet.chi` |
| (3.36)–(3.38), (3.48)–(3.51) | exact 1-D flamelet transformation | `Flamelet.flamelet_equation`, `flamelet_equation_unity_Le`, `hasDerivAt_comp_Z`, `hasDerivAt_flux` |
| (3.31)–(3.40) | counterflow potential flow, Chapman fuel-side strain | `Flamelet.counterflow_momentum`, `Flamelet.counterflow_continuity`, `Flamelet.fuel_side_strain` |
| (3.41)–(3.43) | general solution `Z = c₁ I(y) + c₂` and its constants | `Flamelet.counterflow_general_solution`, `Flamelet.counterflow_constants`, `Flamelet.counterflow_bc_general` |
| (3.44)–(3.47) | error-function counterflow solution and `χ(Z) = (a(j+1)/π) exp(-2[erfc⁻¹(2Z)]²)` | `Flamelet.counterflow_solution`, `Flamelet.counterflow_bc`, `Flamelet.counterflow_chi` |
| (3.48)–(3.56) | mixing layer solution, initial and boundary conditions, `χ(Z, t)` | `Flamelet.mixing_layer_solution`, `Flamelet.mixing_layer_bc`, `Flamelet.mixing_layer_initial`, `Flamelet.mixing_layer_chi` |
| (3.46), (3.55) | similarity profile `erfc(η/√2)/2` and its ODE | `Flamelet.Zsim`, `Flamelet.hasDerivAt_Zsim`, `Flamelet.Zsim_ode`, `Flamelet.tendsto_Zsim_atTop`, `Flamelet.tendsto_Zsim_atBot` |
| — | `erf`, `erfc`, `erfcInv`: derivative, oddness, monotonicity, limits, inverse | `erf`, `erfc`, `erfcInv`, `hasDerivAt_erf`, `erf_neg`, `erf_strictMono`, `tendsto_erf_atTop`, `erfc_erfcInv`, `erfcInv_erfc` |
| — | `erfInv`: two-sided inverse on `(-1, 1)`, oddness, strict monotonicity, continuity, derivative `(√π/2) e^{erfInv(y)²}` | `erfInv`, `erf_erfInv`, `erfInv_erf`, `erfInv_neg`, `erfInv_strictMonoOn`, `continuousAt_erfInv`, `hasDerivAt_erfInv` |
| — | Gaussian tail probability `∫_c^∞ P = erfc((c - μ)/√(2v))/2` | `integral_Ioi_gaussianPDFReal` |
| (3.59)–(3.61) | `(ΔZ)_F = (χ_st/(2a))^{1/2}` | `Flamelet.deltaZ_F` |
| (3.63)–(3.65) | reaction-zone thickness ratio | `NonpremixedRegimes.reaction_zone_ratio` |
| (3.71)–(3.73) | flamelet criterion ⟺ `8ε_q⁴ Ka < 1` | `NonpremixedRegimes.flamelet_criterion` |
| (3.74) | Favre-averaged mixture fraction equation | `Ensemble.favre_mixtureFraction` |
| (3.81)–(3.82) | affine enthalpy coupling holds for Favre means | `Ensemble.favre_affine` |
| (3.84)–(3.86) | beta pdf parameters reproduce mean and variance | `BetaPdf.mean_eq`, `variance_eq`, `γ_nonneg_iff` |
| (3.88) | `\widetilde{ρ⁻¹} = 1/ρ̄` | `Ensemble.favre_inv_rho` |
| (3.98)–(3.101) | round-jet similarity solution and axial velocity | `Jet.F`, `Jet.ω`, `Jet.hasDerivAt_F`, `Jet.hasDerivAt_Fq`, `Jet.momentum`, `Jet.hasDerivAt_ω`, `Jet.mixture`, `Jet.axial_velocity` |
| (3.104)–(3.110) | flame length, density factor, virtual origin, density ratio | `Jet.flame_length`, `Jet.density_factor`, `Jet.flame_length_coefficient`, `Jet.virtual_origin`, `Jet.density_ratio` |
| (3.139)–(3.140) | differential diffusion term in mixture-fraction space (1-D) | `Flamelet.diffusion_in_Z`, `dZ_const_rho2D`, `flamelet_equation_3_140` |
| (3.141) | diffusion term split into curvature and normal diffusion | `LevelSet.inner_normal_smul_normal`, `LevelSet.diffusion_decomposition`, `VectorCalculus.divergence_diffusion` |
| (3.155)–(3.157) | conditional scalar dissipation: mean and value at `Z_st` | `ConditionalDissipation.mean_eq`, `ConditionalDissipation.stoich_eq` |

### Chapter 4

| Equations | Statement | Lean |
|---|---|---|
| (4.6)–(4.8), (4.20) | averaged burning velocity `∫ s_L P̃ + b₁v'` | `LiftOff.premixed_burning_velocity` |
| (4.18), (4.22)–(4.24) | no balance in the large-`Da` limit unless `b₁b₅ = 1` | `LiftOff.no_balance_largeDa` |
| (4.19) | limits of `f(Da)` for `Da → ∞` and `Da → 0` | `BurningVelocity.tendsto_largeDa`, `BurningVelocity.tendsto_smallDa` |
| (4.25)–(4.29) | constant `Da(Z_st)` and `H ∝ u₀ Z_st D/s_L²` | `LiftOff.liftoff_height` |

## Errata found while formalizing

- **Eq. (3.40), second relation.** The fuel-side velocity is printed as `U₋∞ = aρ∞/ρ₋∞`. The
  momentum equation (3.32) with (3.35) gives `ρ₋∞U₋∞² = ρ∞a²`, so `U₋∞ = (ρ∞/ρ₋∞)^{1/2} a`.
  The square root also matches the first relation of (3.40), `v₋∞ = -(ρ∞/ρ₋∞)^{1/2} a y`.
  `Flamelet.fuel_side_strain` proves the square-root form.

## How derivatives are handled

PDE statements are formalized pointwise. A theorem receives the values of the relevant
derivatives at a point (for example `∂Z/∂t`, `∂Z/∂y`, and the diffusion term
`∂(ρD ∂Z/∂y)/∂y`) together with the identities that link them, and proves the
transformed equation. Where the linking identity is a plain chain or product rule, it is
also proved from Mathlib's `HasDerivAt` (`Mixture.hasDerivAt_enthalpy`,
`Flamelet.hasDerivAt_comp_Z`, `Flamelet.hasDerivAt_flux`, `hasDerivAt_twoScale`). Averaged
balance equations use an abstract derivative operator that commutes with averaging, which
is the property the book uses; the convective forms also assume the product rule. Exact
solutions (the slot burner, strained flames, the counterflow flame, the mixing layer, the
round jet, the flame brush) are verified with genuine derivatives.

## What is not formalized, and why

- **Closures and empirical models** (k–ε, eddy break-up, eddy dissipation, conditional
  moment closure, the Σ-equation, the model equations for `G̃`, `\widetilde{G''²}`, and
  `σ̄_t`): these are modelling choices, not consequences of definitions. The algebra the
  book derives from them is formalized, for example (2.188)–(2.196).
- **Experimental and numerical data** (figures, measured constants), apart from the
  numerical consistency of Table 2.1.
- **Existence and uniqueness for the governing PDEs** (Navier–Stokes, reacting flows):
  global existence of smooth solutions of the three-dimensional Navier–Stokes equations is an
  open problem, and Mathlib has no Sobolev-space theory of PDEs. As a rigorous stand-in for the
  statement that the laminar burning velocity is an eigenvalue, `FlameSpeed.speed_eigenvalue`
  proves, for a model flame with ignition-temperature kinetics, that a front exists if and only
  if `c = (1 - θ)√(A/θ)`.
- **Asymptotic analyses** (activation-energy asymptotics, Liñán's diffusion-flame regimes,
  the three-dimensional asymptotic derivation of the flamelet equations): the exact
  one-dimensional counterpart of the flamelet transformation is formalized instead.
- **Dimensional scalings** (`∼`), for example (2.160)–(2.175) and (3.164)–(3.169), and
  approximate relations such as (3.70) and (4.21).
- **The averaging step of the pdf equation**: going from the pointwise identity
  `PdfTransport.mixing_term_chi` to the weak form means writing averages through the pdf and the
  conditional means. That step is a definition, so `PdfTransport.strong_form_of_weak` takes the
  weak form as a hypothesis. The rest, from the weak form to the strong form (1.146)–(1.147),
  is proved.
- **Well-posedness of the Sivashinsky equation**: the Fourier symbol of Sivashinsky's integral,
  the dispersion relation, and the ill-posedness for negative Markstein length are proved
  (`Sivashinsky.not_bddAbove_growthRate`). Existence for the nonlinear equation is not.

## Contributing to Mathlib

- **Error function.** Mathlib has no `erf` yet. An open pull request, mathlib4 #34053, adds one;
  `PetersTC/Erf.lean` could supply further lemmas (`erfc`, `erfcInv`, `erfInv`, the derivative
  of the inverse) once that lands.
- **Divergence.** Mathlib has `gradient` and a divergence theorem on boxes, but no divergence
  operator. Physlib (formerly PhysLean) defines `divergence 𝕜 f x` as the trace of
  `fderiv 𝕜 f x`. `PetersTC/Divergence.lean` uses the same definition and signature and depends
  only on Mathlib. Besides linearity and the product rule, it proves the coordinate formulas
  `divergence_eq_sum_basis`, `divergence_eq_sum_inner`, and `divergence_pi`. The last matches the
  integrand of Mathlib's box divergence theorem. An upstreaming effort should be coordinated
  with the Physlib authors rather than run in parallel. Before a pull request, drop the
  `PetersTC` namespace, trim `import Mathlib` to the needed imports (`#min_imports` helps), and
  port to current Mathlib. Mathlib's policy on AI-assisted contributions also applies.
