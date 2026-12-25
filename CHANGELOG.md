# Changelog

All notable changes to physics3-lean are in this file. The versions follow the milestones of the handbook.

## v0.0.16 (2026-12-25)

### Added

- The library `T1`, for the volume T1 Thermal Physics, with a tie for each of the 44 derivations of its text, in chapters 4 to 14. It imports only narrow modules of Mathlib.
- T1 chapter 4: `C_p - C_V = n R` for an ideal gas (`der:cal-cp-cv`), and the products that stay the same on an adiabat (`der:cal-adiabat`).
- T1 chapter 5: thermal resistances in series (`der:htr-series`), the contact temperature (`der:htr-contact`), Newton's law of cooling and its one solution (`der:htr-newton`), the linear form of the radiated flow with its relative error (`der:htr-linear`), the heat equation (`der:htr-heat-equation`), the wave of heat in the ground (`der:htr-ground`) and the arch that sinks in a slab (`der:htr-arch`).
- T1 chapter 6: the efficiency of the Carnot cycle (`der:eng-carnot`) and of the Otto cycle (`der:eng-otto`) of an ideal gas.
- T1 chapters 7 to 9: Kelvin's and Clausius's forms of the second law follow from each other (`der:sdl-equivalence`), the ratio of the heats as `φ(θ_c) / φ(θ_h)` (`der:sdl-ratio`), Clausius's inequality (`der:ent-clausius`) with the entropy as a function of the state (`der:ent-state-function`) and in a real change (`der:ent-increase`), the entropy of an ideal gas along any smooth path (`der:ent-ideal-gas`), the work lost for the entropy made (`der:ent-lost-work`), `K_hp = K_fr + 1` (`der:frg-plus-one`) and the first law for a steady flow (`der:frg-steady-flow`).
- T1 chapters 10 and 11: the Legendre transform (`der:fre-legendre`), the change of the Helmholtz energy (`der:fre-df`), the four Maxwell relations from the symmetry of the second derivative (`der:mxr-maxwell`), the reciprocal and the cyclic rules (`der:mxr-cyclic`), the energy equation (`der:mxr-energy`), `C_p - C_V = T V α² / κ` (`der:mxr-cp-cv`) and the tension of a chain (`der:mxr-chain`).
- T1 chapters 12 and 13: the Clapeyron equation (`der:phs-clapeyron`), the vapour pressure with a latent heat that falls in a line (`der:phs-cc-linear`), the flow to the lower chemical potential (`der:phs-flow`), the critical point of a gas of van der Waals (`der:rgs-critical`), the room that two hard balls take from each other (`der:rgs-pair`), the equal areas (`der:rgs-maxwell`) and the Joule-Thomson coefficient (`der:rgs-jt`).
- T1 chapter 14: the multiplicity of coins (`der:stt-binomial`) and of an Einstein solid (`der:stt-einstein`), the temperature from the count (`der:stt-temperature`) and that of an Einstein solid (`der:stt-solid`), the Boltzmann factor (`der:stt-factor`), the constant of the distribution of Maxwell and Boltzmann (`der:stt-maxwell-boltzmann`), its three speeds (`der:stt-three-speeds`), the speeds in a plane (`der:stt-lab-plane`), the drum with grooves (`der:stt-selector`) and the intensity behind it (`der:stt-beam`).

## v0.0.15 (2026-12-21)

### Added

- E1 chapter 7: the magnetic force `q (v × B)` does no work, since `q (v × B) · v = 0` (`der:mag-no-work`); in the field `B ẑ` the circle with `r = v / ω` solves the equations of motion (`der:mag-circle`); the force on the carriers of a piece of wire is `I (dℓ × B)` (`der:mag-wire-force`); the torque `I a b B sin θ` on a rectangular loop (`der:mag-loop-torque`); and the Hall voltage `I B / (n q h)` (`der:mag-hall-voltage`).
- E1 chapter 8: the field `μ₀ I (sin β₂ - sin β₁) / (4π x)` of a straight piece of wire (`der:bsv-finite-wire`), which tends to `μ₀ I / (2π r)` for a long wire (`der:bsv-long-wire`); the field `μ₀ I R² / (2 (R² + z²)^{3/2})` on the axis of a circular loop (`der:bsv-loop-axis`); and the force `μ₀ I₁ I₂ / (2π d)` per unit length between two parallel wires (`der:bsv-parallel-force`).

## v0.0.14 (2026-12-21)

### Added

- E1 chapter 5: two spheres at the same potential have charges in proportion to their radii (`der:cap-two-spheres`); the potential of a charge and its image is zero on the plane and far away (`der:cap-image`); the capacitances `ε₀ A / d` of parallel plates (`der:cap-plates`) and `2π ε₀ l / ln (b / a)` of a coaxial cable (`der:cap-coax`); capacitors in parallel (`der:cap-parallel`) and in series (`der:cap-series`); the energy `Q² / (2C) = C V² / 2 = Q V / 2` (`der:cap-energy`) and the same energy from the field of a coaxial cable (`der:cap-coax-energy`); the force `Q² / (2 ε₀ A)` between the plates (`der:cap-force`); the bound charge `P · n` per area (`der:cap-bound-charge`); and the field `E₀ / (1 + χ_e)` in a dielectric slab (`der:cap-slab-field`).

## v0.0.13 (2026-12-21)

### Added

- E1 chapter 3: the flux out of a small cube, divided by its volume, tends to `∂E_x/∂x + ∂E_y/∂y + ∂E_z/∂z` (`der:gau-div-cartesian`); Gauss's law for small surfaces gives `∇·E = ρ / ε₀` (`der:gau-differential`); the flux out of a thin spherical shell, divided by its volume, tends to `(1/r²) d(r² E_r)/dr`, and the inverse square field has zero divergence away from the origin (`der:gau-div-spherical`).
- E1 chapter 4: the work `k q Q (1/r_A - 1/r_B)` of the force of a point charge (`der:pot-path-independence`); the partial derivatives of `k q / r`, which give the field of a point charge (`der:pot-point-field`); the potentials `k Q / √(z² + R²)` on the axis of a ring (`der:pot-ring`) and `2π k σ (√(z² + R²) - z)` on the axis of a disc (`der:pot-disc`); the energy `(3/5) k Q² / R` of a uniformly charged ball (`der:pot-ball-energy`); and Poisson's equation from `E = -∇V` (`der:pot-poisson`).

## v0.0.12 (2026-12-21)

### Added

- E1 chapter 2: the field on the axis of a dipole, `2 k q z d / (z² - d²/4)²`, is `2 k p / z³` times a factor that tends to `1` (`der:efl-dipole-axis`), and the field on the bisector, `k p / r³`, is `k p / y³` times a factor that tends to `1` (`der:efl-dipole-bisector`); the field of a rod on its bisector, `k λ L / (x √(x² + L²/4))` (`der:efl-rod`); the field on the axis of a ring, `k Q z / r³`, where the parts across the axis add to zero (`der:efl-ring`); the field on the axis of a disc, `2π k σ (1 - z / √(z² + R²))` (`der:efl-disc`); the parabola `y = q E x² / (2 m v₀²)` and the angle `tan θ = q E l / (m v₀²)` of a charge in a uniform field (`der:efl-parabola`); and the torque `p E sin θ = |p × E|` on a dipole (`der:efl-dipole-torque`).
- E1 chapter 3: the flux `q / ε₀` of a point charge through a sphere (`der:gau-sphere-flux`), and the step from Gauss's law to the field for a charged shell (`der:gau-shell`), a long line (`der:gau-line`), a large plane (`der:gau-plane`) and the surface of a conductor (`der:gau-conductor-surface`).

## v0.0.11 (2026-12-21)

### Added

- M2 chapter 1: a body on a vertical spring, `m ÿ = -k y - m g`, moved by `m g / k`, obeys `m ẍ = -k x` (`der:sho-hanging`), and a uniform spring of mass `m_s` whose end moves at `v` has the kinetic energy `(m_s / 3) v² / 2` (`der:sho-spring-mass`).
- M2 chapter 6: the second difference `(f(x + a) - 2 f(x) + f(x - a)) / a²` tends to `f''(x)` (`der:weq-continuum`), and the solution `f(x - v t) + g(x + v t)` from the shape `y₀` and the velocity `u₀` at the start is d'Alembert's formula (`der:weq-initial`).
- M2 chapter 7: the energy of a string element, with `√(1 + ε) ≤ 1 + ε / 2` and an error at most `ε² / 8`, and equal kinetic and potential energy in a travelling wave (`der:trw-energy`); the power `-F_T y_x y_t` with its mean `μ v ω² A² / 2` for a harmonic wave (`der:trw-power`); the impedance `F_T / v = √(F_T μ) = μ v` (`der:trw-impedance`); the coefficients `R` and `T` at a join, with `1 + R = T` and `R² + (Z₂ / Z₁) T² = 1` (`der:trw-join`); and the quarter-wave layer with `Z₂ = √(Z₁ Z₃)`, whose reflections sum to zero (`der:trw-quarter`).

## v0.0.10 (2026-12-21)

### Added

- E1 chapter 10: the ties `der:far-rod-power` (the force `F = B² l² v / R` and the power `F v = B² l² v² / R = ℰ² / R = I² R` of the push on the rod), `der:far-generator` (the emf `N B A ω sin ωt`, its peak `N B A ω` and its RMS value `|N B A ω| / √2`) and `der:far-transformer` (`V_s / V_p = N_s / N_p`, `I_s / I_p = N_p / N_s`, and no emf from a constant flux), for the derivations that the handbook now marks as blocks.
- M2 chapter 3: the ties `der:rsn-mean-power` (the mean power `(F₀² / 2m) γ ω² / ((ω₀² - ω²)² + γ² ω²)`) and `der:rsn-half-power` (the half-power frequencies, with the difference `γ` and the product `ω₀²`).

## v0.0.9 (2026-12-21)

### Added

- E1 chapter 10: a rod that coasts on rails through a resistor has the one speed `v₀ e^{-t/τ}` with `τ = m R / (B² l²)`, coasts the distance `v₀ τ`, and gives the heat `m v₀² / 2` (`der:far-coast`); with the other sign of Faraday's law the energy would grow from nothing. The induced field of a long solenoid is `(r / 2) dB/dt` inside and `(R² / (2r)) dB/dt` outside (`der:far-solenoid-e`). With no tie (equation and example labels): the power `F v = ℰ² / R = I² R` of the push on the rod, the emf `N B A ω sin ωt` of a generator with its RMS value, the ideal transformer, the line loss `P² R / V²`, and the integral `∫ z² / (z² + a²)⁵ dz = 5π / (128 a⁷)` of the magnet in a pipe.
- E1 chapter 11: `|Z| ≥ R`, with equality exactly at `ω = 1 / √(L C)`, so the current amplitude is largest there (`der:lac-z-minimum`), and the mean of `cos² (ωt)` over one period is `1 / 2` (`der:lac-cos2-mean`).
- E1 chapter 12: Gauss's law and the Ampère-Maxwell law hold exactly when `∇·D = ρ_f` and `∇×H = J_f + ∂D/∂t` (`der:mxw-matter`), and `c = 1 / √(ε₀ μ₀)` has the relative uncertainty `√(u_ε² + u_μ²) / 2` (`der:mxw-c-uncertainty`).
- M2 chapter 3: the complex amplitude `x̃ = (F₀ / m) / (ω₀² - ω² + iγω)` gives the steady state of the driven damped oscillator (`der:rsn-complex-amplitude`). With no tie (equation labels): the mean power `(F₀² / 2m) γ ω² / ((ω₀² - ω²)² + γ² ω²)`, and the half-power frequencies with the difference `γ` and the product `ω₀²`.
- M2 chapter 4: the energy of two coupled blocks is the sum of the energies of the normal modes (`der:cpl-mode-energy`), the stiffness matrix has the eigenvalues `k` and `k + 2 k_c` with the shapes `(1, 1)` and `(1, -1)` (`der:cpl-eigen`), two modes with different frequencies are orthogonal with the weight of the mass matrix (`der:cpl-orthogonal`), and the sum of two cosines is a product, the beats (`der:cpl-beat-sum`).

## v0.0.8 (2026-12-21)

### Added

- The libraries `M2` and `E1`, with their roots in `defaultRoots` of `bookexport` and `checkaxioms`, in `scripts/ci.sh` and in `defaultTargets` (with `M1`).
- M2 chapter 1: the energy `m ẋ² / 2 + k x² / 2` of a motion with `m ẍ = -k x` is constant, one start gives one motion for `m > 0` and `k > 0`, and the means of `cos² (ω₀ t - φ)` and `sin² (ω₀ t - φ)` over one period are `1 / 2`.
- M2 chapter 2: `C e^{s t}` with `C ≠ 0` solves `ẍ + γ ẋ + ω₀² x = 0` exactly when `s² + γ s + ω₀² = 0`, `(C + D t) e^{-ω₀ t}` solves the equation at critical damping, and the energy of a damped motion has the rate `-b ẋ² ≤ 0`.
- M2 chapter 10: with `ω = v k` the phase and group velocities are `v` and a packet keeps its shape, the frequencies `f_n = n (v / 2L) √(1 + B n²)` of a stiff string and their ratio `f_n / (n f_1)`, the rule `v_g = a v_p` for `ω = c k^a` with `v_g = v_p / 2` for gravity waves, and the half-angle `sin θ_K = 1 / 3` of the Kelvin wake.
- E1 chapter 11: the current `I(t) = (ℰ / R) (1 - e^{-t/τ})` is the one solution of `L dI/dt + R I = ℰ` with `I(0) = 0`, the energy `L I² / 2` of a coil, and the charge `q₀ cos (ω₀ t)` with `ω₀ = 1 / √(L C)` of an LC circuit, with the constant energy `q₀² / (2C)`.
- M2 chapter 11: the modes `A sin (m π x / L_x) sin (n π y / L_y) cos (ω_mn t)` of a rectangular membrane, with `ω_mn = v π √((m / L_x)² + (n / L_y)²)`, solve `σ z_tt = S (z_xx + z_yy)` and are zero on the edges; the spherical wave `f(r - v t) / r` solves `ψ_tt = v² ∇²ψ` for `r > 0`; and the crests from a moving source reach a moving observer at `t_n = (D + n T (v - v_src)) / (v + v_obs)`, which gives `f' = f (v + v_obs) / (v - v_src)`.
- E1 chapter 11: the charge `Re[q̂ e^{iωt}]` with `(-ω² L + iωR + 1/C) q̂ = V₀` solves the driven RLC equation, its current phasor is `V₀ / Z` with `Z = R + i(ωL - 1/(ωC))` and `|Z| = √(R² + X²)`, and the mean power over one period is `(V₀ I₀ / 2) cos φ`.

## v0.0.7 (2026-12-20)

### Added

- M1 chapter 7: the elastic collision on a line, whose momentum and energy equations have exactly two solutions (the bodies miss, or `v₁f = ((m₁ - m₂) v₁ᵢ + 2 m₂ v₂ᵢ) / (m₁ + m₂)` and `v₂f = ((m₂ - m₁) v₂ᵢ + 2 m₁ v₁ᵢ) / (m₁ + m₂)`), the kinetic energy `K = ½ M v_cm² + ½ μ v_rel²` of two bodies, and the right angle `v₁f · v₂f = 0` after an elastic collision of equal masses with one body at rest.
- M1 chapter 12: the label `der:orbit-units` again for `orbit_dimensions`, now that the block is in the text. The theorem also gets the dimension `L³ M⁻¹ T⁻²` of `G` from `F = G m₁ m₂ / r²`, in the dimensions of Physlib.

## v0.0.6 (2026-12-20)

### Added

- M1 chapter 11: the label `der:gravitational-potential-energy` for the potential energy `U = -G M m / r`, which has the change `U(r_B) - U(r_A) = -∫ F ds`, goes to zero far away, and has `-dU/dr = -G M m / r²`.
- M1 chapter 8: the acceleration `a = g sin θ / (1 + I_cm / (M R²))` of a body that rolls without slipping down a slope, from the energy `M g h = ½ M v² + ½ I_cm (v / R)²`.
- M1 chapter 13: the equation of motion `m a' = F - m A` in a frame that accelerates without turning, the derivative `(dQ/dt)_S = (dQ/dt)_S' + Ω × Q` of a vector in a rotating frame, the acceleration `a = a' + 2 Ω × v' + Ω × (Ω × r) + dΩ/dt × r` and the second law in a rotating frame, and the tidal acceleration `(G M / d³) [3 (r · d̂) d̂ - r]` as the first-order term of the pull of a body at `d`.

## v0.0.5 (2026-12-20)

### Added

- M1 chapter 9: the angular momentum `L = r × m v` of a particle and the torque law `dL/dt = r × F`, and for a system of particles with central internal forces that obey the third law, `dL/dt` is the sum of the external torques, so an isolated system keeps its angular momentum.
- M1 chapter 11: the shell theorem from the integral over the rings of a thin uniform shell, with the field `G M / r²` outside and zero inside, and the potential energy `U = -G M m / r` of the inverse-square force, with no label yet.

### Changed

- M1 chapter 12: `orbit_dimensions` has no label now. The label `der:orbit-units` is not a label of the text, and phb gave the warning L002 for it.

## v0.0.4 (2026-12-18)

### Added

- M1 chapter 8: the moment of inertia `2/5 M R²` of a uniform solid ball from the integral over the ball in three dimensions, and the parallel-axis theorem for point masses, with the same theorem for the inertia tensor of a rigid body of Physlib about an axis.

## v0.0.3 (2026-12-18)

### Added

- M1 chapter 1: the equations of constant acceleration `v = v₀ + a t`, `x = x₀ + v₀ t + a t² / 2` and `v² = v₀² + 2 a (x - x₀)`, from the derivatives of the motion.
- M1 chapter 2: the derivative of a vector component by component, the tangent and normal parts of the acceleration, the projectile model, and the time of flight, the range and the greatest height of a projectile, with the largest range at `π / 4` and the same range for `θ` and `π / 2 - θ`.
- M1 chapter 3: the motion of a body in a real normed space, Newton's first and second laws, the first law from the second, and the straight-line motion under zero net force, which is the free particle of Physlib on a line.
- M1 chapter 5: momentum and impulse, the impulse-momentum theorem, the momentum of two bodies, the conservation of momentum for a system of particles with the third law, and the motion of the centre of mass.
- M1 chapter 6: kinetic energy and work, the work-energy theorem in rate and integral form, the potential energy of gravity near the ground and of a spring, mechanical energy, the energy balance `ΔK + ΔU = W_nc` and the conservation of mechanical energy, with the kinetic energy of the free particle of Physlib.

## v0.0.2 (2026-12-17)

### Added

- The label kinds `law`, `mod` and `der` of the handbook for the attribute `book`, next to the kinds of math3-lean.
- The library `M1` (M1 Mechanics) with chapter 4: the solution of the equation of motion of the harmonic oscillator, tied to the Physlib statement, and the dimension of its angular frequency.
- Each release has the `book.json` of its commit as an asset, from `lake exe bookexport` on a clean checkout of the tag, for `lean/book.json` of the handbook.
- M1 chapter 12, Kepler's laws for the Newtonian two-body problem in the plane of the orbit: the conservation of angular momentum, energy and the eccentricity vector, the effective potential, the second law, the first law (a conic with a focus at the centre), the eccentricity from the energy, the bound orbit and the escape speed, the third law (in full for circular orbits, and for an ellipse from the area `π a b`), the circular speed tied to the vis-viva speed of Physlib, and the dimensions of the formulas.

### Changed

- `checkimports` checks `Exercises` and `Solutions` once one of them has a library block or a folder, as `scripts/ci.sh` does, not once the first volume has a library.

## v0.0.1 (2026-12-17)

### Added

- The Lake package `Physics3` on Lean `v4.36.0`, Mathlib `v4.36.0` and Physlib `v4.36.0` (commit `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`), with the same toolchain and Mathlib commit as math3-lean.
- `Physics3Core` with the attribute `book`, which ties a declaration to a label of the handbook.
- The programs `bookexport` (writes `book.json`, with the pins of Lean, Mathlib and Physlib), `checkaxioms` and `checkimports`, copied from math3-lean.
- `volumes.json` with the 12 shelves and the 181 volumes of the roadmap of the handbook, and their prerequisites. `checkimports` checks the shelves, the graph and the libraries of the volumes, allows narrow imports of Physlib and QuantumInfo, and rejects `PhyslibAlpha` and a folder that is not a volume.
- `Physics3Test`: the tests of the attribute `book`, the golden fixture of `bookexport`, and the tie `prop:work-energy-dimension` to the dimensions of Physlib, with its golden file.
- `scripts/ci.sh`, which runs all checks in order.
- The workflow `.github/workflows/ci.yml`, which runs `scripts/ci.sh` on each push to `main` and each pull request, with read-only permissions, actions pinned by commit, one run per branch, the Mathlib cache and a cache of the Physlib build. Dependabot updates the actions each week.
