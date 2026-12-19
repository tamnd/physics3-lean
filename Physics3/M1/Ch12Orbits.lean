/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Physlib.ClassicalMechanics.OrbitalMechanics.VisViva
import Physlib.Units.LTMCTDimensionBase
import Physics3.Core

/-!
# M1 Chapter 12: Orbits

This module states and proves the Lean boxes of Chapter 12 of the volume M1: Kepler's laws for
the Newtonian two-body problem.

* The model. Two bodies attract each other with the force of Newton's law of gravitation. The
  relative position of the two bodies then has the acceleration `-μ r / |r|³`, with
  `μ = G (m₁ + m₂)`.
  The motion of the relative position stays in the plane through the centre that is normal to the
  angular momentum, so the model takes that plane as the `x`, `y` plane. `KeplerMotion` holds the
  position `(x, y)`, the velocity `(vx, vy)` and the equations of motion as derivatives.
* Conservation laws. The angular momentum per unit mass `h = x vy - y vx`, the energy per unit mass
  `E = v² / 2 - μ / r` and the eccentricity vector `(ex, ey)` (the Laplace-Runge-Lenz vector divided
  by `μ`) do not change with time.
* Kepler's second law: the radius sweeps equal areas in equal times.
* Kepler's first law: the orbit is a conic with a focus at the centre,
  `r (1 + e cos (θ - ϖ)) = h² / μ`.
* The energy fixes the eccentricity, `e² = 1 + 2 E h² / μ²`, so `E < 0` gives a bound orbit and
  `E ≥ 0` is the condition for the escape speed. The energy is also the sum of the radial kinetic
  energy and the effective potential `h² / (2 r²) - μ / r`.
* Kepler's third law: for a circular orbit, `ω² R³ = μ` and `T² = 4 π² R³ / μ`, proved from the
  equations of motion. For an ellipse, `T² = 4 π² a³ / μ` follows from the second law and the area
  `π a b` of the ellipse; the area of the ellipse is an assumption of that statement.
* The circular speed agrees with the vis-viva speed of Physlib.
* The units of the orbit formulas, in the dimensions of Physlib: `G` has the dimension
  `L³ M⁻¹ T⁻²` from `F = G m₁ m₂ / r²`, so `a³ / (G M)` is the square of a time and `G M / r` is
  the square of a speed.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open Real

/-! ### The model -/

/-- **Model (the Kepler problem).** A body moves in a plane about a fixed centre at the origin,
with the acceleration $-\mu \mathbf{r}/r^3$ of Newton's law of gravitation, where $\mu > 0$ is the
gravitational parameter. The position is $(x, y)$ and the velocity is $(v_x, v_y)$. The body never
reaches the centre.

For two bodies, $(x, y)$ is the relative position and $\mu = G (m_1 + m_2)$. -/
@[book "mod:kepler-problem"]
structure KeplerMotion where
  /-- The gravitational parameter, `G` times the total mass. -/
  μ : ℝ
  μ_pos : 0 < μ
  /-- The position, as a function of time. -/
  x : ℝ → ℝ
  y : ℝ → ℝ
  /-- The velocity, as a function of time. -/
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  /-- The body is never at the centre. -/
  ne_zero : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0
  hasDerivAt_x : ∀ t, HasDerivAt x (vx t) t
  hasDerivAt_y : ∀ t, HasDerivAt y (vy t) t
  /-- Newton's second law with the force of gravitation, `x'' = -μ x / r³`. -/
  hasDerivAt_vx : ∀ t, HasDerivAt vx (-μ * x t / √(x t ^ 2 + y t ^ 2) ^ 3) t
  /-- Newton's second law with the force of gravitation, `y'' = -μ y / r³`. -/
  hasDerivAt_vy : ∀ t, HasDerivAt vy (-μ * y t / √(x t ^ 2 + y t ^ 2) ^ 3) t

namespace KeplerMotion

variable (K : KeplerMotion)

/-- The distance from the centre, `r = √(x² + y²)`. -/
noncomputable def r (t : ℝ) : ℝ := √(K.x t ^ 2 + K.y t ^ 2)

/-- The angular momentum per unit mass, `h = x vy - y vx`. -/
def h (t : ℝ) : ℝ := K.x t * K.vy t - K.y t * K.vx t

/-- The energy per unit mass, `E = (vx² + vy²) / 2 - μ / r`. -/
noncomputable def energy (t : ℝ) : ℝ := (K.vx t ^ 2 + K.vy t ^ 2) / 2 - K.μ / K.r t

/-- The first component of the eccentricity vector `(v × L) / μ - r / |r|`. -/
noncomputable def ex (t : ℝ) : ℝ := K.vy t * K.h t / K.μ - K.x t / K.r t

/-- The second component of the eccentricity vector `(v × L) / μ - r / |r|`. -/
noncomputable def ey (t : ℝ) : ℝ := -(K.vx t * K.h t) / K.μ - K.y t / K.r t

theorem sqrt_eq_r (t : ℝ) : √(K.x t ^ 2 + K.y t ^ 2) = K.r t := rfl

theorem r_pos (t : ℝ) : 0 < K.r t :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (K.ne_zero t).symm)

theorem r_sq (t : ℝ) : K.r t ^ 2 = K.x t ^ 2 + K.y t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The rate of change of the distance, `r' = (x vx + y vy) / r`. -/
theorem hasDerivAt_r (t : ℝ) :
    HasDerivAt K.r ((K.x t * K.vx t + K.y t * K.vy t) / K.r t) t := by
  have h := (((K.hasDerivAt_x t).pow 2).add ((K.hasDerivAt_y t).pow 2)).sqrt (K.ne_zero t)
  refine h.congr_deriv ?_
  rw [show (K.x ^ 2 + K.y ^ 2) t = K.x t ^ 2 + K.y t ^ 2 from rfl, K.sqrt_eq_r]
  have := (K.r_pos t).ne'
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp

/-! ### Conservation laws -/

theorem hasDerivAt_h (t : ℝ) : HasDerivAt K.h 0 t := by
  have h := ((K.hasDerivAt_x t).mul (K.hasDerivAt_vy t)).sub
    ((K.hasDerivAt_y t).mul (K.hasDerivAt_vx t))
  refine h.congr_deriv ?_
  ring

/-- **Derivation (conservation of angular momentum).** For a central force the angular momentum
per unit mass $h = x v_y - y v_x$ does not change with time. -/
@[book "der:angular-momentum-conservation"]
theorem h_eq (t : ℝ) : K.h t = K.h 0 :=
  is_const_of_deriv_eq_zero (fun s => (K.hasDerivAt_h s).differentiableAt)
    (fun s => (K.hasDerivAt_h s).deriv) t 0

theorem hasDerivAt_energy (t : ℝ) : HasDerivAt K.energy 0 t := by
  have hr := (K.r_pos t).ne'
  have h := ((((K.hasDerivAt_vx t).pow 2).add ((K.hasDerivAt_vy t).pow 2)).div_const 2).sub
    ((hasDerivAt_const t K.μ).div (K.hasDerivAt_r t) hr)
  rw [K.sqrt_eq_r] at h
  refine h.congr_deriv ?_
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- **Derivation (conservation of energy in an orbit).** The energy per unit mass
$E = v^2/2 - \mu/r$ does not change with time. -/
@[book "der:orbit-energy-conservation"]
theorem energy_eq (t : ℝ) : K.energy t = K.energy 0 :=
  is_const_of_deriv_eq_zero (fun s => (K.hasDerivAt_energy s).differentiableAt)
    (fun s => (K.hasDerivAt_energy s).deriv) t 0

theorem hasDerivAt_ex (t : ℝ) : HasDerivAt K.ex 0 t := by
  have hr := (K.r_pos t).ne'
  have h := ((((K.hasDerivAt_vy t).mul (K.hasDerivAt_h t)).div_const K.μ).sub
    ((K.hasDerivAt_x t).div (K.hasDerivAt_r t) hr))
  rw [K.sqrt_eq_r] at h
  refine h.congr_deriv ?_
  have hs := K.r_sq t
  have hμ := K.μ_pos.ne'
  rw [KeplerMotion.h]
  field_simp
  linear_combination (-(K.μ * K.vx t)) * hs

theorem hasDerivAt_ey (t : ℝ) : HasDerivAt K.ey 0 t := by
  have hr := (K.r_pos t).ne'
  have h := (((((K.hasDerivAt_vx t).mul (K.hasDerivAt_h t)).neg).div_const K.μ).sub
    ((K.hasDerivAt_y t).div (K.hasDerivAt_r t) hr))
  rw [K.sqrt_eq_r] at h
  refine h.congr_deriv ?_
  have hs := K.r_sq t
  have hμ := K.μ_pos.ne'
  rw [KeplerMotion.h]
  field_simp
  linear_combination (-(K.μ * K.vy t)) * hs

/-- **Derivation (the eccentricity vector).** The eccentricity vector
$\mathbf{e} = (\mathbf{v} \times \mathbf{L})/\mu - \mathbf{r}/r$, the Laplace-Runge-Lenz vector
divided by $\mu$, does not change with time. -/
@[book "der:eccentricity-vector"]
theorem eccentricityVector_eq (t : ℝ) : K.ex t = K.ex 0 ∧ K.ey t = K.ey 0 :=
  ⟨is_const_of_deriv_eq_zero (fun s => (K.hasDerivAt_ex s).differentiableAt)
    (fun s => (K.hasDerivAt_ex s).deriv) t 0,
   is_const_of_deriv_eq_zero (fun s => (K.hasDerivAt_ey s).differentiableAt)
    (fun s => (K.hasDerivAt_ey s).deriv) t 0⟩

/-! ### Kepler's second law -/

/-- **Derivation (Kepler's second law).** Let $A(t)$ be the area that the radius sweeps, so that
$A' = (x v_y - y v_x)/2$. Then $A(t_1) - A(t_0) = \tfrac{h}{2}(t_1 - t_0)$: the radius sweeps
equal areas in equal times. -/
@[book "der:kepler-second-law"]
theorem kepler_second_law (A : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A ((K.x t * K.vy t - K.y t * K.vx t) / 2) t) (t₀ t₁ : ℝ) :
    A t₁ - A t₀ = K.h 0 / 2 * (t₁ - t₀) := by
  have hB : ∀ t, HasDerivAt (fun t => A t - K.h 0 / 2 * t) 0 t := by
    intro t
    have := (hA t).sub ((hasDerivAt_id t).const_mul (K.h 0 / 2))
    refine this.congr_deriv ?_
    rw [show K.x t * K.vy t - K.y t * K.vx t = K.h t from rfl, K.h_eq t]
    ring
  have := is_const_of_deriv_eq_zero (fun s => (hB s).differentiableAt)
    (fun s => (hB s).deriv) t₁ t₀
  linear_combination this

/-! ### Kepler's first law -/

theorem x_mul_div_add (t : ℝ) :
    K.x t * (K.x t / K.r t) + K.y t * (K.y t / K.r t) = K.r t := by
  have hr := (K.r_pos t).ne'
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← sq, ← sq, ← K.r_sq t]
  field_simp

theorem r_eq_at (t : ℝ) :
    K.r t = K.h t ^ 2 / K.μ - (K.ex t * K.x t + K.ey t * K.y t) := by
  have e : K.ex t * K.x t + K.ey t * K.y t =
      K.h t ^ 2 / K.μ - (K.x t * (K.x t / K.r t) + K.y t * (K.y t / K.r t)) := by
    simp only [ex, ey, h]
    ring
  rw [e, K.x_mul_div_add]
  ring

/-- The orbit in vector form: $r = p - \mathbf{e} \cdot \mathbf{r}$ with $p = h^2/\mu$. The
distance to the centre is a fixed multiple of the distance to a line, so the orbit is a conic
with a focus at the centre. -/
theorem orbit_equation (t : ℝ) :
    K.r t = K.h 0 ^ 2 / K.μ - (K.ex 0 * K.x t + K.ey 0 * K.y t) := by
  rw [← K.h_eq t, ← (K.eccentricityVector_eq t).1, ← (K.eccentricityVector_eq t).2]
  exact K.r_eq_at t

/-- **Derivation (Kepler's first law).** Write the eccentricity vector as
$e (\cos\varpi, \sin\varpi)$ and the position as $r (\cos\theta, \sin\theta)$. Then
$r (1 + e \cos(\theta - \varpi)) = h^2/\mu$: the orbit is a conic with eccentricity $e$ and a
focus at the centre. For $e < 1$ it is an ellipse. -/
@[book "der:kepler-first-law"]
theorem kepler_first_law (e ϖ : ℝ) (he : K.ex 0 = e * cos ϖ ∧ K.ey 0 = e * sin ϖ)
    (t θ : ℝ) (hθ : K.x t = K.r t * cos θ ∧ K.y t = K.r t * sin θ) :
    K.r t * (1 + e * cos (θ - ϖ)) = K.h 0 ^ 2 / K.μ := by
  have h := K.orbit_equation t
  rw [he.1, he.2, hθ.1, hθ.2] at h
  rw [Real.cos_sub]
  linear_combination h

/-! ### Energy, eccentricity and the effective potential -/

theorem ecc_sq_at (t : ℝ) :
    K.ex t ^ 2 + K.ey t ^ 2 = 1 + 2 * K.energy t * K.h t ^ 2 / K.μ ^ 2 := by
  have hr := (K.r_pos t).ne'
  have hμ := K.μ_pos.ne'
  have e1 : K.x t ^ 2 / K.r t ^ 2 + K.y t ^ 2 / K.r t ^ 2 = 1 := by
    rw [← add_div, ← K.r_sq t]
    field_simp
  have e2 : K.ex t ^ 2 + K.ey t ^ 2 =
      K.h t ^ 2 * (K.vx t ^ 2 + K.vy t ^ 2) / K.μ ^ 2
        - 2 * K.h t * K.h t / (K.μ * K.r t)
        + (K.x t ^ 2 / K.r t ^ 2 + K.y t ^ 2 / K.r t ^ 2) := by
    simp only [ex, ey, h]
    ring
  rw [e2, e1, energy]
  field_simp
  ring

/-- **Derivation (eccentricity and energy).** The eccentricity of the orbit is fixed by the
energy and the angular momentum: $e^2 = 1 + 2 E h^2/\mu^2$. So $E < 0$ gives $e < 1$, an
ellipse, $E = 0$ gives a parabola and $E > 0$ a hyperbola. -/
@[book "der:eccentricity-energy"]
theorem eccentricity_energy :
    K.ex 0 ^ 2 + K.ey 0 ^ 2 = 1 + 2 * K.energy 0 * K.h 0 ^ 2 / K.μ ^ 2 :=
  K.ecc_sq_at 0

/-- **Derivation (the effective potential).** The energy is the radial kinetic energy plus the
effective potential: $E = \tfrac12 \dot r^2 + \frac{h^2}{2 r^2} - \frac{\mu}{r}$, where
$\dot r = (x v_x + y v_y)/r$. -/
@[book "der:effective-potential"]
theorem energy_radial (t : ℝ) :
    K.energy t = ((K.x t * K.vx t + K.y t * K.vy t) / K.r t) ^ 2 / 2
      + K.h t ^ 2 / (2 * K.r t ^ 2) - K.μ / K.r t := by
  have hr := (K.r_pos t).ne'
  have e : ((K.x t * K.vx t + K.y t * K.vy t) / K.r t) ^ 2 / 2 + K.h t ^ 2 / (2 * K.r t ^ 2) =
      (K.x t ^ 2 + K.y t ^ 2) * (K.vx t ^ 2 + K.vy t ^ 2) / (2 * K.r t ^ 2) := by
    simp only [h]
    field_simp
    ring
  rw [e, ← K.r_sq t, energy]
  field_simp

/-- **Derivation (a bound orbit).** If the energy is negative, the body never goes further from
the centre than $\mu/(-E)$. -/
@[book "der:bound-orbit"]
theorem r_le_of_energy_neg (hE : K.energy 0 < 0) (t : ℝ) : K.r t ≤ K.μ / (-K.energy 0) := by
  have hr := K.r_pos t
  have hr0 := hr.ne'
  rw [le_div_iff₀ (neg_pos.mpr hE), ← K.energy_eq t]
  have : K.energy t * K.r t = (K.vx t ^ 2 + K.vy t ^ 2) / 2 * K.r t - K.μ := by
    simp only [energy]
    field_simp
  nlinarith [mul_nonneg (add_nonneg (sq_nonneg (K.vx t)) (sq_nonneg (K.vy t))) hr.le]

/-- **Derivation (the escape speed).** The energy is not negative exactly when the speed is at
least the escape speed: $E \ge 0 \iff v^2 \ge 2\mu/r$. -/
@[book "der:escape-speed"]
theorem energy_nonneg_iff (t : ℝ) :
    0 ≤ K.energy t ↔ 2 * K.μ / K.r t ≤ K.vx t ^ 2 + K.vy t ^ 2 := by
  simp only [energy]
  constructor <;> intro h <;> linarith [show 2 * K.μ / K.r t = 2 * (K.μ / K.r t) by ring]

/-! ### Kepler's third law -/

/-- On a circular orbit `x = R cos ωt`, `y = R sin ωt`, the velocity is the derivative of the
position. -/
theorem circular_velocity (R ω : ℝ) (hx : ∀ t, K.x t = R * cos (ω * t))
    (hy : ∀ t, K.y t = R * sin (ω * t)) (t : ℝ) :
    K.vx t = -(R * ω) * sin (ω * t) ∧ K.vy t = R * ω * cos (ω * t) := by
  constructor
  · have h1 := K.hasDerivAt_x t
    rw [funext hx] at h1
    have h2 := (((hasDerivAt_id t).const_mul ω).cos).const_mul R
    simp only [id, mul_one] at h2
    rw [h1.unique h2]
    ring
  · have h1 := K.hasDerivAt_y t
    rw [funext hy] at h1
    have h2 := (((hasDerivAt_id t).const_mul ω).sin).const_mul R
    simp only [id, mul_one] at h2
    rw [h1.unique h2]
    ring

/-- **Derivation (circular orbits).** If the body moves on the circle $x = R\cos\omega t$,
$y = R\sin\omega t$ with $R > 0$, then $\omega^2 R^3 = \mu$, and the period $T = 2\pi/|\omega|$
satisfies Kepler's third law $T^2 = 4\pi^2 R^3/\mu$. -/
@[book "der:circular-orbit"]
theorem circular_orbit (R ω : ℝ) (hR : 0 < R) (hx : ∀ t, K.x t = R * cos (ω * t))
    (hy : ∀ t, K.y t = R * sin (ω * t)) :
    ω ^ 2 * R ^ 3 = K.μ ∧ (2 * π / |ω|) ^ 2 = 4 * π ^ 2 * R ^ 3 / K.μ := by
  have hvxf : K.vx = fun t => -(R * ω) * sin (ω * t) :=
    funext fun t => (K.circular_velocity R ω hx hy t).1
  have h3 := K.hasDerivAt_vx 0
  rw [hvxf] at h3
  have h4 := (((hasDerivAt_id (0 : ℝ)).const_mul ω).sin).const_mul (-(R * ω))
  simp only [id, mul_one] at h4
  have h5 := h3.unique h4
  have hr0 : √(K.x 0 ^ 2 + K.y 0 ^ 2) = R := by
    rw [hx 0, hy 0]
    simp [Real.sqrt_sq hR.le]
  rw [hr0, hx 0] at h5
  simp only [mul_zero, cos_zero, mul_one] at h5
  have hω : ω ^ 2 * R ^ 3 = K.μ := by
    have hR0 := hR.ne'
    field_simp at h5
    linear_combination h5
  refine ⟨hω, ?_⟩
  have hω0 : ω ≠ 0 := by
    rintro rfl
    have := K.μ_pos
    simp at hω
    linarith
  rw [div_pow, sq_abs, ← hω]
  field_simp
  ring

/-- **Derivation (the circular speed).** On a circular orbit of radius $R$ about a body of mass
$M$, with $\mu = G M$, the speed is the circular speed $\sqrt{G M/R}$ of the vis-viva equation.
The right side is `ClassicalMechanics.VisViva.speedCircular` of Physlib. -/
@[book "der:circular-speed"]
theorem circular_speed (R ω : ℝ) (hR : 0 < R) (hx : ∀ t, K.x t = R * cos (ω * t))
    (hy : ∀ t, K.y t = R * sin (ω * t)) (G M m : ℝ) (hμ : K.μ = G * M) (t : ℝ) :
    √(K.vx t ^ 2 + K.vy t ^ 2) =
      ClassicalMechanics.VisViva.speedCircular ⟨G, M, m⟩ ⟨R⟩ := by
  obtain ⟨hvx, hvy⟩ := K.circular_velocity R ω hx hy t
  have hω := (K.circular_orbit R ω hR hx hy).1
  have hR0 := hR.ne'
  simp only [ClassicalMechanics.VisViva.speedCircular]
  congr 1
  rw [hvx, hvy, ← hμ, ← hω]
  field_simp
  linear_combination ω ^ 2 * sin_sq_add_cos_sq (ω * t)

/-- **Derivation (Kepler's third law).** Take an elliptic orbit with angular momentum $h \ne 0$,
eccentricity $0 \le e < 1$ and $p = h^2/\mu$, so that the semi-major axis is $a = p/(1 - e^2)$ and
the semi-minor axis is $b = p/\sqrt{1 - e^2}$. If the radius sweeps the area $\pi a b$ of the
ellipse in the period $T$ at the rate $h/2$ of the second law, then $T^2 = 4\pi^2 a^3/\mu$.

The area $\pi a b$ of the ellipse is an assumption of this statement. -/
@[book "der:kepler-third-law"]
theorem kepler_third_law (μ h e T : ℝ) (hμ : 0 < μ) (hh : h ≠ 0) (he : 0 ≤ e) (he1 : e < 1)
    (hT : h / 2 * T = π * ((h ^ 2 / μ) / (1 - e ^ 2)) * ((h ^ 2 / μ) / √(1 - e ^ 2))) :
    T ^ 2 = 4 * π ^ 2 * ((h ^ 2 / μ) / (1 - e ^ 2)) ^ 3 / μ := by
  have h1 : 0 < 1 - e ^ 2 := by nlinarith
  have hs : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  have hs0 : √(1 - e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hT' : T = 2 * π * ((h ^ 2 / μ) / (1 - e ^ 2)) * ((h ^ 2 / μ) / √(1 - e ^ 2)) / h := by
    rw [eq_div_iff hh]
    linear_combination 2 * hT
  have hb : ((h ^ 2 / μ) / √(1 - e ^ 2)) ^ 2 = (h ^ 2 / μ) ^ 2 / (1 - e ^ 2) := by
    rw [div_pow _ √(1 - e ^ 2), hs]
  have hμ0 := hμ.ne'
  have h10 := h1.ne'
  rw [hT', div_pow, mul_pow, hb]
  field_simp
  ring

end KeplerMotion

/-! ### Units -/

open Dimension in
/-- **Derivation (the units of the orbit formulas).** From $F = G m_1 m_2/r^2$, the constant $G$
has the dimension of a force times a length squared over a mass squared, which is
$L^3 M^{-1} T^{-2}$. Then $\mu = G M$ has the dimension $L^3 T^{-2}$, $a^3/\mu$ has the dimension
$T^2$ of the square of a period, as in $T^2 = 4\pi^2 a^3/\mu$, and $\mu/r$ has the dimension of a
speed squared, as in $v^2 = \mu/R$ and $v^2 = \mu (2/r - 1/a)$. -/
@[book "der:orbit-units"]
theorem orbit_dimensions :
    M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * L𝓭 ^ 2 / M𝓭 ^ 2 = L𝓭 ^ 3 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹ ∧
      L𝓭 ^ 3 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹ * M𝓭 = L𝓭 ^ 3 * T𝓭⁻¹ * T𝓭⁻¹ ∧
      L𝓭 ^ 3 / (L𝓭 ^ 3 * T𝓭⁻¹ * T𝓭⁻¹) = T𝓭 ^ 2 ∧
      L𝓭 ^ 3 * T𝓭⁻¹ * T𝓭⁻¹ / L𝓭 = (L𝓭 / T𝓭) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext b
    simp only [mul_exponent, div_exponent, inv_exponent, epow_exponent]
    ring

end Physics3.M1
