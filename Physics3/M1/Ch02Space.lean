/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Physics3.M1.Ch01Motion

/-!
# M1 Chapter 2: Motion in space

This module states and proves the Lean boxes of Chapter 2 of the volume M1.

* The derivative of a vector `x ex + y ey + z ez` with fixed vectors `ex`, `ey`, `ez` is taken
  component by component.
* The acceleration splits into a part `v' t̂` along the path and a part `(v² / ρ) n̂` across it,
  and `t̂` is at right angles to its derivative.
* The projectile model: a point body with a constant acceleration `g` down and no air. Its
  position is `x = v₀ cos θ t` and `y = v₀ sin θ t - g t² / 2`.
* The time of flight `2 v₀ sin θ / g`, the range `v₀² sin 2θ / g` and the greatest height
  `v₀² sin² θ / (2 g)` of a projectile that lands at the height of the launch. The range is at
  most `v₀² / g`, with equality only at `θ = π / 4`, and the angles `θ` and `π / 2 - θ` give the
  same range.

The vectors are elements of a real normed space `E`, or of a real inner product space when the
statement needs a dot product. A projectile moves in the vertical plane of its launch, so the model
has two components, `x` across and `y` up.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open Real

/-! ### Vectors -/

/-- **Proposition (the derivative of a vector, component by component).** Let
$\mathbf{r}(t) = x(t)\,\hat{\mathbf{x}} + y(t)\,\hat{\mathbf{y}} + z(t)\,\hat{\mathbf{z}}$ with
fixed vectors $\hat{\mathbf{x}}$, $\hat{\mathbf{y}}$, $\hat{\mathbf{z}}$, and let $x$, $y$ and $z$
have the derivatives $\dot x$, $\dot y$ and $\dot z$ at $t$. Then $\mathbf{r}$ has the derivative
$\dot x\,\hat{\mathbf{x}} + \dot y\,\hat{\mathbf{y}} + \dot z\,\hat{\mathbf{z}}$ at $t$. The
statement holds for any three fixed vectors of a real normed space, not only for unit vectors at
right angles. -/
@[book "prop:vector-derivative"]
theorem vector_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ex ey ez : E)
    {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => x s • ex + y s • ey + z s • ez) (x' • ex + y' • ey + z' • ez) t :=
  ((hx.smul_const ex).add (hy.smul_const ey)).add (hz.smul_const ez)

/-- A vector `T s` of length 1 at each time `s` is at right angles to its derivative. -/
theorem inner_deriv_eq_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ → E} {T' : E} {t : ℝ} (hT : ∀ s, ‖T s‖ = 1)
    (hT' : HasDerivAt T T' t) : inner ℝ (T t) T' = 0 := by
  have h1 : HasDerivAt (fun s => ‖T s‖ ^ 2) (2 * inner ℝ (T t) T') t := hT'.norm_sq
  have h2 : HasDerivAt (fun s => ‖T s‖ ^ 2) 0 t := by
    simp only [hT, one_pow]
    exact hasDerivAt_const t 1
  linarith [h1.unique h2]

/-- **Proposition (the parts of the acceleration).** Let a body move on a smooth path with the
velocity $\mathbf{v}(t) = v(t)\,\hat{\mathbf{t}}(t)$, where $v$ is the speed and $\hat{\mathbf{t}}$
is the unit tangent. Let the speed have the derivative $\dot v$ at $t$. The radius of curvature
$\rho > 0$ and the unit normal $\hat{\mathbf{n}}$ give the turn of the tangent: in the time
$\mathrm{d}t$ the tangent turns by $\mathrm{d}\psi = v\,\mathrm{d}t/\rho$ toward
$\hat{\mathbf{n}}$, so $\dot{\hat{\mathbf{t}}} = (v/\rho)\,\hat{\mathbf{n}}$. Then
$$ \mathbf{a} = \dot v\,\hat{\mathbf{t}} + \frac{v^2}{\rho}\,\hat{\mathbf{n}}, $$
and $\hat{\mathbf{t}} \cdot \dot{\hat{\mathbf{t}}} = 0$, so the second part is at right angles to
the path when $v \neq 0$. -/
@[book "prop:tangent-normal-acceleration"]
theorem tangent_normal_acceleration {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → ℝ} {T : ℝ → E} {v' ρ t : ℝ} {n : E} (hT : ∀ s, ‖T s‖ = 1)
    (hv : HasDerivAt v v' t) (hTn : HasDerivAt T ((v t / ρ) • n) t) :
    HasDerivAt (fun s => v s • T s) (v' • T t + (v t ^ 2 / ρ) • n) t ∧
      inner ℝ (T t) ((v t / ρ) • n) = 0 := by
  refine ⟨(hv.smul hTn).congr_deriv ?_, inner_deriv_eq_zero_of_norm_eq_one hT hTn⟩
  module

/-! ### Projectiles -/

/-- **Model (the projectile).** A body is a point that moves in a vertical plane with the
constant acceleration $g > 0$ down and no other acceleration: no air, a constant $\mathbf{g}$,
and no turn of the Earth. It leaves the origin at the time $0$ with the speed $v_0$ at the angle
$\theta$ above the horizontal. The position is $(x, y)$, with $x$ across and $y$ up, and the
velocity is $(v_x, v_y)$. -/
@[book "mod:projectile"]
structure Projectile where
  /-- The size of the acceleration of gravity. -/
  g : ℝ
  g_pos : 0 < g
  /-- The speed of the launch. -/
  v₀ : ℝ
  /-- The angle of the launch above the horizontal. -/
  θ : ℝ
  /-- The horizontal position. -/
  x : ℝ → ℝ
  /-- The height. -/
  y : ℝ → ℝ
  /-- The horizontal velocity. -/
  vx : ℝ → ℝ
  /-- The vertical velocity. -/
  vy : ℝ → ℝ
  x_zero : x 0 = 0
  y_zero : y 0 = 0
  vx_zero : vx 0 = v₀ * cos θ
  vy_zero : vy 0 = v₀ * sin θ
  hasDerivAt_x : ∀ t, HasDerivAt x (vx t) t
  hasDerivAt_y : ∀ t, HasDerivAt y (vy t) t
  hasDerivAt_vx : ∀ t, HasDerivAt vx 0 t
  hasDerivAt_vy : ∀ t, HasDerivAt vy (-g) t

namespace Projectile

variable (P : Projectile)

/-- The horizontal position of a projectile is `v₀ cos θ t`. -/
theorem x_eq (t : ℝ) : P.x t = P.v₀ * cos P.θ * t := by
  have h := (constant_acceleration P.hasDerivAt_x P.hasDerivAt_vx t).2.1
  rw [P.x_zero, P.vx_zero] at h
  linear_combination h

/-- The vertical velocity of a projectile is `v₀ sin θ - g t`. -/
theorem vy_eq (t : ℝ) : P.vy t = P.v₀ * sin P.θ - P.g * t := by
  have h := (constant_acceleration P.hasDerivAt_y P.hasDerivAt_vy t).1
  rw [P.vy_zero] at h
  linear_combination h

/-- The height of a projectile is `v₀ sin θ t - g t² / 2`. -/
theorem y_eq (t : ℝ) : P.y t = P.v₀ * sin P.θ * t - P.g * t ^ 2 / 2 := by
  have h := (constant_acceleration P.hasDerivAt_y P.hasDerivAt_vy t).2.1
  rw [P.y_zero, P.vy_zero] at h
  linear_combination h

/-- The time of flight `2 v₀ sin θ / g` of a projectile. -/
noncomputable def flightTime : ℝ := 2 * P.v₀ * sin P.θ / P.g

/-- The range `x (t_f)` of a projectile. -/
noncomputable def range : ℝ := P.x P.flightTime

theorem g_mul_flightTime : P.g * P.flightTime = 2 * P.v₀ * sin P.θ := by
  have hg := P.g_pos.ne'
  unfold flightTime
  field_simp

theorem range_eq : P.range = P.v₀ ^ 2 * sin (2 * P.θ) / P.g := by
  rw [range, x_eq, flightTime, sin_two_mul]
  ring

/-- **Derivation (time of flight, range and height).** A projectile leaves level ground at the
speed $v_0 > 0$ and the angle $\theta$, with $0 < \theta < \pi/2$, and lands on the same level.

* For $t > 0$ it is at the height $0$ only at the time of flight
  $t_\text{f} = 2v_0\sin\theta/g$.
* The range is $R = x(t_\text{f}) = v_0^2\sin 2\theta/g$.
* At $t_\text{f}/2$ the vertical velocity is zero, and the height
  $y(t_\text{f}/2) = v_0^2\sin^2\theta/(2g)$ is the greatest height.
* $R \le v_0^2/g$, with equality only at $\theta = \pi/4$.
* A second projectile with the same $g$ and $v_0$ and the angle $\pi/2 - \theta$ has the same
  range. -/
@[book "der:projectile-range"]
theorem flight (hv : 0 < P.v₀) (hθ₀ : 0 < P.θ) (hθ₁ : P.θ < π / 2) :
    (∀ t, 0 < t → (P.y t = 0 ↔ t = P.flightTime)) ∧
    P.range = P.v₀ ^ 2 * sin (2 * P.θ) / P.g ∧
    P.vy (P.flightTime / 2) = 0 ∧
    P.y (P.flightTime / 2) = P.v₀ ^ 2 * sin P.θ ^ 2 / (2 * P.g) ∧
    (∀ t, P.y t ≤ P.v₀ ^ 2 * sin P.θ ^ 2 / (2 * P.g)) ∧
    P.range ≤ P.v₀ ^ 2 / P.g ∧
    (P.range = P.v₀ ^ 2 / P.g ↔ P.θ = π / 4) ∧
    ∀ Q : Projectile, Q.g = P.g → Q.v₀ = P.v₀ → Q.θ = π / 2 - P.θ → Q.range = P.range := by
  have hg := P.g_pos
  have hgt := P.g_mul_flightTime
  have hc : 0 < P.v₀ ^ 2 / P.g := by positivity
  have hR : P.range = P.v₀ ^ 2 / P.g * sin (2 * P.θ) := by rw [range_eq]; ring
  refine ⟨fun t ht => ⟨fun h => ?_, fun h => ?_⟩, P.range_eq, ?_, ?_, fun t => ?_, ?_, ?_,
    fun Q hQg hQv hQθ => ?_⟩
  · rw [y_eq] at h
    have h1 : t * (P.g * t - 2 * P.v₀ * sin P.θ) = 0 := by linear_combination -2 * h
    have h2 := (mul_eq_zero.mp h1).resolve_left ht.ne'
    apply mul_left_cancel₀ hg.ne'
    linear_combination h2 - hgt
  · rw [y_eq, h]
    linear_combination (-P.flightTime / 2) * hgt
  · rw [vy_eq]
    linear_combination -hgt / 2
  · rw [y_eq, flightTime]
    field_simp
    ring
  · have h : P.v₀ ^ 2 * sin P.θ ^ 2 / (2 * P.g) - P.y t =
        P.g / 2 * (t - P.v₀ * sin P.θ / P.g) ^ 2 := by
      rw [y_eq]
      field_simp
      ring
    have h0 : 0 ≤ P.g / 2 * (t - P.v₀ * sin P.θ / P.g) ^ 2 := by positivity
    linarith
  · rw [hR]
    exact mul_le_of_le_one_right hc.le (sin_le_one _)
  · rw [hR]
    constructor
    · intro h
      have h1 : sin (2 * P.θ) = 1 := mul_left_cancel₀ hc.ne' (h.trans (mul_one _).symm)
      rw [← cos_sub_pi_div_two, cos_eq_one_iff_of_lt_of_lt (x := 2 * P.θ - π / 2)
        (by linarith [pi_pos]) (by linarith [pi_pos])] at h1
      linarith
    · intro h
      rw [h, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, mul_one]
  · rw [Q.range_eq, P.range_eq, hQg, hQv, hQθ, show 2 * (π / 2 - P.θ) = π - 2 * P.θ by ring,
      sin_pi_sub]

end Projectile

end Physics3.M1
