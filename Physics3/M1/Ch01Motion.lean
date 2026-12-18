/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Physics3.Core

/-!
# M1 Chapter 1: Describing motion

This module states and proves the Lean boxes of Chapter 1 of the volume M1.

* A function with a constant derivative `c` is `f t = f 0 + c t`.
* The equations of constant acceleration. Let the position `x` have the velocity `v` as its
  derivative, and let `v` have the constant derivative `a`. Then `v = v₀ + a t`,
  `x = x₀ + v₀ t + a t² / 2` and `v² = v₀² + 2 a (x - x₀)`.

The time is a real number, and `HasDerivAt f f' t` says that `f` has the derivative `f'` at `t`.
Chapter 2 uses these results for each component of the motion of a projectile.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

/-- A real function whose derivative is the constant `c` at each time is `f t = f 0 + c t`. -/
theorem eq_add_mul_of_hasDerivAt_const {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f c t)
    (t : ℝ) : f t = f 0 + c * t := by
  have h : ∀ s, HasDerivAt (fun s => f s - c * s) 0 s := fun s =>
    ((hf s).sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)
  have h2 :=
    is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [mul_zero, sub_zero] at h2
  linear_combination h2

/-- **Derivation (the equations of constant acceleration).** Let a particle move on a line with
the position $x(t)$ and the velocity $v(t) = \dot x(t)$, and let its acceleration
$\dot v(t) = a$ be constant. Let $x_0 = x(0)$ and $v_0 = v(0)$. Then at each time $t$
$$ v = v_0 + a t, \qquad x = x_0 + v_0 t + \tfrac12 a t^2, \qquad
v^2 = v_0^2 + 2 a (x - x_0). $$
The proof does not use integrals: a function with the derivative zero is constant, by the mean
value theorem, and $v - a t$ and $x - v_0 t - \tfrac12 a t^2$ have the derivative zero. -/
@[book "der:constant-acceleration"]
theorem constant_acceleration {x v : ℝ → ℝ} {a : ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v a t) (t : ℝ) :
    v t = v 0 + a * t ∧ x t = x 0 + v 0 * t + a * t ^ 2 / 2 ∧
      v t ^ 2 = v 0 ^ 2 + 2 * a * (x t - x 0) := by
  have hv' : ∀ s, v s = v 0 + a * s := eq_add_mul_of_hasDerivAt_const hv
  have hg : ∀ s, HasDerivAt (fun s => x s - v 0 * s - a * (s * s) / 2) 0 s := fun s => by
    have h := ((hx s).sub ((hasDerivAt_id s).const_mul (v 0))).sub
      ((((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul a).div_const 2)
    refine h.congr_deriv ?_
    rw [hv' s]
    simp only [id]
    ring
  have h2 := eq_add_mul_of_hasDerivAt_const hg t
  simp only [mul_zero, zero_mul, sub_zero, zero_div, add_zero] at h2
  refine ⟨hv' t, by linear_combination h2, ?_⟩
  linear_combination (v t + v 0 + a * t) * hv' t - 2 * a * h2

end Physics3.M1
