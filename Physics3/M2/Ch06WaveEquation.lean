/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core

/-!
# M2 Chapter 6: The wave equation

This module states and proves the Lean boxes of Chapter 6 of the volume M2.

* The second difference of a function with a second derivative, divided by the square of the
  step, tends to the second derivative: `(f(x + a) - 2 f(x) + f(x - a)) / a² → f''(x)`.
* Two functions `f` and `g` with `f + g = y₀` and `-v f' + v g' = u₀` give d'Alembert's formula
  `f(x - v t) + g(x + v t) = (y₀(x - v t) + y₀(x + v t)) / 2 + (1 / 2v) ∫_{x - v t}^{x + v t} u₀`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Filter Topology

/-- **Derivation (from the chain to the wave equation)**, the step of `eq:weq-second-difference`.
Let `f` have the derivative `f'` at each point, and let `f'` have the derivative `f''` at `x`.
Then `(f(x + a) - 2 f(x) + f(x - a)) / a²` tends to `f''` as `a` tends to `0`. The proof uses
l'Hôpital's rule once, and then the derivative of `f'` at `x` from the two sides. -/
@[book "der:weq-continuum"]
theorem weq_continuum {f f' : ℝ → ℝ} {f'' x : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' f'' x) :
    Tendsto (fun a => (f (x + a) - 2 * f x + f (x - a)) / a ^ 2) (𝓝[≠] 0) (𝓝 f'') := by
  have hN : ∀ a, HasDerivAt (fun a => f (x + a) - 2 * f x + f (x - a))
      (f' (x + a) - f' (x - a)) a := by
    intro a
    have h1 : HasDerivAt (fun a => f (x + a)) (f' (x + a)) a := by
      simpa [Function.comp_def] using (hf (x + a)).comp a ((hasDerivAt_id' a).const_add x)
    have h2 : HasDerivAt (fun a => f (x - a)) (-f' (x - a)) a := by
      simpa [Function.comp_def] using (hf (x - a)).comp a ((hasDerivAt_id' a).const_sub x)
    convert (h1.sub_const (2 * f x)).add h2 using 1
  have hD : ∀ a : ℝ, HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := fun a => by
    simpa using hasDerivAt_pow 2 a
  have hφ : HasDerivAt (fun a => f' (x + a) - f' (x - a)) (2 * f'') 0 := by
    have hx : HasDerivAt f' f'' (x + 0) := by simpa using hf'
    have hx' : HasDerivAt f' f'' (x - 0) := by simpa using hf'
    have h1 : HasDerivAt (fun a => f' (x + a)) f'' 0 := by
      simpa [Function.comp_def] using hx.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add x)
    have h2 : HasDerivAt (fun a => f' (x - a)) (-f'') 0 := by
      simpa [Function.comp_def] using hx'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub x)
    convert h1.sub h2 using 1
    ring
  have hdiv : Tendsto (fun a => (f' (x + a) - f' (x - a)) / (2 * a)) (𝓝[≠] 0) (𝓝 f'') := by
    have h := hφ.tendsto_slope_zero.const_mul (1 / 2)
    rw [show 1 / 2 * (2 * f'') = f'' by ring] at h
    refine h.congr fun a => ?_
    simp only [zero_add, add_zero, sub_zero, sub_self, smul_eq_mul]
    ring
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hN) (Eventually.of_forall hD)
    (eventually_nhdsWithin_of_forall fun a ha => mul_ne_zero two_ne_zero ha) ?_ ?_ hdiv
  · have h := (hN 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    convert h using 2
    simp only [add_zero, sub_zero]
    ring
  · have h := (hD 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    convert h using 2
    simp

/-- **Derivation (the solution from the shape and the velocity at the start).** Let `v ≠ 0`, let
`f` and `g` have the derivatives `f'` and `g'`, and let `u₀` be continuous. If
`f(x) + g(x) = y₀(x)` and `-v f'(x) + v g'(x) = u₀(x)` for all `x`, then
`f(x - v t) + g(x + v t) = (y₀(x - v t) + y₀(x + v t)) / 2 + (1 / 2v) ∫_{x - v t}^{x + v t} u₀`
for all `x` and `t`. The proof integrates `u₀ / v`, the derivative of `g - f`, from `0`. -/
@[book "der:weq-initial"]
theorem weq_initial {v : ℝ} (hv : v ≠ 0) {f g f' g' y₀ u₀ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (hu : Continuous u₀)
    (h₀ : ∀ x, f x + g x = y₀ x) (h₁ : ∀ x, -v * f' x + v * g' x = u₀ x) (x t : ℝ) :
    f (x - v * t) + g (x + v * t) = (y₀ (x - v * t) + y₀ (x + v * t)) / 2 +
      1 / (2 * v) * ∫ s in (x - v * t)..(x + v * t), u₀ s := by
  have I : ∀ z, ∫ s in (0 : ℝ)..z, u₀ s = v * (g z - f z) - v * (g 0 - f 0) := fun z => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => v * (g z - f z))
      (fun y _ => ?_)
      (hu.intervalIntegrable 0 z)
    convert ((hg y).sub (hf y)).const_mul v using 1
    rw [← h₁ y]
    ring
  rw [← intervalIntegral.integral_interval_sub_left (hu.intervalIntegrable 0 (x + v * t))
    (hu.intervalIntegrable 0 (x - v * t)), I, I, ← h₀ (x - v * t), ← h₀ (x + v * t)]
  field_simp
  ring

end Physics3.M2
