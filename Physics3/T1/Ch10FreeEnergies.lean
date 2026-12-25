/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Physics3.Core

/-!
# T1 Chapter 10: Free energies

This module states and proves the Lean boxes of Chapter 10 of the volume T1.

* The tangent of a curve `f` at `x` meets the vertical axis at `g = f - m x`, and as a function of
  the slope `m` this height has the derivative `-x`.
* From `dU = T dS - p dV` follows `dF = -S dT - p dV` for `F = U - T S`.

A small change along a path is the derivative with respect to the parameter of the path.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

/-- **Derivation (the Legendre transform).** Let `x(m)` be the point where the curve `f` has the
slope `m`, for the slopes near `m₀`, and let `x` have a derivative at `m₀`. The tangent there meets
the vertical axis at the height `f(x) - m x`. As a function of the slope this height is
`g(m) = f(x(m)) - m x(m)`, and its derivative at `m₀` is `-x(m₀)`. -/
@[book "der:fre-legendre"]
theorem fre_legendre {f x : ℝ → ℝ} {m₀ x' : ℝ} (hx : HasDerivAt x x' m₀)
    (hf : HasDerivAt f m₀ (x m₀)) :
    (f (x m₀) + m₀ * (0 - x m₀) = f (x m₀) - m₀ * x m₀) ∧
      HasDerivAt (fun m => f (x m) - m * x m) (-x m₀) m₀ := by
  refine ⟨by ring, ?_⟩
  have h := (hf.comp m₀ hx).sub ((hasDerivAt_id' m₀).mul hx)
  exact h.congr_deriv (by ring)

/-- **Derivation (the change of the Helmholtz energy).** Along a path the energy changes as
`dU = T dS - p dV`. Then `F = U - T S` changes as `dF = -S dT - p dV`. -/
@[book "der:fre-df"]
theorem fre_df {U T S V : ℝ → ℝ} {p T' S' V' s : ℝ} (hT : HasDerivAt T T' s)
    (hS : HasDerivAt S S' s) (hV : HasDerivAt V V' s)
    (hU : HasDerivAt U (T s * S' - p * V') s) :
    HasDerivAt (fun r => U r - T r * S r) (-(S s) * T' - p * deriv V s) s := by
  rw [hV.deriv]
  convert hU.sub (hT.mul hS) using 1
  ring

end Physics3.T1
