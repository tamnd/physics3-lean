/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Physics3.Core

/-!
# T1 Chapter 9: Fridges and heat pumps

This module states and proves the Lean boxes of Chapter 9 of the volume T1.

* The coefficients of performance of one machine differ by one, `K_hp = K_fr + 1`.
* For a steady flow the heat and the work of a shaft on a kilogram change its enthalpy,
  `q + w = h₂ - h₁`.

The first law is an assumption of each statement. Lean checks the algebra that follows from it.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

/-- **Derivation (the two coefficients differ by one).** A machine takes in the heat `Q_c` and the
work `W ≠ 0` and gives out the heat `Q_h = Q_c + W`. Its coefficients of performance are
`K_fr = Q_c / W` as a fridge and `K_hp = Q_h / W` as a heat pump. Then `K_hp = K_fr + 1`. -/
@[book "der:frg-plus-one"]
theorem frg_plus_one {Qc Qh W Kfr Khp : ℝ} (hW : W ≠ 0) (h : Qh = Qc + W) (hfr : Kfr = Qc / W)
    (hhp : Khp = Qh / W) : Khp = Kfr + 1 := by
  rw [hhp, hfr, h, add_div, div_self hW]

/-- **Derivation (the first law for a steady flow).** A kilogram enters at the pressure `p₁` with
the volume `v₁` and leaves at `p₂` with `v₂`. The fluid behind does the work `p₁ v₁` on it, and it
does the work `p₂ v₂` on the fluid ahead. With the heat `q`, the work `w` of a shaft and the
enthalpy `h = u + p v`, the first law gives `q + w = h₂ - h₁`. The kinetic energy and the height
are left out. -/
@[book "der:frg-steady-flow"]
theorem frg_steady_flow {u₁ u₂ p₁ p₂ v₁ v₂ q w h₁ h₂ : ℝ}
    (hU : u₂ - u₁ = q + w + p₁ * v₁ - p₂ * v₂) (hh₁ : h₁ = u₁ + p₁ * v₁)
    (hh₂ : h₂ = u₂ + p₂ * v₂) : q + w = h₂ - h₁ := by
  rw [hh₁, hh₂]
  linarith

end Physics3.T1
