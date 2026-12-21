/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Physics3.Core

/-!
# E1 Chapter 7: The magnetic field

This module states and proves the Lean boxes of Chapter 7 of the volume E1.

* The magnetic force `q (v × B)` has the power `q (v × B) · v = 0`.
* In the field `B ẑ`, the velocity `(v cos ωt, -v sin ωt)` solves the equations of motion, and the
  position `(r sin ωt, r cos ωt)` with `r = v / ω` has this velocity.
* The force on the carriers of a piece of wire, `n A dℓ q (v_d × B)`, is `I (dℓ × B)` with
  `I = n q v_d A`, for either sign of the carriers.
* The torque on a rectangular loop with the sides `a` and `b` is `I a b B sin θ` about the axis,
  and the forces on the other two sides give no torque about the axis.
* The Hall voltage is `I B / (n q h)`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Matrix

/-- **Derivation (The magnetic force does no work).** The power `F · v` of the magnetic force
`F = q (v × B)` is zero, because `v × B` is at a right angle to `v`. -/
@[book "der:mag-no-work"]
theorem mag_no_work (q : ℝ) (v B : Fin 3 → ℝ) : (q • (v ⨯₃ B)) ⬝ᵥ v = 0 := by
  rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]

/-- **Derivation (The circle solves the equation of motion).** With `v_x = v cos ωt` and
`v_y = -v sin ωt`, the equations `v_x' = ω v_y` and `v_y' = -ω v_x` hold. The position
`x = r sin ωt`, `y = r cos ωt` with `r = v / ω` has the velocity `(v_x, v_y)`. -/
@[book "der:mag-circle"]
theorem mag_circle (v ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun t => v * cos (ω * t)) (ω * (-v * sin (ω * t))) t ∧
      HasDerivAt (fun t => -v * sin (ω * t)) (-ω * (v * cos (ω * t))) t ∧
      HasDerivAt (fun t => v / ω * sin (ω * t)) (v * cos (ω * t)) t ∧
      HasDerivAt (fun t => v / ω * cos (ω * t)) (-v * sin (ω * t)) t := by
  have hc : HasDerivAt (fun t => cos (ω * t)) (-sin (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have hs : HasDerivAt (fun t => sin (ω * t)) (cos (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hc.const_mul v using 1
    ring
  · convert hs.const_mul (-v) using 1
    ring
  · convert hs.const_mul (v / ω) using 1
    field_simp
  · convert hc.const_mul (v / ω) using 1
    field_simp

/-- **Derivation (The force on a current element).** Let the carriers move with the drift
velocity `v_d u` along the unit direction `u` of the wire, and let `dℓ = dℓ u`. With
`I = n q v_d A`, the force `n A dℓ q (v_d u × B)` on the carriers is `I (dℓ u × B)`. The
force is the same when `q` and the drift velocity both change sign. -/
@[book "der:mag-wire-force"]
theorem mag_wire_force (n A dl q vd I : ℝ) (u B : Fin 3 → ℝ) (hI : I = n * q * vd * A) :
    (n * A * dl * q) • ((vd • u) ⨯₃ B) = I • ((dl • u) ⨯₃ B) ∧
      (n * A * dl * -q) • ((-vd • u) ⨯₃ B) = (n * A * dl * q) • ((vd • u) ⨯₃ B) := by
  subst hI
  constructor
  · ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  · ext i
    fin_cases i <;> simp [cross_apply]

/-- **Derivation (The torque on a rectangular loop).** Let the axis be the `x` axis and
`B = B ẑ`. The sides of length `a` are at `±(b/2) (0, cos θ, -sin θ)` and carry the currents
`±I a x̂`. The sum of the two torques is `(-I a b B sin θ, 0, 0)`, of size `I a b B sin θ`. A
side of length `b` feels a force along the axis, which gives no torque about the axis. -/
@[book "der:mag-loop-torque"]
theorem mag_loop_torque (I a b B θ : ℝ) (r : Fin 3 → ℝ) :
    ((b / 2) • ![0, cos θ, -sin θ]) ⨯₃ ((I * a) • ![1, 0, 0] ⨯₃ ![0, 0, B]) +
        (-(b / 2) • ![0, cos θ, -sin θ]) ⨯₃ ((-(I * a)) • ![1, 0, 0] ⨯₃ ![0, 0, B]) =
      ![-(I * (a * b) * B * sin θ), 0, 0] ∧
      (r ⨯₃ ((I * b) • ![0, cos θ, -sin θ] ⨯₃ ![0, 0, B])) 0 = 0 := by
  constructor
  · ext i
    fin_cases i <;> simp [cross_apply]
    ring
  · simp [cross_apply]

/-- **Derivation (The Hall voltage).** If the electric and magnetic forces cancel,
`q E_H = q v_d B`, then `V_H = E_H w`, with `I = n q v_d (w h)`, is `I B / (n q h)`. -/
@[book "der:mag-hall-voltage"]
theorem mag_hall_voltage (q EH vd B w h n I VH : ℝ) (hq : q ≠ 0) (hn : n ≠ 0) (hw : w ≠ 0)
    (hh : h ≠ 0) (hF : q * EH = q * vd * B) (hV : VH = EH * w) (hI : I = n * q * vd * (w * h)) :
    VH = I * B / (n * q * h) := by
  have hE : EH = vd * B := by
    apply mul_left_cancel₀ hq
    rw [hF]
    ring
  rw [hV, hE, hI]
  field_simp

end Physics3.E1
