/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core

/-!
# E1 Chapter 4: The electric potential

This module states and proves the Lean boxes of Chapter 4 of the volume E1.

* The work of the force `k q Q / r²` from the distance `r_A` to the distance `r_B` is
  `k q Q (1/r_A - 1/r_B)`.
* The potential `k q / r` has the partial derivative `-k q x / r³` in `x`, and in the same way in
  `y` and `z`, so `-∇V` is the field of a point charge.
* The potential on the axis of a ring is `k Q / √(z² + R²)`, and on the axis of a disc it is
  `2π k σ (√(z² + R²) - z)`.
* The energy to build a uniformly charged ball layer by layer is `(3/5) k Q² / R`.
* With `E = -∇V`, `∇·E = ρ / ε₀` holds exactly when `∇²V = -ρ / ε₀`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real

/-- **Derivation (the work of the force of a point charge).** Let `r_A > 0` and `r_B > 0`. The
integral of `k q Q / r²` from `r_A` to `r_B` is `k q Q (1/r_A - 1/r_B)`. The antiderivative is
`-k q Q / r`. -/
@[book "der:pot-path-independence"]
theorem pot_path_independence {k q Q rA rB : ℝ} (hA : 0 < rA) (hB : 0 < rB) :
    ∫ r in rA..rB, k * q * Q / r ^ 2 = k * q * Q * (1 / rA - 1 / rB) := by
  have hpos : ∀ r ∈ Set.uIcc rA rB, r ≠ 0 := fun r hr => by
    rcases Set.mem_uIcc.1 hr with h | h <;> linarith [h.1]
  have hF : ∀ r ∈ Set.uIcc rA rB, HasDerivAt (fun r => -(k * q * Q) * r⁻¹)
      (k * q * Q / r ^ 2) r := fun r hr => by
    convert (hasDerivAt_inv (hpos r hr)).const_mul (-(k * q * Q)) using 1
    ring
  have hc : ContinuousOn (fun r => k * q * Q / r ^ 2) (Set.uIcc rA rB) :=
    continuousOn_const.div (continuousOn_pow 2) fun r hr => pow_ne_zero 2 (hpos r hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  ring

/-- Let `f t > 0`, and let `f` have the derivative `2 t` at `t`. Then `c / √(f s)` has the
derivative `-c t / √(f t)³` at `t`. -/
theorem hasDerivAt_const_div_sqrt {f : ℝ → ℝ} {t c : ℝ} (hf : HasDerivAt f (2 * t) t)
    (h : 0 < f t) : HasDerivAt (fun s => c / √(f s)) (-(c * t / √(f t) ^ 3)) t := by
  have hr : √(f t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  convert (hasDerivAt_const t c).div (hf.sqrt h.ne') hr using 1
  field_simp
  ring

/-- **Derivation (the field of a point charge from its potential).** Let `x² + y² + z² > 0`, and
let `r = √(x² + y² + z²)`. The potential `k q / r` has the partial derivatives `-k q x / r³`,
`-k q y / r³` and `-k q z / r³`, so `-∇(k q / r) = k q r⃗ / r³`. The part `k q x / r³` is
`k q / r²` times the part `x / r` of the unit vector. -/
@[book "der:pot-point-field"]
theorem pot_point_field {k q x y z : ℝ} (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    HasDerivAt (fun x => k * q / √(x ^ 2 + y ^ 2 + z ^ 2))
        (-(k * q * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)) x ∧
      HasDerivAt (fun y => k * q / √(x ^ 2 + y ^ 2 + z ^ 2))
        (-(k * q * y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)) y ∧
      HasDerivAt (fun z => k * q / √(x ^ 2 + y ^ 2 + z ^ 2))
        (-(k * q * z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)) z ∧
      k * q * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3 =
        k * q / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 * (x / √(x ^ 2 + y ^ 2 + z ^ 2)) := by
  have hr : √(x ^ 2 + y ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hasDerivAt_const_div_sqrt (f := fun x => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)
  · refine hasDerivAt_const_div_sqrt (f := fun y => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (z ^ 2)
  · refine hasDerivAt_const_div_sqrt (f := fun z => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using (hasDerivAt_pow 2 z).const_add (x ^ 2 + y ^ 2)
  · field_simp

/-- **Derivation (the potential on the axis of a ring).** Let `R ≠ 0`, and let the charge `Q` lie
evenly on the ring, with the charge `Q / (2π)` per unit of angle. Each piece is at the distance
`√(z² + R²)`, and the integral over the ring is `k Q / √(z² + R²)`. -/
@[book "der:pot-ring"]
theorem pot_ring {k Q z R : ℝ} (hR : R ≠ 0) :
    ∫ _ in (0 : ℝ)..2 * π, k * (Q / (2 * π)) / √(z ^ 2 + R ^ 2) = k * Q / √(z ^ 2 + R ^ 2) := by
  have hr : √(z ^ 2 + R ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- **Derivation (the potential on the axis of a disc).** Let `z > 0`. The ring of radius `s`
gives `2π k σ s / √(z² + s²)`, and the integral from `s = 0` to `s = R` is
`2π k σ (√(z² + R²) - z)`. The antiderivative is `2π k σ √(z² + s²)`. -/
@[book "der:pot-disc"]
theorem pot_disc {k σ z R : ℝ} (hz : 0 < z) :
    ∫ s in (0 : ℝ)..R, 2 * π * k * σ * s / √(z ^ 2 + s ^ 2) =
      2 * π * k * σ * (√(z ^ 2 + R ^ 2) - z) := by
  have hs : ∀ s, 0 < z ^ 2 + s ^ 2 := fun s => by positivity
  have hF : ∀ s, HasDerivAt (fun s => 2 * π * k * σ * √(z ^ 2 + s ^ 2))
      (2 * π * k * σ * s / √(z ^ 2 + s ^ 2)) s := fun s => by
    have hr : √(z ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs s)).ne'
    have hd : HasDerivAt (fun s => z ^ 2 + s ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (z ^ 2)
    convert (hd.sqrt (hs s).ne').const_mul (2 * π * k * σ) using 1
    field_simp
  have hc : Continuous fun s => 2 * π * k * σ * s / √(z ^ 2 + s ^ 2) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)).sqrt
      fun s => (Real.sqrt_pos.2 (hs s)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    (hc.intervalIntegrable _ _)]
  rw [show z ^ 2 + (0 : ℝ) ^ 2 = z ^ 2 by ring, Real.sqrt_sq hz.le]
  ring

/-- **Derivation (the energy of a uniformly charged ball).** Let `R ≠ 0`. With the potential
`k Q r² / R³` at the surface of the part of radius `r`, and the charge `3 Q r² dr / R³` of the
next layer, the integral from `r = 0` to `r = R` is `(3/5) k Q² / R`. -/
@[book "der:pot-ball-energy"]
theorem pot_ball_energy {k Q R : ℝ} (hR : R ≠ 0) :
    ∫ r in (0 : ℝ)..R, k * Q * r ^ 2 / R ^ 3 * (3 * Q * r ^ 2 / R ^ 3) =
      3 / 5 * (k * Q ^ 2 / R) := by
  have e : ∀ r : ℝ, k * Q * r ^ 2 / R ^ 3 * (3 * Q * r ^ 2 / R ^ 3) =
      3 * k * Q ^ 2 / R ^ 6 * r ^ 4 := fun r => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

/-- **Derivation (Poisson's equation).** For any function `V` of `x`, `y` and `z`, let the
field have the parts `-∂V/∂x`, `-∂V/∂y` and `-∂V/∂z`. Then `∇·E = ρ / ε₀` holds exactly when
`∂²V/∂x² + ∂²V/∂y² + ∂²V/∂z² = -ρ / ε₀`. -/
@[book "der:pot-poisson"]
theorem pot_poisson {V : ℝ → ℝ → ℝ → ℝ} {ρ ε₀ x y z : ℝ} :
    deriv (fun x => -deriv (fun x => V x y z) x) x +
          deriv (fun y => -deriv (fun y => V x y z) y) y +
          deriv (fun z => -deriv (fun z => V x y z) z) z = ρ / ε₀ ↔
      deriv (deriv fun x => V x y z) x + deriv (deriv fun y => V x y z) y +
          deriv (deriv fun z => V x y z) z = -(ρ / ε₀) := by
  have key : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun s => -g s) t = -deriv g t := fun g t => deriv.neg
  rw [key (deriv fun x => V x y z), key (deriv fun y => V x y z), key (deriv fun z => V x y z)]
  constructor <;> intro h <;> linarith

end Physics3.E1
