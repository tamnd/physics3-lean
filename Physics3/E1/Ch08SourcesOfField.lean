/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core

/-!
# E1 Chapter 8: The sources of the magnetic field

This module states and proves the Lean boxes of Chapter 8 of the volume E1.

* The field of a straight piece of wire is `μ₀ I (sin β₂ - sin β₁) / (4π x)`, and for a long wire
  this tends to `μ₀ I / (2π r)`.
* On the axis of a circular loop, the parts of the field across the axis add to zero, and the
  parts along the axis add to `μ₀ I R² / (2 (R² + z²)^{3/2})`.
* Two parallel wires feel opposite forces, of size `μ₀ I₁ I₂ / (2π d)` per unit length.
* The circulation of the field of a long wire is `μ₀ I` round the wire and `0` on a curve that
  does not go round it.
* Ampère's law gives the field `μ₀ I r / (2π a²)` inside a thick wire and `μ₀ I / (2π r)`
  outside, and the field `μ₀ n I` inside a long solenoid.
* The circulation round a small square, divided by its area, tends to `∂F_y/∂x - ∂F_x/∂y`.
* The field `a × r / r³` of a current element has zero divergence away from the element.
* Two coaxial coils give the most uniform field at the centre when their distance is `R`, and the
  field there is `(4/5)^{3/2} μ₀ N I / R`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Filter Topology Matrix

/-- Let `x > 0`. The integral of `x / (x² + y²)^{3/2}` from `a` to `b` is
`b / (x √(x² + b²)) - a / (x √(x² + a²))`. -/
theorem integral_div_sqrt_pow_three {x : ℝ} (a b : ℝ) (hx : 0 < x) :
    ∫ y in a..b, x / √(x ^ 2 + y ^ 2) ^ 3 =
      b / (x * √(x ^ 2 + b ^ 2)) - a / (x * √(x ^ 2 + a ^ 2)) := by
  have hs : ∀ y, 0 < x ^ 2 + y ^ 2 := fun y => by positivity
  have hd : ∀ y, HasDerivAt (fun y => x ^ 2 + y ^ 2) (2 * y) y := fun y => by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hF : ∀ y, HasDerivAt (fun y => x * (y / (x ^ 2 * √(x ^ 2 + y ^ 2))))
      (x / √(x ^ 2 + y ^ 2) ^ 3) y := fun y => by
    have hr : √(x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs y)).ne'
    have hr2 : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (hs y).le
    have h := ((hasDerivAt_id' y).div (((hd y).sqrt (hs y).ne').const_mul (x ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hx.ne') hr)).const_mul x
    convert h using 1
    field_simp
    linear_combination (-1 : ℝ) * hr2
  have hc : Continuous fun y => x / √(x ^ 2 + y ^ 2) ^ 3 :=
    continuous_const.div ((continuous_const.add (continuous_pow 2)).sqrt.pow 3)
      fun y => pow_ne_zero 3 (Real.sqrt_pos.2 (hs y)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hc.intervalIntegrable _ _)]
  have ha : √(x ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs a)).ne'
  have hb : √(x ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs b)).ne'
  field_simp

/-- **Derivation (The field of a straight piece of wire).** Let `x > 0`. The sum of the fields of
the elements of the wire from `y₁` to `y₂` is `μ₀ I / (4π) ∫ x dy / (x² + y²)^{3/2}`, and this is
`μ₀ I (sin β₂ - sin β₁) / (4π x)` with `sin β = y / √(x² + y²)`. -/
@[book "der:bsv-finite-wire"]
theorem bsv_finite_wire {μ₀ I x : ℝ} (y₁ y₂ : ℝ) (hx : 0 < x) :
    μ₀ * I / (4 * π) * ∫ y in y₁..y₂, x / √(x ^ 2 + y ^ 2) ^ 3 =
      μ₀ * I / (4 * π * x) * (y₂ / √(x ^ 2 + y₂ ^ 2) - y₁ / √(x ^ 2 + y₁ ^ 2)) := by
  rw [integral_div_sqrt_pow_three y₁ y₂ hx]
  ring

/-- As `L` tends to `∞`, `L / √(x² + L²)` tends to `1`. -/
theorem tendsto_div_sqrt_sq_add_sq (x : ℝ) :
    Tendsto (fun L => L / √(x ^ 2 + L ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => x ^ 2 * L⁻¹ ^ 2 + 1) atTop (𝓝 (x ^ 2 * 0 ^ 2 + 1)) :=
    ((tendsto_inv_atTop_zero.pow 2).const_mul (x ^ 2)).add_const 1
  have h2 := (h1.sqrt.inv₀ (by norm_num))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    Real.sqrt_one, inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have e : x ^ 2 + L ^ 2 = L ^ 2 * (x ^ 2 * L⁻¹ ^ 2 + 1) := by
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  have hp : √(x ^ 2 * L⁻¹ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- **Derivation (The field of a long straight wire).** Let the wire go from `y₁ = -L` to
`y₂ = L`. As `L` tends to `∞`, the field `μ₀ I (sin β₂ - sin β₁) / (4π r)` tends to
`μ₀ I / (2π r)`. -/
@[book "der:bsv-long-wire"]
theorem bsv_long_wire (μ₀ I r : ℝ) :
    Tendsto (fun L => μ₀ * I / (4 * π * r) * (L / √(r ^ 2 + L ^ 2) - -L / √(r ^ 2 + (-L) ^ 2)))
      atTop (𝓝 (μ₀ * I / (2 * π * r))) := by
  have e : μ₀ * I / (2 * π * r) = μ₀ * I / (4 * π * r) * (2 * 1) := by ring
  rw [e]
  refine (((tendsto_div_sqrt_sq_add_sq r).const_mul 2).const_mul _).congr fun L => ?_
  rw [neg_sq]
  ring

/-- **Derivation (The field on the axis of a circular loop).** Let the element at the angle `φ`
have the length `R dφ`, at the distance `r = √(R² + z²)` from the point. Its field has the size
`μ₀ I R dφ / (4π r²)`. Over the loop, the parts across the axis, this size times `z / r` and
`cos φ` or `sin φ`, add to zero. The parts along the axis, this size times `R / r`, add to
`μ₀ I R² / (2 r³)`. -/
@[book "der:bsv-loop-axis"]
theorem bsv_loop_axis {μ₀ I R z : ℝ} (hR : R ≠ 0) :
    ∫ φ in (0 : ℝ)..2 * π,
        μ₀ / (4 * π) * (I * R) / √(R ^ 2 + z ^ 2) ^ 2 * (z / √(R ^ 2 + z ^ 2)) * cos φ = 0 ∧
      ∫ φ in (0 : ℝ)..2 * π,
        μ₀ / (4 * π) * (I * R) / √(R ^ 2 + z ^ 2) ^ 2 * (z / √(R ^ 2 + z ^ 2)) * sin φ = 0 ∧
      ∫ _ in (0 : ℝ)..2 * π, μ₀ / (4 * π) * (I * R) / √(R ^ 2 + z ^ 2) ^ 2 *
        (R / √(R ^ 2 + z ^ 2)) = μ₀ * I * R ^ 2 / (2 * √(R ^ 2 + z ^ 2) ^ 3) := by
  have hr : √(R ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_zero,
      mul_zero]
  · rw [intervalIntegral.integral_const_mul, integral_sin, cos_two_pi, cos_zero, sub_self,
      mul_zero]
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
    ring

/-- **Derivation (The force between two parallel wires).** Let wire 1 lie on the `z` axis and
wire 2 at `(d, 0, 0)`, with the currents along `+z`. The field of wire 1 at wire 2 is
`μ₀ I₁ / (2π d)` along `+y`, and the field of wire 2 at wire 1 is `μ₀ I₂ / (2π d)` along `-y`.
The force on a length `L` of wire 2 is `(-μ₀ I₁ I₂ L / (2π d), 0, 0)`, the force on wire 1 is
the opposite, and the force per unit length has the size `μ₀ I₁ I₂ / (2π d)`. -/
@[book "der:bsv-parallel-force"]
theorem bsv_parallel_force (μ₀ I₁ I₂ L d : ℝ) (hL : L ≠ 0) :
    ((I₂ * L) • ![(0 : ℝ), 0, 1]) ⨯₃ ((μ₀ * I₁ / (2 * π * d)) • ![(0 : ℝ), 1, 0]) =
        ![-(μ₀ * I₁ * I₂ * L / (2 * π * d)), 0, 0] ∧
      ((I₁ * L) • ![(0 : ℝ), 0, 1]) ⨯₃ ((-(μ₀ * I₂ / (2 * π * d))) • ![(0 : ℝ), 1, 0]) =
        -(((I₂ * L) • ![(0 : ℝ), 0, 1]) ⨯₃ ((μ₀ * I₁ / (2 * π * d)) • ![(0 : ℝ), 1, 0])) ∧
      I₂ * L * (μ₀ * I₁ / (2 * π * d)) / L = μ₀ * I₁ * I₂ / (2 * π * d) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [cross_apply]
    ring
  · ext i
    fin_cases i <;> simp [cross_apply]
    ring
  · rw [div_eq_iff hL]
    ring

/-- **Derivation (The circulation round a long wire).** On a circle of radius `r`, the field
`μ₀ I / (2π r)` times the length `2π r` is `μ₀ I`. On any curve with the polar angle `φ t`, the
step gives `B · dℓ = (μ₀ I / 2π) dφ`, and the integral is `μ₀ I / (2π)` times the change of
`φ`. Once round the wire, `φ` grows by `2π` and the circulation is `μ₀ I`. On a curve that does
not go round the wire, `φ` comes back to its start and the circulation is zero. -/
@[book "der:bsv-ampere-wire"]
theorem bsv_ampere_wire {μ₀ I r a b : ℝ} {φ φ' : ℝ → ℝ} (hr : r ≠ 0)
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hi : IntervalIntegrable φ' MeasureTheory.volume a b) :
    μ₀ * I / (2 * π * r) * (2 * π * r) = μ₀ * I ∧
      (φ b = φ a + 2 * π → ∫ t in a..b, μ₀ * I / (2 * π) * φ' t = μ₀ * I) ∧
      (φ b = φ a → ∫ t in a..b, μ₀ * I / (2 * π) * φ' t = 0) := by
  have hint : ∫ t in a..b, μ₀ * I / (2 * π) * φ' t = μ₀ * I / (2 * π) * (φ b - φ a) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hi]
  refine ⟨div_mul_cancel₀ _ (mul_ne_zero (by positivity) hr), fun h => ?_, fun h => ?_⟩
  · rw [hint, h, add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  · rw [hint, h, sub_self, mul_zero]

/-- **Derivation (The field inside and outside a thick wire).** Let `a ≠ 0` and `r ≠ 0`. The
current density `I / (π a²)` gives the current `I r² / a²` through the disc of radius `r`. A circle
of radius `r < a` with `B 2π r = μ₀ I r² / a²` has `B = μ₀ I r / (2π a²)`, and a circle of radius
`r ≥ a` with `B 2π r = μ₀ I` has `B = μ₀ I / (2π r)`. -/
@[book "der:bsv-thick-wire"]
theorem bsv_thick_wire {μ₀ I a r B : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) :
    I / (π * a ^ 2) * (π * r ^ 2) = I * r ^ 2 / a ^ 2 ∧
      (B * (2 * π * r) = μ₀ * (I * r ^ 2 / a ^ 2) → B = μ₀ * I * r / (2 * π * a ^ 2)) ∧
      (B * (2 * π * r) = μ₀ * I → B = μ₀ * I / (2 * π * r)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · field_simp
  · rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ hr
    calc r * (B * (2 * π * a ^ 2)) = a ^ 2 * (B * (2 * π * r)) := by ring
      _ = r * (μ₀ * I * r) := by
        rw [h]
        field_simp
  · rw [eq_div_iff (by positivity), h]

/-- **Derivation (The field inside a long solenoid).** Let the field outside be the same at every
distance and tend to zero far away. Then it is zero everywhere outside. A loop with the side `h`
inside goes round `n h` turns, and `B h = μ₀ n h I` gives `B = μ₀ n I`. -/
@[book "der:bsv-solenoid"]
theorem bsv_solenoid {μ₀ n I h B : ℝ} {Bout : ℝ → ℝ} (hh : h ≠ 0) (hc : ∀ r s, Bout r = Bout s)
    (hlim : Tendsto Bout atTop (𝓝 0)) (hB : B * h = μ₀ * (n * h) * I) :
    (∀ r, Bout r = 0) ∧ B = μ₀ * n * I := by
  refine ⟨fun r => tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hc r s) hlim, ?_⟩
  apply mul_right_cancel₀ hh
  rw [hB]
  ring

/-- **Derivation (The curl in Cartesian coordinates).** Take the square with the sides `h` and the
lower left corner at `(x, y)`, counterclockwise. The bottom, right, top and left sides give
`F_x(x, y) h`, `F_y(x + h, y) h`, `-F_x(x, y + h) h` and `-F_y(x, y) h`. The sum divided by the
area `h²` tends to `∂F_y/∂x - ∂F_x/∂y` as `h` tends to `0`. -/
@[book "der:bsv-curl-square"]
theorem bsv_curl_square {Fx Fy : ℝ → ℝ → ℝ} {x y ax ay : ℝ} (hx : HasDerivAt (fun t => Fy t y) ax x)
    (hy : HasDerivAt (fun t => Fx x t) ay y) :
    Tendsto (fun h => (Fx x y * h + Fy (x + h) y * h - Fx x (y + h) * h - Fy x y * h) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (ax - ay)) := by
  refine (hx.tendsto_slope_zero.sub hy.tendsto_slope_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Let `f t > 0`, and let `f` have the derivative `2 t` at `t`. Then `c / √(f s)³` has the
derivative `-3 t c / √(f t)⁵` at `t`. -/
theorem hasDerivAt_const_div_sqrt_pow_three {f : ℝ → ℝ} {t : ℝ} (c : ℝ)
    (hf : HasDerivAt f (2 * t) t) (h : 0 < f t) :
    HasDerivAt (fun s => c / √(f s) ^ 3) (-3 * t * c / √(f t) ^ 5) t := by
  have hr : √(f t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  convert (hasDerivAt_const t c).div ((hf.sqrt h.ne').pow 3) (pow_ne_zero 3 hr) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Derivation (The divergence of the magnetic field).** Let `r = √(x² + y² + z²) > 0`, let
`a` be a constant vector, and let `G = (x, y, z) / r³`. The parts of `a × G`,
`a₁ G_z - a₂ G_y`, `a₂ G_x - a₀ G_z` and `a₀ G_y - a₁ G_x`, have the derivatives along `x`, `y`
and `z` given here, and these add to `0`. So `∇ · (a × G) = 0` away from the origin. -/
@[book "der:bsv-div-b"]
theorem bsv_div_b (a : Fin 3 → ℝ) {x y z : ℝ} (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    HasDerivAt (fun s => a 1 * (z / √(s ^ 2 + y ^ 2 + z ^ 2) ^ 3) -
        a 2 * (y / √(s ^ 2 + y ^ 2 + z ^ 2) ^ 3))
      (a 1 * (-3 * x * z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 2 * (-3 * x * y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5)) x ∧
    HasDerivAt (fun s => a 2 * (x / √(x ^ 2 + s ^ 2 + z ^ 2) ^ 3) -
        a 0 * (z / √(x ^ 2 + s ^ 2 + z ^ 2) ^ 3))
      (a 2 * (-3 * y * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 0 * (-3 * y * z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5)) y ∧
    HasDerivAt (fun s => a 0 * (y / √(x ^ 2 + y ^ 2 + s ^ 2) ^ 3) -
        a 1 * (x / √(x ^ 2 + y ^ 2 + s ^ 2) ^ 3))
      (a 0 * (-3 * z * y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 1 * (-3 * z * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5)) z ∧
    a 1 * (-3 * x * z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 2 * (-3 * x * y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) +
      (a 2 * (-3 * y * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 0 * (-3 * y * z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5)) +
      (a 0 * (-3 * z * y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) -
        a 1 * (-3 * z * x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5)) = 0 := by
  have hx : HasDerivAt (fun s => s ^ 2 + y ^ 2 + z ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)
  have hy : HasDerivAt (fun s => x ^ 2 + s ^ 2 + z ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (z ^ 2)
  have hz : HasDerivAt (fun s => x ^ 2 + y ^ 2 + s ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (x ^ 2 + y ^ 2)
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact ((hasDerivAt_const_div_sqrt_pow_three z hx h).const_mul (a 1)).sub
      ((hasDerivAt_const_div_sqrt_pow_three y hx h).const_mul (a 2))
  · exact ((hasDerivAt_const_div_sqrt_pow_three x hy h).const_mul (a 2)).sub
      ((hasDerivAt_const_div_sqrt_pow_three z hy h).const_mul (a 0))
  · exact ((hasDerivAt_const_div_sqrt_pow_three y hz h).const_mul (a 0)).sub
      ((hasDerivAt_const_div_sqrt_pow_three x hz h).const_mul (a 1))

/-- Let `f t > 0`, and let `f` have the derivative `2 t` at `t`. Then `s / √(f s)⁵` has the
derivative `(√(f t)² - 5 t²) / √(f t)⁷` at `t`. -/
theorem hasDerivAt_div_sqrt_pow_five {f : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f (2 * t) t)
    (h : 0 < f t) :
    HasDerivAt (fun s => s / √(f s) ^ 5) ((√(f t) ^ 2 - 5 * t ^ 2) / √(f t) ^ 7) t := by
  have hr : √(f t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  convert (hasDerivAt_id' t).div ((hf.sqrt h.ne').pow 5) (pow_ne_zero 5 hr) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Derivation (The Helmholtz condition).** Let `R > 0` and `f u = 1 / (R² + u²)^{3/2}`. Then
`f' u = -3u / (R² + u²)^{5/2}` and `f'' u = 3 (4u² - R²) / (R² + u²)^{7/2}`. For `d > 0`,
`f'' (d/2) = 0` exactly when `d = R`. With `d = R`, the field at the centre,
`μ₀ N I R² / (R² + R²/4)^{3/2}`, is `(4/5)^{3/2} μ₀ N I / R`. -/
@[book "der:bsv-helmholtz"]
theorem bsv_helmholtz {R : ℝ} (hR : 0 < R) (u : ℝ) :
    HasDerivAt (fun s => 1 / √(R ^ 2 + s ^ 2) ^ 3) (-3 * u / √(R ^ 2 + u ^ 2) ^ 5) u ∧
      HasDerivAt (fun s => -3 * (s / √(R ^ 2 + s ^ 2) ^ 5))
        (3 * (4 * u ^ 2 - R ^ 2) / √(R ^ 2 + u ^ 2) ^ 7) u ∧
      (∀ d, 0 < d → (3 * (4 * (d / 2) ^ 2 - R ^ 2) / √(R ^ 2 + (d / 2) ^ 2) ^ 7 = 0 ↔ d = R)) ∧
      ∀ μ₀ N I : ℝ, μ₀ * N * I * R ^ 2 / √(R ^ 2 + (R / 2) ^ 2) ^ 3 =
        √(4 / 5) ^ 3 * (μ₀ * N * I / R) := by
  have hs : ∀ s, 0 < R ^ 2 + s ^ 2 := fun s => by positivity
  have hd : HasDerivAt (fun s => R ^ 2 + s ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (R ^ 2)
  refine ⟨?_, ?_, fun d hd0 => ?_, fun μ₀ N I => ?_⟩
  · convert hasDerivAt_const_div_sqrt_pow_three 1 hd (hs u) using 1
    ring
  · convert (hasDerivAt_div_sqrt_pow_five hd (hs u)).const_mul (-3) using 1
    rw [Real.sq_sqrt (hs u).le]
    ring
  · have hr : √(R ^ 2 + (d / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs _)).ne'
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 7 hr)]
    constructor
    · intro h
      have h2 : (d - R) * (d + R) = 0 := by linear_combination h / 3
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
    · rintro rfl
      ring
  · have e : √(R ^ 2 + (R / 2) ^ 2) = R / 2 * √5 := by
      rw [show R ^ 2 + (R / 2) ^ 2 = (R / 2) ^ 2 * 5 by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    have h4 : √(4 / 5 : ℝ) = 2 / √5 := by
      rw [Real.sqrt_div' 4 (by norm_num : (0 : ℝ) ≤ 5),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : √(5 : ℝ) ≠ 0 := by positivity
    rw [e, h4]
    field_simp

end Physics3.E1
