/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core

/-!
# E1 Chapter 2: The electric field

This module states and proves the Lean boxes of Chapter 2 of the volume E1.

* On the axis of a dipole, `k q / (z - d/2)² - k q / (z + d/2)² = 2 k q z d / (z² - d²/4)²`, and
  this is `2 k p / z³` times a factor that tends to `1` far away.
* On the bisector, the two fields give `2 (k q / r²) (d/2) / r = k p / r³` with
  `r = √(y² + d²/4)`, and this is `k p / y³` times a factor that tends to `1` far away.
* The field of a rod of length `L` on its bisector, the integral of `k λ x / r³` from `-L/2` to
  `L/2`, is `k λ L / (x √(x² + L²/4))`.
* On the axis of a ring, the parts across the axis add to zero, and the parts along the axis add
  to `k Q z / r³`.
* On the axis of a disc, the integral of the rings is `2π k σ (1 - z / √(z² + R²))`.
* A charge in a uniform field moves on the parabola `y = q E x² / (2 m v₀²)`, and leaves plates of
  length `l` at the angle with `tan θ = q E l / (m v₀²)`.
* The torque on a dipole in a uniform field is `p E sin θ`, and as a vector it is `p × E`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Filter Topology Matrix

/-- For any `c`, `z² / (z² - c)` tends to `1` as `z` tends to `∞`. -/
theorem tendsto_sq_div_sq_sub (c : ℝ) :
    Tendsto (fun z : ℝ => z ^ 2 / (z ^ 2 - c)) atTop (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => (1 - c / z ^ 2)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).inv₀
      (by norm_num)
  rw [sub_zero, inv_one] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ne_atTop 0] with z hz
  rw [one_sub_div (pow_ne_zero 2 hz), inv_div]

/-- **Derivation (the field on the axis of a dipole).** Let `z ≠ 0`, `z - d/2 ≠ 0` and
`z + d/2 ≠ 0`. The two charges give `k q / (z - d/2)² - k q / (z + d/2)²`, and this is exactly
`2 k q z d / (z² - d²/4)²`. It is `2 k p / z³`, with `p = q d`, times the factor
`(z² / (z² - d²/4))²`, and this factor tends to `1` as `z` tends to `∞`. -/
@[book "der:efl-dipole-axis"]
theorem efl_dipole_axis {k q d z : ℝ} (hz : z ≠ 0) (h₁ : z - d / 2 ≠ 0) (h₂ : z + d / 2 ≠ 0) :
    k * q / (z - d / 2) ^ 2 - k * q / (z + d / 2) ^ 2 =
        2 * k * q * z * d / (z ^ 2 - d ^ 2 / 4) ^ 2 ∧
      2 * k * q * z * d / (z ^ 2 - d ^ 2 / 4) ^ 2 =
        2 * k * (q * d) / z ^ 3 * (z ^ 2 / (z ^ 2 - d ^ 2 / 4)) ^ 2 ∧
      Tendsto (fun z : ℝ => (z ^ 2 / (z ^ 2 - d ^ 2 / 4)) ^ 2) atTop (𝓝 1) := by
  have h₃ : z ^ 2 - d ^ 2 / 4 ≠ 0 := by
    intro h
    exact mul_ne_zero h₁ h₂ (by linear_combination h)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_sub_div _ _ (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂),
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)) (pow_ne_zero 2 h₃)]
    ring
  · rw [div_pow, div_mul_div_comm,
      div_eq_div_iff (pow_ne_zero 2 h₃) (mul_ne_zero (pow_ne_zero 3 hz) (pow_ne_zero 2 h₃))]
    ring
  · have h := (tendsto_sq_div_sq_sub (d ^ 2 / 4)).pow 2
    rwa [one_pow] at h

/-- **Derivation (the field on the bisector of a dipole).** Let `y ≠ 0` and
`r = √(y² + d²/4)`. The parts along the axis of the two fields add to
`2 (k q / r²) ((d/2) / r) = k p / r³`, with `p = q d`. This is `k p / y³` times the factor
`(y / r)³`, and this factor tends to `1` as `y` tends to `∞`. -/
@[book "der:efl-dipole-bisector"]
theorem efl_dipole_bisector {k q d y : ℝ} (hy : y ≠ 0) :
    2 * (k * q / √(y ^ 2 + d ^ 2 / 4) ^ 2) * (d / 2 / √(y ^ 2 + d ^ 2 / 4)) =
        k * (q * d) / √(y ^ 2 + d ^ 2 / 4) ^ 3 ∧
      k * (q * d) / √(y ^ 2 + d ^ 2 / 4) ^ 3 =
        k * (q * d) / y ^ 3 * (y / √(y ^ 2 + d ^ 2 / 4)) ^ 3 ∧
      Tendsto (fun y : ℝ => (y / √(y ^ 2 + d ^ 2 / 4)) ^ 3) atTop (𝓝 1) := by
  have hr : √(y ^ 2 + d ^ 2 / 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · rw [div_pow, div_mul_div_comm,
      div_eq_div_iff (pow_ne_zero 3 hr) (mul_ne_zero (pow_ne_zero 3 hy) (pow_ne_zero 3 hr))]
    ring
  · have h := ((tendsto_sq_div_sq_sub (-(d ^ 2 / 4))).sqrt).pow 3
    rw [Real.sqrt_one, one_pow] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [sub_neg_eq_add, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hy.le]

/-- **Derivation (the field of a rod on its bisector).** Let `x > 0`. The integral of
`k λ x / r³`, with `r = √(x² + y²)`, from `y = -L/2` to `y = L/2` is
`k λ L / (x √(x² + L²/4))`. The antiderivative is `k λ x · y / (x² r)`. -/
@[book "der:efl-rod"]
theorem efl_rod {k lam x L : ℝ} (hx : 0 < x) :
    ∫ y in (-(L / 2))..(L / 2), k * lam * x / √(x ^ 2 + y ^ 2) ^ 3 =
      k * lam * L / (x * √(x ^ 2 + L ^ 2 / 4)) := by
  have hs : ∀ y, 0 < x ^ 2 + y ^ 2 := fun y => by positivity
  have hd : ∀ y, HasDerivAt (fun y => x ^ 2 + y ^ 2) (2 * y) y := fun y => by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hF : ∀ y, HasDerivAt (fun y => k * lam * x * (y / (x ^ 2 * √(x ^ 2 + y ^ 2))))
      (k * lam * x / √(x ^ 2 + y ^ 2) ^ 3) y := fun y => by
    have hr : √(x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs y)).ne'
    have hr2 : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (hs y).le
    have h := ((hasDerivAt_id' y).div (((hd y).sqrt (hs y).ne').const_mul (x ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hx.ne') hr)).const_mul (k * lam * x)
    convert h using 1
    field_simp
    linear_combination (-(k * lam)) * hr2
  have hc : Continuous fun y => k * lam * x / √(x ^ 2 + y ^ 2) ^ 3 :=
    continuous_const.div ((continuous_const.add (continuous_pow 2)).sqrt.pow 3)
      fun y => pow_ne_zero 3 (Real.sqrt_pos.2 (hs y)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hc.intervalIntegrable _ _)]
  have e : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
  simp only [neg_sq, e]
  have hr : √(x ^ 2 + L ^ 2 / 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

/-- **Derivation (the field on the axis of a ring).** Let `R ≠ 0`, and let the charge `Q` lie
evenly on the ring, with the charge `Q / (2π)` per unit of angle. A piece at the angle `θ` is at
the distance `r = √(z² + R²)` from the point. Over the ring, the parts of its field across the
axis, `k (Q / 2π) / r² · (R / r)` times `cos θ` and `sin θ`, add to zero, and the parts along the
axis, `k (Q / 2π) / r² · (z / r)`, add to `k Q z / r³`. -/
@[book "der:efl-ring"]
theorem efl_ring {k Q z R : ℝ} (hR : R ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π,
        k * (Q / (2 * π)) / √(z ^ 2 + R ^ 2) ^ 2 * (R / √(z ^ 2 + R ^ 2)) * cos θ = 0 ∧
      ∫ θ in (0 : ℝ)..2 * π,
        k * (Q / (2 * π)) / √(z ^ 2 + R ^ 2) ^ 2 * (R / √(z ^ 2 + R ^ 2)) * sin θ = 0 ∧
      ∫ _ in (0 : ℝ)..2 * π, k * (Q / (2 * π)) / √(z ^ 2 + R ^ 2) ^ 2 * (z / √(z ^ 2 + R ^ 2)) =
        k * Q * z / √(z ^ 2 + R ^ 2) ^ 3 := by
  have hr : √(z ^ 2 + R ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_zero,
      mul_zero]
  · rw [intervalIntegral.integral_const_mul, integral_sin, cos_two_pi, cos_zero, sub_self,
      mul_zero]
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp

/-- **Derivation (the field on the axis of a disc).** Let `z > 0`. The ring of radius `s` gives
`2π k σ z s / (z² + s²)^{3/2}`, and the integral from `s = 0` to `s = R` is
`2π k σ (1 - z / √(z² + R²))`. The antiderivative is `-2π k σ z / √(z² + s²)`. With
`k = 1 / (4π ε₀)`, `2π k = 1 / (2 ε₀)`. -/
@[book "der:efl-disc"]
theorem efl_disc {k σ z R : ℝ} (hz : 0 < z) :
    ∫ s in (0 : ℝ)..R, 2 * π * k * σ * z * s / √(z ^ 2 + s ^ 2) ^ 3 =
        2 * π * k * σ * (1 - z / √(z ^ 2 + R ^ 2)) ∧
      ∀ {ε₀ : ℝ}, ε₀ ≠ 0 → 2 * π * (1 / (4 * π * ε₀)) = 1 / (2 * ε₀) := by
  have hs : ∀ s, 0 < z ^ 2 + s ^ 2 := fun s => by positivity
  have hd : ∀ s, HasDerivAt (fun s => z ^ 2 + s ^ 2) (2 * s) s := fun s => by
    simpa using (hasDerivAt_pow 2 s).const_add (z ^ 2)
  have hF : ∀ s, HasDerivAt (fun s => -(2 * π * k * σ * z) * (√(z ^ 2 + s ^ 2))⁻¹)
      (2 * π * k * σ * z * s / √(z ^ 2 + s ^ 2) ^ 3) s := fun s => by
    have hr : √(z ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs s)).ne'
    have h := (((hd s).sqrt (hs s).ne').inv hr).const_mul (-(2 * π * k * σ * z))
    convert h using 1
    field_simp
  have hc : Continuous fun s => 2 * π * k * σ * z * s / √(z ^ 2 + s ^ 2) ^ 3 :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_pow 2)).sqrt.pow 3)
      fun s => pow_ne_zero 3 (Real.sqrt_pos.2 (hs s)).ne'
  refine ⟨?_, fun {ε₀} hε => ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (hc.intervalIntegrable _ _)]
    have hr : √(z ^ 2 + R ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs R)).ne'
    rw [show z ^ 2 + (0 : ℝ) ^ 2 = z ^ 2 by ring, Real.sqrt_sq hz.le]
    field_simp
    ring
  · field_simp
    ring

/-- **Derivation (the path of a charge in a uniform field).** Let `m ≠ 0` and `v₀ ≠ 0`. The
motion `x = v₀ t`, `y = q E t² / (2m)` has the velocities `v₀` and `q E t / m` and the
accelerations `0` and `q E / m`, so `m ẍ = 0` and `m ÿ = q E`. With `t = x / v₀`,
`y = q E x² / (2 m v₀²)`. At `t = l / v₀` the sideways speed is `v_y = q E l / (m v₀)`, and
`v_y / v₀ = q E l / (m v₀²)`. -/
@[book "der:efl-parabola"]
theorem efl_parabola {q E m v₀ l : ℝ} (hm : m ≠ 0) (hv : v₀ ≠ 0) :
    (∀ t, HasDerivAt (fun t => v₀ * t) v₀ t) ∧
      (∀ t, HasDerivAt (fun t => q * E * t ^ 2 / (2 * m)) (q * E * t / m) t) ∧
      (∀ t, HasDerivAt (fun t => q * E * t / m) (q * E / m) t) ∧ m * (q * E / m) = q * E ∧
      (∀ x, q * E * (x / v₀) ^ 2 / (2 * m) = q * E / (2 * m * v₀ ^ 2) * x ^ 2) ∧
      q * E * (l / v₀) / m / v₀ = q * E * l / (m * v₀ ^ 2) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, fun x => ?_, ?_⟩
  · simpa using (hasDerivAt_id' t).const_mul v₀
  · convert ((hasDerivAt_pow 2 t).const_mul (q * E)).div_const (2 * m) using 1
    field_simp
    ring
  · simpa using ((hasDerivAt_id' t).const_mul (q * E)).div_const m
  · field_simp
  · field_simp
  · field_simp

/-- **Derivation (the torque on a dipole).** Two forces of the size `q E`, each with the lever
arm `(d/2) sin θ`, give the torque `p E sin θ`, with `p = q d`. As vectors: the charge `q` at
`(d/2) u` feels `q E`, and the charge `-q` at `-(d/2) u` feels `-q E`, so the total torque is
`(q d) u × E = p × E`. For `p` at the angle `θ` to `E` in a plane, `p × E` is normal to the plane
with the size `p E sin θ`. -/
@[book "der:efl-dipole-torque"]
theorem efl_dipole_torque (q d E θ : ℝ) (u F : Fin 3 → ℝ) :
    2 * (q * E) * (d / 2 * sin θ) = q * d * E * sin θ ∧
      ((d / 2) • u) ⨯₃ (q • F) + (-(d / 2) • u) ⨯₃ (-q • F) = (q * d) • (u ⨯₃ F) ∧
      ((q * d) • ![cos θ, sin θ, 0]) ⨯₃ ![E, 0, 0] = ![0, 0, -(q * d * E * sin θ)] := by
  refine ⟨by ring, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  · ext i
    fin_cases i <;> simp [cross_apply]
    ring

end Physics3.E1
