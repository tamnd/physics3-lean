/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.Core

/-!
# M2 Chapter 11: Waves in space

This module states and proves the Lean boxes of Chapter 11 of the volume M2.

* The modes `z_mn = A sin (m π x / L_x) sin (n π y / L_y) cos (ω_mn t)` of a rectangular membrane,
  with `ω_mn = v π √((m / L_x)² + (n / L_y)²)` and `v² = S / σ`, solve the wave equation
  `σ ∂²z/∂t² = S (∂²z/∂x² + ∂²z/∂y²)` and are zero on the four edges.
* For each function `f` with two derivatives, the spherical wave `ψ = f(r - v t) / r` solves the
  wave equation `∂²ψ/∂t² = v² ∇²ψ` in three dimensions at each point with `r > 0`.
* The crests from a moving source reach a moving observer at the times
  `t_n = (D + n T (v - v_src)) / (v + v_obs)`, so the observer measures the frequency
  `f' = f (v + v_obs) / (v - v_src)`.

The partial derivatives are `deriv` of the function of one coordinate, with the other coordinates
fixed. Each declaration that carries a statement of the book has the attribute `@[book "<label>"]`
with the label of the book.
-/

namespace Physics3.M2

open Real

/-! ### The modes of a rectangular membrane -/

/-- The second derivative of `s ↦ a sin (c s)` is `-c² a sin (c s)`. -/
theorem deriv_deriv_mul_sin (a c s : ℝ) :
    deriv (fun s => deriv (fun s => a * sin (c * s)) s) s = -c ^ 2 * (a * sin (c * s)) := by
  have e : ∀ s, deriv (fun s => a * sin (c * s)) s = a * c * cos (c * s) := fun s =>
    ((((hasDerivAt_id' s).const_mul c).sin.const_mul a).congr_deriv (by ring)).deriv
  simp only [e]
  exact ((((hasDerivAt_id' s).const_mul c).cos.const_mul (a * c)).congr_deriv (by ring)).deriv

/-- The second derivative of `s ↦ a cos (c s)` is `-c² a cos (c s)`. -/
theorem deriv_deriv_mul_cos (a c s : ℝ) :
    deriv (fun s => deriv (fun s => a * cos (c * s)) s) s = -c ^ 2 * (a * cos (c * s)) := by
  have e : ∀ s, deriv (fun s => a * cos (c * s)) s = -(a * c) * sin (c * s) := fun s =>
    ((((hasDerivAt_id' s).const_mul c).cos.const_mul a).congr_deriv (by ring)).deriv
  simp only [e]
  exact ((((hasDerivAt_id' s).const_mul c).sin.const_mul (-(a * c))).congr_deriv (by ring)).deriv

/-- The angular frequency `ω_mn = v π √((m / L_x)² + (n / L_y)²)` of the mode `(m, n)` of a
rectangular membrane with the sides `L_x` and `L_y` and the wave speed `v`. -/
noncomputable def rectFrequency (v Lx Ly : ℝ) (m n : ℕ) : ℝ :=
  v * π * √((m / Lx) ^ 2 + (n / Ly) ^ 2)

/-- The mode `z_mn = A sin (m π x / L_x) sin (n π y / L_y) cos (ω_mn t)` of a rectangular
membrane, with `ω_mn = rectFrequency v Lx Ly m n`. -/
noncomputable def rectMode (A v Lx Ly : ℝ) (m n : ℕ) (x y t : ℝ) : ℝ :=
  A * sin (m * π / Lx * x) * sin (n * π / Ly * y) * cos (rectFrequency v Lx Ly m n * t)

/-- **Derivation (the modes of a rectangular membrane).** Let `σ ≠ 0`, `v² = S / σ`, `L_x ≠ 0`
and `L_y ≠ 0`. For each `m` and `n`, the mode
`z_mn = A sin (m π x / L_x) sin (n π y / L_y) cos (ω_mn t)`, with
`ω_mn = v π √((m / L_x)² + (n / L_y)²)`, solves the wave equation of the membrane
`σ ∂²z/∂t² = S (∂²z/∂x² + ∂²z/∂y²)` at each point and each time, and it is zero on the edges
`x = 0`, `x = L_x`, `y = 0` and `y = L_y`. -/
@[book "der:wsp-rect-modes"]
theorem wsp_rect_modes {σ S v A Lx Ly : ℝ} (hσ : σ ≠ 0) (hv : v ^ 2 = S / σ) (hLx : Lx ≠ 0)
    (hLy : Ly ≠ 0) (m n : ℕ) :
    (∀ x y t, σ * deriv (fun t => deriv (fun t => rectMode A v Lx Ly m n x y t) t) t =
        S * (deriv (fun x => deriv (fun x => rectMode A v Lx Ly m n x y t) x) x +
          deriv (fun y => deriv (fun y => rectMode A v Lx Ly m n x y t) y) y)) ∧
      (∀ y t, rectMode A v Lx Ly m n 0 y t = 0) ∧ (∀ y t, rectMode A v Lx Ly m n Lx y t = 0) ∧
      (∀ x t, rectMode A v Lx Ly m n x 0 t = 0) ∧ (∀ x t, rectMode A v Lx Ly m n x Ly t = 0) := by
  refine ⟨fun x y t => ?_, fun y t => ?_, fun y t => ?_, fun x t => ?_, fun x t => ?_⟩
  · obtain ⟨ω, hωdef⟩ : ∃ ω, ω = rectFrequency v Lx Ly m n := ⟨_, rfl⟩
    have hω : ω ^ 2 = v ^ 2 * π ^ 2 * ((m / Lx) ^ 2 + (n / Ly) ^ 2) := by
      rw [hωdef, rectFrequency, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hS : S = σ * v ^ 2 := by
      rw [hv]
      field_simp
    have et : (fun t => rectMode A v Lx Ly m n x y t) =
        fun s => A * sin (m * π / Lx * x) * sin (n * π / Ly * y) * cos (ω * s) := by
      funext s
      rw [rectMode, ← hωdef]
    have ex : (fun x => rectMode A v Lx Ly m n x y t) =
        fun s => A * sin (n * π / Ly * y) * cos (ω * t) * sin (m * π / Lx * s) := by
      funext s
      rw [rectMode, ← hωdef]
      ring
    have ey : (fun y => rectMode A v Lx Ly m n x y t) =
        fun s => A * sin (m * π / Lx * x) * cos (ω * t) * sin (n * π / Ly * s) := by
      funext s
      rw [rectMode, ← hωdef]
      ring
    rw [et, ex, ey, deriv_deriv_mul_cos, deriv_deriv_mul_sin, deriv_deriv_mul_sin]
    linear_combination (-σ * (A * sin (m * π / Lx * x) * sin (n * π / Ly * y) * cos (ω * t))) * hω +
      (A * sin (m * π / Lx * x) * sin (n * π / Ly * y) * cos (ω * t) * π ^ 2 *
        ((m / Lx) ^ 2 + (n / Ly) ^ 2)) * hS
  · rw [rectMode, mul_zero, sin_zero]
    ring
  · rw [rectMode, div_mul_cancel₀ _ hLx, sin_nat_mul_pi]
    ring
  · rw [rectMode, mul_zero, sin_zero]
    ring
  · rw [rectMode, div_mul_cancel₀ _ hLy, sin_nat_mul_pi]
    ring

/-! ### The spherical wave -/

/-- Let `G` have the derivative `G'` and `G'` the derivative `G''` at each `r > 0`. If
`x² + c > 0`, then the second derivative of `x ↦ G(√(x² + c))` at `x` is
`G''(ρ) (x / ρ)² + G'(ρ) c / ρ³` with `ρ = √(x² + c)`. With `c = y² + z²` this is the term of the
Laplacian of a radial function that comes from the coordinate `x`. -/
theorem deriv_deriv_comp_sqrt {G G' G'' : ℝ → ℝ} (hG : ∀ r, 0 < r → HasDerivAt G (G' r) r)
    (hG' : ∀ r, 0 < r → HasDerivAt G' (G'' r) r) {c x : ℝ} (hx : 0 < x ^ 2 + c) :
    deriv (fun s => deriv (fun s => G (√(s ^ 2 + c))) s) x =
      G'' (√(x ^ 2 + c)) * (x / √(x ^ 2 + c)) ^ 2 + G' (√(x ^ 2 + c)) * (c / √(x ^ 2 + c) ^ 3) := by
  have hρ : ∀ s, 0 < s ^ 2 + c → HasDerivAt (fun s => √(s ^ 2 + c)) (s / √(s ^ 2 + c)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s => s ^ 2 + c) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const c
    have h := h2.sqrt hs.ne'
    rwa [mul_div_mul_left _ _ two_ne_zero] at h
  have hd : ∀ s, 0 < s ^ 2 + c →
      HasDerivAt (fun s => G (√(s ^ 2 + c))) (G' (√(s ^ 2 + c)) * (s / √(s ^ 2 + c))) s :=
    fun s hs => (hG _ (Real.sqrt_pos.mpr hs)).comp s (hρ s hs)
  have hev : deriv (fun s => G (√(s ^ 2 + c))) =ᶠ[nhds x]
      fun s => G' (√(s ^ 2 + c)) * (s / √(s ^ 2 + c)) := by
    have ho : IsOpen {s : ℝ | 0 < s ^ 2 + c} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hx] with s hs
    exact (hd s hs).deriv
  have hpos : 0 < √(x ^ 2 + c) := Real.sqrt_pos.mpr hx
  have h1 : HasDerivAt (fun s => G' (√(s ^ 2 + c))) (G'' (√(x ^ 2 + c)) * (x / √(x ^ 2 + c))) x :=
    (hG' _ hpos).comp x (hρ x hx)
  have h2 : HasDerivAt (fun s => s / √(s ^ 2 + c))
      ((1 * √(x ^ 2 + c) - x * (x / √(x ^ 2 + c))) / √(x ^ 2 + c) ^ 2) x :=
    (hasDerivAt_id' x).div (hρ x hx) hpos.ne'
  rw [Filter.EventuallyEq.deriv_eq hev]
  refine (h1.mul h2).deriv.trans ?_
  have hsq : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt hx.le
  have hx' : x / √(x ^ 2 + c) * √(x ^ 2 + c) = x := div_mul_cancel₀ x hpos.ne'
  have e : (1 * √(x ^ 2 + c) - x * (x / √(x ^ 2 + c))) / √(x ^ 2 + c) ^ 2 =
      c / √(x ^ 2 + c) ^ 3 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination √(x ^ 2 + c) ^ 2 * hsq - x * √(x ^ 2 + c) ^ 2 * hx'
  rw [e]
  ring

/-- The three terms of the Laplacian of a radial function add up to `A + 2 B / R` when
`R² = x² + y² + z²`. -/
theorem laplacian_radial_sum {x y z R : ℝ} (hR : R ≠ 0) (h : R ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (A B : ℝ) :
    A * (x / R) ^ 2 + B * ((y ^ 2 + z ^ 2) / R ^ 3) +
      (A * (y / R) ^ 2 + B * ((x ^ 2 + z ^ 2) / R ^ 3)) +
      (A * (z / R) ^ 2 + B * ((x ^ 2 + y ^ 2) / R ^ 3)) = A + 2 * B / R := by
  have hw : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  linear_combination (-(A * R⁻¹ ^ 2) - 2 * B * R⁻¹ ^ 3) * h + (A + 2 * B * R⁻¹) * (R * R⁻¹ + 1) * hw

/-- The spherical wave `ψ(x, y, z, t) = f(r - v t) / r` with `r = √(x² + y² + z²)`. -/
noncomputable def sphericalWave (f : ℝ → ℝ) (v x y z t : ℝ) : ℝ :=
  f (√(x ^ 2 + y ^ 2 + z ^ 2) - v * t) / √(x ^ 2 + y ^ 2 + z ^ 2)

/-- **Derivation (the spherical wave).** Let `f` have the derivative `f'` and `f'` the derivative
`f''` at each point. At each point with `r = √(x² + y² + z²) > 0`, the spherical wave
`ψ = f(r - v t) / r` solves the wave equation in three dimensions,
`∂²ψ/∂t² = v² (∂²ψ/∂x² + ∂²ψ/∂y² + ∂²ψ/∂z²)`. -/
@[book "der:wsp-spherical-wave"]
theorem wsp_spherical_wave {f f' f'' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s) (v : ℝ) {x y z : ℝ} (h : 0 < x ^ 2 + y ^ 2 + z ^ 2)
    (t : ℝ) :
    deriv (fun t => deriv (fun t => sphericalWave f v x y z t) t) t =
      v ^ 2 * (deriv (fun x => deriv (fun x => sphericalWave f v x y z t) x) x +
        deriv (fun y => deriv (fun y => sphericalWave f v x y z t) y) y +
        deriv (fun z => deriv (fun z => sphericalWave f v x y z t) z) z) := by
  have hR : 0 < √(x ^ 2 + y ^ 2 + z ^ 2) := Real.sqrt_pos.mpr h
  have hR2 : √(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt h.le
  -- The radial function `G(r) = f(r - v t) / r` and its two derivatives.
  have hG : ∀ r, 0 < r → HasDerivAt (fun r => f (r - v * t) / r)
      (f' (r - v * t) / r - f (r - v * t) / r ^ 2) r := fun r hr =>
    (((hf _).comp_sub_const r (v * t)).div (hasDerivAt_id' r) hr.ne').congr_deriv
      (by linear_combination (f' (r - v * t) * r⁻¹) * mul_inv_cancel₀ hr.ne')
  have hG' : ∀ r, 0 < r → HasDerivAt (fun r => f' (r - v * t) / r - f (r - v * t) / r ^ 2)
      (f'' (r - v * t) / r - 2 * f' (r - v * t) / r ^ 2 + 2 * f (r - v * t) / r ^ 3) r := by
    intro r hr
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h1 := ((hf' _).comp_sub_const r (v * t)).div (hasDerivAt_id' r) hr.ne'
    have h2 := ((hf _).comp_sub_const r (v * t)).div hp (pow_ne_zero 2 hr.ne')
    refine (h1.sub h2).congr_deriv ?_
    linear_combination (f'' (r - v * t) * r⁻¹ + 2 * f (r - v * t) * r⁻¹ ^ 3 -
      f' (r - v * t) * r⁻¹ ^ 2 * (r * r⁻¹ + 1)) * mul_inv_cancel₀ hr.ne'
  -- The time derivatives.
  have ht : ∀ s, deriv (fun t => sphericalWave f v x y z t) s =
      -v * f' (√(x ^ 2 + y ^ 2 + z ^ 2) - v * s) / √(x ^ 2 + y ^ 2 + z ^ 2) := fun s =>
    ((((hf _).comp s (((hasDerivAt_id' s).const_mul v).const_sub _)).div_const
      (√(x ^ 2 + y ^ 2 + z ^ 2))).congr_deriv (by ring)).deriv
  have htt : HasDerivAt
      (fun t => -v * f' (√(x ^ 2 + y ^ 2 + z ^ 2) - v * t) / √(x ^ 2 + y ^ 2 + z ^ 2))
      (v ^ 2 * f'' (√(x ^ 2 + y ^ 2 + z ^ 2) - v * t) / √(x ^ 2 + y ^ 2 + z ^ 2)) t :=
    ((((hf' _).comp t (((hasDerivAt_id' t).const_mul v).const_sub _)).const_mul (-v)).div_const
      (√(x ^ 2 + y ^ 2 + z ^ 2))).congr_deriv (by ring)
  -- Each coordinate in turn, with the other two in the constant `c`.
  have ex : (fun x => sphericalWave f v x y z t) =
      fun s => f (√(s ^ 2 + (y ^ 2 + z ^ 2)) - v * t) / √(s ^ 2 + (y ^ 2 + z ^ 2)) := by
    funext s
    rw [sphericalWave, add_assoc]
  have ey : (fun y => sphericalWave f v x y z t) =
      fun s => f (√(s ^ 2 + (x ^ 2 + z ^ 2)) - v * t) / √(s ^ 2 + (x ^ 2 + z ^ 2)) := by
    funext s
    rw [sphericalWave, add_comm (x ^ 2) (s ^ 2), add_assoc]
  have ez : (fun z => sphericalWave f v x y z t) =
      fun s => f (√(s ^ 2 + (x ^ 2 + y ^ 2)) - v * t) / √(s ^ 2 + (x ^ 2 + y ^ 2)) := by
    funext s
    rw [sphericalWave, add_comm (x ^ 2 + y ^ 2) (s ^ 2)]
  simp only [ht]
  rw [htt.deriv, ex, ey, ez, deriv_deriv_comp_sqrt hG hG' (by linarith),
    deriv_deriv_comp_sqrt hG hG' (by linarith), deriv_deriv_comp_sqrt hG hG' (by linarith),
    show x ^ 2 + (y ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring,
    show y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring,
    show z ^ 2 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring,
    laplacian_radial_sum hR.ne' hR2]
  ring

/-! ### The Doppler formula -/

/-- The time `t_n = (D + n T (v - v_src)) / (v + v_obs)` at which the crest number `n` reaches the
observer. The source sends a crest each period `T` and moves at `v_src`; the observer starts at the
distance `D` and moves toward the source at `v_obs`; the crests move at `v`. -/
noncomputable def crestArrival (D T v vSrc vObs : ℝ) (n : ℕ) : ℝ :=
  (D + n * T * (v - vSrc)) / (v + vObs)

/-- **Derivation (the Doppler formula from counting crests).** Let `T > 0`, `|v_src| < v` and
`v_obs > -v`. The crest number `n` meets the observer exactly at the time
`t_n = (D + n T (v - v_src)) / (v + v_obs)`. The time between two crests at the observer is
`T (v - v_src) / (v + v_obs) > 0`, the same for each `n`, and its inverse is the frequency
`f' = f (v + v_obs) / (v - v_src)` with `f = 1 / T`. -/
@[book "der:wsp-doppler"]
theorem wsp_doppler {D T v vSrc vObs : ℝ} (hT : 0 < T) (hs : |vSrc| < v) (ho : -v < vObs) :
    (∀ n : ℕ, ∀ t, vSrc * (n * T) + v * (t - n * T) = D - vObs * t ↔
        t = crestArrival D T v vSrc vObs n) ∧
      (∀ n : ℕ, crestArrival D T v vSrc vObs (n + 1) - crestArrival D T v vSrc vObs n =
        T * (v - vSrc) / (v + vObs)) ∧
      0 < T * (v - vSrc) / (v + vObs) ∧
      1 / (T * (v - vSrc) / (v + vObs)) = 1 / T * ((v + vObs) / (v - vSrc)) := by
  have hvo : 0 < v + vObs := by linarith
  have hvs : 0 < v - vSrc := by linarith [(abs_lt.mp hs).2]
  refine ⟨fun n t => ⟨fun h => ?_, fun h => ?_⟩, fun n => ?_, div_pos (mul_pos hT hvs) hvo, ?_⟩
  · rw [crestArrival, eq_div_iff hvo.ne']
    linear_combination h
  · have e : crestArrival D T v vSrc vObs n * (v + vObs) = D + n * T * (v - vSrc) :=
      div_mul_cancel₀ _ hvo.ne'
    rw [h]
    linear_combination e
  · simp only [crestArrival]
    push_cast
    ring
  · rw [one_div_div, div_mul_div_comm, one_mul]

end Physics3.M2
