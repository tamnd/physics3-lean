/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Physics3.M2.Ch01Oscillator

/-!
# M2 Chapter 7: Travelling waves and energy

This module states and proves the Lean boxes of Chapter 7 of the volume M2.

* `√(1 + ε) ≤ 1 + ε / 2` with an error of at most `ε² / 8` for `ε ≥ 0`, and the kinetic and the
  potential energy per length of a wave `y = f(x - v t)` on a string are equal.
* For `y = f(x - v t)` the power `P = -F_T y_x y_t` is `v u`, and for `y = A cos(k x - ω t)` its
  mean over a period is `μ v ω² A² / 2`.
* For `y = f(x - v t)` the force `-F_T y_x` is `Z y_t`, with `Z = F_T / v = √(F_T μ) = μ v`.
* At a join, `w_r = R w_i` and `w_t = T w_i` with `R = (Z₁ - Z₂) / (Z₁ + Z₂)` and
  `T = 2 Z₁ / (Z₁ + Z₂)`, and `R² + (Z₂ / Z₁) T² = 1`.
* A layer with `Z₂ = √(Z₁ Z₃)` and `k₂ d = π / 2` makes the echoes add up to zero.

A wave on a string is `y(x, t) = f(x - v t)`, with the tension `F_T`, the mass per length `μ` and
`F_T = μ v²`. The partial derivatives are the derivatives of the functions `x ↦ y(x, t)` and
`t ↦ y(x, t)`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Real

/-- The partial derivatives of a wave `y(x, t) = f(x - v t)`: `y_x = f'(x - v t)` and
`y_t = -v f'(x - v t)`. -/
theorem hasDerivAt_travelling {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v x t : ℝ) :
    HasDerivAt (fun x => f (x - v * t)) (deriv f (x - v * t)) x ∧
      HasDerivAt (fun t => f (x - v * t)) (-v * deriv f (x - v * t)) t := by
  constructor
  · simpa [Function.comp_def] using
      (hf (x - v * t)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (v * t))
  · have h := (hf (x - v * t)).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul v).const_sub x)
    simp only [Function.comp_def, mul_one, mul_neg] at h
    convert h using 1
    ring

/-- **Derivation (the potential energy of a tilted piece).** For `ε ≥ 0`,
`√(1 + ε) ≤ 1 + ε / 2`, and the difference is at most `ε² / 8`. With the length
`ds = dx (1 + y_x² / 2)`, the work `F_T (ds - dx)` is `F_T y_x² dx / 2`. For a wave
`y = f(x - v t)` with `F_T = μ v²`, the kinetic energy `μ y_t² / 2` and the potential energy
`F_T y_x² / 2` per length are equal, at each point and time. -/
@[book "der:trw-energy"]
theorem trw_energy {ε : ℝ} (hε : 0 ≤ ε) (F_T yx dx : ℝ) :
    √(1 + ε) ≤ 1 + ε / 2 ∧ 1 + ε / 2 - √(1 + ε) ≤ ε ^ 2 / 8 ∧
      F_T * (dx * (1 + yx ^ 2 / 2) - dx) = F_T * yx ^ 2 / 2 * dx ∧
      ∀ {μ v : ℝ} {f : ℝ → ℝ}, Differentiable ℝ f → ∀ x t yx yt,
        HasDerivAt (fun x => f (x - v * t)) yx x → HasDerivAt (fun t => f (x - v * t)) yt t →
        μ * yt ^ 2 / 2 = μ * v ^ 2 * yx ^ 2 / 2 := by
  have h1 : (1 : ℝ) ≤ √(1 + ε) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + ε)
  have h2 : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, by ring, fun {μ v f} hf x t yx yt hx ht => ?_⟩
  · nlinarith [sq_nonneg (√(1 + ε) - 1)]
  · generalize √(1 + ε) = s at h1 h2 ⊢
    have hs : ε = s ^ 2 - 1 := by linarith
    subst hs
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 h1))
      (by linarith : (0 : ℝ) ≤ s + 3)]
  · obtain ⟨hx', ht'⟩ := hasDerivAt_travelling hf v x t
    rw [hx.unique hx', ht.unique ht']
    ring

/-- **Derivation (the power that crosses a point).** Let `F_T = μ v²` with `v ≠ 0`. For a wave
`y = f(x - v t)`, the power `P = -F_T y_x y_t` is `v u`, with the energy per length
`u = μ y_t² / 2 + F_T y_x² / 2`. For `y = A cos(k x - ω t)` with `k = ω / v` and `ω ≠ 0`,
`y_x = -k A sin(k x - ω t)` and `y_t = ω A sin(k x - ω t)`, and over one period, from any time
`t₀`, the mean of `P` is `μ v ω² A² / 2`. -/
@[book "der:trw-power"]
theorem trw_power {μ v F_T : ℝ} (hv : v ≠ 0) (hT : F_T = μ * v ^ 2) :
    (∀ {f : ℝ → ℝ}, Differentiable ℝ f → ∀ x t yx yt,
      HasDerivAt (fun x => f (x - v * t)) yx x → HasDerivAt (fun t => f (x - v * t)) yt t →
      -F_T * yx * yt = v * (μ * yt ^ 2 / 2 + F_T * yx ^ 2 / 2)) ∧
    ∀ {ω : ℝ}, ω ≠ 0 → ∀ A x t t₀,
      HasDerivAt (fun x => A * cos (ω / v * x - ω * t))
        (-(ω / v) * A * sin (ω / v * x - ω * t)) x ∧
      HasDerivAt (fun t => A * cos (ω / v * x - ω * t)) (ω * A * sin (ω / v * x - ω * t)) t ∧
      ω / (2 * π) * ∫ s in t₀..t₀ + 2 * π / ω,
        -F_T * (-(ω / v) * A * sin (ω / v * x - ω * s)) * (ω * A * sin (ω / v * x - ω * s)) =
        μ * v * ω ^ 2 * A ^ 2 / 2 := by
  refine ⟨fun {f} hf x t yx yt hx ht => ?_, fun {ω} hω A x t t₀ => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨hx', ht'⟩ := hasDerivAt_travelling hf v x t
    rw [hx.unique hx', ht.unique ht', hT]
    ring
  · convert (((hasDerivAt_id' x).const_mul (ω / v)).sub_const (ω * t)).cos.const_mul A using 1
    ring
  · convert (((hasDerivAt_id' t).const_mul ω).const_sub (ω / v * x)).cos.const_mul A using 1
    ring
  · have e : ∀ s, -F_T * (-(ω / v) * A * sin (ω / v * x - ω * s)) *
        (ω * A * sin (ω / v * x - ω * s)) = μ * v * ω ^ 2 * A ^ 2 * sin (ω * s - ω / v * x) ^ 2 :=
      fun s => by
        rw [← neg_sub (ω * s), sin_neg, hT]
        field_simp
    simp only [e]
    rw [intervalIntegral.integral_const_mul, mul_left_comm, (sho_means hω (ω / v * x) t₀).2]
    ring

/-- **Derivation (the force on the end of a string).** Let `μ > 0`, `v > 0` and `F_T = μ v²`.
For a wave `y = f(x - v t)` that moves to the right, the force `-F_T y_x` is `Z y_t` with
`Z = F_T / v`, at each point and time, and `F_T / v = √(F_T μ) = μ v`. -/
@[book "der:trw-impedance"]
theorem trw_impedance {μ v F_T : ℝ} (hμ : 0 < μ) (hv : 0 < v) (hT : F_T = μ * v ^ 2) :
    (∀ {f : ℝ → ℝ}, Differentiable ℝ f → ∀ x t yx yt,
      HasDerivAt (fun x => f (x - v * t)) yx x → HasDerivAt (fun t => f (x - v * t)) yt t →
      -F_T * yx = F_T / v * yt) ∧ F_T / v = √(F_T * μ) ∧ F_T / v = μ * v := by
  have hv' : v ≠ 0 := hv.ne'
  refine ⟨fun {f} hf x t yx yt hx ht => ?_, ?_, ?_⟩
  · obtain ⟨hx', ht'⟩ := hasDerivAt_travelling hf v x t
    rw [hx.unique hx', ht.unique ht', div_mul_eq_mul_div, eq_div_iff hv']
    ring
  · rw [hT, show μ * v ^ 2 * μ = (μ * v) ^ 2 by ring, Real.sqrt_sq (by positivity), div_eq_iff hv']
    ring
  · rw [hT, div_eq_iff hv']
    ring

/-- **Derivation (the conditions at a join).** Let `v₁`, `v₂` and `F_T` be positive, with
`Z₁ = F_T / v₁` and `Z₂ = F_T / v₂`. Equal heights give `w_i + w_r = w_t`, and equal slopes give
`-w_i / v₁ + w_r / v₁ = -w_t / v₂`. Then `Z₁ (w_i - w_r) = Z₂ w_t`, `w_r = R w_i` and
`w_t = T w_i` with `R = (Z₁ - Z₂) / (Z₁ + Z₂)` and `T = 2 Z₁ / (Z₁ + Z₂)`. Also `1 + R = T` and
`R² + (Z₂ / Z₁) T² = 1`. -/
@[book "der:trw-join"]
theorem trw_join {F_T v₁ v₂ Z₁ Z₂ wi wr wt : ℝ} (hT : 0 < F_T) (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (hZ₁ : Z₁ = F_T / v₁) (hZ₂ : Z₂ = F_T / v₂) (hw : wi + wr = wt)
    (hs : -(1 / v₁) * wi + 1 / v₁ * wr = -(1 / v₂) * wt) :
    Z₁ * (wi - wr) = Z₂ * wt ∧ wr = (Z₁ - Z₂) / (Z₁ + Z₂) * wi ∧
      wt = 2 * Z₁ / (Z₁ + Z₂) * wi ∧ 1 + (Z₁ - Z₂) / (Z₁ + Z₂) = 2 * Z₁ / (Z₁ + Z₂) ∧
      ((Z₁ - Z₂) / (Z₁ + Z₂)) ^ 2 + Z₂ / Z₁ * (2 * Z₁ / (Z₁ + Z₂)) ^ 2 = 1 := by
  have hp₁ : 0 < Z₁ := hZ₁ ▸ div_pos hT h₁
  have hp₂ : 0 < Z₂ := hZ₂ ▸ div_pos hT h₂
  have hZ : Z₁ + Z₂ ≠ 0 := by positivity
  have e : Z₁ * (wi - wr) = Z₂ * wt := by
    rw [hZ₁, hZ₂]
    linear_combination (-F_T) * hs
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hZ]
    linear_combination -e + Z₂ * hw
  · rw [div_mul_eq_mul_div, eq_div_iff hZ]
    linear_combination -e - Z₁ * hw
  · rw [one_add_div hZ]
    congr 1
    ring
  · field_simp
    ring

/-- **Derivation (the quarter-wave layer).** Let `Z₁ > 0`, `Z₃ > 0` and `Z₂ = √(Z₁ Z₃)`. The two
joins have the same coefficient: `(Z₁ - Z₂) / (Z₁ + Z₂) = (Z₂ - Z₃) / (Z₂ + Z₃)`. If `k₂ d = π / 2`,
the trip across the layer and back turns `cos θ` into `cos (θ - 2 k₂ d) = -cos θ`. For `|r| < 1`,
the echoes `r`, then `(1 + r) r (-1) (1 - r)` times `((-r) r (-1))ⁿ` for `n = 0, 1, 2, …`, add up
to `0`. -/
@[book "der:trw-quarter"]
theorem trw_quarter {Z₁ Z₂ Z₃ : ℝ} (h₁ : 0 < Z₁) (h₃ : 0 < Z₃) (hZ₂ : Z₂ = √(Z₁ * Z₃)) :
    (Z₁ - Z₂) / (Z₁ + Z₂) = (Z₂ - Z₃) / (Z₂ + Z₃) ∧
      (∀ k₂ d : ℝ, k₂ * d = π / 2 → ∀ θ, cos (θ - k₂ * (2 * d)) = -cos θ) ∧
      ∀ r : ℝ, |r| < 1 →
        r + ∑' n : ℕ, (1 + r) * r * (-1) * (1 - r) * ((-r) * r * (-1)) ^ n = 0 := by
  refine ⟨?_, fun k₂ d hkd θ => ?_, fun r hr => ?_⟩
  · have hsq : Z₂ ^ 2 = Z₁ * Z₃ := hZ₂ ▸ Real.sq_sqrt (by positivity)
    have hp : 0 ≤ Z₂ := hZ₂ ▸ Real.sqrt_nonneg _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2) * hsq
  · rw [show k₂ * (2 * d) = π by linear_combination 2 * hkd, cos_sub_pi]
  · have e : (-r) * r * (-1) = r ^ 2 := by ring
    have h2 : |r ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg r)]
      nlinarith [sq_abs r, abs_nonneg r]
    have h3 : 1 - r ^ 2 ≠ 0 := by
      rw [abs_of_nonneg (sq_nonneg r)] at h2
      linarith
    rw [e, tsum_mul_left, tsum_geometric_of_abs_lt_one h2]
    field_simp
    ring

end Physics3.M2
