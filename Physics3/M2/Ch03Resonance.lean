/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.M2.Ch01Oscillator

/-!
# M2 Chapter 3: Resonance

This module states and proves the Lean boxes of Chapter 3 of the volume M2.

* The complex amplitude `x̃ = (F₀ / m) / (ω₀² - ω² + iγω)` gives the steady state
  `x = Re[x̃ e^{iωt}]` of `ẍ + γ ẋ + ω₀² x = (F₀ / m) cos ωt`, with the amplitude
  `|x̃| = (F₀ / m) / √((ω₀² - ω²)² + γ² ω²)`.
* The mean power of the drive over one period is
  `(F₀² / 2m) γ ω² / ((ω₀² - ω²)² + γ² ω²)`.
* The half-power frequencies `ω± = √(ω₀² + γ² / 4) ± γ / 2` have the difference `γ` and the
  product `ω₀²`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Real

/-- The signal `Re[z e^{iωt}]` of the complex amplitude `z` at the angular frequency `ω`. -/
noncomputable def driveSignal (z : ℂ) (ω t : ℝ) : ℝ :=
  (z * Complex.exp (↑(ω * t) * Complex.I)).re

/-- The signal of the complex amplitude `z` is `Re z cos (ωt) - Im z sin (ωt)`. -/
theorem driveSignal_eq (z : ℂ) (ω t : ℝ) :
    driveSignal z ω t = z.re * cos (ω * t) - z.im * sin (ω * t) := by
  rw [driveSignal, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A derivative of a signal multiplies its complex amplitude by `iω`. -/
theorem hasDerivAt_driveSignal (z : ℂ) (ω t : ℝ) :
    HasDerivAt (driveSignal z ω) (driveSignal (Complex.I * ω * z) ω t) t := by
  have e : driveSignal z ω = fun t => z.re * cos (ω * t) - z.im * sin (ω * t) :=
    funext fun t => driveSignal_eq z ω t
  rw [e, driveSignal_eq]
  refine ((((hasDerivAt_id' t).const_mul ω).cos.const_mul z.re).sub
    (((hasDerivAt_id' t).const_mul ω).sin.const_mul z.im)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The denominator `ω₀² - ω² + iγω` of the complex amplitude. -/
noncomputable def rsnDenom (γ ω₀ ω : ℝ) : ℂ :=
  ↑(ω₀ ^ 2 - ω ^ 2) + ↑(γ * ω) * Complex.I

theorem rsnDenom_ne_zero {γ ω₀ ω : ℝ} (hγ : γ ≠ 0) (hω : ω ≠ 0) : rsnDenom γ ω₀ ω ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [rsnDenom, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.zero_im] at h'
  have h0 : γ * ω = 0 := by linarith
  exact (mul_ne_zero hγ hω) h0

/-- The real and imaginary parts of `D x̃ = F₀ / m`, with `D = ω₀² - ω² + iγω` and
`x̃ = p + iq`. -/
theorem rsnDenom_mul_re_im {γ ω₀ ω f : ℝ} {z : ℂ} (h : rsnDenom γ ω₀ ω * z = f) :
    (ω₀ ^ 2 - ω ^ 2) * z.re - γ * ω * z.im = f ∧ (ω₀ ^ 2 - ω ^ 2) * z.im + γ * ω * z.re = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [rsnDenom, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  constructor <;> linarith

/-- **Derivation (the complex amplitude).** Let `γ ≠ 0` and `ω ≠ 0`, and let
`D = ω₀² - ω² + iγω`. Then `D ≠ 0`, and `D x̃ = F₀ / m` holds exactly for
`x̃ = (F₀ / m) / D`. For this `x̃`, the signal `x(t) = Re[x̃ e^{iωt}]` solves
`ẍ + γ ẋ + ω₀² x = (F₀ / m) cos ωt`, and its amplitude is
`|x̃| = |F₀ / m| / √((ω₀² - ω²)² + γ² ω²)`. -/
@[book "der:rsn-complex-amplitude"]
theorem rsn_complex_amplitude {γ ω₀ ω : ℝ} (hγ : γ ≠ 0) (hω : ω ≠ 0) (F₀ m : ℝ) :
    rsnDenom γ ω₀ ω ≠ 0 ∧
    (∀ z : ℂ, rsnDenom γ ω₀ ω * z = ↑(F₀ / m) ↔ z = ↑(F₀ / m) / rsnDenom γ ω₀ ω) ∧
    (∀ t, deriv (deriv (driveSignal (↑(F₀ / m) / rsnDenom γ ω₀ ω) ω)) t +
        γ * deriv (driveSignal (↑(F₀ / m) / rsnDenom γ ω₀ ω) ω) t +
        ω₀ ^ 2 * driveSignal (↑(F₀ / m) / rsnDenom γ ω₀ ω) ω t = F₀ / m * cos (ω * t)) ∧
    ‖(↑(F₀ / m) : ℂ) / rsnDenom γ ω₀ ω‖ =
      |F₀ / m| / √((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) := by
  have hD := rsnDenom_ne_zero (ω₀ := ω₀) hγ hω
  have hiff : ∀ z : ℂ, rsnDenom γ ω₀ ω * z = ↑(F₀ / m) ↔ z = ↑(F₀ / m) / rsnDenom γ ω₀ ω := by
    intro z
    rw [eq_div_iff hD]
    constructor <;> intro h <;> linear_combination h
  refine ⟨hD, hiff, fun t => ?_, ?_⟩
  · set z : ℂ := ↑(F₀ / m) / rsnDenom γ ω₀ ω
    obtain ⟨hre, him⟩ := rsnDenom_mul_re_im ((hiff z).mpr rfl)
    have d1 : deriv (driveSignal z ω) = driveSignal (Complex.I * ω * z) ω :=
      funext fun t => (hasDerivAt_driveSignal z ω t).deriv
    have d2 : deriv (driveSignal (Complex.I * ω * z) ω) =
        driveSignal (Complex.I * ω * (Complex.I * ω * z)) ω :=
      funext fun t => (hasDerivAt_driveSignal _ ω t).deriv
    rw [d1, d2, driveSignal_eq, driveSignal_eq, driveSignal_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination cos (ω * t) * hre - sin (ω * t) * him
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, rsnDenom, Complex.norm_add_mul_I, mul_pow]

/-- **Derivation (the mean power of the drive)**, `eq:rsn-power`. Let `γ ≠ 0`, `ω ≠ 0` and `m ≠ 0`,
and let `x(t) = Re[x̃ e^{iωt}]` be the steady state, with `x̃ = (F₀ / m) / (ω₀² - ω² + iγω)`. Over
one period `2π / ω`, from any time `t₀`, the mean of the power `F₀ cos (ωt) ẋ(t)` is
`(F₀² / 2m) γ ω² / ((ω₀² - ω²)² + γ² ω²)`. -/
@[book "der:rsn-mean-power"]
theorem rsn_mean_power {γ ω₀ ω m : ℝ} (hγ : γ ≠ 0) (hω : ω ≠ 0) (hm : m ≠ 0) (F₀ t₀ : ℝ) :
    ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω,
        F₀ * cos (ω * t) * deriv (driveSignal (↑(F₀ / m) / rsnDenom γ ω₀ ω) ω) t =
      F₀ ^ 2 / (2 * m) * (γ * ω ^ 2 / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2)) := by
  have hD := rsnDenom_ne_zero (ω₀ := ω₀) hγ hω
  set z : ℂ := ↑(F₀ / m) / rsnDenom γ ω₀ ω with hz
  obtain ⟨hre, him⟩ := rsnDenom_mul_re_im (show rsnDenom γ ω₀ ω * z = ↑(F₀ / m) by
    rw [hz]
    field_simp)
  have hN : 0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2 := by
    have : 0 < γ ^ 2 * ω ^ 2 := by positivity
    nlinarith [sq_nonneg (ω₀ ^ 2 - ω ^ 2)]
  have hq : z.im = -(γ * ω * (F₀ / m)) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + γ ^ 2 * ω ^ 2) := by
    rw [eq_div_iff hN.ne']
    linear_combination (ω₀ ^ 2 - ω ^ 2) * him - γ * ω * hre
  have hfun : (fun t => F₀ * cos (ω * t) * deriv (driveSignal z ω) t) =
      fun t => -(F₀ * ω * z.im) * cos (ω * t - 0) ^ 2 + -(F₀ * ω * z.re / 2) * sin (2 * ω * t) := by
    funext t
    rw [(hasDerivAt_driveSignal z ω t).deriv, driveSignal_eq, sub_zero,
      show 2 * ω * t = 2 * (ω * t) by ring, sin_two_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hs : ∫ t in t₀..t₀ + 2 * π / ω, sin (2 * ω * t) = 0 := by
    have hb : 2 * ω * (t₀ + 2 * π / ω) = 2 * ω * t₀ + 2 * π + 2 * π := by
      field_simp
      ring
    have h := intervalIntegral.integral_comp_mul_left (fun x => sin x)
      (mul_ne_zero two_ne_zero hω) (a := t₀) (b := t₀ + 2 * π / ω)
    simp only [hb, integral_sin, cos_add_two_pi, sub_self, smul_zero] at h
    exact h
  rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hs, mul_zero, add_zero, mul_left_comm,
    (sho_means hω 0 t₀).1, hq]
  field_simp

/-- **Derivation (the half-power frequencies)**, `eq:rsn-half-power` and `eq:rsn-width`. Let `γ > 0`
and `ω₀ ≠ 0`, and let `ω± = √(ω₀² + γ² / 4) ± γ / 2`. Both are positive, `ω±² ∓ γ ω± - ω₀² = 0`, so
`(ω₀² - ω±²)² = γ² ω±²` and the power is half of its peak there. The difference is `ω₊ - ω₋ = γ`,
and the product is `ω₊ ω₋ = ω₀²`. -/
@[book "der:rsn-half-power"]
theorem rsn_half_power {γ ω₀ : ℝ} (hγ : 0 < γ) (hω₀ : ω₀ ≠ 0) :
    0 < √(ω₀ ^ 2 + γ ^ 2 / 4) - γ / 2 ∧ 0 < √(ω₀ ^ 2 + γ ^ 2 / 4) + γ / 2 ∧
    (√(ω₀ ^ 2 + γ ^ 2 / 4) + γ / 2) ^ 2 - γ * (√(ω₀ ^ 2 + γ ^ 2 / 4) + γ / 2) - ω₀ ^ 2 = 0 ∧
    (√(ω₀ ^ 2 + γ ^ 2 / 4) - γ / 2) ^ 2 + γ * (√(ω₀ ^ 2 + γ ^ 2 / 4) - γ / 2) - ω₀ ^ 2 = 0 ∧
    (∀ w, w ^ 2 - γ * w - ω₀ ^ 2 = 0 ∨ w ^ 2 + γ * w - ω₀ ^ 2 = 0 →
      (ω₀ ^ 2 - w ^ 2) ^ 2 = γ ^ 2 * w ^ 2) ∧
    (√(ω₀ ^ 2 + γ ^ 2 / 4) + γ / 2) - (√(ω₀ ^ 2 + γ ^ 2 / 4) - γ / 2) = γ ∧
    (√(ω₀ ^ 2 + γ ^ 2 / 4) + γ / 2) * (√(ω₀ ^ 2 + γ ^ 2 / 4) - γ / 2) = ω₀ ^ 2 := by
  have h0 : 0 ≤ ω₀ ^ 2 + γ ^ 2 / 4 := by positivity
  have hs := Real.sq_sqrt h0
  have hw : 0 < ω₀ ^ 2 := by positivity
  have hlt : γ / 2 < √(ω₀ ^ 2 + γ ^ 2 / 4) := by
    rw [show γ / 2 = √((γ / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  refine ⟨by linarith, by linarith, by linear_combination hs, by linear_combination hs,
    fun w hw' => ?_, by ring, by linear_combination hs⟩
  rcases hw' with h | h
  · linear_combination (w ^ 2 - ω₀ ^ 2 + γ * w) * h
  · linear_combination (w ^ 2 - ω₀ ^ 2 - γ * w) * h

end Physics3.M2
