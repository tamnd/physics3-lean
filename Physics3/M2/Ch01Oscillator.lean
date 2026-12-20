/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Physics3.M1.Ch03Newton

/-!
# M2 Chapter 1: The harmonic oscillator

This module states and proves the Lean boxes of Chapter 1 of the volume M2.

* The energy `E = m ẋ² / 2 + k x² / 2` of a motion with `m ẍ = -k x` is constant.
* Two motions with `m ẍ = -k x`, `m > 0` and `k > 0` that start at the same position with the
  same velocity are the same motion.
* Over one period, the mean of `cos² (ω₀ t - φ)` and the mean of `sin² (ω₀ t - φ)` are `1 / 2`.

A motion on a line is a `Motion ℝ` of M1 Chapter 3, and `m ẍ = -k x` is Newton's second law
`SecondLaw` with the force `-k x`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Physics3.M1 Real

/-- The energy `m v² / 2 + k x² / 2` of an oscillator with the mass `m` and the spring constant
`k`, at the position `x` with the velocity `v`. -/
noncomputable def oscillatorEnergy (m k x v : ℝ) : ℝ :=
  m * v ^ 2 / 2 + k * x ^ 2 / 2

/-- The energy of an oscillator along a motion has the derivative `v (m a + k x)`. -/
theorem hasDerivAt_oscillatorEnergy (M : Motion ℝ) (m k t : ℝ) :
    HasDerivAt (fun s => oscillatorEnergy m k (M.r s) (M.v s))
      (M.v t * (m * M.a t + k * M.r t)) t := by
  have hv := M.hasDerivAt_v t
  have hr := M.hasDerivAt_r t
  have h := (((hv.mul hv).const_mul m).div_const 2).add (((hr.mul hr).const_mul k).div_const 2)
  have e : (fun s => oscillatorEnergy m k (M.r s) (M.v s)) =
      fun s => m * (M.v s * M.v s) / 2 + k * (M.r s * M.r s) / 2 := by
    funext s
    simp only [oscillatorEnergy]
    ring
  rw [e]
  convert h using 1
  ring

/-- **Derivation (the energy of an oscillator is constant).** Along a motion with `m ẍ = -k x`,
the energy `E = m ẋ² / 2 + k x² / 2` has the derivative `ẋ (m ẍ + k x) = 0`, so it is constant.
The proof does not use the form of the solution. -/
@[book "der:sho-energy-conservation"]
theorem sho_energy_conservation (M : Motion ℝ) {m k : ℝ} (h : M.SecondLaw m fun t => -k * M.r t)
    (t : ℝ) : oscillatorEnergy m k (M.r t) (M.v t) = oscillatorEnergy m k (M.r 0) (M.v 0) := by
  have hd : ∀ s, HasDerivAt (fun s => oscillatorEnergy m k (M.r s) (M.v s)) 0 s := fun s => by
    have hs : -k * M.r s = m * M.a s := h s
    convert hasDerivAt_oscillatorEnergy M m k s using 1
    rw [← hs]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The difference `M₁ - M₂` of two motions on a line, with the difference of the velocities and
of the accelerations. -/
def diffMotion (M₁ M₂ : Motion ℝ) : Motion ℝ where
  r t := M₁.r t - M₂.r t
  v t := M₁.v t - M₂.v t
  a t := M₁.a t - M₂.a t
  hasDerivAt_r t := (M₁.hasDerivAt_r t).sub (M₂.hasDerivAt_r t)
  hasDerivAt_v t := (M₁.hasDerivAt_v t).sub (M₂.hasDerivAt_v t)

/-- **Derivation (one start gives one motion).** Let `x₁` and `x₂` solve `m ẍ = -k x` with
`m > 0` and `k > 0`, with `x₁(0) = x₂(0)` and `ẋ₁(0) = ẋ₂(0)`. The difference `d = x₁ - x₂`
solves the same equation, so its energy `m ḋ² / 2 + k d² / 2` is constant, and it is zero at
`t = 0`. A sum of two terms that are never negative is zero only when both are zero, so `d = 0`
and `x₁ = x₂`. -/
@[book "der:sho-uniqueness"]
theorem sho_uniqueness (M₁ M₂ : Motion ℝ) {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (h₁ : M₁.SecondLaw m fun t => -k * M₁.r t) (h₂ : M₂.SecondLaw m fun t => -k * M₂.r t)
    (hr : M₁.r 0 = M₂.r 0) (hv : M₁.v 0 = M₂.v 0) (t : ℝ) : M₁.r t = M₂.r t := by
  have hd : (diffMotion M₁ M₂).SecondLaw m fun t => -k * (diffMotion M₁ M₂).r t := fun s => by
    have e₁ : -k * M₁.r s = m * M₁.a s := h₁ s
    have e₂ : -k * M₂.r s = m * M₂.a s := h₂ s
    change -k * (M₁.r s - M₂.r s) = m * (M₁.a s - M₂.a s)
    linear_combination e₁ - e₂
  have hE := sho_energy_conservation (diffMotion M₁ M₂) hd t
  simp only [oscillatorEnergy, diffMotion, hr, hv, sub_self] at hE
  have h0 : (M₁.r t - M₂.r t) ^ 2 = 0 := by
    nlinarith [sq_nonneg (M₁.v t - M₂.v t), sq_nonneg (M₁.r t - M₂.r t)]
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

/-- **Derivation (the mean of the square of a cosine).** Let `ω₀ ≠ 0`. Over one period
`T = 2π / ω₀`, from any time `t₀`, the mean `(1 / T) ∫ cos² (ω₀ t - φ) dt` is `1 / 2`, and so is
the mean of `sin² (ω₀ t - φ)`. -/
@[book "der:sho-means"]
theorem sho_means {ω₀ : ℝ} (hω : ω₀ ≠ 0) (φ t₀ : ℝ) :
    (ω₀ / (2 * π)) * ∫ t in t₀..t₀ + 2 * π / ω₀, cos (ω₀ * t - φ) ^ 2 = 1 / 2 ∧
      (ω₀ / (2 * π)) * ∫ t in t₀..t₀ + 2 * π / ω₀, sin (ω₀ * t - φ) ^ 2 = 1 / 2 := by
  have hb : ω₀ * (t₀ + 2 * π / ω₀) - φ = (ω₀ * t₀ - φ) + 2 * π := by
    field_simp
    ring
  have hc := intervalIntegral.integral_comp_mul_sub (fun u => cos u ^ 2) (a := t₀)
    (b := t₀ + 2 * π / ω₀) hω φ
  have hs := intervalIntegral.integral_comp_mul_sub (fun u => sin u ^ 2) (a := t₀)
    (b := t₀ + 2 * π / ω₀) hω φ
  simp only [hb, integral_cos_sq, integral_sin_sq, cos_add_two_pi, sin_add_two_pi,
    smul_eq_mul] at hc hs
  rw [hc, hs]
  constructor <;> field_simp <;> ring

end Physics3.M2
