/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Physics3.M2.Ch01Oscillator

/-!
# M2 Chapter 2: Damping

This module states and proves the Lean boxes of Chapter 2 of the volume M2.

* For `C ≠ 0` and a complex `s`, the function `C e^{s t}` solves `ẍ + γ ẋ + ω₀² x = 0` exactly
  when `s² + γ s + ω₀² = 0`.
* At critical damping, `γ = 2 ω₀`, each function `(C + D t) e^{-ω₀ t}` solves the equation, and
  `x₀ (1 + ω₀ t) e^{-ω₀ t}` starts from rest at `x₀`.
* Along a motion with `m ẍ = -k x - b ẋ`, the energy `m ẋ² / 2 + k x² / 2` has the derivative
  `-b ẋ²`, so for `b ≥ 0` it never grows.

A motion on a line is a `Motion ℝ` of M1 Chapter 3, and the energy is `oscillatorEnergy` of
Chapter 1.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Physics3.M1 Real

/-- The derivative of `t ↦ C e^{s t}`, from the real line to the complex numbers. -/
theorem hasDerivAt_cexp_mul (C s : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => C * Complex.exp (s * τ)) (C * s * Complex.exp (s * t)) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp).const_mul s).cexp.const_mul C
  convert h using 1
  push_cast
  ring

/-- **Derivation (the roots of the damped oscillator).** Let `C ≠ 0` and let `s` be a complex
number. The function `x(t) = C e^{s t}` solves `ẍ + γ ẋ + ω₀² x = 0` at each time exactly when
`s² + γ s + ω₀² = 0`, the characteristic equation. -/
@[book "der:dmp-roots"]
theorem dmp_roots (γ ω₀ : ℝ) {C : ℂ} (hC : C ≠ 0) (s : ℂ) :
    (∀ t : ℝ, deriv (deriv fun τ : ℝ => C * Complex.exp (s * τ)) t +
        γ * deriv (fun τ : ℝ => C * Complex.exp (s * τ)) t +
          ω₀ ^ 2 * (C * Complex.exp (s * t)) = 0) ↔
      s ^ 2 + γ * s + ω₀ ^ 2 = 0 := by
  have d1 : ∀ c : ℂ, deriv (fun τ : ℝ => c * Complex.exp (s * τ)) =
      fun τ : ℝ => c * s * Complex.exp (s * τ) := fun c => funext fun τ =>
    (hasDerivAt_cexp_mul c s τ).deriv
  have key : ∀ t : ℝ, deriv (deriv fun τ : ℝ => C * Complex.exp (s * τ)) t +
      γ * deriv (fun τ : ℝ => C * Complex.exp (s * τ)) t + ω₀ ^ 2 * (C * Complex.exp (s * t)) =
        (s ^ 2 + γ * s + ω₀ ^ 2) * (C * Complex.exp (s * t)) := fun t => by
    rw [d1 C, d1 (C * s)]
    ring
  simp only [key]
  constructor
  · intro h
    have h0 := h 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_right hC
  · intro h t
    rw [h, zero_mul]

/-- The derivative of `t ↦ (p + q t) e^{-ω t}` is `((q - ω p) - ω q t) e^{-ω t}`, a function of
the same form. -/
theorem hasDerivAt_linear_mul_exp (p q ω t : ℝ) :
    HasDerivAt (fun τ => (p + q * τ) * exp (-ω * τ))
      ((q - ω * p + -ω * q * t) * exp (-ω * t)) t := by
  have h₁ : HasDerivAt (fun τ => p + q * τ) q t := by
    simpa using ((hasDerivAt_id t).const_mul q).const_add p
  have h₂ : HasDerivAt (fun τ => exp (-ω * τ)) (exp (-ω * t) * -ω) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ω)).exp
  convert h₁.mul h₂ using 1
  ring

/-- The derivative of `t ↦ (p + q t) e^{-ω t}` as a function. -/
theorem deriv_linear_mul_exp (p q ω : ℝ) :
    deriv (fun τ => (p + q * τ) * exp (-ω * τ)) =
      fun τ => (q - ω * p + -ω * q * τ) * exp (-ω * τ) :=
  funext fun t => (hasDerivAt_linear_mul_exp p q ω t).deriv

/-- **Derivation (the motion at critical damping).** Let `γ = 2 ω₀`. For all constants `C` and
`D`, the function `x(t) = (C + D t) e^{-ω₀ t}` solves `ẍ + 2 ω₀ ẋ + ω₀² x = 0`. With `C = x₀`
and `D = ω₀ x₀`, the motion `x₀ (1 + ω₀ t) e^{-ω₀ t}` starts at `x₀` from rest. -/
@[book "der:dmp-critical"]
theorem dmp_critical (ω₀ C D : ℝ) :
    (∀ t, deriv (deriv fun τ => (C + D * τ) * exp (-ω₀ * τ)) t +
        2 * ω₀ * deriv (fun τ => (C + D * τ) * exp (-ω₀ * τ)) t +
          ω₀ ^ 2 * ((C + D * t) * exp (-ω₀ * t)) = 0) ∧
      ∀ x₀ : ℝ, (x₀ + ω₀ * x₀ * 0) * exp (-ω₀ * 0) = x₀ ∧
        deriv (fun τ => (x₀ + ω₀ * x₀ * τ) * exp (-ω₀ * τ)) 0 = 0 := by
  refine ⟨fun t => ?_, fun x₀ => ⟨by simp, ?_⟩⟩
  · rw [deriv_linear_mul_exp, deriv_linear_mul_exp]
    ring
  · rw [deriv_linear_mul_exp]
    ring

/-- **Derivation (the energy loss of a damped oscillator).** Along a motion with
`m ẍ = -k x - b ẋ`, the energy `E = m ẋ² / 2 + k x² / 2` has the derivative
`dE/dt = ẋ (m ẍ + k x) = -b ẋ²`. For `b ≥ 0` the rate is never positive, and the energy never
grows. -/
@[book "der:dmp-energy-loss"]
theorem dmp_energy_loss (M : Motion ℝ) {m k b : ℝ}
    (h : M.SecondLaw m fun t => -k * M.r t - b * M.v t) :
    (∀ t, HasDerivAt (fun s => oscillatorEnergy m k (M.r s) (M.v s)) (-b * M.v t ^ 2) t) ∧
      (0 ≤ b → Antitone fun t => oscillatorEnergy m k (M.r t) (M.v t)) := by
  have hd : ∀ t, HasDerivAt (fun s => oscillatorEnergy m k (M.r s) (M.v s))
      (-b * M.v t ^ 2) t := fun t => by
    have ht : -k * M.r t - b * M.v t = m * M.a t := h t
    convert hasDerivAt_oscillatorEnergy M m k t using 1
    rw [← ht]
    ring
  refine ⟨hd, fun hb => antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_⟩
  rw [(hd t).deriv]
  have := sq_nonneg (M.v t)
  nlinarith

end Physics3.M2
