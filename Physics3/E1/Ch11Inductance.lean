/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.Core

/-!
# E1 Chapter 11: Inductance and AC circuits

This module states and proves the Lean boxes of Chapter 11 of the volume E1.

* In an LR circuit, `L dI/dt + R I = ℰ` with `I(0) = 0` has the one solution
  `I(t) = (ℰ / R) (1 - e^{-t/τ})` with `τ = L / R`.
* While the current grows from `0` to `I`, a coil takes the energy `∫₀^I L I' dI' = L I² / 2`.
* In an LC circuit, `q = q₀ cos (ω₀ t)` with `ω₀ = 1 / √(L C)` solves `L q̈ + q / C = 0` with the
  charge `q₀` and no current at `t = 0`, and the energy `q² / (2C) + L I² / 2` is `q₀² / (2C)` at
  each time.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real

/-- The current `I(t) = (ℰ / R) (1 - e^{-t/τ})` with `τ = L / R` in an LR circuit after the switch
closes at `t = 0`. -/
noncomputable def lrCurrent (ℰ R L t : ℝ) : ℝ :=
  ℰ / R * (1 - exp (-t / (L / R)))

/-- The current of an LR circuit has the derivative `(ℰ / L) e^{-t/τ}`. -/
theorem hasDerivAt_lrCurrent (ℰ R L t : ℝ) :
    HasDerivAt (lrCurrent ℰ R L) (ℰ / R * (exp (-t / (L / R)) * (1 / (L / R)))) t := by
  have h := ((((hasDerivAt_id' t).neg).div_const (L / R)).exp.const_sub 1).const_mul (ℰ / R)
  unfold lrCurrent
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- **Derivation (the current after the switch closes).** Let `R ≠ 0` and `L ≠ 0`. The current
`I(t) = (ℰ / R) (1 - e^{-t/τ})`, with `τ = L / R`, solves `L dI/dt + R I = ℰ` and has `I(0) = 0`.
It is the only such current: each `J` with `L dJ/dt + R J = ℰ` and `J(0) = 0` is equal to `I`. -/
@[book "der:lac-lr-rise"]
theorem lac_lr_rise {ℰ R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) :
    lrCurrent ℰ R L 0 = 0 ∧
      (∀ t, ∃ I', HasDerivAt (lrCurrent ℰ R L) I' t ∧ L * I' + R * lrCurrent ℰ R L t = ℰ) ∧
      ∀ J J' : ℝ → ℝ, (∀ t, HasDerivAt J (J' t) t) → (∀ t, L * J' t + R * J t = ℰ) → J 0 = 0 →
        ∀ t, J t = lrCurrent ℰ R L t := by
  have hI : ∀ t, L * (ℰ / R * (exp (-t / (L / R)) * (1 / (L / R)))) + R * lrCurrent ℰ R L t = ℰ :=
    fun t => by
      unfold lrCurrent
      field_simp
      ring
  refine ⟨by simp [lrCurrent], fun t => ⟨_, hasDerivAt_lrCurrent ℰ R L t, hI t⟩,
    fun J J' hJ hJE hJ0 t => ?_⟩
  -- The difference `J - I`, times `e^{t/τ}`, has the derivative zero.
  have hd : ∀ s, HasDerivAt (fun s => (J s - lrCurrent ℰ R L s) * exp (s / (L / R))) 0 s :=
    fun s => by
      have h := ((hJ s).sub (hasDerivAt_lrCurrent ℰ R L s)).mul
        (((hasDerivAt_id' s).div_const (L / R)).exp)
      convert h using 1
      simp only [Pi.sub_apply]
      have e₁ := hJE s
      have e₂ := hI s
      linear_combination (norm := skip) (-(exp (s / (L / R)) / L)) * (e₁ - e₂)
      field_simp
      ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [hJ0, lrCurrent, neg_zero, zero_div, exp_zero, sub_self, mul_one, mul_zero] at hc
  have := (mul_eq_zero.mp hc).resolve_right (exp_pos _).ne'
  unfold lrCurrent
  linarith [this]

/-- **Derivation (the energy of a coil).** While the current grows from `0` to `I`, the coil takes
the energy `U = ∫₀^I L I' dI' = L I² / 2`. -/
@[book "der:lac-inductor-energy"]
theorem lac_inductor_energy (L I : ℝ) : ∫ x in (0 : ℝ)..I, L * x = L * I ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Derivation (the frequency of an LC circuit).** Let `L > 0` and `C > 0`, and let
`ω₀ = 1 / √(L C)`. The charge `q(t) = q₀ cos (ω₀ t)` has the current `I = dq/dt = -q₀ ω₀ sin (ω₀ t)`
and solves `L dI/dt + q / C = 0`, with `q(0) = q₀` and `I(0) = 0`. The energy
`q² / (2C) + L I² / 2` is `q₀² / (2C)` at each time. -/
@[book "der:lac-lc"]
theorem lac_lc {L C : ℝ} (hL : 0 < L) (hC : 0 < C) (q₀ t : ℝ) :
    HasDerivAt (fun s => q₀ * cos (1 / √(L * C) * s))
        (-q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * t)) t ∧
      HasDerivAt (fun s => -q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * s))
        (-q₀ * (1 / √(L * C)) ^ 2 * cos (1 / √(L * C) * t)) t ∧
      L * (-q₀ * (1 / √(L * C)) ^ 2 * cos (1 / √(L * C) * t)) +
        q₀ * cos (1 / √(L * C) * t) / C = 0 ∧
      q₀ * cos (1 / √(L * C) * 0) = q₀ ∧ -q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * 0) = 0 ∧
      (q₀ * cos (1 / √(L * C) * t)) ^ 2 / (2 * C) +
        L * (-q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * t)) ^ 2 / 2 = q₀ ^ 2 / (2 * C) := by
  set ω₀ := 1 / √(L * C) with hω
  have hLC : 0 < L * C := mul_pos hL hC
  have hω2 : L * ω₀ ^ 2 = 1 / C := by
    rw [hω, div_pow, Real.sq_sqrt hLC.le]
    field_simp
  refine ⟨?_, ?_, ?_, by simp, by simp, ?_⟩
  · convert (((hasDerivAt_id' t).const_mul ω₀).cos).const_mul q₀ using 1
    ring
  · convert (((hasDerivAt_id' t).const_mul ω₀).sin).const_mul (-q₀ * ω₀) using 1
    ring
  · linear_combination (-q₀ * cos (ω₀ * t)) * hω2
  · have hs := sin_sq_add_cos_sq (ω₀ * t)
    linear_combination (q₀ ^ 2 * sin (ω₀ * t) ^ 2 / 2) * hω2 + q₀ ^ 2 / (2 * C) * hs

end Physics3.E1
