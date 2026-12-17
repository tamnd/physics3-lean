/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.AmplitudePhase
import Physlib.Units.LTMCTDimensionBase
import Physics3.Core

/-!
# M1 Chapter 4: Forces of the everyday world

This module states and proves the Lean boxes of Chapter 4 of the volume M1.

* A body of mass `m` on a spring of stiffness `k` obeys `m x'' = -k x`. The motion
  `x t = A cos (ω t - φ)` with `ω = √(k / m)` is a solution, and it is the solution of the
  harmonic oscillator of Physlib with the amplitude `A` and the phase `φ`.
* The angular frequency `ω = √(k / m)` has the dimension of an inverse time, so `ω t` has no
  dimension.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open Real ClassicalMechanics Dimension

/-- **Derivation (the solution of the spring equation).** Let a body of mass $m > 0$ be on a
spring of stiffness $k > 0$, and let $\omega = \sqrt{k/m}$. For each amplitude $A$ and phase
$\varphi$, the motion $x(t) = A\cos(\omega t - \varphi)$ satisfies Newton's second law
$m\,\ddot x = -k\,x$.

The second part ties the statement to Physlib: the same motion satisfies
`ClassicalMechanics.HarmonicOscillator.EquationOfMotion`, the equation of motion of the harmonic
oscillator `S` of Physlib. -/
@[book "der:oscillator-solution"]
theorem oscillator_solution (S : HarmonicOscillator) (A φ : ℝ) :
    (∀ t : ℝ, S.m * deriv (deriv fun t => A * cos (S.ω * t - φ)) t =
        -S.k * (A * cos (S.ω * t - φ))) ∧
      S.EquationOfMotion fun t : Time => EuclideanSpace.single 0 (A * cos (S.ω * t - φ)) := by
  constructor
  · intro t
    have h1 : deriv (fun t => A * cos (S.ω * t - φ)) =
        fun t => -(A * S.ω) * sin (S.ω * t - φ) := by
      funext s
      have := (((hasDerivAt_id s).const_mul S.ω).sub_const φ).cos.const_mul A
      simp only [id, mul_one] at this
      rw [this.deriv]
      ring
    have h2 : deriv (fun t => -(A * S.ω) * sin (S.ω * t - φ)) t =
        -(A * S.ω ^ 2) * cos (S.ω * t - φ) := by
      have := (((hasDerivAt_id t).const_mul S.ω).sub_const φ).sin.const_mul (-(A * S.ω))
      simp only [id, mul_one] at this
      rw [this.deriv]
      ring
    rw [h1, h2, S.ω_sq]
    field_simp [S.m_ne_zero]
  · have h : (fun t : Time => EuclideanSpace.single 0 (A * cos (S.ω * t - φ))) =
        (HarmonicOscillator.AmplitudePhase.toInitialConditions S ⟨A, φ⟩).trajectory S := by
      funext t
      rw [HarmonicOscillator.AmplitudePhase.toInitialConditions_trajectory_eq_cos]
    rw [h]
    exact HarmonicOscillator.InitialConditions.trajectory_equationOfMotion S _

/-- **Derivation (the units of the angular frequency).** The stiffness $k$ has the dimension
$M T^{-2}$ of a force per length, so $\omega = \sqrt{k/m}$ has the dimension $T^{-1}$, and the
phase $\omega t$ has no dimension. The dimensions are those of `Dimension` in Physlib. -/
@[book "der:oscillator-units"]
theorem oscillator_frequency_dimension :
    (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹ / M𝓭) ^ ((1 : ℚ) / 2) = T𝓭⁻¹ ∧
      (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹ / M𝓭) ^ ((1 : ℚ) / 2) * T𝓭 = 1 := by
  have half : Exponent.ofRat (1 / 2) * 2 = 1 := by
    rw [← Exponent.coe_inj, Exponent.coe_mul, Exponent.coe_ofNat, Exponent.coe_one,
      Exponent.ofRat_toRat]
    norm_num
  constructor <;>
  · ext b
    simp only [qpow_exponent, mul_exponent, div_exponent, inv_exponent, one_exponent]
    linear_combination (-T𝓭.exponent b) * half

end Physics3.M1
