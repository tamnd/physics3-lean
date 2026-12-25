/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.Core

/-!
# T1 Chapter 5: Heat transfer

This module states and proves the Lean boxes of Chapter 5 of the volume T1.

* The thermal resistances of layers in series add, and each layer takes its share of the difference.
* The contact temperature of two thick bodies is the mean with the weights `b = √(k ρ c)`, and it
  lies between the two temperatures.
* Newton's law of cooling has the one solution `T_a + (T₀ - T_a) e^{-t/τ}` with `τ = C / (h A)`.
* The radiated flow is `4 ε σ T_m³ A (T_s - T_w)` up to the relative error
  `((T_s - T_w) / (2 T_m))²`.
* Fourier's law and the balance of the energy give the heat equation, and the wave
  `T₀ + a e^{-x/ℓ} cos (ω t - x/ℓ)` solves it when `ω ℓ² = 2 D`.
* The arch `T₀ + a sin (π x / d) e^{-t/τ}` in a slab solves it when `τ = d² / (π² D)`.

Fourier's law, the law of convection and the balance of the energy are assumptions of the
statements. Lean checks the mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Real Finset

/-- **Derivation (resistances in series add).** The same heat flow `Φ` crosses `N` layers one
behind another. The surfaces have the temperatures `T 0, …, T N`, and the difference across the
layer `i` is `Φ R i`. Then the whole difference is `Φ` times the sum of the resistances. When this
sum is not zero, each layer takes the share `R i / ∑ R` of the whole difference. -/
@[book "der:htr-series"]
theorem htr_series {T R : ℕ → ℝ} {Φ : ℝ} {N : ℕ} (h : ∀ i < N, T i - T (i + 1) = Φ * R i) :
    T 0 - T N = Φ * ∑ i ∈ range N, R i ∧
      (∑ i ∈ range N, R i ≠ 0 → ∀ i < N,
        T i - T (i + 1) = R i / (∑ j ∈ range N, R j) * (T 0 - T N)) := by
  have hs : T 0 - T N = Φ * ∑ i ∈ range N, R i := by
    rw [← sum_range_sub' T N, mul_sum]
    exact sum_congr rfl fun i hi => h i (mem_range.mp hi)
  refine ⟨hs, fun h0 i hi => ?_⟩
  rw [h i hi, hs]
  field_simp

/-- **Derivation (the contact temperature).** Two thick bodies with the effusivities `b₁ > 0` and
`b₂ > 0` start at `T₁` and `T₂ ≤ T₁`. The heat that leaves the first equals the heat that enters
the second, `b₁ (T₁ - T_c) √t = b₂ (T_c - T₂) √t`, at a time `t > 0`. This holds exactly for
`T_c = (b₁ T₁ + b₂ T₂) / (b₁ + b₂)`, and this value lies between the two temperatures. -/
@[book "der:htr-contact"]
theorem htr_contact {b₁ b₂ T₁ T₂ Tc t : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hT : T₂ ≤ T₁)
    (ht : 0 < t) :
    (b₁ * (T₁ - Tc) * √t = b₂ * (Tc - T₂) * √t ↔
        Tc = (b₁ * T₁ + b₂ * T₂) / (b₁ + b₂)) ∧
      T₂ ≤ (b₁ * T₁ + b₂ * T₂) / (b₁ + b₂) ∧ (b₁ * T₁ + b₂ * T₂) / (b₁ + b₂) ≤ T₁ := by
  have hb : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_left_inj' (Real.sqrt_pos.mpr ht).ne', eq_div_iff hb.ne']
    constructor <;> intro h <;> linarith
  · rw [le_div_iff₀ hb]
    nlinarith
  · rw [div_le_iff₀ hb]
    nlinarith

/-- **Derivation (Newton's law of cooling).** A body with the heat capacity `C > 0` loses heat to a
fluid at `T_a` at the rate `h A (T - T_a)`, so `C T' = -h A (T - T_a)` at each time. Then
`T(t) - T_a = (T(0) - T_a) e^{-t/τ}` with the time constant `τ = C / (h A)`. -/
@[book "der:htr-newton"]
theorem htr_newton {T T' : ℝ → ℝ} {C h A Ta τ : ℝ} (hC : 0 < C) (hh : 0 < h) (hA : 0 < A)
    (hτ : τ = C / (h * A)) (hT : ∀ t, HasDerivAt T (T' t) t)
    (hcool : ∀ t, C * T' t = -(h * A * (T t - Ta))) (t : ℝ) :
    T t - Ta = (T 0 - Ta) * exp (-t / τ) := by
  have hhA : 0 < h * A := mul_pos hh hA
  have hτ0 : τ ≠ 0 := by rw [hτ]; positivity
  have hd : ∀ s, HasDerivAt (fun u => (T u - Ta) * exp (u / τ)) 0 s := fun s => by
    have h1 := ((hT s).sub_const Ta).mul ((hasDerivAt_id' s).div_const τ).exp
    convert h1 using 1
    have h2 : T' s = -((T s - Ta) / τ) := by
      apply mul_left_cancel₀ hC.ne'
      rw [hcool s, hτ]
      field_simp
    rw [h2]
    ring
  have hc : (T t - Ta) * exp (t / τ) = (T 0 - Ta) * exp (0 / τ) :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [zero_div, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add, neg_div, add_neg_cancel, exp_zero, mul_one]

/-- **Derivation (the radiative coefficient).** With the mean temperature `T_m = (T_s + T_w) / 2`,
the flow `ε σ A (T_s⁴ - T_w⁴)` is `h_r A (T_s - T_w)` with `h_r = 4 ε σ T_m³`, times the factor
`1 + ((T_s - T_w) / (2 T_m))²`. So the relative error of the linear form is the square of the
difference divided by twice the mean. -/
@[book "der:htr-linear"]
theorem htr_linear {ε σ A Ts Tw Tm : ℝ} (hTm : Tm = (Ts + Tw) / 2) (h0 : Tm ≠ 0) :
    ε * σ * A * (Ts ^ 4 - Tw ^ 4) =
      4 * ε * σ * Tm ^ 3 * A * (Ts - Tw) * (1 + ((Ts - Tw) / (2 * Tm)) ^ 2) := by
  have hs : Ts = 2 * Tm - Tw := by linarith
  subst hs
  field_simp
  ring

/-- **Derivation (the heat equation).** Let `T(x, t)` be the temperature in a rod, `q(x, t)` the
heat that crosses each square metre in a second. The balance of the energy of a thin slice is
`ρ c ∂T/∂t = -∂q/∂x`, and Fourier's law is `q = -k ∂T/∂x`, at every place and time. Then
`∂T/∂t = D ∂²T/∂x²` with `D = k / (ρ c)`. -/
@[book "der:htr-heat-equation"]
theorem htr_heat_equation {T q : ℝ → ℝ → ℝ} {ρ c k D : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (hD : D = k / (ρ * c)) (hq : ∀ x t, q x t = -(k * deriv (fun y => T y t) x))
    (hE : ∀ x t, ρ * c * deriv (fun s => T x s) t = -deriv (fun y => q y t) x) (x t : ℝ) :
    deriv (fun s => T x s) t = D * deriv (deriv fun y => T y t) x := by
  have h1 : (fun y => q y t) = fun y => -(k * deriv (fun z => T z t) y) :=
    funext fun y => hq y t
  have h2 := hE x t
  rw [h1, deriv.fun_neg, deriv_const_mul_field, neg_neg] at h2
  apply mul_left_cancel₀ (mul_ne_zero hρ hc)
  rw [h2, hD]
  field_simp

/-- The derivative of `x ↦ e^{-x/ℓ} (p cos (φ - x/ℓ) + q sin (φ - x/ℓ))`, a function of the same
form with new factors. -/
theorem hasDerivAt_ground (p q φ l x : ℝ) :
    HasDerivAt (fun y => exp (-y / l) * (p * cos (φ - y / l) + q * sin (φ - y / l)))
      (exp (-x / l) * ((-(p + q) / l) * cos (φ - x / l) + ((p - q) / l) * sin (φ - x / l))) x := by
  have h1 : HasDerivAt (fun y => exp (-y / l)) (exp (-x / l) * (-1 / l)) x :=
    ((hasDerivAt_neg' x).div_const l).exp
  have h2 : HasDerivAt (fun y => φ - y / l) (-(1 / l)) x :=
    ((hasDerivAt_id' x).div_const l).const_sub φ
  convert h1.mul ((h2.cos.const_mul p).add (h2.sin.const_mul q)) using 1
  simp only [Pi.add_apply]
  ring

/-- **Derivation (the ground in summer and winter).** Let `ℓ ≠ 0` and `ω ℓ² = 2 D`, which is
`ℓ = √(2 D / ω)` for a positive `ℓ`. The wave `T(x, t) = T₀ + a e^{-x/ℓ} cos (ω t - x/ℓ)` has the
temperature `T₀ + a cos ω t` at the surface `x = 0`, and it solves the heat equation
`∂T/∂t = D ∂²T/∂x²` at every depth and time. -/
@[book "der:htr-ground"]
theorem htr_ground {T₀ a l ω D : ℝ} (hl : l ≠ 0) (hω : ω * l ^ 2 = 2 * D) (x t : ℝ) :
    T₀ + a * exp (-0 / l) * cos (ω * t - 0 / l) = T₀ + a * cos (ω * t) ∧
      deriv (fun s => T₀ + a * exp (-x / l) * cos (ω * s - x / l)) t =
        D * deriv (deriv fun y => T₀ + a * exp (-y / l) * cos (ω * t - y / l)) x := by
  refine ⟨by simp, ?_⟩
  have ht : HasDerivAt (fun s => T₀ + a * exp (-x / l) * cos (ω * s - x / l))
      (a * exp (-x / l) * (-sin (ω * t - x / l) * ω)) t := by
    have h0 : HasDerivAt (fun s => ω * s - x / l) ω t := by
      simpa using ((hasDerivAt_id' t).const_mul ω).sub_const (x / l)
    exact (h0.cos.const_mul _).const_add T₀
  have h1 : (deriv fun y => T₀ + a * exp (-y / l) * cos (ω * t - y / l)) = fun y =>
      exp (-y / l) * ((-a / l) * cos (ω * t - y / l) + (a / l) * sin (ω * t - y / l)) := by
    funext y
    have h := ((hasDerivAt_ground a 0 (ω * t) l y).const_add T₀).deriv
    simp only [zero_mul, add_zero, sub_zero] at h
    rw [← h]
    congr 1
    funext z
    ring
  rw [ht.deriv, h1, (hasDerivAt_ground (-a / l) (a / l) (ω * t) l x).deriv]
  have hD : D = ω * l ^ 2 / 2 := by linarith
  rw [hD]
  field_simp
  ring

/-- **Derivation (an arch that sinks).** A slab of the thickness `d` has both faces at `T₀`. The
arch `T(x, t) = T₀ + a sin (π x / d) e^{-t/τ}` is `T₀` at `x = 0` and at `x = d`. With
`τ = d² / (π² D)` it solves the heat equation `∂T/∂t = D ∂²T/∂x²` at every place and time. -/
@[book "der:htr-arch"]
theorem htr_arch {T₀ a d D τ : ℝ} (hd : d ≠ 0) (hD : D ≠ 0) (hτ : τ = d ^ 2 / (π ^ 2 * D))
    (x t : ℝ) :
    T₀ + a * sin (π * 0 / d) * exp (-t / τ) = T₀ ∧ T₀ + a * sin (π * d / d) * exp (-t / τ) = T₀ ∧
      deriv (fun s => T₀ + a * sin (π * x / d) * exp (-s / τ)) t =
        D * deriv (deriv fun y => T₀ + a * sin (π * y / d) * exp (-t / τ)) x := by
  refine ⟨by simp, by rw [mul_div_assoc, div_self hd, mul_one, sin_pi]; ring, ?_⟩
  have ht : HasDerivAt (fun s => T₀ + a * sin (π * x / d) * exp (-s / τ))
      (a * sin (π * x / d) * (exp (-t / τ) * (-1 / τ))) t :=
    ((((hasDerivAt_neg' t).div_const τ).exp).const_mul _).const_add T₀
  have hin : ∀ y, HasDerivAt (fun y => π * y / d) (π / d) y := fun y => by
    simpa using ((hasDerivAt_id' y).const_mul π).div_const d
  have h1 : (deriv fun y => T₀ + a * sin (π * y / d) * exp (-t / τ)) = fun y =>
      a * (cos (π * y / d) * (π / d)) * exp (-t / τ) := funext fun y =>
    ((((hin y).sin.const_mul a).mul_const _).const_add T₀).deriv
  rw [ht.deriv, h1, ((((hin x).cos.mul_const (π / d)).const_mul a).mul_const _).deriv, hτ]
  have hπ := pi_ne_zero
  field_simp

end Physics3.T1
