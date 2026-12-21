/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Matrix.Mul
import Physics3.Core

/-!
# E1 Chapter 9: Magnetism in matter

This module states and proves the Lean boxes of Chapter 9 of the volume E1.

* An electron on an orbit is the current `e v / (2π r)`, with the moment `e v r / 2`, and the
  moment is `-e / (2 mₑ)` times the angular momentum `mₑ v r`.
* Loops of the current `M a` round cubes of side `a` give the surface current `M`.
* Round a loop with one side of length `ℓ` in a magnetized rod, `∮ M · dℓ = M ℓ`.
* A field `B` changes the speed of an orbit by `e r B / (2 mₑ)` to first order, and the moment by
  `e² r² B / (4 mₑ)`.
* The mean moment in a field is `m tanh x`, `tanh x / x` tends to `1` for small `x`, and the
  susceptibility is `C / T` with `C = μ₀ n m² / (3 k_B)`.
* The energy of a small body of linear material is `-χ_m V B² / (2μ₀)`, and the force is
  `χ_m V B B' / μ₀`.
* The field in an iron ring with a gap is `μ₀ N I / (ℓ / μ_r + g)`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Filter Topology Matrix

/-- **Derivation (The moment of an orbiting electron).** The orbit is the current
`I = e v / (2π r)`, with the moment `I π r² = e v r / 2`. The angular momentum is `L = mₑ v r`,
and the moment `-e v r / 2` is `-e / (2 mₑ)` times `L`. -/
@[book "der:mmt-orbit-moment"]
theorem mmt_orbit_moment (e v r mₑ : ℝ) (hr : r ≠ 0) (hm : mₑ ≠ 0) :
    e * v / (2 * π * r) * (π * r ^ 2) = e * v * r / 2 ∧
      -(e * v * r / 2) = -(e / (2 * mₑ)) * (mₑ * v * r) := by
  constructor
  · field_simp
  · field_simp

/-- **Derivation (The bound current of a uniformly magnetized body).** A cube of side `a` has the
moment `M a³`. A loop of the current `I` round it has the moment `I a²`, so `I = M a`, and the
current per length on the surface is `I / a = M`. -/
@[book "der:mmt-bound-current"]
theorem mmt_bound_current {M a I : ℝ} (ha : a ≠ 0) (h : I * a ^ 2 = M * a ^ 3) :
    I = M * a ∧ I / a = M := by
  have hI : I = M * a := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [h]
    ring
  exact ⟨hI, hI ▸ mul_div_cancel_right₀ M ha⟩

/-- **Derivation (The bound current through a loop).** Let `M = M ẑ` inside the rod and `0`
outside. Round a rectangle with the side `ℓ ẑ` inside the rod, the side `-ℓ ẑ` outside and the
two short sides `±h x̂` at a right angle to `M`, the line integral of `M` is `M ℓ`, the bound
current `K_b ℓ` through the loop. -/
@[book "der:mmt-bound-loop"]
theorem mmt_bound_loop (M ℓ h : ℝ) :
    (M • ![(0 : ℝ), 0, 1]) ⬝ᵥ (ℓ • ![(0 : ℝ), 0, 1]) +
        (M • ![(0 : ℝ), 0, 1]) ⬝ᵥ (h • ![(1 : ℝ), 0, 0]) +
        (0 : Fin 3 → ℝ) ⬝ᵥ (-ℓ • ![(0 : ℝ), 0, 1]) +
        (M • ![(0 : ℝ), 0, 1]) ⬝ᵥ (-h • ![(1 : ℝ), 0, 0]) =
      M * ℓ := by
  simp [dotProduct, Fin.sum_univ_three]

/-- **Derivation (The moment that a field adds to an orbit).** Let `F_e = mₑ v² / r`. The
difference of the two sides of `mₑ (v + Δv)² / r = F_e + e (v + Δv) B` is
`(2 mₑ v Δv / r - e v B)` plus terms of second order in `Δv` and `B`. If the first order part
is zero, then `Δv = e r B / (2 mₑ)`, and the moment changes by `e r Δv / 2 = e² r² B / (4 mₑ)`. -/
@[book "der:mmt-diamagnetic"]
theorem mmt_diamagnetic {mₑ v r e B Fₑ Δv : ℝ} (hr : r ≠ 0) (hm : mₑ ≠ 0) (hv : v ≠ 0)
    (hF : Fₑ = mₑ * v ^ 2 / r) :
    mₑ * (v + Δv) ^ 2 / r - (Fₑ + e * (v + Δv) * B) =
        (2 * mₑ * v * Δv / r - e * v * B) + (mₑ * Δv ^ 2 / r - e * Δv * B) ∧
      (2 * mₑ * v * Δv / r = e * v * B →
        Δv = e * r * B / (2 * mₑ) ∧ e * r * Δv / 2 = e ^ 2 * r ^ 2 * B / (4 * mₑ)) := by
  refine ⟨by rw [hF]; field_simp; ring, fun h => ?_⟩
  have hΔ : Δv = e * r * B / (2 * mₑ) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hm)]
    apply mul_left_cancel₀ hv
    rw [div_eq_iff hr] at h
    linear_combination h
  refine ⟨hΔ, ?_⟩
  rw [hΔ]
  field_simp
  ring

/-- **Derivation (Curie's law).** With `x = m B / (k_B T)`, the mean moment
`m (eˣ - e⁻ˣ) / (eˣ + e⁻ˣ)` is `m tanh x`, and `tanh x / x` tends to `1` as `x` tends to `0`.
With `n` moments per volume and one third of `m² B / (k_B T)` each, `χ_m = μ₀ M / B` is `C / T`
with `C = μ₀ n m² / (3 k_B)`. -/
@[book "der:mmt-curie"]
theorem mmt_curie (m x : ℝ) :
    m * ((exp x - exp (-x)) / (exp x + exp (-x))) = m * tanh x ∧
      Tendsto (fun x => tanh x / x) (𝓝[≠] 0) (𝓝 1) ∧
      ∀ μ₀ n k T B : ℝ, k ≠ 0 → T ≠ 0 → B ≠ 0 →
        μ₀ * (n * (m ^ 2 * B / (k * T) / 3)) / B = μ₀ * n * m ^ 2 / (3 * k) / T := by
  refine ⟨?_, ?_, fun μ₀ n k T B hk hT hB => ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h : exp x + exp (-x) ≠ 0 := by positivity
    field_simp
  · have h : HasDerivAt (fun x => sinh x / cosh x) 1 0 := by
      convert (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne' using 1
      simp
    refine h.tendsto_slope_zero.congr fun t => ?_
    simp only [smul_eq_mul, zero_add, Real.sinh_zero, zero_div, sub_zero,
      Real.tanh_eq_sinh_div_cosh]
    ring
  · field_simp

/-- **Derivation (The force on a small body of linear material).** The moment `χ_m V B' / μ₀`
grows with the field, and raising the field from `0` to `B` gives `∫ m dB' = χ_m V B² / (2μ₀)`.
If the field `B z` has the derivative `B'` at `z`, then `U = -χ_m V B² / (2μ₀)` has the
derivative `-χ_m V B B' / μ₀`, so `F_z = -U' = χ_m V B B' / μ₀`. -/
@[book "der:mmt-force-linear"]
theorem mmt_force_linear {χ V μ₀ z B' : ℝ} {Bf : ℝ → ℝ} (hB : HasDerivAt Bf B' z) (B : ℝ) :
    ∫ b in (0 : ℝ)..B, χ * V * b / μ₀ = χ * V * B ^ 2 / (2 * μ₀) ∧
      HasDerivAt (fun z => -(χ * V * Bf z ^ 2 / (2 * μ₀))) (-(χ * V / μ₀ * Bf z * B')) z := by
  constructor
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
    ring
  · convert (((hB.pow 2).const_mul (χ * V)).div_const (2 * μ₀)).neg using 1
    norm_num
    ring

/-- **Derivation (The field in a ring with a gap).** Let `μ₀ > 0`, `μ_r > 0`, `ℓ ≥ 0` and
`g > 0`. If `B / (μ₀ μ_r) ℓ + (B / μ₀) g = N I`, then `B = μ₀ N I / (ℓ / μ_r + g)`. -/
@[book "der:mmt-circuit"]
theorem mmt_circuit {μ₀ μr ℓ g N I B : ℝ} (hμ₀ : 0 < μ₀) (hμr : 0 < μr) (hℓ : 0 ≤ ℓ)
    (hg : 0 < g) (h : B / (μ₀ * μr) * ℓ + B / μ₀ * g = N * I) :
    B = μ₀ * N * I / (ℓ / μr + g) := by
  have hd : ℓ / μr + g ≠ 0 := by positivity
  rw [eq_div_iff hd, mul_assoc, ← h]
  field_simp

end Physics3.E1
