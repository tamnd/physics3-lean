/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core

/-!
# E1 Chapter 5: Conductors and capacitors

This module states and proves the Lean boxes of Chapter 5 of the volume E1.

* Two spheres at the same potential `V` have charges in proportion to their radii, the charges
  per area in the inverse proportion, and the fields `V / R` at their surfaces.
* The potential of a charge and its image is zero on the plane, and it tends to zero far away.
* The capacitance of parallel plates is `ε₀ A / d`, and that of a coaxial cable is
  `2π ε₀ l / ln (b / a)`.
* Capacitors in parallel add, and in series their inverses add.
* The energy of a capacitor is `Q² / (2C) = C V² / 2 = Q V / 2`, and the energy in the field of a
  coaxial cable is the same value.
* The force between the plates at fixed charge is `Q² / (2 ε₀ A) = Q E / 2`.
* A uniform polarization gives the bound charge `P · n` per area, and a dielectric with
  `P = ε₀ χ_e E` that fills a capacitor has the field `E₀ / (1 + χ_e)`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Filter Topology Matrix

/-- **Derivation (two spheres joined by a wire).** Let `ε₀ ≠ 0`, `R₁ ≠ 0`, `R₂ ≠ 0` and `V ≠ 0`.
If both spheres have the potential `V = k Q_i / R_i`, with `k = 1 / (4π ε₀)`, then the charges
per area `σ_i = Q_i / (4π R_i²)` have the ratio `σ₁ / σ₂ = R₂ / R₁`, and the fields at the
surfaces are `σ_i / ε₀ = V / R_i`. -/
@[book "der:cap-two-spheres"]
theorem cap_two_spheres {ε₀ Q₁ Q₂ R₁ R₂ V : ℝ} (hε : ε₀ ≠ 0) (h₁ : R₁ ≠ 0) (h₂ : R₂ ≠ 0)
    (hV : V ≠ 0) (e₁ : V = 1 / (4 * π * ε₀) * Q₁ / R₁) (e₂ : V = 1 / (4 * π * ε₀) * Q₂ / R₂) :
    Q₁ / (4 * π * R₁ ^ 2) / (Q₂ / (4 * π * R₂ ^ 2)) = R₂ / R₁ ∧
      Q₁ / (4 * π * R₁ ^ 2) / ε₀ = V / R₁ ∧ Q₂ / (4 * π * R₂ ^ 2) / ε₀ = V / R₂ := by
  have q₁ : Q₁ = 4 * π * ε₀ * V * R₁ := by
    rw [e₁]
    field_simp
  have q₂ : Q₂ = 4 * π * ε₀ * V * R₂ := by
    rw [e₂]
    field_simp
  subst q₁ q₂
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Derivation (the potential of a charge above a grounded plane).** With the charge `q` at
`(0, 0, a)` and the image `-q` at `(0, 0, -a)`, the potential `V` of the two is zero at each
point of the plane `z = 0`. It tends to zero along each line parallel to the `z` axis, as `z`
tends to `∞`. -/
@[book "der:cap-image"]
theorem cap_image {k q a : ℝ} (V : ℝ → ℝ → ℝ → ℝ)
    (hV : ∀ x y z, V x y z = k * q * (1 / √(x ^ 2 + y ^ 2 + (z - a) ^ 2) -
      1 / √(x ^ 2 + y ^ 2 + (z + a) ^ 2))) :
    (∀ x y, V x y 0 = 0) ∧ ∀ x y, Tendsto (fun z => V x y z) atTop (𝓝 0) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [hV, show ((0 : ℝ) - a) ^ 2 = (0 + a) ^ 2 by ring, sub_self, mul_zero]
  · have h : ∀ b : ℝ, Tendsto (fun z => 1 / √(x ^ 2 + y ^ 2 + (z + b) ^ 2)) atTop (𝓝 0) := by
      intro b
      simp only [one_div]
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun z => ?_)
        (tendsto_atTop_add_const_right _ b tendsto_id))
      calc z + b ≤ |z + b| := le_abs_self _
        _ ≤ √(x ^ 2 + y ^ 2 + (z + b) ^ 2) :=
          Real.abs_le_sqrt (le_add_of_nonneg_left (by positivity))
    have := ((h (-a)).sub (h a)).const_mul (k * q)
    rw [sub_zero, mul_zero] at this
    refine this.congr fun z => ?_
    rw [hV, sub_eq_add_neg z a]

/-- **Derivation (the capacitance of parallel plates).** Let `Q ≠ 0`, `A ≠ 0`, `d ≠ 0` and
`ε₀ ≠ 0`. With `σ = Q / A`, the field `E = σ / ε₀` and the voltage `V = E d`, the capacitance
`Q / V` is `ε₀ A / d`. -/
@[book "der:cap-plates"]
theorem cap_plates {Q A d ε₀ : ℝ} (hQ : Q ≠ 0) (hA : A ≠ 0) (hd : d ≠ 0) (hε : ε₀ ≠ 0) :
    Q / (Q / A / ε₀ * d) = ε₀ * A / d := by
  field_simp

/-- **Derivation (the capacitance of a coaxial cable).** Let `0 < a < b`. The integral of the
field `λ / (2π ε₀ r)` from `a` to `b` is `(λ / (2π ε₀)) ln (b / a)`. With `λ = Q / l`, `Q ≠ 0`,
`l ≠ 0` and `ε₀ ≠ 0`, the capacitance per length `(Q / l) / V` is `2π ε₀ / ln (b / a)`. -/
@[book "der:cap-coax"]
theorem cap_coax {ε₀ a b Q l : ℝ} (ha : 0 < a) (hab : a < b) (hε : ε₀ ≠ 0) (hQ : Q ≠ 0)
    (hl : l ≠ 0) :
    (∀ lam : ℝ, ∫ r in a..b, lam / (2 * π * ε₀ * r) = lam / (2 * π * ε₀) * log (b / a)) ∧
      Q / l / (Q / l / (2 * π * ε₀) * log (b / a)) = 2 * π * ε₀ / log (b / a) := by
  have hlog : log (b / a) ≠ 0 := (Real.log_pos ((one_lt_div ha).2 hab)).ne'
  refine ⟨fun lam => ?_, by field_simp⟩
  have e : ∀ r : ℝ, lam / (2 * π * ε₀ * r) = lam / (2 * π * ε₀) * r⁻¹ := fun r => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hab)]

/-- **Derivation (capacitors in parallel).** Let `V ≠ 0`. With the charges `C_i V` on the
capacitors, the total charge divided by `V` is the sum of the `C_i`. -/
@[book "der:cap-parallel"]
theorem cap_parallel {ι : Type*} (s : Finset ι) (C : ι → ℝ) {V : ℝ} (hV : V ≠ 0) :
    (∑ i ∈ s, C i * V) / V = ∑ i ∈ s, C i := by
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hV]

/-- **Derivation (capacitors in series).** Let `Q ≠ 0`. With the same charge `Q` on each
capacitor, the voltages `Q / C_i` add to `V`, and `1 / C_eq = 1 / (Q / V)` is the sum of the
`1 / C_i`. -/
@[book "der:cap-series"]
theorem cap_series {ι : Type*} (s : Finset ι) (C : ι → ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    1 / (Q / ∑ i ∈ s, Q / C i) = ∑ i ∈ s, 1 / C i := by
  rw [one_div_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_right_comm, div_self hQ]

/-- **Derivation (the energy of a charged capacitor).** Let `C ≠ 0`. The integral of `q / C`
from `0` to `Q` is `Q² / (2C)`, and with `V = Q / C` this is `C V² / 2` and `Q V / 2`. -/
@[book "der:cap-energy"]
theorem cap_energy {C Q : ℝ} (hC : C ≠ 0) :
    ∫ q in (0 : ℝ)..Q, q / C = Q ^ 2 / (2 * C) ∧
      Q ^ 2 / (2 * C) = C * (Q / C) ^ 2 / 2 ∧ Q ^ 2 / (2 * C) = Q * (Q / C) / 2 := by
  refine ⟨?_, by field_simp, by field_simp⟩
  simp_rw [div_eq_inv_mul _ C]
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

/-- **Derivation (the energy in the field of a coaxial cable).** Let `0 < a < b`, `ε₀ ≠ 0` and
`l ≠ 0`. The integral of the energy density `(ε₀ / 2) E²`, with `E = λ / (2π ε₀ r)`, over the
thin tubes of volume `2π r l dr` from `a` to `b` is `(λ² l / (4π ε₀)) ln (b / a)`. With
`Q = λ l` and `C = 2π ε₀ l / ln (b / a)`, `Q² / (2C)` is the same value. -/
@[book "der:cap-coax-energy"]
theorem cap_coax_energy {ε₀ a b l lam : ℝ} (ha : 0 < a) (hab : a < b) (hε : ε₀ ≠ 0)
    (hl : l ≠ 0) :
    ∫ r in a..b, ε₀ / 2 * (lam / (2 * π * ε₀ * r)) ^ 2 * (2 * π * r * l) =
        lam ^ 2 * l / (4 * π * ε₀) * log (b / a) ∧
      (lam * l) ^ 2 / (2 * (2 * π * ε₀ * l / log (b / a))) =
        lam ^ 2 * l / (4 * π * ε₀) * log (b / a) := by
  have hlog : log (b / a) ≠ 0 := (Real.log_pos ((one_lt_div ha).2 hab)).ne'
  refine ⟨?_, by field_simp; ring⟩
  rw [intervalIntegral.integral_congr (g := fun r => lam ^ 2 * l / (4 * π * ε₀) * r⁻¹)
    fun r hr => ?_]
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hab)]
  · have : r ≠ 0 := by
      rcases Set.mem_uIcc.1 hr with h | h <;> linarith [h.1]
    simp only
    field_simp
    ring

/-- **Derivation (the force between the plates).** Let `ε₀ ≠ 0` and `A ≠ 0`. At the gap `x ≠ 0`,
`Q² / (2C)` with `C = ε₀ A / x` is `U = Q² x / (2 ε₀ A)`. Its derivative in `x` is
`Q² / (2 ε₀ A)`, and this is `Q E / 2` with `E = Q / (ε₀ A)`. -/
@[book "der:cap-force"]
theorem cap_force {Q ε₀ A x : ℝ} (hε : ε₀ ≠ 0) (hA : A ≠ 0) (hx : x ≠ 0) :
    Q ^ 2 / (2 * (ε₀ * A / x)) = Q ^ 2 * x / (2 * ε₀ * A) ∧
      HasDerivAt (fun x => Q ^ 2 * x / (2 * ε₀ * A)) (Q ^ 2 / (2 * ε₀ * A)) x ∧
      Q ^ 2 / (2 * ε₀ * A) = Q * (Q / (ε₀ * A)) / 2 := by
  refine ⟨by field_simp, ?_, by field_simp⟩
  convert ((hasDerivAt_id' x).const_mul (Q ^ 2)).div_const (2 * ε₀ * A) using 1
  ring

/-- **Derivation (the bound charge on the face of a slab).** With `n` molecules per volume,
each with the charges `±q` shifted by the vector `δ`, the polarization is `P = n q δ`. A face
with the unit normal `n̂` has a layer of thickness `δ · n̂` with the charge `n q` per volume, so
the charge per area is `n q (δ · n̂) = P · n̂`. -/
@[book "der:cap-bound-charge"]
theorem cap_bound_charge (n q : ℝ) (δ nhat : Fin 3 → ℝ) :
    n * q * (δ ⬝ᵥ nhat) = ((n * q) • δ) ⬝ᵥ nhat := by
  rw [smul_dotProduct, smul_eq_mul]

/-- **Derivation (the field in a dielectric that fills a capacitor).** Let `ε₀ ≠ 0` and
`1 + χ_e ≠ 0`. If the field is `E = (σ - σ_b) / ε₀` with `σ_b = ε₀ χ_e E`, then
`E = E₀ / (1 + χ_e)` with `E₀ = σ / ε₀`. -/
@[book "der:cap-slab-field"]
theorem cap_slab_field {σ ε₀ χ E : ℝ} (hε : ε₀ ≠ 0) (hχ : 1 + χ ≠ 0)
    (h : E = (σ - ε₀ * χ * E) / ε₀) : E = σ / ε₀ / (1 + χ) := by
  rw [eq_div_iff hε] at h
  rw [div_div, eq_div_iff (mul_ne_zero hε hχ)]
  linear_combination h

end Physics3.E1
