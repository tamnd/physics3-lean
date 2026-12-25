/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Physics3.Core

/-!
# T1 Chapter 7: The second law

This module states and proves the Lean box of Chapter 7 of the volume T1.

* Kelvin's form and Clausius's form of the second law follow from each other.
* If the ratio of the heats of a reversible engine obeys `F(θ₁, θ₃) = F(θ₁, θ₂) F(θ₂, θ₃)`, it is a
  ratio `φ(θ₃) / φ(θ₁)` of one function at the two readings.

That all reversible engines between two reservoirs have the same ratio, and that two of them in a
row act as one, are arguments about machines. They are assumptions of the statement.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

/-- **Derivation (the ratio of the heats splits into two).** Let `F θ₁ θ₂` be the ratio `Q₂ / Q₁` of
the heats of a reversible engine between the readings `θ₁` and `θ₂`. It is not zero, and two
engines in a row act as one, `F θ₁ θ₃ = F θ₁ θ₂ * F θ₂ θ₃`. This holds in every order of the
readings, since a reversible engine also runs backward. Fix a reading `θ₀` and write
`φ(θ) = F θ₀ θ`. Then `F θ_h θ_c = φ(θ_c) / φ(θ_h)`. -/
@[book "der:sdl-ratio"]
theorem sdl_ratio {F : ℝ → ℝ → ℝ} (h0 : ∀ a b, F a b ≠ 0) (hF : ∀ a b c, F a c = F a b * F b c)
    (θ₀ θh θc : ℝ) : F θh θc = F θ₀ θc / F θ₀ θh := by
  rw [eq_div_iff (h0 _ _), hF θ₀ θh θc]
  ring

/-- A cycle of a machine between two reservoirs, as the heat that it takes from the hot one, the
heat that it takes from the cold one, and the work that it gives out. A machine that gives heat to
a reservoir takes a negative heat from it. -/
abbrev Cycle : Type := ℝ × ℝ × ℝ

/-- Kelvin's form of the second law for the possible cycles `M`: no cycle takes a heat `Q > 0` from
the hot reservoir, turns all of it into work and does nothing else. -/
def Kelvin (M : Set Cycle) : Prop := ∀ Q : ℝ, 0 < Q → (Q, 0, Q) ∉ M

/-- Clausius's form of the second law for the possible cycles `M`: no cycle moves a heat `Q > 0`
from the cold reservoir to the hot one and does nothing else. -/
def Clausius (M : Set Cycle) : Prop := ∀ Q : ℝ, 0 < Q → (-Q, Q, 0) ∉ M

/-- **Derivation (Kelvin and Clausius are equivalent).** Two machines can run side by side, so the
sum of two possible cycles is possible, and a machine can be built in any size, so a positive
multiple of a possible cycle is possible. An ordinary engine takes `Q_h` from the hot reservoir and
gives `Q_c` to the cold one, with `0 < Q_c < Q_h`, and gives out the work `Q_h - Q_c`. A fridge
takes `q_c > 0` from the cold reservoir, uses the work `w > 0` and gives `q_c + w` to the hot one.
When there is such an engine and such a fridge, each of the two forms follows from the other. -/
@[book "der:sdl-equivalence"]
theorem sdl_equivalence {M : Set Cycle} {Qh Qc qc w : ℝ}
    (add : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ M) (scale : ∀ r : ℝ, 0 < r → ∀ a ∈ M, r • a ∈ M)
    (hc : 0 < Qc) (hh : Qc < Qh) (engine : (Qh, -Qc, Qh - Qc) ∈ M)
    (hq : 0 < qc) (hw : 0 < w) (fridge : (-(qc + w), qc, -w) ∈ M) : Kelvin M ↔ Clausius M := by
  constructor
  · intro hK Q hQ hM
    have h := add _ hM _ (scale (Q / Qc) (by positivity) _ engine)
    refine hK ((Qh - Qc) * (Q / Qc)) (mul_pos (sub_pos.mpr hh) (by positivity)) ?_
    convert h using 1
    ext <;> simp <;> field_simp <;> ring
  · intro hC Q hQ hM
    have h := add _ hM _ (scale (Q / w) (by positivity) _ fridge)
    refine hC (qc * (Q / w)) (by positivity) ?_
    convert h using 1
    ext <;> simp <;> field_simp <;> ring

end Physics3.T1
