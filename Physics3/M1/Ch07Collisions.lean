/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Physics3.M1.Ch05Momentum
import Physics3.M1.Ch06Energy

/-!
# M1 Chapter 7: Collisions

This module states and proves the Lean boxes of Chapter 7 of the volume M1.

* The elastic collision on a line. The conservation of the momentum and of the kinetic energy
  have exactly two solutions: the bodies miss each other, or the final velocities are
  `v₁f = ((m₁ - m₂) v₁ᵢ + 2 m₂ v₂ᵢ) / (m₁ + m₂)` and `v₂f = ((m₂ - m₁) v₂ᵢ + 2 m₁ v₁ᵢ) / (m₁ + m₂)`.
* The kinetic energy of two bodies is `K = M v_cm² / 2 + μ v_rel² / 2`, with the total mass
  `M = m₁ + m₂` and the reduced mass `μ = m₁ m₂ / M`.
* In an elastic collision of a body with a body of the same mass at rest, the final velocities
  have the dot product `v₁f · v₂f = 0`.

The bodies move in a real inner product space `E`. The momentum `m v` and the kinetic energy
`m ‖v‖² / 2` are the definitions of Chapters 5 and 6.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Derivation (the elastic collision in one dimension).** Two bodies of the masses `m₁ > 0` and
`m₂ > 0` move on a line. The final velocities keep the momentum and the kinetic energy if and only
if the bodies miss each other or the final velocities are those of `eq:elastic-1d`. -/
@[book "der:elastic-1d"]
theorem elastic_1d {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ᵢ v₂ᵢ v₁f v₂f : ℝ) :
    (m₁ * v₁ᵢ + m₂ * v₂ᵢ = m₁ * v₁f + m₂ * v₂f ∧
        m₁ * v₁ᵢ ^ 2 / 2 + m₂ * v₂ᵢ ^ 2 / 2 = m₁ * v₁f ^ 2 / 2 + m₂ * v₂f ^ 2 / 2) ↔
      (v₁f = v₁ᵢ ∧ v₂f = v₂ᵢ) ∨
        (v₁f = ((m₁ - m₂) * v₁ᵢ + 2 * m₂ * v₂ᵢ) / (m₁ + m₂) ∧
          v₂f = ((m₂ - m₁) * v₂ᵢ + 2 * m₁ * v₁ᵢ) / (m₁ + m₂)) := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  constructor
  · rintro ⟨hp, hE⟩
    by_cases h : v₁f = v₁ᵢ
    · subst h
      have h0 : m₂ * (v₂f - v₂ᵢ) = 0 := by linear_combination -hp
      exact Or.inl ⟨rfl, by linarith [(mul_eq_zero.1 h0).resolve_left h₂.ne']⟩
    · have hp' : m₁ * (v₁ᵢ - v₁f) = m₂ * (v₂f - v₂ᵢ) := by linear_combination hp
      have hE' : m₁ * (v₁ᵢ - v₁f) * (v₁ᵢ + v₁f) = m₂ * (v₂f - v₂ᵢ) * (v₂f + v₂ᵢ) := by
        linear_combination 2 * hE
      have hk : m₁ * (v₁ᵢ - v₁f) ≠ 0 := mul_ne_zero h₁.ne' (sub_ne_zero.2 (Ne.symm h))
      rw [← hp'] at hE'
      have hs : v₁ᵢ + v₁f = v₂f + v₂ᵢ := mul_left_cancel₀ hk hE'
      refine Or.inr ⟨?_, ?_⟩
      · rw [eq_div_iff hM]
        linear_combination -hp + m₂ * hs
      · rw [eq_div_iff hM]
        linear_combination -hp - m₁ * hs
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · constructor
      · field_simp
        ring
      · field_simp
        ring

/-- **Derivation (the kinetic energy of two bodies).** The kinetic energy of two bodies of the
masses `m₁` and `m₂`, with `M = m₁ + m₂ ≠ 0`, is the kinetic energy `M v_cm² / 2` of the total mass
at the velocity `v_cm = (m₁ v₁ + m₂ v₂) / M` of the centre of mass, plus the kinetic energy
`μ v_rel² / 2` of the reduced mass `μ = m₁ m₂ / M` at the relative velocity `v_rel = v₁ - v₂`. -/
@[book "der:k-cm-mu"]
theorem k_cm_mu {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : E) :
    kineticEnergy m₁ v₁ + kineticEnergy m₂ v₂ =
      kineticEnergy (m₁ + m₂) ((m₁ + m₂)⁻¹ • (m₁ • v₁ + m₂ • v₂)) +
        kineticEnergy (m₁ * m₂ / (m₁ + m₂)) (v₁ - v₂) := by
  simp only [kineticEnergy, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v₁ v₂]
  field_simp
  ring

/-- **Derivation (equal masses leave at a right angle).** A body of the mass `m ≠ 0` and the
velocity `v₁ᵢ` hits a body of the same mass at rest. If the collision keeps the momentum and the
kinetic energy, then the final velocities have the dot product `v₁f · v₂f = 0`. -/
@[book "der:equal-masses-right-angle"]
theorem equal_masses_right_angle {m : ℝ} (hm : m ≠ 0) {v₁ᵢ v₁f v₂f : E}
    (hp : momentum m v₁ᵢ + momentum m (0 : E) = momentum m v₁f + momentum m v₂f)
    (hE : kineticEnergy m v₁ᵢ + kineticEnergy m (0 : E) =
      kineticEnergy m v₁f + kineticEnergy m v₂f) :
    inner ℝ v₁f v₂f = 0 := by
  have hv : v₁ᵢ = v₁f + v₂f := by
    simp only [momentum, smul_zero, add_zero, ← smul_add] at hp
    exact smul_right_injective E hm hp
  simp only [kineticEnergy, norm_zero, hv, norm_add_sq_real] at hE
  have h0 : m * inner ℝ v₁f v₂f = 0 := by linear_combination hE
  exact (mul_eq_zero.1 h0).resolve_left hm

end Physics3.M1
