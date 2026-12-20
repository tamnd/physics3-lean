/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Physics3.Core

/-!
# M2 Chapter 4: Coupled oscillators

This module states and proves the Lean boxes of Chapter 4 of the volume M2.

* For two equal blocks with equal outer springs, the energy is the sum of the energies of the two
  normal modes `q₁ = x₁ + x₂` and `q₂ = x₁ - x₂`, with no cross term.
* For the same system, the eigenvalues of the stiffness matrix are `k` and `k + 2 k_c`, with the
  shapes `(1, 1)` and `(1, -1)`.
* For any number of masses, two modes with different frequencies are orthogonal with the weight
  of the mass matrix, `aᵀ M b = 0`.
* The sum and the difference of two cosines are products of two cosines, the beats.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Real Matrix

/-- **Derivation (the energy is the sum of the mode energies).** For two blocks of mass `m`, two
outer springs `k` and a coupling spring `k_c`, the energy at the displacements `x₁, x₂` and the
velocities `v₁, v₂` is the sum of the energies of the two normal coordinates `q₁ = x₁ + x₂` and
`q₂ = x₁ - x₂`. -/
@[book "der:cpl-mode-energy"]
theorem cpl_mode_energy (m k kc x₁ x₂ v₁ v₂ : ℝ) :
    m * v₁ ^ 2 / 2 + m * v₂ ^ 2 / 2 + k * x₁ ^ 2 / 2 + k * x₂ ^ 2 / 2 + kc * (x₂ - x₁) ^ 2 / 2 =
      (m * (v₁ + v₂) ^ 2 / 4 + k * (x₁ + x₂) ^ 2 / 4) +
        (m * (v₁ - v₂) ^ 2 / 4 + (k + 2 * kc) * (x₁ - x₂) ^ 2 / 4) := by
  ring

/-- The stiffness matrix of two blocks with equal outer springs `k` and the coupling spring
`k_c`. -/
def cplStiffness (k kc : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k + kc, -kc; -kc, k + kc]

/-- **Derivation (the modes of the symmetric system as eigenvectors).** For the stiffness matrix
`K` of two equal blocks, `det (K - λ I) = (k + k_c - λ)² - k_c²`. Its zeros are `λ = k` and
`λ = k + 2 k_c`. The column `(1, 1)` is an eigenvector for `k`, and `(1, -1)` for `k + 2 k_c`. If
`k_c ≠ 0`, these are the only shapes: `a₂ = a₁` for `k`, and `a₂ = -a₁` for `k + 2 k_c`. With
`λ = m ω²`, the normal frequencies are `ω₁² = k / m` and `ω₂² = (k + 2 k_c) / m`. -/
@[book "der:cpl-eigen"]
theorem cpl_eigen (k kc : ℝ) :
    (∀ l : ℝ, (cplStiffness k kc - l • 1).det = (k + kc - l) ^ 2 - kc ^ 2) ∧
    (∀ l : ℝ, (cplStiffness k kc - l • 1).det = 0 ↔ l = k ∨ l = k + 2 * kc) ∧
    cplStiffness k kc *ᵥ ![1, 1] = k • ![1, 1] ∧
    cplStiffness k kc *ᵥ ![1, -1] = (k + 2 * kc) • ![1, -1] ∧
    (kc ≠ 0 → ∀ a₁ a₂ : ℝ, cplStiffness k kc *ᵥ ![a₁, a₂] = k • ![a₁, a₂] → a₂ = a₁) ∧
    (kc ≠ 0 → ∀ a₁ a₂ : ℝ,
      cplStiffness k kc *ᵥ ![a₁, a₂] = (k + 2 * kc) • ![a₁, a₂] → a₂ = -a₁) := by
  have hdet : ∀ l : ℝ, (cplStiffness k kc - l • 1).det = (k + kc - l) ^ 2 - kc ^ 2 := by
    intro l
    have e : cplStiffness k kc - l • 1 = !![k + kc - l, -kc; -kc, k + kc - l] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cplStiffness]
    rw [e, det_fin_two_of]
    ring
  have hmul : ∀ a₁ a₂ : ℝ,
      cplStiffness k kc *ᵥ ![a₁, a₂] = ![(k + kc) * a₁ - kc * a₂, -kc * a₁ + (k + kc) * a₂] := by
    intro a₁ a₂
    ext i
    fin_cases i <;> simp [cplStiffness, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨hdet, fun l => ?_, ?_, ?_, fun hc a₁ a₂ h => ?_, fun hc a₁ a₂ h => ?_⟩
  · rw [hdet]
    constructor
    · intro h
      have h' : (l - k) * (l - (k + 2 * kc)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> ring
  · rw [hmul]
    ext i
    fin_cases i <;> simp
  · rw [hmul]
    ext i
    fin_cases i <;> simp <;> ring
  · rw [hmul] at h
    have h0 : (k + kc) * a₁ - kc * a₂ = k * a₁ := by simpa using congrFun h 0
    have h1 : kc * (a₁ - a₂) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hc
    · linarith
  · rw [hmul] at h
    have h0 : (k + kc) * a₁ - kc * a₂ = (k + 2 * kc) * a₁ := by simpa using congrFun h 0
    have h1 : kc * (a₁ + a₂) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hc
    · linarith

/-- For a symmetric matrix `A`, `bᵀ A a = aᵀ A b`. -/
theorem dotProduct_mulVec_comm_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (a b : ι → ℝ) : b ⬝ᵥ A *ᵥ a = a ⬝ᵥ A *ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- **Derivation (the modes are orthogonal with the weight of the masses).** Let `K` and `M` be
symmetric matrices, and let `a` and `b` be the shapes of two modes, with `K a = ω₁² M a` and
`K b = ω₂² M b`. Then `(ω₁² - ω₂²) aᵀ M b = 0`, so `aᵀ M b = 0` when `ω₁² ≠ ω₂²`. The number of
masses is any finite number. -/
@[book "der:cpl-orthogonal"]
theorem cpl_orthogonal {ι : Type*} [Fintype ι] {K M : Matrix ι ι ℝ} (hK : K.IsSymm)
    (hM : M.IsSymm) {a b : ι → ℝ} {ω₁ ω₂ : ℝ} (ha : K *ᵥ a = ω₁ ^ 2 • M *ᵥ a)
    (hb : K *ᵥ b = ω₂ ^ 2 • M *ᵥ b) :
    (ω₁ ^ 2 - ω₂ ^ 2) * (a ⬝ᵥ M *ᵥ b) = 0 ∧ (ω₁ ^ 2 ≠ ω₂ ^ 2 → a ⬝ᵥ M *ᵥ b = 0) := by
  have h1 : b ⬝ᵥ K *ᵥ a = ω₁ ^ 2 * (b ⬝ᵥ M *ᵥ a) := by
    rw [ha, dotProduct_smul, smul_eq_mul]
  have h2 : a ⬝ᵥ K *ᵥ b = ω₂ ^ 2 * (a ⬝ᵥ M *ᵥ b) := by
    rw [hb, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_comm_of_isSymm hK, dotProduct_mulVec_comm_of_isSymm hM] at h1
  have h : (ω₁ ^ 2 - ω₂ ^ 2) * (a ⬝ᵥ M *ᵥ b) = 0 := by linear_combination h2 - h1
  exact ⟨h, fun hne => (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)⟩

/-- **Derivation (the sum of two cosines).** With `ω̄ = (ω₁ + ω₂) / 2`, the sum
`cos ω₁t + cos ω₂t` is `2 cos ω̄t cos ((ω₂ - ω₁) t / 2)`, and the difference
`cos ω₁t - cos ω₂t` is `2 sin ω̄t sin ((ω₂ - ω₁) t / 2)`. So the blocks that start at
`x₁ = A`, `x₂ = 0` move as `x₁ = A cos ((ω₂ - ω₁) t / 2) cos ω̄t` and
`x₂ = A sin ((ω₂ - ω₁) t / 2) sin ω̄t`. -/
@[book "der:cpl-beat-sum"]
theorem cpl_beat_sum (A ω₁ ω₂ t : ℝ) :
    cos (ω₁ * t) + cos (ω₂ * t) =
      2 * cos ((ω₁ + ω₂) / 2 * t) * cos ((ω₂ - ω₁) / 2 * t) ∧
    cos (ω₁ * t) - cos (ω₂ * t) =
      2 * sin ((ω₁ + ω₂) / 2 * t) * sin ((ω₂ - ω₁) / 2 * t) ∧
    A / 2 * (cos (ω₁ * t) + cos (ω₂ * t)) =
      A * cos ((ω₂ - ω₁) / 2 * t) * cos ((ω₁ + ω₂) / 2 * t) ∧
    A / 2 * (cos (ω₁ * t) - cos (ω₂ * t)) =
      A * sin ((ω₂ - ω₁) / 2 * t) * sin ((ω₁ + ω₂) / 2 * t) := by
  have e₁ : ω₁ * t = (ω₁ + ω₂) / 2 * t - (ω₂ - ω₁) / 2 * t := by ring
  have e₂ : ω₂ * t = (ω₁ + ω₂) / 2 * t + (ω₂ - ω₁) / 2 * t := by ring
  have hs : cos (ω₁ * t) + cos (ω₂ * t) =
      2 * cos ((ω₁ + ω₂) / 2 * t) * cos ((ω₂ - ω₁) / 2 * t) := by
    rw [e₁, e₂, cos_sub, cos_add]
    ring
  have hd : cos (ω₁ * t) - cos (ω₂ * t) =
      2 * sin ((ω₁ + ω₂) / 2 * t) * sin ((ω₂ - ω₁) / 2 * t) := by
    rw [e₁, e₂, cos_sub, cos_add]
    ring
  refine ⟨hs, hd, ?_, ?_⟩
  · rw [hs]
    ring
  · rw [hd]
    ring

end Physics3.M2
