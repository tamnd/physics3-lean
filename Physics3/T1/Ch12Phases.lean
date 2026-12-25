/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Physics3.T1.Ch11Maxwell

/-!
# T1 Chapter 12: Phases

This module states and proves the Lean boxes of Chapter 12 of the volume T1.

* Along the line where two phases have equal chemical potentials, `dp/dT = L / (T Δv)`.
* With an ideal vapour and a latent heat `L₀ + λ (T - T₀)`, the vapour pressure has a closed form.
* Matter goes to the phase of the lower chemical potential.

The change `dμ = -s dT + v dp` and the rule that `G` can only fall are assumptions of the
statements. Lean checks the mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Filter Topology Real

/-- **Derivation (the slope of the line between two phases).** For a kilogram of each phase
`dμ = -s dT + v dp`. The line `p(T)` keeps `μ₁ = μ₂` near the temperature `T > 0`, and the latent
heat is `L = T (s₂ - s₁)`. When the volumes differ, `dp/dT = (s₂ - s₁) / (v₂ - v₁)`, and this is
`L / (T (v₂ - v₁))`. -/
@[book "der:phs-clapeyron"]
theorem phs_clapeyron {μ₁ μ₂ : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {T p' s₁ s₂ v₁ v₂ L : ℝ} (hT : 0 < T)
    (h₁ : HasFDerivAt μ₁ (step (-s₁) v₁) (T, p T)) (h₂ : HasFDerivAt μ₂ (step (-s₂) v₂) (T, p T))
    (hp : HasDerivAt p p' T) (he : ∀ᶠ t in 𝓝 T, μ₁ (t, p t) = μ₂ (t, p t)) (hv : v₁ ≠ v₂)
    (hL : L = T * (s₂ - s₁)) :
    p' = (s₂ - s₁) / (v₂ - v₁) ∧ p' = L / (T * (v₂ - v₁)) := by
  have hpath := (hasDerivAt_id' T).prodMk hp
  have k₁ : HasDerivAt (fun t => μ₁ (t, p t)) (step (-s₁) v₁ (1, p')) T :=
    h₁.comp_hasDerivAt T hpath
  have k₂ : HasDerivAt (fun t => μ₂ (t, p t)) (step (-s₂) v₂ (1, p')) T :=
    h₂.comp_hasDerivAt T hpath
  have h := k₁.unique (k₂.congr_of_eventuallyEq he)
  simp only [step_apply, mul_one] at h
  have hv' : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hv.symm
  have h3 : p' = (s₂ - s₁) / (v₂ - v₁) := by
    rw [eq_div_iff hv']
    linarith
  refine ⟨h3, ?_⟩
  rw [h3, hL, mul_div_mul_left _ _ hT.ne']

/-- **Derivation (the curve with a latent heat that falls).** The vapour is ideal and the volume of
the liquid is left out, so `d(ln p)/dT = M L / (R T²)`. The latent heat is `L = L₀ + λ (T - T₀)`.
Then
`ln (p / p₀) = (M / R) ((L₀ - λ T₀) (1 / T₀ - 1 / T) + λ ln (T / T₀))`. With `λ = 0` this is
`ln (p / p₀) = (M L₀ / R) (1 / T₀ - 1 / T)`. -/
@[book "der:phs-cc-linear"]
theorem phs_cc_linear {p : ℝ → ℝ} {M R L₀ l T₀ T : ℝ} (hR : R ≠ 0) (hT₀ : 0 < T₀) (hT : 0 < T)
    (hp0 : ∀ t, 0 < t → 0 < p t)
    (hp : ∀ t, 0 < t →
      HasDerivAt (fun t => log (p t)) (M * (L₀ + l * (t - T₀)) / (R * t ^ 2)) t) :
    log (p T / p T₀) =
      M / R * ((L₀ - l * T₀) * (1 / T₀ - 1 / T) + l * log (T / T₀)) := by
  set g : ℝ → ℝ := fun t => log (p t) - M / R * ((L₀ - l * T₀) * (-t⁻¹) + l * log t) with hg
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht => by
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h := (hp t ht).sub (((((hasDerivAt_inv ht0).neg).const_mul (L₀ - l * T₀)).add
      ((hasDerivAt_log ht0).const_mul l)).const_mul (M / R))
    convert h using 1
    field_simp
    ring
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv)
    (Set.mem_Ioi.mpr hT) (Set.mem_Ioi.mpr hT₀)
  simp only [hg] at h
  rw [log_div (hp0 T hT).ne' (hp0 T₀ hT₀).ne', log_div hT.ne' hT₀.ne', one_div, one_div]
  linear_combination h

/-- **Derivation (matter goes to the lower chemical potential).** At a fixed temperature and
pressure `G = n₁ μ₁ + n₂ μ₂`. When `d` moles go from phase 1 to phase 2, the Gibbs energy changes
by `(μ₂ - μ₁) d`. If it falls, `d` has the sign of `μ₁ - μ₂`. It stays the same for each `d`
exactly when `μ₁ = μ₂`. -/
@[book "der:phs-flow"]
theorem phs_flow {G : ℝ → ℝ} {n₁ n₂ μ₁ μ₂ : ℝ}
    (hG : ∀ d, G d = (n₁ - d) * μ₁ + (n₂ + d) * μ₂) :
    (∀ d, G d - G 0 = (μ₂ - μ₁) * d) ∧ (∀ d, G d < G 0 → 0 < d * (μ₁ - μ₂)) ∧
      ((∀ d, G d = G 0) ↔ μ₁ = μ₂) := by
  have h : ∀ d, G d - G 0 = (μ₂ - μ₁) * d := fun d => by
    rw [hG, hG]
    ring
  refine ⟨h, fun d hd => by linarith [h d], fun he => ?_, fun he d => ?_⟩
  · linarith [h 1, he 1]
  · linarith [h d, mul_eq_zero_of_left (sub_eq_zero.mpr he.symm) d]

end Physics3.T1
