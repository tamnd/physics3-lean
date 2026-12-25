/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Physics3.Core

/-!
# T1 Chapter 8: Entropy

This module states and proves the Lean boxes of Chapter 8 of the volume T1.

* Clausius's inequality from Kelvin's form of the second law, and what follows from it: the sum of
  `δQ / T` is the same on all reversible paths, and `S_B - S_A` is at least the sum of a real
  change.
* Along any smooth path the integral of `dU / T + p dV / T` for an ideal gas is
  `C_V ln (T₂ / T₁) + n R ln (V₂ / V₁)`. It depends only on the two ends.
* The work that a system gives out near surroundings at `T₀` is `(T₀ ΔS - ΔU) - T₀ S_made`.

The first law, Kelvin's form of the second law, the energy `U = C_V T` and the ideal-gas law are
assumptions of the statements. Lean checks the mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Real Set

/-- **Derivation (the entropy of an ideal gas).** An ideal gas with a fixed `C_V` goes along a
smooth path `T(s) > 0`, `V(s) > 0` from `s = 0` to `s = 1`. In each step `dU = C_V dT` and
`p / T = n R / V`, so `dS = C_V dT / T + n R dV / V`. The integral of `dS` along the path is
`C_V ln (T₂ / T₁) + n R ln (V₂ / V₁)`, whatever the path is. -/
@[book "der:ent-ideal-gas"]
theorem ent_ideal_gas {T T' V V' p : ℝ → ℝ} {Cv n R : ℝ} (hT : ∀ s, HasDerivAt T (T' s) s)
    (hV : ∀ s, HasDerivAt V (V' s) s) (hT' : Continuous T') (hV' : Continuous V')
    (hT0 : ∀ s, 0 < T s) (hV0 : ∀ s, 0 < V s) (hp : ∀ s, p s * V s = n * R * T s) :
    ∫ s in (0 : ℝ)..1, (Cv * T' s / T s + p s / T s * V' s) =
      Cv * log (T 1 / T 0) + n * R * log (V 1 / V 0) := by
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun s => (hT s).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun s => (hV s).continuousAt
  have he : (fun s => Cv * T' s / T s + p s / T s * V' s) =
      fun s => Cv * (T' s / T s) + n * R * (V' s / V s) := funext fun s => by
    have h1 := (hT0 s).ne'
    have h2 := (hV0 s).ne'
    have h3 : p s = n * R * T s / V s := by rw [eq_div_iff h2, hp s]
    rw [h3]
    field_simp
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => Cv * log (T s) + n * R * log (V s))
      (Cv * (T' s / T s) + n * R * (V' s / V s)) s := fun s _ =>
    (((hT s).log (hT0 s).ne').const_mul Cv).add (((hV s).log (hV0 s).ne').const_mul (n * R))
  have hc : Continuous fun s => Cv * (T' s / T s) + n * R * (V' s / V s) :=
    (continuous_const.mul (hT'.div hTc fun s => (hT0 s).ne')).add
      (continuous_const.mul (hV'.div hVc fun s => (hV0 s).ne'))
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1),
    log_div (hT0 1).ne' (hT0 0).ne', log_div (hV0 1).ne' (hV0 0).ne']
  ring

/-- **Derivation (entropy made and work lost).** A system takes in the heat `Q` from surroundings
at the fixed temperature `T₀ > 0` and gives out the work `W = Q - ΔU`. The surroundings lose the
entropy `Q / T₀`, so the entropy made is `S_made = ΔS - Q / T₀`. Then
`W = (T₀ ΔS - ΔU) - T₀ S_made`. When `S_made ≥ 0`, the work is at most `T₀ ΔS - ΔU`, with the
equals sign exactly when no entropy is made. -/
@[book "der:ent-lost-work"]
theorem ent_lost_work {T₀ Q W ΔU ΔS Smade : ℝ} (hT : 0 < T₀) (hW : W = Q - ΔU)
    (hS : Smade = ΔS - Q / T₀) (h0 : 0 ≤ Smade) :
    W = (T₀ * ΔS - ΔU) - T₀ * Smade ∧ W ≤ T₀ * ΔS - ΔU ∧ (W = T₀ * ΔS - ΔU ↔ Smade = 0) := by
  have h1 : W = (T₀ * ΔS - ΔU) - T₀ * Smade := by
    rw [hW, hS]
    field_simp
    ring
  have h2 : 0 ≤ T₀ * Smade := mul_nonneg hT.le h0
  refine ⟨h1, by linarith, fun h => ?_, fun h => by rw [h1, h, mul_zero, sub_zero]⟩
  have h3 : T₀ * Smade = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hT.ne'

/-- **Derivation (Clausius's inequality).** A system goes once round a cycle and takes the heats
`Q i` from bodies at the temperatures `T i > 0`. A Carnot engine gives each body its heat back. It
takes `Q₀ i` from one large reservoir at `T₀ > 0`, with `Q₀ i / T₀ = Q i / T i`. All together do
the work `W = ∑ Q₀ i` with the heat of a single reservoir. Kelvin's form of the second law allows
only `W ≤ 0`. So `∑ Q i / T i ≤ 0`. -/
@[book "der:ent-clausius"]
theorem ent_clausius {ι : Type*} (s : Finset ι) {Q Q₀ T : ι → ℝ} {T₀ W : ℝ} (hT₀ : 0 < T₀)
    (hC : ∀ i ∈ s, Q₀ i / T₀ = Q i / T i) (hW : W = ∑ i ∈ s, Q₀ i) (hK : W ≤ 0) :
    ∑ i ∈ s, Q i / T i ≤ 0 := by
  rw [← Finset.sum_congr rfl hC, ← Finset.sum_div, ← hW]
  exact div_nonpos_of_nonpos_of_nonneg hK hT₀.le

/-- **Derivation (the sum does not depend on the path).** `Rev A B` are the reversible paths from
the state `A` to the state `B`, and `I` is the sum of `δQ / T` on a path. A path run backward has
the sum with the other sign. A path from `A` to `B` and a path from `B` to `A` make a reversible
cycle, and the sum round it is zero. Then the sum is the same on any two reversible paths from `A`
to `B`. -/
@[book "der:ent-state-function"]
theorem ent_state_function {State : Type*} {Rev : State → State → Type*}
    {I : ∀ {A B : State}, Rev A B → ℝ} {back : ∀ {A B : State}, Rev A B → Rev B A}
    (hback : ∀ {A B : State} (r : Rev A B), I (back r) = -I r)
    (hcycle : ∀ {A B : State} (r : Rev A B) (r' : Rev B A), I r + I r' = 0) {A B : State}
    (r₁ r₂ : Rev A B) : I r₁ = I r₂ := by
  have h := hcycle r₁ (back r₂)
  rw [hback] at h
  linarith

/-- **Derivation (entropy in a real change).** A system goes from the state `A` to the state `B` in
a real process with the sum `I` of `δQ / T`. A reversible path brings it back, and its sum is
`S_A - S_B`. The two together are a cycle, and Clausius's inequality says that the whole sum is at
most zero. So `S_B - S_A ≥ I`. When the process is reversible too, the whole sum is zero, and the
two sides are equal. -/
@[book "der:ent-increase"]
theorem ent_increase {SA SB I Iback : ℝ} (hback : Iback = SA - SB) :
    (I + Iback ≤ 0 → I ≤ SB - SA) ∧ (I + Iback = 0 → SB - SA = I) :=
  ⟨fun h => by linarith, fun h => by linarith⟩

end Physics3.T1
