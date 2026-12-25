/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Physics3.T1.Ch04HeatCapacity

/-!
# T1 Chapter 6: Engines

This module states and proves the Lean boxes of Chapter 6 of the volume T1.

* In the Carnot cycle of an ideal gas `Q_h / T_h = Q_c / T_c`, so the efficiency is
  `1 - T_c / T_h`.
* The efficiency of the Otto cycle of an ideal gas is `1 - 1 / r^(γ - 1)` with the ratio `r` of the
  two volumes.

The heat on an isotherm is the work `∫ p dV` with `p = n R T / V`, and `T V^(γ - 1)` is fixed on
an adiabat (`der:cal-adiabat`). These are assumptions of the statements. Lean checks the
mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Real

/-- The work `∫ n R T / V dV` of an ideal gas on an isotherm is `n R T ln (V₂ / V₁)`. -/
theorem integral_isotherm {nRT V₁ V₂ : ℝ} (h₁ : 0 < V₁) (h₂ : 0 < V₂) :
    ∫ V in V₁..V₂, nRT / V = nRT * log (V₂ / V₁) := by
  simp only [div_eq_mul_inv nRT]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h₁ h₂]

/-- **Derivation (the heats of the Carnot cycle of an ideal gas).** The gas takes in the heat
`Q_h = ∫ n R T_h / V dV` on the isotherm from `V_A` to `V_B > V_A`, and gives out
`Q_c = ∫ n R T_c / V dV` between `V_D` and `V_C`. Two adiabats with `T V^(γ - 1)` fixed join
`B` to `C` and `D` to `A`. Then `Q_h / T_h = Q_c / T_c`, and the efficiency `1 - Q_c / Q_h` is
`1 - T_c / T_h`. -/
@[book "der:eng-carnot"]
theorem eng_carnot {n R Th Tc γ VA VB VC VD Qh Qc : ℝ} (hn : 0 < n) (hR : 0 < R) (hTh : 0 < Th)
    (hTc : 0 < Tc) (hγ : 1 < γ) (hA : 0 < VA) (hAB : VA < VB) (hC : 0 < VC) (hD : 0 < VD)
    (hQh : Qh = ∫ V in VA..VB, n * R * Th / V) (hQc : Qc = ∫ V in VD..VC, n * R * Tc / V)
    (hBC : Th * VB ^ (γ - 1) = Tc * VC ^ (γ - 1)) (hDA : Th * VA ^ (γ - 1) = Tc * VD ^ (γ - 1)) :
    Qh / Th = Qc / Tc ∧ 1 - Qc / Qh = 1 - Tc / Th := by
  have hB : 0 < VB := hA.trans hAB
  have hg : γ - 1 ≠ 0 := by linarith
  have hr : VB / VA = VC / VD := by
    have h1 : (VB / VA) ^ (γ - 1) = (VC / VD) ^ (γ - 1) := by
      rw [div_rpow hB.le hA.le, div_rpow hC.le hD.le,
        div_eq_div_iff (rpow_pos_of_pos hA _).ne' (rpow_pos_of_pos hD _).ne']
      apply mul_left_cancel₀ (mul_pos hTh hTc).ne'
      linear_combination Tc * VD ^ (γ - 1) * hBC - Tc * VC ^ (γ - 1) * hDA
    exact (rpow_left_inj (by positivity) (by positivity) hg).mp h1
  have h1 : Qh = n * R * Th * log (VB / VA) := by rw [hQh, integral_isotherm hA hB]
  have h2 : Qc = n * R * Tc * log (VB / VA) := by rw [hQc, integral_isotherm hD hC, hr]
  have hl : 0 < log (VB / VA) := log_pos ((one_lt_div hA).mpr hAB)
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    field_simp
  · rw [h1, h2]
    field_simp

/-- **Derivation (the efficiency of the Otto cycle).** Heat enters and leaves only in the two steps
at a fixed volume, `Q_h = C_V (T₃ - T₂)` and `Q_c = C_V (T₄ - T₁)`. The two adiabats join the
volumes `V₁` and `V₂ = V₁ / r`, with `T V^(γ - 1)` fixed. Then the efficiency `1 - Q_c / Q_h` is
`1 - 1 / r^(γ - 1)`. -/
@[book "der:eng-otto"]
theorem eng_otto {Cv T₁ T₂ T₃ T₄ V₁ V₂ γ r Qh Qc : ℝ} (hCv : Cv ≠ 0) (hV : 0 < V₂)
    (hr : 0 < r) (hV₁ : V₁ = r * V₂) (hT : T₄ ≠ T₁)
    (h₁₂ : T₁ * V₁ ^ (γ - 1) = T₂ * V₂ ^ (γ - 1))
    (h₃₄ : T₃ * V₂ ^ (γ - 1) = T₄ * V₁ ^ (γ - 1))
    (hQh : Qh = Cv * (T₃ - T₂)) (hQc : Qc = Cv * (T₄ - T₁)) :
    1 - Qc / Qh = 1 - 1 / r ^ (γ - 1) := by
  have hp : V₂ ^ (γ - 1) ≠ 0 := (rpow_pos_of_pos hV _).ne'
  have hrp : r ^ (γ - 1) ≠ 0 := (rpow_pos_of_pos hr _).ne'
  rw [hV₁, mul_rpow hr.le hV.le] at h₁₂ h₃₄
  have h2 : T₂ = T₁ * r ^ (γ - 1) := by
    apply mul_right_cancel₀ hp
    linear_combination -h₁₂
  have h3 : T₃ = T₄ * r ^ (γ - 1) := by
    apply mul_right_cancel₀ hp
    linear_combination h₃₄
  have hd : T₄ - T₁ ≠ 0 := sub_ne_zero.mpr hT
  have hq : Qh = Cv * (T₄ - T₁) * r ^ (γ - 1) := by rw [hQh, h2, h3]; ring
  rw [hq, hQc]
  field_simp

end Physics3.T1
