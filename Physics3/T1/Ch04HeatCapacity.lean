/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Physics3.Core

/-!
# T1 Chapter 4: Heat capacity and latent heat

This module states and proves the Lean boxes of Chapter 4 of the volume T1.

* For an ideal gas that is warmed at a fixed pressure, `C_p - C_V = n R`.
* On an adiabat of an ideal gas with a fixed `C_V`, the products `T V^(γ - 1)` and `p V^γ` have the
  same values at any two states.

The ideal-gas law `p V = n R T`, the energy `U = C_V T` and the first law are assumptions of the
statements. Lean checks the mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Real Set

/-- **Derivation (the difference of the two heat capacities).** An ideal gas is warmed at the fixed
pressure `p` from `T₁` to `T₂ ≠ T₁`, and its volume goes from `V₁` to `V₂`. The change of its
internal energy is `C_V (T₂ - T₁)`. The heat `Q` is this change and the work `p (V₂ - V₁)` that
the gas gives out, and it defines `C_p` by `Q = C_p (T₂ - T₁)`. Then `C_p - C_V = n R`. -/
@[book "der:cal-cp-cv"]
theorem cal_cp_cv {n R p T₁ T₂ V₁ V₂ Cv Cp ΔU Q : ℝ} (hT : T₁ ≠ T₂)
    (h₁ : p * V₁ = n * R * T₁) (h₂ : p * V₂ = n * R * T₂) (hU : ΔU = Cv * (T₂ - T₁))
    (hQ : Q = ΔU + p * (V₂ - V₁)) (hCp : Q = Cp * (T₂ - T₁)) :
    Cp - Cv = n * R := by
  have h : (Cp - Cv - n * R) * (T₂ - T₁) = 0 := by
    linear_combination -hCp + hQ + hU + h₂ - h₁
  have h0 := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hT.symm)
  linarith

/-- On an adiabat the derivative of `T V^(γ - 1)` along the volume is zero. Here `T` is the
temperature as a function of the volume, and `C_V T' = -n R T / V` is the first law for a step
with no heat, with `n R = (γ - 1) C_V`. -/
theorem hasDerivAt_adiabat {T : ℝ → ℝ} {T' Cv nR γ V : ℝ} (hV : 0 < V) (hCv : Cv ≠ 0)
    (hγ : nR = (γ - 1) * Cv) (hT : HasDerivAt T T' V) (h : Cv * T' = -(nR * T V / V)) :
    HasDerivAt (fun v => T v * v ^ (γ - 1)) 0 V := by
  have hT' : T' = -((γ - 1) * T V / V) := by
    apply mul_left_cancel₀ hCv
    rw [h, hγ]
    ring
  convert hT.mul (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hV.ne')) using 1
  rw [Real.rpow_sub_one hV.ne' (γ - 1), hT']
  field_simp
  ring

/-- **Derivation (the adiabat of an ideal gas).** Let `C_V ≠ 0` be fixed, `C_p - C_V = n R` and
`γ = C_p / C_V`. Along a quasi-static path with no heat the temperature `T(V)` of an ideal gas
obeys `C_V dT/dV = -p` with `p = n R T / V`, at each volume `V > 0`. Then `T V^(γ - 1)` is the same
at any two volumes, and so is `p V^γ`. -/
@[book "der:cal-adiabat"]
theorem cal_adiabat {T T' p : ℝ → ℝ} {Cv Cp n R γ : ℝ} (hCv : Cv ≠ 0) (hC : Cp - Cv = n * R)
    (hγ : γ = Cp / Cv) (hT : ∀ V, 0 < V → HasDerivAt T (T' V) V)
    (hp : ∀ V, 0 < V → p V = n * R * T V / V) (hU : ∀ V, 0 < V → Cv * T' V = -p V)
    {V₁ V₂ : ℝ} (h₁ : 0 < V₁) (h₂ : 0 < V₂) :
    T V₁ * V₁ ^ (γ - 1) = T V₂ * V₂ ^ (γ - 1) ∧ p V₁ * V₁ ^ γ = p V₂ * V₂ ^ γ := by
  have hnR : n * R = (γ - 1) * Cv := by
    rw [hγ, sub_mul, div_mul_cancel₀ _ hCv, one_mul, hC]
  have hd : ∀ V ∈ Ioi (0 : ℝ), HasDerivAt (fun v => T v * v ^ (γ - 1)) 0 V := fun V hV =>
    hasDerivAt_adiabat hV hCv hnR (hT V hV) (by rw [hU V hV, hp V hV])
  have hc : T V₁ * V₁ ^ (γ - 1) = T V₂ * V₂ ^ (γ - 1) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun V hV => (hd V hV).differentiableAt.differentiableWithinAt)
      (fun V hV => (hd V hV).deriv) h₁ h₂
  have hpow : ∀ V, 0 < V → p V * V ^ γ = n * R * (T V * V ^ (γ - 1)) := fun V hV => by
    rw [hp V hV, Real.rpow_sub_one hV.ne' γ]
    ring
  exact ⟨hc, by rw [hpow V₁ h₁, hpow V₂ h₂, hc]⟩

end Physics3.T1
