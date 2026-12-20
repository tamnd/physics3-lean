/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Physics3.Core

/-!
# E1 Chapter 12: The equations of Maxwell

This module states and proves the Lean boxes of Chapter 12 of the volume E1.

* The equations in matter. With `ρ = ρ_f - ∇·P` and `J = J_f + ∂P/∂t + ∇×M`, Gauss's law
  `∇·E = ρ / ε₀` holds exactly when `∇·D = ρ_f` with `D = ε₀ E + P`, and the Ampère-Maxwell law
  `∇×B = μ₀ J + μ₀ ε₀ ∂E/∂t` holds exactly when `∇×H = J_f + ∂D/∂t` with `H = B / μ₀ - M`. The
  proof uses only that the divergence, the curl and the time derivative are linear.
* The speed `c = 1 / √(ε₀ μ₀)` has `ln c = -ln ε₀ / 2 - ln μ₀ / 2`, its relative change is
  `-1/2` times the relative change of each input, and independent relative uncertainties
  `u_ε` and `u_μ` give the relative uncertainty `√(u_ε² + u_μ²) / 2`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real

/-- **Derivation (the equations of Maxwell in matter).** Let the divergence `div`, the curl
`curl` and the time derivative `dt` be linear maps, and let `ε₀ ≠ 0` and `μ₀ ≠ 0`. Split the
charge density as `ρ = ρ_f - div P` and the current density as `J = J_f + dt P + curl M`. Then
Gauss's law `div E = ρ / ε₀` holds exactly when `div D = ρ_f` with `D = ε₀ E + P`, and the
Ampère-Maxwell law `curl B = μ₀ J + μ₀ ε₀ dt E` holds exactly when `curl H = J_f + dt D` with
`H = B / μ₀ - M`. -/
@[book "der:mxw-matter"]
theorem mxw_matter {S V : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup V] [Module ℝ V]
    (div : V →ₗ[ℝ] S) (curl dt : V →ₗ[ℝ] V) {ε₀ μ₀ : ℝ} (hε : ε₀ ≠ 0) (hμ : μ₀ ≠ 0)
    (E B P M Jf : V) (ρf : S) :
    (div E = ε₀⁻¹ • (ρf - div P) ↔ div (ε₀ • E + P) = ρf) ∧
    (curl B = μ₀ • (Jf + dt P + curl M) + (μ₀ * ε₀) • dt E ↔
      curl (μ₀⁻¹ • B - M) = Jf + dt (ε₀ • E + P)) := by
  constructor
  · constructor
    · intro h
      rw [map_add, map_smul, h, smul_smul, mul_inv_cancel₀ hε, one_smul, sub_add_cancel]
    · intro h
      rw [← h, map_add, map_smul, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hε, one_smul]
  · constructor
    · intro h
      simp only [map_sub, map_add, map_smul, h, smul_add, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ hμ, one_smul, one_mul]
      abel
    · intro h
      have hB : curl B = μ₀ • curl (μ₀⁻¹ • B - M) + μ₀ • curl M := by
        rw [map_sub, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul, sub_add_cancel]
      rw [hB, h, map_add, map_smul]
      simp only [smul_add, smul_smul]
      abel

/-- The speed `c = 1 / √(ε₀ μ₀)` from the two constants `ε₀` and `μ₀`. -/
noncomputable def lightSpeed (ε μ : ℝ) : ℝ :=
  (√(ε * μ))⁻¹

/-- The derivative of `c` in `ε₀` is `-c / (2 ε₀)`. -/
theorem hasDerivAt_lightSpeed_left {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    HasDerivAt (fun e => lightSpeed e μ) (-lightSpeed ε μ / (2 * ε)) ε := by
  have hp : 0 < ε * μ := mul_pos hε hμ
  have hs : √(ε * μ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hε' : ε ≠ 0 := hε.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  have h := (((hasDerivAt_id' ε).mul_const μ).sqrt hp.ne').inv hs
  refine h.congr_deriv ?_
  rw [Real.sq_sqrt hp.le, lightSpeed]
  field_simp

/-- The derivative of `c` in `μ₀` is `-c / (2 μ₀)`. -/
theorem hasDerivAt_lightSpeed_right {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    HasDerivAt (fun m => lightSpeed ε m) (-lightSpeed ε μ / (2 * μ)) μ := by
  have hp : 0 < ε * μ := mul_pos hε hμ
  have hs : √(ε * μ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hε' : ε ≠ 0 := hε.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  have h := (((hasDerivAt_id' μ).const_mul ε).sqrt hp.ne').inv hs
  refine h.congr_deriv ?_
  rw [Real.sq_sqrt hp.le, lightSpeed]
  field_simp

/-- **Derivation (the uncertainty of the speed).** Let `ε₀ > 0` and `μ₀ > 0`, and
`c = 1 / √(ε₀ μ₀)`. Then `ln c = -ln ε₀ / 2 - ln μ₀ / 2`. The derivatives give the relative
change of `c` per relative change of each input, `(ε₀ / c) ∂c/∂ε₀ = -1/2` and
`(μ₀ / c) ∂c/∂μ₀ = -1/2`. Independent relative uncertainties `u_ε` and `u_μ` add in squares, and
give `√((u_ε / 2)² + (u_μ / 2)²) = √(u_ε² + u_μ²) / 2`. -/
@[book "der:mxw-c-uncertainty"]
theorem mxw_c_uncertainty {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    log (lightSpeed ε μ) = -(1 / 2) * log ε - 1 / 2 * log μ ∧
    HasDerivAt (fun e => lightSpeed e μ) (-lightSpeed ε μ / (2 * ε)) ε ∧
    HasDerivAt (fun m => lightSpeed ε m) (-lightSpeed ε μ / (2 * μ)) μ ∧
    ε / lightSpeed ε μ * (-lightSpeed ε μ / (2 * ε)) = -1 / 2 ∧
    μ / lightSpeed ε μ * (-lightSpeed ε μ / (2 * μ)) = -1 / 2 ∧
    ∀ uε uμ : ℝ, √((-1 / 2 * uε) ^ 2 + (-1 / 2 * uμ) ^ 2) = 1 / 2 * √(uε ^ 2 + uμ ^ 2) := by
  have hp : 0 < ε * μ := mul_pos hε hμ
  have hc : lightSpeed ε μ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hp).ne'
  have hε' : ε ≠ 0 := hε.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  refine ⟨?_, hasDerivAt_lightSpeed_left hε hμ, hasDerivAt_lightSpeed_right hε hμ, ?_, ?_,
    fun uε uμ => ?_⟩
  · rw [lightSpeed, Real.log_inv, Real.log_sqrt hp.le, Real.log_mul hε' hμ']
    ring
  · field_simp
  · field_simp
  · rw [show (-1 / 2 * uε) ^ 2 + (-1 / 2 * uμ) ^ 2 = (1 / 2) ^ 2 * (uε ^ 2 + uμ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

end Physics3.E1
