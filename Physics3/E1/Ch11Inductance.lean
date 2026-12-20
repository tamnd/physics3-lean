/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.Core
import Physics3.E1.Ch10Faraday

/-!
# E1 Chapter 11: Inductance and AC circuits

This module states and proves the Lean boxes of Chapter 11 of the volume E1.

* In an LR circuit, `L dI/dt + R I = ℰ` with `I(0) = 0` has the one solution
  `I(t) = (ℰ / R) (1 - e^{-t/τ})` with `τ = L / R`.
* While the current grows from `0` to `I`, a coil takes the energy `∫₀^I L I' dI' = L I² / 2`.
* In an LC circuit, `q = q₀ cos (ω₀ t)` with `ω₀ = 1 / √(L C)` solves `L q̈ + q / C = 0` with the
  charge `q₀` and no current at `t = 0`, and the energy `q² / (2C) + L I² / 2` is `q₀² / (2C)` at
  each time.
* A driven RLC circuit has the steady charge `q = Re[q̂ e^{iωt}]` with
  `(-ω² L + iωR + 1/C) q̂ = V₀`. Its current phasor is `Î = iω q̂ = V₀ / Z` with
  `Z = R + i(ωL - 1/(ωC))`, and `|Z| = √(R² + X²)`.
* For `R, L, C > 0`, `|Z| ≥ R` with equality exactly at `X = 0`, so the current amplitude is
  largest there, and for `ω > 0`, `X = 0` exactly at `ω₀ = 1 / √(L C)`.
* The mean of `cos 2ωt` over one period is `0`, and the mean of `cos² ωt` is `1 / 2`.
* The mean of the power `V₀ cos (ωt) I₀ cos (ωt - φ)` over one period is `(V₀ I₀ / 2) cos φ`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real

/-- The current `I(t) = (ℰ / R) (1 - e^{-t/τ})` with `τ = L / R` in an LR circuit after the switch
closes at `t = 0`. -/
noncomputable def lrCurrent (ℰ R L t : ℝ) : ℝ :=
  ℰ / R * (1 - exp (-t / (L / R)))

/-- The current of an LR circuit has the derivative `(ℰ / L) e^{-t/τ}`. -/
theorem hasDerivAt_lrCurrent (ℰ R L t : ℝ) :
    HasDerivAt (lrCurrent ℰ R L) (ℰ / R * (exp (-t / (L / R)) * (1 / (L / R)))) t := by
  have h := ((((hasDerivAt_id' t).neg).div_const (L / R)).exp.const_sub 1).const_mul (ℰ / R)
  unfold lrCurrent
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- **Derivation (the current after the switch closes).** Let `R ≠ 0` and `L ≠ 0`. The current
`I(t) = (ℰ / R) (1 - e^{-t/τ})`, with `τ = L / R`, solves `L dI/dt + R I = ℰ` and has `I(0) = 0`.
It is the only such current: each `J` with `L dJ/dt + R J = ℰ` and `J(0) = 0` is equal to `I`. -/
@[book "der:lac-lr-rise"]
theorem lac_lr_rise {ℰ R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) :
    lrCurrent ℰ R L 0 = 0 ∧
      (∀ t, ∃ I', HasDerivAt (lrCurrent ℰ R L) I' t ∧ L * I' + R * lrCurrent ℰ R L t = ℰ) ∧
      ∀ J J' : ℝ → ℝ, (∀ t, HasDerivAt J (J' t) t) → (∀ t, L * J' t + R * J t = ℰ) → J 0 = 0 →
        ∀ t, J t = lrCurrent ℰ R L t := by
  have hI : ∀ t, L * (ℰ / R * (exp (-t / (L / R)) * (1 / (L / R)))) + R * lrCurrent ℰ R L t = ℰ :=
    fun t => by
      unfold lrCurrent
      field_simp
      ring
  refine ⟨by simp [lrCurrent], fun t => ⟨_, hasDerivAt_lrCurrent ℰ R L t, hI t⟩,
    fun J J' hJ hJE hJ0 t => ?_⟩
  -- The difference `J - I`, times `e^{t/τ}`, has the derivative zero.
  have hd : ∀ s, HasDerivAt (fun s => (J s - lrCurrent ℰ R L s) * exp (s / (L / R))) 0 s :=
    fun s => by
      have h := ((hJ s).sub (hasDerivAt_lrCurrent ℰ R L s)).mul
        (((hasDerivAt_id' s).div_const (L / R)).exp)
      convert h using 1
      simp only [Pi.sub_apply]
      have e₁ := hJE s
      have e₂ := hI s
      linear_combination (norm := skip) (-(exp (s / (L / R)) / L)) * (e₁ - e₂)
      field_simp
      ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [hJ0, lrCurrent, neg_zero, zero_div, exp_zero, sub_self, mul_one, mul_zero] at hc
  have := (mul_eq_zero.mp hc).resolve_right (exp_pos _).ne'
  unfold lrCurrent
  linarith [this]

/-- **Derivation (the energy of a coil).** While the current grows from `0` to `I`, the coil takes
the energy `U = ∫₀^I L I' dI' = L I² / 2`. -/
@[book "der:lac-inductor-energy"]
theorem lac_inductor_energy (L I : ℝ) : ∫ x in (0 : ℝ)..I, L * x = L * I ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Derivation (the frequency of an LC circuit).** Let `L > 0` and `C > 0`, and let
`ω₀ = 1 / √(L C)`. The charge `q(t) = q₀ cos (ω₀ t)` has the current `I = dq/dt = -q₀ ω₀ sin (ω₀ t)`
and solves `L dI/dt + q / C = 0`, with `q(0) = q₀` and `I(0) = 0`. The energy
`q² / (2C) + L I² / 2` is `q₀² / (2C)` at each time. -/
@[book "der:lac-lc"]
theorem lac_lc {L C : ℝ} (hL : 0 < L) (hC : 0 < C) (q₀ t : ℝ) :
    HasDerivAt (fun s => q₀ * cos (1 / √(L * C) * s))
        (-q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * t)) t ∧
      HasDerivAt (fun s => -q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * s))
        (-q₀ * (1 / √(L * C)) ^ 2 * cos (1 / √(L * C) * t)) t ∧
      L * (-q₀ * (1 / √(L * C)) ^ 2 * cos (1 / √(L * C) * t)) +
        q₀ * cos (1 / √(L * C) * t) / C = 0 ∧
      q₀ * cos (1 / √(L * C) * 0) = q₀ ∧ -q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * 0) = 0 ∧
      (q₀ * cos (1 / √(L * C) * t)) ^ 2 / (2 * C) +
        L * (-q₀ * (1 / √(L * C)) * sin (1 / √(L * C) * t)) ^ 2 / 2 = q₀ ^ 2 / (2 * C) := by
  set ω₀ := 1 / √(L * C) with hω
  have hLC : 0 < L * C := mul_pos hL hC
  have hω2 : L * ω₀ ^ 2 = 1 / C := by
    rw [hω, div_pow, Real.sq_sqrt hLC.le]
    field_simp
  refine ⟨?_, ?_, ?_, by simp, by simp, ?_⟩
  · convert (((hasDerivAt_id' t).const_mul ω₀).cos).const_mul q₀ using 1
    ring
  · convert (((hasDerivAt_id' t).const_mul ω₀).sin).const_mul (-q₀ * ω₀) using 1
    ring
  · linear_combination (-q₀ * cos (ω₀ * t)) * hω2
  · have hs := sin_sq_add_cos_sq (ω₀ * t)
    linear_combination (q₀ ^ 2 * sin (ω₀ * t) ^ 2 / 2) * hω2 + q₀ ^ 2 / (2 * C) * hs

/-- The signal `Re[z e^{iωt}]` of the phasor `z` at the angular frequency `ω`. -/
noncomputable def phasorSignal (z : ℂ) (ω t : ℝ) : ℝ :=
  (z * Complex.exp (↑(ω * t) * Complex.I)).re

/-- The signal of the phasor `z` is `Re z cos (ωt) - Im z sin (ωt)`. -/
theorem phasorSignal_eq (z : ℂ) (ω t : ℝ) :
    phasorSignal z ω t = z.re * cos (ω * t) - z.im * sin (ω * t) := by
  rw [phasorSignal, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A derivative of a signal multiplies its phasor by `iω`. -/
theorem hasDerivAt_phasorSignal (z : ℂ) (ω t : ℝ) :
    HasDerivAt (phasorSignal z ω) (phasorSignal (Complex.I * ω * z) ω t) t := by
  have e : phasorSignal z ω = fun t => z.re * cos (ω * t) - z.im * sin (ω * t) :=
    funext fun t => phasorSignal_eq z ω t
  rw [e, phasorSignal_eq]
  refine ((((hasDerivAt_id' t).const_mul ω).cos.const_mul z.re).sub
    (((hasDerivAt_id' t).const_mul ω).sin.const_mul z.im)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The impedance `Z = R + i(ωL - 1/(ωC))` of a resistor, a coil and a capacitor in series. -/
noncomputable def impedance (R L C ω : ℝ) : ℂ :=
  R + ↑(ω * L - 1 / (ω * C)) * Complex.I

/-- **Derivation (the current of a driven RLC circuit).** Let `R > 0` and `ω ≠ 0`, and let
the phasor `q̂` obey `(-ω² L + iωR + 1/C) q̂ = V₀`. Then the charge `q(t) = Re[q̂ e^{iωt}]` solves
`L d²q/dt² + R dq/dt + q / C = V₀ cos (ωt)`. The current phasor is `Î = iω q̂ = V₀ / Z` with
`Z = R + i(ωL - 1/(ωC))`, the size of `Z` is `√(R² + X²)` with `X = ωL - 1/(ωC)`, and the
amplitude of the current is `|V₀| / √(R² + X²)`. -/
@[book "der:lac-driven"]
theorem lac_driven {R L C ω V₀ : ℝ} (hR : 0 < R) (hω : ω ≠ 0) {q : ℂ}
    (hq : (-(ω : ℂ) ^ 2 * L + Complex.I * ω * R + 1 / C) * q = V₀) :
    (∀ t, L * deriv (deriv (phasorSignal q ω)) t + R * deriv (phasorSignal q ω) t +
        phasorSignal q ω t / C = V₀ * cos (ω * t)) ∧
      Complex.I * ω * q = V₀ / impedance R L C ω ∧
      ‖impedance R L C ω‖ = √(R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2) ∧
      ‖Complex.I * ω * q‖ = |V₀| / √(R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2) := by
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hZ : impedance R L C ω ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [impedance, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at this
    linarith
  have hnorm : ‖impedance R L C ω‖ = √(R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2) :=
    Complex.norm_add_mul_I _ _
  have hI : Complex.I * ω * q = V₀ / impedance R L C ω := by
    rw [eq_div_iff hZ, ← hq, impedance]
    push_cast
    linear_combination q * ((ω : ℂ) ^ 2 * L - ω * (ω : ℂ)⁻¹ * (C : ℂ)⁻¹) * Complex.I_sq +
      q * (C : ℂ)⁻¹ * mul_inv_cancel₀ hω'
  refine ⟨fun t => ?_, hI, hnorm, ?_⟩
  · have d1 : deriv (phasorSignal q ω) = phasorSignal (Complex.I * ω * q) ω :=
      funext fun t => (hasDerivAt_phasorSignal q ω t).deriv
    have d2 : deriv (phasorSignal (Complex.I * ω * q) ω) =
        phasorSignal (Complex.I * ω * (Complex.I * ω * q)) ω :=
      funext fun t => (hasDerivAt_phasorSignal _ ω t).deriv
    have hq' : (((-ω ^ 2 * L + 1 / C : ℝ) : ℂ) + ((ω * R : ℝ) : ℂ) * Complex.I) * q = V₀ := by
      rw [← hq]
      push_cast
      ring
    have hre := congrArg Complex.re hq'
    have him := congrArg Complex.im hq'
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    rw [d1, d2, phasorSignal_eq, phasorSignal_eq, phasorSignal_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination cos (ω * t) * hre - sin (ω * t) * him
  · rw [hI, norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs]

/-- **Derivation (the smallest impedance).** Let `R > 0`, `L > 0` and `C > 0`. For each `ω`, the
impedance of the series RLC circuit has `|Z| ≥ R`, with equality exactly when
`X = ω L - 1 / (ω C) = 0`, so the current amplitude `|V₀| / |Z|` is at most `|V₀| / R`. For
`ω > 0`, `X = 0` exactly when `ω = ω₀ = 1 / √(L C)`. -/
@[book "der:lac-z-minimum"]
theorem lac_z_minimum {R L C : ℝ} (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) :
    (∀ ω, R ≤ ‖impedance R L C ω‖) ∧
    (∀ ω, ‖impedance R L C ω‖ = R ↔ ω * L - 1 / (ω * C) = 0) ∧
    (∀ V₀ ω, |V₀| / ‖impedance R L C ω‖ ≤ |V₀| / R) ∧
    ∀ ω, 0 < ω → (ω * L - 1 / (ω * C) = 0 ↔ ω = 1 / √(L * C)) := by
  have hnorm : ∀ ω, ‖impedance R L C ω‖ = √(R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2) :=
    fun ω => Complex.norm_add_mul_I _ _
  have hle : ∀ ω, R ≤ ‖impedance R L C ω‖ := fun ω => by
    rw [hnorm]
    calc R = √(R ^ 2) := (Real.sqrt_sq hR.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ω * L - 1 / (ω * C))])
  refine ⟨hle, fun ω => ?_, fun V₀ ω => div_le_div_of_nonneg_left (abs_nonneg V₀) hR (hle ω),
    fun ω hω => ?_⟩
  · rw [hnorm]
    constructor
    · intro h
      have h2 := Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2)
      rw [h] at h2
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    · intro h
      rw [h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR.le]
  · have hs : 0 < √(L * C) := Real.sqrt_pos.mpr (mul_pos hL hC)
    have hs2 : √(L * C) ^ 2 = L * C := Real.sq_sqrt (mul_pos hL hC).le
    have key : ω * L - 1 / (ω * C) =
        (ω * √(L * C) - 1) * (ω * √(L * C) + 1) / (ω * C) := by
      field_simp
      linear_combination (-ω ^ 2) * hs2
    have hpos : 0 < ω * √(L * C) + 1 := by positivity
    rw [key, div_eq_zero_iff, mul_eq_zero, eq_div_iff hs.ne']
    constructor
    · rintro ((h | h) | h)
      · linarith
      · linarith
      · exact absurd h (by positivity)
    · intro h
      left; left; linarith

/-- **Derivation (the mean of the square of a cosine).** Let `ω ≠ 0`. Over one period `2π / ω`,
from any time `t₀`, the mean of `cos 2ωt` is `0`. With `cos² ωt = (1 + cos 2ωt) / 2`, the mean of
`cos² ωt` is `1 / 2`. -/
@[book "der:lac-cos2-mean"]
theorem lac_cos2_mean {ω : ℝ} (hω : ω ≠ 0) (t₀ : ℝ) :
    ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, cos (2 * ω * t) = 0 ∧
    (∀ t, cos (ω * t) ^ 2 = (1 + cos (2 * ω * t)) / 2) ∧
    ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, cos (ω * t) ^ 2 = 1 / 2 := by
  refine ⟨?_, fun t => ?_, mean_cos_sq hω t₀⟩
  · have hb : 2 * ω * (t₀ + 2 * π / ω) = 2 * ω * t₀ + 2 * π + 2 * π := by
      field_simp
      ring
    have h := intervalIntegral.integral_comp_mul_left (fun x => cos x)
      (mul_ne_zero two_ne_zero hω) (a := t₀) (b := t₀ + 2 * π / ω)
    simp only [hb, integral_cos, sin_add_two_pi, sub_self, smul_zero] at h
    rw [h, mul_zero]
  · rw [cos_sq, show 2 * (ω * t) = 2 * ω * t by ring]
    ring

/-- **Derivation (the mean power of an AC circuit).** Let `ω ≠ 0`. The power
`p = V₀ cos (ωt) I₀ cos (ωt - φ)` is `(V₀ I₀ / 2) (cos φ + cos (2ωt - φ))` at each time, and its
mean over one period `2π / ω` is `P = (V₀ I₀ / 2) cos φ`. -/
@[book "der:lac-power"]
theorem lac_power {ω : ℝ} (hω : ω ≠ 0) (V₀ I₀ φ t₀ : ℝ) :
    (∀ t, V₀ * cos (ω * t) * (I₀ * cos (ω * t - φ)) =
        V₀ * I₀ / 2 * (cos φ + cos (2 * ω * t - φ))) ∧
      ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, V₀ * cos (ω * t) * (I₀ * cos (ω * t - φ)) =
        V₀ * I₀ / 2 * cos φ := by
  have hp : ∀ t, V₀ * cos (ω * t) * (I₀ * cos (ω * t - φ)) =
      V₀ * I₀ / 2 * (cos φ + cos (2 * ω * t - φ)) := by
    intro t
    have e₁ : cos (2 * ω * t - φ) =
        cos (ω * t) * cos (ω * t - φ) - sin (ω * t) * sin (ω * t - φ) := by
      rw [show 2 * ω * t - φ = ω * t + (ω * t - φ) by ring, cos_add]
    have e₂ : cos φ = cos (ω * t) * cos (ω * t - φ) + sin (ω * t) * sin (ω * t - φ) := by
      rw [← cos_sub, sub_sub_cancel]
    rw [e₁, e₂]
    ring
  refine ⟨hp, ?_⟩
  have hb : 2 * ω * (t₀ + 2 * π / ω) - φ = (2 * ω * t₀ - φ) + 2 * π + 2 * π := by
    field_simp
    ring
  have hc := intervalIntegral.integral_comp_mul_sub (fun u => cos u) (a := t₀)
    (b := t₀ + 2 * π / ω) (mul_ne_zero two_ne_zero hω) φ
  simp only [hb, integral_cos, sin_add_two_pi, sub_self, smul_zero] at hc
  simp only [hp]
  have hi : IntervalIntegrable (fun t => cos (2 * ω * t - φ)) MeasureTheory.volume t₀
      (t₀ + 2 * π / ω) :=
    (by fun_prop : Continuous fun t => cos (2 * ω * t - φ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hi, hc, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

end Physics3.E1
