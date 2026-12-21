/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Physics3.Core

/-!
# E1 Chapter 10: Faraday's law

This module states and proves the Lean boxes of Chapter 10 of the volume E1.

* A rod of mass `m` coasts on rails through a resistor `R` in a field `B`, with the rails `l`
  apart. Its speed obeys `m v' = -(B² l² / R) v`, and `v = v₀ e^{-t/τ}` with `τ = m R / (B² l²)` is
  its one solution with `v(0) = v₀`. It coasts the distance `v₀ τ`, and the heat in the resistor
  is `m v₀² / 2`, the kinetic energy at the start. With the other sign of Faraday's law the speed
  would be `v₀ e^{t/τ}`, and the kinetic energy and the heat together would grow by
  `m v₀² (e^{2t/τ} - 1) > 0` with nothing that pays for it.
* The power of the push on the rod is `F v = B² l² v² / R = ℰ² / R = I² R`.
* A coil with the flux `N B A cos ωt` has the emf `N B A ω sin ωt`, with the peak `N B A ω` and
  the RMS value `N B A ω / √2`.
* In a long solenoid of radius `R`, the induced field on a circle of radius `r` is
  `(r / 2) dB/dt` inside and `(R² / (2r)) dB/dt` outside, and it is continuous.
* An ideal transformer has `V_s / V_p = N_s / N_p` and `I_s / I_p = N_p / N_s`, and a constant
  flux gives no voltage.
* For a fixed power `P` and line resistance `R`, the line loss is `P² R / V²`.
* The integral of the drag on a magnet in a pipe: `∫ u² / (1 + u²)⁵ du = 5π / 128` over the real
  line, and `∫ z² / (z² + a²)⁵ dz = 5π / (128 a⁷)` for `a > 0`.

The line loss (in the estimate `est:far-grid`) and the pipe integral (in the exercise
`exr:far-pipe-integral`) have no `@[book]` attribute: only definitions, laws, models, derivations
and theorems take a tie here. Each declaration that carries a statement of the book has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Physics3.E1

open Real MeasureTheory Filter Topology Set

/-! ## Means over a period -/

/-- The mean of `sin² (ωt)` over one period `2π / ω`, from any time `t₀`, is `1 / 2`. -/
theorem mean_sin_sq {ω : ℝ} (hω : ω ≠ 0) (t₀ : ℝ) :
    ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, sin (ω * t) ^ 2 = 1 / 2 := by
  have hb : ω * (t₀ + 2 * π / ω) = ω * t₀ + 2 * π := by
    field_simp
  have h := intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hω (a := t₀)
    (b := t₀ + 2 * π / ω)
  simp only [hb, integral_sin_sq, sin_add_two_pi, cos_add_two_pi, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

/-- The mean of `cos² (ωt)` over one period `2π / ω`, from any time `t₀`, is `1 / 2`. -/
theorem mean_cos_sq {ω : ℝ} (hω : ω ≠ 0) (t₀ : ℝ) :
    ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, cos (ω * t) ^ 2 = 1 / 2 := by
  have hb : ω * (t₀ + 2 * π / ω) = ω * t₀ + 2 * π := by
    field_simp
  have h := intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hω (a := t₀)
    (b := t₀ + 2 * π / ω)
  simp only [hb, integral_cos_sq, sin_add_two_pi, cos_add_two_pi, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

/-! ## The rod on rails -/

/-- The time constant `τ = m R / (B² l²)` of a rod of mass `m` on rails `l` apart, in the field
`B`, through the resistance `R`. -/
noncomputable def coastTime (m R B l : ℝ) : ℝ :=
  m * R / (B ^ 2 * l ^ 2)

theorem coastTime_pos {m R B l : ℝ} (hm : 0 < m) (hR : 0 < R) (hBl : B * l ≠ 0) :
    0 < coastTime m R B l := by
  have : 0 < B ^ 2 * l ^ 2 := by rw [← mul_pow]; positivity
  unfold coastTime
  positivity

/-- **Derivation (the rod that coasts).** Let `m > 0`, `R > 0` and `B l ≠ 0`, and let
`τ = m R / (B² l²)`. The speed `v = v₀ e^{-t/τ}` solves `m v' = -(B² l² / R) v`, and it is the
only solution with `v(0) = v₀`. The rod coasts the distance `∫₀^∞ v dt = v₀ τ`, and the heat in
the resistor is `∫₀^∞ (B² l² / R) v² dt = m v₀² / 2`. -/
@[book "der:far-coast"]
theorem far_coast {m R B l : ℝ} (hm : 0 < m) (hR : 0 < R) (hBl : B * l ≠ 0) (v₀ : ℝ) :
    (∀ t, ∃ a, HasDerivAt (fun s => v₀ * exp (-s / coastTime m R B l)) a t ∧
      m * a = -(B ^ 2 * l ^ 2 / R) * (v₀ * exp (-t / coastTime m R B l))) ∧
    (∀ w w' : ℝ → ℝ, (∀ t, HasDerivAt w (w' t) t) →
      (∀ t, m * w' t = -(B ^ 2 * l ^ 2 / R) * w t) → w 0 = v₀ →
        ∀ t, w t = v₀ * exp (-t / coastTime m R B l)) ∧
    ∫ t in Ioi 0, v₀ * exp (-t / coastTime m R B l) = v₀ * coastTime m R B l ∧
    ∫ t in Ioi 0, B ^ 2 * l ^ 2 / R * (v₀ * exp (-t / coastTime m R B l)) ^ 2 =
      m * v₀ ^ 2 / 2 := by
  have hB : B ≠ 0 := left_ne_zero_of_mul hBl
  have hl : l ≠ 0 := right_ne_zero_of_mul hBl
  have hτ := coastTime_pos hm hR hBl
  set τ := coastTime m R B l with hτdef
  refine ⟨fun t => ⟨v₀ * (exp (-t / τ) * (-1 / τ)),
    (((hasDerivAt_id' t).neg.div_const τ).exp).const_mul v₀, ?_⟩, ?_, ?_, ?_⟩
  · rw [hτdef, coastTime]
    field_simp
  · intro w w' hw hww' hw0 t
    -- `w(s) e^{s/τ}` has the derivative zero.
    have hd : ∀ s, HasDerivAt (fun s => w s * exp (s / τ)) 0 s := fun s => by
      have h := (hw s).mul (((hasDerivAt_id' s).div_const τ).exp)
      convert h using 1
      have e₁ := hww' s
      rw [hτdef, coastTime]
      linear_combination (norm := skip) (-(exp (s / (m * R / (B ^ 2 * l ^ 2))) / m)) * e₁
      field_simp
      ring
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [hw0, zero_div, exp_zero, mul_one] at hc
    have he : exp (t / τ) * exp (-t / τ) = 1 := by
      rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
    linear_combination exp (-t / τ) * hc - w t * he
  · have hf : (fun t => v₀ * exp (-t / τ)) = fun t => v₀ * exp (-τ⁻¹ * t) := by
      funext t
      rw [neg_div, div_eq_inv_mul, neg_mul]
    rw [hf, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ))]
    field_simp
    simp
  · have hf : (fun t => B ^ 2 * l ^ 2 / R * (v₀ * exp (-t / τ)) ^ 2) =
        fun t => B ^ 2 * l ^ 2 / R * v₀ ^ 2 * exp (-(2 / τ) * t) := by
      funext t
      rw [show -(2 / τ) * t = -t / τ + -t / τ by ring, exp_add]
      ring
    rw [hf, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
    rw [hτdef, coastTime]
    field_simp
    simp

/-- The other sign of Faraday's law. Let `m > 0`, `R > 0`, `B l ≠ 0` and `τ = m R / (B² l²)`.
The speed `v = v₀ e^{t/τ}` solves `v' = v / τ`. At the time `t`, the kinetic energy and the heat
`∫₀^t (B² l² / R) v² ds` together exceed the kinetic energy at the start by
`m v₀² (e^{2t/τ} - 1)`, which is positive for `t > 0` and `v₀ ≠ 0`. -/
theorem far_coast_wrong_sign {m R B l : ℝ} (hm : 0 < m) (hR : 0 < R) (hBl : B * l ≠ 0)
    (v₀ t : ℝ) :
    HasDerivAt (fun s => v₀ * exp (s / coastTime m R B l))
      (v₀ * exp (t / coastTime m R B l) / coastTime m R B l) t ∧
    m * (v₀ * exp (t / coastTime m R B l)) ^ 2 / 2 +
        (∫ s in (0 : ℝ)..t, B ^ 2 * l ^ 2 / R * (v₀ * exp (s / coastTime m R B l)) ^ 2) -
        m * v₀ ^ 2 / 2 = m * v₀ ^ 2 * (exp (2 * t / coastTime m R B l) - 1) ∧
    (0 < t → v₀ ≠ 0 → 0 < m * v₀ ^ 2 * (exp (2 * t / coastTime m R B l) - 1)) := by
  have hB : B ≠ 0 := left_ne_zero_of_mul hBl
  have hl : l ≠ 0 := right_ne_zero_of_mul hBl
  have hτ := coastTime_pos hm hR hBl
  set τ := coastTime m R B l with hτdef
  refine ⟨?_, ?_, fun ht hv => ?_⟩
  · have h := (((hasDerivAt_id' t).div_const τ).exp).const_mul v₀
    convert h using 1
    ring
  · have hf : (fun s => B ^ 2 * l ^ 2 / R * (v₀ * exp (s / τ)) ^ 2) =
        fun s => B ^ 2 * l ^ 2 / R * v₀ ^ 2 * exp ((2 / τ) * s) := by
      funext s
      rw [show 2 / τ * s = s / τ + s / τ by ring, exp_add]
      ring
    have hc : (2 / τ) ≠ 0 := by positivity
    have hi := intervalIntegral.integral_comp_mul_left (fun x => exp x) hc (a := 0) (b := t)
    simp only [integral_exp, mul_zero, exp_zero, smul_eq_mul] at hi
    rw [hf, intervalIntegral.integral_const_mul, hi]
    have he : exp (t / τ) ^ 2 = exp (2 * t / τ) := by
      rw [sq, ← exp_add]
      ring_nf
    have he' : exp (2 / τ * t) = exp (2 * t / τ) := by ring_nf
    rw [mul_pow, he, he', hτdef, coastTime]
    field_simp
    ring
  · have h1 : 1 < exp (2 * t / τ) := one_lt_exp_iff.mpr (by positivity)
    have h2 : 0 < m * v₀ ^ 2 := by positivity
    nlinarith

/-- **Derivation (the power of the push).** With the emf `ℰ = B l v`, the current `I = ℰ / R`
and the force `F = I l B`, the force is `F = B² l² v / R` (`eq:far-rod-force`), and the push does
work at the rate `F v = B² l² v² / R = ℰ² / R = I² R` (`eq:far-rod-power`). -/
@[book "der:far-rod-power"]
theorem far_rod_power (B l v : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (B * l * v / R) * l * B = B ^ 2 * l ^ 2 * v / R ∧
      (B * l * v / R) * l * B * v = B ^ 2 * l ^ 2 * v ^ 2 / R ∧
      (B * l * v / R) * l * B * v = (B * l * v) ^ 2 / R ∧
      (B * l * v / R) * l * B * v = (B * l * v / R) ^ 2 * R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-! ## The generator -/

/-- **Derivation (the emf of a generator)**, `eq:far-generator`. A coil of `N` turns of area `A`
turns at the rate `ω ≠ 0` in the field `B`, with the flux linkage `N B A cos ωt`. Then the emf
`-dΦ/dt` is `N B A ω sin ωt`, its peak is `N B A ω`, and its RMS value over a period is
`|N B A ω| / √2`. -/
@[book "der:far-generator"]
theorem far_generator (N B A : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t₀ : ℝ) :
    (∀ t, HasDerivAt (fun s => N * B * A * cos (ω * s)) (-(N * B * A * ω * sin (ω * t))) t) ∧
    (∀ t, |N * B * A * ω * sin (ω * t)| ≤ |N * B * A * ω|) ∧
    N * B * A * ω * sin (ω * (π / (2 * ω))) = N * B * A * ω ∧
    √(ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, (N * B * A * ω * sin (ω * t)) ^ 2) =
      |N * B * A * ω| / √2 := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).const_mul ω).cos).const_mul (N * B * A)
    convert h using 1
    ring
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  · rw [show ω * (π / (2 * ω)) = π / 2 by field_simp, sin_pi_div_two, mul_one]
  · have hf : (fun t => (N * B * A * ω * sin (ω * t)) ^ 2) =
        fun t => (N * B * A * ω) ^ 2 * sin (ω * t) ^ 2 := by
      funext t
      ring
    have hm := mean_sin_sq hω t₀
    rw [hf, intervalIntegral.integral_const_mul,
      show ω / (2 * π) * ((N * B * A * ω) ^ 2 * ∫ t in t₀..t₀ + 2 * π / ω, sin (ω * t) ^ 2) =
        (N * B * A * ω) ^ 2 * (ω / (2 * π) * ∫ t in t₀..t₀ + 2 * π / ω, sin (ω * t) ^ 2) by ring,
      hm, ← div_eq_mul_one_div, sqrt_div' _ zero_le_two, sqrt_sq_eq_abs]

/-! ## The induced field of a solenoid -/

/-- The flux of the field `B` of a long solenoid of radius `R` through a disc of radius `r` on its
axis: `π r² B` inside, `r ≤ R`, and `π R² B` outside. -/
noncomputable def discFlux (R r B : ℝ) : ℝ :=
  π * min r R ^ 2 * B

/-- The size of the induced electric field on a circle of radius `r` round the axis of a long
solenoid of radius `R`, from `E · 2πr = dΦ/dt`, when the field inside changes at the rate `B'`. -/
noncomputable def solenoidField (R r B' : ℝ) : ℝ :=
  discFlux R r B' / (2 * π * r)

/-- **Derivation (the induced field of a solenoid).** Let the field `B(t)` of a long solenoid of
radius `R` have the derivative `B'` at `t`, and let `r > 0`. The flux through the disc of radius
`r` has the derivative `discFlux R r B'`, and the field `E` with `E · 2πr = dΦ/dt` is
`E = (r / 2) B'` for `r ≤ R` and `E = (R² / (2r)) B'` for `r ≥ R`. At `r = R` both formulas
hold, and `E` is continuous in `r > 0`. -/
@[book "der:far-solenoid-e"]
theorem far_solenoid_e (R : ℝ) {B : ℝ → ℝ} {B' t r : ℝ} (hB : HasDerivAt B B' t) (hr : 0 < r) :
    HasDerivAt (fun s => discFlux R r (B s)) (discFlux R r B') t ∧
    solenoidField R r B' * (2 * π * r) = discFlux R r B' ∧
    (r ≤ R → solenoidField R r B' = r / 2 * B') ∧
    (R ≤ r → solenoidField R r B' = R ^ 2 / (2 * r) * B') ∧
    ContinuousOn (fun r => solenoidField R r B') (Ioi 0) := by
  refine ⟨hB.const_mul (π * min r R ^ 2), ?_, fun h => ?_, fun h => ?_, ?_⟩
  · unfold solenoidField
    field_simp
  · unfold solenoidField discFlux
    rw [min_eq_left h]
    field_simp
  · unfold solenoidField discFlux
    rw [min_eq_right h]
    field_simp
  · unfold solenoidField discFlux
    exact (by fun_prop : Continuous fun r => π * min r R ^ 2 * B').continuousOn.div
      (by fun_prop : Continuous fun r : ℝ => 2 * π * r).continuousOn
      fun r hr => by have : (0 : ℝ) < r := hr; positivity

/-! ## The transformer and the grid -/

/-- **Derivation (the ratio of the voltages)**, `eq:far-transformer`. With one flux `Φ` through
both coils, changing at the rate `Φ' ≠ 0`, `V_p = N_p Φ'` and `V_s = N_s Φ'` give
`V_s / V_p = N_s / N_p`. With no loss, `V_p I_p = V_s I_s`, the currents have
`I_s / I_p = N_p / N_s`. A constant flux gives `V_s = 0`. -/
@[book "der:far-transformer"]
theorem far_transformer {Np Ns Φ' Ip Is : ℝ} (hNp : Np ≠ 0) (hNs : Ns ≠ 0) (hΦ : Φ' ≠ 0)
    (hIp : Ip ≠ 0) (hP : Np * Φ' * Ip = Ns * Φ' * Is) :
    Ns * Φ' / (Np * Φ') = Ns / Np ∧ Is / Ip = Np / Ns ∧
      ∀ Φ₀ t : ℝ, Ns * deriv (fun _ : ℝ => Φ₀) t = 0 := by
  refine ⟨by field_simp, ?_, fun Φ₀ t => by simp⟩
  rw [div_eq_div_iff hIp hNs]
  have := mul_right_cancel₀ hΦ (by linear_combination hP : Np * Ip * Φ' = Ns * Is * Φ')
  linarith

/-- The loss in a line (`est:far-grid`). A line of resistance `R` carries the power `P` at the
voltage `V ≠ 0`, with the current `P / V`. Its loss is `P² R / V²`, and at the voltage `k V` it is
`1 / k²` of that. -/
theorem far_line_loss (P R : ℝ) {V k : ℝ} (hV : V ≠ 0) (hk : k ≠ 0) :
    (P / V) ^ 2 * R = P ^ 2 * R / V ^ 2 ∧
      (P / (k * V)) ^ 2 * R = (P ^ 2 * R / V ^ 2) / k ^ 2 := by
  constructor <;> field_simp

/-! ## The magnet in a pipe -/

/-- An antiderivative of `u² / (1 + u²)⁵`. -/
noncomputable def pipeAntideriv (u : ℝ) : ℝ :=
  5 / 128 * arctan u + u * (1 + u ^ 2)⁻¹ *
    (5 / 128 + 5 / 192 * (1 + u ^ 2)⁻¹ + 1 / 48 * ((1 + u ^ 2)⁻¹) ^ 2 -
      1 / 8 * ((1 + u ^ 2)⁻¹) ^ 3)

theorem hasDerivAt_pipeAntideriv (u : ℝ) :
    HasDerivAt pipeAntideriv (u ^ 2 / (1 + u ^ 2) ^ 5) u := by
  have h1 : (1 + u ^ 2) ≠ 0 := by positivity
  have hq : HasDerivAt (fun u : ℝ => (1 + u ^ 2)⁻¹) (-(2 * u) / (1 + u ^ 2) ^ 2) u := by
    have := ((hasDerivAt_pow 2 u).const_add 1).inv h1
    convert this using 1
    simp
  have h := ((hasDerivAt_arctan u).const_mul (5 / 128)).add
    (((hasDerivAt_id' u).mul hq).mul ((((hq.const_mul (5 / 192)).const_add (5 / 128)).add
      ((hq.pow 2).const_mul (1 / 48))).sub ((hq.pow 3).const_mul (1 / 8))))
  convert h using 1
  · rfl
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    norm_num
    field_simp
    ring

/-- `(1 + u²)⁻¹` tends to `0` at both ends of the line. -/
theorem tendsto_inv_one_add_sq {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) :
    Tendsto (fun u : ℝ => (1 + u ^ 2)⁻¹) l (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun u => ?_) hl)
  nlinarith [abs_nonneg u, sq_abs u]

/-- `u (1 + u²)⁻¹` tends to `0` at both ends of the line. -/
theorem tendsto_mul_inv_one_add_sq {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) :
    Tendsto (fun u : ℝ => u * (1 + u ^ 2)⁻¹) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hl)
  filter_upwards [hl.eventually_gt_atTop 0] with u hu
  have h1 : 0 < 1 + u ^ 2 := by positivity
  rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, Function.comp_apply,
    ← div_eq_mul_inv, div_le_iff₀ h1]
  rw [← sq_abs u] at h1 ⊢
  field_simp
  nlinarith

theorem tendsto_pipeAntideriv {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) {c : ℝ}
    (ha : Tendsto arctan l (𝓝 c)) : Tendsto pipeAntideriv l (𝓝 (5 / 128 * c)) := by
  have hq := tendsto_inv_one_add_sq hl
  have h := (ha.const_mul (5 / 128)).add ((tendsto_mul_inv_one_add_sq hl).mul
    ((((hq.const_mul (5 / 192)).const_add (5 / 128)).add ((hq.pow 2).const_mul (1 / 48))).sub
      ((hq.pow 3).const_mul (1 / 8))))
  rw [show 5 / 128 * c + 0 * (5 / 128 + 5 / 192 * 0 + 1 / 48 * 0 ^ 2 - 1 / 8 * 0 ^ 3) =
    5 / 128 * c by ring] at h
  exact h.congr fun u => rfl

/-- The integral of the drag on a magnet in a pipe (`exr:far-pipe-integral`):
`∫ u² / (1 + u²)⁵ du = 5π / 128` over the real line. -/
theorem far_pipe_integral : ∫ u : ℝ, u ^ 2 / (1 + u ^ 2) ^ 5 = 5 * π / 128 := by
  have hint : Integrable fun u : ℝ => u ^ 2 / (1 + u ^ 2) ^ 5 := by
    have hc : Continuous fun u : ℝ => u ^ 2 / (1 + u ^ 2) ^ 5 :=
      Continuous.div (f := fun u : ℝ => u ^ 2) (g := fun u : ℝ => (1 + u ^ 2) ^ 5)
        (by fun_prop) (by fun_prop) fun u => by positivity
    refine integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have h4 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 4 := le_self_pow₀ h1 (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity),
      show (1 + u ^ 2) ^ 5 = (1 + u ^ 2) * (1 + u ^ 2) ^ 4 by ring, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    nlinarith
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_pipeAntideriv hint
    (tendsto_pipeAntideriv tendsto_abs_atBot_atTop
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot))
    (tendsto_pipeAntideriv tendsto_abs_atTop_atTop
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop))]
  ring

/-- The integral of the drag with the radius `a > 0` of the pipe:
`∫ z² / (z² + a²)⁵ dz = 5π / (128 a⁷)` over the real line. -/
theorem far_pipe_integral_radius {a : ℝ} (ha : 0 < a) :
    ∫ z : ℝ, z ^ 2 / (z ^ 2 + a ^ 2) ^ 5 = 5 * π / (128 * a ^ 7) := by
  have h := Measure.integral_comp_mul_left (fun z : ℝ => z ^ 2 / (z ^ 2 + a ^ 2) ^ 5) a
  have hf : (fun x => (a * x) ^ 2 / ((a * x) ^ 2 + a ^ 2) ^ 5) =
      fun x => (a ^ 8)⁻¹ * (x ^ 2 / (1 + x ^ 2) ^ 5) := by
    funext x
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    rw [show (a * x) ^ 2 + a ^ 2 = a ^ 2 * (1 + x ^ 2) by ring, mul_pow, mul_pow]
    field_simp
  simp only [hf, integral_const_mul, far_pipe_integral, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul] at h
  field_simp at h ⊢
  linear_combination -h

end Physics3.E1
