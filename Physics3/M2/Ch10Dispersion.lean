/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Physics3.Core

/-!
# M2 Chapter 10: Dispersion

This module states and proves the Lean boxes of Chapter 10 of the volume M2.

* With `ω(k) = v k`, the phase velocity `ω / k` and the group velocity `dω/dk` are both `v`, and
  a packet `y(x, t) = Re ∫ A(k) e^{i (k x - ω(k) t)} dk` keeps its shape: `y(x, t) = y(x - v t, 0)`.
* The modes `k_n = n π / L` of a stiff string, `ω² = v² k² + β k⁴`, have the frequencies
  `f_n = n (v / 2L) √(1 + B n²)` with `B = π² β / (v² L²)`, and
  `f_n / (n f_1) = √((1 + B n²) / (1 + B))`.
* If `ω = c k^a`, then `v_g = a v_p`. For gravity waves, `ω = √(g k)` gives `v_g = v_p / 2`.
* The energy of the waves of a boat stays in a wedge of the half-angle `θ_K` with
  `sin θ_K = 1 / 3`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M2

open Real MeasureTheory

/-- The wave packet `y(x, t) = Re ∫ A(k) e^{i (k x - ω(k) t)} dk` with the amplitudes `A` and the
dispersion relation `ω`. -/
noncomputable def packet (A : ℝ → ℂ) (ω : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ k, A k * Complex.exp (Complex.I * ↑(k * x - ω k * t))).re

/-- **Derivation (a medium without dispersion).** Let `ω(k) = v k`. For each `k ≠ 0`, the phase
velocity `ω(k) / k` is `v`, and the group velocity `dω/dk` is `v`. Each packet keeps its shape and
moves at the speed `v`: `y(x, t) = y(x - v t, 0)`. -/
@[book "der:dsp-no-dispersion"]
theorem dsp_no_dispersion (v : ℝ) :
    (∀ k : ℝ, k ≠ 0 → v * k / k = v) ∧ (∀ k : ℝ, HasDerivAt (fun k => v * k) v k) ∧
      ∀ (A : ℝ → ℂ) (x t : ℝ),
        packet A (fun k => v * k) x t = packet A (fun k => v * k) (x - v * t) 0 := by
  refine ⟨fun k hk => mul_div_cancel_right₀ v hk, fun k => ?_, fun A x t => ?_⟩
  · simpa using (hasDerivAt_id k).const_mul v
  · have e : ∀ k : ℝ, k * x - v * k * t = k * (x - v * t) - v * k * 0 := fun k => by ring
    simp only [packet, e]

/-- The frequency `f_n = ω_n / (2π)` of the mode `n` of a stiff string of the length `L`, with
`ω_n² = v² k_n² + β k_n⁴` and `k_n = n π / L`. -/
noncomputable def stiffStringFrequency (v β L : ℝ) (n : ℕ) : ℝ :=
  √(v ^ 2 * (n * π / L) ^ 2 + β * (n * π / L) ^ 4) / (2 * π)

/-- The inharmonicity `B = π² β / (v² L²)` of a stiff string, a pure number. -/
noncomputable def inharmonicity (v β L : ℝ) : ℝ :=
  π ^ 2 * β / (v ^ 2 * L ^ 2)

/-- The frequency of the mode `n` of a stiff string is `n (v / 2L) √(1 + B n²)`. -/
theorem stiffStringFrequency_eq {v β L : ℝ} (hv : 0 < v) (hL : 0 < L) (hβ : 0 ≤ β) (n : ℕ) :
    stiffStringFrequency v β L n = n * (v / (2 * L)) * √(1 + inharmonicity v β L * n ^ 2) := by
  unfold inharmonicity
  have hB : 0 ≤ 1 + π ^ 2 * β / (v ^ 2 * L ^ 2) * n ^ 2 := by positivity
  have hsq : v ^ 2 * (n * π / L) ^ 2 + β * (n * π / L) ^ 4 =
      (n * v * π / L) ^ 2 * (1 + π ^ 2 * β / (v ^ 2 * L ^ 2) * n ^ 2) := by
    field_simp
  unfold stiffStringFrequency
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp

/-- **Derivation (the frequencies of the overtones).** Let `v > 0`, `L > 0` and `β ≥ 0`, and let
`B = π² β / (v² L²)`. The mode `n` of a stiff string has the frequency
`f_n = n (v / 2L) √(1 + B n²)`, and for `n ≥ 1` the ratio `f_n / (n f_1)` is
`√((1 + B n²) / (1 + B))`. -/
@[book "der:dsp-overtones"]
theorem dsp_overtones {v β L : ℝ} (hv : 0 < v) (hL : 0 < L) (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    stiffStringFrequency v β L n = n * (v / (2 * L)) * √(1 + inharmonicity v β L * n ^ 2) ∧
      stiffStringFrequency v β L n / (n * stiffStringFrequency v β L 1) =
        √((1 + inharmonicity v β L * n ^ 2) / (1 + inharmonicity v β L)) := by
  refine ⟨stiffStringFrequency_eq hv hL hβ n, ?_⟩
  have hB : 0 < 1 + inharmonicity v β L := by unfold inharmonicity; positivity
  have hs : 0 < √(1 + inharmonicity v β L) := Real.sqrt_pos.mpr hB
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [stiffStringFrequency_eq hv hL hβ, stiffStringFrequency_eq hv hL hβ,
    Real.sqrt_div' _ hB.le]
  push_cast
  field_simp

/-- **Derivation (the group velocity of gravity waves and capillary waves).** If `ω = c k^a`, then
at each `k > 0` the group velocity `dω/dk` is `a` times the phase velocity `ω / k`. Capillary
waves have `a = 3 / 2`. For gravity waves in deep water, `ω = √(g k)` with `g > 0`, and the group
velocity is half the phase velocity. -/
@[book "der:dsp-gravity-group"]
theorem dsp_gravity_group {k : ℝ} (hk : 0 < k) :
    (∀ c a : ℝ, HasDerivAt (fun k => c * k ^ a) (a * (c * k ^ a / k)) k) ∧
      ∀ g : ℝ, 0 < g → HasDerivAt (fun k => √(g * k)) (√(g * k) / k / 2) k := by
  refine ⟨fun c a => ?_, fun g hg => ?_⟩
  · convert (hasDerivAt_rpow_const (p := a) (Or.inl hk.ne')).const_mul c using 1
    rw [Real.rpow_sub_one hk.ne']
    ring
  · have hgk : 0 < g * k := mul_pos hg hk
    have hs : √(g * k) ≠ 0 := (Real.sqrt_pos.mpr hgk).ne'
    have h2 : √(g * k) * √(g * k) = g * k := Real.mul_self_sqrt hgk.le
    have e : √(g * k) / k / 2 = g * 1 / (2 * √(g * k)) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hk.ne' two_ne_zero) (mul_ne_zero two_ne_zero hs)]
      linear_combination 2 * h2
    rw [e]
    exact ((hasDerivAt_id' k).const_mul g).sqrt hgk.ne'

/-- The point `E` of the energy of the wave made at the point `O` whose crests move at the angle
`θ` to the track, with the boat at the origin `B` and `O = (-D, 0)`, `D = U t`. The crest reaches
`P` with `OP = D cos θ` in the direction `(cos θ, sin θ)`, and the energy is at the mid-point `E`
of `OP`. -/
noncomputable def kelvinPoint (D θ : ℝ) : ℝ × ℝ :=
  (-D + D / 2 * cos θ ^ 2, D / 2 * cos θ * sin θ)

/-- **Derivation (the half-angle of the Kelvin wake).** Seen from the boat at `B`, the point `E`
of the energy of each wave has the angle `α` to the track with `sin α = |E_y| / |BE| ≤ 1 / 3`, and
the wave with `cos² θ = 2 / 3` has `sin α = 1 / 3`. So the energy fills the wedge of the
half-angle `θ_K = arcsin (1 / 3)`. -/
@[book "der:dsp-kelvin-angle"]
theorem dsp_kelvin_angle {D : ℝ} (hD : 0 < D) :
    (∀ θ, 3 * |(kelvinPoint D θ).2| ≤ √((kelvinPoint D θ).1 ^ 2 + (kelvinPoint D θ).2 ^ 2)) ∧
      ∃ θ, 3 * |(kelvinPoint D θ).2| = √((kelvinPoint D θ).1 ^ 2 + (kelvinPoint D θ).2 ^ 2) := by
  have key : ∀ θ, (kelvinPoint D θ).1 ^ 2 + (kelvinPoint D θ).2 ^ 2 =
      (3 * |(kelvinPoint D θ).2|) ^ 2 + D ^ 2 * (1 - 3 / 2 * cos θ ^ 2) ^ 2 := fun θ => by
    simp only [kelvinPoint, mul_pow, sq_abs]
    linear_combination (-2 * D ^ 2 * cos θ ^ 2) * sin_sq_add_cos_sq θ
  have hsq : ∀ θ, 3 * |(kelvinPoint D θ).2| = √((3 * |(kelvinPoint D θ).2|) ^ 2) := fun θ =>
    (Real.sqrt_sq (by positivity)).symm
  refine ⟨fun θ => ?_, ⟨arccos √(2 / 3), ?_⟩⟩
  · rw [hsq θ, key θ]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  · have h1 : √(2 / 3) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hc : cos (arccos √(2 / 3)) ^ 2 = 2 / 3 := by
      rw [cos_arccos (by linarith [Real.sqrt_nonneg (2 / 3)]) h1, Real.sq_sqrt (by norm_num)]
    rw [hsq, key, hc]
    norm_num

end Physics3.M2
