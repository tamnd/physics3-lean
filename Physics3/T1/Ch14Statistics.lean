/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Gamma
import Physics3.Core

/-!
# T1 Chapter 14: Counting and chance

This module states and proves the Lean boxes of Chapter 14 of the volume T1.

* The multiplicity of `n` heads among `N` coins, and of `q` quanta in `N` oscillators.
* Two bodies at the peak of the entropy have equal slopes `dS/dU`, and this slope is `1 / T`.
* The temperature of an Einstein solid, and the Boltzmann factor of a small system.
* The distribution of Maxwell and Boltzmann: its constant, its peak, its mean and its
  root-mean-square speed. The same for the speeds in a plane.
* The speeds that pass a drum with grooves, and the peak of the intensity behind it.

That all microstates are equally likely, and that `S = k ln Ω`, are assumptions of physics. They
are hypotheses here. Lean checks the mathematics that follows from them.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Filter Topology Real Set MeasureTheory

/-- **Derivation (the multiplicity of `n` heads).** A microstate with `n` heads among `N` coins is a
choice of the `n` coins that show heads. There are `N (N - 1) ⋯ (N - n + 1)` ways to pick them in
order, and `n!` orders of the same coins. The number of microstates is `N! / (n! (N - n)!)`. -/
@[book "der:stt-binomial"]
theorem stt_binomial {N n : ℕ} (h : n ≤ N) :
    (Finset.powersetCard n (Finset.univ : Finset (Fin N))).card * n.factorial = N.descFactorial n ∧
      (Finset.powersetCard n (Finset.univ : Finset (Fin N))).card =
        N.factorial / (n.factorial * (N - n).factorial) := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ⟨by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose],
    Nat.choose_eq_factorial_div_factorial h⟩

/-- **Derivation (the multiplicity of an Einstein solid).** A microstate of `N ≥ 1` oscillators with
`q` quanta in all gives each oscillator a number of quanta, and these numbers add up to `q`. There
are `(q + N - 1)! / (q! (N - 1)!)` such microstates. -/
@[book "der:stt-einstein"]
theorem stt_einstein {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    Nat.card {f : Fin N → ℕ // ∑ i, f i = q} =
      (q + N - 1).factorial / (q.factorial * (N - 1).factorial) := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin N) q), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, add_comm N q,
    Nat.choose_eq_factorial_div_factorial (by omega), show q + N - 1 - q = N - 1 by omega]

/-- **Derivation (the temperature of an Einstein solid).** One more quantum makes the multiplicity
`(q + N) / (q + 1)` times as large. For a large `q` the book writes `1 + N / q` for this factor.
With `1 / T = (k / ε) ln (1 + N / q)`, the mean number of quanta in an oscillator is
`q / N = 1 / (exp (ε / (k T)) - 1)`. -/
@[book "der:stt-solid"]
theorem stt_solid {N q : ℕ} {T ε k : ℝ} (hN : 1 ≤ N) (hq : 0 < q) (hT : 0 < T) (hε : 0 < ε)
    (hk : 0 < k) (h : 1 / T = k / ε * log (1 + N / q)) :
    ((q + 1 + N - 1).choose (q + 1) : ℝ) / (q + N - 1).choose q = (q + N) / (q + 1) ∧
      (q : ℝ) / N = 1 / (exp (ε / (k * T)) - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · have hc := Nat.add_one_mul_choose_eq (q + N - 1) q
    have e1 : q + N - 1 + 1 = q + N := by omega
    have e2 : q + 1 + N - 1 = q + N := by omega
    rw [e1] at hc
    rw [e2]
    have h0 : (0 : ℝ) < (q + N - 1).choose q := by
      exact_mod_cast Nat.choose_pos (by omega : q ≤ q + N - 1)
    rw [div_eq_div_iff h0.ne' (by positivity)]
    exact_mod_cast hc.symm
  · have e : ε / (k * T) = log (1 + N / q) := by
      calc ε / (k * T) = ε / k * (1 / T) := by field_simp
        _ = log (1 + N / q) := by
          rw [h]
          field_simp
    rw [e, exp_log (by positivity), add_sub_cancel_left, one_div_div]

/-- **Derivation (temperature from the count).** The bodies A and B share a fixed energy. When the
energy `u` goes from B to A, the entropy is `S_A(U_A + u) + S_B(U_B - u)`. If `u = 0` is a peak of
it, the slopes of the two entropies are equal. For one body at a fixed volume `dU = T dS`. When
`T ≠ 0`, the slope of its entropy along the energy is `1 / T`. -/
@[book "der:stt-temperature"]
theorem stt_temperature {SA SB S U : ℝ → ℝ} {UA UB σA σB σ T s₀ : ℝ} :
    (HasDerivAt SA σA UA → HasDerivAt SB σB UB →
        HasDerivAt (fun u => SA (UA + u) + SB (UB - u)) (σA - σB) 0 ∧
          (IsLocalMax (fun u => SA (UA + u) + SB (UB - u)) 0 → σA = σB)) ∧
      (T ≠ 0 → HasDerivAt U T s₀ → HasDerivAt S σ (U s₀) → (∀ᶠ s in 𝓝 s₀, S (U s) = s) →
        σ = 1 / T) := by
  refine ⟨fun hA hB => ?_, fun hT hU hS he => ?_⟩
  · have h1 : HasDerivAt (fun u => SA (UA + u)) (σA * 1) 0 :=
      HasDerivAt.comp (h₂ := SA) 0 (by simpa using hA) ((hasDerivAt_id' (0 : ℝ)).const_add UA)
    have h2 : HasDerivAt (fun u => SB (UB - u)) (σB * (-1)) 0 :=
      HasDerivAt.comp (h₂ := SB) 0 (by simpa using hB) ((hasDerivAt_id' (0 : ℝ)).const_sub UB)
    have h3 : HasDerivAt (fun u => SA (UA + u) + SB (UB - u)) (σA - σB) 0 := by
      convert h1.add h2 using 1
      ring
    exact ⟨h3, fun hm => sub_eq_zero.mp (hm.hasDerivAt_eq_zero h3)⟩
  · have h := (hS.comp s₀ hU).unique ((hasDerivAt_id' s₀).congr_of_eventuallyEq he)
    rw [eq_div_iff hT, h]

/-- **Derivation (the Boltzmann factor).** A small system has the energy `E ≥ 0`, and the rest has
`U - E`. The rest is so large that its temperature stays `T` on the way from `U - E` to `U`, so the
slope of its entropy is `1 / T` there. Its number of microstates is `Ω = exp (S / k)`. Then
`Ω(U - E) = Ω(U) exp (-E / (k T))`. -/
@[book "der:stt-factor"]
theorem stt_factor {S Ω : ℝ → ℝ} {U E T k : ℝ} (hE : 0 ≤ E)
    (hS : ∀ u ∈ Icc (U - E) U, HasDerivAt S (1 / T) u) (hΩ : ∀ u, Ω u = exp (S u / k)) :
    Ω (U - E) = Ω U * exp (-E / (k * T)) := by
  have hd : ∀ u ∈ Icc (U - E) U, HasDerivAt (fun u => S u - 1 / T * u) 0 u := fun u hu => by
    convert (hS u hu).sub ((hasDerivAt_id' u).const_mul (1 / T)) using 1
    ring
  have hc := constant_of_has_deriv_right_zero
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) U
    (right_mem_Icc.mpr (by linarith))
  have h : S (U - E) = S U - E / T := by
    linear_combination -hc
  rw [hΩ, hΩ, ← exp_add, h]
  congr 1
  rw [mul_comm k T, ← div_div]
  ring

/-! ### The integrals of the speeds -/

/-- The integral of `x ^ n` times a Gaussian over the positive numbers. -/
theorem gauss_moment (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ n * exp (-(s ^ 2 * x ^ 2)) =
      (s ^ (n + 1))⁻¹ * (1 / 2) * Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := s ^ 2) (by norm_num)
    (by have := n.cast_nonneg (α := ℝ); linarith) (by positivity)
  have hp : (s ^ 2) ^ (-((n : ℝ) + 1) / 2) = (s ^ (n + 1))⁻¹ := by
    rw [← rpow_natCast s 2, ← rpow_mul hs.le, ← rpow_natCast s (n + 1), ← rpow_neg hs.le]
    congr 1
    push_cast
    ring
  rw [hp] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [rpow_natCast, rpow_two, neg_mul]

theorem gamma_three_half : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

theorem gamma_five_half : Gamma (5 / 2) = 3 * √π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), gamma_three_half]
  ring

theorem gauss_moment_two {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(s ^ 2 * x ^ 2)) = √π / (4 * s ^ 3) := by
  rw [gauss_moment 2 hs, show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num, gamma_three_half]
  field_simp
  ring

theorem gauss_moment_three {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(s ^ 2 * x ^ 2)) = 1 / (2 * s ^ 4) := by
  rw [gauss_moment 3 hs, show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Gamma_two]
  field_simp

theorem gauss_moment_four {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ 4 * exp (-(s ^ 2 * x ^ 2)) = 3 * √π / (8 * s ^ 5) := by
  rw [gauss_moment 4 hs, show (((4 : ℕ) : ℝ) + 1) / 2 = 5 / 2 by norm_num, gamma_five_half]
  field_simp
  ring

theorem rpow_three_half {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
  norm_num

/-- `x exp (1 - x) ≤ 1`, the bound behind the peaks of the speeds. -/
theorem mul_exp_one_sub_le (x : ℝ) : x * exp (1 - x) ≤ 1 := by
  have h1 : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
  calc x * exp (1 - x) ≤ exp (x - 1) * exp (1 - x) := by gcongr
    _ = 1 := by
      rw [← exp_add]
      simp

/-- The distribution of Maxwell and Boltzmann of the speeds `v`, for a molecule of the mass `m` at
the temperature `T`. -/
noncomputable def speedDensity (m k T v : ℝ) : ℝ :=
  (m / (2 * π * k * T)) ^ (3 / 2 : ℝ) * (4 * π * v ^ 2) * exp (-(m * v ^ 2 / (2 * k * T)))

/-- The distribution written with `s = √(m / (2 k T))`, the inverse of the most likely speed. -/
theorem speedDensity_eq {m k T s : ℝ} (hs : 0 < s) (h : s ^ 2 = m / (2 * k * T)) (v : ℝ) :
    speedDensity m k T v = 4 * s ^ 3 / √π * (v ^ 2 * exp (-(s ^ 2 * v ^ 2))) := by
  have hπ : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have e1 : m / (2 * π * k * T) = (s / √π) ^ 2 := by
    rw [div_pow, sq_sqrt pi_pos.le, h, div_div]
    congr 1
    ring
  have e2 : m * v ^ 2 / (2 * k * T) = s ^ 2 * v ^ 2 := by
    rw [h]
    ring
  unfold speedDensity
  rw [e1, rpow_three_half (by positivity), sqrt_sq (by positivity), e2]
  have hp : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
  field_simp
  rw [sq_sqrt pi_pos.le]

/-- **Derivation (from the factor to the speeds).** The velocities with a speed near `v` fill a
shell, and the volume of a ball grows at the rate `4 π v²` with its radius. So the fraction of the
molecules is `C 4 π v² exp (-m v² / (2 k T))`. All fractions add up to 1 exactly when
`C = (m / (2 π k T)) ^ (3 / 2)`. -/
@[book "der:stt-maxwell-boltzmann"]
theorem stt_maxwell_boltzmann {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) (C : ℝ) :
    (∀ v : ℝ, HasDerivAt (fun r => 4 / 3 * π * r ^ 3) (4 * π * v ^ 2) v) ∧
      (∫ v in Ioi (0 : ℝ), C * (4 * π * v ^ 2) * exp (-(m * v ^ 2 / (2 * k * T))) = 1 ↔
        C = (m / (2 * π * k * T)) ^ (3 / 2 : ℝ)) := by
  refine ⟨fun v => ?_, ?_⟩
  · convert (hasDerivAt_pow 3 v).const_mul (4 / 3 * π) using 1
    push_cast
    ring
  have ha : 0 < m / (2 * k * T) := by positivity
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = m / (2 * k * T) :=
    ⟨√(m / (2 * k * T)), sqrt_pos.mpr ha, sq_sqrt ha.le⟩
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  have hp : √π ^ 2 = π := sq_sqrt pi_pos.le
  have e1 : m / (2 * π * k * T) = (s / √π) ^ 2 := by
    rw [div_pow, hp, h, div_div]
    congr 1
    ring
  have e2 : ∀ v : ℝ, C * (4 * π * v ^ 2) * exp (-(m * v ^ 2 / (2 * k * T))) =
      C * (4 * π) * (v ^ 2 * exp (-(s ^ 2 * v ^ 2))) := fun v => by
    rw [h, show m * v ^ 2 / (2 * k * T) = m / (2 * k * T) * v ^ 2 by ring]
    ring
  simp_rw [e2]
  rw [integral_const_mul, gauss_moment_two hs, e1, rpow_three_half (by positivity),
    sqrt_sq (by positivity), div_pow, eq_div_iff (by positivity)]
  have e3 : C * (4 * π) * (√π / (4 * s ^ 3)) = C * √π ^ 3 / s ^ 3 := by
    rw [← hp, sqrt_sq hπ.le]
    field_simp
  rw [e3, div_eq_one_iff_eq (by positivity)]

/-- **Derivation (the most likely, the mean and the root-mean-square speed).** For the distribution
of Maxwell and Boltzmann, no speed has a larger density than `√(2 k T / m)`. The mean speed is
`√(8 k T / (π m))`. The mean of the squares is `3 k T / m`, so the root-mean-square speed is
`√(3 k T / m)`. -/
@[book "der:stt-three-speeds"]
theorem stt_three_speeds {m k T : ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) :
    (∀ v, speedDensity m k T v ≤ speedDensity m k T (√(2 * k * T / m))) ∧
      ∫ v in Ioi (0 : ℝ), v * speedDensity m k T v = √(8 * k * T / (π * m)) ∧
      √(∫ v in Ioi (0 : ℝ), v ^ 2 * speedDensity m k T v) = √(3 * k * T / m) := by
  have ha : 0 < m / (2 * k * T) := by positivity
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = m / (2 * k * T) :=
    ⟨√(m / (2 * k * T)), sqrt_pos.mpr ha, sq_sqrt ha.le⟩
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  have hp : √π ^ 2 = π := sq_sqrt pi_pos.le
  have hkT : k * T = m / (2 * s ^ 2) := by
    rw [h]
    field_simp
  refine ⟨fun v => ?_, ?_, ?_⟩
  · have hv : √(2 * k * T / m) = 1 / s := by
      rw [show 2 * k * T / m = (1 / s) ^ 2 by
        rw [show 2 * k * T = 2 * (k * T) by ring, hkT]
        field_simp, sqrt_sq (by positivity)]
    rw [hv, speedDensity_eq hs h, speedDensity_eq hs h]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := mul_exp_one_sub_le (s ^ 2 * v ^ 2)
    have e1 : s ^ 2 * (1 / s) ^ 2 = 1 := by field_simp
    rw [e1]
    have e2 : exp (1 - s ^ 2 * v ^ 2) = exp (-(s ^ 2 * v ^ 2)) * exp 1 := by
      rw [← exp_add]
      congr 1
      ring
    rw [e2] at h1
    have e3 : exp (-1 : ℝ) * exp 1 = 1 := by
      rw [← exp_add]
      simp
    have h2 : 0 < exp (1 : ℝ) := exp_pos 1
    have h3 : 0 < s ^ 2 * exp 1 := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc s ^ 2 * exp 1 * (v ^ 2 * exp (-(s ^ 2 * v ^ 2))) =
        s ^ 2 * v ^ 2 * (exp (-(s ^ 2 * v ^ 2)) * exp 1) := by ring
      _ ≤ 1 := h1
      _ = s ^ 2 * exp 1 * ((1 / s) ^ 2 * exp (-1)) := by
        linear_combination (-(s ^ 2 * (1 / s) ^ 2)) * e3 - e1
  · have e : ∀ v, v * speedDensity m k T v =
        4 * s ^ 3 / √π * (v ^ 3 * exp (-(s ^ 2 * v ^ 2))) := fun v => by
      rw [speedDensity_eq hs h]
      ring
    simp_rw [e]
    rw [integral_const_mul, gauss_moment_three hs]
    symm
    rw [show 8 * k * T / (π * m) = (2 / (√π * s)) ^ 2 by
      rw [show 8 * k * T = 8 * (k * T) by ring, hkT, div_pow, mul_pow, hp]
      field_simp
      ring, sqrt_sq (by positivity)]
    field_simp
    ring
  · have e : ∀ v, v ^ 2 * speedDensity m k T v =
        4 * s ^ 3 / √π * (v ^ 4 * exp (-(s ^ 2 * v ^ 2))) := fun v => by
      rw [speedDensity_eq hs h]
      ring
    simp_rw [e]
    rw [integral_const_mul, gauss_moment_four hs]
    congr 1
    rw [show 3 * k * T = 3 * (k * T) by ring, hkT]
    field_simp
    ring

/-- The distribution of the speeds in a plane, with the most likely factor `vp`. -/
noncomputable def planeDensity (vp v : ℝ) : ℝ := 2 * v / vp ^ 2 * exp (-(v ^ 2 / vp ^ 2))

/-- **Derivation (the spread of the speeds in a plane).** The speeds in a plane have the density
`f(v) = (2 v / v_p²) exp (-v² / v_p²)`. The fraction faster than `v` is `exp (-v² / v_p²)`, so all
fractions add up to 1. The mean of the squares is `v_p²`, and the mean speed is `(√π / 2) v_p`. The
ratio of the root-mean-square speed to the mean speed is `2 / √π`. -/
@[book "der:stt-lab-plane"]
theorem stt_lab_plane {vp : ℝ} (h : 0 < vp) :
    (∀ v, 0 ≤ v → ∫ u in Ioi v, planeDensity vp u = exp (-(v ^ 2 / vp ^ 2))) ∧
      ∫ u in Ioi (0 : ℝ), planeDensity vp u = 1 ∧
      ∫ u in Ioi (0 : ℝ), u ^ 2 * planeDensity vp u = vp ^ 2 ∧
      ∫ u in Ioi (0 : ℝ), u * planeDensity vp u = 1 / 2 * √π * vp ∧
      √(∫ u in Ioi (0 : ℝ), u ^ 2 * planeDensity vp u) /
        ∫ u in Ioi (0 : ℝ), u * planeDensity vp u = 2 / √π := by
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  have hs : 0 < 1 / vp := by positivity
  have tail : ∀ v, 0 ≤ v → ∫ u in Ioi v, planeDensity vp u = exp (-(v ^ 2 / vp ^ 2)) := by
    intro v hv
    have hd : ∀ x ∈ Ici v, HasDerivAt (fun u => -exp (-(u ^ 2 / vp ^ 2))) (planeDensity vp x) x :=
      fun x _ => by
        convert (((hasDerivAt_pow 2 x).div_const (vp ^ 2)).fun_neg.exp).fun_neg using 1
        unfold planeDensity
        push_cast
        ring
    have hpos : ∀ x ∈ Ioi v, 0 ≤ planeDensity vp x := fun x hx => by
      have : 0 < x := lt_of_le_of_lt hv hx
      unfold planeDensity
      positivity
    have hl : Tendsto (fun u : ℝ => -exp (-(u ^ 2 / vp ^ 2))) atTop (𝓝 (-0)) := by
      refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)).neg
      exact (tendsto_pow_atTop (by norm_num)).atTop_div_const (by positivity)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl]
    ring
  have m2 : ∫ u in Ioi (0 : ℝ), u ^ 2 * planeDensity vp u = vp ^ 2 := by
    have e : ∀ u, u ^ 2 * planeDensity vp u =
        2 / vp ^ 2 * (u ^ 3 * exp (-((1 / vp) ^ 2 * u ^ 2))) := fun u => by
      unfold planeDensity
      rw [show u ^ 2 / vp ^ 2 = (1 / vp) ^ 2 * u ^ 2 by ring]
      ring
    simp_rw [e]
    rw [integral_const_mul, gauss_moment_three hs]
    field_simp
  have m1 : ∫ u in Ioi (0 : ℝ), u * planeDensity vp u = 1 / 2 * √π * vp := by
    have e : ∀ u, u * planeDensity vp u =
        2 / vp ^ 2 * (u ^ 2 * exp (-((1 / vp) ^ 2 * u ^ 2))) := fun u => by
      unfold planeDensity
      rw [show u ^ 2 / vp ^ 2 = (1 / vp) ^ 2 * u ^ 2 by ring]
      ring
    simp_rw [e]
    rw [integral_const_mul, gauss_moment_two hs]
    field_simp
    ring
  refine ⟨tail, by rw [tail 0 le_rfl]; simp, m2, m1, ?_⟩
  rw [m1, m2, sqrt_sq h.le]
  field_simp

/-- **Derivation (the speed that gets through).** A drum of the length `L` turns at the angular
speed `ω`, and its groove winds by the angle `φ`. An atom of the speed `v` flies along it in the
time `L / v`, and the drum turns by `ω L / v` in this time. This is `φ` exactly for
`v₀ = ω L / φ`. With a play of `δ < φ` on each side, the speeds that pass lie between
`ω L / (φ + δ)` and `ω L / (φ - δ)`. The width of this band is `v₀` times a number that depends
only on the groove. For a small `δ` that number is close to `2 δ / φ`. -/
@[book "der:stt-selector"]
theorem stt_selector {L ω φ δ : ℝ} (hL : 0 < L) (hω : 0 < ω) (hδ : 0 < δ) (hφ : δ < φ) :
    (∀ v, 0 < v → (ω * (L / v) = φ ↔ v = ω * L / φ)) ∧
      (∀ v, 0 < v → (φ - δ < ω * (L / v) ∧ ω * (L / v) < φ + δ ↔
        ω * L / (φ + δ) < v ∧ v < ω * L / (φ - δ))) ∧
      ω * L / (φ - δ) - ω * L / (φ + δ) =
        2 * (δ / φ) * (1 / (1 - (δ / φ) ^ 2)) * (ω * L / φ) := by
  have hφ0 : 0 < φ := hδ.trans hφ
  have h1 : 0 < φ - δ := sub_pos.mpr hφ
  have h2 : 0 < φ + δ := by positivity
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [← mul_div_assoc, div_eq_iff hv.ne', eq_div_iff hφ0.ne', mul_comm v φ]
    exact eq_comm
  · rw [← mul_div_assoc, lt_div_iff₀ hv, div_lt_iff₀ hv, div_lt_iff₀ h2, lt_div_iff₀ h1,
      mul_comm v, mul_comm v]
    exact and_comm
  · have h3 : 1 - (δ / φ) ^ 2 = (φ - δ) * (φ + δ) / φ ^ 2 := by
      field_simp
      ring
    rw [h3]
    field_simp
    ring

/-- **Derivation (the intensity behind the drum).** The atoms that reach the slit in a second bring
a factor `v`, and the band of speeds that pass brings another. So the intensity is
`I(v) = c v v f(v)`, with the distribution `f` of Maxwell and Boltzmann. Its peak is at
`v_m = √(4 k T / m)`, and `I / I_m = (v / v_m) ^ 4 exp (2 (1 - v² / v_m²))`. -/
@[book "der:stt-beam"]
theorem stt_beam {m k T c vm : ℝ} {I : ℝ → ℝ} (hm : 0 < m) (hk : 0 < k) (hT : 0 < T) (hc : 0 < c)
    (hvm : vm = √(4 * k * T / m)) (hI : ∀ v, I v = c * v * v * speedDensity m k T v) :
    (∀ v, I v / I vm = (v / vm) ^ 4 * exp (2 * (1 - v ^ 2 / vm ^ 2))) ∧ ∀ v, I v ≤ I vm := by
  have ha : 0 < m / (2 * k * T) := by positivity
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = m / (2 * k * T) :=
    ⟨√(m / (2 * k * T)), sqrt_pos.mpr ha, sq_sqrt ha.le⟩
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  have hv0 : 0 < vm := by
    rw [hvm]
    positivity
  have hv2 : s ^ 2 * vm ^ 2 = 2 := by
    rw [hvm, sq_sqrt (by positivity), h]
    field_simp
    norm_num
  have hs2 : s ^ 2 = 2 / vm ^ 2 := by rw [eq_div_iff (by positivity), hv2]
  have e : ∀ v, I v = c * (4 * s ^ 3 / √π) * (v ^ 4 * exp (-(s ^ 2 * v ^ 2))) := fun v => by
    rw [hI, speedDensity_eq hs h]
    ring
  have hIm : 0 < I vm := by
    rw [e]
    positivity
  have key : ∀ v, I v / I vm = (v / vm) ^ 4 * exp (2 * (1 - v ^ 2 / vm ^ 2)) := fun v => by
    have e1 : exp (2 * (1 - v ^ 2 / vm ^ 2)) = exp (-(s ^ 2 * v ^ 2)) / exp (-2) := by
      rw [← exp_sub, hs2]
      congr 1
      ring
    rw [e1, e, e, hv2, mul_div_mul_left _ _ (by positivity), div_pow, div_mul_div_comm]
  refine ⟨key, fun v => ?_⟩
  rw [← div_le_one hIm, key]
  have h1 := mul_exp_one_sub_le (v ^ 2 / vm ^ 2)
  have h0 : 0 ≤ v ^ 2 / vm ^ 2 * exp (1 - v ^ 2 / vm ^ 2) := by positivity
  calc (v / vm) ^ 4 * exp (2 * (1 - v ^ 2 / vm ^ 2)) =
      (v ^ 2 / vm ^ 2 * exp (1 - v ^ 2 / vm ^ 2)) ^ 2 := by
        rw [two_mul, exp_add]
        ring
    _ ≤ 1 := pow_le_one₀ h0 h1

end Physics3.T1
