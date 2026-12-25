/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.T1.Ch11Maxwell

/-!
# T1 Chapter 13: Real gases

This module states and proves the Lean boxes of Chapter 13 of the volume T1.

* The isotherm of van der Waals is flat and has no bend exactly at `V = 3 b`,
  `T = 8 a / (27 R b)`, where the pressure is `a / (27 b²)`.
* For hard balls the second virial coefficient is `b = 4 N_A v₀`.
* The level line of two phases cuts off two equal areas of the isotherm.
* The coefficient of Joule and Thomson is `(T (∂V/∂T)_p - V) / C_p`. For a thin gas it is
  `(T dB/dT - B) / C_p`, and for a thin gas of van der Waals `(2 a / (R T) - b) / C_p`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Filter Topology

/-- The pressure of a mole of a gas of van der Waals at the volume `V`. -/
noncomputable def vdwPressure (a b R T V : ℝ) : ℝ := R * T / (V - b) - a / V ^ 2

/-- The slope of the isotherm of van der Waals. -/
noncomputable def vdwSlope (a b R T V : ℝ) : ℝ := -(R * T) / (V - b) ^ 2 + 2 * a / V ^ 3

/-- The bend of the isotherm of van der Waals. -/
noncomputable def vdwBend (a b R T V : ℝ) : ℝ := 2 * (R * T) / (V - b) ^ 3 - 6 * a / V ^ 4

theorem hasDerivAt_vdwPressure {a b R T V : ℝ} (hb : V - b ≠ 0) (hV : V ≠ 0) :
    HasDerivAt (vdwPressure a b R T) (vdwSlope a b R T V) V := by
  have h := ((hasDerivAt_const V (R * T)).div ((hasDerivAt_id' V).sub_const b) hb).sub
    ((hasDerivAt_const V a).div (hasDerivAt_pow 2 V) (pow_ne_zero 2 hV))
  refine h.congr_deriv ?_
  unfold vdwSlope
  field_simp
  ring

theorem hasDerivAt_vdwSlope {a b R T V : ℝ} (hb : V - b ≠ 0) (hV : V ≠ 0) :
    HasDerivAt (vdwSlope a b R T) (vdwBend a b R T V) V := by
  have h := ((hasDerivAt_const V (-(R * T))).div (((hasDerivAt_id' V).sub_const b).fun_pow 2)
    (pow_ne_zero 2 hb)).add
    ((hasDerivAt_const V (2 * a)).div (hasDerivAt_pow 3 V) (pow_ne_zero 3 hV))
  refine h.congr_deriv ?_
  unfold vdwBend
  field_simp
  ring

/-- **Derivation (the critical point from the two constants).** For a gas of van der Waals with
`a > 0`, `b > 0` take a volume `V > b`. The slope and the bend of the isotherm are both zero
exactly when `V = 3 b` and `T = 8 a / (27 R b)`. The pressure at this point is `a / (27 b²)`. -/
@[book "der:rgs-critical"]
theorem rgs_critical {a b R T V : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hV : b < V) :
    HasDerivAt (vdwPressure a b R T) (vdwSlope a b R T V) V ∧
      HasDerivAt (vdwSlope a b R T) (vdwBend a b R T V) V ∧
      (vdwSlope a b R T V = 0 ∧ vdwBend a b R T V = 0 ↔ V = 3 * b ∧ T = 8 * a / (27 * R * b)) ∧
      vdwPressure a b R (8 * a / (27 * R * b)) (3 * b) = a / (27 * b ^ 2) := by
  have hV0 : V ≠ 0 := (hb.trans hV).ne'
  have hVb : V - b ≠ 0 := (sub_pos.mpr hV).ne'
  have h2 : 3 * b - b ≠ 0 := by
    have : 3 * b - b = 2 * b := by ring
    rw [this]
    positivity
  refine ⟨hasDerivAt_vdwPressure hVb hV0, hasDerivAt_vdwSlope hVb hV0, ⟨fun h => ?_, fun h => ?_⟩,
    ?_⟩
  · obtain ⟨h1, h3⟩ := h
    have e1 : R * T * V ^ 3 = 2 * a * (V - b) ^ 2 := by
      unfold vdwSlope at h1
      field_simp at h1
      linarith
    have e2 : R * T * V ^ 4 = 3 * a * (V - b) ^ 3 := by
      unfold vdwBend at h3
      field_simp at h3
      linarith
    have e3 : a * (V - b) ^ 2 * (3 * b - V) = 0 := by linear_combination e2 - V * e1
    have hVc : V = 3 * b := by
      have h4 := (mul_eq_zero.mp e3).resolve_left (mul_ne_zero ha.ne' (pow_ne_zero 2 hVb))
      linarith
    refine ⟨hVc, ?_⟩
    rw [hVc] at e1
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    linear_combination e1
  · obtain ⟨rfl, rfl⟩ := h
    constructor
    · unfold vdwSlope
      have : 3 * b - b = 2 * b := by ring
      rw [this]
      field_simp
      ring
    · unfold vdwBend
      have : 3 * b - b = 2 * b := by ring
      rw [this]
      field_simp
      ring
  · unfold vdwPressure
    have : 3 * b - b = 2 * b := by ring
    rw [this]
    field_simp
    ring

/-- **Derivation (the cooling from the equation of state).** Near the state `(T, p)` the Gibbs
energy of a mole is twice continuously differentiable and changes as `dG = -S dT + V dp`. The
enthalpy is `H = G + T S`, and `C_p ≠ 0` is its slope along the temperature. Let `θ(q)` be the
temperature after a throttle at the pressure `q`, so `H` stays the same along it. Its slope
`μ` at `p` is `(T (∂V/∂T)_p - V) / C_p`. When `V = R T / p + B(T)`, it is `(T B' - B) / C_p`. When
moreover `B = b - a / (R T)`, it is `(2 a / (R T) - b) / C_p`. -/
@[book "der:rgs-jt"]
theorem rgs_jt {G S V : ℝ × ℝ → ℝ} {θ : ℝ → ℝ} {T p μ Cp R : ℝ} (hT : 0 < T) (hR : R ≠ 0)
    (hG2 : ContDiffAt ℝ 2 G (T, p))
    (hG : ∀ᶠ w in 𝓝 (T, p), HasFDerivAt G (step (-S w) (V w)) w)
    (hCp : HasDerivAt (fun t => G (t, p) + t * S (t, p)) Cp T) (hCp0 : Cp ≠ 0)
    (hθ : HasDerivAt θ μ p) (hθp : θ p = T)
    (hH : ∀ᶠ q in 𝓝 p, G (θ q, q) + θ q * S (θ q, q) = G (T, p) + T * S (T, p)) :
    μ = (T * deriv (fun t => V (t, p)) T - V (T, p)) / Cp ∧
      (∀ (B : ℝ → ℝ) (B' : ℝ), HasDerivAt B B' T →
        (∀ᶠ t in 𝓝 T, V (t, p) = R * t / p + B t) → μ = (T * B' - B T) / Cp) ∧
      (∀ a b : ℝ, (∀ᶠ t in 𝓝 T, V (t, p) = R * t / p + (b - a / (R * t))) →
        μ = (2 * a / (R * T) - b) / Cp) := by
  subst hθp
  obtain ⟨A', V', hA, hV, h⟩ := mixed (A := fun w => -S w) hG2 hG
  have hS : HasFDerivAt S (-A') (θ p, p) := by simpa [Pi.neg_def] using hA.neg
  have hG0 := hG.self_of_nhds
  have h1 := hCp.unique ((hasDerivAt_left hG0).add
    ((hasDerivAt_id' (θ p)).mul (hasDerivAt_left hS)))
  have g1 : HasDerivAt (fun q => G (θ q, q)) (step (-S (θ p, p)) (V (θ p, p)) (μ, 1)) p :=
    hasDerivAt_along (u := θ) (v := fun q => q) hG0 hθ (hasDerivAt_id' p)
  have g2 : HasDerivAt (fun q => S (θ q, q)) ((-A') (μ, 1)) p :=
    hasDerivAt_along (u := θ) (v := fun q => q) hS hθ (hasDerivAt_id' p)
  have h2 := (g1.add (hθ.mul g2)).unique
    ((hasDerivAt_const p (G (θ p, p) + θ p * S (θ p, p))).congr_of_eventuallyEq hH)
  have hsplit : A' (μ, 1) = μ * A' (1, 0) + A' (0, 1) := by
    have : ((μ, 1) : ℝ × ℝ) = μ • (1, 0) + (0, 1) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  simp only [step_apply, _root_.neg_apply, hsplit, mul_one, mul_zero, add_zero,
    one_mul] at h1 h2
  have key : μ = (θ p * V' (1, 0) - V (θ p, p)) / Cp := by
    rw [eq_div_iff hCp0, ← h]
    linear_combination h2 + μ * h1
  have hB : ∀ (B : ℝ → ℝ) (B' : ℝ), HasDerivAt B B' (θ p) →
      (∀ᶠ t in 𝓝 (θ p), V (t, p) = R * t / p + B t) → μ = (θ p * B' - B (θ p)) / Cp := by
    intro B B' hB he
    have h3 := (hasDerivAt_left hV).unique
      ((((((hasDerivAt_id' (θ p)).const_mul R).div_const p).add hB)).congr_of_eventuallyEq he)
    rw [key, h3, he.self_of_nhds]
    ring
  refine ⟨by rw [(hasDerivAt_left hV).deriv]; exact key, hB, fun a b he => ?_⟩
  have hd : HasDerivAt (fun t => b - a / (R * t)) (a / (R * θ p ^ 2)) (θ p) := by
    have h4 := ((hasDerivAt_const (θ p) a).div ((hasDerivAt_id' (θ p)).const_mul R)
      (mul_ne_zero hR hT.ne')).const_sub b
    convert h4 using 1
    field_simp
    ring
  rw [hB _ _ hd he]
  field_simp
  ring

/-- **Derivation (the room that two balls take from each other).** The molecules are hard balls of
the radius `r` and the volume `v₀ = (4/3) π r³`. The centres of two of them stay `2 r` apart, so
they close off a ball of the volume `8 v₀`, which is `4 v₀` for each molecule and `b = 4 N_A v₀`
for a mole. With `p = R T / (V - b)` the molar volume is `V = R T / p + b`. So the second virial
coefficient is `b`. -/
@[book "der:rgs-pair"]
theorem rgs_pair {r v₀ NA b R T p V : ℝ} (hv : v₀ = 4 / 3 * Real.pi * r ^ 3)
    (hb : b = NA * (4 / 3 * Real.pi * (2 * r) ^ 3 / 2)) (hV : V - b ≠ 0) (hp0 : p ≠ 0)
    (hp : p = R * T / (V - b)) :
    4 / 3 * Real.pi * (2 * r) ^ 3 = 8 * v₀ ∧ b = 4 * NA * v₀ ∧ V = R * T / p + b := by
  refine ⟨by rw [hv]; ring, by rw [hb, hv]; ring, ?_⟩
  have h : p * (V - b) = R * T := by rw [hp, div_mul_cancel₀ _ hV]
  rw [← h, mul_div_cancel_left₀ _ hp0]
  ring

/-- **Derivation (two phases under one tangent).** At a fixed temperature `F` has the slope `-p(V)`.
A straight line of the slope `-p_s` touches the curve of `F` at `V_l < V_g` and lies under it
nearby. Then the pressure is `p_s` at both ends, `F_l - F_g = p_s (V_g - V_l)`, and this is also
the area `∫ p dV` under the isotherm. So the pieces of the isotherm above and below the level
`p_s` have the same area. A point with the share `x` of gas lies on this line. -/
@[book "der:rgs-maxwell"]
theorem rgs_maxwell {F p : ℝ → ℝ} {Vl Vg ps c : ℝ} (hV : Vl < Vg)
    (hF : ∀ V ∈ Set.Icc Vl Vg, HasDerivAt F (-p V) V) (hp : ContinuousOn p (Set.Icc Vl Vg))
    (hl : F Vl = c - ps * Vl) (hg : F Vg = c - ps * Vg)
    (nl : ∀ᶠ V in 𝓝 Vl, c - ps * V ≤ F V) (ng : ∀ᶠ V in 𝓝 Vg, c - ps * V ≤ F V) :
    p Vl = ps ∧ p Vg = ps ∧ F Vl - F Vg = ps * (Vg - Vl) ∧ F Vl - F Vg = ∫ V in Vl..Vg, p V ∧
      ∫ V in Vl..Vg, (p V - ps) = 0 ∧
      ∀ x : ℝ, (1 - x) * F Vl + x * F Vg = c - ps * ((1 - x) * Vl + x * Vg) := by
  have slope : ∀ V ∈ Set.Icc Vl Vg, F V = c - ps * V → (∀ᶠ W in 𝓝 V, c - ps * W ≤ F W) →
      p V = ps := by
    intro V hm he hn
    have hd : HasDerivAt (fun W => F W - (c - ps * W)) (-p V - -(ps * 1)) V :=
      (hF V hm).sub (((hasDerivAt_id' V).const_mul ps).const_sub c)
    have hmin : IsLocalMin (fun W => F W - (c - ps * W)) V := hn.mono fun W hW => by
      simp only [he, sub_self]
      linarith
    have := hmin.hasDerivAt_eq_zero hd
    linarith
  have hi : IntervalIntegrable p MeasureTheory.volume Vl Vg :=
    hp.intervalIntegrable_of_Icc hV.le
  have hint : ∫ V in Vl..Vg, p V = F Vl - F Vg := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun V hm => (hF V (by rwa [Set.uIcc_of_le hV.le] at hm))) hi.neg
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hline : F Vl - F Vg = ps * (Vg - Vl) := by
    rw [hl, hg]
    ring
  refine ⟨slope Vl (Set.left_mem_Icc.mpr hV.le) hl nl, slope Vg (Set.right_mem_Icc.mpr hV.le) hg ng,
    hline, hint.symm, ?_, fun x => ?_⟩
  · rw [intervalIntegral.integral_sub hi intervalIntegrable_const, hint, hline,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [hl, hg]
    ring

end Physics3.T1
