/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Basic
import Physics3.Core

/-!
# T1 Chapter 11: The Maxwell relations

This module states and proves the Lean boxes of Chapter 11 of the volume T1.

* When `dz = A dx + B dy` near a point and `z` is twice continuously differentiable there, the
  slope of `A` along `y` is the slope of `B` along `x`.
* The four Maxwell relations follow from the changes of `U`, `H`, `F` and `G`.
* The reciprocal rule and the cyclic rule `(∂x/∂y)_z (∂y/∂z)_x (∂z/∂x)_y = -1`.
* The energy equation `(∂U/∂V)_T = T (∂p/∂T)_V - p`.
* The gap between the heat capacities, `C_p - C_V = T V α² / κ`.
* The tension `k T L / (N b²)` of a chain of links that turn freely.

A state is a pair of numbers, for example `(T, V)`. The slope along one of them at a fixed value of
the other is the derivative `deriv` of a function of one variable. The change
`dz = A dx + B dy` is the statement that `z` has the derivative `A • fst + B • snd`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.T1

open Filter Topology ContinuousLinearMap

/-- The linear map `(dx, dy) ↦ a dx + b dy`. It is the change of a function with the slopes `a` and
`b`. -/
noncomputable def step (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ := a • fst ℝ ℝ ℝ + b • snd ℝ ℝ ℝ

@[simp]
theorem step_apply (a b : ℝ) (h : ℝ × ℝ) : step a b h = a * h.1 + b * h.2 := by
  simp [step]

/-- The slope along the first variable at a fixed second variable. -/
theorem hasDerivAt_left {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ}
    (h : HasFDerivAt f L (x, y)) : HasDerivAt (fun t => f (t, y)) (L (1, 0)) x :=
  h.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

/-- The slope along the second variable at a fixed first variable. -/
theorem hasDerivAt_right {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ}
    (h : HasFDerivAt f L (x, y)) : HasDerivAt (fun t => f (x, t)) (L (0, 1)) y :=
  h.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

/-- The slope along a path `t ↦ (u(t), v(t))`. -/
theorem hasDerivAt_along {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {u v : ℝ → ℝ} {u' v' t : ℝ}
    (h : HasFDerivAt f L (u t, v t)) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => f (u s, v s)) (L (u', v')) t :=
  HasFDerivAt.comp_hasDerivAt (f := fun s => (u s, v s)) t h (hu.prodMk hv)

/-- **The mixed slopes are equal.** Let `z` be twice continuously differentiable at a point, and
let `dz = A dx + B dy` near it. Then `A` and `B` have derivatives at the point, and the slope of
`A` along `y` is the slope of `B` along `x`. -/
theorem mixed {z A B : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z x)
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt z (step (A y) (B y)) y) :
    ∃ A' B' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt A A' x ∧ HasFDerivAt B B' x ∧ A' (0, 1) = B' (1, 0) := by
  have h2 : HasFDerivAt (fderiv ℝ z) (fderiv ℝ (fderiv ℝ z) x) x :=
    ((hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs := (hz.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hA : A =ᶠ[𝓝 x] fun y => fderiv ℝ z y (1, 0) := hd.mono fun y hy => by
    change A y = fderiv ℝ z y (1, 0)
    rw [hy.fderiv]
    simp
  have hB : B =ᶠ[𝓝 x] fun y => fderiv ℝ z y (0, 1) := hd.mono fun y hy => by
    change B y = fderiv ℝ z y (0, 1)
    rw [hy.fderiv]
    simp
  exact ⟨_, _, (h2.clm_apply (hasFDerivAt_const _ x)).congr_of_eventuallyEq hA,
    (h2.clm_apply (hasFDerivAt_const _ x)).congr_of_eventuallyEq hB, by simpa using hs⟩

/-- The mixed slopes in the form of the book, with the slopes of functions of one variable. -/
theorem mixed_deriv {z A B : ℝ × ℝ → ℝ} {x y : ℝ} (hz : ContDiffAt ℝ 2 z (x, y))
    (hd : ∀ᶠ w in 𝓝 (x, y), HasFDerivAt z (step (A w) (B w)) w) :
    deriv (fun t => A (x, t)) y = deriv (fun t => B (t, y)) x := by
  obtain ⟨A', B', hA, hB, h⟩ := mixed hz hd
  rw [(hasDerivAt_right hA).deriv, (hasDerivAt_left hB).deriv, h]

/-- **Derivation (the four relations).** Near a state the energies are twice continuously
differentiable, and they change as `dU = T dS - p dV`, `dH = T dS + V dp`, `dF = -S dT - p dV` and
`dG = -S dT + V dp`. Each energy has its own pair of variables, and the other two quantities are
functions of that pair. Then
`(∂T/∂V)_S = -(∂p/∂S)_V`, `(∂T/∂p)_S = (∂V/∂S)_p`, `(∂S/∂V)_T = (∂p/∂T)_V` and
`-(∂S/∂p)_T = (∂V/∂T)_p`. -/
@[book "der:mxr-maxwell"]
theorem mxr_maxwell {U H F G Tu pu Th Vh Sf pf Sg Vg : ℝ × ℝ → ℝ} {S V T p : ℝ}
    (hU2 : ContDiffAt ℝ 2 U (S, V)) (hH2 : ContDiffAt ℝ 2 H (S, p))
    (hF2 : ContDiffAt ℝ 2 F (T, V)) (hG2 : ContDiffAt ℝ 2 G (T, p))
    (hU : ∀ᶠ w in 𝓝 (S, V), HasFDerivAt U (step (Tu w) (-pu w)) w)
    (hH : ∀ᶠ w in 𝓝 (S, p), HasFDerivAt H (step (Th w) (Vh w)) w)
    (hF : ∀ᶠ w in 𝓝 (T, V), HasFDerivAt F (step (-Sf w) (-pf w)) w)
    (hG : ∀ᶠ w in 𝓝 (T, p), HasFDerivAt G (step (-Sg w) (Vg w)) w) :
    deriv (fun v => Tu (S, v)) V = -deriv (fun s => pu (s, V)) S ∧
      deriv (fun q => Th (S, q)) p = deriv (fun s => Vh (s, p)) S ∧
      deriv (fun v => Sf (T, v)) V = deriv (fun t => pf (t, V)) T ∧
      -deriv (fun q => Sg (T, q)) p = deriv (fun t => Vg (t, p)) T := by
  have h1 := mixed_deriv (B := fun w => -pu w) hU2 hU
  have h2 := mixed_deriv hH2 hH
  have h3 := mixed_deriv (A := fun w => -Sf w) (B := fun w => -pf w) hF2 hF
  have h4 := mixed_deriv (A := fun w => -Sg w) hG2 hG
  rw [deriv.fun_neg] at h1 h4
  rw [deriv.fun_neg, deriv.fun_neg] at h3
  exact ⟨h1, h2, neg_injective h3, h4⟩

/-- **Derivation (the reciprocal and the cyclic rules).** Let `z = f(x, y)` have the slopes `a ≠ 0`
along `x` and `b ≠ 0` along `y` at the point `(x₀, y₀)`, with `z₀ = f(x₀, y₀)`. Let `Xy(z)` be the
value of `x` that gives `z` at the fixed `y₀`, `X(y)` the value of `x` on the curve `z = z₀`, and
`Y(z)` the value of `y` that gives `z` at the fixed `x₀`. Then the slope of `Xy` is `1 / a`, and
the slope of `X`, the slope of `Y` and `a` have the product `-1`. -/
@[book "der:mxr-cyclic"]
theorem mxr_cyclic {f : ℝ × ℝ → ℝ} {Xy X Y : ℝ → ℝ} {x₀ y₀ z₀ a b xz xy yz : ℝ}
    (hf : HasFDerivAt f (step a b) (x₀, y₀)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hXy : HasDerivAt Xy xz z₀) (hX : HasDerivAt X xy y₀) (hY : HasDerivAt Y yz z₀)
    (h1 : Xy z₀ = x₀) (h2 : X y₀ = x₀) (h3 : Y z₀ = y₀)
    (e1 : ∀ᶠ z in 𝓝 z₀, f (Xy z, y₀) = z) (e2 : ∀ᶠ y in 𝓝 y₀, f (X y, y) = z₀)
    (e3 : ∀ᶠ z in 𝓝 z₀, f (x₀, Y z) = z) :
    HasDerivAt (fun x => f (x, y₀)) a x₀ ∧ xz = 1 / a ∧ xy * yz * a = -1 := by
  have hs : HasDerivAt (fun x => f (x, y₀)) a x₀ := by simpa using hasDerivAt_left hf
  have k1 : a * xz = 1 := by
    have h := (h1 ▸ hf : HasFDerivAt f (step a b) (Xy z₀, y₀)).comp_hasDerivAt z₀
      (hXy.prodMk (hasDerivAt_const z₀ y₀))
    have h' := h.unique ((hasDerivAt_id' z₀).congr_of_eventuallyEq e1)
    simpa using h'
  have k2 : a * xy + b = 0 := by
    have hf' : HasFDerivAt f (step a b) (X y₀, y₀) := by rw [h2]; exact hf
    have h := hasDerivAt_along (u := X) (v := fun y => y) hf' hX (hasDerivAt_id' y₀)
    have h' := h.unique ((hasDerivAt_const y₀ z₀).congr_of_eventuallyEq e2)
    simpa using h'
  have k3 : b * yz = 1 := by
    have h := (h3 ▸ hf : HasFDerivAt f (step a b) (x₀, Y z₀)).comp_hasDerivAt z₀
      ((hasDerivAt_const z₀ x₀).prodMk hY)
    have h' := h.unique ((hasDerivAt_id' z₀).congr_of_eventuallyEq e3)
    simpa using h'
  refine ⟨hs, by rw [eq_div_iff ha, mul_comm, k1], mul_left_cancel₀ hb ?_⟩
  linear_combination a * xy * k3 + k2

/-- **Derivation (the energy equation).** Near the state `(T, V)` the Helmholtz energy is twice
continuously differentiable and changes as `dF = -S dT - p dV`. The energy is `U = F + T S`. Then
its slope along the volume at a fixed temperature is `(∂U/∂V)_T = T (∂p/∂T)_V - p`. -/
@[book "der:mxr-energy"]
theorem mxr_energy {F S p : ℝ × ℝ → ℝ} {T V : ℝ} (hF2 : ContDiffAt ℝ 2 F (T, V))
    (hF : ∀ᶠ w in 𝓝 (T, V), HasFDerivAt F (step (-S w) (-p w)) w) :
    HasDerivAt (fun v => F (T, v) + T * S (T, v))
      (T * deriv (fun t => p (t, V)) T - p (T, V)) V := by
  obtain ⟨A', B', hA, hB, h⟩ := mixed (A := fun w => -S w) (B := fun w => -p w) hF2 hF
  have h1 := hasDerivAt_right hF.self_of_nhds
  have h2 := (hasDerivAt_right hA).neg.const_mul T
  have h3 := (hasDerivAt_left hB).neg.deriv
  simp only [neg_neg, Pi.neg_apply, Pi.neg_def] at h2 h3
  rw [h3, ← h]
  convert h1.add h2 using 1
  simp
  ring

/-- **Derivation (the gap between the heat capacities).** Near the state `(T, V)` with `V ≠ 0` the
Helmholtz energy is twice continuously differentiable and changes as `dF = -S dT - p dV`. Let
`Vp(t)` be the volume at the temperature `t` and the fixed pressure `p(T, V)`. The heat capacities
are `C_V = T (∂S/∂T)_V` and `C_p = T (∂S/∂T)_p`. The expansion is `α = (∂V/∂T)_p / V`, and the
compressibility is `κ = -1 / (V (∂p/∂V)_T)` with a slope that is not zero. Then
`C_p - C_V = T V α² / κ`. -/
@[book "der:mxr-cp-cv"]
theorem mxr_cp_cv {F S p : ℝ × ℝ → ℝ} {Vp : ℝ → ℝ} {T V V' Cp Cv α κ : ℝ} (hV0 : V ≠ 0)
    (hF2 : ContDiffAt ℝ 2 F (T, V))
    (hF : ∀ᶠ w in 𝓝 (T, V), HasFDerivAt F (step (-S w) (-p w)) w)
    (hVp : HasDerivAt Vp V' T) (hVT : Vp T = V) (hc : ∀ᶠ t in 𝓝 T, p (t, Vp t) = p (T, V))
    (hs : deriv (fun v => p (T, v)) V ≠ 0) (hCv : Cv = T * deriv (fun t => S (t, V)) T)
    (hCp : Cp = T * deriv (fun t => S (t, Vp t)) T) (hα : α = V' / V)
    (hκ : κ = -1 / (V * deriv (fun v => p (T, v)) V)) :
    Cp - Cv = T * V * α ^ 2 / κ := by
  subst hVT
  obtain ⟨A', B', hA, hB, h⟩ := mixed (A := fun w => -S w) (B := fun w => -p w) hF2 hF
  have hS : HasFDerivAt S (-A') (T, Vp T) := by simpa [Pi.neg_def] using hA.neg
  have hp : HasFDerivAt p (-B') (T, Vp T) := by simpa [Pi.neg_def] using hB.neg
  have hpath := (hasDerivAt_id' T).prodMk hVp
  have hsplit : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L (1, V') = L (1, 0) + V' * L (0, 1) := fun L => by
    have : ((1, V') : ℝ × ℝ) = (1, 0) + V' • (0, 1) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have h1 : HasDerivAt (fun t => S (t, Vp t)) ((-A') (1, V')) T := hS.comp_hasDerivAt T hpath
  have h2 : HasDerivAt (fun t => p (t, Vp t)) ((-B') (1, V')) T := hp.comp_hasDerivAt T hpath
  have h3 := h2.unique ((hasDerivAt_const T (p (T, Vp T))).congr_of_eventuallyEq hc)
  rw [hsplit] at h1 h3
  rw [(hasDerivAt_right hp).deriv] at hs hκ
  rw [(hasDerivAt_left hS).deriv] at hCv
  rw [h1.deriv] at hCp
  rw [hCp, hCv, hα, hκ]
  simp only [_root_.neg_apply] at *
  rw [← h] at h3
  have hs' : B' (0, 1) ≠ 0 := fun h0 => hs (by rw [h0, neg_zero])
  field_simp
  linear_combination T * V' * h3

/-- **Derivation (the tension of a chain).** A chain of `N` links of the length `b` has `n` links
along `+x` and `N - n` along `-x`, so its length is `L = n b - (N - n) b`. One more link along `+x`
multiplies the count `N! / (n! (N - n)!)` by `(N - n + 1) / n`. For a long chain the book writes the
logarithm of the factor of step `j` as `-2 (2 j - 1) / N`. With `n = N / 2 + m` the sum of the steps
`1` to `m` is `-2 m² / N`, which is `-L² / (2 N b²)`. Then `S(L) = S₀ - k L² / (2 N b²)`, and with
an energy that does not depend on `L` the tension is `f = -T dS/dL = k T L / (N b²)`. -/
@[book "der:mxr-chain"]
theorem mxr_chain {N b k T S₀ : ℝ} (hN : N ≠ 0) (hb : b ≠ 0) :
    (∀ m : ℝ, (N / 2 + m) * b - (N - (N / 2 + m)) * b = 2 * m * b) ∧
      (∀ M n : ℕ, 1 ≤ n → n ≤ M →
        ((M.choose n : ℕ) : ℝ) = M.choose (n - 1) * ((M - n + 1) / n)) ∧
      (∀ m : ℕ, ∑ j ∈ Finset.range m, -2 * (2 * ((j : ℝ) + 1) - 1) / N =
        -(2 * m * b) ^ 2 / (2 * N * b ^ 2)) ∧
      ∀ L : ℝ, -T * deriv (fun L => S₀ - k * L ^ 2 / (2 * N * b ^ 2)) L =
        k * T * L / (N * b ^ 2) := by
  refine ⟨fun m => by ring, fun M n h1 h2 => ?_, fun m => ?_, fun L => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h := Nat.choose_succ_right_eq M i
    have h' : ((M.choose (i + 1) : ℕ) : ℝ) * (i + 1) = M.choose i * (M - i) := by
      rw [← Nat.cast_sub (by omega : i ≤ M)]
      exact_mod_cast h
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, eq_div_iff hi, h']
    ring
  · have h : ∑ j ∈ Finset.range m, (2 * ((j : ℝ) + 1) - 1) = (m : ℝ) ^ 2 := by
      induction m with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [← Finset.sum_div, ← Finset.mul_sum, h]
    field_simp
  · have h : HasDerivAt (fun L => S₀ - k * L ^ 2 / (2 * N * b ^ 2))
        (-(k * (2 * L) / (2 * N * b ^ 2))) L := by
      simpa using (((hasDerivAt_pow 2 L).const_mul k).div_const (2 * N * b ^ 2)).const_sub S₀
    rw [h.deriv]
    field_simp

end Physics3.T1
