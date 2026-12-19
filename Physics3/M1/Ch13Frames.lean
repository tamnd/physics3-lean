/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Physics3.M1.Ch03Newton
import Physics3.M1.Ch09AngularMomentum

/-!
# M1 Chapter 13: Accelerated frames

This module states and proves the Lean boxes of Chapter 13 of the volume M1.

* A frame whose axes do not turn and whose origin moves with the acceleration `A`: the motion of a
  body relative to the frame obeys `m a' = F - m A` (`linear_inertial_force`).
* The derivative of a vector in a rotating frame, `(dQ/dt)_S = (dQ/dt)_S' + Ω × Q`, from the
  derivatives `Ω × e'ᵢ` of the unit vectors of the frame (`rotating_derivative`), and the same rule
  for the rotation `R(t)` about the axis `z` at the rate `Ω` (`rotating_derivative_axis`).
* The acceleration in a rotating frame, `a = a' + 2 Ω × v' + Ω × (Ω × r) + dΩ/dt × r`
  (`rotating_acceleration`), and the second law in the rotating frame (`rotating_newton`).
* The tidal acceleration `(G M / d³) [3 (r · d̂) d̂ - r]` as the first-order term of the pull
  `G M (d - r) / |d - r|³` of a body at `d` (`tidal_acceleration`). The first-order term is the
  Fréchet derivative at `r = 0`.

The vectors of the rotating frames are in `ℝ³`, as the type `Fin 3 → ℝ` of Mathlib, with the cross
product `crossProduct` (notation `⨯₃`). The tidal acceleration is in a real inner product space.

Physlib has no accelerated or rotating frames and no tidal force, so the proofs here use Mathlib
only.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open Matrix

/-! ### A frame that accelerates without turning -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The motion of the body `B` relative to a frame whose axes do not turn and whose origin has the
motion `O`: the position `r - R`, the velocity `v - Ṙ` and the acceleration `a - A`. -/
def Motion.relative (B O : Motion E) : Motion E where
  r t := B.r t - O.r t
  v t := B.v t - O.v t
  a t := B.a t - O.a t
  hasDerivAt_r t := (B.hasDerivAt_r t).sub (O.hasDerivAt_r t)
  hasDerivAt_v t := (B.hasDerivAt_v t).sub (O.hasDerivAt_v t)

/-- **Derivation (the equation of motion in a frame that accelerates without turning).** A body
obeys the second law `m a = F` in an inertial frame `S`. A frame `S'` has axes parallel to those of
`S`, and its origin has the motion `O` with the acceleration `A = O.a`. Relative to `S'`, the body
obeys the second law with the force `F - m A`: `m a' = F - m A`. The acceleration `A` can change
with time. -/
@[book "der:linear-inertial-force"]
theorem linear_inertial_force (B O : Motion E) {m : ℝ} {F : ℝ → E} (hF : B.SecondLaw m F) :
    (B.relative O).SecondLaw m (fun t => F t - m • O.a t) := by
  intro t
  simp [Motion.relative, hF t, smul_sub]

end Linear

/-! ### The derivative of a vector in a rotating frame -/

/-- **Derivation (the derivative of a vector in a rotating frame).** The unit vectors `e i` of a
frame `S'` change in `S` at the rates `Ω × e i`. A vector `Q = ∑ qᵢ eᵢ` with the components `qᵢ` in
`S'` has the derivative `∑ q'ᵢ eᵢ + Ω × Q` in `S`, where `∑ q'ᵢ eᵢ` is its derivative in `S'`. The
rule holds at each instant, also when `Ω` changes with time. -/
@[book "der:rotating-derivative"]
theorem rotating_derivative {e : Fin 3 → ℝ → Fin 3 → ℝ} {q : Fin 3 → ℝ → ℝ} {Ω q' : Fin 3 → ℝ}
    {t : ℝ} (he : ∀ i, HasDerivAt (e i) (Ω ⨯₃ e i t) t) (hq : ∀ i, HasDerivAt (q i) (q' i) t) :
    HasDerivAt (fun s => ∑ i, q i s • e i s) (∑ i, q' i • e i t + Ω ⨯₃ ∑ i, q i t • e i t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hq i).smul (he i)
  convert h using 1
  simp only [map_sum, map_smul, Finset.sum_add_distrib]
  rw [add_comm]

/-- The rotation of `ℝ³` by the angle `φ` about the axis `z`. -/
noncomputable def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

/-- The unit vector of the axis `z`. -/
def unitZ : Fin 3 → ℝ := ![0, 0, 1]

/-- A rotation about the axis `z` commutes with the cross product by a vector on the axis. -/
theorem rotZ_mulVec_cross (φ w : ℝ) (x : Fin 3 → ℝ) :
    rotZ φ *ᵥ ((w • unitZ) ⨯₃ x) = (w • unitZ) ⨯₃ (rotZ φ *ᵥ x) := by
  ext i
  fin_cases i <;>
    simp [rotZ, unitZ, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The rotation `R(t) = rotZ (θ t)` turns about the axis `z` at the rate `ω = θ'`, so `Ω = ω z`.
A vector with the components `q` in the rotating frame is `Q = R q` in `S`. Its derivative in `S` is
`R (q' + Ω × q)`, which is `R q' + Ω × Q`: the rule of `rotating_derivative`. -/
theorem rotating_derivative_axis {θ : ℝ → ℝ} {q : ℝ → Fin 3 → ℝ} {ω t : ℝ} {q' : Fin 3 → ℝ}
    (hθ : HasDerivAt θ ω t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => rotZ (θ s) *ᵥ q s) (rotZ (θ t) *ᵥ (q' + (ω • unitZ) ⨯₃ q t)) t ∧
      rotZ (θ t) *ᵥ (q' + (ω • unitZ) ⨯₃ q t) =
        rotZ (θ t) *ᵥ q' + (ω • unitZ) ⨯₃ (rotZ (θ t) *ᵥ q t) := by
  refine ⟨?_, by rw [mulVec_add, rotZ_mulVec_cross]⟩
  have hc := hθ.cos
  have hs := hθ.sin
  have h0 := hasDerivAt_pi.1 hq 0
  have h1 := hasDerivAt_pi.1 hq 1
  have h2 := hasDerivAt_pi.1 hq 2
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · convert (hc.mul h0).sub (hs.mul h1) using 1
    · ext s; simp [rotZ, mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp [rotZ, unitZ, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · convert (hs.mul h0).add (hc.mul h1) using 1
    · ext s; simp [rotZ, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [rotZ, unitZ, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · convert h2 using 1
    · ext s; simp [rotZ, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [rotZ, unitZ, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]

/-! ### The acceleration in a rotating frame -/

/-- A frame `S'` that turns about a common origin with the angular velocity `Ω`, as seen from an
inertial frame `S`. The unit vectors `e i` of `S'` change at the rates `Ω × e i`, and `dΩ` is the
derivative of `Ω`. -/
structure RotatingFrame where
  /-- The unit vectors of the frame, in `S`. -/
  e : Fin 3 → ℝ → Fin 3 → ℝ
  /-- The angular velocity of the frame. -/
  Ω : ℝ → Fin 3 → ℝ
  /-- The derivative of the angular velocity. -/
  dΩ : ℝ → Fin 3 → ℝ
  hasDerivAt_e : ∀ i t, HasDerivAt (e i) (Ω t ⨯₃ e i t) t
  hasDerivAt_Ω : ∀ t, HasDerivAt Ω (dΩ t) t

namespace RotatingFrame

variable (S : RotatingFrame)

/-- The vector `∑ qᵢ eᵢ` with the components `q` in the frame. -/
def vec (q : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ∑ i, q i t • S.e i t

/-- **Derivation (the acceleration in a rotating frame).** A body has the coordinates `x` in the
rotating frame, with the derivatives `x'` and `x''`. Its position is `r = vec x`, its velocity in
the frame is `v' = vec x'` and its acceleration in the frame is `a' = vec x''`. In `S`, the
velocity is `v = v' + Ω × r`, and the acceleration is
`a = a' + 2 Ω × v' + Ω × (Ω × r) + dΩ/dt × r`. -/
@[book "der:rotating-acceleration"]
theorem rotating_acceleration {x x' x'' : Fin 3 → ℝ → ℝ}
    (hx : ∀ i t, HasDerivAt (x i) (x' i t) t) (hx' : ∀ i t, HasDerivAt (x' i) (x'' i t) t)
    (t : ℝ) :
    HasDerivAt (S.vec x) (S.vec x' t + S.Ω t ⨯₃ S.vec x t) t ∧
      HasDerivAt (fun s => S.vec x' s + S.Ω s ⨯₃ S.vec x s)
        (S.vec x'' t + 2 • S.Ω t ⨯₃ S.vec x' t + S.Ω t ⨯₃ (S.Ω t ⨯₃ S.vec x t) +
          S.dΩ t ⨯₃ S.vec x t) t := by
  have hr : ∀ s, HasDerivAt (S.vec x) (S.vec x' s + S.Ω s ⨯₃ S.vec x s) s := fun s =>
    rotating_derivative (fun i => S.hasDerivAt_e i s) fun i => hx i s
  have hv : HasDerivAt (S.vec x') (S.vec x'' t + S.Ω t ⨯₃ S.vec x' t) t :=
    rotating_derivative (fun i => S.hasDerivAt_e i t) fun i => hx' i t
  refine ⟨hr t, ?_⟩
  convert hv.add (hasDerivAt_cross (S.hasDerivAt_Ω t) (hr t)) using 1
  simp only [map_add, two_smul]
  abel

/-- **The second law in a rotating frame.** If the acceleration `a` of the body in `S` obeys
`m a = F`, then its acceleration `a'` in the rotating frame obeys
`m a' = F - 2 m Ω × v' - m Ω × (Ω × r) - m dΩ/dt × r`. -/
theorem rotating_newton {x x' x'' : Fin 3 → ℝ → ℝ}
    (hx : ∀ i t, HasDerivAt (x i) (x' i t) t) (hx' : ∀ i t, HasDerivAt (x' i) (x'' i t) t)
    {v a : ℝ → Fin 3 → ℝ} (hv : ∀ t, HasDerivAt (S.vec x) (v t) t)
    (ha : ∀ t, HasDerivAt v (a t) t) {m : ℝ} {F : ℝ → Fin 3 → ℝ} (hF : ∀ t, m • a t = F t)
    (t : ℝ) :
    m • S.vec x'' t = F t - (2 * m) • S.Ω t ⨯₃ S.vec x' t -
      m • S.Ω t ⨯₃ (S.Ω t ⨯₃ S.vec x t) - m • S.dΩ t ⨯₃ S.vec x t := by
  have h := S.rotating_acceleration hx hx' t
  have hvv : v = fun s => S.vec x' s + S.Ω s ⨯₃ S.vec x s :=
    funext fun s => (hv s).unique ((S.rotating_acceleration hx hx' s).1)
  subst hvv
  rw [← hF t, (ha t).unique h.2, mul_smul]
  simp only [smul_add, two_smul]
  abel

end RotatingFrame

/-! ### The tidal acceleration -/

section Tidal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pull per unit mass at the point `r` of a body of mass `M` at the point `d`, with
`GM = G M`: the vector `G M (d - r) / |d - r|³`. -/
noncomputable def pull (GM : ℝ) (d r : V) : V :=
  (GM / ‖d - r‖ ^ 3) • (d - r)

/-- `(a²)^(-n/2) = 1 / aⁿ` for `a ≥ 0`. -/
theorem sq_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a ^ 2) ^ (-(n : ℝ) / 2) = (a ^ n)⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring, Real.rpow_neg ha,
    Real.rpow_natCast]

/-- **Derivation (the tidal acceleration).** A body of mass `M` is at the point `d ≠ 0`, with
`GM = G M`. To first order in `r`, the pull at the point `r` minus the pull at the centre `0` is the
tidal acceleration `(G M / d³) [3 (r · d̂) d̂ - r]`, with `d̂ = d / |d|`: the linear map `T` with
these values is the Fréchet derivative of the pull at `0`. -/
@[book "der:tidal-acceleration"]
theorem tidal_acceleration (GM : ℝ) {d : V} (hd : d ≠ 0) :
    ∃ T : V →L[ℝ] V, HasFDerivAt (pull GM d) T 0 ∧
      ∀ r, T r = (GM / ‖d‖ ^ 3) •
        ((3 * inner ℝ r (‖d‖⁻¹ • d)) • (‖d‖⁻¹ • d) - r) := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have e3 : ∀ x : V, (‖x‖ ^ 2) ^ (-3 / 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := fun x => by
    have h := sq_rpow_neg_half (norm_nonneg x) 3
    rwa [Nat.cast_ofNat] at h
  have e5 : (‖d‖ ^ 2) ^ (-3 / 2 - 1 : ℝ) = (‖d‖ ^ 5)⁻¹ := by
    rw [show (-3 / 2 - 1 : ℝ) = -((5 : ℕ) : ℝ) / 2 by norm_num]
    exact sq_rpow_neg_half (norm_nonneg d) 5
  have hsub : HasFDerivAt (fun r : V => d - r) (-ContinuousLinearMap.id ℝ V) 0 :=
    (hasFDerivAt_id (0 : V)).const_sub d
  have hpow := hsub.norm_sq.rpow_const (p := -3 / 2) (Or.inl (by simp [hd'.ne']))
  have hfun : pull GM d = (fun r => GM * (‖d - r‖ ^ 2) ^ (-3 / 2 : ℝ)) • fun r => d - r := by
    funext r
    change _ = (GM * (‖d - r‖ ^ 2) ^ (-3 / 2 : ℝ)) • (d - r)
    rw [pull, e3, div_eq_mul_inv]
  rw [hfun]
  refine ⟨_, (hpow.const_mul GM).smul hsub, fun r => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, sub_zero]
  rw [e3, e5]
  simp only [innerSL_apply_apply, inner_neg_right, inner_smul_right, real_inner_comm d r,
    smul_eq_mul, nsmul_eq_mul]
  match_scalars <;> field_simp

end Tidal

end Physics3.M1
