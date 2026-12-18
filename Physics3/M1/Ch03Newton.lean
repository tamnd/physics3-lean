/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Physlib.ClassicalMechanics.FreeParticle.Basic
import Physics3.Core

/-!
# M1 Chapter 3: Newton's laws

This module states and proves the Lean boxes of Chapter 3 of the volume M1.

* `Motion E` is the motion of a body in a real normed space `E`: the position `r`, the velocity
  `v` and the acceleration `a`, with `v` the derivative of `r` and `a` the derivative of `v`.
* Newton's second law `F = m a` for a net force `F`, and Newton's first law: zero net force
  gives a constant velocity. For a mass `m > 0` the second law gives the first law.
* Zero net force gives the motion on a straight line `r t = r₀ + t v₀`.
* On a line, a motion under zero net force is a free particle of Physlib: it satisfies
  `ClassicalMechanics.FreeParticle.NewtonsSecondLaw`.

The laws hold in an inertial frame of reference. The frame is not a part of the statements: the
position, the velocity and the acceleration are those that an inertial frame measures.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

/-- A vector function whose derivative is the constant `c` at each time is
`f t = f 0 + t • c`. -/
theorem eq_add_smul_of_hasDerivAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {c : E} (hf : ∀ t, HasDerivAt f c t) (t : ℝ) : f t = f 0 + t • c := by
  have h : ∀ s, HasDerivAt (fun s => f s - s • c) 0 s := fun s =>
    ((hf s).sub ((hasDerivAt_id s).smul_const c)).congr_deriv (by rw [one_smul, sub_self])
  have h2 :=
    is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [zero_smul, sub_zero] at h2
  rw [← h2, sub_add_cancel]

/-- The motion of a body in a real normed space `E`. The velocity `v` is the derivative of the
position `r`, and the acceleration `a` is the derivative of the velocity. -/
structure Motion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The position at each time. -/
  r : ℝ → E
  /-- The velocity at each time. -/
  v : ℝ → E
  /-- The acceleration at each time. -/
  a : ℝ → E
  hasDerivAt_r : ∀ t, HasDerivAt r (v t) t
  hasDerivAt_v : ∀ t, HasDerivAt v (a t) t

namespace Motion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Motion E)

/-- **Law (Newton's second law).** In an inertial frame of reference, the net force on a body is
equal to its mass times its acceleration: $\mathbf{F}_\text{net} = m\mathbf{a}$ at each time. -/
@[book "law:newton-second"]
def SecondLaw (m : ℝ) (F : ℝ → E) : Prop :=
  ∀ t, F t = m • M.a t

/-- **Law (Newton's first law).** In an inertial frame of reference, a body on which the net force
is zero moves with a constant velocity: it stays at rest, or it moves on a straight line at a
constant speed. `first_law` shows that the second law with a mass $m > 0$ gives the first law. -/
@[book "law:newton-first"]
def FirstLaw (F : ℝ → E) : Prop :=
  (∀ t, F t = 0) → ∀ t, M.v t = M.v 0

/-- Under the second law with a mass `m > 0`, zero net force gives zero acceleration. -/
theorem a_eq_zero {m : ℝ} (hm : 0 < m) {F : ℝ → E} (hF : M.SecondLaw m F)
    (h0 : ∀ t, F t = 0) (t : ℝ) : M.a t = 0 :=
  (smul_eq_zero.mp ((hF t).symm.trans (h0 t))).resolve_left hm.ne'

/-- The second law with a mass `m > 0` gives the first law. -/
theorem first_law {m : ℝ} (hm : 0 < m) {F : ℝ → E} (hF : M.SecondLaw m F) : M.FirstLaw F :=
  fun h0 t => by
    simpa using eq_add_smul_of_hasDerivAt_const
      (fun s => (M.hasDerivAt_v s).congr_deriv (M.a_eq_zero hm hF h0 s)) t

/-- **Proposition (zero net force gives straight-line motion).** Let a body of mass $m > 0$ obey
the second law. If $\mathbf{F}_\text{net} = \mathbf{0}$ at all times, then
$\mathbf{r}(t) = \mathbf{r}_0 + \mathbf{v}_0 t$, where $\mathbf{r}_0$ and $\mathbf{v}_0$ are the
position and the velocity at $t = 0$. -/
@[book "prop:zero-force-motion"]
theorem zero_force_motion {m : ℝ} (hm : 0 < m) {F : ℝ → E} (hF : M.SecondLaw m F)
    (h0 : ∀ t, F t = 0) (t : ℝ) : M.r t = M.r 0 + t • M.v 0 :=
  eq_add_smul_of_hasDerivAt_const
    (fun s => (M.hasDerivAt_r s).congr_deriv (M.first_law hm hF h0 s)) t

/-- The velocity of Physlib of the trajectory `τ ↦ r τ` of a motion on a line, with the time of
Physlib, is the velocity `v` of the motion. -/
theorem physlib_velocity_eq (M : Motion ℝ) (s : ClassicalMechanics.FreeParticle) :
    s.velocity (fun τ : Time => M.r τ.val) = fun τ => M.v τ.val := by
  funext τ
  exact Time.deriv_eq_of_hasDerivAt (f := fun τ : Time => M.r τ.val) (M.hasDerivAt_r τ.val)

/-- A motion on a line under zero net force is a free particle of Physlib: with the mass of the
free particle `s`, it satisfies `ClassicalMechanics.FreeParticle.NewtonsSecondLaw`, the second law
of Physlib for a body with no force on it. Physlib then gives the conservation of its momentum
and of its kinetic energy. -/
theorem zero_force_freeParticle (M : Motion ℝ) (s : ClassicalMechanics.FreeParticle) {F : ℝ → ℝ}
    (hF : M.SecondLaw s.mass F) (h0 : ∀ t, F t = 0) (t : Time) :
    s.NewtonsSecondLaw (fun τ : Time => M.r τ.val) t := by
  rw [ClassicalMechanics.FreeParticle.NewtonsSecondLaw, physlib_velocity_eq,
    Time.deriv_eq_of_hasDerivAt (f := fun τ : Time => M.v τ.val) (M.hasDerivAt_v t.val),
    M.a_eq_zero s.mass_pos hF h0, mul_zero]

end Motion

end Physics3.M1
