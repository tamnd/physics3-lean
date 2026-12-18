/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.M1.Ch03Newton

/-!
# M1 Chapter 5: Momentum

This module states and proves the Lean boxes of Chapter 5 of the volume M1.

* The momentum `p = m v` of a body, and the impulse `∫ F dt` of a force.
* The impulse-momentum theorem: the change of the momentum of a body of fixed mass is the impulse
  of the net force.
* Two bodies whose forces on each other obey the third law, with no other force, keep their total
  momentum.
* A system of particles whose internal forces obey the third law: the derivative of the total
  momentum is the sum of the external forces, and an isolated system keeps its total momentum.
* The centre of mass `R = (1 / M) ∑ mᵢ rᵢ` moves as a body of mass `M` under the sum of the
  external forces, and at a constant velocity when the system is isolated.

The bodies move in a real normed space `E` and obey the second law of `Motion.SecondLaw`
(Chapter 3). The internal force `f i j t` is the force of particle `j` on particle `i`; the third
law says `f i j t = -f j i t`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition (momentum).** The momentum of a body of mass $m$ that moves with the velocity
$\mathbf{v}$ is the vector $\mathbf{p} = m\mathbf{v}$. -/
@[book "def:momentum"]
def momentum (m : ℝ) (v : E) : E :=
  m • v

/-- **Definition (impulse).** The impulse of a force $\mathbf{F}(t)$ that acts from the time $t_1$
to the time $t_2$ is $\mathbf{J} = \int_{t_1}^{t_2} \mathbf{F}(t)\,\mathrm{d}t$. -/
@[book "def:impulse"]
noncomputable def impulse (F : ℝ → E) (t₁ t₂ : ℝ) : E :=
  ∫ t in t₁..t₂, F t

/-- **Derivation (impulse and momentum).** Let $\mathbf{F}_\text{net}(t)$ be the net force on a
body of fixed mass $m$, and let it be integrable from $t_1$ to $t_2$. Then the change of the
momentum of the body is the impulse of the net force:
$\mathbf{p}(t_2) - \mathbf{p}(t_1) = \int_{t_1}^{t_2} \mathbf{F}_\text{net}(t)\,\mathrm{d}t$. -/
@[book "der:impulse-momentum"]
theorem impulse_momentum [CompleteSpace E] (M : Motion E) {m : ℝ} {F : ℝ → E}
    (hF : M.SecondLaw m F) {t₁ t₂ : ℝ} (hint : IntervalIntegrable F volume t₁ t₂) :
    momentum m (M.v t₂) - momentum m (M.v t₁) = impulse F t₁ t₂ := by
  have h : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun s => momentum m (M.v s)) (F t) t :=
    fun t _ => ((M.hasDerivAt_v t).const_smul m).congr_deriv (hF t).symm
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h hint).symm

/-- **Derivation (momentum of two bodies).** Two bodies A and B of masses $m_A$ and $m_B$ exert
the forces $\mathbf{F}_{BA}$ (on A) and $\mathbf{F}_{AB} = -\mathbf{F}_{BA}$ (on B) on each
other, by the third law, and no other force acts on either body. Then the total momentum
$\mathbf{p}_A + \mathbf{p}_B$ does not change in time. -/
@[book "der:two-body-momentum"]
theorem two_body_momentum (A B : Motion E) {mA mB : ℝ} {FA FB : ℝ → E}
    (hA : A.SecondLaw mA FA) (hB : B.SecondLaw mB FB) (h3 : ∀ t, FB t = -FA t) (t : ℝ) :
    momentum mA (A.v t) + momentum mB (B.v t) = momentum mA (A.v 0) + momentum mB (B.v 0) := by
  have h : ∀ s, HasDerivAt (fun s => momentum mA (A.v s) + momentum mB (B.v s)) 0 s :=
    fun s => (((A.hasDerivAt_v s).const_smul mA).add
      ((B.hasDerivAt_v s).const_smul mB)).congr_deriv (by rw [← hA s, ← hB s, h3 s, add_neg_cancel])
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- The internal forces of a system add to zero when they obey the third law. -/
theorem sum_sum_eq_zero_of_antisymm {ι : Type*} [Fintype ι] (f : ι → ι → E)
    (h : ∀ i j, f i j = -f j i) : ∑ i, ∑ j, f i j = 0 := by
  have h1 : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j :=
    calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, -f j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
      _ = -∑ i, ∑ j, f j i := by simp only [Finset.sum_neg_distrib]
      _ = -∑ i, ∑ j, f i j := by rw [Finset.sum_comm]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, f i j = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

section System

variable {ι : Type*} [Fintype ι]

/-- The total momentum `∑ mᵢ vᵢ` of a system of particles at the time `t`. -/
def totalMomentum (M : ι → Motion E) (m : ι → ℝ) (t : ℝ) : E :=
  ∑ i, momentum (m i) ((M i).v t)

/-- Under the second law with the internal forces `f` of the third law and the external forces
`Fext`, the sum of the `mᵢ aᵢ` is the sum of the external forces. -/
theorem sum_smul_a_eq (M : ι → Motion E) (m : ι → ℝ) (f : ι → ι → ℝ → E) (Fext : ι → ℝ → E)
    (hF : ∀ i, (M i).SecondLaw (m i) fun t => ∑ j, f i j t + Fext i t)
    (h3 : ∀ i j t, f i j t = -f j i t) (t : ℝ) :
    ∑ i, m i • (M i).a t = ∑ i, Fext i t := by
  have hi : ∀ i, m i • (M i).a t = ∑ j, f i j t + Fext i t := fun i => (hF i t).symm
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib,
    sum_sum_eq_zero_of_antisymm _ fun i j => h3 i j t, zero_add]

/-- **Derivation (conservation of momentum).** For a system of particles whose internal forces
obey the third law, $\mathrm{d}\mathbf{P}/\mathrm{d}t = \mathbf{F}_\text{ext}$, where
$\mathbf{P}$ is the total momentum and $\mathbf{F}_\text{ext}$ is the sum of the external forces.
The total momentum of an isolated system, with no external force, is constant. -/
@[book "der:momentum-conservation"]
theorem momentum_conservation (M : ι → Motion E) (m : ι → ℝ) (f : ι → ι → ℝ → E)
    (Fext : ι → ℝ → E) (hF : ∀ i, (M i).SecondLaw (m i) fun t => ∑ j, f i j t + Fext i t)
    (h3 : ∀ i j t, f i j t = -f j i t) :
    (∀ t, HasDerivAt (totalMomentum M m) (∑ i, Fext i t) t) ∧
      ((∀ i t, Fext i t = 0) → ∀ t, totalMomentum M m t = totalMomentum M m 0) := by
  have hP : ∀ t, HasDerivAt (totalMomentum M m) (∑ i, Fext i t) t := fun t =>
    (HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => ((M i).hasDerivAt_v t).const_smul (m i)).congr_deriv
        (sum_smul_a_eq M m f Fext hF h3 t)
  refine ⟨hP, fun h0 t => ?_⟩
  refine is_const_of_deriv_eq_zero (fun s => (hP s).differentiableAt) (fun s => ?_) t 0
  rw [(hP s).deriv]
  simp [h0]

/-- **Definition (centre of mass).** A system of particles has the masses $m_i$ at the positions
$\mathbf{r}_i$, and its total mass is $M = \sum_i m_i$. Its centre of mass is the point
$\mathbf{R} = \frac{1}{M} \sum_i m_i \mathbf{r}_i$. -/
@[book "def:centre-of-mass"]
noncomputable def centreOfMass (m : ι → ℝ) (r : ι → E) : E :=
  (∑ i, m i)⁻¹ • ∑ i, m i • r i

/-- **Derivation (motion of the centre of mass).** For a system of particles of total mass
$M = \sum_i m_i > 0$ whose internal forces obey the third law, the centre of mass moves as a
body of mass $M$ under the sum of the external forces: there is a motion with the position
$\mathbf{R}(t)$ that obeys the second law $M\ddot{\mathbf{R}} = \mathbf{F}_\text{ext}$. If the
system is isolated, the centre of mass moves at a constant velocity. -/
@[book "der:cm-motion"]
theorem cm_motion (M : ι → Motion E) (m : ι → ℝ) (f : ι → ι → ℝ → E) (Fext : ι → ℝ → E)
    (hm : 0 < ∑ i, m i) (hF : ∀ i, (M i).SecondLaw (m i) fun t => ∑ j, f i j t + Fext i t)
    (h3 : ∀ i j t, f i j t = -f j i t) :
    ∃ R : Motion E, (∀ t, R.r t = centreOfMass m fun i => (M i).r t) ∧
      R.SecondLaw (∑ i, m i) (fun t => ∑ i, Fext i t) ∧
      ((∀ i t, Fext i t = 0) → ∀ t, R.v t = R.v 0) := by
  let R : Motion E :=
    { r := fun t => centreOfMass m fun i => (M i).r t
      v := fun t => (∑ i, m i)⁻¹ • ∑ i, m i • (M i).v t
      a := fun t => (∑ i, m i)⁻¹ • ∑ i, m i • (M i).a t
      hasDerivAt_r := fun t =>
        (HasDerivAt.fun_sum (u := Finset.univ)
          fun i _ => ((M i).hasDerivAt_r t).const_smul (m i)).const_smul (∑ i, m i)⁻¹
      hasDerivAt_v := fun t =>
        (HasDerivAt.fun_sum (u := Finset.univ)
          fun i _ => ((M i).hasDerivAt_v t).const_smul (m i)).const_smul (∑ i, m i)⁻¹ }
  have hR : R.SecondLaw (∑ i, m i) (fun t => ∑ i, Fext i t) := fun t => by
    change ∑ i, Fext i t = (∑ i, m i) • (∑ i, m i)⁻¹ • ∑ i, m i • (M i).a t
    rw [smul_inv_smul₀ hm.ne', sum_smul_a_eq M m f Fext hF h3 t]
  exact ⟨R, fun t => rfl, hR, fun h0 => R.first_law hm hR fun t => by simp [h0]⟩

end System

end Physics3.M1
