/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Physics3.M1.Ch05Momentum

/-!
# M1 Chapter 9: Angular momentum

This module states and proves the Lean boxes of Chapter 9 of the volume M1.

* The angular momentum `L = r × m v` of a particle about the origin, and the torque law
  `dL/dt = r × m a`, which is `r × F` under the second law.
* A system of particles whose internal forces obey the third law and act along the line between
  the two particles: the derivative of the total angular momentum is the sum of the torques of the
  external forces, and an isolated system keeps its total angular momentum.

The particles move in `ℝ³`, as the type `Fin 3 → ℝ` of Mathlib, with the cross product
`crossProduct` (notation `⨯₃`). The origin is at rest in an inertial frame of reference. The
internal force `f i j t` is the force of particle `j` on particle `i`, as in Chapter 5.

Physlib has the angular momentum `L = I ω` of a rigid body, but no torque law for point particles,
so the proofs here use Mathlib only.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open Matrix

/-- The cross product of `ℝ³` as a continuous bilinear map. -/
noncomputable def crossCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      crossProduct)

@[simp]
theorem crossCLM_apply (u v : Fin 3 → ℝ) : crossCLM u v = u ⨯₃ v := rfl

/-- The derivative of a cross product: `(u × v)' = u × v' + u' × v`. -/
theorem hasDerivAt_cross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => u s ⨯₃ v s) (u t ⨯₃ v' + u' ⨯₃ v t) t :=
  crossCLM.hasDerivAt_of_bilinear (fun _ => hu) fun _ => hv

/-- The angular momentum `L = r × m v` about the origin of a particle of mass `m` at the position
`r` with the velocity `v`. -/
noncomputable def angularMomentum (m : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r ⨯₃ momentum m v

/-- The derivative of the angular momentum of a particle is `r × m a`. The term `v × m v` is
zero. -/
theorem angularMomentum_hasDerivAt (M : Motion (Fin 3 → ℝ)) (m t : ℝ) :
    HasDerivAt (fun s => angularMomentum m (M.r s) (M.v s)) (M.r t ⨯₃ (m • M.a t)) t := by
  have h := hasDerivAt_cross (M.hasDerivAt_r t) ((M.hasDerivAt_v t).const_smul m)
  simp only [map_smul] at h
  simpa [angularMomentum, momentum, map_smul] using h

/-- **Derivation (torque and angular momentum).** For a particle of mass $m$ on a twice
differentiable path $\mathbf{r}(t)$ in $\mathbb{R}^3$, with the origin at rest in an inertial
frame, the angular momentum $\mathbf{L} = \mathbf{r} \times m\dot{\mathbf{r}}$ obeys
$\mathrm{d}\mathbf{L}/\mathrm{d}t = \mathbf{r} \times m\ddot{\mathbf{r}}$. When
$m\ddot{\mathbf{r}} = \mathbf{F}$, this is the torque $\mathbf{r} \times \mathbf{F}$. -/
@[book "der:torque-angular-momentum"]
theorem torque_angular_momentum (M : Motion (Fin 3 → ℝ)) (m : ℝ) (F : ℝ → Fin 3 → ℝ) :
    (∀ t, HasDerivAt (fun s => angularMomentum m (M.r s) (M.v s)) (M.r t ⨯₃ (m • M.a t)) t) ∧
      (M.SecondLaw m F →
        ∀ t, HasDerivAt (fun s => angularMomentum m (M.r s) (M.v s)) (M.r t ⨯₃ F t) t) := by
  refine ⟨angularMomentum_hasDerivAt M m, fun hF t => ?_⟩
  rw [hF t]
  exact angularMomentum_hasDerivAt M m t

section System

variable {ι : Type*} [Fintype ι]

/-- The total angular momentum `∑ rᵢ × mᵢ vᵢ` about the origin of a system of particles at the
time `t`. -/
noncomputable def totalAngularMomentum (M : ι → Motion (Fin 3 → ℝ)) (m : ι → ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  ∑ i, angularMomentum (m i) ((M i).r t) ((M i).v t)

/-- Internal forces that obey the third law and act along the line between the two particles have
torques that add to zero. -/
theorem sum_sum_cross_eq_zero (r : ι → Fin 3 → ℝ) (f : ι → ι → Fin 3 → ℝ)
    (h3 : ∀ i j, f i j = -f j i) (hc : ∀ i j, (r i - r j) ⨯₃ f i j = 0) :
    ∑ i, ∑ j, r i ⨯₃ f i j = 0 := by
  refine sum_sum_eq_zero_of_antisymm _ fun i j => ?_
  have h := hc i j
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  rw [h, h3 j i, map_neg, neg_neg]

/-- **Derivation (conservation of angular momentum of a system).** Take $N$ particles with
$m_i\ddot{\mathbf{r}}_i = \mathbf{F}_i^\text{ext} + \sum_{j \ne i} \mathbf{F}_{ij}$, where the
internal forces obey $\mathbf{F}_{ji} = -\mathbf{F}_{ij}$ and act along the line between the
particles, $(\mathbf{r}_i - \mathbf{r}_j) \times \mathbf{F}_{ij} = \mathbf{0}$. Then the total
angular momentum obeys
$\mathrm{d}\mathbf{L}/\mathrm{d}t = \sum_i \mathbf{r}_i \times \mathbf{F}_i^\text{ext}$, and
$\mathbf{L}$ is constant when every $\mathbf{F}_i^\text{ext}$ is zero. -/
@[book "der:angular-momentum-conservation-system"]
theorem angular_momentum_conservation_system (M : ι → Motion (Fin 3 → ℝ)) (m : ι → ℝ)
    (f : ι → ι → ℝ → Fin 3 → ℝ) (Fext : ι → ℝ → Fin 3 → ℝ)
    (hF : ∀ i, (M i).SecondLaw (m i) fun t => ∑ j, f i j t + Fext i t)
    (h3 : ∀ i j t, f i j t = -f j i t)
    (hc : ∀ i j t, ((M i).r t - (M j).r t) ⨯₃ f i j t = 0) :
    (∀ t, HasDerivAt (totalAngularMomentum M m) (∑ i, (M i).r t ⨯₃ Fext i t) t) ∧
      ((∀ i t, Fext i t = 0) →
        ∀ t, totalAngularMomentum M m t = totalAngularMomentum M m 0) := by
  have hL : ∀ t, HasDerivAt (totalAngularMomentum M m) (∑ i, (M i).r t ⨯₃ Fext i t) t := by
    intro t
    have hs := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => angularMomentum_hasDerivAt (M i) (m i) t
    refine hs.congr_deriv ?_
    have hi : ∀ i, (M i).r t ⨯₃ (m i • (M i).a t) =
        ∑ j, (M i).r t ⨯₃ f i j t + (M i).r t ⨯₃ Fext i t := fun i => by
      rw [← hF i t, map_add, map_sum]
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib,
      sum_sum_cross_eq_zero (fun i => (M i).r t) (fun i j => f i j t)
        (fun i j => h3 i j t) (fun i j => hc i j t), zero_add]
  refine ⟨hL, fun h0 t => ?_⟩
  refine is_const_of_deriv_eq_zero (fun s => (hL s).differentiableAt) (fun s => ?_) t 0
  rw [(hL s).deriv]
  simp [h0]

end System

end Physics3.M1
