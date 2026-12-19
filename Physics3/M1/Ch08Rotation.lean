/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Physlib.ClassicalMechanics.RigidBody.Basic
import Physics3.M1.Ch05Momentum

/-!
# M1 Chapter 8: Rotation of a rigid body

This module states and proves the Lean boxes of Chapter 8 of the volume M1.

* The moment of inertia `I = 2/5 M R²` of a uniform solid ball about an axis through its centre,
  from the integral over the ball in three dimensions.
* The parallel-axis theorem `I = I_cm + M d²` for a finite set of point masses, and the same
  theorem for the inertia tensor of a rigid body of Physlib about an axis.
* The acceleration `a = g sin θ / (1 + I_cm / (M R²))` of a body that rolls without slipping down
  a slope, from the energy `M g h = ½ M v² + ½ I_cm (v / R)²`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open MeasureTheory Metric Set

/-! ### The moment of inertia of a uniform solid ball -/

section Ball

/-- The space of the ball: `ℝ³` with the Euclidean norm and its volume. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The integral of `r²` over a ball of radius `R` is `3/5 R²` times the volume of the ball. -/
theorem integral_norm_sq_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in closedBall (0 : R3) R, ‖x‖ ^ 2 =
      3 / 5 * R ^ 2 * volume.real (closedBall (0 : R3) R) := by
  have hind : ∀ x : R3, (closedBall (0 : R3) R).indicator (fun x => ‖x‖ ^ 2) x =
      (Iic R).indicator (fun y : ℝ => y ^ 2) ‖x‖ := fun x => by
    by_cases hx : ‖x‖ ≤ R
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx), indicator_of_mem (mem_Iic.mpr hx)]
    · rw [indicator_of_notMem (fun h => hx (mem_closedBall_zero_iff.mp h)),
        indicator_of_notMem (fun h => hx (mem_Iic.mp h))]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iic R).indicator (fun y : ℝ => y ^ 2) y =
      R ^ 5 / 5 := by
    have h1 : ∀ y : ℝ, y ^ (3 - 1) • (Iic R).indicator (fun y : ℝ => y ^ 2) y =
        (Iic R).indicator (fun y : ℝ => y ^ 4) y := fun y => by
      by_cases hy : y ≤ R
      · rw [indicator_of_mem (mem_Iic.mpr hy), indicator_of_mem (mem_Iic.mpr hy), smul_eq_mul]
        ring
      · rw [indicator_of_notMem (fun h => hy (mem_Iic.mp h)),
          indicator_of_notMem (fun h => hy (mem_Iic.mp h)), smul_zero]
    simp only [h1]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hR, integral_pow]
    ring
  rw [← integral_indicator measurableSet_closedBall]
  simp only [hind]
  rw [integral_fun_norm_addHaar volume ((Iic R).indicator fun y : ℝ => y ^ 2),
    finrank_euclideanSpace_fin, hrad, Measure.addHaar_real_closedBall volume 0 hR,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The integral of `x₍ᵢ₎²` over a ball about the origin is the same for each axis `i`. A
permutation of the axes keeps the volume and the ball. -/
theorem integral_coord_sq_closedBall (R : ℝ) (i j : Fin 3) :
    ∫ x in closedBall (0 : R3) R, x i ^ 2 = ∫ x in closedBall (0 : R3) R, x j ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap i j)
  have hb : ∀ x : R3, b.measurableEquiv x i = x j := fun x => by
    change ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap i j)).repr x i = x j
    rw [OrthonormalBasis.repr_reindex, Equiv.symm_swap, Equiv.swap_apply_left,
      EuclideanSpace.basisFun_repr]
  have hn : ∀ x : R3, ‖b.measurableEquiv x‖ = ‖x‖ := fun x => b.repr.norm_map x
  have h := b.measurePreserving_measurableEquiv.integral_comp'
    ((closedBall (0 : R3) R).indicator fun x => x i ^ 2)
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← h]
  congr 1
  funext x
  by_cases hx : x ∈ closedBall (0 : R3) R
  · have hx' : b.measurableEquiv x ∈ closedBall (0 : R3) R := by
      rw [mem_closedBall_zero_iff, hn]
      exact mem_closedBall_zero_iff.mp hx
    rw [indicator_of_mem hx', indicator_of_mem hx, hb]
  · have hx' : b.measurableEquiv x ∉ closedBall (0 : R3) R := by
      rw [mem_closedBall_zero_iff, hn]
      exact fun h => hx (mem_closedBall_zero_iff.mpr h)
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

/-- **Derivation (moment of inertia of a solid ball).** A uniform solid ball of mass $M$ and
radius $R$ has the density $M / V$, where $V$ is its volume. Its moment of inertia about the axis
$z$ through its centre is
$I = \frac{M}{V} \int_{\text{ball}} (x^2 + y^2)\,\mathrm{d}V = \tfrac25 M R^2$. The three
integrals of $x^2$, $y^2$ and $z^2$ are equal, and their sum is the integral of $r^2$, which is
$\tfrac35 R^2 V$. -/
@[book "der:ball-inertia"]
theorem ball_inertia (M : ℝ) {R : ℝ} (hR : 0 < R) :
    M / volume.real (closedBall (0 : R3) R) *
      ∫ x in closedBall (0 : R3) R, (x 0 ^ 2 + x 1 ^ 2) = 2 / 5 * M * R ^ 2 := by
  have hV : 0 < volume.real (closedBall (0 : R3) R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 hR).ne' measure_closedBall_lt_top.ne
  have hint : ∀ i : Fin 3, IntegrableOn (fun x : R3 => x i ^ 2) (closedBall (0 : R3) R) :=
    fun i => (by fun_prop : Continuous fun x : R3 => x i ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hsq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h3 := integral_norm_sq_closedBall hR.le
  simp only [hsq] at h3
  have h01 : IntegrableOn (fun x : R3 => x 0 ^ 2 + x 1 ^ 2) (closedBall (0 : R3) R) :=
    (hint 0).add (hint 1)
  rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1),
    integral_coord_sq_closedBall R 1 0, integral_coord_sq_closedBall R 2 0] at h3
  rw [integral_add (hint 0) (hint 1), integral_coord_sq_closedBall R 1 0,
    show ∫ x in closedBall (0 : R3) R, x 0 ^ 2 = R ^ 2 * volume.real (closedBall (0 : R3) R) / 5
      by linarith, div_mul_eq_mul_div, div_eq_iff hV.ne']
  ring

end Ball

/-! ### The parallel-axis theorem -/

section ParallelAxis

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Definition (moment of inertia of point masses about an axis).** The masses $m_i$ sit at
$\mathbf{r}_i$. The map $P$ takes a displacement to its part across the axis, so that
$\lVert P(\mathbf{r}_i - \mathbf{a})\rVert$ is the distance of mass $i$ from the axis through the
point $\mathbf{a}$, and $I = \sum_i m_i \lVert P(\mathbf{r}_i - \mathbf{a})\rVert^2$. -/
noncomputable def momentOfInertia (m : ι → ℝ) (r : ι → E) (P : E →L[ℝ] F) (a : E) : ℝ :=
  ∑ i, m i * ‖P (r i - a)‖ ^ 2

/-- **Derivation (parallel-axis theorem).** For point masses of total mass $M \ne 0$, the moment
of inertia about an axis is the moment about the parallel axis through the centre of mass
$\mathbf{R}$, plus $M d^2$, where $d = \lVert P(\mathbf{R} - \mathbf{a})\rVert$ is the distance
between the two axes. The cross term is zero because $\sum_i m_i (\mathbf{r}_i - \mathbf{R}) = 0$.
-/
@[book "der:parallel-axis"]
theorem parallel_axis (m : ι → ℝ) (r : ι → E) (P : E →L[ℝ] F) (a : E) (hm : ∑ i, m i ≠ 0) :
    momentOfInertia m r P a = momentOfInertia m r P (centreOfMass m r) +
      (∑ i, m i) * ‖P (centreOfMass m r - a)‖ ^ 2 := by
  have hc : ∑ i, m i • (r i - centreOfMass m r) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => smul_sub (m i) (r i) _, Finset.sum_sub_distrib,
      ← Finset.sum_smul, centreOfMass, smul_inv_smul₀ hm, sub_self]
  have hP : ∑ i, m i * inner ℝ (P (r i - centreOfMass m r)) (P (centreOfMass m r - a)) = 0 := by
    have h : ∑ i, m i * inner ℝ (P (r i - centreOfMass m r)) (P (centreOfMass m r - a)) =
        inner ℝ (P (∑ i, m i • (r i - centreOfMass m r))) (P (centreOfMass m r - a)) := by
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
    rw [h, hc, map_zero, inner_zero_left]
  have key : ∀ i, m i * ‖P (r i - a)‖ ^ 2 = m i * ‖P (r i - centreOfMass m r)‖ ^ 2 +
      2 * (m i * inner ℝ (P (r i - centreOfMass m r)) (P (centreOfMass m r - a))) +
      m i * ‖P (centreOfMass m r - a)‖ ^ 2 := fun i => by
    rw [show r i - a = (r i - centreOfMass m r) + (centreOfMass m r - a) by abel, map_add,
      norm_add_sq_real]
    ring
  unfold momentOfInertia
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP, ← Finset.sum_mul]
  ring

open Matrix in
/-- The parallel-axis theorem for a rigid body of Physlib. The theorem
`RigidBody.inertiaTensorAbout_eq_centerOfMass_add_pointMass` of Physlib gives the inertia
tensor about a point `p`. For an axis through `p` with the unit direction `u`, the moment of
inertia `uᵀ I u` about it is the moment about the parallel axis through the centre of mass `c`,
plus `M (|c - p|² - ((c - p) · u)²)`, which is `M d²` with `d` the distance between the axes. -/
theorem physlib_parallel_axis {d : ℕ} (B : RigidBody d) (h : B.mass ≠ 0) (p : Space d)
    (u : Fin d → ℝ) :
    u ⬝ᵥ (B.inertiaTensorAbout p *ᵥ u) = u ⬝ᵥ (B.inertiaTensorAbout B.centerOfMass *ᵥ u) +
      B.mass * (inner ℝ (B.centerOfMass - p) (B.centerOfMass - p) * (u ⬝ᵥ u) -
        (⇑(B.centerOfMass - p) ⬝ᵥ u) ^ 2) := by
  have hD : u ⬝ᵥ ⇑(B.centerOfMass - p) = ⇑(B.centerOfMass - p) ⬝ᵥ u := dotProduct_comm _ _
  rw [B.inertiaTensorAbout_eq_centerOfMass_add_pointMass h p, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

end ParallelAxis

/-! ### The acceleration of a rolling body on a slope -/

section Rolling

/-- **Derivation (the acceleration of a rolling body on a slope).** A body of mass `M > 0`, radius
`R ≠ 0` and moment of inertia `I ≥ 0` about its centre rolls without slipping down a slope at the
angle `θ`. Its centre has the motion `B` along the slope: the distance `s = B.r` from the start, the
speed `v = B.v` and the acceleration `a = B.a`. The body starts from rest, so the centre falls the
height `h = s sin θ`, and the energy gives `M g h = ½ M v² + ½ I (v / R)²` at each time. At a time
when `v ≠ 0`, the acceleration of the centre is `a = g sin θ / (1 + I / (M R²))`. -/
@[book "der:rolling-acceleration"]
theorem rolling_acceleration (B : Motion ℝ) {M R I g θ : ℝ} (hM : 0 < M) (hR : R ≠ 0)
    (hI : 0 ≤ I)
    (hE : ∀ t, M * g * (B.r t * Real.sin θ) =
      1 / 2 * M * B.v t ^ 2 + 1 / 2 * I * (B.v t / R) ^ 2)
    {t : ℝ} (hv : B.v t ≠ 0) :
    B.a t = g * Real.sin θ / (1 + I / (M * R ^ 2)) := by
  have hL : HasDerivAt (fun s => M * g * (B.r s * Real.sin θ)) (M * g * (B.v t * Real.sin θ)) t :=
    ((B.hasDerivAt_r t).mul_const _).const_mul _
  have hfun : (fun s => M * g * (B.r s * Real.sin θ)) =
      fun s => 1 / 2 * M * B.v s ^ 2 + 1 / 2 * I * (B.v s / R) ^ 2 := funext hE
  rw [hfun] at hL
  have h := B.hasDerivAt_v t
  have hK := ((h.pow 2).const_mul (1 / 2 * M)).add (((h.div_const R).pow 2).const_mul (1 / 2 * I))
  have heq : M * g * (B.v t * Real.sin θ) =
      M * B.v t * B.a t + I * B.v t * B.a t / R ^ 2 := by
    rw [hL.unique hK]
    push_cast
    field_simp
  have hk : 0 < 1 + I / (M * R ^ 2) := by positivity
  rw [eq_div_iff hk.ne']
  calc B.a t * (1 + I / (M * R ^ 2))
      = (M * B.v t * B.a t + I * B.v t * B.a t / R ^ 2) / (M * B.v t) := by
        field_simp
    _ = g * Real.sin θ := by
        rw [← heq]
        field_simp

end Rolling

end Physics3.M1
