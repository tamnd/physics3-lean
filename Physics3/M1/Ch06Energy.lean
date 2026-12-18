/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.M1.Ch03Newton

/-!
# M1 Chapter 6: Work and energy

This module states and proves the Lean boxes of Chapter 6 of the volume M1.

* The kinetic energy `K = m v² / 2`, and the work `∫ F · v dt` of a force along the path of a
  motion from the time `t_A` to the time `t_B`.
* The work-energy theorem. Under the second law the rate of the net work is the rate of change
  of `K`, and the net work from `t_A` to `t_B` is `K_B - K_A`.
* The potential energy of a force on a line, with the reference at `0`: `U = m g y` for gravity
  near the ground and `U = k x² / 2` for a spring.
* The energy balance `ΔK + ΔU = W_nc` for a conservative force `F_c = -∇U` and a non-conservative
  force `F_nc`, and the conservation of the mechanical energy `K + U` when only the conservative
  force does work.
* The kinetic energy of a motion on a line is the kinetic energy of Physlib's free particle.

The bodies move in a real inner product space `E` and obey the second law of `Motion.SecondLaw`
(Chapter 3). The work along the path is the line integral `∫ F · dr` with `dr = v dt`.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition (kinetic energy).** A body of mass $m$ that moves with the velocity
$\mathbf{v}$, at the speed $v = |\mathbf{v}|$, has the kinetic energy $K = \tfrac12 m v^2$. -/
@[book "def:kinetic-energy"]
noncomputable def kineticEnergy (m : ℝ) (v : E) : ℝ :=
  m * ‖v‖ ^ 2 / 2

/-- The work `∫ F · v dt` of the force `F` on a body with the velocity `v`, from the time `tA` to
the time `tB`. It is the line integral `∫ F · dr` along the path, with `dr = v dt`. -/
noncomputable def work (F v : ℝ → E) (tA tB : ℝ) : ℝ :=
  ∫ t in tA..tB, inner ℝ (F t) (v t)

theorem hasDerivAt_kineticEnergy (M : Motion E) (m t : ℝ) :
    HasDerivAt (fun s => kineticEnergy m (M.v s)) (m * inner ℝ (M.v t) (M.a t)) t :=
  (((M.hasDerivAt_v t).norm_sq.const_mul m).div_const 2).congr_deriv (by ring)

/-- **Derivation (from the second law to the work-energy theorem).** A body of mass $m$ moves
under the net force $\mathbf{F}_\text{net} = m\,\mathrm{d}\mathbf{v}/\mathrm{d}t$. The product
rule for the dot product gives
$\mathbf{F}_\text{net}\cdot\mathbf{v} = \frac{\mathrm{d}}{\mathrm{d}t}\left(\tfrac12 m v^2\right)$:
the net work $\mathbf{F}_\text{net}\cdot\mathrm{d}\mathbf{r}$ on each piece of the path, with
$\mathrm{d}\mathbf{r} = \mathbf{v}\,\mathrm{d}t$, is the change $\mathrm{d}K$ on that piece. -/
@[book "der:work-energy"]
theorem work_energy_rate (M : Motion E) {m : ℝ} {F : ℝ → E} (hF : M.SecondLaw m F) (t : ℝ) :
    HasDerivAt (fun s => kineticEnergy m (M.v s)) (inner ℝ (F t) (M.v t)) t := by
  refine (hasDerivAt_kineticEnergy M m t).congr_deriv ?_
  rw [hF t, real_inner_smul_left, real_inner_comm]

/-- **Theorem (work-energy theorem).** The net work on a body between two points A and B of its
path equals the change of its kinetic energy:
$W_\text{net} = \Delta K = \tfrac12 m v_B^2 - \tfrac12 m v_A^2$. The body passes A at the time
$t_A$ and B at the time $t_B$, and the power $\mathbf{F}_\text{net}\cdot\mathbf{v}$ is
integrable from $t_A$ to $t_B$. -/
@[book "thm:work-energy"]
theorem work_energy [CompleteSpace E] (M : Motion E) {m : ℝ} {F : ℝ → E}
    (hF : M.SecondLaw m F) {tA tB : ℝ}
    (hint : IntervalIntegrable (fun t => inner ℝ (F t) (M.v t)) volume tA tB) :
    work F M.v tA tB = kineticEnergy m (M.v tB) - kineticEnergy m (M.v tA) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => work_energy_rate M hF t) hint

/-- The kinetic energy of Physlib's free particle `s` on the trajectory `τ ↦ r τ` of a motion on
a line is the kinetic energy `kineticEnergy s.mass (v τ)` of the motion. -/
theorem physlib_kineticEnergy_eq (M : Motion ℝ) (s : ClassicalMechanics.FreeParticle) (t : Time) :
    s.kineticEnergy (fun τ : Time => M.r τ.val) t = kineticEnergy s.mass (M.v t.val) := by
  rw [ClassicalMechanics.FreeParticle.kineticEnergy, M.physlib_velocity_eq, kineticEnergy,
    Real.norm_eq_abs, sq_abs]
  ring

/-! ### Potential energy -/

/-- The potential energy of a force `F x` on a line, with the reference at `0`: minus the work of
the force from `0` to `x`. -/
noncomputable def potentialEnergy (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in (0 : ℝ)..x, F x'

/-- **Derivation (potential energy of gravity near the ground).** Take $y$ up and the reference at
$y = 0$. The force of gravity on a body of mass $m$ is $-mg$, and its work from $0$ to the height
$y$ is $-mgy$. So $U_g(y) = mgy$. -/
@[book "der:u-gravity"]
theorem potentialEnergy_gravity (m g y : ℝ) :
    potentialEnergy (fun _ => -(m * g)) y = m * g * y := by
  simp only [potentialEnergy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- **Derivation (potential energy of a spring).** A spring obeys $F_x = -kx$, where $x$ is the
stretch from the natural length. With the reference at $x = 0$,
$U_s(x) = -\int_0^x (-kx')\,\mathrm{d}x' = \tfrac12 k x^2$. -/
@[book "der:u-spring"]
theorem potentialEnergy_spring (k x : ℝ) :
    potentialEnergy (fun x' => -(k * x')) x = k * x ^ 2 / 2 := by
  have h : ∫ x' in (0 : ℝ)..x, k * x' = k * ∫ x' in (0 : ℝ)..x, x' :=
    intervalIntegral.integral_const_mul k fun x' => x'
  simp only [potentialEnergy, intervalIntegral.integral_neg, neg_neg, h, integral_id]
  ring

/-! ### Conservation of energy -/

/-- **Definition (mechanical energy).** The mechanical energy of a body is the sum $E = K + U$ of
its kinetic energy and its potential energy. -/
@[book "def:mechanical-energy"]
noncomputable def mechanicalEnergy (m : ℝ) (U : E → ℝ) (r v : E) : ℝ :=
  kineticEnergy m v + U r

/-- The rate of change of the mechanical energy is the power of the non-conservative force. -/
theorem hasDerivAt_mechanicalEnergy [CompleteSpace E] (M : Motion E) {m : ℝ} {Fc : E → E}
    {U : E → ℝ} {Fnc : ℝ → E} (hU : ∀ x, HasGradientAt U (-Fc x) x)
    (hF : M.SecondLaw m fun t => Fc (M.r t) + Fnc t) (t : ℝ) :
    HasDerivAt (fun s => mechanicalEnergy m U (M.r s) (M.v s)) (inner ℝ (Fnc t) (M.v t)) t := by
  have hU' : HasDerivAt (fun s => U (M.r s)) (inner ℝ (-Fc (M.r t)) (M.v t)) t :=
    (hasGradientAt_iff_hasFDerivAt.mp (hU (M.r t))).comp_hasDerivAt t (M.hasDerivAt_r t)
  refine ((work_energy_rate M hF t).add hU').congr_deriv ?_
  simp only [inner_add_left, inner_neg_left]
  ring

/-- **Derivation (the energy balance of a body).** Split the net force on a body into a
conservative force $\mathbf{F}_\text{c} = -\nabla U$ and the rest, the non-conservative force
$\mathbf{F}_\text{nc}$. The work of $\mathbf{F}_\text{c}$ is $-\Delta U$, and the work-energy
theorem gives $\Delta K + \Delta U = W_\text{nc}$, the work of the non-conservative force. -/
@[book "der:energy-balance"]
theorem energy_balance [CompleteSpace E] (M : Motion E) {m : ℝ} {Fc : E → E} {U : E → ℝ}
    {Fnc : ℝ → E} (hU : ∀ x, HasGradientAt U (-Fc x) x)
    (hF : M.SecondLaw m fun t => Fc (M.r t) + Fnc t) {tA tB : ℝ}
    (hint : IntervalIntegrable (fun t => inner ℝ (Fnc t) (M.v t)) volume tA tB) :
    (kineticEnergy m (M.v tB) - kineticEnergy m (M.v tA)) + (U (M.r tB) - U (M.r tA)) =
      work Fnc M.v tA tB := by
  rw [work, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_mechanicalEnergy M hU hF t) hint]
  simp only [mechanicalEnergy]
  ring

/-- **Theorem (conservation of mechanical energy).** When only conservative forces do work on a
body, that is when the power $\mathbf{F}_\text{nc}\cdot\mathbf{v}$ of the other forces is zero,
its mechanical energy is the same at every point of its path: $K_A + U_A = K_B + U_B$. -/
@[book "thm:conservation-of-mechanical-energy"]
theorem mechanicalEnergy_conservation [CompleteSpace E] (M : Motion E) {m : ℝ} {Fc : E → E}
    {U : E → ℝ} {Fnc : ℝ → E} (hU : ∀ x, HasGradientAt U (-Fc x) x)
    (hF : M.SecondLaw m fun t => Fc (M.r t) + Fnc t) (hnc : ∀ t, inner ℝ (Fnc t) (M.v t) = 0)
    (tA tB : ℝ) :
    mechanicalEnergy m U (M.r tA) (M.v tA) = mechanicalEnergy m U (M.r tB) (M.v tB) :=
  is_const_of_deriv_eq_zero (fun s => (hasDerivAt_mechanicalEnergy M hU hF s).differentiableAt)
    (fun s => by rw [(hasDerivAt_mechanicalEnergy M hU hF s).deriv, hnc s]) tA tB

end Physics3.M1
