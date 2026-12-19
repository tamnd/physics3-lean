/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Physics3.Core.Book

/-!
# M1 Chapter 11: Gravitation

This module states and proves the Lean boxes of Chapter 11 of the volume M1.

* The shell theorem, in the form of the integral over the rings of the shell. A thin uniform shell
  of mass `M` and radius `R` pulls a particle at the distance `r` from its centre with the field
  `g(r) = G M / (4 R r²) ∫ (1 + (r² - R²) / s²) ds`, where `s` is the distance from the particle to
  a ring and runs from `|r - R|` to `r + R`. The integral gives `G M / r²` toward the centre for
  `r > R` and `0` for `r < R`.
* The potential energy `U(r) = -G M m / r` of two masses: its change is the negative of the work of
  the inverse-square force, it goes to zero far away, and `-dU/dr = -G M m / r²` for `r > 0`.

The sum over the rings, which turns the integral over the angle into the integral over `s`, is the
derivation of the text; this module starts from the integral over `s`. Physlib has no shell
theorem and no gravitational potential, so the proofs here use Mathlib only.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.M1

/-- The integral over `s` of `1 + c / s²` from `a` to `b`, for `0 < a ≤ b`: an antiderivative is
`s - c / s`. -/
theorem integral_one_add_div_sq {a b : ℝ} (c : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, (1 + c / s ^ 2) = (b - c / b) - (a - c / a) := by
  have hpos : ∀ s ∈ Set.uIcc a b, 0 < s := fun s hs => by
    rw [Set.uIcc_of_le hab] at hs
    exact ha.trans_le hs.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s - c / s)
    (fun s hs => ?_) ?_
  · have hs0 := (hpos s hs).ne'
    have h := (hasDerivAt_id s).sub ((hasDerivAt_inv hs0).const_mul c)
    convert h using 1
    · ext x
      simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  · refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hs0 := (hpos s hs).ne'
    fun_prop (disch := exact pow_ne_zero 2 hs0)

/-- The field of a thin uniform shell of mass `M` and radius `R` at the distance `r` from its
centre, as the integral over the rings with the distance `s` from the particle to a ring. A positive
value points toward the centre. -/
noncomputable def shellField (G M R r : ℝ) : ℝ :=
  G * M / (4 * R * r ^ 2) * ∫ s in |r - R|..(r + R), (1 + (r ^ 2 - R ^ 2) / s ^ 2)

/-- **Derivation (the shell theorem).** A thin uniform shell of mass $M$ and radius $R$ pulls a
particle at the distance $r$ from its centre with the field
$g = \frac{GM}{4Rr^2} \int_{|r-R|}^{r+R} \left(1 + \frac{r^2 - R^2}{s^2}\right) \mathrm{d}s$,
the sum over the rings of the shell with the distance $s$ from the particle to a ring. For
$r > R$ the field is $GM/r^2$ toward the centre, as if all the mass were at the centre. For
$r < R$ the field is zero. -/
@[book "der:shell-theorem"]
theorem shell_theorem (G M : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R < r → shellField G M R r = G * M / r ^ 2) ∧ (r < R → shellField G M R r = 0) := by
  constructor
  · intro hRr
    have ha : 0 < r - R := sub_pos.mpr hRr
    rw [shellField, abs_of_pos ha, integral_one_add_div_sq _ ha (by linarith)]
    have h1 : (r ^ 2 - R ^ 2) / (r + R) = r - R := by
      field_simp
      ring
    have h2 : (r ^ 2 - R ^ 2) / (r - R) = r + R := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
    ring
  · intro hrR
    have ha : 0 < R - r := sub_pos.mpr hrR
    rw [shellField, abs_of_neg (sub_neg.mpr hrR), neg_sub,
      integral_one_add_div_sq _ ha (by linarith)]
    have h1 : (r ^ 2 - R ^ 2) / (r + R) = r - R := by
      field_simp
      ring
    have h2 : (r ^ 2 - R ^ 2) / (R - r) = -(r + R) := by
      field_simp
      ring
    rw [h1, h2]
    ring

/-- The gravitational potential energy `U(r) = -G M m / r` of two masses at the distance `r`. -/
noncomputable def gravitationalPotentialEnergy (G M m r : ℝ) : ℝ :=
  -(G * M * m / r)

/-- The potential energy `U(r) = -G M m / r` has the derivative `G M m / r²` at each `r > 0`. -/
theorem hasDerivAt_gravitationalPotentialEnergy (G M m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (gravitationalPotentialEnergy G M m) (G * M * m / r ^ 2) r := by
  have h0 := ((hasDerivAt_inv hr.ne').const_mul (G * M * m)).neg
  convert h0 using 1
  · ext x
    simp [gravitationalPotentialEnergy, div_eq_mul_inv]
  · field_simp

/-- **Derivation (the potential energy of gravity).** A mass `M` pulls a mass `m` at the distance
`s` with the radial force `F(s) = -G M m / s²`. The potential energy `U(r) = -G M m / r` has the
change `U(r_B) - U(r_A) = -∫ F ds`, the negative of the work of the force from `r_A` to `r_B`, and
`U(r) → 0` as `r → ∞`. Check: for `r > 0`, the radial force is
$F(r) = -\mathrm{d}U/\mathrm{d}r = -GMm/r^2$, an attraction. -/
@[book "der:gravitational-potential-energy"]
theorem gravitational_potential_energy (G M m : ℝ) {rA rB r : ℝ} (hA : 0 < rA) (hB : 0 < rB)
    (hr : 0 < r) :
    gravitationalPotentialEnergy G M m rB - gravitationalPotentialEnergy G M m rA =
        -∫ s in rA..rB, -(G * M * m / s ^ 2) ∧
      Filter.Tendsto (gravitationalPotentialEnergy G M m) Filter.atTop (nhds 0) ∧
      HasDerivAt (gravitationalPotentialEnergy G M m) (G * M * m / r ^ 2) r ∧
      -deriv (gravitationalPotentialEnergy G M m) r = -(G * M * m / r ^ 2) := by
  have hpos : ∀ s ∈ Set.uIcc rA rB, 0 < s := fun s hs => by
    rcases Set.mem_uIcc.1 hs with h | h
    · exact hA.trans_le h.1
    · exact hB.trans_le h.1
  have h := hasDerivAt_gravitationalPotentialEnergy G M m hr
  refine ⟨?_, ?_, h, by rw [h.deriv]⟩
  · rw [intervalIntegral.integral_neg, neg_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := gravitationalPotentialEnergy G M m)
        (fun s hs => hasDerivAt_gravitationalPotentialEnergy G M m (hpos s hs))]
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (continuousOn_pow 2) fun s hs => pow_ne_zero 2 (hpos s hs).ne'
  · have h1 := (tendsto_const_nhds (x := G * M * m)).div_atTop Filter.tendsto_id
    simpa [gravitationalPotentialEnergy] using h1.neg

end Physics3.M1
