/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Physics3.Core

/-!
# E1 Chapter 3: Gauss's law

This module states and proves the Lean boxes of Chapter 3 of the volume E1.

* The field `q / (4π ε₀ r²)` of a point charge, times the area `4π r²` of a sphere, is `q / ε₀`.
* With the flux `E (4π r²)` through a sphere round a charged shell, Gauss's law gives
  `E = Q / (4π ε₀ r²)` outside and `E = 0` inside.
* With the flux `E (2π r L)` through a cylinder round a line, `E = λ / (2π ε₀ r)`.
* With the flux `2 E A` through a pillbox across a plane, `E = σ / (2 ε₀)`.
* With the flux `E A` through a pillbox at the surface of a conductor, `E = σ / ε₀`.

The fluxes through the symmetric surfaces are inputs here: Lean checks the step from Gauss's law
to the field.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real

/-- **Derivation (the flux of a point charge through a sphere).** Let `ε₀ ≠ 0` and `r ≠ 0`. The
field `q / (4π ε₀ r²)` times the area `4π r²` of the sphere is `q / ε₀`. -/
@[book "der:gau-sphere-flux"]
theorem gau_sphere_flux {q ε₀ r : ℝ} (hε : ε₀ ≠ 0) (hr : r ≠ 0) :
    q / (4 * π * ε₀ * r ^ 2) * (4 * π * r ^ 2) = q / ε₀ := by
  field_simp

/-- **Derivation (the field of a charged shell).** Let `ε₀ ≠ 0` and `r ≠ 0`. If the flux
`E (4π r²)` through the sphere of radius `r` is `Q / ε₀`, then `E = Q / (4π ε₀ r²)`. If it is `0`,
then `E = 0`. -/
@[book "der:gau-shell"]
theorem gau_shell {Q ε₀ r E : ℝ} (hε : ε₀ ≠ 0) (hr : r ≠ 0) :
    (E * (4 * π * r ^ 2) = Q / ε₀ → E = Q / (4 * π * ε₀ * r ^ 2)) ∧
      (E * (4 * π * r ^ 2) = 0 → E = 0) := by
  refine ⟨fun h => ?_, fun h => (mul_eq_zero.1 h).resolve_right (by positivity)⟩
  rw [eq_div_iff hε] at h
  rw [eq_div_iff (by positivity)]
  linear_combination h

/-- **Derivation (the field of a long line of charge).** Let `ε₀ ≠ 0`, `r ≠ 0` and `L ≠ 0`. If
the flux `E (2π r L)` through the side of the cylinder is `λ L / ε₀`, then `E = λ / (2π ε₀ r)`. -/
@[book "der:gau-line"]
theorem gau_line {lam ε₀ r L E : ℝ} (hε : ε₀ ≠ 0) (hr : r ≠ 0) (hL : L ≠ 0)
    (h : E * (2 * π * r * L) = lam * L / ε₀) : E = lam / (2 * π * ε₀ * r) := by
  rw [eq_div_iff hε] at h
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ hL
  linear_combination h

/-- **Derivation (the field of a large plane of charge).** Let `ε₀ ≠ 0` and `A ≠ 0`. If the flux
`2 E A` through the two faces of the pillbox is `σ A / ε₀`, then `E = σ / (2 ε₀)`. -/
@[book "der:gau-plane"]
theorem gau_plane {σ ε₀ A E : ℝ} (hε : ε₀ ≠ 0) (hA : A ≠ 0)
    (h : 2 * E * A = σ * A / ε₀) : E = σ / (2 * ε₀) := by
  rw [eq_div_iff hε] at h
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ hA
  linear_combination h

/-- **Derivation (the field at the surface of a conductor).** Let `ε₀ ≠ 0` and `A ≠ 0`. If the
flux `E A` through the outer face of the pillbox is `σ A / ε₀`, then `E = σ / ε₀`. -/
@[book "der:gau-conductor-surface"]
theorem gau_conductor_surface {σ ε₀ A E : ℝ} (hε : ε₀ ≠ 0) (hA : A ≠ 0)
    (h : E * A = σ * A / ε₀) : E = σ / ε₀ := by
  rw [eq_div_iff hε] at h
  rw [eq_div_iff hε]
  apply mul_right_cancel₀ hA
  linear_combination h

end Physics3.E1
