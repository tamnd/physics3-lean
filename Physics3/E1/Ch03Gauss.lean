/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

* The flux out of a small cube, divided by its volume, tends to
  `∂E_x/∂x + ∂E_y/∂y + ∂E_z/∂z`.
* If the flux and the charge of small surfaces, divided by the volume, tend to `∇·E` and `ρ`,
  Gauss's law gives `∇·E = ρ / ε₀`.
* The flux out of a thin spherical shell, divided by its volume, tends to `(1/r²) d(r² E_r)/dr`.
  The inverse square field has zero divergence away from the origin, also in Cartesian
  coordinates.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

namespace Physics3.E1

open Real Filter Topology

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

/-- **Derivation (the divergence in Cartesian coordinates).** Let `E_x`, `E_y` and `E_z` have
the derivatives `a_x`, `a_y` and `a_z` along their own axes at the point. For a cube of edge `h`
with a corner at the point, the flux through each pair of faces is the change of that part
times the area `h²`. The sum of the three fluxes, divided by the volume `h³`, tends to
`a_x + a_y + a_z` as `h` tends to `0`. -/
@[book "der:gau-div-cartesian"]
theorem gau_div_cartesian {Ex Ey Ez : ℝ → ℝ} {x y z ax ay az : ℝ} (hx : HasDerivAt Ex ax x)
    (hy : HasDerivAt Ey ay y) (hz : HasDerivAt Ez az z) :
    Tendsto (fun h => ((Ex (x + h) - Ex x) * h ^ 2 + (Ey (y + h) - Ey y) * h ^ 2 +
      (Ez (z + h) - Ez z) * h ^ 2) / h ^ 3) (𝓝[≠] 0) (𝓝 (ax + ay + az)) := by
  refine ((hx.tendsto_slope_zero.add hy.tendsto_slope_zero).add hz.tendsto_slope_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [smul_eq_mul]
  field_simp

/-- **Derivation (the differential form of Gauss's law).** Take a family of small closed
surfaces round a point, with the flux `Φ h`, the enclosed charge `q h` and the enclosed volume
`V h`, as the size `h` tends to `0`. Let `Φ h / V h` tend to the divergence `D`, and `q h / V h`
tend to the charge density `ρ`. If Gauss's law `Φ h = q h / ε₀` holds for each surface, then
`D = ρ / ε₀`. -/
@[book "der:gau-differential"]
theorem gau_differential {Φ q V : ℝ → ℝ} {D ρ ε₀ : ℝ}
    (hD : Tendsto (fun h => Φ h / V h) (𝓝[>] 0) (𝓝 D))
    (hρ : Tendsto (fun h => q h / V h) (𝓝[>] 0) (𝓝 ρ)) (hG : ∀ h, Φ h = q h / ε₀) :
    D = ρ / ε₀ := by
  refine tendsto_nhds_unique hD ((hρ.div_const ε₀).congr fun h => ?_)
  rw [hG, div_right_comm]

/-- Let `f t > 0`, and let `f` have the derivative `2 t` at `t`. Then `s / √(f s)³` has the
derivative `(√(f t)² - 3 t²) / √(f t)⁵` at `t`. -/
theorem hasDerivAt_div_sqrt_pow_three {f : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f (2 * t) t)
    (h : 0 < f t) :
    HasDerivAt (fun s => s / √(f s) ^ 3) ((√(f t) ^ 2 - 3 * t ^ 2) / √(f t) ^ 5) t := by
  have hr : √(f t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  convert (hasDerivAt_id' t).div ((hf.sqrt h.ne').pow 3) (pow_ne_zero 3 hr) using 1
  norm_num
  field_simp

/-- **Derivation (the divergence of a radial field).** Let `r ≠ 0`, and let `r² E_r` have the
derivative `a` at `r`. The flux out of the shell between the spheres of radius `r` and `r + h`,
divided by the volume `4π r² h`, tends to `a / r²` as `h` tends to `0`. For the inverse square
field `E_r = c / r²`, `r² E_r` has the derivative `0`, so its divergence is `0` away from the
origin. In Cartesian coordinates, for `r = √(x² + y² + z²) > 0`, the parts `x / r³`, `y / r³` and
`z / r³` have the derivatives `(r² - 3x²) / r⁵`, `(r² - 3y²) / r⁵` and `(r² - 3z²) / r⁵` along
their own axes, and these add to `0`. -/
@[book "der:gau-div-spherical"]
theorem gau_div_spherical {E : ℝ → ℝ} {r a : ℝ} (hr : r ≠ 0)
    (hE : HasDerivAt (fun r => r ^ 2 * E r) a r) :
    Tendsto (fun h => (E (r + h) * (4 * π * (r + h) ^ 2) - E r * (4 * π * r ^ 2)) /
        (4 * π * r ^ 2 * h)) (𝓝[≠] 0) (𝓝 (a / r ^ 2)) ∧
      (∀ c : ℝ, HasDerivAt (fun r => r ^ 2 * (c / r ^ 2)) 0 r) ∧
      ∀ {x y z : ℝ}, 0 < x ^ 2 + y ^ 2 + z ^ 2 →
        HasDerivAt (fun x => x / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)
            ((√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * x ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) x ∧
          HasDerivAt (fun y => y / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)
            ((√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * y ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) y ∧
          HasDerivAt (fun z => z / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 3)
            ((√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * z ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) z ∧
          (√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * x ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 +
              (√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * y ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 +
              (√(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 3 * z ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 = 0 := by
  refine ⟨?_, fun c => ?_, fun {x y z} h => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine ((hE.tendsto_slope_zero).div_const (r ^ 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [smul_eq_mul]
    field_simp
  · refine (hasDerivAt_const r c).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hr] with s hs
    field_simp
  · refine hasDerivAt_div_sqrt_pow_three (f := fun x => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)
  · refine hasDerivAt_div_sqrt_pow_three (f := fun y => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const (z ^ 2)
  · refine hasDerivAt_div_sqrt_pow_three (f := fun z => x ^ 2 + y ^ 2 + z ^ 2) ?_ h
    simpa using (hasDerivAt_pow 2 z).const_add (x ^ 2 + y ^ 2)
  · rw [Real.sq_sqrt h.le]
    ring

end Physics3.E1
