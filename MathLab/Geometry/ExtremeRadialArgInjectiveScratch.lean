/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonHullRadialSpokeScratch

/-!
# Injectivity of polar argument on finite hull-extreme rays

Two distinct extreme points of a convex set cannot lie on the same positive
ray from a point of that set.  Normalization and `Circle.argEquiv` therefore
make polar argument an injective key on any injective family of extremes.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.ExtremeRadialArgInjectiveScratch

open PolygonHullRadialSpokeScratch
open Set

def planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Polar argument is injective on an injectively indexed family of extreme
points viewed from a point of their convex set. -/
theorem radialArg_injective_of_extreme {m : ℕ} {K : Set E}
    (P : Polygon E m) (o : E) (ho : o ∈ K)
    (hExtreme : ∀ i : Fin m, P i ∈ extremePoints ℝ K)
    (hoVertex : ∀ i : Fin m, o ≠ P i)
    (hPInjective : Function.Injective P.vertices) :
    Function.Injective (fun i : Fin m =>
      Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))) := by
  let ray : Fin m → E := fun i => P i - o
  have hray_ne (i : Fin m) : ray i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hoVertex i))
  let direction : Fin m → Circle := fun i =>
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  have hdirection : Function.Injective direction := by
    intro i j hij
    have hnormalize : NormedSpace.normalize (ray i) =
        NormedSpace.normalize (ray j) := by
      apply planeComplex.injective
      exact congrArg Subtype.val hij
    have hscaled : ‖ray i‖⁻¹ • ray i = ‖ray j‖⁻¹ • ray j := by
      simpa only [NormedSpace.normalize] using hnormalize
    have hvertex : P i = P j := by
      apply extreme_eq_of_positive_smul_sub_eq_smul_sub
        ho (hExtreme i) (hExtreme j) (hoVertex i) (hoVertex j)
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne i)))
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne j)))
      simpa only [ray] using hscaled
    exact hPInjective hvertex
  intro i j hij
  apply hdirection
  apply Circle.argEquiv.injective
  apply Subtype.ext
  change Complex.arg ((direction i : Circle) : ℂ) =
    Complex.arg ((direction j : Circle) : ℂ)
  simpa only [direction, ray] using hij

#print axioms radialArg_injective_of_extreme

end MathLab.PolygonRearrangement.ExtremeRadialArgInjectiveScratch
