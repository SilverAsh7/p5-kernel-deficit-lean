/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import MathLab.Geometry.B99PackagingScratch

/-!
# B91 SUPPORT-ONLY hull-boundary scaffold

SUPPORT-ONLY (2026-08-24): this file retains the proved finite/extreme-index
scaffold developed for the audited B91 certificate.  The canonical general
route is now proved and exported by `PolygonRearrangementResearch`; this
scratch file contains only its supporting certificate infrastructure.

Scope fence: this certificate records only a cyclic boundary partition, the
corresponding block-resultant closed walk, cyclic CCW sorting of that walk, and
equality of companion-hull areas.  It does not assert nonempty blocks,
extreme-point endpoints, literal equality of hull sets, or structural
provenance of the eventual public permutation.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.PolygonRearrangement.B91Scratch

open B99PackagingScratch

/-- Public scratch twin of the exact audited private B91 certificate. -/
structure HullBoundaryBlockCertificate {n : ℕ} (F : Polygon E n) where
  blocks : List (List (Fin n))
  cut : ℕ
  flatten_eq : blocks.flatten = (List.finRange n).rotate cut
  hullWalk : ClosedWalk blocks.length
  hullEdges : List.ofFn hullWalk.edge =
    blocks.map (fun block => (block.map (edgeVec F)).sum)
  hullSort : hullWalk.IsCyclicCCWEdgeSort (Equiv.refl (Fin blocks.length))
  hullArea_eq :
    hullWalk.companionArea (Equiv.refl (Fin blocks.length)) = hullArea F

/-! ## B12-critical radial-fan specialization (statement freeze only) -/

/-- **AUDIT FREEZE — STRICT RADIAL FAN TO HULL BLOCKS.**
The exact B91 block certificate restricted to the radial-fan data produced on
the polygonal B12 path.  Strictly counterclockwise consecutive rays rule out
zero angular sectors, while pairwise a.e.-disjointness of the literal closed
fan triangles rules out a second angular turn.  The conclusion is the exact
audited block certificate consumed by the existing reversal algebra.

The fan-cover equality is intentionally absent: it is not needed for the
one-turn implication.  The simple-positive-cycle and `4 ≤ n` premises are
retained verbatim from B91 so that this is a genuine specialization, not a
change to the downstream certificate.  This proposition is statement-only
and must not be used before an independent statement audit. -/
def StrictRadialFanHullBoundaryBlockCertificateStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n) (o : E),
    IsSimplePositiveCycle F → 4 ≤ n →
    (∀ i : Fin n,
      0 < PlanarArea.det2 (F i - o) (F (finRotate n i) - o)) →
    (Pairwise fun i j : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F i, F (finRotate n i)} : Set E))
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set E))) →
    Nonempty (HullBoundaryBlockCertificate F)

/-! ## Final B99 geometric input (statement freeze only) -/

/-- **AUDIT FREEZE — ONE-TURN EXTREME CHORD SUPPORT.**
An injective enumeration of every extreme point of its own finite planar hull,
listed in one strict cyclic radial turn about an interior point, has every
directed consecutive chord supporting all of its displayed vertices on the
closed left side.  The principal-argument cut is existential, matching the
already kernel-produced one-turn certificate; no Jordan, simplicity, fan
cover, general-position, or strict-convexity premise is added.

This is exactly the global support inequality consumed by the audited
strict-radial support-to-edge-order bridge.  It is statement-only and must not
be proved or used before an independent statement audit. -/
def ExtremeOneTurnChordSupportStatement : Prop :=
  ∀ {m : ℕ} (P : Polygon E m) (o : E),
    3 ≤ m →
    Function.Injective P.vertices →
    Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) →
    o ∈ interior (convexHull ℝ (Set.range P.vertices)) →
    (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin m → ℝ := fun i =>
        Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
      ∃ cut : ℕ, ∀ p q : Fin m, p < q →
        radialArg (((finRotate m) ^ cut) p) <
          radialArg (((finRotate m) ^ cut) q)) →
    ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)

#print axioms ExtremeOneTurnChordSupportStatement

/-! ## Trap-2 witness for the extreme one-turn helper at `m = 3` -/

private def supportTriA : E := !₂[(0 : ℝ), 0]
private def supportTriB : E := !₂[(2 : ℝ), 0]
private def supportTriC : E := !₂[(0 : ℝ), 2]
private def supportTriCenter : E := !₂[(1 / 2 : ℝ), 1 / 2]

private def supportTriangle : Polygon E 3 :=
  ⟨![supportTriA, supportTriB, supportTriC]⟩

private theorem supportTriangle_range :
    Set.range supportTriangle.vertices =
      ({supportTriA, supportTriB, supportTriC} : Set E) := by
  change Set.range ![supportTriA, supportTriB, supportTriC] = _
  ext x
  simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
    or_false]

private theorem supportTriangle_vertices_injective :
    Function.Injective supportTriangle.vertices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [supportTriangle, supportTriA, supportTriB, supportTriC]

private theorem supportTriangle_hull_x_nonneg {x : E}
    (hx : x ∈ convexHull ℝ
      ({supportTriA, supportTriB, supportTriC} : Set E)) :
    0 ≤ x 0 := by
  have h := PlanarArea.convexHull_triple_le_of_vertices
    (a := supportTriA) (b := supportTriB) (c := supportTriC)
    (α := 1) (β := 0) (γ := 0)
    (by norm_num [supportTriA]) (by norm_num [supportTriB])
    (by norm_num [supportTriC]) x hx
  norm_num at h ⊢
  exact h

private theorem supportTriangle_hull_y_nonneg {x : E}
    (hx : x ∈ convexHull ℝ
      ({supportTriA, supportTriB, supportTriC} : Set E)) :
    0 ≤ x 1 := by
  have h := PlanarArea.convexHull_triple_le_of_vertices
    (a := supportTriA) (b := supportTriB) (c := supportTriC)
    (α := 0) (β := 1) (γ := 0)
    (by norm_num [supportTriA]) (by norm_num [supportTriB])
    (by norm_num [supportTriC]) x hx
  norm_num at h ⊢
  exact h

private theorem supportTriangle_hull_sum_le {x : E}
    (hx : x ∈ convexHull ℝ
      ({supportTriA, supportTriB, supportTriC} : Set E)) :
    x 0 + x 1 ≤ 2 := by
  have h := PlanarArea.convexHull_triple_ge_of_vertices
    (a := supportTriA) (b := supportTriB) (c := supportTriC)
    (α := 1) (β := 1) (γ := 2)
    (by norm_num [supportTriA]) (by norm_num [supportTriB])
    (by norm_num [supportTriC]) x hx
  norm_num at h ⊢
  exact h

private theorem supportTriangle_range_eq_extremePoints :
    Set.range supportTriangle.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range supportTriangle.vertices)) := by
  rw [supportTriangle_range]
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · apply exposedPoints_subset_extremePoints
      rw [exposed_point_def]
      refine ⟨subset_convexHull ℝ _ (by simp),
        innerSL ℝ (!₂[(-1 : ℝ), -1] : E), ?_⟩
      intro y hy
      have hy0 := supportTriangle_hull_x_nonneg hy
      have hy1 := supportTriangle_hull_y_nonneg hy
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Real.inner_apply]
      constructor
      · simp [supportTriA]
        linarith
      · intro hmax
        have hy0z : y 0 = 0 := by
          simp [supportTriA] at hmax
          linarith
        have hy1z : y 1 = 0 := by
          simp [supportTriA] at hmax
          linarith
        ext k
        fin_cases k <;> simp [supportTriA, hy0z, hy1z]
    · apply exposedPoints_subset_extremePoints
      rw [exposed_point_def]
      refine ⟨subset_convexHull ℝ _ (by simp),
        innerSL ℝ (!₂[(1 : ℝ), 0] : E), ?_⟩
      intro y hy
      have hy1 := supportTriangle_hull_y_nonneg hy
      have hysum := supportTriangle_hull_sum_le hy
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Real.inner_apply]
      constructor
      · simp [supportTriB]
        linarith
      · intro hmax
        have hy0z : y 0 = 2 := by
          simp [supportTriB] at hmax
          linarith
        have hy1z : y 1 = 0 := by linarith
        ext k
        fin_cases k <;> simp [supportTriB, hy0z, hy1z]
    · apply exposedPoints_subset_extremePoints
      rw [exposed_point_def]
      refine ⟨subset_convexHull ℝ _ (by simp),
        innerSL ℝ (!₂[(0 : ℝ), 1] : E), ?_⟩
      intro y hy
      have hy0 := supportTriangle_hull_x_nonneg hy
      have hysum := supportTriangle_hull_sum_le hy
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Real.inner_apply]
      constructor
      · simp [supportTriC]
        linarith
      · intro hmax
        have hy1z : y 1 = 2 := by
          simp [supportTriC] at hmax
          linarith
        have hy0z : y 0 = 0 := by linarith
        ext k
        fin_cases k <;> simp [supportTriC, hy0z, hy1z]
  · exact extremePoints_convexHull_subset

private theorem supportTriCenter_mem_interior :
    supportTriCenter ∈
      interior (convexHull ℝ (Set.range supportTriangle.vertices)) := by
  rw [supportTriangle_range]
  let U : Set E := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 2}
  have hUopen : IsOpen U := by
    dsimp only [U]
    have h0 : Continuous (fun x : E => x 0) := by fun_prop
    have h1 : Continuous (fun x : E => x 1) := by fun_prop
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter
        (isOpen_lt (h0.add h1) continuous_const))
  have hcenterU : supportTriCenter ∈ U := by
    norm_num [U, supportTriCenter]
  have hUK : U ⊆ convexHull ℝ
      ({supportTriA, supportTriB, supportTriC} : Set E) := by
    intro x hx
    rcases hx with ⟨hx0, hx1, hxsum⟩
    have hmem := PlanarArea.mem_convexHull_triple
      (a := supportTriA) (b := supportTriB) (c := supportTriC)
      (α := 1 - (x 0 + x 1) / 2) (β := x 0 / 2) (γ := x 1 / 2)
      (by linarith) (by positivity) (by positivity) (by ring)
    have heq :
        (1 - (x 0 + x 1) / 2) • supportTriA +
            (x 0 / 2) • supportTriB + (x 1 / 2) • supportTriC = x := by
      ext k
      fin_cases k <;>
        simp [supportTriA, supportTriB, supportTriC] <;> ring
    rwa [heq] at hmem
  exact mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (hUopen.mem_nhds hcenterU) hUK)

private theorem supportTriangle_oneTurn :
    (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin 3 → ℝ := fun i =>
        Complex.arg (planeComplex
          (NormedSpace.normalize (supportTriangle i - supportTriCenter)))
      ∃ cut : ℕ, ∀ p q : Fin 3, p < q →
        radialArg (((finRotate 3) ^ cut) p) <
          radialArg (((finRotate 3) ^ cut) q)) := by
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let ray : Fin 3 → E := fun i => supportTriangle i - supportTriCenter
  let z : Fin 3 → ℂ := fun i =>
    planeComplex (NormedSpace.normalize (ray i))
  have hray_ne (i : Fin 3) : ray i ≠ 0 := by
    fin_cases i <;>
      intro h <;>
      have h0 := congrArg (fun x : E => x 0) h <;>
      norm_num [ray, supportTriangle, supportTriA, supportTriB, supportTriC,
        supportTriCenter] at h0
  have hplane_re (x : E) : (planeComplex x).re = x 0 := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    simp
  have hplane_im (x : E) : (planeComplex x).im = x 1 := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    simp
  have hscale_pos (i : Fin 3) : 0 < ‖ray i‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (hray_ne i))
  have hz0re : (z 0).re < 0 := by
    rw [show (z 0).re = (NormedSpace.normalize (ray 0)) 0 by
      exact hplane_re _]
    simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    rw [show (ray 0) 0 = -(1 / 2 : ℝ) by
      norm_num [ray, supportTriangle, supportTriA, supportTriCenter]]
    exact mul_neg_of_pos_of_neg (hscale_pos 0) (by norm_num)
  have hz0im : (z 0).im < 0 := by
    rw [show (z 0).im = (NormedSpace.normalize (ray 0)) 1 by
      exact hplane_im _]
    simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    rw [show (ray 0) 1 = -(1 / 2 : ℝ) by
      norm_num [ray, supportTriangle, supportTriA, supportTriCenter]]
    exact mul_neg_of_pos_of_neg (hscale_pos 0) (by norm_num)
  have hz1re : 0 < (z 1).re := by
    rw [show (z 1).re = (NormedSpace.normalize (ray 1)) 0 by
      exact hplane_re _]
    simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    rw [show (ray 1) 0 = (3 / 2 : ℝ) by
      norm_num [ray, supportTriangle, supportTriB, supportTriCenter]]
    exact mul_pos (hscale_pos 1) (by norm_num)
  have hz2re : (z 2).re < 0 := by
    rw [show (z 2).re = (NormedSpace.normalize (ray 2)) 0 by
      exact hplane_re _]
    simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    rw [show (ray 2) 0 = -(1 / 2 : ℝ) by
      norm_num [ray, supportTriangle, supportTriC, supportTriCenter,
        Matrix.cons_val_two]]
    exact mul_neg_of_pos_of_neg (hscale_pos 2) (by norm_num)
  have hz2im : 0 < (z 2).im := by
    rw [show (z 2).im = (NormedSpace.normalize (ray 2)) 1 by
      exact hplane_im _]
    simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    rw [show (ray 2) 1 = (3 / 2 : ℝ) by
      norm_num [ray, supportTriangle, supportTriC, supportTriCenter,
        Matrix.cons_val_two]]
    exact mul_pos (hscale_pos 2) (by norm_num)
  have h01 : Complex.arg (z 0) < Complex.arg (z 1) := by
    have h0 : Complex.arg (z 0) < -(Real.pi / 2) := by
      apply lt_of_not_ge
      rw [Complex.neg_pi_div_two_le_arg_iff]
      exact not_or_intro (not_le_of_gt hz0re) (not_le_of_gt hz0im)
    have h1 : -(Real.pi / 2) < Complex.arg (z 1) :=
      Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hz1re)
    exact h0.trans h1
  have h12 : Complex.arg (z 1) < Complex.arg (z 2) := by
    have h1 : Complex.arg (z 1) < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.2 (Or.inl hz1re)
    have h2 : Real.pi / 2 < Complex.arg (z 2) := by
      apply lt_of_not_ge
      rw [Complex.arg_le_pi_div_two_iff]
      exact not_or_intro (not_le_of_gt hz2re) (not_lt_of_ge hz2im.le)
    exact h1.trans h2
  dsimp only
  refine ⟨0, ?_⟩
  intro p q hpq
  simp only [pow_zero, Equiv.Perm.one_apply]
  change Complex.arg (z p) < Complex.arg (z q)
  fin_cases p <;> fin_cases q
  all_goals norm_num at hpq
  · exact h01
  · exact h01.trans h12
  · exact h12

/-- Exact lower-cardinality nonvacuity witness for every premise of the
frozen extreme one-turn chord-support helper. -/
theorem extremeOneTurnChordSupport_hypotheses_nonempty :
    ∃ (P : Polygon E 3) (o : E),
      3 ≤ 3 ∧
      Function.Injective P.vertices ∧
      Set.range P.vertices =
        extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) ∧
      o ∈ interior (convexHull ℝ (Set.range P.vertices)) ∧
      (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
          Complex.orthonormalBasisOneI.repr.symm
        let radialArg : Fin 3 → ℝ := fun i =>
          Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
        ∃ cut : ℕ, ∀ p q : Fin 3, p < q →
          radialArg (((finRotate 3) ^ cut) p) <
            radialArg (((finRotate 3) ^ cut) q)) := by
  exact ⟨supportTriangle, supportTriCenter, by norm_num,
    supportTriangle_vertices_injective,
    supportTriangle_range_eq_extremePoints,
    supportTriCenter_mem_interior, supportTriangle_oneTurn⟩

#print axioms extremeOneTurnChordSupport_hypotheses_nonempty

/-- The exact audited extreme one-turn chord-support implication. -/
theorem extremeOneTurn_chordSupport :
    ExtremeOneTurnChordSupportStatement := by
  classical
  rw [ExtremeOneTurnChordSupportStatement]
  intro m P o hm hP_injective hExtremeRange hoKint hOneTurn
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  let ray : Fin m → E := fun i => P i - o
  have hvertexK (i : Fin m) : P i ∈ K := by
    dsimp only [K]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hvertexExtreme (i : Fin m) : P i ∈ extremePoints ℝ K := by
    dsimp only [K]
    rw [← hExtremeRange]
    exact ⟨i, rfl⟩
  have hray_ne (i : Fin m) : ray i ≠ 0 := by
    intro hi
    have hio : P i = o := sub_eq_zero.mp hi
    have hdisj := disjoint_interior_extremePoints K
    exact Set.disjoint_left.mp hdisj (hio ▸ hoKint) (hvertexExtreme i)
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin m) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  let rayArg : Fin m → ℝ := fun i =>
    Complex.arg (((direction i : Circle) : ℂ))
  have hOneTurn' : ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      rayArg (((finRotate m) ^ cut) p) <
        rayArg (((finRotate m) ^ cut) q) := by
    simpa only [rayArg, direction, ray, planeComplex] using hOneTurn
  obtain ⟨cut, horder⟩ := hOneTurn'
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    let p : Fin m := ρ.symm i
    let q : Fin m := ρ.symm j
    have hpmap : ρ p = i := ρ.apply_symm_apply i
    have hqmap : ρ q = j := ρ.apply_symm_apply j
    by_contra hijIndex
    have hpq : p ≠ q := by
      intro hpq
      apply hijIndex
      rw [← hpmap, ← hqmap, hpq]
    rcases lt_or_gt_of_ne hpq with hpq | hqp
    · have hlt := horder p q hpq
      rw [show ((finRotate m) ^ cut) p = i by exact hpmap,
        show ((finRotate m) ^ cut) q = j by exact hqmap] at hlt
      exact (ne_of_lt hlt) hij
    · have hlt := horder q p hqp
      rw [show ((finRotate m) ^ cut) q = j by exact hqmap,
        show ((finRotate m) ^ cut) p = i by exact hpmap] at hlt
      exact (ne_of_gt hlt) hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hij
    apply hrayArg_injective
    exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hij
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin m) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcard : 3 ≤ m := hm
  have hinjective : Function.Injective P.vertices := hP_injective
  have hextreme : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) :=
    hExtremeRange
  have hinterior :
      o ∈ interior (convexHull ℝ (Set.range P.vertices)) := hoKint
  have honeTurn :=
    hOneTurn
  have hAngular :
      ∀ i : Fin m,
        0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) ∧
        ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
          ¬(0 < PlanarArea.det2 (P i - o) (P k - o) ∧
            0 < PlanarArea.det2 (P k - o)
              (P (finRotate m i) - o)) := by
    classical
    letI : NeZero m := ⟨by omega⟩
    let K : Set E := convexHull ℝ (Set.range P.vertices)
    let ray : Fin m → E := fun i => P i - o
    have hray_ne (i : Fin m) : ray i ≠ 0 := by
      intro hi
      have hPi : P i = o := sub_eq_zero.mp hi
      have hiExtreme : P i ∈ extremePoints ℝ K := by
        dsimp only [K]
        rw [← hextreme]
        exact ⟨i, rfl⟩
      have hoExtreme : o ∈ extremePoints ℝ K := hPi ▸ hiExtreme
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
        hinterior hoExtreme
    let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm
    let direction (i : Fin m) : Circle :=
      ⟨planeComplex (NormedSpace.normalize (ray i)), by
        change planeComplex (NormedSpace.normalize (ray i)) ∈
          Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact NormedSpace.norm_normalize (hray_ne i)⟩
    let radialArg : Fin m → ℝ := fun i =>
      Complex.arg ((direction i : Circle) : ℂ)
    change ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      radialArg (((finRotate m) ^ cut) p) <
        radialArg (((finRotate m) ^ cut) q) at honeTurn
    obtain ⟨cut, hordered⟩ := honeTurn
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    have harg_strict : StrictMono (fun p : Fin m => radialArg (ρ p)) := by
      intro p q hpq
      exact hordered p q hpq
    have hdir_rot_injective :
        Function.Injective (fun p : Fin m => direction (ρ p)) := by
      intro p q hpq
      apply harg_strict.injective
      exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hpq
    have hrotate_comm (p : Fin m) :
        ρ (finRotate m p) = finRotate m (ρ p) := by
      dsimp only [ρ]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        (Commute.self_pow (finRotate m) cut).eq]
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hrotate_ne (p : Fin m) : finRotate m p ≠ p := by
      by_cases hp : p = -1
      · subst p
        have hzero : finRotate m (-1) = 0 := by
          rw [finRotate_apply]
          simp
        rw [hzero, hnegOneEqLast]
        intro h
        have hv := congrArg Fin.val h
        change 0 = m - 1 at hv
        omega
      · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one p).2 hp)
    have hplaneComplex_det (u v : E) :
        PlanarArea.det2 u v =
          (star (planeComplex u) * planeComplex v).im := by
      dsimp only [planeComplex]
      rw [Complex.orthonormalBasisOneI_repr_symm_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply]
      simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
      ring
    have hconj_mul_angleDiff (a b : Circle) :
        star (a : ℂ) * (b : ℂ) =
          ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
      have hab := congrArg Subtype.val
        (Circle.exp_angleDiff_mul (x := a) (y := b))
      rw [← hab]
      calc
        star (a : ℂ) *
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
              (star (a : ℂ) * (a : ℂ))) := by ring
        _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
          norm_num
    have hdet_direction (i j : Fin m) :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray j)) =
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      rw [hplaneComplex_det]
      change
        (star (((direction i : Circle) : ℂ)) *
          (((direction j : Circle) : ℂ))).im = _
      rw [hconj_mul_angleDiff]
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
        add_zero, mul_one]
    have hdet_ray (i j : Fin m) :
        PlanarArea.det2 (ray i) (ray j) =
          (‖ray i‖ * ‖ray j‖) *
            Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      conv_lhs =>
        rw [← NormedSpace.norm_smul_normalize (ray i),
          ← NormedSpace.norm_smul_normalize (ray j)]
      rw [show PlanarArea.det2 (‖ray i‖ • NormedSpace.normalize (ray i))
            (‖ray j‖ • NormedSpace.normalize (ray j)) =
          (‖ray i‖ * ‖ray j‖) *
            PlanarArea.det2 (NormedSpace.normalize (ray i))
              (NormedSpace.normalize (ray j)) by
        simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring]
      rw [hdet_direction]
    have hangle_lt_pi_of_det_pos (i j : Fin m)
        (hij : 0 < PlanarArea.det2 (ray i) (ray j)) :
        Circle.angleDiff (direction i) (direction j) < Real.pi := by
      have hnorms : 0 < ‖ray i‖ * ‖ray j‖ :=
        mul_pos (norm_pos_iff.mpr (hray_ne i))
          (norm_pos_iff.mpr (hray_ne j))
      have hmul : 0 < (‖ray i‖ * ‖ray j‖) *
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
        rwa [← hdet_ray]
      have hsin : 0 < Real.sin
          (Circle.angleDiff (direction i) (direction j)) := by
        rcases (mul_pos_iff.mp hmul) with hpos | hneg
        · exact hpos.2
        · exact (not_lt_of_ge hnorms.le hneg.1).elim
      have hlt2pi := Circle.angleDiff_lt_two_pi (direction i) (direction j)
      by_contra hpi
      have hnonpos : Real.sin
          (Circle.angleDiff (direction i) (direction j)) ≤ 0 := by
        have hsub_nonpos :
            Circle.angleDiff (direction i) (direction j) -
                2 * Real.pi ≤ 0 := by linarith
        have hnegpi_le :
            -Real.pi ≤ Circle.angleDiff (direction i) (direction j) -
              2 * Real.pi := by linarith [Real.pi_pos]
        rw [← Real.sin_periodic.sub_eq]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
      exact (not_lt_of_ge hnonpos) hsin
    have hno_closed_halfplane (v : E) (hv : v ≠ 0)
        (hside : ∀ r : Fin m, 0 ≤ PlanarArea.det2 v (ray r)) : False := by
      let g : E →L[ℝ] ℝ :=
        v 0 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) -
          v 1 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)
      have hg_apply (x : E) : g x = PlanarArea.det2 v x := by
        simp [g, PlanarArea.det2]
      have hg_ne : g ≠ 0 := by
        intro hg
        have h0 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(1 : ℝ), 0])) hg
        have h1 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(0 : ℝ), 1])) hg
        have hv0 : v 0 = 0 := by simpa [g] using h1
        have hv1neg : -v 1 = 0 := by simpa [g] using h0
        have hv1 : v 1 = 0 := neg_eq_zero.mp hv1neg
        apply hv
        ext c
        fin_cases c
        · exact hv0
        · exact hv1
      have hgenerators : Set.range P.vertices ⊆ {x | g o ≤ g x} := by
        rintro x ⟨r, rfl⟩
        change g o ≤ g (P r)
        rw [← sub_nonneg, ← g.map_sub, hg_apply]
        exact hside r
      have hKside : K ⊆ {x | g o ≤ g x} := by
        dsimp only [K]
        exact convexHull_min hgenerators
          (convex_halfSpace_ge g.isLinear (g o))
      have hopen : IsOpen (g '' interior K) :=
        g.isOpenMap_of_ne_zero hg_ne _ isOpen_interior
      have himageSubset : g '' interior K ⊆ Set.Ici (g o) := by
        rintro y ⟨x, hx, rfl⟩
        exact hKside (interior_subset hx)
      have hgoImage : g o ∈ g '' interior K := ⟨o, hinterior, rfl⟩
      have hgoInterior : g o ∈ interior (Set.Ici (g o)) :=
        interior_maximal himageSubset hopen hgoImage
      rw [interior_Ici, Set.mem_Ioi] at hgoInterior
      exact (lt_irrefl _ hgoInterior)
    let a : Fin m → ℝ := fun p => radialArg (ρ p)
    have ha_strict : StrictMono a := harg_strict
    have ha_mono : Monotone a := ha_strict.monotone
    have hangleDiff_eq (p q : Fin m) :
        Circle.angleDiff (direction (ρ p)) (direction (ρ q)) =
          if a p ≤ a q then a q - a p else 2 * Real.pi + a q - a p := by
      rfl
    have hdir_adj_ne (p : Fin m) :
        direction (ρ p) ≠ direction (ρ (finRotate m p)) := by
      intro hp
      have hpidx : p = finRotate m p := hdir_rot_injective hp
      exact hrotate_ne p hpidx.symm
    have honeval : ((1 : Fin m) : ℕ) = 1 := by
      change 1 % m = 1
      rw [Nat.mod_eq_of_lt (by omega)]
    have hrotate_val_of_ne_neg_one (p : Fin m) (hp : p ≠ -1) :
        ((finRotate m p : Fin m) : ℕ) = (p : ℕ) + 1 := by
      have hpval_ne : (p : ℕ) ≠ m - 1 := by
        intro hpval
        apply hp
        rw [hnegOneEqLast]
        exact Fin.ext hpval
      have hpnext : (p : ℕ) + 1 < m := by omega
      rw [finRotate_apply]
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hpnext]
    have hgap_rot (p : Fin m) :
        0 < Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) ∧
          Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) < Real.pi := by
      constructor
      · exact Circle.angleDiff_pos (hdir_adj_ne p)
      · by_contra hgap
        have hgap_ge : Real.pi ≤ Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) := le_of_not_gt hgap
        have hcomplement_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ p)) ≤ Real.pi := by
          have hsum := Circle.angleDiff_add_angleDiff (hdir_adj_ne p)
          linarith
        apply hno_closed_halfplane
          (ray (ρ (finRotate m p))) (hray_ne (ρ (finRotate m p)))
        intro r
        let q : Fin m := ρ.symm r
        have hrho : ρ q = r := ρ.apply_symm_apply r
        rw [← hrho]
        have hangle_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ q)) ≤ Real.pi := by
          apply le_trans _ hcomplement_le
          by_cases hp : p = -1
          · have hs0 : finRotate m p = 0 := by
              rw [hp, finRotate_apply]
              simp
            have hsq : a (finRotate m p) ≤ a q := by
              rw [hs0]
              exact ha_mono (Fin.zero_le q)
            have hqp : a q ≤ a p := by
              have hqLast : q ≤ (-1 : Fin m) := by
                rw [hnegOneEqLast]
                change (q : ℕ) ≤ m - 1
                omega
              rw [hp]
              exact ha_mono hqLast
            have hsp : a (finRotate m p) ≤ a p := hsq.trans hqp
            rw [hangleDiff_eq, if_pos hsq, hangleDiff_eq, if_pos hsp]
            linarith
          · have hps : p < finRotate m p :=
              (lt_finRotate_iff_ne_neg_one p).2 hp
            have haps : a p < a (finRotate m p) := ha_strict hps
            by_cases hqp : q ≤ p
            · have haq : a q ≤ a p := ha_mono hqp
              have haqs : a q < a (finRotate m p) := haq.trans_lt haps
              rw [hangleDiff_eq, if_neg (not_le.mpr haqs),
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
            · have hpq : (p : ℕ) < (q : ℕ) := by
                exact_mod_cast lt_of_not_ge hqp
              have hsval := hrotate_val_of_ne_neg_one p hp
              have hsq : finRotate m p ≤ q := by
                change ((finRotate m p : Fin m) : ℕ) ≤ (q : ℕ)
                omega
              have hasq : a (finRotate m p) ≤ a q := ha_mono hsq
              have haqpi := Complex.arg_le_pi
                (((direction (ρ q) : Circle) : ℂ))
              have hapneg := Complex.neg_pi_lt_arg
                (((direction (ρ p) : Circle) : ℂ))
              change a q ≤ Real.pi at haqpi
              change -Real.pi < a p at hapneg
              rw [hangleDiff_eq, if_pos hasq,
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
        rw [hdet_ray]
        exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (Circle.angleDiff_nonneg _ _) hangle_le)
    have hdet_pos_rot (p : Fin m) :
        0 < PlanarArea.det2 (ray (ρ p))
          (ray (ρ (finRotate m p))) := by
      rw [hdet_ray]
      exact mul_pos
        (mul_pos (norm_pos_iff.mpr (hray_ne (ρ p)))
          (norm_pos_iff.mpr (hray_ne (ρ (finRotate m p)))))
        (Real.sin_pos_of_pos_of_lt_pi (hgap_rot p).1 (hgap_rot p).2)
    have hno_third_rot (p k : Fin m) (hkp : k ≠ p)
        (hks : k ≠ finRotate m p) :
        ¬(0 < PlanarArea.det2 (ray (ρ p)) (ray (ρ k)) ∧
          0 < PlanarArea.det2 (ray (ρ k))
            (ray (ρ (finRotate m p)))) := by
      rintro ⟨hpk, hksDet⟩
      have hpk_lt_pi := hangle_lt_pi_of_det_pos (ρ p) (ρ k) hpk
      have hks_lt_pi :=
        hangle_lt_pi_of_det_pos (ρ k) (ρ (finRotate m p)) hksDet
      by_cases hp : p = -1
      · have hs0 : finRotate m p = 0 := by
          rw [hp, finRotate_apply]
          simp
        have hzero_lt_k : (0 : Fin m) < k := by
          apply lt_of_le_of_ne (Fin.zero_le k)
          intro hk0
          apply hks
          rw [hs0, hk0]
        have hk_lt_last : k < (-1 : Fin m) := by
          have hkLast : k ≤ (-1 : Fin m) := by
            rw [hnegOneEqLast]
            change (k : ℕ) ≤ m - 1
            omega
          have hkneLast : k ≠ (-1 : Fin m) := by simpa [hp] using hkp
          exact lt_of_le_of_ne hkLast hkneLast
        have hask : a (finRotate m p) < a k := by
          rw [hs0]
          exact ha_strict hzero_lt_k
        have hakp : a k < a p := by
          rw [hp]
          exact ha_strict hk_lt_last
        have hasp : a (finRotate m p) < a p := hask.trans hakp
        have hgap_pos := (hgap_rot p).1
        rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hasp)] at hgap_pos
        linarith
      · have hps : p < finRotate m p :=
          (lt_finRotate_iff_ne_neg_one p).2 hp
        have haps : a p < a (finRotate m p) := ha_strict hps
        by_cases hkle : k ≤ p
        · have hkp_lt : k < p := lt_of_le_of_ne hkle hkp
          have hakp : a k < a p := ha_strict hkp_lt
          have haks : a k < a (finRotate m p) := hakp.trans haps
          rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
          rw [hangleDiff_eq, if_pos haks.le] at hks_lt_pi
          linarith
        · have hpkval : (p : ℕ) < (k : ℕ) := by
            exact_mod_cast lt_of_not_ge hkle
          have hsval := hrotate_val_of_ne_neg_one p hp
          have hsk : finRotate m p ≤ k := by
            change ((finRotate m p : Fin m) : ℕ) ≤ (k : ℕ)
            omega
          have hsk_lt : finRotate m p < k := lt_of_le_of_ne hsk hks.symm
          have hask : a (finRotate m p) < a k := ha_strict hsk_lt
          have hapk : a p < a k := haps.trans hask
          rw [hangleDiff_eq, if_pos hapk.le] at hpk_lt_pi
          rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
          linarith
    intro i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) ∧
      ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
        ¬(0 < PlanarArea.det2 (ray i) (ray k) ∧
          0 < PlanarArea.det2 (ray k) (ray (finRotate m i)))
    let p : Fin m := ρ.symm i
    have hpi : ρ p = i := ρ.apply_symm_apply i
    have hps : ρ (finRotate m p) = finRotate m i := by
      rw [hrotate_comm, hpi]
    constructor
    · simpa only [hpi, hps] using hdet_pos_rot p
    · intro k hki hks
      let q : Fin m := ρ.symm k
      have hqk : ρ q = k := ρ.apply_symm_apply k
      have hqp : q ≠ p := by
        intro hqp
        apply hki
        calc
          k = ρ q := hqk.symm
          _ = ρ p := congrArg ρ hqp
          _ = i := hpi
      have hqs : q ≠ finRotate m p := by
        intro hqs'
        apply hks
        calc
          k = ρ q := hqk.symm
          _ = ρ (finRotate m p) := congrArg ρ hqs'
          _ = finRotate m i := hps
      intro hcone
      apply hno_third_rot p q hqp hqs
      simpa only [hpi, hps, hqk] using hcone
  have hradial : ∀ i : Fin m,
      0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) := by
    intro i
    simpa only [ray] using (hAngular i).1
  have hNoCone : ∀ i r : Fin m,
      ¬(0 < PlanarArea.det2 (ray i) (ray r) ∧
        0 < PlanarArea.det2 (ray r) (ray (finRotate m i))) := by
    intro i r
    by_cases hri : r = i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray i) (ray i) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.1
    by_cases hrs : r = finRotate m i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray (finRotate m i))
          (ray (finRotate m i)) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.2
    simpa only [ray] using (hAngular i).2 r hri hrs
  have hcramer (x u v : E) (hD : PlanarArea.det2 u v ≠ 0) :
      x = (PlanarArea.det2 x v / PlanarArea.det2 u v) • u +
        (PlanarArea.det2 u x / PlanarArea.det2 u v) • v := by
    ext c
    fin_cases c
    · change x 0 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 0 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 0
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
    · change x 1 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 1 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 1
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
  have hnot_coeff (C : Set E) (hCconvex : Convex ℝ C)
      {base x other endpoint : E}
      (hbaseC : base ∈ C) (hxC : x ∈ C) (hotherC : other ∈ C)
      (hendpoint : endpoint ∈ extremePoints ℝ C)
      (hbase_ne_endpoint : base ≠ endpoint)
      {a b : ℝ}
      (hxcomb : x - base =
        a • (other - base) + b • (endpoint - base))
      (hsum : 1 < a + b) (ha : a ≤ 0) : False := by
    have hdpos : 0 < 1 - a := by linarith
    have hbpos : 0 < b := by linarith
    have hdb : 1 - a < b := by linarith
    let y : E :=
      (1 / (1 - a)) • x + (-a / (1 - a)) • other
    have hyC : y ∈ C := by
      apply hCconvex hxC hotherC
      · exact div_nonneg zero_le_one hdpos.le
      · exact div_nonneg (neg_nonneg.mpr ha) hdpos.le
      · field_simp [ne_of_gt hdpos]
        ring
    let t : ℝ := (1 - a) / b
    have htpos : 0 < t := div_pos hdpos hbpos
    have htlt : t < 1 := (div_lt_one hbpos).2 hdb
    have hxcoord (c : Fin 2) :
        x c - base c =
          a * (other c - base c) + b * (endpoint c - base c) := by
      have h := congrArg (fun z : E => z c) hxcomb
      simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] using h
    have hseg : endpoint ∈ openSegment ℝ base y := by
      refine ⟨1 - t, t, by linarith, htpos, by ring, ?_⟩
      ext c
      fin_cases c
      · change (1 - t) * base 0 + t *
          ((1 / (1 - a)) * x 0 +
            (-a / (1 - a)) * other 0) = endpoint 0
        have hc := hxcoord (0 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
      · change (1 - t) * base 1 + t *
          ((1 / (1 - a)) * x 1 +
            (-a / (1 - a)) * other 1) = endpoint 1
        have hc := hxcoord (1 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
    have hbase_eq : base = endpoint :=
      (mem_extremePoints.mp hendpoint).2 base hbaseC y hyC hseg |>.1
    exact hbase_ne_endpoint hbase_eq
  have hchord_det (base p q x : E) (A B : ℝ)
      (hxcomb : x - base =
        A • (p - base) + B • (q - base)) :
      PlanarArea.det2 (q - p) (x - p) =
        PlanarArea.det2 (p - base) (q - base) * (1 - A - B) := by
    rw [show q - p = (q - base) - (p - base) by abel,
      show x - p = (x - base) - (p - base) by abel, hxcomb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  intro i r
  let j : Fin m := finRotate m i
  let p : E := P i
  let q : E := P j
  let x : E := P r
  let u : E := p - o
  let v : E := q - o
  let D : ℝ := PlanarArea.det2 u v
  have hKconvex : Convex ℝ K := by
    dsimp only [K]
    exact convex_convexHull ℝ _
  have hpExtreme : p ∈ extremePoints ℝ K := by
    simpa only [p] using hvertexExtreme i
  have hqExtreme : q ∈ extremePoints ℝ K := by
    simpa only [q, j] using hvertexExtreme (finRotate m i)
  have hxExtreme : x ∈ extremePoints ℝ K := by
    simpa only [x] using hvertexExtreme r
  have hpK : p ∈ K := extremePoints_subset hpExtreme
  have hqK : q ∈ K := extremePoints_subset hqExtreme
  have hxK : x ∈ K := extremePoints_subset hxExtreme
  have hoK : o ∈ K := interior_subset hoKint
  have hDpos : 0 < D := by
    simpa only [D, u, v, p, q, j, ray] using hradial i
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have ho_ne_p : o ≠ p := by
    intro hop
    have hu : u = 0 := by simp [u, hop]
    have hDz : D = 0 := by simp [D, hu, PlanarArea.det2]
    exact hDne hDz
  have ho_ne_q : o ≠ q := by
    intro hoq
    have hv : v = 0 := by simp [v, hoq]
    have hDz : D = 0 := by simp [D, hv, PlanarArea.det2]
    exact hDne hDz
  change 0 ≤ PlanarArea.det2 (q - p) (x - p)
  by_contra hsupport
  have hsneg : PlanarArea.det2 (q - p) (x - p) < 0 :=
    lt_of_not_ge hsupport
  let A : ℝ := PlanarArea.det2 (x - o) v / D
  let B : ℝ := PlanarArea.det2 u (x - o) / D
  have hxcomb : x - o = A • u + B • v := by
    simpa only [A, B, D] using hcramer (x - o) u v hDne
  have hsformula : PlanarArea.det2 (q - p) (x - p) =
      D * (1 - A - B) := by
    simpa only [D, u, v] using hchord_det o p q x A B hxcomb
  have hsum : 1 < A + B := by
    rw [hsformula] at hsneg
    nlinarith
  by_cases hApos : 0 < A
  · by_cases hBpos : 0 < B
    · apply hNoCone i r
      have hleft : PlanarArea.det2 u (x - o) = B * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 (x - o) v = A * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · simpa only [u, x, p, ray] using
          (show 0 < PlanarArea.det2 u (x - o) by
            rw [hleft]
            exact mul_pos hBpos hDpos)
      · simpa only [v, x, q, j, ray] using
          (show 0 < PlanarArea.det2 (x - o) v by
            rw [hright]
            exact mul_pos hApos hDpos)
    · have hBle : B ≤ 0 := le_of_not_gt hBpos
      have hxcomb' : x - o =
          B • (q - o) + A • (p - o) := by
        simpa only [u, v, add_comm] using hxcomb
      exact hnot_coeff K hKconvex hoK hxK hqK hpExtreme
        ho_ne_p hxcomb' (by linarith) hBle
  · have hAle : A ≤ 0 := le_of_not_gt hApos
    have hxcomb' : x - o =
        A • (p - o) + B • (q - o) := by
      simpa only [u, v] using hxcomb
    exact hnot_coeff K hKconvex hoK hxK hpK hqExtreme
      ho_ne_q hxcomb' hsum hAle

#print axioms extremeOneTurn_chordSupport

/-! ## Trap-2 witness for the strict radial-fan theorem at `n = 4` -/

def squareA : E := !₂[(0 : ℝ), 0]
def squareB : E := !₂[(1 : ℝ), 0]
def squareC : E := !₂[(1 : ℝ), 1]
def squareD : E := !₂[(0 : ℝ), 1]

def squareCenter : E := !₂[(1 / 2 : ℝ), 1 / 2]

def square : Polygon E 4 :=
  ⟨![squareA, squareB, squareC, squareD]⟩

private theorem square_linearIndependent_at_A :
    LinearIndependent ℝ ![squareB - squareA, squareD - squareA] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  constructor
  · simpa [squareA, squareB, squareD] using h0
  · simpa [squareA, squareB, squareD] using h1

private theorem square_linearIndependent_at_B :
    LinearIndependent ℝ ![squareA - squareB, squareC - squareB] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  constructor
  · simpa [squareA, squareB, squareC] using h0
  · simpa [squareA, squareB, squareC] using h1

private theorem square_linearIndependent_at_C :
    LinearIndependent ℝ ![squareB - squareC, squareD - squareC] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  constructor
  · simpa [squareB, squareC, squareD] using h1
  · simpa [squareB, squareC, squareD] using h0

private theorem square_linearIndependent_at_D :
    LinearIndependent ℝ ![squareC - squareD, squareA - squareD] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  constructor
  · simpa [squareA, squareC, squareD] using h0
  · simpa [squareA, squareC, squareD] using h1

@[simp] private theorem squareA_ne_squareB : squareA ≠ squareB := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [squareA, squareB] at this

@[simp] private theorem squareA_ne_squareC : squareA ≠ squareC := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [squareA, squareC] at this

@[simp] private theorem squareA_ne_squareD : squareA ≠ squareD := by
  intro h
  have := congrArg (fun z : E ↦ z 1) h
  norm_num [squareA, squareD] at this

@[simp] private theorem squareB_ne_squareC : squareB ≠ squareC := by
  intro h
  have := congrArg (fun z : E ↦ z 1) h
  norm_num [squareB, squareC] at this

@[simp] private theorem squareB_ne_squareD : squareB ≠ squareD := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [squareB, squareD] at this

@[simp] private theorem squareC_ne_squareD : squareC ≠ squareD := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [squareC, squareD] at this

@[simp] private theorem squareB_ne_squareA : squareB ≠ squareA :=
  squareA_ne_squareB.symm

@[simp] private theorem squareC_ne_squareA : squareC ≠ squareA :=
  squareA_ne_squareC.symm

@[simp] private theorem squareD_ne_squareA : squareD ≠ squareA :=
  squareA_ne_squareD.symm

@[simp] private theorem squareC_ne_squareB : squareC ≠ squareB :=
  squareB_ne_squareC.symm

@[simp] private theorem squareD_ne_squareB : squareD ≠ squareB :=
  squareB_ne_squareD.symm

@[simp] private theorem squareD_ne_squareC : squareD ≠ squareC :=
  squareC_ne_squareD.symm

private theorem square_edge_inter_01 :
    square.edgeSet ℝ 0 ∩ square.edgeSet ℝ 1 =
      edgeEndpoints square 0 ∩ edgeEndpoints square 1 := by
  change affineSegment ℝ squareA squareB ∩ affineSegment ℝ squareB squareC =
    {squareA, squareB} ∩ {squareB, squareC}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ squareA squareB,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
      square_linearIndependent_at_B]
  ext x
  aesop

private theorem square_edge_inter_12 :
    square.edgeSet ℝ 1 ∩ square.edgeSet ℝ 2 =
      edgeEndpoints square 1 ∩ edgeEndpoints square 2 := by
  change affineSegment ℝ squareB squareC ∩ affineSegment ℝ squareC squareD =
    {squareB, squareC} ∩ {squareC, squareD}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ squareB squareC,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
      square_linearIndependent_at_C]
  ext x
  aesop

private theorem square_edge_inter_23 :
    square.edgeSet ℝ 2 ∩ square.edgeSet ℝ 3 =
      edgeEndpoints square 2 ∩ edgeEndpoints square 3 := by
  change affineSegment ℝ squareC squareD ∩ affineSegment ℝ squareD squareA =
    {squareC, squareD} ∩ {squareD, squareA}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ squareC squareD,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
      square_linearIndependent_at_D]
  ext x
  aesop

private theorem square_edge_inter_03 :
    square.edgeSet ℝ 0 ∩ square.edgeSet ℝ 3 =
      edgeEndpoints square 0 ∩ edgeEndpoints square 3 := by
  change affineSegment ℝ squareA squareB ∩ affineSegment ℝ squareD squareA =
    {squareA, squareB} ∩ {squareD, squareA}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ squareD squareA,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
      square_linearIndependent_at_A]
  ext x
  aesop

private theorem square_segment_AB_inter_CD :
    affineSegment ℝ squareA squareB ∩ affineSegment ℝ squareC squareD = ∅ := by
  simp_rw [affineSegment_eq_segment]
  ext x
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨c, d, hc, hd, hcd, hy⟩⟩
    have hx1 := congrArg (fun z : E ↦ z 1) hx
    have hy1 := congrArg (fun z : E ↦ z 1) hy
    norm_num [squareA, squareB, squareC, squareD] at hx1 hy1
    linarith
  · simp

private theorem square_edge_inter_02 :
    square.edgeSet ℝ 0 ∩ square.edgeSet ℝ 2 =
      edgeEndpoints square 0 ∩ edgeEndpoints square 2 := by
  change affineSegment ℝ squareA squareB ∩ affineSegment ℝ squareC squareD =
    {squareA, squareB} ∩ {squareC, squareD}
  rw [square_segment_AB_inter_CD]
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, false_iff]
  rintro ⟨hAB, hCD⟩
  rcases hAB with rfl | rfl <;> rcases hCD with h | h <;> simp_all

private theorem square_segment_BC_inter_DA :
    affineSegment ℝ squareB squareC ∩ affineSegment ℝ squareD squareA = ∅ := by
  simp_rw [affineSegment_eq_segment]
  ext x
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨c, d, hc, hd, hcd, hy⟩⟩
    have hx0 := congrArg (fun z : E ↦ z 0) hx
    have hy0 := congrArg (fun z : E ↦ z 0) hy
    norm_num [squareA, squareB, squareC, squareD] at hx0 hy0
    linarith
  · simp

private theorem square_edge_inter_13 :
    square.edgeSet ℝ 1 ∩ square.edgeSet ℝ 3 =
      edgeEndpoints square 1 ∩ edgeEndpoints square 3 := by
  change affineSegment ℝ squareB squareC ∩ affineSegment ℝ squareD squareA =
    {squareB, squareC} ∩ {squareD, squareA}
  rw [square_segment_BC_inter_DA]
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, false_iff]
  rintro ⟨hBC, hDA⟩
  rcases hBC with rfl | rfl <;> rcases hDA with h | h <;> simp_all

private theorem square_edge_inter_10 :
    square.edgeSet ℝ 1 ∩ square.edgeSet ℝ 0 =
      edgeEndpoints square 1 ∩ edgeEndpoints square 0 := by
  rw [inter_comm (square.edgeSet ℝ 1) (square.edgeSet ℝ 0),
    inter_comm (edgeEndpoints square 1) (edgeEndpoints square 0)]
  exact square_edge_inter_01

private theorem square_edge_inter_20 :
    square.edgeSet ℝ 2 ∩ square.edgeSet ℝ 0 =
      edgeEndpoints square 2 ∩ edgeEndpoints square 0 := by
  rw [inter_comm (square.edgeSet ℝ 2) (square.edgeSet ℝ 0),
    inter_comm (edgeEndpoints square 2) (edgeEndpoints square 0)]
  exact square_edge_inter_02

private theorem square_edge_inter_30 :
    square.edgeSet ℝ 3 ∩ square.edgeSet ℝ 0 =
      edgeEndpoints square 3 ∩ edgeEndpoints square 0 := by
  rw [inter_comm (square.edgeSet ℝ 3) (square.edgeSet ℝ 0),
    inter_comm (edgeEndpoints square 3) (edgeEndpoints square 0)]
  exact square_edge_inter_03

private theorem square_edge_inter_21 :
    square.edgeSet ℝ 2 ∩ square.edgeSet ℝ 1 =
      edgeEndpoints square 2 ∩ edgeEndpoints square 1 := by
  rw [inter_comm (square.edgeSet ℝ 2) (square.edgeSet ℝ 1),
    inter_comm (edgeEndpoints square 2) (edgeEndpoints square 1)]
  exact square_edge_inter_12

private theorem square_edge_inter_31 :
    square.edgeSet ℝ 3 ∩ square.edgeSet ℝ 1 =
      edgeEndpoints square 3 ∩ edgeEndpoints square 1 := by
  rw [inter_comm (square.edgeSet ℝ 3) (square.edgeSet ℝ 1),
    inter_comm (edgeEndpoints square 3) (edgeEndpoints square 1)]
  exact square_edge_inter_13

private theorem square_edge_inter_32 :
    square.edgeSet ℝ 3 ∩ square.edgeSet ℝ 2 =
      edgeEndpoints square 3 ∩ edgeEndpoints square 2 := by
  rw [inter_comm (square.edgeSet ℝ 3) (square.edgeSet ℝ 2),
    inter_comm (edgeEndpoints square 3) (edgeEndpoints square 2)]
  exact square_edge_inter_23

private theorem square_vertices_injective : Function.Injective square.vertices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [square]

private theorem square_hasNondegenerateEdges : square.HasNondegenerateEdges := by
  intro i
  fin_cases i <;>
    simp [square, finRotate_apply, Fin.add_def]

private theorem square_signedArea : signedArea square = 1 := by
  norm_num [signedArea, square, squareA, squareB, squareC, squareD,
    PlanarArea.det2, Fin.sum_univ_four, finRotate_apply, Fin.add_def]
  norm_num [Matrix.cons_val_two]

private theorem aeDisjoint_convexHull_triples_of_separating_line
    {a b c a' b' c' : E} {α β γ : ℝ} (hcoeff : α ≠ 0 ∨ β ≠ 0)
    (hleft : ∀ p ∈ convexHull ℝ ({a, b, c} : Set E),
      α * p 0 + β * p 1 ≤ γ)
    (hright : ∀ p ∈ convexHull ℝ ({a', b', c'} : Set E),
      γ ≤ α * p 0 + β * p 1) :
    MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({a, b, c} : Set E))
      (convexHull ℝ ({a', b', c'} : Set E)) := by
  unfold MeasureTheory.AEDisjoint
  apply measure_mono_null
    (t := {p : E | α * p 0 + β * p 1 = γ})
  · rintro p ⟨hp, hp'⟩
    exact le_antisymm (hleft p hp) (hright p hp')
  · exact PlanarArea.volume_line hcoeff

private theorem square_strictRadial :
    ∀ i : Fin 4,
      0 < PlanarArea.det2 (square i - squareCenter)
        (square (finRotate 4 i) - squareCenter) := by
  intro i
  fin_cases i <;>
    norm_num [square, squareA, squareB, squareC, squareD, squareCenter,
      PlanarArea.det2, finRotate_apply, Fin.add_def]

private theorem square_fan_aeDisjoint :
    Pairwise fun i j : Fin 4 => MeasureTheory.AEDisjoint volume
      (convexHull ℝ
        ({squareCenter, square i, square (finRotate 4 i)} : Set E))
      (convexHull ℝ
        ({squareCenter, square j, square (finRotate 4 j)} : Set E)) := by
  have h01 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareA, squareB} : Set E))
      (convexHull ℝ ({squareCenter, squareB, squareC} : Set E)) := by
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := 1) (β := 1) (γ := 1) (Or.inl one_ne_zero)
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareA, squareB]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareB, squareC]
  have h02 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareA, squareB} : Set E))
      (convexHull ℝ ({squareCenter, squareC, squareD} : Set E)) := by
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := 0) (β := 1) (γ := 1 / 2) (Or.inr one_ne_zero)
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareA, squareB]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareC, squareD]
  have h03 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareA, squareB} : Set E))
      (convexHull ℝ ({squareCenter, squareD, squareA} : Set E)) := by
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := -1) (β := 1) (γ := 0) (Or.inl (by norm_num))
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareA, squareB]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareD, squareA]
  have h12 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareB, squareC} : Set E))
      (convexHull ℝ ({squareCenter, squareC, squareD} : Set E)) := by
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := -1) (β := 1) (γ := 0) (Or.inl (by norm_num))
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareB, squareC]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareC, squareD]
  have h13 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareB, squareC} : Set E))
      (convexHull ℝ ({squareCenter, squareD, squareA} : Set E)) := by
    apply MeasureTheory.AEDisjoint.symm
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := 1) (β := 0) (γ := 1 / 2) (Or.inl one_ne_zero)
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareD, squareA]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareB, squareC]
  have h23 : MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({squareCenter, squareC, squareD} : Set E))
      (convexHull ℝ ({squareCenter, squareD, squareA} : Set E)) := by
    apply MeasureTheory.AEDisjoint.symm
    apply aeDisjoint_convexHull_triples_of_separating_line
      (α := 1) (β := 1) (γ := 1) (Or.inl one_ne_zero)
    · apply PlanarArea.convexHull_triple_ge_of_vertices <;>
        norm_num [squareCenter, squareD, squareA]
    · apply PlanarArea.convexHull_triple_le_of_vertices <;>
        norm_num [squareCenter, squareC, squareD]
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals simp at hij
  all_goals first
    | simpa [square, finRotate_apply, Fin.add_def] using h01
    | simpa [square, finRotate_apply, Fin.add_def] using h01.symm
    | simpa [square, finRotate_apply, Fin.add_def] using h02
    | simpa [square, finRotate_apply, Fin.add_def] using h02.symm
    | simpa [square, finRotate_apply, Fin.add_def] using h03
    | simpa [square, finRotate_apply, Fin.add_def] using h03.symm
    | simpa [square, finRotate_apply, Fin.add_def] using h12
    | simpa [square, finRotate_apply, Fin.add_def] using h12.symm
    | simpa [square, finRotate_apply, Fin.add_def] using h13
    | simpa [square, finRotate_apply, Fin.add_def] using h13.symm
    | simpa [square, finRotate_apply, Fin.add_def] using h23
    | simpa [square, finRotate_apply, Fin.add_def] using h23.symm

/-- The exact `n = 4` hypotheses of the audited helper are inhabited. -/
theorem square_isSimplePositiveCycle : IsSimplePositiveCycle square := by
  refine ⟨by norm_num, square_vertices_injective,
    square_hasNondegenerateEdges, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals simp at hij
    · exact square_edge_inter_01
    · exact square_edge_inter_02
    · exact square_edge_inter_03
    · exact square_edge_inter_10
    · exact square_edge_inter_12
    · exact square_edge_inter_13
    · exact square_edge_inter_20
    · exact square_edge_inter_21
    · exact square_edge_inter_23
    · exact square_edge_inter_30
    · exact square_edge_inter_31
    · exact square_edge_inter_32
  · rw [square_signedArea]
    norm_num

/-- Trap-2 witness for the frozen radial-fan specialization: the four fan
triangles of the unit square about its center have strictly positive oriented
area and pairwise null intersections. -/
theorem strictRadialFan_hypotheses_nonempty :
    ∃ (n : ℕ) (F : Polygon E n) (o : E),
      IsSimplePositiveCycle F ∧ 4 ≤ n ∧
      (∀ i : Fin n,
        0 < PlanarArea.det2 (F i - o) (F (finRotate n i) - o)) ∧
      (Pairwise fun i j : Fin n => MeasureTheory.AEDisjoint volume
        (convexHull ℝ ({o, F i, F (finRotate n i)} : Set E))
        (convexHull ℝ ({o, F j, F (finRotate n j)} : Set E))) := by
  exact ⟨4, square, squareCenter, square_isSimplePositiveCycle, by norm_num,
    square_strictRadial, square_fan_aeDisjoint⟩

private theorem b99ExistsRotateSublistRotate {α : Type*}
    {l source : List α} (h : l.Sublist source) (cut : ℕ) :
    ∃ inducedCut : ℕ, (l.rotate inducedCut).Sublist (source.rotate cut) := by
  rw [List.rotate_eq_drop_append_take_mod]
  have hsource : source =
      source.take (cut % source.length) ++
        source.drop (cut % source.length) := by
    exact (List.take_append_drop (cut % source.length) source).symm
  rw [hsource] at h
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.sublist_append_iff.mp h
  refine ⟨l₁.length, ?_⟩
  rw [List.rotate_append_length_eq]
  exact hl₂.append hl₁

private theorem b99OfFnBlockHeadPolygonSublistFlattenMap {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n)))
    (hnil : [] ∉ blocks) :
    (List.ofFn (blockHeadPolygon F blocks hnil).vertices).Sublist
      (blocks.flatten.map F) := by
  induction blocks with
  | nil => simp [blockHeadPolygon]
  | cons block blocks ih =>
      have hblock : block ≠ [] := by
        intro hb
        exact hnil (by simp [hb])
      have hblocks : [] ∉ blocks := by
        intro hb
        exact hnil (by simp [hb])
      obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil hblock
      rw [List.flatten_cons, List.map_append]
      rw [List.ofFn_succ]
      have hhead : List.Sublist [F head] ((head :: tail).map F) := by simp
      simpa [blockHeadPolygon] using hhead.append (ih hblocks)

private theorem b99GetElemFinRangeRotateEqFinRotatePow {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (p : Fin n) :
    ((List.finRange n).rotate cut)[p.val]'(by simp [p.isLt]) =
      ((finRotate n) ^ cut) p := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply Fin.ext
  simp only [List.getElem_rotate, List.length_finRange, List.getElem_finRange,
    Fin.val_cast]
  induction cut generalizing p with
  | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact Nat.mod_eq_of_lt p.isLt
  | succ cut ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ← ih (finRotate n p)]
      rw [finRotate_apply]
      simp only [Fin.val_add, Fin.val_one']
      rw [Nat.mod_add_mod]
      rw [← Nat.add_assoc p.val cut 1]
      rw [← Nat.add_mod_mod (p.val + cut) 1 n]
      congr 1
      omega

private theorem b99GetElemOfFnRotateEqFinRotatePow
    {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α)
    (cut : ℕ) (p : Fin n) :
    ((List.ofFn f).rotate cut)[p.val]'(by simp [p.isLt]) =
      f (((finRotate n) ^ cut) p) := by
  have h := congrArg f (b99GetElemFinRangeRotateEqFinRotatePow hn cut p)
  simpa only [List.ofFn_eq_map, ← List.map_rotate, List.getElem_map] using h

/-- A cyclic subsequence obtained as the heads of consecutive blocks inherits
the strict one-turn order of the source cycle. -/
private theorem b99BlockHeadPolygonOneTurnOfSourceOneTurn {n : ℕ}
    (hn : 0 < n) (F : Polygon E n) (value : E → ℝ)
    (sourceCut : ℕ) (r : Fin n → Fin n → Bool)
    (hOneTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      value (F (((finRotate n) ^ cut) p)) <
        value (F (((finRotate n) ^ cut) q))) :
    let blocks := ((List.finRange n).rotate sourceCut).splitBy r
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy r _
    ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
      value ((blockHeadPolygon F blocks hnil)
        (((finRotate blocks.length) ^ cut) p)) <
      value ((blockHeadPolygon F blocks hnil)
        (((finRotate blocks.length) ^ cut) q)) := by
  dsimp only
  obtain ⟨turnCut, horder⟩ := hOneTurn
  let source : List (Fin n) := (List.finRange n).rotate sourceCut
  let orderedSource : List (Fin n) := (List.finRange n).rotate turnCut
  let blocks : List (List (Fin n)) := source.splitBy r
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy r source
  let P : Polygon E blocks.length := blockHeadPolygon F blocks hnil
  have horderedPairwise :
      (orderedSource.map F).Pairwise (fun x y => value x < value y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < n := by simpa [orderedSource] using hi
    have hj' : j < n := by simpa [orderedSource] using hj
    have h := horder ⟨i, hi'⟩ ⟨j, hj'⟩ hij
    simp only [orderedSource, List.getElem_map]
    rw [b99GetElemFinRangeRotateEqFinRotatePow hn turnCut ⟨i, hi'⟩,
      b99GetElemFinRangeRotateEqFinRotatePow hn turnCut ⟨j, hj'⟩]
    exact h
  let heads : List E := List.ofFn P.vertices
  have hheadsSource : heads.Sublist (source.map F) := by
    have h := b99OfFnBlockHeadPolygonSublistFlattenMap F blocks hnil
    simpa only [heads, P, blocks, List.flatten_splitBy] using h
  have hsourceRotated : source ~r orderedSource := by
    dsimp only [source, orderedSource]
    exact (List.IsRotated.forall (List.finRange n) sourceCut).trans
      (List.IsRotated.forall (List.finRange n) turnCut).symm
  have hsourceVerticesRotated : source.map F ~r orderedSource.map F :=
    hsourceRotated.map F
  obtain ⟨relativeCut, hrelativeCut⟩ := hsourceVerticesRotated
  obtain ⟨inducedCut, hheadsOrdered⟩ :=
    b99ExistsRotateSublistRotate hheadsSource relativeCut
  rw [hrelativeCut] at hheadsOrdered
  have hheadsPairwise := horderedPairwise.sublist hheadsOrdered
  have hsourceNe : source ≠ [] := by simp [source, Nat.ne_of_gt hn]
  have hblocksNe : blocks ≠ [] := List.splitBy_ne_nil.2 hsourceNe
  have hm : 0 < blocks.length :=
    Nat.pos_of_ne_zero (by simpa using hblocksNe)
  change ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
    value (P (((finRotate blocks.length) ^ cut) p)) <
      value (P (((finRotate blocks.length) ^ cut) q))
  refine ⟨inducedCut, ?_⟩
  intro p q hpq
  rw [List.pairwise_iff_getElem] at hheadsPairwise
  have hpLen : p.val < (heads.rotate inducedCut).length := by
    simpa [heads] using p.isLt
  have hqLen : q.val < (heads.rotate inducedCut).length := by
    simpa [heads] using q.isLt
  have h := hheadsPairwise p.val q.val hpLen hqLen hpq
  have hpGet : (heads.rotate inducedCut)[p.val]'hpLen =
      P (((finRotate blocks.length) ^ inducedCut) p) := by
    simpa only [heads] using
      b99GetElemOfFnRotateEqFinRotatePow hm P.vertices inducedCut p
  have hqGet : (heads.rotate inducedCut)[q.val]'hqLen =
      P (((finRotate blocks.length) ^ inducedCut) q) := by
    simpa only [heads] using
      b99GetElemOfFnRotateEqFinRotatePow hm P.vertices inducedCut q
  rw [hpGet, hqGet] at h
  exact h

/-- The exact audited B99 implication.  All geometric intermediates are kept
local to this proof so that the frozen public statement remains the sole
substantive signature under review. -/
theorem strictRadialFan_hullBoundaryBlockCertificate :
    StrictRadialFanHullBoundaryBlockCertificateStatement := by
  classical
  rw [StrictRadialFanHullBoundaryBlockCertificateStatement]
  intro n F o hF hcard hradial hfan
  let ray : Fin n → E := fun i => F i - o
  have hray_ne (i : Fin n) : ray i ≠ 0 := by
    intro hi
    have h := hradial i
    rw [show F i - o = ray i by rfl, hi] at h
    simp [PlanarArea.det2] at h
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin n) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin n) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hnormalize_pos (i : Fin n) :
      0 < PlanarArea.det2 (NormedSpace.normalize (ray i))
        (NormedSpace.normalize (ray (finRotate n i))) := by
    have h := hradial i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate n i)) at h
    have hiNorm : 0 < ‖ray i‖ := norm_pos_iff.mpr (hray_ne i)
    have hnNorm : 0 < ‖ray (finRotate n i)‖ :=
      norm_pos_iff.mpr (hray_ne (finRotate n i))
    have heq :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray (finRotate n i))) =
          ‖ray i‖⁻¹ * ‖ray (finRotate n i)‖⁻¹ *
            PlanarArea.det2 (ray i) (ray (finRotate n i)) := by
      simp only [NormedSpace.normalize, PlanarArea.det2, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos (mul_pos (inv_pos.mpr hiNorm) (inv_pos.mpr hnNorm)) h
  have hsin_pos (i : Fin n) :
      0 < Real.sin (Circle.angleDiff (direction i)
        (direction (finRotate n i))) := by
    rw [← hdet_direction]
    exact hnormalize_pos i
  have hangle_pos (i : Fin n) :
      0 < Circle.angleDiff (direction i) (direction (finRotate n i)) := by
    apply Circle.angleDiff_pos
    intro hsame
    have hs := hsin_pos i
    rw [hsame] at hs
    have hz : Circle.angleDiff (direction (finRotate n i))
        (direction (finRotate n i)) = 0 := by
      simp [Circle.angleDiff]
    rw [hz, Real.sin_zero] at hs
    exact (lt_irrefl 0 hs)
  have hangle_lt_pi (i : Fin n) :
      Circle.angleDiff (direction i) (direction (finRotate n i)) < Real.pi := by
    have hlt2pi := Circle.angleDiff_lt_two_pi
      (direction i) (direction (finRotate n i))
    by_contra hpi
    have hnonpos : Real.sin
        (Circle.angleDiff (direction i) (direction (finRotate n i))) ≤ 0 := by
      have hsub_nonpos :
          Circle.angleDiff (direction i) (direction (finRotate n i)) -
              2 * Real.pi ≤ 0 := by linarith
      have hnegpi_le :
          -Real.pi ≤
            Circle.angleDiff (direction i) (direction (finRotate n i)) -
              2 * Real.pi := by linarith [Real.pi_pos]
      rw [← Real.sin_periodic.sub_eq]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
    exact (not_lt_of_ge hnonpos) (hsin_pos i)
  have hstrictTriangle (u v : E) (hD : 0 < PlanarArea.det2 u v) :
      let a : E → ℝ := fun z =>
        PlanarArea.det2 (z - o) v / PlanarArea.det2 u v
      let b : E → ℝ := fun z =>
        PlanarArea.det2 u (z - o) / PlanarArea.det2 u v
      let S : Set E := {z | 0 < a z ∧ 0 < b z ∧ a z + b z < 1}
      IsOpen S ∧ S ⊆ convexHull ℝ ({o, o + u, o + v} : Set E) := by
    dsimp only
    constructor
    · have haCont : Continuous (fun z : E =>
          PlanarArea.det2 (z - o) v / PlanarArea.det2 u v) := by
        unfold PlanarArea.det2
        fun_prop
      have hbCont : Continuous (fun z : E =>
          PlanarArea.det2 u (z - o) / PlanarArea.det2 u v) := by
        unfold PlanarArea.det2
        fun_prop
      have hA : IsOpen {z : E |
          0 < PlanarArea.det2 (z - o) v / PlanarArea.det2 u v} :=
        isOpen_lt continuous_const haCont
      have hB : IsOpen {z : E |
          0 < PlanarArea.det2 u (z - o) / PlanarArea.det2 u v} :=
        isOpen_lt continuous_const hbCont
      have hAB : IsOpen {z : E |
          PlanarArea.det2 (z - o) v / PlanarArea.det2 u v +
            PlanarArea.det2 u (z - o) / PlanarArea.det2 u v < 1} :=
        isOpen_lt (haCont.add hbCont) continuous_const
      exact hA.inter (hB.inter hAB)
    · intro x hx
      rcases hx with ⟨ha, hb, hab⟩
      let z : E := x - o
      let d : ℝ := PlanarArea.det2 u v
      let a : ℝ := PlanarArea.det2 z v / d
      let b : ℝ := PlanarArea.det2 u z / d
      have hd : 0 < d := hD
      have ha' : 0 ≤ a := ha.le
      have hb' : 0 ≤ b := hb.le
      have hc' : 0 ≤ 1 - a - b := by linarith
      have hrepr : z = a • u + b • v := by
        ext c
        fin_cases c
        · change z 0 = a * u 0 + b * v 0
          dsimp only [a, b]
          field_simp [ne_of_gt hd]
          dsimp only [d]
          simp only [PlanarArea.det2]
          ring
        · change z 1 = a * u 1 + b * v 1
          dsimp only [a, b]
          field_simp [ne_of_gt hd]
          dsimp only [d]
          simp only [PlanarArea.det2]
          ring
      have hmem := PlanarArea.mem_convexHull_triple
        (a := o) (b := o + u) (c := o + v)
        (α := 1 - a - b) (β := a) (γ := b)
        hc' ha' hb' (by ring)
      have heq :
          (1 - a - b) • o + a • (o + u) + b • (o + v) = x := by
        calc
          _ = o + (a • u + b • v) := by module
          _ = o + z := by rw [hrepr]
          _ = x := by dsimp only [z]; module
      rw [heq] at hmem
      exact hmem
  have hsharedCone_impossible (ui vi uj vj x : E)
      (hDi : 0 < PlanarArea.det2 ui vi)
      (hDj : 0 < PlanarArea.det2 uj vj)
      (hxi : 0 < PlanarArea.det2 ui x ∧ 0 < PlanarArea.det2 x vi)
      (hxj : 0 < PlanarArea.det2 uj x ∧ 0 < PlanarArea.det2 x vj)
      (hae : AEDisjoint volume
        (convexHull ℝ ({o, o + ui, o + vi} : Set E))
        (convexHull ℝ ({o, o + uj, o + vj} : Set E))) : False := by
    let ai : ℝ := PlanarArea.det2 x vi / PlanarArea.det2 ui vi
    let bi : ℝ := PlanarArea.det2 ui x / PlanarArea.det2 ui vi
    let aj : ℝ := PlanarArea.det2 x vj / PlanarArea.det2 uj vj
    let bj : ℝ := PlanarArea.det2 uj x / PlanarArea.det2 uj vj
    have hai : 0 < ai := div_pos hxi.2 hDi
    have hbi : 0 < bi := div_pos hxi.1 hDi
    have haj : 0 < aj := div_pos hxj.2 hDj
    have hbj : 0 < bj := div_pos hxj.1 hDj
    let t : ℝ := (ai + bi + aj + bj + 1)⁻¹
    have hden : 0 < ai + bi + aj + bj + 1 := by positivity
    have ht : 0 < t := inv_pos.mpr hden
    have hti : t * (ai + bi) < 1 := by
      rw [show t = 1 / (ai + bi + aj + bj + 1) by simp [t]]
      rw [div_mul_eq_mul_div, div_lt_one hden]
      linarith
    have htj : t * (aj + bj) < 1 := by
      rw [show t = 1 / (ai + bi + aj + bj + 1) by simp [t]]
      rw [div_mul_eq_mul_div, div_lt_one hden]
      linarith
    let p : E := o + t • x
    let Si : Set E := {z |
      0 < PlanarArea.det2 (z - o) vi / PlanarArea.det2 ui vi ∧
      0 < PlanarArea.det2 ui (z - o) / PlanarArea.det2 ui vi ∧
      PlanarArea.det2 (z - o) vi / PlanarArea.det2 ui vi +
        PlanarArea.det2 ui (z - o) / PlanarArea.det2 ui vi < 1}
    let Sj : Set E := {z |
      0 < PlanarArea.det2 (z - o) vj / PlanarArea.det2 uj vj ∧
      0 < PlanarArea.det2 uj (z - o) / PlanarArea.det2 uj vj ∧
      PlanarArea.det2 (z - o) vj / PlanarArea.det2 uj vj +
        PlanarArea.det2 uj (z - o) / PlanarArea.det2 uj vj < 1}
    have hSi := hstrictTriangle ui vi hDi
    have hSj := hstrictTriangle uj vj hDj
    change IsOpen Si ∧ Si ⊆ _ at hSi
    change IsOpen Sj ∧ Sj ⊆ _ at hSj
    have hpSi : p ∈ Si := by
      change 0 < PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi ∧
        0 < PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi ∧
        PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi +
          PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi < 1
      have hpa : PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi =
          t * ai := by
        dsimp only [p, ai]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDi]
      have hpb : PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi =
          t * bi := by
        dsimp only [p, bi]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDi]
      rw [hpa, hpb]
      exact ⟨mul_pos ht hai, mul_pos ht hbi, by nlinarith⟩
    have hpSj : p ∈ Sj := by
      change 0 < PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj ∧
        0 < PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj ∧
        PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj +
          PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj < 1
      have hpa : PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj =
          t * aj := by
        dsimp only [p, aj]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDj]
      have hpb : PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj =
          t * bj := by
        dsimp only [p, bj]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDj]
      rw [hpa, hpb]
      exact ⟨mul_pos ht haj, mul_pos ht hbj, by nlinarith⟩
    have hpos : 0 < volume (Si ∩ Sj) :=
      (hSi.1.inter hSj.1).measure_pos volume ⟨p, hpSi, hpSj⟩
    have hnull : volume (Si ∩ Sj) = 0 :=
      measure_mono_null (inter_subset_inter hSi.2 hSj.2) hae.eq
    exact (ne_of_gt hpos) hnull
  have hcommonStartOverlap (u vi vj : E)
      (hui : 0 < PlanarArea.det2 u vi)
      (huj : 0 < PlanarArea.det2 u vj) :
      ∃ x : E,
        (0 < PlanarArea.det2 u x ∧ 0 < PlanarArea.det2 x vi) ∧
        (0 < PlanarArea.det2 u x ∧ 0 < PlanarArea.det2 x vj) := by
    let q : ℝ := PlanarArea.det2 vi vj
    by_cases hq : 0 ≤ q
    · refine ⟨u + vi, ?_⟩
      have hux : PlanarArea.det2 u (u + vi) =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      have hxvi : PlanarArea.det2 (u + vi) vi =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      have hxvj : PlanarArea.det2 (u + vi) vj =
          PlanarArea.det2 u vj + q := by
        dsimp only [q]
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      rw [hux, hxvi, hxvj]
      exact ⟨⟨hui, hui⟩, hui, by linarith⟩
    · have hqneg : q < 0 := lt_of_not_ge hq
      let dj : ℝ := PlanarArea.det2 u vj
      let ε : ℝ := dj / (-2 * q)
      have hden : 0 < -2 * q :=
        mul_pos_of_neg_of_neg (by norm_num) hqneg
      have hdj : 0 < dj := huj
      have hε : 0 < ε := div_pos hdj hden
      refine ⟨u + ε • vi, ?_⟩
      have hux : PlanarArea.det2 u (u + ε • vi) =
          ε * PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxvi : PlanarArea.det2 (u + ε • vi) vi =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxvj : PlanarArea.det2 (u + ε • vi) vj = dj / 2 := by
        have hq0 : q ≠ 0 := ne_of_lt hqneg
        rw [show PlanarArea.det2 (u + ε • vi) vj =
            PlanarArea.det2 u vj + ε * q by
          dsimp only [q]
          simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring]
        dsimp only [ε, dj]
        field_simp
        ring
      rw [hux, hxvi, hxvj]
      exact ⟨⟨mul_pos hε hui, hui⟩, mul_pos hε hui, by positivity⟩
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  let openCone (i : Fin n) : Set E := {x |
    0 < PlanarArea.det2 (ray i) x ∧
      0 < PlanarArea.det2 x (ray (finRotate n i))}
  have hopenCone_disjoint : Pairwise fun i j : Fin n =>
      Disjoint (openCone i) (openCone j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    apply hsharedCone_impossible
      (ray i) (ray (finRotate n i))
      (ray j) (ray (finRotate n j)) x
      (by simpa only [ray] using hradial i)
      (by simpa only [ray] using hradial j)
      hxi hxj
    have hpoint (k : Fin n) : o + ray k = F k := by
      dsimp only [ray]
      module
    simpa only [hpoint] using hfan hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hd
    by_contra hij
    have hcoe := congrArg Subtype.val hd
    change planeComplex (NormedSpace.normalize (ray i)) =
      planeComplex (NormedSpace.normalize (ray j)) at hcoe
    have hnormeq : NormedSpace.normalize (ray i) =
        NormedSpace.normalize (ray j) := planeComplex.injective hcoe
    have hjpos := hnormalize_pos j
    rw [← hnormeq] at hjpos
    obtain ⟨x, hxi, hxj⟩ := hcommonStartOverlap
      (NormedSpace.normalize (ray i))
      (NormedSpace.normalize (ray (finRotate n i)))
      (NormedSpace.normalize (ray (finRotate n j)))
      (hnormalize_pos i) hjpos
    have hxiRaw : x ∈ openCone i := by
      change 0 < PlanarArea.det2 (ray i) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n i))
      constructor
      · rw [hdet_scale_left]
        exact mul_pos (norm_pos_iff.mpr (hray_ne i)) hxi.1
      · rw [hdet_scale_right]
        exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i))) hxi.2
    have hxjRaw : x ∈ openCone j := by
      change 0 < PlanarArea.det2 (ray j) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n j))
      constructor
      · rw [hdet_scale_left, ← hnormeq]
        exact mul_pos (norm_pos_iff.mpr (hray_ne j)) hxj.1
      · rw [hdet_scale_right]
        exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n j))) hxj.2
    exact Set.disjoint_left.mp (hopenCone_disjoint hij) hxiRaw hxjRaw
  have hsmallPerturb (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ∃ ε : ℝ, 0 < ε ∧ 0 < a + ε * p ∧ 0 < b + ε * q := by
    let ep : ℝ := if p < 0 then a / (-2 * p) else 1
    let eq : ℝ := if q < 0 then b / (-2 * q) else 1
    have hep : 0 < ep := by
      dsimp only [ep]
      split_ifs with hp
      · exact div_pos ha (mul_pos_of_neg_of_neg (by norm_num) hp)
      · norm_num
    have heq : 0 < eq := by
      dsimp only [eq]
      split_ifs with hq
      · exact div_pos hb (mul_pos_of_neg_of_neg (by norm_num) hq)
      · norm_num
    let ε := min ep eq
    have hε : 0 < ε := lt_min hep heq
    refine ⟨ε, hε, ?_, ?_⟩
    · by_cases hp : p < 0
      · have hεep : ε ≤ ep := min_le_left _ _
        have hpcalc : a + ep * p = a / 2 := by
          dsimp only [ep]
          rw [if_pos hp]
          field_simp [ne_of_lt hp]
          ring
        nlinarith
      · have hp0 : 0 ≤ p := le_of_not_gt hp
        nlinarith
    · by_cases hq : q < 0
      · have hεeq : ε ≤ eq := min_le_right _ _
        have hqcalc : b + eq * q = b / 2 := by
          dsimp only [eq]
          rw [if_pos hq]
          field_simp [ne_of_lt hq]
          ring
        nlinarith
      · have hq0 : 0 ≤ q := le_of_not_gt hq
        nlinarith
  have hno_ray_inside (i k : Fin n) (hik : i ≠ k) :
      NormedSpace.normalize (ray k) ∉ openCone i := by
    intro hk
    let u : E := NormedSpace.normalize (ray k)
    let w : E := NormedSpace.normalize (ray (finRotate n k))
    let a : ℝ := PlanarArea.det2 (ray i) u
    let b : ℝ := PlanarArea.det2 u (ray (finRotate n i))
    let p : ℝ := PlanarArea.det2 (ray i) w
    let q : ℝ := PlanarArea.det2 w (ray (finRotate n i))
    have ha : 0 < a := hk.1
    have hb : 0 < b := hk.2
    obtain ⟨ε, hε, hfirst, hsecond⟩ := hsmallPerturb a b p q ha hb
    let x : E := u + ε • w
    have hxi : x ∈ openCone i := by
      change 0 < PlanarArea.det2 (ray i) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n i))
      have hleft : PlanarArea.det2 (ray i) x = a + ε * p := by
        dsimp only [x, a, p]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 x (ray (finRotate n i)) =
          b + ε * q := by
        dsimp only [x, b, q]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      rw [hleft, hright]
      exact ⟨hfirst, hsecond⟩
    have hxk : x ∈ openCone k := by
      change 0 < PlanarArea.det2 (ray k) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n k))
      have hnorm := hnormalize_pos k
      have hux : PlanarArea.det2 u x =
          ε * PlanarArea.det2 u w := by
        dsimp only [x]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxw : PlanarArea.det2 x w = PlanarArea.det2 u w := by
        dsimp only [x]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · rw [hdet_scale_left, hux]
        exact mul_pos (norm_pos_iff.mpr (hray_ne k)) (mul_pos hε hnorm)
      · rw [hdet_scale_right, hxw]
        exact mul_pos
          (norm_pos_iff.mpr (hray_ne (finRotate n k))) hnorm
    exact Set.disjoint_left.mp (hopenCone_disjoint hik) hxi hxk
  let rayArg : Fin n → ℝ := fun i => Complex.arg (direction i)
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    apply hdirection_injective
    exact Circle.injective_arg hij
  have hinside_of_angleDiff (i k : Fin n)
      (hik_pos : 0 < Circle.angleDiff (direction i) (direction k))
      (hik_lt : Circle.angleDiff (direction i) (direction k) < Real.pi)
      (hkn_pos : 0 < Circle.angleDiff (direction k)
        (direction (finRotate n i)))
      (hkn_lt : Circle.angleDiff (direction k)
        (direction (finRotate n i)) < Real.pi) :
      NormedSpace.normalize (ray k) ∈ openCone i := by
    change 0 < PlanarArea.det2 (ray i) (NormedSpace.normalize (ray k)) ∧
      0 < PlanarArea.det2 (NormedSpace.normalize (ray k))
        (ray (finRotate n i))
    constructor
    · rw [hdet_scale_left, hdet_direction]
      exact mul_pos (norm_pos_iff.mpr (hray_ne i))
        (Real.sin_pos_of_pos_of_lt_pi hik_pos hik_lt)
    · rw [hdet_scale_right, hdet_direction]
      exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i)))
        (Real.sin_pos_of_pos_of_lt_pi hkn_pos hkn_lt)
  have hinside_of_circular_between (i k : Fin n)
      (hk : if rayArg i < rayArg (finRotate n i) then
          rayArg i < rayArg k ∧ rayArg k < rayArg (finRotate n i)
        else
          rayArg i < rayArg k ∨ rayArg k < rayArg (finRotate n i)) :
      NormedSpace.normalize (ray k) ∈ openCone i := by
    by_cases hnonwrap : rayArg i < rayArg (finRotate n i)
    · rw [if_pos hnonwrap] at hk
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hnonwrap)]
      have hikeq : Circle.angleDiff (direction i) (direction k) =
          rayArg k - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hk.1)]
      have hkneq : Circle.angleDiff (direction k)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg k := by
        rw [Circle.angleDiff, if_pos (le_of_lt hk.2)]
      apply hinside_of_angleDiff
      · rw [hikeq]
        linarith
      · rw [hikeq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
      · rw [hkneq]
        linarith
      · rw [hkneq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
    · rw [if_neg hnonwrap] at hk
      have hne : direction i ≠ direction (finRotate n i) := by
        intro hsame
        have hs := hsin_pos i
        rw [hsame] at hs
        have hz : Circle.angleDiff (direction (finRotate n i))
            (direction (finRotate n i)) = 0 := by
          simp [Circle.angleDiff]
        rw [hz, Real.sin_zero] at hs
        exact (lt_irrefl 0 hs)
      have hargne : rayArg i ≠ rayArg (finRotate n i) :=
        fun h => hne (Circle.injective_arg h)
      have hwrap : rayArg (finRotate n i) < rayArg i :=
        lt_of_le_of_ne (le_of_not_gt hnonwrap) hargne.symm
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          2 * Real.pi + rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_neg (not_le.mpr hwrap)]
      rcases hk with htail | hhead
      · have hikeq : Circle.angleDiff (direction i) (direction k) =
            rayArg k - rayArg i := by
          rw [Circle.angleDiff, if_pos (le_of_lt htail)]
        have hkneq : Circle.angleDiff (direction k)
            (direction (finRotate n i)) =
            2 * Real.pi + rayArg (finRotate n i) - rayArg k := by
          rw [Circle.angleDiff, if_neg (not_le.mpr (lt_trans hwrap htail))]
        have hik : i ≠ k := fun h => by subst k; exact (lt_irrefl _ htail)
        have hkn : k ≠ finRotate n i := fun h => by
          subst k
          exact (lt_irrefl _ (lt_trans hwrap htail))
        have hki_ne : direction i ≠ direction k := fun h =>
          hik (hdirection_injective h)
        have hkn_ne : direction k ≠ direction (finRotate n i) := fun h =>
          hkn (hdirection_injective h)
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hinside_of_angleDiff
        · exact Circle.angleDiff_pos hki_ne
        · rw [hikeq]
          have hkpi := Complex.arg_le_pi ((direction k : Circle) : ℂ)
          have hnpi := Complex.neg_pi_lt_arg
            ((direction (finRotate n i) : Circle) : ℂ)
          linarith
        · exact Circle.angleDiff_pos hkn_ne
        · rw [hkneq]
          linarith
      · have hikeq : Circle.angleDiff (direction i) (direction k) =
            2 * Real.pi + rayArg k - rayArg i := by
          rw [Circle.angleDiff, if_neg (not_le.mpr (lt_trans hhead hwrap))]
        have hkneq : Circle.angleDiff (direction k)
            (direction (finRotate n i)) =
            rayArg (finRotate n i) - rayArg k := by
          rw [Circle.angleDiff, if_pos (le_of_lt hhead)]
        have hik : i ≠ k := fun h => by
          subst k
          exact (lt_irrefl _ (lt_trans hhead hwrap))
        have hkn : k ≠ finRotate n i := fun h => by
          subst k
          exact (lt_irrefl _ hhead)
        have hki_ne : direction i ≠ direction k := fun h =>
          hik (hdirection_injective h)
        have hkn_ne : direction k ≠ direction (finRotate n i) := fun h =>
          hkn (hdirection_injective h)
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hinside_of_angleDiff
        · exact Circle.angleDiff_pos hki_ne
        · rw [hikeq]
          linarith
        · exact Circle.angleDiff_pos hkn_ne
        · rw [hkneq]
          have hipi := Complex.arg_le_pi ((direction i : Circle) : ℂ)
          have hkpi := Complex.neg_pi_lt_arg ((direction k : Circle) : ℂ)
          linarith
  let bad : Fin n → Prop := fun i =>
    ¬rayArg i < rayArg (finRotate n i)
  have hbad_max (i : Fin n) (hi : bad i) (k : Fin n) :
      rayArg k ≤ rayArg i := by
    by_contra hle
    have hiklt : rayArg i < rayArg k := lt_of_not_ge hle
    have hik : i ≠ k := fun h => by subst k; exact (lt_irrefl _ hiklt)
    have hins := hinside_of_circular_between i k (by
      rw [if_neg hi]
      exact Or.inl hiklt)
    exact hno_ray_inside i k hik hins
  have hbad_min (i : Fin n) (hi : bad i) (k : Fin n) :
      rayArg (finRotate n i) ≤ rayArg k := by
    by_contra hle
    have hklt : rayArg k < rayArg (finRotate n i) := lt_of_not_ge hle
    have hik : i ≠ k := fun h => by
      subst k
      exact hi hklt
    have hins := hinside_of_circular_between i k (by
      rw [if_neg hi]
      exact Or.inr hklt)
    exact hno_ray_inside i k hik hins
  have hbad_unique (i j : Fin n) (hi : bad i) (hj : bad j) : i = j := by
    apply hrayArg_injective
    exact le_antisymm (hbad_max j hj i) (hbad_max i hi j)
  have hnpos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  have honeval : ((1 : Fin n) : ℕ) = 1 := by
    change 1 % n = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  have huniv_nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
  obtain ⟨r, hrmem, hrmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) rayArg
      huniv_nonempty
  have hrbad : bad r := by
    intro hlt
    exact (not_lt_of_ge (hrmax (finRotate n r) (Finset.mem_univ _))) hlt
  let s : Fin n := finRotate n r
  let f : Fin n → Fin n := fun q => finCycle s q
  have hstep (q : ℕ) (hq : q + 1 < n) :
      f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩) := by
    change (⟨q + 1, hq⟩ : Fin n) + s =
      finRotate n ((⟨q, by omega⟩ : Fin n) + s)
    rw [finRotate_apply]
    have hsucc : (⟨q + 1, hq⟩ : Fin n) =
        (⟨q, by omega⟩ : Fin n) + 1 := by
      apply Fin.ext
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hq]
    rw [hsucc]
    abel
  have hnobad (q : ℕ) (hq : q + 1 < n) :
      ¬bad (f ⟨q, by omega⟩) := by
    intro hqbad
    have heq : f ⟨q, by omega⟩ = r :=
      hbad_unique _ _ hqbad hrbad
    have hs : s = r + 1 := by
      simp only [s, finRotate_apply]
    have hcalc : ((⟨q, by omega⟩ : Fin n) + 1) + r = r := by
      calc
        ((⟨q, by omega⟩ : Fin n) + 1) + r =
            (⟨q, by omega⟩ : Fin n) + (r + 1) := by abel
        _ = (⟨q, by omega⟩ : Fin n) + s := by rw [← hs]
        _ = f ⟨q, by omega⟩ := rfl
        _ = r := heq
    have hzero : (⟨q, by omega⟩ : Fin n) + 1 = 0 := by
      apply add_right_cancel (b := r)
      simpa using hcalc
    have hval := congrArg Fin.val hzero
    simp only [Fin.add_def, Fin.val_mk, Fin.val_zero] at hval
    rw [honeval] at hval
    rw [Nat.mod_eq_of_lt hq] at hval
    omega
  have harg_step (q : ℕ) (hq : q + 1 < n) :
      rayArg (f ⟨q, by omega⟩) < rayArg (f ⟨q + 1, hq⟩) := by
    rw [hstep q hq]
    exact Classical.not_not.mp (hnobad q hq)
  have harg_linear (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
      rayArg (f ⟨a, ha⟩) < rayArg (f ⟨b, hb⟩) := by
    induction b generalizing a with
    | zero => omega
    | succ b ih =>
        by_cases heq : a = b
        · subst a
          exact harg_step b hb
        · have hab' : a < b := by omega
          exact lt_trans (ih a ha (by omega) hab') (harg_step b hb)
  have hfPow (p : Fin n) : ((finRotate n) ^ s.val) p = f p := by
    change ((finRotate n)^[s.val]) p = f p
    rw [← finCycle_eq_finRotate_iterate]
  have honeTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      rayArg (((finRotate n) ^ cut) p) <
        rayArg (((finRotate n) ^ cut) q) := by
    refine ⟨s.val, ?_⟩
    intro p q hpq
    rw [hfPow p, hfPow q]
    exact harg_linear p.val q.val p.isLt q.isLt hpq
  let vectorDirection (x : E) (hx : x ≠ 0) : Circle :=
    ⟨planeComplex (NormedSpace.normalize x), by
      change planeComplex (NormedSpace.normalize x) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize hx⟩
  have hvectorDirection_ray (i : Fin n) :
      vectorDirection (ray i) (hray_ne i) = direction i := by
    rfl
  have hdet_vectorDirection (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
      PlanarArea.det2 (NormedSpace.normalize u)
          (NormedSpace.normalize v) =
        Real.sin (Circle.angleDiff (vectorDirection u hu)
          (vectorDirection v hv)) := by
    rw [hplaneComplex_det]
    change
      (star ((((vectorDirection u hu : Circle) : ℂ))) *
        (((vectorDirection v hv : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hnormalized_in_openCone_of_angleDiff (i : Fin n) (x : E)
      (hx : x ≠ 0)
      (hix_pos : 0 < Circle.angleDiff (direction i)
        (vectorDirection x hx))
      (hix_lt : Circle.angleDiff (direction i)
        (vectorDirection x hx) < Real.pi)
      (hxn_pos : 0 < Circle.angleDiff (vectorDirection x hx)
        (direction (finRotate n i)))
      (hxn_lt : Circle.angleDiff (vectorDirection x hx)
        (direction (finRotate n i)) < Real.pi) :
      NormedSpace.normalize x ∈ openCone i := by
    change 0 < PlanarArea.det2 (ray i) (NormedSpace.normalize x) ∧
      0 < PlanarArea.det2 (NormedSpace.normalize x)
        (ray (finRotate n i))
    constructor
    · rw [hdet_scale_left,
        hdet_vectorDirection (ray i) x (hray_ne i) hx,
        hvectorDirection_ray]
      exact mul_pos (norm_pos_iff.mpr (hray_ne i))
        (Real.sin_pos_of_pos_of_lt_pi hix_pos hix_lt)
    · rw [hdet_scale_right,
        hdet_vectorDirection x (ray (finRotate n i)) hx
          (hray_ne (finRotate n i)),
        hvectorDirection_ray]
      exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i)))
        (Real.sin_pos_of_pos_of_lt_pi hxn_pos hxn_lt)
  have hnormalized_in_openCone_of_circular_between (i : Fin n) (x : E)
      (hx : x ≠ 0)
      (hbetween :
        let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
        if rayArg i < rayArg (finRotate n i) then
          rayArg i < xArg ∧ xArg < rayArg (finRotate n i)
        else
          rayArg i < xArg ∨ xArg < rayArg (finRotate n i)) :
      NormedSpace.normalize x ∈ openCone i := by
    let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
    change (if rayArg i < rayArg (finRotate n i) then
        rayArg i < xArg ∧ xArg < rayArg (finRotate n i)
      else rayArg i < xArg ∨ xArg < rayArg (finRotate n i)) at hbetween
    by_cases hnonwrap : rayArg i < rayArg (finRotate n i)
    · rw [if_pos hnonwrap] at hbetween
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hnonwrap)]
      have hixeq : Circle.angleDiff (direction i)
          (vectorDirection x hx) = xArg - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hbetween.1)]
      have hxneq : Circle.angleDiff (vectorDirection x hx)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - xArg := by
        rw [Circle.angleDiff, if_pos (le_of_lt hbetween.2)]
      apply hnormalized_in_openCone_of_angleDiff i x hx
      · rw [hixeq]
        linarith
      · rw [hixeq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
      · rw [hxneq]
        linarith
      · rw [hxneq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
    · rw [if_neg hnonwrap] at hbetween
      have hne : direction i ≠ direction (finRotate n i) := by
        intro hsame
        have hs := hsin_pos i
        rw [hsame] at hs
        have hz : Circle.angleDiff (direction (finRotate n i))
            (direction (finRotate n i)) = 0 := by
          simp [Circle.angleDiff]
        rw [hz, Real.sin_zero] at hs
        exact (lt_irrefl 0 hs)
      have hargne : rayArg i ≠ rayArg (finRotate n i) :=
        fun h => hne (Circle.injective_arg h)
      have hwrap : rayArg (finRotate n i) < rayArg i :=
        lt_of_le_of_ne (le_of_not_gt hnonwrap) hargne.symm
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          2 * Real.pi + rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_neg (not_le.mpr hwrap)]
      rcases hbetween with htail | hhead
      · have hixeq : Circle.angleDiff (direction i)
            (vectorDirection x hx) = xArg - rayArg i := by
          rw [Circle.angleDiff, if_pos (le_of_lt htail)]
        have hxneq : Circle.angleDiff (vectorDirection x hx)
            (direction (finRotate n i)) =
            2 * Real.pi + rayArg (finRotate n i) - xArg := by
          rw [Circle.angleDiff,
            if_neg (not_le.mpr (lt_trans hwrap htail))]
        have hix_ne : direction i ≠ vectorDirection x hx := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change rayArg i = xArg at heqArg
          linarith
        have hxn_ne : vectorDirection x hx ≠
            direction (finRotate n i) := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change xArg = rayArg (finRotate n i) at heqArg
          linarith
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hnormalized_in_openCone_of_angleDiff i x hx
        · exact Circle.angleDiff_pos hix_ne
        · rw [hixeq]
          have hxpi := Complex.arg_le_pi
            (((vectorDirection x hx : Circle) : ℂ))
          have hnpi := Complex.neg_pi_lt_arg
            (((direction (finRotate n i) : Circle) : ℂ))
          linarith
        · exact Circle.angleDiff_pos hxn_ne
        · rw [hxneq]
          linarith
      · have hixeq : Circle.angleDiff (direction i)
            (vectorDirection x hx) =
            2 * Real.pi + xArg - rayArg i := by
          rw [Circle.angleDiff,
            if_neg (not_le.mpr (lt_trans hhead hwrap))]
        have hxneq : Circle.angleDiff (vectorDirection x hx)
            (direction (finRotate n i)) =
            rayArg (finRotate n i) - xArg := by
          rw [Circle.angleDiff, if_pos (le_of_lt hhead)]
        have hix_ne : direction i ≠ vectorDirection x hx := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change rayArg i = xArg at heqArg
          linarith
        have hxn_ne : vectorDirection x hx ≠
            direction (finRotate n i) := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change xArg = rayArg (finRotate n i) at heqArg
          linarith
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hnormalized_in_openCone_of_angleDiff i x hx
        · exact Circle.angleDiff_pos hix_ne
        · rw [hixeq]
          linarith
        · exact Circle.angleDiff_pos hxn_ne
        · rw [hxneq]
          have hipi := Complex.arg_le_pi
            (((direction i : Circle) : ℂ))
          have hxpi := Complex.neg_pi_lt_arg
            (((vectorDirection x hx : Circle) : ℂ))
          linarith
  have hdirection_cover (x : E) (hx : x ≠ 0) :
      (∃ i : Fin n, vectorDirection x hx = direction i) ∨
        ∃ i : Fin n, NormedSpace.normalize x ∈ openCone i := by
    let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
    by_cases heq : ∃ i : Fin n, vectorDirection x hx = direction i
    · exact Or.inl heq
    · right
      have harg_ne (i : Fin n) : xArg ≠ rayArg i := by
        intro h
        apply heq
        refine ⟨i, Circle.injective_arg ?_⟩
        exact h
      by_cases hbelow : xArg < rayArg s
      · exact ⟨r, hnormalized_in_openCone_of_circular_between r x hx (by
          dsimp only
          rw [if_neg hrbad]
          exact Or.inr hbelow)⟩
      · by_cases habove : rayArg r < xArg
        · exact ⟨r, hnormalized_in_openCone_of_circular_between r x hx (by
            dsimp only
            rw [if_neg hrbad]
            exact Or.inl habove)⟩
        · have hsx : rayArg s < xArg :=
            lt_of_le_of_ne (le_of_not_gt hbelow) (harg_ne s).symm
          have hxr : xArg < rayArg r :=
            lt_of_le_of_ne (le_of_not_gt habove) (harg_ne r)
          have hex : ∃ q : ℕ, ∃ hq : q < n,
              xArg < rayArg (f ⟨q, hq⟩) := by
            let q : Fin n := (finCycle s).symm r
            refine ⟨q.val, q.isLt, ?_⟩
            have hq : f q = r := by
              dsimp only [f]
              exact (finCycle s).apply_symm_apply r
            rw [hq]
            exact hxr
          let q : ℕ := Nat.find hex
          obtain ⟨hq_lt, hqarg⟩ := Nat.find_spec hex
          have hqpos : 0 < q := by
            by_contra hq
            have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq
            have hfzero : f ⟨q, hq_lt⟩ = s := by
              have hfin : (⟨q, hq_lt⟩ : Fin n) = ⟨0, hnpos⟩ :=
                Fin.ext hqzero
              rw [hfin]
              simp [f, finCycle]
            rw [hfzero] at hqarg
            exact (not_lt_of_ge hsx.le) hqarg
          let p : ℕ := q - 1
          have hp_lt_q : p < q := by
            dsimp only [p]
            omega
          have hp_lt_n : p < n := lt_trans hp_lt_q hq_lt
          have hprev_not :
              ¬xArg < rayArg (f ⟨p, hp_lt_n⟩) := by
            intro hp
            have hminFind := Nat.find_min hex hp_lt_q
            exact hminFind ⟨hp_lt_n, hp⟩
          have hprev_ne : rayArg (f ⟨p, hp_lt_n⟩) ≠ xArg := by
            intro hp
            apply heq
            refine ⟨f ⟨p, hp_lt_n⟩, ?_⟩
            apply Circle.injective_arg
            exact hp.symm
          have hprev : rayArg (f ⟨p, hp_lt_n⟩) < xArg :=
            lt_of_le_of_ne (le_of_not_gt hprev_not) hprev_ne
          have hp_succ : p + 1 = q := by
            dsimp only [p]
            omega
          have hp_succ_lt : p + 1 < n := by omega
          have hnext : f ⟨q, hq_lt⟩ =
              finRotate n (f ⟨p, hp_lt_n⟩) := by
            have hfin : (⟨q, hq_lt⟩ : Fin n) =
                ⟨p + 1, hp_succ_lt⟩ := Fin.ext hp_succ.symm
            rw [hfin]
            exact hstep p hp_succ_lt
          refine ⟨f ⟨p, hp_lt_n⟩,
            hnormalized_in_openCone_of_circular_between
              (f ⟨p, hp_lt_n⟩) x hx ?_⟩
          dsimp only
          have hnonwrap : rayArg (f ⟨p, hp_lt_n⟩) <
              rayArg (finRotate n (f ⟨p, hp_lt_n⟩)) :=
            Classical.not_not.mp (hnobad p hp_succ_lt)
          rw [if_pos hnonwrap]
          refine ⟨hprev, ?_⟩
          rw [← hnext]
          exact hqarg
  have hlinear_nonneg_of_rays (g : E →L[ℝ] ℝ)
      (hside : ∀ i : Fin n, 0 ≤ g (ray i)) (x : E) : 0 ≤ g x := by
    by_cases hx : x = 0
    · subst x
      simp
    · rcases hdirection_cover x hx with hray | hcone
      · obtain ⟨i, hi⟩ := hray
        have hcoe := congrArg Subtype.val hi
        change planeComplex (NormedSpace.normalize x) =
          planeComplex (NormedSpace.normalize (ray i)) at hcoe
        have hnormeq : NormedSpace.normalize x =
            NormedSpace.normalize (ray i) := planeComplex.injective hcoe
        have hgRay : g (ray i) =
            ‖ray i‖ * g (NormedSpace.normalize (ray i)) := by
          calc
            g (ray i) = g (‖ray i‖ • NormedSpace.normalize (ray i)) :=
              congrArg g (NormedSpace.norm_smul_normalize (ray i)).symm
            _ = ‖ray i‖ * g (NormedSpace.normalize (ray i)) := by
              simpa only [smul_eq_mul] using
                g.map_smul (‖ray i‖) (NormedSpace.normalize (ray i))
        have hgNorm : 0 ≤ g (NormedSpace.normalize (ray i)) := by
          have hnormpos : 0 < ‖ray i‖ := norm_pos_iff.mpr (hray_ne i)
          nlinarith [hside i]
        have hgX : g x = ‖x‖ * g (NormedSpace.normalize x) := by
          calc
            g x = g (‖x‖ • NormedSpace.normalize x) :=
              congrArg g (NormedSpace.norm_smul_normalize x).symm
            _ = ‖x‖ * g (NormedSpace.normalize x) := by
              simpa only [smul_eq_mul] using
                g.map_smul ‖x‖ (NormedSpace.normalize x)
        rw [hgX, hnormeq]
        exact mul_nonneg (norm_nonneg x) hgNorm
      · obtain ⟨i, hi⟩ := hcone
        let u : E := ray i
        let v : E := ray (finRotate n i)
        let z : E := NormedSpace.normalize x
        let d : ℝ := PlanarArea.det2 u v
        let a : ℝ := PlanarArea.det2 z v / d
        let b : ℝ := PlanarArea.det2 u z / d
        have hd : 0 < d := by
          simpa only [d, u, v, ray] using hradial i
        have ha : 0 < a := by
          dsimp only [a]
          exact div_pos hi.2 hd
        have hb : 0 < b := by
          dsimp only [b]
          exact div_pos hi.1 hd
        have hrepr : z = a • u + b • v := by
          ext c
          fin_cases c
          · change z 0 = a * u 0 + b * v 0
            dsimp only [a, b]
            field_simp [ne_of_gt hd]
            dsimp only [d]
            simp only [PlanarArea.det2]
            ring
          · change z 1 = a * u 1 + b * v 1
            dsimp only [a, b]
            field_simp [ne_of_gt hd]
            dsimp only [d]
            simp only [PlanarArea.det2]
            ring
        have hgZ : 0 ≤ g z := by
          rw [hrepr]
          simp only [map_add, map_smul]
          exact add_nonneg (mul_nonneg ha.le (hside i))
            (mul_nonneg hb.le (hside (finRotate n i)))
        have hgX : g x = ‖x‖ * g z := by
          calc
            g x = g (‖x‖ • NormedSpace.normalize x) :=
              congrArg g (NormedSpace.norm_smul_normalize x).symm
            _ = ‖x‖ * g z := by simp only [map_smul]; rfl
        rw [hgX]
        exact mul_nonneg (norm_nonneg x) hgZ
  have hno_linear_halfspace (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
      (hside : ∀ i : Fin n, 0 ≤ g (ray i)) : False := by
    apply hg
    apply ContinuousLinearMap.ext
    intro x
    have hx := hlinear_nonneg_of_rays g hside x
    have hnx := hlinear_nonneg_of_rays g hside (-x)
    simp only [map_neg] at hnx
    simp only [zero_apply]
    linarith
  let K : Set E := convexHull ℝ (Set.range F.vertices)
  have hKconvex : Convex ℝ K := by
    exact convex_convexHull ℝ _
  have hKcompact : IsCompact K := by
    exact (Set.finite_range F.vertices).isCompact_convexHull ℝ
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hvertexK (i : Fin n) : F i ∈ K := by
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hoK : o ∈ K := by
    by_contra ho
    obtain ⟨g, u, hgo, hsep⟩ :=
      geometric_hahn_banach_point_closed hKconvex hKclosed ho
    have hg : g ≠ 0 := by
      intro hg
      have hs := hsep (F ⟨0, hnpos⟩) (hvertexK ⟨0, hnpos⟩)
      rw [hg] at hgo hs
      simp only [zero_apply] at hgo hs
      linarith
    have hside (i : Fin n) : 0 ≤ g (ray i) := by
      have hs := hsep (F i) (hvertexK i)
      have hmap : g (ray i) = g (F i) - g o := by
        dsimp only [ray]
        simp
      rw [hmap]
      linarith
    exact hno_linear_halfspace g hg hside
  let i₀ : Fin n := ⟨0, hnpos⟩
  let i₁ : Fin n := finRotate n i₀
  have hnotcol : ¬Collinear ℝ ({o, F i₀, F i₁} : Set E) := by
    intro hcol
    rcases (collinear_iff_of_mem
      (by simp : o ∈ ({o, F i₀, F i₁} : Set E))).mp hcol with ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (F i₀) (by simp)
    obtain ⟨b, hb⟩ := hv (F i₁) (by simp)
    have hai : F i₀ - o = a • v := by
      rw [ha]
      simp [vadd_eq_add]
    have hbi : F i₁ - o = b • v := by
      rw [hb]
      simp [vadd_eq_add]
    have hdet := hradial i₀
    change 0 < PlanarArea.det2 (F i₀ - o) (F i₁ - o) at hdet
    rw [hai, hbi] at hdet
    have hz : PlanarArea.det2 (a • v) (b • v) = 0 := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hz] at hdet
    exact (lt_irrefl 0 hdet)
  have hAI : AffineIndependent ℝ ![o, F i₀, F i₁] :=
    affineIndependent_iff_not_collinear_set.mpr hnotcol
  have hspanTriple :
      affineSpan ℝ ({o, F i₀, F i₁} : Set E) = ⊤ := by
    have hspanRange : affineSpan ℝ (Set.range ![o, F i₀, F i₁]) = ⊤ :=
      (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
        simp [finrank_euclideanSpace])
    have hrange : Set.range ![o, F i₀, F i₁] =
        ({o, F i₀, F i₁} : Set E) := by
      ext x
      simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
        or_false]
    rw [hrange] at hspanRange
    exact hspanRange
  have hspanRange : affineSpan ℝ (Set.range F.vertices) = ⊤ := by
    have hoAff : o ∈ affineSpan ℝ (Set.range F.vertices) :=
      convexHull_subset_affineSpan (Set.range F.vertices) hoK
    have hsubset : ({o, F i₀, F i₁} : Set E) ⊆
        affineSpan ℝ (Set.range F.vertices) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hoAff
      · exact subset_affineSpan ℝ _ ⟨i₀, rfl⟩
      · exact subset_affineSpan ℝ _ ⟨i₁, rfl⟩
    apply top_unique
    rw [← hspanTriple]
    exact affineSpan_le.2 hsubset
  have hKspan : affineSpan ℝ K = ⊤ := by
    dsimp only [K]
    rw [affineSpan_convexHull]
    exact hspanRange
  have hKint : (interior K).Nonempty :=
    (hKconvex.interior_nonempty_iff_affineSpan_eq_top).2 hKspan
  have hoKint : o ∈ interior K := by
    by_contra hoInt
    obtain ⟨g, hg, hsep⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point
        hKconvex hoInt hKint
    apply hno_linear_halfspace (-g) (neg_ne_zero.mpr hg)
    intro i
    have hs := hsep (F i) (hvertexK i)
    have hmap : g (ray i) = g (F i) - g o := by
      dsimp only [ray]
      simp
    simp only [ContinuousLinearMap.neg_apply]
    rw [hmap]
    linarith
  obtain ⟨xExtreme, hxExtreme⟩ :=
    hKcompact.extremePoints_nonempty
      (show K.Nonempty from ⟨o, interior_subset hoKint⟩)
  obtain ⟨extremeIndex, hextremeIndex⟩ :
      ∃ i : Fin n, F i = xExtreme := by
    have hxExtreme' : xExtreme ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
      simpa only [K] using hxExtreme
    have hxRange : xExtreme ∈ Set.range F.vertices :=
      (extremePoints_convexHull_subset :
        extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) ⊆
          Set.range F.vertices) hxExtreme'
    exact hxRange
  have hExtremeIndex :
      F extremeIndex ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    rw [hextremeIndex]
    simpa only [K] using hxExtreme
  let blockCut : ℕ := extremeIndex.val
  let source : List (Fin n) := (List.finRange n).rotate blockCut
  have hsource_ne : source ≠ [] := by
    simp [source, Nat.ne_of_gt hnpos]
  have hsource_head : source.head hsource_ne = extremeIndex := by
    rw [List.head_eq_getElem_zero hsource_ne]
    apply Fin.ext
    simp only [source, blockCut, List.getElem_rotate, List.length_finRange,
      List.getElem_finRange, Fin.val_cast, Fin.val_zero, zero_add]
    exact Nat.mod_eq_of_lt extremeIndex.isLt
  let isExtreme : Fin n → Bool := fun i =>
    decide (F i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices)))
  have hmark (i : Fin n) : isExtreme i = true ↔
      F i ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    simp only [isExtreme, decide_eq_true_eq]
  have hsource_cover (i : Fin n) : i ∈ source := by
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact (List.Perm.mem_iff (List.rotate_perm (List.finRange n) blockCut)).2 hi
  have hsource_marked : isExtreme (source.head hsource_ne) = true := by
    rw [hsource_head]
    exact (hmark extremeIndex).2 hExtremeIndex
  let blocks : List (List (Fin n)) :=
    source.splitBy (fun _ y => !isExtreme y)
  have hblocks_nil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy (fun _ y => !isExtreme y) source
  let P : Polygon E blocks.length :=
    B99PackagingScratch.blockHeadPolygon F blocks hblocks_nil
  have hPRange : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
    simpa only [P, blocks] using
      (B99PackagingScratch.range_blockHeadPolygon_splitBy_eq_extremePoints
        F isExtreme source hsource_ne hsource_cover hsource_marked hmark)
  have hPHull : convexHull ℝ (Set.range P.vertices) = K := by
    simpa only [K] using
      (B99PackagingScratch.convexHull_eq_of_range_eq_extremePoints F P hPRange)
  have hPInjective : Function.Injective P.vertices := by
    apply B99PackagingScratch.blockHeadPolygon_injective_of_flatten_nodup
      F blocks hblocks_nil hF.2.1
    simpa only [blocks, source] using
      (B99PackagingScratch.flatten_splitBy_finRange_rotate_nodup blockCut
        (fun _ y => !isExtreme y))
  have hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    exact hoKint
  have hPExtremeSelf : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    simpa only [K] using hPRange
  have hPcard : 3 ≤ blocks.length := by
    apply B99PackagingScratch.three_le_of_interior_convexHull_range_nonempty P
    exact ⟨o, hPInterior⟩
  have hflatten : blocks.flatten = (List.finRange n).rotate blockCut := by
    simpa only [blocks, source] using
      (List.flatten_splitBy (fun _ y => !isExtreme y)
        ((List.finRange n).rotate blockCut))
  have hwithin : ∀ block ∈ blocks,
      block.IsChain fun i j => finRotate n i = j := by
    intro block hblock
    apply B99PackagingScratch.isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos blockCut (fun _ y => !isExtreme y)
    simpa only [blocks, source] using hblock
  have hcyclic : ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (by
          intro hnil
          exact hblocks_nil (hnil ▸ List.get_mem blocks i))) =
        (blocks.get (finRotate blocks.length i)).head
          (by
            intro hnil
            exact hblocks_nil
              (hnil ▸ List.get_mem blocks (finRotate blocks.length i))) := by
    simpa only [blocks, source] using
      (B99PackagingScratch.splitBy_finRange_rotate_cyclicBoundary
        hnpos blockCut (fun _ y => !isExtreme y))
  have hPEdges : List.ofFn (edgeVec P) =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
    simpa only [P] using
      (B99PackagingScratch.ofFn_edgeVec_blockHeadPolygon_eq_blockSums
        F blocks hblocks_nil hwithin hcyclic)
  have hPArea :
      (closedWalkOfPolygon P).companionArea
          (Equiv.refl (Fin blocks.length)) = hullArea F := by
    exact B99PackagingScratch.companionArea_closedWalkOfPolygon_refl_eq_hullArea
      F P (by omega) hPHull
  letI : NeZero blocks.length := ⟨by omega⟩
  have hPnext_ne (i : Fin blocks.length) :
      finRotate blocks.length i ≠ i := by
    have hnegOneEqLast : (-1 : Fin blocks.length) =
        ⟨blocks.length - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < blocks.length)]
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate blocks.length (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hnegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = blocks.length - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  have hPStrictRadial_of_support
      (hSupportP : ∀ i r : Fin blocks.length,
        0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)) :
      ∀ i : Fin blocks.length,
        0 < PlanarArea.det2 (P i - o)
          (P (finRotate blocks.length i) - o) := by
    intro i
    let e : E := edgeVec P i
    let N : E := !₂[e 1, -e 0]
    let g : StrongDual ℝ E := innerSL ℝ N
    have hedge_ne : e ≠ 0 := by
      dsimp only [e, edgeVec]
      apply sub_ne_zero.mpr
      intro hEq
      exact hPnext_ne i (hPInjective hEq)
    have hNne : N ≠ 0 := by
      intro h
      have h0 := congrArg (fun z : E => z 0) h
      have h1 := congrArg (fun z : E => z 1) h
      simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
      apply hedge_ne
      ext q
      fin_cases q
      · exact neg_eq_zero.mp h1
      · exact h0
    have hg (x : E) : g x = PlanarArea.det2 x e := by
      dsimp only [g]
      simp only [innerSL_apply_apply]
      simp only [N, PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Real.inner_apply]
      ring
    have hvertexSide (r : Fin blocks.length) : g (P r) ≤ g (P i) := by
      have hs := hSupportP i r
      rw [hg, hg]
      dsimp only [e, edgeVec] at hs ⊢
      simp only [PlanarArea.det2, PiLp.sub_apply] at hs ⊢
      nlinarith
    have hside (x : E)
        (hx : x ∈ convexHull ℝ (Set.range P.vertices)) :
        g x ≤ g (P i) := by
      have hsubset : Set.range P.vertices ⊆ {y | g y ≤ g (P i)} := by
        rintro y ⟨r, rfl⟩
        exact hvertexSide r
      have hhalfspace : Convex ℝ {y : E | g y ≤ g (P i)} :=
        convex_halfSpace_le (.mk g.map_add g.map_smul) _
      exact (convexHull_min hsubset hhalfspace) hx
    have hstrict : g o < g (P i) := by
      have hoi := hside o (interior_subset hPInterior)
      apply lt_of_le_of_ne hoi
      intro heq
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp isOpen_interior o hPInterior
      have hNnorm : 0 < ‖N‖ := norm_pos_iff.mpr hNne
      let t : ℝ := ε / (2 * ‖N‖)
      have ht : 0 < t := by
        dsimp only [t]
        positivity
      let y : E := o + t • N
      have hyball : y ∈ Metric.ball o ε := by
        rw [Metric.mem_ball]
        change dist (o + t • N) o < ε
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
        dsimp only [t]
        field_simp
        nlinarith
      have hyHull : y ∈ convexHull ℝ (Set.range P.vertices) :=
        interior_subset (hball hyball)
      have hySide := hside y hyHull
      have hgNpos : 0 < g N := by
        dsimp only [g]
        rw [innerSL_apply_apply]
        exact real_inner_self_pos.mpr hNne
      have hgy : g y = g o + t * g N := by
        dsimp only [y]
        simp only [map_add, map_smul]
        rfl
      rw [hgy] at hySide
      nlinarith
    have hdetPE : 0 < PlanarArea.det2 (P i - o) e := by
      rw [hg, hg] at hstrict
      simp only [PlanarArea.det2, PiLp.sub_apply] at hstrict ⊢
      nlinarith
    have heq :
        PlanarArea.det2 (P i - o)
            (P (finRotate blocks.length i) - o) =
          PlanarArea.det2 (P i - o) e := by
      dsimp only [e, edgeVec]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [heq]
    exact hdetPE
  let radialValue : E → ℝ := fun x =>
    Complex.arg
      (Complex.orthonormalBasisOneI.repr.symm
        (NormedSpace.normalize (x - o)))
  have hradialValue_F (i : Fin n) : radialValue (F i) = rayArg i := by
    rfl
  have hSourceOneTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      radialValue (F (((finRotate n) ^ cut) p)) <
        radialValue (F (((finRotate n) ^ cut) q)) := by
    obtain ⟨turnCut, hturn⟩ := honeTurn
    refine ⟨turnCut, ?_⟩
    intro p q hpq
    simpa only [hradialValue_F] using hturn p q hpq
  have hPoneTurnValue : ∃ cut : ℕ,
      ∀ p q : Fin blocks.length, p < q →
        radialValue (P (((finRotate blocks.length) ^ cut) p)) <
          radialValue (P (((finRotate blocks.length) ^ cut) q)) := by
    simpa only [P, blocks, source] using
      (b99BlockHeadPolygonOneTurnOfSourceOneTurn hnpos F radialValue
        blockCut (fun _ y => !isExtreme y) hSourceOneTurn)
  have hPoneTurn :
      (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
          Complex.orthonormalBasisOneI.repr.symm
        let radialArg : Fin blocks.length → ℝ := fun i =>
          Complex.arg
            (planeComplex (NormedSpace.normalize (P i - o)))
        ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
          radialArg (((finRotate blocks.length) ^ cut) p) <
            radialArg (((finRotate blocks.length) ^ cut) q)) := by
    simpa only [radialValue] using hPoneTurnValue
  have hPSupport : ∀ i r : Fin blocks.length,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i) :=
    extremeOneTurn_chordSupport P o hPcard hPInjective hPExtremeSelf
      hPInterior hPoneTurn
  have hPStrictRadial : ∀ i : Fin blocks.length,
      0 < PlanarArea.det2 (P i - o)
        (P (finRotate blocks.length i) - o) :=
    hPStrictRadial_of_support hPSupport
  have hPSort :
      (closedWalkOfPolygon P).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin blocks.length)) :=
    isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
      P o hPcard hPInjective hPStrictRadial hPSupport
  exact ⟨{
    blocks := blocks
    cut := blockCut
    flatten_eq := hflatten
    hullWalk := closedWalkOfPolygon P
    hullEdges := by
      change List.ofFn (edgeVec P) =
        blocks.map (fun block => (block.map (edgeVec F)).sum)
      exact hPEdges
    hullSort := hPSort
    hullArea_eq := hPArea }⟩

#print axioms strictRadialFan_hullBoundaryBlockCertificate

/-! ## Lower algebra for the specialized virtual reversal wrapper -/

private def b99ListPairDetSum : List E → ℝ
  | [] => 0
  | u :: l => (l.map (PlanarArea.det2 u)).sum + b99ListPairDetSum l

private theorem b99Det2AddLeft (u w v : E) :
    PlanarArea.det2 (u + w) v =
      PlanarArea.det2 u v + PlanarArea.det2 w v := by
  simp only [PlanarArea.det2, PiLp.add_apply]
  ring

private theorem b99Det2AddRight (u v w : E) :
    PlanarArea.det2 u (v + w) =
      PlanarArea.det2 u v + PlanarArea.det2 u w := by
  simp only [PlanarArea.det2, PiLp.add_apply]
  ring

private theorem b99Det2ListSumLeft (l : List E) (v : E) :
    PlanarArea.det2 l.sum v =
      (l.map (fun u => PlanarArea.det2 u v)).sum := by
  induction l with
  | nil => simp [PlanarArea.det2]
  | cons u l ih =>
      rw [List.sum_cons, b99Det2AddLeft, ih]
      rfl

private theorem b99Det2ListSumRight (u : E) (l : List E) :
    PlanarArea.det2 u l.sum = (l.map (PlanarArea.det2 u)).sum := by
  induction l with
  | nil => simp [PlanarArea.det2]
  | cons v l ih =>
      rw [List.sum_cons, b99Det2AddRight, ih]
      rfl

private theorem b99ListPairDetSumAppend (l m : List E) :
    b99ListPairDetSum (l ++ m) =
      b99ListPairDetSum l + b99ListPairDetSum m +
        PlanarArea.det2 l.sum m.sum := by
  induction l with
  | nil => simp [b99ListPairDetSum, PlanarArea.det2]
  | cons u l ih =>
      simp only [List.cons_append, b99ListPairDetSum, List.map_append,
        List.sum_append, List.sum_cons, ih]
      rw [← b99Det2ListSumRight u m, b99Det2AddLeft]
      ring

private theorem b99ListPairDetSumAppendCommOfSumEqZero (l m : List E)
    (h : (l ++ m).sum = 0) :
    b99ListPairDetSum (l ++ m) = b99ListPairDetSum (m ++ l) := by
  rw [b99ListPairDetSumAppend, b99ListPairDetSumAppend]
  have hsum : l.sum + m.sum = 0 := by
    simpa only [List.sum_append] using h
  have hm : m.sum = -l.sum := eq_neg_of_add_eq_zero_right hsum
  rw [hm]
  simp only [PlanarArea.det2, PiLp.neg_apply]
  ring

private theorem b99ListPairDetSumRotateOfSumEqZero (l : List E) (k : ℕ)
    (h : l.sum = 0) :
    b99ListPairDetSum (l.rotate k) = b99ListPairDetSum l := by
  rw [List.rotate_eq_drop_append_take_mod]
  let d := k % l.length
  have hsplit : l.take d ++ l.drop d = l := List.take_append_drop d l
  have hzero : (l.take d ++ l.drop d).sum = 0 := by
    rw [hsplit]
    exact h
  have hcomm := b99ListPairDetSumAppendCommOfSumEqZero
    (l.take d) (l.drop d) hzero
  rw [hsplit] at hcomm
  exact hcomm.symm

private theorem b99ListPairDetSumReverse (l : List E) :
    b99ListPairDetSum l.reverse = -b99ListPairDetSum l := by
  induction l with
  | nil => simp [b99ListPairDetSum]
  | cons u l ih =>
      rw [List.reverse_cons, b99ListPairDetSumAppend]
      simp only [ih, List.sum_reverse, List.sum_singleton, b99ListPairDetSum,
        List.map_nil, List.sum_nil, add_zero]
      have hanti : PlanarArea.det2 l.sum u =
          -PlanarArea.det2 u l.sum := by
        simp only [PlanarArea.det2]
        ring
      rw [hanti, b99Det2ListSumRight]
      ring

private theorem b99SumMapSumEqSumFlatten (blocks : List (List E)) :
    (blocks.map List.sum).sum = blocks.flatten.sum := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons,
        List.sum_append, ih]

private theorem b99SumFlatMapReverse (blocks : List (List E)) :
    (blocks.flatMap List.reverse).sum = blocks.flatten.sum := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.flatMap_cons, List.sum_append, List.sum_reverse,
        List.flatten_cons, ih]

private theorem b99ListPairDetSumBlockReverse (blocks : List (List E)) :
    b99ListPairDetSum blocks.flatten +
        b99ListPairDetSum (blocks.flatMap List.reverse) =
      2 * b99ListPairDetSum (blocks.map List.sum) := by
  induction blocks with
  | nil => simp [b99ListPairDetSum]
  | cons block blocks ih =>
      simp only [List.flatten_cons, List.flatMap_cons, List.map_cons,
        b99ListPairDetSumAppend, b99ListPairDetSumReverse, List.sum_reverse]
      rw [b99SumFlatMapReverse]
      change b99ListPairDetSum block + b99ListPairDetSum blocks.flatten +
          PlanarArea.det2 block.sum blocks.flatten.sum +
          (-b99ListPairDetSum block +
            b99ListPairDetSum (blocks.flatMap List.reverse) +
            PlanarArea.det2 block.sum blocks.flatten.sum) =
        2 * ((List.map (PlanarArea.det2 block.sum)
          (List.map List.sum blocks)).sum +
          b99ListPairDetSum (List.map List.sum blocks))
      rw [← b99Det2ListSumRight block.sum (blocks.map List.sum),
        b99SumMapSumEqSumFlatten]
      linear_combination ih

private theorem b99FlatMapReversePermFlatten {X : Type*}
    (blocks : List (List X)) :
    List.Perm (blocks.flatMap List.reverse) blocks.flatten := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
      simp only [List.flatMap_cons, List.flatten_cons]
      exact (List.reverse_perm block).append ih

private noncomputable def b99BlockReversePerm {n : ℕ}
    (blocks : List (List (Fin n)))
    (hflat : blocks.flatten.Perm (List.finRange n)) :
    Equiv.Perm (Fin n) := by
  let l : List (Fin n) := blocks.flatMap List.reverse
  have hp : l.Perm (List.finRange n) :=
    (b99FlatMapReversePermFlatten blocks).trans hflat
  have hlnd : l.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  have hlall : ∀ i : Fin n, i ∈ l := by
    intro i
    rw [hp.mem_iff]
    exact List.mem_finRange i
  have hllen : l.length = n := hp.length_eq.trans List.length_finRange
  let e : Fin n ≃ Fin l.length := finCongr hllen.symm
  exact e.trans (hlnd.getEquivOfForallMemList l hlall)

private theorem b99OfFnBlockReversePerm {n : ℕ}
    (blocks : List (List (Fin n)))
    (hflat : blocks.flatten.Perm (List.finRange n)) :
    List.ofFn (b99BlockReversePerm blocks hflat) =
      blocks.flatMap List.reverse := by
  let l : List (Fin n) := blocks.flatMap List.reverse
  have hp0 : l.Perm blocks.flatten := b99FlatMapReversePermFlatten blocks
  have hp : l.Perm (List.finRange n) := hp0.trans hflat
  have hlnd : l.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  have hlall : ∀ i : Fin n, i ∈ l := by
    intro i
    rw [hp.mem_iff]
    exact List.mem_finRange i
  have hllen : l.length = n := hp.length_eq.trans List.length_finRange
  let e : Fin n ≃ Fin l.length := finCongr hllen.symm
  change List.ofFn (e.trans (hlnd.getEquivOfForallMemList l hlall)) = l
  have he (i : Fin n) :
      e.trans (hlnd.getEquivOfForallMemList l hlall) i = l.get (e i) := rfl
  apply List.ext_get
  · simp [hllen]
  · intro k hk1 hk2
    rw [List.get_ofFn]
    simp only [he, List.Nodup.getEquivOfForallMemList_apply]
    congr

private theorem b99ListPairDetSumOfFn {n : ℕ} (f : Fin n → E) :
    b99ListPairDetSum (List.ofFn f) =
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j,
        PlanarArea.det2 (f i) (f j) := by
  induction n with
  | zero => simp [b99ListPairDetSum]
  | succ n ih =>
      rw [List.ofFn_succ]
      simp only [b99ListPairDetSum]
      rw [Fin.sum_univ_succ]
      have hzero : (∑ i ∈ Finset.Iio (0 : Fin (n + 1)),
          PlanarArea.det2 (f i) (f 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim
      simp only [hzero, zero_add]
      have hinner (j : Fin n) :
          (∑ i ∈ Finset.Iio j.succ,
              PlanarArea.det2 (f i) (f j.succ)) =
            PlanarArea.det2 (f 0) (f j.succ) +
              ∑ i ∈ Finset.Iio j,
                PlanarArea.det2 (f i.succ) (f j.succ) := by
        have hset : Finset.Iio j.succ =
            insert 0 ((Finset.Iio j).map (Fin.succEmb n)) := by
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp
          · simp
        rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
        congr 1
      simp_rw [hinner]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      rw [ih (fun i => f i.succ), Finset.sum_add_distrib]

private theorem b99ListPairDetSumEdges {m : ℕ} (Q : ClosedWalk m) :
    b99ListPairDetSum (List.ofFn Q.edge) = 2 * Q.signedArea := by
  rw [b99ListPairDetSumOfFn]
  simp only [ClosedWalk.signedArea]
  ring

private theorem b99VertexClosedWalkOfPolygonEqSubZero
    {m : ℕ} (G : Polygon E m) (hm : 0 < m) (i : Fin m) :
    (closedWalkOfPolygon G).vertex i = G i - G ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ m =>
      refine Fin.induction ?_ (fun i ih => ?_) i
      · simp only [ClosedWalk.vertex]
        have hidx : (0 : Fin (m + 1)) = ⟨0, hm⟩ := Fin.ext (by simp)
        rw [hidx, sub_self]
        apply Finset.sum_eq_zero
        intro j hj
        exact (Fin.not_lt_zero j (Finset.mem_Iio.mp hj)).elim
      · have hrotate : finRotate (m + 1) i.castSucc = i.succ := by
          apply Fin.ext
          simp
        calc
          (closedWalkOfPolygon G).vertex i.succ =
              (closedWalkOfPolygon G).vertex
                (finRotate (m + 1) i.castSucc) := by rw [hrotate]
          _ = (closedWalkOfPolygon G).vertex i.castSucc +
                (closedWalkOfPolygon G).edge i.castSucc :=
              (closedWalkOfPolygon G).vertex_finRotate i.castSucc
          _ = (G i.castSucc - G ⟨0, Nat.succ_pos m⟩) +
                (G i.succ - G i.castSucc) := by
              rw [ih]
              simp only [edge_closedWalkOfPolygon, edgeVec, hrotate]
          _ = G i.succ - G ⟨0, Nat.succ_pos m⟩ := by module

private theorem b99SignedAreaClosedWalkOfPolygon {m : ℕ} (G : Polygon E m) :
    (closedWalkOfPolygon G).signedArea = signedArea G := by
  cases m with
  | zero => simp [ClosedWalk.signedArea, signedArea]
  | succ m =>
      let z : Fin (m + 1) := 0
      have hv (i : Fin (m + 1)) :
          (closedWalkOfPolygon G).vertex i = G i - G z := by
        simpa [z] using
          b99VertexClosedWalkOfPolygonEqSubZero G (Nat.succ_pos m) i
      rw [← ClosedWalk.polygon_signedArea_toPolygon]
      simp only [signedArea, ClosedWalk.toPolygon, hv]
      have hterm (i : Fin (m + 1)) :
          PlanarArea.det2 (G i - G z)
              (G (finRotate (m + 1) i) - G z) =
            PlanarArea.det2 (G i) (G (finRotate (m + 1) i)) +
              PlanarArea.det2 (G z) (G i) -
                PlanarArea.det2 (G z) (G (finRotate (m + 1) i)) := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hrotate :
          (∑ i : Fin (m + 1),
            PlanarArea.det2 (G z) (G (finRotate (m + 1) i))) =
              ∑ i : Fin (m + 1), PlanarArea.det2 (G z) (G i) := by
        simpa using Equiv.sum_comp (finRotate (m + 1))
          (fun i : Fin (m + 1) => PlanarArea.det2 (G z) (G i))
      rw [hrotate]
      ring

/-- B12-facing virtual reversal obtained only from the strict radial-fan B99
certificate.  The triangular branch is independent of B99; four or more
vertices use the specialized certificate and the lower block-reversal algebra
above.  General B91 is deliberately not used. -/
theorem exists_virtualHullBlockReversal_of_strictRadialFan {n : ℕ}
    (F : Polygon E n) (o : E) (hF : IsSimplePositiveCycle F)
    (hRadial : ∀ i : Fin n,
      0 < PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hFanAED : Pairwise fun i j : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F i, F (finRotate n i)} : Set E))
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set E))) :
    ∃ τ : Equiv.Perm (Fin n),
      ((closedWalkOfPolygon F).permute τ).signedArea =
        2 * hullArea F - signedArea F := by
  classical
  by_cases hcard : 4 ≤ n
  · let B : HullBoundaryBlockCertificate F :=
      (strictRadialFan_hullBoundaryBlockCertificate
        F o hF hcard hRadial hFanAED).some
    have hflat : B.blocks.flatten.Perm (List.finRange n) := by
      rw [B.flatten_eq]
      exact List.rotate_perm _ _
    let τ : Equiv.Perm (Fin n) := b99BlockReversePerm B.blocks hflat
    let e : Fin n → E := edgeVec F
    let vecBlocks : List (List E) := B.blocks.map (List.map e)
    have heclose : (List.ofFn e).sum = 0 := by
      rw [List.sum_ofFn]
      exact sum_edgeVec_eq_zero F
    have hvecFlatten :
        vecBlocks.flatten = (List.ofFn e).rotate B.cut := by
      calc
        vecBlocks.flatten = B.blocks.flatten.map e := by
          simpa [vecBlocks] using
            (List.map_flatten (L := B.blocks) (f := e)).symm
        _ = ((List.finRange n).rotate B.cut).map e := by rw [B.flatten_eq]
        _ = ((List.finRange n).map e).rotate B.cut :=
          List.map_rotate _ _ _
        _ = (List.ofFn e).rotate B.cut := by rw [List.ofFn_eq_map]
    have hPsource :
        b99ListPairDetSum vecBlocks.flatten =
          2 * (closedWalkOfPolygon F).signedArea := by
      rw [hvecFlatten, b99ListPairDetSumRotateOfSumEqZero _ _ heclose]
      exact b99ListPairDetSumEdges (closedWalkOfPolygon F)
    have hrevMap (sourceBlocks : List (List (Fin n))) :
        (sourceBlocks.flatMap List.reverse).map e =
          (sourceBlocks.map (List.map e)).flatMap List.reverse := by
      induction sourceBlocks with
      | nil => rfl
      | cons block sourceBlocks ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons,
            List.map_reverse, ih]
    have hrevEdges :
        List.ofFn ((closedWalkOfPolygon F).permute τ).edge =
          vecBlocks.flatMap List.reverse := by
      change List.ofFn (fun i => e (τ i)) = _
      calc
        List.ofFn (fun i => e (τ i)) = (List.ofFn τ).map e := by
          simpa [Function.comp_def] using
            (List.map_ofFn (f := τ) (g := e)).symm
        _ = (B.blocks.flatMap List.reverse).map e := by
          rw [b99OfFnBlockReversePerm B.blocks hflat]
        _ = vecBlocks.flatMap List.reverse := by
          simpa [vecBlocks] using hrevMap B.blocks
    have hPreverse :
        b99ListPairDetSum (vecBlocks.flatMap List.reverse) =
          2 * ((closedWalkOfPolygon F).permute τ).signedArea := by
      rw [← hrevEdges]
      exact b99ListPairDetSumEdges ((closedWalkOfPolygon F).permute τ)
    have hsumEdges :
        List.ofFn B.hullWalk.edge = vecBlocks.map List.sum := by
      simpa [vecBlocks, List.map_map, Function.comp_def] using B.hullEdges
    have hPsum :
        b99ListPairDetSum (vecBlocks.map List.sum) =
          2 * B.hullWalk.signedArea := by
      rw [← hsumEdges]
      exact b99ListPairDetSumEdges B.hullWalk
    have hReversalArea :
        ((closedWalkOfPolygon F).permute τ).signedArea + signedArea F =
          2 * B.hullWalk.signedArea := by
      have hblock := b99ListPairDetSumBlockReverse vecBlocks
      rw [hPsource, hPreverse, hPsum] at hblock
      rw [← b99SignedAreaClosedWalkOfPolygon F]
      linarith
    have hHullWalkArea :=
      signedArea_sortedCompanion_eq_companionArea B.hullWalk
        (Equiv.refl (Fin B.blocks.length)) B.hullSort
    have hident :
        B.hullWalk.sortedCompanion (Equiv.refl (Fin B.blocks.length)) =
          B.hullWalk := by
      cases B.hullWalk
      rfl
    rw [hident, B.hullArea_eq] at hHullWalkArea
    refine ⟨τ, ?_⟩
    linarith
  · have hn : n = 3 := by
      have hn3 := hF.1
      omega
    subst n
    let Q : ClosedWalk 3 := closedWalkOfPolygon F
    have hsigned : signedArea F =
        PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) / 2 := by
      simp only [signedArea, Fin.sum_univ_three]
      rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
        show finRotate 3 (1 : Fin 3) = 2 by decide,
        show finRotate 3 (2 : Fin 3) = 0 by decide]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    have hrange : Set.range F.vertices = {F 0, F 1, F 2} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hhull : hullArea F = signedArea F := by
      rw [hullArea, hrange, PlanarArea.volume_convexHull_triangle_toReal,
        hsigned]
      have hdet : 0 < PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) := by
        nlinarith [hF.2.2.2.2]
      rw [abs_of_pos hdet]
    have hQid : Q.permute (Equiv.refl (Fin 3)) = Q := by
      cases Q
      rfl
    refine ⟨Equiv.refl (Fin 3), ?_⟩
    change (Q.permute (Equiv.refl (Fin 3))).signedArea =
      2 * hullArea F - signedArea F
    rw [hQid, b99SignedAreaClosedWalkOfPolygon, hhull]
    ring

#print axioms exists_virtualHullBlockReversal_of_strictRadialFan

/-- Trap-2 nontriviality witness for the theorem's full hypothesis list. -/
example : ∃ (n : ℕ) (F : Polygon E n), IsSimplePositiveCycle F ∧ 4 ≤ n := by
  exact ⟨4, square, square_isSimplePositiveCycle, by norm_num⟩

/-! ## Frozen first geometric core (statement only; not yet used) -/

/-- The source indices whose listed vertices are extreme points of the finite
convex hull, retained in the polygon's literal linear source order. -/
noncomputable def extremeVertexIndices {n : ℕ} (F : Polygon E n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i =>
    F i ∈ extremePoints ℝ (convexHull ℝ (Set.range F.vertices))

/-- The polygon obtained by retaining exactly the extreme listed vertices in
their literal source order.  Its cyclic edge list includes the last-to-first
closing hull chord. -/
noncomputable def extremeBoundaryPolygon {n : ℕ} (F : Polygon E n) :
    Polygon E (extremeVertexIndices F).length :=
  ⟨fun i => F ((extremeVertexIndices F).get i)⟩

/-- Frozen statement of the only topological/geometric order input still
missing from Mathlib: on a positive simple polygonal Jordan boundary, the
extreme vertices retained in source order have cyclically CCW-sorted chord
directions.  The existential rotation inside `IsCyclicCCWEdgeSort` makes the
arbitrary source index `0` harmless.  Collinear non-extreme hull contacts are
discarded by `extremePoints`; no general-position or strict-convexity premise
is added.

This proposition is statement-only and is not used below pending an
independent statement audit. -/
def ExtremeBoundaryCyclicOrderStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsSimplePositiveCycle F → 4 ≤ n →
      (closedWalkOfPolygon (extremeBoundaryPolygon F)).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin (extremeVertexIndices F).length))

@[simp] theorem mem_extremeVertexIndices_iff {n : ℕ} (F : Polygon E n)
    (i : Fin n) :
    i ∈ extremeVertexIndices F ↔
      F i ∈ extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
  classical
  simp [extremeVertexIndices]

theorem extremeVertexIndices_nodup {n : ℕ} (F : Polygon E n) :
    (extremeVertexIndices F).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

theorem range_extremeBoundaryPolygon {n : ℕ} (F : Polygon E n) :
    Set.range (extremeBoundaryPolygon F).vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
  classical
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    change F ((extremeVertexIndices F).get i) ∈ _
    rw [← mem_extremeVertexIndices_iff]
    exact List.get_mem _ _
  · intro hx
    have hxrange : x ∈ Set.range F.vertices :=
      extremePoints_convexHull_subset hx
    rcases hxrange with ⟨i, rfl⟩
    have hi : i ∈ extremeVertexIndices F :=
      (mem_extremeVertexIndices_iff F i).2 hx
    rcases List.mem_iff_get.mp hi with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    change F ((extremeVertexIndices F).get k) = F i
    rw [hk]

theorem convexHull_extremeBoundaryPolygon {n : ℕ} (F : Polygon E n) :
    convexHull ℝ (Set.range (extremeBoundaryPolygon F).vertices) =
      convexHull ℝ (Set.range F.vertices) := by
  rw [range_extremeBoundaryPolygon]
  let C : Set E := convexHull ℝ (Set.range F.vertices)
  have hCcompact : IsCompact C :=
    (Set.finite_range F.vertices).isCompact_convexHull ℝ
  have hCconvex : Convex ℝ C := convex_convexHull ℝ _
  have hextfinite : (extremePoints ℝ C).Finite :=
    (Set.finite_range F.vertices).subset extremePoints_convexHull_subset
  have hkm : closure (convexHull ℝ (extremePoints ℝ C)) = C :=
    closure_convexHull_extremePoints hCcompact hCconvex
  have hclosed : IsClosed (convexHull ℝ (extremePoints ℝ C)) :=
    hextfinite.isClosed_convexHull ℝ
  rw [hclosed.closure_eq] at hkm
  exact hkm

theorem extremeVertexIndices_ne_nil {n : ℕ} (F : Polygon E n) (hn : 0 < n) :
    extremeVertexIndices F ≠ [] := by
  classical
  have hrange : (Set.range F.vertices).Nonempty := by
    exact ⟨F ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
  have hCnonempty : (convexHull ℝ (Set.range F.vertices)).Nonempty :=
    hrange.mono (subset_convexHull ℝ _)
  have hCcompact : IsCompact (convexHull ℝ (Set.range F.vertices)) :=
    (Set.finite_range F.vertices).isCompact_convexHull ℝ
  obtain ⟨x, hx⟩ := hCcompact.extremePoints_nonempty hCnonempty
  have hxrange : x ∈ Set.range F.vertices :=
    extremePoints_convexHull_subset hx
  rcases hxrange with ⟨i, rfl⟩
  have hi : i ∈ extremeVertexIndices F :=
    (mem_extremeVertexIndices_iff F i).2 hx
  exact List.ne_nil_of_mem hi

end MathLab.PolygonRearrangement.B91Scratch
