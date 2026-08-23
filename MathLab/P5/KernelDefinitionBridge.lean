/-
# Kernel-definition bridge for the P5 kernel-deficit theorem

Persisted 2026-08-22 from the statement audit recorded in
`workspace/2026-08-22-P5-c1-kernel-definition-statement-audit.md` (verdict
PASS, no mathematical delta, residual Tier 1/2/3 = 0/0/3).

These declarations answer, *in the kernel rather than in prose*, the
definitional-faithfulness questions a referee asks about `MathLab.P5.c1`:

* `paperKernel` is the paper's literal kernel, written with the `z ∈ F`
  conjunct that `CapUnion.visibilityKernel` omits;
* `lean_eq_paper_of_nonempty` and `kernel_agrees` show the two agree on every
  set the theorem can be applied to, so the vacuous convention
  `visibilityKernel ∅ = univ` is unreachable *from the statement*;
* `c1_paperKernel` proves C1 outright for the paper's definition;
* `hull_identity` / `hullArea_eq_regionHullArea` discharge the paper's
  assertion that a simple polygonal region's convex hull agrees with the
  convex hull of its listed vertices;
* `nonvacuity` exhibits an explicit cycle with region = hull = kernel area
  1/2 at which C1 holds with equality, ruling out the reading in which every
  quantity is null and the theorem is `0 ≤ 0`.

This module is imported by `MathLab.lean`, so a plain `lake build` verifies
it along with everything else the paper claims.  It is nevertheless a strict
leaf of the import DAG: nothing else imports it, so it cannot enter the
dependency closure of `MathLab.P5.c1`, whose axioms and 8,715-job package
target are unchanged by its presence.  It certifies the main statement rather
than contributing to it.  To compile it alone, use
`lake env lean MathLab/P5/KernelDefinitionBridge.lean`.
-/
import MathLab.P5.KernelDeficit

open MeasureTheory Set
noncomputable section
namespace MathLab.P5.KernelDefinitionBridge

open MathLab.PolygonRearrangement
open MathLab.P5 MathLab.P5.CapUnion

/-! ### A. Signatures of record -/

/-! ### B. Point 1 — the membership gap -/

/-- The paper's kernel, written literally with the `z ∈ F` conjunct. -/
def paperKernel (U : Set Point) : Set Point :=
  {z | z ∈ U ∧ ∀ y ∈ U, segment ℝ z y ⊆ U}

/-- B1.  Lean's kernel is always a superset of the paper's. -/
theorem paper_le_lean (U : Set Point) : paperKernel U ⊆ visibilityKernel U :=
  fun _ hz => hz.2

/-- B2.  For NONEMPTY `U` the two definitions coincide: the `z ∈ U` conjunct is
implied, because `z ∈ segment ℝ z y ⊆ U` for any witness `y ∈ U`. -/
theorem lean_eq_paper_of_nonempty {U : Set Point} (hU : U.Nonempty) :
    visibilityKernel U = paperKernel U := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := hU
    exact ⟨hz y hy (left_mem_segment ℝ z y), hz⟩
  · exact fun hz => hz.2

/-- B3.  At `U = ∅` the two definitions genuinely differ. -/
theorem lean_empty : visibilityKernel (∅ : Set Point) = univ := by
  ext z; simp [visibilityKernel]

theorem paper_empty : paperKernel (∅ : Set Point) = ∅ := by
  ext z; simp [paperKernel]

/-- B4.  Direction of the would-be leak: the junk reading `areaReal univ`
is `0`, so an empty region would make the C1 claim TRIVIALLY TRUE (weaker),
never falsely strong. -/
theorem areaReal_univ : areaReal (univ : Set Point) = 0 := by
  simp [areaReal]

/-- B5.  The hypothesis of `c1` forces the region to be nonempty, so B2 applies
to every instance the statement quantifies over.  (Same proof as the private
`enclosedRegion_nonempty` in C1.lean, re-established here independently.) -/
theorem region_nonempty {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    (enclosedRegion F).Nonempty := by
  have hn : 3 ≤ n := hF.1
  refine ⟨F ⟨0, by omega⟩, Or.inl ?_⟩
  rw [Polygon.boundary]
  refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
  exact left_mem_affineSegment ℝ _ _

/-- B6.  **The point-1 verdict, machine-checked.**  On the entire hypothesis
class of `c1`, Lean's `visibilityKernel` IS the paper's `K(F)`. -/
theorem kernel_agrees {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    visibilityKernel (enclosedRegion F) = paperKernel (enclosedRegion F) :=
  lean_eq_paper_of_nonempty (region_nonempty F hF)

/-- B7.  Consequently the paper-literal restatement of C1 is a theorem too. -/
theorem c1_paperKernel {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    2 * areaReal (paperKernel (enclosedRegion F)) * hullArea F ≤
      polygonArea F ^ 2 + areaReal (paperKernel (enclosedRegion F)) * polygonArea F := by
  have h := c1 F hF
  dsimp only at h
  rwa [kernel_agrees F hF] at h

/-! ### C. Point 5 — coefficient, direction, ring-equivalence -/

/-- C1a.  The two forms are equivalent for ALL reals: no positivity,
nonvacuity, or division side condition. -/
theorem forms_equivalent (f k c : ℝ) :
    (2 * k * c ≤ f ^ 2 + k * f) ↔ (2 * k * (c - f) ≤ f * (f - k)) := by
  constructor <;> intro h <;> nlinarith [h]

/-- C1b.  And the deficit form as printed in the paper, `f(f-k) ≥ 2k(c-f)`. -/
theorem forms_equivalent' (f k c : ℝ) :
    (2 * k * c ≤ f ^ 2 + k * f) ↔ (f * (f - k) ≥ 2 * k * (c - f)) := by
  constructor <;> intro h <;> nlinarith [h]

/-! ### D. Point 3 — hull of region vs hull of listed vertices -/

/-- D1.  Easy direction, unconditional: the vertex hull is inside the region
hull, because every listed vertex lies on the boundary. -/
theorem vertexHull_subset_regionHull {n : ℕ} (F : Polygon E n) :
    convexHull ℝ (range F.vertices) ⊆ convexHull ℝ (enclosedRegion F) := by
  apply convexHull_mono
  rintro x ⟨i, rfl⟩
  refine Or.inl ?_
  rw [Polygon.boundary]
  exact mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩

/-! ### E. Trap 2 — is the conclusion a one-liner? -/

-- Each of the following is EXPECTED TO FAIL; they are run one at a time
-- below by uncommenting.  Recorded in the audit document.
-- example {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
--     let K_F := visibilityKernel (enclosedRegion F)
--     2 * areaReal K_F * hullArea F ≤
--       polygonArea F ^ 2 + areaReal K_F * polygonArea F := by
--   dsimp only; positivity


/-! ### G. Trap 2 — a machine-checked NON-VACUITY witness

The hypothesis witness (`triangle`) shows the hypotheses are inhabited, but it
does not show that the *conclusion* is nontrivial: if `enclosedRegion` were
Lebesgue-null for every genuine cycle, `c1` would collapse to `0 ≤ 0`.  The
witness below rules that out without using any sorry-tainted declaration.  It
produces a genuine simple positive cycle whose region is a nondegenerate
triangle, so region area, kernel area and hull area are all strictly positive —
and `c1` holds there with EQUALITY, so the coefficient `2` is not slack. -/

/-- A convex set is its own visibility kernel (nonempty case). -/
theorem visibilityKernel_self_of_convex {K : Set Point} (hKne : K.Nonempty)
    (hKcv : Convex ℝ K) : visibilityKernel K = K := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, hy⟩ := hKne
    exact hx y hy (left_mem_segment ℝ x y)
  · intro x hx y hy
    exact hKcv.segment_subset hx hy

/-- Caps over a convex body from one of its own points are the body. -/
theorem cap_self_of_mem {K : Set Point} (hKcv : Convex ℝ K) {v : Point}
    (hv : v ∈ K) : cap K v = K :=
  subset_antisymm (convexHull_min (insert_subset hv subset_rfl) hKcv) (subset_cap K v)

theorem capUnion_self {K : Set Point} (hKcv : Convex ℝ K) {V : Finset Point}
    (hVne : V.Nonempty) (hVK : (V : Set Point) ⊆ K) : capUnion K V = K := by
  refine subset_antisymm ?_ (body_subset_capUnion hVne)
  intro x hx
  obtain ⟨v, hv, hxv⟩ := mem_capUnion.1 hx
  rwa [cap_self_of_mem hKcv (hVK hv)] at hxv

/-- **NON-VACUITY.**  There is a genuine simple positive polygonal cycle whose
enclosed region, visibility kernel and vertex hull all have area exactly `1/2`,
and at which `c1` holds with equality. -/
theorem nonvacuity :
    ∃ (n : ℕ) (F : Polygon E n), IsSimplePositiveCycle F ∧
      polygonArea F = 1 / 2 ∧
      hullArea F = 1 / 2 ∧
      areaReal (visibilityKernel (enclosedRegion F)) = 1 / 2 ∧
      2 * areaReal (visibilityKernel (enclosedRegion F)) * hullArea F =
        polygonArea F ^ 2 + areaReal (visibilityKernel (enclosedRegion F)) * polygonArea F := by
  classical
  set p0 : Point := !₂[0, 0] with hp0
  set p1 : Point := !₂[1, 0] with hp1
  set p2 : Point := !₂[0, 1] with hp2
  set W : Finset Point := {p0, p1, p2} with hW
  have hWset : (W : Set Point) = ({p0, p1, p2} : Set Point) := by
    simp [hW]
  set K : Set Point := convexHull ℝ (W : Set Point) with hK
  have hKcv : Convex ℝ K := convex_convexHull ℝ _
  have hKcp : IsCompact K := W.finite_toSet.isCompact_convexHull ℝ
  have hWsubK : (W : Set Point) ⊆ K := subset_convexHull ℝ _
  have hKne : K.Nonempty := ⟨p0, hWsubK (by simp [hW])⟩
  have hKpoly : IsPolygonalConvex K := ⟨W, rfl⟩
  have hKvol : volume K = ENNReal.ofReal (1 / 2) := by
    rw [hK, hWset, MathLab.PlanarArea.volume_convexHull_triangle]
    norm_num [MathLab.PlanarArea.det2, hp0, hp1, hp2]
  have hKpos : 0 < volume K := by
    rw [hKvol]; simp
  have hVne : W.Nonempty := ⟨p0, by simp [hW]⟩
  obtain ⟨n, F, hF, hRegion, hHull, -⟩ :=
    exists_capUnion_isSimplePositiveCycle K hKcv hKcp hKne hKpoly hKpos W hVne
      (subset_refl _)
  have hRegK : enclosedRegion F = K := by
    rw [hRegion, capUnion_self hKcv hVne hWsubK]
  have hKerK : visibilityKernel (enclosedRegion F) = K := by
    rw [hRegK, visibilityKernel_self_of_convex hKne hKcv]
  have hhalf : (volume K).toReal = 1 / 2 := by
    rw [hKvol, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨n, F, hF, ?_, ?_, ?_, ?_⟩
  · rw [polygonArea, hRegK, hhalf]
  · rw [hullArea, hHull, ← hK, hhalf]
  · rw [areaReal, hKerK, hhalf]
  · rw [areaReal, hKerK, polygonArea, hRegK, hullArea, hHull, ← hK, hhalf]
    norm_num

#print axioms nonvacuity


/-! ### H. Point 3 — hull of the REGION equals hull of the LISTED VERTICES

The two `private` lemmas of `C1.lean` are copied verbatim (only renamed) so the
identity can be stated here; both are already kernel-checked in the library. -/

/-- Every boundary edge lies in the convex hull of the listed vertices. -/
theorem polygon_boundary_subset_vertexHull_copy {n : ℕ} (F : Polygon E n) :
    F.boundary ℝ ⊆ convexHull ℝ (range F.vertices) := by
  intro x hx
  rw [Polygon.boundary] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  change x ∈ affineSegment ℝ (F i) (F (finRotate n i)) at hi
  rw [affineSegment_eq_segment] at hi
  apply (convex_convexHull ℝ (range F.vertices)).segment_subset _ _ hi
  · exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · exact subset_convexHull ℝ _ ⟨finRotate n i, rfl⟩

/-- Every bounded complementary component of a genuine polygonal boundary lies
in the convex hull of the listed vertices. -/
theorem enclosedRegion_subset_vertexHull_copy {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    enclosedRegion F ⊆ convexHull ℝ (range F.vertices) := by
  let C : Set E := convexHull ℝ (range F.vertices)
  have hCcv : Convex ℝ C := convex_convexHull ℝ _
  have hBsub : F.boundary ℝ ⊆ C := polygon_boundary_subset_vertexHull_copy F
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < 3) hF.1
  let i : Fin n := ⟨0, hn⟩
  let p : E := F i
  have hpC : p ∈ C := subset_convexHull ℝ _ ⟨i, rfl⟩
  intro x hx
  rcases hx with hxB | ⟨_hxNotB, hxBounded⟩
  · exact hBsub hxB
  · by_contra hxC
    let R : Set E := AffineMap.lineMap p x '' Ici (1 : ℝ)
    have hpx : p ≠ x := by
      intro h
      apply hxC
      rw [← h]
      exact hpC
    have hxR : x ∈ R := by
      refine ⟨1, by simp, ?_⟩
      simp
    have hRConnected : IsConnected R := by
      exact isConnected_Ici.image (AffineMap.lineMap p x)
        AffineMap.lineMap_continuous.continuousOn
    have hRSubset : R ⊆ (F.boundary ℝ)ᶜ := by
      rintro z ⟨t, ht, rfl⟩ hzB
      have hzC : AffineMap.lineMap p x t ∈ C := hBsub hzB
      have hw : Wbtw ℝ p x (AffineMap.lineMap p x t) :=
        wbtw_iff_left_eq_or_right_mem_image_Ici.mpr
          (Or.inr ⟨t, ht, rfl⟩)
      exact hxC (hCcv.segment_subset hpC hzC hw.mem_segment)
    have hRNotBounded : ¬ Bornology.IsBounded R := by
      intro hRBounded
      obtain ⟨D, hD⟩ := hRBounded.exists_norm_le
      have hd : 0 < ‖x - p‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hpx.symm)
      let t : ℝ := (|D| + ‖p‖ + 1) / ‖x - p‖ + 1
      have ht : 1 ≤ t := by
        dsimp [t]
        have : 0 ≤ (|D| + ‖p‖ + 1) / ‖x - p‖ := by positivity
        linarith
      have hlineR : AffineMap.lineMap p x t ∈ R := ⟨t, ht, rfl⟩
      have hlineBound := hD (AffineMap.lineMap p x t) hlineR
      have hlineSub : AffineMap.lineMap p x t - p = t • (x - p) := by
        rw [AffineMap.lineMap_apply_module]
        module
      have hnorm := norm_sub_le (AffineMap.lineMap p x t) p
      rw [hlineSub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht)] at hnorm
      have htmul :
          t * ‖x - p‖ = |D| + ‖p‖ + 1 + ‖x - p‖ := by
        dsimp [t]
        field_simp [ne_of_gt hd]
      rw [htmul] at hnorm
      have hle : |D| + ‖p‖ + 1 + ‖x - p‖ ≤ D + ‖p‖ :=
        hnorm.trans (by
          simpa [add_comm] using add_le_add_right hlineBound ‖p‖)
      nlinarith [le_abs_self D, norm_nonneg (x - p)]
    have hRComponent :
        R ⊆ connectedComponentIn (F.boundary ℝ)ᶜ x :=
      hRConnected.isPreconnected.subset_connectedComponentIn hxR hRSubset
    exact hRNotBounded (hxBounded.subset hRComponent)


/-- **Point 3, machine-checked.**  `hullArea F` (hull of the listed vertices) is
exactly the area of `conv F` (hull of the region), so the Lean statement's `C`
is the paper's `C(F) = conv F`. -/
theorem hull_identity {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    convexHull ℝ (enclosedRegion F) = convexHull ℝ (range F.vertices) := by
  refine subset_antisymm ?_ (vertexHull_subset_regionHull F)
  exact convexHull_min (enclosedRegion_subset_vertexHull_copy F hF)
    (convex_convexHull ℝ _)

theorem hullArea_eq_regionHullArea {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) :
    hullArea F = areaReal (convexHull ℝ (enclosedRegion F)) := by
  rw [hullArea, areaReal, hull_identity F hF]

/-- Junk guard inside `enclosedRegion`: Mathlib's `connectedComponentIn s x` is
`∅` (hence bounded!) when `x ∉ s`, so without the `x ∈ boundaryᶜ` conjunct the
region would be all of `E`.  The conjunct is present, so the junk value is
unreachable. -/
example (s : Set Point) (x : Point) (hx : x ∉ s) :
    connectedComponentIn s x = ∅ := connectedComponentIn_eq_empty hx

example : Bornology.IsBounded (∅ : Set Point) := Bornology.isBounded_empty

#print axioms hull_identity
#print axioms hullArea_eq_regionHullArea

/-! ### F. Axiom report -/
#print axioms MathLab.P5.c1
#print axioms MathLab.P5.kernelDeficit_dominates_twice_hullDeficit
#print axioms MathLab.P5.S_zero
#print axioms MathLab.P5.CapUnion.visibilityKernel
#print axioms MathLab.PolygonRearrangement.enclosedRegion
#print axioms kernel_agrees
#print axioms c1_paperKernel
-- Contrast: the shoelace bridge is NOT axiom-clean.
#print axioms MathLab.PolygonRearrangement.signedArea_eq_polygonArea

end MathLab.P5.KernelDefinitionBridge

namespace Audit2
open MathLab.PolygonRearrangement MathLab.P5.CapUnion
end Audit2
