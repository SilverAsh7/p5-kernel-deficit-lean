/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Mathlib

/-!
# Planar area: the triangle formula, and a fan triangulation

Mathlib (v4.33.0) has **no** planar-area API: no shoelace formula, no triangle
area, nothing that evaluates `volume (convexHull ℝ {p₁, …, p_k})` in
`EuclideanSpace ℝ (Fin 2)`.  This file builds the missing base case.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace MathLab.PlanarArea

/-- The ambient plane.  `volume` here is 2-dimensional Lebesgue measure. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Determinant of the 2×2 matrix whose columns are `u` and `v`. -/
def det2 (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The linear endomorphism of the plane attached to a 2×2 matrix. -/
def linOf (M : Matrix (Fin 2) (Fin 2) ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 2)) M

@[simp] theorem linOf_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : E) (i : Fin 2) :
    linOf M p i = ∑ j, M i j * p j := rfl

@[simp] theorem det_linOf (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (linOf M) = M.det := LinearMap.det_toLin _ _

/-- Coordinatewise description of a convex combination in the plane. -/
theorem smul_add_smul_apply (s t : ℝ) (x y : E) (i : Fin 2) :
    (s • x + t • y) i = s * x i + t * y i := by simp

/-! ## The unit square -/

/-- The closed unit square `[0,1]²`. -/
def sq : Set E := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem convex_sq : Convex ℝ sq := by
  rintro x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

theorem volume_sq : volume sq = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → E) ⁻¹' sq = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_preimage, sq, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, Fin.forall_fin_two]
    tauto
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (convex_sq.nullMeasurableSet _), hpre, Real.volume_Icc_pi]
  simp

/-! ## The diagonal is null -/

/-- The diagonal `{p | p 0 = p 1}`, as a submodule, so that
`Measure.addHaar_submodule` applies to it. -/
def diagSub : Submodule ℝ E where
  carrier := {p : E | p 0 = p 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    have ha' : a 0 = a 1 := ha
    have hb' : b 0 = b 1 := hb
    change (a + b) 0 = (a + b) 1
    simp [ha', hb']
  smul_mem' := by
    intro c a ha
    have ha' : a 0 = a 1 := ha
    change (c • a) 0 = (c • a) 1
    simp [ha']

theorem volume_diag : volume {p : E | p 0 = p 1} = 0 := by
  have hne : diagSub ≠ ⊤ := by
    intro h
    have hm : (!₂[(1 : ℝ), 0] : E) ∈ diagSub := by rw [h]; trivial
    have : (1 : ℝ) = 0 := hm
    norm_num at this
  exact Measure.addHaar_submodule volume diagSub hne

/-! ## The base triangle: half of the unit square -/

/-- The lower triangle of the unit square, i.e. `conv {(0,0), (1,0), (1,1)}`. -/
def tri : Set E := {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1}

/-- Its mirror image in the diagonal, i.e. `conv {(0,0), (0,1), (1,1)}`. -/
def tri' : Set E := {p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem convex_tri : Convex ℝ tri := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

theorem convex_tri' : Convex ℝ tri' := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

theorem tri_union_tri' : tri ∪ tri' = sq := by
  ext p
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨by linarith, h2, h0, by linarith⟩
    · exact ⟨h0, by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    rcases le_total (p 1) (p 0) with h | h
    · exact Or.inl ⟨h2, h, h1⟩
    · exact Or.inr ⟨h0, h, h3⟩

theorem tri_inter_tri'_subset_diag : tri ∩ tri' ⊆ {p : E | p 0 = p 1} := by
  rintro p ⟨⟨-, h1, -⟩, ⟨-, h2, -⟩⟩
  exact le_antisymm h2 h1

/-- The coordinate swap has determinant `-1`, hence preserves area. -/
theorem swap_preimage_tri : (linOf !![0, 1; 1, 0] : E → E) ⁻¹' tri = tri' := by
  ext p
  have e0 : (linOf !![(0 : ℝ), 1; 1, 0] p) 0 = p 1 := by
    simp [linOf_apply, Fin.sum_univ_two]
  have e1 : (linOf !![(0 : ℝ), 1; 1, 0] p) 1 = p 0 := by
    simp [linOf_apply, Fin.sum_univ_two]
  simp only [Set.mem_preimage, tri, tri', Set.mem_ofPred_eq, e0, e1]

theorem volume_tri' : volume tri' = volume tri := by
  have hdet : LinearMap.det (linOf !![(0 : ℝ), 1; 1, 0]) ≠ 0 := by
    rw [det_linOf, Matrix.det_fin_two]; norm_num
  rw [← swap_preimage_tri, Measure.addHaar_preimage_linearMap volume hdet, det_linOf,
    Matrix.det_fin_two]
  norm_num

theorem tri_subset_sq : tri ⊆ sq := by
  rw [← tri_union_tri']; exact Set.subset_union_left

theorem volume_tri_ne_top : volume tri ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_sq]; exact ENNReal.one_ne_top)
    (measure_mono tri_subset_sq)

/-- **The base triangle has area `1/2`.**  Proof: it and its mirror image in the
diagonal cover the unit square and meet in a null set. -/
theorem volume_tri : volume tri = ENNReal.ofReal (1 / 2) := by
  have hinter : volume (tri ∩ tri') = 0 :=
    measure_mono_null tri_inter_tri'_subset_diag volume_diag
  have hsum : volume (tri ∪ tri') + volume (tri ∩ tri') = volume tri + volume tri' :=
    measure_union_add_inter₀ tri (convex_tri'.nullMeasurableSet volume)
  rw [tri_union_tri', hinter, volume_sq, volume_tri', add_zero] at hsum
  have hfin := volume_tri_ne_top
  have h2 : (volume tri).toReal + (volume tri).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum.symm
    rwa [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at this
  have h3 : (volume tri).toReal = 1 / 2 := by linarith
  rw [← ENNReal.ofReal_toReal hfin, h3]

/-! ## The base triangle is a convex hull -/

theorem convexHull_base : convexHull ℝ ({0, !₂[1, 0], !₂[1, 1]} : Set E) = tri := by
  refine subset_antisymm (convexHull_min ?_ convex_tri) ?_
  · rintro x (rfl | rfl | rfl)
    · exact ⟨le_refl 0, le_refl 0, zero_le_one⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · rintro p ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1 - p 0, p 0 - p 1, p 1] : Fin 3 → ℝ) i •
        (![0, !₂[1, 0], !₂[1, 1]] : Fin 3 → E) i = p := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    refine hsum ▸ (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-! ## The triangle area formula -/

/-- **Area of a triangle with one vertex at the origin.** -/
theorem volume_convexHull_zero (u v : E) :
    volume (convexHull ℝ ({0, u, v} : Set E)) = ENNReal.ofReal (|det2 u v| / 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, v 0 - u 0; u 1, v 1 - u 1] with hM
  have hL0 : linOf M 0 = 0 := map_zero _
  have hL1 : linOf M !₂[1, 0] = u := by
    ext i; fin_cases i <;> simp [hM, linOf_apply, Fin.sum_univ_two]
  have hL2 : linOf M !₂[1, 1] = v := by
    ext i; fin_cases i <;> simp [hM, linOf_apply, Fin.sum_univ_two]
  have himg : (linOf M) '' ({0, !₂[1, 0], !₂[1, 1]} : Set E) = {0, u, v} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hL0, hL1, hL2]
  have hdet : LinearMap.det (linOf M) = det2 u v := by
    rw [det_linOf, hM, Matrix.det_fin_two_of, det2]
    ring
  rw [← himg, ← LinearMap.image_convexHull, convexHull_base,
    Measure.addHaar_image_linearMap, volume_tri, hdet,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- **The triangle area formula.**  For any three points of the plane,

  `|conv {a, b, c}| = |det (b − a, c − a)| / 2`.

No nondegeneracy hypothesis: for collinear `a, b, c` the determinant vanishes
and both sides are `0` (see `volume_convexHull_triangle_degenerate`). -/
theorem volume_convexHull_triangle (a b c : E) :
    volume (convexHull ℝ ({a, b, c} : Set E)) = ENNReal.ofReal (|det2 (b - a) (c - a)| / 2) := by
  have hset : ({a, b, c} : Set E) = a +ᵥ ({0, b - a, c - a} : Set E) := by
    rw [← Set.image_vadd]; simp [Set.image_insert_eq]
  rw [hset, convexHull_vadd, measure_vadd, volume_convexHull_zero]

/-- The same, with the determinant written out in coordinates. -/
theorem volume_convexHull_triangle_coord (a b c : E) :
    volume (convexHull ℝ ({a, b, c} : Set E)) =
      ENNReal.ofReal (|(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)| / 2) := by
  rw [volume_convexHull_triangle]
  simp [det2]

/-- The real-valued form.  `.toReal` is harmless here: the area is finite. -/
theorem volume_convexHull_triangle_toReal (a b c : E) :
    (volume (convexHull ℝ ({a, b, c} : Set E))).toReal = |det2 (b - a) (c - a)| / 2 := by
  rw [volume_convexHull_triangle, ENNReal.toReal_ofReal (by positivity)]

/-- Every triangle has finite area. -/
theorem volume_convexHull_triangle_ne_top (a b c : E) :
    volume (convexHull ℝ ({a, b, c} : Set E)) ≠ ⊤ := by
  rw [volume_convexHull_triangle]; exact ENNReal.ofReal_ne_top

/-- **Trap 5 / trap 4 check.**  The formula is not restricted to nondegenerate
triangles: three collinear points get area `0`, and this comes out *true*
rather than being excluded by a hypothesis. -/
theorem volume_convexHull_triangle_degenerate (a b c : E)
    (h : det2 (b - a) (c - a) = 0) : volume (convexHull ℝ ({a, b, c} : Set E)) = 0 := by
  rw [volume_convexHull_triangle, h]; simp

example : volume (convexHull ℝ ({0, !₂[1, 0], !₂[2, 0]} : Set E)) = 0 := by
  rw [volume_convexHull_triangle]
  norm_num [det2]

/-! ## Coordinate helpers -/

theorem add_apply' (x y : E) (i : Fin 2) : (x + y) i = x i + y i := rfl

theorem sub_apply' (x y : E) (i : Fin 2) : (x - y) i = x i - y i := rfl

theorem smul_apply' (t : ℝ) (x : E) (i : Fin 2) : (t • x) i = t * x i := rfl

/-! ## Splitting a region along a line

Two regions on opposite sides of a line meet in a null set, so their measures
add.  This is the only decomposition tool used below; it is what turns the
triangle formula into a polygon formula, one diagonal at a time. -/

/-- The line `α x + β y = c`, as an affine subspace of the plane. -/
def lineAff (α β c : ℝ) : AffineSubspace ℝ E where
  carrier := {p : E | α * p 0 + β * p 1 = c}
  smul_vsub_vadd_mem' := by
    intro t p₁ p₂ p₃ h₁ h₂ h₃
    have e₁ : α * p₁ 0 + β * p₁ 1 = c := h₁
    have e₂ : α * p₂ 0 + β * p₂ 1 = c := h₂
    have e₃ : α * p₃ 0 + β * p₃ 1 = c := h₃
    change α * (t • (p₁ -ᵥ p₂) +ᵥ p₃) 0 + β * (t • (p₁ -ᵥ p₂) +ᵥ p₃) 1 = c
    simp only [vsub_eq_sub, vadd_eq_add, add_apply', sub_apply', smul_apply']
    linear_combination t * e₁ - t * e₂ + e₃

/-- **A line is null.**  (`α`, `β`) must not both vanish, else the "line" is the
whole plane or empty. -/
theorem volume_line {α β c : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    volume {p : E | α * p 0 + β * p 1 = c} = 0 := by
  have hq : ∃ q : E, α * q 0 + β * q 1 = c := by
    rcases h with hα | hβ
    · exact ⟨!₂[c / α, 0], by simp; field_simp⟩
    · exact ⟨!₂[0, c / β], by simp; field_simp⟩
  obtain ⟨q, hq⟩ := hq
  have hne : lineAff α β c ≠ ⊤ := by
    intro htop
    have hmem : (q + !₂[α, β] : E) ∈ lineAff α β c := by rw [htop]; trivial
    have hval : α * ((q + !₂[α, β] : E) 0) + β * ((q + !₂[α, β] : E) 1) = c := hmem
    rw [add_apply', add_apply'] at hval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    rcases h with hα | hβ
    · have h2 : 0 < α ^ 2 := by positivity
      nlinarith [sq_nonneg β]
    · have h2 : 0 < β ^ 2 := by positivity
      nlinarith [sq_nonneg α]
  exact Measure.addHaar_affineSubspace volume (lineAff α β c) hne

/-- **Additivity across a line.**  If `s` lies in the closed half-plane
`α x + β y ≥ c` and `t` in `α x + β y ≤ c`, their measures add. -/
theorem volume_union_of_line_split {s t : Set E} {α β c : ℝ} (h : α ≠ 0 ∨ β ≠ 0)
    (hs : ∀ p ∈ s, c ≤ α * p 0 + β * p 1) (ht : ∀ p ∈ t, α * p 0 + β * p 1 ≤ c)
    (htm : NullMeasurableSet t volume) :
    volume (s ∪ t) = volume s + volume t := by
  have hinter : volume (s ∩ t) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (volume_line (c := c) h)
    exact le_antisymm (ht p hp.2) (hs p hp.1)
  have := measure_union_add_inter₀ (μ := volume) s htm
  rwa [hinter, add_zero] at this

/-! ## Membership in the hull of three points -/

/-- An explicit convex combination of three points lies in their hull.  This is
the "exhibit the barycentric coordinates" direction, which is the one needed to
show that an inequality description of a triangle is contained in the hull. -/
theorem mem_convexHull_triple {a b c : E} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have hs : ∑ i : Fin 3, (![α, β, γ] : Fin 3 → ℝ) i • (![a, b, c] : Fin 3 → E) i
      = α • a + β • b + γ • c := by simp [Fin.sum_univ_three]
  refine hs ▸ (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro i _; fin_cases i <;> assumption
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    exact hsum
  · intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-- Adding a point already in the hull changes nothing. -/
theorem convexHull_insert_of_mem {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    convexHull ℝ (insert x s) = convexHull ℝ s :=
  subset_antisymm
    (convexHull_min (Set.insert_subset hx (subset_convexHull ℝ s)) (convex_convexHull ℝ s))
    (convexHull_mono (Set.subset_insert _ _))

/-! ## Half-planes -/

theorem convex_halfplane_ge (α β γ : ℝ) :
    Convex ℝ {p : E | γ ≤ α * p 0 + β * p 1} := by
  rintro x hx y hy s t hs ht hst
  have hx' : γ ≤ α * x 0 + β * x 1 := hx
  have hy' : γ ≤ α * y 0 + β * y 1 := hy
  change γ ≤ α * (s • x + t • y) 0 + β * (s • x + t • y) 1
  simp only [smul_add_smul_apply]
  have h1 := mul_le_mul_of_nonneg_left hx' hs
  have h2 := mul_le_mul_of_nonneg_left hy' ht
  have h3 : s * γ + t * γ = γ := by rw [← add_mul, hst, one_mul]
  nlinarith [h1, h2, h3]

theorem convex_halfplane_le (α β γ : ℝ) :
    Convex ℝ {p : E | α * p 0 + β * p 1 ≤ γ} := by
  rintro x hx y hy s t hs ht hst
  have hx' : α * x 0 + β * x 1 ≤ γ := hx
  have hy' : α * y 0 + β * y 1 ≤ γ := hy
  change α * (s • x + t • y) 0 + β * (s • x + t • y) 1 ≤ γ
  simp only [smul_add_smul_apply]
  have h1 := mul_le_mul_of_nonneg_left hx' hs
  have h2 := mul_le_mul_of_nonneg_left hy' ht
  have h3 : s * γ + t * γ = γ := by rw [← add_mul, hst, one_mul]
  nlinarith [h1, h2, h3]

/-- A triangle lies in a half-plane as soon as its three vertices do. -/
theorem convexHull_triple_le_of_vertices {a b c : E} {α β γ : ℝ}
    (ha : γ ≤ α * a 0 + β * a 1) (hb : γ ≤ α * b 0 + β * b 1)
    (hc : γ ≤ α * c 0 + β * c 1) :
    ∀ p ∈ convexHull ℝ ({a, b, c} : Set E), γ ≤ α * p 0 + β * p 1 :=
  convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) (convex_halfplane_ge α β γ)

theorem convexHull_triple_ge_of_vertices {a b c : E} {α β γ : ℝ}
    (ha : α * a 0 + β * a 1 ≤ γ) (hb : α * b 0 + β * b 1 ≤ γ)
    (hc : α * c 0 + β * c 1 ≤ γ) :
    ∀ p ∈ convexHull ℝ ({a, b, c} : Set E), α * p 0 + β * p 1 ≤ γ :=
  convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) (convex_halfplane_le α β γ)

/-- A quadrilateral lies in a half-plane as soon as its four vertices do. -/
theorem convexHull_quad_le_of_vertices {a b c d : E} {α β γ : ℝ}
    (ha : γ ≤ α * a 0 + β * a 1) (hb : γ ≤ α * b 0 + β * b 1)
    (hc : γ ≤ α * c 0 + β * c 1) (hd : γ ≤ α * d 0 + β * d 1) :
    ∀ p ∈ convexHull ℝ ({a, b, c, d} : Set E), γ ≤ α * p 0 + β * p 1 :=
  convexHull_min (by rintro x (rfl | rfl | rfl | rfl) <;> assumption)
    (convex_halfplane_ge α β γ)

theorem convexHull_quad_ge_of_vertices {a b c d : E} {α β γ : ℝ}
    (ha : α * a 0 + β * a 1 ≤ γ) (hb : α * b 0 + β * b 1 ≤ γ)
    (hc : α * c 0 + β * c 1 ≤ γ) (hd : α * d 0 + β * d 1 ≤ γ) :
    ∀ p ∈ convexHull ℝ ({a, b, c, d} : Set E), α * p 0 + β * p 1 ≤ γ :=
  convexHull_min (by rintro x (rfl | rfl | rfl | rfl) <;> assumption)
    (convex_halfplane_le α β γ)

/-- Cover a region by two pieces, one on each side of a line. -/
theorem subset_union_of_halfplanes {Q s t : Set E} {α β γ : ℝ}
    (h1 : ∀ p ∈ Q, γ ≤ α * p 0 + β * p 1 → p ∈ s)
    (h2 : ∀ p ∈ Q, α * p 0 + β * p 1 ≤ γ → p ∈ t) : Q ⊆ s ∪ t := by
  intro p hp
  rcases le_total γ (α * p 0 + β * p 1) with h | h
  · exact Or.inl (h1 p hp h)
  · exact Or.inr (h2 p hp h)

/-- **Area of a union of two triangles separated by a line.**  This is the fan
step: it turns the triangle formula into a polygon formula, one diagonal at a
time. -/
theorem volume_union_triangles {a b c a' b' c' : E} {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0)
    (hs : ∀ p ∈ convexHull ℝ ({a, b, c} : Set E), γ ≤ α * p 0 + β * p 1)
    (ht : ∀ p ∈ convexHull ℝ ({a', b', c'} : Set E), α * p 0 + β * p 1 ≤ γ) :
    volume (convexHull ℝ ({a, b, c} : Set E) ∪ convexHull ℝ ({a', b', c'} : Set E))
      = ENNReal.ofReal (|det2 (b - a) (c - a)| / 2 + |det2 (b' - a') (c' - a')| / 2) := by
  rw [volume_union_of_line_split h hs ht ((convex_convexHull ℝ _).nullMeasurableSet volume),
    volume_convexHull_triangle, volume_convexHull_triangle,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## Nontriviality witnesses (conventions.md §5.3, house trap 2)

`volume_convexHull_triangle` has no hypotheses, so the trap-2 question for it is
whether the conclusion is nonvacuous — i.e. whether it computes a *nonzero*
area on an actual triangle, not just `0` on degenerate input.  It does. -/

/-- Trap 2 for `volume_convexHull_triangle`: a genuine, nondegenerate instance
with nonzero area. -/
example : volume (convexHull ℝ ({0, !₂[1, 0], !₂[0, 1]} : Set E))
    = ENNReal.ofReal (1/2) := by
  rw [volume_convexHull_triangle]
  congr 1
  norm_num [det2, sub_apply']

/-- Trap 2 for `volume_union_triangles`: its hypotheses are simultaneously
satisfiable by a nondegenerate configuration — the two halves of the unit
square, separated by the diagonal `y = x`, total area `1`. -/
example :
    volume (convexHull ℝ ({0, !₂[1, 0], !₂[1, 1]} : Set E)
        ∪ convexHull ℝ ({0, !₂[1, 1], !₂[0, 1]} : Set E))
      = ENNReal.ofReal (1/2 + 1/2) := by
  refine volume_union_triangles (α := 1) (β := -1) (γ := 0) (Or.inl one_ne_zero)
    (convexHull_triple_le_of_vertices (by norm_num) (by norm_num) (by norm_num))
    (convexHull_triple_ge_of_vertices (by norm_num) (by norm_num) (by norm_num))
    |>.trans ?_
  congr 1
  norm_num [det2, sub_apply']

/-! ## Axiom report (conventions.md §5.6)

Expected on every declaration: `propext, Classical.choice, Quot.sound`.  No
`sorry` anywhere in this file. -/

#print axioms volume_tri
#print axioms convexHull_base
#print axioms volume_convexHull_zero
#print axioms volume_convexHull_triangle
#print axioms volume_convexHull_triangle_toReal
#print axioms volume_convexHull_triangle_degenerate
#print axioms volume_line
#print axioms volume_union_of_line_split
#print axioms mem_convexHull_triple
#print axioms volume_union_triangles

end MathLab.PlanarArea
