/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Mathlib
import MathLab.Geometry.PlanarArea
import MathLab.P5.CapUnion

/-!
# P5 / B12 — the two-convex-body reduction S°, statement only.

`S°` is the convex-geometry statement that (per blueprint B10 and problems.md
P5) implies C1.  **Informal statement, verbatim from problems.md
§P5:**

> Let `K ⊆ ℝ²` be nonempty compact convex (interior NOT required).  Let
> `V ⊂ ℝ²` be finite and nonempty with `K ⊆ conv V`.  Put `C := conv V` and
> `U := ⋃_{v ∈ V} conv (K ∪ {v})`.  Then `|U|² + |K|·|U| ≥ 2·|K|·|C|`.

S° is informally VERIFIED and FORMALIZED+.  Its final statement wrappers are
locally proved: `S_zero_ennreal` applies the compact-export theorem to the
axiom-clean `polygonal_b12`, and the ℝ-valued `S_zero` of record is derived
from it, so the content is not duplicated.  The production polygonal theorem
uses the audited B99 strict-radial specialization and no longer depends on
general B91.  The mandatory final post-proof statement audit passed with no
mathematical delta. **Everything local in this file is
proved**, including all five
witness area values (`1/6`, `1`, `1/2`, `2`, `1`), which rest on the triangle
area formula of `MathLab.Geometry.PlanarArea`.

Load-bearing notes for the statement-auditor:

* `hVne`.  problems.md calls it load-bearing, and in the `C := conv (K ∪ V)`
  reading it is: at `V = ∅` that reading gives `0 ≥ 2|K|²`, false — proved as
  `S_zero_false_at_V_empty`.  In the `C := conv V` reading actually used here it
  is **redundant**, because `K ≠ ∅` and `K ⊆ conv V` already force `V ≠ ∅`
  (`conv ∅ = ∅`) — proved as `nonempty_of_convexHull_superset`.  It is
  kept anyway, to match the informal statement verbatim; being derivable, it
  neither weakens nor strengthens the theorem.  [LEAN-SURFACED, see the report.]
* Deliberately **absent** hypotheses (adding any of them would silently weaken
  the theorem — house trap 3): `V` in convex position, `V ∩ K = ∅`,
  `0 < volume K`, `(interior K).Nonempty`.  All four hold for the `V` that the
  C1 reduction supplies; none is a hypothesis of S°.
* No measurability hypothesis is needed or wanted: `volume` is total, and
  `volume_U_ne_top` / `U_nullMeasurableSet` below show the `U` term is a genuine
  measure and finite, so the `.toReal`s are not junk (house trap 4).
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.P5

/-- The ambient plane.  `volume` on `EuclideanSpace ℝ (Fin 2)` is 2-dimensional
Lebesgue measure, i.e. Euclidean area. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-! ## Sanity lemmas backing the encoding decisions

None of these is part of S°; they exist so that the statement's `.toReal`s and
its choice of `C` are certified rather than assumed. -/

section Aux

variable {K : Set E} {V : Finset E}

/-- **The two candidate readings of `C` coincide.**  The informal text writes
`C := conv V`; the C1 reduction produces `C = conv (K ∪ V)`.  Under
`K ⊆ conv V` these are the same set, so using `convexHull ℝ (V : Set E)` in the
statement loses nothing. -/
theorem convexHull_union_eq_convexHull (hKV : K ⊆ convexHull ℝ (V : Set E)) :
    convexHull ℝ (K ∪ (V : Set E)) = convexHull ℝ (V : Set E) := by
  refine subset_antisymm ?_ (convexHull_mono subset_union_right)
  exact convexHull_min (union_subset hKV (subset_convexHull ℝ _)) (convex_convexHull ℝ _)

/-- Each piece of `U` sits inside `C`. -/
theorem convexHull_insert_subset (hKV : K ⊆ convexHull ℝ (V : Set E)) {v : E}
    (hv : v ∈ V) : convexHull ℝ (insert v K) ⊆ convexHull ℝ (V : Set E) :=
  convexHull_min (insert_subset (subset_convexHull ℝ _ hv) hKV) (convex_convexHull ℝ _)

/-- `U ⊆ C`.  This is what kills every infinity in the statement. -/
theorem U_subset_C (hKV : K ⊆ convexHull ℝ (V : Set E)) :
    (⋃ v ∈ V, convexHull ℝ (insert v K)) ⊆ convexHull ℝ (V : Set E) :=
  iUnion₂_subset fun _ hv => convexHull_insert_subset hKV hv

/-- `K ⊆ U` (needs `V ≠ ∅`).  Not used in the statement; recorded because the
statement-auditor will want to know the two sides are comparable. -/
theorem K_subset_U (hVne : V.Nonempty) :
    K ⊆ ⋃ v ∈ V, convexHull ℝ (insert v K) := by
  obtain ⟨v, hv⟩ := hVne
  exact fun x hx => mem_iUnion₂.2 ⟨v, hv, subset_convexHull ℝ _ (mem_insert_of_mem _ hx)⟩

/-- `C` is compact, hence of finite area. -/
theorem isCompact_C : IsCompact (convexHull ℝ (V : Set E)) :=
  (V.finite_toSet).isCompact_convexHull ℝ

theorem volume_C_ne_top : volume (convexHull ℝ (V : Set E)) ≠ ⊤ :=
  (isCompact_C.measure_lt_top).ne

theorem volume_K_ne_top (hKcp : IsCompact K) : volume K ≠ ⊤ :=
  (hKcp.measure_lt_top).ne

/-- **Trap 4 discharged.**  `U` has finite area, so `(volume U).toReal` is not
the junk value `0` coming from `⊤`. -/
theorem volume_U_ne_top (hKV : K ⊆ convexHull ℝ (V : Set E)) :
    volume (⋃ v ∈ V, convexHull ℝ (insert v K)) ≠ ⊤ :=
  ne_top_of_le_ne_top volume_C_ne_top (measure_mono (U_subset_C hKV))

/-- **Point 3 discharged: no measurability hypothesis is needed.**  `U` is a
finite union of convex sets, hence null-measurable, so `volume U` really is its
area and not a strictly larger outer measure. -/
theorem U_nullMeasurableSet :
    NullMeasurableSet (⋃ v ∈ V, convexHull ℝ (insert v K)) volume := by
  refine .biUnion (V.finite_toSet.countable) fun v _ => ?_
  exact (convex_convexHull ℝ _).nullMeasurableSet _

end Aux

/-! ## The statement -/

/-- The `ℝ≥0∞` form of S°, with no `.toReal` anywhere.  Kept as a
cross-check on the junk-value question: over `ℝ≥0∞` an infinite `volume K`
would make the claim *harder*, not vacuously true, so this version is the
conservative reading.  `S_zero_toReal_of_ennreal` below shows it implies the
`ℝ`-valued `S_zero` under the stated hypotheses. -/
theorem S_zero_ennreal (K : Set E) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (V : Finset E) (hVne : V.Nonempty) (hKV : K ⊆ convexHull ℝ (V : Set E)) :
    2 * volume K * volume (convexHull ℝ (V : Set E))
      ≤ (volume (⋃ v ∈ V, convexHull ℝ (insert v K))) ^ 2
        + volume K * volume (⋃ v ∈ V, convexHull ℝ (insert v K)) := by
  simpa [CapUnion.capUnion, CapUnion.cap] using
    CapUnion.compact_export CapUnion.polygonal_b12
      K hKcv hKcp hKne V hVne hKV

/-- The `ℝ≥0∞` form implies the `ℝ` form.  Proved, no `sorry`: this is the
audit trail for the `.toReal` in `S_zero`. -/
theorem S_zero_toReal_of_ennreal {K : Set E} {V : Finset E} (hKcp : IsCompact K)
    (hKV : K ⊆ convexHull ℝ (V : Set E))
    (h : 2 * volume K * volume (convexHull ℝ (V : Set E))
      ≤ (volume (⋃ v ∈ V, convexHull ℝ (insert v K))) ^ 2
        + volume K * volume (⋃ v ∈ V, convexHull ℝ (insert v K))) :
    2 * (volume K).toReal * (volume (convexHull ℝ (V : Set E))).toReal
      ≤ (volume (⋃ v ∈ V, convexHull ℝ (insert v K))).toReal ^ 2
        + (volume K).toReal * (volume (⋃ v ∈ V, convexHull ℝ (insert v K))).toReal := by
  have hK := volume_K_ne_top hKcp
  have hC : volume (convexHull ℝ (V : Set E)) ≠ ⊤ := volume_C_ne_top
  have hU := volume_U_ne_top hKV
  have hL : 2 * volume K * volume (convexHull ℝ (V : Set E)) ≠ ⊤ := by
    simp [ENNReal.mul_ne_top, hK, hC]
  have hR : (volume (⋃ v ∈ V, convexHull ℝ (insert v K))) ^ 2
      + volume K * volume (⋃ v ∈ V, convexHull ℝ (insert v K)) ≠ ⊤ := by
    simp [ENNReal.mul_ne_top, hK, hU, sq]
  have := (ENNReal.toReal_le_toReal hL hR).2 h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow,
    ENNReal.mul_ne_top, hK, hU, sq] using this

/-- **S° (blueprint B12).**  `K` nonempty compact convex in the plane (interior
NOT required — `K` may be a point or a segment), `V` a nonempty finite set with
`K ⊆ conv V`, `C := conv V`, `U := ⋃_{v ∈ V} conv (K ∪ {v})`.  Then

  `|U|² + |K|·|U| ≥ 2·|K|·|C|`.

This ℝ/`.toReal` form is the **statement of record** (the deficit form
`|U|·|U∖K| ≥ 2|K|·|C∖U|` cannot be written safely in `ℝ≥0∞`, whose subtraction
is truncated; and `volume_K_ne_top` / `volume_C_ne_top` / `volume_U_ne_top`
show no `.toReal` here sits at a junk point).

The informal theorem is VERIFIED and the unchanged formal statement is now
FORMALIZED+.  Production `polygonal_b12` follows the axiom-clean B99
strict-radial route, not general B91.  The content is **not** duplicated: this
is derived from `S_zero_ennreal`, which in turn applies the compact-export and
polygonal theorems (statement-auditor fix F-A, 2026-08-15; final post-proof
PASS/NO MATHEMATICAL DELTA, 2026-08-20). -/
theorem S_zero (K : Set E) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (V : Finset E) (hVne : V.Nonempty) (hKV : K ⊆ convexHull ℝ (V : Set E)) :
    2 * (volume K).toReal * (volume (convexHull ℝ (V : Set E))).toReal
      ≤ (volume (⋃ v ∈ V, convexHull ℝ (insert v K))).toReal ^ 2
        + (volume K).toReal * (volume (⋃ v ∈ V, convexHull ℝ (insert v K))).toReal :=
  S_zero_toReal_of_ennreal hKcp hKV (S_zero_ennreal K hKcv hKcp hKne V hVne hKV)

/-! ## `hVne`: what it does and does not do (house trap 3)

Two facts, both proved, that together pin down the status of the nonemptiness
hypothesis on `V`.  They are *not* the same fact, and the difference is a
[LEAN-SURFACED] observation recorded in known-issues.md. -/

/-- **(a)  In the `C := conv V` reading, `hVne` is redundant**: `K` nonempty and
`K ⊆ conv V` already force `V ≠ ∅`, because `conv ∅ = ∅`.  So keeping `hVne` in
`S_zero` neither weakens nor strengthens it; it is kept only to match the
informal statement verbatim. -/
theorem nonempty_of_convexHull_superset {K : Set E} {V : Finset E}
    (hKne : K.Nonempty) (hKV : K ⊆ convexHull ℝ (V : Set E)) : V.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨x, hx⟩ := hKne
  simpa using hKV hx

/-- **(b)  In the `C := conv (K ∪ V)` reading, `hVne` is load-bearing.**  At
`V = ∅` that reading gives `C = K` and `U = ∅`, so the claim becomes
`2|K|² ≤ 0`, which fails for every `K` of positive area.  This is the concrete
form of the warning in problems.md §P5. -/
theorem S_zero_false_at_V_empty (K : Set E) (hKcv : Convex ℝ K) (hKcp : IsCompact K)
    (hKpos : 0 < volume K) :
    ¬ (2 * (volume K).toReal * (volume (convexHull ℝ (K ∪ ((∅ : Finset E) : Set E)))).toReal
        ≤ (volume (⋃ v ∈ (∅ : Finset E), convexHull ℝ (insert v K))).toReal ^ 2
          + (volume K).toReal
            * (volume (⋃ v ∈ (∅ : Finset E), convexHull ℝ (insert v K))).toReal) := by
  have ha : 0 < (volume K).toReal := ENNReal.toReal_pos hKpos.ne' hKcp.measure_lt_top.ne
  have hU : (⋃ v ∈ (∅ : Finset E), convexHull ℝ (insert v K)) = (∅ : Set E) := by simp
  rw [hU, Finset.coe_empty, union_empty, hKcv.convexHull_eq]
  simp only [measure_empty, ENNReal.toReal_zero, not_le]
  nlinarith

/-! ## Nontriviality witnesses (conventions.md §5.3, house trap 2)

Both witnesses use the same body `Kw`, Sibley's Figure 21 kite at `a = 1/2`:
`Kw = conv {(0,1/2), (1/3,2/3), (0,1), (-1/3,2/3)}`, of area `1/6`.

* with `Vw = {(-1,0),(0,1),(1,0)}` (so `|C| = 1`, `|U| = 1/2`) S° is an
  **equality**, both sides `1/3`;
* with `Vw' = {(-2,0),(0,1),(2,0)}` (so `|C| = 2`, `|U| = 1`) S° is **strict**,
  `7/6 > 2/3`.

**Both halves are now fully proved** — hypothesis inhabitation *and* the five
area values, the latter on top of the triangle-area formula built in
`MathLab.Geometry.PlanarArea` (Mathlib v4.33.0 has no planar-area API at all;
see known-issues R2-3).  So trap 2 is answered in the strong form: the
hypotheses are inhabited by a nondegenerate object of positive area, and that
object *realizes equality*, so the inequality is sharp.  In particular the
witnesses live in the only regime where S° has content, `|K| > 0` (auditor fix
F-B). -/

/-- Generators of the witness body. -/
def Kgen : Set E := {!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1], !₂[-(1/3), 2/3]}

/-- The witness body: Sibley's Figure 21 kite at `a = 1/2`.  Area `1/6`. -/
def Kw : Set E := convexHull ℝ Kgen

theorem Kgen_finite : Kgen.Finite := by unfold Kgen; exact Set.toFinite _

theorem Kw_convex : Convex ℝ Kw := convex_convexHull ℝ _

theorem Kw_isCompact : IsCompact Kw := Kgen_finite.isCompact_convexHull ℝ

theorem Kw_nonempty : Kw.Nonempty :=
  ⟨_, subset_convexHull ℝ _ (show (!₂[0, (1:ℝ)/2] : E) ∈ Kgen by simp [Kgen])⟩

/-- `Kw` is genuinely two points wide — it is not the degenerate `K = {pt}` case.
(Its area is `1/6` — see `volume_Kw` — and `Kw_volume_pos` records that this is
positive, which is the conjunct that matters for trap 2.) -/
theorem Kw_nontrivial : ∃ x ∈ Kw, ∃ y ∈ Kw, x ≠ y := by
  refine ⟨!₂[0, 1/2], subset_convexHull ℝ _ (by simp [Kgen]),
    !₂[0, 1], subset_convexHull ℝ _ (by simp [Kgen]), ?_⟩
  intro h
  have := congrArg (fun z : E => WithLp.ofLp z 1) h
  norm_num at this

/-- **`Kw` has positive area.**  This is the load-bearing half of the trap-2
witness: at `volume K = 0` the conclusion of `S_zero` is one `rw`/`simp` away
(both `|K|·|C|` and `|K|·|U|` vanish and `0 ≤ |U|²`), so *all* mathematical
content of S° lives in the regime `|K| > 0`.  `Kw_nontrivial` alone is not
enough — a segment satisfies it and still has area `0`.
(Statement-auditor fix F-B, 2026-08-15.) -/
theorem Kw_volume_pos : 0 < volume Kw := by
  refine MeasureTheory.Measure.measure_pos_of_nonempty_interior _ ?_
  rw [Kw]
  refine (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 ?_
  have hmem : (!₂[0, (1:ℝ)/2] : E) ∈ Kgen := by simp [Kgen]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨_, hmem⟩]
  have hu : (!₂[(1:ℝ)/3, 1/6] : E) ∈ vectorSpan ℝ Kgen := by
    have : (!₂[(1:ℝ)/3, 2/3] : E) -ᵥ (!₂[0, (1:ℝ)/2] : E) = !₂[(1:ℝ)/3, 1/6] := by
      ext i; fin_cases i <;> norm_num
    exact this ▸ vsub_mem_vectorSpan ℝ (by simp [Kgen]) hmem
  have hv : (!₂[0, (1:ℝ)/2] : E) ∈ vectorSpan ℝ Kgen := by
    have : (!₂[0, (1:ℝ)] : E) -ᵥ (!₂[0, (1:ℝ)/2] : E) = !₂[0, (1:ℝ)/2] := by
      ext i; fin_cases i <;> norm_num
    exact this ▸ vsub_mem_vectorSpan ℝ (by simp [Kgen]) hmem
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = (3 * x 0) • (!₂[(1:ℝ)/3, 1/6] : E)
      + (2 * x 1 - x 0) • (!₂[0, (1:ℝ)/2] : E) := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)

/-- Any convex set containing the three points `(-1,0), (0,1), (1,0)` contains
`Kw`.  Used for both witnesses. -/
theorem Kw_subset_of_convex {s : Set E} (hs : Convex ℝ s)
    (h1 : (!₂[-1, 0] : E) ∈ s) (h2 : (!₂[0, 1] : E) ∈ s) (h3 : (!₂[1, 0] : E) ∈ s) :
    Kw ⊆ s := by
  have e0 : (1/2 : ℝ) • (!₂[-1, 0] : E) + (1/2 : ℝ) • (!₂[1, 0] : E) = !₂[0, 0] := by
    ext i; fin_cases i <;> simp
  have h0 : (!₂[0, (0:ℝ)] : E) ∈ s := e0 ▸ hs h1 h3 (by norm_num) (by norm_num) (by norm_num)
  have ea : (1/2 : ℝ) • (!₂[0, 0] : E) + (1/2 : ℝ) • (!₂[0, 1] : E) = !₂[0, 1/2] := by
    ext i; fin_cases i <;> norm_num
  have eb : (1/3 : ℝ) • (!₂[1, 0] : E) + (2/3 : ℝ) • (!₂[0, 1] : E) = !₂[1/3, 2/3] := by
    ext i; fin_cases i <;> norm_num
  have ec : (1/3 : ℝ) • (!₂[-1, 0] : E) + (2/3 : ℝ) • (!₂[0, 1] : E) = !₂[-(1/3), 2/3] := by
    ext i; fin_cases i <;> norm_num
  refine convexHull_min ?_ hs
  intro x hx
  simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ea ▸ hs h0 h2 (by norm_num) (by norm_num) (by norm_num)
  · exact eb ▸ hs h3 h2 (by norm_num) (by norm_num) (by norm_num)
  · exact h2
  · exact ec ▸ hs h1 h2 (by norm_num) (by norm_num) (by norm_num)

open scoped Classical in
/-- Vertex set of the equality witness; `C = conv Vw` has area `1`. -/
def Vw : Finset E := {!₂[-1, 0], !₂[0, 1], !₂[1, 0]}

open scoped Classical in
/-- Vertex set of the strict witness; `C = conv Vw'` has area `2`. -/
def Vw' : Finset E := {!₂[-2, 0], !₂[0, 1], !₂[2, 0]}

theorem Vw_nonempty : Vw.Nonempty := ⟨!₂[0, 1], by simp [Vw]⟩

theorem Vw'_nonempty : Vw'.Nonempty := ⟨!₂[0, 1], by simp [Vw']⟩

/-! ### The area of the witness body `Kw` is `1/6`

`Kw` is the kite `conv {(0,1/2), (1/3,2/3), (0,1), (-1/3,2/3)}`.  Its four edges
give four half-plane inequalities; splitting along the `y`-axis (the diagonal
through `(0,1/2)` and `(0,1)`) writes it as a union of two triangles of area
`1/12`.  All tools come from `MathLab.PlanarArea`. -/

/-- Edge `(0,1/2)–(1/3,2/3)` of the kite. -/
theorem Kw_edge_ab : Kw ⊆ {p : E | 1 * p 0 + (-2) * p 1 ≤ -1} := by
  refine convexHull_min ?_ (PlanarArea.convex_halfplane_le _ _ _)
  intro x hx
  simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Edge `(1/3,2/3)–(0,1)` of the kite. -/
theorem Kw_edge_bc : Kw ⊆ {p : E | 1 * p 0 + 1 * p 1 ≤ 1} := by
  refine convexHull_min ?_ (PlanarArea.convex_halfplane_le _ _ _)
  intro x hx
  simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Edge `(0,1)–(-1/3,2/3)` of the kite. -/
theorem Kw_edge_cd : Kw ⊆ {p : E | (-1) * p 0 + 1 * p 1 ≤ 1} := by
  refine convexHull_min ?_ (PlanarArea.convex_halfplane_le _ _ _)
  intro x hx
  simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Edge `(-1/3,2/3)–(0,1/2)` of the kite. -/
theorem Kw_edge_da : Kw ⊆ {p : E | 1 ≤ 1 * p 0 + 2 * p 1} := by
  refine convexHull_min ?_ (PlanarArea.convex_halfplane_ge _ _ _)
  intro x hx
  simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- The right half of the kite, from the two edge inequalities that bound it. -/
theorem Kw_right (p : E) (h1 : 1 * p 0 + (-2) * p 1 ≤ -1) (h2 : 1 * p 0 + 1 * p 1 ≤ 1)
    (h0 : 0 ≤ p 0) :
    p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E) := by
  have e : (2 - 2 * p 0 - 2 * p 1) • (!₂[0, (1:ℝ)/2] : E)
      + (3 * p 0) • (!₂[(1:ℝ)/3, 2/3] : E)
      + (2 * p 1 - p 0 - 1) • (!₂[0, (1:ℝ)] : E) = p := by
    ext i; fin_cases i <;> simp <;> ring
  refine e ▸ PlanarArea.mem_convexHull_triple ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · ring

/-- The left half of the kite, from the two edge inequalities that bound it. -/
theorem Kw_left (p : E) (h3 : (-1) * p 0 + 1 * p 1 ≤ 1) (h4 : 1 ≤ 1 * p 0 + 2 * p 1)
    (h0 : p 0 ≤ 0) :
    p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  have e : (2 - 2 * p 1 + 2 * p 0) • (!₂[0, (1:ℝ)/2] : E)
      + (p 0 + 2 * p 1 - 1) • (!₂[0, (1:ℝ)] : E)
      + (-3 * p 0) • (!₂[-((1:ℝ)/3), 2/3] : E) = p := by
    ext i; fin_cases i <;> simp <;> ring
  refine e ▸ PlanarArea.mem_convexHull_triple ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · ring

theorem KT₁_subset_Kw :
    convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E) ⊆ Kw := by
  refine convexHull_mono (fun x hx => ?_)
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp [Kgen]

theorem KT₂_subset_Kw :
    convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) ⊆ Kw := by
  refine convexHull_mono (fun x hx => ?_)
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp [Kgen]

/-- **The four edge inequalities characterise `Kw`.**  Together with
`Kw_edge_*` this says `Kw` *is* the intersection of the four half-planes; it is
what lets us recognise `Kw` as an intersection of larger polygons below. -/
theorem mem_Kw_of_edges (p : E) (h1 : 1 * p 0 + (-2) * p 1 ≤ -1)
    (h2 : 1 * p 0 + 1 * p 1 ≤ 1) (h3 : (-1) * p 0 + 1 * p 1 ≤ 1)
    (h4 : 1 ≤ 1 * p 0 + 2 * p 1) : p ∈ Kw := by
  rcases le_total 0 (p 0) with h | h
  · exact KT₁_subset_Kw (Kw_right p h1 h2 h)
  · exact KT₂_subset_Kw (Kw_left p h3 h4 h)

/-- **The kite is the union of its two halves.** -/
theorem Kw_eq_union :
    Kw = convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E)
      ∪ convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  refine subset_antisymm (fun p hp => ?_) (Set.union_subset KT₁_subset_Kw KT₂_subset_Kw)
  rcases le_total 0 (p 0) with h | h
  · exact Or.inl (Kw_right p (Kw_edge_ab hp) (Kw_edge_bc hp) h)
  · exact Or.inr (Kw_left p (Kw_edge_cd hp) (Kw_edge_da hp) h)

/-- **`|Kw| = 1/6`.**  Discharges the first of the area sorries of the
statement-first pass (known-issues R2-3). -/
theorem volume_Kw : volume Kw = ENNReal.ofReal (1/6) := by
  have hT₁ : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E),
      (0 : ℝ) ≤ 1 * p 0 + 0 * p 1 :=
    PlanarArea.convexHull_triple_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
  have hT₂ : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E),
      1 * p 0 + 0 * p 1 ≤ 0 :=
    PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
  rw [Kw_eq_union, PlanarArea.volume_union_triangles (Or.inl one_ne_zero) hT₁ hT₂]
  congr 1
  norm_num [PlanarArea.det2, PlanarArea.sub_apply']

theorem volume_Kw_ne_top : volume Kw ≠ ⊤ := by rw [volume_Kw]; exact ENNReal.ofReal_ne_top

theorem volume_Kw_eq : (volume Kw).toReal = 1/6 := by
  rw [volume_Kw, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Areas of the two witness triangles `C = conv V`

These were `sorry`'d in the statement-first pass (known-issues R2-3).  They are
now discharged by `MathLab.PlanarArea.volume_convexHull_triangle`. -/

theorem Vw_coe : (Vw : Set E) = {!₂[-1, 0], !₂[0, 1], !₂[1, 0]} := by
  simp [Vw]

theorem Vw'_coe : (Vw' : Set E) = {!₂[-2, 0], !₂[0, 1], !₂[2, 0]} := by
  simp [Vw']

/-- `|conv Vw| = 1`: the triangle `(-1,0), (0,1), (1,0)`. -/
theorem volume_C_eq : (volume (convexHull ℝ (Vw : Set E))).toReal = 1 := by
  rw [Vw_coe, PlanarArea.volume_convexHull_triangle_toReal]
  norm_num [PlanarArea.det2]

/-- `|conv Vw'| = 2`: the triangle `(-2,0), (0,1), (2,0)`. -/
theorem volume_C'_eq : (volume (convexHull ℝ (Vw' : Set E))).toReal = 2 := by
  rw [Vw'_coe, PlanarArea.volume_convexHull_triangle_toReal]
  norm_num [PlanarArea.det2]

theorem Kw_subset_C : Kw ⊆ convexHull ℝ (Vw : Set E) :=
  Kw_subset_of_convex (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp [Vw])) (subset_convexHull ℝ _ (by simp [Vw]))
    (subset_convexHull ℝ _ (by simp [Vw]))

theorem Kw_subset_C' : Kw ⊆ convexHull ℝ (Vw' : Set E) := by
  have hs : Convex ℝ (convexHull ℝ (Vw' : Set E)) := convex_convexHull ℝ _
  have hm1 : (!₂[-2, (0:ℝ)] : E) ∈ convexHull ℝ (Vw' : Set E) :=
    subset_convexHull ℝ _ (by simp [Vw'])
  have hm2 : (!₂[0, (1:ℝ)] : E) ∈ convexHull ℝ (Vw' : Set E) :=
    subset_convexHull ℝ _ (by simp [Vw'])
  have hm3 : (!₂[2, (0:ℝ)] : E) ∈ convexHull ℝ (Vw' : Set E) :=
    subset_convexHull ℝ _ (by simp [Vw'])
  have e1 : (3/4 : ℝ) • (!₂[-2, 0] : E) + (1/4 : ℝ) • (!₂[2, 0] : E) = !₂[-1, 0] := by
    ext i; fin_cases i <;> norm_num
  have e3 : (1/4 : ℝ) • (!₂[-2, 0] : E) + (3/4 : ℝ) • (!₂[2, 0] : E) = !₂[1, 0] := by
    ext i; fin_cases i <;> norm_num
  exact Kw_subset_of_convex hs
    (e1 ▸ hs hm1 hm3 (by norm_num) (by norm_num) (by norm_num)) hm2
    (e3 ▸ hs hm1 hm3 (by norm_num) (by norm_num) (by norm_num))

/-! ### `|U| = 1/2` for the equality witness

`U = ⋃_{v ∈ Vw} conv (Kw ∪ {v})`.  The middle vertex `(0,1)` of `Vw` is already
a vertex of `Kw`, so its piece is `Kw` itself.  The other two pieces are the
triangles

  `P⁺ = conv {(0,1), (1,0), (-1/3,2/3)}`,   `P⁻ = conv {(0,1), (-1,0), (1/3,2/3)}`,

each of area `1/3` — the kite's vertices `(1/3,2/3)` and `(0,1/2)` lie on the
edges of `P⁺`, and symmetrically for `P⁻`, so adding `(±1,0)` to `Kw` really
does collapse the pentagon to a triangle.  They overlap in exactly `Kw`, so
`|U| = 1/3 + 1/3 − 1/6 = 1/2`. -/

/-- `conv (Kw ∪ {(1,0)})` is a triangle. -/
theorem Uplus_eq : convexHull ℝ (insert (!₂[1, 0] : E) Kw)
    = convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E) := by
  refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · refine insert_subset (subset_convexHull ℝ _ (by simp)) (convexHull_min ?_
      (convex_convexHull ℝ _))
    intro x hx
    simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have e : (0 : ℝ) • (!₂[0, (1:ℝ)] : E) + (1/4 : ℝ) • (!₂[(1:ℝ), 0] : E)
          + (3/4 : ℝ) • (!₂[-((1:ℝ)/3), 2/3] : E) = !₂[0, (1:ℝ)/2] := by
        ext i; fin_cases i <;> norm_num
      exact e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · have e : (2/3 : ℝ) • (!₂[0, (1:ℝ)] : E) + (1/3 : ℝ) • (!₂[(1:ℝ), 0] : E)
          + (0 : ℝ) • (!₂[-((1:ℝ)/3), 2/3] : E) = !₂[(1:ℝ)/3, 2/3] := by
        ext i; fin_cases i <;> norm_num
      exact e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))

/-- `conv (Kw ∪ {(-1,0)})` is a triangle. -/
theorem Uminus_eq : convexHull ℝ (insert (!₂[-1, 0] : E) Kw)
    = convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E) := by
  refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · refine insert_subset (subset_convexHull ℝ _ (by simp)) (convexHull_min ?_
      (convex_convexHull ℝ _))
    intro x hx
    simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have e : (0 : ℝ) • (!₂[0, (1:ℝ)] : E) + (1/4 : ℝ) • (!₂[-(1:ℝ), 0] : E)
          + (3/4 : ℝ) • (!₂[(1:ℝ)/3, 2/3] : E) = !₂[0, (1:ℝ)/2] := by
        ext i; fin_cases i <;> norm_num
      exact e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · have e : (2/3 : ℝ) • (!₂[0, (1:ℝ)] : E) + (1/3 : ℝ) • (!₂[-(1:ℝ), 0] : E)
          + (0 : ℝ) • (!₂[(1:ℝ)/3, 2/3] : E) = !₂[-((1:ℝ)/3), 2/3] := by
        ext i; fin_cases i <;> norm_num
      exact e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))

/-- The middle vertex `(0,1)` of `Vw` is already in `Kw`, so its piece is `Kw`. -/
theorem Umid_eq : convexHull ℝ (insert (!₂[0, 1] : E) Kw) = Kw := by
  have hmem : (!₂[0, (1:ℝ)] : E) ∈ convexHull ℝ Kw :=
    (Kw_convex.convexHull_eq).symm ▸ subset_convexHull ℝ _ (by simp [Kgen])
  rw [PlanarArea.convexHull_insert_of_mem hmem, Kw_convex.convexHull_eq]

theorem Kw_subset_Uplus : Kw ⊆ convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E) := by
  rw [← Uplus_eq]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

theorem Kw_subset_Uminus : Kw ⊆ convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E) := by
  rw [← Uminus_eq]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

/-- **`U` is the union of the two big triangles.** -/
theorem U_eq : (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))
    = convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E)
      ∪ convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E) := by
  refine subset_antisymm (iUnion₂_subset fun v hv => ?_) (union_subset ?_ ?_)
  · simp only [Vw, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Uminus_eq ▸ subset_union_left
    · rw [Umid_eq]
      exact Kw_subset_Uminus.trans subset_union_left
    · exact Uplus_eq ▸ subset_union_right
  · exact Uminus_eq ▸ subset_iUnion₂_of_subset _ (by simp [Vw]) (le_refl _)
  · exact Uplus_eq ▸ subset_iUnion₂_of_subset _ (by simp [Vw]) (le_refl _)

/-- **The two big triangles meet exactly in `Kw`.** -/
theorem Uminus_inter_Uplus :
    convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E)
      ∩ convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E) = Kw := by
  refine subset_antisymm (fun p hp => ?_) (subset_inter Kw_subset_Uminus Kw_subset_Uplus)
  refine mem_Kw_of_edges p ?_ ?_ ?_ ?_
  · exact PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num)
      (by norm_num) p hp.1
  · exact PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num)
      (by norm_num) p hp.2
  · exact PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num)
      (by norm_num) p hp.2
  · exact PlanarArea.convexHull_triple_le_of_vertices (by norm_num) (by norm_num)
      (by norm_num) p hp.2

/-- **`|U| = 1/2`.** -/
theorem volume_U_eq : (volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))).toReal = 1/2 := by
  have hkey := measure_union_add_inter₀ (μ := volume)
    (convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E))
    ((convex_convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E)).nullMeasurableSet volume)
  rw [← U_eq, Uminus_inter_Uplus] at hkey
  have hUtop : volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw)) ≠ ⊤ := volume_U_ne_top Kw_subset_C
  have hm : volume (convexHull ℝ ({!₂[0, 1], !₂[-1, 0], !₂[1/3, 2/3]} : Set E))
      = ENNReal.ofReal (1/3) := by
    rw [PlanarArea.volume_convexHull_triangle]
    congr 1
    norm_num [PlanarArea.det2, PlanarArea.sub_apply']
  have hp : volume (convexHull ℝ ({!₂[0, 1], !₂[1, 0], !₂[-(1/3), 2/3]} : Set E))
      = ENNReal.ofReal (1/3) := by
    rw [PlanarArea.volume_convexHull_triangle]
    congr 1
    norm_num [PlanarArea.det2, PlanarArea.sub_apply']
  rw [hm, hp, volume_Kw] at hkey
  have := congrArg ENNReal.toReal hkey
  rw [ENNReal.toReal_add hUtop ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/6),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3)] at this
  linarith

/-! ### `|U'| = 1` for the strict witness

Now `V = Vw' = {(-2,0), (0,1), (2,0)}`.  Adding `(±2,0)` to the kite no longer
collapses it to a triangle: `(0,1/2)` survives as a vertex, so each piece is the
quadrilateral

  `Q⁺ = conv {(0,1/2), (2,0), (0,1), (-1/3,2/3)}`   (area `1/2 + 1/12 = 7/12`),

and its mirror image `Q⁻`.  Again `Q⁺ ∩ Q⁻ = Kw`, so
`|U'| = 7/12 + 7/12 − 1/6 = 1`. -/

/-- `conv (Kw ∪ {(2,0)})` is a quadrilateral. -/
theorem Qplus_eq : convexHull ℝ (insert (!₂[2, 0] : E) Kw)
    = convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  have hsub3 : convexHull ℝ ({!₂[0, 1], !₂[2, 0], !₂[-(1/3), 2/3]} : Set E)
      ⊆ convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
    refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · refine insert_subset (subset_convexHull ℝ _ (by simp)) (convexHull_min ?_
      (convex_convexHull ℝ _))
    intro x hx
    simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · have e : (4/9 : ℝ) • (!₂[0, (1:ℝ)] : E) + (2/9 : ℝ) • (!₂[(2:ℝ), 0] : E)
          + (1/3 : ℝ) • (!₂[-((1:ℝ)/3), 2/3] : E) = !₂[(1:ℝ)/3, 2/3] := by
        ext i; fin_cases i <;> norm_num
      exact hsub3 (e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))

/-- `conv (Kw ∪ {(-2,0)})` is a quadrilateral. -/
theorem Qminus_eq : convexHull ℝ (insert (!₂[-2, 0] : E) Kw)
    = convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E) := by
  have hsub3 : convexHull ℝ ({!₂[0, 1], !₂[-2, 0], !₂[1/3, 2/3]} : Set E)
      ⊆ convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E) := by
    refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · refine insert_subset (subset_convexHull ℝ _ (by simp)) (convexHull_min ?_
      (convex_convexHull ℝ _))
    intro x hx
    simp only [Kgen, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · have e : (4/9 : ℝ) • (!₂[0, (1:ℝ)] : E) + (2/9 : ℝ) • (!₂[-(2:ℝ), 0] : E)
          + (1/3 : ℝ) • (!₂[(1:ℝ)/3, 2/3] : E) = !₂[-((1:ℝ)/3), 2/3] := by
        ext i; fin_cases i <;> norm_num
      exact hsub3 (e ▸ PlanarArea.mem_convexHull_triple (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))
    · exact mem_insert_of_mem _ (subset_convexHull ℝ _ (by simp [Kgen]))

/-! The four edges of `Q⁺`. -/

theorem Qplus_e1 : convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)
    ⊆ {p : E | 1 * p 0 + 2 * p 1 ≤ 2} :=
  PlanarArea.convexHull_quad_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qplus_e2 : convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)
    ⊆ {p : E | 2 ≤ 1 * p 0 + 4 * p 1} :=
  PlanarArea.convexHull_quad_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qplus_e3 : convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)
    ⊆ {p : E | 1 ≤ 1 * p 0 + 2 * p 1} :=
  PlanarArea.convexHull_quad_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qplus_e4 : convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)
    ⊆ {p : E | (-1) * p 0 + 1 * p 1 ≤ 1} :=
  PlanarArea.convexHull_quad_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qminus_e1 : convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
    ⊆ {p : E | (-1) * p 0 + 2 * p 1 ≤ 2} :=
  PlanarArea.convexHull_quad_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qminus_e2 : convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
    ⊆ {p : E | 2 ≤ (-1) * p 0 + 4 * p 1} :=
  PlanarArea.convexHull_quad_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qminus_e3 : convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
    ⊆ {p : E | 1 ≤ (-1) * p 0 + 2 * p 1} :=
  PlanarArea.convexHull_quad_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem Qminus_e4 : convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
    ⊆ {p : E | 1 * p 0 + 1 * p 1 ≤ 1} :=
  PlanarArea.convexHull_quad_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `Q⁺` splits along the `y`-axis into a big right triangle and the kite's left
half. -/
theorem Qplus_eq_union :
    convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)
      = convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1]} : Set E)
        ∪ convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  refine subset_antisymm (fun p hp => ?_) (union_subset ?_ ?_)
  · have h1 : 1 * p 0 + 2 * p 1 ≤ 2 := Qplus_e1 hp
    have h2 : 2 ≤ 1 * p 0 + 4 * p 1 := Qplus_e2 hp
    have h3 : 1 ≤ 1 * p 0 + 2 * p 1 := Qplus_e3 hp
    have h4 : (-1) * p 0 + 1 * p 1 ≤ 1 := Qplus_e4 hp
    rcases le_total 0 (p 0) with h | h
    · refine Or.inl ?_
      have e : (2 - 2 * p 1 - p 0) • (!₂[0, (1:ℝ)/2] : E)
          + (p 0 / 2) • (!₂[(2:ℝ), 0] : E)
          + (2 * p 1 + p 0 / 2 - 1) • (!₂[0, (1:ℝ)] : E) = p := by
        ext i
        fin_cases i
        · simp
        · simp
          ring
      refine e ▸ PlanarArea.mem_convexHull_triple ?_ ?_ ?_ ?_
      · linarith
      · linarith
      · linarith
      · ring
    · exact Or.inr (Kw_left p h4 h3 h)
  · refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp

/-- `Q⁻` splits along the `y`-axis into a big left triangle and the kite's right
half. -/
theorem Qminus_eq_union :
    convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
      = convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1]} : Set E)
        ∪ convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E) := by
  refine subset_antisymm (fun p hp => ?_) (union_subset ?_ ?_)
  · have h1 : (-1) * p 0 + 2 * p 1 ≤ 2 := Qminus_e1 hp
    have h2 : 2 ≤ (-1) * p 0 + 4 * p 1 := Qminus_e2 hp
    have h3 : 1 ≤ (-1) * p 0 + 2 * p 1 := Qminus_e3 hp
    have h4 : 1 * p 0 + 1 * p 1 ≤ 1 := Qminus_e4 hp
    rcases le_total (p 0) 0 with h | h
    · refine Or.inl ?_
      have e : (2 - 2 * p 1 + p 0) • (!₂[0, (1:ℝ)/2] : E)
          + (-(p 0) / 2) • (!₂[-(2:ℝ), 0] : E)
          + (2 * p 1 - p 0 / 2 - 1) • (!₂[0, (1:ℝ)] : E) = p := by
        ext i
        fin_cases i
        · simp
        · simp
          ring
      refine e ▸ PlanarArea.mem_convexHull_triple ?_ ?_ ?_ ?_
      · linarith
      · linarith
      · linarith
      · ring
    · exact Or.inr (Kw_right p (by linarith) h4 h)
  · refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · refine convexHull_mono (fun x hx => ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp

theorem volume_Qplus :
    volume (convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E))
      = ENNReal.ofReal (7/12) := by
  have hA : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1]} : Set E),
      (0 : ℝ) ≤ 1 * p 0 + 0 * p 1 :=
    PlanarArea.convexHull_triple_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E),
      1 * p 0 + 0 * p 1 ≤ 0 :=
    PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
  rw [Qplus_eq_union, PlanarArea.volume_union_triangles (Or.inl one_ne_zero) hA hB]
  congr 1
  norm_num [PlanarArea.det2, PlanarArea.sub_apply']

theorem volume_Qminus :
    volume (convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E))
      = ENNReal.ofReal (7/12) := by
  have hA : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[1/3, 2/3], !₂[0, 1]} : Set E),
      (0 : ℝ) ≤ 1 * p 0 + 0 * p 1 :=
    PlanarArea.convexHull_triple_le_of_vertices (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ p ∈ convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1]} : Set E),
      1 * p 0 + 0 * p 1 ≤ 0 :=
    PlanarArea.convexHull_triple_ge_of_vertices (by norm_num) (by norm_num) (by norm_num)
  rw [Qminus_eq_union, union_comm,
    PlanarArea.volume_union_triangles (Or.inl one_ne_zero) hA hB]
  congr 1
  norm_num [PlanarArea.det2, PlanarArea.sub_apply']

theorem Kw_subset_Qplus :
    Kw ⊆ convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  rw [← Qplus_eq]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

theorem Kw_subset_Qminus :
    Kw ⊆ convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E) := by
  rw [← Qminus_eq]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

theorem U'_eq : (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))
    = convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
      ∪ convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) := by
  refine subset_antisymm (iUnion₂_subset fun v hv => ?_) (union_subset ?_ ?_)
  · simp only [Vw', Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Qminus_eq ▸ subset_union_left
    · rw [Umid_eq]
      exact Kw_subset_Qminus.trans subset_union_left
    · exact Qplus_eq ▸ subset_union_right
  · exact Qminus_eq ▸ subset_iUnion₂_of_subset _ (by simp [Vw']) (le_refl _)
  · exact Qplus_eq ▸ subset_iUnion₂_of_subset _ (by simp [Vw']) (le_refl _)

theorem Qminus_inter_Qplus :
    convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E)
      ∩ convexHull ℝ ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E) = Kw := by
  refine subset_antisymm (fun p hp => ?_) (subset_inter Kw_subset_Qminus Kw_subset_Qplus)
  have a3 : 1 ≤ (-1) * p 0 + 2 * p 1 := Qminus_e3 hp.1
  have a4 : 1 * p 0 + 1 * p 1 ≤ 1 := Qminus_e4 hp.1
  have b3 : 1 ≤ 1 * p 0 + 2 * p 1 := Qplus_e3 hp.2
  have b4 : (-1) * p 0 + 1 * p 1 ≤ 1 := Qplus_e4 hp.2
  exact mem_Kw_of_edges p (by linarith) a4 b4 b3

/-- **`|U'| = 1`.** -/
theorem volume_U'_eq : (volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))).toReal = 1 := by
  have hkey := measure_union_add_inter₀ (μ := volume)
    (convexHull ℝ ({!₂[0, 1/2], !₂[-2, 0], !₂[0, 1], !₂[1/3, 2/3]} : Set E))
    ((convex_convexHull ℝ
      ({!₂[0, 1/2], !₂[2, 0], !₂[0, 1], !₂[-(1/3), 2/3]} : Set E)).nullMeasurableSet volume)
  rw [← U'_eq, Qminus_inter_Qplus, volume_Qminus, volume_Qplus, volume_Kw] at hkey
  have hUtop : volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw)) ≠ ⊤ :=
    volume_U_ne_top Kw_subset_C'
  have := congrArg ENNReal.toReal hkey
  rw [ENNReal.toReal_add hUtop ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/6),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 7/12)] at this
  linarith

/-- `C = conv Vw` has positive area, since it contains `Kw`. -/
theorem C_volume_pos : 0 < volume (convexHull ℝ (Vw : Set E)) :=
  lt_of_lt_of_le Kw_volume_pos (measure_mono Kw_subset_C)

/-- `C = conv Vw'` has positive area, since it contains `Kw`. -/
theorem C'_volume_pos : 0 < volume (convexHull ℝ (Vw' : Set E)) :=
  lt_of_lt_of_le Kw_volume_pos (measure_mono Kw_subset_C')

/-- **Nontriviality witness 1a — the hypotheses of `S_zero` are simultaneously
satisfiable, nondegenerately** (`Kw` is not a point, `Vw` has three vertices),
**and outside the trivial regime**: `0 < |Kw|` and `0 < |conv Vw|`.  The last
two conjuncts are what put the witness in the only regime where S° has content
— at `|K| = 0` the conclusion is closed by `rw; simp` (auditor fix F-B).
Fully proved.  Named rather than anonymous so that `#print axioms` can be run
on it; the §5.3 `example` form is the alias immediately below. -/
theorem witness_equality_hypotheses :
    Convex ℝ Kw ∧ IsCompact Kw ∧ Kw.Nonempty ∧ Vw.Nonempty ∧
      Kw ⊆ convexHull ℝ (Vw : Set E) ∧ (∃ x ∈ Kw, ∃ y ∈ Kw, x ≠ y) ∧
      0 < volume Kw ∧ 0 < volume (convexHull ℝ (Vw : Set E)) :=
  ⟨Kw_convex, Kw_isCompact, Kw_nonempty, Vw_nonempty, Kw_subset_C, Kw_nontrivial,
    Kw_volume_pos, C_volume_pos⟩

example :
    Convex ℝ Kw ∧ IsCompact Kw ∧ Kw.Nonempty ∧ Vw.Nonempty ∧
      Kw ⊆ convexHull ℝ (Vw : Set E) ∧ (∃ x ∈ Kw, ∃ y ∈ Kw, x ≠ y) ∧
      0 < volume Kw ∧ 0 < volume (convexHull ℝ (Vw : Set E)) :=
  witness_equality_hypotheses

/-- **Nontriviality witness 1b — S° is an EQUALITY at `(Kw, Vw)`**, so the
inequality is sharp and cannot be improved by any additive or multiplicative
constant.  `|K| = 1/6`, `|U| = 1/2`, `|C| = 1`, both sides `= 1/3`.

Fully proved: the three area values rest on `MathLab.Geometry.PlanarArea`. -/
theorem witness_equality_areas :
    (volume Kw).toReal = 1/6 ∧
    (volume (convexHull ℝ (Vw : Set E))).toReal = 1 ∧
    (volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))).toReal = 1/2 ∧
    2 * (volume Kw).toReal * (volume (convexHull ℝ (Vw : Set E))).toReal
      = (volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))).toReal ^ 2
        + (volume Kw).toReal * (volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))).toReal := by
  have hK : (volume Kw).toReal = 1/6 := volume_Kw_eq
  have hC : (volume (convexHull ℝ (Vw : Set E))).toReal = 1 := volume_C_eq
  have hU : (volume (⋃ v ∈ Vw, convexHull ℝ (insert v Kw))).toReal = 1/2 := volume_U_eq
  refine ⟨hK, hC, hU, ?_⟩
  rw [hK, hC, hU]; norm_num

/-- **Nontriviality witness 2a — hypotheses satisfiable in the hypothesis class
the C1 reduction actually supplies** (`K` in the interior of a strictly larger
triangle), **and outside the trivial regime** (`0 < |Kw|`, `0 < |conv Vw'|` —
auditor fix F-B).  Fully proved. -/
theorem witness_strict_hypotheses :
    Convex ℝ Kw ∧ IsCompact Kw ∧ Kw.Nonempty ∧ Vw'.Nonempty ∧
      Kw ⊆ convexHull ℝ (Vw' : Set E) ∧ (∃ x ∈ Kw, ∃ y ∈ Kw, x ≠ y) ∧
      0 < volume Kw ∧ 0 < volume (convexHull ℝ (Vw' : Set E)) :=
  ⟨Kw_convex, Kw_isCompact, Kw_nonempty, Vw'_nonempty, Kw_subset_C', Kw_nontrivial,
    Kw_volume_pos, C'_volume_pos⟩

example :
    Convex ℝ Kw ∧ IsCompact Kw ∧ Kw.Nonempty ∧ Vw'.Nonempty ∧
      Kw ⊆ convexHull ℝ (Vw' : Set E) ∧ (∃ x ∈ Kw, ∃ y ∈ Kw, x ≠ y) ∧
      0 < volume Kw ∧ 0 < volume (convexHull ℝ (Vw' : Set E)) :=
  witness_strict_hypotheses

/-- **Nontriviality witness 2b — S° is STRICT at `(Kw, Vw')`**, so the
hypotheses do not force equality and the statement is not secretly an identity.
`|K| = 1/6`, `|U| = 1`, `|C| = 2`; `7/6 > 2/3`.  Fully proved. -/
theorem witness_strict_areas :
    (volume Kw).toReal = 1/6 ∧
    (volume (convexHull ℝ (Vw' : Set E))).toReal = 2 ∧
    (volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))).toReal = 1 ∧
    2 * (volume Kw).toReal * (volume (convexHull ℝ (Vw' : Set E))).toReal
      < (volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))).toReal ^ 2
        + (volume Kw).toReal * (volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))).toReal := by
  have hK : (volume Kw).toReal = 1/6 := volume_Kw_eq
  have hC : (volume (convexHull ℝ (Vw' : Set E))).toReal = 2 := volume_C'_eq
  have hU : (volume (⋃ v ∈ Vw', convexHull ℝ (insert v Kw))).toReal = 1 := volume_U'_eq
  refine ⟨hK, hC, hU, ?_⟩
  rw [hK, hC, hU]; norm_num

/-! ## Axiom report (conventions.md §5.6)

Final audited result: `S_zero_ennreal`, `S_zero`, `polygonal_b12`, and
`compact_export` each have exactly `[propext, Classical.choice, Quot.sound]`.
The production path uses B99 and excludes general B91 and every `sorryAx`
declaration.  There is no local `sorry` in this file, and all five witness area
values are kernel-checked.
-/

#print axioms S_zero
#print axioms S_zero_ennreal
#print axioms S_zero_toReal_of_ennreal
#print axioms nonempty_of_convexHull_superset
#print axioms S_zero_false_at_V_empty
#print axioms volume_U_ne_top
#print axioms U_nullMeasurableSet
#print axioms convexHull_union_eq_convexHull
#print axioms witness_equality_hypotheses
#print axioms witness_strict_hypotheses
#print axioms witness_equality_areas
#print axioms witness_strict_areas
#print axioms Kw_volume_pos
#print axioms volume_Kw
#print axioms volume_C_eq
#print axioms volume_C'_eq
#print axioms volume_U_eq
#print axioms volume_U'_eq
#print axioms Kw_eq_union
#print axioms Uminus_inter_Uplus
#print axioms Qminus_inter_Qplus

end MathLab.P5
