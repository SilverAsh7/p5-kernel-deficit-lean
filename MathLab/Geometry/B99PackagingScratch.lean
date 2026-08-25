import MathLab.Geometry.PolygonRearrangement

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace MathLab.PolygonRearrangement.B99PackagingScratch

private theorem sum_map_sum_eq_sum_flatten (blocks : List (List E)) :
    (blocks.map List.sum).sum = blocks.flatten.sum := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons,
        List.sum_append, ih]

/-- A nonempty source-consecutive block of polygon edges telescopes to the
chord from its first vertex to the successor of its final source index. -/
theorem sum_edgeVec_of_sourceChain {n : ℕ} (F : Polygon E n)
    (a : Fin n) (l : List (Fin n))
    (hchain : (a :: l).IsChain fun i j => finRotate n i = j) :
    ((a :: l).map (edgeVec F)).sum =
      F (finRotate n ((a :: l).getLast (by simp))) - F a := by
  induction l generalizing a with
  | nil => simp [edgeVec]
  | cons b l ih =>
      have hab : finRotate n a = b := hchain.rel
      have htail : (b :: l).IsChain fun i j => finRotate n i = j := hchain.tail
      rw [List.map_cons, List.sum_cons, ih b htail]
      simp only [edgeVec]
      have hlast :
          (a :: b :: l).getLast (by simp) = (b :: l).getLast (by simp) := by
        simp
      rw [hlast, hab]
      module

/-- Every cyclic cut of the literal finite source order remains chained by
the cyclic-successor permutation. -/
theorem finRange_rotate_isChain_finRotate {n : ℕ} (hn : 0 < n) (cut : ℕ) :
    ((List.finRange n).rotate cut).IsChain fun i j => finRotate n i = j := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  apply Fin.ext
  simp only [List.length_rotate, List.length_finRange] at hi
  simp [List.getElem_rotate, finRotate_apply, Fin.add_def, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]

/-- Every chunk produced by splitting a cyclic source cut is itself a
source-consecutive edge block. -/
theorem isChain_finRotate_of_mem_splitBy_finRange_rotate {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool)
    {block : List (Fin n)}
    (hblock : block ∈ ((List.finRange n).rotate cut).splitBy r) :
    block.IsChain fun i j => finRotate n i = j := by
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hsource : source.IsChain fun i j => finRotate n i = j :=
    finRange_rotate_isChain_finRotate hn cut
  have hflat : blocks.flatten = source := List.flatten_splitBy r source
  have hnils : [] ∉ blocks := List.nil_notMem_splitBy r source
  have hall := (List.isChain_flatten hnils).mp (by simpa [hflat] using hsource) |>.1
  simpa [finRotate_apply] using
    hall block (by simpa [blocks, source] using hblock)

/-- Consecutive chunks of a split cyclic source cut meet at literal cyclic
successor indices. -/
theorem splitBy_finRange_rotate_boundaryChain {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool) :
    (((List.finRange n).rotate cut).splitBy r).IsChain fun b₁ b₂ =>
      ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
        finRotate n (b₁.getLast h₁) = b₂.head h₂ := by
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hsource : source.IsChain fun i j => finRotate n i = j :=
    finRange_rotate_isChain_finRotate hn cut
  have hflat : blocks.flatten = source := List.flatten_splitBy r source
  have hnils : [] ∉ blocks := List.nil_notMem_splitBy r source
  have hbetween :=
    (List.isChain_flatten hnils).mp (by simpa [hflat] using hsource) |>.2
  have hout : blocks.IsChain (fun b₁ b₂ =>
      ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
        finRotate n (b₁.getLast h₁) = b₂.head h₂) := by
    refine hbetween.imp ?_
    intro b₁ b₂ hrel
    intro h₁ h₂
    simpa [finRotate_apply] using
      hrel _ (List.getLast_mem_getLast? h₁) _ (List.head_mem_head? h₂)
  simpa [blocks, source] using hout

/-- The final index of a full cyclic source cut advances to its first index. -/
theorem finRotate_getLast_finRange_rotate_eq_head {n : ℕ}
    (hn : 0 < n) (cut : ℕ) :
    let source := (List.finRange n).rotate cut
    let hs : source ≠ [] := by
      intro h
      have h' : (List.finRange n).rotate cut = [] := h
      simpa [Nat.ne_of_gt hn] using h'
    finRotate n (source.getLast hs) = source.head hs := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  let source := (List.finRange n).rotate cut
  have hs : source ≠ [] := by simp [source, Nat.ne_of_gt hn]
  rw [List.getLast_eq_getElem hs, List.head_eq_getElem_zero hs]
  apply Fin.ext
  simp only [source, List.getElem_rotate, List.length_rotate,
    List.length_finRange, List.getElem_finRange, finRotate_apply, Fin.val_add,
    Fin.val_one, Fin.val_cast]
  by_cases hn1 : n = 1
  · subst n
    simp
  · have hone : 1 < n := by omega
    have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt hone
    have h1val : (1 : Fin n).val = 1 := h1mod
    rw [h1val, Nat.zero_add]
    calc
      ((n - 1 + cut) % n + 1) % n = (n - 1 + cut + 1) % n := by
        simpa [h1mod] using (Nat.add_mod (n - 1 + cut) 1 n).symm
      _ = (cut + n) % n := by congr 1 <;> omega
      _ = cut % n := Nat.add_mod_right cut n

/-- An ordinary chain plus its closing relation yields the uniform cyclic
successor relation on `Fin l.length`. -/
theorem isChain_rel_get_finRotate_of_wrap {α : Type*}
    {R : α → α → Prop} {l : List α} (hl : l ≠ [])
    (hchain : l.IsChain R) (hwrap : R (l.getLast hl) (l.head hl))
    (i : Fin l.length) : R (l.get i) (l.get (finRotate l.length i)) := by
  have hlenpos : 0 < l.length := List.length_pos_iff.mpr hl
  letI : NeZero l.length := ⟨Nat.ne_of_gt hlenpos⟩
  by_cases hi : i.val + 1 < l.length
  · have h := hchain.getElem i.val hi
    have hrot : finRotate l.length i = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hi]
    rw [hrot]
    exact h
  · have hilast : i.val = l.length - 1 := by omega
    have hget : l.get i = l.getLast hl := by
      rw [List.getLast_eq_getElem hl]
      apply congrArg l.get
      exact Fin.ext hilast
    have hrot : finRotate l.length i = ⟨0, hlenpos⟩ := by
      apply Fin.ext
      simp only [finRotate_apply, Fin.val_add, Fin.val_one, hilast]
      by_cases hlen1 : l.length = 1
      · simp [hlen1]
      · have hone : 1 < l.length := by omega
        have h1val : (1 : Fin l.length).val = 1 := Nat.mod_eq_of_lt hone
        rw [h1val, Nat.sub_add_cancel (by omega : 1 ≤ l.length), Nat.mod_self]
    have hzero : l.get ⟨0, hlenpos⟩ = l.head hl := by
      simpa using (List.head_eq_getElem_zero hl).symm
    rw [hget, hrot, hzero]
    exact hwrap

/-- Splitting preserves the two cyclic endpoints: the final element of the
final chunk and first element of the first chunk are the source endpoints. -/
theorem splitBy_last_getLast_first_head_rel {α : Type*}
    (r : α → α → Bool) (l : List α) (hl : l ≠ [])
    (R : α → α → Prop) (hwrap : R (l.getLast hl) (l.head hl))
    (hblocks : l.splitBy r ≠ [])
    (hlast : (l.splitBy r).getLast hblocks ≠ [])
    (hfirst : (l.splitBy r).head hblocks ≠ []) :
    R ((l.splitBy r).getLast hblocks |>.getLast hlast)
      ((l.splitBy r).head hblocks |>.head hfirst) := by
  rw [List.getLast_getLast_splitBy r hl, List.head_head_splitBy r hl]
  exact hwrap

private theorem get_ne_nil_of_nil_not_mem {α : Type*}
    (blocks : List (List α)) (hnil : [] ∉ blocks) (i : Fin blocks.length) :
    blocks.get i ≠ [] := by
  intro h
  exact hnil (h ▸ List.get_mem blocks i)

/-- Polygon whose vertices are the first source vertices of a nonempty cyclic
block partition. -/
def blockHeadPolygon {n : ℕ} (F : Polygon E n)
    (blocks : List (List (Fin n))) (hnil : [] ∉ blocks) :
    Polygon E blocks.length :=
  ⟨fun i => F ((blocks.get i).head (get_ne_nil_of_nil_not_mem blocks hnil i))⟩

/-- If each block is source-consecutive and its last source edge advances to
the next block head, the list of block resultants is exactly the cyclic edge
list of the block-head polygon. -/
theorem ofFn_edgeVec_blockHeadPolygon_eq_blockSums {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n))) (hnil : [] ∉ blocks)
    (hwithin : ∀ block ∈ blocks,
      block.IsChain fun i j => finRotate n i = j)
    (hcyclic : ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (get_ne_nil_of_nil_not_mem blocks hnil i)) =
      (blocks.get (finRotate blocks.length i)).head
        (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i))) :
    List.ofFn (edgeVec (blockHeadPolygon F blocks hnil)) =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
  rw [← List.ofFn_getElem_eq_map blocks
    (fun block => (block.map (edgeVec F)).sum)]
  rw [List.ofFn_inj]
  funext i
  let block := blocks.get i
  have hbmem : block ∈ blocks := List.get_mem blocks i
  have hbne : block ≠ [] := get_ne_nil_of_nil_not_mem blocks hnil i
  have hbchain := hwithin block hbmem
  have htel := sum_edgeVec_of_sourceChain F (block.head hbne) block.tail (by
    rw [List.cons_head_tail hbne]
    exact hbchain)
  have hblock : block.head hbne :: block.tail = block := List.cons_head_tail hbne
  have htel' : (block.map (edgeVec F)).sum =
      F (finRotate n (block.getLast hbne)) - F (block.head hbne) := by
    simpa only [hblock] using htel
  change edgeVec (blockHeadPolygon F blocks hnil) i =
    (block.map (edgeVec F)).sum
  rw [htel']
  simp only [edgeVec, blockHeadPolygon]
  rw [hcyclic i]

/-- Uniform cyclic last-to-next-head relation for all chunks of a split full
source cut, including the final-to-first wrap. -/
theorem splitBy_finRange_rotate_cyclicBoundary {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool) :
    let blocks := ((List.finRange n).rotate cut).splitBy r
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy r _
    ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (get_ne_nil_of_nil_not_mem blocks hnil i)) =
      (blocks.get (finRotate blocks.length i)).head
        (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i)) := by
  dsimp only
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hs : source ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [source] at hlen
    omega
  have hblocks : blocks ≠ [] := List.splitBy_ne_nil.2 hs
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy r source
  let R : List (Fin n) → List (Fin n) → Prop := fun b₁ b₂ =>
    ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
      finRotate n (b₁.getLast h₁) = b₂.head h₂
  have hchain : blocks.IsChain R := by
    simpa [blocks, source, R] using splitBy_finRange_rotate_boundaryChain hn cut r
  have hsourceWrap :
      finRotate n (source.getLast hs) = source.head hs := by
    simpa [source] using finRotate_getLast_finRange_rotate_eq_head hn cut
  have hwrap : R (blocks.getLast hblocks) (blocks.head hblocks) := by
    intro hlast hfirst
    exact splitBy_last_getLast_first_head_rel r source hs
      (fun x y => finRotate n x = y) hsourceWrap hblocks hlast hfirst
  intro i
  have hrel := isChain_rel_get_finRotate_of_wrap hblocks hchain hwrap i
  exact hrel
    (get_ne_nil_of_nil_not_mem blocks hnil i)
    (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i))

/-- The block-resultant edge family is automatically closed whenever the
blocks flatten to a cyclic cut of all source edge indices. -/
def blockResultantWalk {n : ℕ} (F : Polygon E n)
    (blocks : List (List (Fin n))) (cut : ℕ)
    (hflat : blocks.flatten = (List.finRange n).rotate cut) :
    ClosedWalk blocks.length where
  edge i := ((blocks.get i).map (edgeVec F)).sum
  sum_edge_eq_zero := by
    rw [← List.sum_ofFn]
    have hofn :
        List.ofFn (fun i : Fin blocks.length =>
          ((blocks.get i).map (edgeVec F)).sum) =
          blocks.map (fun block => (block.map (edgeVec F)).sum) := by
      simpa using List.ofFn_getElem_eq_map blocks
        (fun block => (block.map (edgeVec F)).sum)
    rw [hofn]
    calc
      (blocks.map fun block => (block.map (edgeVec F)).sum).sum =
          ((blocks.map fun block => block.map (edgeVec F)).map List.sum).sum := by
            simp only [List.map_map, Function.comp_def]
      _ = (blocks.map fun block => block.map (edgeVec F)).flatten.sum :=
        sum_map_sum_eq_sum_flatten _
      _ = (blocks.flatten.map (edgeVec F)).sum := by rw [List.map_flatten]
      _ = (((List.finRange n).rotate cut).map (edgeVec F)).sum := by rw [hflat]
      _ = ((List.finRange n).map (edgeVec F)).sum := by
        exact ((List.rotate_perm (List.finRange n) cut).map (edgeVec F)).sum_eq
      _ = 0 := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        exact sum_edgeVec_eq_zero F

theorem ofFn_blockResultantWalk_edge {n : ℕ} (F : Polygon E n)
    (blocks : List (List (Fin n))) (cut : ℕ)
    (hflat : blocks.flatten = (List.finRange n).rotate cut) :
    List.ofFn (blockResultantWalk F blocks cut hflat).edge =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
  simpa [blockResultantWalk] using List.ofFn_getElem_eq_map blocks
    (fun block => (block.map (edgeVec F)).sum)

private theorem vertex_closedWalkOfPolygon_eq_sub_zero
    {n : ℕ} (F : Polygon E n) (hn : 0 < n) (i : Fin n) :
    (closedWalkOfPolygon F).vertex i = F i - F ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ n =>
      refine Fin.induction ?_ (fun i ih => ?_) i
      · simp only [ClosedWalk.vertex]
        have hidx : (0 : Fin (n + 1)) = ⟨0, hn⟩ := Fin.ext (by simp)
        rw [hidx, sub_self]
        apply Finset.sum_eq_zero
        intro j hj
        exact (Fin.not_lt_zero j (Finset.mem_Iio.mp hj)).elim
      · have hrotate : finRotate (n + 1) i.castSucc = i.succ := by
          apply Fin.ext
          simp
        calc
          (closedWalkOfPolygon F).vertex i.succ =
              (closedWalkOfPolygon F).vertex (finRotate (n + 1) i.castSucc) := by
                rw [hrotate]
          _ = (closedWalkOfPolygon F).vertex i.castSucc +
                (closedWalkOfPolygon F).edge i.castSucc :=
              (closedWalkOfPolygon F).vertex_finRotate i.castSucc
          _ = (F i.castSucc - F ⟨0, Nat.succ_pos n⟩) +
                (F i.succ - F i.castSucc) := by
              rw [ih]
              simp only [edge_closedWalkOfPolygon, edgeVec, hrotate]
          _ = F i.succ - F ⟨0, Nat.succ_pos n⟩ := by module

/-- The identity companion of a positive-length polygon edge walk has exactly
the original polygon's hull area; its prefix-sum vertices are merely a
translation of the source vertices. -/
theorem companionArea_closedWalkOfPolygon_refl
    {n : ℕ} (F : Polygon E n) (hn : 0 < n) :
    (closedWalkOfPolygon F).companionArea (Equiv.refl (Fin n)) = hullArea F := by
  let Q := closedWalkOfPolygon F
  have hvertex (i : Fin n) :
      (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices i =
        F i - F ⟨0, hn⟩ := by
    simpa [Q, ClosedWalk.toPolygon, ClosedWalk.sortedCompanion,
      ClosedWalk.permute, ClosedWalk.vertex] using
        vertex_closedWalkOfPolygon_eq_sub_zero F hn i
  have hrange :
      range (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices =
        (-F ⟨0, hn⟩) +ᵥ range F.vertices := by
    rw [Set.vadd_set_range]
    congr 1
    funext i
    rw [hvertex]
    simp only [vadd_eq_add]
    abel
  unfold ClosedWalk.companionArea hullArea
  rw [show closedWalkOfPolygon F = Q by rfl, hrange, convexHull_vadd]
  congr 1
  change volume ((fun x : E => -F ⟨0, hn⟩ + x) ''
    convexHull ℝ (range F.vertices)) = volume (convexHull ℝ (range F.vertices))
  rw [Set.image_add_left, measure_preimage_add]

/-- Area transport used by the extreme-block packaging: once the block-head
polygon has the same vertex hull as `F`, its identity companion has `F`'s
hull area. -/
theorem companionArea_closedWalkOfPolygon_refl_eq_hullArea
    {n m : ℕ} (F : Polygon E n) (P : Polygon E m) (hm : 0 < m)
    (hhull : convexHull ℝ (range P.vertices) =
      convexHull ℝ (range F.vertices)) :
    (closedWalkOfPolygon P).companionArea (Equiv.refl (Fin m)) = hullArea F := by
  rw [companionArea_closedWalkOfPolygon_refl P hm]
  unfold hullArea
  rw [hhull]

/-- Splitting immediately before every `p`-marked element, provided the first
element is marked, makes the block heads exactly the marked source elements. -/
theorem exists_splitBy_block_head_iff {α : Type*} (p : α → Bool)
    (l : List α) (hl : l ≠ []) (hp0 : p (l.head hl) = true) (x : α) :
    (∃ b ∈ l.splitBy (fun _ y => !p y), ∃ hb : b ≠ [], b.head hb = x) ↔
      x ∈ l ∧ p x = true := by
  let r : α → α → Bool := fun _ y => !p y
  let bs : List (List α) := l.splitBy r
  have hbs : bs ≠ [] := List.splitBy_ne_nil.2 hl
  have hflat : bs.flatten = l := List.flatten_splitBy r l
  constructor
  · rintro ⟨b, hbbs, hb, rfl⟩
    have hheadmem : b.head hb ∈ b := List.head_mem hb
    have hmeml : b.head hb ∈ l := by
      rw [← hflat]
      exact List.mem_flatten.2 ⟨b, hbbs, hheadmem⟩
    refine ⟨hmeml, ?_⟩
    have hbbs' : b ∈ bs := by simpa [bs, r] using hbbs
    obtain ⟨b0, bt, hbsEq⟩ := List.exists_cons_of_ne_nil hbs
    have hbmem : b = b0 ∨ b ∈ bt := by
      rw [hbsEq] at hbbs'
      simpa using hbbs'
    rcases hbmem with rfl | hbmem
    · have hhead := List.head_head_splitBy r hl
      have hbsEq' : l.splitBy r = b :: bt := by simpa [bs] using hbsEq
      have hfirst : b.head hb = l.head hl := by
        simpa only [hbsEq', List.head_cons] using hhead
      rw [hfirst]
      exact hp0
    · let S : List α → List α → Prop := fun a b =>
        ∃ ha : a ≠ [], ∃ hb : b ≠ [], r (a.getLast ha) (b.head hb) = false
      letI : Trans S S S := ⟨by
        intro a b c hab hbc
        rcases hab with ⟨ha, hb, _⟩
        rcases hbc with ⟨_, hc, hbc⟩
        exact ⟨ha, hc, by simpa [r] using hbc⟩⟩
      have hchain : (b0 :: bt).IsChain S := by
        rw [← hbsEq]
        simpa only [S] using List.isChain_getLast_head_splitBy r l
      have hrel : S b0 b := hchain.rel_cons hbmem
      rcases hrel with ⟨_, _, hfalse⟩
      exact Bool.eq_true_of_not_eq_false' (by simpa [S, r] using hfalse)
  · rintro ⟨hxl, hpx⟩
    have hxflat : x ∈ bs.flatten := by simpa [hflat] using hxl
    obtain ⟨b, hbbs, hxb⟩ := List.mem_flatten.mp hxflat
    have hb : b ≠ [] := by
      apply List.ne_nil_of_mem_splitBy
      simpa [bs, r] using hbbs
    refine ⟨b, ?_, hb, ?_⟩
    · simpa [bs, r] using hbbs
    · by_contra hne
      have hxtail : x ∈ b.tail := by
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hb
        simp only [List.head_cons, List.tail_cons] at hne ⊢
        simp only [List.mem_cons] at hxb
        exact hxb.resolve_left (Ne.symm hne)
      let R : α → α → Prop := fun a b => r a b
      letI : Trans R R R := ⟨by
        intro a b c _ hbc
        simpa [R, r] using hbc⟩
      have hbchain : b.IsChain R := by
        simpa only [R] using List.isChain_of_mem_splitBy
          (r := r) (m := b) (by simpa [bs] using hbbs)
      have hrx : R (b.head hb) x := by
        rw [← List.cons_head_tail hb] at hbchain
        exact hbchain.rel_cons hxtail
      simp [R, r, hpx] at hrx

/-- Distinct blocks of a nodup flattened partition have distinct heads; an
injective source polygon therefore gives an injective block-head polygon. -/
theorem blockHeadPolygon_injective_of_flatten_nodup {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n)))
    (hnil : [] ∉ blocks) (hF : Function.Injective F.vertices)
    (hflat : blocks.flatten.Nodup) :
    Function.Injective (blockHeadPolygon F blocks hnil).vertices := by
  have hpw : blocks.Pairwise List.Disjoint := (List.nodup_flatten.mp hflat).2
  intro i j hij
  change F ((blocks.get i).head
      (get_ne_nil_of_nil_not_mem blocks hnil i)) =
    F ((blocks.get j).head
      (get_ne_nil_of_nil_not_mem blocks hnil j)) at hij
  have hhead := hF hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hijlt | hjilt
  · have hd : List.Disjoint (blocks.get i) (blocks.get j) :=
      hpw.rel_get_of_lt hijlt
    have hi : (blocks.get i).head
        (get_ne_nil_of_nil_not_mem blocks hnil i) ∈ blocks.get i :=
      List.head_mem _
    have hj : (blocks.get i).head
        (get_ne_nil_of_nil_not_mem blocks hnil i) ∈ blocks.get j := by
      rw [hhead]
      exact List.head_mem _
    exact (List.disjoint_left.mp hd hi) hj
  · have hd : List.Disjoint (blocks.get j) (blocks.get i) :=
      hpw.rel_get_of_lt hjilt
    have hj : (blocks.get j).head
        (get_ne_nil_of_nil_not_mem blocks hnil j) ∈ blocks.get j :=
      List.head_mem _
    have hi : (blocks.get j).head
        (get_ne_nil_of_nil_not_mem blocks hnil j) ∈ blocks.get i := by
      rw [← hhead]
      exact List.head_mem _
    exact (List.disjoint_left.mp hd hj) hi

/-- The heads of a split are precisely the marked source entries, provided
the first source entry is marked and the source covers the whole index type. -/
theorem range_blockHeadPolygon_splitBy_eq_markerImage {n : ℕ}
    (F : Polygon E n) (p : Fin n → Bool) (source : List (Fin n))
    (hs : source ≠ []) (hcover : ∀ i : Fin n, i ∈ source)
    (hp0 : p (source.head hs) = true) :
    let blocks := source.splitBy (fun _ y => !p y)
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
    range (blockHeadPolygon F blocks hnil).vertices =
      F.vertices '' {i | p i = true} := by
  dsimp only
  let blocks := source.splitBy (fun _ y => !p y)
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    let block := blocks.get j
    have hbmem : block ∈ source.splitBy (fun _ y => !p y) := by
      simpa [blocks, block] using List.get_mem blocks j
    have hbne : block ≠ [] := by
      exact get_ne_nil_of_nil_not_mem blocks hnil j
    have hmarked : p (block.head hbne) = true :=
      (exists_splitBy_block_head_iff p source hs hp0 (block.head hbne)).mp
        ⟨block, hbmem, hbne, rfl⟩ |>.2
    refine ⟨block.head hbne, hmarked, ?_⟩
    rfl
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨block, hbmem, hbne, hhead⟩ :=
      (exists_splitBy_block_head_iff p source hs hp0 i).mpr
        ⟨hcover i, hi⟩
    have hbmem' : block ∈ blocks := by simpa [blocks] using hbmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hbmem'
    refine ⟨j, ?_⟩
    change F ((blocks.get j).head
      (get_ne_nil_of_nil_not_mem blocks hnil j)) = F i
    rw [hhead]

/-- Extreme-point specialization of the marker-image lemma.  This is purely
the finite split/head bookkeeping: all geometry is isolated in `hmark`. -/
theorem range_blockHeadPolygon_splitBy_eq_extremePoints {n : ℕ}
    (F : Polygon E n) (p : Fin n → Bool) (source : List (Fin n))
    (hs : source ≠ []) (hcover : ∀ i : Fin n, i ∈ source)
    (hp0 : p (source.head hs) = true)
    (hmark : ∀ i : Fin n, p i = true ↔
      F i ∈ extremePoints ℝ (convexHull ℝ (range F.vertices))) :
    let blocks := source.splitBy (fun _ y => !p y)
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
    range (blockHeadPolygon F blocks hnil).vertices =
      extremePoints ℝ (convexHull ℝ (range F.vertices)) := by
  dsimp only
  rw [range_blockHeadPolygon_splitBy_eq_markerImage F p source hs hcover hp0]
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (hmark i).mp hi
  · intro hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨i, (hmark i).mpr hx, rfl⟩

/-- Krein--Milman transport for a finite polygon: a polygon whose vertex
range is exactly the extreme-point set has the same convex hull. -/
theorem convexHull_eq_of_range_eq_extremePoints {n m : ℕ}
    (F : Polygon E n) (P : Polygon E m)
    (hrange : range P.vertices =
      extremePoints ℝ (convexHull ℝ (range F.vertices))) :
    convexHull ℝ (range P.vertices) = convexHull ℝ (range F.vertices) := by
  rw [hrange]
  let C : Set E := convexHull ℝ (range F.vertices)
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

/-- A split of a rotated `finRange` has nodup flatten, so it can feed the
block-head injectivity lemma without further partition bookkeeping. -/
theorem flatten_splitBy_finRange_rotate_nodup {n : ℕ} (cut : ℕ)
    (r : Fin n → Fin n → Bool) :
    (((List.finRange n).rotate cut).splitBy r).flatten.Nodup := by
  rw [List.flatten_splitBy]
  exact List.nodup_rotate.mpr (List.nodup_finRange n)

/-- A finite family whose convex hull has nonempty planar interior contains
at least three entries.  No injectivity premise is needed for this count. -/
theorem three_le_of_interior_convexHull_range_nonempty {m : ℕ}
    (P : Polygon E m)
    (hint : (interior (convexHull ℝ (range P.vertices))).Nonempty) :
    3 ≤ m := by
  have hspan : affineSpan ℝ (range P.vertices) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hint
  have hm : 0 < m := by
    simpa using
      (AffineSubspace.card_pos_of_affineSpan_eq_top ℝ E E hspan)
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hvspan : vectorSpan ℝ (range P.vertices) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hspan
  have hle := finrank_vectorSpan_range_add_one_le ℝ P.vertices
  rw [hvspan, finrank_top, finrank_euclideanSpace, Fintype.card_fin,
    Fintype.card_fin] at hle
  simpa using hle

end MathLab.PolygonRearrangement.B99PackagingScratch
