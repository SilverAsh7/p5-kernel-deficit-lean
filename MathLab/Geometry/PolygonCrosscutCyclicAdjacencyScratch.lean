/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.FiniteCyclicAdjacencyRigidityScratch
import Mathlib.Data.ZMod.Basic

/-!
# The finite crossing obstruction behind cyclic crosscut adjacency

If an edge of one Hamiltonian cyclic order is not an edge of a second cyclic
order on the same finite set, another edge of the first order alternates with
it in the second order.  This is the finite combinatorial step needed before
applying the Jordan-crosscut alternating-arcs theorem.

The proof is stated first for `ZMod`, where cyclic intervals are literal
modular differences, and then transported to the `Fin`/`finRotate` interface
used by `FiniteCyclicAdjacencyRigidityScratch`.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonCrosscutCyclicAdjacencyScratch

/-- `x` lies strictly on the positively oriented cyclic interval from `a` to
`b`.  The endpoints are excluded. -/
def zmodCyclicBetween {m : ℕ} [NeZero m]
    (a b x : ZMod m) : Prop :=
  0 < (x - a).val ∧ (x - a).val < (b - a).val

/-- The pairs `(a,b)` and `(c,d)` alternate in a cyclic order. -/
def zmodCyclicAlternates {m : ℕ} [NeZero m]
    (a b c d : ZMod m) : Prop :=
  (zmodCyclicBetween a b c ∧ zmodCyclicBetween b a d) ∨
    (zmodCyclicBetween a b d ∧ zmodCyclicBetween b a c)

/-- Literal rank-inequality presentation of strict cyclic betweenness on
`Fin`.  This is the interface consumed by a strictly increasing key
enumeration: the first branch is non-wrapping and the second crosses the
rank-zero cut. -/
def finCyclicBetween {m : ℕ} (a b x : Fin m) : Prop :=
  (a < b ∧ a < x ∧ x < b) ∨
    (b < a ∧ (a < x ∨ x < b))

/-- Literal rank-inequality presentation of alternating endpoint pairs. -/
def finCyclicAlternates {m : ℕ} (a b c d : Fin m) : Prop :=
  (finCyclicBetween a b c ∧ finCyclicBetween b a d) ∨
    (finCyclicBetween a b d ∧ finCyclicBetween b a c)

/-- Conjugate a source-to-rank enumeration across the standard
`Fin m ≃ ZMod m` equivalence. -/
def finEnumZMod {m : ℕ} [NeZero m] (enum : Fin m ≃ Fin m) :
    ZMod m ≃ ZMod m :=
  (ZMod.finEquiv m).symm.toEquiv.trans
    (enum.trans (ZMod.finEquiv m).toEquiv)

@[simp] theorem finEnumZMod_apply {m : ℕ} [NeZero m]
    (enum : Fin m ≃ Fin m) (i : Fin m) :
    finEnumZMod enum (ZMod.finEquiv m i) =
      ZMod.finEquiv m (enum i) := by
  simp [finEnumZMod]

@[simp] theorem zmod_finEquiv_val {m : ℕ} [NeZero m]
    (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rfl

@[simp] theorem zmod_finEquiv_finRotate {m : ℕ} [NeZero m]
    (i : Fin m) :
    ZMod.finEquiv m (finRotate m i) = ZMod.finEquiv m i + 1 := by
  rw [finRotate_apply]
  simp

@[simp] theorem zmod_finEquiv_finRotate_symm {m : ℕ} [NeZero m]
    (i : Fin m) :
    ZMod.finEquiv m ((finRotate m).symm i) =
      ZMod.finEquiv m i - 1 := by
  rw [finRotate_symm_apply]
  simp

private theorem zmod_finEquiv_sub_val {m : ℕ} [NeZero m]
    (a b : Fin m) :
    (ZMod.finEquiv m a - ZMod.finEquiv m b).val =
      if b ≤ a then a.val - b.val else m + a.val - b.val := by
  by_cases hba : b ≤ a
  · rw [if_pos hba, ZMod.val_sub]
    · simp only [zmod_finEquiv_val]
    · simpa only [zmod_finEquiv_val] using (show b.val ≤ a.val from hba)
  · rw [if_neg hba]
    have hab : a.val < b.val := by
      omega
    have hsub :
        (ZMod.finEquiv m b - ZMod.finEquiv m a).val =
          b.val - a.val := by
      rw [ZMod.val_sub]
      · simp only [zmod_finEquiv_val]
      · simpa only [zmod_finEquiv_val] using
          (show a.val ≤ b.val from hab.le)
    have hsub0 : ZMod.finEquiv m b - ZMod.finEquiv m a ≠ 0 := by
      intro hzero
      apply Fin.ne_of_lt hab
      apply (ZMod.finEquiv m).injective
      exact (sub_eq_zero.mp hzero).symm
    have hneg :
        ZMod.finEquiv m a - ZMod.finEquiv m b =
          -(ZMod.finEquiv m b - ZMod.finEquiv m a) := by ring
    rw [hneg, ZMod.neg_val, if_neg hsub0, hsub]
    have hbLt := b.isLt
    omega

/-- The modular and literal rank-inequality presentations of cyclic
betweenness agree. -/
theorem zmodCyclicBetween_finEquiv_iff {m : ℕ} [NeZero m]
    (a b x : Fin m) :
    zmodCyclicBetween (ZMod.finEquiv m a) (ZMod.finEquiv m b)
        (ZMod.finEquiv m x) ↔
      finCyclicBetween a b x := by
  rw [zmodCyclicBetween, finCyclicBetween,
    zmod_finEquiv_sub_val, zmod_finEquiv_sub_val]
  by_cases hab : a < b
  · rw [if_pos hab.le]
    by_cases hax : a ≤ x
    · rw [if_pos hax]
      omega
    · rw [if_neg hax]
      omega
  · have hba : b ≤ a := by simpa only [Fin.not_lt] using hab
    rcases hba.eq_or_lt with hEq | hbaLt
    · subst b
      simp
    · have hnab : ¬ a ≤ b := not_le_of_gt hbaLt
      rw [if_neg hnab]
      by_cases hax : a ≤ x
      · rw [if_pos hax]
        omega
      · rw [if_neg hax]
        omega

theorem zmodCyclicAlternates_finEquiv_iff {m : ℕ} [NeZero m]
    (a b c d : Fin m) :
    zmodCyclicAlternates
        (ZMod.finEquiv m a) (ZMod.finEquiv m b)
        (ZMod.finEquiv m c) (ZMod.finEquiv m d) ↔
      finCyclicAlternates a b c d := by
  simp only [zmodCyclicAlternates, finCyclicAlternates,
    zmodCyclicBetween_finEquiv_iff]

private theorem exists_adjacent_change_nat (P : ℕ → Prop)
    {a b : ℕ} (hab : a < b)
    (hchange : (P a ∧ ¬ P b) ∨ (¬ P a ∧ P b)) :
    ∃ k : ℕ, a ≤ k ∧ k + 1 ≤ b ∧
      ((P k ∧ ¬ P (k + 1)) ∨ (¬ P k ∧ P (k + 1))) := by
  classical
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
      have habLe : a ≤ b := Nat.lt_succ_iff.mp hab
      by_cases habEq : a = b
      · subst a
        exact ⟨b, le_rfl, le_rfl, hchange⟩
      · have habLt : a < b := lt_of_le_of_ne habLe habEq
        by_cases hlast :
            (P b ∧ ¬ P (b + 1)) ∨ (¬ P b ∧ P (b + 1))
        · exact ⟨b, habLe, le_rfl, hlast⟩
        · have hsame : P b ↔ P (b + 1) := by
            tauto
          have hchange' : (P a ∧ ¬ P b) ∨ (¬ P a ∧ P b) := by
            rcases hchange with h | h
            · exact Or.inl ⟨h.1, fun hb => h.2 (hsame.mp hb)⟩
            · exact Or.inr ⟨fun ha => h.1 ha, hsame.mpr h.2⟩
          obtain ⟨k, hak, hkb, hk⟩ := ih habLt hchange'
          exact ⟨k, hak, hkb.trans (Nat.le_succ b), hk⟩

private theorem two_le_zmod_val_of_ne_zero_one {m : ℕ} [NeZero m]
    (x : ZMod m) (hzero : x ≠ 0) (hone : x ≠ 1) :
    2 ≤ x.val := by
  have hvzero : x.val ≠ 0 := by
    rwa [ne_eq, ZMod.val_eq_zero]
  have hvone : x.val ≠ 1 := by
    intro h
    apply hone
    have hx : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
    rw [h] at hx
    simpa using hx.symm
  omega

private theorem zmod_val_add_neg {m : ℕ} [NeZero m]
    (x : ZMod m) (hx : x ≠ 0) :
    x.val + (-x).val = m := by
  rw [ZMod.neg_val, if_neg hx]
  have hxlt := ZMod.val_lt x
  omega

theorem zmodCyclicBetween_ne_left {m : ℕ} [NeZero m]
    {a b x : ZMod m} (h : zmodCyclicBetween a b x) :
    x ≠ a := by
  intro hxa
  subst x
  simpa [zmodCyclicBetween] using h.1

theorem zmodCyclicBetween_ne_right {m : ℕ} [NeZero m]
    {a b x : ZMod m} (h : zmodCyclicBetween a b x) :
    x ≠ b := by
  intro hxb
  subst x
  exact (lt_irrefl (b - a).val) h.2

/-- Every third point belongs to exactly one of the two strict cyclic
intervals cut out by distinct endpoints. -/
theorem zmodCyclicBetween_or_reverse {m : ℕ} [NeZero m]
    {a b x : ZMod m} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    zmodCyclicBetween a b x ∨ zmodCyclicBetween b a x := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have ht0 : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have htd : x - a ≠ b - a := by
    intro h
    apply hxb
    linear_combination h
  have htval0 : 0 < (x - a).val := by
    have : (x - a).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    omega
  by_cases hforward : (x - a).val < (b - a).val
  · exact Or.inl ⟨htval0, hforward⟩
  · right
    have hvalne : (x - a).val ≠ (b - a).val := by
      intro h
      exact htd ((ZMod.val_injective m) h)
    have hreverseOrder : (b - a).val < (x - a).val := by omega
    have hpoint : x - b = (x - a) - (b - a) := by ring
    have hsubval : ((x - a) - (b - a)).val =
        (x - a).val - (b - a).val :=
      ZMod.val_sub hreverseOrder.le
    have hrev : a - b = -(b - a) := by ring
    have hsum := zmod_val_add_neg (b - a) hd0
    have hxlt := ZMod.val_lt (x - a)
    rw [zmodCyclicBetween, hpoint, hrev, hsubval]
    constructor <;> omega

theorem zmodCyclicBetween_disjoint_reverse {m : ℕ} [NeZero m]
    {a b x : ZMod m} (hab : a ≠ b)
    (hforward : zmodCyclicBetween a b x) :
    ¬ zmodCyclicBetween b a x := by
  intro hreverse
  let d : ZMod m := b - a
  let t : ZMod m := x - a
  have hd0 : d ≠ 0 := by
    dsimp only [d]
    exact sub_ne_zero.mpr (Ne.symm hab)
  have ht0 : t ≠ 0 := by
    dsimp only [t]
    exact sub_ne_zero.mpr
      (zmodCyclicBetween_ne_left (a := a) (b := b) (x := x) hforward)
  have hpoint : x - b = t - d := by
    dsimp only [t, d]
    ring
  have hrev : a - b = -d := by
    dsimp only [d]
    ring
  have htd : t.val < d.val := hforward.2
  have hdtSubVal : (d - t).val = d.val - t.val :=
    ZMod.val_sub htd.le
  have hdt0 : d - t ≠ 0 := by
    intro hzero
    have hval := congrArg ZMod.val hzero
    rw [hdtSubVal, ZMod.val_zero] at hval
    omega
  have htSubNeg : t - d = -(d - t) := by ring
  have htSub : (t - d).val = m + t.val - d.val := by
    rw [htSubNeg, ZMod.neg_val, if_neg hdt0, hdtSubVal]
    have hdlt := ZMod.val_lt d
    omega
  rw [zmodCyclicBetween, hpoint, hrev, htSub] at hreverse
  have hsumD := zmod_val_add_neg d hd0
  dsimp only [t, d] at htd hsumD hreverse
  omega

/-- If a source-successor edge is not adjacent in a second cyclic order,
then a nonincident source-successor edge alternates with it in that second
order.  The four inequalities state explicitly that the two source edges
share no endpoint, which is the form needed by the radial-crosscut
disjointness lemma. -/
theorem exists_source_successor_zmodCyclicAlternates_of_not_adjacent
    {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (enum : ZMod m ≃ ZMod m) (i : ZMod m)
    (hForward : enum (i + 1) ≠ enum i + 1)
    (hBackward : enum (i + 1) ≠ enum i - 1) :
    ∃ j : ZMod m,
      j ≠ i ∧ j ≠ i + 1 ∧
      j + 1 ≠ i ∧ j + 1 ≠ i + 1 ∧
      zmodCyclicAlternates
        (enum i) (enum (i + 1)) (enum j) (enum (j + 1)) := by
  classical
  let _ : Fact (1 < m) := ⟨by omega⟩
  let a : ZMod m := enum i
  let b : ZMod m := enum (i + 1)
  let d : ZMod m := b - a
  have hone0 : (1 : ZMod m) ≠ 0 := one_ne_zero
  have hiSucc : i + 1 ≠ i := by
    intro h
    apply hone0
    apply add_left_cancel (a := i)
    simpa only [add_zero] using h
  have hab : a ≠ b := by
    intro h
    apply hiSucc
    exact enum.injective (by simpa only [a, b] using h.symm)
  have hd0 : d ≠ 0 := by
    dsimp only [d]
    exact sub_ne_zero.mpr (Ne.symm hab)
  have hd1 : d ≠ 1 := by
    intro h
    apply hForward
    change b = a + 1
    calc
      b = a + d := by dsimp only [d]; ring
      _ = a + 1 := by rw [h]
  have hnegd1 : -d ≠ 1 := by
    intro h
    apply hBackward
    change b = a - 1
    calc
      b = a - (-d) := by dsimp only [d]; ring
      _ = a - 1 := by rw [h]
  have hd2 : 2 ≤ d.val :=
    two_le_zmod_val_of_ne_zero_one d hd0 hd1
  have hnegd0 : -d ≠ 0 := neg_ne_zero.mpr hd0
  have hnegd2 : 2 ≤ (-d).val :=
    two_le_zmod_val_of_ne_zero_one (-d) hnegd0 hnegd1
  let u : ZMod m := enum.symm (a + 1)
  let v : ZMod m := enum.symm (b + 1)
  have hEnumU : enum u = a + 1 := enum.apply_symm_apply (a + 1)
  have hEnumV : enum v = b + 1 := enum.apply_symm_apply (b + 1)
  have huI : u ≠ i := by
    intro h
    have heq : a + 1 = a := by
      rw [← hEnumU, h]
    apply hone0
    apply add_left_cancel (a := a)
    simpa only [add_zero] using heq
  have huSucc : u ≠ i + 1 := by
    intro h
    apply hForward
    calc
      enum (i + 1) = enum u := by rw [h]
      _ = a + 1 := hEnumU
      _ = enum i + 1 := rfl
  have hvI : v ≠ i := by
    intro h
    apply hBackward
    have heq : a = b + 1 := by
      calc
        a = enum i := rfl
        _ = enum v := by rw [h]
        _ = b + 1 := hEnumV
    change b = a - 1
    rw [heq]
    ring
  have hvSucc : v ≠ i + 1 := by
    intro h
    have heq : b + 1 = b := by
      rw [← hEnumV, h]
    apply hone0
    apply add_left_cancel (a := b)
    simpa only [add_zero] using heq
  let ku : ℕ := (u - i).val
  let kv : ℕ := (v - i).val
  have hku2 : 2 ≤ ku := by
    apply two_le_zmod_val_of_ne_zero_one (u - i)
    · exact sub_ne_zero.mpr huI
    · intro h
      apply huSucc
      linear_combination h
  have hkv2 : 2 ≤ kv := by
    apply two_le_zmod_val_of_ne_zero_one (v - i)
    · exact sub_ne_zero.mpr hvI
    · intro h
      apply hvSucc
      linear_combination h
  have hkuLt : ku < m := ZMod.val_lt (u - i)
  have hkvLt : kv < m := ZMod.val_lt (v - i)
  have huCoord : i + (ku : ZMod m) = u := by
    rw [show (ku : ZMod m) = u - i by
      exact ZMod.natCast_zmod_val (u - i)]
    ring
  have hvCoord : i + (kv : ZMod m) = v := by
    rw [show (kv : ZMod m) = v - i by
      exact ZMod.natCast_zmod_val (v - i)]
    ring
  let P : ℕ → Prop := fun k =>
    zmodCyclicBetween a b (enum (i + (k : ZMod m)))
  have hPku : P ku := by
    dsimp only [P]
    rw [huCoord, hEnumU, zmodCyclicBetween]
    have hdiff : a + 1 - a = (1 : ZMod m) := by ring
    rw [hdiff, ZMod.val_one]
    dsimp only [d] at hd2
    omega
  have hReverseV : zmodCyclicBetween b a (enum (i + (kv : ZMod m))) := by
    rw [hvCoord, hEnumV, zmodCyclicBetween]
    have hdiff : b + 1 - b = (1 : ZMod m) := by ring
    have hrev : a - b = -d := by
      dsimp only [d]
      ring
    rw [hdiff, hrev, ZMod.val_one]
    omega
  have hNotPkv : ¬ P kv := by
    dsimp only [P]
    exact zmodCyclicBetween_disjoint_reverse
      (a := b) (b := a) (x := enum (i + (kv : ZMod m)))
      hab.symm hReverseV
  have hkuNeKv : ku ≠ kv := by
    intro h
    apply hNotPkv
    simpa only [h] using hPku
  have hfinish (q : ℕ) (hq2 : 2 ≤ q) (hqTop : q + 1 < m)
      (hqChange :
        (P q ∧ ¬ P (q + 1)) ∨ (¬ P q ∧ P (q + 1))) :
      ∃ j : ZMod m,
        j ≠ i ∧ j ≠ i + 1 ∧
        j + 1 ≠ i ∧ j + 1 ≠ i + 1 ∧
        zmodCyclicAlternates
          (enum i) (enum (i + 1)) (enum j) (enum (j + 1)) := by
    let j : ZMod m := i + (q : ZMod m)
    have hqLt : q < m := by omega
    have hjI : j ≠ i := by
      intro h
      have hcast : (q : ZMod m) = 0 := by
        apply add_left_cancel (a := i)
        simpa only [j, add_zero] using h
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_cast_of_lt hqLt, ZMod.val_zero] at hval
      omega
    have hjSucc : j ≠ i + 1 := by
      intro h
      have hcast : (q : ZMod m) = 1 := by
        apply add_left_cancel (a := i)
        simpa only [j] using h
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_cast_of_lt hqLt, ZMod.val_one] at hval
      omega
    have hjNext : j + 1 = i + ((q + 1 : ℕ) : ZMod m) := by
      dsimp only [j]
      push_cast
      ring
    have hjNextI : j + 1 ≠ i := by
      intro h
      have hcast : ((q + 1 : ℕ) : ZMod m) = 0 := by
        apply add_left_cancel (a := i)
        calc
          i + ((q + 1 : ℕ) : ZMod m) = j + 1 := hjNext.symm
          _ = i := h
          _ = i + 0 := by rw [add_zero]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_cast_of_lt hqTop, ZMod.val_zero] at hval
      omega
    have hjNextSucc : j + 1 ≠ i + 1 := by
      intro h
      apply hjI
      exact add_right_cancel h
    have hEnumJI : enum j ≠ a := by
      intro h
      apply hjI
      apply enum.injective
      simpa only [a] using h
    have hEnumJSucc : enum j ≠ b := by
      intro h
      apply hjSucc
      apply enum.injective
      simpa only [b] using h
    have hEnumNextI : enum (j + 1) ≠ a := by
      intro h
      apply hjNextI
      apply enum.injective
      simpa only [a] using h
    have hEnumNextSucc : enum (j + 1) ≠ b := by
      intro h
      apply hjNextSucc
      apply enum.injective
      simpa only [b] using h
    have hPj : P q ↔ zmodCyclicBetween a b (enum j) := by
      rfl
    have hPnext : P (q + 1) ↔
        zmodCyclicBetween a b (enum (j + 1)) := by
      dsimp only [P]
      rw [← hjNext]
    refine ⟨j, hjI, hjSucc, hjNextI, hjNextSucc, ?_⟩
    change zmodCyclicAlternates a b (enum j) (enum (j + 1))
    rcases hqChange with hchange | hchange
    · left
      refine ⟨hPj.mp hchange.1, ?_⟩
      rcases zmodCyclicBetween_or_reverse hab
          hEnumNextI hEnumNextSucc with hforward | hreverse
      · exact False.elim (hchange.2 (hPnext.mpr hforward))
      · exact hreverse
    · right
      refine ⟨hPnext.mp hchange.2, ?_⟩
      rcases zmodCyclicBetween_or_reverse hab
          hEnumJI hEnumJSucc with hforward | hreverse
      · exact False.elim (hchange.1 (hPj.mpr hforward))
      · exact hreverse
  rcases lt_or_gt_of_ne hkuNeKv with hkuKv | hkvKu
  · obtain ⟨q, hkuq, hqkv, hqChange⟩ :=
      exists_adjacent_change_nat P hkuKv (Or.inl ⟨hPku, hNotPkv⟩)
    exact hfinish q (hku2.trans hkuq)
      (lt_of_le_of_lt hqkv hkvLt) hqChange
  · obtain ⟨q, hkvq, hqku, hqChange⟩ :=
      exists_adjacent_change_nat P hkvKu (Or.inr ⟨hNotPkv, hPku⟩)
    exact hfinish q (hkv2.trans hkvq)
      (lt_of_le_of_lt hqku hkuLt) hqChange

/-- `Fin`/`finRotate` form of the crossing obstruction.  The equivalence
`enum` follows the convention of `exists_equiv_strictMono_key`: it sends a
source index to its rank in the second cyclic order. -/
theorem exists_source_successor_finCyclicAlternates_of_not_adjacent
    {m : ℕ} (hm : 4 ≤ m) (enum : Fin m ≃ Fin m) (i : Fin m)
    (hForward : enum (finRotate m i) ≠ finRotate m (enum i))
    (hBackward : enum (finRotate m i) ≠
      (finRotate m).symm (enum i)) :
    ∃ j : Fin m,
      j ≠ i ∧ j ≠ finRotate m i ∧
      finRotate m j ≠ i ∧
      finRotate m j ≠ finRotate m i ∧
      finCyclicAlternates
        (enum i) (enum (finRotate m i))
        (enum j) (enum (finRotate m j)) := by
  let _ : NeZero m := ⟨by omega⟩
  let zf : Fin m ≃+* ZMod m := ZMod.finEquiv m
  let enumZ : ZMod m ≃ ZMod m := finEnumZMod enum
  have hForwardZ :
      enumZ (zf i + 1) ≠ enumZ (zf i) + 1 := by
    intro h
    apply hForward
    apply zf.injective
    calc
      zf (enum (finRotate m i)) =
          enumZ (zf (finRotate m i)) := by
            rw [finEnumZMod_apply]
      _ = enumZ (zf i + 1) := by rw [zmod_finEquiv_finRotate]
      _ = enumZ (zf i) + 1 := h
      _ = zf (enum i) + 1 := by rw [finEnumZMod_apply]
      _ = zf (finRotate m (enum i)) := by
        rw [zmod_finEquiv_finRotate]
  have hBackwardZ :
      enumZ (zf i + 1) ≠ enumZ (zf i) - 1 := by
    intro h
    apply hBackward
    apply zf.injective
    calc
      zf (enum (finRotate m i)) =
          enumZ (zf (finRotate m i)) := by
            rw [finEnumZMod_apply]
      _ = enumZ (zf i + 1) := by rw [zmod_finEquiv_finRotate]
      _ = enumZ (zf i) - 1 := h
      _ = zf (enum i) - 1 := by rw [finEnumZMod_apply]
      _ = zf ((finRotate m).symm (enum i)) := by
        rw [zmod_finEquiv_finRotate_symm]
  obtain ⟨jz, hjI, hjSucc, hjNextI, hjNextSucc, hAlt⟩ :=
    exists_source_successor_zmodCyclicAlternates_of_not_adjacent
      hm enumZ (zf i) hForwardZ hBackwardZ
  let j : Fin m := zf.symm jz
  have hjz : zf j = jz := zf.apply_symm_apply jz
  have hiNextZ : zf (finRotate m i) = zf i + 1 :=
    zmod_finEquiv_finRotate i
  have hjNextZ : zf (finRotate m j) = jz + 1 := by
    rw [zmod_finEquiv_finRotate, hjz]
  have hjNeI : j ≠ i := by
    intro h
    apply hjI
    rw [← hjz, h]
  have hjNeSucc : j ≠ finRotate m i := by
    intro h
    apply hjSucc
    rw [← hjz, h, hiNextZ]
  have hjNextNeI : finRotate m j ≠ i := by
    intro h
    apply hjNextI
    rw [← hjNextZ, h]
  have hjNextNeSucc : finRotate m j ≠ finRotate m i := by
    intro h
    apply hjNextSucc
    rw [← hjNextZ, h, hiNextZ]
  have hAltZ : zmodCyclicAlternates
      (zf (enum i)) (zf (enum (finRotate m i)))
      (zf (enum j)) (zf (enum (finRotate m j))) := by
    rw [show jz + 1 = zf (finRotate m j) from hjNextZ.symm,
      show jz = zf j from hjz.symm,
      show zf i + 1 = zf (finRotate m i) from hiNextZ.symm] at hAlt
    simpa only [enumZ, zf, finEnumZMod_apply] using hAlt
  refine ⟨j, hjNeI, hjNeSucc, hjNextNeI, hjNextNeSucc, ?_⟩
  exact (zmodCyclicAlternates_finEquiv_iff
    (enum i) (enum (finRotate m i))
    (enum j) (enum (finRotate m j))).mp hAltZ

/-- On three points every point distinct from `a` is one of its two cyclic
neighbors. -/
theorem fin_three_eq_finRotate_or_symm_of_ne (a b : Fin 3) (hba : b ≠ a) :
    b = finRotate 3 a ∨ b = (finRotate 3).symm a := by
  fin_cases a <;> fin_cases b <;>
    first | exact False.elim (hba rfl) | decide

/-- The three-point case of local rank adjacency is automatic, independently
of any crosscut argument. -/
theorem source_successor_rank_adjacent_of_card_eq_three {m : ℕ}
    (hm : m = 3) (enum : Fin m ≃ Fin m) (i : Fin m) :
    enum (finRotate m i) = finRotate m (enum i) ∨
      enum (finRotate m i) = (finRotate m).symm (enum i) := by
  subst m
  apply fin_three_eq_finRotate_or_symm_of_ne
  apply enum.injective.ne
  fin_cases i <;> decide

/-- Complete finite dichotomy for every cycle of length at least three:
either the chosen source edge is already locally adjacent in rank order, or
for lengths at least four there is a nonincident alternating source edge. -/
theorem source_successor_rank_adjacent_or_finCyclicAlternates
    {m : ℕ} (hm : 3 ≤ m) (enum : Fin m ≃ Fin m) (i : Fin m) :
    (enum (finRotate m i) = finRotate m (enum i) ∨
      enum (finRotate m i) = (finRotate m).symm (enum i)) ∨
      ∃ j : Fin m,
        j ≠ i ∧ j ≠ finRotate m i ∧
        finRotate m j ≠ i ∧
        finRotate m j ≠ finRotate m i ∧
        finCyclicAlternates
          (enum i) (enum (finRotate m i))
          (enum j) (enum (finRotate m j)) := by
  by_cases hm3 : m = 3
  · exact Or.inl (source_successor_rank_adjacent_of_card_eq_three
      hm3 enum i)
  · have hm4 : 4 ≤ m := by omega
    by_cases hForward : enum (finRotate m i) = finRotate m (enum i)
    · exact Or.inl (Or.inl hForward)
    · by_cases hBackward :
          enum (finRotate m i) = (finRotate m).symm (enum i)
      · exact Or.inl (Or.inr hBackward)
      · exact Or.inr
          (exists_source_successor_finCyclicAlternates_of_not_adjacent
            hm4 enum i hForward hBackward)

@[simp] theorem conjugateFinRotate_symm_apply {m : ℕ}
    (enum : Fin m ≃ Fin m) (i : Fin m) :
    (FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate enum).symm i =
      enum.symm ((finRotate m).symm (enum i)) := by
  rfl

/-- Exact `conjugateFinRotate` form of the complete finite dichotomy. -/
theorem source_successor_local_adjacency_or_finCyclicAlternates
    {m : ℕ} (hm : 3 ≤ m) (enum : Fin m ≃ Fin m) (i : Fin m) :
    (finRotate m i =
        FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate enum i ∨
      finRotate m i =
        (FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate enum).symm i) ∨
      ∃ j : Fin m,
        j ≠ i ∧ j ≠ finRotate m i ∧
        finRotate m j ≠ i ∧
        finRotate m j ≠ finRotate m i ∧
        finCyclicAlternates
          (enum i) (enum (finRotate m i))
          (enum j) (enum (finRotate m j)) := by
  rcases source_successor_rank_adjacent_or_finCyclicAlternates
      hm enum i with (hForward | hBackward) | hAlt
  · left
    left
    apply enum.injective
    simpa only [FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate_apply,
      Equiv.apply_symm_apply] using hForward
  · left
    right
    apply enum.injective
    simpa only [conjugateFinRotate_symm_apply,
      Equiv.apply_symm_apply] using hBackward
  · exact Or.inr hAlt

/-- Pairwise exclusion of alternating nonincident source edges gives exactly
the local-adjacency hypothesis consumed by
`conjugateFinRotate_forward_of_anchor`.  The `m = 3` case is discharged by
the automatic-neighbor lemma above; the alternating obstruction is used only
when `m ≥ 4`. -/
theorem local_adjacency_of_no_finCyclicAlternates
    {m : ℕ} (hm : 3 ≤ m) (enum : Fin m ≃ Fin m)
    (hNoAlternating : ∀ i j : Fin m,
      j ≠ i → j ≠ finRotate m i →
      finRotate m j ≠ i →
      finRotate m j ≠ finRotate m i →
      ¬ finCyclicAlternates
        (enum i) (enum (finRotate m i))
        (enum j) (enum (finRotate m j))) :
    ∀ i : Fin m,
      finRotate m i =
          FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate enum i ∨
        finRotate m i =
          (FiniteCyclicAdjacencyRigidityScratch.conjugateFinRotate enum).symm i := by
  intro i
  rcases source_successor_local_adjacency_or_finCyclicAlternates
      hm enum i with hAdjacent | ⟨j, hjI, hjSucc, hjNextI, hjNextSucc, hAlt⟩
  · exact hAdjacent
  · exact False.elim
      (hNoAlternating i j hjI hjSucc hjNextI hjNextSucc hAlt)

/-- Trap-2 witness for the nonadjacent-edge hypotheses: swapping ranks one
and two in a four-cycle makes the source edge `0 → 1` a genuine rank
diagonal. -/
theorem not_adjacent_edge_hypotheses_nonempty :
    ∃ (enum : Fin 4 ≃ Fin 4) (i : Fin 4),
      enum (finRotate 4 i) ≠ finRotate 4 (enum i) ∧
      enum (finRotate 4 i) ≠ (finRotate 4).symm (enum i) := by
  refine ⟨Equiv.swap (1 : Fin 4) 2, 0, ?_, ?_⟩ <;> decide

#print axioms exists_source_successor_zmodCyclicAlternates_of_not_adjacent
#print axioms exists_source_successor_finCyclicAlternates_of_not_adjacent
#print axioms source_successor_rank_adjacent_or_finCyclicAlternates
#print axioms source_successor_local_adjacency_or_finCyclicAlternates
#print axioms local_adjacency_of_no_finCyclicAlternates
#print axioms not_adjacent_edge_hypotheses_nonempty

end MathLab.PolygonRearrangement.PolygonCrosscutCyclicAdjacencyScratch
