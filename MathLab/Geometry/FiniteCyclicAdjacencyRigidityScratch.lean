/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement

/-!
# Rigidity of local adjacency between finite cyclic orders

For cycles of length at least three, a Hamiltonian traversal of a cycle graph
cannot change direction: doing so would immediately backtrack to the preceding
vertex.  This file packages that elementary fact for the hull-boundary-order
proof and converts the uniform forward branch into the exact rotated strict
one-turn statement used downstream.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.FiniteCyclicAdjacencyRigidityScratch

/-- Reindex the standard cyclic successor through an enumeration.  Here
`enum` sends an index in the first cyclic order to its rank in the second. -/
def conjugateFinRotate {m : ℕ} (enum : Fin m ≃ Fin m) :
    Equiv.Perm (Fin m) :=
  enum.trans ((finRotate m).trans enum.symm)

@[simp] theorem conjugateFinRotate_apply {m : ℕ}
    (enum : Fin m ≃ Fin m) (i : Fin m) :
    conjugateFinRotate enum i =
      enum.symm (finRotate m (enum i)) := rfl

/-- Two applications of the standard cyclic successor cannot return to the
starting point when the cycle has at least three vertices. -/
theorem finRotate_sq_ne_of_three_le {m : ℕ} (hm : 3 ≤ m)
    (i : Fin m) : finRotate m (finRotate m i) ≠ i := by
  cases m with
  | zero => omega
  | succ n =>
      have hn : 2 ≤ n := by omega
      by_cases hi : i = Fin.last n
      · rw [hi, finRotate_last, finRotate_apply_zero]
        intro h
        have hval := congrArg Fin.val h
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_last] at hval
        omega
      · have hfirst :
            (finRotate (n + 1) i : ℕ) = i + 1 :=
          coe_finRotate_of_ne_last hi
        by_cases hnext : finRotate (n + 1) i = Fin.last n
        · rw [hnext, finRotate_last]
          intro h
          have hval := congrArg Fin.val h
          have hnextVal := congrArg Fin.val hnext
          simp only [Fin.val_zero, Fin.val_last] at hval hnextVal
          omega
        · have hsecond :
              (finRotate (n + 1) (finRotate (n + 1) i) : ℕ) =
                (finRotate (n + 1) i : ℕ) + 1 :=
            coe_finRotate_of_ne_last hnext
          intro h
          have hval := congrArg Fin.val h
          omega

/-- Every finite index is reached from zero by its value-many standard cyclic
successor steps. -/
theorem finRotate_pow_zero {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((finRotate m) ^ i.val) (⟨0, hm⟩ : Fin m) = i := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [Equiv.Perm.coe_pow,
    ← finCycle_eq_finRotate_iterate (k := i)]
  simp

/-- Local adjacency between two cyclic successors has one uniform direction.
The second successor need not be presented as a conjugate here; only its
invertibility is used. -/
theorem cyclic_orientation_uniform_of_local_adjacency {m : ℕ}
    (hm : 3 ≤ m) (rho : Equiv.Perm (Fin m))
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = rho i ∨ finRotate m i = rho.symm i) :
    (∀ i : Fin m, finRotate m i = rho i) ∨
      (∀ i : Fin m, finRotate m i = rho.symm i) := by
  let _ : NeZero m := ⟨by omega⟩
  let s : Equiv.Perm (Fin m) := finRotate m
  have hsquare (i : Fin m) : s (s i) ≠ i := by
    exact finRotate_sq_ne_of_three_le hm i
  have hforwardStep (i : Fin m) (hi : s i = rho i) :
      s (s i) = rho (s i) := by
    rcases hAdjacent (s i) with hnext | hnext
    · exact hnext
    · exfalso
      apply hsquare i
      calc
        s (s i) = rho.symm (s i) := hnext
        _ = rho.symm (rho i) := by rw [hi]
        _ = i := rho.symm_apply_apply i
  have hbackwardStep (i : Fin m) (hi : s i = rho.symm i) :
      s (s i) = rho.symm (s i) := by
    rcases hAdjacent (s i) with hnext | hnext
    · exfalso
      apply hsquare i
      calc
        s (s i) = rho (s i) := hnext
        _ = rho (rho.symm i) := by rw [hi]
        _ = i := rho.apply_symm_apply i
    · exact hnext
  rcases hAdjacent (0 : Fin m) with hzero | hzero
  · left
    have hpow : ∀ k : ℕ,
        s ((s ^ k) (0 : Fin m)) = rho ((s ^ k) (0 : Fin m)) := by
      intro k
      induction k with
      | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using hzero
      | succ k ih =>
          simpa only [pow_succ', Equiv.Perm.mul_apply] using
            hforwardStep ((s ^ k) (0 : Fin m)) ih
    intro i
    have h := hpow i.val
    rw [show (s ^ i.val) (0 : Fin m) = i by
      exact finRotate_pow_zero (by omega) i] at h
    exact h
  · right
    have hpow : ∀ k : ℕ,
        s ((s ^ k) (0 : Fin m)) = rho.symm ((s ^ k) (0 : Fin m)) := by
      intro k
      induction k with
      | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using hzero
      | succ k ih =>
          simpa only [pow_succ', Equiv.Perm.mul_apply] using
            hbackwardStep ((s ^ k) (0 : Fin m)) ih
    intro i
    have h := hpow i.val
    rw [show (s ^ i.val) (0 : Fin m) = i by
      exact finRotate_pow_zero (by omega) i] at h
    exact h

/-- Exact specialization used by the hull proof: local radial adjacency is
globally either the conjugated forward order or its reverse. -/
theorem conjugateFinRotate_orientation_uniform {m : ℕ}
    (hm : 3 ≤ m) (enum : Fin m ≃ Fin m)
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i) :
    (∀ i : Fin m, finRotate m i = conjugateFinRotate enum i) ∨
      (∀ i : Fin m,
        finRotate m i = (conjugateFinRotate enum).symm i) :=
  cyclic_orientation_uniform_of_local_adjacency hm
    (conjugateFinRotate enum) hAdjacent

/-- One positively matched successor selects the forward side of the uniform
orientation dichotomy.  Thus the geometric argument need only orient one
annular spoke interval after proving adjacency everywhere. -/
theorem conjugateFinRotate_forward_of_anchor {m : ℕ}
    (hm : 3 ≤ m) (enum : Fin m ≃ Fin m)
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hAnchor : ∃ i : Fin m,
      finRotate m i = conjugateFinRotate enum i) :
    ∀ i : Fin m, finRotate m i = conjugateFinRotate enum i := by
  rcases conjugateFinRotate_orientation_uniform hm enum hAdjacent with
      hForward | hReverse
  · exact hForward
  · obtain ⟨i, hi⟩ := hAnchor
    exfalso
    let rho := conjugateFinRotate enum
    have hrhoSq : rho (rho i) ≠ i := by
      intro h
      have h' := congrArg enum h
      simp only [rho, conjugateFinRotate_apply,
        Equiv.apply_symm_apply] at h'
      exact finRotate_sq_ne_of_three_le hm (enum i) h'
    have heq : rho i = rho.symm i := by
      exact hi.symm.trans (hReverse i)
    apply hrhoSq
    calc
      rho (rho i) = rho (rho.symm i) := by rw [heq]
      _ = i := rho.apply_symm_apply i

/-- If source successor agrees with the successor conjugated through a
strictly key-increasing enumeration, some cyclic source cut is strictly
key-increasing.  This is the exact finite body of `IsOneRadialTurn`. -/
theorem exists_oneTurn_of_forward_conjugateFinRotate {m : ℕ}
    (hm : 0 < m) (key : Fin m → ℝ) (enum : Fin m ≃ Fin m)
    (hEnum : StrictMono (fun r : Fin m => key (enum.symm r)))
    (hForward : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i) :
    ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      key (((finRotate m) ^ cut) p) <
        key (((finRotate m) ^ cut) q) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let s : Equiv.Perm (Fin m) := finRotate m
  let cut : ℕ := (enum.symm (0 : Fin m)).val
  have hconjugacy (r : Fin m) :
      enum.symm (s r) = s (enum.symm r) := by
    simpa only [s, conjugateFinRotate_apply,
      Equiv.apply_symm_apply] using (hForward (enum.symm r)).symm
  have hconjugacyPow (k : ℕ) (r : Fin m) :
      enum.symm ((s ^ k) r) = (s ^ k) (enum.symm r) := by
    induction k with
    | zero => simp only [pow_zero, Equiv.Perm.one_apply]
    | succ k ih =>
        simp only [pow_succ', Equiv.Perm.mul_apply]
        rw [hconjugacy, ih]
  have hbase : (s ^ cut) (0 : Fin m) = enum.symm 0 := by
    exact finRotate_pow_zero hm (enum.symm 0)
  have hreach (p : Fin m) : (s ^ p.val) (0 : Fin m) = p := by
    have hzero : (0 : Fin m) = (⟨0, hm⟩ : Fin m) := by
      apply Fin.ext
      rfl
    rw [hzero]
    simpa only [s] using finRotate_pow_zero hm p
  have halign (p : Fin m) : (s ^ cut) p = enum.symm p := by
    calc
      (s ^ cut) p = (s ^ cut) ((s ^ p.val) (0 : Fin m)) := by
        rw [hreach]
      _ = (s ^ p.val) ((s ^ cut) (0 : Fin m)) := by
        rw [← Equiv.Perm.mul_apply,
          (Commute.pow_pow_self s cut p.val).eq,
          Equiv.Perm.mul_apply]
      _ = (s ^ p.val) (enum.symm 0) := by rw [hbase]
      _ = enum.symm ((s ^ p.val) (0 : Fin m)) :=
        (hconjugacyPow p.val 0).symm
      _ = enum.symm p := by rw [hreach]
  refine ⟨cut, ?_⟩
  intro p q hpq
  rw [halign, halign]
  exact hEnum hpq

#print axioms finRotate_sq_ne_of_three_le
#print axioms finRotate_pow_zero
#print axioms cyclic_orientation_uniform_of_local_adjacency
#print axioms conjugateFinRotate_orientation_uniform
#print axioms conjugateFinRotate_forward_of_anchor
#print axioms exists_oneTurn_of_forward_conjugateFinRotate

end MathLab.PolygonRearrangement.FiniteCyclicAdjacencyRigidityScratch
