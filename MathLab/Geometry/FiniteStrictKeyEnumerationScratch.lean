/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.FiniteCyclicAdjacencyRigidityScratch
import Mathlib.Data.Finset.Sort

/-!
# Strict enumeration of a finite family by an injective real key

This small order-theoretic bridge isolates the sorting step used by the
hull-boundary cyclic-order proof.  It contains no planar topology.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.FiniteStrictKeyEnumerationScratch

/-- An injective real-valued key on `Fin m` admits an enumeration whose keys
are strictly increasing in the standard order on the enumeration ranks. -/
theorem exists_equiv_strictMono_key {m : ℕ} (key : Fin m → ℝ)
    (hkey : Function.Injective key) :
    ∃ enum : Fin m ≃ Fin m,
      StrictMono (fun r : Fin m => key (enum.symm r)) := by
  classical
  let keyEquiv : Fin m ≃ Set.range key := Equiv.ofInjective key hkey
  let rangeFintype : Fintype (Set.range key) :=
    Fintype.ofFinite (Set.range key)
  have hcard : @Fintype.card (Set.range key) rangeFintype = m := by
    exact (@Fintype.card_congr (Fin m) (Set.range key) inferInstance
      rangeFintype keyEquiv).symm.trans (Fintype.card_fin m)
  let rankToValue : Fin m ≃o Set.range key :=
    @Fintype.orderIsoFinOfCardEq (Set.range key) inferInstance
      rangeFintype m hcard
  let rankToSource : Fin m ≃ Fin m :=
    rankToValue.toEquiv.trans keyEquiv.symm
  let enum : Fin m ≃ Fin m := rankToSource.symm
  refine ⟨enum, ?_⟩
  intro i j hij
  have hlt : rankToValue i < rankToValue j := rankToValue.strictMono hij
  change key (keyEquiv.symm (rankToValue i)) <
    key (keyEquiv.symm (rankToValue j))
  rw [show key (keyEquiv.symm (rankToValue i)) = (rankToValue i).val by
        exact Equiv.apply_ofInjective_symm hkey (rankToValue i),
      show key (keyEquiv.symm (rankToValue j)) = (rankToValue j).val by
        exact Equiv.apply_ofInjective_symm hkey (rankToValue j)]
  exact hlt

#print axioms exists_equiv_strictMono_key

end MathLab.PolygonRearrangement.FiniteStrictKeyEnumerationScratch
