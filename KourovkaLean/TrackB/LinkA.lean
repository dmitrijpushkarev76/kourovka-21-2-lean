import KourovkaLean.Blueprint.PartIIIA
import KourovkaLean.TrackA.LinkA1
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.Basic
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TwistedA.Simple

/-!
# The groups with the indices `A n q`, `twistedA n q` are `PSL_{n+1}(q)`, `PSU_{n+1}(q)`
-/

namespace Kourovka.Blueprint

open Allowed TauCeti

theorem iii_Link_A : III_Link_A := by
  rintro ⟨d, hv⟩ n q h
  dsimp only at h
  subst h
  refine ⟨GaloisField (TypeALieIndex.ofA n q hv).val.characteristic
    (TypeALieIndex.ofA n q hv).val.fieldExponent, inferInstance, inferInstance, ?_, ?_⟩
  · rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne', PrimePower.card_def]
    simp [TypeALieIndex.ofA, ValidLieTypeIndex.characteristic]
  · exact fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_A hv).trans (GraphTwistedIndex.steinberg_A hv))
      ⟨(TypeALieIndex.projectiveSpecialLinearEquivGroup n q hv).symm⟩

theorem quotient_center_congr {G : Type*} [Group G] {H H' : Subgroup G} (h : H = H') {X : Type*}
    [Group X] (e : Nonempty (X ≃* H ⧸ Subgroup.center H)) :
    Nonempty (X ≃* H' ⧸ Subgroup.center H') := by
  subst h; exact e

theorem iii_Link_twistedA : III_Link_twistedA := by
  rintro ⟨d, hv⟩ n q h
  dsimp only at h
  subst h
  set d := (TypeALieIndex.ofTwistedA n q hv).val with hd
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  refine ⟨GaloisField d.characteristic (d.fieldExponent * 2), inferInstance, inferInstance,
    (typeAGraphConjugator n (GaloisField d.characteristic (d.fieldExponent * 2))).val,
    (typeAGraphConjugator n (GaloisField d.characteristic (d.fieldExponent * 2))).val
      |>.specialIsometryGroup (iterateFrobenius _ d.characteristic d.fieldExponent), ?_, ?_, ?_, ?_⟩
  · rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq]
  · exact Matrix.isUnits_det_units _
  · intro g
    rw [Matrix.mem_specialIsometryGroup_iff, ← hq]
    rfl
  · refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
    exact quotient_center_congr
      (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup n)
      ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup n q hv).symm⟩

end Kourovka.Blueprint
