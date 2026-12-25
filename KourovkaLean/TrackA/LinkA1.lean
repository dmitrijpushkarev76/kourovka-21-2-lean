import KourovkaLean.Blueprint.R1
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.Basic

/-!
# The group with the index `A 1 q` is `PSL(2,q)`
-/

namespace Kourovka.Blueprint

open Allowed TauCeti

theorem fixedPointCandidate_congr {G : Type*} [Group G] {φ ψ : G →* G} (h : φ = ψ) {X : Type*} [Group X]
    (e : Nonempty (FixedPointCandidate ψ ≃* X)) : Nonempty (FixedPointCandidate φ ≃* X) := by
  subst h; exact e

theorem link_A1 : Link_A1 := by
  rintro ⟨d, hv⟩ q h
  dsimp only at h
  subst h
  refine ⟨GaloisField (TypeALieIndex.ofA 1 q hv).val.characteristic
    (TypeALieIndex.ofA 1 q hv).val.fieldExponent, inferInstance, inferInstance, ?_, ?_⟩
  · rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne', PrimePower.card_def]
    simp [TypeALieIndex.ofA, ValidLieTypeIndex.characteristic]
  · exact fixedPointCandidate_congr ((ValidLieTypeIndex.steinberg_A hv).trans (GraphTwistedIndex.steinberg_A hv))
      ⟨(TypeALieIndex.projectiveSpecialLinearEquivGroup 1 q hv).symm⟩

end Kourovka.Blueprint
