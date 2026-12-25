import KourovkaLean.Blueprint.LinksOdd
import KourovkaLean.TrackA.LinkA1
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC

/-!
# `Link_C`
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

namespace TrackE

/-- `GLSymplecticFin` and Mathlib's symplectic group. -/
def glSympEquiv (m : ℕ) (F : Type) [Field F] :
    GLSymplecticFin m F ≃* Matrix.symplecticGroup (Fin m) F :=
  (GLSymplecticFin.mulEquivGLSymplectic m F).trans
    { toFun := fun g ↦ ⟨(g.val : Matrix _ _ F), g.2⟩
      invFun := fun g ↦ ⟨Units.mk g.1 (g⁻¹).1 (congrArg Subtype.val (mul_inv_cancel g))
        (congrArg Subtype.val (inv_mul_cancel g)), g.2⟩
      left_inv := fun g ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun g ↦ rfl
      map_mul' := fun g h ↦ rfl }

theorem sp_quot_congr {G F : Type} [Group G] [Field F] {m n : ℕ} (h : m = n)
    (e : G ≃* Matrix.symplecticGroup (Fin m) F ⧸ center (Matrix.symplecticGroup (Fin m) F)) :
    Nonempty (G ≃* Matrix.symplecticGroup (Fin n) F ⧸ center (Matrix.symplecticGroup (Fin n) F)) := by
  subst h; exact ⟨e⟩

end TrackE

theorem link_C : Link_C := by
  rintro ⟨d, hv⟩ n q h
  dsimp only at h
  subst h
  let d' : TypeCLieIndex := ⟨⟨.C n q, hv⟩, trivial⟩
  have hl : d'.carrierRank + 1 = n := d'.carrierRank_add_one
  refine ⟨GaloisField d'.val.characteristic d'.val.fieldExponent, inferInstance, inferInstance, ?_, ?_⟩
  · rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne', PrimePower.card_def]
    rfl
  · refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_C hv).trans (GraphTwistedIndex.steinberg_C hv)) ?_
    have e := d'.projectiveSymplecticEquivGroup.symm.trans
      (QuotientGroup.congr _ _ (TrackE.glSympEquiv _ _) (map_center_eq (TrackE.glSympEquiv _ _)))
    exact TrackE.sp_quot_congr hl e

end Kourovka.Blueprint
