import KourovkaLean.Blueprint.PartIII
import KourovkaLean.Blueprint.Basic

/-!
# The ranges of Theorems A, A′, B, and the family `III` from Theorems A, A′
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

theorem card_two_le (q : PrimePower) : 2 ≤ q.card := by
  have h1 := q.prime_p.two_le
  have h2 := Nat.le_self_pow q.exponent_pos.ne' q.p
  rw [PrimePower.card_def]; omega
theorem card_ne_three (q : PrimePower) (h : q.p = 2) : q.card ≠ 3 := by
  rw [PrimePower.card_def, h]; intro h3
  have : 2 ∣ 2 ^ q.exponent := dvd_pow_self 2 q.exponent_pos.ne'
  omega

/-- The parts `.III` and `.Gap` are the lists of Theorems A, A′ and B. -/
theorem part_cover (d : LieTypeIndex) (h : d.Valid) :
    (part d = .III → InA d ∨ InA' d) ∧ (part d = .Gap ↔ InB d) := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff] at h
  cases d <;> simp only [part, InA, InA', InB] <;> (try split_ifs) <;> (try simp only [] at h) <;>
    grind [card_two_le, card_ne_three]

/-- Theorems A and A′ give the family `III`. -/
theorem iii_Fam_of (hA : III_TheoremA) (hA' : III_TheoremA') : III_Fam := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 d hd G _ hG
  haveI := h3 d
  have : Nonempty (G ≃* d.Group) := by
    rcases (part_cover d.1 d.2).1 hd with h | h
    · exact hA h1 h2 h3 h4 h5 h6 h7 h8 d h G hG
    · exact hA' h1 h2 h3 h4 h5 h7 h8 d h G hG
  exact isSimpleGroup_congr this.some inferInstance

end Kourovka.Blueprint
