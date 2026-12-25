import KourovkaLean.TrackB.IV.Good345
import KourovkaLean.TrackB.IV.TorCent
import KourovkaLean.TrackB.IV.Suzuki

/-!
# Part IV: `IV_L` and the theorem `IV_Fam` (from `Lie_unipotent`, which `TrackE/Unipotent.lean` proves)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem iv_L : IV_L := by
  intro hO hS hQ hL hU hTC hTP hTO hCC d hd G _ hG L hLn hLnil hLm
  have hiso : PiIsolated d.Group (piOf (ivM d.val)) := by
    rcases hd with hd | hd
    · exact (iv_345_centralizer hO hS d hd).2.1
    · exact iv_71_isolated hO hS hQ hL hU hTC hTP hTO hCC d hd
  refine L_gen hO hS d hd hiso (fun q hq h4 ↦ ?_) (fun q hq u hu hu3 hud ↦ ?_) G hG L hLn hLnil hLm
  · obtain ⟨hc, -, hi, -⟩ := iv_3_four hO hS d q hq h4
    refine ⟨by rw [hc]; norm_num, ?_⟩
    rintro ⟨y, hy⟩
    have := hi 5 (by simp) y ⟨5, rfl, by norm_num, hy ▸ dvd_mul_left _ _⟩ 2 Nat.prime_two
      (hy ▸ dvd_mul_right _ _)
    simp at this
  · have hd' : InIVex d.val := by
      rcases hd with hd | hd
      · rw [hq] at hd; exact hd.elim
      · exact hd
    have hNS := nonabSimple_lie hO hS d
    haveI := hNS.1
    haveI := Fact.mk hu
    obtain ⟨hp, h4⟩ : q.p = 2 ∧ 4 ≤ q.card := by rw [hq] at hd'; exact hd'
    have huS : u ∣ Nat.card d.Group := by
      obtain ⟨a, ha, -⟩ := card_form (k := 2) hp h4
      rw [hO d, hq, (data_G ha).2]
      rw [ha, tri_e] at hud
      exact (hud.mul_left _).mul_left _
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u huS
    exact ((iv_71_centralizer hO hS hQ hL hU hTC hTP hTO hCC d hd' u x hu hx).2.2.2
      (.inr ⟨q, hq, hu3, .inr hud⟩)).1

theorem coverIV (d : LieTypeIndex) (h : d.Valid) (hd : part d = .IV) :
    (∃ n, d = .suzuki n) ∨ InIVcl d ∨ InIVex d := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff] at h
  have ge4 : ∀ q : PrimePower, q.p = 2 → q.card ≠ 2 → 4 ≤ q.card := by
    intro q hp h2
    rw [card_eq_two_pow hp] at h2 ⊢
    have := q.exponent_pos
    have : 2 ≤ q.exponent := by
      by_contra h3
      exact h2 (by rw [show q.exponent = 1 by omega]; rfl)
    calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this
  cases d <;> simp only [part, InIVcl, InIVex] at hd h ⊢ <;> (try split_ifs at hd) <;>
    grind

theorem iv_Fam_of (hU : Lie_unipotent) : IV_Fam := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 d hd
  rcases coverIV d.1 d.2 hd with ⟨n, h⟩ | h | h
  · exact iv_2 a1 a2 a3 a5 a6 a7 d n h
  · exact iv_345_of hU a1 a2 a3 a4 a5 a6 a8 a10 a14 d h
  · exact iv_8910 a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a12 a13 a14 d h

end Kourovka.Blueprint.TB4
