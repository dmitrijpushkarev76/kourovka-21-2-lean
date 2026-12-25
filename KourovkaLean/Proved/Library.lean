import KourovkaLean.External.Allowed
import KourovkaLean.Proved.FrobeniusCount
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy
import TauCeti.GroupTheory.Frattini

/-!
# External facts proved without hypotheses

`Ext_Zsigmondy` and `Ext_BurnsideFrattini` follow from theorems of TauCeti, `Ext_FrobeniusCount` from
`frobenius_count`.
-/

namespace Kourovka.Proved

open Allowed Subgroup

theorem ext_Zsigmondy : Ext_Zsigmondy := by
  intro a m ha hm h1 h6 hk
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have ha3 : 3 ≤ a := by
      rcases Nat.lt_or_ge a 3 with h | h
      · exact absurd (by rw [show a = 2 by omega]) h1
      · exact h
    obtain ⟨u, hu, hd⟩ := Nat.exists_prime_and_dvd (show a - 1 ≠ 1 by omega)
    refine ⟨u, hu, orderOf_eq_one_iff.2 ?_⟩
    have h := (ZMod.natCast_eq_zero_iff (a - 1) u).2 hd
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h
    exact sub_eq_zero.1 h
  · refine (TauCeti.exists_prime_orderOf_eq_iff ha hm2).2 ⟨?_, ?_⟩
    · rintro ⟨h, k, h'⟩
      exact hk k ⟨h, h'⟩
    · rintro ⟨rfl, rfl⟩
      exact h6 rfl

theorem ext_BurnsideFrattini : Ext_BurnsideFrattini := by
  intro R _ _ r hr hR σ hσ
  haveI := Fact.mk hr
  have h : IsPGroup r (zpowers σ) := by
    refine TauCeti.isPGroup_of_le_frattini (N := frattini R) le_rfl (hR.to_subgroup _) ?_
    have hle : zpowers σ ≤ (MulAut.mapQuotient (frattini R)).ker := by
      rw [zpowers_le, MulAut.mem_ker_mapQuotient_iff]
      exact fun x ↦ (QuotientGroup.eq.2 (hσ x)).symm
    exact fun α hα ↦ (MulAut.mem_ker_mapQuotient_iff _).1 (hle hα)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 h
  exact ⟨n, by rw [← Nat.card_zpowers, hn]⟩

theorem ext_FrobeniusCount : Ext_FrobeniusCount :=
  fun X _ _ _ hk ↦ frobenius_count X hk

end Kourovka.Proved
