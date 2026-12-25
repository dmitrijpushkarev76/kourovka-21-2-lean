import KourovkaLean.TrackB.ThmB

/-!
# The five inputs of `Blueprint/Gap.lean` from Part III, from the list `Ext_*` only
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

theorem iii_adjacent (hO : Ext_Orders) (hS : Ext_Simple) : III_adjacent :=
  iii_adjacent_of hO hS iii_centralizers_BD

theorem iii_nonadjacent_two (hO : Ext_Orders) (hS : Ext_Simple) : III_nonadjacent_two :=
  iii_nonadjacent_two_of hO hS iii_adjacency

theorem iii_ii (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson)
    (hF : Ext_FrobeniusComplementTwo) (hCA : Ext_CA) : III_ii :=
  iii_ii_of hO hS hZ hFT hF hCA iii_9_primes

/-- `III_i` needs neither the classification nor `Ext_Out`: only `III_9_factor`. -/
theorem iii_i (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson)
    (hF : Ext_FrobeniusComplementTwo) (hCA : Ext_CA) : III_i := by
  intro d E n f hd G _ hG hev
  haveI : Finite G := Nat.finite_of_card_ne_zero (hG.1 ▸ Nat.card_pos.ne')
  obtain ⟨A, B, m, hAB, hAK, hm, hm1⟩ := exists_chief Nat.prime_two (even_iff_two_dvd.1 hev)
  obtain ⟨g1, -, g3, ρ, hρ⟩ := iii_9_factor hO hS hZ hFT hF hCA d (gap_inB hd) G hG A B hAB hAK m hm
  refine ⟨m, hm1, ?_, ?_, ρ, fun g hg ↦ g3 g ((hρ g).1 (MonoidHom.mem_ker.1 hg))⟩
  · obtain ⟨⟨q, hp, hf, hd'⟩, -, -⟩ := hd
    cases E <;> simp only at hd' <;> rw [hd'] at g1 <;> simpa [ordOne, EvenFamily.m, hf] using g1
  · rw [← hm]
    exact (B.relIndex_dvd_card A).trans (Subgroup.card_dvd_of_le hAK)

theorem iii_TheoremB (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hCA : Ext_CA) (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo) :
    III_TheoremB :=
  iii_TheoremB_of hC hO hS hOut hCA hZ hFT hF iii_TheoremB_full

end Kourovka.Blueprint
