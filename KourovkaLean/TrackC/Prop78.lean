import KourovkaLean.TrackC.Index
import KourovkaLean.TrackC.Range
import KourovkaLean.TrackC.Pairs

/-!
# Vol. II, Part VII, Propositions 7 and 8, numerical part
-/

namespace Kourovka.Blueprint

open TauCeti Allowed

theorem prop78_num : Prop78_num := by
  intro hC E n f hS d hd hc h59 hQ hN
  obtain ⟨a1, a2, a3, a4, a5⟩ := hN
  rcases Nat.lt_or_ge (E.m n * f) 26 with h | h
  · have h24 : E.m n * f ≤ 24 := by
      obtain ⟨a, ha⟩ := (range_bounds hS).2.2.2.2.2.mul_right f
      omega
    obtain ⟨row, h1, h2, h3, h4, h5⟩ := prop7_pairs E n f hS h24 d hd hc hQ a1 a2
    subst h2 h3 h4
    exact a5 ⟨_, (prop7_table row h1 d h5).2.2⟩
  · have hs := lemma_VII4_star E n f hS d hd hc hQ a4
    obtain ⟨r1, r2⟩ := lemma_VII4_range E n f hS hs
    refine hC E n f hS.2 r1 hS.1 r2 h hs d hd hc h59 hQ a2 a3 ?_
    refine a4.trans ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc (diagNumber d)]
    exact mul_dvd_mul_left _ (out_dvd_zbg d hd hc)

end Kourovka.Blueprint
