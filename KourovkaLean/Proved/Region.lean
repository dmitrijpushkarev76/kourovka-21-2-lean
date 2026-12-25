import KourovkaLean.Proved.Region6
import KourovkaLean.Proved.Region7

/-!
# The region computation

`Computation_region` without hypotheses. Filter (F1) alone fails at all points of the region, except
for the three survivors and `(BC, n = 24, p = 3, f = 1)`, where (F2) fails.
-/

namespace Kourovka.Proved

open Allowed Item4 Reg

namespace Reg

/-- The points of the region with (F1). -/
theorem exc_of_F1 {F : Family} {p f n : ℕ} (hR : Region F p f n) (hF : FilterF1 F p f n) :
    exc F n f p = true := by
  have hf := hR.1.f_pos
  have hn := hR.2.1
  have hn1 := hR.1.n_range
  cases F with
  | BC =>
    have hn1 : 4 ≤ n := hn1
    rcases Nat.lt_or_ge n 25 with h | h
    · rcases Nat.lt_or_ge n 5 with h4 | h4
      · obtain rfl : n = 4 := by omega
        exact chain_sound (by norm_num) (by norm_num) chkBC4 (BC4_sound hR hF) hR hF
      · obtain ⟨t, ht⟩ := allT_sound chkBC (n - 5) (by change n - 5 < 20; omega)
        rw [show 5 + 1 * (n - 5) = n by omega] at ht
        exact chain_sound (by omega) (by omega) ht hf hR hF
    · exfalso
      rcases Nat.lt_or_ge n 48 with h4 | h4
      · have ht := allB_sound chkBC3 (n - 25) (by omega)
        rw [Nat.sub_add_cancel h] at ht
        exact chain3_sound (by omega) ht hf hR
      · have ht := allB_sound chkBC3' (n - 48) (by omega)
        rw [Nat.sub_add_cancel h4] at ht
        exact chain3_sound (by omega) ht hf hR
  | Dplus =>
    obtain ⟨hn1, hn2⟩ : 6 ≤ n ∧ Even n := hn1
    have hn2 := Nat.even_iff.1 hn2
    rcases Nat.lt_or_ge n 26 with h | h
    · rcases Nat.lt_or_ge n 8 with h4 | h4
      · obtain rfl : n = 6 := by omega
        rcases Nat.lt_or_ge f 2 with h5 | h5
        · obtain rfl : f = 1 := by omega
          exact D61_sound hR hF
        · exact chain_sound (by norm_num) (by norm_num) chkD6 h5 hR hF
      · obtain ⟨t, ht⟩ := allT_sound chkD ((n - 8) / 2) (by change (n - 8) / 2 < 9; omega)
        rw [show 8 + 2 * ((n - 8) / 2) = n by omega] at ht
        exact chain_sound (by omega) (by omega) ht hf hR hF
    · exfalso
      rcases Nat.lt_or_ge n 48 with h4 | h4
      · have ht := allB_sound chkD3 ((n - 26) / 2) (by omega)
        rw [show 2 * ((n - 26) / 2) + 26 = n by omega] at ht
        exact chain3_sound (by omega) ht hf hR
      · have ht := allB_sound chkD3' ((n - 48) / 2) (by omega)
        rw [show 2 * ((n - 48) / 2) + 48 = n by omega] at ht
        exact chain3_sound (by omega) ht hf hR

end Reg

/-- **Vol. I, §3.2 (f), the outcome of `region2.py`.** -/
theorem computation_region : Computation_region := by
  intro F p f n hR h1 h2
  obtain ⟨rfl, rfl, ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩⟩ := exc_iff (exc_of_F1 hR h1)
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact absurd h2 not_F2_24
  · exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)

end Kourovka.Proved
