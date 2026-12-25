import KourovkaLean.TrackA.Tits
import KourovkaLean.TrackA.AltArith

/-!
# Vol. II, Part I: Theorem R2 (the Tits group) from Lemma I.7
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- **Theorem R2**, from Lemma I.7. -/
theorem theorem_R2_of (h7 : Lemma_I7) : Theorem_R2 := by
  intro hC hO hS hQ hT hL hU hTC hTP hTO hCC d hd
  have hv : d.val = .tits := by
    obtain ⟨d, hv⟩ := d
    cases d <;> simp only [part] at hd <;> (try split_ifs at hd) <;> simp_all
  intro G _ hG
  have hc : Nat.card G = 17971200 := by rw [hG.1, hO d, hv]; decide +kernel
  obtain ⟨T, _, hTs, -, -, hi⟩ := lemma_I9 hO hS hT (h7 hO hQ hL hU hTC hTP hTO hCC) d hv G hG
  haveI := hTs.2.1
  have h1 := T.card_mul_index
  have h2 := lemma_I10 hC hO T
  rcases hi with hi | hi | hi
  · rw [index_eq_one] at hi
    exact isSimpleGroup_congr ((MulEquiv.subgroupCongr hi).trans topEquiv).symm hTs.2.1
  · rw [hi, hc] at h1; omega
  · rw [hi, hc] at h1; omega

end Kourovka.Blueprint
