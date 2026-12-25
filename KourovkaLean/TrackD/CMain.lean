import KourovkaLean.TrackD.CFive
import KourovkaLean.TrackD.CSixU
import KourovkaLean.TrackD.PSL72

/-!
# TEXT C: `Theorem_C`, `C_Fam` (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

variable (hA : III_centralizers_A)
include hA

theorem theorem_C : Theorem_C := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ d hd G _ hG
  haveI := finite_lie hO d
  haveI := hG.finite
  have hP := InC.inPSL hd
  obtain ⟨n, q, hn, hq, h⟩ := InC.typeA hd
  obtain ⟨-, b1, b2, -, -, -, b6⟩ := ordBase_abs h
  obtain ⟨-, hAS, -⟩ := psl_41 hA hO hFT hCA d hP G hG
  obtain ⟨⟨d', ⟨e⟩⟩, hch⟩ := c_5 hA hC hO hS hOut hFT hCA hDi hCT d hd G hG
  obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
  have hcG : Nat.card (Rbar G) ∣ lieOrder d.val := by
    rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩
  have h6 : C6Hyp d.val d'.val k := by
    refine ⟨hd, d'.2.1, hch d' ⟨e⟩, h2, h1 ▸ hcG, ?_, fun u hu ↦ ?_⟩
    · rw [b1, b6, q.card_def, ← pow_mul, ← h1]
      exact c5_pdvd hO hA h hP hG
    · have := c_61 hA hC hO hS hOut hFT hCA hDi hCT hQ d hd G hG u hu
      rwa [Nat.card_congr e.toEquiv, hO d'] at this
  rcases c_6 _ _ _ h6 with h7 | ⟨n', q', v, h7, h8, h9⟩
  · obtain rfl : d' = d := Subtype.ext h7
    exact iso_of_soc hG.1 e
  · obtain ⟨rfl, rfl⟩ : n' = n ∧ q' = q := by
      rcases h with h | h <;> rw [h7] at h
      · simpa using h
      · simp at h
    exact absurd ⟨e⟩ (psl_72 hA hO hS hOut d d' n' q' v (by omega) hq h7 h8 h9 G hG hAS)

theorem c_Fam : C_Fam := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 d hd
  haveI := finite_lie h2 d
  refine good_of h3 fun G _ hG ↦
    theorem_C hA h1 h2 h3 h4 h5 h6 h7 h8 h9 d ?_ G (inOmega_of_inCl hG)
  obtain ⟨d, hv⟩ := d
  cases d with
  | A n q =>
    simp only [part] at hd
    have h1 := hv.1
    simp only [LieTypeIndex.inStandardRange_iff] at h1
    split_ifs at hd with a b c e f
    exact ⟨n, q, by omega, b, Or.inl rfl⟩
  | twistedA n q =>
    simp only [part] at hd
    have h1 := hv.1
    simp only [LieTypeIndex.inStandardRange_iff] at h1
    split_ifs at hd with a b c e f
    exact ⟨n, q, by omega, a, Or.inr rfl⟩
  | _ => simp only [part] at hd <;> (try split_ifs at hd) <;> exact absurd hd (by decide)

end Kourovka.Blueprint.TD
