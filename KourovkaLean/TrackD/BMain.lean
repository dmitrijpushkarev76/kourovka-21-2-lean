import KourovkaLean.TrackD.BFour
import KourovkaLean.TrackD.BFive
import KourovkaLean.TrackD.PSL72

/-!
# TEXT B: `Theorem_B`, `B_Fam` (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

variable (hA : III_centralizers_A)
include hA

theorem theorem_B : Theorem_B := by
  intro hC hO hS hOut hFT hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨-, hAS, -⟩ := psl_41 hA hO hFT hCA d hd.inPSL G hG
  obtain ⟨⟨d', ⟨e⟩⟩, hch⟩ := b_4 hA hC hO hS hOut hFT hCA d hd G hG
  obtain ⟨hdv, hU, huR⟩ := dvd_card_Rbar hA hO hd hG
  obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
  have hcG : Nat.card (Rbar G) ∣ lieOrder d.val := by
    rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩
  have hu : ∀ u : ℕ, u.Prime → u ∣ cU d.val → u ∣ lieOrder d'.val := by
    intro u hu huc
    have := (psl_41 hA hO hFT hCA d hd.inPSL G hG).2.2 u (hU u hu huc) (b_03 hA d hd u hu huc)
    rwa [Nat.card_congr e.toEquiv, hO d'] at this
  rcases b_5 d.val d'.val hd d'.2.1 (hch d' ⟨e⟩) k h2 (h1 ▸ hcG)
    (h1 ▸ (dvd_mul_right _ _).trans hdv) hu with h | ⟨q, v, hdq, hdv', hqv⟩
  · obtain rfl : d' = d := Subtype.ext h
    exact iso_of_soc hG.1 e
  · obtain ⟨q', hq', h⟩ := hd.typeA
    have hqq : q' = q := by
      rcases h with h | h <;> rw [hdq] at h
      · simp only [LieTypeIndex.A.injEq] at h; exact h.2.symm
      · simp at h
    exact absurd ⟨e⟩ (psl_72 hA hO hS hOut d d' 3 q v le_rfl (hqq ▸ hq') hdq hdv' hqv G hG hAS)

theorem b_Fam : B_Fam := by
  intro h1 h2 h3 h4 h5 h6 d hd
  haveI := finite_lie h2 d
  refine good_of h3 fun G _ hG ↦ theorem_B hA h1 h2 h3 h4 h5 h6 d ?_ G (inOmega_of_inCl hG)
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [part] at hd <;> (try split_ifs at hd) <;> simp_all [In4]

end Kourovka.Blueprint.TD
