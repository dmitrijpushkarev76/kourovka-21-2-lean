import KourovkaLean.TrackE.ClGen
import KourovkaLean.TrackE.HNum

/-!
# TEXT H: Steps 2 to 6 and the Theorem

`C_51`, `C_52`, `C_53`, `C_53_low`, `C_40` of TEXT C are arguments.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TD TrackE
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem h_2 : H_2 := by
  intro hO hS d n h u hu
  obtain ⟨-, hq, -⟩ := fam_facts (InH.fam h)
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨-, h2, h3⟩ := class_small (InH.fam h) hk
    exact p_not_adj hO hS d n (InH.isCl h) hu h2 h3
  · obtain ⟨h1, -, h3⟩ := i_18.2 hO hS .BC d n (InH.fam h) u hu (by rw [Item4.index, ← hq]; exact hk)
    exact ⟨h1, h3⟩

theorem TrackE.HClass.nonadj (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} {n : ℕ}
    (h : InH d.val n) {u : ℕ} (hu : HClass d.val n u) :
    Nonadjacent d.Group d.val.characteristic u :=
  (h_2 hO hS d n h u hu.1).1 (InH.class h hu.2)

theorem h_3 : H_3 := fun hO hS d n h _ _ hG hpK u hu ↦
  ndvd_K hO hS (InH.isCl h) hG hpK hu.1 ((h_primes d.val n h).2.2 u hu).2.1 (HClass.nonadj hO hS h hu)

theorem h_4 : H_4 := by
  intro hO hS hFT hCA d n h G _ hG hpK
  obtain ⟨-, ⟨u, hu, hk⟩, h3⟩ := h_primes d.val n h
  have main : ∀ u, u.Prime → orderOf (d.val.fieldOrder : ZMod u) =
      Item4.uStar .BC d.val.characteristic d.val.fieldExponent n →
        TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := fun u hu hk ↦ by
    obtain ⟨a1, a2, a3⟩ := h3 u ⟨hu, .inr hk⟩
    exact almost hO hS hFT hCA (InH.isCl h) hG hpK hu a1 a2 a3 (HClass.nonadj hO hS h ⟨hu, .inr hk⟩)
      ((h_2 hO hS d n h u hu).2 hk).1
  exact ⟨(main u hu hk).1, fun u hu hk ↦ (main u hu hk).2⟩

theorem h_5 (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) : H_5 := by
  intro hC hO hS hOut hFT hCA hDi hCT d n h G _ hG hpK
  refine lie_char_p c51 c52 c53 c53l hC hO hS hOut hDi hCT (InH.isCl h) h.1 ?_ hG hpK
    (h_4 hO hS hFT hCA d n h G hG hpK).1
  refine (h_order d.val n h).2.2.1.trans_le
    (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))
  exact_mod_cast Nat.one_le_pow _ _ (by have := d.val.one_lt_fieldOrder; omega)

theorem h_6a (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) : H_6a := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ d n h G _ hG hpK s hs hk
  haveI := finite_lie hO d
  haveI := hG.finite
  have hcl : HClass d.val n s := ⟨hs, .inl hk⟩
  obtain ⟨a1, a2, a3⟩ := (h_primes d.val n h).2.2 s hcl
  refine socle_dvd c40 hCA hS hQ G (h_4 hO hS hFT hCA d n h G hG hpK).1 d.val.characteristic
    (h_5 c51 c52 c53 c53l hC hO hS hOut hFT hCA hDi hCT d n h G hG hpK).2 s hs a1 ?_
    (hG.nonadjacent (HClass.nonadj hO hS h hcl))
  refine (hs.dvd_mul.1 ?_).resolve_right (h_3 hO hS d n h G hG hpK s hcl)
  rw [card_Rbar, hG.1, hO d]; exact a3

theorem TrackE.LikeS.order {d d' : LieTypeIndex} (h : LikeS d d') : lieOrder d' = lieOrder d := by
  rcases h with rfl | ⟨n, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl

theorem theorem_H (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) :
    Theorem_H := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ d n h G _ hG hpK
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨⟨d', ⟨e⟩⟩, hch⟩ := h_5 c51 c52 c53 c53l hC hO hS hOut hFT hCA hDi hCT d n h G hG hpK
  obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
  have hcG := card_Rbar_dvd hO hG
  have h6 : LikeS d.val d'.val := by
    refine h_6 _ _ n k ⟨h, d'.2.1, hch d' ⟨e⟩, h2, h1 ▸ hcG, ?_, fun s hs hk ↦ ?_⟩
    · have h3 := pdvd hO (InH.isCl h) hG hpK
      rw [h1, pow_mul, ← LieTypeIndex.fieldOrder_eq_characteristic_pow, (InH.basic h).2.2.2.2.2] at h3
      exact h3
    · have := h_6a c51 c52 c53 c53l c40 hC hO hS hOut hFT hCA hDi hCT hQ d n h G hG hpK s hs hk
      rwa [Nat.card_congr e.toEquiv, hO d'] at this
  haveI := finite_lie hO d'
  exact ⟨d', h6, iso_of_soc (by rw [hG.1, hO d, hO d', LikeS.order h6]) e⟩

end Kourovka.Blueprint
