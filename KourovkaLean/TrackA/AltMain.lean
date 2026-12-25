import KourovkaLean.TrackA.AltFourLow
import KourovkaLean.TrackA.AltNine
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Vol. II, Part II: 4.0, 4.9 and the theorem
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- **4.0** (line 411). -/
theorem alt_4_0 : Alt_4_0 := by
  intro hC hO hOu hRS n hn
  have h2 := (card_PSet_ge hRS hn).1
  refine ⟨h2, fun G _ hG ↦ ?_⟩
  haveI := InCl.finite hG
  obtain ⟨T, hTn, hTs, hTP, -⟩ := alt_2_3 hC hO hOu n (by omega) G hG
    (alt_1_4 n (by omega) h2 G hG)
  refine ⟨T, hTn, hTs, ?_, hTP, ?_⟩
  · rw [← card_Alt n (by omega), ← hG.1]
    exact (card_subgroup_dvd_card T).trans (card_quotient_dvd_card _)
  · rintro p hp p' hp' hne ⟨x, hx⟩
    obtain ⟨y, hy⟩ := InCl.exists_order_quot hG _ (x : G ⧸ solvableRadical G)
    exact (alt_1_2 n p (by omega) hp).2.2.2.2.1 p' hp' (Ne.symm hne)
      ⟨y, by rw [hy, Subgroup.orderOf_coe, hx]⟩

theorem IsCandidate.congr {n : ℕ} {T X : Type} [Group T] [Group X] (hc : IsCandidate n T)
    (e : T ≃* X) : IsCandidate n X := by
  refine ⟨Nat.card_congr e.toEquiv ▸ hc.1, fun p hp ↦ Nat.card_congr e.toEquiv ▸ hc.2.1 p hp, ?_⟩
  rintro p hp p' hp' h ⟨x, hx⟩
  exact hc.2.2 p hp p' hp' h ⟨e.symm x, by rw [e.symm.orderOf_eq, hx]⟩

/-- **4.9.** -/
theorem alt_4_9 : Alt_4_9 := by
  intro hC hO hQ hB hCT hD hRS n hn T _ hT hc
  haveI := hT.1
  haveI := hT.2.1
  rcases hC T with ⟨h, -⟩ | ⟨m, hm5, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · obtain ⟨p, hp, hpn, hmax⟩ := exists_max_prime (show 2 ≤ n by omega)
    have hP := mem_PSet_of_max (by omega) hp hpn hmax
    have hd := hc.congr e
    have hcm := two_mul_card_Alt m (by omega)
    have hcn := Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (show 2 ≤ n by omega))
    have hpm : p ≤ m := hp.dvd_factorial.1 (hcm ▸ (hd.2.1 p hP).mul_left 2)
    have h13 := hmax 13 (by norm_num) hn
    refine ⟨m, ⟨e⟩, by omega, fun r hr hrn ↦ (hmax r hr hrn).trans hpm, ?_⟩
    have h1 : m.factorial ∣ n.factorial := by
      rw [← hcm, ← hcn]; exact Nat.mul_dvd_mul_left 2 hd.1
    by_contra h
    have h2 := (Nat.factorial_lt (show 0 < n by omega)).2 (not_le.1 h)
    have h3 := Nat.le_of_dvd n.factorial_pos h1
    omega
  · exfalso
    have hd := hc.congr e
    have hord := hO d
    by_cases ht : d.val = .tits
    · refine (alt_4_8 n hn).2 fun p hp ↦ ?_
      have := hd.2.1 p hp; rwa [hord, ht] at this
    · rcases Nat.lt_or_ge n 19 with h | h
      · refine alt_4_7 n hn (by omega) d.val d.2 ht (hord ▸ hd.1) ⟨?_, ?_⟩ <;> rw [← hord] <;>
          exact hd.2.1 _ (mem_PSet.2 ⟨by norm_num, by omega, by omega⟩)
      · rcases Nat.lt_or_ge n 37 with h' | h'
        · exact alt_4_6 hO hQ hB hCT hD n h (by omega) d ht hd
        · rcases Nat.lt_or_ge n 71 with h'' | h''
          · exact alt_4_5 hO hQ hB hCT hD n h' (by omega) d ht hd
          · exact alt_4_4 hO hQ hB hCT hD hRS n h'' d ht hd
  · exact absurd (fun p hp ↦ hs.1 ▸ hc.2.1 p hp) ((alt_4_8 n hn).1 s (hs.1 ▸ hc.1))

/-- `G ≅ A_n` for `n ≥ 13`. -/
theorem alt_n13 (hC : Ext_CFSG) (hO : Ext_Orders) (hOu : Ext_Out) (hQ : Ext_Quasisimple)
    (hBM : Ext_BroueMalle) (hCT : Ext_CyclicTori) (hD : Ext_Dickson) (hN : Ext_Nagura)
    (hRS : Ext_RosserSchoenfeld) (n : ℕ) (hn : 13 ≤ n) (G : Type) [Group G]
    (hG : Item4.InCl G (Alt n)) : Nonempty (G ≃* Alt n) := by
  haveI := InCl.finite hG
  obtain ⟨T, hTn, hTs, hTc⟩ := (alt_4_0 hC hO hOu hRS n hn).2 G hG
  obtain ⟨m, hiso, hm, hpm, hmn⟩ := alt_4_9 hC hO hQ hBM hCT hD hRS n hn T hTs hTc
  obtain ⟨φ, -, hφT⟩ := alt_5_0 hOu m (by omega) (by omega) _ T hTn hiso
  have hcard : Nat.card G = n.factorial / 2 := by rw [hG.1, card_Alt n (by omega)]
  let ψ := φ.comp (QuotientGroup.mk' (solvableRadical G))
  have hr : alternatingGroup (Fin m) ≤ ψ.range := by
    rw [← hφT, MonoidHom.range_comp, QuotientGroup.range_mk', ← MonoidHom.range_eq_map]
    exact map_le_range φ T
  obtain ⟨p, hp, hpn, hmax⟩ := exists_max_prime (show 2 ≤ n by omega)
  exact (alt_5_2 n m p hn (mem_PSet_of_max (by omega) hp hpn hmax) (hpm p hp hpn) hmn G hG ψ hr
    (alt_5_1 hC hO hOu hN n m p hn hp hpn hmax (hpm p hp hpn) hmn G hcard ψ hr)).2.2

/-- **The theorem of Part II.** -/
theorem theorem_Alt : Theorem_Alt := by
  intro hC hO hOu hQ hBM hCT hD hT hFT hF hN hRS
  have iso : ∀ n : ℕ, n = 10 ∨ 13 ≤ n → ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
      Nonempty (G ≃* Alt n) := by
    rintro n (rfl | hn) G _ hG
    · exact alt_n10 hC hO hOu G hG
    · exact alt_n13 hC hO hOu hQ hBM hCT hD hN hRS n hn G hG
  refine ⟨fun n hn ↦ ?_, iso⟩
  by_cases h : n = 10 ∨ 13 ≤ n
  · intro G _ hG
    obtain ⟨e⟩ := iso n h G hG
    exact isSimpleGroup_congr e (alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; exact hn))
  · obtain ⟨-, -, h5, h6⟩ := alt_n5_n6 hT
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h6
    · exact (alt_n7 hT).2.2
    · exact (alt_n8 hT).2.2
    · exact alt_n9 hT hFT hF
    · exact (alt_n11 hT).2.2
    · exact (alt_n12 hT).2.2

end Kourovka.Blueprint
