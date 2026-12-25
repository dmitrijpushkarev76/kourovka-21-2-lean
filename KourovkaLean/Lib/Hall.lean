import KourovkaLean.Item1.Lemma1
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Existence of Hall subgroups in finite solvable groups

Only existence, as needed in TEXT I (3.1). Conjugacy is not proved and not used.
-/

universe u

namespace Kourovka

theorem exists_hall (π : ℕ → Prop) (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G],
    Group.IsSolvable G → Nat.card G = n → ∃ H : Subgroup G,
      (∀ r : ℕ, r.Prime → r ∣ Nat.card H → π r) ∧ ∀ r : ℕ, r.Prime → r ∣ H.index → ¬ π r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨⊤, fun r hr h ↦ ?_, fun r hr h ↦ ?_⟩
    · rw [Nat.card_unique] at h
      exact absurd (Nat.dvd_one.1 h) hr.ne_one
    · rw [Subgroup.index_top] at h
      exact absurd (Nat.dvd_one.1 h) hr.ne_one
  obtain ⟨r, N, hr, hNn, hN, hNr, -⟩ := exists_normal_pGroup G
  have := Fact.mk hr
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNr
  have hNp : ∀ s : ℕ, s.Prime → s ∣ Nat.card N → s = r := fun s hs h ↦
    (Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow (hk ▸ h))
  have hlt : Nat.card (G ⧸ N) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hN)
  obtain ⟨H, h1, h2⟩ := ih _ hlt (G ⧸ N) inferInstance rfl
  let P := H.comap (QuotientGroup.mk' N)
  have hPi : P.index = H.index :=
    Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective N)
  have hPc : Nat.card P = Nat.card H * Nat.card N := by
    have e1 := P.card_mul_index
    have e2 := H.card_mul_index
    have e3 := N.card_mul_index
    rw [Subgroup.index_eq_card] at e3
    rw [hPi, ← e3, ← e2] at e1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
      (by rw [e1]; ring)
  by_cases hrπ : π r
  · refine ⟨P, fun s hs h ↦ ?_, fun s hs h ↦ h2 s hs (hPi ▸ h)⟩
    rw [hPc] at h
    rcases hs.dvd_mul.1 h with h | h
    · exact h1 s hs h
    · exact hNp s hs h ▸ hrπ
  by_cases hP : P = ⊤
  · have hH : H.index = 1 := by rw [← hPi, hP, Subgroup.index_top]
    have hHc : Nat.card H = N.index := by
      have := H.card_mul_index
      rwa [hH, mul_one, ← Subgroup.index_eq_card] at this
    have hco : Nat.Coprime (Nat.card N) N.index := by
      rw [hk]
      refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).2 fun h ↦ ?_)
      exact hrπ (h1 r hr (hHc ▸ h))
    obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime hco
    have hCi : C.index = Nat.card N := hC.index_eq_card
    have hCc : Nat.card C = N.index := hC.symm.index_eq_card.symm
    exact ⟨C, fun s hs h ↦ h1 s hs (by rwa [hHc, ← hCc]),
      fun s hs h h3 ↦ hrπ (hNp s hs (hCi ▸ h) ▸ h3)⟩
  · have hPlt : Nat.card P < n := by
      rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_card_group P) fun h ↦ hP ?_
      exact Subgroup.eq_top_of_card_eq P h
    obtain ⟨Q, h3, h4⟩ := ih _ hPlt P inferInstance rfl
    refine ⟨Q.map P.subtype, fun s hs h ↦ h3 s hs ?_, fun s hs h ↦ ?_⟩
    · rwa [Subgroup.card_map_of_injective P.subtype_injective] at h
    · rw [Subgroup.index_map_subtype] at h
      rcases hs.dvd_mul.1 h with h | h
      · exact h4 s hs h
      · exact h2 s hs (hPi ▸ h)

end Kourovka
