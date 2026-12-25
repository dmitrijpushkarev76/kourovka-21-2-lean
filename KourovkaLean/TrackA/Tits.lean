import KourovkaLean.TrackA.AltSmall
import KourovkaLean.Blueprint.R2

/-!
# Vol. II, Part I, section I.3: the Tits group, after Lemma I.7
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

set_option maxRecDepth 100000

theorem card_tits (hO : Ext_Orders) (d : ValidLieTypeIndex) (hd : d.val = .tits) :
    Nat.card d.Group = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by
  rw [hO d, hd]; decide +kernel

theorem finite_tits (hO : Ext_Orders) (d : ValidLieTypeIndex) (hd : d.val = .tits) :
    Finite d.Group :=
  Nat.finite_of_card_ne_zero (by rw [card_tits hO d hd]; norm_num)

theorem lemma_I7_G : Lemma_I7_G := by
  intro hO h7 d hd
  have hc := card_tits hO d hd
  haveI := finite_tits hO d hd
  refine ⟨hc, fun G _ hG ↦ ?_⟩
  haveI := InCl.finite hG
  have hiso : Isolated G 13 := InCl.isolated hG fun s hs _ ⟨x, hx⟩ ↦ by
    have := (h7 d hd).2 x (hx ▸ dvd_mul_right 13 s)
    rw [hx] at this
    have := hs.two_le
    omega
  have hp : Nat.Prime 13 := by norm_num
  haveI : Fact (Nat.Prime 13) := ⟨hp⟩
  refine ⟨hiso, fun R ↦ ?_⟩
  have hR : Nat.card R = 13 := Sylow.card_eq_of_dvd_of_not_sq_dvd R
    (by rw [hG.1, hc]; decide +kernel) (by rw [hG.1, hc]; decide +kernel)
  exact ⟨hR, hiso.centralizer_eq hp R hR⟩

theorem nonabSimple_tits (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex)
    (hd : d.val = .tits) : NonabSimple d.Group := by
  haveI := finite_tits hO d hd
  haveI := hS d
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_contra h
  push_neg at h
  haveI : IsMulCommutative d.Group := ⟨⟨h⟩⟩
  have hp : (Nat.card d.Group).Prime := IsSimpleGroup.prime_card
  rw [card_tits hO d hd] at hp
  exact absurd ((Nat.dvd_prime hp).1 (by decide +kernel : 2 ∣ _)) (by decide +kernel)

theorem tits_powers : ∀ r ∈ List.range 14, ∀ k ∈ List.range 12, r.Prime → 1 ≤ k →
    r ^ k ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 → (r = 13 ∨ r ^ k % 13 = 1) →
      ¬ r ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 / r ^ k := by decide +kernel

theorem lemma_I8 : Lemma_I8 := by
  intro hO hS h7 d hd G _ hG
  haveI := finite_tits hO d hd
  haveI := InCl.finite hG
  obtain ⟨hc, h⟩ := lemma_I7_G hO h7 d hd
  obtain ⟨hiso, -⟩ := h G hG
  have hcG := hG.1.trans hc
  by_contra hK
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  haveI := hKn
  obtain ⟨r, V, hr, hVn, hV1, -, hVp, -⟩ := exists_normal_pGroup_le _ hKs hK
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hVp
  have hk0 : k ≠ 0 := by
    rintro rfl; exact hV1 (Subgroup.card_eq_one.1 (by simpa using hk))
  have hdv : r ^ k ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by
    rw [← hk, ← hcG]; exact card_subgroup_dvd_card V
  have hr14 : r < 14 := by
    have h1 : r ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := (dvd_pow_self r hk0).trans hdv
    simp only [hr.dvd_mul] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h1); omega
    · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h1); omega
    · have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h1); omega
    · have := Nat.le_of_dvd (by norm_num) h1; omega
  have hk12 : k < 12 := by
    by_contra h
    have h2 : r ^ 12 ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := (pow_dvd_pow r (by omega)).trans hdv
    exact (by decide +kernel : ∀ r < 14, r.Prime → ¬ r ^ 12 ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13)
      r hr14 hr h2
  have hmod : r = 13 ∨ r ^ k % 13 = 1 := by
    by_cases h13 : r = 13
    · exact .inl h13
    · exact .inr (pow_mod_of_nonadjacent (by norm_num) hr (Ne.symm h13) hVn hk
        (by rw [hcG]; decide +kernel) (hiso r hr h13))
  have hnd := tits_powers r (List.mem_range.2 hr14) k (List.mem_range.2 hk12) hr (by omega) hdv hmod
  have hidx : V.index = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 / r ^ k := by
    rw [← hcG, ← V.card_mul_index, hk, Nat.mul_div_cancel_left _ (pow_pos hr.pos k)]
  rw [← hidx] at hnd
  exact hV1 ((lemma_I1 _ _ (nonabSimple_tits hO hS d hd) hG).2.2.1 r (hVp.toSylow hnd) hr hVn)

theorem lemma_I9 : Lemma_I9 := by
  intro hO hS hT h7 d hd G _ hG
  haveI := finite_tits hO d hd
  haveI := InCl.finite hG
  obtain ⟨hc, h⟩ := lemma_I7_G hO h7 d hd
  obtain ⟨hiso, -⟩ := h G hG
  have hcG := hG.1.trans hc
  have hp : Nat.Prime 13 := by norm_num
  haveI : Fact (Nat.Prime 13) := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow 13 G) := inferInstance
  obtain ⟨-, -, e, he, hN, hs⟩ := alt_3_1 hT G 13 hp (by rw [hcG]; decide +kernel)
    (by rw [hcG]; decide +kernel) hiso P
  obtain ⟨hsi, hle, hcyc, e', h1, h2, -, hi⟩ := hs (lemma_I8 hO hS h7 d hd G hG)
  have hmul := (normalizer (P : Set G)).card_mul_index
  rw [hN, hcG] at hmul
  have hmod : (normalizer (P : Set G)).index % 13 = 1 := by
    rw [← P.card_eq_index_normalizer]
    exact card_sylow_modEq_one 13 G
  have he13 : e < 13 := by
    have := Nat.le_of_dvd (by norm_num) he
    omega
  have he6 : e = 6 := by
    interval_cases e <;> omega
  subst he6
  refine ⟨socle G, inferInstance, hsi, hle, hcyc, ?_⟩
  have : e' ≤ 6 := Nat.le_of_dvd (by norm_num) h2
  rw [hi]
  interval_cases e' <;> simp at h2 ⊢

end Kourovka.Blueprint
