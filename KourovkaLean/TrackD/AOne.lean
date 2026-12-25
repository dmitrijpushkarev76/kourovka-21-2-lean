import KourovkaLean.TrackD.ATor
import KourovkaLean.TrackD.TSeven

/-!
# TEXT A, Step 1: `A_1`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- The order of a finite field as a prime power. -/
theorem exists_pp (F : Type) [Field F] [Finite F] (ho : Odd (Nat.card F)) :
    ∃ q : PrimePower, q.card = Nat.card F ∧ q.p ≠ 2 := by
  haveI := Fintype.ofFinite F
  obtain ⟨p, hc⟩ := CharP.exists F
  haveI := hc
  obtain ⟨n, hp, hn⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at hn
  refine ⟨⟨p, n, hp, n.2⟩, hn.symm, ?_⟩
  rintro rfl
  rw [hn] at ho
  exact Nat.not_even_iff_odd.2 ho ((Nat.even_pow.2 ⟨even_two, n.2.ne'⟩))

theorem a_1 : A_1 := by
  intro hTh F _ _ ho G _ hG
  haveI := InCl.finite hG
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  obtain ⟨q, hqF, hq⟩ := exists_pp F ho
  obtain ⟨-, a2, a3⟩ := a_15 F ho
  obtain ⟨c1, c2, c5, c4, c6⟩ := a_15_num (Nat.card F) ho h3
  have hNS := psp_simple ho
  obtain ⟨gi, -, gc⟩ := t1_4_isolated (PSp4 F) G hG _ a2
  have hcG : Nat.card G = aN (Nat.card F) := by rw [hG.1, card_psp ho]
  have hS0 := aN_pos ho' h3
  have hord := aN_eq ho'
  rw [← hqF] at *
  set π := aPi q.card with hπ
  have hp := q.prime_p
  have hcS : aC q.card ∣ aN q.card := hord ▸ dvd_mul_left _ _
  have hpU : q.p ∉ π := fun h1 ↦ hp.one_lt.ne' (Nat.dvd_one.1 (c2 ▸ Nat.dvd_gcd h1.2
    ((p_dvd_card q).mul_right _)))
  obtain ⟨hoq, h3q⟩ := pp_odd hq
  have hc2 := aC_two hoq
  -- `q^4` divides `|G|`
  have hqG : q.p ^ (4 * q.exponent) ∣ Nat.card G := by
    rw [hcG, ← aN_char hq]; exact Nat.ordProj_dvd _ _
  by_contra hK
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  obtain ⟨N, hN, hNK⟩ := Subgroup.exists_isMinimalNormal_le hK
  haveI := hN.normal
  haveI := hKs
  haveI : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective (inclusion_injective hNK)
  obtain ⟨r, hr, k, ⟨e⟩⟩ := hN.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hr
  have hc : Nat.card N = r ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hN.ne_bot
  have hkG : r ^ k ∣ Nat.card G := hc ▸ N.card_subgroup_dvd_card
  obtain ⟨⟨v0, hv0⟩, hv01⟩ := (N.ne_bot_iff_exists_ne_one).1 hN.ne_bot
  replace hv01 : v0 ≠ 1 := fun h ↦ hv01 (Subtype.ext h)
  have hrN : ∀ v ∈ N, v ≠ 1 → r ∣ orderOf v ∧ ∀ s, s.Prime → s ∣ orderOf v → s = r := by
    intro v hv hv1
    have h1 : orderOf v ∣ r ^ k := by
      rw [← hc, ← Subgroup.orderOf_mk v hv]; exact orderOf_dvd_natCard _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 h1
    have hj0 : j ≠ 0 := by rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hj))
    rw [hj]
    exact ⟨dvd_pow_self _ hj0, fun s hs h2 ↦ (Nat.prime_dvd_prime_iff_eq hs hr).1
      (hs.dvd_of_dvd_pow h2)⟩
  obtain ⟨ρ, hρ⟩ := exists_hom_GL N e
  have hidx : (centralizer (N : Set G)).index ∣ Nat.card (GL (Fin k) (ZMod r)) := by
    rw [← hρ, Subgroup.index_ker]; exact card_subgroup_dvd_card _
  by_cases hrU : r ∈ π
  · -- (a)
    have hrp : q.p ≠ r := by rintro rfl; exact hpU hrU
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := hrU.2; rw [Nat.odd_iff] at c1; omega
    have h1 : ¬ q.p ∣ Nat.card (centralizer (N : Set G)) := by
      intro h1
      haveI := Fact.mk hp
      obtain ⟨⟨y, hy⟩, hyo⟩ := exists_prime_orderOf_dvd_card' q.p h1
      rw [Subgroup.orderOf_mk] at hyo
      have h2 : IsPiElt π v0 := fun s hs h3 ↦ by
        rw [(hrN v0 hv0 hv01).2 s hs h3]; exact hrU
      have h3 : y ∈ centralizer {v0} := by
        rw [mem_centralizer_singleton_iff]; exact (mem_centralizer_iff.1 hy v0 hv0).symm
      exact hpU (gc v0 hv01 h2 y h3 q.p hp (hyo ▸ dvd_rfl))
    have h2 : q.p ^ (4 * q.exponent) ∣ Nat.card (GL (Fin k) (ZMod r)) := by
      refine Dvd.dvd.trans ?_ hidx
      refine ((hp.coprime_iff_not_dvd.2 h1).pow_left _).dvd_of_dvd_mul_left ?_
      rw [Subgroup.card_mul_index]; exact hqG
    have h3' : q.p ^ (4 * q.exponent) ≤ rPart q.p (Nat.card (GL (Fin k) (ZMod r))) := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
      (pow_dvd_rPart hp Nat.card_pos.ne' h2)
    have h4 := t1_6 q.p r k hp hr hq hr2 hrp (by omega)
    have h5 : r ^ k ≤ aC q.card := by
      rw [hcG] at hkG
      have h6 := Nat.le_of_dvd (rPart_pos hr _) (pow_dvd_rPart hr hS0.ne' hkG)
      rw [c6 r hrU] at h6
      exact h6.trans (rPart_le (by omega))
    have h6 : q.p ^ (4 * q.exponent) = q.card ^ 4 := by rw [q.card_def, ← pow_mul, mul_comm]
    rw [h6] at h3'
    have h7 : q.card ^ 2 ≤ q.card ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · -- `r ∉ π`
    have hfree : ∀ y : G, y ≠ 1 → IsPiElt π y → ∀ v ∈ N, y * v = v * y → v = 1 := by
      intro y hy hys v hv hyv
      by_contra hv1
      exact hrU (piIsolated_commute gi hy hys hyv r hr (hrN v hv hv1).1)
    have hi : r ∣ N.index := by
      by_contra h1
      exact hN.ne_bot (no_normal_sylow hNS hG hr hN.normal (IsPGroup.of_card hc) h1)
    have hkn : r ^ (k + 1) ∣ aN q.card := by
      rw [← hcG, ← N.card_mul_index, hc, pow_succ]; exact Nat.mul_dvd_mul_left _ hi
    have hka := (hr.pow_dvd_iff_le_factorization hS0.ne').1 hkn
    have hr1 : 1 < r ^ k := Nat.one_lt_pow hk0 hr.one_lt
    have hcd : aC q.card ∣ r ^ k - 1 := by
      refine (Nat.factorization_le_iff_dvd (by omega) (by omega)).1 fun t ↦ ?_
      by_cases ht : t.Prime ∧ t ∣ aC q.card
      · obtain ⟨ht, htc⟩ := ht
        have htU : t ∈ π := ⟨ht, htc⟩
        haveI := Fact.mk ht
        refine (ht.pow_dvd_iff_le_factorization (by omega)).1 ?_
        obtain ⟨P⟩ : Nonempty (Sylow t G) := inferInstance
        have hP : Nat.card P = t ^ (aC q.card).factorization t := by
          rw [Sylow.card_eq_multiplicity, hcG]; exact c6 t htU
        rw [← hP, ← hc]
        refine free_dvd (P : Subgroup G) N (le_normalizer_of_normal) fun y hy hy1 ↦
          hfree y hy1 fun s hs h1 ↦ ?_
        obtain ⟨j, hj⟩ := P.isPGroup' ⟨y, hy⟩
        have h2 : orderOf y ∣ t ^ j := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj)
        rw [(Nat.prime_dvd_prime_iff_eq hs ht).1 (hs.dvd_of_dvd_pow (h1.trans h2))]
        exact htU
      · rw [(Nat.factorization_eq_zero_iff _ _).2 (by tauto)]; exact Nat.zero_le _
    obtain ⟨hq3, rfl, rfl⟩ := a_1_num q hq r k hr (fun h1 ↦ hrU ⟨hr, h1⟩) (by omega)
      (Nat.pow_lt_pow_right hr.one_lt (by omega)) ((Nat.modEq_iff_dvd' hr1.le).2 hcd).symm
    -- (e)
    have hqp : q.p = 3 ∧ q.exponent = 1 := by
      have := pp_eq (q := q) (q' := ⟨3, 1, Nat.prime_three, one_pos⟩) (by rw [hq3]; norm_num)
      rw [this]; exact ⟨rfl, rfl⟩
    have hc5 : aC q.card = 5 := by rw [hq3]; rfl
    have h5U : 5 ∈ π := ⟨by norm_num, hc5 ▸ dvd_rfl⟩
    set K := centralizer (N : Set G) with hKdef
    haveI : K.Normal := by rw [hKdef]; infer_instance
    have h5pi : ∀ y : G, orderOf y = 5 → IsPiElt π y := fun y hy s hs h2 ↦ by
      rw [hy] at h2; rw [(Nat.prime_dvd_prime_iff_eq hs (by norm_num)).1 h2]; exact h5U
    have h5K : ¬ 5 ∣ Nat.card K := by
      intro h1
      haveI := Fact.mk (by norm_num : Nat.Prime 5)
      obtain ⟨⟨y, hy⟩, hyo⟩ := exists_prime_orderOf_dvd_card' 5 h1
      rw [Subgroup.orderOf_mk] at hyo
      refine hv01 (hfree y ?_ (h5pi y hyo) v0 hv0 (mem_centralizer_iff.1 hy v0 hv0).symm)
      rintro rfl; rw [orderOf_one] at hyo; norm_num at hyo
    haveI := Fact.mk (by norm_num : Nat.Prime 5)
    obtain ⟨y, hyo⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hcG]; exact hc5 ▸ hcS)
    have hy1 : y ≠ 1 := by rintro rfl; rw [orderOf_one] at hyo; norm_num at hyo
    -- `y` acts without fixed points on `K`
    have hyK : ∀ v ∈ K, y * v = v * y → v = 1 := by
      intro v hv hyv
      by_contra hv1
      obtain ⟨s, hs, hsv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hv1)
      have h1 := piIsolated_commute gi hy1 (h5pi y hyo) hyv s hs hsv
      have h2 : s = 5 := by
        have := h1.2; rw [hc5] at this
        exact (Nat.prime_dvd_prime_iff_eq hs (by norm_num)).1 this
      refine h5K (h2 ▸ hsv.trans ?_)
      rw [← Subgroup.orderOf_mk v hv]; exact orderOf_dvd_natCard _
    haveI hnil := nilpotent_of_free hTh K inferInstance (by norm_num : Nat.Prime 5) hyo hyK
    haveI := Fact.mk Nat.prime_three
    obtain ⟨P⟩ : Nonempty (Sylow 3 K) := inferInstance
    haveI hPn : (P : Subgroup K).Normal := inferInstance
    haveI hPc : (P : Subgroup K).Characteristic := P.characteristic_of_normal hPn
    set R := (P : Subgroup K).map K.subtype with hR
    haveI hRn : R.Normal := by rw [hR]; infer_instance
    have hcR : Nat.card R = Nat.card P := Subgroup.card_map_of_injective K.subtype_injective
    rw [hqp.1, hqp.2] at hqG
    have hGL : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := card_GL_small.2
    rw [hGL] at hidx
    -- `|R| = 3^j`, `81 ∣ 3^j 20160`
    obtain ⟨j, hj, hj3⟩ : ∃ j, Nat.card R = 3 ^ j ∧ 3 ^ 4 ∣ 3 ^ j * 20160 := by
      refine ⟨_, hcR.trans P.card_eq_multiplicity, ?_⟩
      have h1 : 3 ^ 4 ∣ Nat.card K * K.index := by rw [K.card_mul_index]; simpa using hqG
      have h2 : 3 ^ 4 ∣ Nat.card K * 20160 := h1.trans (Nat.mul_dvd_mul_left _ hidx)
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd (Nat.card K) 3
      have hm2 : ¬ 3 ∣ m := by
        intro h3
        refine Nat.pow_succ_factorization_not_dvd (Nat.card_pos (α := K)).ne' Nat.prime_three ?_
        rw [pow_succ]; conv_rhs => rw [hm]
        exact Nat.mul_dvd_mul_left _ h3
      rw [hm, show ∀ a b c : ℕ, a * b * c = b * (a * c) by intros; ring] at h2
      exact ((Nat.prime_three.coprime_iff_not_dvd.2 hm2).pow_left 4).dvd_of_dvd_mul_left h2
    have hRK : R ≤ K := by rw [hR]; rintro _ ⟨z, -, rfl⟩; exact z.2
    have h5R : 5 ∣ Nat.card R - 1 := by
      have h1 := free_dvd (zpowers y) R le_normalizer_of_normal fun z hz hz1 v hv hzv ↦ ?_
      · rwa [Nat.card_zpowers, hyo] at h1
      · -- `z` generates `⟨y⟩`
        have h2 : y ∈ zpowers z := by
          have h3 : orderOf z = 5 := by
            have h4 : orderOf z ∣ 5 := by
              have h5 := orderOf_dvd_natCard (⟨z, hz⟩ : zpowers y)
              rwa [Subgroup.orderOf_mk, Nat.card_zpowers, hyo] at h5
            exact ((Nat.dvd_prime (by norm_num)).1 h4).resolve_left fun h ↦ hz1 (orderOf_eq_one_iff.1 h)
          have h4 : zpowers z = zpowers y := Subgroup.eq_of_le_of_card_ge (by rwa [zpowers_le])
            (by rw [Nat.card_zpowers, Nat.card_zpowers, h3, hyo])
          rw [h4]; exact mem_zpowers y
        obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h2
        refine hyK v (hRK hv) ?_
        rw [← hi]; exact ((show Commute z v from hzv).zpow_left i).eq
    have hRb : R = ⊥ ∨ Nat.card R ≠ 3 ^ 4 := by
      by_cases h1 : Nat.card R = 3 ^ 4
      · left
        refine no_normal_sylow hNS hG Nat.prime_three hRn (IsPGroup.of_card h1) fun h2 ↦ ?_
        have h3 := R.card_mul_index
        rw [h1, hcG, hq3, show aN 3 = 25920 from rfl] at h3
        omega
      · exact .inr h1
    have hj4 : j ≤ 4 := by
      have h1 : 3 ^ j ∣ 25920 := by
        rw [← hj, show 25920 = aN q.card by rw [hq3]; rfl, ← hcG]; exact R.card_subgroup_dvd_card
      by_contra h3
      have h4 := (pow_dvd_pow 3 (show 5 ≤ j by omega)).trans h1
      norm_num at h4
    rcases hRb with h1 | h1
    · rw [h1, Subgroup.card_bot] at hj
      have : j = 0 := by
        by_contra h2
        have := Nat.one_lt_pow h2 (by norm_num : 1 < 3); omega
      rw [this] at hj3; norm_num at hj3
    · rw [hj] at h5R h1
      interval_cases j
      · norm_num at hj3
      · norm_num at hj3
      · norm_num at h5R
      · norm_num at h5R
      · exact h1 rfl

end Kourovka.Blueprint.TD
