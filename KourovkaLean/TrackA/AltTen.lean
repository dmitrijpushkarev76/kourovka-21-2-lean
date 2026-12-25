import KourovkaLean.TrackA.AltSmall
import KourovkaLean.TrackA.AltCount
import KourovkaLean.TrackA.AltArith
import KourovkaLean.TrackA.AltSocle

/-!
# Vol. II, Part II, section II.3, n = 10
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

set_option maxRecDepth 100000

theorem card_ten {G : Type} [Group G] (hG : Item4.InCl G (Alt 10)) :
    Nat.card G = 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 := by
  rw [hG.1, card_Alt 10 (by norm_num)]; decide +kernel

theorem no_35 {G : Type} [Group G] (hG : Item4.InCl G (Alt 10)) : ∀ x : G, orderOf x ≠ 7 * 5 :=
  fun x hx ↦ (show Nadj 10 7 5 by decide).not_exists (by norm_num) Nat.prime_five hG ⟨x, hx⟩

theorem alt_n10_rad : Alt_n10_rad := by
  intro G _ hG
  haveI := InCl.finite hG
  have hcG := card_ten hG
  have h7 : Nat.Prime 7 := by norm_num
  have h5 := Nat.prime_five
  haveI : Fact (Nat.Prime 5) := ⟨h5⟩
  haveI : Fact (Nat.Prime 7) := ⟨h7⟩
  have hsq7 : ¬ 7 ^ 2 ∣ Nat.card G := by rw [hcG]; decide +kernel
  have h7G : 7 ∣ Nat.card G := by rw [hcG]; decide +kernel
  have h5G : 5 ∣ Nat.card G := by rw [hcG]; decide +kernel
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  haveI := hKn
  -- no normal `7'`-subgroup has order divisible by 5
  have key : ∀ R : Subgroup G, R.Normal → 5 ∣ Nat.card R → ¬ 7 ∣ Nat.card R → False := by
    intro R hR hd5 hd7
    haveI := hR
    have h1 : 7 ∣ Nat.card (G ⧸ R) := by
      rw [R.card_eq_card_quotient_mul_card_subgroup] at h7G
      exact (h7.dvd_mul.1 h7G).resolve_right hd7
    obtain ⟨V, w, hV, hVp, hw, hn⟩ := frattini_step R h5 h7 hd5 h1
    have hwN : w ∈ normalizer (V : Set G) := mem_normalizer_fintype hn
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hVp
    have hk3 : k < 3 := by
      by_contra h
      have h2 : 5 ^ 3 ∣ Nat.card G := (pow_dvd_pow 5 (by omega)).trans
        (hk ▸ card_subgroup_dvd_card V)
      rw [hcG] at h2
      exact absurd h2 (by decide +kernel)
    let N := normalizer (V : Set G)
    have hVN : V ≤ N := le_normalizer
    haveI : (V.subgroupOf N).Normal := normal_in_normalizer
    have hc := commute_of_count (G := N) (q := 7) (r := 5) (k := k) (V := V.subgroupOf N)
      (y := ⟨w, hwN⟩) h7 h5 ((Nat.card_congr (subgroupOfEquivOfLe hVN).toEquiv).trans hk)
      (by rw [Subgroup.orderOf_mk, hw]) (by interval_cases k <;> decide)
    obtain ⟨v, hv, hv1⟩ : ∃ v ∈ V, v ≠ 1 := by
      by_contra h
      push_neg at h
      exact hV ((Subgroup.eq_bot_iff_forall V).2 h)
    have hwv : w * v = v * w := congrArg Subtype.val (hc ⟨v, hVN hv⟩ (mem_subgroupOf.2 hv))
    obtain ⟨x, hx⟩ := exists_order_of_commute h7 h5 (by norm_num) hk hw hv hv1 hwv
    exact no_35 hG x hx
  have h5K : ¬ 5 ∣ Nat.card (solvableRadical G) := by
    intro hd5
    by_cases hd7 : 7 ∣ Nat.card (solvableRadical G)
    · obtain ⟨R, hR, -, h1, h2⟩ := exists_normal_coprime _ G (solvableRadical G) hKn hKs rfl 7 5
        h7 h5 (by norm_num) (by norm_num)
        (fun h ↦ hsq7 (h.trans (card_subgroup_dvd_card _))) hd5
      exact key R hR h2 h1
    · exact key _ hKn hd5 hd7
  refine ⟨fun hd7 ↦ ?_, h5K⟩
  obtain ⟨x, hx⟩ := exists_order_of_normal (solvableRadical G) h7 h5 (by norm_num) hd7 hsq7 h5G h5K
    (by norm_num)
  exact no_35 hG x hx

theorem ker_conjNormal {X : Type} [Group X] (T : Subgroup X) [T.Normal] :
    (MulAut.conjNormal : X →* MulAut T).ker = centralizer (T : Set X) := by
  ext x
  rw [MonoidHom.mem_ker, mem_centralizer_iff]
  constructor
  · intro h v hv
    have h2 : (MulAut.conjNormal x : MulAut T) ⟨v, hv⟩ = ⟨v, hv⟩ := by rw [h]; rfl
    have h3 : x * v * x⁻¹ = v := by simpa using congrArg (Subtype.val : T → X) h2
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  · intro h
    ext v
    have := h v v.2
    simp [← this]

/-- If `C_X(T) = 1` and `T` is nonabelian simple, `|X : T|` divides `|Out T|`. -/
theorem index_dvd_out {X : Type} [Group X] [Finite X] {T : Subgroup X} (hTn : T.Normal)
    (hT : NonabSimple T) (hC : centralizer (T : Set X) = ⊥) : T.index ∣ (Inn T).index := by
  haveI := hTn
  haveI := finite_mulAut (U := T)
  have hinj : Function.Injective (MulAut.conjNormal : X →* MulAut T) := by
    rw [← MonoidHom.ker_eq_bot_iff, ker_conjNormal, hC]
  have h1 : Nat.card X ∣ Nat.card (MulAut T) := card_dvd_of_injective _ hinj
  have h2 : Nat.card (Inn T) = Nat.card T := by
    refine (Nat.card_congr (MonoidHom.ofInjective (f := (MulAut.conj : T →* MulAut T)) ?_).toEquiv).symm
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    by_contra ha1
    obtain ⟨b, hb⟩ := center_nonabSimple hT (a := a) (fun h ↦ ha1 (mem_bot.2 h))
    apply hb
    have h3 : MulAut.conj a b = b := by rw [MonoidHom.mem_ker.1 ha]; rfl
    rw [MulAut.conj_apply] at h3
    exact mul_inv_eq_iff_eq_mul.1 h3
  rw [← T.card_mul_index, ← (Inn T).card_mul_index, h2] at h1
  exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h1

/-- `T = PSL(2,32)` is impossible, since 31 divides its order. -/
theorem no_field_five (d : LieTypeIndex) (hd : d.Valid) (hdv : lieOrder d ∣ Nat.factorial 10 / 2)
    (h5 : 5 ∣ d.fieldExponent) : False := by
  obtain ⟨-, hN, hle⟩ := alt_2_1 d hd
  have h1 := (hle 10 (by norm_num) hdv).1
  have hr := d.characteristic_prime.two_le
  have ha := Nat.le_of_dvd (fieldExponent_pos d) h5
  have hN0 := lieN_pos d hd
  have hr2 : d.characteristic = 2 := by
    by_contra h
    have h3 : 2 * (5 * 1) ≤ (d.characteristic - 1) * (d.fieldExponent * lieN d) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul ha hN0)
    omega
  have h2 := (hle 10 (by norm_num) hdv).2 hr2
  have hN1 : lieN d = 1 := by
    by_contra h
    have h3 : 5 * 2 ≤ d.fieldExponent * lieN d := Nat.mul_le_mul ha (by omega)
    omega
  obtain ⟨q, rfl⟩ := hN.1 hN1
  rw [hN1, mul_one] at h2
  rw [LieTypeIndex.fieldExponent_A] at h5 ha h2
  rw [LieTypeIndex.characteristic_A] at hr2
  have hq : q.card = 32 := by rw [q.card_def, hr2, show q.exponent = 5 by omega]; norm_num
  have h3 : lieOrder (.A 1 q) = 32736 := by
    simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
  rw [h3] at hdv
  exact absurd hdv (by decide +kernel)

theorem alt_n10_socle : Alt_n10_socle := by
  intro hC hO hOu G _ hG
  haveI := InCl.finite hG
  have hcG := card_ten hG
  have hP : PSet 10 = {7} := by decide
  have h7 : Nat.Prime 7 := by norm_num
  haveI : Fact (Nat.Prime 7) := ⟨h7⟩
  obtain ⟨h7K, h5K⟩ := alt_n10_rad G hG
  obtain ⟨hKn, -, -⟩ := solvableRadicalSpec G
  haveI := hKn
  obtain ⟨T, hTn, hTs, hTP, -⟩ := alt_2_3 hC hO hOu 10 (by norm_num) G hG
    (by rw [hP]; intro p hp; rw [Finset.mem_singleton.1 hp]; exact h7K)
  have hT7 : 7 ∣ Nat.card T := hTP 7 (by rw [hP]; simp)
  set X := G ⧸ solvableRadical G with hX
  have hR : solvableRadical X = ⊥ := radical_quotient
  haveI := hTn
  have hXG : Nat.card X ∣ Nat.card G := card_quotient_dvd_card _
  have hTX := card_subgroup_dvd_card T
  have hsq : ¬ 7 ^ 2 ∣ Nat.card X := fun h ↦ absurd (h.trans hXG) (by rw [hcG]; decide +kernel)
  have hX7 : 7 ∣ Nat.card X := hT7.trans hTX
  have hCT : centralizer (T : Set X) = ⊥ := by
    set C := centralizer (T : Set X) with hCd
    have hCn : C.Normal := inferInstance
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := T) 7 hT7
    have ht' : orderOf (t : X) = 7 := by rw [Subgroup.orderOf_coe, ht]
    have h3 : ∀ {s : ℕ}, s.Prime → s ∣ Nat.card C → s = 3 := by
      intro s hs hsC
      haveI : Fact s.Prime := ⟨hs⟩
      by_contra hs3
      have hsG : s ∣ 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 := by
        rw [← hcG]; exact (hsC.trans (card_subgroup_dvd_card C)).trans hXG
      by_cases hs7 : s = 7
      · -- a 7-element of `C` lies in `T`, and `T ∩ C = 1`
        subst hs7
        obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 hsC
        have h2 : IsPGroup 7 (zpowers (c : X)) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hc, pow_one])
        obtain ⟨Q, hQ⟩ := h2.exists_le_sylow
        have hcT : (c : X) ∈ T := sylow_le_of_dvd hsq hTn hT7 Q (hQ (mem_zpowers _))
        have hc1 : (⟨(c : X), hcT⟩ : T) ≠ 1 := by
          intro h
          have h5 : (c : X) = 1 := congrArg (fun t : T ↦ (t : X)) h
          have h4 : c = 1 := Subtype.ext h5
          rw [h4, orderOf_one] at hc
          norm_num at hc
        obtain ⟨b, hb⟩ := center_nonabSimple hTs hc1
        exact hb (Subtype.ext (mem_centralizer_iff.1 c.2 b b.2).symm)
      · obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := C) s hsC
        have h4 : orderOf ((t : X) * c) = 7 * s := orderOf_mul_primes h7 hs (Ne.symm hs7) ht'
          (by rw [Subgroup.orderOf_coe, hc]) (mem_centralizer_iff.1 c.2 t t.2)
        obtain ⟨z, hz⟩ := InCl.exists_order_quot hG _ ((t : X) * (c : X))
        have hs' : s = 2 ∨ s = 5 := by
          simp only [hs.dvd_mul] at hsG
          rcases hsG with ((h | h) | h) | h
          · exact .inl ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).1 (hs.dvd_of_dvd_pow h))
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).1
              (hs.dvd_of_dvd_pow h)) hs3
          · exact .inr ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_five).1 (hs.dvd_of_dvd_pow h))
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hs h7).1 h) hs7
        have hna : Nadj 10 7 s := by rcases hs' with rfl | rfl <;> decide
        have hself : Item4.InCl (Alt 10) (Alt 10) := ⟨rfl, Equiv.refl _, fun _ ↦ dvd_rfl⟩
        exact hna.not_exists (by norm_num) hs hself ⟨z, hz.trans h4⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hPG : IsPGroup 3 C := IsPGroup.of_card
      (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' h3)
    haveI := hPG.isNilpotent
    by_contra hne
    exact not_solvable_of_radical hR hCn hne inferInstance
  refine ⟨T, hTn, hTs, hT7, ?_, hCT⟩
  by_contra h25
  have hTd : Nat.card T ∣ Nat.factorial 10 / 2 := by
    have : Nat.factorial 10 / 2 = 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 := by decide +kernel
    rw [this, ← hcG]; exact hTX.trans hXG
  have h25X : 5 ^ 2 ∣ Nat.card X := by
    have h1 : 5 ^ 2 ∣ Nat.card X * Nat.card (solvableRadical G) := by
      rw [← (solvableRadical G).card_eq_card_quotient_mul_card_subgroup, hcG]; decide +kernel
    exact (Nat.Coprime.pow_left 2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5K)).dvd_of_dvd_mul_right h1
  have h5i : 5 ∣ T.index := by
    by_contra h5i
    rw [← T.card_mul_index] at h25X
    exact h25 ((Nat.Coprime.pow_left 2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5i)).dvd_of_dvd_mul_right h25X)
  obtain ⟨d, ⟨e⟩, h1⟩ := out_prime hC hOu hTs Nat.prime_five le_rfl
    (h5i.trans (index_dvd_out hTn hTs hCT))
  have hcT : lieOrder d.val = Nat.card T := by rw [← hO d, Nat.card_congr e.toEquiv]
  rw [← hcT] at hTd
  obtain ⟨-, hN, hle⟩ := alt_2_1 d.val d.2
  have h2 := (hle 10 (by norm_num) hTd).1
  have hr := d.val.characteristic_prime.two_le
  rcases h1 with h1 | h1
  · obtain ⟨n, q, hd, hn⟩ := (dvd_of_dvd_diagNumber Nat.prime_five le_rfl _ h1).1
    have hn4 := Nat.le_of_dvd (by omega) hn
    have h3 : 4 * 5 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : 10 ≤ lieN d.val ∧ 1 ≤ d.val.fieldExponent := by
      have := q.exponent_pos
      rcases hd with hd | hd <;> rw [hd] <;>
        simp only [lieN, LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA] <;> omega
    have h5 : 1 * (1 * 10) ≤ (d.val.characteristic - 1) * (d.val.fieldExponent * lieN d.val) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul h4.2 h4.1)
    omega
  · exact no_field_five d.val d.2 hTd h1

theorem no_order_30 (s : Alt 10) : orderOf s ≠ 30 := by
  intro h
  have h0 : Nat.card {s : Alt 10 // orderOf s = 30} = 0 := by
    rw [card_Alt_order 10 (fun k ↦ k = 30)]; decide +kernel
  haveI : Nonempty {s : Alt 10 // orderOf s = 30} := ⟨⟨s, h⟩⟩
  exact Nat.card_pos.ne' h0

theorem alt_n10_J2 : Alt_n10_J2 := by
  intro G _ hG T hTn hTs hCT hJ
  haveI := InCl.finite hG
  have hcG := card_ten hG
  obtain ⟨hKn, -, -⟩ := solvableRadicalSpec G
  haveI := hKn
  set K := solvableRadical G with hKd
  haveI := hTn
  have hcT : Nat.card T = 604800 := hJ.1
  have hidx : T.index ∣ 2 := by
    have := index_dvd_out hTn hTs hCT
    rwa [hJ.2.1] at this
  have h1 := K.card_eq_card_quotient_mul_card_subgroup
  rw [← T.card_mul_index, hcG, hcT] at h1
  have hT1 : T.index = 1 := by
    refine ((Nat.dvd_prime Nat.prime_two).1 hidx).resolve_right fun h ↦ ?_
    rw [h] at h1; omega
  have hK3 : Nat.card K = 3 := by rw [hT1] at h1; omega
  have hTtop : T = ⊤ := index_eq_one.1 hT1
  haveI := hTs.2.1
  have hsim : IsSimpleGroup (G ⧸ K) := isSimpleGroup_of_index hTs.2.1 hT1
  have hp3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨hp3⟩
  -- `K` is central
  have hcent : centralizer (K : Set G) = ⊤ := by
    set C := centralizer (K : Set G) with hC
    haveI := isCyclic_of_card_prime (U := K) hp3 hK3
    have hKC : K ≤ C := fun x hx ↦ mem_centralizer_iff.2 fun y hy ↦
      congrArg Subtype.val ((IsCyclic.commGroup (α := K)).mul_comm ⟨y, hy⟩ ⟨x, hx⟩)
    have hCi : C.index ∣ 2 := by
      have h2 : (MulAut.conjNormal : G →* MulAut K).ker.index ∣ Nat.card (MulAut K) := by
        rw [index_ker]; exact card_subgroup_dvd_card _
      rwa [ker_conjNormal, card_mulAut_prime hp3 hK3] at h2
    have hCn : C.Normal := inferInstance
    have hCm : (C.map (QuotientGroup.mk' K)).Normal :=
      Subgroup.Normal.map hCn _ (QuotientGroup.mk'_surjective K)
    have hcm := card_map_mk hKC
    have hCc := C.card_mul_index
    rw [hcG] at hCc
    haveI := hsim
    rcases hCm.eq_bot_or_eq_top with h | h
    · exfalso
      rw [h, card_bot, hK3] at hcm
      have := Nat.le_of_dvd (by norm_num) hCi
      rw [hcm] at hCc; omega
    · rw [h, card_top, ← K.card_eq_card_quotient_mul_card_subgroup] at hcm
      exact eq_top_of_card_eq _ hcm
  -- an element of order 30
  obtain ⟨t, ht⟩ := hJ.2.2.2.2 rfl
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K (t : G ⧸ K)
  have hgo : 10 ∣ orderOf g := by
    have h2 : orderOf (QuotientGroup.mk' K g) = 10 := by rw [hg, Subgroup.orderOf_coe, ht]
    rw [← h2]; exact orderOf_map_dvd _ g
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK3])
  have hko : orderOf (k : G) = 3 := by rw [Subgroup.orderOf_coe, hk]
  have hgk : Commute g k := by
    have h2 : g ∈ centralizer (K : Set G) := hcent ▸ mem_top g
    exact (mem_centralizer_iff.1 h2 k k.2).symm
  have h30 : ∃ x : G, 30 ∣ orderOf x := by
    by_cases h3 : 3 ∣ orderOf g
    · exact ⟨g, (by norm_num : 30 = 10 * 3) ▸
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hgo h3⟩
    · refine ⟨g * k, ?_⟩
      rw [hgk.orderOf_mul_eq_mul_orderOf_of_coprime (by
        rw [hko]; exact ((Nat.Prime.coprime_iff_not_dvd hp3).2 h3).symm), hko]
      exact (by norm_num : 30 = 10 * 3) ▸ Nat.mul_dvd_mul_right hgo 3
  obtain ⟨x, hx⟩ := h30
  obtain ⟨s, hs⟩ := InCl.exists_order hG x hx
  exact no_order_30 s hs

theorem alt_n10 : Alt_n10 := by
  intro hC hO hOu G _ hG
  haveI := InCl.finite hG
  obtain ⟨T, hTn, hTs, h7, h25, hc⟩ := alt_n10_socle hC hO hOu G hG
  haveI := hTs.2.1
  have hcG := card_ten hG
  have hdv : Nat.card T ∣ Nat.card G :=
    (card_subgroup_dvd_card T).trans (card_quotient_dvd_card _)
  rcases alt_n10_ident hC hO T (hcG ▸ hdv)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h25 h7) with ⟨⟨e⟩⟩ | h
  · have h1 : Nat.card T = Nat.card G := by rw [hG.1]; exact Nat.card_congr e.toEquiv
    have h2 : Nat.card (G ⧸ solvableRadical G) ≤ Nat.card G :=
      Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
    have hT : T = ⊤ := eq_top_of_card_eq _ (le_antisymm (card_le_card_group T) (h1 ▸ h2))
    have hK : Function.Bijective (QuotientGroup.mk' (solvableRadical G)) := by
      refine (Nat.bijective_iff_surjective_and_card _).2 ⟨QuotientGroup.mk'_surjective _, ?_⟩
      rw [← h1, hT, card_top]
    exact ⟨(MulEquiv.ofBijective _ hK).trans
      (((MulEquiv.subgroupCongr hT).trans topEquiv).symm.trans e)⟩
  · exact absurd h (alt_n10_J2 G hG T hTn hTs hc)

end Kourovka.Blueprint
