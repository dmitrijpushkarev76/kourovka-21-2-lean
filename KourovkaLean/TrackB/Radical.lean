import KourovkaLean.TrackB.General
import KourovkaLean.TrackA.PSL2Main
import KourovkaLean.Lib.Hall

/-!
# Vol. II, Part III, L3: a prime `u !~ 2` does not divide the order of the radical
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

/-- Nonidentity elements of `a`-power and `b`-power order do not commute when `a !~ b`. -/
theorem eq_one_of_commute {X : Type*} [Group X] [Finite X] {a b i j : ℕ} (ha : a.Prime)
    (hb : b.Prime) (hab : a ≠ b) (hn : Nonadjacent X a b) {x y : X} (hx : x ^ a ^ i = 1)
    (hy : y ^ b ^ j = 1) (hc : x * y = y * x) (hx1 : x ≠ 1) : y = 1 := by
  by_contra hy1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow ha).1 (orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hb).1 (orderOf_dvd_of_pow_eq_one hy)
  have hk0 : k ≠ 0 := by
    rintro rfl; exact hx1 (orderOf_eq_one_iff.1 (by simpa using hk))
  have hl0 : l ≠ 0 := by
    rintro rfl; exact hy1 (orderOf_eq_one_iff.1 (by simpa using hl))
  refine hn.not_dvd_orderOf (x * y) ?_
  rw [(show Commute x y from hc).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hk, hl]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes ha hb).2 hab)), hk, hl]
  exact mul_dvd_mul (dvd_pow_self a hk0) (dvd_pow_self b hl0)

/-- The order of a 2-element of `G` divides the exponent of a Sylow 2-subgroup of `S`. -/
theorem orderOf_dvd_exponent {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S)
    (P : Sylow 2 S) {x : G} {i : ℕ} (hx : x ^ 2 ^ i = 1) : orderOf x ∣ Monoid.exponent P := by
  haveI := Fact.mk Nat.prime_two
  obtain ⟨y, hy⟩ := III_L1_a hG x
  have h1 : IsPGroup 2 (zpowers y) := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hx)
    exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hy, hk])
  obtain ⟨P', hP'⟩ := h1.exists_le_sylow
  rw [Monoid.exponent_eq_of_mulEquiv (P.equiv P'), ← hy,
    ← Subgroup.orderOf_mk y (hP' (mem_zpowers y))]
  exact Monoid.order_dvd_exponent _

/-- (FC): a 2-subgroup `Q` acting freely on `R ≠ 1` of odd order has `|Q| ≤ 2E`. -/
theorem card_le_two_exponent (hF : Ext_FrobeniusComplementTwo) {S G : Type} [Group S] [Finite S]
    [Group G] (hG : Item4.InCl G S) (P : Sylow 2 S) (Q R : Subgroup G) (hQ : IsPGroup 2 Q)
    (hR : R ≠ ⊥) (hRo : Odd (Nat.card R)) (hQR : Q ≤ normalizer (R : Set G))
    (hfree : ∀ q ∈ Q, q ≠ 1 → ∀ r ∈ R, q * r = r * q → r = 1) :
    Nat.card Q ≤ 2 * Monoid.exponent P := by
  haveI := InCl.finite hG
  haveI : Nontrivial R := (Subgroup.nontrivial_iff_ne_bot R).2 hR
  have key : ∃ x : Q, Nat.card Q ≤ 2 * orderOf x := by
    have hf : ∀ g : Q, g ≠ 1 → ∀ r : R,
        (R.normalizerMonoidHom.comp (inclusion hQR)) g r = r → r = 1 := by
      intro g hg r h
      refine Subtype.ext (hfree g g.2 (fun h1 ↦ hg (Subtype.ext h1)) r r.2 ?_)
      have := congrArg Subtype.val h
      exact mul_inv_eq_iff_eq_mul.1 this
    rcases hF Q R (R.normalizerMonoidHom.comp (inclusion hQR)) hQ hRo hf with h | ⟨n, hn, ⟨e⟩⟩
    · obtain ⟨x, hx⟩ := h.exists_generator
      exact ⟨x, by rw [orderOf_eq_card_of_forall_mem_zpowers hx]; omega⟩
    · haveI : NeZero n := ⟨by omega⟩
      refine ⟨e.symm (QuaternionGroup.a 1), ?_⟩
      rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_a_one, Nat.card_congr e.toEquiv,
        Nat.card_eq_fintype_card, QuaternionGroup.card]
      try omega
  obtain ⟨x, hx⟩ := key
  obtain ⟨i, hi⟩ := hQ x
  have h1 := orderOf_dvd_exponent hG P (x := (x : G)) (i := i) (by simpa using congrArg Subtype.val hi)
  rw [Subgroup.orderOf_coe] at h1
  have h2 := Nat.le_of_dvd (Monoid.exponent_pos_of_exists _ Nat.card_pos fun g ↦ pow_card_eq_one') h1
  omega

theorem iii_L3 : III_L3 := by
  intro hFT hFC S G _ _ _ hG u P hu hu2 huS hn hE hs huK
  haveI := InCl.finite hG
  have hnG := InCl.nonadjacent hG hn
  haveI := Fact.mk hu
  haveI := Fact.mk Nat.prime_two
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  set K := solvableRadical G with hKdef
  have hodd : ∀ {X : Type} [Group X] {V : Subgroup X} [Finite V], IsPGroup u V → Odd (Nat.card V) := by
    intro X _ V _ h
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 h
    rw [hk]; exact (hu.odd_of_ne_two hu2).pow
  -- a Hall {2,u}-subgroup `H` of `K`
  obtain ⟨H, hH1, hH2⟩ := exists_hall (fun r ↦ r = 2 ∨ r = u) _ K hKs rfl
  have huH : ¬ u ∣ H.index := fun h ↦ hH2 u hu h (.inr rfl)
  have h2H : ¬ 2 ∣ H.index := fun h ↦ hH2 2 Nat.prime_two h (.inl rfl)
  have huH' : u ∣ Nat.card H := by
    rw [← H.card_mul_index] at huK
    exact (hu.dvd_mul.1 huK).resolve_right huH
  obtain ⟨R⟩ : Nonempty (Sylow u H) := inferInstance
  have hRpg : IsPGroup u ((R : Subgroup H).map H.subtype) := R.isPGroup'.map _
  have hRi : ¬ u ∣ ((R : Subgroup H).map H.subtype).index := by
    rw [index_map_subtype]
    exact fun h ↦ (hu.dvd_mul.1 h).elim (R.not_dvd_index) huH
  let RK : Sylow u K := hRpg.toSylow hRi
  let R0 : Subgroup G := (RK : Subgroup K).map K.subtype
  have hR0 : IsPGroup u R0 := RK.isPGroup'.map _
  have e1 : R ≃* RK := (R : Subgroup H).equivMapOfInjective _ H.subtype_injective
  have e2 : RK ≃* R0 := (RK : Subgroup K).equivMapOfInjective _ K.subtype_injective
  have hRne : Nat.card R ≠ 1 := by
    intro h
    have := R.not_dvd_index
    rw [← (R : Subgroup H).card_mul_index, h, one_mul] at huH'
    exact this huH'
  have hR0ne : R0 ≠ ⊥ := by
    intro h
    refine hRne ?_
    rw [Nat.card_congr (e1.trans e2).toEquiv, h, Subgroup.card_bot]
  have hfr : normalizer (R0 : Set G) ⊔ K = ⊤ := RK.normalizer_sup_eq_top
  -- `R` is not cyclic
  have hncyc : ¬ IsCyclic R := by
    intro hcyc
    haveI : IsCyclic R0 := isCyclic_of_surjective (e1.trans e2) (e1.trans e2).surjective
    refine hs ?_
    have hCo : Odd (Nat.card (centralizer (R0 : Set G))) := by
      by_contra ho
      obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 (Nat.not_odd_iff_even.1 ho).two_dvd
      obtain ⟨y, hy, hy1⟩ : ∃ y ∈ R0, y ≠ 1 := by
        obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hR0ne
        exact ⟨a, a.2, fun h ↦ ha (Subtype.ext h)⟩
      obtain ⟨j, hj⟩ := hR0 ⟨y, hy⟩
      refine hy1 (eq_one_of_commute (i := 1) (j := j) Nat.prime_two hu hu2.symm hnG (x := (t : G)) ?_ ?_
        (mem_centralizer_iff.1 t.2 y hy).symm fun h ↦ ?_)
      · rw [pow_one, ← ht, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
      · simpa using congrArg Subtype.val hj
      · rw [← Subgroup.orderOf_coe, h, orderOf_one] at ht; omega
    haveI hCs := hFT _ hCo
    haveI : Group.IsSolvable (MulAut R0) := by
      letI : CommGroup (MulAut R0) := { (inferInstance : Group (MulAut R0)) with
        mul_comm := fun a b ↦ (IsCyclic.mulAutMulEquiv R0).injective (by
          rw [map_mul, map_mul, mul_comm]) }
      infer_instance
    have hNs : Group.IsSolvable (normalizer (R0 : Set G)) := by
      haveI : Group.IsSolvable R0.normalizerMonoidHom.ker := by
        rw [normalizerMonoidHom_ker]
        exact Group.isSolvable_of_isSolvable_injective
          (f := ((normalizer (R0 : Set G)).subtype.subgroupComap (centralizer (R0 : Set G))))
          fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : centralizer (R0 : Set G) ↦ (z : G)) h))
      exact Group.isSolvable_of_ker_le_range (R0.normalizerMonoidHom.ker).subtype R0.normalizerMonoidHom
        (by rw [Subgroup.range_subtype])
    have h1 := isSolvable_sup K _ hKs hNs
    rw [sup_comm, hfr] at h1
    exact Group.isSolvable_of_surjective (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom)
      Subgroup.topEquiv.surjective
  -- a minimal normal subgroup of `H` is a `u`-group
  haveI : Group.IsSolvable H := inferInstance
  haveI : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1
    (lt_of_lt_of_le hu.one_lt (Nat.le_of_dvd Nat.card_pos huH'))
  have hnH : Nonadjacent H 2 u := (hnG.subgroup K).subgroup H
  obtain ⟨r, N, hr, hNn, hN, hNr, -⟩ := exists_normal_pGroup H
  haveI := Fact.mk hr
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNr
  have hk0 : k ≠ 0 := by
    rintro rfl; exact hN (Subgroup.card_eq_one.1 (by simpa using hk))
  have hru : r = u := by
    refine (hH1 r hr ((hk ▸ dvd_pow_self r hk0).trans N.card_subgroup_dvd_card)).resolve_left ?_
    rintro rfl
    refine hncyc (isCyclic_of_fixedPointFree hu2 (R : Subgroup H) N R.isPGroup' hN ?_
      (fun y _ v hv ↦ hNn.conj_mem v hv y) ?_)
    · rw [hk]; exact fun h ↦ hu2 ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (hu.dvd_of_dvd_pow h))
    · intro y hy hy1 v hv hc
      obtain ⟨j, hj⟩ := R.isPGroup' ⟨y, hy⟩
      obtain ⟨i, hi⟩ := hNr ⟨v, hv⟩
      exact eq_one_of_commute hu Nat.prime_two hu2 hnH.symm
        (by simpa using congrArg Subtype.val hj) (by simpa using congrArg Subtype.val hi) hc hy1
  subst hru
  -- the bound for a 2-subgroup acting on a `u`-subgroup
  have bound : ∀ Q V : Subgroup G, IsPGroup 2 Q → IsPGroup r V → V ≠ ⊥ →
      Q ≤ normalizer (V : Set G) → Nat.card Q ≤ 2 * Monoid.exponent P := by
    intro Q V hQ hV hV1 hQV
    refine card_le_two_exponent hFC hG P Q V hQ hV1 (hodd hV) hQV fun q hq hq1 v hv hc ↦ ?_
    obtain ⟨j, hj⟩ := hQ ⟨q, hq⟩
    obtain ⟨i, hi⟩ := hV ⟨v, hv⟩
    exact eq_one_of_commute Nat.prime_two hu hu2.symm hnG
      (by simpa using congrArg Subtype.val hj) (by simpa using congrArg Subtype.val hi) hc hq1
  let ι : H →* G := K.subtype.comp H.subtype
  have hι : Function.Injective ι := K.subtype_injective.comp H.subtype_injective
  obtain ⟨P0⟩ : Nonempty (Sylow 2 H) := inferInstance
  have b1 : Nat.card P0 ≤ 2 * Monoid.exponent P := by
    have := bound ((P0 : Subgroup H).map ι) (N.map ι) (P0.isPGroup'.map _) (hNr.map _)
      (fun h ↦ hN ((Subgroup.map_eq_bot_iff_of_injective _ hι).1 h)) ?_
    · rwa [Subgroup.card_map_of_injective hι] at this
    · rintro _ ⟨y, -, rfl⟩
      rw [Subgroup.mem_normalizer_iff]
      intro g
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨y * n * y⁻¹, hNn.conj_mem n hn y, by simp⟩
      · rintro ⟨n, hn, h⟩
        refine ⟨y⁻¹ * n * y, by simpa using hNn.conj_mem n hn y⁻¹, ?_⟩
        rw [map_mul, map_mul, h, map_inv]; group
  obtain ⟨Q⟩ : Nonempty (Sylow 2 (normalizer (R0 : Set G))) := inferInstance
  have b2 : Nat.card Q ≤ 2 * Monoid.exponent P := by
    have := bound ((Q : Subgroup _).map (normalizer (R0 : Set G)).subtype) R0 (Q.isPGroup'.map _) hR0
      hR0ne (Subgroup.map_subtype_le _)
    rwa [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at this
  -- the count of the 2-parts
  have c1 : K.index ∣ Nat.card (normalizer (R0 : Set G)) := by
    rw [← K.relIndex_top_right, ← hfr, relIndex_sup_right]
    exact relIndex_dvd_card _ _
  have c2 : Nat.card P ∣ Nat.card Q * Nat.card P0 := by
    rw [Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity, ← pow_add,
      ← hG.1, ← K.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' K.index_ne_zero_of_finite,
      ← H.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' H.index_ne_zero_of_finite]
    refine pow_dvd_pow 2 ?_
    have := (Nat.factorization_le_iff_dvd K.index_ne_zero_of_finite Nat.card_pos.ne').2 c1 2
    have h0 := Nat.factorization_eq_zero_of_not_dvd h2H
    simp only [Finsupp.add_apply, h0]
    omega
  have c3 := Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) c2
  have c4 := Nat.mul_le_mul b2 b1
  nlinarith

end Kourovka.Blueprint
