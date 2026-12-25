import KourovkaLean.Item1.Lemma1
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Normal subgroups below a solvable normal subgroup

Support for TEXT I, (3.1) and (3.2): the source's use of `O_{p'}`, the Hall-Higman lemma for a
group with Sylow `p`-subgroup of order `p`, and chief series.
-/

universe u

namespace Kourovka

open scoped commutatorElement

theorem prime_dvd_pGroup {G : Type u} [Group G] {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    {N : Subgroup G} [Finite N] (hN : IsPGroup r N) (h : s ∣ Nat.card N) : s = r := by
  have := Fact.mk hr
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hN
  exact (Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow (hk ▸ h))

/-- A nontrivial solvable normal subgroup `K` of `G` contains a nontrivial abelian `r`-subgroup
that is normal in `G`. -/
theorem exists_normal_pGroup_le {G : Type u} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) (hK1 : K ≠ ⊥) : ∃ (r : ℕ) (N : Subgroup G), r.Prime ∧ N.Normal ∧
      N ≠ ⊥ ∧ N ≤ K ∧ IsPGroup r N ∧ ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
  classical
  have hs : ∃ n, Subgroup.derivedSeries K n = ⊥ := hK.solvable
  have hKnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hK1
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hs = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    have := Nat.find_spec hs
    rw [h, Subgroup.derivedSeries_zero] at this
    exact top_ne_bot this
  let D := Subgroup.derivedSeries K m
  have hD : D ≠ ⊥ := Nat.find_min hs (by omega)
  have hD' : ⁅D, D⁆ = ⊥ := by
    have := Nat.find_spec hs
    rwa [hm, Subgroup.derivedSeries_succ] at this
  have hDc : D.Characteristic := Subgroup.derivedSeries_characteristic K m
  let E : Subgroup G := D.map K.subtype
  have hEn : E.Normal := inferInstance
  have hE : E ≠ ⊥ := by
    rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]
  have hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : ⁅a, b⁆ ∈ ⁅D, D⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [hD', Subgroup.mem_bot] at h1
    exact congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 h1)
  have hcomm : IsMulCommutative E := IsMulCommutative.of_setLike_mul_comm hEc
  have hcard : Nat.card E ≠ 1 := fun h ↦ hE (Subgroup.card_eq_one.1 h)
  have hr := Nat.minFac_prime hcard
  have : Fact (Nat.minFac (Nat.card E)).Prime := ⟨hr⟩
  obtain ⟨P⟩ : Nonempty (Sylow (Nat.minFac (Nat.card E)) E) := inferInstance
  have hPn : (P : Subgroup E).Normal := inferInstance
  have : (P : Subgroup E).Characteristic := P.characteristic_of_normal hPn
  refine ⟨_, (P : Subgroup E).map E.subtype, hr, inferInstance, ?_, ?_, P.isPGroup.map _, ?_⟩
  · rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ E.subtype_injective]
    exact P.ne_bot_of_dvd_card (Nat.minFac_dvd _)
  · exact (Subgroup.map_subtype_le _).trans (Subgroup.map_subtype_le _)
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact hEc a a.property b b.property

/-- `|K| = |K/N| |N|` for `N ≤ K`, `N` normal in `G`. -/
theorem card_map_mk {G : Type u} [Group G] [Finite G] {N K : Subgroup G} [N.Normal] (h : N ≤ K) :
    Nat.card K = Nat.card (K.map (QuotientGroup.mk' N)) * Nat.card N := by
  let f := (QuotientGroup.mk' N).subgroupMap K
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h2 : Nat.card (K ⧸ f.ker) = Nat.card (K.map (QuotientGroup.mk' N)) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
      ((QuotientGroup.mk' N).subgroupMap_surjective K)).toEquiv
  have h3 : f.ker = N.subgroupOf K := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff (N := N)]
    exact Subtype.ext_iff
  rw [h1, h2, h3, Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

theorem card_comap_mk {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (Q : Subgroup (G ⧸ N)) :
    Nat.card (Q.comap (QuotientGroup.mk' N)) = Nat.card Q * Nat.card N := by
  have h1 : N ≤ Q.comap (QuotientGroup.mk' N) := by
    intro y hy
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]
    exact Q.one_mem
  rw [card_map_mk h1, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

/-- Hall-Higman step of (3.1), part (b): if `p` divides `|K|` exactly once, `s ∤ p - 1` and
`s ∣ |K|`, then `s` divides the order of a normal `p'`-subgroup of `G` inside `K`. -/
theorem exists_normal_coprime (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] (K : Subgroup G),
    K.Normal → Group.IsSolvable K → Nat.card G = n → ∀ p s : ℕ, p.Prime → s.Prime → s ≠ p →
    ¬ s ∣ p - 1 → ¬ p ^ 2 ∣ Nat.card K → s ∣ Nat.card K →
    ∃ R : Subgroup G, R.Normal ∧ R ≤ K ∧ ¬ p ∣ Nat.card R ∧ s ∣ Nat.card R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ K _ hK hn p s hp hs hsp hsp1 hp2 hsK
  have := Fact.mk hp
  have := Fact.mk hs
  have hK1 : K ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hsK
    exact hs.one_lt.ne' (Nat.dvd_one.1 hsK)
  obtain ⟨r, N, hr, hNn, hN, hNK, hNr, hNc⟩ := exists_normal_pGroup_le K hK hK1
  by_cases hrs : r = s
  · subst hrs
    refine ⟨N, hNn, hNK, fun h ↦ hsp (prime_dvd_pGroup hr hp hNr h).symm, ?_⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNr
    rw [hk]
    refine dvd_pow_self r fun h0 ↦ hN (Subgroup.card_eq_one.1 (by rw [hk, h0, pow_zero]))
  by_cases hrp : r = p
  · subst hrp
    -- `C = C_K(N)` contains the `s`-part of `K`
    let C := K ⊓ Subgroup.centralizer (N : Set G)
    have hCn : C.Normal := inferInstance
    have hNC : N ≤ C := le_inf hNK fun a ha ↦ Subgroup.mem_centralizer_iff.2 fun b hb ↦ hNc b hb a ha
    have hNcard : Nat.card N = r := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNr
      have hk0 : k ≠ 0 := fun h0 ↦ hN (Subgroup.card_eq_one.1 (by rw [hk, h0, pow_zero]))
      have hk2 : k < 2 := by
        by_contra h
        exact hp2 ((pow_dvd_pow r (not_lt.1 h)).trans (hk ▸ Subgroup.card_dvd_of_le hNK))
      rw [hk, show k = 1 by omega, pow_one]
    have hNcyc : IsCyclic N := isCyclic_of_prime_card hNcard
    have hsC : s ∣ Nat.card C := by
      let f : K →* MulAut N := (MulAut.conjNormal : G →* MulAut N).comp K.subtype
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      have h2 : Nat.card (K ⧸ f.ker) ∣ r - 1 := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
        have h3 := Subgroup.card_subgroup_dvd_card f.range
        rwa [IsCyclic.card_mulAut, hNcard, Nat.totient_prime hr] at h3
      have h3 : Nat.card f.ker ∣ Nat.card C := by
        have h6 : Nat.card (f.ker.map K.subtype) = Nat.card f.ker :=
          Subgroup.card_map_of_injective K.subtype_injective
        rw [← h6]
        refine Subgroup.card_dvd_of_le ?_
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x.property, Subgroup.mem_centralizer_iff.2 fun a ha ↦ ?_⟩
        have h4 := congrArg (fun g : MulAut N ↦ ((g ⟨a, ha⟩ : N) : G)) (MonoidHom.mem_ker.1 hx)
        have h5 : (x : G) * a * (x : G)⁻¹ = a := h4
        exact (mul_inv_eq_iff_eq_mul.1 h5).symm
      rw [h1] at hsK
      exact ((hs.dvd_mul.1 hsK).resolve_left fun h ↦ hsp1 (h.trans h2)).trans h3
    -- a complement of `N` in `C`
    let N' := N.subgroupOf C
    have hN'c : Nat.card N' = r := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNC).toEquiv, hNcard]
    have hCcard := N'.card_mul_index
    have hco : ¬ r ∣ N'.index := by
      intro h
      refine hp2 ((show r ^ 2 ∣ Nat.card C from ?_).trans (Subgroup.card_dvd_of_le inf_le_left))
      rw [← hCcard, hN'c, sq]
      exact mul_dvd_mul_left r h
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime (N := N')
      (by rw [hN'c]; exact (Nat.Prime.coprime_iff_not_dvd hr).2 hco)
    have hQc : Nat.card Q = N'.index := hQ.symm.index_eq_card.symm
    have hQi : Q.index = r := by rw [hQ.index_eq_card, hN'c]
    have hcen : ∀ a ∈ N', ∀ c : C, a * c = c * a := by
      intro a ha c
      refine Subtype.ext ?_
      exact Subgroup.mem_centralizer_iff.1 c.property.2 (a : G) (Subgroup.mem_subgroupOf.1 ha)
    -- `Q` consists of the elements of `C` with `|Q|`-th power 1
    have hQm : ∀ c : C, c ∈ Q ↔ c ^ Nat.card Q = 1 := by
      intro c
      constructor
      · intro hc
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hc⟩ : Q)))
      · intro hc
        obtain ⟨⟨a, q⟩, rfl⟩ := hQ.2 c
        have h1 : Commute (a : C) (q : C) := hcen a a.property q
        have h2 : (a : C) ^ Nat.card Q = 1 := by
          have h3 : ((a : C) * (q : C)) ^ Nat.card Q = 1 := hc
          rw [h1.mul_pow] at h3
          have h4 : (q : C) ^ Nat.card Q = 1 :=
            congrArg Subtype.val (pow_card_eq_one' (x := q))
          rwa [h4, mul_one] at h3
        have h3 : (a : C) ^ r = 1 := by
          have h5 : (a : C) ^ Nat.card N' = 1 := congrArg Subtype.val (pow_card_eq_one' (x := a))
          rwa [hN'c] at h5
        have h4 : (a : C) = 1 := by
          have h5 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
          rw [hQc, Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hr).2 hco).symm] at h5
          exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h5)
        change (a : C) * (q : C) ∈ Q
        rw [h4, one_mul]; exact q.property
    refine ⟨Q.map C.subtype, ⟨?_⟩, (Subgroup.map_subtype_le _).trans inf_le_left, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩ g
      refine ⟨⟨g * c * g⁻¹, hCn.conj_mem _ c.property g⟩, (hQm _).2 (Subtype.ext ?_), rfl⟩
      have h1 := congrArg Subtype.val ((hQm c).1 hc)
      rw [Subgroup.coe_pow, Subgroup.coe_one] at h1 ⊢
      change (g * (c : G) * g⁻¹) ^ Nat.card Q = 1
      rw [conj_pow, h1, mul_one, mul_inv_cancel]
    · rw [Subgroup.card_map_of_injective C.subtype_injective, hQc]; exact hco
    · rw [Subgroup.card_map_of_injective C.subtype_injective, hQc]
      rw [← hCcard, hN'c] at hsC
      exact (hs.dvd_mul.1 hsC).resolve_left fun h ↦
        hsp ((Nat.prime_dvd_prime_iff_eq hs hr).1 h)
  -- `r ≠ p, s`: pass to `G ⧸ N`
  have hlt : Nat.card (G ⧸ N) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hN)
  have hc := card_map_mk hNK
  have hsol : Group.IsSolvable (K.map (QuotientGroup.mk' N)) :=
    Group.isSolvable_of_surjective ((QuotientGroup.mk' N).subgroupMap_surjective K)
  have hKn : (K.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  obtain ⟨R, hRn, hRK, hR1, hR2⟩ := ih _ hlt (G ⧸ N) (K.map (QuotientGroup.mk' N)) hKn hsol rfl
    p s hp hs hsp hsp1 (fun h ↦ hp2 (hc ▸ h.mul_right _))
    ((hs.dvd_mul.1 (hc ▸ hsK)).resolve_right fun h ↦ hrs (prime_dvd_pGroup hr hs hNr h).symm)
  refine ⟨R.comap (QuotientGroup.mk' N), inferInstance, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hRK hx
    have h1 : y⁻¹ * x ∈ N := QuotientGroup.eq.1 hyx
    simpa using K.mul_mem hy (hNK h1)
  · rw [card_comap_mk]
    intro h
    rcases hp.dvd_mul.1 h with h | h
    · exact hR1 h
    · exact hrp (prime_dvd_pGroup hr hp hNr h).symm
  · rw [card_comap_mk]; exact hR2.mul_right _

/-- (3.2), second half: if the `F_p`-dimension of every `p`-section `A/B`, `B ≤ A ≤ K` normal in
`G`, is divisible by `M`, then `M` divides `v_p |K|`. -/
theorem dvd_factorization_card (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] (K : Subgroup G),
    K.Normal → Group.IsSolvable K → Nat.card G = n → ∀ p M : ℕ, p.Prime →
    (∀ A B : Subgroup G, A.Normal → B.Normal → B ≤ A → A ≤ K → ∀ m, B.relIndex A = p ^ m → M ∣ m) →
    M ∣ (Nat.card K).factorization p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ K _ hK hn p M hp h
  have := Fact.mk hp
  by_cases hK1 : K = ⊥
  · rw [hK1, Subgroup.card_bot, Nat.factorization_one]; exact dvd_zero _
  obtain ⟨r, N, hr, hNn, hN, hNK, hNr, -⟩ := exists_normal_pGroup_le K hK hK1
  have hlt : Nat.card (G ⧸ N) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hN)
  rw [card_map_mk hNK, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply]
  refine dvd_add ?_ ?_
  · refine ih _ hlt (G ⧸ N) (K.map (QuotientGroup.mk' N))
      (Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N))
      (Group.isSolvable_of_surjective ((QuotientGroup.mk' N).subgroupMap_surjective K)) rfl p M hp
      fun A B _ _ hBA hAK m hm ↦ ?_
    refine h (A.comap (QuotientGroup.mk' N)) (B.comap (QuotientGroup.mk' N)) inferInstance
      inferInstance (Subgroup.comap_mono hBA) ?_ m ?_
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hAK hx
      have h1 : y⁻¹ * x ∈ N := QuotientGroup.eq.1 hyx
      simpa using K.mul_mem hy (hNK h1)
    · rw [Subgroup.relIndex_comap,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N), hm]
  · by_cases hrp : r = p
    · subst hrp
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNr
      rw [hk, Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
      exact h N ⊥ hNn inferInstance bot_le hNK k (by rw [Subgroup.relIndex_bot_left, hk])
    · rw [Nat.factorization_eq_zero_of_not_dvd fun h1 ↦ hrp (prime_dvd_pGroup hr hp hNr h1).symm]
      exact dvd_zero _

end Kourovka
