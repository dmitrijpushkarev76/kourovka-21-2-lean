import KourovkaLean.TrackB.General
import KourovkaLean.TrackB.Red

/-!
# Vol. II, Part III: chief factors inside `K`, and `III_9_factor`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- A normal section of `G` inside the solvable normal subgroup `K`, of `r`-power order. As `exists_factor`
in `TrackC/Necessary.lean`, with the inclusion in `K`. -/
theorem exists_factor' {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) {r : ℕ} (hr : r.Prime) (hrK : r ∣ Nat.card K) :
    ∃ (B : Subgroup G) (_ : B.Normal) (V : Subgroup (G ⧸ B)), B ≤ K ∧ V.Normal ∧ V ≠ ⊥ ∧
      IsPGroup r V ∧ V ≤ K.map (QuotientGroup.mk' B) := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Finite (Subgroup G) := Finite.of_injective (fun H ↦ (H : Set G)) SetLike.coe_injective
  let s : Set (Subgroup G) := {B | B.Normal ∧ B ≤ K ∧ ¬ r ∣ Nat.card B}
  have hs : s.Nonempty := ⟨⊥, inferInstance, bot_le, by
    rw [Subgroup.card_bot]; exact fun h ↦ hr.one_lt.ne' (Nat.dvd_one.1 h)⟩
  obtain ⟨B, ⟨hB1, hB2, hB3⟩, hmax⟩ := (Set.toFinite s).exists_maximalFor (fun B ↦ B) s hs
  haveI := hB1
  have hQn : (K.map (QuotientGroup.mk' B)).Normal := Subgroup.Normal.map ‹K.Normal› _
    (QuotientGroup.mk'_surjective B)
  haveI := hQn
  have hQs : Group.IsSolvable (K.map (QuotientGroup.mk' B)) :=
    Group.isSolvable_of_surjective ((QuotientGroup.mk' B).subgroupMap_surjective K)
  have hcK := card_map_mk hB2
  have hQ1 : K.map (QuotientGroup.mk' B) ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot, one_mul] at hcK
    exact hB3 (hcK ▸ hrK)
  obtain ⟨r', V, hr', hV1, hV2, hV3, hV4, -⟩ := exists_normal_pGroup_le _ hQs hQ1
  have hrr : r' = r := by
    by_contra hne
    haveI : Fact r'.Prime := ⟨hr'⟩
    have hA : V.comap (QuotientGroup.mk' B) ∈ s := by
      refine ⟨inferInstance, ?_, ?_⟩
      · refine (Subgroup.comap_mono hV3).trans ?_
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hB2]
      · rw [card_comap_mk]
        intro h
        rcases hr.dvd_mul.1 h with h | h
        · exact hne (prime_dvd_pGroup hr' hr hV4 h).symm
        · exact hB3 h
    have h1 : B ≤ V.comap (QuotientGroup.mk' B) := by
      intro x hx
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    have h2 := hmax hA h1
    apply hV2
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B y
    exact mem_bot.2 ((QuotientGroup.eq_one_iff x).2 (h2 (mem_comap.2 hy)))
  exact ⟨B, hB1, V, hB2, hV1, hV2, hrr ▸ hV4, hV3⟩

theorem mk_eq_of_le {G : Type} [Group G] {A B : Subgroup G} [B.Normal] (h : B ≤ A) :
    (A.map (QuotientGroup.mk' B)).comap (QuotientGroup.mk' B) = A := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 h]

theorem le_comap_mk {G : Type} [Group G] (B : Subgroup G) [B.Normal] (N : Subgroup (G ⧸ B)) :
    B ≤ N.comap (QuotientGroup.mk' B) := by
  intro x hx
  rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
  exact one_mem _

theorem map_comap_mk {G : Type} [Group G] (B : Subgroup G) [B.Normal] (N : Subgroup (G ⧸ B)) :
    (N.comap (QuotientGroup.mk' B)).map (QuotientGroup.mk' B) = N :=
  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) N

theorem comap_bot_mk {G : Type} [Group G] (B : Subgroup G) [B.Normal] :
    (⊥ : Subgroup (G ⧸ B)).comap (QuotientGroup.mk' B) = B := by
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']

/-- The action of `G` on a chief factor `A/B` of `r`-power order. -/
theorem chief_rep {G : Type} [Group G] [Finite G] {A B : Subgroup G} (h : Item4.IsChiefFactor A B)
    (hA : Group.IsSolvable A) {r m : ℕ} (hr : r.Prime) [Fact r.Prime] (hm : B.relIndex A = r ^ m) :
    ∃ ρ : G →* GL (Fin m) (ZMod r), ∀ g, ρ g = 1 ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := by
  haveI := h.normal_top
  haveI := h.normal_bot
  obtain ⟨V, hVd⟩ : ∃ V, V = A.map (QuotientGroup.mk' B) := ⟨_, rfl⟩
  haveI hVn : V.Normal := hVd ▸ h.normal_top.map _ (QuotientGroup.mk'_surjective B)
  have hVc : Nat.card V = r ^ m := by rw [hVd]; exact (card_map_mk_eq_relIndex h.lt.le).trans hm
  have hcomap : V.comap (QuotientGroup.mk' B) = A := by rw [hVd]; exact mk_eq_of_le h.lt.le
  have hVne : V ≠ ⊥ := by
    intro h1
    rw [h1, comap_bot_mk] at hcomap
    exact h.lt.ne hcomap
  have hmin : V.IsMinimalNormal := by
    refine ⟨hVn, hVne, fun N hNV hN ↦ ?_⟩
    have h1 := h.min (N.comap (QuotientGroup.mk' B)) inferInstance (le_comap_mk B N)
      (hcomap ▸ Subgroup.comap_mono hNV)
    rcases h1 with h1 | h1
    · left
      have := congrArg (Subgroup.map (QuotientGroup.mk' B)) h1
      rw [map_comap_mk] at this
      rw [this, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    · right
      have := congrArg (Subgroup.map (QuotientGroup.mk' B)) h1
      rw [map_comap_mk] at this
      rw [this, hVd]
  haveI hVs : Group.IsSolvable V := by
    rw [hVd]; exact Group.isSolvable_of_surjective ((QuotientGroup.mk' B).subgroupMap_surjective A)
  obtain ⟨p, hp, k, ⟨e⟩⟩ := hmin.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hp
  have hc : Nat.card V = p ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk : k ≠ 0 := by
    rintro rfl
    exact hVne (Subgroup.card_eq_one.1 (by simpa using hc))
  have hpr : p = r := by
    have : p ∣ r ^ m := by rw [← hVc, hc]; exact dvd_pow_self p hk
    exact (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow this)
  subst hpr
  have hkm : k = m := Nat.pow_right_injective hp.two_le (hc.symm.trans hVc)
  subst hkm
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
  refine ⟨ρ.comp (QuotientGroup.mk' B), fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, ← MonoidHom.mem_ker, hρ, hVd]
  exact mem_secCentralizer (A := A) (B := B) (g := g)

/-- An `r`-chief factor of `G` inside `K`. -/
theorem exists_chief {G : Type} [Group G] [Finite G] {r : ℕ} (hr : r.Prime)
    (hrK : r ∣ Nat.card (solvableRadical G)) : ∃ (A B : Subgroup G) (m : ℕ),
      Item4.IsChiefFactor A B ∧ A ≤ solvableRadical G ∧ B.relIndex A = r ^ m ∧ 1 ≤ m := by
  obtain ⟨k1, k2, -⟩ := solvableRadicalSpec G
  haveI := k1
  obtain ⟨B, hB, V, hBK, hVn, hV1, hVp, hVK⟩ := exists_factor' (solvableRadical G) k2 hr hrK
  haveI := hB
  haveI := hVn
  haveI := Fact.mk hr
  obtain ⟨N, hN, hNV⟩ := Subgroup.exists_isMinimalNormal_le hV1
  haveI := hN.normal
  have hNp : IsPGroup r N := hVp.to_le hNV
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hNp
  have hNK : N.comap (QuotientGroup.mk' B) ≤ solvableRadical G := by
    refine (Subgroup.comap_mono (hNV.trans hVK)).trans ?_
    rw [mk_eq_of_le hBK]
  refine ⟨N.comap (QuotientGroup.mk' B), B, m, ⟨inferInstance, hB, ?_, ?_⟩, hNK, ?_, ?_⟩
  · refine lt_of_le_of_ne (le_comap_mk B N) fun h ↦ hN.ne_bot ?_
    have := congrArg (Subgroup.map (QuotientGroup.mk' B)) h
    rw [map_comap_mk] at this
    rw [← this, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · intro M hM hBM hMN
    have h1 : M.map (QuotientGroup.mk' B) ≤ N := by
      rw [Subgroup.map_le_iff_le_comap]; exact hMN
    have h2 : (M.map (QuotientGroup.mk' B)).Normal := hM.map _ (QuotientGroup.mk'_surjective B)
    have h3 := mk_eq_of_le (A := M) (B := B) hBM
    rcases hN.eq_bot_or_eq h2 h1 with h | h
    · left; rw [← h3, h, comap_bot_mk]
    · right; rw [← h3, h]
  · rw [← card_map_mk_eq_relIndex (le_comap_mk B N), map_comap_mk, hm]
  · rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (Subgroup.card_eq_one.1 (by simpa using hm)) hN.ne_bot
    · exact h

theorem iii_9_factor : III_9_factor := by
  intro hO hS hZ hFT hF hCA d hd G _ hG A B hAB hAK m hm
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  haveI := hAB.normal_top
  haveI := hAB.normal_bot
  have h := primes_soc hO hS hZ hFT hF hCA d (.inr hd) G hG
  obtain ⟨a1, -, -, -⟩ := iii_adjacency hO hS d (.inr (.inr hd))
  obtain ⟨⟨u₁, h1, ho1⟩, -⟩ := (iii_primes_exist hZ d.val).2 hd
  obtain ⟨b0, b1, c1⟩ := h u₁ (.inl h1)
  obtain ⟨u5, uS, u2⟩ := a1 u₁ h1
  have hn : Nonadjacent G 2 u₁ := InCl.nonadjacent hG u2
  obtain ⟨-, k2, -⟩ := solvableRadicalSpec G
  have hAs : Group.IsSolvable A :=
    haveI := k2
    Group.isSolvable_of_isSolvable_injective (inclusion_injective hAK)
  haveI := Fact.mk Nat.prime_two
  refine ⟨?_, ?_, ?_, chief_rep hAB hAs Nat.prime_two hm⟩
  · rw [← ho1]
    exact iii_L5 G 2 u₁ Nat.prime_two h1.1 (by omega) (hG.1 ▸ uS) hn A B hAB.normal_top hAB.normal_bot
      hAB.lt.le (fun h ↦ c1 (h.trans (Subgroup.card_dvd_of_le (hAB.lt.le.trans hAK)))) m hm
  · have h2 : 2 ^ m ∣ lieOrder d.val := by
      rw [← hO d, ← hG.1, ← hm]
      exact (B.relIndex_dvd_card A).trans (Subgroup.card_subgroup_dvd_card A)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (lieOrder_pos' _ d.2).ne').1 h2
  · exact fun g hg ↦ iii_centralizer G b0 2 u₁ Nat.prime_two h1.1 b1 c1 hn A B hAB.normal_top
      hAB.normal_bot hAB.lt hAK m hm g hg

/-- For a prime `z` of `|K|` and primes `u₁`, `u₂` of `|T|` without common neighbour, `G/K` is a section
of `GL_m(z)`, `z^m ∣ |K|`. -/
theorem chief_GL {S G : Type} [Group S] [Finite S] [Group G] [Finite G] (hG : Item4.InCl G S)
    (hT : TauCeti.IsAlmostSimple (Rbar G)) {u₁ u₂ z : ℕ} (hu1 : u₁.Prime) (hu2 : u₂.Prime)
    (hz : z.Prime) (h1T : u₁ ∣ Nat.card (Soc G)) (h2T : u₂ ∣ Nat.card (Soc G))
    (h1K : ¬ u₁ ∣ Nat.card (solvableRadical G)) (h2K : ¬ u₂ ∣ Nat.card (solvableRadical G))
    (hno : NoCommonNbr S u₁ u₂) (hzK : z ∣ Nat.card (solvableRadical G)) :
    ∃ m, 1 ≤ m ∧ z ^ m ∣ Nat.card (solvableRadical G) ∧
      Nat.card (Rbar G) ∣ Nat.card (GL (Fin m) (ZMod z)) := by
  obtain ⟨A, B, m, hAB, hAK, hm, hm1⟩ := exists_chief hz hzK
  haveI := Fact.mk hz
  haveI := hAB.normal_top
  haveI := hAB.normal_bot
  obtain ⟨-, k2, -⟩ := solvableRadicalSpec G
  have hAs : Group.IsSolvable A :=
    haveI := k2
    Group.isSolvable_of_isSolvable_injective (inclusion_injective hAK)
  obtain ⟨ρ, hρ⟩ := chief_rep hAB hAs hz hm
  have hker : ρ.ker ≤ solvableRadical G := by
    intro g hg
    have hg' := (hρ g).1 (MonoidHom.mem_ker.1 hg)
    rcases hno z hz (by rintro rfl; exact h1K hzK) (by rintro rfl; exact h2K hzK) with h | h
    · exact iii_centralizer G hT z u₁ hz hu1 h1T h1K (InCl.nonadjacent hG h) A B hAB.normal_top
        hAB.normal_bot hAB.lt hAK m hm g hg'
    · exact iii_centralizer G hT z u₂ hz hu2 h2T h2K (InCl.nonadjacent hG h) A B hAB.normal_top
        hAB.normal_bot hAB.lt hAK m hm g hg'
  refine ⟨m, hm1, ?_, ?_⟩
  · rw [← hm]
    exact (B.relIndex_dvd_card A).trans (Subgroup.card_dvd_of_le hAK)
  · have h1 : (solvableRadical G).index ∣ ρ.ker.index := Subgroup.index_dvd_of_le hker
    rw [Subgroup.index_ker] at h1
    exact h1.trans (Subgroup.card_subgroup_dvd_card _)

end Kourovka.Blueprint
