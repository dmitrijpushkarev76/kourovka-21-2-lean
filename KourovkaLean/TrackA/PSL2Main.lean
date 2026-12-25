import KourovkaLean.TrackA.PSL2Perfect
import KourovkaLean.TrackA.PSL2Radical
import KourovkaLean.TrackA.LinkA1
import KourovkaLean.Blueprint.Basic
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Vol. II, Part I, section I.2: Lemma I.6, Schreier's conjecture, Theorem R1
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- A nonabelian finite simple group has even order (Feit–Thompson). -/
theorem two_dvd_card_of_not_solvable (hFT : Ext_FeitThompson) (X : Type) [Group X] [Finite X]
    (h : ¬ Group.IsSolvable X) : 2 ∣ Nat.card X := by
  by_contra hd
  exact h (hFT X (Nat.not_even_iff_odd.1 fun he ↦ hd he.two_dvd))

/-- A nontrivial normal subgroup of a group with trivial solvable radical is not solvable. -/
theorem not_solvable_of_radical {G : Type} [Group G] [Finite G] (h : solvableRadical G = ⊥)
    {N : Subgroup G} (hN : N.Normal) (hne : N ≠ ⊥) : ¬ Group.IsSolvable N := fun hs ↦
  hne (le_bot_iff.1 (h ▸ (solvableRadicalSpec G).2.2 N hN hs))

theorem lemma_I6 : Lemma_I6 := by
  classical
  intro hD hZ hTh hFT F _ _ h G _ hG
  obtain ⟨p, hchar⟩ := CharP.exists F
  haveI := hchar
  haveI hpf : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hNS := nonabSimple_PSL2 F h
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨ho, ⟨hn1, hn2, hc1, hc2, hc3⟩, hpi, hnc, hSyl⟩ := lemma_I3 hD F p h G hG
  have hK := lemma_I4 hD hZ F h G hG
  haveI : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hG.1]
    haveI := hNS.2.1.toNontrivial
    exact Finite.one_lt_card
  -- a prime in a component without `2`
  obtain ⟨u, hu, huG, hu2⟩ : ∃ u : ℕ, u.Prime ∧ u ∣ Nat.card G ∧
      ∀ s : ℕ, s.Prime → SameComp F p s 2 → ¬ SameComp F p u s := by
    have a1 := hpf.out.coprime_iff_not_dvd.1 hc1
    have a2 := hpf.out.coprime_iff_not_dvd.1 hc2
    have a3 : ∀ s : ℕ, s.Prime → s ∣ nMinus F → ¬ s ∣ nPlus F := fun s hs x y ↦
      hs.one_lt.ne' (Nat.dvd_one.1 (hc3 ▸ Nat.dvd_gcd x y))
    by_cases h2 : 2 ∣ nMinus F
    · obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd hn2.ne'
      refine ⟨u, hu, (hpi u hu).2 (.inr (.inr hud)), ?_⟩
      have a4 := a3 2 Nat.prime_two h2
      have a5 : ¬ u ∣ nMinus F := fun x ↦ a3 u hu x hud
      have a6 : u ≠ p := by rintro rfl; exact a2 hud
      have a7 : (2 : ℕ) ≠ p := by rintro rfl; exact a1 h2
      rintro s hs (⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩) (⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩) <;>
        first | exact a7 b2 | exact a4 b2 | exact a5 c1 | exact a6 c1 | exact a3 s hs b1 c2
    · obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd hn1.ne'
      refine ⟨u, hu, (hpi u hu).2 (.inr (.inl hud)), ?_⟩
      have a5 : ¬ u ∣ nPlus F := a3 u hu hud
      have a6 : u ≠ p := by rintro rfl; exact a1 hud
      rintro s hs (⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩) (⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩) <;>
        first | exact h2 b2 | exact a5 c1 | exact a6 c1 | exact a3 s hs c2 b1 | exact a1 (b1 ▸ c2)
  haveI : Fact u.Prime := ⟨hu⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u huG
  -- a nontrivial normal subgroup all of whose primes lie in the component of `2` is impossible
  have key : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ →
      (∀ s : ℕ, s.Prime → s ∣ Nat.card N → SameComp F p s 2) → False := by
    intro N hN hne hs
    haveI := hN
    have hfree : ∀ v ∈ N, x * v = v * x → v = 1 := by
      intro v hv hxv
      by_contra hv1
      obtain ⟨s, hsp, hsd⟩ := Nat.exists_prime_and_dvd (fun e ↦ hv1 (orderOf_eq_one_iff.1 e))
      exact hnc x v u s hu hsp (hx ▸ dvd_rfl) hsd
        (hu2 s hsp (hs s hsp (hsd.trans (Subgroup.orderOf_dvd_natCard N hv)))) hxv
    let φ : MulAut N := MulAut.conjNormal x
    have hfix : ∀ v : N, φ v = v → v = 1 := by
      intro v hv
      have h1 : x * v * x⁻¹ = v := congrArg (Subtype.val : N → G) hv
      exact Subtype.ext (hfree v v.2 (mul_inv_eq_iff_eq_mul.1 h1))
    have hφu : φ ^ u = 1 := by
      rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    have hφ1 : φ ≠ 1 := by
      intro e
      obtain ⟨v, hv, hv1⟩ := (N.ne_bot_iff_exists_ne_one).1 hne |>.elim fun a ha ↦
        (⟨a.1, a.2, fun e ↦ ha (Subtype.ext e)⟩ : ∃ v : G, v ∈ N ∧ v ≠ 1)
      exact hv1 (congrArg Subtype.val (hfix ⟨v, hv⟩ (by rw [e]; rfl)))
    have hnil := hTh N φ (by rw [orderOf_eq_prime hφu hφ1]; exact hu) hfix
    haveI := hnil
    exact not_solvable_of_radical hK hN hne inferInstance
  have h2p : Nat.Prime 2 := Nat.prime_two
  -- elements of prime order commuting with an involution
  have hcomm : ∀ (s : ℕ) (a b : G), s.Prime → orderOf a = s → orderOf b = 2 → a * b = b * a →
      SameComp F p s 2 := by
    intro s a b hs ha hb hab
    by_contra hc
    exact hnc a b s 2 hs h2p (ha ▸ dvd_rfl) (hb ▸ dvd_rfl) hc hab
  obtain ⟨T, hT, -⟩ := Subgroup.exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
  haveI hTn := hT.normal
  have hTns := not_solvable_of_radical hK hTn hT.ne_bot
  have hTna : ∃ a b : T, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    exact hTns (Group.isSolvable_of_comm hc)
  haveI : Fact (Nat.Prime 2) := ⟨h2p⟩
  have hC : centralizer (T : Set G) = ⊥ := by
    by_contra hC
    have hCn : (centralizer (T : Set G)).Normal := inferInstance
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (T : Set G)) 2
      (two_dvd_card_of_not_solvable hFT _ (not_solvable_of_radical hK hCn hC))
    refine key T hTn hT.ne_bot fun s hs hsd ↦ ?_
    haveI : Fact s.Prime := ⟨hs⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' s hsd
    exact hcomm s a b hs (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe])
      (mem_centralizer_iff.1 b.2 a a.2)
  refine ⟨T, hTn, ?_, hTna, hC⟩
  obtain ⟨A, -, hA, n, ⟨e⟩⟩ := hT.exists_mulEquiv_pi
  have hAns : ¬ Group.IsSolvable A := fun hs ↦ hTns (by
    haveI := hs
    haveI : Group.IsSolvable (Fin n → A) := inferInstance
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd (Subgroup.card_eq_one.1 (by
        rw [Nat.card_congr e.toEquiv]; simp)) hT.ne_bot
    · exact isSimpleGroup_congr (e.trans (MulEquiv.funUnique (Fin 1) A)) hA
  · exfalso
    have hA2 := two_dvd_card_of_not_solvable hFT A hAns
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 hA2
    refine key T hTn hT.ne_bot fun s hs hsd ↦ ?_
    haveI : Fact s.Prime := ⟨hs⟩
    have hsA : s ∣ Nat.card A := by
      rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin] at hsd
      exact hs.dvd_of_dvd_pow hsd
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' s hsA
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by intro e; simpa [i, j] using congrArg Fin.val e
    have ho1 : ∀ (l : Fin n) (c : A), orderOf ((e.symm (Pi.mulSingle l c) : T) : G) = orderOf c := by
      intro l c
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
      exact orderOf_injective (MonoidHom.mulSingle (fun _ : Fin n ↦ A) l)
        (Pi.mulSingle_injective (M := fun _ : Fin n ↦ A) l) c
    refine hcomm s _ _ hs ((ho1 i a).trans ha) ((ho1 j b).trans hb) ?_
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul,
      (Pi.mulSingle_commute (f := fun _ : Fin n ↦ A) hij a b).eq]

instance Inn_normal (T : Type) [Group T] : (Inn T).Normal := by
  constructor
  rintro _ ⟨t, rfl⟩ g
  exact ⟨g t, by ext y; simp [MulAut.conj_apply]⟩

/-- `|Out|` is an isomorphism invariant. -/
theorem index_Inn_congr {T T' : Type} [Group T] [Group T'] (e : T ≃* T') :
    (Inn T).index = (Inn T').index := by
  have h : Inn T' = (Inn T).map (MulAut.congr e).toMonoidHom := by
    ext φ
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨MulAut.conj (e.symm t), ⟨_, rfl⟩, ?_⟩
      ext y; simp [MulAut.conj_apply]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨e t, by ext y; simp [MulAut.conj_apply]⟩
  rw [h]
  exact (index_map_equiv (Inn T) (MulAut.congr e)).symm

/-- `Out` is an isomorphism invariant. -/
theorem solvable_Out_congr {T T' : Type} [Group T] [Group T'] (e : T ≃* T')
    (h : Group.IsSolvable (MulAut T' ⧸ Inn T')) : Group.IsSolvable (MulAut T ⧸ Inn T) := by
  have h1 : (Inn T).map (MulAut.congr e).toMonoidHom = Inn T' := by
    ext φ
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨e t, by ext y; simp [MulAut.conj_apply]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨MulAut.conj (e.symm t), ⟨_, rfl⟩, ?_⟩
      ext y; simp [MulAut.conj_apply]
  haveI := h
  exact Group.isSolvable_of_isSolvable_injective
    (f := (QuotientGroup.congr (Inn T) (Inn T') (MulAut.congr e) h1).toMonoidHom)
    (QuotientGroup.congr (Inn T) (Inn T') (MulAut.congr e) h1).injective

theorem solvable_of_card_dvd_twelve {X : Type} [Group X] [Finite X] (h : Nat.card X ∣ 12) :
    Group.IsSolvable X :=
  isSolvable_of_card_dvd_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three (a := 2) (b := 1)
    (by norm_num; exact h)

theorem schreier : Schreier := by
  intro hC hO T _ ⟨hfin, hsim, a, b, hab⟩
  refine ⟨inferInstance, ?_⟩
  haveI := hfin
  have small : ∀ (X : Type) [Group X] [Finite X], (Inn X).index ∣ 12 →
      Group.IsSolvable (MulAut X ⧸ Inn X) := fun X _ _ h ↦ solvable_of_card_dvd_twelve h
  rcases hC T with ⟨hcyc, -⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · exact absurd (hcyc.commGroup.mul_comm a b) hab
  · apply small
    rw [index_Inn_congr e, hO.2 n hn]
    split_ifs <;> norm_num
  · refine solvable_Out_congr e ?_
    haveI : Finite d.Group := Finite.of_equiv T e.toEquiv
    obtain ⟨D, E, hD, hE, h1, h2, h3, -, ⟨φ, -, h4⟩, -, h5⟩ := hO.1 d
    set I := Inn d.Group
    -- `D/I`, `E/D` and `Aut/E` are solvable
    have hEs : Group.IsSolvable (MulAut d.Group ⧸ E) := solvable_of_card_dvd_twelve (by
      change E.index ∣ 12
      rw [h5]; cases d.val <;> simp only [graphNumber] <;> (try split_ifs) <;> norm_num)
    obtain ⟨⟨k, hk⟩⟩ := hEs
    have a1 : Subgroup.derivedSeries (MulAut d.Group) k ≤ E := by
      have := _root_.map_derivedSeries_eq (f := QuotientGroup.mk' E) (QuotientGroup.mk'_surjective E) k
      rw [hk, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
      exact this
    have a2 : ⁅E, E⁆ ≤ D := by
      rw [commutator_le]
      haveI := hD
      have hz : ∀ g ∈ E, ∃ m : ℤ, (g : MulAut d.Group ⧸ D) = (φ : MulAut d.Group ⧸ D) ^ m := by
        intro g hg
        rw [h4, mem_sup_of_normal_left] at hg
        obtain ⟨y, hy, z, ⟨m, rfl⟩, rfl⟩ := hg
        exact ⟨m, by simp [(QuotientGroup.eq_one_iff y).2 hy]⟩
      intro g1 hg1 g2 hg2
      obtain ⟨m1, e1⟩ := hz g1 hg1
      obtain ⟨m2, e2⟩ := hz g2 hg2
      rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1, e2]
      group
    refine ⟨⟨k + 2, ?_⟩⟩
    have b1 := _root_.map_derivedSeries_eq (f := QuotientGroup.mk' I) (QuotientGroup.mk'_surjective I) (k + 2)
    rw [← b1, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    refine le_trans ?_ h3
    rw [_root_.derivedSeries_succ]
    have b2 : Subgroup.derivedSeries (MulAut d.Group) (k + 1) ≤ D := by
      rw [_root_.derivedSeries_succ]; exact (commutator_mono a1 a1).trans a2
    exact commutator_mono b2 b2
  · apply small
    rw [hs.2.1]; cases s <;> simp [sporadicOut]

theorem theorem_R1 : Theorem_R1 := by
  intro hC hO hD hZ hTh hFT F _ _ h G _ hG
  have hNS := nonabSimple_PSL2 F h
  haveI := hNS.1
  haveI := InCl.finite hG
  have hperf := lemma_I5 hD F h G hG
  obtain ⟨T, hTn, hTs, hTna, hTC⟩ := lemma_I6 hD hZ hTh hFT F h G hG
  haveI := hTn
  obtain ⟨hInn, hsol⟩ := schreier hC hO T ⟨inferInstance, hTs, hTna⟩
  let ψ : G →* MulAut T ⧸ Inn T := (QuotientGroup.mk' (Inn T)).comp MulAut.conjNormal
  have h1 : ψ.range = ⊥ := by
    haveI : Group.IsPerfect G := ⟨hperf⟩
    obtain ⟨⟨k, hk⟩⟩ := hsol
    have := _root_.map_derivedSeries_le_derivedSeries ψ k
    rw [Group.IsPerfect.derivedSeries_eq_top, hk, ← MonoidHom.range_eq_map] at this
    exact le_bot_iff.1 this
  have h2 : T = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have h3 : ψ g = 1 := by
      have : ψ g ∈ ψ.range := ⟨g, rfl⟩
      rwa [h1, mem_bot] at this
    obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff _).1 h3
    have h4 : (t : G)⁻¹ * g ∈ centralizer (T : Set G) := by
      rw [mem_centralizer_iff]
      intro v hv
      have h5 : (t : G) * v * (t : G)⁻¹ = g * v * g⁻¹ :=
        congrArg (fun α : MulAut T ↦ ((α ⟨v, hv⟩ : T) : G)) ht
      have h6 : g * v = t * v * (t : G)⁻¹ * g := by rw [h5]; group
      rw [mul_assoc, h6]; group
    rw [hTC, mem_bot, inv_mul_eq_one] at h4
    exact h4 ▸ t.2
  haveI : IsSimpleGroup (⊤ : Subgroup G) := h2 ▸ hTs
  exact isSimpleGroup_congr Subgroup.topEquiv.symm inferInstance

theorem fam_R1 (hC : Ext_CFSG) (hO : Ext_Out) (hD : Ext_Dickson) (hZ : Ext_Zsigmondy)
    (hTh : Ext_Thompson) (hFT : Ext_FeitThompson) : Fam .R1 := by
  intro d hd G _ hG
  obtain ⟨n, q, hn, hdv⟩ : ∃ n q, n = 1 ∧ d.val = .A n q := by
    cases h : d.val <;> rw [h] at hd <;> simp only [part] at hd <;> (try split_ifs at hd) <;>
      simp_all
  subst hn
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := link_A1 d q hdv
  have h4 : 4 ≤ Nat.card F := by
    have := d.2.1
    rw [hdv] at this
    rw [hF]; exact this.2 rfl
  exact theorem_R1 hC hO hD hZ hTh hFT F h4 G (InCl.congr_right e hG)

end Kourovka.Blueprint
