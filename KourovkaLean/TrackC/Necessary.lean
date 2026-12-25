import KourovkaLean.TrackC.Alternating
import KourovkaLean.TrackC.Index
import KourovkaLean.Item1.Lemma1
import KourovkaLean.Lib.Normal

/-!
# Vol. II, Part VII, Lemma VII.1: necessary conditions
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

theorem card_gap (hO : Ext_Orders) {d : ValidLieTypeIndex} {E : EvenFamily} {n f : ℕ}
    (hS : GapS d E n f) : Nat.card d.Group = E.order n f := by
  obtain ⟨⟨q, hq, hf, hd⟩, hR⟩ := hS
  obtain ⟨h3, -⟩ := range_bounds hR
  subst hf
  rw [hO d]
  cases E
  · have hd' : d.val = .B n q := hd
    rw [hd']; exact (gap_order n q hq).1
  · have hd' : d.val = .D n q := hd
    rw [hd']; exact (gap_order n q hq).2 (by omega)

/-- A `u`-group acting freely on the nonidentity elements of `V`: `|U|` divides `|V| - 1`. -/
theorem card_dvd_of_free {U V : Type} [Group U] [Finite U] [Group V] [Finite V] (φ : U →* MulAut V)
    (h : ∀ g : U, g ≠ 1 → ∀ v : V, φ g v = v → v = 1) : Nat.card U ∣ Nat.card V - 1 := by
  classical
  let X := {v : V // v ≠ 1}
  letI : MulAction U X :=
    { smul := fun g v ↦ ⟨φ g v.1, fun h1 ↦ v.2 ((map_eq_one_iff _ (φ g).injective).1 h1)⟩
      one_smul := fun v ↦ Subtype.ext (by change φ 1 v.1 = v.1; rw [map_one]; rfl)
      mul_smul := fun a b v ↦ Subtype.ext (by
        change φ (a * b) v.1 = φ a (φ b v.1); rw [map_mul]; rfl) }
  have hstab : ∀ v : X, MulAction.stabilizer U v = ⊥ := by
    intro v
    rw [eq_bot_iff]
    intro g hg
    rw [mem_bot]
    by_contra hg1
    exact v.2 (h g hg1 v.1 (congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)))
  have hX : Nat.card X = Nat.card V - 1 := by
    have := Nat.card_congr (Equiv.optionSubtypeNe (1 : V))
    rw [Finite.card_option] at this
    change Nat.card {v : V // v ≠ 1} = _
    omega
  haveI : Fintype (Quotient (MulAction.orbitRel U X)) := Fintype.ofFinite _
  rw [← hX, Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer U X), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ ↦ ?_
  rw [hstab, ← Subgroup.index, Subgroup.index_bot]

/-- (sec): if `ρ` has kernel in the solvable radical, `T` is a section of its image. -/
theorem isSectionGL2_of {G T : Type} [Group G] [Group T] {K : Subgroup G} {e : ℕ}
    (ρ : G →* GL (Fin e) (ZMod 2)) (hρ : ρ.ker ≤ K) (H : Subgroup G) (ψ : H →* T)
    (hψ : Function.Surjective ψ) (hker : ψ.ker = K.subgroupOf H) :
    ∃ (H' : Subgroup (GL (Fin e) (ZMod 2))) (φ : H' →* T), Function.Surjective φ := by
  let g := ρ.subgroupMap H
  have hg : Function.Surjective g := ρ.subgroupMap_surjective H
  have hle : g.ker ≤ ψ.ker := by
    intro x hx
    rw [hker, mem_subgroupOf]
    exact hρ (congrArg Subtype.val (MonoidHom.mem_ker.1 hx))
  refine ⟨H.map ρ, g.liftOfSurjective hg ⟨ψ, hle⟩, fun t ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hψ t
  exact ⟨g x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, hle⟩ x⟩

/-- An `r`-factor `A/B` of `G` inside a normal solvable subgroup `K` of order divisible by `r`. -/
theorem exists_factor {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) {r : ℕ} (hr : r.Prime) (hrK : r ∣ Nat.card K) :
    ∃ (B : Subgroup G) (_ : B.Normal) (V : Subgroup (G ⧸ B)), B ≤ K ∧ V.Normal ∧ V ≠ ⊥ ∧
      IsPGroup r V ∧ Nat.card V * Nat.card B ∣ Nat.card K := by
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
  have hdvd : Nat.card V * Nat.card B ∣ Nat.card K := by
    rw [hcK]; exact Nat.mul_dvd_mul_right (Subgroup.card_dvd_of_le hV3) _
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
  exact ⟨B, hB1, V, hB2, hV1, hV2, hrr ▸ hV4, hdvd⟩

theorem lemma_VII1 : Lemma_VII1 := by
  intro hO hadj hii hi d E n f hS G T _ _ hGG
  haveI : Finite d.Group := d.finite
  obtain ⟨hG, hev, hT, hsoc⟩ := hGG
  haveI := InCl.finite hG
  haveI := hT.1
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds hS.2
  have hcS : Nat.card G = E.order n f := hG.1.trans (card_gap hO hS)
  have hS0 : E.order n f ≠ 0 := order_ne_zero (by omega) hf
  obtain ⟨hKn, ⟨φ, hφ, hφI⟩, H, ψ, -, -, hψ, hker⟩ := socle_almostSimple G T hT hsoc
  obtain ⟨-, hKs, -⟩ := solvableRadicalSpec G
  have hu : ∀ u : ℕ, u.Prime → orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n →
      7 ≤ u ∧ u ∣ Nat.card T ∧ ¬ u ∣ Nat.card (solvableRadical G) := by
    intro u hup ho
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hup.one_lt) (primitive_prime_dvd hup (by omega) ho)
    obtain ⟨h2, h4⟩ := hii d E n f hS G hG u hup (.inl ho)
    exact ⟨by omega, h4 T hsoc, h2⟩
  have hcG : Nat.card (G ⧸ solvableRadical G) * Nat.card (solvableRadical G) = E.order n f := by
    rw [← hcS]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  have hTdvd : Nat.card T ∣ Nat.card (G ⧸ solvableRadical G) := by
    obtain ⟨_, ⟨e⟩⟩ := hsoc
    rw [← Nat.card_congr e.toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have hQdvd : Nat.card (G ⧸ solvableRadical G) ∣ Nat.card T * (Inn T).index := by
    have h1 : Nat.card (Inn T) ∣ Nat.card T := by
      have := Subgroup.card_range_dvd (MulAut.conj : T →* MulAut T)
      exact this
    refine (Subgroup.card_dvd_of_injective φ hφ).trans ?_
    rw [← (Inn T).card_mul_index]
    exact Nat.mul_dvd_mul_right h1 _
  have ho0 : (Inn T).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have ht0 : Nat.card T ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e, he1, hme, he2, ρ, hρ⟩ := hi d E n f hS G hG hev
  have hTe : 2 ^ e * Nat.card T ∣ E.order n f := by
    rw [← hcG, mul_comm]; exact Nat.mul_dvd_mul hTdvd he2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2 : ∀ {a b : ℕ}, a ∣ b → b ≠ 0 → padicValNat 2 a ≤ padicValNat 2 b := by
    intro a b hab hb
    rw [padic_eq Nat.prime_two, padic_eq Nat.prime_two]
    exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hb hab) hb).2 hab 2
  have heT : e + padicValNat 2 (Nat.card T) ≤ padicValNat 2 (E.order n f) := by
    have h1 := hv2 hTe hS0
    rwa [padic_eq Nat.prime_two, Nat.factorization_mul (by positivity) ht0,
      Nat.Prime.factorization_pow Nat.prime_two, add_apply, Finsupp.single_eq_same,
      ← padic_eq Nat.prime_two] at h1
  refine ⟨hu, ⟨fun u h1 h2 ↦ (hu u h1 h2).2.1, hTdvd.trans (Dvd.intro _ hcG), ?_, ?_, ?_⟩, ?_⟩
  · -- (b)
    have := Nat.le_of_dvd he1 hme
    omega
  · -- (c)
    refine Dvd.dvd.trans ?_ hQdvd
    have h1 : (E.P n f).Coprime (Nat.card (solvableRadical G)) := by
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp h2 h4 ↦ ?_)
      exact (hu p hp (prime_dvd_P hp h4)).2.2 h2
    exact h1.dvd_of_dvd_mul_right (hcG ▸ P_dvd_order hS0)
  · -- (K-)
    rintro ⟨r, hr, hr2, hrC, hlt, hk⟩
    haveI : Fact r.Prime := ⟨hr⟩
    simp only [padic_eq hr] at hlt hk
    have hrK : r ∣ Nat.card (solvableRadical G) := by
      by_contra hc
      have h1 : (E.order n f).factorization r ≤ (Nat.card T * (Inn T).index).factorization r := by
        rw [← hcG, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hc, add_zero]
        exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_ne_zero ht0 ho0)).2 hQdvd r
      rw [Nat.factorization_mul ht0 ho0, add_apply] at h1
      omega
    obtain ⟨B, hB, V, hBK, hVn, hV1, hVr, hVc⟩ := exists_factor (solvableRadical G) hKs hr hrK
    obtain ⟨k, hkV⟩ := IsPGroup.iff_card.1 hVr
    have hk1 : 1 ≤ k := by
      by_contra hc
      obtain rfl : k = 0 := by omega
      exact hV1 (Subgroup.card_eq_one.1 (by rw [hkV, pow_zero]))
    have hk2 : k ≤ (E.order n f).factorization r - (Nat.card T).factorization r := by
      have h1 : r ^ k * Nat.card T ∣ E.order n f := by
        rw [← hcG, mul_comm]
        exact Nat.mul_dvd_mul hTdvd (hkV ▸ (Dvd.intro _ rfl).trans hVc)
      have h2 := (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ hr.ne_zero) ht0) hS0).2 h1 r
      rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) ht0, add_apply, hr.factorization_pow,
        Finsupp.single_eq_same] at h2
      omega
    refine hk k hk1 hk2 ?_
    have hrk : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
    refine ((Nat.modEq_iff_dvd' hrk).2 ?_).symm
    -- the full `u`-part of `|S|` divides `r^k - 1`
    have key : ∀ u : ℕ, u.Prime → u ∣ E.P n f →
        u ^ (E.order n f).factorization u ∣ r ^ k - 1 := by
      intro u hup huP
      haveI : Fact u.Prime := ⟨hup⟩
      have huo := prime_dvd_P hup huP
      obtain ⟨hu7, -, huK⟩ := hu u hup huo
      have hur : u ≠ r := by rintro rfl; exact huK hrK
      have hnS : Nonadjacent d.Group u r := by
        by_contra hc
        exact hrC (hadj d E n f hS u r hup hr hur.symm huo hc)
      have hnQ : Nonadjacent (G ⧸ B) u r := (nonadjacent_inCl hG hnS).quotient B
      obtain ⟨U⟩ : Nonempty (Sylow u G) := inferInstance
      have hUc : Nat.card U = u ^ (E.order n f).factorization u := by
        rw [Sylow.card_eq_multiplicity, hcS]
      rw [← hUc, ← hkV]
      refine card_dvd_of_free ((MulAut.conjNormal (H := V)).comp
        ((QuotientGroup.mk' B).comp (U : Subgroup G).subtype)) fun g hg v hv ↦ ?_
      by_contra hv1
      have h1 : (g : G ⧸ B) * v * (g : G ⧸ B)⁻¹ = v := congrArg Subtype.val hv
      obtain ⟨i, hi⟩ := U.isPGroup' g
      obtain ⟨j, hj⟩ := hVr v
      have hgi : (g : G) ^ u ^ i = 1 := by
        have := congrArg (Subtype.val : U → G) hi
        simpa using this
      have h2 : ((g : G) : G ⧸ B) = 1 := by
        refine hnQ.eq_one_of_commute hup hr hur (i := i) (j := j) (y := (v : G ⧸ B)) ?_ ?_ ?_ ?_
        · rw [← QuotientGroup.mk_pow, hgi, QuotientGroup.mk_one]
        · have := congrArg (Subtype.val : V → G ⧸ B) hj
          simpa using this
        · exact fun h ↦ hv1 (Subtype.ext h)
        · exact mul_inv_eq_iff_eq_mul.1 h1
      have h4 : (g : G) ∈ B := (QuotientGroup.eq_one_iff _).1 h2
      have h5 : orderOf (g : G) ∣ Nat.card (solvableRadical G) :=
        Subgroup.orderOf_dvd_natCard _ (hBK h4)
      obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hup).1 (orderOf_dvd_of_pow_eq_one hgi)
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [pow_zero, orderOf_eq_one_iff] at ha
        exact hg (Subtype.ext ha)
      exact huK ((dvd_pow_self u ha0).trans (ha ▸ h5))
    have hrk1 : r ^ k - 1 ≠ 0 := by
      have : r ^ 1 ≤ r ^ k := Nat.pow_le_pow_right hr.pos hk1
      rw [pow_one] at this
      have := hr.two_le
      omega
    rw [← Nat.factorization_prime_le_iff_dvd (P_pos _ _ _).ne' hrk1]
    intro u hup
    by_cases huP : u ∣ E.P n f
    · refine ((Nat.factorization_le_iff_dvd (P_pos _ _ _).ne' hS0).2 (P_dvd_order hS0) u).trans ?_
      exact (hup.pow_dvd_iff_le_factorization hrk1).1 (key u hup huP)
    · rw [Nat.factorization_eq_zero_of_not_dvd huP]; exact Nat.zero_le _
  · -- (sec)
    have h1 := padic_two_order (E := E) (n := n) (f := f) (by omega) hf
    exact ⟨e, by omega, isSectionGL2_of ρ hρ H ψ hψ hker⟩

end Kourovka.Blueprint
