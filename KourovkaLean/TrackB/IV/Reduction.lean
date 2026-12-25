import KourovkaLean.TrackB.IV.Kegel

/-!
# Part IV, 1.3 and 1.4 (`IV_13`, `IV_14`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup

theorem mem_of_coprime {X : Type*} [Group X] [Finite X] (M : Subgroup X) [M.Normal] {x : X}
    (hx : (orderOf x).Coprime M.index) : x ∈ M := by
  have h2 : orderOf (QuotientGroup.mk' M x) ∣ M.index := orderOf_dvd_natCard _
  have h4 := Nat.dvd_gcd (orderOf_map_dvd (QuotientGroup.mk' M) x) h2
  rw [hx, Nat.dvd_one, orderOf_eq_one_iff] at h4
  exact (QuotientGroup.eq_one_iff x).1 h4

/-- `M/N` as a subgroup of `G/N`. -/
noncomputable def secEquiv {X : Type*} [Group X] (N M : Subgroup X) [N.Normal] :
    (↥M ⧸ N.subgroupOf M) ≃* M.map (QuotientGroup.mk' N) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext x
    rw [mem_subgroupOf, MonoidHom.mem_ker]
    exact ⟨fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff _).2 h),
      fun h ↦ (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h)⟩)).trans
  (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' N).subgroupMap M)
    (MonoidHom.subgroupMap_surjective _ _))

theorem NonabSimple.congr {T T' : Type} [Group T] [Group T'] (e : T ≃* T') (h : NonabSimple T) :
    NonabSimple T' := by
  obtain ⟨h1, h2, a, b, hab⟩ := h
  exact ⟨Finite.of_equiv T e.toEquiv, isSimpleGroup_congr e.symm h2, e a, e b, fun h ↦ hab
    (e.injective (by rw [map_mul, map_mul, h]))⟩

theorem central_eq_one {T : Type*} [Group T] [IsSimpleGroup T] (h : ∃ a b : T, a * b ≠ b * a)
    {w : T} (hw : ∀ a, a * w = w * a) : w = 1 := by
  obtain ⟨a, b, hab⟩ := h
  rcases (inferInstance : (center T).Normal).eq_bot_or_eq_top with h1 | h1
  · exact (mem_bot (x := w)).1 (h1 ▸ mem_center_iff.2 hw)
  · exact absurd (mem_center_iff.1 (h1 ▸ mem_top b : b ∈ center T) a) hab

theorem iv_13 : IV_13 := by
  intro hT hGK S G _ _ hS hev hG m hm hH
  haveI := hS.1
  haveI := InCl.finite hG
  have hc := hG.1
  obtain ⟨h1m, hodd, hmd, hmc, hisoS⟩ := hm
  have hiso : PiIsolated G (piOf m) := (TD.t1_4_isolated S G hG _ hisoS).1
  have h2m : ¬ 2 ∣ m := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd
  obtain ⟨t, ht, htm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have htG : t ∣ Nat.card G := hc ▸ htm.trans hmd
  have hevG : Even (Nat.card G) := hc ▸ hev
  have hadj : ∀ a b, (primeGraph G).Adj a b → (a.1 ∈ piOf m ↔ b.1 ∈ piOf m) := by
    have h1 : ∀ a b, (primeGraph G).Adj a b → a.1 ∈ piOf m → b.1 ∈ piOf m := by
      rintro a b ⟨-, x, hx⟩ ha
      exact hiso x ⟨a.1, ha, a.2.1, hx ▸ dvd_mul_right _ _⟩ _ b.2.1 (hx ▸ dvd_mul_left _ _)
    exact fun a b h ↦ ⟨h1 a b h, h1 b a h.symm⟩
  have hreach : ∀ a b, (primeGraph G).Reachable a b → (a.1 ∈ piOf m ↔ b.1 ∈ piOf m) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  have hpi : ∀ n, IsPiOneNumber G n → n.Coprime m := by
    intro n hn
    refine Nat.coprime_of_dvd fun r hr hd hrs ↦ ?_
    obtain ⟨h3, h4, h5⟩ := hn r hr hd
    exact h2m ((hreach _ _ h5).1 hrs)
  have hnc : ¬ (primeGraph G).Preconnected := fun h ↦
    h2m ((hreach ⟨t, ht, htG⟩ ⟨2, Nat.prime_two, hevG.two_dvd⟩ (h _ _)).1 htm)
  rcases hGK G hevG hnc with ⟨K, hK⟩ | h2F | ⟨N, M, hN, hM, hNM, hsim, hab, h1, h3⟩
  · -- a Frobenius group has normal Sylow subgroups
    exfalso
    have hnil := TD.frobeniusKernel_nilpotent hT hK
    haveI := hnil
    obtain ⟨hKn, hK1, H, hH1, hcomp, hfr⟩ := hK
    obtain ⟨r, hr, hrK⟩ := Nat.exists_prime_and_dvd (fun h ↦ hK1 (Subgroup.card_eq_one.1 h))
    haveI := Fact.mk hr
    obtain ⟨P⟩ : Nonempty (Sylow r K) := inferInstance
    have h14 := (Group.isNilpotent_of_finite_tfae (G := K)).out 1 4
    haveI hPn : (P : Subgroup K).Normal := h14.1 hnil r ‹_› P
    haveI := P.characteristic_of_normal hPn
    have h1 := card_modEq_of_free H K (fun u hu hu1 x hx h ↦ hfr u hu hu1 x hx h)
    have h2 : ¬ r ∣ Nat.card H := fun h ↦ by
      have h3 : (Nat.card K).Coprime (Nat.card H) := by
        have := h1.gcd_eq; rwa [Nat.gcd_one_left] at this
      exact hr.one_lt.not_ge (Nat.le_of_dvd one_pos (h3 ▸ Nat.dvd_gcd hrK h))
    have h3 := TD.no_normal_sylow hS hG hr (V := (P : Subgroup K).map K.subtype) inferInstance
      (P.isPGroup'.map _) (by
        rw [index_map_subtype, hr.dvd_mul, not_or]
        refine ⟨P.not_dvd_index, ?_⟩
        rwa [hcomp.symm.index_eq_card])
    have h4 : (P : Subgroup K) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff] at h3
      simpa using h3
    have h5 := P.card_eq_multiplicity
    rw [h4, Subgroup.card_bot] at h5
    exact ((Nat.one_lt_pow (hr.factorization_pos_of_dvd Nat.card_pos.ne' hrK).ne' hr.one_lt).ne h5)
  · exfalso
    obtain ⟨A, hAn, hAnil, hAc, hlt⟩ := twoFrobenius_bound hT h1m hodd (hc ▸ hmd) (hc ▸ hmc) hiso hevG
      h2F
    exact absurd (hH A hAn hAnil hAc) (by rw [← hc]; omega)
  · haveI := Fact.mk ht
    have hNc := hpi _ h1
    have hMc := hpi _ h3
    have hNnil : Group.IsNilpotent N := by
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t htG
      have hy1 : y ≠ 1 := by rintro rfl; rw [orderOf_one] at hy; exact ht.ne_one hy.symm
      have hys : IsPiElt (piOf m) y := hiso y ⟨t, htm, ht, hy.symm.dvd⟩
      refine TD.nilpotent_of_free hT N hN ht hy fun v hv hcm ↦ ?_
      by_contra hv1
      obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hv1)
      have h4 := TD.piIsolated_commute hiso hy1 hys hcm r hr hrv
      have h5 : r ∣ Nat.card N := hrv.trans (Subgroup.orderOf_mk v hv ▸ orderOf_dvd_natCard _)
      exact hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hNc ▸ Nat.dvd_gcd h5 h4))
    let M' := M.map (QuotientGroup.mk' N)
    haveI hM'n : M'.Normal := hM.map _ (QuotientGroup.mk'_surjective N)
    have hT' : NonabSimple M' := NonabSimple.congr (secEquiv N M) ⟨inferInstance, hsim, hab⟩
    haveI := hT'.2.1
    have hcM : Nat.card M = Nat.card M' * Nat.card N := card_map_mk hNM
    have hmM' : m ∣ Nat.card M' := by
      have h4 : m ∣ Nat.card M' * Nat.card N * M.index := by
        rw [← hcM, M.card_mul_index, hc]; exact hmd
      exact hNc.symm.dvd_of_dvd_mul_right (hMc.symm.dvd_of_dvd_mul_right h4)
    have hidx : M'.index = M.index := index_map_eq _ (QuotientGroup.mk'_surjective N) (by simpa using hNM)
    refine ⟨N, M, hN, hM, hNM, hNnil, hNc, ⟨inferInstance, hsim, hab⟩, ?_, hMc, fun g hg ↦ ?_,
      fun x hx ↦ ?_⟩
    · rw [Nat.card_congr (secEquiv N M).toEquiv]; exact hmM'
    · by_contra hgN
      have hg1 : QuotientGroup.mk' N g ≠ 1 := fun h ↦ hgN ((QuotientGroup.eq_one_iff g).1 h)
      have hcomm : ∀ y ∈ M', Commute y (QuotientGroup.mk' N g) := by
        rintro _ ⟨a, ha, rfl⟩
        refine Eq.symm ?_
        rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
        simpa using (QuotientGroup.eq_one_iff _).2 (hg a ha)
      obtain ⟨s, hs, hsg⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hg1)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t (htm.trans hmM')
      have hy' : orderOf (y : G ⧸ N) = t := by rw [Subgroup.orderOf_coe, hy]
      have hisoQ := piIsolated_quot hiso N
      have h5 := TD.piIsolated_commute hisoQ (fun h ↦ ht.ne_one (by rw [← hy', h, orderOf_one]))
        (hisoQ _ ⟨t, htm, ht, hy'.symm.dvd⟩) (hcomm y y.2) s hs hsg
      set w := QuotientGroup.mk' N g ^ (orderOf (QuotientGroup.mk' N g) / s) with hw
      have hws : orderOf w = s := orderOf_pow_orderOf_div (orderOf_pos _).ne' hsg
      have hwM : w ∈ M' := mem_of_coprime M' (by
        rw [hws, hidx]; exact Nat.Coprime.coprime_dvd_left h5 hMc.symm)
      have h6 := central_eq_one hT'.2.2 (w := ⟨w, hwM⟩) (fun a ↦ Subtype.ext
        ((hcomm a a.2).pow_right _))
      rw [show w = 1 from congrArg Subtype.val h6, orderOf_one] at hws
      exact hs.ne_one hws.symm
    · exact mem_of_coprime M (Nat.coprime_of_dvd fun r hr h4 h5 ↦
        hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hMc ▸ Nat.dvd_gcd h5 (hx r hr h4))))

/-- `G/M` is solvable in the situation of 1.3. -/
theorem KegelC.solvable (hC : Ext_CFSG) (hO : Ext_Out) {G : Type} [Group G] [Finite G] {m : ℕ}
    {N M : Subgroup G} (h : KegelC G m N M) :
    ∃ (_ : M.Normal), Group.IsSolvable (G ⧸ M) := by
  obtain ⟨hN, hM, hNM, -, -, hT, -, -, hcen, -⟩ := h
  refine ⟨hM, ?_⟩
  let M' := M.map (QuotientGroup.mk' N)
  haveI hM'n : M'.Normal := hM.map _ (QuotientGroup.mk'_surjective N)
  have hT' : NonabSimple M' := NonabSimple.congr (secEquiv N M) hT
  obtain ⟨hInn, hsol⟩ := schreier hC hO M' hT'
  haveI := hsol
  let φ : G →* MulAut M' ⧸ Inn M' := (QuotientGroup.mk' (Inn M')).comp
    ((MulAut.conjNormal (H := M')).comp (QuotientGroup.mk' N))
  have hker : φ.ker = M := by
    ext g
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk' (Inn M')) (MulAut.conjNormal (H := M') (QuotientGroup.mk' N g)) = 1 ↔ _
    rw [show ∀ x, (QuotientGroup.mk' (Inn M')) x = 1 ↔ x ∈ Inn M' from fun x ↦
      QuotientGroup.eq_one_iff x]
    constructor
    · rintro ⟨⟨_, u, hu, rfl⟩, hu'⟩
      have h1 : u⁻¹ * g ∈ N := by
        refine hcen _ fun a ha ↦ ?_
        have h2 := congrArg Subtype.val (DFunLike.congr_fun hu' ⟨QuotientGroup.mk' N a, a, ha, rfl⟩)
        rw [MulAut.conjNormal_apply] at h2
        have h3 : QuotientGroup.mk' N (u * a * u⁻¹) = QuotientGroup.mk' N (g * a * g⁻¹) := by
          simpa using h2
        have h4 : u⁻¹ * g * a * (u⁻¹ * g)⁻¹ * a⁻¹ =
            u⁻¹ * ((g * a * g⁻¹) * (u * a * u⁻¹)⁻¹) * u := by group
        rw [h4]
        have h5 := hN.conj_mem _ ((QuotientGroup.eq_one_iff (N := N)
          ((g * a * g⁻¹) * (u * a * u⁻¹)⁻¹)).1 (by
            change QuotientGroup.mk' N _ = 1
            rw [map_mul, map_inv, h3, mul_inv_cancel])) u⁻¹
        simpa using h5
      have : g = u * (u⁻¹ * g) := by group
      rw [this]; exact M.mul_mem hu (hNM h1)
    · intro hg
      refine ⟨⟨QuotientGroup.mk' N g, g, hg, rfl⟩, ?_⟩
      ext x
      rw [MulAut.conjNormal_apply]; rfl
  have h1 := QuotientGroup.kerLift_injective φ
  haveI : Group.IsSolvable (G ⧸ φ.ker) := Group.isSolvable_of_isSolvable_injective h1
  exact Group.isSolvable_of_isSolvable_injective (f := (QuotientGroup.quotientMulEquivOfEq
    hker.symm).toMonoidHom) (QuotientGroup.quotientMulEquivOfEq hker.symm).injective

theorem iv_14 : IV_14 := by
  intro S G _ _ _ hG m N M hK
  haveI := InCl.finite hG
  refine ⟨fun hC hO hM1 ↦ ?_, ?_⟩
  · obtain ⟨hM, hsol⟩ := KegelC.solvable hC hO hK
    haveI : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 hM1
    obtain ⟨P, hP, hr⟩ := exists_prime_index hsol
    have h1 : (P.comap (QuotientGroup.mk' M)).index = P.index :=
      index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
    refine ⟨P.index, hr, P.index_dvd_card.trans (dvd_of_eq rfl), ?_⟩
    have h2 := (TD.t1_4_index S G hG (P.comap (QuotientGroup.mk' M)) inferInstance).2
    rwa [h1] at h2
  · obtain ⟨-, -, -, -, -, -, -, -, -, hpi⟩ := hK
    have h1 : Nat.card {y : S // IsPiElt (piOf m) y} ≤ Nat.card {x : G // IsPiElt (piOf m) x} :=
      iv_11 S G hG {k : ℕ | ∀ r : ℕ, r.Prime → r ∣ k → r ∈ piOf m} (fun a ha b hb r hr hrb ↦ ha r hr (hrb.trans hb))
    have h2 : Nat.card {x : G // IsPiElt (piOf m) x} ≤ Nat.card M :=
      Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, hpi _ x.2⟩ : M)) fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : M → G) h)
    calc _ ≤ M.index * Nat.card M := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = _ := by rw [mul_comm, M.card_mul_index, hG.1]

end Kourovka.Blueprint.TB4
