import KourovkaLean.Blueprint.T1
import KourovkaLean.Blueprint.TextB
import KourovkaLean.TrackB.General

/-!
# Part T1: Lemma 4 (`T1_4_isolated`, `T1_4_index`), and the normal simple subgroup from the
Gruenberg-Kegel theorem (`T1_simpleNormal`)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem isPiElt_dvd {X Y : Type} [Group X] [Group Y] {s : Set ℕ} {x : X} {y : Y}
    (h : IsPiElt s y) (hd : orderOf x ∣ orderOf y) : IsPiElt s x := fun r hr h1 ↦ h r hr (h1.trans hd)

/-- In a group with `s` isolated, only `s`-elements commute with a nontrivial `s`-element. -/
theorem piIsolated_commute {G : Type} [Group G] [Finite G] {s : Set ℕ} (h : PiIsolated G s) {y z : G}
    (hy : y ≠ 1) (hys : IsPiElt s y) (hc : Commute y z) : IsPiElt s z := by
  intro r hr hrz
  by_contra hrs
  obtain ⟨t, ht, hty⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hy)
  have hts := hys t ht hty
  have htr : t ≠ r := by rintro rfl; exact hrs hts
  have h1 : orderOf (y ^ (orderOf y / t) * z ^ (orderOf z / r)) = t * r := by
    have h2 := orderOf_pow_orderOf_div (orderOf_pos y).ne' hty
    have h3 := orderOf_pow_orderOf_div (orderOf_pos z).ne' hrz
    rw [(hc.pow_pow _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h2, h3]
    rw [h2, h3]; exact (Nat.coprime_primes ht hr).2 htr
  exact hrs (h _ ⟨t, hts, ht, h1 ▸ dvd_mul_right _ _⟩ r hr (h1 ▸ dvd_mul_left _ _))

theorem t1_4_isolated : T1_4_isolated := by
  intro S G _ _ _ hG s hS
  haveI := InCl.finite hG
  obtain ⟨-, f, hf⟩ := hG
  have hiso : PiIsolated G s := by
    rintro x ⟨t, hts, ht, htx⟩
    exact isPiElt_dvd (hS (f x) ⟨t, hts, ht, htx.trans (hf x)⟩) (hf x)
  have f1 : f 1 = 1 := by
    have h := hf (f.symm 1)
    rw [Equiv.apply_symm_apply, orderOf_one, Nat.dvd_one, orderOf_eq_one_iff] at h
    rw [← h, Equiv.apply_symm_apply]
  refine ⟨hiso, Nat.card_congr (f.subtypeEquiv fun x ↦ ?_), fun y hy hys z hz ↦ ?_⟩
  · have h1 : x ≠ 1 ↔ f x ≠ 1 := by rw [← f1, f.injective.ne_iff]
    rw [← h1]
    refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, fun h ↦ isPiElt_dvd h (hf x)⟩
    obtain ⟨t, ht, htx⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hx)
    exact hS _ ⟨t, h t ht htx, ht, htx.trans (hf x)⟩
  · exact piIsolated_commute hiso hy hys (mem_centralizer_singleton_iff.1 hz).symm

theorem t1_4_index : T1_4_index := by
  intro S G _ _ _ hG M hM
  haveI := InCl.finite hG
  obtain ⟨hc, f, hf⟩ := hG
  have h1 : ∀ x : G, (orderOf x).Coprime M.index → x ∈ M := by
    intro x hx
    have h2 : orderOf (QuotientGroup.mk' M x) ∣ M.index := orderOf_dvd_natCard _
    have h3 : orderOf (QuotientGroup.mk' M x) ∣ orderOf x := orderOf_map_dvd _ x
    have h4 := Nat.dvd_gcd h3 h2
    rw [hx, Nat.dvd_one, orderOf_eq_one_iff] at h4
    exact (QuotientGroup.eq_one_iff x).1 h4
  refine ⟨h1, ?_⟩
  rw [← hc, ← M.card_mul_index]
  refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun y : {y : S // (orderOf y).Coprime M.index} ↦ (⟨f.symm y.1, h1 _
      (Nat.Coprime.coprime_dvd_left (by simpa using hf (f.symm y.1)) y.2)⟩ : M)) fun y y' h ↦ ?_)
  exact Subtype.ext (f.symm.injective (congrArg (Subtype.val : M → G) h))

/-- Thompson: an element of prime order without fixed points on a normal subgroup `N`. -/
theorem nilpotent_of_free (hT : Ext_Thompson) {X : Type} [Group X] [Finite X] (N : Subgroup X)
    (hN : N.Normal) {t : ℕ} (ht : t.Prime) {y : X} (hy : orderOf y = t)
    (hfix : ∀ v ∈ N, y * v = v * y → v = 1) : Group.IsNilpotent N := by
  have hfree : ∀ x : N, (MulAut.conjNormal y : MulAut N) x = x → x = 1 := by
    intro x hx
    have h1 : y * x * y⁻¹ = x := by simpa using congrArg (Subtype.val : N → X) hx
    exact Subtype.ext (hfix x x.2 (mul_inv_eq_iff_eq_mul.1 h1))
  have h1 : orderOf (MulAut.conjNormal y : MulAut N) ∣ t := hy ▸ orderOf_map_dvd _ y
  rcases (Nat.dvd_prime ht).1 h1 with h | h
  · have h2 : ∀ x : N, x = 1 := fun x ↦ hfree x (by rw [orderOf_eq_one_iff.1 h]; rfl)
    haveI : Subsingleton N := ⟨fun a b ↦ (h2 a).trans (h2 b).symm⟩
    infer_instance
  · exact hT N _ (h ▸ ht) hfree

theorem frobeniusKernel_nilpotent (hT : Ext_Thompson) {X : Type} [Group X] [Finite X]
    {K : Subgroup X} (hK : IsFrobeniusKernel K) : Group.IsNilpotent K := by
  obtain ⟨hn, -, H, hH, -, h⟩ := hK
  have h1 : Nat.card H ≠ 1 := fun h ↦ hH (Subgroup.card_eq_one.1 h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  haveI := Fact.mk hp
  obtain ⟨⟨y, hyH⟩, hy⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [Subgroup.orderOf_mk] at hy
  refine nilpotent_of_free hT K hn hp hy (h y hyH ?_)
  rintro rfl; rw [orderOf_one] at hy; exact hp.ne_one hy.symm

theorem t1_simpleNormal : T1_simpleNormal := by
  intro hT hGK G _ _ s hev h2 ⟨t, hts, ht, htG⟩ hiso hrad
  have hsol : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N = ⊥ := by
    intro N hN hn
    haveI := hn
    have h : Group.IsSolvable N := inferInstance
    exact le_bot_iff.1 (hrad ▸ (solvableRadicalSpec G).2.2 N hN h)
  -- adjacent vertices are both in `s` or both outside
  have hadj : ∀ a b, (primeGraph G).Adj a b → (a.1 ∈ s ↔ b.1 ∈ s) := by
    have h1 : ∀ a b, (primeGraph G).Adj a b → a.1 ∈ s → b.1 ∈ s := by
      rintro a b ⟨-, x, hx⟩ ha
      exact hiso x ⟨a.1, ha, a.2.1, hx ▸ dvd_mul_right _ _⟩ _ b.2.1 (hx ▸ dvd_mul_left _ _)
    exact fun a b h ↦ ⟨h1 a b h, h1 b a h.symm⟩
  have hreach : ∀ a b, (primeGraph G).Reachable a b → (a.1 ∈ s ↔ b.1 ∈ s) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  have hpi : ∀ m, IsPiOneNumber G m → ∀ r : ℕ, r.Prime → r ∣ m → r ∉ s := by
    intro m hm r hr hd hrs
    obtain ⟨h3, h4, h5⟩ := hm r hr hd
    exact h2 ((hreach _ _ h5).1 hrs)
  have hnc : ¬ (primeGraph G).Preconnected := fun h ↦
    h2 ((hreach ⟨t, ht, htG⟩ ⟨2, Nat.prime_two, hev.two_dvd⟩ (h _ _)).1 hts)
  rcases hGK G hev hnc with ⟨K, hK⟩ | ⟨A, B, hA, hB, hAB, hF, -⟩ | ⟨N, M, hN, hM, hNM, hsim, hab, h1, h3⟩
  · exact absurd (hsol K hK.1 (frobeniusKernel_nilpotent hT hK)) hK.2.1
  · refine absurd (hsol A hA ?_) ?_
    · haveI := frobeniusKernel_nilpotent hT hF
      exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hAB)
    · rintro rfl
      exact hF.2.1 (by simp)
  · have hNbot : N = ⊥ := by
      haveI := Fact.mk ht
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t htG
      have hy1 : y ≠ 1 := by rintro rfl; rw [orderOf_one] at hy; exact ht.ne_one hy.symm
      have hys : IsPiElt s y := hiso y ⟨t, hts, ht, hy.symm.dvd⟩
      refine hsol N hN (nilpotent_of_free hT N hN ht hy fun v hv hc ↦ ?_)
      by_contra hv1
      obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hv1)
      refine hpi _ h1 r hr (hrv.trans ?_) (piIsolated_commute hiso hy1 hys hc r hr hrv)
      rw [← Subgroup.orderOf_mk v hv]; exact orderOf_dvd_natCard _
    subst hNbot
    have e : (↥M ⧸ (⊥ : Subgroup G).subgroupOf M) ≃* M :=
      (QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot
    obtain ⟨a, b, hab⟩ := hab
    refine ⟨M, hM, ⟨inferInstance, isSimpleGroup_congr e.symm hsim, e a, e b, fun h ↦ hab ?_⟩, hpi _ h3⟩
    exact e.injective (by rw [map_mul, map_mul, h])

end Kourovka.Blueprint.TD
