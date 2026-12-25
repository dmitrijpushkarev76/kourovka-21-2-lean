import KourovkaLean.TrackG.EPart
import KourovkaLean.TrackG.ECent
import KourovkaLean.TrackB.IV.LGen
import KourovkaLean.TrackB.Aut

/-!
# TEXT E, sections 2 to 4: `E_25`, `E_2`, `E_3`, `E_4`, `E_7`
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup
open TB4 (iv_12 iv_13 hall_of KegelC.solvable)
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- The Sylow `r`-subgroup of a normal nilpotent subgroup. -/
theorem nil_part {G : Type} [Group G] [Finite G] (L : Subgroup G) (hL : L.Normal)
    (hn : Group.IsNilpotent L) {r : ℕ} (hr : r.Prime) :
    ∃ R : Subgroup G, R.Normal ∧ R ≤ L ∧ Nat.card R = r ^ (Nat.card L).factorization r := by
  haveI := Fact.mk hr
  obtain ⟨P⟩ : Nonempty (Sylow r L) := inferInstance
  have h14 := (Group.isNilpotent_of_finite_tfae (G := L)).out 1 4
  haveI hPn : (P : Subgroup L).Normal := h14.1 hn r ‹_› P
  haveI := P.characteristic_of_normal hPn
  exact ⟨(P : Subgroup L).map L.subtype, inferInstance, map_subtype_le _, by
    rw [Subgroup.card_map_of_injective L.subtype_injective, P.card_eq_multiplicity]⟩

theorem e_25 : E_25 := by
  intro G _ _ m N M _ hm hiso hK V hV hV1 hVN hmin
  obtain ⟨hN, hM, hNM, hNnil, hNc, hT, hmT, hMc, hcen, hpi⟩ := hK
  haveI := hV
  haveI := hM
  haveI := hNnil
  haveI := hT.2.1
  have hVm : V.IsMinimalNormal := ⟨hV, hV1, fun W hW hWn ↦ hmin W hWn hW⟩
  haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVN)
  obtain ⟨r, hr, k, ⟨e⟩⟩ := hVm.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hr
  have hc : Nat.card V = r ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hV1
    · exact h
  have hrV : r ∣ Nat.card V := hc ▸ dvd_pow_self r (by omega)
  have hrm : ¬ r ∣ m := fun h ↦ hr.one_lt.not_ge
    (Nat.le_of_dvd one_pos (hNc ▸ Nat.dvd_gcd (hrV.trans (card_dvd_of_le hVN)) h))
  refine ⟨r, k, hr, hrm, hk0, hc, ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
  set C := centralizer (V : Set G) with hC
  haveI : C.Normal := hρ ▸ ρ.normal_ker
  -- `V ≤ Z(N)`
  have hNC : N ≤ C := by
    have h1 : (V.subgroupOf N) ⊓ center N ≠ ⊥ :=
      Group.IsNilpotent.inf_center_ne_bot_of_normal fun h ↦ hV1 (by
        rw [subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hVN] at h; exact h)
    let W := (center N).map N.subtype
    have hW : V ⊓ W ≠ ⊥ := by
      intro h
      refine h1 (eq_bot_iff.2 fun x hx ↦ ?_)
      have : (x : G) ∈ V ⊓ W := ⟨mem_subgroupOf.1 hx.1, x, hx.2, rfl⟩
      rw [h, mem_bot] at this
      exact Subtype.ext this
    have h2 := (hmin (V ⊓ W) inferInstance inf_le_left).resolve_left hW
    intro n hn
    rw [hC, mem_centralizer_iff]
    intro v hv
    rw [← h2] at hv
    obtain ⟨z, hz, hzv⟩ := hv.2
    have := congrArg Subtype.val (mem_center_iff.1 hz ⟨n, hn⟩)
    rw [← hzv]; exact this.symm
  -- `C ∩ M ≤ N`
  have hCM : C ⊓ M ≤ N := by
    let f := (QuotientGroup.mk' (N.subgroupOf M))
    have hD : ((C ⊓ M).subgroupOf M).Normal := inferInstance
    have hD' : (((C ⊓ M).subgroupOf M).map f).Normal := hD.map _ (QuotientGroup.mk'_surjective _)
    rcases hD'.eq_bot_or_eq_top with h | h
    · intro x hx
      have h1 : f ⟨x, hx.2⟩ ∈ ((C ⊓ M).subgroupOf M).map f := mem_map_of_mem _ (mem_subgroupOf.2 hx)
      rw [h, mem_bot] at h1
      exact mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h1)
    · exfalso
      obtain ⟨t, ht, htm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      haveI := Fact.mk ht
      have h1 : t ∣ Nat.card (((C ⊓ M).subgroupOf M).map f) := by
        rw [h, Subgroup.card_top]; exact htm.trans hmT
      have h2 : t ∣ Nat.card ((C ⊓ M).subgroupOf M) := h1.trans (card_map_dvd _ f)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t h2
      have hy' : orderOf ((y : M) : G) = t := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hy]
      have hyC : ((y : M) : G) ∈ C := (mem_subgroupOf.1 y.2).1
      obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' r hrV
      have hv' : orderOf (v : G) = r := by rw [Subgroup.orderOf_coe, hv]
      have h3 := TD.piIsolated_commute hiso (y := ((y : M) : G)) (z := (v : G))
        (fun h ↦ ht.ne_one (by rw [← hy', h, orderOf_one])) (hiso _ ⟨t, htm, ht, hy'.symm.dvd⟩)
        (mem_centralizer_iff.1 hyC v v.2).symm r hr (hv' ▸ dvd_rfl)
      exact hrm h3
  have hCN : C ≤ N := fun g hg ↦ hcen g fun a ha ↦ hCM ⟨by
      rw [show g * a * g⁻¹ * a⁻¹ = g * (a * g⁻¹ * a⁻¹) by group]
      exact C.mul_mem hg (‹C.Normal›.conj_mem g⁻¹ (C.inv_mem hg) a),
    M.mul_mem (hM.conj_mem a ha g) (M.inv_mem ha)⟩
  refine ⟨QuotientGroup.lift N ρ fun n hn ↦ ?_, ?_⟩
  · have : n ∈ ρ.ker := hρ ▸ hNC hn
    exact this
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    have h1 : g ∈ ρ.ker := hx
    rw [hρ] at h1
    exact (QuotientGroup.eq_one_iff g).2 (hCN h1)

section
variable (hO : Ext_Orders) (hS : Ext_Simple) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
  (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
  (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers) (hTT : Ext_TorusTables)
include hO hS hQ hL hU hTC hTP hTO hCC hTT

theorem e_hall {d : ValidLieTypeIndex} (hd : InE d.val) {c : ℕ} (hc : IsEC d.val c) :
    HallIsolated d.Group c := by
  obtain ⟨n1, n2, n3, n4, -⟩ := (e_1_num d.val hd).2.2 c hc
  refine ⟨by have := e_c_ge hd hc; omega, ?_, by rw [hO d]; exact n2, by rw [hO d]; exact n3,
    (e_1 hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc).2.1⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have := Nat.dvd_gcd h (show 2 ∣ 6 * d.val.characteristic by omega)
  rw [n1] at this
  omega

theorem e_ndvd {d : ValidLieTypeIndex} (hd : InE d.val) {c : ℕ} (hc : IsEC d.val c) :
    ¬ d.val.characteristic ∣ c := by
  obtain ⟨n1, -⟩ := (e_1_num d.val hd).2.2 c hc
  exact fun h ↦ d.val.characteristic_prime.one_lt.not_ge
    (Nat.le_of_dvd one_pos (n1 ▸ Nat.dvd_gcd h (dvd_mul_left _ _)))

theorem e_two {d : ValidLieTypeIndex} (hd : InE d.val) {G : Type} [Group G]
    (hG : Item4.InCl G d.Group) {M : Subgroup G} {k : ℕ} (hM : M.Normal) (hk : k ≠ 0)
    (hc : Nat.card M = d.val.characteristic ^ k) :
    d.val.characteristic ^ k < rPart d.val.characteristic (lieOrder d.val) ∧
      ∃ q : PrimePower, d.val = .G2 q ∧ q.card % 3 = 2 ∧ k = 3 * q.exponent := by
  have hNS := nonabSimple_lie hO hS d
  have h1 := (iv_12 d.Group G hNS hG _ k M d.val.characteristic_prime hM hc).1
  obtain ⟨c0, hc0⟩ := (e_1_num d.val hd).1
  have h2 := fun c hc ↦ h1 c (@e_hall hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc)
    (@e_ndvd hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc)
  have h3 := ((h2 c0 hc0).2 hk).1
  rw [hO d] at h3
  exact ⟨h3, e_2_num d.val hd k (by omega) h3 fun c hc ↦ (h2 c hc).1⟩

theorem e_2' : ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ (M : Subgroup G) (k : ℕ), M.Normal →
        M ≠ ⊥ → Nat.card M = d.val.characteristic ^ k →
          Nat.card M < rPart d.val.characteristic (Nat.card d.Group) ∧
            ∃ q : PrimePower, d.val = .G2 q ∧ q.card % 3 = 2 ∧ Nat.card M = q.card ^ 3 := by
  intro d hd G _ hG M k hM hM1 hc
  have hk : k ≠ 0 := by
    rintro rfl; exact hM1 (Subgroup.card_eq_one.1 (by simpa using hc))
  obtain ⟨h1, q, h2, h3, h4⟩ := @e_two hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG M k hM hk hc
  refine ⟨by rw [hc, hO d]; exact h1, q, h2, h3, ?_⟩
  rw [hc, h2, h4, q.card_def, ← pow_mul, mul_comm 3]; rfl

/-- (H) of 1.3: `c² |L| ≤ |S|`. -/
theorem e_H {d : ValidLieTypeIndex} (hd : InE d.val) {G : Type} [Group G]
    (hG : Item4.InCl G d.Group) {c : ℕ} (hc : IsEC d.val c) (L : Subgroup G) (hLn : L.Normal)
    (hLnil : Group.IsNilpotent L) (hLc : (Nat.card L).Coprime c) :
    c * (c * Nat.card L) ≤ Nat.card d.Group := by
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  have hp := d.val.characteristic_prime
  obtain ⟨hst, ht, -⟩ := e_standard hd
  obtain ⟨-, n2, -, n4, n5⟩ := (e_1_num d.val hd).2.2 c hc
  have hpc := @e_ndvd hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc
  have hdL : Nat.card L ∣ lieOrder d.val := by rw [← hO d, ← hG.1]; exact L.card_subgroup_dvd_card
  obtain ⟨m, hm, hpm⟩ := TD.order_form d.val hst
  rw [← TD.topM_eq _ ht, pow_mul, ← LieTypeIndex.fieldOrder_eq_characteristic_pow] at hm
  have hcm : c ∣ m := by
    rw [hm] at n2
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ n2
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
    exact (Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hpc))).symm
  obtain ⟨m', rfl⟩ := hcm
  obtain ⟨R, hR, -, hRc⟩ := nil_part L hLn hLnil hp
  obtain ⟨l, hl⟩ : d.val.characteristic ^ (Nat.card L).factorization d.val.characteristic ∣ Nat.card L :=
    Nat.ordProj_dvd _ _
  have hL0 : Nat.card L ≠ 0 := Nat.card_pos.ne'
  have hlp : ¬ d.val.characteristic ∣ l := by
    intro h
    have h1 := Nat.pow_succ_factorization_not_dvd hL0 hp
    refine h1 ?_
    rw [pow_succ]; conv_rhs => rw [hl]
    exact Nat.mul_dvd_mul_left _ h
  have hlm : l ∣ m' := by
    have h1 : l ∣ d.val.fieldOrder ^ topM d.val * (c * m') := by
      rw [← hm]; exact (Dvd.intro_left _ hl.symm).trans hdL
    have h2 : l ∣ c * m' := by
      refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h1
      rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
      exact (Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hlp))).symm
    exact (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ hl.symm) hLc).dvd_of_dvd_mul_left h2
  have hm0 : 0 < m' := Nat.pos_of_ne_zero fun h ↦ hpm (by rw [h, mul_zero]; exact dvd_zero _)
  -- `c |O_p(L)| ≤ q^M`
  have key : c * d.val.characteristic ^ (Nat.card L).factorization d.val.characteristic ≤
      d.val.fieldOrder ^ topM d.val := by
    have hq := d.val.one_lt_fieldOrder
    by_cases hj : (Nat.card L).factorization d.val.characteristic = 0
    · rw [hj, pow_zero, mul_one]
      refine n5.le.trans (Nat.pow_le_pow_right (by omega) ?_)
      obtain ⟨dv, hv⟩ := d
      cases dv <;> simp only [InE] at hd <;> simp [topM]
    · obtain ⟨-, q, h2, -, h4⟩ := @e_two hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG R _ hR hj hRc
      rw [h4]
      have e1 : d.val.characteristic ^ (3 * q.exponent) = d.val.fieldOrder ^ 3 := by
        rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul, h2, mul_comm]; rfl
      have e2 : topM d.val = 6 := by rw [h2]; rfl
      rw [e2, if_neg (by norm_num)] at n5
      rw [e1, e2, show d.val.fieldOrder ^ 6 = d.val.fieldOrder ^ 3 * d.val.fieldOrder ^ 3 by ring]
      exact Nat.mul_le_mul_right _ n5.le
  rw [hO d, hm]
  calc c * (c * Nat.card L) = c * (c * (d.val.characteristic ^
        (Nat.card L).factorization d.val.characteristic * l)) := by rw [← hl]
    _ = (c * d.val.characteristic ^ (Nat.card L).factorization d.val.characteristic) * (c * l) := by ring
    _ ≤ _ := Nat.mul_le_mul key (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm0 hlm))

/-- A minimal normal subgroup inside `O_r(N)`, with (2.5). -/
theorem e_min {d : ValidLieTypeIndex} (hd : InE d.val) {G : Type} [Group G]
    (hG : Item4.InCl G d.Group) {c : ℕ} (hc : IsEC d.val c) {N M : Subgroup G} (hK : KegelC G c N M)
    {r : ℕ} (hr : r.Prime) (hrN : r ∣ Nat.card N) :
    ∃ (V : Subgroup G) (k : ℕ), V.Normal ∧ 1 ≤ k ∧ Nat.card V = r ^ k ∧
      ∃ (_ : N.Normal) (j : G ⧸ N →* GL (Fin k) (ZMod r)), Function.Injective j := by
  haveI := (nonabSimple_lie hO hS d).1
  haveI := InCl.finite hG
  have hK' := hK
  obtain ⟨hN, hM, hNM, hNnil, -⟩ := hK
  haveI := hN
  obtain ⟨R, hR, hRN, hRc⟩ := nil_part N hN hNnil hr
  have hR1 : R ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hRc
    exact (Nat.one_lt_pow (hr.factorization_pos_of_dvd Nat.card_pos.ne' hrN).ne' hr.one_lt).ne hRc
  haveI := hR
  obtain ⟨V, hV, hVR⟩ := Subgroup.exists_isMinimalNormal_le hR1
  have hH := @e_hall hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc
  obtain ⟨r', k, hr', -, hk, hVc, j, hj⟩ := e_25 G c N M hH.1
    (TD.t1_4_isolated d.Group G hG _ hH.2.2.2.2).1 hK' V hV.normal hV.ne_bot (hVR.trans hRN)
    fun W hW hWV ↦ hV.eq_bot_or_eq hW hWV
  have h1 : r' ∣ r ^ (Nat.card N).factorization r := by
    rw [← hRc]; exact ((dvd_pow_self r' (by omega)).trans hVc.symm.dvd).trans (card_dvd_of_le hVR)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr' hr).1 (hr'.dvd_of_dvd_pow h1)
  exact ⟨V, k, hV.normal, hk, hVc, hN, j, hj⟩

theorem e_4' : ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ c : ℕ, IsEC d.val c →
        ∀ N M : Subgroup G, KegelC G c N M → ¬ d.val.characteristic ∣ Nat.card N := by
  intro d hd G _ hG c hc N M hK hpN
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  have hp := d.val.characteristic_prime
  have hH := @e_hall hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc
  obtain ⟨V, k, hV, hk, hVc, hN, j, hj⟩ :=
    @e_min hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG c hc N M hK _ hp hpN
  obtain ⟨-, q, h2, h3, h4⟩ := @e_two hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG V k hV
    (by omega) hVc
  have hcG : Nat.card G = lieOrder (.G2 q) := by rw [hG.1, hO d, h2]
  have hchar : d.val.characteristic = q.p := by rw [h2]; rfl
  have hq : q.p ≠ 2 := by have := (e_standard hd).2.2; rwa [hchar] at this
  have hc' : c = q.card ^ 2 + q.card + 1 := by
    rw [h2] at hc
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h3 h
  have hjd : Nat.card (G ⧸ N) ∣ Nat.card (GL (Fin k) (ZMod q.p)) := by
    have := Subgroup.card_dvd_of_injective j hj
    rwa [hchar] at this
  obtain ⟨a, ha, he, h2a⟩ := q_form hq
  have hf := q.exponent_pos
  have haf : q.p ^ q.exponent = a + 1 := by rw [← q.card_def, ha]
  obtain ⟨t, ht, hto, htd⟩ := zs6 (p_ge hq) hf haf
  haveI := Fact.mk q.prime_p
  have hSt := (TB4.data_G ha).2
  have h1p := q.prime_p.one_lt
  have ordno : ∀ i, 0 < i → i < q.exponent * 6 → ¬ t ∣ q.p ^ i - 1 := by
    intro i hi1 hi2 h
    have h5 := TD.em (p := q.p) (h := i) (i := 1) (r := t) q.prime_p.pos (by rwa [pow_one])
    rw [hto] at h5
    have := Nat.le_of_dvd (by omega) h5; omega
  have htp : t ≠ q.p := by
    rintro rfl
    rw [ZMod.natCast_self, orderOf_zero] at hto; omega
  have htG : t ∣ Nat.card G := by rw [hcG, hSt]; exact (htd.mul_left _).mul_left _
  -- `t` does not divide `|GL(3f,p)|`
  have htN : t ∣ Nat.card N := by
    have h5 : t ∣ Nat.card (G ⧸ N) * Nat.card N := by
      rwa [← Subgroup.card_eq_card_quotient_mul_card_subgroup]
    refine (ht.dvd_mul.1 h5).resolve_left fun h6 ↦ ?_
    have h7 := h6.trans hjd
    rw [TD.card_GL_eq] at h7
    rcases ht.dvd_mul.1 h7 with h8 | h8
    · obtain ⟨i, -, h8⟩ := (ht.prime.dvd_finsetProd_iff _).1 h8
      exact htp ((Nat.prime_dvd_prime_iff_eq ht q.prime_p).1 (ht.dvd_of_dvd_pow h8))
    · obtain ⟨i, hi, h8⟩ := (ht.prime.dvd_finsetProd_iff _).1 h8
      rw [Finset.mem_Icc] at hi
      refine ordno i (by omega) (by omega) ?_
      have h9 : (((q.p : ℕ) : ℤ) ^ i - 1).natAbs = q.p ^ i - 1 := by
        have h10 : 1 ≤ q.p ^ i := Nat.one_le_pow _ _ q.prime_p.pos
        zify [h10]
        exact abs_of_nonneg (by have : (1 : ℤ) ≤ (q.p : ℤ) ^ i := by exact_mod_cast h10
                                linarith)
      rwa [h9] at h8
  obtain ⟨-, -, -, hNnil, hNc, -⟩ := hK
  obtain ⟨T, hT, -, hTc⟩ := nil_part N hN hNnil ht
  have hb0 := (ht.factorization_pos_of_dvd Nat.card_pos.ne' htN).ne'
  have htc : ¬ t ∣ c := fun h ↦ ht.one_lt.not_ge
    (Nat.le_of_dvd one_pos (hNc ▸ Nat.dvd_gcd htN h))
  have h6 := ((iv_12 d.Group G hNS hG t _ T ht hT hTc).1 c hH htc).1
  have h7 := Nat.one_lt_pow hb0 ht.one_lt
  have h8 : c ≤ t ^ (Nat.card N).factorization t - 1 :=
    Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h7.le).1 h6.symm)
  -- `|S|_t ≤ q² - q + 1`
  have h9 : t ^ (Nat.card N).factorization t ≤ rPart t (lieOrder (.G2 q)) := by
    refine Nat.le_of_dvd (TD.rPart_pos ht _) (pow_dvd_rPart ht (by rw [← hcG]; exact Nat.card_pos.ne') ?_)
    rw [← hTc, ← hcG]; exact T.card_subgroup_dvd_card
  have t1 : ¬ t ∣ a := fun h ↦ ordno q.exponent hf (by omega) (by rw [haf, Nat.add_sub_cancel]; exact h)
  have t2 : ¬ t ∣ a + 2 := fun h ↦ ordno (q.exponent * 2) (by omega) (by omega) (by
    rw [pow_mul, haf, TB4.sub2]; exact h.mul_left _)
  have t3 : ¬ t ∣ a ^ 2 + 3 * a + 3 := by rwa [hc', ha, TB4.tri_c] at htc
  have t4 : ¬ t ∣ a + 1 := by
    rw [← haf]; exact fun h ↦ htp ((Nat.prime_dvd_prime_iff_eq ht q.prime_p).1 (ht.dvd_of_dvd_pow h))
  have t5 : ¬ t ∣ a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + 3 * a + 3) := fun h ↦ by
    rcases ht.dvd_mul.1 h with h | h
    · rcases ht.dvd_mul.1 h with h | h
      · exact t1 (ht.dvd_of_dvd_pow h)
      · exact t2 (ht.dvd_of_dvd_pow h)
    · exact t3 h
  have h10 : rPart t (lieOrder (.G2 q)) ≤ a ^ 2 + a + 1 := by
    rw [hSt, show (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) =
      (a + 1) ^ 6 * ((a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + 3 * a + 3)) * (a ^ 2 + a + 1)) by ring,
      rp_ndvd ht t4 (by positivity), TD.rPart_mul (by positivity) (by positivity), TD.rPart_one_of t5,
      one_mul]
    exact TD.rPart_le (by positivity)
  rw [hc', ha, TB4.tri_c] at h8
  omega

theorem e_7' : ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ c : ℕ, IsEC d.val c →
        ∀ N M : Subgroup G, KegelC G c N M → N = ⊥ := by
  intro d hd G _ hG c hc N M hK
  by_contra hN1
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  have hp := d.val.characteristic_prime
  obtain ⟨hst, ht, hc2⟩ := e_standard hd
  have hpN := @e_4' hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG c hc N M hK
  obtain ⟨r, hr, hrN⟩ := Nat.exists_prime_and_dvd fun h ↦ hN1 (Subgroup.card_eq_one.1 h)
  have hrp : r ≠ d.val.characteristic := by rintro rfl; exact hpN hrN
  obtain ⟨V, k, hV, hk, hVc, hN, j, hj⟩ :=
    @e_min hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG c hc N M hK _ hr hrN
  haveI := Fact.mk hr
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hS0 := (TD.order_pos d.val hst).ne'
  -- `r^k ≤ β`
  have h1 : r ^ k ≤ eBeta d.val := by
    refine le_trans ?_ (e_5 d.val hd r hr hrp)
    refine Nat.le_of_dvd (TD.rPart_pos hr _) (pow_dvd_rPart hr hS0 ?_)
    rw [← hVc, ← hcG]; exact V.card_subgroup_dvd_card
  -- `q^M ≤ |GL(k,r)|_p`
  have h2 : d.val.fieldOrder ^ topM d.val ≤
      rPart d.val.characteristic (Nat.card (GL (Fin k) (ZMod r))) := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul]
    refine Nat.le_of_dvd (TD.rPart_pos hp _) (pow_dvd_rPart hp Nat.card_pos.ne' ?_)
    refine Dvd.dvd.trans ?_ (Subgroup.card_dvd_of_injective j hj)
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hpN)) ?_
    rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, hcG, TD.topM_eq _ ht]
    obtain ⟨m, hm, -⟩ := TD.order_form d.val hst
    rw [hm]; exact dvd_mul_right _ _
  have h3 := TD.gl_rPart_14 _ r k hp hr hc2 hrp.symm hk
  have h4 := e_7_num d.val hd
  set x := d.val.fieldOrder ^ topM d.val
  have h5 : (1 : ℝ) ≤ ((r ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hr.pos
  have h6 : (x : ℝ) < ((r ^ k : ℕ) : ℝ) ^ (1.5 : ℝ) := by
    calc (x : ℝ) ≤ _ := by exact_mod_cast h2
      _ < (r : ℝ) ^ (1.4 * k : ℝ) := h3
      _ = ((r ^ k : ℕ) : ℝ) ^ (1.4 : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
  have h7 : (x : ℝ) ^ 2 < ((r ^ k : ℕ) : ℝ) ^ 3 := by
    calc (x : ℝ) ^ 2 < (((r ^ k : ℕ) : ℝ) ^ (1.5 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ h6 (by positivity) two_ne_zero
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 3]
          norm_num
  have h8 : x ^ 2 < (r ^ k) ^ 3 := by exact_mod_cast h7
  have h9 := Nat.pow_le_pow_left h1 3
  omega
end

theorem e_2 : E_2 := fun hO hS hQ hL hU hTC hTP hTO hCC hTT ↦ e_2' hO hS hQ hL hU hTC hTP hTO hCC hTT
theorem e_4 : E_4 := fun hO hS hQ hL hU hTC hTP hTO hCC hTT ↦ e_4' hO hS hQ hL hU hTC hTP hTO hCC hTT
theorem e_7 : E_7 := fun hO hS hQ hL hU hTC hTP hTO hCC hTT ↦ e_7' hO hS hQ hL hU hTC hTP hTO hCC hTT

theorem e_3 : E_3 := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hTT hT hGK d hd G _ hG c hc
  exact iv_13 hT hGK d.Group G (nonabSimple_lie hO hS d) (by rw [hO d]; exact (e_1_num d.val hd).2.1) hG c
    (e_hall hO hS hQ hL hU hTC hTP hTO hCC hTT hd hc)
    fun L h1 h2 h3 ↦ e_H hO hS hQ hL hU hTC hTP hTO hCC hTT hd hG hc L h1 h2 h3

end Kourovka.Blueprint.TG
