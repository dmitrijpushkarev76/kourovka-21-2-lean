import KourovkaLean.TrackD.TFive
import KourovkaLean.TrackD.ClLemmas
import KourovkaLean.TrackD.Val
import KourovkaLean.TrackC.Necessary
import KourovkaLean.TrackD.VIII

/-!
# Part T1, Proposition 7 (`T1_7`): `F(G) = 1` (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- A subgroup acting freely by conjugation. -/
theorem free_dvd {G : Type} [Group G] [Finite G] (P V : Subgroup G)
    (hPV : P ≤ normalizer (V : Set G))
    (hfree : ∀ y ∈ P, y ≠ 1 → ∀ v ∈ V, y * v = v * y → v = 1) : Nat.card P ∣ Nat.card V - 1 := by
  refine card_dvd_of_free (V.normalizerMonoidHom.comp (inclusion hPV)) fun g hg v hv ↦ ?_
  have h3 : (g : G) * v * (g : G)⁻¹ = v := congrArg Subtype.val hv
  exact Subtype.ext (hfree g g.2 (fun h ↦ hg (Subtype.ext h)) v v.2 (mul_inv_eq_iff_eq_mul.1 h3))

section
variable (hA : III_centralizers_A)
include hA

/-- `|C_S(x)|` divides `c` for `x` of prime order `t ∈ π`. -/
theorem t1_cent {d : ValidLieTypeIndex} (hd : InT1 d.val) {t : ℕ} {x : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) : Nat.card (centralizer {x}) ∣ t1C d.val := by
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have h1 := (hA d 2 q h t x ht.1 hx).1 ((isU1_iff h t).1 ht).2
  have h2 := qc_mul (ordBase d.val)
  rw [show ordBase d.val ^ (2 + 1) - 1 = (ordBase d.val - 1) *
      (ordBase d.val ^ 2 + ordBase d.val + 1) by ring, Int.natAbs_mul, ← h2,
    show Nat.gcd 3 (ordBase d.val - 1).natAbs = diagNumber d.val from (diag_Q h).symm,
    show ∀ a b c : ℕ, a * (b * c) = b * (a * c) by intros; ring] at h1
  rw [t1C_eq h]
  exact Nat.dvd_of_mul_dvd_mul_right (diag_pos d.val)
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < (ordBase d.val - 1).natAbs) h1)

/-- Lemma 2 (d): `π` is isolated in `S`. -/
theorem t1_iso {d : ValidLieTypeIndex} (hd : InT1 d.val) :
    PiIsolated d.Group {t | IsU1 d.val t} := by
  haveI : Finite d.Group := inferInstance
  rintro w ⟨t, ht, htp, htw⟩ r hr hrw
  have hy := orderOf_pow_orderOf_div (orderOf_pos w).ne' htw
  have hm : w ∈ centralizer {w ^ (orderOf w / t)} := by
    rw [mem_centralizer_singleton_iff]; exact ((Commute.refl w).pow_right _).eq
  have h1 : orderOf w ∣ Nat.card (centralizer {w ^ (orderOf w / t)}) := by
    have := orderOf_dvd_natCard (⟨w, hm⟩ : centralizer {w ^ (orderOf w / t)})
    rwa [Subgroup.orderOf_mk] at this
  exact ((t1_1 d.val hd).2.1 r hr).1 ((hrw.trans h1).trans (t1_cent hA hd ht hy))

theorem t1_7 : T1_7 := by
  intro hO hS d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have hp := q.prime_p
  have hNS := nonabSimple_lie hO hS d
  obtain ⟨c1, c2, c3, c4⟩ := t1_1 d.val hd
  obtain ⟨gi, -, gc⟩ := t1_4_isolated d.Group G hG _ (t1_iso hA hd)
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hS0 := order_pos d.val d.2.1
  have hord := (t1_order d.val hd).1
  have hcq : t1C d.val ≤ q.card ^ 2 + q.card + 1 := by rw [t1C_eq h]; exact (qc_bounds b0).1
  have hcS : t1C d.val ∣ lieOrder d.val := hord ▸ dvd_mul_left _ _
  have hpU : ¬ IsU1 d.val q.p := fun h1 ↦ by
    have h2 := (c2 q.p hp).2 h1
    have h3 : q.p ∣ 6 * d.val.fieldOrder * (d.val.fieldOrder ^ 2 - 1) := by
      rw [b1]; exact ((p_dvd_card q).mul_left _).mul_right _
    exact hp.ne_one (Nat.dvd_one.1 (c1 ▸ Nat.dvd_gcd h2 h3))
  -- `q³` divides `|G|`
  have hqG : q.p ^ (q.exponent * 3) ∣ Nat.card G := by
    rw [hcG, hord, b1, q.card_def, ← pow_mul]
    exact ((dvd_mul_right _ _).mul_right _).mul_right _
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
  -- an `r`-element `≠ 1` of `N`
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
  by_cases hrU : IsU1 d.val r
  · -- first case
    have hrp : q.p ≠ r := by rintro rfl; exact hpU hrU
    have hr6 := (c3 r hrU).1
    have h1 : ¬ q.p ∣ Nat.card (centralizer (N : Set G)) := by
      intro h1
      haveI := Fact.mk hp
      obtain ⟨⟨y, hy⟩, hyo⟩ := exists_prime_orderOf_dvd_card' q.p h1
      rw [Subgroup.orderOf_mk] at hyo
      have h2 : IsPiElt {t | IsU1 d.val t} v0 := fun s hs h3 ↦ by
        rw [(hrN v0 hv0 hv01).2 s hs h3]; exact hrU
      have h3 : y ∈ centralizer {v0} := by
        rw [mem_centralizer_singleton_iff]; exact (mem_centralizer_iff.1 hy v0 hv0).symm
      exact hpU (gc v0 hv01 h2 y h3 q.p hp (hyo ▸ dvd_rfl))
    have h2 : q.p ^ (q.exponent * 3) ∣ Nat.card (GL (Fin k) (ZMod r)) := by
      refine Dvd.dvd.trans ?_ hidx
      refine ((hp.coprime_iff_not_dvd.2 h1).pow_left _).dvd_of_dvd_mul_left ?_
      rw [Subgroup.card_mul_index]; exact hqG
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
      (pow_dvd_rPart hp Nat.card_pos.ne' h2)
    have h4 := t1_6 q.p r k hp hr hq (by omega) hrp (by omega)
    have h5 : r ^ k ≤ t1C d.val := by
      rw [hcG] at hkG
      have h6 := Nat.le_of_dvd (rPart_pos hr _) (pow_dvd_rPart hr hS0.ne' hkG)
      rw [(c3 r hrU).2] at h6
      exact h6.trans (rPart_le (by omega))
    have h6 : q.p ^ (q.exponent * 3) = q.card ^ 3 := by rw [q.card_def, ← pow_mul]
    rw [h6] at h3
    have h7 : q.card ^ 2 + q.card + 1 ≤ q.card ^ 3 := by
      have : q.card ^ 3 = q.card ^ 2 * q.card := by ring
      nlinarith
    exact absurd (h3.trans_lt h4) (not_lt.2 (h5.trans (hcq.trans h7)))
  · -- second case
    have hfree : ∀ y : G, y ≠ 1 → IsPiElt {t | IsU1 d.val t} y → ∀ v ∈ N, y * v = v * y → v = 1 := by
      intro y hy hys v hv hyv
      by_contra hv1
      exact hrU (piIsolated_commute gi hy hys hyv r hr (hrN v hv hv1).1)
    have hi : r ∣ N.index := by
      by_contra h1
      exact hN.ne_bot (no_normal_sylow hNS hG hr hN.normal (IsPGroup.of_card hc) h1)
    have hkn : r ^ (k + 1) ∣ lieOrder d.val := by
      rw [← hcG, ← N.card_mul_index, hc, pow_succ]; exact Nat.mul_dvd_mul_left _ hi
    have hka := (hr.pow_dvd_iff_le_factorization hS0.ne').1 hkn
    have hr1 : 1 < r ^ k := Nat.one_lt_pow hk0 hr.one_lt
    have hcd : t1C d.val ∣ r ^ k - 1 := by
      refine (Nat.factorization_le_iff_dvd (by omega) (by omega)).1 fun t ↦ ?_
      by_cases ht : t.Prime ∧ t ∣ t1C d.val
      · obtain ⟨ht, htc⟩ := ht
        have htU := (c2 t ht).1 htc
        haveI := Fact.mk ht
        refine (ht.pow_dvd_iff_le_factorization (by omega)).1 ?_
        obtain ⟨P⟩ : Nonempty (Sylow t G) := inferInstance
        have hP : Nat.card P = t ^ (t1C d.val).factorization t := by
          rw [Sylow.card_eq_multiplicity, hcG]; exact (c3 t htU).2
        rw [← hP, ← hc]
        refine free_dvd (P : Subgroup G) N (le_normalizer_of_normal) fun y hy hy1 ↦
          hfree y hy1 fun s hs h1 ↦ ?_
        obtain ⟨j, hj⟩ := P.isPGroup' ⟨y, hy⟩
        have h2 : orderOf y ∣ t ^ j := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj)
        rw [(Nat.prime_dvd_prime_iff_eq hs ht).1 (hs.dvd_of_dvd_pow (h1.trans h2))]
        exact htU
      · rw [(Nat.factorization_eq_zero_iff _ _).2 (by tauto)]; exact Nat.zero_le _
    obtain ⟨rfl, rfl, hc7, q', hdq, hq'⟩ := t1_5 d.val hd r k hr (fun h1 ↦ hrU ((c2 r hr).1 h1))
      (by omega) (by omega) ((Nat.modEq_iff_dvd' hr1.le).2 hcd).symm
    have hqq : q' = q := by
      rcases h with h | h <;> rw [hdq] at h
      · simp at h
      · simp only [LieTypeIndex.twistedA.injEq] at h; exact h.2
    rw [hqq] at hq'
    have h7U : IsU1 d.val 7 := (c2 7 (by norm_num)).1 (hc7 ▸ dvd_rfl)
    -- `K = C_G(N)`
    set K := centralizer (N : Set G) with hKdef
    haveI : K.Normal := by rw [hKdef]; infer_instance
    have h7K : ¬ 7 ∣ Nat.card K := by
      intro h1
      haveI := Fact.mk (by norm_num : Nat.Prime 7)
      obtain ⟨⟨y, hy⟩, hyo⟩ := exists_prime_orderOf_dvd_card' 7 h1
      rw [Subgroup.orderOf_mk] at hyo
      refine hv01 (hfree y ?_ (fun s hs h2 ↦ ?_) v0 hv0 (mem_centralizer_iff.1 hy v0 hv0).symm)
      · rintro rfl; rw [orderOf_one] at hyo; norm_num at hyo
      · rw [hyo] at h2; rw [(Nat.prime_dvd_prime_iff_eq hs (by norm_num)).1 h2]; exact h7U
    rw [card_GL_small.1] at hidx
    have hpq : q.p = 3 ∧ q.exponent = 1 ∨ q.p = 5 ∧ q.exponent = 1 := by
      rcases hq' with h1 | h1
      · left; have := pp_eq (q := q) (q' := ⟨3, 1, Nat.prime_three, one_pos⟩) (by rw [h1]; norm_num)
        rw [this]; exact ⟨rfl, rfl⟩
      · right; have := pp_eq (q := q) (q' := ⟨5, 1, Nat.prime_five, one_pos⟩) (by rw [h1]; norm_num)
        rw [this]; exact ⟨rfl, rfl⟩
    haveI := Fact.mk hp
    obtain ⟨P⟩ : Nonempty (Sylow q.p K) := inferInstance
    set R := (P : Subgroup K).map K.subtype with hR
    have hcR : Nat.card R = Nat.card P := Subgroup.card_map_of_injective K.subtype_injective
    have hsup : normalizer (R : Set G) ⊔ K = ⊤ := P.normalizer_sup_eq_top
    have h7N : 7 ∣ Nat.card (normalizer (R : Set G)) := by
      have h1 : K.index = K.relIndex (normalizer (R : Set G)) := by
        rw [← relIndex_top_right, ← hsup, relIndex_sup_right]
      refine Dvd.dvd.trans ?_ (h1 ▸ relIndex_dvd_card K _)
      refine ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7K).dvd_of_dvd_mul_left ?_
      rw [K.card_mul_index, hcG]; exact hc7 ▸ hcS
    haveI := Fact.mk (by norm_num : Nat.Prime 7)
    obtain ⟨⟨y, hyN⟩, hyo⟩ := exists_prime_orderOf_dvd_card' 7 h7N
    rw [Subgroup.orderOf_mk] at hyo
    have hRp : ∃ j, Nat.card R = q.p ^ j ∧ q.p ^ 3 ∣ q.p ^ j * 168 := by
      refine ⟨_, hcR.trans P.card_eq_multiplicity, ?_⟩
      have h1 : q.p ^ 3 ∣ Nat.card K * K.index := by
        rw [K.card_mul_index]
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, one_mul] at hqG <;> exact hqG
      have h2 : q.p ^ 3 ∣ Nat.card K * 168 := h1.trans (Nat.mul_dvd_mul_left _ hidx)
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd (Nat.card K) q.p
      have hm2 : ¬ q.p ∣ m := by
        intro h3
        refine Nat.pow_succ_factorization_not_dvd (Nat.card_pos (α := K)).ne' hp ?_
        rw [pow_succ]; conv_rhs => rw [hm]
        exact Nat.mul_dvd_mul_left _ h3
      rw [hm, show ∀ a b c : ℕ, a * b * c = b * (a * c) by intros; ring] at h2
      exact ((hp.coprime_iff_not_dvd.2 hm2).pow_left 3).dvd_of_dvd_mul_left h2
    obtain ⟨j, hj, hj3⟩ := hRp
    have h7R : 7 ∣ Nat.card R - 1 := by
      have h1 := free_dvd (zpowers y) R (by rw [zpowers_le]; exact hyN) fun z hz hz1 v hv hzv ↦ ?_
      · rwa [Nat.card_zpowers, hyo] at h1
      · by_contra hv1
        have h2 : IsPiElt {t | IsU1 d.val t} z := fun s hs h3 ↦ by
          have h4 : orderOf z ∣ 7 := by
            obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hz
            refine orderOf_dvd_of_pow_eq_one ?_
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hyo, pow_orderOf_eq_one,
              one_zpow]
          rw [(Nat.prime_dvd_prime_iff_eq hs (by norm_num)).1 (h3.trans h4)]; exact h7U
        have h3 : orderOf v ∣ q.p ^ j := by
          rw [← hj, ← Subgroup.orderOf_mk v hv]; exact orderOf_dvd_natCard _
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 h3
        have hi0 : i ≠ 0 := by rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hi))
        exact hpU (piIsolated_commute gi hz1 h2 hzv q.p hp (hi ▸ dvd_pow_self _ hi0))
    have hj4 : j ≤ 3 := by
      have h1 : q.p ^ j ∣ lieOrder d.val := by
        rw [← hj, ← hcG]; exact R.card_subgroup_dvd_card
      have hb : ordBase d.val = -(q.card : ℤ) := by rw [hdq, hqq]; rfl
      rw [hord, hc7, b1, hb] at h1
      by_contra h3
      have h4 : q.p ^ 4 ∣ q.p ^ j := pow_dvd_pow _ (by omega)
      have h5 := h4.trans h1
      rcases hpq with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · have h8 : q.card = 3 := by rw [q.card_def, h6, h7]; norm_num
        rw [h8, h6] at h5; norm_num at h5
      · have h8 : q.card = 5 := by rw [q.card_def, h6, h7]; norm_num
        rw [h8, h6] at h5; norm_num at h5
    rw [hj] at h7R
    rcases hpq with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] at h7R hj3 <;> interval_cases j <;>
      first | (exfalso; revert h7R; decide) | (exfalso; revert hj3; decide)

end

end Kourovka.Blueprint.TD
