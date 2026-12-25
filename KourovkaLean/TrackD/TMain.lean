import KourovkaLean.TrackD.TThree
import KourovkaLean.TrackD.TNineD
import KourovkaLean.TrackD.ClLemmas

/-!
# Part T1: `T1_8`, `Theorem_T1`, `T1_Fam` (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

variable (hA : III_centralizers_A)
include hA

theorem t1_8 : T1_8 := by
  intro hO hS hTh hGK d hd G _ hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨-, c2, c3, c4⟩ := t1_1 d.val hd
  obtain ⟨-, -, hcount⟩ := t1_2 hA hO hS d hd
  obtain ⟨gi, gc, -⟩ := t1_4_isolated d.Group G hG _ (t1_iso hA hd)
  have hord := (t1_order d.val hd).1
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hcS : t1C d.val ∣ lieOrder d.val := hord ▸ dvd_mul_left _ _
  have hev : Even (Nat.card G) := by
    rw [hcG, hord, even_iff_two_dvd]
    have hodd := odd_card hq
    have h2 : 2 ∣ (ordBase d.val + 1).natAbs := by
      rcases (ordBase_abs h).1 with h | h <;> rw [h] <;> omega
    exact (h2.mul_left _).mul_right _
  have h2U : ¬ IsU1 d.val 2 := fun h ↦ by have := (c3 2 h).1; omega
  obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd (by omega : t1C d.val ≠ 1)
  obtain ⟨T, hTn, hT, hi⟩ := t1_simpleNormal hTh hGK G {t | IsU1 d.val t} hev h2U
    ⟨t, (c2 t ht).1 htc, ht, hcG ▸ htc.trans hcS⟩ gi (t1_7 hA hO hS d hd G hG)
  refine ⟨T, hTn, hT, ?_⟩
  obtain ⟨k1, k2⟩ := t1_4_index d.Group G hG T hTn
  set m := T.index with hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  -- all `π`-elements of `G` lie in `T`
  have h1 : piCount G {t | IsU1 d.val t} + 1 ≤ Nat.card T := by
    have h2 : ∀ x : G, IsPiElt {t | IsU1 d.val t} x → x ∈ T := by
      intro x hx
      refine k1 x (Nat.coprime_of_dvd fun r hr h3 h4 ↦ hi r hr h4 (hx r hr h3))
    have h3 : Nat.card (Option {x : G // x ≠ 1 ∧ IsPiElt {t | IsU1 d.val t} x}) ≤ Nat.card T := by
      let f : Option {x : G // x ≠ 1 ∧ IsPiElt {t | IsU1 d.val t} x} → T :=
        fun o ↦ o.elim 1 fun x ↦ ⟨x.1, h2 _ x.2.2⟩
      refine Nat.card_le_card_of_injective f ?_
      rintro (_ | a) (_ | b) hab
      · rfl
      · exact absurd (congrArg Subtype.val hab).symm b.2.1
      · exact absurd (congrArg Subtype.val hab) a.2.1
      · exact congrArg some (Subtype.ext (congrArg (Subtype.val : T → G) hab))
    rwa [Finite.card_option] at h3
  rw [gc] at h1
  have h2 : Nat.card T * m = Nat.card d.Group := by rw [T.card_mul_index, hG.1]
  set A := piCount d.Group {t | IsU1 d.val t}
  set n := Nat.card d.Group
  set c := t1C d.val
  have hn0 : 0 < n := Nat.card_pos
  have h3 : m < 4 := by
    by_contra h4
    have h5 : (A + 1) * 4 ≤ n := by
      rw [← h2]; exact Nat.mul_le_mul h1 (by omega)
    obtain ⟨l, hl⟩ : ∃ l, c = l + 1 := ⟨c - 1, by omega⟩
    have h6 : 4 * (n * l) < 3 * (n * (l + 1)) := by
      calc 4 * (n * l) = 4 * (A * (3 * c)) := by rw [hcount, hl, Nat.add_sub_cancel]
        _ < 3 * (((A + 1) * 4) * c) := by nlinarith
        _ ≤ 3 * (n * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)
        _ = _ := by rw [hl]
    have h7 : n * l < n * 3 := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h7
    omega
  have h4 : m ≠ 3 := by
    intro h5
    have h6 := t1_3 hA hO hS d hd
    rw [h5] at k2
    omega
  omega

theorem theorem_T1 : Theorem_T1 := by
  intro h1 h2 h3 h4 h5 d hd G _ hG
  obtain ⟨T, hT, hTs, hi⟩ := t1_8 hA h2 h3 h4 h5 d hd G hG
  have hm : Nat.card T * T.index = lieOrder d.val := by
    rw [T.card_mul_index, hG.1, h2 d]
  obtain ⟨h, ⟨e⟩⟩ := t1_9 h1 h2 d hd T hTs _ hi hm
  rw [Subgroup.index_eq_one] at h
  subst h
  exact ⟨Subgroup.topEquiv.symm.trans e⟩

theorem t1_Fam : T1_Fam := by
  intro h1 h2 h3 h4 h5 d hd
  refine good_of h3 (theorem_T1 hA h1 h2 h3 h4 h5 d ?_)
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [part] at hd <;> (try split_ifs at hd) <;> simp_all [InT1]

end Kourovka.Blueprint.TD
