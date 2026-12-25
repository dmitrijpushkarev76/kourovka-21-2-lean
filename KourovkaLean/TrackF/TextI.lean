import KourovkaLean.Blueprint.TextL
import KourovkaLean.TrackE.TextIReal
import KourovkaLean.TrackB.Socle
import KourovkaLean.TrackB.Chief
import KourovkaLean.TrackD.Val
import KourovkaLean.Item4.Prop24

/-!
# TEXT I, (3.4), (3.5), (3.8), and TEXT L, 2.2 (ii), 2.4, for the groups of Statement M
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex)

namespace TF

theorem p0_finite {F : Item4.Family} {d : ValidLieTypeIndex} {n : ℕ} {G : Type} [Group G]
    (h : IsP0 F d n G) : Finite G := by
  haveI := d.finite
  exact InCl.finite h.2.1

/-- The primes of class `k ∈ J` divide `|S|`. -/
theorem class_dvd {F : Item4.Family} {d : LieTypeIndex} {n k r : ℕ} (h : FamIdx F d n)
    (hk : k ∈ Item4.J F n) (hr : HasClass d k r) : r ∣ lieOrder d := by
  obtain ⟨hR, hq, -⟩ := TrackE.fam_facts h
  have hn := hR.n_ge
  obtain ⟨hr, hrk⟩ := hr
  have h3 := ((i_15 F _ _ n hR).2.2 k hk).1
  obtain ⟨h1, h2⟩ := TrackE.J_iff.1 hk
  have h5 := (Item4.index_facts hR hr (by omega)).2.1
  have hk2 : k ∣ 2 * Item4.eta k := by rw [← TrackE.eta_lcm]; exact Nat.dvd_lcm_right _ _
  have hd : r ∣ d.fieldOrder ^ (2 * Item4.eta k) - 1 := by
    rw [hq]
    exact (Item4.dvd_pow_sub_one (pow_pos hR.prime.pos _) _).2 (by
      change Item4.index _ _ _ ∣ _; rwa [hrk])
  have ho := TrackE.fam_order h
  have hr4 : ¬ r ∣ 4 := fun h5 ↦ by
    have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h5)); omega
  have hmem : Item4.eta k ∈ Finset.Icc 1 (Item4.L F n) := Finset.mem_Icc.2 ⟨by omega, h2⟩
  cases F with
  | BC =>
    refine (hr.dvd_mul.1 (?_ : r ∣ lieOrder d * 2)).resolve_right fun h ↦ hr4 (h.trans (by norm_num))
    rw [ho]
    exact (hd.trans (Finset.dvd_prod_of_mem (fun i ↦ d.fieldOrder ^ (2 * i) - 1) hmem)).mul_left _
  | Dplus =>
    refine (hr.dvd_mul.1 (?_ : r ∣ lieOrder d * 4)).resolve_right hr4
    rw [ho]
    exact (hd.trans (Finset.dvd_prod_of_mem (fun i ↦ d.fieldOrder ^ (2 * i) - 1) hmem)).mul_left _

theorem p0_card (hO : Ext_Orders) {F : Item4.Family} {d : ValidLieTypeIndex} {n : ℕ} {G : Type}
    [Group G] (h : IsP0 F d n G) :
    Nat.card (Rbar G) * Nat.card (solvableRadical G) = lieOrder d.val := by
  rw [← hO d, ← h.2.1.1]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

end TF

open TF

theorem i_34 : I_34 := by
  intro o s ft ca F d n G _ hP
  haveI := d.finite
  haveI := p0_finite hP
  have hP' := hP
  obtain ⟨hF, hG, hp⟩ := hP'
  obtain ⟨hR, hS⟩ := i_SFacts o s F d n hF
  have key : ∀ u, HasClass d.val (starOf F d.val n) u →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := by
    intro u hu
    have h18 := i_18.2 o s F d n hF u hu.1 hu.2
    have hK := textI_31_real o s F d n hF G hG hp u hu.1 (.inr (.inr hu.2))
    have hd : u ∣ Nat.card (Rbar G) :=
      (hu.1.dvd_mul.1 (p0_card o hP ▸ class_dvd hF (i_18.1 F _ _ n hR).1 hu)).resolve_right hK
    exact L4_aux ft ca (Rbar G) (solvableRadical_Rbar G) u hu.1 (by omega) hd
      ((InCl.nonadjacent hG h18.1).quotient _)
  obtain ⟨u, hu, -, hu2⟩ := ((i_15 F _ _ n hR).2.2 _ (i_18.1 F _ _ n hR).1).2
  exact ⟨(key u ⟨hu, hu2⟩).1, fun u hu ↦ (key u hu).2⟩

theorem i_35 : I_35 := by
  intro o s ft ca F d n G _ hP A B hA hB hBA hAK m hm
  haveI := d.finite
  haveI := p0_finite hP
  have h34' := i_34 o s ft ca F d n G hP
  obtain ⟨hF, hG, hp⟩ := hP
  obtain ⟨hR, -⟩ := i_SFacts o s F d n hF
  obtain ⟨u, hu, -, hu2⟩ := ((i_15 F _ _ n hR).2.2 _ (i_18.1 F _ _ n hR).1).2
  have hn := (i_18.2 o s F d n hF u hu hu2).2.1
  exact iii_centralizer G h34'.1 _ u d.val.characteristic_prime hu (h34'.2 u ⟨hu, hu2⟩)
    (textI_31_real o s F d n hF G hG hp u hu (.inr (.inr hu2))) (InCl.nonadjacent hG hn)
    A B hA hB hBA hAK m hm

theorem i_38 : I_38 := by
  intro o s F d n hF G _ hG k hk k' hk' x y hx hy hxK hyK
  haveI := d.finite
  haveI := InCl.finite hG
  obtain ⟨hR, hS⟩ := i_SFacts o s F d n hF
  by_contra hne
  obtain ⟨k'', hk'', h1, h2⟩ : ∃ k'' ∈ Item4.J F n, k'' ≠ k ∧ k'' ≠ k' := by
    by_contra hc
    push Not at hc
    have h1 : Item4.J F n ⊆ {k, k'} := fun a ha ↦ by
      by_cases h : a = k
      · exact .inl h
      · exact .inr (hc a ha h)
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have := (i_15 F _ _ n hR).2.1
    have := Set.ncard_insert_le k {k'}
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨-, z, hz, -, hz2⟩ := (i_15 F _ _ n hR).2.2 _ hk''
  have hcl : ∀ a b i j, i ∈ Item4.J F n → j ∈ Item4.J F n → HasClass d.val i a →
      HasClass d.val j b → i ≠ j → a ≠ b ∧ Nonadjacent G a b := by
    intro a b i j hi hj ha hb hij
    refine ⟨?_, InCl.nonadjacent hG (hS.classes a b ha.1 hb.1 ?_ ?_ ?_)⟩
    · rintro rfl; exact hij (ha.2.symm.trans hb.2)
    · rw [ha.2]; exact hi
    · rw [hb.2]; exact hj
    · rw [ha.2, hb.2]; exact hij
  have hd : ∀ a i, i ∈ Item4.J F n → HasClass d.val i a → a ∣ Nat.card G := fun a i hi ha ↦ by
    rw [hG.1, o d]; exact class_dvd hF hi ha
  obtain ⟨a1, a2⟩ := hcl x y k k' hk hk' hx hy hne
  obtain ⟨b1, b2⟩ := hcl x z k k'' hk hk'' hx ⟨hz, hz2⟩ h1.symm
  obtain ⟨c1, c2⟩ := hcl y z k' k'' hk' hk'' hy ⟨hz, hz2⟩ h2.symm
  exact (volI_textI_lemma2 G x y z hx.1 hy.1 hz a1 b1 c1 (hd x k hk hx) (hd y k' hk' hy)
    (hd z k'' hk'' ⟨hz, hz2⟩) a2 b2 c2).1 ⟨hxK, hyK⟩

theorem l_22 : L_22 := by
  intro o s F d n G _ hP A B D hAB hAK hD
  haveI := d.finite
  haveI := p0_finite hP
  have hc := p0_card o hP
  obtain ⟨hF, hG, hp⟩ := hP
  obtain ⟨hR, hS⟩ := i_SFacts o s F d n hF
  have h2 := (Item4.textI_32 F _ _ n hR G d.Group hS hG hp).1 A B hAB hAK D hD
  have hpp := d.val.characteristic_prime
  refine ⟨?_, h2, ?_⟩
  · refine dvd_trans (mul_dvd_mul_right ?_ _) h2
    rcases (i_18.1 F _ _ n hR).2 with h | h
    · exact dvd_of_eq h
    · unfold starOf; rw [h.1]; exact dvd_mul_left _ _
  · have h3 := Item4.factorization_card hR hS
    have h4 : Nat.card A = Nat.card B * d.val.characteristic ^ D := by
      rw [← hD]; rw [mul_comm]; exact (Item4.relIndex_mul_card' hAB.lt.le).symm
    have h5 : (Nat.card A).factorization d.val.characteristic =
        (Nat.card B).factorization d.val.characteristic + D := by
      rw [h4, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hpp.ne_zero), Finsupp.add_apply,
        hpp.factorization_pow, Finsupp.single_eq_same]
    have h6 := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2
      (Subgroup.card_dvd_of_le hAK) d.val.characteristic
    rw [← h3, o d, ← hc, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply]
    omega

theorem l_24 : L_24 := by
  intro o s ft ca F d n G _ hP p _ hpd
  subst hpd
  haveI := p0_finite hP
  obtain ⟨A, B, D, hAB, hAK, hD, hD1⟩ := exists_chief d.val.characteristic_prime hP.2.2
  have h22 := (l_22 o s F d n G hP A B D hAB hAK hD).2.2
  have hR := (i_SFacts o s F d n hP.1).1
  have hA := (i_34 o s ft ca F d n G hP).1
  refine ⟨D, hD1, by omega, Item4.textL_24 _ hR.odd G (Subgroup.socle (Rbar G)) A B D
    hA.isMinimalNormal_socle.normal hA.isSimpleGroup_socle ?_ hAB hAK hD
    (i_35 o s ft ca F d n G hP A B hAB.normal_top hAB.normal_bot hAB.lt hAK D hD)⟩
  by_contra hc
  push Not at hc
  exact hA.not_isMulCommutative_socle ⟨⟨hc⟩⟩

end Kourovka.Blueprint
