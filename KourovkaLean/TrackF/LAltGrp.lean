import KourovkaLean.TrackF.LAlt
import KourovkaLean.TrackD.Common
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# TEXT L, section 4, Steps 1 and 2: the primes of class `u*` and `T ≅ A_m`; Prop. 4.1
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex)

namespace TF

/-- `A_m` has an element of order `2u` for `u` odd, `u + 4 ≤ m`. -/
theorem alt_two_mul {m u : ℕ} (hu : Odd u) (h3 : 3 ≤ u) (h : u + 4 ≤ m) :
    ∃ z : alternatingGroup (Fin m), orderOf z = 2 * u := by
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin m) (m := {u, 2, 2})).2 ⟨by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Fintype.card_fin]
    omega, by
    intro a ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega⟩
  have hs : g ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.card_cons, Multiset.card_singleton]
    refine Even.neg_one_pow ?_
    obtain ⟨c, rfl⟩ := hu
    exact ⟨c + 4, by ring⟩
  refine ⟨⟨g, hs⟩, ?_⟩
  rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, hg]
  simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton]
  have h1 : Nat.lcm u 2 = 2 * u := by
    rw [Nat.Coprime.lcm_eq_mul (Nat.coprime_two_right.2 hu), mul_comm]
  have h2 : (lcm u 2 : ℕ) = 2 * u := (lcm_eq_nat_lcm u 2).trans h1
  simpa using h2

theorem card_alt {m : ℕ} (hm : 2 ≤ m) : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]

end TF

open TF

theorem l_41_12 : L_41_12 := by
  intro hO hS hOu hF hA F d n G _ hP m hm ⟨e⟩
  haveI := d.finite
  haveI := p0_finite hP
  have hGS := p0_card hO hP
  obtain ⟨hT, hu34⟩ := i_34 hO hS hF hA F d n G hP
  have hfam := hP.1
  have hR := (i_SFacts hO hS F d n hfam).1
  have hq := (TrackE.fam_facts hfam).2.1
  obtain ⟨hq3, hodd⟩ := fam_q hfam
  have hrel := star_rel hfam
  dsimp only at hrel
  have hcT : Nat.card (Soc G) = m.factorial / 2 := by
    rw [Nat.card_congr e.toEquiv, card_alt (by omega)]
  have hAlt : NonabSimple (alternatingGroup (Fin m)) := by
    obtain ⟨h1, h2, x, y, h3⟩ := TD.nonabSimple_soc hT
    exact ⟨inferInstance, isSimpleGroup_congr e.symm h2, e x, e y, fun h ↦ h3 (e.injective (by
      rw [map_mul, map_mul, h]))⟩
  obtain ⟨j, hj, hjo⟩ := TD.index_gen hAlt e
  have hj4 : j ∣ 4 := by
    refine hjo.trans ?_
    rw [hOu.2 m hm]; split_ifs <;> norm_num
  rw [card_alt (by omega)] at hj
  have hTG : m.factorial / 2 ∣ Nat.card (Rbar G) := ⟨j, hj⟩
  refine ⟨hTG.trans ⟨_, hGS.symm⟩, ?_⟩
  set k := starOf F d.val n with hk
  have hk4 : 4 ≤ k := by omega
  have hkJ : k ∈ Item4.J F n := (i_18.1 F _ _ n hR).1
  -- the primes of class `k`
  have hcl : ∀ x, HasClass d.val k x → x ≤ m ∧ m ≤ x + 3 ∧ 7 ≤ x ∧ k ∣ x - 1 := by
    intro x hx
    obtain ⟨h1, -, h7⟩ := i_18.2 hO hS F d n hfam x hx.1 hx.2
    have hxo := hx.1.odd_of_ne_two (by omega)
    refine ⟨?_, ?_, h7, ?_⟩
    · have h2 := hu34 x hx
      rw [hcT] at h2
      exact (hx.1.dvd_factorial).1 (h2.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
    · by_contra h3
      obtain ⟨z, hz⟩ := alt_two_mul hxo (by omega) (by omega : x + 4 ≤ m)
      refine (InCl.nonadjacent hP.2.1 h1).quotient (Kourovka.solvableRadical G)
        ⟨((e.symm z : Soc G) : Rbar G), ?_⟩
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hz]
    · haveI := Fact.mk hx.1
      have h2 := hx.2
      rw [Item4.index] at h2
      rw [← h2]
      refine ZMod.orderOf_dvd_card_sub_one fun h0 ↦ ?_
      rw [h0, orderOf_zero] at h2; omega
  obtain ⟨-, u, hup, -, hui⟩ := (i_15 F _ _ n hR).2.2 k hkJ
  have hu : HasClass d.val k u := ⟨hup, hui⟩
  obtain ⟨a1, a2, a3, a4⟩ := hcl u hu
  have huniq : ∀ x, HasClass d.val k x → x = u := by
    intro x hx
    obtain ⟨b1, b2, b3, b4⟩ := hcl x hx
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := Nat.le_of_dvd (by omega) (Nat.dvd_sub a4 b4); omega
    · have h1 := Nat.le_of_dvd (by omega) (Nat.dvd_sub b4 a4); omega
  have hord : ∀ x : ℕ, orderOf (d.val.fieldOrder : ZMod x) =
      Item4.index d.val.characteristic d.val.fieldExponent x := fun x ↦ by rw [Item4.index, ← hq]
  obtain ⟨-, ⟨g, g1, g2, g3⟩, -, hv, -⟩ := l_31 d.val.fieldOrder k hq3 hodd (by omega)
  have hP0 : Phi k d.val.fieldOrder ≠ 0 := (Phi_pos (by omega) (by omega)).ne'
  -- `u` divides `Φ_k(q)` exactly once
  have huo : orderOf (d.val.fieldOrder : ZMod u) = k := by rw [hord, hui]
  have hq0 : 0 < d.val.fieldOrder := by omega
  have hN0 : d.val.fieldOrder ^ k - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))).ne'
  have hv1 : 1 ≤ (Phi k d.val.fieldOrder).factorization u := by
    have h1 := hv u hup huo
    change (Phi k _).factorization u = _ at h1
    rw [h1]
    exact (hup.dvd_iff_one_le_factorization hN0).1 ((ord_dvd_iff hq0).2 (by rw [huo]))
  have huK : ¬ u ∣ Nat.card (Kourovka.solvableRadical G) :=
    textI_31_real hO hS F d n hfam G hP.2.1 hP.2.2 u hup (.inr (.inr hui))
  have hSu : (lieOrder d.val).factorization u ≤ 1 := by
    have hm0 : m.factorial / 2 ≠ 0 := by rw [← hcT]; exact Nat.card_pos.ne'
    have hj0 : j ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hj.trans (mul_zero _))
    rw [← hGS, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd huK, hj, Nat.factorization_mul hm0 hj0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (n := j) (fun h ↦ by
        have := Nat.le_of_dvd (by norm_num) (h.trans hj4); omega)]
    have h1 := (Nat.factorization_le_iff_dvd hm0 (Nat.factorial_ne_zero m)).2
      (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))) u
    have h2 : m.factorial.factorization u ≤ 1 := by
      have h3 := legendre hup m
      by_contra h4
      have := Nat.mul_le_mul_left (u - 1) (show 2 ≤ m.factorial.factorization u by omega)
      omega
    omega
  have hv2 : (Phi k d.val.fieldOrder).factorization u ≤ 1 := by
    have h16 := (i_16 F d.val n hfam u hup (by rw [hui]; exact hkJ)).1
    rw [hui] at h16
    simp only [rPart] at h16
    have h1 := Nat.pow_right_injective hup.two_le h16
    refine le_trans ?_ (h1 ▸ hSu)
    refine (Nat.factorization_le_iff_dvd hP0 ?_).2 ((Phi_dvd (by omega) (by omega)).trans ?_) u
    · refine (Nat.sub_pos_of_lt (Nat.one_lt_pow ?_ (by omega))).ne'
      have := (TrackE.J_iff.1 hkJ).1; omega
    · obtain ⟨c, hc⟩ : k ∣ 2 * Item4.eta k := by
        rw [← TrackE.eta_lcm]; exact Nat.dvd_lcm_right 2 k
      rw [hc, pow_mul]
      simpa using Nat.sub_dvd_pow_sub_pow (d.val.fieldOrder ^ k) 1 c
  refine ⟨u, g, hu, a1, a2, g1, g2, ?_⟩
  rw [g3]
  congr 1
  rw [classPart]
  have hs : (cycAt k d.val.fieldOrder).primeFactors.filter
      (fun x ↦ orderOf (d.val.fieldOrder : ZMod x) = k) = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hup, ?_, hP0⟩, huo⟩
      exact (hup.dvd_iff_one_le_factorization hP0).2 hv1
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact huniq x ⟨Nat.prime_of_mem_primeFactors h1, by rw [← hord, h2]⟩
  rw [hs, Finset.prod_singleton]
  have h1 : (cycAt k d.val.fieldOrder).factorization u = 1 := le_antisymm hv2 hv1
  rw [h1, pow_one]

theorem l_41 : L_41 := by
  intro hO hS hOu hF hA F d n G _ hP m hm he
  obtain ⟨h1, u, g, hu, h2, h3, h4, h5, h6⟩ := l_41_12 hO hS hOu hF hA F d n G hP m hm he
  exact l_41_num F d.val n m u g hP.1 hu h2 h3 h4 h5 h6 h1

end Kourovka.Blueprint
