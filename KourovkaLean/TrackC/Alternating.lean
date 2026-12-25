import KourovkaLean.Blueprint.Gap
import KourovkaLean.TrackC.Arith
import KourovkaLean.TrackC.Socle
import KourovkaLean.Blueprint.Basic
import KourovkaLean.Lib.Zsigmondy
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Vol. II, Part VI: `T` is not alternating (Lemma_A1, Lemma_A2, Theorem_A3)
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

theorem lemma_A1 : Lemma_A1 := by
  classical
  intro m u hu hu2 hum
  have h3 : 3 ≤ u := by have := hu.two_le; omega
  have hodd : u % 2 = 1 := Nat.odd_iff.1 (hu.odd_of_ne_two hu2)
  unfold Nonadjacent
  rw [not_not]
  constructor
  · rintro ⟨⟨σ, hσ⟩, ho⟩
    have ho' : orderOf σ = u * 2 := by rw [← ho, ← Subgroup.orderOf_coe]
    have hpar : (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 := by
      have h1 : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.1 hσ
      rw [Equiv.Perm.sign_of_cycleType] at h1
      exact Nat.even_iff.1 (neg_one_pow_eq_one_iff_even (by decide) |>.1 h1)
    have hsum : σ.cycleType.sum ≤ m := by simpa using σ.sum_cycleType_le
    have hlcm : σ.cycleType.lcm = u * 2 := by rw [Equiv.Perm.lcm_cycleType, ho']
    have h2le : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha
    have hel : ∀ a ∈ σ.cycleType, a = 2 ∨ a = u ∨ a = 2 * u := by
      intro a ha
      have h1 : a ∣ u * 2 := ho' ▸ Equiv.Perm.dvd_of_mem_cycleType ha
      obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).1 h1
      have h4 := h2le _ ha
      rcases (Nat.dvd_prime hu).1 hx with rfl | rfl <;>
        rcases (Nat.dvd_prime Nat.prime_two).1 hy with rfl | rfl <;> omega
    obtain ⟨a, ha, ha2⟩ : ∃ a ∈ σ.cycleType, a ≠ 2 := by
      by_contra hc
      push Not at hc
      have h1 : σ.cycleType.lcm ∣ 2 := Multiset.lcm_dvd.2 fun b hb ↦ by rw [hc b hb]
      rw [hlcm] at h1
      have := Nat.le_of_dvd two_pos h1
      omega
    have ha' := (hel a ha).resolve_left ha2
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
    rw [ht] at hpar hsum hlcm h2le hel
    simp only [Multiset.sum_cons, Multiset.card_cons] at hpar hsum
    induction t using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_zero, Multiset.card_zero, Multiset.lcm_cons, Multiset.lcm_zero] at *
      rcases ha' with rfl | rfl
      · simp at hlcm; omega
      · omega
    | cons b t _ =>
      have hb := h2le b (by simp)
      have hb' := hel b (by simp)
      simp only [Multiset.sum_cons, Multiset.card_cons] at hpar hsum
      rcases ha' with rfl | rfl
      · induction t using Multiset.induction_on with
        | empty =>
          simp only [Multiset.sum_zero, Multiset.card_zero] at hpar hsum
          rcases hb' with rfl | rfl | rfl
          · omega
          · exfalso
            have h1 : (b ::ₘ b ::ₘ (0 : Multiset ℕ)).lcm ∣ b := Multiset.lcm_dvd.2 fun c hc ↦ by
              simp at hc; rw [hc]
            rw [hlcm] at h1
            have := Nat.le_of_dvd (by omega) h1
            omega
          · omega
        | cons c t _ =>
          have hc := h2le c (by simp)
          simp only [Multiset.sum_cons] at hsum
          omega
      · omega
  · intro hm
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin m) (m := {u, 2, 2})).2
      ⟨by simpa [add_assoc] using hm, by simp; omega⟩
    have hs : σ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hσ]
      refine (neg_one_pow_eq_one_iff_even (by decide)).2 (Nat.even_iff.2 ?_)
      simp
      omega
    refine ⟨⟨σ, hs⟩, ?_⟩
    rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hσ]
    simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton]
    have : Nat.Coprime u 2 := (Nat.coprime_primes hu Nat.prime_two).2 hu2
    simpa [lcm_eq_nat_lcm] using this.lcm_eq_mul

/-- Nonadjacency passes from `S` to `G ∈ cl(S)`. -/
theorem nonadjacent_inCl {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S) {a b : ℕ}
    (h : Nonadjacent S a b) : Nonadjacent G a b := by
  rintro ⟨x, hx⟩
  obtain ⟨-, f, hf⟩ := hG
  exact h.not_dvd_orderOf (f x) (hx ▸ hf x)

theorem nonadjacent_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {a b : ℕ}
    (h : Nonadjacent X a b) : Nonadjacent Y a b :=
  h.of_orders fun y ↦ ⟨e.symm y, e.symm.orderOf_eq y⟩

theorem card_alternating_dvd (m : ℕ) : Nat.card (alternatingGroup (Fin m)) ∣ m.factorial := by
  have := Subgroup.card_subgroup_dvd_card (alternatingGroup (Fin m))
  rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm,
    Fintype.card_fin] at this

theorem lemma_A2 : Lemma_A2 := by
  intro S G _ _ _ m u hG hs hu hu2 hS hd
  haveI := InCl.finite hG
  obtain ⟨hK, ⟨e⟩⟩ := hs
  have h1 : u ≤ m := (hu.dvd_factorial).1 (hd.trans (card_alternating_dvd m))
  have h2 : Nonadjacent (alternatingGroup (Fin m)) u 2 :=
    nonadjacent_congr e (((nonadjacent_inCl hG hS).quotient (solvableRadical G)).subgroup _)
  refine ⟨h1, ?_⟩
  by_contra hc
  exact (lemma_A1 m u hu hu2 h1).2 (by omega) h2

theorem two_nonadjacent (hadj : III_adjacent) {d : ValidLieTypeIndex} {E : EvenFamily} {n f u : ℕ}
    (hS : GapS d E n f) (hu : u.Prime) (hu2 : u ≠ 2)
    (ho : orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : Nonadjacent d.Group u 2 := by
  by_contra hc
  have h1 := hadj d E n f hS u 2 hu Nat.prime_two (Ne.symm hu2) ho hc
  have h2 := (gap_notation E n f hS.2).2.2.2.2.2
  exact (Nat.not_even_iff_odd.2 h2) (even_iff_two_dvd.2 h1)

theorem theorem_A3 : Theorem_A3 := by
  intro hZ hadj hna hii d E n f hS hE G _ hG m hs
  haveI : Finite d.Group := d.finite
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds hS.2
  have hq : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos hf
  obtain ⟨u, hu, -, ho, -, -⟩ := gap_prime hZ E n f hS.2
  -- the second prime
  obtain ⟨k, hk3, hkodd, hkm, hsec⟩ : ∃ k, 3 ≤ k ∧ Odd k ∧ E.m n = 2 * k ∧
      ∀ v, orderOf ((2 ^ f : ℕ) : ZMod v) = k → SecondPrime E n f v := by
    cases E
    · exact ⟨n, h3, hE rfl, rfl, fun v hv ↦ ⟨hE rfl, hv⟩⟩
    · have h4 : 4 ≤ n := hS.2.2.1
      have h5 : Even n := hS.2.2.2.1
      refine ⟨n - 1, by omega, Nat.Even.sub_odd (by omega) h5 odd_one, ?_, fun v hv ↦ hv⟩
      simp only [EvenFamily.m]; omega
  obtain ⟨v, hv, hov⟩ := hZ (2 ^ f) k hq (by omega) (by simp; omega)
    (by
      intro h
      simp only [Prod.mk.injEq] at h
      rw [h.2] at hkodd
      exact absurd hkodd (by decide))
    (by rintro j ⟨rfl, -⟩; omega)
  have hu1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hu.one_lt) (primitive_prime_dvd hu (by omega) ho)
  have hv1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hv.one_lt) (primitive_prime_dvd hv (by omega) hov)
  have hu' := (hii d E n f hS G hG u hu (.inl ho)).2 _ hs
  have hv' := (hii d E n f hS G hG v hv (.inr (hsec v hov))).2 _ hs
  obtain ⟨a1, a2⟩ := lemma_A2 _ G m u hG hs hu (by omega)
    (two_nonadjacent hadj hS hu (by omega) ho) hu'
  obtain ⟨b1, b2⟩ := lemma_A2 _ G m v hG hs hv (by omega) (hna d E n f hS v hv (hsec v hov)) hv'
  have hne : u ≠ v := by
    rintro rfl
    rw [ho] at hov
    omega
  have hu3 := Nat.odd_iff.1 (hu.odd_of_ne_two (by omega))
  have hv3 := Nat.odd_iff.1 (hv.odd_of_ne_two (by omega))
  -- `k` divides `u - v`, which is `± 2`
  have d1 : k ∣ u - 1 := (Dvd.intro_left 2 hkm.symm).trans (primitive_prime_dvd hu (by omega) ho)
  have d2 : k ∣ v - 1 := primitive_prime_dvd hv (by omega) hov
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d2 d1); omega
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d1 d2); omega

end Kourovka.Blueprint
