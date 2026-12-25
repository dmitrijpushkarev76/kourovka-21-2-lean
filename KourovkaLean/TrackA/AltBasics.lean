import KourovkaLean.Blueprint.Alt
import KourovkaLean.TrackA.General
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Vol. II, Part II, section II.1: 1.1 to 1.3
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Equiv.Perm

theorem card_Alt (n : ℕ) (hn : 2 ≤ n) : Nat.card (Alt n) = n.factorial / 2 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  rw [nat_card_alternatingGroup, Nat.card_fin]

theorem two_mul_card_Alt (n : ℕ) (hn : 2 ≤ n) : 2 * Nat.card (Alt n) = n.factorial := by
  rw [card_Alt n hn]
  exact Nat.mul_div_cancel' (Nat.dvd_factorial (by norm_num) hn)

theorem alt_val : Alt_val := by
  intro n hn
  have key : ∀ r : ℕ, r.Prime → (r - 1) * padicValNat r n.factorial ≤ n - 1 := by
    intro r hr
    haveI : Fact r.Prime := ⟨hr⟩
    have : (r - 1) * padicValNat r n.factorial < n := by
      rw [Nat.padicValNat_def]
      exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero r (by omega)
    omega
  refine ⟨key, ?_⟩
  have h1 := key 2 Nat.prime_two
  have h2 : padicValNat 2 (n.factorial / 2) = padicValNat 2 n.factorial - 1 := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    exact Nat.multiplicity_div (Nat.dvd_factorial (by norm_num) hn)
  omega

/-- 1.1 (a), for the group itself. -/
theorem InCl.exists_order {S G : Type} [Group S] [Finite S] [Group G] (h : Item4.InCl G S) (x : G)
    {k : ℕ} (hk : k ∣ orderOf x) : ∃ y : S, orderOf y = k := by
  obtain ⟨-, f, hf⟩ := h
  have h1 := hk.trans (hf x)
  have h2 := orderOf_pos (f x)
  refine ⟨f x ^ (orderOf (f x) / k), ?_⟩
  exact orderOf_pow_orderOf_div h2.ne' h1

theorem alt_1_1 : Alt_1_1 := by
  intro S G _ _ _ h
  haveI := InCl.finite h
  refine ⟨fun H N _ x ↦ ?_, fun D hD ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    refine InCl.exists_order h (y : G) ?_
    rw [Subgroup.orderOf_coe]
    exact orderOf_map_dvd (QuotientGroup.mk' N) y
  · obtain ⟨-, f, hf⟩ := h
    exact Nat.card_le_card_of_injective
      (fun y ↦ ⟨f.symm y.1, hD _ y.2 _ (by simpa using hf (f.symm y.1))⟩)
      fun y y' e ↦ Subtype.ext (f.symm.injective (congrArg Subtype.val e))

theorem mem_PSet {n p : ℕ} : p ∈ PSet n ↔ p.Prime ∧ p ≤ n ∧ n < 2 * p := by
  simp only [PSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.2.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1.one_le, h.2.1⟩, h.1, h.2.2⟩⟩

theorem PSet.sq_not_dvd {n p : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n) : ¬ p ^ 2 ∣ n.factorial := by
  obtain ⟨h1, h2, h3⟩ := mem_PSet.1 hp
  haveI : Fact p.Prime := ⟨h1⟩
  have hv : multiplicity p n.factorial = 1 := by
    rw [multiplicity_factorial (b := 2)]
    · simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · refine Nat.log_lt_of_lt_pow (by omega) (h3.trans_le ?_)
      have := h1.two_le
      nlinarith
  intro h
  have := (Nat.finiteMultiplicity_iff.2 ⟨h1.ne_one, n.factorial_pos⟩).pow_dvd_iff_le_multiplicity.1 h
  omega

/-- Entries of the cycle type of an element of order `p s` in `S_n`, `n < 2p`. -/
theorem exists_cycleType {n p s : ℕ} (hp : p.Prime) (hs : s.Prime) (hsp : s ≠ p) (hn : n < 2 * p)
    (g : Equiv.Perm (Fin n)) (hg : p * s ∣ orderOf g) (h2 : ¬ p ^ 2 ∣ orderOf g) :
    ∃ (t : Multiset ℕ) (m : ℕ), g.cycleType = p ::ₘ m ::ₘ t ∧ s ∣ m ∧ 2 ≤ m ∧
      p + m + t.sum ≤ n := by
  have hmem : ∀ r : ℕ, r.Prime → r ∣ orderOf g → ∃ a ∈ g.cycleType, r ∣ a := by
    intro r hr hd
    rw [← lcm_cycleType] at hd
    generalize g.cycleType = c at hd
    induction c using Multiset.induction_on with
    | empty => exact absurd (Nat.dvd_one.1 (by simpa using hd)) hr.ne_one
    | cons a t ih =>
      rw [Multiset.lcm_cons] at hd
      rcases (Nat.Prime.dvd_mul hr).1 (hd.trans (lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))) with h | h
      · exact ⟨a, Multiset.mem_cons_self a t, h⟩
      · obtain ⟨b, hb, hb'⟩ := ih h
        exact ⟨b, Multiset.mem_cons_of_mem hb, hb'⟩
  have hsum : g.cycleType.sum ≤ n := by simpa using sum_cycleType_le g
  obtain ⟨a, ha, hpa⟩ := hmem p hp ((dvd_mul_right p s).trans hg)
  obtain ⟨b, hb, hsb⟩ := hmem s hs ((dvd_mul_left s p).trans hg)
  have hale : a ≤ n := (Multiset.le_sum_of_mem ha).trans hsum
  have hap : a = p := by
    obtain ⟨k, rfl⟩ := hpa
    have hk : k ≠ 0 := by
      rintro rfl; have := two_le_of_mem_cycleType ha; omega
    have : k < 2 := by
      by_contra h
      have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    obtain rfl : k = 1 := by omega
    simp
  subst hap
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hbt : b ∈ t := by
    rw [ht, Multiset.mem_cons] at hb
    refine hb.resolve_left ?_
    rintro rfl
    exact hsp ((Nat.prime_dvd_prime_iff_eq hs hp).1 hsb)
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hbt
  refine ⟨t', b, ht, hsb, two_le_of_mem_cycleType hb, ?_⟩
  rw [ht, Multiset.sum_cons, Multiset.sum_cons] at hsum
  omega

theorem alt_1_2 : Alt_1_2 := by
  intro n p hn hp
  have hsq := PSet.sq_not_dvd hn hp
  obtain ⟨h1, h2, h3⟩ := mem_PSet.1 hp
  have hodd : Odd p := h1.odd_of_ne_two (by omega)
  have hord : ∀ x : Alt n, ¬ p ^ 2 ∣ orderOf (x : Equiv.Perm (Fin n)) := by
    intro x hx
    refine hsq (hx.trans ?_)
    have := orderOf_dvd_natCard (x : Equiv.Perm (Fin n))
    rwa [Nat.card_perm, Nat.card_fin] at this
  have fwd : ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ p → (∃ x : Alt n, orderOf x = p * s) → p + s ≤ n := by
    rintro s hs hs2 hsp ⟨x, hx⟩
    obtain ⟨t, m, -, hm, hm2, hle⟩ := exists_cycleType h1 hs hsp h3 (x : Equiv.Perm (Fin n))
      (by rw [Subgroup.orderOf_coe, hx]) (hord x)
    have := Nat.le_of_dvd (by omega) hm
    omega
  have bwd : ∀ (m : Multiset ℕ), m.sum ≤ n → (∀ a ∈ m, 2 ≤ a) →
      Even (m.sum + Multiset.card m) → ∃ x : Alt n, orderOf x = m.lcm := by
    intro m hm hm2 he
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).2 ⟨by simpa using hm, hm2⟩
    refine ⟨⟨g, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, sign_of_cycleType, hg, he.neg_one_pow]
    · rw [Subgroup.orderOf_mk, ← lcm_cycleType, hg]
  have two : (∃ x : Alt n, orderOf x = p * 2) → p + 4 ≤ n := by
    rintro ⟨x, hx⟩
    obtain ⟨t, m, ht, hm, hm2, hle⟩ := exists_cycleType h1 Nat.prime_two (by omega) h3
      (x : Equiv.Perm (Fin n)) (by rw [Subgroup.orderOf_coe, hx]) (hord x)
    by_contra hlt
    obtain rfl : m = 2 := by omega
    have ht0 : t = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
      have h4 := Multiset.le_sum_of_mem ha
      have h5 : 2 ≤ a := two_le_of_mem_cycleType (σ := (x : Equiv.Perm (Fin n))) (by
        rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha))
      omega
    have h6 := (Equiv.Perm.mem_alternatingGroup).1 x.2
    rw [sign_of_cycleType, ht, ht0] at h6
    have : Odd (Multiset.sum (p ::ₘ 2 ::ₘ 0) + Multiset.card (p ::ₘ 2 ::ₘ (0 : Multiset ℕ))) := by
      simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.sum_zero, Multiset.card_zero]
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k + 2, by ring⟩
    rw [this.neg_one_pow] at h6
    exact absurd h6 (by decide)
  refine ⟨hodd, ⟨Nat.dvd_factorial h1.pos h2, hsq⟩, fun s hs hs2 hsp ↦ ⟨fwd s hs hs2 hsp, ?_⟩,
    ⟨two, ?_⟩, ?_, ?_⟩
  · intro hle
    have := bwd {p, s} (by simpa using hle)
      (by simpa using ⟨h1.two_le, hs.two_le⟩) (by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hs.odd_of_ne_two hs2
        exact ⟨a + b + 2, by simp [ha, hb]; ring⟩)
    have hl : ({p, s} : Multiset ℕ).lcm = p * s := by
      have : Nat.lcm p s = p * s := ((Nat.coprime_primes h1 hs).2 hsp.symm).lcm_eq_mul
      simpa [lcm_eq_nat_lcm] using this
    rwa [hl] at this
  · intro hle
    have := bwd {p, 2, 2} (by simpa using by omega)
      (by simpa using h1.two_le) (by
        obtain ⟨a, ha⟩ := hodd
        exact ⟨a + 4, by simp [ha]; ring⟩)
    have hl : ({p, 2, 2} : Multiset ℕ).lcm = p * 2 := by
      have : Nat.lcm p 2 = p * 2 :=
        ((Nat.coprime_primes h1 Nat.prime_two).2 (by omega)).lcm_eq_mul
      simpa [lcm_eq_nat_lcm] using this
    rwa [hl] at this
  · intro p' hp' hne hx
    obtain ⟨h1', h2', h3'⟩ := mem_PSet.1 hp'
    have := fwd p' h1' (by omega) hne hx
    omega
  · intro hle s hs hsp hx
    by_cases hs2 : s = 2
    · subst hs2; have := two hx; omega
    · have := fwd s hs hs2 hsp hx
      have := hs.two_le
      omega

/-- Isolation passes from `S` to the groups in `cl(S)`. -/
theorem InCl.isolated {S G : Type} [Group S] [Finite S] [Group G] (h : Item4.InCl G S) {p : ℕ}
    (hS : Isolated S p) : Isolated G p := fun s hs hsp ⟨x, hx⟩ ↦
  hS s hs hsp (by
    obtain ⟨y, hy⟩ := InCl.exists_order h x (dvd_refl _)
    exact ⟨y, hy.trans hx⟩)

end Kourovka.Blueprint
