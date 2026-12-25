import KourovkaLean.TrackA.AltBasics
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Counting elements of `A_n` by cycle type; the two counts for `n = 9`
-/

namespace Kourovka.Blueprint

open Equiv.Perm

set_option maxRecDepth 100000

/-- All multisets with parts in `[2, b]` and sum `≤ s`. -/
def types : ℕ → ℕ → List (Multiset ℕ)
  | 0, _ => [0]
  | b + 1, s => if b = 0 then [0] else
      (List.range (s / (b + 1) + 1)).flatMap fun j ↦
        (types b (s - j * (b + 1))).map (Multiset.replicate j (b + 1) + ·)

theorem mem_types (b : ℕ) : ∀ (s : ℕ) (m : Multiset ℕ), (∀ a ∈ m, 2 ≤ a ∧ a ≤ b) → m.sum ≤ s →
    m ∈ types b s := by
  classical
  induction b with
  | zero =>
    intro s m h _
    have : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by have := h a ha; omega
    simp [types, this]
  | succ b ih =>
    intro s m h hs
    by_cases hb : b = 0
    · have : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by have := h a ha; omega
      simp [types, this, hb]
    · have hm : Multiset.replicate (m.count (b + 1)) (b + 1) + m.filter (fun a ↦ ¬ b + 1 = a) = m := by
        rw [← Multiset.filter_eq]
        exact Multiset.filter_add_not _ _
      have hsum : m.count (b + 1) * (b + 1) + (m.filter fun a ↦ ¬ b + 1 = a).sum ≤ s := by
        have := congrArg Multiset.sum hm
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
        omega
      rw [types, ite_eq_right hb, List.mem_flatMap]
      refine ⟨m.count (b + 1), ?_, ?_⟩
      · rw [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
        omega
      · rw [List.mem_map]
        refine ⟨_, ih _ _ (fun a ha ↦ ?_) (by omega), hm⟩
        rw [Multiset.mem_filter] at ha
        have := h a ha.1
        omega

/-- The number of permutations with a given cycle type, `0` if the type is not possible. -/
def typeCard (n : ℕ) (m : Multiset ℕ) : ℕ :=
  if m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a then
    n.factorial / ((n - m.sum).factorial * m.prod * (∏ a ∈ m.toFinset, (m.count a).factorial)) else 0

theorem card_Alt_order (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {s : Alt n // P (orderOf s)} = ∑ m ∈ (types n n).toFinset,
      if Even (m.sum + Multiset.card m) ∧ P m.lcm then typeCard n m else 0 := by
  classical
  have e : {s : Alt n // P (orderOf s)} ≃
      {g : Equiv.Perm (Fin n) // Even (g.cycleType.sum + Multiset.card g.cycleType) ∧
        P g.cycleType.lcm} :=
    { toFun := fun s ↦ ⟨s.1, by
        have h := (Equiv.Perm.mem_alternatingGroup).1 s.1.2
        rw [sign_of_cycleType] at h
        exact neg_one_pow_eq_one_iff_even (by decide) |>.1 h, by
        rw [lcm_cycleType, Subgroup.orderOf_coe]; exact s.2⟩
      invFun := fun g ↦ ⟨⟨g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, sign_of_cycleType, g.2.1.neg_one_pow]⟩, by
        rw [Subgroup.orderOf_mk, ← lcm_cycleType]; exact g.2.2⟩
      left_inv := fun s ↦ rfl
      right_inv := fun g ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := cycleType) (t := (types n n).toFinset)]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · have := card_of_cycleType (α := Fin n) m
      rw [Fintype.card_fin] at this
      rw [typeCard, ← this, Finset.filter_filter]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by rw [h1]; exact h, h1⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_filter, Finset.filter_eq_empty_iff]
      rintro g - ⟨h1, rfl⟩
      exact h h1
  · intro g _
    have hs : g.cycleType.sum ≤ n := by simpa using sum_cycleType_le g
    rw [Finset.mem_coe, List.mem_toFinset]
    exact mem_types n n _ (fun a ha ↦ ⟨two_le_of_mem_cycleType ha,
      (Multiset.le_sum_of_mem ha).trans hs⟩) hs

theorem alt_n9_counts : Alt_n9_counts := by
  constructor
  · rw [card_Alt_order 9 Odd]; decide +kernel
  · rw [card_Alt_order 9 (fun k ↦ ¬ 3 ∣ k)]; decide +kernel

end Kourovka.Blueprint
