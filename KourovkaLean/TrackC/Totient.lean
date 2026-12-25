import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# The bound `m ≤ φ(m) (1 + log₂ m)` (Vol. II, Lemma VII.4, "Range")
-/

namespace Kourovka.Blueprint

open Finset

theorem prod_one_sub_inv_ge (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (1 : ℚ) / (s.card + 1) ≤ ∏ p ∈ s, (1 - (p : ℚ)⁻¹) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    rw [prod_insert hna, card_insert_of_notMem hna]
    have h1 := ih fun p hp ↦ hs p (mem_insert_of_mem hp)
    have h2 : s.card + 2 ≤ a := by
      have h3 : s ⊆ Ico 2 a := fun p hp ↦ mem_Ico.2 ⟨hs p (mem_insert_of_mem hp), ha p hp⟩
      have h4 := card_le_card h3
      have h5 := hs a (mem_insert_self _ _)
      rw [Nat.card_Ico] at h4
      omega
    have h3 : ((s.card : ℚ) + 2) ≤ a := by exact_mod_cast h2
    have hc : (0 : ℚ) ≤ s.card := by positivity
    have h4 : (a : ℚ)⁻¹ ≤ ((s.card : ℚ) + 2)⁻¹ := inv_anti₀ (by linarith) h3
    push_cast
    calc (1 : ℚ) / (s.card + 1 + 1) = (1 - ((s.card : ℚ) + 2)⁻¹) * (1 / (s.card + 1)) := by
          field_simp; ring
      _ ≤ (1 - (a : ℚ)⁻¹) * (1 / (s.card + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left h1 ?_
          have : ((s.card : ℚ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith

theorem le_totient_mul_log (m : ℕ) (hm : 0 < m) : m ≤ m.totient * (Nat.log 2 m + 1) := by
  have h1 := prod_one_sub_inv_ge m.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : m.primeFactors.card ≤ Nat.log 2 m := by
    refine Nat.le_log_of_pow_le one_lt_two ?_
    calc 2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h3 := Nat.totient_eq_mul_prod_factors m
  have h4 : (0 : ℚ) < m := by exact_mod_cast hm
  have h5 : (m.primeFactors.card : ℚ) ≤ Nat.log 2 m := by exact_mod_cast h2
  have h6 : (1 : ℚ) / (Nat.log 2 m + 1) ≤ 1 / (m.primeFactors.card + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h7 : (m : ℚ) * (1 / (Nat.log 2 m + 1)) ≤ m.totient := by
    rw [h3]; exact mul_le_mul_of_nonneg_left (h6.trans h1) h4.le
  have h8 : (m : ℚ) ≤ m.totient * (Nat.log 2 m + 1) := by
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h7
    exact h7
  exact_mod_cast h8

/-- The bound in dyadic form. -/
theorem totient_dyadic {m k : ℕ} (h1 : 2 ^ (k + 1) - 2 ≤ m) (h2 : m < 2 ^ (k + 2)) (h0 : 0 < m) :
    2 ^ (k + 1) - 2 ≤ m.totient * (k + 2) := by
  have h3 := Nat.log_lt_of_lt_pow h0.ne' h2
  exact h1.trans ((le_totient_mul_log m h0).trans (Nat.mul_le_mul_left _ (by omega)))

end Kourovka.Blueprint
