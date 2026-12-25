import KourovkaLean.TrackA.AltFive
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Vol. II, Part II, 4.3 (the numbers `|P|`) and 4.8 (sporadic groups)
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

set_option maxRecDepth 100000

theorem pTable_check : ∀ b ∈ pTable, ∀ n ≤ 70, b.1 ≤ n → n ≤ b.2.1 → (PSet n).card = b.2.2 := by
  decide +kernel

theorem card_PSet_71 : ∀ n ≤ 106, 71 ≤ n → 9 ≤ (PSet n).card ∧ ((PSet n).card = 9 →
    n ∈ ({71, 72, 74, 75, 76, 77, 78, 82, 86, 87, 88, 94, 95, 96} : Finset ℕ)) := by decide +kernel
theorem card_PSet_107 : ∀ n ≤ 126, 107 ≤ n → 12 ≤ (PSet n).card := by decide +kernel
theorem card_PSet_127 : ∀ n ≤ 201, 127 ≤ n → 13 ≤ (PSet n).card := by decide +kernel
theorem card_PSet_202 : ∀ n ≤ 300, 202 ≤ n → 18 ≤ (PSet n).card := by decide +kernel

/-- **4.3.** -/
theorem alt_4_3 : Alt_4_3 := by
  refine ⟨fun b hb n h1 h2 ↦ pTable_check b hb n ?_ h1 h2, fun n h1 h2 ↦ card_PSet_71 n h2 h1,
    fun n h1 h2 ↦ card_PSet_107 n h2 h1, fun n h1 h2 ↦ card_PSet_127 n h2 h1,
    fun n h1 h2 ↦ card_PSet_202 n h2 h1⟩
  have : ∀ b ∈ pTable, b.2.1 ≤ 70 := by decide
  exact h2.trans (this b hb)

/-- `|P| = π(n) - π(n/2)`. -/
theorem card_PSet_add (n : ℕ) : (PSet n).card + Nat.primeCounting (n / 2) = Nat.primeCounting n := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_PSet, mem_filter, mem_range]
    constructor
    · rintro (h | h)
      · exact ⟨by omega, h.1⟩
      · exact ⟨by omega, h.2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : n < 2 * p
      · exact .inl ⟨h2, by omega, h⟩
      · exact .inr ⟨by omega, h2⟩
  · rw [disjoint_left]
    intro p h1 h2
    have h3 := mem_PSet.1 h1
    simp only [mem_filter, mem_range] at h2
    omega

/-- **4.3**, the last line. -/
theorem alt_4_3_large : Alt_4_3_large := by
  intro hRS n hn
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hRS ((n : ℝ) / 2) (by linarith)
  have h1 : ⌊2 * ((n : ℝ) / 2)⌋₊ = n := by rw [mul_div_cancel₀ _ two_ne_zero, Nat.floor_natCast]
  have h2 : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
    have := Nat.floor_div_eq_div (K := ℝ) n 2
    simpa using this
  rw [h1, h2, ← card_PSet_add n] at h
  push_cast at h
  have h3 : 3 * ((n : ℝ) / 2) / (5 * Real.log (n / 2)) = 0.3 * n / Real.log (n / 2) := by
    rw [mul_comm (5 : ℝ), ← div_div, div_right_comm]
    congr 1; ring
  rw [h3] at h
  linarith

/-- For `n ≥ 300`: `|P| > max(8, 0.75 √n + 2.75)`. The logarithm is bounded by its tangent. -/
theorem card_PSet_gt (hRS : Ext_RosserSchoenfeld) {n : ℕ} (hn : 300 ≤ n) :
    max 8 (0.75 * Real.sqrt n + 2.75) < ((PSet n).card : ℝ) := by
  refine lt_of_le_of_lt ?_ (alt_4_3_large hRS n hn)
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  set w := Real.sqrt (Real.sqrt n) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hw4 : w ^ 4 = n := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, Real.sq_sqrt (by linarith)]
  have hwl : 4.16 ≤ w := by
    by_contra h
    push_neg at h
    have h1 : w ^ 4 ≤ 4.16 ^ 4 := pow_le_pow_left₀ hw0 h.le 4
    rw [hw4] at h1
    norm_num at h1; linarith
  have hlog : Real.log ((n : ℝ) / 2) ≤ w + 0.8521 := by
    rw [Real.log_div (by linarith) two_ne_zero, ← hw4, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < w / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      at h1
    have h2 := Real.log_two_lt_d9
    push_cast at h1 ⊢
    linarith
  have hpos : 0 < Real.log ((n : ℝ) / 2) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hpos]
  have hm : 0 ≤ max 8 (0.75 * Real.sqrt n + 2.75) := le_trans (by norm_num) (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left hlog hm).trans ?_
  rw [max_mul_of_nonneg _ _ (by linarith), ← hw2, ← hw4]
  obtain ⟨v, hv, hwv⟩ : ∃ v : ℝ, 0 ≤ v ∧ w = 4.16 + v := ⟨w - 4.16, by linarith, by ring⟩
  rw [hwv]
  refine max_le ?_ ?_
  · nlinarith [pow_nonneg hv 2, pow_nonneg hv 3, pow_nonneg hv 4]
  · nlinarith [pow_nonneg hv 2, pow_nonneg hv 3, pow_nonneg hv 4]

theorem three_le_card_PSet (hRS : Ext_RosserSchoenfeld) {n : ℕ} (hn : 71 ≤ n) :
    9 ≤ (PSet n).card := by
  rcases Nat.lt_or_ge n 300 with h | h
  · rcases Nat.lt_or_ge 106 n with h1 | h1
    · rcases Nat.lt_or_ge 126 n with h2 | h2
      · rcases Nat.lt_or_ge 201 n with h3 | h3
        · have := card_PSet_202 n (by omega) (by omega); omega
        · have := card_PSet_127 n (by omega) (by omega); omega
      · have := card_PSet_107 n (by omega) (by omega); omega
    · exact (card_PSet_71 n h1 hn).1
  · have h1 := (le_max_left _ _).trans_lt (card_PSet_gt hRS h)
    have : 8 < (PSet n).card := by exact_mod_cast h1
    exact this

/-- `|P| ≥ 2` for `n ≥ 13`, and `|P| ≥ 3` for `n ≥ 19`. -/
theorem card_PSet_small : ∀ n ≤ 70, 13 ≤ n → 2 ≤ (PSet n).card ∧ (19 ≤ n → 3 ≤ (PSet n).card) := by
  decide +kernel

theorem card_PSet_ge (hRS : Ext_RosserSchoenfeld) {n : ℕ} (hn : 13 ≤ n) :
    2 ≤ (PSet n).card ∧ (19 ≤ n → 3 ≤ (PSet n).card) := by
  rcases Nat.lt_or_ge 70 n with h | h
  · have := three_le_card_PSet hRS h
    exact ⟨by omega, fun _ ↦ by omega⟩
  · exact card_PSet_small n h hn

/-- There is a largest prime `≤ n`. -/
theorem exists_max_prime {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p := by
  refine ⟨Nat.findGreatest Nat.Prime n, Nat.findGreatest_spec hn Nat.prime_two,
    Nat.findGreatest_le n, fun r h1 h2 ↦ Nat.le_findGreatest h2 h1⟩

theorem sporadic_check : ∀ s : SporadicName, sporadicOrder s ∣ Nat.factorial 71 ∧
    ∀ n < 142, 13 ≤ n → (∀ p ∈ PSet n, p ∣ sporadicOrder s) →
      ¬ sporadicOrder s ∣ n.factorial / 2 := by
  intro s
  cases s <;> decide +kernel

/-- **4.8.** -/
theorem alt_4_8 : Alt_4_8 := by
  intro n hn
  refine ⟨fun s hs hP ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := sporadic_check s
    rcases Nat.lt_or_ge n 142 with h | h
    · exact h2 n h hn hP hs
    · obtain ⟨p, hp, hpn, hmax⟩ := exists_max_prime (show 2 ≤ n by omega)
      have h3 := mem_PSet_of_max (by omega) hp hpn hmax
      have h4 := hp.dvd_factorial.1 ((hP p h3).trans h1)
      have := (mem_PSet.1 h3).2.2
      omega
  · have h1 : ∀ p : ℕ, p.Prime → p ∣ lieOrder .tits → p ≤ 13 ∧ p ≠ 11 := by
      intro p hp hd
      refine ⟨hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (n := 2) (hd.trans (by decide +kernel))), ?_⟩
      rintro rfl
      exact absurd hd (by decide +kernel)
    rcases Nat.lt_or_ge n 22 with h | h
    · have h11 : 11 ∈ PSet n := mem_PSet.2 ⟨by norm_num, by omega, by omega⟩
      exact (h1 11 (by norm_num) (hP 11 h11)).2 rfl
    · obtain ⟨p, hp, hpn, hmax⟩ := exists_max_prime (show 2 ≤ n by omega)
      have h3 := mem_PSet_of_max (by omega) hp hpn hmax
      have := (h1 p hp (hP p h3)).1
      have := hmax 17 (by norm_num) (by omega)
      omega

end Kourovka.Blueprint
