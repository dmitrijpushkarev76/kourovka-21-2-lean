import KourovkaLean.TrackA.AltFourP

/-!
# Vol. II, Part II, 4.4: `T` of Lie type, `n ≥ 71`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

/-- `N ≤ n - 2`, and `2N ≤ n - 1` unless `q = 2`. -/
theorem lieN_le {n : ℕ} (hn : 5 ≤ n) (d : LieTypeIndex) (hd : d.Valid)
    (hdv : lieOrder d ∣ n.factorial / 2) :
    lieN d ≤ n - 2 ∧ (n ≤ 2 * lieN d → d.fieldOrder = 2) := by
  obtain ⟨-, -, h⟩ := alt_2_1 d hd
  obtain ⟨h1, h2⟩ := h n (by omega) hdv
  have ha := fieldExponent_pos d
  have hr := d.characteristic_prime.two_le
  have h3 : lieN d ≤ d.fieldExponent * lieN d := Nat.le_mul_of_pos_left _ ha
  have key : n ≤ 2 * lieN d → d.characteristic = 2 := by
    intro h
    by_contra hne
    have : 2 * (d.fieldExponent * lieN d) ≤ (d.characteristic - 1) * (d.fieldExponent * lieN d) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · by_cases h : n ≤ 2 * lieN d
    · exact h3.trans (h2 (key h))
    · omega
  · intro h
    have hr2 := key h
    have h4 := h2 hr2
    have h5 : d.fieldExponent = 1 := by
      by_contra hne
      have : 2 * lieN d ≤ d.fieldExponent * lieN d := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [d.fieldOrder_eq_characteristic_pow, hr2, h5, pow_one]

/-- The bounds on `f(T)` in terms of `N`. -/
theorem fBound_cases (d : LieTypeIndex) (hd : d.Valid) (ht : d ≠ .tits) : fBound d ≤ 8 ∨
    (∃ m, 2 * lieN d = m * (m + 1) ∧ 2 * fBound d ≤ m + 2) ∨
    (∃ l, lieN d = l ^ 2 ∧ 4 * fBound d ≤ 3 * l + 5) ∨
    ∃ l, 4 ≤ l ∧ lieN d = l * (l - 1) ∧ 4 * fBound d ≤ 3 * l + 8 ∧
      ∃ q, d = .D l q ∨ d = .twistedD l q := by
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have even : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  cases d with
  | A n q =>
    by_cases hn : n = 1
    · subst hn
      left; exact (show fBound (.A 1 q) = 2 from rfl).le.trans (by norm_num)
    · right; left
      exact ⟨n, even n, by rw [(fBound_A n (by omega) q).1]; omega⟩
  | twistedA n q =>
    right; left
    exact ⟨n, even n, by rw [(fBound_A n (by omega) q).2]; omega⟩
  | B l q => right; right; left; exact ⟨l, rfl, (fBound_B l q).1⟩
  | C l q => right; right; left; exact ⟨l, rfl, (fBound_B l q).2⟩
  | D l q => right; right; right; exact ⟨l, hs, rfl, (fBound_D l q).1, q, .inl rfl⟩
  | twistedD l q => right; right; right; exact ⟨l, hs, rfl, (fBound_D l q).2, q, .inr rfl⟩
  | G2 q => left; exact (show fBound (.G2 q) = 2 from rfl).le.trans (by norm_num)
  | trialityD4 q => left; exact (show fBound (.trialityD4 q) = 1 from rfl).le.trans (by norm_num)
  | F4 q => left; exact (show fBound (.F4 q) = 2 from rfl).le.trans (by norm_num)
  | E6 q => left; exact (show fBound (.E6 q) = 4 from rfl).le.trans (by norm_num)
  | twistedE6 q => left; exact (show fBound (.twistedE6 q) = 4 from rfl).le.trans (by norm_num)
  | E7 q => left; exact (show fBound (.E7 q) = 8 from rfl).le
  | E8 q => left; exact (show fBound (.E8 q) = 8 from rfl).le
  | suzuki m => left; exact (show fBound (.suzuki m) = 3 from rfl).le.trans (by norm_num)
  | reeG2 m => left; exact (show fBound (.reeG2 m) = 4 from rfl).le.trans (by norm_num)
  | reeF4 m => left; exact (show fBound (.reeF4 m) = 3 from rfl).le.trans (by norm_num)
  | tits => exact absurd rfl ht

theorem mul_succ_lt {m M K : ℕ} (h : m * (m + 1) ≤ K) (h2 : K < M * (M + 1)) : m < M := by
  by_contra h3
  have := Nat.mul_le_mul (not_lt.1 h3) (Nat.add_le_add_right (not_lt.1 h3) 1)
  omega

theorem sq_lt_of {m M K : ℕ} (h : m ^ 2 ≤ K) (h2 : K < M ^ 2) : m < M :=
  lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (h.trans_lt h2)

/-- **4.4**, the numbers. -/
theorem alt_4_4_num : Alt_4_4_num := by
  intro hRS n hn d hd ht hdv
  obtain ⟨hN, hq⟩ := lieN_le (by omega) d hd hdv
  have hf := fBound_cases d hd ht
  have large : 300 ≤ n → (fBound d : ℝ) ≤ max 8 (0.75 * Real.sqrt n + 2.75) := by
    intro h300
    have hNr : (lieN d : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : lieN d + 2 ≤ n)
    set s := Real.sqrt n with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    rcases hf with h | ⟨m, h1, h2⟩ | ⟨l, h1, h2⟩ | ⟨l, h0, h1, h2, -⟩
    · exact le_max_of_le_left (by exact_mod_cast h)
    · refine le_max_of_le_right ?_
      have h1' : 2 * (lieN d : ℝ) = m * (m + 1) := by exact_mod_cast h1
      have h2' : 2 * (fBound d : ℝ) ≤ m + 2 := by exact_mod_cast h2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : (m : ℝ) ≤ 1.5 * s + 3.5 := by
        by_contra h
        push_neg at h
        nlinarith
      linarith
    · refine le_max_of_le_right ?_
      have h1' : (lieN d : ℝ) = l ^ 2 := by exact_mod_cast h1
      have h2' : 4 * (fBound d : ℝ) ≤ 3 * l + 5 := by exact_mod_cast h2
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have : (l : ℝ) ≤ s := by
        by_contra h
        push_neg at h
        nlinarith
      linarith
    · refine le_max_of_le_right ?_
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      have h1' : (lieN d : ℝ) = (k + 1) * k := by exact_mod_cast h1
      have h2' : 4 * (fBound d : ℝ) ≤ 3 * (k + 1) + 8 := by exact_mod_cast h2
      have hl0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (k : ℝ) ≤ s := by
        by_contra h
        push_neg at h
        nlinarith
      linarith
  refine ⟨large, ?_⟩
  rcases Nat.lt_or_ge n 300 with h300 | h300
  swap
  · left
    exact_mod_cast (large h300).trans_lt (card_PSet_gt hRS h300)
  -- `71 ≤ n < 300`
  have tier : (n ≤ 106 ∧ 9 ≤ (PSet n).card) ∨ (n ≤ 126 ∧ 12 ≤ (PSet n).card) ∨
      (n ≤ 201 ∧ 13 ≤ (PSet n).card) ∨ (n ≤ 300 ∧ 18 ≤ (PSet n).card) := by
    rcases Nat.lt_or_ge 106 n with h1 | h1
    · rcases Nat.lt_or_ge 126 n with h2 | h2
      · rcases Nat.lt_or_ge 201 n with h3 | h3
        · exact .inr (.inr (.inr ⟨by omega, card_PSet_202 n (by omega) (by omega)⟩))
        · exact .inr (.inr (.inl ⟨h3, card_PSet_127 n (by omega) (by omega)⟩))
      · exact .inr (.inl ⟨h2, card_PSet_107 n (by omega) (by omega)⟩)
    · exact .inl ⟨h1, (card_PSet_71 n h1 hn).1⟩
  rcases hf with h | ⟨m, h1, h2⟩ | ⟨l, h1, h2⟩ | ⟨l, h0, h1, h2, q, hD⟩
  · left; omega
  · left
    rcases tier with t | t | t | t
    · have := mul_succ_lt (m := m) (M := 14) (K := 208) (by omega) (by norm_num); omega
    · have := mul_succ_lt (m := m) (M := 16) (K := 248) (by omega) (by norm_num); omega
    · have := mul_succ_lt (m := m) (M := 20) (K := 398) (by omega) (by norm_num); omega
    · have := mul_succ_lt (m := m) (M := 24) (K := 596) (by omega) (by norm_num); omega
  · left
    rcases tier with t | t | t | t
    · have := sq_lt_of (m := l) (M := 11) (K := 104) (by omega) (by norm_num); omega
    · have := sq_lt_of (m := l) (M := 12) (K := 124) (by omega) (by norm_num); omega
    · have := sq_lt_of (m := l) (M := 15) (K := 199) (by omega) (by norm_num); omega
    · have := sq_lt_of (m := l) (M := 18) (K := 298) (by omega) (by norm_num); omega
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_comm] at h1
    rcases tier with t | t | t | t
    · have h3 := mul_succ_lt (m := k) (M := 10) (K := 104) (by omega) (by norm_num)
      by_cases hk : k = 9
      · subst hk
        by_cases h9 : (PSet n).card = 9
        · right
          have h4 := (card_PSet_71 n t.1 hn).2 h9
          simp only [mem_insert, mem_singleton] at h4
          exact ⟨by omega, by omega, hq (by omega), q, hD⟩
        · left; omega
      · left; omega
    · left; have := mul_succ_lt (m := k) (M := 11) (K := 124) (by omega) (by norm_num); omega
    · left; have := mul_succ_lt (m := k) (M := 14) (K := 199) (by omega) (by norm_num); omega
    · left; have := mul_succ_lt (m := k) (M := 17) (K := 298) (by omega) (by norm_num); omega

theorem order_two_53 : orderOf ((2 : ℕ) : ZMod 53) = 52 := by
  change orderOf (2 : ZMod 53) = 52
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  · intro p hp hpd
    have : p ∈ (52 : ℕ).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, by norm_num⟩
    have h : (52 : ℕ).primeFactors = {2, 13} := by decide +kernel
    rw [h] at this; simp at this
    rcases this with rfl | rfl <;> decide +kernel

/-- **4.4.** -/
theorem alt_4_4 : Alt_4_4 := by
  intro hO hQ hB hCT hD hRS n hn d hd hc
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  have h9 := three_le_card_PSet hRS hn
  rcases (alt_4_4_num hRS n hn d.val d.2 hd hdv).2 with h | ⟨ha, hb, hq, q, hD⟩
  · exact absurd (alt_4_2_P hO hQ hB hCT hD n (by omega) (by omega) d hd hc) (by omega)
  · have h53 : 53 ∈ PSet n := mem_PSet.2 ⟨by norm_num, by omega, by omega⟩
    have hh : ¬ d.val.UsesHalfFrobenius := by rcases hD with h | h <;> simp [h]
    have hch : (53 : ℕ) ≠ d.val.characteristic := by
      intro h
      have h1 := d.val.fieldOrder_eq_characteristic_pow
      rw [hq, ← h] at h1
      have h2 := Nat.pow_le_pow_right (show 0 < 53 by norm_num) (fieldExponent_pos d.val)
      rw [← h1] at h2
      norm_num at h2
    obtain ⟨-, he, -, -⟩ := alt_4_1 hO hQ hB n (by omega) d hh hc 53 h53 hch
    have he' := (alt_4_2 d.val d.2 hh).1 _ he
    rw [hq, order_two_53] at he'
    rcases hD with h | h <;> simp [h, expOneTable] at he'

end Kourovka.Blueprint
