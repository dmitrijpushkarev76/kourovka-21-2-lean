import KourovkaLean.Item3.Rest

/-!
# Item 3: 5.1, 5.2, the basic inputs of Supplement H′, and TEXT M 2.8
-/

namespace Kourovka.Item3

open Finset

theorem alternating : Alternating := by
  have a1 : ∀ p m : ℕ, p.Prime → p ≠ 2 → 1 ≤ m →
      padicValNat p m.factorial * (p - 1) ≤ m - 1 := by
    intro p m hp _ hm
    have := Fact.mk hp
    exact factorial_val m hm
  refine ⟨a1, fun p m hp hp2 hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, by norm_num [Nat.factorial]⟩
  · have h1 := a1 p m hp hp2 hm
    have h2 : 2 ≤ p - 1 := by have := hp.two_le; omega
    have h3 := Nat.mul_le_mul_left (padicValNat p m.factorial) h2
    omega
  · have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have k : (3 : ℝ) ^ (1.2 * ((m : ℝ) - 1)) < 3.74 ^ (m - 1) := by
      rw [← hm', Real.rpow_mul (by norm_num), Real.rpow_natCast]
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      have h1 : ((3 : ℝ) ^ (1.2 : ℝ)) ^ 5 < 3.74 ^ 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1.2 : ℝ) * ((5 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h1
    refine ⟨lt_of_le_of_lt ?_ k, k⟩
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [← hm']; nlinarith
  · induction m, hm using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ m hm ih =>
      have e : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [e, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have h1 : (3.74 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have : (21 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast; linarith
      calc (3.74 : ℝ) ^ (m - 1) * 3.74 ≤ (m.factorial : ℝ) / 2 * ((m + 1 : ℕ) : ℝ) := by gcongr
        _ = _ := by ring

theorem val_three {N a k : ℕ} (h : N = 3 ^ a * k) (hk : ¬ 3 ∣ k) : padicValNat 3 N = a := by
  have := Fact.mk Nat.prime_three
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
  rw [Nat.padicValNat_def, h]
  refine multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _) fun h1 ↦ hk ?_
  rw [pow_succ] at h1
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h1

theorem sporadic : Sporadic := by
  refine ⟨⟨val_three (k := 90745943887872000 / 3 ^ 10) (by norm_num) (by norm_num),
    val_three (k := 4089470473293004800 / 3 ^ 13) (by norm_num) (by norm_num),
    val_three (k := 4154781481226426191177580544000000 / 3 ^ 13) (by norm_num) (by norm_num),
    val_three (k := 1255205709190661721292800 / 3 ^ 16) (by norm_num) (by norm_num),
    val_three (k := 808017424794512875886459904961710757005754368000000000 / 3 ^ 20)
      (by norm_num) (by norm_num)⟩, fun n f hn hf ↦ ?_, by norm_num, fun n f hn hf ↦ ?_,
    by norm_num⟩
  · obtain ⟨t, ht⟩ : ∃ t, t = n * (n - 1) / 2 := ⟨_, rfl⟩
    have h5 : n = 5 → t = 10 := by rintro rfl; rw [ht]
    have h6 : n = 6 → t = 15 := by rintro rfl; rw [ht]
    have h7 : 7 ≤ n → 21 ≤ t := fun h ↦ by
      rw [ht]
      refine half_ge ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp only [show m + 7 - 1 = m + 6 by omega]; nlinarith
    rw [← ht]
    have h8 : n = 5 ∨ n = 6 ∨ 7 ≤ n := by omega
    rcases h8 with h | h | h
    · rw [h5 h]; omega
    · rw [h6 h]; omega
    · have h9 : 21 ≤ f * t := (h7 h).trans (Nat.le_mul_of_pos_left _ hf)
      omega
  · have h8 : n = 4 ∨ 5 ≤ n := by omega
    rcases h8 with rfl | h
    · omega
    · have h9 : 25 ≤ f * n ^ 2 := by nlinarith
      omega

theorem prod_sub_one_le {q : ℝ} (hq : 2 ≤ q) (s : Finset ℕ) :
    ∏ i ∈ s, (q ^ (2 * i) - 1) ≤ q ^ ∑ i ∈ s, 2 * i ∧ 0 ≤ ∏ i ∈ s, (q ^ (2 * i) - 1) := by
  have h1 : ∀ i ∈ s, 0 ≤ q ^ (2 * i) - 1 := fun i _ ↦
    sub_nonneg.2 (one_le_pow₀ (by linarith))
  refine ⟨?_, prod_nonneg h1⟩
  rw [← prod_pow_eq_pow_sum]
  gcongr ∏ i ∈ s, ?_ with i hi
  · exact h1
  · linarith

theorem sum_two_mul (m : ℕ) : ∑ i ∈ Icc 1 m, 2 * i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ ℓ ih => rw [sum_Icc_succ_top (by omega), ih]; ring

theorem suppH_basic : SuppH_basic := by
  refine ⟨fun n q _ hq ↦ ?_, fun n hn ↦ ?_⟩
  · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    obtain ⟨h1, h2⟩ := prod_sub_one_le hq' (Icc 1 n)
    rw [sum_two_mul] at h1
    have h3 : (q : ℝ) ^ (2 * n ^ 2 + n) = (q : ℝ) ^ n ^ 2 * (q : ℝ) ^ (n * (n + 1)) := by
      rw [← pow_add]; congr 1; ring
    have h4 : (0 : ℝ) < (q : ℝ) ^ (2 * n ^ 2 + n) := by positivity
    calc _ ≤ (q : ℝ) ^ n ^ 2 * (q : ℝ) ^ (n * (n + 1)) / 2 := by gcongr
      _ < _ := by rw [← h3]; linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · intro h
      have h1 : (4 : ℝ) ≤ n := by nlinarith
      exact_mod_cast h1
    · intro h
      have h1 : (4 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith

/-! ### TEXT M, 2.8 -/

theorem m28_untwisted : M28_untwisted := by
  intro w N ds hw hne hds
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have h1 : 0 ≤ (ds.map fun d ↦ (w : ℝ) ^ d - 1).prod ∧
      (ds.map fun d ↦ (w : ℝ) ^ d - 1).prod ≤ (w : ℝ) ^ ds.sum ∧
      (ds ≠ [] → (ds.map fun d ↦ (w : ℝ) ^ d - 1).prod < (w : ℝ) ^ ds.sum) := by
    clear hne hds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨i1, i2, -⟩ := ih
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      have h2 : (1 : ℝ) ≤ (w : ℝ) ^ d := one_le_pow₀ (by linarith)
      have h3 : (0 : ℝ) < (w : ℝ) ^ ds.sum := by positivity
      have h4 : ((w : ℝ) ^ d - 1) * (ds.map fun d ↦ (w : ℝ) ^ d - 1).prod <
          (w : ℝ) ^ d * (w : ℝ) ^ ds.sum := by nlinarith
      exact ⟨mul_nonneg (by linarith) i1, h4.le, fun _ ↦ h4⟩
  rw [pow_add]
  exact mul_lt_mul_of_pos_left (h1.2.2 hne) (by positivity)

theorem exp_sixth : Real.exp (1 / 6) < 2 := by
  have h1 : Real.exp (1 / 6) ^ 6 < 2 ^ 6 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    have := Real.exp_one_lt_d9
    linarith
  exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) h1

/-- `Σ_{3 ≤ j ≤ n, j odd} 2^{-j} < 1/6`. -/
theorem odd_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ (Icc 3 n).filter Odd, 1 / (2 : ℝ) ^ j ≤
      1 / 6 - (if Odd n then 1 / 3 else 2 / 3) * (1 / 2 ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hb : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have h3 : 1 / (2 : ℝ) ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    by_cases h : Odd n
    · have h1 : ¬ Odd (n + 1) := by
        rw [Nat.not_odd_iff_even]; exact h.add_one
      have h2 : (Icc 3 (n + 1)).filter Odd = (Icc 3 n).filter Odd := by
        ext j
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩
          refine ⟨⟨a, ?_⟩, c⟩
          by_contra h4
          have : j = n + 1 := by omega
          exact h1 (this ▸ c)
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c⟩
      simp only [h, h1, ite_true, ite_false] at ih ⊢
      rw [h2, h3]; linarith
    · have h1 : Odd (n + 1) := (Nat.not_odd_iff_even.1 h).add_one
      have hn2 : 2 ≤ n := by
        by_contra h4
        have : n = 1 := by omega
        exact h (this ▸ odd_one)
      have h2 : (Icc 3 (n + 1)).filter Odd = insert (n + 1) ((Icc 3 n).filter Odd) := by
        ext j
        simp only [mem_filter, mem_Icc, mem_insert]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩
          by_cases h4 : j = n + 1
          · exact .inl h4
          · exact .inr ⟨⟨a, by omega⟩, c⟩
        · rintro (rfl | ⟨⟨a, b⟩, c⟩)
          · exact ⟨⟨by omega, le_rfl⟩, h1⟩
          · exact ⟨⟨a, by omega⟩, c⟩
      simp only [h, h1, ite_true, ite_false] at ih ⊢
      rw [h2, sum_insert (by simp), h3]; linarith

theorem odd_prod {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    ∏ j ∈ (Icc 3 n).filter Odd, (1 + 1 / (w : ℝ) ^ j) < Real.exp (1 / 6) := by
  have h1 : ∑ j ∈ (Icc 3 n).filter Odd, 1 / (2 : ℝ) ^ j < 1 / 6 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · refine (odd_sum n hn).trans_lt ?_
      have : (0 : ℝ) < 1 / 2 ^ n := by positivity
      split_ifs <;> linarith
  refine lt_of_le_of_lt ?_ (Real.exp_lt_exp.2 h1)
  rw [Real.exp_sum]
  gcongr ∏ j ∈ _, ?_ with j hj
  have h2 := inv_pow_le (i := j) hw
  have h3 := Real.add_one_le_exp (1 / (2 : ℝ) ^ j)
  linarith

theorem m28_factors : M28_factors := by
  refine ⟨fun w n hw ↦ odd_prod hw n, exp_sixth, fun w hw ↦ ?_⟩
  have h0 : 0 < w := by linarith
  have key : ∀ n : ℕ, 1 / w ^ n ≤ 1 / 2 ^ n := fun n ↦
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hw n)
  have pos : ∀ n : ℕ, 0 < 1 / w ^ n := fun n ↦ by positivity
  have two : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 3 ≤ a → (1 + 1 / w ^ a) * (1 + 1 / w ^ b) < 2 := by
    intro a b _ hb ha
    have h1 : 1 / w ^ a ≤ 1 / 8 := (key a).trans (by
      have : (2 : ℝ) ^ 3 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h2 : 1 / w ^ b ≤ 1 / 2 := (key b).trans (by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    nlinarith [pos a, pos b]
  refine ⟨?_, two 5 9 (by norm_num) (by norm_num) (by norm_num),
    two 3 6 (by norm_num) (by norm_num) (by norm_num), fun n hn ↦ ?_, ?_, ?_⟩
  · have h4 := key 4
    have h8 := key 8
    norm_num at h4 h8 ⊢
    linarith
  · have h1 : 1 / w ^ n ≤ 1 / 2 := (key n).trans (by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith
  · rw [show (1 + 1 / w ^ 2) * (1 - 1 / w) = 1 - (w ^ 2 - w + 1) / w ^ 3 by field_simp; ring]
    have : 0 < (w ^ 2 - w + 1) / w ^ 3 := div_pos (by nlinarith) (by positivity)
    linarith
  · rw [show (1 + 1 / w ^ 3) * (1 - 1 / w) = 1 - (w ^ 3 - w + 1) / w ^ 4 by field_simp; ring]
    have : 0 < (w ^ 3 - w + 1) / w ^ 4 :=
      div_pos (by nlinarith [mul_pos h0 h0, mul_nonneg h0.le (sq_nonneg (w - 1))]) (by positivity)
    linarith

theorem sum_from_two (n : ℕ) (hn : 1 ≤ n) : n * (n - 1) / 2 + ∑ i ∈ Icc 2 n, i = n ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := degreeSums.1 m
  have h1 : (m + 1) * (m + 1 - 1) = m * (m + 1) := by rw [Nat.add_sub_cancel]; ring
  rw [h1, h]
  have : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
  omega

theorem m28_PSU : M28_PSU := by
  intro w n hw hn
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  constructor
  · have h1 : ∏ i ∈ Icc 2 n, ((w : ℝ) ^ i - (-1) ^ i) =
        (w : ℝ) ^ (∑ i ∈ Icc 2 n, i) * ∏ i ∈ Icc 2 n, (1 - (-1) ^ i / (w : ℝ) ^ i) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      field_simp
    rw [h1, ← mul_assoc, ← pow_add, sum_from_two n (by omega)]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ (odd_prod hw n)) (by positivity)
    -- drop the even factors, which are at most 1
    have h2 : (Icc 3 n).filter Odd = (Icc 2 n).filter Odd := by
      ext j
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by omega, b⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨⟨?_, b⟩, c⟩
        obtain ⟨k, hk⟩ := c; omega
    rw [h2, prod_filter]
    gcongr ∏ i ∈ _, ?_ with i hi
    · intro i hi
      have h3 : 1 / (w : ℝ) ^ i ≤ 1 := (inv_pow_le hw).trans (half_pow_le_one i)
      have h4 : (0 : ℝ) < 1 / (w : ℝ) ^ i := by positivity
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h]
      · linarith
      · rw [neg_div]; linarith
    · have h4 : (0 : ℝ) < 1 / (w : ℝ) ^ i := by positivity
      split_ifs with h
      · rw [h.neg_one_pow, neg_div]; linarith
      · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow]; linarith
  · have h1 : n ^ 2 = (n ^ 2 - 1) + 1 := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    conv_rhs => rw [h1, pow_succ]
    refine mul_lt_mul_of_pos_left (exp_sixth.trans_le hw') (by positivity)

theorem m28_POmegaMinus : M28_POmegaMinus := by
  intro w n hw hn
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  obtain ⟨h1, h2⟩ := prod_sub_one_le hw' (Icc 1 (n - 1))
  rw [sum_two_mul] at h1
  have h3 : (w : ℝ) ^ n + 1 < w * (w : ℝ) ^ n := by
    have : (2 : ℝ) ≤ (w : ℝ) ^ n := hw'.trans (le_self_pow₀ (by linarith) (by omega))
    nlinarith
  have h4 : n * (2 * n - 1) + 1 = n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring
  rw [h4, pow_add, pow_add, pow_succ' (w : ℝ) n]
  calc _ ≤ (w : ℝ) ^ (n * (n - 1)) * ((w : ℝ) ^ n + 1) * (w : ℝ) ^ ((n - 1) * (n - 1 + 1)) := by
        gcongr
    _ < _ := by gcongr

set_option maxRecDepth 4000 in
theorem m28_exceptional : M28_exceptional := by
  intro w hw
  have hx : (2 : ℝ) ≤ w := by exact_mod_cast hw
  generalize (w : ℝ) = x at hx
  have h0 : 0 < x := by linarith
  have pos : ∀ k : ℕ, 0 ≤ x ^ k - 1 := fun k ↦ sub_nonneg.2 (one_le_pow₀ (by linarith))
  have le : ∀ k : ℕ, x ^ k - 1 ≤ x ^ k := fun k ↦ by linarith
  have up := add_one_le hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ x ^ 36 * x ^ 12 * ((1 + 1 / 2 ^ 9) * x ^ 9) * x ^ 8 * x ^ 6 *
          ((1 + 1 / 2 ^ 5) * x ^ 5) * x ^ 2 := by
          have p12 := pos 12; have p8 := pos 8; have p6 := pos 6; have p2 := pos 2
          have l12 := le 12; have l8 := le 8; have l6 := le 6; have l2 := le 2
          have u9 := up 9; have u5 := up 5
          generalize x ^ 12 - 1 = a at *
          generalize x ^ 8 - 1 = b at *
          generalize x ^ 6 - 1 = c at *
          generalize x ^ 2 - 1 = d at *
          gcongr
      _ = ((1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 5)) * x ^ 78 := by ring
      _ < 2 * x ^ 78 := by gcongr; norm_num
      _ ≤ x * x ^ 78 := by gcongr
      _ = x ^ 79 := by ring
  · have h1 : x ^ 8 + x ^ 4 + 1 ≤ (1 + 1 / 2) * x ^ 8 := by
      have h2 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
      nlinarith
    calc _ ≤ x ^ 12 * ((1 + 1 / 2) * x ^ 8) * x ^ 6 * x ^ 2 := by
          have p6 := pos 6; have p2 := pos 2; have l6 := le 6; have l2 := le 2
          generalize x ^ 6 - 1 = c at *
          generalize x ^ 2 - 1 = d at *
          gcongr
      _ = (1 + 1 / 2) * x ^ 28 := by ring
      _ < 2 * x ^ 28 := by gcongr; norm_num
      _ ≤ x * x ^ 28 := by gcongr
      _ = x ^ 29 := by ring
  · have h1 : (x ^ 2 + 1) * (x - 1) < x ^ 3 := by nlinarith
    calc _ = x ^ 2 * ((x ^ 2 + 1) * (x - 1)) := by ring
      _ < x ^ 2 * x ^ 3 := by gcongr
      _ = x ^ 5 := by ring
  · have h1 : (x ^ 3 + 1) * (x - 1) < x ^ 4 := by nlinarith [pow_pos h0 3, pow_pos h0 2]
    calc _ = x ^ 3 * ((x ^ 3 + 1) * (x - 1)) := by ring
      _ < x ^ 3 * x ^ 4 := by gcongr
      _ = x ^ 7 := by ring
  · calc _ ≤ x ^ 12 * ((1 + 1 / 2 ^ 6) * x ^ 6) * x ^ 4 * ((1 + 1 / 2 ^ 3) * x ^ 3) * x := by
          have p4 := pos 4; have l4 := le 4; have u6 := up 6; have u3 := up 3
          have p1 : 0 ≤ x - 1 := by linarith
          have l1 : x - 1 ≤ x := by linarith
          generalize x ^ 4 - 1 = a at *
          generalize x - 1 = b at *
          gcongr
      _ = ((1 + 1 / 2 ^ 6) * (1 + 1 / 2 ^ 3)) * x ^ 26 := by ring
      _ < 2 * x ^ 26 := by gcongr; norm_num
      _ ≤ x * x ^ 26 := by gcongr
      _ = x ^ 27 := by ring

theorem m28_degrees : M28_degrees := by
  refine ⟨fun n hn ↦ sum_from_two n (by omega), fun n hn ↦ ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  rw [sum_two_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  ring

end Kourovka.Item3
