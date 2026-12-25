import KourovkaLean.Item3.Statements
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TEXT C 5.3 (iv) and the table of Supplement H′
-/

namespace Kourovka.Item3

open Real

theorem log3_lt : 41 * log 3 < 65 * log 2 := by
  have h : log ((3 : ℝ) ^ 41) < log ((2 : ℝ) ^ 65) := log_lt_log (by positivity) (by norm_num)
  rwa [log_pow, log_pow] at h

theorem log3_gt : 19 * log 2 < 12 * log 3 := by
  have h : log ((2 : ℝ) ^ 19) < log ((3 : ℝ) ^ 12) := log_lt_log (by positivity) (by norm_num)
  rwa [log_pow, log_pow] at h

theorem log2_lo : 0.6931 < log 2 := by have := log_two_gt_d9; linarith
theorem log2_hi : log 2 < 0.6932 := by have := log_two_lt_d9; linarith
theorem log3_lo : 1.0974 < log 3 := by have := log3_gt; have := log2_lo; linarith
theorem log3_hi : log 3 < 1.09897 := by
  have := log3_lt; have := log_two_lt_d9; linarith

theorem log577 : -(0.8 * log 2) ≤ log 0.577 := by
  have h : log ((1 : ℝ) / 2 ^ 4) ≤ log ((0.577 : ℝ) ^ 5) :=
    log_le_log (by positivity) (by norm_num)
  rw [log_div one_ne_zero (by positivity), log_one, log_pow, log_pow] at h
  push_cast at h
  linarith

theorem log_logb_nonneg {w : ℕ} (hw : 2 ≤ w) : 0 ≤ log (logb 2 w) := by
  refine log_nonneg ?_
  rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
  exact_mod_cast hw

/-- Smaller exponents are easier. -/
theorem StarFails.mono {κ κ' D : ℝ} {w : ℕ} {B g d c : ℝ} (h : StarFails κ' D w B g d c)
    (hκ : κ ≤ κ') (hw : 2 ≤ w) (hB : 1 ≤ B) (hg : 1 ≤ g) : StarFails κ D w B g d c := by
  refine le_trans ?_ h
  have := log_logb_nonneg hw
  have := log_nonneg hB
  have := log_nonneg hg
  gcongr

/-- For `w ≥ 3`: `ln(w+1) ≤ ln w + ln(4/3)`. -/
theorem log_succ_le {w : ℕ} (hw : 3 ≤ w) : log ((w : ℝ) + 1) ≤ log w + 2 * log 2 - log 3 := by
  have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
  have h : log ((w : ℝ) + 1) ≤ log (w * 2 ^ 2 / 3) := log_le_log (by positivity) (by linarith)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow] at h
  push_cast at h
  linarith

theorem log_ge {w : ℕ} (hw : 3 ≤ w) : log 3 ≤ log w :=
  log_le_log (by positivity) (by exact_mod_cast hw)

/-- For `w ≥ 3`: `ln log₂ w ≤ ln log₂ 3 + (ln w - ln 3)/ln 3`. -/
theorem log_logb_le {w : ℕ} (hw : 3 ≤ w) :
    log (logb 2 w) ≤ 2 / 3 * log 2 + (log w - log 3) / 1.0974 := by
  have h2 := log2_lo
  have h3 := log3_lo
  have hx := log_ge hw
  have hx0 : 0 < log (w : ℝ) := by linarith
  have h20 : 0 < log 2 := by linarith
  have h30 : 0 < log 3 := by linarith
  have e : logb 2 (w : ℝ) = (log 3 / log 2) * (log w / log 3) := by
    rw [logb]; field_simp
  rw [e, log_mul (by positivity) (by positivity)]
  have h4 : log (log 3 / log 2) ≤ 2 / 3 * log 2 := by
    have h5 : log ((log 3 / log 2) ^ 3) ≤ log ((2 : ℝ) ^ 2) := by
      refine log_le_log (by positivity) ?_
      have h6 : log 3 / log 2 ≤ 65 / 41 := by
        rw [div_le_iff₀ (by linarith)]; linarith [log3_lt]
      calc (log 3 / log 2) ^ 3 ≤ (65 / 41) ^ 3 := by gcongr
        _ ≤ 2 ^ 2 := by norm_num
    rw [log_pow, log_pow] at h5
    push_cast at h5
    linarith
  have h7 : log (log w / log 3) ≤ (log w - log 3) / 1.0974 := by
    have h8 := log_le_sub_one_of_pos (show 0 < log w / log 3 by positivity)
    have h9 : log w / log 3 - 1 = (log w - log 3) / log 3 := by field_simp
    rw [h9] at h8
    refine h8.trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) h3.le
  linarith

/-- For `w ≥ 2`: `ln log₂ w ≤ (ln w - ln 2)/ln 2`. -/
theorem log_logb_le' {w : ℕ} (hw : 2 ≤ w) :
    log (logb 2 w) ≤ (log w - log 2) / 0.6931 := by
  have h2 := log2_lo
  have hx : log 2 ≤ log w := log_le_log (by positivity) (by exact_mod_cast hw)
  have h20 : 0 < log 2 := by linarith
  have hx0 : 0 < log (w : ℝ) := by linarith
  have h8 := log_le_sub_one_of_pos (show 0 < logb 2 w by rw [logb]; positivity)
  have h9 : logb 2 w - 1 = (log w - log 2) / log 2 := by rw [logb]; field_simp
  rw [h9] at h8
  exact h8.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) h2.le)

theorem one_le_B {w : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 ≤ ((w : ℝ) + 1) ^ a * 3 ^ b := by
  have h1 : 1 ≤ ((w : ℝ) + 1) ^ a := one_le_rpow (by have : (0:ℝ) ≤ w := by positivity
                                                     linarith) ha
  have h2 : 1 ≤ (3 : ℝ) ^ b := one_le_rpow (by norm_num) hb
  nlinarith

theorem log_B {w : ℕ} (a b : ℝ) :
    log (((w : ℝ) + 1) ^ a * 3 ^ b) = a * log ((w : ℝ) + 1) + b * log 3 := by
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity)]

theorem log_B2 (a b : ℝ) : log ((3 : ℝ) ^ a * 3 ^ b) = a * log 3 + b * log 3 := by
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity)]

theorem logb22 : log (logb 2 ((2 : ℕ) : ℝ)) = 0 := by
  have : logb 2 ((2 : ℕ) : ℝ) = 1 := by push_cast; exact logb_self_eq_one one_lt_two
  rw [this, log_one]

theorem log_div_577 {d : ℝ} (hd : 0 < d) : log (d / 0.577) ≤ log d + 0.8 * log 2 := by
  rw [log_div hd.ne' (by norm_num)]
  linarith [log577]

theorem rowA2 : RowA2 (12 / 5) 5 := by
  intro ℓ hℓ
  have hℓ' : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [StarFails, log_B2, logb22, log_one]
  have h1 := log_div_577 (d := 3) (by norm_num)
  have h2 := log2_lo
  have h3 := log2_hi
  have h4 := log3_hi
  push_cast
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 5 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e : (ℓ : ℝ) = s + 5 := by linarith
  rw [e]
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
    mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h2.le), mul_nonneg hs0 hs0]

theorem rowA2_four : StarFails (9 / 4) (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 2)) 2
    (3 ^ (((4 : ℕ) : ℝ)) * 3 ^ (((4 : ℕ) : ℝ) / 2)) 1 3 0.577 := by
  rw [StarFails, log_B2, logb22, log_one]
  have h1 := log_div_577 (d := 3) (by norm_num)
  have h2 := log2_lo
  have h4 := log3_hi
  have h5 := log_two_gt_d9
  push_cast
  linarith

theorem rowB2 : RowB2 (12 / 5) := by
  intro ℓ hℓ
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [StarFails, log_B2, logb22, log_one]
  have h1 := log_div_577 (d := 1) (by norm_num)
  rw [log_one] at h1
  have h2 := log2_lo
  have h3 := log2_hi
  have h4 := log3_hi
  push_cast
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 3 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e : (ℓ : ℝ) = s + 3 := by linarith
  rw [e]
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
    mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h2.le), mul_nonneg hs0 hs0]

theorem rowD2 : RowD2 (12 / 5) := by
  intro ℓ hℓ
  have h1 := log_div_577 (d := 1) (by norm_num)
  rw [log_one] at h1
  have h2 := log_two_gt_d9
  have h3 := log2_hi
  have h4 := log3_hi
  rw [StarFails, log_B2, logb22]
  split_ifs with h
  · subst h
    push_cast
    linarith
  · have hℓ' : (5 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 5 ≤ ℓ)
    rw [log_one]
    push_cast
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 5 := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by linarith
    have e : (ℓ : ℝ) = s + 5 := by linarith
    rw [e]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
      mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h2.le), mul_nonneg hs0 hs0]

theorem rowExc2 : RowExc2 (12 / 5) := by
  intro x hx
  have h1 := log_div_577 (d := 3) (by norm_num)
  have h2 := log2_lo
  have h3 := log2_hi
  have h4 := log3_hi
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [StarFails, log_B2, logb22, log_one]; push_cast; linarith)

theorem log_nat_le {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3) : log (d : ℝ) ≤ log 3 := by
  refine log_le_log ?_ ?_ <;> rcases hd with rfl | rfl | rfl <;> norm_num

theorem rowExc : RowExc (12 / 5) := by
  intro w hw x hx
  have h2 := log2_lo
  have h3 := log2_hi
  have h4 := log3_hi
  have h4' := log3_lo
  have h5 := log_succ_le hw
  have h6 := log_logb_le hw
  have h7 := log_ge hw
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = log w - log 3 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have e : log (w : ℝ) = t + log 3 := by linarith
  have h8 : (log w - log 3) / 1.0974 ≤ 0.92 * t := by
    rw [← ht, div_le_iff₀ (by norm_num)]; nlinarith
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h1 := log_div_577 (d := ((1 : ℕ) : ℝ)) (by norm_num)
    rw [Nat.cast_one, log_one] at h1
    rw [StarFails, log_B, log_one]; push_cast at *; linarith
  all_goals
    first
    | (have h1 := log_div_577 (d := ((1 : ℕ) : ℝ)) (by norm_num)
       have h9 := log_nat_le (d := 1) (by simp)
       rw [StarFails, log_B, log_one]; push_cast at *; linarith)
    | (have h1 := log_div_577 (d := ((3 : ℕ) : ℝ)) (by norm_num)
       have h9 := log_nat_le (d := 3) (by simp)
       rw [StarFails, log_B, log_one]; push_cast at *; linarith)
    | (have h1 := log_div_577 (d := ((2 : ℕ) : ℝ)) (by norm_num)
       have h9 := log_nat_le (d := 2) (by simp)
       rw [StarFails, log_B, log_one]; push_cast at *; linarith)

theorem log4 : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring

/-- Common setup for `w ≥ 3`. -/
theorem setup {w : ℕ} (hw : 3 ≤ w) : ∃ t : ℝ, 0 ≤ t ∧ log (w : ℝ) = t + log 3 ∧
    log ((w : ℝ) + 1) ≤ t + 2 * log 2 ∧ log (logb 2 w) ≤ 2 / 3 * log 2 + 0.92 * t := by
  have h5 := log_succ_le hw
  have h6 := log_logb_le hw
  have h7 := log_ge hw
  refine ⟨log w - log 3, by linarith, by ring, by linarith, h6.trans ?_⟩
  gcongr
  rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem rowRank2 : RowRank2 (12 / 5) := by
  intro w hw
  obtain ⟨t, ht, e, h5, h6⟩ := setup hw
  have h1 := log_div_577 (d := 2) (by norm_num)
  have h2 := log2_hi
  have h4 := log3_lo
  rw [StarFails, log_rpow (by positivity), log_one, e]
  linarith

theorem rowA3 : RowA3 (12 / 5) := by
  intro w hw
  obtain ⟨t, ht, e, h5, h6⟩ := setup hw
  have h1 := log_div_577 (d := 4) (by norm_num)
  rw [log4] at h1
  have h2 := log2_hi
  have h4 := log3_lo
  rw [StarFails, log_mul (by positivity) (by positivity), log_rpow (by positivity), log_one, e]
  linarith

theorem rowB : RowB (12 / 5) := by
  intro w ℓ hw hℓ
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨t, ht, e, h5, h6⟩ := setup hw
  have h1 := log_div_577 (d := 4) (by norm_num)
  rw [log4] at h1
  have h2 := log2_hi
  have h4 := log3_lo
  have h4' := log3_hi
  rw [StarFails, log_B, log_one, e]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 3 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e' : (ℓ : ℝ) = s + 3 := by linarith
  rw [e']
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ s + 3 by linarith)
  nlinarith [mul_nonneg hs0 ht, mul_nonneg (mul_nonneg hs0 hs0) ht,
    mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
    mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h4.le), mul_nonneg hs0 hs0]

theorem rowD : RowD (12 / 5) := by
  intro w ℓ hw hℓ
  have hℓ' : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨t, ht, e, h5, h6⟩ := setup hw
  have h1 := log_div_577 (d := 4) (by norm_num)
  rw [log4] at h1
  have h2 := log2_hi
  have h4 := log3_lo
  have h4' := log3_hi
  have hg : log (if ℓ = 4 then (3 : ℝ) else 1) ≤ log 3 := by
    split_ifs
    · exact le_rfl
    · rw [log_one]; linarith
  rw [StarFails, log_B, e]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 4 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e' : (ℓ : ℝ) = s + 4 := by linarith
  rw [e']
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ s + 4 by linarith)
  nlinarith [mul_nonneg hs0 ht, mul_nonneg (mul_nonneg hs0 hs0) ht,
    mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
    mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h4.le), mul_nonneg hs0 hs0]

theorem rowA : RowA (12 / 5) := by
  intro w ℓ hw hℓ
  have hℓ' : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨t, ht, e, h5, h6⟩ := setup hw
  have h1 := log_div_577 (d := (ℓ : ℝ) + 1) (by positivity)
  have h2 := log2_hi
  have h4 := log3_lo
  have h4' := log3_hi
  have h8 : log ((ℓ : ℝ) + 1) ≤ 7 / 3 * log 2 + (ℓ - 4) / 5 := by
    have h9 : log ((5 : ℝ) ^ 3) ≤ log ((2 : ℝ) ^ 7) := log_le_log (by positivity) (by norm_num)
    rw [log_pow, log_pow] at h9
    push_cast at h9
    have h10 := log_le_sub_one_of_pos (show 0 < ((ℓ : ℝ) + 1) / 5 by positivity)
    rw [log_div (by positivity) (by positivity)] at h10
    linarith
  rw [StarFails, log_B, log_one, e]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ℓ - 4 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e' : (ℓ : ℝ) = s + 4 := by linarith
  rw [e'] at h8 h1 ⊢
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ s + 4 by linarith)
  nlinarith [mul_nonneg hs0 ht, mul_nonneg (mul_nonneg hs0 hs0) ht,
    mul_nonneg hs0 (sub_nonneg.2 h2.le), mul_nonneg hs0 (sub_nonneg.2 h4.le),
    mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 h4.le), mul_nonneg hs0 hs0]

/-- Setup for `w ≥ 2`. -/
theorem setup' {w : ℕ} (hw : 2 ≤ w) : ∃ t : ℝ, 0 ≤ t ∧ log (w : ℝ) = t + log 2 ∧
    log (logb 2 w) ≤ 1.45 * t := by
  have hx : log 2 ≤ log w := log_le_log (by positivity) (by exact_mod_cast hw)
  refine ⟨log w - log 2, by linarith, by ring, (log_logb_le' hw).trans ?_⟩
  rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem row3D4 : Row3D4 (12 / 5) := by
  intro w hw
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨t, ht, e, h6⟩ := setup' hw
  have h2 := log2_lo
  have h2' := log2_hi
  have h4 := log3_hi
  have h7 : log ((w : ℝ) ^ 2 + w + 1) ≤ 2 * log w + 0.562 := by
    have h8 : log ((w : ℝ) ^ 2 + w + 1) ≤ log (w ^ 2 * (7 / 4)) :=
      log_le_log (by positivity) (by nlinarith)
    rw [log_mul (by positivity) (by positivity), log_pow] at h8
    have h9 : log ((7 / 4 : ℝ) ^ 5) ≤ log ((2 : ℝ) ^ 4 * (1 + 1 / 32)) :=
      log_le_log (by positivity) (by norm_num)
    rw [log_pow, log_mul (by positivity) (by positivity), log_pow] at h9
    have h10 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 32 by norm_num)
    push_cast at h8 h9
    linarith
  have h11 : log (1 / 0.73) ≤ 0.37 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 0.73 by norm_num)
    refine this.trans (by norm_num)
  have h12 : log (9 * ((w : ℝ) ^ 2 + w + 1) ^ 2) = 2 * log 3 + 2 * log ((w : ℝ) ^ 2 + w + 1) := by
    rw [log_mul (by positivity) (by positivity), log_pow, show (9 : ℝ) = 3 ^ 2 by norm_num,
      log_pow]
    push_cast; ring
  rw [StarFails, h12]
  rw [e] at h7 ⊢
  linarith

theorem row2F4 : Row2F4 (12 / 5) := by
  intro w hw
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨t, ht, e, h6⟩ := setup' hw
  have h2 := log2_lo
  have h4 := log3_hi
  have h7 : log ((w : ℝ) ^ 2 + 1) ≤ 2 * log w + 0.25 := by
    have h8 : log ((w : ℝ) ^ 2 + 1) ≤ log (w ^ 2 * (5 / 4)) :=
      log_le_log (by positivity) (by nlinarith)
    rw [log_mul (by positivity) (by positivity), log_pow] at h8
    have h9 := log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    push_cast at h8
    linarith
  have h11 : log (1 / 0.23) ≤ 3.4 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 0.23 by norm_num)
    refine this.trans (by norm_num)
  have h12 : log (3 * ((w : ℝ) ^ 2 + 1) ^ 2) = log 3 + 2 * log ((w : ℝ) ^ 2 + 1) := by
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  rw [StarFails, h12, log_one]
  rw [e] at h7 ⊢
  linarith

/-- **TEXT C, 5.3 (iv).** -/
theorem textC_53_iv : TextC_53_iv :=
  ⟨rowA2, rowB2, rowD2, rowExc2, rowExc, rowB, rowD, rowRank2, rowA3, rowA, row3D4, row2F4⟩

theorem one_le_B2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ (3 : ℝ) ^ a * 3 ^ b := by
  have h1 : 1 ≤ (3 : ℝ) ^ a := one_le_rpow (by norm_num) ha
  have h2 : 1 ≤ (3 : ℝ) ^ b := one_le_rpow (by norm_num) hb
  nlinarith

theorem one_le_ite (ℓ : ℕ) : (1 : ℝ) ≤ if ℓ = 4 then 3 else 1 := by split_ifs <;> norm_num

/-- **Supplement H′, 5.3 (iv).** -/
theorem suppH_53_iv : SuppH_53_iv := by
  have hκ : (9 / 4 : ℝ) ≤ 12 / 5 := by norm_num
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun x hx ↦ ?_, fun w hw x hx ↦ ?_,
    fun w ℓ hw hℓ ↦ ?_, fun w ℓ hw hℓ ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w ℓ hw hℓ ↦ ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases eq_or_lt_of_le hℓ with rfl | h
    · exact rowA2_four
    · exact (rowA2 ℓ h).mono hκ le_rfl (one_le_B2 (by positivity) (by positivity)) le_rfl
  · exact (rowB2 ℓ hℓ).mono hκ le_rfl (one_le_B2 (by positivity) (by positivity)) le_rfl
  · exact (rowD2 ℓ hℓ).mono hκ le_rfl (one_le_B2 (by positivity) (by positivity)) (one_le_ite ℓ)
  · exact (rowExc2 x hx).mono hκ le_rfl (one_le_B2 (by positivity) (by positivity)) le_rfl
  · exact (rowExc w hw x hx).mono hκ (by omega) (one_le_B (by positivity) (by positivity)) le_rfl
  · exact (rowB w ℓ hw hℓ).mono hκ (by omega) (one_le_B (by positivity) (by positivity)) le_rfl
  · exact (rowD w ℓ hw hℓ).mono hκ (by omega) (one_le_B (by positivity) (by positivity))
      (one_le_ite ℓ)
  · refine (rowRank2 w hw).mono hκ (by omega) (one_le_rpow ?_ (by norm_num)) le_rfl
    have : (0 : ℝ) ≤ w := by positivity
    linarith
  · refine (rowA3 w hw).mono hκ (by omega) ?_ le_rfl
    have h1 : 1 ≤ ((w : ℝ) + 1) ^ (3 : ℝ) := one_le_rpow (by
      have : (0 : ℝ) ≤ w := by positivity
      linarith) (by norm_num)
    linarith
  · exact (rowA w ℓ hw hℓ).mono hκ (by omega) (one_le_B (by positivity) (by positivity)) le_rfl
  · refine (row3D4 w hw).mono hκ hw ?_ (by norm_num)
    have : (0 : ℝ) ≤ w := by positivity
    nlinarith [sq_nonneg ((w : ℝ) ^ 2 + w), sq_nonneg (w : ℝ)]
  · refine (row2F4 w hw).mono hκ hw ?_ le_rfl
    nlinarith [sq_nonneg ((w : ℝ) ^ 2), sq_nonneg (w : ℝ)]

/-- Derivation of (*). -/
theorem starDerivation : StarDerivation := by
  intro κ D w B a g d c t P hκ hw hB ha hg hd hc hP h1 h2 h3
  have h4 : c * w ^ D / d < (B * a * g) ^ κ :=
    h1.trans_lt (h2.trans_le (rpow_le_rpow hP.le h3 hκ.le))
  have h5 := log_lt_log (by positivity) h4
  rw [log_div (by positivity) hd.ne', log_mul hc.ne' (by positivity), log_rpow hw,
    log_rpow (by positivity), log_mul (by positivity) hg.ne', log_mul hB.ne' ha.ne'] at h5
  rw [log_div hd.ne' hc.ne']
  linarith

end Kourovka.Item3
