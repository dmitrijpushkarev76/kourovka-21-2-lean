import KourovkaLean.Proved.StatementC1Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Statement C1: from `(**)` to an integer inequality

With `M = 2N + 1`, `a = log₂(M⁸) + 1`, `c = log₂(n⁸) + 1`: `μ = log₂ M < a/8`, `log₂ n < c/8`,
`L = log₃ M = μ log₃ 2 < (53/84) a / 8`, `log₂(6L) < 8` (as `M < 3^42`), `log₂ 0.288 > -2`. Hence
`(**)` gives `64000 f φ < 640000 + 8000 c + max(72000, 1262 a + 8000) a = bigRAux a c`.
-/

namespace Kourovka.Proved.C1

theorem logb_two_lt8 {y a : ℕ} (hy : 1 ≤ y) (h : y ^ 8 < 2 ^ a) :
    Real.logb 2 (y : ℝ) < (a : ℝ) / 8 := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : ((y : ℝ)) ^ 8 < (2 : ℝ) ^ a := by exact_mod_cast h
  have h2 : Real.logb 2 ((y : ℝ) ^ 8) < Real.logb 2 ((2 : ℝ) ^ a) :=
    Real.logb_lt_logb (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  push_cast at h2
  linarith

theorem logb_three_two_lt : Real.logb 3 2 < 53 / 84 := by
  have h2 : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) := by
    apply Real.log_lt_log
    · positivity
    · norm_num
  rw [Real.log_pow, Real.log_pow] at h2
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  push_cast at h2
  linarith

theorem logb_three_eq (y : ℝ) : Real.logb 3 y = Real.logb 2 y * Real.logb 3 2 := by
  unfold Real.logb
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

theorem logb_two_0288 : -2 < Real.logb 2 0.288 := by
  have h1 : Real.logb 2 (0.288 : ℝ) = Real.logb 2 1.152 - Real.logb 2 4 := by
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h3 : 0 < Real.logb 2 (1.152 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- `(**)` implies the integer test, for given bounds `a`, `c`. -/
theorem key_real_gen {f φ n N a c : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (ha : (2 * N + 1) ^ 8 < 2 ^ a) (ha2 : a ≤ 312) (hc : n ^ 8 < 2 ^ c)
    (h : (f : ℝ) * (φ : ℝ) + Real.logb 2 (0.288 / n) <
      Real.logb 2 (6 * Real.logb 3 (2 * (N : ℝ) + 1)) +
        max 9 (2 * Real.logb 3 (2 * (N : ℝ) + 1) + 1) * Real.logb 2 (2 * (N : ℝ) + 1)) :
    64000 * f * φ < 640000 + 8000 * c + max 72000 (1262 * a + 8000) * a := by
  have hMr : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) < 2 * (N : ℝ) + 1 := by linarith
  have hM0 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by linarith
  have hμ : Real.logb 2 (2 * (N : ℝ) + 1) < (a : ℝ) / 8 := by
    have := logb_two_lt8 (y := 2 * N + 1) (a := a) (by omega) ha
    rwa [hMr] at this
  have hμ0 : 0 < Real.logb 2 (2 * (N : ℝ) + 1) := Real.logb_pos (by norm_num) hM1
  have hlogn : Real.logb 2 (n : ℝ) < (c : ℝ) / 8 := logb_two_lt8 (y := n) (a := c) hn hc
  have hL : Real.logb 3 (2 * (N : ℝ) + 1) = Real.logb 2 (2 * (N : ℝ) + 1) * Real.logb 3 2 :=
    logb_three_eq _
  have hl32 : 0 < Real.logb 3 (2 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hl32' := logb_three_two_lt
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / 8 := by positivity
  have har : (a : ℝ) ≤ 312 := by exact_mod_cast ha2
  generalize hμdef : Real.logb 2 (2 * (N : ℝ) + 1) = μ at hμ hμ0 hL h
  generalize hLdef : Real.logb 3 (2 * (N : ℝ) + 1) = L at hL h
  have hLa : L < 53 / 84 * ((a : ℝ) / 8) := by
    rw [hL]
    calc μ * Real.logb 3 2 < ((a : ℝ) / 8) * Real.logb 3 2 := mul_lt_mul_of_pos_right hμ hl32
      _ ≤ ((a : ℝ) / 8) * (53 / 84) := mul_le_mul_of_nonneg_left hl32'.le ha0
      _ = 53 / 84 * ((a : ℝ) / 8) := by ring
  have hL0 : 0 < L := by rw [hL]; positivity
  have h6L : Real.logb 2 (6 * L) < 8 := by
    have h1 : 6 * L < (2 : ℝ) ^ 8 := by norm_num; linarith
    have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    have h8 : ((8 : ℕ) : ℝ) = 8 := Nat.cast_ofNat
    rw [h8] at h2
    linarith
  have hdiv : Real.logb 2 (0.288 / (n : ℝ)) = Real.logb 2 0.288 - Real.logb 2 (n : ℝ) :=
    Real.logb_div (by norm_num) (by positivity)
  have h288 := logb_two_0288
  have hK0 : (72000 : ℝ) ≤ max 72000 (1262 * (a : ℝ) + 8000) := le_max_left _ _
  have hK1 : 1262 * (a : ℝ) + 8000 ≤ max 72000 (1262 * (a : ℝ) + 8000) := le_max_right _ _
  have hmax : max 9 (2 * L + 1) ≤ max 72000 (1262 * (a : ℝ) + 8000) / 8000 := by
    apply max_le <;> linarith
  have hprod : max 9 (2 * L + 1) * μ ≤
      (max 72000 (1262 * (a : ℝ) + 8000) / 8000) * ((a : ℝ) / 8) := by
    have hKp : (0 : ℝ) ≤ max 72000 (1262 * (a : ℝ) + 8000) / 8000 := by positivity
    calc max 9 (2 * L + 1) * μ ≤ (max 72000 (1262 * (a : ℝ) + 8000) / 8000) * μ :=
          mul_le_mul_of_nonneg_right hmax hμ0.le
      _ ≤ (max 72000 (1262 * (a : ℝ) + 8000) / 8000) * ((a : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hμ.le hKp
  have hfin : (64000 : ℝ) * f * φ < 640000 + 8000 * c + max 72000 (1262 * (a : ℝ) + 8000) * a := by
    rw [hdiv] at h
    nlinarith
  have hcast : ((640000 + 8000 * c + max 72000 (1262 * a + 8000) * a : ℕ) : ℝ) =
      640000 + 8000 * c + max 72000 (1262 * (a : ℝ) + 8000) * a := by
    push_cast; rfl
  have hcast2 : ((64000 * f * φ : ℕ) : ℝ) = (64000 : ℝ) * f * φ := by push_cast; ring
  rw [← hcast, ← hcast2] at hfin
  exact_mod_cast hfin

/-- `(**)` implies the integer test. -/
theorem key_real {f φ n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hM : 2 * N + 1 < 2 ^ 39)
    (h : (f : ℝ) * (φ : ℝ) + Real.logb 2 (0.288 / n) <
      Real.logb 2 (6 * Real.logb 3 (2 * (N : ℝ) + 1)) +
        max 9 (2 * Real.logb 3 (2 * (N : ℝ) + 1) + 1) * Real.logb 2 (2 * (N : ℝ) + 1)) :
    64000 * f * φ < bigRAux (Nat.log2 ((2 * N + 1) ^ 8) + 1) (Nat.log2 (n ^ 8) + 1) := by
  have ha2 : Nat.log2 ((2 * N + 1) ^ 8) + 1 ≤ 312 := by
    have h1 : (2 * N + 1) ^ 8 < 2 ^ 312 := by
      calc (2 * N + 1) ^ 8 < (2 ^ 39) ^ 8 := Nat.pow_lt_pow_left hM (by norm_num)
        _ = 2 ^ 312 := by rw [← pow_mul]
    have := (Nat.log2_lt (by positivity)).2 h1
    omega
  exact key_real_gen hn hN Nat.lt_log2_self ha2 Nat.lt_log2_self h

end Kourovka.Proved.C1
