import KourovkaLean.TrackB.Primes
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `r`-parts of products `∏ (x^i - 1)`, `r` an odd prime (LTE), and logarithms to base 2
-/

namespace Kourovka.Blueprint

open Finset

theorem emult_eq {r : ℕ} (hr : r.Prime) {n : ℕ} (hn : n ≠ 0) :
    emultiplicity r n = (n.factorization r : ℕ) := by
  rw [emultiplicity_eq_coe]
  exact ⟨Nat.ordProj_dvd n r, Nat.pow_succ_factorization_not_dvd hn hr⟩

/-- LTE. -/
theorem lte {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {y : ℤ} (h1 : (r : ℤ) ∣ y - 1) {j : ℕ}
    (hj : j ≠ 0) (hy : y ^ j ≠ 1) :
    (y ^ j - 1).natAbs.factorization r = (y - 1).natAbs.factorization r + j.factorization r := by
  have hy1 : y ≠ 1 := by rintro rfl; exact hy (one_pow _)
  have hry : ¬ (r : ℤ) ∣ y := by
    intro h
    have h2 := dvd_sub h h1
    rw [sub_sub_cancel] at h2
    exact hr.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))
  have h := Int.emultiplicity_pow_sub_pow hr (hr.odd_of_ne_two hr2) (x := y) (y := 1) h1 hry j
  rw [one_pow, ← Int.emultiplicity_natAbs, ← Int.emultiplicity_natAbs,
    emult_eq hr (Int.natAbs_ne_zero.2 (sub_ne_zero.2 hy)),
    emult_eq hr (Int.natAbs_ne_zero.2 (sub_ne_zero.2 hy1)), emult_eq hr hj] at h
  exact_mod_cast h

/-- `∏_{i=1}^n |x^i - 1|`. -/
def Pr (x : ℤ) (n : ℕ) : ℕ := ∏ i ∈ Icc 1 n, (x ^ i - 1).natAbs

theorem Pr_ne_zero {x : ℤ} (hx : ∀ i : ℕ, 1 ≤ i → x ^ i ≠ 1) (n : ℕ) : Pr x n ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi ↦ Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx i (mem_Icc.1 hi).1))

theorem dvd_iff_ord {r : ℕ} {x : ℤ} {i : ℕ} :
    (r : ℤ) ∣ x ^ i - 1 ↔ orderOf (x : ZMod r) ∣ i := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

/-- The exponent of `r` in `∏ (x^i - 1)`. -/
theorem val_Pr {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x : ℤ} (hx : ∀ i : ℕ, 1 ≤ i → x ^ i ≠ 1)
    {e : ℕ} (he : orderOf (x : ZMod r) = e) (he0 : e ≠ 0) (n : ℕ) :
    (Pr x n).factorization r =
      n / e * (x ^ e - 1).natAbs.factorization r + (n / e).factorial.factorization r := by
  induction n with
  | zero => simp [Pr]
  | succ n ih =>
    have h0 : (x ^ (n + 1) - 1).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx (n + 1) (by omega)))
    have h1 : Pr x (n + 1) = Pr x n * (x ^ (n + 1) - 1).natAbs := prod_Icc_succ_top (by omega) _
    rw [h1, Nat.factorization_mul (Pr_ne_zero hx n) h0, add_apply, ih, Nat.succ_div]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hj0 : j ≠ 0 := by rintro rfl; omega
      have hdiv : n / e + 1 = j := by
        have := Nat.succ_div_of_dvd (a := n) (b := e) ⟨j, hj⟩
        rw [← this, hj, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0)]
      have h2 : (x ^ (n + 1) - 1).natAbs.factorization r =
          (x ^ e - 1).natAbs.factorization r + j.factorization r := by
        rw [hj, pow_mul]
        exact lte hr hr2 (dvd_iff_ord.2 (by rw [he])) hj0 (by rw [← pow_mul, ← hj]; exact hx _ (by omega))
      rw [h2, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        add_apply, hdiv]
      have : j * (x ^ e - 1).natAbs.factorization r =
          n / e * (x ^ e - 1).natAbs.factorization r + (x ^ e - 1).natAbs.factorization r := by
        rw [← hdiv]; ring
      omega
    · have h2 : (x ^ (n + 1) - 1).natAbs.factorization r = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun h3 ↦ h ?_
        rw [← he, ← dvd_iff_ord]
        exact Int.natCast_dvd.2 h3
      rw [h2]; simp

/-- Legendre. -/
theorem legendre {r : ℕ} (hr : r.Prime) (m : ℕ) : (r - 1) * m.factorial.factorization r ≤ m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact r.Prime := ⟨hr⟩
  have h1 := sub_one_mul_multiplicity_factorial_lt_of_ne_zero r (show m ≠ 0 by omega)
  rw [← Nat.padicValNat_def, padic_eq hr] at h1
  omega

/-! ### Logarithms to base 2 -/

/-- `log_2`. -/
noncomputable abbrev lg (x : ℝ) : ℝ := Real.logb 2 x

theorem lg_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : lg a ≤ lg b :=
  Real.logb_le_logb_of_le one_lt_two ha h

theorem lg_pow (a : ℝ) (n : ℕ) : lg (a ^ n) = n * lg a := Real.logb_pow 2 a n

theorem lg_two_pow (n : ℕ) : lg (2 ^ n) = n := by
  rw [lg_pow]; simp [lg, Real.logb_self_eq_one one_lt_two]

theorem lg_le_of_pow {a : ℝ} (ha : 0 < a) {n m : ℕ} (hn : 0 < n) (h : a ^ n ≤ 2 ^ m) :
    lg a ≤ m / n := by
  have := lg_mono (pow_pos ha n) h
  rw [lg_pow, lg_two_pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]; linarith

set_option exponentiation.threshold 1000 in
theorem lg_three : lg 3 ≤ 1.585 := by
  have := lg_le_of_pow (a := 3) (by norm_num) (n := 200) (m := 317) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

/-- `log_2 (2^k + 1) ≤ 7k/6` for `k ≥ 2`. -/
theorem lg_succ {k : ℕ} (hk : 2 ≤ k) : lg (2 ^ k + 1) ≤ 7 / 6 * k := by
  have h1 : ((2 : ℝ) ^ k + 1) ^ 6 ≤ 2 ^ (7 * k) := by
    have h4 : (4 : ℝ) ≤ 2 ^ k := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h5 : ((2 : ℝ) ^ k + 1) ≤ 5 / 4 * 2 ^ k := by linarith
    calc ((2 : ℝ) ^ k + 1) ^ 6 ≤ (5 / 4 * 2 ^ k) ^ 6 := pow_le_pow_left₀ (by positivity) h5 6
      _ = (5 / 4) ^ 6 * (2 ^ k) ^ 6 := by ring
      _ ≤ 2 ^ k * (2 ^ k) ^ 6 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ h4; norm_num
      _ = 2 ^ (7 * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have := lg_le_of_pow (by positivity) (by norm_num) h1
  push_cast at this
  linarith

/-- `log_2 (2^k + 1) ≤ k + 0.17` for `k ≥ 3`. -/
theorem lg_succ' {k : ℕ} (hk : 3 ≤ k) : lg (2 ^ k + 1) ≤ k + 0.17 := by
  have h8 : (8 : ℝ) ≤ 2 ^ k := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 := lg_mono (a := 2 ^ k + 1) (b := 2 ^ k * (9 / 8)) (by positivity) (by linarith)
  have h2 : lg (2 ^ k * (9 / 8)) = k + lg (9 / 8) := by
    rw [lg, Real.logb_mul (by positivity) (by norm_num)]
    congr 1; exact lg_two_pow k
  have h3 := lg_le_of_pow (a := 9 / 8) (by norm_num) (n := 100) (m := 17) (by norm_num) (by norm_num)
  push_cast at h3
  rw [h2] at h1
  norm_num at h3 ⊢
  linarith

/-- The form in which the inequalities are used. -/
theorem rpow_lt_of_lg {r v N : ℕ} (hr : 0 < r) {c : ℝ} (h : c * (v * lg r) < N) :
    ((r ^ v : ℕ) : ℝ) ^ c < ((2 ^ N : ℕ) : ℝ) := by
  have h0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : ((r ^ v : ℕ) : ℝ) ^ c = 2 ^ (c * (v * lg r)) := by
    push_cast
    conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) h0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
    congr 1; ring
  rw [h1]; push_cast
  rw [← Real.rpow_natCast 2 N]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h

end Kourovka.Blueprint
