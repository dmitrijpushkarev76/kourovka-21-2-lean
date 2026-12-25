import KourovkaLean.External.Tables
import Mathlib.Analysis.Complex.ExponentialBounds
import KourovkaLean.Proved.Region2

/-!
# The region computation, part 3: from the real inequality to natural numbers

Bounds of the form `m ^ s ≤ 2 ^ u` and `2 ^ l ≤ m ^ s` give rational bounds for `log m / log 2`.
With `0.6931471803 < log 2 < 0.6931471808` this turns the inequality of `Region` into an inequality
of natural numbers that the kernel can evaluate (`region_lt`).
-/

namespace Kourovka.Proved.Reg

open Finset Allowed Item4

theorem le_log {m s l : ℕ} (h : 2 ^ l ≤ m ^ s) : (l : ℝ) * Real.log 2 ≤ s * Real.log m := by
  have h1 : (2 : ℝ) ^ l ≤ (m : ℝ) ^ s := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_pow, Real.log_pow] at h2

theorem log_le {m s u : ℕ} (hm : 1 ≤ m) (h : m ^ s ≤ 2 ^ u) :
    s * Real.log m ≤ u * Real.log 2 := by
  have h1 : (m : ℝ) ^ s ≤ (2 : ℝ) ^ u := by exact_mod_cast h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_pow, Real.log_pow] at h2

theorem pos_of_mem_Jfin {F : Family} {n k : ℕ} (hk : k ∈ Jfin F n) : 1 ≤ k ∧ k ≤ 2 * n :=
  mem_Icc.1 (mem_filter.1 hk).1

theorem Cn_eq (F : Family) (n : ℕ) :
    Cn F n = Real.log ((∏ k ∈ Jfin F n, k : ℕ) : ℝ) + 0.58 * (Jfin F n).card := by
  unfold Cn
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_prod, Real.log_prod]
  · ring
  · intro k hk
    have := (pos_of_mem_Jfin hk).1
    exact_mod_cast (by omega : k ≠ 0)

/-- If `a ≤ f ≤ b` and the inequality of natural numbers `hbad` holds, then `p < P` in the region.
Here `A`, `j`, `c / 16`, `w / 1024`, `l / 1024` are bounds for `A_n`, `|J|`, `log₂ ∏_{k ∈ J} k`,
`log₂ (2 n² b + 3)`, `log₂ P`, and `hbad` is the negation of the region inequality at `(P, a)` with
the logarithm at `b`, in units of `log 2 / (1024 ^ 2 * 10 ^ 4)`. -/
theorem region_lt {F : Family} {p f n a b P A j c w l : ℕ} (h : Region F p f n)
    (hA : A ≤ An F n) (hj : (Jfin F n).card ≤ j) (hc : (∏ k ∈ Jfin F n, k) ^ 16 ≤ 2 ^ c)
    (hw : (2 * n ^ 2 * b + 3) ^ 1024 ≤ 2 ^ w) (hl : 2 ^ l ≤ P ^ 1024)
    (ha : a ≤ f) (hb : f ≤ b) (hP : 1 ≤ P)
    (hbad : c * 655360000 + (8368 * j + 9618 * n) * 1048576 + 26340 * w ^ 2 <
      A * a * l * 10240000) : p < P := by
  by_contra hp
  push Not at hp
  obtain ⟨hr, -, -, h⟩ := h
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have x0 : 0 < Real.log 2 := by linarith
  have e1 : (l : ℝ) * Real.log 2 ≤ 1024 * Real.log p := by
    have h1 := le_log hl
    have h0 : (0 : ℝ) < P := by exact_mod_cast hP
    have h2 : Real.log P ≤ Real.log p := Real.log_le_log h0 (by exact_mod_cast hp)
    push_cast at h1
    linarith
  have e2 : (A * a : ℝ) * (l * Real.log 2) ≤ (An F n * f) * (1024 * Real.log p) := by
    have h1 : (A : ℝ) ≤ An F n := by exact_mod_cast hA
    have h2 : (a : ℝ) ≤ f := by exact_mod_cast ha
    gcongr
  have e3 : 16 * Cn F n ≤ c * Real.log 2 + 16 * (0.58 * j) := by
    have h0 : 1 ≤ ∏ k ∈ Jfin F n, k := Nat.one_le_iff_ne_zero.2
      (prod_ne_zero_iff.2 fun k hk ↦ by have := (pos_of_mem_Jfin hk).1; omega)
    have h1 := log_le h0 hc
    have h3 : ((Jfin F n).card : ℝ) ≤ j := by exact_mod_cast hj
    rw [Cn_eq]
    push_cast at h1 ⊢
    linarith
  have e4 : 1024 * Real.log (2 * n ^ 2 * f + 3) ≤ w * Real.log 2 := by
    have h1 := log_le (m := 2 * n ^ 2 * b + 3) (by omega) hw
    have h2 : (f : ℝ) ≤ b := by exact_mod_cast hb
    have h3 : Real.log (2 * (n : ℝ) ^ 2 * f + 3) ≤ Real.log (2 * (n : ℝ) ^ 2 * b + 3) :=
      Real.log_le_log (by positivity) (by gcongr)
    push_cast at h1
    linarith
  have e5 : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 * f + 3) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * f := by positivity
                        linarith)
  have e6 : (1024 * Real.log (2 * (n : ℝ) ^ 2 * f + 3)) ^ 2 ≤ (w * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) e4 2
  have hbad' : ((c * 655360000 + (8368 * j + 9618 * n) * 1048576 + 26340 * w ^ 2 : ℕ) : ℝ) <
      ((A * a * l * 10240000 : ℕ) : ℝ) := by exact_mod_cast hbad
  push_cast at hbad'
  have t0 := mul_lt_mul_of_pos_right hbad' x0
  have t1 : (0.6931471803 : ℝ) * j ≤ Real.log 2 * j :=
    mul_le_mul_of_nonneg_right l1.le (Nat.cast_nonneg j)
  have t2 : (0.6931471803 : ℝ) * n ≤ Real.log 2 * n :=
    mul_le_mul_of_nonneg_right l1.le (Nat.cast_nonneg n)
  have t3 : Real.log 2 * ((w : ℝ) ^ 2 * Real.log 2) ≤ 0.6931471808 * ((w : ℝ) ^ 2 * Real.log 2) :=
    mul_le_mul_of_nonneg_right l2.le (by positivity)
  have t4 : 0 ≤ (w : ℝ) ^ 2 * Real.log 2 := by positivity
  have t5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have t6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Kourovka.Proved.Reg
