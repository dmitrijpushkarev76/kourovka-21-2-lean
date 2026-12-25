import KourovkaLean.Blueprint.TextM
import KourovkaLean.Item3.Final
import KourovkaLean.TrackB.Sec4
import KourovkaLean.TrackD.LieGen

/-!
# TEXT M, 2.8: the bounds of the orders
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower)

namespace TF

theorem sub_lt {q i : ℕ} (hq : 2 ≤ q) : q ^ i - 1 < q ^ i :=
  Nat.sub_lt (pow_pos (by omega) _) one_pos

theorem prod_sub_lt {q : ℕ} (hq : 2 ≤ q) (s : Finset ℕ) (e : ℕ → ℕ) (hs : s.Nonempty) :
    ∏ i ∈ s, (q ^ e i - 1) < q ^ ∑ i ∈ s, e i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rw [prod_singleton, sum_singleton]; exact sub_lt hq
  | cons a s ha hs ih =>
    rw [prod_cons, sum_cons, pow_add]; exact Nat.mul_lt_mul'' (sub_lt hq) ih

theorem mul_lt_pow {q a b P : ℕ} (hq : 2 ≤ q) (h : P < q ^ b) : q ^ a * P < q ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left h (pow_pos (by omega) _)

theorem two_mul_half (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

theorem prodB_lt {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) < q ^ (n * (n + 1)) := by
  rw [← sum_Icc_two_mul]
  exact prod_sub_lt hq _ (fun i ↦ 2 * i) ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩

/-- From the inequalities of `Item3`, over `ℝ`. -/
theorem lt_cast (Q : ℕ) (hq : 1 < Q) (A B : ℕ)
    (h : (∀ i, ((Q ^ i - 1 : ℕ) : ℝ) = (Q : ℝ) ^ i - 1) → ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 →
      (A : ℝ) < B) : A < B := by
  refine (Nat.cast_lt (α := ℝ)).1 (h (fun i ↦ ?_) ?_)
  · rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

end TF

open TF

set_option maxRecDepth 20000 in
-- powers with exponents up to 79 are compared
theorem lS_28 : LS_28 := by
  intro d hd
  have hle : lieOrder d ≤ inndiagOrder d := Nat.div_le_self _ _
  refine lt_of_le_of_lt hle ?_
  have hq := d.one_lt_fieldOrder
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.fieldOrder_A] at *
    have hn : 1 ≤ n := hd.1
    have h1 := prod_sub_lt (q := q.card) hq (Icc 2 (n + 1)) (fun i ↦ i) ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
    refine (mul_lt_pow (a := n * (n + 1) / 2) hq h1).trans_eq ?_
    congr 1
    have h2 := two_mul_half n
    have h3 := sumI n
    have h4 : (n + 1) ^ 2 = n * (n + 1) + n + 1 := by ring
    have h5 : n * (n + 3) = n * (n + 1) + 2 * n := by ring
    simp only [orderExp]; omega
  | twistedA n q =>
    simp only [LieTypeIndex.fieldOrder_twistedA] at *
    have hn : 2 ≤ n := hd.1
    have h1 : ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i < q.card ^ ∑ i ∈ Icc 2 (n + 1), i := by
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h2 := (prod_tw (q := q.card) hq (j - 1)).1
        rwa [show 2 * (j - 1 + 1) + 1 = n + 1 by omega] at h2
      · have h2 := (prod_tw (q := q.card) hq (j - 1)).2
        rwa [show 2 * (j - 1 + 1) + 1 + 1 = n + 1 by omega] at h2
    refine (mul_lt_pow (a := n * (n + 1) / 2) hq h1).trans_le (Nat.pow_le_pow_right (by omega) ?_)
    have h2 := two_mul_half n
    have h3 := sumI n
    have h4 : (n + 1) ^ 2 = n * (n + 1) + n + 1 := by ring
    have h5 : n * (n + 3) = n * (n + 1) + 2 * n := by ring
    simp only [orderExp]; omega
  | B n q | C n q =>
    simp only [LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C] at *
    refine (mul_lt_pow (a := n ^ 2) hq (prodB_lt hq (by omega))).trans_eq ?_
    congr 1
    simp only [orderExp]; ring
  | D n q =>
    simp only [LieTypeIndex.fieldOrder_D] at *
    have hn : 4 ≤ n := hd
    have h1 := Nat.mul_lt_mul'' (sub_lt (i := n) (q := q.card) hq)
      (prodB_lt (q := q.card) (n := n - 1) hq (by omega))
    rw [← pow_add] at h1
    have h2 := mul_lt_pow (a := n * (n - 1)) hq h1
    rw [← mul_assoc] at h2
    refine h2.trans_eq ?_
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [orderExp, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
  | twistedD n q =>
    simp only [LieTypeIndex.fieldOrder_twistedD] at *
    have hn : 4 ≤ n := hd
    have h0 : q.card ^ n + 1 ≤ q.card ^ (n + 1) := TD.succ_le_pow hq (by omega)
    have h1 := Nat.mul_lt_mul_of_le_of_lt h0 (prodB_lt (q := q.card) (n := n - 1) hq (by omega))
      (pow_pos (by omega) _)
    rw [← pow_add] at h1
    have h2 := mul_lt_pow (a := n * (n - 1)) hq h1
    rw [← mul_assoc] at h2
    refine h2.trans_eq ?_
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [orderExp, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
  | E6 q =>
    refine (mul_lt_pow (a := 36) (b := 2 + 5 + 6 + 8 + 9 + 12) hq ?_).trans_eq rfl
    simp only [pow_add, LieTypeIndex.fieldOrder_E6] at *
    repeat' first | exact sub_lt hq | refine Nat.mul_lt_mul'' ?_ ?_
  | E7 q =>
    refine (mul_lt_pow (a := 63) (b := 2 + 6 + 8 + 10 + 12 + 14 + 18) hq ?_).trans_eq rfl
    simp only [pow_add, LieTypeIndex.fieldOrder_E7] at *
    repeat' first | exact sub_lt hq | refine Nat.mul_lt_mul'' ?_ ?_
  | E8 q =>
    refine (mul_lt_pow (a := 120) (b := 2 + 8 + 12 + 14 + 18 + 20 + 24 + 30) hq ?_).trans_eq rfl
    simp only [pow_add, LieTypeIndex.fieldOrder_E8] at *
    repeat' first | exact sub_lt hq | refine Nat.mul_lt_mul'' ?_ ?_
  | F4 q =>
    refine (mul_lt_pow (a := 24) (b := 2 + 6 + 8 + 12) hq ?_).trans_eq rfl
    simp only [pow_add, LieTypeIndex.fieldOrder_F4] at *
    repeat' first | exact sub_lt hq | refine Nat.mul_lt_mul'' ?_ ?_
  | G2 q =>
    refine (mul_lt_pow (a := 6) (b := 2 + 6) hq ?_).trans_eq rfl
    simp only [pow_add, LieTypeIndex.fieldOrder_G2] at *
    repeat' first | exact sub_lt hq | refine Nat.mul_lt_mul'' ?_ ?_
  | tits =>
    change (17971200 : ℕ) < 2 ^ 27
    norm_num
  | twistedE6 q =>
    simp only [LieTypeIndex.fieldOrder_twistedE6, inndiagOrder, orderExp] at *
    generalize q.card = Q at *
    exact lt_cast Q hq _ _ (fun hc hc1 ↦ by
      simp only [Nat.cast_mul, hc, hc1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine lt_of_eq_of_lt ?_ (Item3.m28_exceptional Q hq).1
      ring)
  | trialityD4 q =>
    simp only [LieTypeIndex.fieldOrder_trialityD4, inndiagOrder, orderExp] at *
    generalize q.card = Q at *
    exact lt_cast Q hq _ _ (fun hc hc1 ↦ by
      simp only [Nat.cast_mul, hc, hc1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine lt_of_eq_of_lt ?_ (Item3.m28_exceptional Q hq).2.1
      ring)
  | suzuki m =>
    simp only [LieTypeIndex.fieldOrder_suzuki, inndiagOrder, orderExp] at *
    generalize 2 ^ (2 * m + 1) = Q at *
    exact lt_cast Q hq _ _ (fun hc hc1 ↦ by
      simp only [Nat.cast_mul, hc, hc1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine lt_of_eq_of_lt ?_ (Item3.m28_exceptional Q hq).2.2.1
      ring)
  | reeG2 m =>
    simp only [LieTypeIndex.fieldOrder_reeG2, inndiagOrder, orderExp] at *
    generalize 3 ^ (2 * m + 1) = Q at *
    exact lt_cast Q hq _ _ (fun hc hc1 ↦ by
      simp only [Nat.cast_mul, hc, hc1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine lt_of_eq_of_lt ?_ (Item3.m28_exceptional Q hq).2.2.2.1
      ring)
  | reeF4 m =>
    simp only [LieTypeIndex.fieldOrder_reeF4, inndiagOrder, orderExp] at *
    generalize 2 ^ (2 * m + 1) = Q at *
    exact lt_cast Q hq _ _ (fun hc hc1 ↦ by
      simp only [Nat.cast_mul, hc, hc1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      refine lt_of_eq_of_lt ?_ (Item3.m28_exceptional Q hq).2.2.2.2
      ring)

end Kourovka.Blueprint
