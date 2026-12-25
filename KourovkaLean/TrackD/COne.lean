import KourovkaLean.TrackD.CSix
import KourovkaLean.Item3.Main

/-!
# TEXT C, (0.1): `C_01`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem pair_lt {u i : ℕ} (hu : 2 ≤ u) : (u ^ i - 1) * (u ^ (i + 1) + 1) < u ^ (i + (i + 1)) := by
  have h2 := Nat.one_le_pow i u (by omega)
  obtain ⟨x, hx⟩ : ∃ x, u ^ i = x + 1 := ⟨u ^ i - 1, by omega⟩
  have e1 : u ^ (i + 1) = u ^ i * u := pow_succ u i
  have h3 : (x + 1) * 1 ≤ (x + 1) * u := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add u i (i + 1), e1, hx, Nat.add_sub_cancel]
  nlinarith

theorem tf_even {u t : ℕ} : twistedFactor u (2 * t) = u ^ (2 * t) - 1 := by
  rw [twistedFactor, if_pos (even_two_mul t)]

theorem tf_odd {u t : ℕ} : twistedFactor u (2 * t + 1) = u ^ (2 * t + 1) + 1 := by
  rw [twistedFactor, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨t, rfl⟩)]

/-- "for eps = -1 use (1-q^{-2i})(1+q^{-2i-1}) < 1" -/
theorem tf_pairs {u : ℕ} (hu : 2 ≤ u) (t : ℕ) :
    ∏ i ∈ Icc 2 (2 * t + 1), twistedFactor u i ≤ u ^ ∑ i ∈ Icc 2 (2 * t + 1), i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, prod_Icc_succ_top (by omega),
      prod_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring, tf_even, tf_odd, mul_assoc, add_assoc]
    exact (Nat.mul_le_mul ih (pair_lt hu).le).trans (le_of_eq (pow_add _ _ _).symm)

theorem tf_lt {u m : ℕ} (hu : 2 ≤ u) (hm : 2 ≤ m) :
    ∏ i ∈ Icc 2 m, twistedFactor u i < u ^ ∑ i ∈ Icc 2 m, i := by
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, prod_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), show 2 * s + 1 + 1 = 2 * (s + 1) by ring, tf_even]
    exact (Nat.mul_lt_mul_of_le_of_lt (tf_pairs hu s)
      (Nat.sub_lt (pow_pos (by omega) _) one_pos) (pow_pos (by omega) _)).trans_le
      (le_of_eq (pow_add _ _ _).symm)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, prod_Icc_succ_top (by omega),
      prod_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      show 2 * s + 1 + 1 = 2 * (s + 1) by ring, tf_even, tf_odd, mul_assoc, add_assoc]
    exact (Nat.mul_lt_mul_of_le_of_lt (tf_pairs hu s) (pair_lt hu) (pow_pos (by omega) _)).trans_le
      (le_of_eq (pow_add _ _ _).symm)

theorem inndiag_lt_A {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) (hn : 1 ≤ n) :
    inndiagOrder d < q.card ^ (n * (n + 2)) := by
  have hq := two_le_card q
  rw [← Item3.degreeSums.1 n, pow_add]
  rcases h with rfl | rfl
  · refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [← prod_pow_eq_pow_sum]
    refine prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i _ ↦ Nat.sub_lt (by positivity) one_pos)
      ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
    have := Nat.one_lt_pow (n := i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < q.card by omega)
    omega
  · exact Nat.mul_lt_mul_of_pos_left (tf_lt hq (by omega)) (by positivity)

theorem c_01 : C_01 := by
  intro d hd
  obtain ⟨n, q, hn, -, h⟩ := InC.typeA hd
  obtain ⟨-, b1, -, -, -, -, b6⟩ := ordBase_abs h
  rw [b1, b6]
  have hq := two_le_card q
  have h1 : lieOrder d < q.card ^ (n * (n + 2)) := (Nat.div_le_self _ _).trans_lt (inndiag_lt_A h (by omega))
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h3 : ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) / 2 := by
    have : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) := by exact_mod_cast h2
    linarith
  calc (lieOrder d : ℝ) < ((q.card ^ (n * (n + 2)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (q.card : ℝ) ^ ((n * (n + 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (q.card : ℝ) ^ (((n * (n + 1) / 2 : ℕ) : ℝ) * 2.4) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q.card)) ?_
        rw [h3]; push_cast
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; push_cast; ring

end Kourovka.Blueprint.TD
