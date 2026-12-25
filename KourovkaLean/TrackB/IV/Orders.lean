import KourovkaLean.Blueprint.PartIV
import KourovkaLean.TrackD.QNum
import KourovkaLean.TrackB.Table

/-!
# Part IV: the orders of 2 (`IV_O`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed
open TauCeti (LieTypeIndex PrimePower)

/-- If `2^k = -1` modulo `m > 2`, the order of 2 is `2k/j` with `j` odd. -/
theorem ord_neg {m k : ℕ} (hm : 2 < m) (hk : m ∣ 2 ^ k + 1) :
    ∃ j, Odd j ∧ orderOf (2 : ZMod m) * j = 2 * k := by
  have h1 : (2 : ZMod m) ^ k = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hk
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have h2 : orderOf (2 : ZMod m) ∣ 2 * k := orderOf_dvd_of_pow_eq_one (by
    rw [mul_comm, pow_mul, h1]; ring)
  obtain ⟨j, hj⟩ := h2
  refine ⟨j, ?_, hj.symm⟩
  by_contra h3
  rw [Nat.not_odd_iff_even] at h3
  obtain ⟨i, rfl⟩ := h3
  have h4 : k = orderOf (2 : ZMod m) * i := by
    have : 2 * k = 2 * (orderOf (2 : ZMod m) * i) := by rw [hj]; ring
    omega
  have h5 : (2 : ZMod m) ^ k = 1 := by rw [h4, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [h1] at h5
  have h6 : ((2 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination -h5
  exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h6)) (by omega)

theorem dvd_of_ord (m : ℕ) : m ∣ 2 ^ orderOf (2 : ZMod m) - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ two_pos)]
  push_cast
  rw [pow_orderOf_eq_one, sub_self]

theorem lt_of_ord {m e : ℕ} (he : orderOf (2 : ZMod m) = e) (h0 : 0 < e) : m < 2 ^ e := by
  have h1 := dvd_of_ord m
  rw [he] at h1
  have h2 : 1 < 2 ^ e := Nat.one_lt_pow h0.ne' (by norm_num)
  have := Nat.le_of_dvd (by omega) h1
  omega

theorem iv_O : IV_O := by
  intro f hf
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by rw [hx]; calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right two_pos hf
  have hxk : ∀ k, x ^ k = 2 ^ (f * k) := fun k ↦ by rw [hx, ← pow_mul]
  rw [← hx]
  refine ⟨fun h1 h2 ↦ ?_, fun hf2 d m hd hmd h1m h3m ↦ ?_, ?_, ?_⟩
  · have hx8 : 8 ≤ x := by rw [hx]; calc 8 = 2 ^ 3 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    set m := (x ^ 2 + x + 1) / Nat.gcd 3 (x - 1) with hm
    have hg : Nat.gcd 3 (x - 1) ∣ x ^ 2 + x + 1 := by
      rcases TD.gcd3 (x - 1) with ⟨h, h'⟩ | ⟨h, -⟩ <;> rw [h]
      · obtain ⟨k, hk⟩ := h'
        exact ⟨3 * k ^ 2 + 3 * k + 1, by rw [show x = 3 * k + 1 by omega]; ring⟩
      · exact one_dvd _
    have hmd : m * Nat.gcd 3 (x - 1) = x ^ 2 + x + 1 := Nat.div_mul_cancel hg
    have hg3 : Nat.gcd 3 (x - 1) ≤ 3 := Nat.gcd_le_left _ (by norm_num)
    have hm3 : x ^ 2 + x + 1 ≤ m * 3 := by rw [← hmd]; exact Nat.mul_le_mul_left _ hg3
    have h4 : m ∣ 2 ^ (3 * f) - 1 := by
      have h5 : m ∣ x ^ 2 + x + 1 := ⟨_, hmd.symm⟩
      rw [mul_comm 3 f, ← hxk]
      obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
      refine h5.trans ⟨a, ?_⟩
      have : (a + 1) ^ 3 = ((a + 1) ^ 2 + (a + 1) + 1) * a + 1 := by ring
      omega
    have h5 : orderOf (2 : ZMod m) ∣ 3 * f := by
      refine orderOf_dvd_of_pow_eq_one ?_
      have := (ZMod.natCast_eq_zero_iff _ _).2 h4
      rw [Nat.cast_sub (Nat.one_le_pow _ _ two_pos), sub_eq_zero] at this
      exact_mod_cast this
    obtain ⟨j, hj⟩ := h5
    have hj0 : j ≠ 0 := by rintro rfl; omega
    rcases Nat.lt_or_ge j 2 with h6 | h6
    · rw [hj, show j = 1 by omega, mul_one]
    exfalso
    set e := orderOf (2 : ZMod m)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro h; rw [h] at hj; omega)
    have h7 := lt_of_ord (m := m) rfl he0
    have h8 : (2 ^ e) ^ 2 ≤ x ^ 3 := by
      rw [← pow_mul, hxk, mul_comm f 3, hj]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ h6)
    have h9 : m ^ 2 < x ^ 3 := lt_of_lt_of_le (Nat.pow_lt_pow_left h7 two_ne_zero) h8
    nlinarith [Nat.pow_le_pow_left hm3 2, Nat.mul_le_mul_right (x ^ 3) hx8]
  · have hx4 : 4 ≤ x := by rw [hx]; calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos hf2
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
    have e1 : (z + 2) ^ 2 - (z + 2) + 1 = z ^ 2 + 3 * z + 3 := by
      have : (z + 2) ^ 2 = z ^ 2 + 3 * z + 2 + (z + 2) := by ring
      omega
    rw [e1] at hmd
    have hd3 : d = 1 ∨ d = 3 := by
      rcases hd with h | h
      · exact .inl h
      · rcases TD.gcd3 (z + 2 + 1) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h
        exacts [.inr h, .inl h]
    have hm3 : z ^ 2 + 3 * z + 3 ≤ m * 3 := by
      rw [← hmd]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : m ∣ 2 ^ (3 * f) + 1 := by
      rw [mul_comm 3 f, ← hxk]
      exact (Dvd.intro _ hmd).trans ⟨z + 3, by ring⟩
    obtain ⟨j, hjo, hj⟩ := ord_neg (by nlinarith) h4
    set e := orderOf (2 : ZMod m)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro h; rw [h] at hj; omega)
    have h7 := lt_of_ord (m := m) rfl he0
    obtain ⟨i, rfl⟩ := hjo
    rcases Nat.lt_or_ge i 1 with h6 | h6
    · rw [show i = 0 by omega] at hj; omega
    exfalso
    rcases Nat.lt_or_ge i 2 with h8 | h8
    · -- `j = 3`
      have h9 : e = f * 2 := by rw [show i = 1 by omega] at hj; omega
      have h10 : m ∣ 2 ^ e - 1 := dvd_of_ord m
      rw [h9, ← hxk] at h10
      have h11 : m ∣ z := by
        have e2 : (z + 2) ^ 2 - 1 = z ^ 2 + 3 * z + 3 + z := by
          have : (z + 2) ^ 2 = z ^ 2 + 3 * z + 3 + z + 1 := by ring
          omega
        rw [e2] at h10
        exact (Nat.dvd_add_right (Dvd.intro _ hmd)).1 h10
      have := Nat.le_of_dvd (by omega) h11
      nlinarith
    · have h9 : e * 5 ≤ f * 6 := by nlinarith
      have h10 : (2 ^ e) ^ 5 ≤ (z + 2) ^ 6 := by
        rw [← pow_mul, hxk]; exact Nat.pow_le_pow_right two_pos h9
      have h11 : m ^ 5 < (z + 2) ^ 6 := lt_of_lt_of_le (Nat.pow_lt_pow_left h7 (by norm_num)) h10
      rcases Nat.lt_or_ge f 3 with h12 | h12
      · have : f = 2 := by omega
        subst this
        have : z = 2 := by omega
        subst this
        rcases hd3 with rfl | rfl
        · have h13 : m = 13 := by omega
          rw [h13] at h11; norm_num at h11
        · omega
      · have hx8 : 8 ≤ z + 2 := by rw [hx]; calc 8 = 2 ^ 3 := rfl
          _ ≤ _ := Nat.pow_le_pow_right two_pos h12
        obtain ⟨y, rfl⟩ : ∃ y, z = y + 6 := ⟨z - 6, by omega⟩
        have h13 := Nat.pow_le_pow_left hm3 5
        rw [mul_pow] at h13
        have h14 : 243 * (y + 6 + 2) ^ 6 < ((y + 6) ^ 2 + 3 * (y + 6) + 3) ^ 5 := by
          have h15 : 3 * (y + 6 + 2) ^ 2 ≤ 4 * ((y + 6) ^ 2 + 3 * (y + 6) + 3) := by nlinarith
          have h16 := Nat.pow_le_pow_left h15 5
          have h17 : 8 ^ 4 ≤ (y + 6 + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have h18 := Nat.mul_le_mul_right ((y + 6 + 2) ^ 6) h17
          rw [mul_pow, mul_pow, ← pow_mul] at h16
          rw [← pow_add] at h18
          have : 0 < (y + 6 + 2) ^ 6 := by positivity
          norm_num at h16 h18 ⊢
          omega
        omega
  · have h4 : x ^ 2 + 1 ∣ 2 ^ (2 * f) + 1 := by rw [mul_comm 2 f, ← hxk]
    obtain ⟨j, hjo, hj⟩ := ord_neg (by nlinarith) h4
    set e := orderOf (2 : ZMod (x ^ 2 + 1))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro h; rw [h] at hj; omega)
    have h7 := lt_of_ord (m := x ^ 2 + 1) rfl he0
    obtain ⟨i, rfl⟩ := hjo
    rcases Nat.lt_or_ge i 1 with h6 | h6
    · rw [show i = 0 by omega] at hj; omega
    exfalso
    have h9 : e ≤ f * 2 := by nlinarith
    have h10 : 2 ^ e ≤ x ^ 2 := by rw [hxk]; exact Nat.pow_le_pow_right two_pos h9
    exact absurd (h7.trans_le h10) (by omega)
  · obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
    set m := (z + 2) ^ 4 - (z + 2) ^ 2 + 1 with hm
    have h1 : 4 * (z + 2) ^ 2 ≤ (z + 2) ^ 4 := by
      have := Nat.mul_le_mul_right ((z + 2) ^ 2) (Nat.pow_le_pow_left (show 2 ≤ z + 2 by omega) 2)
      calc 4 * (z + 2) ^ 2 = 2 ^ 2 * (z + 2) ^ 2 := by norm_num
        _ ≤ (z + 2) ^ 2 * (z + 2) ^ 2 := this
        _ = _ := by ring
    have hm' : m + (z + 2) ^ 2 = (z + 2) ^ 4 + 1 := by omega
    have h2 : 4 ≤ (z + 2) ^ 2 := by nlinarith
    have h4 : m ∣ 2 ^ (6 * f) + 1 := by
      rw [mul_comm 6 f, ← hxk]
      refine ⟨(z + 2) ^ 2 + 1, ?_⟩
      have : (m + (z + 2) ^ 2) * ((z + 2) ^ 2 + 1) = ((z + 2) ^ 4 + 1) * ((z + 2) ^ 2 + 1) := by
        rw [hm']
      nlinarith
    obtain ⟨j, hjo, hj⟩ := ord_neg (by omega) h4
    set e := orderOf (2 : ZMod m)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro h; rw [h] at hj; omega)
    have h7 := lt_of_ord (m := m) rfl he0
    obtain ⟨i, rfl⟩ := hjo
    rcases Nat.lt_or_ge i 1 with h6 | h6
    · rw [show i = 0 by omega] at hj; omega
    exfalso
    rcases Nat.lt_or_ge i 2 with h8 | h8
    · have h9 : e = f * 4 := by rw [show i = 1 by omega] at hj; omega
      have h10 : m ∣ 2 ^ e - 1 := dvd_of_ord m
      rw [h9, ← hxk] at h10
      have h11 : m ∣ (z + 2) ^ 2 - 2 := by
        have e2 : (z + 2) ^ 4 - 1 = m + ((z + 2) ^ 2 - 2) := by omega
        rw [e2] at h10
        exact (Nat.dvd_add_right dvd_rfl).1 h10
      have := Nat.le_of_dvd (by omega) h11
      omega
    · have h9 : e * 5 ≤ f * 12 := by nlinarith
      have h10 : (2 ^ e) ^ 5 ≤ (z + 2) ^ 12 := by
        rw [← pow_mul, hxk]; exact Nat.pow_le_pow_right two_pos h9
      have h11 : m ^ 5 < (z + 2) ^ 12 := lt_of_lt_of_le (Nat.pow_lt_pow_left h7 (by norm_num)) h10
      have h12 : (z + 2) ^ 4 ≤ 2 * m := by omega
      have h13 := Nat.pow_le_pow_left h12 5
      rw [mul_pow, ← pow_mul] at h13
      have h14 : 2 ^ 8 ≤ (z + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have h15 := Nat.mul_le_mul_right ((z + 2) ^ 12) h14
      rw [← pow_add] at h15
      have : 0 < (z + 2) ^ 12 := by positivity
      norm_num at h13 h15
      omega

end Kourovka.Blueprint.TB4
