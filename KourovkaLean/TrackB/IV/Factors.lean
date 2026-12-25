import KourovkaLean.TrackB.IV.Orders

/-!
# Part IV: the numbers `m`, the orders of `S`
-/

namespace Kourovka.Blueprint.TB4

open Allowed TD
open TauCeti (LieTypeIndex PrimePower)

/-! ### Primes dividing two of the factors. `q = a + 1`. -/

section
variable {r : ℕ} [hr : Fact r.Prime] {a : ℕ}

theorem no1 (h : (1 : ZMod r) = 0) : False := one_ne_zero h
theorem two_of (h : (2 : ZMod r) = 0) : r = 2 := by
  have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
theorem three_of (h : (3 : ZMod r) = 0) : r = 3 := by
  have : ((3 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 this)

theorem cst {n : ℕ} (h : r ∣ n) : ((n : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h

theorem ab (h : r ∣ a) (h' : r ∣ a + 2) : r = 2 := two_of (by
  have := cst h; have := cst h'; push_cast at *; linear_combination this - ‹(a : ZMod r) = 0›)
theorem ac (h : r ∣ a) (h' : r ∣ a ^ 2 + 3 * a + 3) : r = 3 := three_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 3) * h1)
theorem ae (h : r ∣ a) (h' : r ∣ a ^ 2 + a + 1) : False := no1 (r := r) (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 1) * h1)
theorem ag (h : r ∣ a) (h' : r ∣ a ^ 2 + 2 * a + 2) : r = 2 := two_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 2) * h1)
theorem ah (h : r ∣ a) (h' : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) : False := no1 (r := r) (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) ^ 3 + 4 * a ^ 2 + 5 * a + 2) * h1)
theorem bc (h : r ∣ a + 2) (h' : r ∣ a ^ 2 + 3 * a + 3) : False := no1 (r := r) (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 1) * h1)
theorem be (h : r ∣ a + 2) (h' : r ∣ a ^ 2 + a + 1) : r = 3 := three_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) - 1) * h1)
theorem bg (h : r ∣ a + 2) (h' : r ∣ a ^ 2 + 2 * a + 2) : r = 2 := two_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - (a : ZMod r) * h1)
theorem bh (h : r ∣ a + 2) (h' : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) : False :=
  no1 (r := r) (by
    have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
    linear_combination h2 - ((a : ZMod r) ^ 3 + 2 * a ^ 2 + a) * h1)
theorem ce (h : r ∣ a ^ 2 + 3 * a + 3) (h' : r ∣ a ^ 2 + a + 1) : r = 2 := two_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination 2 * h1 - ((a : ZMod r) + 2) * (h1 - h2))
theorem cg (h : r ∣ a ^ 2 + 3 * a + 3) (h' : r ∣ a ^ 2 + 2 * a + 2) : False := no1 (r := r) (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 1) * (h1 - h2))
theorem ch (h : r ∣ a ^ 2 + 3 * a + 3) (h' : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) :
    r = 2 := two_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination 2 * h1 - ((a : ZMod r) + 1) * (h2 - ((a : ZMod r) ^ 2 + a - 1) * h1))
theorem eg (h : r ∣ a ^ 2 + a + 1) (h' : r ∣ a ^ 2 + 2 * a + 2) : False := no1 (r := r) (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) + 1) * (h2 - h1))
theorem eh (h : r ∣ a ^ 2 + a + 1) (h' : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) :
    r = 2 := two_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination 2 * h1 + ((a : ZMod r) + 1) * (h2 - ((a : ZMod r) ^ 2 + 3 * a + 1) * h1))
theorem gh (h : r ∣ a ^ 2 + 2 * a + 2) (h' : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) :
    r = 3 := three_of (by
  have h1 := cst h; have h2 := cst h'; push_cast at h1 h2
  linear_combination h2 - ((a : ZMod r) ^ 2 + 2 * a - 1) * h1)
end

theorem rp_max {r a b : ℕ} (hr : r.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ (r ∣ a ∧ r ∣ b)) :
    rPart r (a * b) ≤ max (rPart r a) (rPart r b) := by
  rw [rPart_mul ha hb]
  by_cases h1 : r ∣ a
  · rw [rPart_one_of (fun h2 ↦ h ⟨h1, h2⟩), mul_one]; exact le_max_left _ _
  · rw [rPart_one_of h1, one_mul]; exact le_max_right _ _

/-- `9 ∤ q²+q+1`, `9 ∤ q²-q+1`. -/
theorem nine_c (a : ℕ) : ¬ 9 ∣ a ^ 2 + 3 * a + 3 := by
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  have h1 : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, Nat.add_mod (a ^ 2), Nat.pow_mod, Nat.mul_mod] at this
  interval_cases a % 9 <;> omega
theorem nine_e (a : ℕ) : ¬ 9 ∣ a ^ 2 + a + 1 := by
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  have h1 : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, Nat.add_mod (a ^ 2), Nat.pow_mod] at this
  interval_cases a % 9 <;> omega
theorem three_part {n : ℕ} (hn : n ≠ 0) (h : ¬ 9 ∣ n) : rPart 3 n ≤ 3 := by
  have h1 := rPart_dvd 3 n
  rw [rPart] at h1 ⊢
  have h2 : n.factorization 3 ≤ 1 := by
    by_contra h3
    exact h ((pow_dvd_pow 3 (show 2 ≤ n.factorization 3 by omega)).trans h1)
  calc 3 ^ n.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) h2
    _ = 3 := rfl

/-- The size of a power `r^k = 1 mod m`, `r` odd, which is not the full part. -/
theorem odd_pow_bound {r k m n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hk : 1 ≤ k) (hodd : Odd m)
    (h1 : r ^ k < rPart r n) (h2 : r ^ k ≡ 1 [MOD m]) :
    2 * m + 1 ≤ r ^ k ∧ r * r ^ k ≤ rPart r n ∧ 3 * (2 * m + 1) ≤ rPart r n := by
  have h3 := Nat.one_lt_pow (show k ≠ 0 by omega) hr.one_lt
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h3.le).1 h2.symm
  obtain ⟨a, ha⟩ : Odd (r ^ k) := (hr.odd_of_ne_two hr2).pow
  have h4 : Even t := (Nat.even_mul.1 (⟨a, by omega⟩ : Even (m * t))).resolve_left (by
    rw [Nat.not_even_iff_odd]; exact hodd)
  obtain ⟨c, rfl⟩ := h4
  have : c ≠ 0 := by rintro rfl; simp at ht; omega
  have h5 : m * 1 ≤ m * c := Nat.mul_le_mul_left _ (by omega)
  have h6 : m * (c + c) = m * c + m * c := by ring
  have h7 : 2 * m + 1 ≤ r ^ k := by omega
  have h8 : r * r ^ k ≤ rPart r n := by
    rw [rPart] at h1 ⊢
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hr.pos ((Nat.pow_lt_pow_iff_right hr.one_lt).1 h1)
  refine ⟨h7, h8, le_trans (Nat.mul_le_mul ?_ h7) h8⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_ne hr.two_le (Ne.symm hr2))

theorem two_pow_bound {k m n e v : ℕ} (hn : rPart 2 n = 2 ^ v) (h1 : 2 ^ k < rPart 2 n)
    (h2 : 2 ^ k ≡ 1 [MOD m]) (he : orderOf (2 : ZMod m) = e) : e ∣ k ∧ k < v := by
  refine ⟨?_, by rw [hn] at h1; exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1⟩
  rw [← he]
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  exact_mod_cast this

end Kourovka.Blueprint.TB4
