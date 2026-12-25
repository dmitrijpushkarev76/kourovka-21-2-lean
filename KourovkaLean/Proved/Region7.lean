import KourovkaLean.Proved.Region5

/-!
# The region computation, part 7: two special cases

* (BC), `n = 4`, `f ≤ 2`. Here `p` runs up to 1.7 million, so the points are not tested one by one.
  With `q = p ^ f`, every prime `x ∣ (q ^ 4 + 1) / 2` has index `8 = u*`, so `x ≤ 32 f + 3` by (F1),
  and `x ≡ 1 (mod 8 f)`. Only `x = 17` is left, so `q ^ 4 + 1 = 2 * 17 ^ k`, and the bound for `q`
  leaves 27 values of `k`, none of which gives a fourth power.
* (BC), `n = 24`, `p = 3`, `f = 1`. Filter (F1) holds, but the classes 13 and 17 contain the primes
  797161 and 34511, so (F2) fails.
-/

namespace Kourovka.Proved.Reg

open Allowed Item4

/-! ## `n = 4` -/

theorem badBC41 : bad .BC 4 1 1 1722199 = true := by decide +kernel

theorem badBC42 : bad .BC 4 2 2 14368 = true := by decide +kernel

/-- `⌊(2 * 17 ^ k - 1) ^ (1 / 4)⌋` for `k = 1, …, 26`. -/
def root17 : List ℕ :=
  [2, 4, 9, 20, 41, 83, 169, 343, 697, 1417, 2877, 5842, 11863, 24089, 48914, 99323, 201681, 409522,
    831552, 1688504, 3428580, 6961880, 14136399, 28704568, 58285866, 118351969]

theorem root17_check : ∀ k < 27, 1 ≤ k →
    ∃ r ∈ root17, r ^ 4 + 1 < 2 * 17 ^ k ∧ 2 * 17 ^ k < (r + 1) ^ 4 + 1 := by decide +kernel

theorem no_fourth_power {q k : ℕ} (hq : 3 ≤ q) (hq' : q < 206439424) : q ^ 4 + 1 ≠ 2 * 17 ^ k := by
  intro h
  have hk : k < 27 := by
    by_contra hk
    have h1 : 17 ^ 27 ≤ 17 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : q ^ 4 < 206439424 ^ 4 := Nat.pow_lt_pow_left hq' (by norm_num)
    norm_num at h1 h2
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h1 : 3 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    omega
  · obtain ⟨r, -, h1, h2⟩ := root17_check k hk hk0
    rw [← h] at h1 h2
    have h3 : r < q := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (by omega)
    have h4 : q < r + 1 := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) (by omega)
    omega

theorem pow_four_mod {q : ℕ} (h : q % 2 = 1) : q ^ 4 % 4 = 1 := by
  have h1 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h1 with h1 | h1 <;> rw [Nat.pow_mod, h1]

/-- If `x ≠ 2` is a prime divisor of `a ^ 2 ^ m + 1`, then `a` has order `2 ^ (m + 1)` mod `x`. -/
theorem orderOf_two_pow {a x m : ℕ} (hx : x.Prime) (h2 : x ≠ 2) (h : x ∣ a ^ 2 ^ m + 1) :
    orderOf ((a : ℕ) : ZMod x) = 2 ^ (m + 1) := by
  have h1 : ((a : ℕ) : ZMod x) ^ 2 ^ m = -1 := by
    have h3 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h3
    exact eq_neg_of_add_eq_zero_left h3
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [h1]
    intro h4
    have h5 : ((2 : ℕ) : ZMod x) = 0 := by
      push_cast
      linear_combination -h4
    exact h2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h5))
  · rw [pow_succ, pow_mul, h1]
    norm_num

theorem prime_eq_17 {p f x : ℕ} (hf : f = 1 ∨ f = 2) (hF : FilterF1 .BC p f 4) (hx : x.Prime)
    (h2 : x ≠ 2) (h : x ∣ (p ^ f) ^ 4 + 1) : x = 17 := by
  have h1 : index p f x = 2 ^ (2 + 1) := orderOf_two_pow hx h2 h
  have h3 : uStar .BC p f 4 = 8 := by
    change (if Even 4 ∨ p ^ f % 4 = 1 then 2 * 4 else 4) = 8
    rw [ite_eq_left (.inl (by decide))]
  have h4 : x ≤ 2 * f * (4 * 4) + 3 := hF x hx (h1.trans h3.symm)
  have h5 : ∀ y < 68, y.Prime → y ≠ 2 → (8 ∣ y - 1 ∧ y < 36) ∨ 16 ∣ y - 1 → y = 17 := by
    decide +kernel
  rcases hf with rfl | rfl
  · exact h5 x (by omega) hx h2 (.inl ⟨index_dvd hx (by norm_num) h1, by omega⟩)
  · have h6 : orderOf ((p : ℕ) : ZMod x) = 2 ^ (3 + 1) :=
      orderOf_two_pow hx h2 (by rwa [← pow_mul] at h)
    exact h5 x (by omega) hx h2 (.inr (index_dvd hx (by norm_num) h6))

theorem BC4_sound {p f : ℕ} (hR : Region .BC p f 4) (hF : FilterF1 .BC p f 4) : 3 ≤ f := by
  by_contra hf3
  have hf1 := hR.1.f_pos
  have hf : f = 1 ∨ f = 2 := by omega
  have hp := hR.1.prime
  have hodd := Nat.odd_iff.1 (hp.odd_of_ne_two hR.1.odd)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hqodd : p ^ f % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow]
    rfl
  have hq3 : 3 ≤ p ^ f := hp3.trans (Nat.le_self_pow (by omega) p)
  have hq : p ^ f < 206439424 := by
    rcases hf with rfl | rfl
    · rw [pow_one]
      exact (bad_sound badBC41 hR (by norm_num) le_rfl le_rfl (by norm_num)).trans (by norm_num)
    · have h1 := bad_sound badBC42 hR (by norm_num) le_rfl le_rfl (by norm_num)
      exact (Nat.pow_lt_pow_left h1 two_ne_zero).trans_eq (by norm_num)
  have h1 := pow_four_mod hqodd
  obtain ⟨N, hN⟩ : ∃ N, (p ^ f) ^ 4 + 1 = 2 * N := ⟨((p ^ f) ^ 4 + 1) / 2, by omega⟩
  have hN2 : N % 2 = 1 := by omega
  have h17 : ∀ {d : ℕ}, d.Prime → d ∣ N → d = 17 := by
    intro d hd hdN
    refine prime_eq_17 hf hF hd ?_ (hN ▸ hdN.mul_left 2)
    rintro rfl
    omega
  have h2 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) h17
  rw [h2] at hN
  exact no_fourth_power hq3 hq hN

/-! ## `n = 24` -/

theorem Xs_24 : Xs .BC 1 24 ≤ 1155 := by
  have h0 : X0 .BC 1 24 = 1155 := rfl
  have h1 : Real.logb 2 ((1155 : ℕ) : ℝ) ≤ 11 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2 : 0 ≤ Real.logb 2 ((1155 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  unfold Xs
  rw [h0]
  refine max_le (by norm_num) ?_
  nlinarith

theorem bigClass_24 {k : ℕ} (hk : k ∈ J .BC 24) (hk' : 0 < k ∧ k < 53)
    (h : big k (sP k 1155) (pf k) 3 = true) : BigClass .BC 3 1 24 k := by
  obtain ⟨x, hx, h1, h2⟩ := big_sound hk'.1 (by norm_num)
    (fun r hr hrk ↦ mem_pf hk'.1 hk'.2 hr hrk) (dvd_sP hk'.1) h
  refine ⟨hk, x, hx, ?_, Xs_24.trans_lt (by exact_mod_cast h2)⟩
  rw [index, pow_one]
  exact h1

theorem not_F2_24 : ¬ FilterF2 .BC 3 1 24 := by
  rintro ⟨-, -, h⟩
  have h13 : BigClass .BC 3 1 24 13 := bigClass_24
    (by change 24 < 2 * eta 13 ∧ eta 13 ≤ 24; decide) (by norm_num) (by decide +kernel)
  have h17 : BigClass .BC 3 1 24 17 := bigClass_24
    (by change 24 < 2 * eta 17 ∧ eta 17 ≤ 24; decide) (by norm_num) (by decide +kernel)
  exact absurd (h 13 17 h13 h17) (by norm_num)

end Kourovka.Proved.Reg
