import KourovkaLean.TrackF.LSOrd
import KourovkaLean.TrackF.LSGen

/-!
# TEXT M, sections 3 to 5: the verifications of (i) and (ii), for the numbers

For `F₄(w)`, `w` even, and `²E₆(w)` the plain criterion 2.6 is not enough; the factor 2 in `Y = 2d+3`
is used.
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower)

namespace TF

/-- (ii) from `N < q^D` and `Y ≥ 2^a q^b`, `q ≥ 2^c`. -/
theorem good_of {N Y q D a b c : ℕ} (hq : 2 ^ c ≤ q) (hN : N < q ^ D) (hY : 2 ^ a * q ^ b ≤ Y)
    (h : ∀ L : ℝ, c ≤ L → D * L ≤ (a + b * L) * (2 * (a + b * L) + 1)) :
    (N : ℝ) ≤ (Y : ℝ) ^ (2 * Real.logb 2 Y + 1) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hY0' : (0 : ℝ) < Y := by exact_mod_cast hY0
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [Nat.cast_zero]; exact (Real.rpow_pos_of_pos hY0' _).le
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL : (c : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hq0', Real.rpow_natCast]; exact_mod_cast hq
  have hL0 : 0 ≤ Real.logb 2 q := (Nat.cast_nonneg c).trans hL
  have hYl : a + b * Real.logb 2 q ≤ Real.logb 2 Y := by
    have h1 : (2 : ℝ) ^ a * (q : ℝ) ^ b ≤ Y := by exact_mod_cast hY
    have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
    rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at h2
  have h1 : Real.logb 2 N ≤ D * Real.logb 2 q := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le one_lt_two hN0' (by exact_mod_cast hN.le)
  have h2 := h _ hL
  rw [← Real.logb_le_logb one_lt_two hN0' (Real.rpow_pos_of_pos hY0' _),
    Real.logb_rpow_eq_mul_logb_of_pos hY0']
  have h3 : 0 ≤ a + b * Real.logb 2 q := by positivity
  nlinarith

/-- (ii) for one number: `2^j ≤ Y³`, `N³ ≤ Y^(2j+3)`. -/
theorem good_small {N Y : ℕ} (j : ℕ) (hY : 1 ≤ Y) (hj : 2 ^ j ≤ Y ^ 3) (hN : N ^ 3 ≤ Y ^ (2 * j + 3)) :
    (N : ℝ) ≤ (Y : ℝ) ^ (2 * Real.logb 2 Y + 1) := by
  have hY0' : (0 : ℝ) < Y := by exact_mod_cast hY
  have h1 : (j : ℝ) ≤ 3 * Real.logb 2 Y := by
    have h2 : (2 : ℝ) ^ j ≤ (Y : ℝ) ^ 3 := by exact_mod_cast hj
    have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h3
    exact_mod_cast h3
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [Nat.cast_zero]; exact (Real.rpow_pos_of_pos hY0' _).le
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [← Real.logb_le_logb one_lt_two hN0' (Real.rpow_pos_of_pos hY0' _),
    Real.logb_rpow_eq_mul_logb_of_pos hY0']
  have h2 : (N : ℝ) ^ 3 ≤ (Y : ℝ) ^ (2 * j + 3) := by exact_mod_cast hN
  have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
  rw [Real.logb_pow, Real.logb_pow] at h3
  push_cast at h3
  have h4 : 0 ≤ Real.logb 2 Y := Real.logb_nonneg one_lt_two (by exact_mod_cast hY)
  nlinarith

/-- (i) for one number: `N ∣ P^k` where `P` is the product of the primes up to `Y`. -/
theorem primes_small {N Y : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≤ Y) (k : ℕ)
    (h : N ∣ (∏ p ∈ s, p) ^ k) : ∀ x : ℕ, x.Prime → x ∣ N → x ≤ Y := by
  intro x hx hxN
  obtain ⟨p, hp, h1⟩ := (hx.prime.dvd_finsetProd_iff _).1 (hx.dvd_of_dvd_pow (hxN.trans h))
  rw [(Nat.prime_dvd_prime_iff_eq hx (hs p hp).1).1 h1]
  exact (hs p hp).2

section factors

variable {w x : ℕ}

theorem f_even (hw : 2 ≤ w) (hx : x.Prime) (i : ℕ) (hi : 1 ≤ i) (h : x ∣ w ^ (2 * i) - 1) :
    x ≤ w ^ i + 1 := by
  have := (lS_29 w (2 * i) x hw (by omega) hx).2.1 (even_two_mul i) h
  rwa [Nat.mul_div_cancel_left _ two_pos] at this

theorem f_any (hw : 2 ≤ w) (hx : x.Prime) (i : ℕ) (hi : 2 ≤ i) (h : x ∣ w ^ i - 1) :
    x ≤ 2 * w ^ (i - 1) := by
  refine ((lS_29 w i x hw hi hx).1 h).trans (Nat.div_le_of_le_mul ?_)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  have : (v + 1) ^ j * (v + 1) ≤ v * (2 * (v + 1) ^ j) := by
    calc (v + 1) ^ j * (v + 1) ≤ (v + 1) ^ j * (2 * v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  omega

theorem f_plus (hw : 2 ≤ w) (hx : x.Prime) (i : ℕ) (hi : 2 ≤ i) (ho : Odd i) (h : x ∣ w ^ i + 1) :
    x ≤ w ^ (i - 1) + 1 := by
  refine ((lS_29 w i x hw hi hx).2.2 ho h).trans (max_le ?_ (Nat.div_le_of_le_mul ?_))
  · have : w ^ 1 ≤ w ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at this; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have e : (w + 1) * (w ^ j + 1) = w ^ j * w + 1 + (w + w ^ j) := by ring
    rw [e]; exact Nat.le_add_right _ _

end factors

end TF

open TF

theorem lS_num : LS_num := by
  intro d hv
  have hd := hv.1
  have h28 := lS_28 d hd
  have hq := d.one_lt_fieldOrder
  have hq2 : 2 ^ 1 ≤ d.fieldOrder := by rw [pow_one]; exact hq
  have hpq : d.characteristic ≤ d.fieldOrder := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
    exact Nat.le_self_pow d.fieldExponent_pos.ne' _
  have hdvd : lieOrder d ∣ inndiagOrder d := by
    rw [← TD.order_mul_diag d hd]; exact dvd_mul_right _ _
  -- a prime divisor is the characteristic, or divides the other factor
  have hchar : ∀ (x k P : ℕ), x.Prime → x ∣ d.fieldOrder ^ k * P → x ≤ d.fieldOrder ∨ x ∣ P := by
    intro x k P hx h
    rcases hx.dvd_mul.1 h with h1 | h1
    · left
      have h2 := hx.dvd_of_dvd_pow h1
      rw [LieTypeIndex.fieldOrder_eq_characteristic_pow] at h2
      rw [(Nat.prime_dvd_prime_iff_eq hx d.characteristic_prime).1 (hx.dvd_of_dvd_pow h2)]
      exact hpq
    · exact .inr h1
  have hpow : ∀ i j, i ≤ j → d.fieldOrder ^ i ≤ d.fieldOrder ^ j := fun i j h ↦
    Nat.pow_le_pow_right (by omega) h
  have hpr : ∀ (x : ℕ) (s : Finset ℕ) (g : ℕ → ℕ), x.Prime → x ∣ ∏ i ∈ s, g i → ∃ i ∈ s, x ∣ g i :=
    fun x s g hx h ↦ (hx.prime.dvd_finsetProd_iff g).1 h
  -- the plain criterion `Y ≥ q^b`, `2b² + b ≥ D`
  have crit : ∀ b Y : ℕ, d.fieldOrder ^ b ≤ Y → orderExp d ≤ 2 * b ^ 2 + b →
      (lieOrder d : ℝ) ≤ (Y : ℝ) ^ (2 * Real.logb 2 Y + 1) := by
    intro b Y hY hD
    refine good_of (a := 0) (b := b) (c := 1) hq2 h28 (by simpa using hY) fun L hL ↦ ?_
    have h1 : (orderExp d : ℝ) ≤ 2 * b ^ 2 + b := by exact_mod_cast hD
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    push_cast at hL ⊢
    have h2 : (orderExp d : ℝ) * L ≤ (2 * b ^ 2 + b) * L := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : (b : ℝ) ^ 2 * L ≤ b ^ 2 * (L * L) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.fieldOrder_A] at *
    have hn : 1 ≤ n := hd.1
    have hp : ∀ x : ℕ, x.Prime → x ∣ lieOrder (.A n q) → x ≤ q.card ∨
        ∃ i, 2 ≤ i ∧ i ≤ n + 1 ∧ x ∣ q.card ^ i - 1 := by
      intro x hx h
      rcases hchar x _ _ hx (h.trans hdvd) with h1 | h1
      · exact .inl h1
      · obtain ⟨i, hi, h2⟩ := hpr x _ _ hx h1
        exact .inr ⟨i, (mem_Icc.1 hi).1, (mem_Icc.1 hi).2, h2⟩
    by_cases h1 : n = 1
    · subst h1
      have hdeg : q.card ≤ 2 * degLow (.A 1 q) + 1 := by
        simp only [degLow, if_true]
        rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_left 2 (q.card - 1)) with h | h
        · rw [h, Nat.div_one]; omega
        · rw [h]; have := Nat.gcd_dvd_right 2 (q.card - 1); rw [h] at this; omega
      refine ⟨fun x hx h ↦ ?_, crit 1 _ (by rw [pow_one]; omega) (by simp only [orderExp]; norm_num)⟩
      rcases hp x hx h with h2 | ⟨i, h2, h3, h4⟩
      · omega
      · obtain rfl : i = 2 := by omega
        have := f_even hq hx 1 le_rfl h4
        rw [pow_one] at this; omega
    by_cases h2 : n = 2 ∧ q.card = 4
    · obtain ⟨rfl, h4⟩ := h2
      have hN : lieOrder (.A 2 q) = 20160 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.A 2 q) = 2 := by
        simp only [degLow, h4]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7} (by decide) 6 (by decide +kernel),
        good_small 8 (by norm_num) (by norm_num) (by norm_num)⟩
    have hdeg : degLow (.A n q) = q.card ^ n - 1 := by simp only [degLow]; rw [if_neg h1, if_neg h2]
    have hq0 : 1 ≤ q.card ^ n := Nat.one_le_pow _ _ (by omega)
    rw [hdeg]
    refine ⟨fun x hx h ↦ ?_, crit n _ (by omega) (by
      change (n + 1) ^ 2 - 1 ≤ _
      have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      have e2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
      rw [e]; omega)⟩
    have := hpow 1 n hn
    rw [pow_one] at this
    rcases hp x hx h with h3 | ⟨i, h3, h4, h5⟩
    · omega
    · have h6 := f_any hq hx i h3 h5
      have h7 := hpow (i - 1) n (by omega)
      omega
  | twistedA n q =>
    simp only [LieTypeIndex.fieldOrder_twistedA] at *
    have hn : 2 ≤ n := hd.1
    by_cases h1 : n = 3 ∧ q.card = 2
    · obtain ⟨rfl, h4⟩ := h1
      have hN : lieOrder (.twistedA 3 q) = 25920 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.twistedA 3 q) = 2 := by
        simp only [degLow, h4]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7} (by decide) 6 (by decide +kernel),
        good_small 8 (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases h2 : n = 3 ∧ q.card = 3
    · obtain ⟨rfl, h4⟩ := h2
      have hN : lieOrder (.twistedA 3 q) = 3265920 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.twistedA 3 q) = 5 := by
        simp only [degLow, h4]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7} (by decide) 8 (by decide +kernel),
        good_small 11 (by norm_num) (by norm_num) (by norm_num)⟩
    by_cases h3 : n = 5 ∧ q.card = 2
    · obtain ⟨rfl, h4⟩ := h3
      have hN : lieOrder (.twistedA 5 q) = 9196830720 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.twistedA 5 q) = 8 := by
        simp only [degLow, h4]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7, 11} (by decide) 15 (by decide +kernel),
        good_small 12 (by norm_num) (by norm_num) (by norm_num)⟩
    have hdeg : degLow (.twistedA n q) = (q.card - 1) * q.card ^ (n - 1) := by
      simp only [degLow]; rw [if_neg h1, if_neg h2, if_neg h3]
    have hY : q.card ^ n ≤ 2 * degLow (.twistedA n q) := by
      rw [hdeg, show n = n - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
      calc q.card ^ (n - 1) * q.card ≤ q.card ^ (n - 1) * (2 * (q.card - 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    refine ⟨fun x hx h ↦ ?_, crit n _ (by omega) (by simp only [orderExp]; nlinarith)⟩
    have h5 := hpow 1 n (by omega)
    rw [pow_one] at h5
    rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
    · omega
    obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
    rw [mem_Icc] at hi
    rw [twistedFactor] at h6
    split_ifs at h6 with he
    · obtain ⟨c, rfl⟩ := he.two_dvd
      have h7 := f_even hq hx c (by omega) h6
      have h8 := hpow c n (by omega)
      omega
    · have h7 := f_plus hq hx i hi.1 (Nat.not_even_iff_odd.1 he) h6
      have h8 := hpow (i - 1) n (by omega)
      omega
  | B n q =>
    simp only [LieTypeIndex.fieldOrder_B] at *
    have hn : 2 ≤ n := hd.1
    by_cases h1 : n = 2 ∨ q.p = 2
    · have hY : q.card ^ n ≤ 2 * degLow (.B n q) + 1 := by
        have h2 := hpow 0 n (by omega)
        simp only [degLow]; rw [if_pos h1]
        have h3 := Nat.div_mul_le_self (q.card ^ n - 1) 2
        rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_left 2 (q.card - 1)) with h | h
        · rw [h, Nat.div_one]; omega
        · rw [h]
          have h4 : 2 ∣ q.card - 1 := h ▸ Nat.gcd_dvd_right 2 (q.card - 1)
          have h5 : 2 ∣ q.card ^ n - 1 := h4.trans (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 n)
          rw [pow_zero] at h2; omega
      refine ⟨fun x hx h ↦ ?_, crit n _ (by omega) (by simp only [orderExp]; exact le_of_eq (by ring))⟩
      have h5 := hpow 1 n (by omega)
      rw [pow_one] at h5
      rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
      · omega
      obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
      rw [mem_Icc] at hi
      have h7 := f_even hq hx i hi.1 h6
      have h8 := hpow i n hi.2
      omega
    push Not at h1
    by_cases h2 : n = 3 ∧ q.card = 3
    · obtain ⟨rfl, h4⟩ := h2
      have hN : lieOrder (.B 3 q) = 4585351680 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.B 3 q) = 6 := by
        simp only [degLow, h4]; simp [h1.2]
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7, 13} (by decide) 12 (by decide +kernel),
        good_small 11 (by norm_num) (by norm_num) (by norm_num)⟩
    have hdeg : degLow (.B n q) = q.card ^ (2 * n - 3) := by
      simp only [degLow]; rw [if_neg (by omega), if_neg h2]
    rw [hdeg]
    refine ⟨fun x hx h ↦ ?_, crit (2 * n - 3) _ (by omega) ?_⟩
    · have h5 := hpow 1 (2 * n - 3) (by omega)
      rw [pow_one] at h5
      rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
      · omega
      obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
      rw [mem_Icc] at hi
      have h7 := f_even hq hx i hi.1 h6
      have h8 := hpow i (2 * n - 3) (by omega)
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp only [orderExp, show 2 * (m + 3) - 3 = 2 * m + 3 by omega]; nlinarith
  | C n q =>
    simp only [LieTypeIndex.fieldOrder_C] at *
    have hn : 3 ≤ n := hd.1
    have h2 := hpow 0 n (by omega)
    rw [pow_zero] at h2
    have hY : q.card ^ n ≤ 2 * degLow (.C n q) + 2 := by simp only [degLow]; omega
    refine ⟨fun x hx h ↦ ?_, crit n _ (by omega) (by simp only [orderExp]; exact le_of_eq (by ring))⟩
    have h5 := hpow 1 n (by omega)
    rw [pow_one] at h5
    rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
    · omega
    obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
    rw [mem_Icc] at hi
    have h7 := f_even hq hx i hi.1 h6
    have h8 := hpow i n hi.2
    omega
  | D n q =>
    simp only [LieTypeIndex.fieldOrder_D] at *
    have hn : 4 ≤ n := hd
    by_cases h2 : n = 4 ∧ q.card = 2
    · obtain ⟨rfl, h4⟩ := h2
      have hN : lieOrder (.D 4 q) = 174182400 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h4]; decide +kernel
      have hdeg : degLow (.D 4 q) = 7 := by
        simp only [degLow, h4]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7} (by decide) 14 (by decide +kernel),
        good_small 12 (by norm_num) (by norm_num) (by norm_num)⟩
    have hdeg : degLow (.D n q) = q.card ^ (2 * n - 4) := by simp only [degLow]; rw [if_neg h2]
    rw [hdeg]
    refine ⟨fun x hx h ↦ ?_, crit (2 * n - 4) _ (by omega) ?_⟩
    · have h5 := hpow 1 (2 * n - 4) (by omega)
      rw [pow_one] at h5
      rw [show inndiagOrder (.D n q) = q.card ^ (n * (n - 1)) * ((q.card ^ n - 1) *
        ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)) from mul_assoc _ _ _] at hdvd
      rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
      · omega
      rcases hx.dvd_mul.1 h4 with h4 | h4
      · have h7 := f_any hq hx n (by omega) h4
        have h8 := hpow (n - 1) (2 * n - 4) (by omega)
        omega
      obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
      rw [mem_Icc] at hi
      have h7 := f_even hq hx i hi.1 h6
      have h8 := hpow i (2 * n - 4) (by omega)
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp only [orderExp, show 2 * (m + 4) - 4 = 2 * m + 4 by omega,
        show 2 * (m + 4) - 1 = 2 * m + 7 by omega]; nlinarith
  | twistedD n q =>
    simp only [LieTypeIndex.fieldOrder_twistedD] at *
    have hn : 4 ≤ n := hd
    simp only [degLow]
    refine ⟨fun x hx h ↦ ?_, crit (2 * n - 4) _ (by omega) ?_⟩
    · have h5 := hpow 1 (2 * n - 4) (by omega)
      rw [pow_one] at h5
      rw [show inndiagOrder (.twistedD n q) = q.card ^ (n * (n - 1)) * ((q.card ^ n + 1) *
        ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)) from mul_assoc _ _ _] at hdvd
      rcases hchar x _ _ hx (h.trans hdvd) with h4 | h4
      · omega
      rcases hx.dvd_mul.1 h4 with h4 | h4
      · have h7 := Nat.le_of_dvd (by omega) h4
        have h8 := hpow n (2 * n - 4) (by omega)
        omega
      obtain ⟨i, hi, h6⟩ := hpr x _ _ hx h4
      rw [mem_Icc] at hi
      have h7 := f_even hq hx i hi.1 h6
      have h8 := hpow i (2 * n - 4) (by omega)
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp only [orderExp, show 2 * (m + 4) - 4 = 2 * m + 4 by omega,
        show 2 * (m + 4) - 1 = 2 * m + 7 by omega]; nlinarith
  | E6 q =>
    simp only [LieTypeIndex.fieldOrder_E6] at *
    simp only [degLow]
    refine ⟨fun x hx h ↦ ?_, crit 10 _ (by omega) (by simp only [orderExp]; norm_num)⟩
    have h1 := hpow 1 10 (by norm_num); have h2 := hpow 4 10 (by norm_num)
    have h3 := hpow 3 10 (by norm_num); have h4 := hpow 8 10 (by norm_num)
    have h5 := hpow 6 10 (by norm_num)
    rw [pow_one] at h1
    rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
    · omega
    simp only [hx.dvd_mul] at h6
    rcases h6 with ((((h6 | h6) | h6) | h6) | h6) | h6
    · have := f_even hq hx 1 (by norm_num) h6; rw [pow_one] at this; omega
    · have : x ≤ 2 * q.card ^ 4 := f_any hq hx 5 (by norm_num) h6; omega
    · have := f_even hq hx 3 (by norm_num) h6; omega
    · have := f_even hq hx 4 (by norm_num) h6; omega
    · have : x ≤ 2 * q.card ^ 8 := f_any hq hx 9 (by norm_num) h6; omega
    · have := f_even hq hx 6 (by norm_num) h6; omega
  | twistedE6 q =>
    simp only [LieTypeIndex.fieldOrder_twistedE6] at *
    simp only [degLow]
    refine ⟨fun x hx h ↦ ?_, good_of (a := 1) (b := 6) (c := 1) hq2 h28 (by omega) fun L hL ↦ ?_⟩
    · have h1 := hpow 1 6 (by norm_num); have h2 := hpow 4 6 (by norm_num)
      have h3 := hpow 3 6 (by norm_num)
      rw [pow_one] at h1
      rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
      · omega
      simp only [hx.dvd_mul] at h6
      rcases h6 with ((((h6 | h6) | h6) | h6) | h6) | h6
      · have := f_even hq hx 1 (by norm_num) h6; rw [pow_one] at this; omega
      · have : x ≤ q.card ^ 4 + 1 := f_plus hq hx 5 (by norm_num) (by decide) h6; omega
      · have := f_even hq hx 3 (by norm_num) h6; omega
      · have := f_even hq hx 4 (by norm_num) h6; omega
      · -- `q^9 + 1 = (q^3 + 1)(q^6 - q^3 + 1)`
        have e : q.card ^ 9 + 1 = (q.card ^ 3 + 1) * (q.card ^ 6 - q.card ^ 3 + 1) := by
          zify [h3]; ring
        rw [e] at h6
        rcases hx.dvd_mul.1 h6 with h7 | h7
        · have := Nat.le_of_dvd (by omega) h7; omega
        · have := Nat.le_of_dvd (by omega) h7; omega
      · have := f_even hq hx 6 (by norm_num) h6; omega
    · simp only [orderExp]; push_cast at hL ⊢; nlinarith
  | E7 q =>
    simp only [LieTypeIndex.fieldOrder_E7] at *
    simp only [degLow]
    refine ⟨fun x hx h ↦ ?_, crit 16 _ (by omega) (by simp only [orderExp]; norm_num)⟩
    rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
    · have h1 := hpow 1 16 (by norm_num); rw [pow_one] at h1; omega
    simp only [hx.dvd_mul] at h6
    have key : ∀ i, 1 ≤ i → i ≤ 16 → x ∣ q.card ^ (2 * i) - 1 → x ≤ 2 * q.card ^ 16 + 3 :=
      fun i h1 h2 h3 ↦ by have := f_even hq hx i h1 h3; have := hpow i 16 h2; omega
    rcases h6 with (((((h6 | h6) | h6) | h6) | h6) | h6) | h6
    exacts [key 1 (by norm_num) (by norm_num) h6, key 3 (by norm_num) (by norm_num) h6,
      key 4 (by norm_num) (by norm_num) h6, key 5 (by norm_num) (by norm_num) h6,
      key 6 (by norm_num) (by norm_num) h6, key 7 (by norm_num) (by norm_num) h6,
      key 9 (by norm_num) (by norm_num) h6]
  | E8 q =>
    simp only [LieTypeIndex.fieldOrder_E8] at *
    simp only [degLow]
    refine ⟨fun x hx h ↦ ?_, crit 28 _ (by omega) (by simp only [orderExp]; norm_num)⟩
    rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
    · have h1 := hpow 1 28 (by norm_num); rw [pow_one] at h1; omega
    simp only [hx.dvd_mul] at h6
    have key : ∀ i, 1 ≤ i → i ≤ 28 → x ∣ q.card ^ (2 * i) - 1 → x ≤ 2 * q.card ^ 28 + 3 :=
      fun i h1 h2 h3 ↦ by have := f_even hq hx i h1 h3; have := hpow i 28 h2; omega
    rcases h6 with ((((((h6 | h6) | h6) | h6) | h6) | h6) | h6) | h6
    exacts [key 1 (by norm_num) (by norm_num) h6, key 4 (by norm_num) (by norm_num) h6,
      key 6 (by norm_num) (by norm_num) h6, key 7 (by norm_num) (by norm_num) h6,
      key 9 (by norm_num) (by norm_num) h6, key 10 (by norm_num) (by norm_num) h6,
      key 12 (by norm_num) (by norm_num) h6, key 15 (by norm_num) (by norm_num) h6]
  | F4 q =>
    simp only [LieTypeIndex.fieldOrder_F4] at *
    by_cases h1 : q.card = 2
    · have hp2 : q.p = 2 := by
        have h2 : q.p ∣ 2 := by rw [← h1, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h2
      have hN : lieOrder (.F4 q) = 3311126603366400 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h1]; decide +kernel
      have hdeg : degLow (.F4 q) = 15 := by
        simp only [degLow, h1]; simp [hp2]
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7, 13, 17} (by decide) 24 (by decide +kernel),
        good_small 15 (by norm_num) (by norm_num) (by norm_num)⟩
    have hdeg : q.card ^ 4 ≤ degLow (.F4 q) := by
      simp only [degLow]; split_ifs
      · exact hpow 4 7 (by norm_num)
      · exact le_rfl
    refine ⟨fun x hx h ↦ ?_, good_of (a := 1) (b := 4) (c := 1) hq2 h28 (by omega) fun L hL ↦ ?_⟩
    · have h2 := hpow 1 4 (by norm_num); have h3 := hpow 3 4 (by norm_num)
      have h4 := hpow 2 4 (by norm_num)
      rw [pow_one] at h2
      rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
      · omega
      simp only [hx.dvd_mul] at h6
      rcases h6 with ((h6 | h6) | h6) | h6
      · have := f_even hq hx 1 (by norm_num) h6; rw [pow_one] at this; omega
      · have := f_even hq hx 3 (by norm_num) h6; omega
      · have := f_even hq hx 4 (by norm_num) h6; omega
      · have h0 := hpow 0 6 (by norm_num)
        have h0' := hpow 0 12 (by norm_num)
        rw [pow_zero] at h0 h0'
        have e : q.card ^ 12 - 1 = (q.card ^ 6 - 1) * ((q.card ^ 2 + 1) *
            (q.card ^ 4 - q.card ^ 2 + 1)) := by zify [h0, h0', h4]; ring
        rw [e] at h6
        rcases hx.dvd_mul.1 h6 with h7 | h7
        · have := f_even hq hx 3 (by norm_num) h7; omega
        rcases hx.dvd_mul.1 h7 with h7 | h7
        · have := Nat.le_of_dvd (by omega) h7; omega
        · have := Nat.le_of_dvd (by omega) h7; omega
    · simp only [orderExp]; push_cast at hL ⊢; nlinarith
  | G2 q =>
    simp only [LieTypeIndex.fieldOrder_G2] at *
    by_cases h1 : q.card = 4
    · have hN : lieOrder (.G2 q) = 251596800 := by
        simp only [lieOrder, inndiagOrder, diagNumber, h1]; decide +kernel
      have hdeg : degLow (.G2 q) = 12 := by
        simp only [degLow, h1]; simp
      rw [hN, hdeg]
      exact ⟨primes_small {2, 3, 5, 7, 13} (by decide) 12 (by decide +kernel),
        good_small 14 (by norm_num) (by norm_num) (by norm_num)⟩
    have h0 := hpow 0 2 (by norm_num)
    rw [pow_zero] at h0
    have hdeg : degLow (.G2 q) = q.card ^ 2 - 1 := by simp only [degLow]; rw [if_neg h1]
    rw [hdeg]
    refine ⟨fun x hx h ↦ ?_, good_of (a := 1) (b := 2) (c := 1) hq2 h28 (by omega) fun L hL ↦ ?_⟩
    · have h2 := hpow 1 2 (by norm_num)
      rw [pow_one] at h2
      rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
      · omega
      rcases hx.dvd_mul.1 h6 with h6 | h6
      · have := f_even hq hx 1 (by norm_num) h6; rw [pow_one] at this; omega
      · have h0' := hpow 0 6 (by norm_num)
        rw [pow_zero] at h0'
        have e : q.card ^ 6 - 1 = (q.card ^ 2 - 1) * ((q.card ^ 2 + q.card + 1) *
            (q.card ^ 2 - q.card + 1)) := by zify [h0, h0', h2]; ring
        rw [e] at h6
        rcases hx.dvd_mul.1 h6 with h7 | h7
        · have := f_even hq hx 1 (by norm_num) h7; rw [pow_one] at this; omega
        rcases hx.dvd_mul.1 h7 with h7 | h7
        · have := Nat.le_of_dvd (by omega) h7; omega
        · have := Nat.le_of_dvd (by omega) h7; omega
    · simp only [orderExp]; push_cast at hL ⊢; nlinarith
  | trialityD4 q =>
    simp only [LieTypeIndex.fieldOrder_trialityD4] at *
    simp only [degLow]
    have h2 := hpow 2 4 (by norm_num); have h3 := hpow 3 5 (by norm_num)
    have h4 := hpow 4 5 (by norm_num); have h5 := hpow 1 5 (by norm_num)
    have h9 := hpow 2 5 (by norm_num)
    rw [pow_one] at h5
    have hY : q.card ^ 5 ≤ 2 * (q.card ^ 3 * (q.card ^ 2 - 1)) := by
      have e : 2 * (q.card ^ 3 * (q.card ^ 2 - 1)) = q.card ^ 3 * (2 * (q.card ^ 2 - 1)) := by ring
      rw [e, show 5 = 3 + 2 by norm_num, pow_add]
      refine Nat.mul_le_mul_left _ ?_
      have := Nat.pow_le_pow_left (show 2 ≤ q.card from hq) 2; omega
    refine ⟨fun x hx h ↦ ?_, crit 5 _ (by omega) (by simp only [orderExp]; norm_num)⟩
    have hbig : q.card ^ 4 + q.card ^ 2 + 1 ≤ q.card ^ 5 + 3 := by
      have h7 : q.card ^ 2 ≤ q.card ^ 4 := h2
      have h8 : 2 * q.card ^ 4 ≤ q.card ^ 5 := by
        rw [show 5 = 4 + 1 by norm_num, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hq
      omega
    rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
    · omega
    simp only [hx.dvd_mul] at h6
    rcases h6 with (h6 | h6) | h6
    · have e : q.card ^ 8 + q.card ^ 4 + 1 = (q.card ^ 4 - q.card ^ 2 + 1) *
          (q.card ^ 4 + q.card ^ 2 + 1) := by zify [h2]; ring
      rw [e] at h6
      rcases hx.dvd_mul.1 h6 with h7 | h7
      · have := Nat.le_of_dvd (by omega) h7; omega
      · have := Nat.le_of_dvd (by omega) h7; omega
    · have := f_even hq hx 3 (by norm_num) h6; omega
    · have := f_even hq hx 1 (by norm_num) h6; rw [pow_one] at this; omega
  | suzuki m =>
    simp only [LieTypeIndex.fieldOrder_suzuki] at *
    have hm : 1 ≤ m := hd
    have hdeg : degLow (.suzuki m) = 2 ^ (2 * m + 1) - 1 := by
      simp only [degLow]; split_ifs with h
      · subst h; norm_num
      · rfl
    rw [hdeg]
    refine ⟨fun x hx h ↦ ?_, good_of (a := 1) (b := 1) (c := 1) hq2 h28 (by rw [pow_one, pow_one]; omega)
      fun L hL ↦ ?_⟩
    · rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
      · omega
      rcases hx.dvd_mul.1 h6 with h6 | h6
      · have hr : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right two_pos (by omega)
        have hr2 : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
          rw [← pow_add, ← pow_succ']; congr 1; ring
        generalize 2 ^ (2 * m + 1) = Q at *
        generalize 2 ^ (m + 1) = r at *
        have e : Q ^ 2 + 1 = (Q - r + 1) * (Q + r + 1) := by zify [hr] at hr2 ⊢; linarith [hr2]
        rw [e] at h6
        rcases hx.dvd_mul.1 h6 with h7 | h7
        · have := Nat.le_of_dvd (by omega) h7; omega
        · have := Nat.le_of_dvd (by omega) h7; omega
      · have := Nat.le_of_dvd (by omega) h6; omega
    · simp only [orderExp]; push_cast at hL ⊢; nlinarith
  | reeG2 m =>
    simp only [LieTypeIndex.fieldOrder_reeG2] at *
    simp only [degLow]
    simp only [inndiagOrder] at hdvd
    generalize 3 ^ (2 * m + 1) = Q at *
    have h2 := hpow 1 2 (by norm_num)
    rw [pow_one] at h2
    have hY : Q ^ 2 ≤ 2 * (Q * (Q - 1)) := by
      have e : 2 * (Q * (Q - 1)) = Q * (2 * (Q - 1)) := by ring
      rw [e, pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨fun x hx h ↦ ?_, crit 2 _ (by omega) (by simp only [orderExp]; norm_num)⟩
    rcases hchar x _ _ hx (h.trans hdvd) with h6 | h6
    · omega
    rcases hx.dvd_mul.1 h6 with h6 | h6
    · have : x ≤ Q ^ 2 + 1 := f_plus hq hx 3 (by norm_num) (by decide) h6; omega
    · have := Nat.le_of_dvd (by omega) h6; omega
  | reeF4 m =>
    simp only [LieTypeIndex.fieldOrder_reeF4] at *
    simp only [degLow]
    have hm : 1 ≤ m := hd
    have hq3 : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 := hpow 1 2 (by norm_num)
    rw [pow_one] at h2
    refine ⟨fun x hx h ↦ ?_, good_of (a := 1) (b := 2) (c := 3) hq3 h28 (by omega) fun L hL ↦ ?_⟩
    · have hr2 : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; ring
      have hr : 2 * 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
      have hdvd' := h.trans hdvd
      simp only [inndiagOrder] at hdvd'
      have hc := hchar x 12 _ hx hdvd'
      generalize 2 ^ (2 * m + 1) = Q at *
      generalize 2 ^ (m + 1) = r at *
      norm_num at hq3
      have hQQ : 8 * Q ≤ Q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hq3
      have hrQ : 2 * (r * Q) ≤ Q ^ 2 := by rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_right _ hr
      rcases hc with h6 | h6
      · omega
      simp only [hx.dvd_mul] at h6
      rcases h6 with ((h6 | h6) | h6) | h6
      · have h24 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have e1 : Q ^ 6 + 1 = (Q ^ 2 + 1) * (Q ^ 4 - Q ^ 2 + 1) := by zify [h24]; ring
        have h7 : r * Q + r ≤ Q ^ 2 + Q + 1 := by nlinarith
        have e2 : Q ^ 4 - Q ^ 2 + 1 = (Q ^ 2 + Q + 1 - (r * Q + r)) * (Q ^ 2 + r * Q + Q + r + 1) := by
          zify [h24, h7] at hr2 ⊢
          linear_combination ((Q : ℤ) + 1) ^ 2 * hr2
        rw [e1, e2] at h6
        simp only [hx.dvd_mul] at h6
        rcases h6 with h6 | h6 | h6
        · have := Nat.le_of_dvd (by omega) h6; omega
        · have h8 : 0 < Q ^ 2 + Q + 1 - (r * Q + r) := by
            have : r * Q + r < Q ^ 2 + Q + 1 := by nlinarith
            omega
          have := Nat.le_of_dvd h8 h6; omega
        · have := Nat.le_of_dvd (by omega) h6; omega
      · have := f_even (w := Q) (by omega) hx 2 (by norm_num) h6; omega
      · have : x ≤ Q ^ 2 + 1 :=
          f_plus (w := Q) (by omega) hx 3 (by norm_num) (by decide) h6
        omega
      · have := Nat.le_of_dvd (by omega) h6; omega
    · simp only [orderExp]; push_cast at hL ⊢; nlinarith
  | tits =>
    have hN : lieOrder .tits = 17971200 := by simp [lieOrder, inndiagOrder, diagNumber]
    have hdeg : degLow .tits = 8 := rfl
    rw [hN, hdeg]
    exact ⟨primes_small {2, 3, 5, 13} (by decide) 12 (by decide +kernel),
      good_small 12 (by norm_num) (by norm_num) (by norm_num)⟩

end Kourovka.Blueprint
