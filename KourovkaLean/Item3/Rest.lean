import KourovkaLean.Item3.Orders

/-!
# Item 3: cyclotomic tables, ³D₄ and ²F₄, small groups
-/

namespace Kourovka.Item3

open Finset

/-! ### Degree sums and cyclotomic tables -/

theorem degreeSums : DegreeSums := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, by decide⟩
  · have h1 : 2 * ∑ i ∈ Icc 2 (ℓ + 1), i = ℓ * (ℓ + 1) + 2 * ℓ := by
      induction ℓ with
      | zero => simp
      | succ ℓ ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
    have h2 : 2 ∣ ℓ * (ℓ + 1) := (Nat.even_mul_succ_self ℓ).two_dvd
    obtain ⟨k, hk⟩ := h2
    have h3 : ℓ * (ℓ + 2) = ℓ * (ℓ + 1) + ℓ := by ring
    omega
  · have h1 : ∑ i ∈ Icc 1 ℓ, 2 * i = ℓ * ℓ + ℓ := by
      induction ℓ with
      | zero => simp
      | succ ℓ ih => rw [sum_Icc_succ_top (by omega), ih]; ring
    have h2 : ℓ * (2 * ℓ) = 2 * (ℓ * ℓ) := by ring
    have h3 : ℓ * (2 * ℓ + 1) = 2 * (ℓ * ℓ) + ℓ := by ring
    omega
  · rcases Nat.eq_zero_or_pos ℓ with rfl | h
    · simp
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have h1 : ∑ i ∈ Icc 1 m, 2 * i = m * m + m := by
      clear h
      induction m with
      | zero => simp
      | succ ℓ ih => rw [sum_Icc_succ_top (by omega), ih]; ring
    simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, h1]
    have h2 : (m + 1) * (2 * m) = 2 * (m * m + m) := by ring
    have h3 : (m + 1) * (2 * m + 1) = 2 * (m * m) + 3 * m + 1 := by ring
    omega

open Polynomial in
theorem xpow (d : ℕ) (hd : 0 < d) (s : Finset ℕ) (hs : d.divisors = s) :
    (X ^ d - 1 : ℤ[X]) = ∏ e ∈ s, cyclotomic e ℤ := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hd, hs]

theorem cyclotomicTables : CyclotomicTables := by
  have h2 := xpow 2 (by norm_num) {1, 2} (by decide)
  have h5 := xpow 5 (by norm_num) {1, 5} (by decide)
  have h6 := xpow 6 (by norm_num) {1, 2, 3, 6} (by decide)
  have h8 := xpow 8 (by norm_num) {1, 2, 4, 8} (by decide)
  have h9 := xpow 9 (by norm_num) {1, 3, 9} (by decide)
  have h10 := xpow 10 (by norm_num) {1, 2, 5, 10} (by decide)
  have h12 := xpow 12 (by norm_num) {1, 2, 3, 4, 6, 12} (by decide)
  have h14 := xpow 14 (by norm_num) {1, 2, 7, 14} (by decide)
  have h18 := xpow 18 (by norm_num) {1, 2, 3, 6, 9, 18} (by decide)
  have h20 := xpow 20 (by norm_num) {1, 2, 4, 5, 10, 20} (by decide)
  have h24 := xpow 24 (by norm_num) {1, 2, 3, 4, 6, 8, 12, 24} (by decide)
  have h30 := xpow 30 (by norm_num) {1, 2, 3, 5, 6, 10, 15, 30} (by decide +kernel)
  intro T hT
  simp only [excTypes, List.mem_cons, List.not_mem_nil, or_false] at hT
  generalize hf : (fun e ↦ Polynomial.cyclotomic e ℤ) = f at *
  have hf' : ∀ e, Polynomial.cyclotomic e ℤ = f e := fun e ↦ by rw [← hf]
  try simp only [hf'] at h2 h5 h6 h8 h9 h10 h12 h14 h18 h20 h24 h30
  rcases hT with rfl | rfl | rfl | rfl | rfl <;>
    simp only [typeG2, typeF4, typeE6, typeE7, typeE8, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, hf', h2, h5, h6, h8, h9, h10, h12, h14, h18, h20, h24, h30] <;>
    simp <;> ring

theorem mu_eq_zero : ∀ T ∈ excTypes, ∀ e, 30 < e → T.mu e = 0 := by
  have h : ∀ T ∈ excTypes, ∀ x ∈ T.cyclo, x.1 ≤ 30 := by decide
  intro T hT e he
  have h1 : (T.cyclo.filter fun x ↦ x.1 = e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxe
    have := h T hT x hx
    have : x.1 = e := by simpa using hxe
    omega
  rw [ExcType.mu, h1]; rfl

theorem mu_table1 : ∀ T ∈ excTypes, ∀ e < 31, T.mu e * e.totient ≤ T.rank := by decide +kernel

theorem mu_table2 : ∀ T ∈ excTypes, ∀ e < 31, 1 ≤ e →
    ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29],
      (p ^ ∑ i ∈ Icc 1 4, T.mu (e * p ^ i)) ^ 3 ≤ 3 ^ (2 * T.rank) := by decide +kernel

theorem mu_table3 : ∀ e < 31, 1 ≤ e → ¬ 3 ∣ e →
    ∑ i ∈ Icc 1 4, typeG2.mu (e * 3 ^ i) ≤ 1 ∧ ∑ i ∈ Icc 1 4, typeF4.mu (e * 3 ^ i) ≤ 2 ∧
    ∑ i ∈ Icc 1 4, typeE6.mu (e * 3 ^ i) ≤ 4 ∧ ∑ i ∈ Icc 1 4, typeE7.mu (e * 3 ^ i) ≤ 4 ∧
    ∑ i ∈ Icc 1 4, typeE8.mu (e * 3 ^ i) ≤ 5 := by decide +kernel

theorem mu_table4 : ∀ p ∈ [5, 7, 11, 13, 17, 19, 23, 29], ∀ e < 31, 1 ≤ e → ¬ p ∣ e →
    ∑ i ∈ Icc 1 4, typeG2.mu (e * p ^ i) = 0 ∧ ∑ i ∈ Icc 1 4, typeF4.mu (e * p ^ i) = 0 ∧
    ∑ i ∈ Icc 1 4, typeE6.mu (e * p ^ i) ≤ (if p = 5 then 1 else 0) ∧
    ∑ i ∈ Icc 1 4, typeE7.mu (e * p ^ i) ≤ (if p = 5 ∨ p = 7 then 1 else 0) ∧
    ∑ i ∈ Icc 1 4, typeE8.mu (e * p ^ i) ≤ (if p = 5 then 2 else if p = 7 then 1 else 0) := by
  decide +kernel

theorem mu_sum_zero {T : ExcType} (hT : T ∈ excTypes) {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (h : 31 ≤ e ∨ 31 ≤ p) : ∑ i ∈ Icc 1 4, T.mu (e * p ^ i) = 0 := by
  refine sum_eq_zero fun i hi ↦ mu_eq_zero T hT _ ?_
  have h1 : p ≤ p ^ i := Nat.le_self_pow (by have := mem_Icc.1 hi; omega) p
  rcases h with h | h <;> nlinarith

theorem multiplicityBounds : MultiplicityBounds := by
  have m1 : typeG2 ∈ excTypes := by simp [excTypes]
  have m2 : typeF4 ∈ excTypes := by simp [excTypes]
  have m3 : typeE6 ∈ excTypes := by simp [excTypes]
  have m4 : typeE7 ∈ excTypes := by simp [excTypes]
  have m5 : typeE8 ∈ excTypes := by simp [excTypes]
  refine ⟨fun T hT e ↦ ?_, fun T hT p e hp hp2 he hpe ↦ ?_, fun e he h3 ↦ ?_,
    fun p e hp hp5 he hpe ↦ ?_⟩
  · by_cases h : e < 31
    · exact mu_table1 T hT e h
    · rw [mu_eq_zero T hT e (by omega), zero_mul]; exact Nat.zero_le _
  · by_cases h : e < 31 ∧ p < 31
    · exact mu_table2 T hT e h.1 he p (prime_lt_31 p h.2 hp hp2)
    · rw [mu_sum_zero hT hp.pos he (by omega), pow_zero, one_pow]
      exact Nat.one_le_pow _ _ (by norm_num)
  · by_cases h : e < 31
    · exact mu_table3 e h he h3
    · have h' : 31 ≤ e ∨ 31 ≤ 3 := .inl (by omega)
      rw [mu_sum_zero m1 (by norm_num) he h', mu_sum_zero m2 (by norm_num) he h',
        mu_sum_zero m3 (by norm_num) he h', mu_sum_zero m4 (by norm_num) he h',
        mu_sum_zero m5 (by norm_num) he h']
      omega
  · by_cases h : e < 31 ∧ p < 31
    · have h1 := prime_lt_31 p h.2 hp (by omega)
      refine mu_table4 p ?_ e h.1 he hpe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
      omega
    · have h' : 31 ≤ e ∨ 31 ≤ p := by omega
      rw [mu_sum_zero m1 hp.pos he h', mu_sum_zero m2 hp.pos he h',
        mu_sum_zero m3 hp.pos he h', mu_sum_zero m4 hp.pos he h', mu_sum_zero m5 hp.pos he h']
      exact ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ### ³D₄ and ²F₄ -/

open Polynomial in
theorem cyclo_vals (W : ℤ) : (cyclotomic 1 ℤ).eval W = W - 1 ∧ (cyclotomic 2 ℤ).eval W = W + 1 ∧
    (cyclotomic 3 ℤ).eval W = W ^ 2 + W + 1 ∧ (cyclotomic 4 ℤ).eval W = W ^ 2 + 1 ∧
    (cyclotomic 6 ℤ).eval W = W ^ 2 - W + 1 := by
  have h4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [sum_range_succ] at h
    rw [h]; ring
  have h6 : cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
    have h := xpow 6 (by norm_num) {1, 2, 3, 6} (by decide)
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_singleton, cyclotomic_one, cyclotomic_two, cyclotomic_three] at h
    have h0 : ((X : ℤ[X]) - 1) * ((X + 1) * (X ^ 2 + X + 1)) ≠ 0 := by
      have a1 : (X : ℤ[X]) - 1 ≠ 0 := X_sub_C_ne_zero 1
      have a2 : (X : ℤ[X]) + 1 ≠ 0 := X_add_C_ne_zero 1
      have a3 : (X : ℤ[X]) ^ 2 + X + 1 ≠ 0 := by
        rw [← cyclotomic_three]; exact cyclotomic_ne_zero 3 ℤ
      exact mul_ne_zero a1 (mul_ne_zero a2 a3)
    refine mul_left_cancel₀ h0 ?_
    calc _ = (X : ℤ[X]) ^ 6 - 1 := by rw [h]; ring
      _ = _ := by ring
  refine ⟨by simp, by simp, by simp [cyclotomic_three], by simp [h4], by simp [h6]⟩

theorem pPart_three_dvd {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6)
    (hp2 : p ≠ 2) : pPart p (n : ℤ) ≤ 3 := by
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  rw [pPart_eq_pp hp.out (by omega) (by
    have h5 : 3 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left h3 4
    omega)]
  rcases eq_or_lt_of_le h3 with rfl | h4
  · rcases hn with rfl | rfl | rfl | rfl <;> decide
  · have h5 : ¬ p ∣ n := by
      intro h
      have h6 : p ∣ 6 := h.trans (by rcases hn with rfl | rfl | rfl | rfl <;> norm_num)
      have h7 : p ∣ 2 * 3 := h6
      rcases hp.out.dvd_mul.1 h7 with h8 | h8
      · have := Nat.le_of_dvd (by norm_num) h8; omega
      · have := Nat.le_of_dvd (by norm_num) h8; omega
    have h6 : n % p ≠ 0 := fun h ↦ h5 (Nat.dvd_of_mod_eq_zero h)
    rw [pp, ite_eq_left h6]; norm_num

theorem boundTwisted : BoundTwisted := by
  intro p w hp hp2 hw hpw
  have := Fact.mk hp
  have hW2 : 2 ≤ (w : ℤ).natAbs := by simpa using hw
  have hpW : ¬ (p : ℤ) ∣ (w : ℤ) := by exact_mod_cast hpw
  have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
  have d2 := not_dvd_two (p := p) hp2
  have hunit : ¬ (p : ℤ) ∣ 1 := fun h ↦
    hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  obtain ⟨v1, v2, v3, v4, v6⟩ := cyclo_vals (w : ℤ)
  have hq := pPart_le_cyclotomic hW2 hpW
  have n12 : (w : ℤ) ^ 4 - w ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg ((w : ℤ) ^ 2 - 1)]
  have b12 : ((w : ℤ) ^ 4 - w ^ 2 + 1).natAbs ≤ (w ^ 2 + 1) ^ 2 := by
    zify
    rw [abs_of_nonneg (by nlinarith [sq_nonneg ((w : ℤ) ^ 2 - 1)])]
    nlinarith [sq_nonneg (w : ℤ)]
  constructor
  · -- `= (w^6 - 1)² Φ₁₂(w)`
    have n6 : (w : ℤ) ^ 6 - 1 ≠ 0 := pow_sub_one_ne_zero hW2 (by norm_num)
    rw [show ((w : ℤ) ^ 8 + w ^ 4 + 1) * (w ^ 6 - 1) * (w ^ 2 - 1) =
      (w ^ 6 - 1) * (w ^ 6 - 1) * (w ^ 4 - w ^ 2 + 1) by ring,
      pPart_mul (mul_ne_zero n6 n6) n12, pPart_mul n6 n6]
    by_cases h : (p : ℤ) ∣ (w : ℤ) ^ 4 - w ^ 2 + 1
    · have h1 : ¬ (p : ℤ) ∣ (w : ℤ) ^ 6 - 1 := fun h1 ↦ d2 (by
        have := dvd_sub (h.mul_right ((w : ℤ) ^ 2 + 1)) h1
        ring_nf at this; exact this)
      rw [pPart_eq_one h1, one_mul, one_mul]
      refine (pPart_le n12).trans (b12.trans ?_)
      nlinarith [Nat.zero_le w, Nat.pow_le_pow_left (show w ^ 2 + 1 ≤ w ^ 2 + w + 1 by omega) 2]
    · rw [pPart_eq_one h, mul_one]
      have key : pPart p ((w : ℤ) ^ 6 - 1) ≤ (w ^ 2 + w + 1) * 3 := by
        rw [pPart_pow_sub_one hp2 hW2 (by norm_num)]
        split_ifs with he
        · have he' : ord p w ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨he, by norm_num⟩
          rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at he'
          simp only [mem_insert, mem_singleton] at he'
          refine Nat.mul_le_mul (hq.trans ?_) (pPart_three_dvd _ ?_ hp2)
          · rcases he' with e | e | e | e <;> rw [e]
            · rw [v1]; zify; rw [abs_of_nonneg (by omega)]; nlinarith
            · rw [v2]; zify; rw [abs_of_nonneg (by omega)]; nlinarith
            · rw [v3]; zify; rw [abs_of_nonneg (by positivity)]
            · rw [v6]; zify; rw [abs_of_nonneg (by nlinarith)]; omega
          · rcases he' with e | e | e | e <;> rw [e] <;> norm_num
        · nlinarith [Nat.zero_le (w ^ 2)]
      calc _ ≤ ((w ^ 2 + w + 1) * 3) * ((w ^ 2 + w + 1) * 3) := Nat.mul_le_mul key key
        _ = _ := by ring
  · -- `= (w^4 - 1)² Φ₆(w) Φ₁₂(w)`
    have n4 : (w : ℤ) ^ 4 - 1 ≠ 0 := pow_sub_one_ne_zero hW2 (by norm_num)
    have n6 : (w : ℤ) ^ 2 - w + 1 ≠ 0 := by nlinarith
    rw [show ((w : ℤ) ^ 6 + 1) * (w ^ 4 - 1) * (w ^ 3 + 1) * (w - 1) =
      (w ^ 4 - 1) * (w ^ 4 - 1) * (w ^ 2 - w + 1) * (w ^ 4 - w ^ 2 + 1) by ring,
      pPart_mul (mul_ne_zero (mul_ne_zero n4 n4) n6) n12, pPart_mul (mul_ne_zero n4 n4) n6,
      pPart_mul n4 n4]
    have key : pPart p ((w : ℤ) ^ 4 - 1) ≤ w ^ 2 + 1 := by
      rw [pPart_pow_sub_one hp2 hW2 (by norm_num)]
      split_ifs with he
      · have he' : ord p w ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨he, by norm_num⟩
        rw [show Nat.divisors 4 = {1, 2, 4} by decide] at he'
        simp only [mem_insert, mem_singleton] at he'
        have h1 : pPart p ((4 / ord p w : ℕ) : ℤ) = 1 := by
          refine pPart_eq_one fun h ↦ ?_
          have h2 : (p : ℤ) ∣ 2 ^ 2 := h.trans (by
            rcases he' with e | e | e <;> rw [e] <;> norm_num)
          exact d2 ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h2)
        rw [h1, mul_one]
        refine hq.trans ?_
        rcases he' with e | e | e <;> rw [e]
        · rw [v1]; zify; rw [abs_of_nonneg (by omega)]; nlinarith
        · rw [v2]; zify; rw [abs_of_nonneg (by omega)]; nlinarith
        · rw [v4]; zify; rw [abs_of_nonneg (by positivity)]
      · nlinarith [Nat.zero_le (w ^ 2)]
    -- `Φ₄(w) = w² + 1` is never divisible by 3
    have h3 : ∀ d : ℤ, d ∣ (w : ℤ) ^ 2 + 1 → d ∣ 3 → d ∣ 1 := by
      intro d hd hd3
      have h4 : ¬ (3 : ℤ) ∣ (w : ℤ) ^ 2 + 1 := by
        intro h5
        have h6 : (w : ℤ) % 3 = 0 ∨ (w : ℤ) % 3 = 1 ∨ (w : ℤ) % 3 = 2 := by omega
        have h7 : ((w : ℤ) ^ 2 + 1) % 3 = ((w : ℤ) % 3 * ((w : ℤ) % 3) + 1) % 3 := by
          rw [sq, Int.add_emod, Int.mul_emod]; simp [Int.add_emod]
        rcases h6 with h | h | h <;> rw [h] at h7 <;> omega
      have h5 : IsCoprime (3 : ℤ) ((w : ℤ) ^ 2 + 1) :=
        (Int.prime_three.coprime_iff_not_dvd).2 h4
      exact (h5.isUnit_of_dvd' hd3 hd).dvd
    by_cases h12 : (p : ℤ) ∣ (w : ℤ) ^ 4 - w ^ 2 + 1
    · have k1 : ¬ (p : ℤ) ∣ (w : ℤ) ^ 4 - 1 := fun h ↦ by
        -- `w⁴ = 1` gives `w² = 2`, so `4 = 1`, `p = 3`, and `w² + 1 = 3`
        have h5 : (p : ℤ) ∣ 3 := by
          have h6 := dvd_sub h12 h
          have h7 := dvd_add h (h6.mul_right ((w : ℤ) ^ 2 + 2))
          ring_nf at h7; exact h7
        refine hunit (h3 p ?_ h5)
        have h6 := dvd_sub h12 h
        have h7 := dvd_sub h5 h6
        ring_nf at h7 ⊢; exact h7
      have k2 : ¬ (p : ℤ) ∣ (w : ℤ) ^ 2 - w + 1 := fun h ↦ d2 (by
        -- `w³ = -1` and `w⁶ = -1`
        have h6 := h.mul_right (((w : ℤ) + 1) * ((w : ℤ) ^ 3 - 1))
        have h7 := dvd_sub (h12.mul_right ((w : ℤ) ^ 2 + 1)) h6
        ring_nf at h7; exact h7)
      rw [pPart_eq_one k1, pPart_eq_one k2, one_mul, one_mul, one_mul]
      refine (pPart_le n12).trans (b12.trans ?_)
      omega
    rw [pPart_eq_one h12, mul_one]
    have h6 : pPart p ((w : ℤ) ^ 4 - 1) * pPart p ((w : ℤ) ^ 4 - 1) *
        pPart p ((w : ℤ) ^ 2 - w + 1) ≤ (w ^ 2 + 1) * (w ^ 2 + 1) * 3 := by
      by_cases h6 : (p : ℤ) ∣ (w : ℤ) ^ 2 - w + 1
      swap
      · rw [pPart_eq_one h6]
        exact Nat.mul_le_mul (Nat.mul_le_mul key key) (by norm_num)
      by_cases h1 : (p : ℤ) ∣ (w : ℤ) + 1
      · -- `p = 3`, and `Φ₆(w)` has 3-part 3
        have h7 : pPart p ((w : ℤ) ^ 2 - w + 1) ≤ 3 := by
          have h8 : (p : ℤ) ∣ (-(w : ℤ)) - 1 := by
            rw [show (-(w : ℤ)) - 1 = -((w : ℤ) + 1) by ring, dvd_neg]; exact h1
          have h9 : (-(w : ℤ)) ^ 3 - 1 = ((-(w : ℤ)) - 1) * ((w : ℤ) ^ 2 - w + 1) := by ring
          have hne : (-(w : ℤ)) ^ 3 - 1 ≠ 0 := by
            rw [h9]; exact mul_ne_zero (by omega) n6
          have h10 := pPart_lte hp2 h8 hne
          rw [h9, pPart_mul (by omega) n6] at h10
          rw [Nat.eq_of_mul_eq_mul_left (pPart_pos _) h10]
          exact pPart_three_dvd 3 (by norm_num) hp2
        exact Nat.mul_le_mul (Nat.mul_le_mul key key) h7
      · have k1 : ¬ (p : ℤ) ∣ (w : ℤ) ^ 4 - 1 := fun h ↦ h1 (by
          -- `w³ = -1`, so `w⁴ = -w`
          have h7 := dvd_sub (h6.mul_right (((w : ℤ) + 1) * w)) h
          ring_nf at h7 ⊢; exact h7)
        rw [pPart_eq_one k1, one_mul, one_mul]
        refine (pPart_le n6).trans ?_
        zify
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith [sq_nonneg (w : ℤ), sq_nonneg ((w : ℤ) ^ 2)]
    exact h6.trans (le_of_eq (by ring))

/-! ### Small groups -/

theorem pPart_le_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN : N ≠ 0) {k : ℕ}
    (h : ¬ (p : ℤ) ^ (k + 1) ∣ N) : pPart p N ≤ p ^ k := by
  refine Nat.pow_le_pow_right hp.out.pos ?_
  by_contra h1
  exact h ((padicValInt_dvd_iff _ _).2 (.inr (by omega)))

theorem smallGroups : SmallGroups := by
  have key : ∀ (N : ℤ) (s : Finset ℕ), N ≠ 0 → N.natAbs.primeFactors = s →
      (∀ p ∈ s, p ≠ 2 → ∃ k, p ^ k ≤ 3 ^ 5 ∧ ¬ (p : ℤ) ^ (k + 1) ∣ N) →
      ∀ p : ℕ, p.Prime → p ≠ 2 → pPart p N ≤ 3 ^ 5 := by
    intro N s hN hs h p hp hp2
    have := Fact.mk hp
    by_cases hpN : (p : ℤ) ∣ N
    · obtain ⟨k, h1, h2⟩ := h p (hs ▸ Nat.mem_primeFactors.2
        ⟨hp, Int.natCast_dvd.1 hpN, Int.natAbs_ne_zero.2 hN⟩) hp2
      exact (pPart_le_of_not_dvd hN h2).trans h1
    · rw [pPart_eq_one hpN]; norm_num
  have pf : ∀ (n : ℕ) (l : List ℕ), (∀ p ∈ l, p.Prime) → l.prod = n →
      n.primeFactors = l.toFinset := by
    intro n l hl hn
    exact (List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hn hl)).symm
  intro N hN
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · refine key _ {2, 3, 5, 7} (by norm_num) ?_ ?_
    · rw [show ((2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1) : ℤ)).natAbs = 20160 by norm_num]
      rw [pf 20160 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by norm_num) (by norm_num)]; decide
    · intro p hp hp2
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd rfl hp2
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
  · refine key _ {2, 3, 5, 7, 31} (by norm_num) ?_ ?_
    · rw [show ((2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1) * (2 ^ 5 - 1) : ℤ)).natAbs =
        9999360 by norm_num]
      rw [pf 9999360 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 31] (by norm_num) (by norm_num)]
      decide
    · intro p hp hp2
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hp2
      · exact ⟨2, by norm_num, by norm_num⟩
      all_goals exact ⟨1, by norm_num, by norm_num⟩
  · refine key _ {2, 3, 5} (by norm_num) ?_ ?_
    · rw [show ((2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1) : ℤ)).natAbs = 25920 by norm_num]
      rw [pf 25920 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by norm_num) (by norm_num)]; decide
    · intro p hp hp2
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact absurd rfl hp2
      · exact ⟨4, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
  · refine key _ {2, 3, 5, 11} (by norm_num) ?_ ?_
    · rw [show ((2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1) * (2 ^ 5 + 1) : ℤ)).natAbs =
        13685760 by norm_num]
      rw [pf 13685760 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 11] (by norm_num)
        (by norm_num)]
      decide
    · intro p hp hp2
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd rfl hp2
      · exact ⟨5, by norm_num, by norm_num⟩
      all_goals exact ⟨1, by norm_num, by norm_num⟩

end Kourovka.Item3
