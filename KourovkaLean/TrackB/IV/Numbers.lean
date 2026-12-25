import KourovkaLean.TrackB.IV.Factors

/-!
# Part IV: `IV_m`
-/

namespace Kourovka.Blueprint.TB4

open Allowed TD
open TauCeti (LieTypeIndex PrimePower)

/-- `q = a + 1 = 2^f`. -/
theorem card_form {q : PrimePower} (hp : q.p = 2) {k : ℕ} (hk : 2 ^ k ≤ q.card) :
    ∃ a, q.card = a + 1 ∧ a + 1 = 2 ^ q.exponent ∧ k ≤ q.exponent ∧ 1 ≤ q.exponent ∧ a % 2 = 1 := by
  have h1 := card_eq_two_pow hp
  have h2 := q.exponent_pos
  have h3 : q.card % 2 = 0 := Nat.mod_eq_zero_of_dvd (two_dvd_card hp)
  have h4 := two_le_card q
  exact ⟨q.card - 1, by omega, by rw [← h1]; omega,
    (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1 ▸ hk), h2, by omega⟩

theorem order_eq {d : LieTypeIndex} (hd : diagNumber d = 1) : lieOrder d = inndiagOrder d := by
  rw [lieOrder, hd, Nat.div_one]

theorem pw (a k : ℕ) : 1 ≤ (a + 1) ^ k := Nat.one_le_pow _ _ (by omega)

theorem sub2 (a : ℕ) : (a + 1) ^ 2 - 1 = a * (a + 2) := by
  have : (a + 1) ^ 2 = a * (a + 2) + 1 := by ring
  omega
theorem sub6 (a : ℕ) : (a + 1) ^ 6 - 1 = a * (a + 2) * (a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1) := by
  have : (a + 1) ^ 6 = a * (a + 2) * (a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1) + 1 := by ring
  omega
theorem sub4 (a : ℕ) : (a + 1) ^ 4 - 1 = a * (a + 2) * (a ^ 2 + 2 * a + 2) := by
  have : (a + 1) ^ 4 = a * (a + 2) * (a ^ 2 + 2 * a + 2) + 1 := by ring
  omega
theorem tri_e (a : ℕ) : (a + 1) ^ 2 - (a + 1) + 1 = a ^ 2 + a + 1 := by
  have : (a + 1) ^ 2 = a ^ 2 + a + (a + 1) := by ring
  omega
theorem tri_h (a : ℕ) : (a + 1) ^ 4 - (a + 1) ^ 2 + 1 = a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 := by
  have : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + (a + 1) ^ 2 := by ring
  omega
theorem tri_c (a : ℕ) : (a + 1) ^ 2 + (a + 1) + 1 = a ^ 2 + 3 * a + 3 := by ring

theorem data_A {q : PrimePower} {a : ℕ} (ha : q.card = a + 1) (ho : a % 2 = 1) :
    ∃ m D, ivM (.A 2 q) = m ∧ D = Nat.gcd 3 a ∧ (D = 1 ∨ D = 3) ∧ m * D = a ^ 2 + 3 * a + 3 ∧ ¬ 3 ∣ m ∧
      m = ((a + 1) ^ 2 + (a + 1) + 1) / Nat.gcd 3 (a + 1 - 1) ∧
      lieOrder (.A 2 q) = (a + 1) ^ 3 * (a ^ 2 * (a + 2)) * m := by
  have h : TypeA (.A 2 q) 2 q := .inl rfl
  have h1 : ordBase (.A 2 q) = (a : ℤ) + 1 := by
    rw [show ordBase (.A 2 q) = (q.card : ℤ) from rfl, ha]; push_cast; ring
  have h2 := qc_mul ((a : ℤ) + 1)
  have h3 : ((a : ℤ) + 1 - 1).natAbs = a := by simp
  have h4 : (((a : ℤ) + 1) ^ 2 + (a + 1) + 1).natAbs = a ^ 2 + 3 * a + 3 := by
    have := trinom_cast ((a : ℤ) + 1)
    zify; rw [← Int.natCast_natAbs, this]; ring
  rw [h3, h4] at h2
  have hs : (LieTypeIndex.A 2 q).InStandardRange := by
    rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega
  have hm : ivM (.A 2 q) = qc ((a : ℤ) + 1) := by rw [← h1]; exact t1C_eq h
  refine ⟨qc ((a : ℤ) + 1), _, hm, rfl, ?_, h2, not_three_dvd_qc _, ?_, ?_⟩
  · rcases gcd3 a with h | h <;> simp [h.1]
  · rw [Nat.add_sub_cancel, tri_c, ← h2, Nat.mul_div_cancel]
    exact Nat.gcd_pos_of_pos_left _ (by norm_num)
  · have h5 := order_mul_diag _ hs
    have h6 : diagNumber (.A 2 q) = Nat.gcd 3 a := by
      change Nat.gcd (2 + 1) (q.card - 1) = _; rw [ha, Nat.add_sub_cancel]
    rw [h6] at h5
    refine Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left a (show 0 < 3 by norm_num)) ?_
    rw [h5, inndiagOrder, ha, show Finset.Icc 2 (2 + 1) = {2, 3} by decide,
      Finset.prod_pair (by norm_num), sub2]
    have : (a + 1) ^ 3 - 1 = a * (a ^ 2 + 3 * a + 3) := by
      have : (a + 1) ^ 3 = a * (a ^ 2 + 3 * a + 3) + 1 := by ring
      omega
    rw [this, ← h2]; norm_num; ring

theorem data_2A {q : PrimePower} {a : ℕ} (ha : q.card = a + 1) (h3 : 2 ≤ a) :
    ∃ m D, ivM (.twistedA 2 q) = m ∧ D = Nat.gcd 3 (a + 2) ∧ (D = 1 ∨ D = 3) ∧
      m * D = a ^ 2 + a + 1 ∧ ¬ 3 ∣ m ∧
      lieOrder (.twistedA 2 q) = (a + 1) ^ 3 * ((a + 2) ^ 2 * a) * m := by
  have h : TypeA (.twistedA 2 q) 2 q := .inr rfl
  have h1 : ordBase (.twistedA 2 q) = -((a : ℤ) + 1) := by
    rw [show ordBase (.twistedA 2 q) = -(q.card : ℤ) from rfl, ha]; push_cast; ring
  have h2 := qc_mul (-((a : ℤ) + 1))
  have h3 : (-((a : ℤ) + 1) - 1).natAbs = a + 2 := by omega
  have h4 : ((-((a : ℤ) + 1)) ^ 2 + (-((a : ℤ) + 1)) + 1).natAbs = a ^ 2 + a + 1 := by
    have := trinom_cast (-((a : ℤ) + 1))
    zify; rw [← Int.natCast_natAbs, this]; ring
  rw [h3, h4] at h2
  have hs : (LieTypeIndex.twistedA 2 q).InStandardRange := by
    rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega
  have hm : ivM (.twistedA 2 q) = qc (-((a : ℤ) + 1)) := by rw [← h1]; exact t1C_eq h
  refine ⟨_, _, hm, rfl, ?_, h2, not_three_dvd_qc _, ?_⟩
  · rcases gcd3 (a + 2) with h | h <;> simp [h.1]
  · have h5 := order_mul_diag _ hs
    have h6 : diagNumber (.twistedA 2 q) = Nat.gcd 3 (a + 2) := by
      change Nat.gcd (2 + 1) (q.card + 1) = _; rw [ha]
    rw [h6] at h5
    refine Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (a + 2) (show 0 < 3 by norm_num)) ?_
    rw [h5, inndiagOrder, ha, show Finset.Icc 2 (2 + 1) = {2, 3} by decide,
      Finset.prod_pair (by norm_num), twistedFactor, twistedFactor, if_pos (by decide),
      if_neg (by decide), sub2]
    have : (a + 1) ^ 3 + 1 = (a + 2) * (a ^ 2 + a + 1) := by ring
    rw [this, ← h2]; norm_num; ring

theorem gcd_two_one {a : ℕ} (ho : a % 2 = 1) : Nat.gcd 2 (a + 1 - 1) = 1 := by
  rw [Nat.add_sub_cancel]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)

theorem data_B {q : PrimePower} {a : ℕ} (ha : q.card = a + 1) (ho : a % 2 = 1) :
    ivM (.B 2 q) = a ^ 2 + 2 * a + 2 ∧
      lieOrder (.B 2 q) = (a + 1) ^ 4 * (a ^ 2 * (a + 2) ^ 2) * (a ^ 2 + 2 * a + 2) := by
  constructor
  · rw [ivM, ha]; ring
  · rw [order_eq (by rw [diagNumber, ha]; exact gcd_two_one ho), inndiagOrder, ha,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by norm_num)]
    norm_num
    rw [sub2, sub4]; ring

theorem data_G {q : PrimePower} {a : ℕ} (ha : q.card = a + 1) :
    ivM (.G2 q) = (if (a + 1) % 3 = 1 then a ^ 2 + a + 1 else a ^ 2 + 3 * a + 3) ∧
      lieOrder (.G2 q) = (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) := by
  constructor
  · rw [ivM, ha, tri_e, tri_c]
  · rw [order_eq rfl, inndiagOrder, ha, sub2, sub6]; ring

theorem data_D {q : PrimePower} {a : ℕ} (ha : q.card = a + 1) :
    ivM (.trialityD4 q) = a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ∧
      lieOrder (.trialityD4 q) = (a + 1) ^ 12 * ((a ^ 2 * (a + 2) ^ 2) *
        ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2)) *
          (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) := by
  constructor
  · rw [ivM, ha, tri_h]
  · rw [order_eq rfl, inndiagOrder, ha, sub2, sub6]; ring

theorem data_F {n a : ℕ} (ha : 2 ^ (2 * n + 1) = a + 1) :
    ivM (.reeF4 n) = a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ∧
      lieOrder (.reeF4 n) = (a + 1) ^ 12 * ((a ^ 2 * (a + 2) ^ 2) *
        ((a ^ 2 + 2 * a + 2) ^ 2 * (a ^ 2 + a + 1))) *
          (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) := by
  constructor
  · rw [ivM, ha, tri_h]
  · rw [order_eq rfl, inndiagOrder, ha, sub4, Nat.add_sub_cancel]; ring

/-- `m` is prime to `R` if no prime divides both. -/
theorem cop_of {m R : ℕ} (h : ∀ t : ℕ, t.Prime → t ∣ m → t ∣ R → False) (hR : 0 < m) :
    m.Coprime (R * m / m) := by
  rw [Nat.mul_div_cancel _ hR]
  exact Nat.coprime_of_dvd fun t ht h1 h2 ↦ h t ht h1 h2

theorem odd_quad {a : ℕ} (ho : a % 2 = 1) : (a ^ 2) % 2 = 1 ∧ (a ^ 3) % 2 = 1 ∧ (a ^ 4) % 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Nat.pow_mod, ho] <;> rfl

theorem dvd_pow' {t : ℕ} (ht : t.Prime) {x k : ℕ} (h : t ∣ x ^ k) : t ∣ x := ht.dvd_of_dvd_pow h

/-- the factor `q` shares no prime with the numbers `≡ 1` modulo `q`. -/
theorem no_q {t a M n : ℕ} (ht : t.Prime) (h1 : t ∣ a + 1) (h2 : t ∣ n) (h : n = (a + 1) * M + 1) :
    False := by
  rw [h] at h2
  exact ht.one_lt.not_ge (Nat.le_of_dvd one_pos ((Nat.dvd_add_right (h1.mul_right M)).1 h2))

theorem fin_m {d : LieTypeIndex} {m R : ℕ} (h1 : ivM d = m) (h2 : lieOrder d = R * m) (hm : 1 < m)
    (ho : m % 2 = 1) (hR : R % 2 = 0) (hc : ∀ t : ℕ, t.Prime → t ∣ m → t ∣ R → False)
    (hl : 27 * m ≤ R) :
    1 < ivM d ∧ Odd (ivM d) ∧ ivM d ∣ lieOrder d ∧ (ivM d).Coprime (lieOrder d / ivM d) ∧
      Even (lieOrder d) ∧ ivM d * (ivM d * 27) ≤ lieOrder d := by
  rw [h1, h2]
  refine ⟨hm, Nat.odd_iff.2 ho, dvd_mul_left _ _, cop_of hc (by omega),
    (Nat.even_iff.2 hR).mul_right _, ?_⟩
  calc m * (m * 27) = 27 * m * m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl

theorem even_pw {a k R : ℕ} (ho : a % 2 = 1) (hk : k ≠ 0) : ((a + 1) ^ k * R) % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact (dvd_pow (by omega) hk).mul_right _

theorem big_h {a : ℕ} (ha : 1 ≤ a) :
    27 * (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) ≤ (a + 1) ^ 12 * 1 := by
  have h1 : a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ≤ (a + 1) ^ 4 := by nlinarith
  have h2 : 2 ^ 8 ≤ (a + 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have h3 : (a + 1) ^ 12 = (a + 1) ^ 8 * (a + 1) ^ 4 := by ring
  rw [h3, mul_one]
  exact Nat.mul_le_mul (by omega) h1

theorem iv_m : IV_m := by
  intro d hd
  cases d <;> simp only [InIVcl, InIVex, or_false, false_or] at hd
  case A n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, h1, -, hD, h2, h3, -, h5⟩ := data_A ha ho
    obtain ⟨o2, -, -⟩ := odd_quad ho
    have h3a : 3 ≤ a := by omega
    have hdm : ∀ t, t ∣ m → t ∣ a ^ 2 + 3 * a + 3 := fun t h ↦ h2 ▸ h.mul_right _
    have hle : m ≤ a ^ 2 + 3 * a + 3 := Nat.le_of_dvd (by omega) (hdm m dvd_rfl)
    have hge : a ^ 2 + 3 * a + 3 ≤ m * 3 := h2 ▸ Nat.mul_le_mul_left _ (by omega)
    refine fin_m h1 h5 (by nlinarith) ?_ (even_pw ho (by norm_num)) ?_ ?_
    · by_contra h
      have := hdm 2 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · intro t ht hm hR
      haveI := Fact.mk ht
      have hc := hdm t hm
      rcases ht.dvd_mul.1 hR with h | h
      · exact no_q ht (dvd_pow' ht h) hc (M := a + 2) (by ring)
      rcases ht.dvd_mul.1 h with h | h
      · exact h3 (ac (dvd_pow' ht h) hc ▸ hm)
      · exact bc h hc
    · have e1 : 27 * (a ^ 2 + 3 * a + 3) ≤ (a + 1) ^ 3 * (a ^ 2 * (a + 2)) := by
        have e2 : 45 ≤ a ^ 2 * (a + 2) := by nlinarith
        have e3 := Nat.mul_le_mul_left ((a + 1) ^ 3) e2
        nlinarith
      omega
  case twistedA n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    have h3a : 3 ≤ a := by omega
    obtain ⟨m, D, h1, -, hD, h2, h3, h5⟩ := data_2A ha (by omega)
    obtain ⟨o2, -, -⟩ := odd_quad ho
    have hdm : ∀ t, t ∣ m → t ∣ a ^ 2 + a + 1 := fun t h ↦ h2 ▸ h.mul_right _
    have hle : m ≤ a ^ 2 + a + 1 := Nat.le_of_dvd (by omega) (hdm m dvd_rfl)
    have hge : a ^ 2 + a + 1 ≤ m * 3 := h2 ▸ Nat.mul_le_mul_left _ (by omega)
    refine fin_m h1 h5 (by nlinarith) ?_ (even_pw ho (by norm_num)) ?_ ?_
    · by_contra h
      have := hdm 2 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · intro t ht hm hR
      haveI := Fact.mk ht
      have hc := hdm t hm
      rcases ht.dvd_mul.1 hR with h | h
      · exact no_q ht (dvd_pow' ht h) hc (M := a) (by ring)
      rcases ht.dvd_mul.1 h with h | h
      · exact h3 (be (dvd_pow' ht h) hc ▸ hm)
      · exact ae h hc
    · have e1 : 27 * (a ^ 2 + a + 1) ≤ (a + 1) ^ 3 * ((a + 2) ^ 2 * a) := by
        have e2 : 45 ≤ (a + 2) ^ 2 * a := by nlinarith
        have e3 := Nat.mul_le_mul_left ((a + 1) ^ 3) e2
        nlinarith
      omega
  case B n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    have h3a : 3 ≤ a := by omega
    obtain ⟨h1, h5⟩ := data_B ha ho
    obtain ⟨o2, -, -⟩ := odd_quad ho
    refine fin_m h1 h5 (by nlinarith) (by omega) (even_pw ho (by norm_num)) ?_ ?_
    · intro t ht hm hR
      haveI := Fact.mk ht
      have t2 : t ≠ 2 := by rintro rfl; omega
      rcases ht.dvd_mul.1 hR with h | h
      · exact no_q ht (dvd_pow' ht h) hm (M := a + 1) (by ring)
      rcases ht.dvd_mul.1 h with h | h
      · exact t2 (ag (dvd_pow' ht h) hm)
      · exact t2 (bg (dvd_pow' ht h) hm)
    · have e2 : 225 ≤ a ^ 2 * (a + 2) ^ 2 := by
        have : 15 ≤ a * (a + 2) := by nlinarith
        nlinarith [Nat.mul_le_mul this this]
      have e3 := Nat.mul_le_mul_left ((a + 1) ^ 4) e2
      have e4 : (a + 1) ^ 2 ≤ (a + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
  case G2 q =>
    obtain ⟨hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    have h3a : 3 ≤ a := by omega
    obtain ⟨h1, h5⟩ := data_G ha
    obtain ⟨o2, -, -⟩ := odd_quad ho
    have hq3 : ¬ 3 ∣ a + 1 := by
      intro h
      have h6 := card_eq_two_pow hp
      rw [ha] at h6
      rw [h6] at h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    have e2 : 225 ≤ a ^ 2 * (a + 2) ^ 2 := by
      have : 15 ≤ a * (a + 2) := by nlinarith
      nlinarith [Nat.mul_le_mul this this]
    have e3 := Nat.mul_le_mul_left ((a + 1) ^ 6) e2
    have e4 : (a + 1) ^ 2 ≤ (a + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e5 : (a + 1) ^ 6 * 225 ≤ (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * 1 := by omega
    split_ifs at h1 with h3
    · refine fin_m (R := (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * (a ^ 2 + 3 * a + 3)) h1
        (by rw [h5]; ring) (by nlinarith) (by omega)
        (by rw [mul_assoc, mul_assoc]; exact even_pw ho (by norm_num)) ?_ ?_
      · intro t ht hm hR
        haveI := Fact.mk ht
        have t2 : t ≠ 2 := by rintro rfl; omega
        have t3 : t ≠ 3 := by
          rintro rfl
          obtain ⟨b, hb⟩ : ∃ b, a = 3 * b := ⟨a / 3, by omega⟩
          subst hb
          rw [show (3 * b) ^ 2 = 3 * (3 * b ^ 2) by ring] at hm
          omega
        rcases ht.dvd_mul.1 hR with h | h
        · rcases ht.dvd_mul.1 h with h | h
          · exact no_q ht (dvd_pow' ht h) hm (M := a) (by ring)
          rcases ht.dvd_mul.1 h with h | h
          · exact ae (dvd_pow' ht h) hm
          · exact t3 (be (dvd_pow' ht h) hm)
        · exact t2 (ce h hm)
      · refine le_trans ?_ (e5.trans (Nat.mul_le_mul_left _ (by omega)))
        nlinarith
    · refine fin_m (R := (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * (a ^ 2 + a + 1)) h1
        (by rw [h5]; ring) (by nlinarith) (by omega)
        (by rw [mul_assoc, mul_assoc]; exact even_pw ho (by norm_num)) ?_ ?_
      · intro t ht hm hR
        haveI := Fact.mk ht
        have t2 : t ≠ 2 := by rintro rfl; omega
        have t3 : t ≠ 3 := by
          rintro rfl
          obtain ⟨b, hb⟩ : ∃ b, a = 3 * b + 1 := ⟨a / 3, by omega⟩
          subst hb
          rw [show (3 * b + 1) ^ 2 = 3 * (3 * b ^ 2 + 2 * b) + 1 by ring] at hm
          omega
        rcases ht.dvd_mul.1 hR with h | h
        · rcases ht.dvd_mul.1 h with h | h
          · exact no_q ht (dvd_pow' ht h) hm (M := a + 2) (by ring)
          rcases ht.dvd_mul.1 h with h | h
          · exact t3 (ac (dvd_pow' ht h) hm)
          · exact bc (dvd_pow' ht h) hm
        · exact t2 (ce hm h)
      · refine le_trans ?_ (e5.trans (Nat.mul_le_mul_left _ (by omega)))
        nlinarith
  case trialityD4 q =>
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 1) hd (two_le_card q)
    obtain ⟨h1, h5⟩ := data_D ha
    obtain ⟨o2, o3, o4⟩ := odd_quad ho
    have ha1 : 1 ≤ a := by omega
    refine fin_m h1 h5 (by nlinarith) (by omega) (by rw [mul_assoc]; exact even_pw ho (by norm_num)) ?_ ?_
    · intro t ht hm hR
      haveI := Fact.mk ht
      have t2 : t ≠ 2 := by rintro rfl; omega
      rcases ht.dvd_mul.1 hR with h | h
      · exact no_q ht (dvd_pow' ht h) hm (M := (a + 1) ^ 3 - (a + 1)) (by
          have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 2 * a + (a + 1) := by ring
          rw [this, Nat.add_sub_cancel]; ring)
      rcases ht.dvd_mul.1 h with h | h
      · rcases ht.dvd_mul.1 h with h | h
        · exact ah (dvd_pow' ht h) hm
        · exact bh (dvd_pow' ht h) hm
      · rcases ht.dvd_mul.1 h with h | h
        · exact t2 (ch (dvd_pow' ht h) hm)
        · exact t2 (eh (dvd_pow' ht h) hm)
    · refine (big_h ha1).trans (Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by positivity)))
  case reeF4 n =>
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ (2 * n + 1) = a + 1 :=
      ⟨2 ^ (2 * n + 1) - 1, by have := Nat.one_le_two_pow (n := 2 * n + 1); omega⟩
    have ho : a % 2 = 1 := by have := pow_succ 2 (2 * n); omega
    obtain ⟨h1, h5⟩ := data_F ha
    obtain ⟨o2, o3, o4⟩ := odd_quad ho
    have ha1 : 1 ≤ a := by omega
    have h3 : a % 3 = 1 := by
      have h6 : (2 ^ (2 * n + 1)) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
      omega
    refine fin_m h1 h5 (by nlinarith) (by omega) (by rw [mul_assoc]; exact even_pw ho (by norm_num)) ?_ ?_
    · intro t ht hm hR
      haveI := Fact.mk ht
      have t2 : t ≠ 2 := by rintro rfl; omega
      have t3 : t ≠ 3 := by
        rintro rfl
        have h7 := Nat.mod_eq_zero_of_dvd hm
        rw [Nat.add_mod, Nat.add_mod (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2), Nat.add_mod (a ^ 4 + 4 * a ^ 3),
          Nat.add_mod (a ^ 4), Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod 2, Nat.pow_mod a 4,
          Nat.pow_mod a 3, Nat.pow_mod a 2, h3] at h7
        norm_num at h7
        omega
      rcases ht.dvd_mul.1 hR with h | h
      · exact no_q ht (dvd_pow' ht h) hm (M := (a + 1) ^ 3 - (a + 1)) (by
          have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 2 * a + (a + 1) := by ring
          rw [this, Nat.add_sub_cancel]; ring)
      rcases ht.dvd_mul.1 h with h | h
      · rcases ht.dvd_mul.1 h with h | h
        · exact ah (dvd_pow' ht h) hm
        · exact bh (dvd_pow' ht h) hm
      · rcases ht.dvd_mul.1 h with h | h
        · exact t3 (gh (dvd_pow' ht h) hm)
        · exact t2 (eh h hm)
    · refine (big_h ha1).trans (Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by positivity)))

end Kourovka.Blueprint.TB4
