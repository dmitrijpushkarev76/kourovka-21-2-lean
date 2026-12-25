import KourovkaLean.TrackD.PSLNum
import KourovkaLean.TrackB.General

/-!
# Arithmetic of `Q = ε q`: `(Q² + Q + 1)/gcd(3, Q-1)`, and `T1_order`, `T1_1`
-/

namespace Kourovka.Blueprint.TD

open Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ### `r`-parts -/

theorem rPart_mul {r a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : rPart r (a * b) = rPart r a * rPart r b := by
  rw [rPart, Nat.factorization_mul ha hb, add_apply, pow_add]; rfl

theorem rPart_one_of {r a : ℕ} (h : ¬ r ∣ a) : rPart r a = 1 := by
  rw [rPart, Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

theorem rPart_pow {r a k : ℕ} : rPart r (a ^ k) = rPart r a ^ k := by
  rw [rPart, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul]; rfl

theorem rPart_le {r a : ℕ} (ha : a ≠ 0) : rPart r a ≤ a :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (rPart_dvd r a)

theorem rPart_pos {r : ℕ} (hr : r.Prime) (a : ℕ) : 0 < rPart r a := pow_pos hr.pos _

theorem rPart_mono {r a b : ℕ} (hr : r.Prime) (hb : b ≠ 0) (h : a ∣ b) : rPart r a ≤ rPart r b :=
  Nat.pow_le_pow_right hr.pos ((Nat.factorization_le_iff_dvd (by rintro rfl; exact hb (zero_dvd_iff.1 h)) hb).2 h r)

/-! ### `Q` -/

/-- `(Q² + Q + 1)/gcd(3, Q-1)`. -/
def qc (Q : ℤ) : ℕ := (Q ^ 2 + Q + 1).natAbs / Nat.gcd 3 (Q - 1).natAbs

section
variable {Q : ℤ} {q : ℕ} (hQ : Q = q ∨ Q = -q) (h3 : 3 ≤ q) (hodd : q % 2 = 1)

include hQ in
theorem AB (h3 : 1 ≤ q) : ((Q - 1).natAbs = q - 1 ∧ (Q + 1).natAbs = q + 1) ∨
    ((Q - 1).natAbs = q + 1 ∧ (Q + 1).natAbs = q - 1) := by omega

theorem gcd3 (a : ℕ) : (Nat.gcd 3 a = 3 ∧ 3 ∣ a) ∨ (Nat.gcd 3 a = 1 ∧ ¬ 3 ∣ a) := by
  rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left 3 a) with h | h
  · exact .inr ⟨h, fun h1 ↦ by rw [Nat.gcd_eq_left h1] at h; omega⟩
  · exact .inl ⟨h, h ▸ Nat.gcd_dvd_right 3 a⟩

/-- `Q² + Q + 1` as a natural number. -/
theorem trinom_cast (Q : ℤ) : (((Q ^ 2 + Q + 1).natAbs : ℕ) : ℤ) = Q ^ 2 + Q + 1 :=
  Int.natAbs_of_nonneg (by nlinarith [sq_nonneg (2 * Q + 1)])

theorem qc_mul (Q : ℤ) : qc Q * Nat.gcd 3 (Q - 1).natAbs = (Q ^ 2 + Q + 1).natAbs := by
  refine Nat.div_mul_cancel ?_
  rcases gcd3 (Q - 1).natAbs with ⟨h, h1⟩ | ⟨h, -⟩ <;> rw [h]
  · have h2 : (3 : ℤ) ∣ Q - 1 := Int.natCast_dvd.2 h1
    refine Int.natCast_dvd.1 ?_
    obtain ⟨k, hk⟩ := h2
    exact ⟨3 * k ^ 2 + 3 * k + 1, by rw [show Q = 3 * k + 1 by linarith]; push_cast; ring⟩
  · exact one_dvd _

/-- `9 ∤ Q² + Q + 1`, and `3 ∣ Q² + Q + 1` only if `3 ∣ Q - 1`. -/
theorem not_three_dvd_qc (Q : ℤ) : ¬ 3 ∣ qc Q := by
  intro h
  have h1 := Nat.mul_dvd_mul_right h (Nat.gcd 3 (Q - 1).natAbs)
  rw [qc_mul] at h1
  have h2 := Int.natCast_dvd_natCast.2 h1
  rw [trinom_cast] at h2
  rcases gcd3 (Q - 1).natAbs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h2
  · obtain ⟨k, hk⟩ := Int.natCast_dvd.2 h4
    rw [show Q = 3 * k + 1 by push_cast at hk; linarith] at h2
    have h5 : ((9 : ℤ)) ∣ 9 * (k ^ 2 + k) + 3 := by
      have e : (3 * k + 1) ^ 2 + (3 * k + 1) + 1 = 9 * (k ^ 2 + k) + 3 := by ring
      have h6 : ((3 * 3 : ℕ) : ℤ) = 9 := by norm_num
      rwa [h6, e] at h2
    omega
  · have h5 : ¬ (3 : ℤ) ∣ Q - 1 := fun h ↦ h4 (Int.natCast_dvd.1 h)
    have h6 : Q % 3 = 0 ∨ Q % 3 = 2 := by omega
    have h7 : (Q ^ 2 + Q + 1) % 3 = 1 := by
      rcases h6 with h6 | h6 <;> simp [pow_two, Int.add_emod, Int.mul_emod, h6]
    norm_num at h2; omega

include hQ hodd in
theorem qc_odd : ¬ 2 ∣ qc Q := by
  intro h
  have h1 := (h.mul_right (Nat.gcd 3 (Q - 1).natAbs))
  rw [qc_mul] at h1
  have h2 := Int.natCast_dvd_natCast.2 h1
  rw [trinom_cast] at h2
  have h6 : Q % 2 = 1 := by omega
  have h7 : (Q ^ 2 + Q + 1) % 2 = 1 := by simp [pow_two, Int.add_emod, Int.mul_emod, h6]
  push_cast at h2; omega

include hQ in
theorem trinom_bounds : (Q ^ 2 + Q + 1).natAbs ≤ q ^ 2 + q + 1 ∧ q ^ 2 + 1 ≤ (Q ^ 2 + Q + 1).natAbs + q := by
  have h := trinom_cast Q
  constructor
  · have : (((Q ^ 2 + Q + 1).natAbs : ℕ) : ℤ) ≤ ((q ^ 2 + q + 1 : ℕ) : ℤ) := by
      rw [h]; push_cast; rcases hQ with rfl | rfl
      · exact le_rfl
      · nlinarith
    exact_mod_cast this
  · have : ((q ^ 2 + 1 : ℕ) : ℤ) ≤ (((Q ^ 2 + Q + 1).natAbs + q : ℕ) : ℤ) := by
      push_cast [h]; rcases hQ with rfl | rfl
      · nlinarith
      · nlinarith
    exact_mod_cast this

include hQ in
theorem qc_bounds : qc Q ≤ q ^ 2 + q + 1 ∧ q ^ 2 + 1 ≤ 3 * qc Q + q := by
  obtain ⟨h1, h2⟩ := trinom_bounds hQ
  have h3 := qc_mul Q
  have h4 : 1 ≤ Nat.gcd 3 (Q - 1).natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h5 : Nat.gcd 3 (Q - 1).natAbs ≤ 3 := Nat.gcd_le_left _ (by norm_num)
  constructor <;> nlinarith

include hQ h3 hodd in
theorem qc_ge : 7 ≤ qc Q := by
  obtain ⟨h1, h2⟩ := trinom_bounds hQ
  have h4 := qc_mul Q
  rcases gcd3 (Q - 1).natAbs with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5] at h4
  · have h7 : 5 ≤ q := by omega
    nlinarith
  · nlinarith

theorem order_three_iff {r : ℕ} (hr : r.Prime) : r ∣ qc Q ↔ orderOf (Q : ZMod r) = 3 := by
  haveI := Fact.mk hr
  have key : (r ∣ (Q ^ 2 + Q + 1).natAbs) ↔ (Q : ZMod r) ^ 2 + Q + 1 = 0 := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact Iff.rfl
  have cube : (Q : ZMod r) ^ 3 - 1 = ((Q : ZMod r) - 1) * ((Q : ZMod r) ^ 2 + Q + 1) := by ring
  constructor
  · intro h
    have h1 := key.1 ((h.mul_right _).trans (qc_mul Q).dvd)
    have hr3 : r ≠ 3 := by rintro rfl; exact not_three_dvd_qc Q h
    refine orderOf_eq_prime (sub_eq_zero.1 (by rw [cube, h1, mul_zero])) fun h2 ↦ hr3 ?_
    rw [h2] at h1
    have h4 : ((3 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h1
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 h4)
  · intro h
    have h1 : (Q : ZMod r) ≠ 1 := by intro h2; rw [h2, orderOf_one] at h; omega
    have h2 : (Q : ZMod r) ^ 3 = 1 := h ▸ pow_orderOf_eq_one _
    have h4 : (Q : ZMod r) ^ 2 + Q + 1 = 0 :=
      (mul_eq_zero.1 (by rw [← cube, h2, sub_self])).resolve_left (sub_ne_zero.2 h1)
    have h5 := key.2 h4
    rw [← qc_mul] at h5
    refine (hr.dvd_mul.1 h5).resolve_right fun h6 ↦ ?_
    have h7 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (h6.trans (Nat.gcd_dvd_left _ _))
    have h8 : (Q : ZMod r) ≠ 0 := by intro h9; rw [h9, orderOf_zero] at h; omega
    have h9 := Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one h8)
    omega

theorem not_dvd_pow_of_ord {r j i : ℕ} (h : orderOf (Q : ZMod r) = j) (hi : ¬ j ∣ i) :
    ¬ r ∣ (Q ^ i - 1).natAbs := by
  intro h1
  refine hi ?_
  rw [← h, orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 h1)
  push_cast at this; exact this

end

/-! ### Part T1 -/

theorem _root_.Kourovka.Blueprint.InT1.typeA {d : LieTypeIndex} (h : InT1 d) : ∃ q, q.p ≠ 2 ∧ TypeA d 2 q := h

theorem odd_card {q : PrimePower} (h : q.p ≠ 2) : q.card % 2 = 1 := by
  rw [← Nat.odd_iff, q.card_def]; exact (q.prime_p.odd_of_ne_two h).pow

theorem t1C_eq {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 2 q) : t1C d = qc (ordBase d) := by
  rw [t1C, diag_Q h]; rfl

theorem TypeA.standard2 {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 2 q) (hq : q.p ≠ 2) :
    d.InStandardRange := by
  have := three_le_card hq
  rcases h with rfl | rfl <;> rw [LieTypeIndex.inStandardRange_iff] <;> constructor <;> omega

theorem t1_ord_eq {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 2 q) (hq : q.p ≠ 2) :
    lieOrder d = q.card ^ 3 * (ordBase d - 1).natAbs ^ 2 * (ordBase d + 1).natAbs *
      qc (ordBase d) := by
  have h1 := order_mul_diag d (h.standard2 hq)
  rw [inndiag_Q h, show Finset.Icc 2 (2 + 1) = {2, 3} by decide, Finset.prod_pair (by norm_num)] at h1
  have h2 := qc_mul (ordBase d)
  have h3 : Nat.gcd 3 (ordBase d - 1).natAbs = diagNumber d := (diag_Q h).symm
  rw [h3] at h2
  refine Nat.eq_of_mul_eq_mul_right (diag_pos d) ?_
  rw [h1, show ordBase d ^ 2 - 1 = (ordBase d - 1) * (ordBase d + 1) by ring,
    show ordBase d ^ 3 - 1 = (ordBase d - 1) * (ordBase d ^ 2 + ordBase d + 1) by ring,
    Int.natAbs_mul, Int.natAbs_mul, ← h2]
  norm_num
  ring

/-- `(q² - 1)(q³ + 1) < q⁵`, `(q² - 1)(q³ - 1) < q⁵`. -/
theorem q5_lt {Q : ℤ} {q : ℕ} (hQ : Q = q ∨ Q = -q) (h3 : 3 ≤ q) :
    (Q ^ 2 - 1).natAbs * (Q ^ 3 - 1).natAbs < q ^ 5 := by
  have h9 : 9 ≤ q ^ 2 := by nlinarith
  have h1 : (Q ^ 2 - 1).natAbs = q ^ 2 - 1 := by
    rcases hQ with rfl | rfl
    · exact natAbs_pow_sub (by omega) 2
    · rw [natAbs_neg_pow_sub (by omega)]; simp [twistedFactor]
  have h2 : (Q ^ 3 - 1).natAbs ≤ q ^ 3 + 1 := by
    rcases hQ with rfl | rfl
    · rw [natAbs_pow_sub (by omega) 3]; omega
    · rw [natAbs_neg_pow_sub (by omega)]; simp [twistedFactor, show ¬ Even 3 by decide]
  refine (Nat.mul_le_mul h1.le h2).trans_lt ?_
  obtain ⟨m, hm⟩ : ∃ m, q ^ 2 = m + 1 := ⟨q ^ 2 - 1, by omega⟩
  have e : q ^ 5 = (m + 1) * q ^ 3 := by rw [← hm]; ring
  have h4 : q ^ 3 = q * (m + 1) := by rw [← hm]; ring
  rw [hm, e, Nat.add_sub_cancel]
  nlinarith

theorem t1_order : T1_order := by
  intro d hd
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, -⟩ := ordBase_abs h
  constructor
  · rw [b1, t1C_eq h]; exact t1_ord_eq h hq
  · rw [order_mul_diag d (h.standard2 hq), inndiag_Q h, show Finset.Icc 2 (2 + 1) = {2, 3} by decide,
      Finset.prod_pair (by norm_num), b1]
    calc _ < q.card ^ (2 * (2 + 1) / 2) * q.card ^ 5 := Nat.mul_lt_mul_of_pos_left
          (q5_lt b0 (three_le_card hq)) (by have := two_le_card q; positivity)
      _ = _ := by rw [← pow_add]

theorem isU1_iff {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 2 q) (t : ℕ) :
    IsU1 d t ↔ t.Prime ∧ orderOf ((ordBase d : ℤ) : ZMod t) = 3 := by
  obtain ⟨-, -, -, -, b4, -⟩ := ordBase_abs h
  rw [IsU1, b4]; exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, by norm_num, b⟩⟩

theorem p_dvd_card (q : PrimePower) : q.p ∣ q.card := by
  rw [q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'

theorem t1_1 : T1_1 := by
  intro d hd
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have hst := h.standard2 hq
  have hc0 : qc (ordBase d) ≠ 0 := by have := qc_ge b0 hq3 ho; omega
  rw [t1C_eq h]
  -- a prime divisor `t` of `c` does not divide `q(q²-1)`
  have key : ∀ t : ℕ, t.Prime → orderOf ((ordBase d : ℤ) : ZMod t) = 3 →
      ¬ t ∣ q.card ∧ ¬ t ∣ (ordBase d - 1).natAbs ∧ ¬ t ∣ (ordBase d + 1).natAbs := by
    intro t ht hot
    haveI := Fact.mk ht
    have h2 := not_dvd_pow_of_ord hot (i := 2) (by norm_num)
    rw [show ordBase d ^ 2 - 1 = (ordBase d - 1) * (ordBase d + 1) by ring, Int.natAbs_mul] at h2
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ h2 (h3.mul_right _), fun h3 ↦ h2 (h3.mul_left _)⟩
    have h4 : ((ordBase d : ℤ) : ZMod t) = 0 := by
      have h5 : ((q.card : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h3
      rcases b0 with h | h <;> rw [h] <;> push_cast [h5] <;> simp
    rw [h4, orderOf_zero] at hot; omega
  refine ⟨Nat.coprime_of_dvd fun t ht h1 h2 ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, qc_ge b0 hq3 ho⟩
  · obtain ⟨k1, k2, k3⟩ := key t ht ((order_three_iff ht).1 h1)
    rw [b1, ht.dvd_mul, ht.dvd_mul] at h2
    rcases h2 with (h2 | h2) | h2
    · rw [show 6 = 2 * 3 from rfl, ht.dvd_mul] at h2
      rcases h2 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h2] at h1
        exact qc_odd b0 ho h1
      · rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h2] at h1
        exact not_three_dvd_qc _ h1
    · exact k1 h2
    · have h3 : q.card ^ 2 - 1 = (ordBase d - 1).natAbs * (ordBase d + 1).natAbs := by
        rw [← Int.natAbs_mul, show (ordBase d - 1) * (ordBase d + 1) = ordBase d ^ 2 - 1 by ring]
        have := natAbs_pow_sub (q := q.card) (by omega) 2
        rcases b0 with h | h <;> rw [h]
        · exact this.symm
        · rw [neg_sq]; exact this.symm
      rw [h3, ht.dvd_mul] at h2
      exact h2.elim k2 k3
  · rw [isU1_iff h, order_three_iff ht]; exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
  · rw [isU1_iff h] at ht
    obtain ⟨ht, hot⟩ := ht
    haveI := Fact.mk ht
    obtain ⟨k1, k2, k3⟩ := key t ht hot
    constructor
    · have h1 : ((ordBase d : ℤ) : ZMod t) ≠ 0 := by intro h0; rw [h0, orderOf_zero] at hot; omega
      have h2 := hot ▸ ZMod.orderOf_dvd_card_sub_one h1
      have h3 : t % 2 = 1 := by
        rcases ht.eq_two_or_odd with h4 | h4
        · have := ht.two_le; omega
        · exact h4
      have := ht.two_le; omega
    · have hA0 : (ordBase d - 1).natAbs ≠ 0 := fun h0 ↦ k2 (h0 ▸ dvd_zero _)
      have hB0 : (ordBase d + 1).natAbs ≠ 0 := fun h0 ↦ k3 (h0 ▸ dvd_zero _)
      have hq0 : q.card ≠ 0 := by omega
      rw [t1_ord_eq h hq, rPart_mul (by positivity) hc0, rPart_one_of, one_mul]
      rw [ht.dvd_mul, ht.dvd_mul]
      rintro ((h4 | h4) | h4)
      · exact k1 (ht.dvd_of_dvd_pow h4)
      · exact k2 (ht.dvd_of_dvd_pow h4)
      · exact k3 h4

end Kourovka.Blueprint.TD
