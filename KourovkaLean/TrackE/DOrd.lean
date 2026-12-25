import KourovkaLean.Blueprint.TextD
import KourovkaLean.TrackD.BSmall
import KourovkaLean.TrackE.FNum

/-!
# TEXT D, section 0: lemmas for `D_0`, `D_B` (proved in `DZero.lean`)

`|S| g = q^M a^m b^n s t`, `a = q²-1`, `b = q²+1`, `s = q²-q+1`, `t = q²+q+1`, `(g,M,m,n) = (2,9,3,1)`,
`(4,12,4,2)`. `dS q`, `dT q` are `qc (-q)`, `qc q` of `TrackD/QNum.lean`.
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

namespace TrackE

theorem zmod_two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem dS_eq (Q : ℕ) (hQ : 1 ≤ Q) : dS Q = qc (-(Q : ℤ)) := by
  have h1 : ((-(Q : ℤ)) ^ 2 + -(Q : ℤ) + 1).natAbs = Q ^ 2 - Q + 1 := by
    have h : Q ≤ Q ^ 2 := by nlinarith
    have : (-(Q : ℤ)) ^ 2 + -(Q : ℤ) + 1 = ((Q ^ 2 - Q + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h]; ring
    rw [this, Int.natAbs_natCast]
  rw [qc, h1, dS]; congr 2; omega

theorem dT_eq (Q : ℕ) (hQ : 1 ≤ Q) : dT Q = qc (Q : ℤ) := by
  have h1 : (((Q : ℤ)) ^ 2 + (Q : ℤ) + 1).natAbs = Q ^ 2 + Q + 1 := by
    have : ((Q : ℤ)) ^ 2 + (Q : ℤ) + 1 = ((Q ^ 2 + Q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [qc, h1, dT]; congr 2; omega

section num
variable {Q : ℕ} (h3 : 3 ≤ Q) (ho : Q % 2 = 1)
include h3 ho

theorem dS_facts : 7 ≤ dS Q ∧ ¬ 2 ∣ dS Q ∧ ¬ 3 ∣ dS Q ∧ dS Q * Nat.gcd 3 (Q + 1) = Q ^ 2 - Q + 1 := by
  have h : -(Q : ℤ) = Q ∨ -(Q : ℤ) = -Q := .inr rfl
  have h1 := qc_mul (-(Q : ℤ))
  rw [dS_eq Q (by omega)]
  refine ⟨qc_ge h h3 ho, qc_odd h ho, not_three_dvd_qc _, ?_⟩
  have h2 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_left 3 (Q + 1))
  rw [show (-(Q : ℤ) - 1).natAbs = Q + 1 by omega] at h1
  rw [h1]
  have h : Q ≤ Q ^ 2 := by nlinarith
  have : (-(Q : ℤ)) ^ 2 + -(Q : ℤ) + 1 = ((Q ^ 2 - Q + 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h]; ring
  rw [this, Int.natAbs_natCast]

theorem dT_facts : 7 ≤ dT Q ∧ ¬ 2 ∣ dT Q ∧ ¬ 3 ∣ dT Q ∧ dT Q * Nat.gcd 3 (Q - 1) = Q ^ 2 + Q + 1 := by
  have h : (Q : ℤ) = Q ∨ (Q : ℤ) = -Q := .inl rfl
  have h1 := qc_mul (Q : ℤ)
  rw [dT_eq Q (by omega)]
  refine ⟨qc_ge h h3 ho, qc_odd h ho, not_three_dvd_qc _, ?_⟩
  rw [show ((Q : ℤ) - 1).natAbs = Q - 1 by omega] at h1
  rw [h1]
  have : ((Q : ℤ)) ^ 2 + (Q : ℤ) + 1 = ((Q ^ 2 + Q + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]

theorem dW_facts : 5 ≤ dW Q ∧ ¬ 2 ∣ dW Q ∧ ¬ 3 ∣ dW Q ∧ dW Q * 2 = Q ^ 2 + 1 := by
  have h1 := sq_mod_four ho
  have h2 := sq_mod_three Q
  have h4 : 9 ≤ Q ^ 2 := by nlinarith
  unfold dW
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem dS_iff {r : ℕ} (hr : r.Prime) : r ∣ dS Q ↔ orderOf (Q : ZMod r) = 6 := by
  have h : -(Q : ℤ) = Q ∨ -(Q : ℤ) = -Q := .inr rfl
  haveI := Fact.mk hr
  rw [dS_eq Q (by omega), order_three_iff hr]
  have h1 : ((-(Q : ℤ) : ℤ) : ZMod r) = -(Q : ZMod r) := by push_cast; rfl
  rw [h1]
  generalize (Q : ZMod r) = x
  constructor
  · intro h2
    have e3 : (-x) ^ 3 = 1 := h2 ▸ pow_orderOf_eq_one _
    have e3' : x ^ 3 = -1 := by linear_combination -e3
    have hx : orderOf x ∣ 2 * 3 := by
      rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, e3']; ring
    have hne : (1 : ZMod r) ≠ -1 := by
      intro h4
      have h5 : -x = x := by linear_combination (-x) * h4
      rw [h5] at h2
      have hr2 : r = 2 := by
        by_contra hr2; exact no_common hr hr2 h4
      subst hr2
      rcases zmod_two x with h6 | h6
      · rw [h6, orderOf_zero] at h2; omega
      · rw [h6, orderOf_one] at h2; omega
    have n1 : ¬ orderOf x ∣ 3 := fun h4 ↦ by
      rw [orderOf_dvd_iff_pow_eq_one, e3'] at h4; exact hne h4.symm
    have n2 : ¬ orderOf x ∣ 2 := fun h4 ↦ by
      rw [orderOf_dvd_iff_pow_eq_one] at h4
      have h5 : x = -1 := by linear_combination e3' - x * h4
      rw [h5, neg_neg, orderOf_one] at h2; omega
    have hle := Nat.le_of_dvd (by norm_num) hx
    interval_cases orderOf x <;> omega
  · intro h2
    have e6 : x ^ 6 = 1 := h2 ▸ pow_orderOf_eq_one _
    have n3 : x ^ 3 ≠ 1 := fun h4 ↦ by
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4); omega
    have e3 : x ^ 3 = -1 := (sq_eq_one_iff.1 (by rw [← pow_mul]; exact e6)).resolve_left n3
    have h4 : (-x) ^ 3 = 1 := by linear_combination -e3
    refine orderOf_eq_prime h4 fun h5 ↦ ?_
    have h6 : x = -1 := by linear_combination -h5
    have h7 : x ^ 2 = 1 := by rw [h6]; ring
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h7); omega

theorem dT_iff {r : ℕ} (hr : r.Prime) : r ∣ dT Q ↔ orderOf (Q : ZMod r) = 3 := by
  rw [dT_eq Q (by omega), order_three_iff hr]; simp

theorem dW_iff {r : ℕ} (hr : r.Prime) : r ∣ dW Q ↔ orderOf (Q : ZMod r) = 4 := by
  have := order_four_iff (Q := (Q : ℤ)) (.inl rfl) ho hr
  rw [dW, this]; simp

omit ho in
theorem fact_six : Q ^ 6 - 1 = (Q ^ 2 - 1) * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)) ∧
    Q ^ 4 - 1 = (Q ^ 2 - 1) * (Q ^ 2 + 1) := by
  have h1 : Q ≤ Q ^ 2 := by nlinarith
  have h2 : 1 ≤ Q ^ 2 := by omega
  have h4 : 1 ≤ Q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h6 : 1 ≤ Q ^ 6 := Nat.one_le_pow _ _ (by omega)
  constructor
  · zify [h1, h2, h6]; ring
  · zify [h2, h4]; ring

end num

/-- The parameters of `S`. -/
theorem InD.data {d : LieTypeIndex} (h : InD d) : ∃ q : PrimePower, q.p ≠ 2 ∧
    d.fieldOrder = q.card ∧ d.characteristic = q.p ∧ d.fieldExponent = q.exponent ∧
    d.InStandardRange ∧ d ≠ .tits ∧ 3 ≤ q.card ∧ q.card % 2 = 1 ∧
    (topM d = 9 ∧ (d = .C 3 q ∨ d = .B 3 q) ∧ lieOrder d * 2 = q.card ^ 9 * ((q.card ^ 2 - 1) ^ 3 *
        (q.card ^ 2 + 1) ^ 1 * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1))) ∨
      topM d = 12 ∧ d = .D 4 q ∧ lieOrder d * 4 = q.card ^ 12 * ((q.card ^ 2 - 1) ^ 4 *
        (q.card ^ 2 + 1) ^ 2 * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1)))) := by
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨-, h3, -⟩ := q_facts q hq
  have ho := TD.odd_card hq
  obtain ⟨e6, e4⟩ := fact_six h3
  have hBC : (d = .C 3 q ∨ d = .B 3 q) → ∃ q : PrimePower, q.p ≠ 2 ∧
    d.fieldOrder = q.card ∧ d.characteristic = q.p ∧ d.fieldExponent = q.exponent ∧
    d.InStandardRange ∧ d ≠ .tits ∧ 3 ≤ q.card ∧ q.card % 2 = 1 ∧
    (topM d = 9 ∧ (d = .C 3 q ∨ d = .B 3 q) ∧ lieOrder d * 2 = q.card ^ 9 * ((q.card ^ 2 - 1) ^ 3 *
        (q.card ^ 2 + 1) ^ 1 * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1))) ∨
      topM d = 12 ∧ d = .D 4 q ∧ lieOrder d * 4 = q.card ^ 12 * ((q.card ^ 2 - 1) ^ 4 *
        (q.card ^ 2 + 1) ^ 2 * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1)))) := by
    intro h
    have hst : d.InStandardRange := by
      rcases h with rfl | rfl <;> rw [LieTypeIndex.inStandardRange_iff]
      · exact ⟨by omega, hq⟩
      · exact ⟨by omega, by omega⟩
    have h1 : lieOrder d * 2 = q.card ^ 9 * ((q.card ^ 2 - 1) * ((q.card ^ 4 - 1) *
        (q.card ^ 6 - 1))) := by
      have h2 := order_mul_diag d hst
      have h5 : diagNumber d = 2 := by
        have : diagNumber d = Nat.gcd 2 (q.card - 1) := by rcases h with rfl | rfl <;> rfl
        rw [this]; exact Nat.gcd_eq_left (by omega)
      rw [h5] at h2
      rw [h2]
      have : inndiagOrder d = q.card ^ 3 ^ 2 * ∏ i ∈ Icc 1 3, (q.card ^ (2 * i) - 1) := by
        rcases h with rfl | rfl <;> rfl
      rw [this, show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by norm_num),
        show 3 ^ 2 = 9 by rfl, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl]
    refine ⟨q, hq, ?_, ?_, ?_, hst, ?_, h3, ho, .inl ⟨?_, h, ?_⟩⟩
    · rcases h with rfl | rfl <;> rfl
    · rcases h with rfl | rfl <;> rfl
    · rcases h with rfl | rfl <;> rfl
    · rcases h with rfl | rfl <;> simp
    · rcases h with rfl | rfl <;> rfl
    · rw [h1, e6, e4]; ring
  rcases h with h | h | rfl
  · exact hBC (.inl h)
  · exact hBC (.inr h)
  · have hst : (LieTypeIndex.D 4 q).InStandardRange := by
      rw [LieTypeIndex.inStandardRange_iff]
    refine ⟨q, hq, rfl, rfl, rfl, hst, by simp, h3, ho, .inr ⟨rfl, rfl, ?_⟩⟩
    have h2 := order_mul_diag _ hst
    have h5 : diagNumber (.D 4 q) = 4 := by
      refine Nat.gcd_eq_left ?_
      have h6 := sq_mod_four ho
      have h7 : 4 ∣ q.card ^ 2 - 1 := by omega
      rw [e4]; exact h7.mul_right _
    rw [h5] at h2
    rw [h2]
    have : inndiagOrder (.D 4 q) = q.card ^ (4 * 3) * (q.card ^ 4 - 1) *
      ∏ i ∈ Icc 1 3, (q.card ^ (2 * i) - 1) := rfl
    rw [this, show Icc 1 3 = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by norm_num),
      show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl, e4, e6]
    ring

section val
variable {Q r : ℕ} (h3 : 3 ≤ Q) (ho : Q % 2 = 1) (hr : r.Prime) (hr2 : r ≠ 2)
include h3 ho hr hr2

/-- `r ∣ q² - 1`: then `r ∤ q²+1`, and `(st)_r ≤ 3`; `2 (q²-1)_r ≤ q + 1`. -/
theorem val_a (h : r ∣ Q ^ 2 - 1) : ¬ r ∣ Q ^ 2 + 1 ∧
    rPart r (Q ^ 2 - Q + 1) * rPart r (Q ^ 2 + Q + 1) ≤ 3 ∧ 2 * rPart r (Q ^ 2 - 1) ≤ Q + 1 := by
  obtain ⟨-, -, s3, s4⟩ := dS_facts h3 ho
  obtain ⟨-, -, t3, t4⟩ := dT_facts h3 ho
  have h9 : 9 ≤ Q ^ 2 := by nlinarith
  have hr2' : ¬ r ∣ 2 := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  have hs : ¬ r ∣ dS Q := fun h1 ↦ by
    have h2 := (dS_iff h3 ho hr).1 h1
    have h5 := (Item4.dvd_pow_sub_one (by omega) 2).1 h
    rw [h2] at h5; have := Nat.le_of_dvd two_pos h5; omega
  have ht : ¬ r ∣ dT Q := fun h1 ↦ by
    have h2 := (dT_iff h3 ho hr).1 h1
    have h5 := (Item4.dvd_pow_sub_one (by omega) 2).1 h
    rw [h2] at h5; have := Nat.le_of_dvd two_pos h5; omega
  refine ⟨fun h1 ↦ hr2' ?_, ?_, ?_⟩
  · have := Nat.dvd_sub h1 h
    rwa [show Q ^ 2 + 1 - (Q ^ 2 - 1) = 2 by omega] at this
  · have g1 : Nat.gcd 3 (Q + 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
    have g2 : Nat.gcd 3 (Q - 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
    rw [← s4, ← t4, rPart_mul_left hs g1, rPart_mul_left ht g2]
    refine (Nat.mul_le_mul (rPart_le g1) (rPart_le g2)).trans ?_
    rcases gcd3 (Q + 1) with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> rcases gcd3 (Q - 1) with ⟨h4, h5⟩ | ⟨h4, -⟩ <;>
      rw [h1, h4]
    · omega
    all_goals norm_num
  · have e : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by simpa using Nat.sq_sub_sq Q 1
    rw [e] at h ⊢
    have key : ∀ x, x % 2 = 0 → x ≠ 0 → 2 * rPart r x ≤ x := by
      intro x hx hx0
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      rw [rPart_mul_left hr2' (by omega)]
      exact Nat.mul_le_mul_left _ (rPart_le (by omega))
    rcases hr.dvd_mul.1 h with h1 | h1
    · have : ¬ r ∣ Q - 1 := fun h2 ↦ hr2' (by
        have := Nat.dvd_sub h1 h2; rwa [show Q + 1 - (Q - 1) = 2 by omega] at this)
      rw [mul_comm (Q + 1) (Q - 1), rPart_mul_left this (by omega)]; exact key _ (by omega) (by omega)
    · have : ¬ r ∣ Q + 1 := fun h2 ↦ hr2' (by
        have := Nat.dvd_sub h2 h1; rwa [show Q + 1 - (Q - 1) = 2 by omega] at this)
      rw [rPart_mul_left this (by omega)]
      have := key (Q - 1) (by omega) (by omega); omega

/-- `r ∤ q² - 1`: `r` divides at most one of the other factors. -/
theorem val_na (h : ¬ r ∣ Q ^ 2 - 1) (hQ : ¬ r ∣ Q) :
    (r ∣ Q ^ 2 + 1 → r ∣ dW Q) ∧ (r ∣ Q ^ 2 - Q + 1 → r ∣ dS Q) ∧ (r ∣ Q ^ 2 + Q + 1 → r ∣ dT Q) := by
  obtain ⟨-, -, s3, s4⟩ := dS_facts h3 ho
  obtain ⟨-, -, t3, t4⟩ := dT_facts h3 ho
  obtain ⟨-, -, w3, w4⟩ := dW_facts h3 ho
  have e : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by simpa using Nat.sq_sub_sq Q 1
  rw [e] at h
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [← w4] at h1
    exact (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2)
  · rw [← s4] at h1
    exact (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ h ((h2.trans (Nat.gcd_dvd_right _ _)).mul_right _)
  · rw [← t4] at h1
    exact (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ h ((h2.trans (Nat.gcd_dvd_right _ _)).mul_left _)

/-- The `r`-part of the product. -/
theorem val_prod {N g M m n : ℕ} (hg : ¬ r ∣ g) (hQ : ¬ r ∣ Q)
    (h : N * g = Q ^ M * ((Q ^ 2 - 1) ^ m * (Q ^ 2 + 1) ^ n * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)))) :
    rPart r N = rPart r (Q ^ 2 - 1) ^ m * rPart r (Q ^ 2 + 1) ^ n *
      (rPart r (Q ^ 2 - Q + 1) * rPart r (Q ^ 2 + Q + 1)) := by
  have h9 : 9 ≤ Q ^ 2 := by nlinarith
  have a0 : Q ^ 2 - 1 ≠ 0 := by omega
  have g0 : g ≠ 0 := by rintro rfl; exact hg (dvd_zero _)
  have hR : (Q ^ 2 - 1) ^ m * (Q ^ 2 + 1) ^ n * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ a0) (pow_ne_zero _ (Nat.succ_ne_zero _)))
      (mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
  have hN : N ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ (by omega)) hR h.symm
  have h1 := congrArg (rPart r) h
  rw [mul_comm N, rPart_mul_left hg hN, rPart_mul_left (fun h ↦ hQ (hr.dvd_of_dvd_pow h)) hR,
    rPart_mul (mul_ne_zero (pow_ne_zero _ a0) (pow_ne_zero _ (Nat.succ_ne_zero _)))
      (mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)),
    rPart_mul (pow_ne_zero _ a0) (pow_ne_zero _ (Nat.succ_ne_zero _)),
    rPart_mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _), rPart_pow, rPart_pow] at h1
  exact h1

/-- `(q²-1)_r = 1`, and the three possibilities. -/
theorem val_three (h : ¬ r ∣ Q ^ 2 - 1) (hQ : ¬ r ∣ Q) :
    rPart r (Q ^ 2 - 1) = 1 ∧
    (r ∣ dW Q ∧ rPart r (Q ^ 2 + 1) = rPart r (dW Q) ∧ rPart r (Q ^ 2 - Q + 1) = 1 ∧
        rPart r (Q ^ 2 + Q + 1) = 1 ∨
      r ∣ dS Q ∧ rPart r (Q ^ 2 + 1) = 1 ∧ rPart r (Q ^ 2 - Q + 1) = rPart r (dS Q) ∧
        rPart r (Q ^ 2 + Q + 1) = 1 ∨
      r ∣ dT Q ∧ rPart r (Q ^ 2 + 1) = 1 ∧ rPart r (Q ^ 2 - Q + 1) = 1 ∧
        rPart r (Q ^ 2 + Q + 1) = rPart r (dT Q) ∨
      ¬ r ∣ dW Q * dS Q * dT Q ∧ rPart r (Q ^ 2 + 1) = 1 ∧ rPart r (Q ^ 2 - Q + 1) = 1 ∧
        rPart r (Q ^ 2 + Q + 1) = 1) := by
  obtain ⟨n1, n2, n3⟩ := val_na h3 ho hr hr2 h hQ
  obtain ⟨-, -, s3, s4⟩ := dS_facts h3 ho
  obtain ⟨-, -, t3, t4⟩ := dT_facts h3 ho
  obtain ⟨-, -, w3, w4⟩ := dW_facts h3 ho
  have e : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by simpa using Nat.sq_sub_sq Q 1
  have hp : ¬ r ∣ Q + 1 := fun h1 ↦ h (e ▸ h1.mul_right _)
  have hm : ¬ r ∣ Q - 1 := fun h1 ↦ h (e ▸ h1.mul_left _)
  have hr2' : ¬ r ∣ 2 := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  have eW : rPart r (Q ^ 2 + 1) = rPart r (dW Q) := by
    rw [← w4, mul_comm, rPart_mul_left hr2' (by rintro h; rw [h] at w3; exact w3 (dvd_zero _))]
  have eS : rPart r (Q ^ 2 - Q + 1) = rPart r (dS Q) := by
    rw [← s4, mul_comm, rPart_mul_left (fun h1 ↦ hp (h1.trans (Nat.gcd_dvd_right _ _)))
      (by rintro h; rw [h] at s3; exact s3 (dvd_zero _))]
  have eT : rPart r (Q ^ 2 + Q + 1) = rPart r (dT Q) := by
    rw [← t4, mul_comm, rPart_mul_left (fun h1 ↦ hm (h1.trans (Nat.gcd_dvd_right _ _)))
      (by rintro h; rw [h] at t3; exact t3 (dvd_zero _))]
  refine ⟨rPart_one_of h, ?_⟩
  rw [eW, eS, eT]
  by_cases hw : r ∣ dW Q
  · have o := (dW_iff h3 ho hr).1 hw
    exact .inl ⟨hw, rfl, rPart_one_of fun h1 ↦ by have := (dS_iff h3 ho hr).1 h1; omega,
      rPart_one_of fun h1 ↦ by have := (dT_iff h3 ho hr).1 h1; omega⟩
  by_cases hs : r ∣ dS Q
  · have o := (dS_iff h3 ho hr).1 hs
    exact .inr (.inl ⟨hs, rPart_one_of hw, rfl,
      rPart_one_of fun h1 ↦ by have := (dT_iff h3 ho hr).1 h1; omega⟩)
  by_cases ht : r ∣ dT Q
  · exact .inr (.inr (.inl ⟨ht, rPart_one_of hw, rPart_one_of hs, rfl⟩))
  · exact .inr (.inr (.inr ⟨ndm hr (ndm hr hw hs) ht, rPart_one_of hw, rPart_one_of hs,
      rPart_one_of ht⟩))

end val

end TrackE

end Kourovka.Blueprint
