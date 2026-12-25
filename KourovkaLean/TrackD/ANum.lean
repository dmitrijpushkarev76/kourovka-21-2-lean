import KourovkaLean.Blueprint.TextA
import KourovkaLean.TrackD.BFive

/-!
# TEXT A, section 1 and Step 1, numbers: `A_15_num`, `A_1_num`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

section
variable {q : ℕ} (ho : q % 2 = 1) (h3 : 3 ≤ q)
include ho

theorem aC_two : 2 * aC q = q ^ 2 + 1 := by
  have := sq_mod_four ho
  unfold aC; omega

theorem aN_eq : aN q = q ^ 4 * (q ^ 2 - 1) ^ 2 * aC q := by
  have h1 := aC_two ho
  unfold aN
  refine Nat.div_eq_of_eq_mul_left two_pos ?_
  rw [← h1]; ring

theorem aC_odd : aC q % 2 = 1 := by
  have h1 := aC_two ho
  have := sq_mod_four ho
  omega

include h3

theorem aC_ge : 5 ≤ aC q := by
  have h1 := aC_two ho; nlinarith

theorem aC_coprime : (aC q).Coprime (q * (q ^ 2 - 1)) := by
  have h1 := aC_two ho
  have h2 := aC_odd ho
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  refine Nat.coprime_of_dvd fun t ht h4 h5 ↦ ?_
  have h6 : t ∣ q ^ 2 + 1 := h1 ▸ h4.mul_left 2
  rcases ht.dvd_mul.1 h5 with h | h
  · have h7 : t ∣ 1 := (Nat.dvd_add_right (h.trans (dvd_pow_self q two_ne_zero))).1 h6
    exact ht.one_lt.ne' (Nat.dvd_one.1 h7)
  · have h7 : t ∣ 2 := by
      have := Nat.dvd_sub h6 h
      rwa [show q ^ 2 + 1 - (q ^ 2 - 1) = 2 by omega] at this
    obtain rfl := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h7
    omega

theorem aN_pos : 0 < aN q := by
  have h1 := aC_ge ho h3
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  rw [aN_eq ho]
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos (by omega) _)) (by omega)

theorem aN_part {t : ℕ} (ht : t.Prime) (h : t ∣ aC q) : rPart t (aN q) = rPart t (aC q) := by
  have h1 := aC_ge ho h3
  rw [aN_eq ho]
  refine rPart_mul_left (fun h4 ↦ ?_) (by omega)
  have hc := aC_coprime ho h3
  refine ht.one_lt.ne' (Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd h ?_))
  rcases ht.dvd_mul.1 h4 with h4 | h4
  · exact (ht.dvd_of_dvd_pow h4).mul_right _
  · exact (ht.dvd_of_dvd_pow h4).mul_left _

/-- `n_r ≤ ((q+1)/2)² ≤ c` or `n_r ≤ c`, for odd `r ∤ q`. -/
theorem aN_odd_part {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrq : ¬ r ∣ q) : rPart r (aN q) ≤ aC q := by
  have h1 := aC_ge ho h3
  have h1' := aC_two ho
  by_cases hc : r ∣ aC q
  · rw [aN_part ho h3 hr hc]; exact rPart_le (by omega)
  have hq2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  have e : aN q = q ^ 4 * aC q * ((q + 1) * (q - 1)) ^ 2 := by rw [aN_eq ho, hq2]; ring
  have hne : (q + 1) * (q - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [e, rPart_mul_left (fun h ↦ (hr.dvd_mul.1 h).elim (fun h ↦ hrq (hr.dvd_of_dvd_pow h)) hc)
    (pow_ne_zero _ hne), rPart_pow, rPart_mul (by omega) (by omega)]
  -- half of an even number
  have half : ∀ x, x ≠ 0 → x % 2 = 0 → rPart r x ≤ x / 2 := by
    intro x hx hx2
    have h2 : x = 2 * (x / 2) := by omega
    have h4 : rPart r x = rPart r (x / 2) := by
      conv_lhs => rw [h2]
      exact rPart_mul_left (fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)) (by omega)
    rw [h4]; exact rPart_le (by omega)
  have h5 : rPart r (q + 1) * rPart r (q - 1) ≤ (q + 1) / 2 := by
    by_cases h : r ∣ q + 1
    · have h6 : ¬ r ∣ q - 1 := fun h6 ↦ by
        have := Nat.dvd_sub h h6
        rw [show q + 1 - (q - 1) = 2 by omega] at this
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
      rw [rPart_one_of h6, mul_one]; exact half _ (by omega) (by omega)
    · rw [rPart_one_of h, one_mul]
      exact (half _ (by omega) (by omega)).trans (Nat.div_le_div_right (by omega))
  have h6 := Nat.pow_le_pow_left h5 2
  have h7 : 2 * ((q + 1) / 2) = q + 1 := by omega
  nlinarith

/-- `n_2 = 4 w²`, `w = (q-ε)_2`. -/
theorem aN_two_part : ∃ w s, w = 2 ^ s ∧ 4 ≤ w ∧ w ≤ q + 1 ∧ w ∣ aC q - 1 ∧ rPart 2 (aN q) = 4 * w ^ 2 := by
  have h1 := aC_ge ho h3
  have h1' := aC_two ho
  have h1o := aC_odd ho
  have hq2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  have e : aN q = q ^ 4 * aC q * ((q + 1) * (q - 1)) ^ 2 := by rw [aN_eq ho, hq2]; ring
  have hne : (q + 1) * (q - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have e2 : rPart 2 (aN q) = (rPart 2 (q + 1) * rPart 2 (q - 1)) ^ 2 := by
    rw [e, rPart_mul_left (fun h ↦ ?_) (pow_ne_zero _ hne), rPart_pow, rPart_mul (by omega) (by omega)]
    rcases Nat.prime_two.dvd_mul.1 h with h | h
    · have := Nat.prime_two.dvd_of_dvd_pow h; omega
    · omega
  have hc : aC q - 1 = (q + 1) * (q - 1) / 2 := by rw [← hq2]; omega
  have four : ∀ x, x ≠ 0 → x % 4 = 0 → 4 ≤ rPart 2 x := by
    intro x hx h
    have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hx).1 (Nat.dvd_of_mod_eq_zero h)
    exact Nat.pow_le_pow_right two_pos h5
  have dv : ∀ x, rPart 2 x ∣ x := fun x ↦ Nat.ordProj_dvd _ _
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
  · refine ⟨rPart 2 (q - 1), _, rfl, four _ (by omega) (by omega),
      (rPart_le (by omega)).trans (by omega), ?_, ?_⟩
    · rw [hc]
      have : (q + 1) * (q - 1) / 2 = (q + 1) / 2 * (q - 1) :=
        Nat.div_mul_right_comm (by omega) _ |>.symm
      rw [this]; exact (dv _).mul_left _
    · rw [e2, rPart_two_mod (n := q + 1) (by omega)]; ring
  · refine ⟨rPart 2 (q + 1), _, rfl, four _ (by omega) (by omega), rPart_le (by omega), ?_, ?_⟩
    · rw [hc, Nat.mul_div_assoc _ (show 2 ∣ q - 1 by omega)]; exact (dv _).mul_right _
    · rw [e2, rPart_two_mod (n := q - 1) (by omega)]; ring

end

theorem a_15_num : A_15_num := by
  intro q hq h3
  have ho := Nat.odd_iff.1 hq
  refine ⟨Nat.odd_iff.2 (aC_odd ho), aC_coprime ho h3, aC_ge ho h3, fun t ht ↦ ?_,
    fun t ht ↦ aN_part ho h3 ht.1 ht.2⟩
  have := order_four_iff (Q := (q : ℤ)) (.inl rfl) ho ht
  rwa [Int.cast_natCast] at this

theorem pp_odd {q : PrimePower} (hq : q.p ≠ 2) : q.card % 2 = 1 ∧ 3 ≤ q.card := by
  have h1 := odd_card hq
  have h2 := two_le_card q
  exact ⟨h1, by omega⟩

/-- A prime of order `4f` divides `c`. -/
theorem prime_4f {q : PrimePower} (hq : q.p ≠ 2) :
    ∃ l, l.Prime ∧ 5 ≤ l ∧ l ∣ aC q.card ∧ orderOf (q.p : ZMod l) = 4 * q.exponent := by
  have hf := q.exponent_pos
  have hp := q.prime_p.two_le
  obtain ⟨l, hl, ho⟩ := exists_primitive_prime (a := q.p) (m := 4 * q.exponent) (by omega) (by omega)
  have h5 := five_le hl (x := (q.p : ZMod l)) (by omega)
  refine ⟨l, hl, h5, ?_, ho⟩
  refine (order_four_iff (Q := (q.card : ℤ)) (.inl rfl) (pp_odd hq).1 hl).2 ?_
  rw [Int.cast_natCast, q.card_def, Nat.cast_pow, orderOf_pow' _ hf.ne', ho,
    Nat.gcd_eq_right (dvd_mul_left _ _)]
  exact Nat.mul_div_cancel _ hf

theorem aN_char {q : PrimePower} (hq : q.p ≠ 2) : rPart q.p (aN q.card) = q.p ^ (4 * q.exponent) := by
  obtain ⟨ho, h3⟩ := pp_odd hq
  refine rPart_of_form (m := (q.card ^ 2 - 1) ^ 2 * aC q.card) q.prime_p ?_ fun h ↦ ?_
  · rw [aN_eq ho, mul_assoc]; congr 1
    rw [q.card_def, ← pow_mul, mul_comm]
  · have h1 := aC_two ho
    have hpq := p_dvd_card q
    have h9 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : q.p ∣ q.card ^ 2 := hpq.trans (dvd_pow_self _ two_ne_zero)
    rcases q.prime_p.dvd_mul.1 h with h | h
    · have h3 := Nat.dvd_sub h2 (q.prime_p.dvd_of_dvd_pow h)
      rw [show q.card ^ 2 - (q.card ^ 2 - 1) = 1 by omega] at h3
      exact q.prime_p.one_lt.ne' (Nat.dvd_one.1 h3)
    · have h4 : q.p ∣ q.card ^ 2 + 1 := h1 ▸ h.mul_left 2
      exact q.prime_p.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h4))

theorem a_1_num : A_1_num := by
  intro q hq r k hr hrc hk hlt hmod
  obtain ⟨ho, h3⟩ := pp_odd hq
  have hc5 := aC_ge ho h3
  have hc2 := aC_two ho
  have hrk : 1 < r ^ k := Nat.one_lt_pow (by omega) hr.one_lt
  have hdv : aC q.card ∣ r ^ k - 1 := (Nat.modEq_iff_dvd' hrk.le).1 hmod.symm
  have hle := Nat.le_of_dvd (by omega) hdv
  by_cases hrp : r = q.p
  · -- `r = p`
    exfalso
    subst hrp
    rw [aN_char hq] at hlt
    have h1 := (Nat.pow_lt_pow_iff_right hr.one_lt).1 hlt
    obtain ⟨l, hl, -, hlc, hlo⟩ := prime_4f hq
    have h2 := em (h := k) (i := 1) (r := l) hr.pos (by rw [pow_one]; exact hlc.trans hdv)
    rw [hlo, mul_one] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  by_cases hr2 : r = 2
  · subst hr2
    obtain ⟨w, s, hws, h4, hwq, hwc, hw2⟩ := aN_two_part ho h3
    rw [hw2] at hlt
    obtain ⟨j, hj⟩ := hdv
    have hk1 : 2 ^ k = aC q.card * j + 1 := by omega
    have hj0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · exact h
    -- `2^k ≤ 2w²`
    have hk2 : 2 ^ k ≤ 2 * w ^ 2 := by
      have e : 4 * w ^ 2 = 2 ^ (2 * s + 2) := by rw [hws]; ring
      rw [e] at hlt
      have h5 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
      calc 2 ^ k ≤ 2 ^ (2 * s + 1) := Nat.pow_le_pow_right two_pos (by omega)
        _ = _ := by rw [hws]; ring
    -- `w ∣ 2^k`
    have hcw : w ^ 2 + 2 ≤ 2 * aC q.card + 2 * w := by
      obtain ⟨x, rfl⟩ : ∃ x, w = x + 1 := ⟨w - 1, by omega⟩
      have : x ^ 2 ≤ q.card ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hwk : w ∣ 2 ^ k := by
      rw [hws]
      refine pow_dvd_pow 2 ?_
      by_contra h5
      have h6 : 2 ^ k ≤ w := by rw [hws]; exact Nat.pow_le_pow_right two_pos (by omega)
      nlinarith
    have hwj : w ∣ j + 1 := by
      obtain ⟨y, hy⟩ := hwc
      have h5 : aC q.card = w * y + 1 := by omega
      rw [h5] at hk1
      have h6 : 2 ^ k = w * (y * j) + (j + 1) := by rw [hk1]; ring
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 (h6 ▸ hwk)
    have hjw : w ≤ j + 1 := Nat.le_of_dvd (by omega) hwj
    have hw4 : w = 4 := by
      by_contra hne
      have hs3 : 3 ≤ s := by
        by_contra hs
        have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num at hws <;> omega
      have hw8 : 8 ≤ w := by rw [hws]; exact (Nat.pow_le_pow_right two_pos hs3 : 2 ^ 3 ≤ _)
      obtain ⟨x, rfl⟩ : ∃ x, w = x + 8 := ⟨w - 8, by omega⟩
      have h5 : aC q.card * (x + 7) ≤ aC q.card * j := Nat.mul_le_mul_left _ (by omega)
      have h6 : (x ^ 2 + 14 * x + 50) * (x + 7) ≤ 2 * aC q.card * (x + 7) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      nlinarith
    subst hw4
    have h5 : aC q.card * 3 ≤ aC q.card * j := Nat.mul_le_mul_left _ (by omega)
    have h6 : q.card < 5 := by nlinarith
    have h7 : q.card = 3 := by omega
    have h8 : aC q.card = 5 := by rw [h7]; rfl
    refine ⟨h7, rfl, ?_⟩
    rw [h8] at hk1
    have hk6 : k < 6 := by
      by_contra h9
      have := Nat.pow_le_pow_right two_pos (show 6 ≤ k by omega)
      omega
    interval_cases k <;> omega
  · -- `r` odd, `r ≠ p`
    exfalso
    have h1 := aN_odd_part ho h3 hr hr2 fun h ↦ hrp (by
      rw [q.card_def] at h
      exact (Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow h))
    omega

end Kourovka.Blueprint.TD
