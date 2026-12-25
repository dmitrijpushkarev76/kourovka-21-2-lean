import KourovkaLean.TrackD.BZero

/-!
# TEXT B, section 5: `B_5`

The source's case list is replaced by one equation. With `J` the largest exponent of `T` and `N` as
in the table, the primes of order `u₀` and `hJ` give `hJ ∈ {3f, 4f, 6f}`, so `2N = cJ` with `c = 4, 3,
2`; this leaves finitely many ranks, and a second exponent decides them.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

section
variable {p h i r : ℕ}

theorem em (hp : 0 < p) (h1 : r ∣ (p ^ h) ^ i - 1) : orderOf (p : ZMod r) ∣ h * i := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
  have h2 : 1 ≤ (p ^ h) ^ i := Nat.one_le_pow _ _ (pow_pos hp _)
  have h3 := (ZMod.natCast_eq_zero_iff _ _).2 h1
  rw [Nat.cast_sub h2] at h3
  push_cast at h3; exact sub_eq_zero.1 h3

theorem ep (h1 : r ∣ (p ^ h) ^ i + 1) : orderOf (p : ZMod r) ∣ h * (2 * i) := by
  have h3 := (ZMod.natCast_eq_zero_iff _ _).2 h1
  push_cast at h3
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul, mul_comm 2, pow_mul, eq_neg_of_add_eq_zero_left h3]
  ring

theorem dm (hp : 0 < p) (h1 : orderOf (p : ZMod r) ∣ h * i) : r ∣ (p ^ h) ^ i - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul] at h1
  have h2 : 1 ≤ (p ^ h) ^ i := Nat.one_le_pow _ _ (pow_pos hp _)
  refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
  rw [Nat.cast_sub h2]; push_cast; rw [h1]; ring

theorem dp (hr : r.Prime) (h1 : orderOf (p : ZMod r) = h * (2 * i)) (h0 : 0 < h * i) :
    r ∣ (p ^ h) ^ i + 1 := by
  haveI := Fact.mk hr
  refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
  push_cast
  have h2 : ((p : ZMod r) ^ h) ^ i ≠ 1 := by
    rw [← pow_mul]; intro h3
    have := Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one h3)
    rw [h1] at this
    have e : h * (2 * i) = 2 * (h * i) := by ring
    omega
  have h3 : (((p : ZMod r) ^ h) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul, show h * (i * 2) = h * (2 * i) by ring, ← h1, pow_orderOf_eq_one]
  rw [(sq_eq_one_iff.1 h3).resolve_left h2]; ring

end

/-- The largest exponent. -/
def J1 : LieTypeIndex → ℕ
  | .A n _ => n + 1
  | .twistedA n _ => if Even n then 2 * n + 2 else 2 * n
  | .B n _ | .C n _ | .twistedD n _ => 2 * n
  | .D n _ => 2 * n - 2
  | .E6 _ | .F4 _ | .trialityD4 _ => 12
  | .twistedE6 _ | .E7 _ => 18
  | .E8 _ => 30
  | .G2 _ | .reeG2 _ => 6
  | _ => 0

theorem pp_card (q : PrimePower) : q.card = q.p ^ q.exponent := q.card_def

/-- The orders of `p` modulo the primes dividing `|T|`. -/
theorem tab_le (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {r : ℕ}
    (hr : r.Prime) (hrp : r ≠ d.characteristic) (h : r ∣ inndiagOrder d) :
    ∃ i, 1 ≤ i ∧ i ≤ J1 d ∧ orderOf (d.characteristic : ZMod r) ∣ d.fieldExponent * i := by
  have hnp : ∀ (q : PrimePower) (k : ℕ), r ≠ q.p → ¬ r ∣ q.card ^ k := fun q k h1 h2 ↦
    h1 ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow
      (pp_card q ▸ h2))))
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → ℕ), r ∣ ∏ i ∈ s, g i → ∃ i ∈ s, r ∣ g i := fun s g h ↦
    (hr.prime.dvd_finsetProd_iff g).1 h
  have hm : ∀ (q : PrimePower) (i : ℕ), r ∣ q.card ^ i - 1 →
      orderOf (q.p : ZMod r) ∣ q.exponent * i := fun q i h ↦ em q.prime_p.pos (pp_card q ▸ h)
  have hpl : ∀ (q : PrimePower) (i : ℕ), r ∣ q.card ^ i + 1 →
      orderOf (q.p : ZMod r) ∣ q.exponent * (2 * i) := fun q i h ↦ ep (pp_card q ▸ h)
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1] at *
    simp only [inndiagOrder] at h
    obtain ⟨i, hi, h1⟩ := hprod _ _ ((hr.dvd_mul.1 h).resolve_left (hnp q _ hrp))
    rw [mem_Icc] at hi
    exact ⟨i, by omega, by omega, hm q i h1⟩
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1] at *
    simp only [inndiagOrder] at h
    obtain ⟨i, hi, h1⟩ := hprod _ _ ((hr.dvd_mul.1 h).resolve_left (hnp q _ hrp))
    rw [mem_Icc] at hi
    unfold twistedFactor at h1
    split_ifs at h1 with he
    · exact ⟨i, by omega, by split_ifs <;> omega, hm q i h1⟩
    · refine ⟨2 * i, by omega, ?_, hpl q i h1⟩
      split_ifs with hn
      · omega
      · rw [Nat.even_iff] at he hn; omega
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1] at *
    simp only [inndiagOrder] at h
    obtain ⟨i, hi, h1⟩ := hprod _ _ ((hr.dvd_mul.1 h).resolve_left (hnp q _ hrp))
    rw [mem_Icc] at hi
    exact ⟨2 * i, by omega, by omega, hm q _ h1⟩
  | D n q =>
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1] at *
    simp only [inndiagOrder, mul_assoc] at h
    rcases hr.dvd_mul.1 ((hr.dvd_mul.1 h).resolve_left (hnp q _ hrp)) with h | h
    · exact ⟨n, by omega, by omega, hm q _ h⟩
    · obtain ⟨i, hi, h1⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      exact ⟨2 * i, by omega, by omega, hm q _ h1⟩
  | twistedD n q =>
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1] at *
    simp only [inndiagOrder, mul_assoc] at h
    rcases hr.dvd_mul.1 ((hr.dvd_mul.1 h).resolve_left (hnp q _ hrp)) with h | h
    · exact ⟨2 * n, by omega, by omega, hpl q _ h⟩
    · obtain ⟨i, hi, h1⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      exact ⟨2 * i, by omega, by omega, hm q _ h1⟩
  | E6 q | E7 q | E8 q | F4 q | G2 q =>
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6,
      LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7,
      LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8,
      LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1] at *
    simp only [inndiagOrder] at h
    have h := (hr.dvd_mul.1 h).resolve_left (hnp q _ hrp)
    simp only [hr.dvd_mul, or_assoc] at h
    casesm* _ ∨ _ <;> (refine ⟨_, ?_, ?_, hm q _ (by assumption)⟩ <;> norm_num)
  | twistedE6 q =>
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1] at *
    simp only [inndiagOrder] at h
    have h := (hr.dvd_mul.1 h).resolve_left (hnp q _ hrp)
    simp only [hr.dvd_mul, or_assoc] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hpl q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hpl q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
  | trialityD4 q =>
    simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1] at *
    simp only [inndiagOrder] at h
    have h := (hr.dvd_mul.1 h).resolve_left (hnp q _ hrp)
    simp only [hr.dvd_mul, or_assoc] at h
    rcases h with h | h | h
    · refine ⟨12, by norm_num, by norm_num, hm q _ (h.trans ?_)⟩
      have e : q.card ^ 12 - 1 = (q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 4 - 1) := by
        have : 1 ≤ q.card ^ 4 := Nat.one_le_pow _ _ (one_le_two.trans (two_le_card q))
        obtain ⟨x, hx⟩ : ∃ x, q.card ^ 4 = x + 1 := ⟨q.card ^ 4 - 1, by omega⟩
        rw [show q.card ^ 12 = (q.card ^ 4) ^ 3 by ring, show q.card ^ 8 = (q.card ^ 4) ^ 2 by ring, hx,
          Nat.add_sub_cancel]
        refine Nat.sub_eq_of_eq_add ?_; ring
      rw [e]; exact dvd_mul_right _ _
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
    · exact ⟨_, by norm_num, by norm_num, hm q _ h⟩
  | reeG2 m =>
    simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2, J1] at *
    simp only [inndiagOrder] at h
    have h := (hr.dvd_mul.1 h).resolve_left fun h ↦
      hrp ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h)))
    rcases hr.dvd_mul.1 h with h | h
    · exact ⟨2 * 3, by norm_num, by norm_num, ep h⟩
    · exact ⟨1, by norm_num, by norm_num, em (by norm_num) (by rwa [pow_one])⟩
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

theorem mem_prod {s : Finset ℕ} {g : ℕ → ℕ} {r i : ℕ} (hi : i ∈ s) (h : r ∣ g i) : r ∣ ∏ i ∈ s, g i :=
  h.trans (dvd_prod_of_mem g hi)

/-- A prime of order `hJ` divides `|Inndiag T|`. -/
theorem tab_top (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {r : ℕ}
    (hr : r.Prime) (h : orderOf (d.characteristic : ZMod r) = d.fieldExponent * J1 d) :
    r ∣ inndiagOrder d := by
  have hm : ∀ (q : PrimePower) (i : ℕ), orderOf (q.p : ZMod r) = q.exponent * i →
      r ∣ q.card ^ i - 1 := fun q i h ↦ by rw [pp_card q]; exact dm q.prime_p.pos h.dvd
  have hpl : ∀ (q : PrimePower) (i : ℕ), 1 ≤ i → orderOf (q.p : ZMod r) = q.exponent * (2 * i) →
      r ∣ q.card ^ i + 1 := fun q i hi h ↦ by
    rw [pp_card q]; exact dp hr h (Nat.mul_pos q.exponent_pos hi)
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1] at h
    exact (mem_prod (i := n + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩) (hm q _ h)).mul_left _
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1] at h
    split_ifs at h with hn
    · refine (mem_prod (i := n + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩) ?_).mul_left _
      rw [twistedFactor, if_neg (by rw [Nat.even_iff] at hn ⊢; omega)]
      exact hpl q _ (by omega) (by rw [h]; ring)
    · refine (mem_prod (i := n) (mem_Icc.2 ⟨by omega, by omega⟩) ?_).mul_left _
      rw [twistedFactor, if_neg hn]
      exact hpl q _ (by omega) h
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1] at h
    exact (mem_prod (g := fun i ↦ q.card ^ (2 * i) - 1) (i := n) (mem_Icc.2 ⟨by omega, le_rfl⟩)
      (hm q _ h)).mul_left _
  | D n q =>
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1] at h
    exact (mem_prod (g := fun i ↦ q.card ^ (2 * i) - 1) (i := n - 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
      (hm q _ (by rw [h]; congr 1; omega))).mul_left _
  | twistedD n q =>
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1] at h
    exact ((hpl q n (by omega) h).mul_left _).mul_right _
  | E6 q =>
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, J1] at h
    exact ((hm q _ h).mul_left _).mul_left _
  | E7 q =>
    simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, J1] at h
    exact ((hm q _ h).mul_left _).mul_left _
  | E8 q =>
    simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, J1] at h
    exact ((hm q _ h).mul_left _).mul_left _
  | F4 q =>
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, J1] at h
    exact ((hm q _ h).mul_left _).mul_left _
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1] at h
    exact ((hm q _ h).mul_left _).mul_left _
  | twistedE6 q =>
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1] at h
    exact (((hpl q 9 (by norm_num) h).mul_left _).mul_right _).mul_left _
  | trialityD4 q =>
    simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1] at h
    have h1 := hpl q 6 (by norm_num) h
    have h2 : (q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 2 + 1) =
        (q.card ^ 6 + 1) * (q.card ^ 4 + q.card ^ 2 + 1) := by ring
    have h3 := hr.dvd_mul.1 (h2 ▸ h1.mul_right _)
    refine ((h3.resolve_right fun h4 ↦ ?_).mul_right _ |>.mul_right _).mul_left _
    have h5 := ep (p := q.p) (h := q.exponent) (i := 2) (pp_card q ▸ h4)
    rw [h] at h5
    have h6 := Nat.dvd_of_mul_dvd_mul_left q.exponent_pos h5
    omega
  | reeG2 m =>
    simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2, J1] at h
    exact ((dp hr h (by positivity)).mul_right _).mul_left _
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

/-- A prime dividing `d` divides `12` or `Q² - 1`. -/
theorem diag_prime (d : LieTypeIndex) {r : ℕ} (h : r ∣ diagNumber d) :
    r ∣ 4 ∨ r ∣ 3 ∨ r ∣ (d.characteristic ^ d.fieldExponent) ^ 2 - 1 := by
  have g : ∀ a b : ℕ, Nat.gcd a b ∣ a := Nat.gcd_dvd_left
  have hs : ∀ q : PrimePower, q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := fun q ↦ by
    simpa using Nat.sq_sub_sq q.card 1
  cases d with
  | A n q =>
    right; right
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A]
    rw [← pp_card q, hs]; exact (h.trans (Nat.gcd_dvd_right _ _)).mul_left _
  | twistedA n q =>
    right; right
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA]
    rw [← pp_card q, hs]; exact (h.trans (Nat.gcd_dvd_right _ _)).mul_right _
  | B n q | C n q | E7 q => exact .inl ((h.trans (g _ _)).trans (by norm_num))
  | D n q | twistedD n q => exact .inl (h.trans (g _ _))
  | E6 q | twistedE6 q => exact .inr (.inl (h.trans (g _ _)))
  | _ => exact .inl (h.trans (one_dvd _))

/-- (5.1): existence of a prime of a given order `m`. -/
theorem ex_prime (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {m : ℕ}
    (h3 : 3 ≤ m) (hmd : ¬ m ∣ d.fieldExponent * 2 ∨ diagNumber d ∣ 4)
    (hdiv : ∀ r : ℕ, r.Prime → orderOf (d.characteristic : ZMod r) = m → r ∣ inndiagOrder d) :
    ∃ r, r.Prime ∧ r ≠ d.characteristic ∧ r ∣ lieOrder d ∧ orderOf (d.characteristic : ZMod r) = m := by
  have hp := d.characteristic_prime
  obtain ⟨r, hr, ho⟩ := exists_primitive_prime (a := d.characteristic) (m := m)
    (by have := hp.two_le; omega) h3
  have h5 := five_le hr (x := (d.characteristic : ZMod r)) (by omega)
  refine ⟨r, hr, ?_, ?_, ho⟩
  · rintro rfl
    rw [ZMod.natCast_self, orderOf_zero] at ho; omega
  · have h1 := hdiv r hr ho
    rw [← order_mul_diag d hd] at h1
    refine (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
    have h4 : ¬ r ∣ 4 := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (n := 2) h); omega
    rcases hmd with hmd | hmd
    · rcases diag_prime d h2 with h | h | h
      · exact h4 h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · exact hmd (ho ▸ em hp.pos h)
    · exact h4 (h2.trans hmd)

theorem three_pow_gt (b : ℕ) : 2 * b < 3 ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih => rw [pow_succ]; omega

/-- The `p`-part of `|G/K : T|` is 1. -/
theorem eq_of_b (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {b c : ℕ}
    (hb : d.characteristic ^ b ∣ lieOut d) (hc4 : 2 ≤ c ∧ c ≤ 4)
    (h : 2 * (d.fieldExponent * lieN d) + 2 * b = c * (d.fieldExponent * J1 d)) :
    2 * lieN d = c * J1 d := by
  have hp := d.characteristic_prime
  have hp3 : 3 ≤ d.characteristic := by have := hp.two_le; omega
  have h0 := d.fieldExponent_pos
  obtain ⟨-, -, -, -, hdg⟩ := form d hd
  have hcd : Nat.Coprime (d.characteristic ^ b) (diagNumber d) :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hdg)
  have hc2 : Nat.Coprime (d.characteristic ^ b) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hc)
  -- it is enough that `p^b ∣ 2^x h`
  have key : (∃ x, lieOut d ∣ diagNumber d * (2 ^ x * d.fieldExponent)) → 2 * lieN d = c * J1 d := by
    rintro ⟨x, hx⟩
    have h1 := (hc2.pow_right x).dvd_of_dvd_mul_left (hcd.dvd_of_dvd_mul_left (hb.trans hx))
    have h2 := Nat.le_of_dvd h0 h1
    have h3 := (three_pow_gt b).trans_le ((Nat.pow_le_pow_left hp3 b).trans h2)
    set a := d.fieldExponent
    have h4 : a * (2 * lieN d) ≤ a * (c * J1 d) := by nlinarith
    have h5 : a * (c * J1 d) < a * (2 * lieN d + 1) := by nlinarith
    have h6 := Nat.le_of_mul_le_mul_left h4 h0
    have h7 := Nat.lt_of_mul_lt_mul_left h5
    omega
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    refine key ⟨1, ?_⟩
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_A]
    split_ifs
    · exact ⟨2, by ring⟩
    · exact dvd_of_eq (by ring)
  | B n q =>
    refine key ⟨1, ?_⟩
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_B]
    split_ifs
    · exact dvd_of_eq (by ring)
    · exact ⟨2, by ring⟩
  | D n q =>
    by_cases hn : n = 4
    · subst hn
      simp only [lieN, J1, LieTypeIndex.fieldExponent_D] at h h0 ⊢
      obtain ⟨c1, c2⟩ := hc4
      interval_cases c <;> omega
    · refine key ⟨1, ?_⟩
      simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_D, if_neg hn]
      exact dvd_of_eq (by ring)
  | trialityD4 q =>
    simp only [lieN, J1, LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.characteristic_trialityD4,
      lieOut, diagNumber, fieldNumber, graphNumber, one_mul, mul_one] at h h0 hb hp3 ⊢
    obtain ⟨c1, c2⟩ := hc4
    have h2 := (Nat.pow_le_pow_left hp3 b).trans (Nat.le_of_dvd (by omega) hb)
    have h3 := three_pow_gt b
    interval_cases c <;> omega
  | twistedA n q | twistedD n q | twistedE6 q | E6 q =>
    refine key ⟨1, ?_⟩
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E6]
    exact dvd_of_eq (by ring)
  | C n q | E7 q | E8 q | reeG2 m =>
    refine key ⟨0, ?_⟩
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_C,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_reeG2]
    exact dvd_of_eq (by ring)
  | F4 q =>
    refine key ⟨0, ?_⟩
    simp only [LieTypeIndex.characteristic_F4] at hc
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_F4, if_neg hc]
    exact dvd_of_eq (by ring)
  | G2 q =>
    refine key ⟨1, ?_⟩
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_G2]
    split_ifs
    · exact dvd_of_eq (by ring)
    · exact ⟨2, by ring⟩
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

theorem ratio {x y z m f : ℕ} (h : x * m = y * f) (hf : 0 < f) (h1 : m ∣ z * f) :
    ∃ k, y * k = x * z := by
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, Nat.eq_of_mul_eq_mul_right hf ?_⟩
  calc y * k * f = y * f * k := by ring
    _ = x * (m * k) := by rw [← h]; ring
    _ = x * z * f := by rw [← hk]; ring

theorem odd_exponent {q : PrimePower} (h : q.card % 4 = 3) : q.exponent % 2 = 1 := by
  by_contra h1
  obtain ⟨t, ht⟩ : ∃ t, q.exponent = 2 * t := ⟨q.exponent / 2, by omega⟩
  rw [q.card_def, ht, pow_mul, Nat.pow_mod] at h
  have : q.p % 4 = 0 ∨ q.p % 4 = 1 ∨ q.p % 4 = 2 ∨ q.p % 4 = 3 := by omega
  have h2 : q.p ^ 2 % 4 = 0 ∨ q.p ^ 2 % 4 = 1 := by
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  rcases h2 with h2 | h2 <;> rw [h2] at h
  · rcases Nat.eq_zero_or_pos t with rfl | h3
    · norm_num at h
    · rw [zero_pow h3.ne'] at h; norm_num at h
  · rw [one_pow] at h; norm_num at h

theorem b_5 : B_5 := by
  intro d d' hd hd' hch k hk hdiv hcon hu0
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, -⟩ := data4 hq h
  obtain ⟨-, -, b2, b3, b4, b5, -⟩ := ordBase_abs h
  obtain ⟨-, -, -, -, -, -, -, hcu, -⟩ := b_0 d hd
  have hS0 := (order_pos d (h.standard le_rfl)).ne'
  have f0 := q.exponent_pos
  set f := q.exponent with hf
  have hc2 : d'.characteristic ≠ 2 := by rw [hch, b2]; exact hq
  have hp : d'.characteristic = q.p := hch.trans b2
  have a0 := d'.fieldExponent_pos
  -- the primitive prime `u₀`
  have key0 : ∃ t, (∃ u, u.Prime ∧ u ≠ q.p ∧ u ∣ lieOrder d' ∧ orderOf (q.p : ZMod u) = t) ∧ 3 ≤ t ∧
      ((d = .A 3 q ∧ (t = 4 * f ∨ t = 3 * f ∧ f % 2 = 1)) ∨
        (d = .twistedA 3 q ∧ (t = 6 * f ∨ t = 4 * f ∧ f % 2 = 1))) := by
    obtain ⟨⟨s, hs, hos⟩, ⟨t, ht, hot⟩, h4⟩ := psl_primes d hd.inPSL
    rw [b2, b3] at hos hot
    rw [b4] at hos
    rw [b5] at hot
    by_cases hQ : ordBase d % 4 = 1
    · refine ⟨_, ⟨s, hs.1, b2 ▸ (h4 s (.inl hs)).2.2.1, hu0 s hs.1 ?_, hos⟩, ?_, ?_⟩
      · rw [cU, if_pos hQ]; exact (hcu s hs.1).1.2 hs
      · have := eIdx_ge hd.inPSL (j := 3 + 1) (by norm_num); nlinarith
      · rcases h with h | h
        · exact .inl ⟨h, .inl (by rw [h]; rfl)⟩
        · refine .inr ⟨h, .inr ⟨by rw [h]; rfl, odd_exponent ?_⟩⟩
          rw [h] at hQ; simp only [ordBase] at hQ; omega
    · refine ⟨_, ⟨t, ht.1, b2 ▸ (h4 t (.inr ht)).2.2.1, hu0 t ht.1 ?_, hot⟩, ?_, ?_⟩
      · rw [cU, if_neg hQ]; exact (hcu t ht.1).2.2 ht
      · have := eIdx_ge hd.inPSL (j := 3) le_rfl; nlinarith
      · rcases h with h | h
        · refine .inl ⟨h, .inr ⟨by rw [h]; rfl, odd_exponent ?_⟩⟩
          rw [h] at hQ; simp only [ordBase, LieTypeIndex.fieldOrder_A] at hQ; omega
        · exact .inr ⟨h, .inl (by rw [h]; rfl)⟩
  obtain ⟨t, ⟨u, hu, hup, huT, hut⟩, ht3, hcase⟩ := key0
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  -- `t ≤ h J`
  have htJ : t ≤ d'.fieldExponent * J1 d' := by
    obtain ⟨i, h1, h2, h3⟩ := tab_le d' hd' hc2 hu (hp ▸ hup)
      (by rw [← order_mul_diag d' hd']; exact huT.mul_right _)
    rw [hp, hut] at h3
    exact (Nat.le_of_dvd (Nat.mul_pos a0 h1) h3).trans (Nat.mul_le_mul_left _ h2)
  -- the orders that occur
  have al : ∀ m, 3 ≤ m → (¬ m ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 4) →
      (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = m → r ∣ inndiagOrder d') →
      (d = .A 3 q → m ∣ 4 * f ∨ m ∣ 3 * f) ∧
        (d = .twistedA 3 q → (m ∣ 4 * f ∨ m ∣ 6 * f) ∧ m ≠ 3 * f) := by
    intro m hm3 hmd hm
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2 hm3 hmd (by rw [hp]; exact hm)
    rw [hp] at hrp hro
    obtain ⟨c1, c2⟩ := b_05 q hq r hr hrp
    constructor
    · intro hd; rw [← hro]; exact c1 (hd ▸ hrT.trans hTS)
    · intro hd; rw [← hro]
      obtain ⟨c3, c4⟩ := c2 (hd ▸ hrT.trans hTS)
      exact ⟨c3.imp id (·.1), c4⟩
  have hJ1 : ¬ d'.fieldExponent * J1 d' ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 4 := by
    by_cases hA1 : ∃ q', d' = .A 1 q'
    · obtain ⟨q', rfl⟩ := hA1
      exact .inr ((Nat.gcd_dvd_left _ _).trans (by norm_num))
    · left
      intro h1
      have h2 := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h1)
      rw [LieTypeIndex.inStandardRange_iff] at hd'
      cases d' <;> simp only [J1] at h2 <;> (try split_ifs at h2) <;> (try simp at hc2) <;>
        first | omega | (exact hA1 ⟨_, by congr 1; omega⟩)
  have htop := al _ (ht3.trans htJ) hJ1 (fun r hr hro ↦ tab_top d' hd' hc2 hr (by rw [hp]; exact hro))
  have hle : ∀ {m z : ℕ}, 0 < z → m ∣ z * f → m ≤ z * f := fun hz h ↦
    Nat.le_of_dvd (Nat.mul_pos hz f0) h
  -- `hJ = 3f, 4f, 6f`
  have hc : (d'.fieldExponent * J1 d' = 3 * f ∧ d = .A 3 q ∧ f % 2 = 1) ∨
      (d'.fieldExponent * J1 d' = 4 * f ∧ (d = .A 3 q ∨ d = .twistedA 3 q ∧ f % 2 = 1)) ∨
      (d'.fieldExponent * J1 d' = 6 * f ∧ d = .twistedA 3 q) := by
    set m := d'.fieldExponent * J1 d' with hm
    rcases hcase with ⟨hdA, ht⟩ | ⟨hdA, ht⟩
    · rcases htop.1 hdA with h1 | h1
      · have h2 := hle (by norm_num) h1
        rcases ht with ht | ⟨ht, hfo⟩
        · exact .inr (.inl ⟨by omega, .inl hdA⟩)
        · obtain ⟨j, hj⟩ := h1
          have h3 : j = 1 := by
            have : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; omega
            by_contra h4
            have : m * 2 ≤ m * j := Nat.mul_le_mul_left _ (by omega)
            omega
          rw [h3, mul_one] at hj
          exact .inr (.inl ⟨hj.symm, .inl hdA⟩)
      · have h2 := hle (by norm_num) h1
        rcases ht with ht | ⟨ht, hfo⟩
        · omega
        · exact .inl ⟨by omega, hdA, hfo⟩
    · rcases (htop.2 hdA).1 with h1 | h1
      · have h2 := hle (by norm_num) h1
        rcases ht with ht | ⟨ht, hfo⟩
        · omega
        · exact .inr (.inl ⟨by omega, .inr ⟨hdA, hfo⟩⟩)
      · obtain ⟨j, hj⟩ := h1
        have h3 : j = 1 := by
          have : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; omega
          by_contra h4
          have : m * 2 ≤ m * j := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [h3, mul_one] at hj
        exact .inr (.inr ⟨hj.symm, hdA⟩)
  -- `hN + b = 6f`
  have hpr := q.prime_p
  have hT0 := (order_pos d' hd').ne'
  have hk0 : k ≠ 0 := by rintro rfl; exact (lieOut_pos d').ne' (zero_dvd_iff.1 hk)
  have hb : d'.fieldExponent * lieN d' + k.factorization q.p = 6 * f := by
    have v1 : (lieOrder d').factorization q.p = d'.fieldExponent * lieN d' := by
      have := rPart_char d' hd'
      rw [hp] at this; exact Nat.pow_right_injective hpr.two_le this
    have v2 : (lieOrder d).factorization q.p = 6 * f := by
      have ht : d ≠ .tits := by rcases h with h | h <;> rw [h] <;> simp
      have := rPart_char d (h.standard le_rfl)
      rw [b2, b3, ← topM_eq d ht] at this
      have e := Nat.pow_right_injective hpr.two_le this
      rw [e]; rcases h with h | h <;> rw [h] <;> simp only [topM] <;> ring
    refine le_antisymm ?_ ?_
    · rw [← v1, ← v2, ← add_apply, ← Nat.factorization_mul hT0 hk0]
      exact (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hT0 hk0) hS0).2 hdiv _
    · rw [← v1, ← add_apply, ← Nat.factorization_mul hT0 hk0]
      refine (hpr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hT0 hk0)).1 ?_
      rw [mul_comm, pow_mul, ← q.card_def, ← b1]; exact hcon
  have hbo : d'.characteristic ^ k.factorization q.p ∣ lieOut d' := by
    rw [hp]; exact (Nat.ordProj_dvd k q.p).trans hk
  have eqn : ∀ c, 2 ≤ c ∧ c ≤ 4 → c * (d'.fieldExponent * J1 d') = 12 * f →
      2 * lieN d' = c * J1 d' := fun c hc4 h1 ↦
    eq_of_b d' hd' hc2 hbo hc4 (by rw [h1]; omega)
  have same : ∀ q' : PrimePower, q'.p = q.p → q'.exponent = f → q' = q := fun q' h1 h2 ↦
    PrimePower.ext h1 h2
  -- factors, for `ex_prime`
  have hmi : ∀ (q' : PrimePower) (i m r : ℕ), q'.p = q.p → m ∣ q'.exponent * i →
      orderOf (q.p : ZMod r) = m → r ∣ q'.card ^ i - 1 := fun q' i m r h1 h2 h3 ↦ by
    rw [pp_card q']; exact dm q'.prime_p.pos (by rw [h1, h3]; exact h2)
  have hpi : ∀ (q' : PrimePower) (i r : ℕ), q'.p = q.p → r.Prime → 1 ≤ i →
      orderOf (q.p : ZMod r) = q'.exponent * (2 * i) → r ∣ q'.card ^ i + 1 := fun q' i r h1 h2 h3 h4 ↦ by
    rw [pp_card q']; exact dp h2 (by rw [h1, h4]) (Nat.mul_pos q'.exponent_pos h3)
  have nd : ∀ {a j : ℕ}, 0 < a → 3 ≤ j → ¬ a * j ∣ a * 2 := fun ha hj h1 ↦ by
    have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left ha h1); omega
  have j3 : ∀ {a j : ℕ}, 0 < a → 3 ≤ j → 3 ≤ a * j := fun ha hj ↦ by nlinarith
  have odd3 : ¬ Even 3 := by decide
  have odd5 : ¬ Even 5 := by decide
  have odd7 : ¬ Even 7 := by decide
  rw [LieTypeIndex.inStandardRange_iff] at hd'
  rcases hc with ⟨e, hdA, hfo⟩ | ⟨e, hdA⟩ | ⟨e, hdA⟩
  · -- `hJ = 3f`, `c = 4`
    exfalso
    have eq4 := eqn 4 ⟨by norm_num, le_rfl⟩ (by rw [e]; ring)
    -- a second exponent `m` with `x m = y f`
    have fin : ∀ m x y, x * m = y * f → 3 ≤ m → (¬ m ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 4) →
        (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = m → r ∣ inndiagOrder d') →
        (∃ k, y * k = x * 4) ∨ ∃ k, y * k = x * 3 := by
      intro m x y h1 h2 h3 h4
      exact ((al m h2 h3 h4).1 hdA).imp (ratio h1 f0) (ratio h1 f0)
    cases d' with
    | A n q' =>
      simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
      have hn : n = 4 := by
        have := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
        rw [this] at eq4; exact Nat.eq_of_mul_eq_mul_right (by omega) eq4
      subst hn
      rcases fin (q'.exponent * 4) 5 12 (by omega) (j3 a0 (by norm_num)) (.inl (nd a0 (by norm_num)))
        (fun r hr hro ↦ (mem_prod (i := 4) (mem_Icc.2 ⟨by norm_num, by norm_num⟩)
          (hmi q' 4 _ r hp dvd_rfl hro)).mul_left _) with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | twistedA n q' =>
      simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
        at *
      have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      rw [h1] at eq4
      split_ifs at eq4 e with hn
      · have hn8 : n = 8 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by rw [eq4]; ring)
        subst hn8
        rcases fin (q'.exponent * (2 * 7)) 3 7 (by omega) (j3 a0 (by norm_num))
          (.inl (nd a0 (by norm_num)))
          (fun r hr hro ↦ (mem_prod (i := 7) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
            rw [twistedFactor, if_neg odd7]; exact hpi q' 7 r hp hr (by norm_num) hro)).mul_left _)
          with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
      · have hn7 : n + 1 = 8 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [eq4]; ring)
        obtain rfl : n = 7 := by omega
        rcases fin (q'.exponent * (2 * 5)) 7 15 (by omega) (j3 a0 (by norm_num))
          (.inl (nd a0 (by norm_num)))
          (fun r hr hro ↦ (mem_prod (i := 5) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
            rw [twistedFactor, if_neg odd5]; exact hpi q' 5 r hp hr (by norm_num) hro)).mul_left _)
          with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | B n q' | C n q' =>
      simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
        LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
      have hn : n = 4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith [sq n])
      subst hn
      rcases fin (q'.exponent * (2 * 3)) 4 9 (by omega) (j3 a0 (by norm_num))
        (.inl (nd a0 (by norm_num)))
        (fun r hr hro ↦ (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 3)
          (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (hmi q' (2 * 3) _ r hp dvd_rfl hro)).mul_left _)
        with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | D n q' =>
      simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1, lieN] at *
      have hn : n = 4 := by
        obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, show 2 * (x + 1) - 2 = 2 * x by omega] at eq4
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * x) (by linarith)
      subst hn
      omega
    | twistedD n q' =>
      simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
        at *
      have hn : n - 1 = 4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) (by linarith)
      obtain rfl : n = 5 := by omega
      rcases fin (q'.exponent * (2 * 4)) 5 12 (by omega) (j3 a0 (by norm_num))
        (.inl (nd a0 (by norm_num)))
        (fun r hr hro ↦ (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 4)
          (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (hmi q' (2 * 4) _ r hp dvd_rfl hro)).mul_left _)
        with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | twistedE6 q' =>
      simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1, lieN]
        at *
      rcases fin (q'.exponent * (2 * 5)) 9 15 (by omega) (j3 a0 (by norm_num))
        (.inl (nd a0 (by norm_num)))
        (fun r hr hro ↦ ((((((hpi q' 5 r hp hr (by norm_num) hro).mul_left _).mul_right _).mul_right
          _).mul_right _).mul_right _).mul_left _)
        with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | F4 q' => simp only [LieTypeIndex.fieldExponent_F4, J1] at *; omega
    | E6 q' | E7 q' | E8 q' | G2 q' | trialityD4 q' | reeG2 m => simp only [J1, lieN] at eq4; omega
    | suzuki m => simp at hc2
    | reeF4 m => simp at hc2
    | tits => simp at hc2
  · -- `hJ = 4f`, `c = 3`
    have eq3 := eqn 3 ⟨by norm_num, by norm_num⟩ (by rw [e]; ring)
    have fin : ∀ m x y, x * m = y * f → 3 ≤ m → (¬ m ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 4) →
        (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = m → r ∣ inndiagOrder d') →
        (∃ k, y * k = x * 4) ∨ (∃ k, y * k = x * 3) ∨ ∃ k, y * k = x * 6 := by
      intro m x y h1 h2 h3 h4
      rcases hdA with hdA | ⟨hdA, -⟩
      · rcases (al m h2 h3 h4).1 hdA with h | h
        · exact .inl (ratio h1 f0 h)
        · exact .inr (.inl (ratio h1 f0 h))
      · rcases ((al m h2 h3 h4).2 hdA).1 with h | h
        · exact .inl (ratio h1 f0 h)
        · exact .inr (.inr (ratio h1 f0 h))
    cases d' with
    | A n q' =>
      simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
      have hn : n = 3 := by
        have := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
        rw [this] at eq3; exact Nat.eq_of_mul_eq_mul_right (by omega) eq3
      subst hn
      have hq' := same q' hp (by omega)
      rcases hdA with hdA | ⟨hdA, -⟩
      · left; rw [hdA, hq']
      · exfalso
        refine ((al (q'.exponent * 3) (j3 a0 le_rfl) (.inl (nd a0 le_rfl)) (fun r hr hro ↦
          (mem_prod (i := 3) (mem_Icc.2 ⟨by norm_num, by norm_num⟩)
            (hmi q' 3 _ r hp dvd_rfl hro)).mul_left _)).2 hdA).2 (by omega)
    | twistedA n q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
        at *
      have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      rw [h1] at eq3
      split_ifs at eq3 e with hn
      · have hn8 : n = 6 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by rw [eq3]; ring)
        subst hn8
        rcases fin (q'.exponent * (2 * 5)) 7 20 (by omega) (j3 a0 (by norm_num))
          (.inl (nd a0 (by norm_num)))
          (fun r hr hro ↦ (mem_prod (i := 5) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
            rw [twistedFactor, if_neg odd5]; exact hpi q' 5 r hp hr (by norm_num) hro)).mul_left _)
          with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
      · have hn7 : n + 1 = 6 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [eq3]; ring)
        obtain rfl : n = 5 := by omega
        rcases fin (q'.exponent * (2 * 3)) 5 12 (by omega) (j3 a0 (by norm_num))
          (.inl (nd a0 (by norm_num)))
          (fun r hr hro ↦ (mem_prod (i := 3) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
            rw [twistedFactor, if_neg odd3]; exact hpi q' 3 r hp hr (by norm_num) hro)).mul_left _)
          with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | B n q' | C n q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
        LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
      have hn : n = 3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith [sq n])
      subst hn
      rcases fin (q'.exponent * (2 * 2)) 3 8 (by omega) (j3 a0 (by norm_num))
        (.inl (nd a0 (by norm_num)))
        (fun r hr hro ↦ (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 2)
          (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (hmi q' (2 * 2) _ r hp dvd_rfl hro)).mul_left _)
        with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
    | D n q' =>
      exfalso
      simp only [J1, lieN] at eq3
      obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (x + 1) - 2 = 2 * x by omega] at eq3
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * x) (show (x + 1) * (2 * x) = 3 * (2 * x) by linarith)
      omega
    | twistedD n q' =>
      simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
        at *
      have hn : n - 1 = 3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) (by linarith)
      obtain rfl : n = 4 := by omega
      rcases hdA with hdA | ⟨hdA, hfo⟩
      · right
        refine ⟨q, q', hdA, rfl, ?_⟩
        rw [q.card_def, q'.card_def, ← pow_mul, hp]; congr 1; omega
      · omega
    | F4 q' | E6 q' | E7 q' | E8 q' | G2 q' | trialityD4 q' | twistedE6 q' | reeG2 m =>
      simp only [J1, lieN] at eq3; omega
    | suzuki m => simp at hc2
    | reeF4 m => simp at hc2
    | tits => simp at hc2
  · -- `hJ = 6f`, `c = 2`
    have eq2 := eqn 2 ⟨le_rfl, by norm_num⟩ (by rw [e]; ring)
    have no3 : (¬ 3 * f ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 4) →
        (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = 3 * f → r ∣ inndiagOrder d') → False :=
      fun h1 h2 ↦ ((al (3 * f) (by omega) h1 h2).2 hdA).2 rfl
    cases d' with
    | A n q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
      have hn : n = 2 := by
        have := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
        rw [this] at eq2; exact Nat.eq_of_mul_eq_mul_right (by omega) eq2
      subst hn
      refine no3 (.inl fun h1 ↦ ?_) fun r hr hro ↦
        (mem_prod (i := 3) (mem_Icc.2 ⟨by norm_num, by norm_num⟩)
          (hmi q' 3 _ r hp ⟨2, by omega⟩ hro)).mul_left _
      rw [show q'.exponent * 2 = 4 * f by omega] at h1
      have := Nat.dvd_of_mul_dvd_mul_right f0 h1; omega
    | twistedA n q' =>
      simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
        at *
      have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      rw [h1] at eq2
      split_ifs at eq2 e with hn
      · exfalso
        have hn8 : n = 4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by rw [eq2]; ring)
        subst hn8
        have h2 := ((al (q'.exponent * (2 * 3)) (j3 a0 (by norm_num)) (.inl (nd a0 (by norm_num)))
          (fun r hr hro ↦ (mem_prod (i := 3) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
            rw [twistedFactor, if_neg odd3]
            exact hpi q' 3 r hp hr (by norm_num) hro)).mul_left _)).2 hdA).1
        have h3 : 5 * (q'.exponent * (2 * 3)) = 18 * f := by omega
        rcases h2 with h2 | h2 <;> obtain ⟨k, hk⟩ := ratio h3 f0 h2 <;> omega
      · have hn7 : n + 1 = 4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [eq2]; ring)
        obtain rfl : n = 3 := by omega
        left; rw [hdA, same q' hp (by omega)]
    | B n q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, J1, lieN] at *
      have hn : n = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith [sq n])
      subst hn
      exact no3 (.inr ((Nat.gcd_dvd_left _ _).trans (by norm_num))) fun r hr hro ↦
        (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 1)
          (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (hmi q' (2 * 1) _ r hp ⟨1, by omega⟩ hro)).mul_left _
    | C n q' =>
      exfalso
      simp only [J1, lieN] at eq2
      have hn : n = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith [sq n])
      omega
    | D n q' =>
      exfalso
      simp only [J1, lieN] at eq2
      obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (x + 1) - 2 = 2 * x by omega] at eq2
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * x) (show (x + 1) * (2 * x) = 2 * (2 * x) by linarith)
      omega
    | twistedD n q' =>
      exfalso
      simp only [J1, lieN] at eq2
      have hn : n - 1 = 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) (by linarith)
      omega
    | G2 q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1, lieN] at *
      exact no3 (.inr (one_dvd _)) fun r hr hro ↦
        ((hmi q' 6 _ r hp ⟨2, by omega⟩ hro).mul_left _).mul_left _
    | trialityD4 q' =>
      exfalso
      simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1,
        lieN] at *
      exact no3 (.inr (one_dvd _)) fun r hr hro ↦
        (((hmi q' 6 _ r hp ⟨1, by omega⟩ hro).mul_left _).mul_right _).mul_left _
    | F4 q' | E6 q' | E7 q' | E8 q' | twistedE6 q' | reeG2 m => simp only [J1, lieN] at eq2; omega
    | suzuki m => simp at hc2
    | reeF4 m => simp at hc2
    | tits => simp at hc2

end Kourovka.Blueprint.TD
