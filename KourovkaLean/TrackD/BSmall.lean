import KourovkaLean.TrackD.BZero
import KourovkaLean.TrackD.Val

/-!
# TEXT B, section 4, numbers: `B_4_alt`, `B_4_spor`, and the kernel check for the five small groups
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

set_option maxRecDepth 100000

theorem pow_dvd_factorial {p k m : ℕ} (hp : p.Prime) (h : p ^ k ∣ m.factorial) :
    (p - 1) * k ≤ m - 1 :=
  (Nat.mul_le_mul_left _ ((hp.pow_dvd_iff_le_factorization m.factorial_ne_zero).1 h)).trans
    (legendre hp m)

theorem fact_four_gt : ∀ m : ℕ, 13 ≤ m → 3 ^ (5 * (m - 1)) < m.factorial ^ 4 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [Nat.factorial_succ, mul_pow, Nat.add_sub_cancel,
      show 5 * m = 5 * (m - 1) + 5 by omega, pow_add, mul_comm]
    exact Nat.mul_lt_mul_of_le_of_lt (by
      calc 3 ^ 5 ≤ 14 ^ 4 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 4) ih (by positivity)

theorem b_4_alt : B_4_alt := by
  intro d hd m hm h1 h2
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, -⟩ := data4 hq h
  obtain ⟨hlt, -⟩ := b_0 d hd
  rw [b1] at h1 hlt
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  have f0 := q.exponent_pos
  have h3 : (q.p - 1) * (q.exponent * 6) ≤ m - 1 :=
    pow_dvd_factorial q.prime_p (by rw [pow_mul, ← q.card_def]; exact h1)
  have hm13 : 13 ≤ m := by
    have : 2 * (1 * 6) ≤ (q.p - 1) * (q.exponent * 6) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul f0 le_rfl)
    omega
  have h4 : m.factorial < q.card ^ 15 := by
    have h5 := Nat.le_of_dvd (order_pos d (h.standard le_rfl)) h2
    have h6 := Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (by omega : 2 ≤ m))
    omega
  have h5 : (q.card ^ 15) ^ 4 ≤ 3 ^ (5 * (m - 1)) := by
    calc (q.card ^ 15) ^ 4 = (q.p ^ 2) ^ (5 * (q.exponent * 6)) := by
          rw [q.card_def, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (3 ^ (q.p - 1)) ^ (5 * (q.exponent * 6)) := Nat.pow_le_pow_left (sq_le_three_pow hp3) _
      _ = 3 ^ (5 * ((q.p - 1) * (q.exponent * 6))) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 := fact_four_gt m hm13
  have h7 := Nat.pow_lt_pow_left h4 (by norm_num : 4 ≠ 0)
  omega

/-! ### Sporadic groups -/

/-- The primes of the orders of the sporadic groups, with exponents. -/
def sporL : List (ℕ × ℕ) := [(2, 46), (3, 20), (5, 9), (7, 6), (11, 3), (13, 3), (17, 1), (19, 1),
  (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (59, 1), (67, 1), (71, 1)]

/-- A common multiple of the orders of the sporadic groups and of the Tits group. -/
def sporM : ℕ := (sporL.map fun x ↦ x.1 ^ x.2).prod

theorem spor_dvd (s : SporadicName) : sporadicOrder s ∣ sporM := by cases s <;> decide +kernel

theorem spor_prime {p : ℕ} (hp : p.Prime) (h : p ∣ sporM) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 71] := by
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  have h1 := hp.dvd_of_dvd_pow hpa
  have h2 : x.1.Prime := by
    simp only [sporL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> norm_num
  rw [(Nat.prime_dvd_prime_iff_eq hp h2).1 h1]
  exact (by decide : ∀ x ∈ sporL, x.1 ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59,
    67, 71]) x hx

theorem spor_check6 (s : SporadicName) : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 4, 1 ≤ f → p ≠ 2 → (p ^ f) ^ 6 ∣ sporadicOrder s →
      (p ^ f) ^ 15 ≤ 2 * sporadicOrder s := by
  cases s <;> decide +kernel

theorem b_4_spor : B_4_spor := by
  intro d hd s h1 h2
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, -⟩ := data4 hq h
  obtain ⟨hlt, -⟩ := b_0 d hd
  rw [b1] at h1 hlt
  have f0 := q.exponent_pos
  have h3 : q.p ∣ sporM := ((p_dvd_card q).trans (dvd_pow_self _ (by norm_num))).trans
    (h1.trans (spor_dvd s))
  have h4 := spor_prime q.prime_p h3
  have h5 : q.exponent < 4 := by
    by_contra h6
    have h7 : q.p ^ 24 ∣ sporM := by
      refine Dvd.dvd.trans ?_ (h1.trans (spor_dvd s))
      rw [q.card_def, ← pow_mul]; exact pow_dvd_pow _ (by omega)
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 24 ∣ sporM) _ h4 hq h7
  have h6 := spor_check6 s _ h4 _ h5 f0 hq (by rw [← q.card_def]; exact h1)
  rw [← q.card_def] at h6
  have h7 := Nat.le_of_dvd (order_pos d (h.standard le_rfl)) h2
  omega

/-! ### The five small groups `PSU_4(7)`, `PSU_4(3)`, `PSL_4(7)`, `PSU_4(5)`, `PSL_4(3)`, `r = 2` -/

/-- `(|S|, q^6 c_u)`. -/
def list5 : List (ℕ × ℕ) := [(1165572172800, 7 ^ 6 * 25), (3265920, 3 ^ 6 * 5),
  (2317591180800, 7 ^ 6 * 19), (14742000000, 5 ^ 6 * 7), (6065280, 3 ^ 6 * 13)]

def Bad5 (x : ℕ × ℕ) (t o : ℕ) : Prop := t ∣ x.1 ∧ x.2 ∣ t * o

instance (x : ℕ × ℕ) (t o : ℕ) : Decidable (Bad5 x t o) := by unfold Bad5; infer_instance

theorem s5A : ∀ x ∈ list5, ∀ n < 5, ∀ a < 11, 1 ≤ n → 1 ≤ a → a * (n * (n + 1) / 2) ≤ 10 →
    ¬ Bad5 x ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((2 ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (2 ^ a - 1)) (Nat.gcd (n + 1) (2 ^ a - 1) * a * (if n = 1 then 1 else 2)) ∧
    ¬ Bad5 x ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ a) i) /
        Nat.gcd (n + 1) (2 ^ a + 1)) (Nat.gcd (n + 1) (2 ^ a + 1) * (2 * a) * 1) := by
  decide +kernel

theorem s5B : ∀ x ∈ list5, ∀ n < 4, ∀ a < 11, 2 ≤ n → 1 ≤ a → a * n ^ 2 ≤ 10 → ∀ g ∈ [1, 2],
    ¬ Bad5 x ((2 ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((2 ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (2 ^ a - 1)) (Nat.gcd 2 (2 ^ a - 1) * a * g) := by
  decide +kernel

theorem s5G : ∀ x ∈ list5, ¬ Bad5 x ((2 ^ 1) ^ 6 * (((2 ^ 1) ^ 2 - 1) * ((2 ^ 1) ^ 6 - 1)) / 1)
      (1 * 1 * 1) ∧
    ∀ m < 3, 1 ≤ m → ¬ Bad5 x ((2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) *
      (2 ^ (2 * m + 1) - 1)) / 1) (1 * (2 * m + 1) * 1) := by
  decide +kernel

theorem small5 {d : LieTypeIndex} (hd : d.InStandardRange) (hc : d.characteristic = 2)
    (hL : d.fieldExponent * lieN d ≤ 10) {x : ℕ × ℕ} (hx : x ∈ list5) :
    ¬ Bad5 x (lieOrder d) (lieOut d) := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  have hcard : ∀ q : PrimePower, q.p = 2 → q.card = 2 ^ q.exponent := fun q h ↦ by rw [q.card_def, h]
  cases d with
  | A n q | twistedA n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.characteristic_twistedA] at hc
    simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA, lieN] at hL
    have h0 := q.exponent_pos
    have hn1 : 1 ≤ n := by omega
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    have h7 : q.exponent < 11 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 5 := by
      by_contra hn
      have := Nat.mul_le_mul (show 5 ≤ n by omega) (show 6 ≤ n + 1 by omega)
      nlinarith [show 15 ≤ n * (n + 1) / 2 by omega]
    have h := s5A x hx n h8 q.exponent h7 hn1 h0 hL
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc]
    first | exact h.1 | exact h.2
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.characteristic_C] at hc
    simp only [LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, lieN] at hL
    have h0 := q.exponent_pos
    have hn2 : 2 ≤ n := by omega
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have h7 : q.exponent < 11 := by nlinarith
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 4 ≤ n by omega) 2
      nlinarith
    have h := s5B x hx n h8 q.exponent h7 hn2 h0 hL
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc]
    refine h _ ?_
    (try split_ifs) <;> simp
  | D n q | twistedD n q =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedD, lieN] at hL
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul q.exponent_pos h2
    omega
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q | trialityD4 q =>
    exfalso
    have h0 := q.exponent_pos
    simp only [LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.fieldExponent_trialityD4, lieN] at hL
    omega
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2] at hc
    simp only [LieTypeIndex.fieldExponent_G2, lieN] at hL
    have h0 := q.exponent_pos
    have h6 : q.exponent = 1 := by omega
    have h := (s5G x hx).1
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc, h6,
      hc, show ¬ (2 = 3) by norm_num, if_false] using h
  | suzuki m =>
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hL
    have h := (s5G x hx).2 m (by omega) hd
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber] using h
  | reeG2 m => simp at hc
  | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeF4, lieN] at hL
    omega
  | tits =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_tits, lieN] at hL
    omega

end Kourovka.Blueprint.TD
