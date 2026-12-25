import KourovkaLean.TrackD.ANum
import KourovkaLean.TrackD.BSmall

/-!
# TEXT A, Step 3, numbers: alternating, sporadic, and cross characteristic

Everything is proved for `|T| m = |S|` with `m ∈ {2, 3, 4}` and every odd `q`; the source needs
`m = 2`, and `m = 3` for `p ≥ 5`. The cases `m = 4` and `m = 3 = p` replace the counts 3.2 and 3.3.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

set_option maxRecDepth 100000

theorem fact_four_gt' : ∀ k : ℕ, 9 ≤ k → 3 ^ (5 * (k + 1)) < (3 * k.factorial) ^ 4 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [Nat.factorial_succ, show 3 * ((k + 1) * k.factorial) = (k + 1) * (3 * k.factorial) by ring,
      mul_pow, show 5 * (k + 1 + 1) = 5 * (k + 1) + 5 by ring, pow_add, mul_comm]
    exact Nat.mul_lt_mul_of_le_of_lt (by
      calc 3 ^ 5 ≤ 10 ^ 4 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 4) ih (by positivity)

theorem aN_lt {q : ℕ} (ho : q % 2 = 1) (h3 : 3 ≤ q) : 2 * aN q < q ^ 10 := by
  have h1 := aC_two ho
  have h2 : 2 * aN q = q ^ 4 * ((q ^ 2 - 1) ^ 2 * (q ^ 2 + 1)) := by rw [aN_eq ho, ← h1]; ring
  rw [h2, show q ^ 10 = q ^ 4 * q ^ 6 by ring]
  refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, q ^ 2 = y + 1 := ⟨q ^ 2 - 1, by omega⟩
  rw [show q ^ 6 = (q ^ 2) ^ 3 by ring, hy, Nat.add_sub_cancel]
  nlinarith

/-- `q^4` divides `|T| · 3`. -/
theorem q4_dvd {q : PrimePower} (hq : q.p ≠ 2) {T m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (h : T * m = aN q.card) : q.p ^ (4 * q.exponent - 1) ∣ T ∧
      ((m = 3 → q.p ≠ 3) → q.p ^ (4 * q.exponent) ∣ T) := by
  have h1 : q.p ^ (4 * q.exponent) ∣ T * m := by
    rw [h, ← aN_char hq]; exact Nat.ordProj_dvd _ _
  have hp := q.prime_p
  have cop : (m = 3 → q.p ≠ 3) → Nat.Coprime (q.p ^ (4 * q.exponent)) m := by
    intro h3
    refine Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 fun h4 ↦ ?_)
    rcases hm with rfl | rfl | rfl
    · exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4)
    · exact h3 rfl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4)
    · exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show q.p ∣ 2 ^ 2 from h4)))
  refine ⟨?_, fun h3 ↦ (cop h3).dvd_of_dvd_mul_right h1⟩
  by_cases h3 : m = 3 → q.p ≠ 3
  · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans ((cop h3).dvd_of_dvd_mul_right h1)
  · push Not at h3
    obtain ⟨rfl, h4⟩ := h3
    have hf := q.exponent_pos
    rw [show 4 * q.exponent = 4 * q.exponent - 1 + 1 by omega, pow_succ, h4] at h1
    rw [h4]
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h1

/-- **4.1**, extended. -/
theorem noAlt {q : PrimePower} (hq : q.p ≠ 2) {m k : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4) (hk : 5 ≤ k) :
    k.factorial / 2 * m ≠ aN q.card := by
  intro h
  obtain ⟨ho, h3⟩ := pp_odd hq
  have hf := q.exponent_pos
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  have h6 := aN_lt ho h3
  have h7 := Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (by omega : 2 ≤ k))
  have hdiv := Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega : 2 ≤ k))
  -- `q^{40} ≤ 3^{5 (p-1) 4f}`
  have h9 : (q.card ^ 10) ^ 4 ≤ 3 ^ (5 * ((q.p - 1) * (4 * q.exponent))) := by
    calc (q.card ^ 10) ^ 4 = (q.p ^ 2) ^ (5 * (4 * q.exponent)) := by
          rw [q.card_def, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (3 ^ (q.p - 1)) ^ (5 * (4 * q.exponent)) := Nat.pow_le_pow_left (sq_le_three_pow hp3) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  by_cases h3' : m = 3 → q.p ≠ 3
  · -- `p ∤ m`
    have h11 : (q.p - 1) * (4 * q.exponent) ≤ k - 1 :=
      pow_dvd_factorial q.prime_p (((q4_dvd hq hm h).2 h3').trans hdiv)
    have h13 : 2 * (4 * 1) ≤ (q.p - 1) * (4 * q.exponent) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hf)
    have h8 : k.factorial < q.card ^ 10 := by
      have : k.factorial / 2 * 2 ≤ k.factorial / 2 * m := Nat.mul_le_mul_left _ (by omega)
      omega
    have h10 := Nat.pow_lt_pow_left h8 (by norm_num : 4 ≠ 0)
    have h12 := fact_four_gt' k (by omega)
    have h14 : 3 ^ 4 * 3 ^ (5 * ((q.p - 1) * (4 * q.exponent))) ≤ 3 ^ (5 * (k + 1)) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [mul_pow] at h12
    omega
  · push Not at h3'
    obtain ⟨rfl, h15⟩ := h3'
    have h11 : (q.p - 1) * (4 * q.exponent - 1) ≤ k - 1 :=
      pow_dvd_factorial q.prime_p ((q4_dvd hq hm h).1.trans hdiv)
    rw [h15] at h11 h9
    have h8 : 3 * k.factorial < q.card ^ 10 := by omega
    have h10 := Nat.pow_lt_pow_left h8 (by norm_num : 4 ≠ 0)
    rcases Nat.lt_or_ge k 9 with h12 | h12
    · have h14 : q.exponent = 1 := by omega
      have h16 : q.card = 3 := by rw [q.card_def, h14, h15]; norm_num
      rw [h16, show aN 3 = 25920 from rfl] at h
      interval_cases k <;> revert h <;> decide
    · have h13 := fact_four_gt' k h12
      have h14 : 3 ^ (5 * ((3 - 1) * (4 * q.exponent))) ≤ 3 ^ (5 * (k + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem spor_check4 (s : SporadicName) : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 7, ∀ m ∈ [2, 3, 4], sporadicOrder s * m ≠ aN (p ^ f) := by
  cases s <;> decide +kernel

theorem tits_check4 : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 7, ∀ m ∈ [2, 3, 4], lieOrder .tits * m ≠ aN (p ^ f) := by
  decide +kernel

/-- **4.2**, extended. -/
theorem noSpor {q : PrimePower} (hq : q.p ≠ 2) {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4) :
    (∀ s : SporadicName, sporadicOrder s * m ≠ aN q.card) ∧ lieOrder .tits * m ≠ aN q.card := by
  have f0 := q.exponent_pos
  have hm' : m ∈ [2, 3, 4] := by rcases hm with rfl | rfl | rfl <;> simp
  have key : ∀ N : ℕ, N ∣ sporM → N * m = aN q.card →
      q.p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 71] ∧ q.exponent < 7 := by
    intro N hN heq
    have h1 := (q4_dvd hq hm heq).1.trans hN
    have h4 := spor_prime q.prime_p ((dvd_pow_self _ (by omega)).trans h1)
    refine ⟨h4, ?_⟩
    by_contra h6
    have h7 : q.p ^ 24 ∣ sporM := (pow_dvd_pow _ (by omega)).trans h1
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 24 ∣ sporM) _ h4 hq h7
  constructor
  · intro s heq
    obtain ⟨h1, h2⟩ := key _ (spor_dvd s) heq
    exact spor_check4 s _ h1 _ h2 m hm' (by rw [heq, q.card_def])
  · intro heq
    obtain ⟨h1, h2⟩ := key _ (by decide +kernel) heq
    exact tits_check4 _ h1 _ h2 m hm' (by rw [heq, q.card_def])

/-! ### Cross characteristic -/

def No4 (o : ℕ) : Prop := o * 2 ≠ 25920 ∧ o * 3 ≠ 25920

instance (o : ℕ) : Decidable (No4 o) := by unfold No4; infer_instance

theorem s4A : ∀ n ∈ [1, 2, 3], ∀ a ∈ [1, 2, 3, 4, 5, 6], a * (n * (n + 1) / 2) ≤ 6 →
    No4 ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((2 ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (2 ^ a - 1)) ∧
    No4 ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ a) i) /
        Nat.gcd (n + 1) (2 ^ a + 1)) := by
  decide +kernel

theorem s4B : ∀ a ∈ [1, 2, 3, 4, 5, 6], a * 2 ^ 2 ≤ 6 →
    No4 ((2 ^ a) ^ 2 ^ 2 * (∏ i ∈ Icc 1 2, ((2 ^ a) ^ (2 * i) - 1)) / Nat.gcd 2 (2 ^ a - 1)) := by
  decide +kernel

theorem s4G : No4 ((2 ^ 1) ^ 6 * (((2 ^ 1) ^ 2 - 1) * ((2 ^ 1) ^ 6 - 1)) / 1) ∧
    No4 ((2 ^ (2 * 1 + 1)) ^ 2 * (((2 ^ (2 * 1 + 1)) ^ 2 + 1) *
      (2 ^ (2 * 1 + 1) - 1)) / 1) := by
  decide +kernel

theorem small4 {d : LieTypeIndex} (hd : d.InStandardRange) (hc : d.characteristic = 2)
    (hL : d.fieldExponent * lieN d ≤ 6) : No4 (lieOrder d) := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  have hcard : ∀ q : PrimePower, q.p = 2 → q.card = 2 ^ q.exponent := fun q h ↦ by rw [q.card_def, h]
  cases d with
  | A n q | twistedA n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.characteristic_twistedA] at hc
    simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA, lieN] at hL
    have h0 := q.exponent_pos
    have hn1 : 1 ≤ n := by omega
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    have h7 : q.exponent < 7 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.mul_le_mul (show 4 ≤ n by omega) (show 5 ≤ n + 1 by omega)
      nlinarith [show 10 ≤ n * (n + 1) / 2 by omega]
    have h := s4A n (by interval_cases n <;> simp) q.exponent (by
      generalize q.exponent = a at h0 h7; interval_cases a <;> simp) hL
    simp only [lieOrder, inndiagOrder, diagNumber, hcard q hc]
    first | exact h.1 | exact h.2
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.characteristic_C] at hc
    simp only [LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, lieN] at hL
    have h0 := q.exponent_pos
    have hn2 : 2 ≤ n := by omega
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have h7 : q.exponent < 7 := by nlinarith
    have h8 : n = 2 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 2
      nlinarith
    subst h8
    simp only [lieOrder, inndiagOrder, diagNumber, hcard q hc]
    exact s4B q.exponent (by generalize q.exponent = a at h0 h7; interval_cases a <;> simp) hL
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
    simpa only [lieOrder, inndiagOrder, diagNumber, hcard q hc, h6] using s4G.1
  | suzuki m =>
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hL
    obtain rfl : m = 1 := by have : 1 ≤ m := hd; omega
    simpa only [lieOrder, inndiagOrder, diagNumber] using s4G.2
  | reeG2 m => simp at hc
  | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeF4, lieN] at hL
    omega
  | tits =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_tits, lieN] at hL
    omega

theorem cross_odd {Q c t m : ℕ} (hQ : 3 ≤ Q) (hc : 2 * c = Q ^ 2 + 1) (hm : m ≤ 4)
    (h : t * m = Q ^ 4 * (Q ^ 2 - 1) ^ 2 * c) (ht : t < c ^ 3) : False := by
  have hq2 : 9 ≤ Q ^ 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, Q ^ 2 = y + 1 := ⟨Q ^ 2 - 1, by omega⟩
  have hc0 : 0 < c := by omega
  have h1 : Q ^ 4 * (Q ^ 2 - 1) ^ 2 * c < (2 * c) ^ 2 * c := by
    rw [← h]
    calc t * m ≤ t * 4 := Nat.mul_le_mul_left _ hm
      _ < c ^ 3 * 4 := by omega
      _ = _ := by ring
  have h2 := Nat.lt_of_mul_lt_mul_right h1
  rw [hc, show Q ^ 4 * (Q ^ 2 - 1) ^ 2 = (Q ^ 2 * (Q ^ 2 - 1)) ^ 2 by ring, hy, Nat.add_sub_cancel] at h2
  have h3 := lt_of_pow_lt_pow_left₀ 2 (by omega) h2
  nlinarith

/-- `x^4 (x-1)² (x²+1) ≥ K (x+1)^4`. -/
theorem cross_two {Q K B : ℕ} (hB : 5 ≤ B) (hQ : B ≤ Q) (hK : K * (B + 1) ^ 4 ≤ B ^ 4 * ((B - 1) ^ 2 * (B ^ 2 + 1))) :
    K * (Q + 1) ^ 4 ≤ Q ^ 4 * ((Q - 1) ^ 2 * (Q ^ 2 + 1)) := by
  have h1 : (B * (Q + 1)) ^ 4 ≤ ((B + 1) * Q) ^ 4 := Nat.pow_le_pow_left (by nlinarith) 4
  have h2 : (B - 1) ^ 2 * (B ^ 2 + 1) ≤ (Q - 1) ^ 2 * (Q ^ 2 + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.add_le_add_right (Nat.pow_le_pow_left hQ 2) 1)
  have h3 : B ^ 4 * (K * (Q + 1) ^ 4) ≤ B ^ 4 * (Q ^ 4 * ((Q - 1) ^ 2 * (Q ^ 2 + 1))) := by
    calc B ^ 4 * (K * (Q + 1) ^ 4) = K * (B * (Q + 1)) ^ 4 := by ring
      _ ≤ K * ((B + 1) * Q) ^ 4 := Nat.mul_le_mul_left _ h1
      _ = K * (B + 1) ^ 4 * Q ^ 4 := by ring
      _ ≤ B ^ 4 * ((B - 1) ^ 2 * (B ^ 2 + 1)) * Q ^ 4 := Nat.mul_le_mul_right _ hK
      _ ≤ B ^ 4 * ((Q - 1) ^ 2 * (Q ^ 2 + 1)) * Q ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- **4.3**, extended. -/
theorem noCross {q : PrimePower} (hq : q.p ≠ 2) {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    {d : LieTypeIndex} (hd : d.InStandardRange) (hc : d.characteristic ≠ q.p) :
    lieOrder d * m ≠ aN q.card := by
  intro h
  obtain ⟨ho, h3⟩ := pp_odd hq
  have hN0 := aN_pos ho h3
  have hT0 := order_pos d hd
  have hr := d.characteristic_prime
  have hcube := lie_cube d hd
  have hdv : lieOrder d ∣ aN q.card := ⟨m, h.symm⟩
  have hrq : ¬ d.characteristic ∣ q.card := fun h1 ↦ hc (by
    rw [q.card_def] at h1
    exact (Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow h1))
  by_cases hr2 : d.characteristic = 2
  swap
  · have h1 := (rPart_mono hr hN0.ne' hdv).trans (aN_odd_part ho h3 hr hr2 hrq)
    exact cross_odd h3 (aC_two ho) (by omega) (h.trans (aN_eq ho))
      (hcube.trans_le (Nat.pow_le_pow_left h1 3))
  obtain ⟨w, s, hws, h4, hwq, hwc, hw2⟩ := aN_two_part ho h3
  rw [hr2] at hcube
  have hX : rPart 2 (lieOrder d) * rPart 2 m = 4 * w ^ 2 := by
    rw [← rPart_mul hT0.ne' (by omega), h, hw2]
  have r3 : rPart 2 3 = 1 := rPart_one_of (by norm_num)
  have r2 : rPart 2 2 = 2 := rPart_two_mod (by norm_num)
  have r4 : rPart 2 4 = 4 := rPart_of_form (M := 2) (m := 1) Nat.prime_two (by norm_num) (by norm_num)
  set X := rPart 2 (lieOrder d) with hXd
  have hq2 : q.card ^ 2 - 1 = (q.card - 1) * (q.card + 1) := by
    rw [mul_comm]; simpa using Nat.sq_sub_sq q.card 1
  have h2N : 2 * aN q.card = q.card ^ 4 * ((q.card - 1) ^ 2 * (q.card ^ 2 + 1)) * (q.card + 1) ^ 2 := by
    rw [aN_eq ho, ← aC_two ho, hq2]; ring
  have hw6 : w ^ 6 ≤ (q.card + 1) ^ 6 := Nat.pow_le_pow_left hwq 6
  -- `x^4 (x-1)² (x²+1) < K (x+1)^4`
  have fin : ∀ K, 2 * m * X ^ 3 ≤ K * w ^ 6 →
      q.card ^ 4 * ((q.card - 1) ^ 2 * (q.card ^ 2 + 1)) < K * (q.card + 1) ^ 4 := by
    intro K hK
    refine Nat.lt_of_mul_lt_mul_right (a := (q.card + 1) ^ 2) ?_
    rw [← h2N, ← h]
    calc 2 * (lieOrder d * m) = 2 * m * lieOrder d := by ring
      _ < 2 * m * X ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by omega)
      _ ≤ K * w ^ 6 := hK
      _ ≤ K * (q.card + 1) ^ 6 := Nat.mul_le_mul_left _ hw6
      _ = _ := by ring
  have hX2 : X = 2 ^ (d.fieldExponent * lieN d) := by
    have := rPart_char d hd
    rwa [hr2] at this
  have w4 : q.card = 3 ∨ q.card = 5 → w = 4 := by
    intro h5
    have h6 : w ≤ 6 := by omega
    have hs3 : s < 3 := by
      by_contra hs
      have := Nat.pow_le_pow_right (n := 2) two_pos (show 3 ≤ s by omega)
      omega
    interval_cases s <;> omega
  have small : q.card = 3 → X = 32 ∨ X = 64 → No4 (lieOrder d) := by
    intro _ h6
    refine small4 hd hr2 ?_
    have h7 : 2 ^ (d.fieldExponent * lieN d) ≤ 2 ^ 6 := by rw [← hX2]; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h7
  have a3 : q.card = 3 → aN q.card = 25920 := fun h5 ↦ by rw [h5]; rfl
  rcases hm with rfl | rfl | rfl
  · rw [r2] at hX
    have hX' : X = 2 * w ^ 2 := by omega
    rcases (by omega : q.card = 3 ∨ 5 ≤ q.card) with h5 | h5
    · rw [w4 (.inl h5)] at hX'
      exact (small h5 (by omega)).1 (h.trans (a3 h5))
    · have h6 := fin 32 (by rw [hX']; exact le_of_eq (by ring))
      have h7 := cross_two (K := 32) (B := 5) le_rfl h5 (by norm_num)
      omega
  · rw [r3, mul_one] at hX
    rcases (by omega : q.card = 3 ∨ q.card = 5 ∨ 7 ≤ q.card) with h5 | h5 | h5
    · rw [w4 (.inl h5)] at hX
      exact (small h5 (by omega)).2 (h.trans (a3 h5))
    · rw [w4 (.inr h5)] at hX
      rw [hX] at hcube
      rw [h5, show aN 5 = 4680000 from rfl] at h
      omega
    · have h6 := fin 384 (by rw [hX]; exact le_of_eq (by ring))
      have h7 := cross_two (K := 384) (B := 7) (by norm_num) h5 (by norm_num)
      omega
  · rw [r4] at hX
    have hX' : X = w ^ 2 := by omega
    rcases (by omega : q.card = 3 ∨ 5 ≤ q.card) with h5 | h5
    · rw [w4 (.inl h5)] at hX'
      rw [hX'] at hcube
      rw [a3 h5] at h
      omega
    · have h6 := fin 8 (by rw [hX']; exact le_of_eq (by ring))
      have h7 := cross_two (K := 8) (B := 5) le_rfl h5 (by norm_num)
      omega

end Kourovka.Blueprint.TD
