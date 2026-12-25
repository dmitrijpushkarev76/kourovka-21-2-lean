import KourovkaLean.TrackB.IV.Even
import KourovkaLean.TrackB.IV.Kind
import KourovkaLean.TrackB.IV.PowerNum

/-!
# Part IV, section 6: the identification (`IV_61_even`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-- The three types of numbers: `q = x = 2^f`. -/
theorem ex_data {d : LieTypeIndex} (hd : InIVex d) :
    (∃ q f, d = .G2 q ∧ 2 ≤ f ∧ q.exponent = f ∧ q.p = 2 ∧ q.card = 2 ^ f ∧
      lieOrder d = (2 ^ f) ^ 6 * (((2 ^ f) ^ 2 - 1) * ((2 ^ f) ^ 6 - 1))) ∨
    (∃ q f, d = .trialityD4 q ∧ 1 ≤ f ∧ q.exponent = f ∧ q.p = 2 ∧ q.card = 2 ^ f ∧
      lieOrder d = (2 ^ f) ^ 12 * (((2 ^ f) ^ 8 + (2 ^ f) ^ 4 + 1) * ((2 ^ f) ^ 6 - 1) *
        ((2 ^ f) ^ 2 - 1))) ∨
    ∃ n f, d = .reeF4 n ∧ 1 ≤ n ∧ f = 2 * n + 1 ∧
      lieOrder d = (2 ^ f) ^ 12 * (((2 ^ f) ^ 6 + 1) * ((2 ^ f) ^ 4 - 1) * ((2 ^ f) ^ 3 + 1) *
        (2 ^ f - 1)) := by
  cases d <;> simp only [InIVex] at hd
  case G2 q =>
    have h := card_eq_two_pow hd.1
    refine .inl ⟨q, q.exponent, rfl, ?_, rfl, hd.1, h, ?_⟩
    · have h4 := hd.2
      rw [h] at h4
      exact (Nat.pow_le_pow_iff_right (a := 2) (n := 2) (by norm_num)).1 h4
    · rw [order_eq rfl, inndiagOrder, h]
  case trialityD4 q =>
    have h := card_eq_two_pow hd
    exact .inr (.inl ⟨q, q.exponent, rfl, q.exponent_pos, rfl, hd, h, by
      rw [order_eq rfl, inndiagOrder, h]⟩)
  case reeF4 n => exact .inr (.inr ⟨n, _, rfl, hd, rfl, by rw [order_eq rfl, inndiagOrder]⟩)

/-! ### Characteristic 2 -/

theorem ord_dvd_of {u f i : ℕ} (h : u ∣ (2 ^ f) ^ i - 1) : orderOf (2 : ZMod u) ∣ f * i :=
  tab_minus h

theorem twelve_fac (x : ℕ) : x ^ 12 - 1 = (x ^ 4 - 1) * (x ^ 8 + x ^ 4 + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  obtain ⟨y, hy⟩ : ∃ y, x ^ 4 = y + 1 := ⟨x ^ 4 - 1, by have := Nat.one_le_pow 4 x hx; omega⟩
  have h1 : x ^ 12 = (y + 1) ^ 3 := by rw [← hy]; ring
  have h2 : x ^ 8 = (y + 1) ^ 2 := by rw [← hy]; ring
  rw [h1, h2, hy, Nat.add_sub_cancel]
  have : (y + 1) ^ 3 = y * ((y + 1) ^ 2 + (y + 1) + 1) + 1 := by ring
  omega

theorem twelve_fac' (x : ℕ) : x ^ 12 - 1 = (x ^ 6 - 1) * (x ^ 6 + 1) := by
  have := Nat.sq_sub_sq (x ^ 6) 1
  rw [← pow_mul, one_pow] at this
  rw [this, mul_comm]

/-- The facts on the primes of `n = |S|`. -/
theorem ex_primes {d : LieTypeIndex} (hd : InIVex d) : ∃ E : ℕ, 12 ≤ E ∧
    rPart 2 (lieOrder d) = 2 ^ E ∧ lieOrder d ≠ 0 ∧
    (∀ u : ℕ, u.Prime → u ≠ 2 → u ∣ lieOrder d → orderOf (2 : ZMod u) ∣ E) ∧
    (∀ u : ℕ, u.Prime → orderOf (2 : ZMod u) = E → u ∣ lieOrder d) ∧
    (∀ q, d = .G2 q → E = q.exponent * 6) ∧ (∀ q, d = .trialityD4 q → E = q.exponent * 12) ∧
      ∀ n, d = .reeF4 n → E = (2 * n + 1) * 12 := by
  have p2 : ∀ {f k : ℕ}, 1 ≤ f → 1 ≤ k → (2 ^ f) ^ k % 2 = 0 := fun hf hk ↦ by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_pow (dvd_pow_self 2 (by omega)) (by omega)
  have m1 : ∀ {f k : ℕ}, 1 ≤ f → 1 ≤ k → ¬ 2 ∣ (2 ^ f) ^ k - 1 := by
    intro f k hf hk
    have h1 := p2 hf hk
    have h2 := Nat.one_le_pow k (2 ^ f) (Nat.two_pow_pos f)
    omega
  have nopow : ∀ {u f k : ℕ}, u.Prime → u ≠ 2 → ¬ u ∣ (2 ^ f) ^ k := fun hu hu2 h ↦
    hu2 ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (hu.dvd_of_dvd_pow (hu.dvd_of_dvd_pow h)))
  have nd := fun {a b : ℕ} (h1 : ¬ 2 ∣ a) (h2 : ¬ 2 ∣ b) (h : 2 ∣ a * b) ↦
    (Nat.prime_two.dvd_mul.1 h).elim h1 h2
  have ne0 : ∀ {N M m : ℕ}, N = 2 ^ M * m → ¬ 2 ∣ m → N ≠ 0 := by
    rintro N M m rfl hm h
    rcases Nat.mul_eq_zero.1 h with h | h
    · exact (Nat.two_pow_pos M).ne' h
    · exact hm (h ▸ dvd_zero _)
  rcases ex_data hd with ⟨q, f, rfl, hf, hqf, -, -, h⟩ | ⟨q, f, rfl, hf, hqf, -, -, h⟩ |
    ⟨n, f, rfl, hn, hnf, h⟩
  · have e : lieOrder (.G2 q) = 2 ^ (f * 6) * (((2 ^ f) ^ 2 - 1) * ((2 ^ f) ^ 6 - 1)) := by
      rw [h, pow_mul]
    have o : ¬ 2 ∣ ((2 ^ f) ^ 2 - 1) * ((2 ^ f) ^ 6 - 1) :=
      nd (m1 (by omega) (by norm_num)) (m1 (by omega) (by norm_num))
    refine ⟨f * 6, by omega, rPart_two_of_form e o, ne0 e o, fun u hu hu2 h' ↦ ?_, fun u hu ho ↦ ?_,
      ?_, by simp, by simp⟩
    · rw [h] at h'
      rcases hu.dvd_mul.1 ((hu.dvd_mul.1 h').resolve_left (nopow hu hu2)) with h1 | h1
      · exact (ord_dvd_of h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
      · exact ord_dvd_of h1
    · rw [h]
      exact ((dvd_minus ho).mul_left _).mul_left _
    · rintro q' ⟨⟩; rw [hqf]
  · have e : lieOrder (.trialityD4 q) = 2 ^ (f * 12) * (((2 ^ f) ^ 8 + (2 ^ f) ^ 4 + 1) *
        ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1)) := by
      rw [h, pow_mul]
    have o : ¬ 2 ∣ ((2 ^ f) ^ 8 + (2 ^ f) ^ 4 + 1) * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1) := by
      refine nd (nd ?_ (m1 hf (by norm_num))) (m1 hf (by norm_num))
      have := p2 (k := 8) hf (by norm_num); have := p2 (k := 4) hf (by norm_num); omega
    refine ⟨f * 12, by omega, rPart_two_of_form e o, ne0 e o, fun u hu hu2 h' ↦ ?_, fun u hu ho ↦ ?_,
      by simp, ?_, by simp⟩
    · rw [h] at h'
      rcases hu.dvd_mul.1 ((hu.dvd_mul.1 h').resolve_left (nopow hu hu2)) with h1 | h1
      · rcases hu.dvd_mul.1 h1 with h1 | h1
        · refine ord_dvd_of ?_
          rw [twelve_fac]; exact h1.mul_left _
        · exact (ord_dvd_of h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
      · exact (ord_dvd_of h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
    · have h1 := dvd_minus ho
      rw [twelve_fac] at h1
      rcases hu.dvd_mul.1 h1 with h1 | h1
      · have := Nat.le_of_dvd (by omega) (ord_dvd_of h1)
        omega
      · rw [h]; exact ((h1.mul_right _).mul_right _).mul_left _
    · rintro q' ⟨⟩; rw [hqf]
  · have hf : 1 ≤ f := by omega
    have e : lieOrder (.reeF4 n) = 2 ^ (f * 12) * (((2 ^ f) ^ 6 + 1) *
        ((2 ^ f) ^ 4 - 1) * ((2 ^ f) ^ 3 + 1) * (2 ^ f - 1)) := by
      rw [h, pow_mul]
    have m1' : ¬ 2 ∣ 2 ^ f - 1 := by simpa using m1 (k := 1) hf le_rfl
    have o : ¬ 2 ∣ ((2 ^ f) ^ 6 + 1) * ((2 ^ f) ^ 4 - 1) * ((2 ^ f) ^ 3 + 1) * (2 ^ f - 1) := by
      refine nd (nd (nd ?_ (m1 hf (by norm_num))) ?_) m1'
      · have := p2 (k := 6) hf (by norm_num); omega
      · have := p2 (k := 3) hf (by norm_num); omega
    refine ⟨f * 12, by omega, rPart_two_of_form e o, ne0 e o, fun u hu hu2 h' ↦ ?_, fun u hu ho ↦ ?_,
      by simp, by simp, ?_⟩
    · rw [h] at h'
      rcases hu.dvd_mul.1 ((hu.dvd_mul.1 h').resolve_left (nopow hu hu2)) with h1 | h1
      · rcases hu.dvd_mul.1 h1 with h1 | h1
        · rcases hu.dvd_mul.1 h1 with h1 | h1
          · refine ord_dvd_of ?_
            rw [twelve_fac']; exact h1.mul_left _
          · exact (ord_dvd_of h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
        · exact (tab_plus h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
      · have h1' : u ∣ (2 ^ f) ^ 1 - 1 := by simpa using h1
        exact (ord_dvd_of h1').trans (Nat.mul_dvd_mul_left _ (by norm_num))
    · have h1 := dvd_minus ho
      rw [twelve_fac'] at h1
      rcases hu.dvd_mul.1 h1 with h1 | h1
      · have := Nat.le_of_dvd (by omega) (ord_dvd_of h1)
        omega
      · rw [h]; exact (((h1.mul_right _).mul_right _).mul_right _).mul_left _
    · rintro n' ⟨⟩; rw [hnf]

theorem mul_lt' {p a b : ℕ} (hp : 0 < p) (h : a < b) : p * a < p * b := Nat.mul_lt_mul_of_pos_left h hp

/-- Duplicate names have small orders. -/
theorem dup_small {n k E : ℕ} (hE : 12 ≤ E) (h2 : rPart 2 n = 2 ^ E) {d' : LieTypeIndex}
    (hc : d'.characteristic = 2) (hk : n = lieOrder d' * k) (hkd : k ∣ lieOut d') :
    ¬ d'.IsDuplicateRepresentative := by
  intro h
  have h3 : 2 ^ 12 ∣ lieOrder d' * lieOut d' :=
    (pow_dvd_pow 2 hE).trans ((h2 ▸ rPart_dvd 2 n).trans (hk ▸ Nat.mul_dvd_mul_left _ hkd))
  have ex : ∀ {q : PrimePower} {j : ℕ}, q.p = 2 → q.card = 2 ^ j → q.exponent = j := by
    intro q j hp h
    rw [card_eq_two_pow hp] at h
    exact Nat.pow_right_injective le_rfl h
  rw [LieTypeIndex.isDuplicateRepresentative_iff] at h
  cases d' <;> simp only [LieTypeIndex.characteristic] at hc h
  case A n q =>
    rcases h with ⟨rfl, h | h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have he := ex (j := 2) hc h
      simp only [lieOrder, lieOut, inndiagOrder, diagNumber, fieldNumber, graphNumber, h, he] at h3
      revert h3; decide +kernel
    · have := Nat.mod_eq_zero_of_dvd (two_dvd_card hc); omega
    · have := Nat.mod_eq_zero_of_dvd (two_dvd_card hc); omega
    · have he := ex (j := 1) hc h
      simp only [lieOrder, lieOut, inndiagOrder, diagNumber, fieldNumber, graphNumber, h, he] at h3
      revert h3; decide +kernel
    · have he := ex (j := 1) hc h
      simp only [lieOrder, lieOut, inndiagOrder, diagNumber, fieldNumber, graphNumber, h, he] at h3
      revert h3; decide +kernel
  case B n q =>
    have := Nat.mod_eq_zero_of_dvd (two_dvd_card hc)
    omega

theorem pc {a b c x : ℕ} (h : x = 2 ^ c) : (2 ^ a) ^ b = x ^ (a * b / c) ∨ ¬ c ∣ a * b := by
  by_cases h' : c ∣ a * b
  · left; rw [h, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' h']
  · exact .inr h'

theorem iv_61_even : IV_61_even := by
  intro d d' hd hv hc ht k hkd hk
  by_contra hk1
  obtain ⟨E, hE, h2, hn0, hord, hppd, eG, eD, eF⟩ := ex_primes hd
  have hk0 : k ≠ 0 := by rintro rfl; exact hn0 (by rw [hk, mul_zero])
  have hv' : d'.Valid := ⟨hv, dup_small hE h2 hc hk hkd⟩
  obtain ⟨t1, t2⟩ := top_eq hE h2 hn0 hord hppd hv' hc ht hk hkd
  obtain ⟨hk2, hT⟩ := table_61 hv hc ht hk0 hkd t1 t2
  have hkodd : ¬ 2 ∣ k := fun h ↦ by
    have := Nat.prime_two.factorization_pos_of_dvd hk0 h; omega
  have hk3 : 3 ≤ k := by omega
  have pe : ∀ {a b c e x : ℕ}, x = 2 ^ c → a * b = c * e → (2 ^ a) ^ b = x ^ e := by
    intro a b c e x h1 h2; rw [h1, ← pow_mul, ← pow_mul, h2]
  rcases hT with ⟨q, hq, hT⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨⟨D, hD, cA⟩, cU, cB, cG, cD⟩ := cand hq (card_eq_two_pow hq)
    have hf := q.exponent_pos
    rcases ex_data hd with ⟨q', f, rfl, hf', hqf, hp', -, h⟩ | ⟨q', f, rfl, hf', hqf, hp', -, h⟩ |
      ⟨n, f, rfl, hn, hnf, h⟩
    · -- `S = G2(q)`
      have hE' : E = f * 6 := by rw [eG q' rfl, hqf]
      obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      have hx0 : 0 < x := by omega
      rw [← hx] at h
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [topIndex, LieTypeIndex.fieldExponent] at t1
      · norm_num at t1
        have ea : q.exponent = f * 2 := by omega
        rw [pe (e := 6) hx (by rw [ea]; ring), pe (e := 4) hx (by rw [ea]; ring)] at cA
        refine fin_lt hk cA hD hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_G_A2 hx2)
      · norm_num at t1
        have ea : q.exponent = f := by omega
        rw [ea, ← hx] at cU
        refine fin_lt hk cU (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_G_2A3 hx2)
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)] at t1
        norm_num at t1
        exact no_2A4 (by omega) hq hord hk t1 (by omega)
      · have ea : q.exponent * 2 = f * 3 := by omega
        rw [pe (b := 4) (e := 6) hx (by omega), pe (b := 2) (e := 3) hx (by omega)] at cB
        refine fin_lt hk cB (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_G_C2 hx2)
      · have ea : q.exponent = f := by omega
        rw [ea, ← hx, mul_one, ← h, hk] at cG
        have : lieOrder (.G2 q) * 1 = lieOrder (.G2 q) * k := by rw [mul_one]; exact cG
        have hpos : 0 < lieOrder (.G2 q) := Nat.pos_of_ne_zero (by
          intro h0; rw [h0, zero_mul] at hk; exact hn0 hk)
        exact hk1 (Nat.eq_of_mul_eq_mul_left hpos this).symm
      · -- `3D4(b)`, `q = b²`
        have ea : f = q.exponent * 2 := by omega
        obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ q.exponent := ⟨_, rfl⟩
        have hb2 : 2 ≤ b := by rw [hb]; exact Nat.le_self_pow (by omega) 2
        have hxb : x = b ^ 2 := by rw [hx, ea, hb, ← pow_mul]
        rw [← hb, mul_one] at cD
        rw [hk, cD, hxb] at h
        have h' : ((b ^ 8 + b ^ 4 + 1) * (b ^ 6 - 1) * (b ^ 2 - 1)) * k =
            (b ^ 4 - 1) * (b ^ 12 - 1) := by
          refine Nat.eq_of_mul_eq_mul_left (show 0 < b ^ 12 by positivity) ?_
          rw [← mul_assoc, h, ← pow_mul, ← pow_mul]
        have := lt_G_D4 hb2
        have h4 := Nat.mul_le_mul_left ((b ^ 8 + b ^ 4 + 1) * (b ^ 6 - 1) * (b ^ 2 - 1)) hk3
        omega
    · -- `S = 3D4(q)`
      have hE' : E = f * 12 := by rw [eD q' rfl, hqf]
      obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      have hx0 : 0 < x := by omega
      rw [← hx] at h
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [topIndex, LieTypeIndex.fieldExponent] at t1
      · norm_num at t1
        have ea : q.exponent = f * 4 := by omega
        rw [pe (e := 12) hx (by rw [ea]; ring), pe (e := 8) hx (by rw [ea]; ring)] at cA
        refine fin_lt hk cA hD hk3 ?_
        rw [h, mul_assoc]; exact mul_lt' (by positivity) (lt_D_A2 hx2)
      · norm_num at t1
        have ea : q.exponent = f * 2 := by omega
        rw [pe (b := 6) (e := 12) hx (by rw [ea]; ring), pe (b := 2) (e := 4) hx (by rw [ea]; ring),
          pe (b := 3) (e := 6) hx (by rw [ea]; ring), pe (b := 4) (e := 8) hx (by rw [ea]; ring)] at cU
        refine fin_lt hk cU (by norm_num) hk3 ?_
        rw [h, mul_assoc]; exact mul_lt' (by positivity) (lt_D_2A3 hx2)
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)] at t1
        norm_num at t1
        exact no_2A4 (by omega) hq hord hk t1 (by omega)
      · have ea : q.exponent = f * 3 := by omega
        rw [pe (b := 4) (e := 12) hx (by omega), pe (b := 2) (e := 6) hx (by omega)] at cB
        refine fin_lt hk cB (by norm_num) hk3 ?_
        rw [h, mul_assoc]; exact mul_lt' (by positivity) (lt_D_C2 hx2)
      · have ea : q.exponent = f * 2 := by omega
        rw [pe (b := 6) (e := 12) hx (by omega), pe (b := 2) (e := 4) hx (by omega)] at cG
        refine fin_lt hk cG (by norm_num) hk3 ?_
        rw [h, mul_assoc]; exact mul_lt' (by positivity) (lt_D_G2 hx2)
      · have ea : q.exponent = f := by omega
        rw [ea, ← hx, mul_one, ← h, hk] at cD
        have : lieOrder (.trialityD4 q) * 1 = lieOrder (.trialityD4 q) * k := by rw [mul_one]; exact cD
        have hpos : 0 < lieOrder (.trialityD4 q) := Nat.pos_of_ne_zero (by
          intro h0; rw [h0, zero_mul] at hk; exact hn0 hk)
        exact hk1 (Nat.eq_of_mul_eq_mul_left hpos this).symm
    · -- `S = 2F4(q)`
      have hf' : 1 ≤ f := by omega
      have hE' : E = f * 12 := by rw [eF n rfl, hnf]
      obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      have hx0 : 0 < x := by omega
      rw [← hx] at h
      rw [show (x ^ 6 + 1) * (x ^ 4 - 1) * (x ^ 3 + 1) * (x - 1) =
        (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) by ring] at h
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [topIndex, LieTypeIndex.fieldExponent] at t1
      · norm_num at t1
        have ea : q.exponent = f * 4 := by omega
        rw [pe (e := 12) hx (by rw [ea]; ring), pe (e := 8) hx (by rw [ea]; ring)] at cA
        refine fin_lt hk cA hD hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_F_A2 hx2)
      · norm_num at t1
        have ea : q.exponent = f * 2 := by omega
        rw [pe (b := 6) (e := 12) hx (by rw [ea]; ring), pe (b := 2) (e := 4) hx (by rw [ea]; ring),
          pe (b := 3) (e := 6) hx (by rw [ea]; ring), pe (b := 4) (e := 8) hx (by rw [ea]; ring)] at cU
        refine fin_lt hk cU (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_F_2A3 hx2)
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)] at t1
        norm_num at t1
        exact no_2A4 (by omega) hq hord hk t1 (by omega)
      · have ea : q.exponent = f * 3 := by omega
        rw [pe (b := 4) (e := 12) hx (by omega), pe (b := 2) (e := 6) hx (by omega)] at cB
        refine fin_lt hk cB (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_F_C2 hx2)
      · have ea : q.exponent = f * 2 := by omega
        rw [pe (b := 6) (e := 12) hx (by omega), pe (b := 2) (e := 4) hx (by omega)] at cG
        refine fin_lt hk cG (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_F_G2 hx2)
      · have ea : q.exponent = f := by omega
        rw [ea, ← hx, mul_assoc (x ^ 8 + x ^ 4 + 1)] at cD
        refine fin_lt hk cD (by norm_num) hk3 ?_
        rw [h]; exact mul_lt' (by positivity) (lt_F_D4 hx2)
  · -- `T = 2F4(b)`
    simp only [topIndex, LieTypeIndex.fieldExponent] at t1
    obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (2 * m + 1) := ⟨_, rfl⟩
    have hb8 : 8 ≤ b := by
      rw [hb]; calc 8 = 2 ^ 3 := rfl
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    have hT0 : lieOrder (.reeF4 m) = b ^ 12 * ((b ^ 6 + 1) * (b ^ 4 - 1) * (b ^ 3 + 1) * (b - 1)) := by
      rw [order_eq rfl, inndiagOrder, ← hb]
    have hkle : k < b := by
      have h1 := Nat.le_of_dvd (lieOut_pos _) hkd
      have h3 : lieOut (.reeF4 m) = 2 * m + 1 := by simp [lieOut, diagNumber, fieldNumber, graphNumber]
      have := lt_two_pow_mul (2 * m + 1)
      omega
    have hb0 : 0 < b := by omega
    rcases ex_data hd with ⟨q', f, rfl, hf', hqf, hp', -, h⟩ | ⟨q', f, rfl, hf', hqf, hp', -, h⟩ |
      ⟨n, f, rfl, hn, hnf, h⟩
    · have hE' : E = f * 6 := by rw [eG q' rfl, hqf]
      have hxb : 2 ^ f = b ^ 2 := by rw [show f = (2 * m + 1) * 2 by omega, hb, ← pow_mul]
      rw [hk, hT0, hxb] at h
      have h' : ((b ^ 6 + 1) * (b ^ 4 - 1) * (b ^ 3 + 1) * (b - 1)) * k =
          (b ^ 4 - 1) * (b ^ 12 - 1) := by
        refine Nat.eq_of_mul_eq_mul_left (show 0 < b ^ 12 by positivity) ?_
        rw [← mul_assoc, h, ← pow_mul, ← pow_mul]
      have hz : ((b : ℤ) - 1) * (b ^ 6 + 1) * (b ^ 4 - 1) * (b ^ 3 + 1) * (k - (b ^ 2 + b + 1)) = 0 := by
        have h3 := congrArg (Nat.cast : ℕ → ℤ) h'
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs (x := b) (by omega),
          cs1 (x := b) (by omega)] at h3
        linear_combination h3
      have p1 : ((b : ℤ) - 1) * (b ^ 6 + 1) * (b ^ 4 - 1) * (b ^ 3 + 1) ≠ 0 := by
        have q1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
        have q2 : (0 : ℤ) < (b : ℤ) ^ 4 - 1 := by
          have := Nat.one_lt_pow (n := 4) (by norm_num) (show 1 < b by omega)
          have : (1 : ℤ) < (b : ℤ) ^ 4 := by exact_mod_cast this
          omega
        positivity
      have h4 := (mul_eq_zero.1 hz).resolve_left p1
      have : k = b ^ 2 + b + 1 := by zify; linarith
      have : 0 < b ^ 2 := by positivity
      omega
    · have hE' : E = f * 12 := by rw [eD q' rfl, hqf]
      have hxb : 2 ^ f = b := by rw [show f = 2 * m + 1 by omega, hb]
      rw [hk, hT0, hxb] at h
      have h' : ((b ^ 6 + 1) * (b ^ 4 - 1) * (b ^ 3 + 1) * (b - 1)) * k =
          (b ^ 8 + b ^ 4 + 1) * (b ^ 6 - 1) * (b ^ 2 - 1) := by
        refine Nat.eq_of_mul_eq_mul_left (show 0 < b ^ 12 by positivity) ?_
        rw [← mul_assoc, h]
      have hz : ((b : ℤ) ^ 2 + 1) ∣ 12 := by
        have h3 := congrArg (Nat.cast : ℕ → ℤ) h'
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs (x := b) (by omega),
          cs1 (x := b) (by omega)] at h3
        refine ⟨((b : ℤ) ^ 6 + 1) * (b ^ 2 - 1) * (b ^ 3 + 1) * (b - 1) * k -
          (b ^ 14 - 2 * b ^ 12 + 3 * b ^ 10 - 5 * b ^ 8 + 7 * b ^ 6 - 9 * b ^ 4 + 10 * b ^ 2 - 11), ?_⟩
        linear_combination -h3
      have h4 := Int.le_of_dvd (by norm_num) hz
      have : (64 : ℤ) ≤ (b : ℤ) ^ 2 := by
        have : (8 : ℤ) ≤ b := by exact_mod_cast hb8
        nlinarith
      omega
    · have hE' : E = f * 12 := by rw [eF n rfl, hnf]
      have hmn : m = n := by omega
      subst hmn
      have hpos : 0 < lieOrder (.reeF4 m) := Nat.pos_of_ne_zero hn0
      exact hk1 (Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one]; exact hk)).symm

end Kourovka.Blueprint.TB4
