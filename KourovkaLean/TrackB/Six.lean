import KourovkaLean.TrackB.Class

/-!
# Vol. II, Part III: 5.3 (kernel check over the Lie types), `III_no_small`
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti
open TauCeti (SporadicName)

set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000

/-- `|S| = |T| k` with `k` a divisor of `|Out T|`. -/
def Ext53 (s t o : ℕ) : Prop := t ∣ s ∧ s / t ∣ o

instance (s t o : ℕ) : Decidable (Ext53 s t o) := by unfold Ext53; infer_instance

/-- The orders of the six groups, with the position of each in the list. -/
def six : List ℕ := [9999360, 987033600, 13685760, 9196830720, 23499295948800, 47377612800]

theorem six_A : ∀ s ∈ six, ∀ n < 6, ∀ a < 21, 1 ≤ n → 1 ≤ a → a * (n * (n + 1) / 2) ≤ 20 →
    Ext53 s ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((2 ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (2 ^ a - 1)) (Nat.gcd (n + 1) (2 ^ a - 1) * a * (if n = 1 then 1 else 2)) →
      (s = 9999360 ∧ n = 4 ∧ a = 1) ∨ (s = 987033600 ∧ n = 3 ∧ a = 2) := by decide +kernel

theorem six_tA : ∀ s ∈ six, ∀ n < 6, ∀ a < 21, 2 ≤ n → 1 ≤ a → a * (n * (n + 1) / 2) ≤ 20 →
    Ext53 s ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ a) i) /
        Nat.gcd (n + 1) (2 ^ a + 1)) (Nat.gcd (n + 1) (2 ^ a + 1) * (2 * a) * 1) →
      (s = 13685760 ∧ n = 4 ∧ a = 1) ∨ (s = 9196830720 ∧ n = 5 ∧ a = 1) := by decide +kernel

theorem six_B : ∀ s ∈ six, ∀ n < 5, ∀ a < 21, 2 ≤ n → 1 ≤ a → a * n ^ 2 ≤ 20 →
    ∀ g ∈ [1, 2],
    Ext53 s ((2 ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((2 ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (2 ^ a - 1)) (Nat.gcd 2 (2 ^ a - 1) * a * g) →
      (s = 47377612800 ∧ n = 4 ∧ a = 1) := by decide +kernel

theorem six_D : ∀ s ∈ six, ∀ n < 6, ∀ a < 21, 4 ≤ n → 1 ≤ a → a * (n * (n - 1)) ≤ 20 →
    (Ext53 s ((2 ^ a) ^ (n * (n - 1)) * ((2 ^ a) ^ n - 1) *
        (∏ i ∈ Icc 1 (n - 1), ((2 ^ a) ^ (2 * i) - 1)) / Nat.gcd 4 ((2 ^ a) ^ n - 1))
        (Nat.gcd 4 ((2 ^ a) ^ n - 1) * a * (if n = 4 then 6 else 2)) →
      (s = 23499295948800 ∧ n = 5 ∧ a = 1)) ∧
    ¬ Ext53 s ((2 ^ a) ^ (n * (n - 1)) * ((2 ^ a) ^ n + 1) *
        (∏ i ∈ Icc 1 (n - 1), ((2 ^ a) ^ (2 * i) - 1)) / Nat.gcd 4 ((2 ^ a) ^ n + 1))
        (Nat.gcd 4 ((2 ^ a) ^ n + 1) * (2 * a) * 1) := by decide +kernel

theorem six_G : ∀ s ∈ six, ∀ a < 21, 1 ≤ a →
    (a * 6 ≤ 20 → ¬ Ext53 s ((2 ^ a) ^ 6 * (((2 ^ a) ^ 2 - 1) * ((2 ^ a) ^ 6 - 1)) / 1) (1 * a * 1)) ∧
    (a * 12 ≤ 20 → ¬ Ext53 s ((2 ^ a) ^ 12 * (((2 ^ a) ^ 8 + (2 ^ a) ^ 4 + 1) * ((2 ^ a) ^ 6 - 1) *
      ((2 ^ a) ^ 2 - 1)) / 1) (1 * (3 * a) * 1)) ∧
    (a * 2 ≤ 20 → ¬ Ext53 s ((2 ^ a) ^ 2 * (((2 ^ a) ^ 2 + 1) * (2 ^ a - 1)) / 1) (1 * a * 1)) := by
  decide +kernel

theorem iii_53 : III_53 := by
  intro d d' hd hv' hc' ht' k hk hkd hu1 hu2
  clear hu1 hu2
  -- the order of `S`
  have hS : lieOrder d ∈ six ∧ d.Valid ∧ d.characteristic = 2 ∧ d.fieldExponent * lieN d ≤ 20 ∧
      ((lieOrder d = 9999360 ∧ ∃ q, d = .A 4 q ∧ q.p = 2 ∧ q.exponent = 1) ∨
       (lieOrder d = 987033600 ∧ ∃ q, d = .A 3 q ∧ q.p = 2 ∧ q.exponent = 2) ∨
       (lieOrder d = 13685760 ∧ ∃ q, d = .twistedA 4 q ∧ q.p = 2 ∧ q.exponent = 1) ∨
       (lieOrder d = 9196830720 ∧ ∃ q, d = .twistedA 5 q ∧ q.p = 2 ∧ q.exponent = 1) ∨
       (lieOrder d = 23499295948800 ∧ ∃ q, d = .D 5 q ∧ q.p = 2 ∧ q.exponent = 1) ∨
       (lieOrder d = 47377612800 ∧ ∃ q, d = .B 4 q ∧ q.p = 2 ∧ q.exponent = 1)) := by
    have p2 : ∀ q : PrimePower, q.card = 2 → q.p = 2 ∧ q.exponent = 1 := by
      intro q hq
      have h1 : q.p ∣ 2 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
      have h2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
      exact ⟨h2, (exp_card h2).1.1 hq⟩
    have p4 : ∀ q : PrimePower, q.card = 4 → q.p = 2 ∧ q.exponent = 2 := by
      intro q hq
      have h1 : q.p ∣ 2 ^ 2 := by
        rw [show 2 ^ 2 = 4 by norm_num, ← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
      have h2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow h1)
      refine ⟨h2, ?_⟩
      rw [card_eq_two_pow h2, show 4 = 2 ^ 2 by norm_num] at hq
      exact Nat.pow_right_injective le_rfl hq
    rcases hd with hd | ⟨q, rfl, hq⟩
    · cases d <;> simp only [IsFive] at hd
      case A n q =>
        rcases hd with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · obtain ⟨h1, h2⟩ := p2 q hq
          have ho : lieOrder (.A 4 q) = 9999360 := by
            simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
          refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2], .inl ⟨ho, q, rfl, h1, h2⟩⟩
          rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
            LieTypeIndex.isDuplicateRepresentative_iff]
          simp [hq, -PrimePower.card_def]
        · obtain ⟨h1, h2⟩ := p4 q hq
          have ho : lieOrder (.A 3 q) = 987033600 := by
            simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
          refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2],
            .inr (.inl ⟨ho, q, rfl, h1, h2⟩)⟩
          rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
            LieTypeIndex.isDuplicateRepresentative_iff]
          simp [hq, -PrimePower.card_def]
      case twistedA n q =>
        obtain ⟨hn, hq⟩ := hd
        obtain ⟨h1, h2⟩ := p2 q hq
        rcases hn with rfl | rfl
        · have ho : lieOrder (.twistedA 4 q) = 13685760 := by
            simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
          refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2],
            .inr (.inr (.inl ⟨ho, q, rfl, h1, h2⟩))⟩
          rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
            LieTypeIndex.isDuplicateRepresentative_iff]
          simp [hq, -PrimePower.card_def]
        · have ho : lieOrder (.twistedA 5 q) = 9196830720 := by
            simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
          refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2],
            .inr (.inr (.inr (.inl ⟨ho, q, rfl, h1, h2⟩)))⟩
          rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
            LieTypeIndex.isDuplicateRepresentative_iff]
          simp [hq, -PrimePower.card_def]
      case D n q =>
        obtain ⟨rfl, hq⟩ := hd
        obtain ⟨h1, h2⟩ := p2 q hq
        have ho : lieOrder (.D 5 q) = 23499295948800 := by
          simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
        refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2],
          .inr (.inr (.inr (.inr (.inl ⟨ho, q, rfl, h1, h2⟩))))⟩
        rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
          LieTypeIndex.isDuplicateRepresentative_iff]
        simp [hq, -PrimePower.card_def]
    · obtain ⟨h1, h2⟩ := p2 q hq
      have ho : lieOrder (.B 4 q) = 47377612800 := by
        simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
      refine ⟨by rw [ho]; decide, ?_, by simpa using h1, by simp [lieN, h2],
        .inr (.inr (.inr (.inr (.inr ⟨ho, q, rfl, h1, h2⟩))))⟩
      rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
        LieTypeIndex.isDuplicateRepresentative_iff]
      simp [hq, -PrimePower.card_def]
  obtain ⟨hmem, hv, hc, h20, hlist⟩ := hS
  have hbd := (two_part hv hc hv' hc' hk hkd).1.trans h20
  have hpos := lieOrder_pos' d' hv'
  have hex : Ext53 (lieOrder d) (lieOrder d') (lieOut d') :=
    ⟨⟨k, hk⟩, by rw [hk, Nat.mul_div_cancel_left _ hpos]; exact hkd⟩
  have hs := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  -- a small rank
  have tri : ∀ n, n * (n + 1) / 2 * 2 = n * (n + 1) := fun n ↦
    Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  cases d' <;> simp only [LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, lieN] at hc' hbd <;>
    simp only [lieOrder, inndiagOrder, lieOut, diagNumber, fieldNumber, graphNumber] at hex <;>
    (try rw [card_eq_two_pow hc'] at hex)
  case A n q =>
    have hf := q.exponent_pos
    have := tri n
    have hn : n < 6 := by
      by_contra h
      have : 6 * 7 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hM : 1 ≤ n * (n + 1) / 2 := by
      have := Nat.mul_le_mul (show 1 ≤ n by omega) (show 2 ≤ n + 1 by omega)
      omega
    have hh := six_A _ hmem n hn q.exponent (by nlinarith) hs.1 hf hbd hex
    rcases hh with ⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3⟩ <;>
      rcases hlist with ⟨h, q', rfl, e1, e2⟩ | ⟨h, q', rfl, e1, e2⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first
        | (exfalso; omega)
        | rw [PP_ext (hc'.trans e1.symm) (h3.trans e2.symm)]
  case twistedA n q =>
    have hf := q.exponent_pos
    have := tri n
    have hn : n < 6 := by
      by_contra h
      have : 6 * 7 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hM : 1 ≤ n * (n + 1) / 2 := by
      have := Nat.mul_le_mul (show 1 ≤ n by omega) (show 2 ≤ n + 1 by omega)
      omega
    have hh := six_tA _ hmem n hn q.exponent (by nlinarith) hs.1 hf hbd hex
    rcases hh with ⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3⟩ <;>
      rcases hlist with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, q', rfl, e1, e2⟩ | ⟨h, q', rfl, e1, e2⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first
        | (exfalso; omega)
        | rw [PP_ext (hc'.trans e1.symm) (h3.trans e2.symm)]
  case B n q =>
    have hf := q.exponent_pos
    have hn : n < 5 := by
      by_contra h
      have : 5 * 5 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hM : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    have hg : (if n = 2 ∧ q.p = 2 then 2 else 1) ∈ [1, 2] := by split_ifs <;> decide
    obtain ⟨h1, rfl, h3⟩ := six_B _ hmem n hn q.exponent (by nlinarith) hs.1 hf hbd _ hg hex
    rcases hlist with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, q', rfl, e1, e2⟩ <;>
      first
        | (exfalso; omega)
        | rw [PP_ext (hc'.trans e1.symm) (h3.trans e2.symm)]
  case C n q => exact absurd hc' hs.2
  case D n q =>
    have hf := q.exponent_pos
    have hn : n < 6 := by
      by_contra h
      have : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hM : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨h1, rfl, h3⟩ := (six_D _ hmem n hn q.exponent (by nlinarith) hs hf hbd).1 hex
    rcases hlist with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, q', rfl, e1, e2⟩ | ⟨h, -⟩ <;>
      first
        | (exfalso; omega)
        | rw [PP_ext (hc'.trans e1.symm) (h3.trans e2.symm)]
  case twistedD n q =>
    have hf := q.exponent_pos
    have hn : n < 6 := by
      by_contra h
      have : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hM : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact absurd hex (six_D _ hmem n hn q.exponent (by nlinarith) hs hf hbd).2
  case G2 q =>
    rw [if_neg (by omega)] at hex
    exact absurd hex ((six_G _ hmem q.exponent (by omega) q.exponent_pos).1 hbd)
  case trialityD4 q =>
    exact absurd hex ((six_G _ hmem q.exponent (by omega) q.exponent_pos).2.1 hbd)
  case suzuki m =>
    exact absurd hex ((six_G _ hmem (2 * m + 1) (by omega) (by omega)).2.2 hbd)
  case tits => exact absurd rfl ht'
  case reeG2 m => exact absurd hc' (by norm_num)
  case reeF4 m => have : 1 ≤ m := hs; omega
  all_goals rename_i q; have := q.exponent_pos; omega

theorem ord5' : orderOf (2 : ZMod 5) = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

theorem iii_no_small : III_no_small := by
  intro hO T _ u hu h8 hd
  have small : ∀ M : ℕ, M.primeFactors ⊆ {2, 3, 5, 7} → M ≠ 0 → ¬ u ∣ M := by
    intro M hM h0 h
    have h1 := hM (Nat.mem_primeFactors.2 ⟨hu, h, h0⟩)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · rw [show (2 : ZMod 2) = 0 by decide, orderOf_zero] at h8; omega
    · have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one two_sq_three); omega
    · rw [ord5'] at h8; omega
    · rw [ord_seven] at h8; omega
  have pf : ∀ M ∈ [60, 360, 20160, 168, 6048], M.primeFactors ⊆ {2, 3, 5, 7} := by
    intro M hM r hr
    have hr' := Nat.mem_primeFactors.1 hr
    have h1 : M ∣ 2 ^ 10 * 3 ^ 10 * 5 ^ 10 * 7 ^ 10 :=
      (by decide +kernel : ∀ M ∈ [60, 360, 20160, 168, 6048], M ∣ 2 ^ 10 * 3 ^ 10 * 5 ^ 10 * 7 ^ 10) M hM
    have h2 := hr'.2.1.trans h1
    simp only [mem_insert, mem_singleton]
    have p : ∀ s : ℕ, s.Prime → r ∣ s ^ 10 → r = s := fun s hs h ↦
      (Nat.prime_dvd_prime_iff_eq hr'.1 hs).1 (hr'.1.dvd_of_dvd_pow h)
    rcases hr'.1.dvd_mul.1 h2 with h2 | h2
    · rcases hr'.1.dvd_mul.1 h2 with h2 | h2
      · rcases hr'.1.dvd_mul.1 h2 with h2 | h2
        · exact .inl (p 2 (by norm_num) h2)
        · exact .inr (.inl (p 3 (by norm_num) h2))
      · exact .inr (.inr (.inl (p 5 (by norm_num) h2)))
    · exact .inr (.inr (.inr (p 7 (by norm_num) h2)))
  constructor
  · rintro n hn ⟨e⟩
    have hc : Nat.card T = n.factorial / 2 := by
      rw [Nat.card_congr e.toEquiv, card_Alt n (by omega)]
    rw [hc] at hd
    rcases hn with rfl | rfl | rfl
    · exact small 60 (pf 60 (by decide)) (by norm_num) hd
    · exact small 360 (pf 360 (by decide)) (by norm_num) hd
    · exact small 20160 (pf 20160 (by decide)) (by norm_num) hd
  · rintro d q hdq ⟨e⟩
    have hc : Nat.card T = lieOrder d.val := by rw [← hO d, Nat.card_congr e.toEquiv]
    rw [hc] at hd
    rcases hdq with ⟨h, hq⟩ | ⟨h, hq⟩ <;> rw [h] at hd <;>
      simp only [lieOrder, inndiagOrder, diagNumber, hq] at hd
    · refine small 168 (pf 168 (by decide)) (by norm_num) ?_
      convert hd using 1; decide +kernel
    · refine small 6048 (pf 6048 (by decide)) (by norm_num) ?_
      convert hd using 1; decide +kernel

end Kourovka.Blueprint
