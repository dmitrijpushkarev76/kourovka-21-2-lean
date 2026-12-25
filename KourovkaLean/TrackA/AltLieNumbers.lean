import KourovkaLean.TrackA.AltBasics
import Mathlib.Algebra.BigOperators.Associated

/-!
# Vol. II, Part II, 2.1: the characteristic part of the orders of the groups of Lie type
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

theorem not_dvd_pow_sub_one {r Q i : ℕ} (hr : r.Prime) (hQ : r ∣ Q) (h0 : 0 < Q) (hi : i ≠ 0) :
    ¬ r ∣ Q ^ i - 1 := by
  intro h
  have h1 : r ∣ Q ^ i := dvd_pow hQ hi
  have h2 : r ∣ Q ^ i - (Q ^ i - 1) := Nat.dvd_sub h1 h
  have h3 : 0 < Q ^ i := pow_pos h0 i
  rw [show Q ^ i - (Q ^ i - 1) = 1 by omega] at h2
  exact hr.ne_one (Nat.dvd_one.1 h2)

theorem not_dvd_pow_add_one {r Q i : ℕ} (hr : r.Prime) (hQ : r ∣ Q) (hi : i ≠ 0) :
    ¬ r ∣ Q ^ i + 1 := by
  intro h
  exact hr.ne_one (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow hQ hi)).1 h))

/-- `|Inndiag|` as the characteristic part times a cofactor. -/
theorem inndiagOrder_form (d : LieTypeIndex) (hd : d.Valid) :
    ∃ R : ℕ, inndiagOrder d = d.characteristic ^ (d.fieldExponent * lieN d) * R ∧
      ¬ d.characteristic ∣ R ∧ diagNumber d ∣ R ∧ ¬ d.characteristic ∣ diagNumber d := by
  have hr := d.characteristic_prime
  have hs := hd.1
  have mul : ∀ {r a b : ℕ}, r.Prime → ¬ r ∣ a → ¬ r ∣ b → ¬ r ∣ a * b :=
    fun h ha hb hab ↦ (h.dvd_mul.1 hab).elim ha hb
  have prod : ∀ {r : ℕ} (s : Finset ℕ) (f : ℕ → ℕ), r.Prime → (∀ i ∈ s, ¬ r ∣ f i) →
      ¬ r ∣ ∏ i ∈ s, f i := by
    intro r s f h hf hd
    obtain ⟨i, hi, h'⟩ := (h.prime.dvd_finsetProd_iff f).1 hd
    exact hf i hi h'
  have card : ∀ q : PrimePower, q.p ∣ q.card ∧ 0 < q.card ∧ q.p.Prime := fun q ↦
    ⟨by rw [q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne',
      by rw [q.card_def]; exact pow_pos q.prime_p.pos _, q.prime_p⟩
  have sq1 : ∀ Q : ℕ, Q - 1 ∣ Q ^ 2 - 1 := fun Q ↦ by simpa using Nat.sub_dvd_pow_sub_pow Q 1 2
  have sq2 : ∀ Q : ℕ, Q + 1 ∣ Q ^ 2 - 1 := fun Q ↦ ⟨Q - 1, by
    simpa using Nat.sq_sub_sq Q 1⟩
  have gm : ∀ {r Q a : ℕ}, r.Prime → r ∣ Q → 0 < Q → ¬ r ∣ Nat.gcd a (Q - 1) := fun h h1 h2 h3 ↦
    not_dvd_pow_sub_one h h1 h2 one_ne_zero (by simpa using h3.trans (Nat.gcd_dvd_right _ _))
  have gp : ∀ {r Q a : ℕ}, r.Prime → r ∣ Q → ¬ r ∣ Nat.gcd a (Q + 1) := fun h h1 h3 ↦
    not_dvd_pow_add_one h h1 one_ne_zero (by simpa using h3.trans (Nat.gcd_dvd_right _ _))
  have pw : ∀ (q : PrimePower) (N : ℕ), q.card ^ N = q.p ^ (q.exponent * N) := fun q N ↦ by
    rw [q.card_def, pow_mul]
  rw [LieTypeIndex.inStandardRange_iff] at hs
  cases d with
  | A n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1), ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A,
        pw]
    · rw [LieTypeIndex.characteristic_A]
      exact prod _ _ c3 fun i hi ↦ not_dvd_pow_sub_one c3 c1 c2 (by rw [mem_Icc] at hi; omega)
    · exact ((Nat.gcd_dvd_right _ _).trans (sq1 _)).trans
        (dvd_prod_of_mem (fun i ↦ q.card ^ i - 1) (mem_Icc.2 ⟨le_rfl, by omega⟩))
    · exact gm c3 c1 c2
  | twistedA n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i, ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_twistedA,
        LieTypeIndex.fieldExponent_twistedA, pw]
    · rw [LieTypeIndex.characteristic_twistedA]
      refine prod _ _ c3 fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by rw [mem_Icc] at hi; omega
      unfold twistedFactor
      split_ifs
      · exact not_dvd_pow_sub_one c3 c1 c2 hi0
      · exact not_dvd_pow_add_one c3 c1 hi0
    · have h2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := by simp [twistedFactor]
      exact ((Nat.gcd_dvd_right _ _).trans (h2 ▸ sq2 _)).trans
        (dvd_prod_of_mem (twistedFactor q.card) (mem_Icc.2 ⟨le_rfl, by omega⟩))
    · exact gp c3 c1
  | B n q | C n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1), ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
        LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, pw]
    · simp only [LieTypeIndex.characteristic_B, LieTypeIndex.characteristic_C]
      exact prod _ _ c3 fun i hi ↦ not_dvd_pow_sub_one c3 c1 c2 (by rw [mem_Icc] at hi; omega)
    · exact ((Nat.gcd_dvd_right _ _).trans (sq1 _)).trans
        (dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1) (mem_Icc.2 ⟨le_rfl, by omega⟩))
    · exact gm c3 c1 c2
  | D n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1), ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D,
        pw,
        mul_assoc]
    · rw [LieTypeIndex.characteristic_D]
      exact mul c3 (not_dvd_pow_sub_one c3 c1 c2 (by omega)) (prod _ _ c3 fun i hi ↦
        not_dvd_pow_sub_one c3 c1 c2 (by rw [mem_Icc] at hi; omega))
    · exact (Nat.gcd_dvd_right _ _).mul_right _
    · exact gm c3 (dvd_pow c1 (by omega)) (pow_pos c2 _)
  | twistedD n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1), ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_twistedD,
        LieTypeIndex.fieldExponent_twistedD, pw, mul_assoc]
    · rw [LieTypeIndex.characteristic_twistedD]
      exact mul c3 (not_dvd_pow_add_one c3 c1 (by omega)) (prod _ _ c3 fun i hi ↦
        not_dvd_pow_sub_one c3 c1 c2 (by rw [mem_Icc] at hi; omega))
    · exact (Nat.gcd_dvd_right _ _).mul_right _
    · exact gp c3 (dvd_pow c1 (by omega))
  | E6 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 9 - 1) * (q.card ^ 12 - 1), ?_, ?_, by
      simp only [mul_assoc]; exact ((Nat.gcd_dvd_right _ _).trans (sq1 _)).mul_right _, gm c3 c1 c2⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E6,
        LieTypeIndex.fieldExponent_E6, pw]
    · rw [LieTypeIndex.characteristic_E6]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | twistedE6 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 9 + 1) * (q.card ^ 12 - 1), ?_, ?_, by
      simp only [mul_assoc]; exact ((Nat.gcd_dvd_right _ _).trans (sq2 _)).mul_right _, gp c3 c1⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_twistedE6,
        LieTypeIndex.fieldExponent_twistedE6, pw]
    · rw [LieTypeIndex.characteristic_twistedE6]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | E7 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 10 - 1) *
      (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1), ?_, ?_, by
      simp only [mul_assoc]; exact ((Nat.gcd_dvd_right _ _).trans (sq1 _)).mul_right _, gm c3 c1 c2⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E7,
        LieTypeIndex.fieldExponent_E7, pw]
    · rw [LieTypeIndex.characteristic_E7]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | E8 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) *
      (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) * (q.card ^ 30 - 1), ?_, ?_, one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E8,
        LieTypeIndex.fieldExponent_E8, pw]
    · rw [LieTypeIndex.characteristic_E8]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | F4 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1), ?_, ?_, one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_F4,
        LieTypeIndex.fieldExponent_F4, pw]
    · rw [LieTypeIndex.characteristic_F4]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | G2 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 2 - 1) * (q.card ^ 6 - 1), ?_, ?_, one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_G2,
        LieTypeIndex.fieldExponent_G2, pw]
    · rw [LieTypeIndex.characteristic_G2]
      repeat' refine mul c3 ?_ ?_
      all_goals first
        | exact not_dvd_pow_sub_one c3 c1 c2 (by norm_num)
        | exact not_dvd_pow_add_one c3 c1 (by norm_num)
  | trialityD4 q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨(q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 6 - 1) * (q.card ^ 2 - 1), ?_, ?_,
      one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E6,
        LieTypeIndex.characteristic_twistedE6, LieTypeIndex.characteristic_E7,
        LieTypeIndex.characteristic_E8, LieTypeIndex.characteristic_F4,
        LieTypeIndex.characteristic_G2, LieTypeIndex.characteristic_trialityD4,
        LieTypeIndex.characteristic_suzuki, LieTypeIndex.characteristic_reeG2,
        LieTypeIndex.characteristic_reeF4, LieTypeIndex.characteristic_tits,
        LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
        LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8,
        LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
        LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
        LieTypeIndex.fieldExponent_tits, pw]
    · simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.characteristic_twistedE6,
        LieTypeIndex.characteristic_E7, LieTypeIndex.characteristic_E8,
        LieTypeIndex.characteristic_F4, LieTypeIndex.characteristic_G2,
        LieTypeIndex.characteristic_trialityD4, LieTypeIndex.characteristic_suzuki,
        LieTypeIndex.characteristic_reeG2, LieTypeIndex.characteristic_reeF4,
        LieTypeIndex.characteristic_tits]
      refine mul c3 (mul c3 ?_ (not_dvd_pow_sub_one c3 c1 c2 (by norm_num)))
        (not_dvd_pow_sub_one c3 c1 c2 (by norm_num))
      intro h
      exact c3.ne_one (Nat.dvd_one.1 ((Nat.dvd_add_right
        (dvd_add (dvd_pow c1 (by norm_num)) (dvd_pow c1 (by norm_num)))).1 h))
  | suzuki m =>
    have c1 : 2 ∣ 2 ^ (2 * m + 1) := dvd_pow_self _ (by omega)
    refine ⟨((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1), ?_, ?_, one_dvd _,
      fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E6,
        LieTypeIndex.characteristic_twistedE6, LieTypeIndex.characteristic_E7,
        LieTypeIndex.characteristic_E8, LieTypeIndex.characteristic_F4,
        LieTypeIndex.characteristic_G2, LieTypeIndex.characteristic_trialityD4,
        LieTypeIndex.characteristic_suzuki, LieTypeIndex.characteristic_reeG2,
        LieTypeIndex.characteristic_reeF4, LieTypeIndex.characteristic_tits,
        LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
        LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8,
        LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
        LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
        LieTypeIndex.fieldExponent_tits, pow_mul]
    · simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.characteristic_twistedE6,
        LieTypeIndex.characteristic_E7, LieTypeIndex.characteristic_E8,
        LieTypeIndex.characteristic_F4, LieTypeIndex.characteristic_G2,
        LieTypeIndex.characteristic_trialityD4, LieTypeIndex.characteristic_suzuki,
        LieTypeIndex.characteristic_reeG2, LieTypeIndex.characteristic_reeF4,
        LieTypeIndex.characteristic_tits]
      exact mul Nat.prime_two (not_dvd_pow_add_one Nat.prime_two c1 (by norm_num))
        (not_dvd_pow_sub_one Nat.prime_two dvd_rfl two_pos (by omega))
  | reeG2 m =>
    have c1 : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self _ (by omega)
    refine ⟨((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1), ?_, ?_, one_dvd _,
      fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E6,
        LieTypeIndex.characteristic_twistedE6, LieTypeIndex.characteristic_E7,
        LieTypeIndex.characteristic_E8, LieTypeIndex.characteristic_F4,
        LieTypeIndex.characteristic_G2, LieTypeIndex.characteristic_trialityD4,
        LieTypeIndex.characteristic_suzuki, LieTypeIndex.characteristic_reeG2,
        LieTypeIndex.characteristic_reeF4, LieTypeIndex.characteristic_tits,
        LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
        LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8,
        LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
        LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
        LieTypeIndex.fieldExponent_tits, pow_mul]
    · simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.characteristic_twistedE6,
        LieTypeIndex.characteristic_E7, LieTypeIndex.characteristic_E8,
        LieTypeIndex.characteristic_F4, LieTypeIndex.characteristic_G2,
        LieTypeIndex.characteristic_trialityD4, LieTypeIndex.characteristic_suzuki,
        LieTypeIndex.characteristic_reeG2, LieTypeIndex.characteristic_reeF4,
        LieTypeIndex.characteristic_tits]
      exact mul Nat.prime_three (not_dvd_pow_add_one Nat.prime_three c1 (by norm_num))
        (not_dvd_pow_sub_one Nat.prime_three dvd_rfl (by norm_num) (by omega))
  | reeF4 m =>
    have c1 : 2 ∣ 2 ^ (2 * m + 1) := dvd_pow_self _ (by omega)
    have c2 : 0 < 2 ^ (2 * m + 1) := by positivity
    refine ⟨((2 ^ (2 * m + 1)) ^ 6 + 1) * ((2 ^ (2 * m + 1)) ^ 4 - 1) * ((2 ^ (2 * m + 1)) ^ 3 +
        1) *
      (2 ^ (2 * m + 1) - 1), ?_, ?_, one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_E6,
        LieTypeIndex.characteristic_twistedE6, LieTypeIndex.characteristic_E7,
        LieTypeIndex.characteristic_E8, LieTypeIndex.characteristic_F4,
        LieTypeIndex.characteristic_G2, LieTypeIndex.characteristic_trialityD4,
        LieTypeIndex.characteristic_suzuki, LieTypeIndex.characteristic_reeG2,
        LieTypeIndex.characteristic_reeF4, LieTypeIndex.characteristic_tits,
        LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
        LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8,
        LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
        LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
        LieTypeIndex.fieldExponent_tits, pow_mul]
    · simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.characteristic_twistedE6,
        LieTypeIndex.characteristic_E7, LieTypeIndex.characteristic_E8,
        LieTypeIndex.characteristic_F4, LieTypeIndex.characteristic_G2,
        LieTypeIndex.characteristic_trialityD4, LieTypeIndex.characteristic_suzuki,
        LieTypeIndex.characteristic_reeG2, LieTypeIndex.characteristic_reeF4,
        LieTypeIndex.characteristic_tits]
      exact mul Nat.prime_two (mul Nat.prime_two (mul Nat.prime_two
        (not_dvd_pow_add_one Nat.prime_two c1 (by norm_num))
        (not_dvd_pow_sub_one Nat.prime_two c1 c2 (by norm_num)))
        (not_dvd_pow_add_one Nat.prime_two c1 (by norm_num)))
        (not_dvd_pow_sub_one Nat.prime_two dvd_rfl two_pos (by omega))
  | tits =>
    refine ⟨8775, ?_, ?_, one_dvd _, fun h ↦ hr.ne_one (Nat.dvd_one.1 h)⟩
    · simp [inndiagOrder, lieN]
    · simp

/-- `|T| = r^(aN) · m` with `r ∤ m`. -/
theorem lieOrder_form (d : LieTypeIndex) (hd : d.Valid) :
    ∃ m : ℕ, lieOrder d = d.characteristic ^ (d.fieldExponent * lieN d) * m ∧
      ¬ d.characteristic ∣ m := by
  obtain ⟨R, h1, h2, h3, h4⟩ := inndiagOrder_form d hd
  refine ⟨R / diagNumber d, ?_, fun h ↦ h2 (h.trans (Nat.div_dvd_of_dvd h3))⟩
  rw [lieOrder, h1, Nat.mul_div_assoc _ h3]

theorem lieN_eq_one_iff (d : LieTypeIndex) (hd : d.Valid) : lieN d = 1 ↔ ∃ q, d = .A 1 q := by
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  constructor
  · intro h
    cases d with
    | A n q =>
      have : n = 1 := by
        by_contra hn
        have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        simp only [lieN] at h; omega
      exact ⟨q, by rw [this]⟩
    | twistedA n q =>
      have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      simp only [lieN] at h; omega
    | B n q | C n q =>
      have : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [lieN] at h; omega
    | D n q | twistedD n q =>
      have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      simp only [lieN] at h; omega
    | _ => simp [lieN] at h
  · rintro ⟨q, rfl⟩; rfl

theorem alt_2_1 : Alt_2_1 := by
  intro d hd
  obtain ⟨m, h1, h2⟩ := lieOrder_form d hd
  have hr := d.characteristic_prime
  haveI : Fact d.characteristic.Prime := ⟨hr⟩
  have hv : padicValNat d.characteristic (lieOrder d) = d.fieldExponent * lieN d := by
    rw [h1, Nat.padicValNat_def,
      Nat.multiplicity_mul (pow_ne_zero _ hr.ne_zero) (by rintro rfl; exact h2 (dvd_zero _)),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd h2, add_zero]
  refine ⟨hv, lieN_eq_one_iff d hd, fun n hn hdv ↦ ?_⟩
  obtain ⟨a1, a2⟩ := alt_val n hn
  have h0 : n.factorial / 2 ≠ 0 := by
    have := Nat.div_mul_cancel (Nat.dvd_factorial two_pos hn)
    intro h; rw [h, zero_mul] at this; exact n.factorial_ne_zero this.symm
  have key : ∀ x : ℕ, x ≠ 0 → lieOrder d ∣ x →
      d.fieldExponent * lieN d ≤ padicValNat d.characteristic x := by
    intro x hx hdx
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hx).1
      ((Dvd.intro _ h1.symm).trans hdx)
  refine ⟨(Nat.mul_le_mul_left _ (key _ n.factorial_ne_zero
    (hdv.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos hn))))).trans (a1 _ hr), fun h ↦ ?_⟩
  have := key _ h0 hdv
  rw [h] at this
  exact this.trans a2

end Kourovka.Blueprint
