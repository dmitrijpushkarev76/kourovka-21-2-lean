import KourovkaLean.Blueprint.T1
import KourovkaLean.Blueprint.TextB
import KourovkaLean.TrackC.Upper
import KourovkaLean.TrackA.AltLieNumbers
import KourovkaLean.TrackA.AltOut

/-!
# Orders of the groups of Lie type: `Lie_charPart`, `Lie_cube`, `Lie_oddOut`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `inndiagOrder_form` for the whole standard range (it is stated for valid indices). -/
theorem form (d : LieTypeIndex) (hd : d.InStandardRange) :
    ∃ R : ℕ, inndiagOrder d = d.characteristic ^ (d.fieldExponent * lieN d) * R ∧
      ¬ d.characteristic ∣ R ∧ diagNumber d ∣ R ∧ ¬ d.characteristic ∣ diagNumber d := by
  by_cases hdup : d.IsDuplicateRepresentative
  swap
  · exact inndiagOrder_form d ⟨hd, hdup⟩
  have prod : ∀ {r : ℕ} (s : Finset ℕ) (f : ℕ → ℕ), r.Prime → (∀ i ∈ s, ¬ r ∣ f i) →
      ¬ r ∣ ∏ i ∈ s, f i := by
    intro r s f h hf hd
    obtain ⟨i, hi, h'⟩ := (h.prime.dvd_finsetProd_iff f).1 hd
    exact hf i hi h'
  have card : ∀ q : PrimePower, q.p ∣ q.card ∧ 0 < q.card ∧ q.p.Prime := fun q ↦
    ⟨by rw [q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne',
      by rw [q.card_def]; exact pow_pos q.prime_p.pos _, q.prime_p⟩
  have sq1 : ∀ Q : ℕ, Q - 1 ∣ Q ^ 2 - 1 := fun Q ↦ by simpa using Nat.sub_dvd_pow_sub_pow Q 1 2
  have gm : ∀ {r Q a : ℕ}, r.Prime → r ∣ Q → 0 < Q → ¬ r ∣ Nat.gcd a (Q - 1) := fun h h1 h2 h3 ↦
    not_dvd_pow_sub_one h h1 h2 one_ne_zero (by simpa using h3.trans (Nat.gcd_dvd_right _ _))
  have pw : ∀ (q : PrimePower) (N : ℕ), q.card ^ N = q.p ^ (q.exponent * N) := fun q N ↦ by
    rw [q.card_def, pow_mul]
  rw [LieTypeIndex.inStandardRange_iff] at hd
  rw [LieTypeIndex.isDuplicateRepresentative_iff] at hdup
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
  | B n q =>
    obtain ⟨c1, c2, c3⟩ := card q
    refine ⟨∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1), ?_, ?_, ?_, ?_⟩
    · simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, pw]
    · simp only [LieTypeIndex.characteristic_B]
      exact prod _ _ c3 fun i hi ↦ not_dvd_pow_sub_one c3 c1 c2 (by rw [mem_Icc] at hi; omega)
    · exact ((Nat.gcd_dvd_right _ _).trans (sq1 _)).trans
        (dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1) (mem_Icc.2 ⟨le_rfl, by omega⟩))
    · exact gm c3 c1 c2
  | _ => exact absurd hdup id

theorem diag_pos (d : LieTypeIndex) : 0 < diagNumber d := by
  have := lieOut_pos d
  unfold lieOut at this
  exact Nat.pos_of_ne_zero fun h ↦ by rw [h] at this; simp at this

theorem order_form (d : LieTypeIndex) (hd : d.InStandardRange) :
    ∃ m : ℕ, lieOrder d = d.characteristic ^ (d.fieldExponent * lieN d) * m ∧
      ¬ d.characteristic ∣ m := by
  obtain ⟨R, h1, h2, h3, h4⟩ := form d hd
  refine ⟨R / diagNumber d, ?_, fun h ↦ h2 (h.trans (Nat.div_dvd_of_dvd h3))⟩
  rw [lieOrder, h1, Nat.mul_div_assoc _ h3]

theorem order_pos (d : LieTypeIndex) (hd : d.InStandardRange) : 0 < lieOrder d := by
  obtain ⟨m, h1, h2⟩ := order_form d hd
  rw [h1]
  refine Nat.mul_pos (pow_pos d.characteristic_prime.pos _) (Nat.pos_of_ne_zero ?_)
  rintro rfl; exact h2 (dvd_zero _)

theorem order_mul_diag (d : LieTypeIndex) (hd : d.InStandardRange) :
    lieOrder d * diagNumber d = inndiagOrder d := by
  obtain ⟨R, r1, -, r3, -⟩ := form d hd
  rw [lieOrder, Nat.div_mul_cancel (by rw [r1]; exact r3.mul_left _)]

theorem rPart_of_form {r N M m : ℕ} (hr : r.Prime) (h : N = r ^ M * m) (hm : ¬ r ∣ m) :
    rPart r N = r ^ M := by
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  rw [rPart, h, Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) h0, add_apply,
    hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem rPart_char (d : LieTypeIndex) (hd : d.InStandardRange) :
    rPart d.characteristic (lieOrder d) = d.characteristic ^ (d.fieldExponent * lieN d) := by
  obtain ⟨m, h1, h2⟩ := order_form d hd
  exact rPart_of_form d.characteristic_prime h1 h2

theorem topM_eq (d : LieTypeIndex) (h : d ≠ .tits) : topM d = lieN d := by
  cases d <;> first | rfl | exact absurd rfl h

theorem lie_charPart : Lie_charPart := by
  intro d hd ht
  rw [rPart_char d hd, LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul, topM_eq d ht]

/-! ### `|T| < |T|_r^3` -/

theorem succ_le_pow {Q : ℕ} (hQ : 2 ≤ Q) {i : ℕ} (hi : 1 ≤ i) : Q ^ i + 1 ≤ Q ^ (i + 1) := by
  have : Q ^ 1 ≤ Q ^ i := Nat.pow_le_pow_right (by omega) hi
  rw [pow_one] at this
  rw [pow_succ]; nlinarith

/-- The cofactor of the characteristic part is `< Q^{2N}`. -/
theorem inndiag_lt_cube (d : LieTypeIndex) (hd : d.InStandardRange) (ht : d ≠ .tits) :
    inndiagOrder d < d.fieldOrder ^ (3 * lieN d) := by
  have hQ0 := d.one_lt_fieldOrder
  -- a product of factors
  have key : ∀ (Q N a R : ℕ), 1 < Q → R < Q ^ a → a ≤ 2 * N → Q ^ N * R < Q ^ (3 * N) := by
    intro Q N a R hQ h1 h2
    calc Q ^ N * R < Q ^ N * Q ^ a := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = Q ^ (N + a) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hs : ∀ (Q i : ℕ), 1 < Q → Q ^ i - 1 < Q ^ i := fun Q i hQ ↦
    Nat.sub_lt (by positivity) one_pos
  have hs' : ∀ (Q i : ℕ), Q ^ i - 1 ≤ Q ^ i := fun Q i ↦ Nat.sub_le _ _
  have mlt : ∀ {a b c d : ℕ}, a < c → b ≤ d → 0 < d → a * b < c * d := fun h1 h2 h3 ↦
    Nat.mul_lt_mul_of_lt_of_le h1 h2 h3
  have hB : ∀ (Q k : ℕ), ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) ≤ Q ^ (k * (k + 1)) := fun Q k ↦ by
    rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ hs' _ _
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.fieldOrder_A] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_A, lieN]
    have h1 : ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) < q.card ^ ∑ i ∈ Icc 2 (n + 1), i := by
      rw [← prod_pow_eq_pow_sum]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i hi ↦ hs _ _ hQ0)
        ⟨2, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
      have := Nat.one_lt_pow (n := i) (by have := (mem_Icc.1 hi).1; omega) hQ0
      omega
    have h2 := sum_Icc_two n
    have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    refine key _ _ _ _ hQ0 h1 ?_
    have h6 : 1 ≤ n := hd.1
    nlinarith
  | twistedA n q =>
    simp only [LieTypeIndex.fieldOrder_twistedA] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedA, lieN]
    have h6 : 2 ≤ n := hd.1
    have h2 : 2 ∈ Icc 2 (n + 1) := mem_Icc.2 ⟨le_rfl, by omega⟩
    have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have e2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := by simp [twistedFactor]
    have h4 : ∏ i ∈ (Icc 2 (n + 1)).erase 2, twistedFactor q.card i ≤
        q.card ^ ∑ i ∈ (Icc 2 (n + 1)).erase 2, (i + 1) := by
      refine prod_pow_le _ _ _ fun i hi ↦ ?_
      have hi2 := (mem_Icc.1 (mem_erase.1 hi).2).1
      unfold twistedFactor
      split_ifs
      · exact (hs' _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      · exact succ_le_pow hQ0 (by omega)
    have h5 : ∑ i ∈ (Icc 2 (n + 1)).erase 2, (i + 1) + 3 = ∑ i ∈ Icc 2 (n + 1), (i + 1) :=
      sum_erase_add _ _ h2
    have h8 : ∑ i ∈ Icc 2 (n + 1), (i + 1) = ∑ i ∈ Icc 2 (n + 1), i + n := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        show n + 1 + 1 - 2 = n by omega]
    rw [h8] at h5
    have h7 := sum_Icc_two n
    refine key _ _ (2 + ∑ i ∈ (Icc 2 (n + 1)).erase 2, (i + 1)) _ hQ0 ?_ ?_
    · rw [← mul_prod_erase _ _ h2, e2, pow_add]
      exact mlt (hs _ _ hQ0) h4 (by positivity)
    · rcases Nat.lt_or_ge n 3 with h9 | h9
      · obtain rfl : n = 2 := by omega
        omega
      · nlinarith
  | B n q | C n q =>
    simp only [LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, lieN]
    have h6 : 2 ≤ n := by omega
    have h1 : ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1) < q.card ^ (n * (n + 1)) := by
      rw [← sum_Icc_two_mul, ← prod_pow_eq_pow_sum]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i hi ↦ hs _ _ hQ0)
        ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
      have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) hQ0
      omega
    exact key _ _ _ _ hQ0 h1 (by nlinarith)
  | D n q =>
    simp only [LieTypeIndex.fieldOrder_D] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_D, lieN]
    have h6 : 4 ≤ n := hd
    rw [mul_assoc]
    refine key _ _ (n + (n - 1) * (n - 1 + 1)) _ hQ0 ?_ ?_
    · rw [pow_add]; exact mlt (hs _ _ hQ0) (hB _ _) (by positivity)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | twistedD n q =>
    simp only [LieTypeIndex.fieldOrder_twistedD] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedD, lieN]
    have h6 : 4 ≤ n := hd
    rw [mul_assoc]
    refine key _ _ (n + 2 + (n - 1) * (n - 1 + 1)) _ hQ0 ?_ ?_
    · rw [pow_add]
      refine mlt ((succ_le_pow hQ0 (by omega)).trans_lt (Nat.pow_lt_pow_right hQ0 (by omega)))
        (hB _ _) (by positivity)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | E6 q =>
    simp only [LieTypeIndex.fieldOrder_E6] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E6, lieN]
    refine key _ _ (2 + 5 + 6 + 8 + 9 + 12) _ hQ0 ?_ (by norm_num)
    simp only [pow_add]
    iterate 5 refine mlt ?_ (hs' _ _) (by positivity)
    exact hs _ _ hQ0
  | twistedE6 q =>
    simp only [LieTypeIndex.fieldOrder_twistedE6] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedE6, lieN]
    refine key _ _ (2 + (5 + 1) + 6 + 8 + (9 + 1) + 12) _ hQ0 ?_ (by norm_num)
    have e : q.card ^ (2 + (5 + 1) + 6 + 8 + (9 + 1) + 12) = q.card ^ 2 * q.card ^ (5 + 1) *
        q.card ^ 6 * q.card ^ 8 * q.card ^ (9 + 1) * q.card ^ 12 := by ring
    rw [e]
    refine mlt (mlt (mlt (mlt (mlt (hs _ _ hQ0) ?_ ?_) (hs' _ _) ?_) (hs' _ _) ?_) ?_ ?_) (hs' _ _) ?_
    all_goals first | exact succ_le_pow hQ0 (by norm_num) | positivity
  | E7 q =>
    simp only [LieTypeIndex.fieldOrder_E7] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E7, lieN]
    refine key _ _ (2 + 6 + 8 + 10 + 12 + 14 + 18) _ hQ0 ?_ (by norm_num)
    simp only [pow_add]
    iterate 6 refine mlt ?_ (hs' _ _) (by positivity)
    exact hs _ _ hQ0
  | E8 q =>
    simp only [LieTypeIndex.fieldOrder_E8] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E8, lieN]
    refine key _ _ (2 + 8 + 12 + 14 + 18 + 20 + 24 + 30) _ hQ0 ?_ (by norm_num)
    simp only [pow_add]
    iterate 7 refine mlt ?_ (hs' _ _) (by positivity)
    exact hs _ _ hQ0
  | F4 q =>
    simp only [LieTypeIndex.fieldOrder_F4] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_F4, lieN]
    refine key _ _ (2 + 6 + 8 + 12) _ hQ0 ?_ (by norm_num)
    simp only [pow_add]
    iterate 3 refine mlt ?_ (hs' _ _) (by positivity)
    exact hs _ _ hQ0
  | G2 q =>
    simp only [LieTypeIndex.fieldOrder_G2] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_G2, lieN]
    refine key _ _ (2 + 6) _ hQ0 ?_ (by norm_num)
    simp only [pow_add]
    exact mlt (hs _ _ hQ0) (hs' _ _) (by positivity)
  | trialityD4 q =>
    simp only [LieTypeIndex.fieldOrder_trialityD4] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_trialityD4, lieN]
    refine key _ _ (10 + 6 + 2) _ hQ0 ?_ (by norm_num)
    have h1 : q.card ^ 8 + q.card ^ 4 + 1 < q.card ^ 10 := by
      have h2 := succ_le_pow (i := 4) hQ0 (by norm_num)
      have h3 : q.card ^ (4 + 1) ≤ q.card ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h4 : q.card ^ 10 = q.card ^ 8 * (q.card * q.card) := by ring
      have h5 := Nat.mul_le_mul_left (q.card ^ 8) (Nat.mul_le_mul hQ0 hQ0)
      have h6 : 0 < q.card ^ 8 := by positivity
      rw [h4]; omega
    have e : q.card ^ (10 + 6 + 2) = q.card ^ 10 * q.card ^ 6 * q.card ^ 2 := by ring
    rw [e]
    exact mlt (mlt h1 (hs' _ _) (by positivity)) (hs' _ _) (by positivity)
  | suzuki m =>
    simp only [LieTypeIndex.fieldOrder_suzuki] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_suzuki, lieN]
    generalize 2 ^ (2 * m + 1) = Q at hQ0 ⊢
    refine key _ _ (1 + (2 + 1)) _ hQ0 ?_ (by norm_num)
    have e : Q ^ (1 + (2 + 1)) = Q * Q ^ (2 + 1) := by ring
    rw [mul_comm, e]
    exact mlt (Nat.sub_lt (by omega) one_pos) (succ_le_pow hQ0 (by norm_num)) (by positivity)
  | reeG2 m =>
    simp only [LieTypeIndex.fieldOrder_reeG2] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_reeG2, lieN]
    generalize 3 ^ (2 * m + 1) = Q at hQ0 ⊢
    refine key _ _ (1 + (3 + 1)) _ hQ0 ?_ (by norm_num)
    have e : Q ^ (1 + (3 + 1)) = Q * Q ^ (3 + 1) := by ring
    rw [mul_comm, e]
    exact mlt (Nat.sub_lt (by omega) one_pos) (succ_le_pow hQ0 (by norm_num)) (by positivity)
  | reeF4 m =>
    simp only [LieTypeIndex.fieldOrder_reeF4] at hQ0
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_reeF4, lieN]
    generalize 2 ^ (2 * m + 1) = Q at hQ0 ⊢
    refine key _ _ (1 + ((6 + 1) + 4 + (3 + 1))) _ hQ0 ?_ (by norm_num)
    have e : Q ^ (1 + ((6 + 1) + 4 + (3 + 1))) = Q * (Q ^ (6 + 1) * Q ^ 4 * Q ^ (3 + 1)) := by ring
    rw [mul_comm, e]
    exact mlt (Nat.sub_lt (by omega) one_pos) (Nat.mul_le_mul (Nat.mul_le_mul
      (succ_le_pow hQ0 (by norm_num)) (hs' _ _)) (succ_le_pow hQ0 (by norm_num))) (by positivity)
  | tits => exact absurd rfl ht

theorem lie_cube : Lie_cube := by
  intro d hd
  rw [rPart_char d hd, ← pow_mul]
  by_cases ht : d = .tits
  · subst ht
    simp only [lieOrder, inndiagOrder, diagNumber, LieTypeIndex.characteristic_tits,
      LieTypeIndex.fieldExponent_tits, lieN]
    norm_num
  · refine (Nat.div_le_self _ _).trans_lt ((inndiag_lt_cube d hd ht).trans_le ?_)
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul]
    exact Nat.pow_le_pow_right d.characteristic_prime.pos (le_of_eq (by ring))

/-! ### The odd part of `|Out T|` -/

/-- The odd part. -/
def oc (n : ℕ) : ℕ := n / rPart 2 n

theorem oc_mul (a b : ℕ) : oc (a * b) = oc a * oc b := Nat.ordCompl_mul a b 2

theorem oc_le (n : ℕ) : oc n ≤ n := Nat.div_le_self _ _

theorem oc_of {n k m : ℕ} (h : n = 2 ^ k * m) (hm : ¬ 2 ∣ m) : oc n = m := by
  rw [oc, rPart_of_form Nat.prime_two h hm, h, Nat.mul_div_cancel_left _ (by positivity)]

theorem oc_one : oc 1 = 1 := oc_of (k := 0) (by norm_num) (by norm_num)
theorem oc_two : oc 2 = 1 := oc_of (k := 1) (by norm_num) (by norm_num)
theorem oc_four : oc 4 = 1 := oc_of (k := 2) (by norm_num) (by norm_num)
theorem oc_six : oc 6 = 3 := oc_of (k := 1) (by norm_num) (by norm_num)

theorem oc_gcd_two (b : ℕ) : oc (Nat.gcd 2 b) = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_left 2 b) with h | h <;> rw [h]
  · exact oc_one
  · exact oc_two

theorem oc_gcd_four (b : ℕ) : oc (Nat.gcd 4 b) = 1 := by
  obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (Nat.gcd_dvd_left 4 b)
  rw [show Nat.gcd 4 b = 2 ^ k from h]
  exact oc_of (k := k) (by ring) (by norm_num)

theorem oc_out_le (d : LieTypeIndex) (hd : d.InStandardRange) :
    oc (lieOut d) ≤ d.fieldExponent * lieN d := by
  have g1 : ∀ a b : ℕ, 0 < a → oc (Nat.gcd a b) ≤ a := fun a b h ↦
    (oc_le _).trans (Nat.gcd_le_left b h)
  have key : ∀ z f g N e : ℕ, oc z * oc g * oc f ≤ e * N → oc (z * f * g) ≤ e * N :=
    fun z f g N e h ↦ by rw [oc_mul, oc_mul]; linarith [mul_right_comm (oc z) (oc f) (oc g)]
  have fin : ∀ x y f N : ℕ, x ≤ N → y ≤ f → x * y ≤ f * N := fun x y f N h1 h2 ↦ by
    rw [mul_comm f]; exact Nat.mul_le_mul h1 h2
  have t2 : ∀ f : ℕ, oc (2 * f) ≤ f := fun f ↦ by rw [oc_mul, oc_two, one_mul]; exact oc_le f
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_A]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    have h6 : 1 ≤ n := hd.1
    split_ifs with h
    · subst h; rw [oc_gcd_two, oc_one]
    · have h1 := g1 (n + 1) (q.card - 1) (by omega)
      rw [oc_two, mul_one]
      refine h1.trans ?_
      rw [Nat.le_div_iff_mul_le two_pos, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  | twistedA n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedA]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (t2 _))
    have h6 : 2 ≤ n := hd.1
    have h1 := g1 (n + 1) (q.card + 1) (by omega)
    rw [oc_one, mul_one]
    refine h1.trans ?_
    rw [Nat.le_div_iff_mul_le two_pos, mul_comm]; exact Nat.mul_le_mul_right _ h6
  | B n q | C n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.fieldExponent_C]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    have h6 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [oc_gcd_two, one_mul]
    (try split_ifs) <;> simpa only [oc_two, oc_one] using h6
  | D n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_D]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    have h6 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hd (by omega)
    rw [oc_gcd_four, one_mul]
    split_ifs <;> simp only [oc_two, oc_six] <;> omega
  | twistedD n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedD]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (t2 _))
    have h6 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hd (by omega)
    rw [oc_gcd_four, one_mul, oc_one]; omega
  | E6 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_E6]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    rw [oc_two, mul_one]; exact (g1 _ _ (by norm_num)).trans (by norm_num)
  | twistedE6 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedE6]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (t2 _))
    rw [oc_one, mul_one]; exact (g1 _ _ (by norm_num)).trans (by norm_num)
  | E7 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_E7]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    rw [oc_gcd_two, oc_one]; norm_num
  | E8 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_E8]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    rw [oc_one]; norm_num
  | F4 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_F4]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    split_ifs <;> simp only [oc_two, oc_one] <;> norm_num
  | G2 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_G2]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    split_ifs <;> simp only [oc_two, oc_one] <;> norm_num
  | trialityD4 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_trialityD4]
    refine key _ _ _ _ _ ?_
    have := oc_le (3 * q.exponent)
    rw [oc_one]; omega
  | suzuki m | reeG2 m | reeF4 m =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_suzuki,
      LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    rw [oc_one]; norm_num
  | tits =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_tits]
    refine key _ _ _ _ _ (fin _ _ _ _ ?_ (oc_le _))
    rw [oc_one, oc_two]; norm_num

theorem lie_oddOut : Lie_oddOut := by
  intro d hd
  rw [rPart_char d hd]
  exact Nat.pow_le_pow_right d.characteristic_prime.pos (oc_out_le d hd)

end Kourovka.Blueprint.TD
