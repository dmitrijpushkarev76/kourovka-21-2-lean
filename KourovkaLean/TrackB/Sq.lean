import KourovkaLean.TrackB.Table

/-!
# Vol. II, Part III, 8b: `|T| > |T|_2²` in characteristic 2
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

set_option maxRecDepth 100000

theorem prod_ge {q : ℕ} (s : Finset ℕ) (g e : ℕ → ℕ) (h : ∀ i ∈ s, q ^ e i ≤ g i) :
    q ^ (∑ i ∈ s, e i) ≤ ∏ i ∈ s, g i := by
  rw [← prod_pow_eq_pow_sum]; exact prod_le_prod' h

theorem pow_pred_lt {q i : ℕ} (hq : 2 ≤ q) (hi : 2 ≤ i) : q ^ (i - 1) < q ^ i - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have : 2 ≤ q ^ j := (Nat.le_self_pow (by omega) 2).trans (Nat.pow_le_pow_left hq j)
  have : q ^ j * 2 ≤ q ^ j * q := Nat.mul_le_mul_left _ hq
  omega

theorem pow_pred_lt' {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) : q ^ (i - 1) < q ^ i + 1 := by
  have := Nat.pow_le_pow_right (show 0 < q by omega) (show i - 1 ≤ i by omega)
  omega

theorem sum_A (n : ℕ) : ∑ i ∈ Icc 2 (n + 1), (i - 1) = n * (n + 1) / 2 := by
  have h : 2 * ∑ i ∈ Icc 2 (n + 1), (i - 1) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.add_sub_cancel]; ring
  omega

theorem sum_B (n : ℕ) : ∑ i ∈ Icc 1 n, (2 * i - 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring

/-- `|T| > |T|_2²` from the bound for the odd part of `|Inndiag|`. -/
theorem sq_of {d : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic = 2) {Q R : ℕ}
    (hQ : Q = 2 ^ d.fieldExponent) (h : inndiagOrder d = Q ^ lieN d * R)
    (hR : Q ^ lieN d * diagNumber d < R) : rPart 2 (lieOrder d) ^ 2 < lieOrder d := by
  have h1 := rPart_char d hv
  rw [hc] at h1
  rw [h1, pow_mul, ← hQ]
  have h2 := diag_mul d hv
  refine Nat.lt_of_mul_lt_mul_right (a := diagNumber d) ?_
  rw [h2, h, sq, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hR (pow_pos (by rw [hQ]; positivity) _)

theorem mll {a b c d : ℕ} (h : a < c) (h' : b ≤ d) (hb : 0 < b) : a * b < c * d :=
  (Nat.mul_lt_mul_of_pos_right h hb).trans_le (Nat.mul_le_mul_left _ h')

theorem iii_order_gt_sq : III_order_gt_sq := by
  intro d hs hc
  by_cases hv : d.Valid
  swap
  · -- the names that the list omits
    have hd : d.IsDuplicateRepresentative := by
      by_contra h; exact hv ⟨hs, h⟩
    rw [LieTypeIndex.isDuplicateRepresentative_iff] at hd
    cases d <;> simp only at hd
    case A n q =>
      have hp : q.p = 2 := by simpa using hc
      have h2 := two_dvd_card hp
      have key : (n = 1 ∧ q.card = 4) ∨ (n = 2 ∧ q.card = 2) ∨ (n = 3 ∧ q.card = 2) := by omega
      have num : ∀ N e m : ℕ, N = 2 ^ e * m → ¬ 2 ∣ m → (2 ^ e) ^ 2 < N → rPart 2 N ^ 2 < N := by
        intro N e m h1 h2 h3; rwa [rPart_two_of_form h1 h2]
      rcases key with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        simp only [lieOrder, inndiagOrder, diagNumber, h]
      · exact num _ 2 15 (by decide +kernel) (by norm_num) (by decide +kernel)
      · exact num _ 3 21 (by decide +kernel) (by norm_num) (by decide +kernel)
      · exact num _ 6 315 (by decide +kernel) (by norm_num) (by decide +kernel)
    case B n q =>
      have hp : q.p = 2 := by simpa using hc
      have h2 := two_dvd_card hp
      omega
  have hs' := hs
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  have hdg := diag_two d hv hc
  have hm : ∀ q i : ℕ, 2 ≤ q → 2 ≤ i → q ^ (i - 1) ≤ q ^ i - 1 := fun q i h h' ↦ (pow_pred_lt h h').le
  have hB : ∀ q k : ℕ, 2 ≤ q → q ^ k ^ 2 ≤ ∏ i ∈ Icc 1 k, (q ^ (2 * i) - 1) := fun q k hq ↦ by
    rw [← sum_B]
    exact prod_ge _ _ _ fun i hi ↦ hm q (2 * i) hq (by have := (mem_Icc.1 hi).1; omega)
  cases d <;> simp only [LieTypeIndex.characteristic] at hc
  case A n q =>
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def]) rfl ?_
    have hd : diagNumber (.A n q) ≤ q.card - 1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    simp only [lieN]
    rw [← sum_A, ← mul_prod_Ioc_eq_prod_Icc (show 2 ≤ n + 1 by omega),
      ← add_sum_Ioc_eq_sum_Icc (show 2 ≤ n + 1 by omega), pow_add]
    have hY : q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) ≤ ∏ i ∈ Ioc 2 (n + 1), (q.card ^ i - 1) :=
      prod_ge _ _ _ fun i hi ↦ hm _ i hq (by have := (mem_Ioc.1 hi).1; omega)
    have hY0 : 0 < q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) := pow_pos (by omega) _
    have e := Nat.sq_sub_sq q.card 1
    rw [one_pow] at e
    calc q.card ^ (2 - 1) * q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) * diagNumber (.A n q)
        ≤ q.card ^ (2 - 1) * q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) * (q.card - 1) :=
          Nat.mul_le_mul_left _ hd
      _ = q.card * (q.card - 1) * q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) := by
          rw [show 2 - 1 = 1 by rfl, pow_one]; ring
      _ < (q.card ^ 2 - 1) * q.card ^ (∑ i ∈ Ioc 2 (n + 1), (i - 1)) := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hY0
          rw [e]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hY
  case twistedA n q =>
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def]) rfl ?_
    have hd : diagNumber (.twistedA n q) ≤ q.card + 1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    simp only [lieN]
    have hI : Ioc 2 (n + 1) = Icc 3 (n + 1) := by ext i; rw [mem_Ioc, mem_Icc]; omega
    rw [← sum_A, ← mul_prod_Ioc_eq_prod_Icc (show 2 ≤ n + 1 by omega),
      ← add_sum_Ioc_eq_sum_Icc (show 2 ≤ n + 1 by omega), hI,
      ← mul_prod_Ioc_eq_prod_Icc (show 3 ≤ n + 1 by omega),
      ← add_sum_Ioc_eq_sum_Icc (show 3 ≤ n + 1 by omega), pow_add, pow_add]
    have hY : q.card ^ (∑ i ∈ Ioc 3 (n + 1), (i - 1)) ≤ ∏ i ∈ Ioc 3 (n + 1), twistedFactor q.card i :=
      prod_ge _ _ _ fun i hi ↦ by
        have hi := (mem_Ioc.1 hi).1
        unfold twistedFactor; split_ifs
        · exact hm _ i hq (by omega)
        · exact (pow_pred_lt' hq (by omega)).le
    set Y := q.card ^ (∑ i ∈ Ioc 3 (n + 1), (i - 1)) with hYd
    have hY0 : 0 < Y := pow_pos (by omega) _
    have e := Nat.sq_sub_sq q.card 1
    rw [one_pow] at e
    have f2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := rfl
    have f3 : twistedFactor q.card 3 = q.card ^ 3 + 1 := rfl
    rw [f2, f3]
    calc q.card ^ (2 - 1) * (q.card ^ (3 - 1) * Y) * diagNumber (.twistedA n q)
        ≤ q.card ^ (2 - 1) * (q.card ^ (3 - 1) * Y) * (q.card + 1) := Nat.mul_le_mul_left _ hd
      _ = (q.card + 1) * q.card ^ 3 * Y := by
          rw [show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, pow_one]; ring
      _ < (q.card ^ 2 - 1) * (q.card ^ 3 + 1) * Y := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hY0
          rw [e, mul_assoc]
          refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
          calc q.card ^ 3 < 1 * (q.card ^ 3 + 1) := by omega
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (q.card ^ 2 - 1) * (q.card ^ 3 + 1) * ∏ i ∈ Ioc 3 (n + 1), twistedFactor q.card i :=
          Nat.mul_le_mul_left _ hY
      _ = _ := by ring
  case B n q =>
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def]) rfl ?_
    have h1 : diagNumber (.B n q) = 1 := by
      rcases hdg with h | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals cases h
    rw [h1, mul_one]
    simp only [lieN]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [prod_Icc_succ_top (by omega)]
    have h2 := hB q.card m hq
    have h3 := pow_pred_lt hq (show 2 ≤ 2 * (m + 1) by omega)
    calc q.card ^ (m + 1) ^ 2 = q.card ^ m ^ 2 * q.card ^ (2 * (m + 1) - 1) := by
          rw [← pow_add]; congr 1; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
      _ < q.card ^ m ^ 2 * (q.card ^ (2 * (m + 1)) - 1) :=
          Nat.mul_lt_mul_of_pos_left h3 (pow_pos (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  case C n q => exact absurd hc hs'.2
  case D n q =>
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def])
      (R := (q.card ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
      (by simp only [inndiagOrder, lieN]; ring) ?_
    have h1 : diagNumber (.D n q) = 1 := by
      rcases hdg with h | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals cases h
    rw [h1, mul_one]
    simp only [lieN]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h2 := hB q.card m hq
    have h3 := pow_pred_lt hq (show 2 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at h3
    calc q.card ^ ((m + 1) * m) = q.card ^ m * q.card ^ m ^ 2 := by rw [← pow_add]; congr 1; ring
      _ < (q.card ^ (m + 1) - 1) * q.card ^ m ^ 2 :=
          Nat.mul_lt_mul_of_pos_right h3 (pow_pos (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  case twistedD n q =>
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def])
      (R := (q.card ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
      (by simp only [inndiagOrder, lieN]; ring) ?_
    have h1 : diagNumber (.twistedD n q) = 1 := by
      rcases hdg with h | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals cases h
    rw [h1, mul_one]
    simp only [lieN]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h2 := hB q.card m hq
    have h3 := pow_pred_lt' hq (show 1 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at h3
    calc q.card ^ ((m + 1) * m) = q.card ^ m * q.card ^ m ^ 2 := by rw [← pow_add]; congr 1; ring
      _ < (q.card ^ (m + 1) + 1) * q.card ^ m ^ 2 :=
          Nat.mul_lt_mul_of_pos_right h3 (pow_pos (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  case tits => 
    have : lieOrder .tits = 2 ^ 11 * 8775 := by decide +kernel
    rw [this, rPart_two_of_form rfl (by norm_num)]; norm_num
  case reeG2 m => exact absurd hc (by norm_num)
  case suzuki m =>
    refine sq_of hv rfl (Q := 2 ^ (2 * m + 1)) (by simp) rfl ?_
    have hq : 2 ≤ 2 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 2
    simp only [lieN, diagNumber, mul_one]
    calc (2 ^ (2 * m + 1)) ^ 2 < ((2 ^ (2 * m + 1)) ^ 2 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  case reeF4 m =>
    refine sq_of hv rfl (Q := 2 ^ (2 * m + 1)) (by simp) rfl ?_
    have h1 : 1 ≤ m := hs'
    have hq : 8 ≤ 2 ^ (2 * m + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    simp only [lieN, diagNumber, mul_one]
    generalize 2 ^ (2 * m + 1) = x at hq ⊢
    have h4 := pow_pred_lt (q := x) (i := 4) (by omega) (by norm_num)
    norm_num at h4
    have h2 : x ^ 3 * (x - 1) ≥ x ^ 3 * 7 := Nat.mul_le_mul_left _ (by omega)
    have h3 : 0 < x ^ 3 := by positivity
    have h5 : x ^ 3 ≤ (x ^ 4 - 1) := h4.le
    calc x ^ 12 = x ^ 6 * x ^ 3 * x ^ 3 * 1 := by ring
      _ ≤ (x ^ 6 + 1) * (x ^ 4 - 1) * x ^ 3 * 1 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h5))
      _ < (x ^ 6 + 1) * (x ^ 4 - 1) * (x ^ 3 + 1) * (x - 1) := by
          have h6 : 0 < (x ^ 6 + 1) * (x ^ 4 - 1) := Nat.mul_pos (by omega) (by omega)
          calc _ < (x ^ 6 + 1) * (x ^ 4 - 1) * (x ^ 3 + 1) * 1 := by
                rw [mul_one, mul_one]; exact Nat.mul_lt_mul_of_pos_left (by omega) h6
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  all_goals
    rename_i q
    have hq := card_two_le q
    refine sq_of hv hc (Q := q.card) (by simp [card_eq_two_pow hc, -PrimePower.card_def]) rfl ?_
    have hm' : ∀ i, 2 ≤ i → q.card ^ (i - 1) ≤ q.card ^ i - 1 := fun i ↦ hm _ i hq
    have hp' : ∀ i, 1 ≤ i → q.card ^ (i - 1) ≤ q.card ^ i + 1 := fun i h ↦ (pow_pred_lt' hq h).le
    have hpos : ∀ i, 0 < q.card ^ i := fun i ↦ pow_pos (by omega) _
    have h2 := pow_pred_lt hq (show 2 ≤ 2 by norm_num)
    have e := Nat.sq_sub_sq q.card 1
    rw [one_pow] at e
    simp only [lieN]
  · -- `E6`
    have hd : diagNumber (.E6 q) ≤ q.card - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have h1 : q.card ^ 1 * diagNumber (.E6 q) < q.card ^ 2 - 1 := by
      rw [pow_one, e]
      exact (Nat.mul_le_mul_left _ hd).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    refine lt_of_eq_of_lt ?_ (mll (mll (mll (mll (mll h1 (hm' 5 (by norm_num)) (hpos _))
      (hm' 6 (by norm_num)) (hpos _)) (hm' 8 (by norm_num)) (hpos _)) (hm' 9 (by norm_num)) (hpos _))
      (hm' 12 (by norm_num)) (hpos _))
    norm_num; ring
  · -- `E7`
    have h1 : diagNumber (.E7 q) = 1 := by
      rcases hdg with h | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals cases h
    rw [h1, mul_one]
    refine lt_of_eq_of_lt ?_ (mll (mll (mll (mll (mll (mll h2 (hm' 6 (by norm_num)) (hpos _))
      (hm' 8 (by norm_num)) (hpos _)) (hm' 10 (by norm_num)) (hpos _)) (hm' 12 (by norm_num)) (hpos _))
      (hm' 14 (by norm_num)) (hpos _)) (hm' 18 (by norm_num)) (hpos _))
    simp only [← pow_add]
  · -- `E8`
    simp only [diagNumber, mul_one]
    refine lt_of_eq_of_lt ?_ (mll (mll (mll (mll (mll (mll (mll h2 (hm' 8 (by norm_num)) (hpos _))
      (hm' 12 (by norm_num)) (hpos _)) (hm' 14 (by norm_num)) (hpos _)) (hm' 18 (by norm_num)) (hpos _))
      (hm' 20 (by norm_num)) (hpos _)) (hm' 24 (by norm_num)) (hpos _)) (hm' 30 (by norm_num)) (hpos _))
    simp only [← pow_add]
  · -- `F4`
    simp only [diagNumber, mul_one]
    refine lt_of_eq_of_lt ?_ (mll (mll (mll h2 (hm' 6 (by norm_num)) (hpos _))
      (hm' 8 (by norm_num)) (hpos _)) (hm' 12 (by norm_num)) (hpos _))
    simp only [← pow_add]
  · -- `G2`
    simp only [diagNumber, mul_one]
    refine lt_of_eq_of_lt ?_ (mll h2 (hm' 6 (by norm_num)) (hpos _))
    simp only [← pow_add]
  · -- `²E6`
    have hd : diagNumber (.twistedE6 q) ≤ q.card + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have h1 : q.card ^ 5 * diagNumber (.twistedE6 q) < (q.card ^ 2 - 1) * (q.card ^ 5 + 1) := by
      rw [e, mul_assoc]
      refine (Nat.mul_le_mul_left _ hd).trans_lt ?_
      rw [mul_comm]
      refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
      calc q.card ^ 5 < 1 * (q.card ^ 5 + 1) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine lt_of_eq_of_lt ?_ (mll (mll (mll (mll h1
      (hm' 6 (by norm_num)) (hpos _)) (hm' 8 (by norm_num)) (hpos _)) (hp' 9 (by norm_num)) (hpos _))
      (hm' 12 (by norm_num)) (hpos _))
    norm_num; ring
  · -- `³D4`
    simp only [diagNumber, mul_one]
    have h1 : q.card ^ 8 < q.card ^ 8 + q.card ^ 4 + 1 := by omega
    refine lt_of_le_of_lt ?_ (mll (mll h1 (hm' 6 (by norm_num)) (hpos _)) (hm' 2 (by norm_num)) (hpos _))
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)

end Kourovka.Blueprint
