import KourovkaLean.TrackC.Cyclo

/-!
# Vol. II, Part VII, Lemma VII.4: the upper bound for `|T||Out T|`, and `(**)`
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

theorem three_le_card {q : PrimePower} (h : q.p ≠ 2) : 3 ≤ q.card := by
  rw [PrimePower.card_def]
  have h1 := q.prime_p.two_le
  calc 3 ≤ q.p ^ 1 := by rw [pow_one]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) q.exponent_pos

theorem prod_pow_le {Q : ℕ} (s : Finset ℕ) (g : ℕ → ℕ) (e : ℕ → ℕ) (h : ∀ i ∈ s, g i ≤ Q ^ e i) :
    ∏ i ∈ s, g i ≤ Q ^ ∑ i ∈ s, e i := by
  rw [← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod h

theorem two_sum_Icc (k : ℕ) : 2 * ∑ i ∈ Icc 1 k, i = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem sum_Icc_two_mul (k : ℕ) : ∑ i ∈ Icc 1 k, 2 * i = k * (k + 1) := by
  rw [← mul_sum, two_sum_Icc]

theorem sum_Icc_two (k : ℕ) : 2 * (∑ i ∈ Icc 2 (k + 1), i) = k * (k + 3) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem add_one_le_pow {Q : ℕ} (hQ : 3 ≤ Q) (i : ℕ) : Q ^ i + 1 ≤ Q ^ (i + 1) := by
  have := Nat.one_le_pow i Q (by omega)
  rw [pow_succ]; nlinarith

theorem twistedFactor_le {Q : ℕ} (hQ : 3 ≤ Q) (i : ℕ) : twistedFactor Q i ≤ Q ^ (i + 1) := by
  have h1 := add_one_le_pow hQ i
  unfold twistedFactor
  split_ifs <;> omega

/-- `|Inndiag T| < Q^{h max(9, 2h+1)}`. -/
theorem inndiag_lt {d : LieTypeIndex} (hr : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    inndiagOrder d < d.fieldOrder ^ (gapH d * max 9 (2 * gapH d + 1)) := by
  -- a bound `Q^a` with `a + 1 ≤ h max(9, 2h+1)` is enough
  have key : ∀ (Q a b x : ℕ), 3 ≤ Q → x ≤ Q ^ a → a + 1 ≤ b → x < Q ^ b := fun Q a b x hQ h1 h2 ↦
    h1.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hmax : ∀ h : ℕ, h * (2 * h + 1) ≤ h * max 9 (2 * h + 1) := fun h ↦
    Nat.mul_le_mul_left _ (le_max_right _ _)
  have hmax9 : ∀ h : ℕ, h * 9 ≤ h * max 9 (2 * h + 1) := fun h ↦
    Nat.mul_le_mul_left _ (le_max_left _ _)
  have hs : ∀ (Q i : ℕ), Q ^ i - 1 ≤ Q ^ i := fun Q i ↦ Nat.sub_le _ _
  have hB : ∀ (Q k : ℕ), ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) ≤ Q ^ (k * (k + 1)) := fun Q k ↦ by
    rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ hs _ _
  -- strictness for the classical types with dimension `2l^2 + l`
  have hBs : ∀ (Q k : ℕ), 3 ≤ Q → 1 ≤ k →
      ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) < Q ^ (k * (k + 1)) := fun Q k hQ hk ↦ by
    rw [← sum_Icc_two_mul, ← prod_pow_eq_pow_sum]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_) ⟨1, by simp [hk]⟩
    · have : Q ^ 1 ≤ Q ^ (2 * i) := Nat.pow_le_pow_right (by omega) (by have := (mem_Icc.1 hi).1; omega)
      rw [pow_one] at this
      omega
    · have : 0 < Q ^ (2 * i) := by positivity
      omega
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_A, gapH]
    have h1 : ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) ≤ q.card ^ ∑ i ∈ Icc 2 (n + 1), i :=
      prod_pow_le _ _ _ fun i _ ↦ hs _ _
    have h2 := sum_Icc_two n
    have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    refine key _ _ _ _ hQ (by rw [pow_add]; exact Nat.mul_le_mul_left _ h1) ?_
    have h4 := hmax9 n
    have h5 := hmax n
    have h6 : 1 ≤ n := hr.1
    nlinarith
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedA, gapH]
    have h1 : ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i ≤ q.card ^ ∑ i ∈ Icc 2 (n + 1), (i + 1) :=
      prod_pow_le _ _ _ fun i _ ↦ twistedFactor_le hQ _
    have h2 := sum_Icc_two n
    have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    refine key _ _ _ _ hQ (by rw [pow_add]; exact Nat.mul_le_mul_left _ h1) ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      show n + 1 + 1 - 2 = n by omega]
    have h4 := hmax9 n
    have h5 := hmax n
    have h6 : 2 ≤ n := hr.1
    rcases Nat.lt_or_ge n 3 with h7 | h7
    · obtain rfl : n = 2 := by omega
      omega
    · nlinarith
  | B n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_B, gapH]
    have h6 : 2 ≤ n := hr.1
    calc _ < q.card ^ n ^ 2 * q.card ^ (n * (n + 1)) :=
          Nat.mul_lt_mul_of_pos_left (hBs _ n hQ (by omega)) (by positivity)
      _ = q.card ^ (n * (2 * n + 1)) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (hmax n)
  | C n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_C, gapH]
    have h6 : 3 ≤ n := hr.1
    calc _ < q.card ^ n ^ 2 * q.card ^ (n * (n + 1)) :=
          Nat.mul_lt_mul_of_pos_left (hBs _ n hQ (by omega)) (by positivity)
      _ = q.card ^ (n * (2 * n + 1)) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (hmax n)
  | D n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_D, gapH]
    have h6 : 4 ≤ n := hr
    refine key _ (n * (n - 1) + n + (n - 1) * (n - 1 + 1)) _ _ hQ ?_ ?_
    · rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hs _ _)) (hB _ _)
    · refine le_trans ?_ (hmax n)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | twistedD n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedD, gapH]
    have h6 : 4 ≤ n := hr
    refine key _ (n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1)) _ _ hQ ?_ ?_
    · rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (add_one_le_pow hQ _)) (hB _ _)
    · refine le_trans ?_ (hmax n)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | E6 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E6, gapH]
    refine key _ (36 + (2 + 5 + 6 + 8 + 9 + 12)) _ _ hQ ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact hs _ _
  | twistedE6 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedE6, gapH]
    refine key _ (36 + (2 + (5 + 1) + 6 + 8 + (9 + 1) + 12)) _ _ hQ ?_ (by norm_num)
    calc _ ≤ q.card ^ 36 * (q.card ^ 2 * q.card ^ (5 + 1) * q.card ^ 6 * q.card ^ 8 *
          q.card ^ (9 + 1) * q.card ^ 12) := by
          gcongr <;> first | exact hs _ _ | exact add_one_le_pow hQ _
      _ = _ := by simp only [pow_add]
  | E7 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E7, gapH]
    refine key _ (63 + (2 + 6 + 8 + 10 + 12 + 14 + 18)) _ _ hQ ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact hs _ _
  | E8 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E8, gapH]
    refine key _ (120 + (2 + 8 + 12 + 14 + 18 + 20 + 24 + 30)) _ _ hQ ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact hs _ _
  | F4 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_F4, gapH]
    refine key _ (24 + (2 + 6 + 8 + 12)) _ _ hQ ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact hs _ _
  | G2 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_G2, gapH]
    refine key _ (6 + (2 + 6)) _ _ hQ ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact hs _ _
  | trialityD4 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_trialityD4, gapH]
    refine key _ (12 + (10 + 6 + 2)) _ _ hQ ?_ (by norm_num)
    have h1 : q.card ^ 8 + q.card ^ 4 + 1 ≤ q.card ^ 10 := by
      have := add_one_le_pow hQ 4
      have h2 : q.card ^ (4 + 1) ≤ q.card ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : q.card ^ 10 = q.card ^ 8 * (q.card * q.card) := by ring
      have h4 := Nat.mul_le_mul_left (q.card ^ 8) (Nat.mul_le_mul hQ hQ)
      rw [h3]
      omega
    rw [pow_add _ 12, pow_add _ (10 + 6), pow_add _ 10]
    gcongr <;> exact hs _ _
  | reeG2 m =>
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_reeG2, gapH]
    have hQ : 3 ≤ 3 ^ (2 * m + 1) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine key _ (3 + ((3 + 1) + 1)) _ _ hQ ?_ (by norm_num)
    rw [pow_add _ 3, pow_add _ (3 + 1) 1]
    have h1 := add_one_le_pow hQ 3
    gcongr
    rw [pow_one]; exact Nat.sub_le _ _
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

/-- `|Out T| ≤ 6 b h`, where `Q = s^b`. -/
theorem lieOut_le {d : LieTypeIndex} (hr : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    lieOut d ≤ 6 * (d.fieldExponent * gapH d) := by
  have g1 : ∀ a b : ℕ, 0 < a → Nat.gcd a b ≤ a := fun a b h ↦ Nat.gcd_le_left b h
  -- `z f g ≤ c b h` from `z g' ≤ 6 h`
  have key : ∀ z b g h : ℕ, z * g ≤ 6 * h → z * b * g ≤ 6 * (b * h) := fun z b g h h1 ↦ by
    calc z * b * g = b * (z * g) := by ring
      _ ≤ b * (6 * h) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have key2 : ∀ z b g h c : ℕ, z * g * c ≤ 6 * h → z * (c * b) * g ≤ 6 * (b * h) := fun z b g h c h1 ↦ by
    calc z * (c * b) * g = b * (z * g * c) := by ring
      _ ≤ b * (6 * h) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d with
  | A n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 (n + 1) (q.card - 1) (by omega)
    have h6 : 1 ≤ n := hr.1
    refine key _ _ _ _ ?_
    split_ifs <;> omega
  | twistedA n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 (n + 1) (q.card + 1) (by omega)
    have h6 : 2 ≤ n := hr.1
    exact key2 _ _ _ _ _ (by omega)
  | B n q =>
    simp only [LieTypeIndex.characteristic] at hc
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent, hc,
      and_false, if_false]
    have h1 := g1 2 (q.card - 1) (by omega)
    have h6 : 2 ≤ n := hr.1
    exact key _ _ _ _ (by omega)
  | C n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 2 (q.card - 1) (by omega)
    have h6 : 3 ≤ n := hr.1
    exact key _ _ _ _ (by omega)
  | D n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 4 (q.card ^ n - 1) (by omega)
    have h6 : 4 ≤ n := hr
    refine key _ _ _ _ ?_
    split_ifs <;> omega
  | twistedD n q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 4 (q.card ^ n + 1) (by omega)
    have h6 : 4 ≤ n := hr
    exact key2 _ _ _ _ _ (by omega)
  | E6 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 3 (q.card - 1) (by omega)
    exact key _ _ _ _ (by omega)
  | twistedE6 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 3 (q.card + 1) (by omega)
    exact key2 _ _ _ _ _ (by omega)
  | E7 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    have h1 := g1 2 (q.card - 1) (by omega)
    exact key _ _ _ _ (by omega)
  | E8 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    exact key _ _ _ _ (by omega)
  | F4 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    refine key _ _ _ _ ?_
    split_ifs <;> omega
  | G2 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    refine key _ _ _ _ ?_
    split_ifs <;> omega
  | trialityD4 q =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    exact key2 _ _ _ _ _ (by omega)
  | reeG2 m =>
    simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapH, LieTypeIndex.fieldExponent]
    omega
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

theorem lieOut_pos (d : LieTypeIndex) : 0 < lieOut d := by
  have hg : ∀ a b, 0 < a → 0 < Nat.gcd a b := fun a b h ↦ Nat.gcd_pos_of_pos_left b h
  refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
  · cases d <;> simp only [diagNumber] <;> first | exact hg _ _ (by omega) | exact one_pos
  · cases d with
    | suzuki m => simp only [fieldNumber]; omega
    | reeG2 m => simp only [fieldNumber]; omega
    | reeF4 m => simp only [fieldNumber]; omega
    | tits => exact one_pos
    | A n q | B n q | C n q | D n q | E6 q | E7 q | E8 q | F4 q | G2 q | twistedA n q | twistedD n q
    | twistedE6 q | trialityD4 q => have := q.exponent_pos; simp only [fieldNumber]; omega
  · cases d <;> simp only [graphNumber] <;> first | (split_ifs <;> norm_num) | norm_num

theorem lieOrder_pos {d : LieTypeIndex} (hr : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    0 < lieOrder d := by
  have hg : 0 < diagNumber d := by
    have := lieOut_pos d
    unfold lieOut at this
    exact Nat.pos_of_ne_zero fun h ↦ by rw [h] at this; simp at this
  refine Nat.div_pos ?_ hg
  -- `z ≤ Q + 1 ≤ Q^a`, or `z ≤ Q - 1` for `PSL`
  have key : ∀ (Q a R z : ℕ), 3 ≤ Q → 2 ≤ a → 0 < R → z ≤ Q + 1 → z ≤ Q ^ a * R := by
    intro Q a R z hQ ha hR hz
    have h1 : Q ^ 2 ≤ Q ^ a := Nat.pow_le_pow_right (by omega) ha
    have h2 : Q ^ a * 1 ≤ Q ^ a * R := Nat.mul_le_mul_left _ hR
    nlinarith
  have hs : ∀ (Q i : ℕ), 3 ≤ Q → 1 ≤ i → 0 < Q ^ i - 1 := fun Q i hQ hi ↦ by
    have : Q ^ 1 ≤ Q ^ i := Nat.pow_le_pow_right (by omega) hi
    rw [pow_one] at this
    omega
  have hB : ∀ (Q k : ℕ), 3 ≤ Q → 0 < ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) := fun Q k hQ ↦
    prod_pos fun i hi ↦ hs _ _ hQ (by have := (mem_Icc.1 hi).1; omega)
  have g1 : ∀ a b : ℕ, 0 < a → Nat.gcd a b ≤ a := fun a b h ↦ Nat.gcd_le_left b h
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, diagNumber]
    have h1 : Nat.gcd (n + 1) (q.card - 1) ≤ q.card - 1 := Nat.gcd_le_right _ (by omega)
    have h2 : 0 < ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) :=
      prod_pos fun i hi ↦ hs _ _ hQ (by have := (mem_Icc.1 hi).1; omega)
    have h3 : 1 ≤ n * (n + 1) / 2 := by
      have : 1 ≤ n := hr.1
      rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
    have h4 : q.card ^ 1 ≤ q.card ^ (n * (n + 1) / 2) := Nat.pow_le_pow_right (by omega) h3
    have h5 := Nat.le_mul_of_pos_right (q.card ^ (n * (n + 1) / 2)) h2
    rw [pow_one] at h4
    omega
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, diagNumber]
    refine key _ _ _ _ hQ ?_ (prod_pos fun i hi ↦ ?_) (Nat.gcd_le_right _ (by omega))
    · have : 2 ≤ n := hr.1
      rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
    · have h1 := hs q.card i hQ (by have := (mem_Icc.1 hi).1; omega)
      unfold twistedFactor
      split_ifs <;> omega
  | B n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    have h6 : 2 ≤ n := hr.1
    exact key _ _ _ _ hQ (by nlinarith) (hB _ _ hQ) ((g1 _ _ (by omega)).trans (by omega))
  | C n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    have h6 : 3 ≤ n := hr.1
    exact key _ _ _ _ hQ (by nlinarith) (hB _ _ hQ) ((g1 _ _ (by omega)).trans (by omega))
  | D n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    have h6 : 4 ≤ n := hr
    simp only [inndiagOrder, diagNumber]
    rw [mul_assoc]
    exact key _ _ _ _ hQ ((by norm_num : 2 ≤ 4 * 3).trans (Nat.mul_le_mul h6 (by omega))) (Nat.mul_pos (hs _ _ hQ (by omega)) (hB _ _ hQ))
      ((g1 _ _ (by omega)).trans (by omega))
  | twistedD n q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    have h6 : 4 ≤ n := hr
    simp only [inndiagOrder, diagNumber]
    rw [mul_assoc]
    exact key _ _ _ _ hQ ((by norm_num : 2 ≤ 4 * 3).trans (Nat.mul_le_mul h6 (by omega))) (Nat.mul_pos (Nat.succ_pos _) (hB _ _ hQ))
      ((g1 _ _ (by omega)).trans (by omega))
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q | G2 q | trialityD4 q =>
    simp only [LieTypeIndex.characteristic] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, diagNumber]
    refine key _ _ _ _ hQ (by norm_num) ?_ ?_
    · have h := fun i hi ↦ hs q.card i hQ hi
      repeat' first
        | exact h _ (by norm_num)
        | exact Nat.succ_pos _
        | apply Nat.mul_pos
    · first
        | exact (g1 _ _ (by omega)).trans (by omega)
        | omega
  | reeG2 m =>
    simp only [inndiagOrder, diagNumber]
    have hQ : 3 ≤ 3 ^ (2 * m + 1) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact key _ _ _ _ hQ (by norm_num) (Nat.mul_pos (Nat.succ_pos _) (by omega)) (by omega)
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

theorem gapH_pos {d : LieTypeIndex} (hr : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    1 ≤ gapH d := by
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d <;> simp only [gapH] <;> first
    | exact hr.1
    | exact (by norm_num : 1 ≤ 2).trans hr.1
    | exact (by norm_num : 1 ≤ 3).trans hr.1
    | exact (by norm_num : 1 ≤ 4).trans hr
    | (norm_num; done)
    | exact absurd (by simp) hc

theorem lemma_VII4_upper : Lemma_VII4_upper := by
  intro E n f h d hr hc hQ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * E.N n f + 1 := ⟨_, rfl⟩
  have hQ' : (d.fieldOrder : ℝ) ^ gapH d ≤ M := by rw [hM]; exact_mod_cast hQ
  have hp : 3 ≤ d.characteristic := by
    have := d.characteristic_prime.two_le; omega
  have hb : (3 : ℝ) ^ (d.fieldExponent * gapH d) ≤ M := by
    refine le_trans ?_ hQ'
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, pow_mul]
    push_cast
    gcongr
    exact_mod_cast hp
  have hh := gapH_pos hr hc
  have hbpos : 1 ≤ d.fieldExponent := d.fieldExponent_pos
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hb
  have hM1 : 1 ≤ M := le_trans (one_le_pow₀ (by norm_num)) hb
  have hL : ((d.fieldExponent * gapH d : ℕ) : ℝ) ≤ Real.logb 3 M := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hM0, Real.rpow_natCast]; exact hb
  have hhL : (gapH d : ℝ) ≤ Real.logb 3 M := by
    refine le_trans ?_ hL
    exact_mod_cast Nat.le_mul_of_pos_left _ hbpos
  have hL0 : 0 < Real.logb 3 M := lt_of_lt_of_le (by exact_mod_cast hh) hhL
  have h1 : (lieOut d : ℝ) ≤ 6 * Real.logb 3 M := by
    have : (lieOut d : ℝ) ≤ 6 * ((d.fieldExponent * gapH d : ℕ) : ℝ) := by
      exact_mod_cast lieOut_le hr hc
    linarith
  have h2 : (lieOrder d : ℝ) < M ^ max 9 (2 * Real.logb 3 M + 1) := by
    have h3 : (lieOrder d : ℝ) < ((d.fieldOrder : ℝ) ^ gapH d) ^ max 9 (2 * gapH d + 1) := by
      rw [← pow_mul]
      exact_mod_cast (Nat.div_le_self _ _).trans_lt (inndiag_lt hr hc)
    refine h3.trans_le ((pow_le_pow_left₀ (by positivity) hQ' _).trans ?_)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
    push_cast
    exact max_le_max le_rfl (by linarith)
  rw [← hM]
  push_cast
  rw [mul_comm]
  exact mul_lt_mul' h1 h2 (by positivity) (by positivity)

theorem lemma_VII4_star : Lemma_VII4_star := by
  intro E n f h d hr hc hQ hP
  have hlow := lemma_VII4_lower E n f h
  have hup := lemma_VII4_upper E n f h d hr hc hQ
  obtain ⟨h3, hf, -⟩ := range_bounds h
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold StarStar
  set M : ℝ := 2 * E.N n f + 1 with hM
  have hM1 : (1 : ℝ) < M := by
    have h1 : 0 < E.N n f := by
      cases E
      · exact Nat.mul_pos (by positivity) hf
      · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hf
    have : (0 : ℝ) < E.N n f := by exact_mod_cast h1
    linarith
  have hL : 0 < Real.logb 3 M := Real.logb_pos (by norm_num) hM1
  have h0 : 0 < lieOrder d * lieOut d := Nat.mul_pos (lieOrder_pos hr hc) (lieOut_pos d)
  have hle : (E.P n f : ℝ) ≤ ((lieOrder d * lieOut d : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd h0 hP
  have key := hlow.trans_le (hle.trans hup.le)
  have h4 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) key
  have e1 : (0.288 : ℝ) * 2 ^ (f * (E.m n).totient) / n =
      2 ^ (f * (E.m n).totient) * (0.288 / n) := by ring
  rw [e1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one
    (by norm_num), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at h4
  push_cast at h4
  linarith

end Kourovka.Blueprint
