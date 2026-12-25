import KourovkaLean.TrackB.Primes
import KourovkaLean.Blueprint.PartIII

/-!
# Vol. II, Part III, III.5: the table of the groups of Lie type in characteristic 2
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

theorem topM_eq (d : LieTypeIndex) (h : d ≠ .tits) : topM d = lieN d := by
  cases d <;> first | rfl | exact absurd rfl h

theorem tab_minus {r a i : ℕ} (h : r ∣ (2 ^ a) ^ i - 1) : orderOf (2 : ZMod r) ∣ a * i := by
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by positivity)), sub_eq_zero] at this
  push_cast at this
  rw [pow_mul]; exact this

theorem tab_plus {r a i : ℕ} (h : r ∣ (2 ^ a) ^ i + 1) : orderOf (2 : ZMod r) ∣ a * (2 * i) := by
  refine tab_minus ?_
  have e := Nat.sq_sub_sq ((2 ^ a) ^ i) 1
  rw [one_pow, ← pow_mul, mul_comm i 2] at e
  rw [e]; exact h.mul_right _

theorem dvd_minus {r a e : ℕ} (h : orderOf (2 : ZMod r) = a * e) : r ∣ (2 ^ a) ^ e - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by positivity)), sub_eq_zero]
  push_cast
  rw [← pow_mul, ← h, pow_orderOf_eq_one]

theorem dvd_plus {r a e i : ℕ} (hr : r.Prime) (h : orderOf (2 : ZMod r) = a * e) (he : e = 2 * i)
    (hpos : 0 < a * i) : r ∣ (2 ^ a) ^ i + 1 := by
  have h1 := dvd_minus h
  have e1 := Nat.sq_sub_sq ((2 ^ a) ^ i) 1
  rw [one_pow, ← pow_mul, mul_comm i 2, ← he] at e1
  rw [e1] at h1
  refine (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
  have h3 := Nat.le_of_dvd hpos (h ▸ tab_minus h2)
  rw [he, ← mul_assoc, mul_right_comm] at h3
  omega

/-- The exponents of the table bound all orders. -/
theorem ord_bound {r a e h1 h2 : ℕ} (h : orderOf (2 : ZMod r) ∣ a * e) (ha : 0 < a) (he : 0 < e)
    (h' : e = h1 ∨ e ≤ h2) : orderOf (2 : ZMod r) ∣ a * h1 ∨ orderOf (2 : ZMod r) ≤ a * h2 := by
  rcases h' with rfl | h'
  · exact .inl h
  · exact .inr ((Nat.le_of_dvd (Nat.mul_pos ha he) h).trans (Nat.mul_le_mul_left _ h'))

theorem two_dvd_card {q : PrimePower} (hq : q.p = 2) : 2 ∣ q.card := by
  rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne'

/-- `diag` in characteristic 2. -/
theorem diag_two (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) :
    diagNumber d = 1 ∨ (∃ n q, d = .A n q ∧ 2 ≤ n ∧ diagNumber d ∣ q.card - 1) ∨
      (∃ q, d = .E6 q ∧ diagNumber d ∣ q.card - 1) ∨
      (∃ n q, d = .twistedA n q ∧ diagNumber d ∣ q.card + 1 ∧ diagNumber d ∣ n + 1) ∨
      ∃ q, d = .twistedE6 q ∧ diagNumber d ∣ q.card + 1 := by
  have g2 : ∀ m, ¬ 2 ∣ m → Nat.gcd 2 m = 1 := fun m hm ↦
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm
  have g4 : ∀ m, ¬ 2 ∣ m → Nat.gcd 4 m = 1 := fun m hm ↦ by
    have : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 (g2 m hm)
    exact this
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hodd : ∀ q : PrimePower, q.p = 2 → ¬ 2 ∣ q.card - 1 := fun q hq ↦ by
    have := two_dvd_card hq; have := card_two_le q; omega
  cases d <;> simp only [LieTypeIndex.characteristic] at hc
  case A n q =>
    rcases Nat.lt_or_ge n 2 with h | h
    · left
      obtain rfl : n = 1 := by omega
      exact g2 _ (hodd q hc)
    · exact .inr (.inl ⟨n, q, rfl, h, Nat.gcd_dvd_right _ _⟩)
  case twistedA n q =>
    exact .inr (.inr (.inr (.inl ⟨n, q, rfl, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩)))
  case B n q => exact .inl (g2 _ (hodd q hc))
  case C n q => exact .inl (g2 _ (hodd q hc))
  case D n q =>
    refine .inl (g4 _ ?_)
    have h1 := (two_dvd_card hc).trans (dvd_pow_self q.card (show n ≠ 0 by omega))
    have := Nat.one_le_pow n q.card (by have := card_two_le q; omega)
    omega
  case twistedD n q =>
    refine .inl (g4 _ ?_)
    have h1 := (two_dvd_card hc).trans (dvd_pow_self q.card (show n ≠ 0 by omega))
    omega
  case E6 q => exact .inr (.inr (.inl ⟨q, rfl, Nat.gcd_dvd_right _ _⟩))
  case twistedE6 q => exact .inr (.inr (.inr (.inr ⟨q, rfl, Nat.gcd_dvd_right _ _⟩)))
  case E7 q => exact .inl (g2 _ (hodd q hc))
  all_goals first | exact .inl rfl | (exfalso; omega)

/-- Every order of 2 modulo an odd prime divisor. -/
theorem table_ord (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) (ht : d ≠ .tits)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ inndiagOrder d) :
    orderOf (2 : ZMod r) ∣ topOne d ∨ orderOf (2 : ZMod r) ≤ topTwo d := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have h2 : ∀ a k, ¬ r ∣ (2 ^ a) ^ k := fun a k h ↦
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h)))
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → ℕ), r ∣ ∏ i ∈ s, g i → ∃ i ∈ s, r ∣ g i := fun s g h ↦
    (hr.prime.dvd_finsetProd_iff _).1 h
  unfold topOne topTwo
  cases d <;> simp only [LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at hc ⊢ <;>
    simp only [inndiagOrder] at hd <;> (try rw [card_eq_two_pow hc] at hd)
  case A n q =>
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hr.dvd_mul.1 hd).resolve_left (h2 _ _))
    rw [mem_Icc] at hi
    exact ord_bound (tab_minus h) q.exponent_pos (by omega) (by omega)
  case twistedA n q =>
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hr.dvd_mul.1 hd).resolve_left (h2 _ _))
    rw [mem_Icc] at hi
    unfold twistedFactor at h
    split_ifs at h with hi2
    · refine ord_bound (tab_minus h) q.exponent_pos (by omega) ?_
      obtain ⟨j, hj⟩ := hi2
      split_ifs with a1 a2 a3 <;> simp only
      · omega
      · omega
      · obtain ⟨j', hj'⟩ := a3; omega
      · have := Nat.not_even_iff_odd.1 a3; obtain ⟨j', hj'⟩ := this; omega
    · refine ord_bound (tab_plus h) q.exponent_pos (by omega) ?_
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hi2
      split_ifs with a1 a2 a3 <;> simp only
      · omega
      · omega
      · obtain ⟨j', hj'⟩ := a3; omega
      · have := Nat.not_even_iff_odd.1 a3; obtain ⟨j', hj'⟩ := this; omega
  case B n q =>
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hr.dvd_mul.1 hd).resolve_left (h2 _ _))
    rw [mem_Icc] at hi
    exact ord_bound (tab_minus h) q.exponent_pos (by omega) (by omega)
  case C n q => exact absurd hc hs.2
  case D n q =>
    rcases hr.dvd_mul.1 hd with h | h
    · have h := (hr.dvd_mul.1 h).resolve_left (h2 _ _)
      exact ord_bound (tab_minus h) q.exponent_pos (by omega) (by omega)
    · obtain ⟨i, hi, h⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      exact ord_bound (tab_minus h) q.exponent_pos (by omega) (by omega)
  case twistedD n q =>
    rcases hr.dvd_mul.1 hd with h | h
    · have h := (hr.dvd_mul.1 h).resolve_left (h2 _ _)
      exact ord_bound (tab_plus h) q.exponent_pos (by omega) (by omega)
    · obtain ⟨i, hi, h⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      exact ord_bound (tab_minus h) q.exponent_pos (by omega) (by omega)
  case trialityD4 q =>
    have h := (hr.dvd_mul.1 hd).resolve_left (h2 _ _)
    simp only [hr.dvd_mul] at h
    rcases h with (h | h) | h
    · refine ord_bound (e := 12) (tab_minus ?_) q.exponent_pos (by norm_num) (by norm_num)
      refine h.trans ⟨(2 ^ q.exponent) ^ 4 - 1, ?_⟩
      have h1 := Nat.one_le_pow 4 (2 ^ q.exponent) (by positivity)
      have h3 := Nat.one_le_pow 12 (2 ^ q.exponent) (by positivity)
      zify [h1, h3]; ring
    · exact ord_bound (tab_minus h) q.exponent_pos (by norm_num) (by norm_num)
    · exact ord_bound (tab_minus h) q.exponent_pos (by norm_num) (by norm_num)
  case suzuki m =>
    have h := (hr.dvd_mul.1 hd).resolve_left (h2 _ _)
    simp only [hr.dvd_mul] at h
    rcases h with h | h
    · exact ord_bound (tab_plus h) (by omega) (by norm_num) (by norm_num)
    · rw [← pow_one (2 ^ (2 * m + 1))] at h
      exact ord_bound (tab_minus h) (by omega) (by norm_num) (by norm_num)
  case reeF4 m =>
    have h := (hr.dvd_mul.1 hd).resolve_left (h2 _ _)
    simp only [hr.dvd_mul] at h
    rcases h with ((h | h) | h) | h
    · exact ord_bound (tab_plus h) (by omega) (by norm_num) (by norm_num)
    · exact ord_bound (tab_minus h) (by omega) (by norm_num) (by norm_num)
    · exact ord_bound (tab_plus h) (by omega) (by norm_num) (by norm_num)
    · rw [← pow_one (2 ^ (2 * m + 1))] at h
      exact ord_bound (tab_minus h) (by omega) (by norm_num) (by norm_num)
  case reeG2 m => exact absurd hc (by norm_num)
  case tits => exact absurd rfl ht
  all_goals
    rename_i q
    have h := (hr.dvd_mul.1 hd).resolve_left (h2 _ _)
    simp only [hr.dvd_mul] at h
    casesm* _ ∨ _ <;>
    first
      | exact ord_bound (tab_minus (by assumption)) q.exponent_pos (by norm_num) (by norm_num)
      | exact ord_bound (tab_plus (by assumption)) q.exponent_pos (by norm_num) (by norm_num)

/-- A prime with the order `a h_i` divides `|Inndiag|`. -/
theorem table_dvd (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) (ht : d ≠ .tits)
    {r e : ℕ} (hr : r.Prime) (he : e = (topIndex d).1 ∨ e = (topIndex d).2)
    (ho : orderOf (2 : ZMod r) = d.fieldExponent * e) : r ∣ inndiagOrder d := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  cases d <;> simp only [LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at hc ho he <;>
    simp only [inndiagOrder] <;> (try rw [card_eq_two_pow hc])
  case A n q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases Nat.lt_or_ge e 2 with h | h
    · refine Dvd.dvd.trans ?_ (dvd_prod_of_mem (fun i ↦ (2 ^ q.exponent) ^ i - 1)
        (mem_Icc.2 ⟨le_rfl, by omega⟩ : 2 ∈ Icc 2 (n + 1)))
      obtain rfl : e = 1 := by omega
      have := dvd_minus ho
      rw [pow_one] at this
      exact this.trans (Nat.sub_one_dvd_pow_sub_one _ _)
    · exact (dvd_minus ho).trans (dvd_prod_of_mem (fun i ↦ (2 ^ q.exponent) ^ i - 1)
        (mem_Icc.2 ⟨h, by omega⟩))
  case twistedA n q =>
    refine Dvd.dvd.mul_left ?_ _
    have hf := q.exponent_pos
    have hp : ∀ i, Odd i → e = 2 * i → 2 ≤ i → i ≤ n + 1 →
        r ∣ ∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ q.exponent) i := by
      intro i hi h1 h2 h3
      refine Dvd.dvd.trans ?_ (dvd_prod_of_mem (twistedFactor (2 ^ q.exponent)) (mem_Icc.2 ⟨h2, h3⟩))
      rw [twistedFactor, if_neg (Nat.not_even_iff_odd.2 hi)]
      exact dvd_plus hr ho h1 (Nat.mul_pos hf (by omega))
    have hm : Even e → 2 ≤ e → e ≤ n + 1 →
        r ∣ ∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ q.exponent) i := by
      intro hi h2 h3
      refine Dvd.dvd.trans ?_ (dvd_prod_of_mem (twistedFactor (2 ^ q.exponent)) (mem_Icc.2 ⟨h2, h3⟩))
      rw [twistedFactor, if_pos hi]
      exact dvd_minus ho
    split_ifs at he with a1 a2 a3 <;> simp only at he
    · rcases he with rfl | rfl
      · exact hp 3 (by decide) rfl (by norm_num) (by omega)
      · exact hm (by decide) le_rfl (by omega)
    · rcases he with rfl | rfl
      · exact hp 3 (by decide) rfl (by norm_num) (by omega)
      · exact hm (by decide) (by norm_num) (by omega)
    · obtain ⟨j, hj⟩ := a3
      rcases he with rfl | rfl
      · exact hp (n + 1) ⟨j, by omega⟩ (by omega) (by omega) le_rfl
      · exact hp (n - 1) ⟨j - 1, by omega⟩ (by omega) (by omega) (by omega)
    · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
      rcases he with rfl | rfl
      · exact hp n ⟨j, by omega⟩ (by omega) (by omega) (by omega)
      · exact hp (n - 2) ⟨j - 1, by omega⟩ (by omega) (by omega) (by omega)
  case B n q =>
    refine Dvd.dvd.mul_left ?_ _
    obtain ⟨i, hi, h1, h2⟩ : ∃ i, e = 2 * i ∧ 1 ≤ i ∧ i ≤ n := ⟨e / 2, by omega⟩
    rw [hi] at ho
    exact (dvd_minus ho).trans (dvd_prod_of_mem (fun i ↦ (2 ^ q.exponent) ^ (2 * i) - 1)
      (mem_Icc.2 ⟨h1, h2⟩))
  case C n q => exact absurd hc hs.2
  case D n q =>
    refine Dvd.dvd.mul_left ?_ _
    obtain ⟨i, hi, h1, h2⟩ : ∃ i, e = 2 * i ∧ 1 ≤ i ∧ i ≤ n - 1 := ⟨e / 2, by omega⟩
    rw [hi] at ho
    exact (dvd_minus ho).trans (dvd_prod_of_mem (fun i ↦ (2 ^ q.exponent) ^ (2 * i) - 1)
      (mem_Icc.2 ⟨h1, h2⟩))
  case twistedD n q =>
    rcases he with rfl | rfl
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
      exact dvd_plus hr ho rfl (Nat.mul_pos q.exponent_pos (by omega))
    · refine Dvd.dvd.mul_left ?_ _
      rw [show 2 * n - 2 = 2 * (n - 1) by omega] at ho
      exact (dvd_minus ho).trans (dvd_prod_of_mem (fun i ↦ (2 ^ q.exponent) ^ (2 * i) - 1)
        (mem_Icc.2 ⟨by omega, le_rfl⟩))
  case G2 q =>
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _
    rcases he with rfl | rfl
    · exact dvd_minus ho
    · refine (dvd_minus ho).trans ?_
      rw [show 6 = 3 * 2 by norm_num, pow_mul (2 ^ q.exponent) 3 2]
      exact Nat.sub_one_dvd_pow_sub_one _ _
  case trialityD4 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
      have h1 := dvd_minus ho
      have h2 : (2 ^ q.exponent) ^ 12 - 1 =
          ((2 ^ q.exponent) ^ 8 + (2 ^ q.exponent) ^ 4 + 1) * ((2 ^ q.exponent) ^ 4 - 1) := by
        have h1 := Nat.one_le_pow 4 (2 ^ q.exponent) (by positivity)
        have h3 := Nat.one_le_pow 12 (2 ^ q.exponent) (by positivity)
        zify [h1, h3]; ring
      rw [h2] at h1
      refine (hr.dvd_mul.1 h1).resolve_right fun h3 ↦ ?_
      have := Nat.le_of_dvd (Nat.mul_pos q.exponent_pos (by norm_num)) (ho ▸ tab_minus h3)
      have := q.exponent_pos
      omega
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_minus ho) _) _
  case suzuki m =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact Dvd.dvd.mul_right (dvd_plus hr ho rfl (by omega)) _
    · have := dvd_minus ho
      rw [pow_one] at this
      exact Dvd.dvd.mul_left this _
  case reeF4 m =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (dvd_plus hr ho rfl (by omega)) _) _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_plus hr ho rfl (by omega)) _) _
  case reeG2 m => exact absurd hc (by norm_num)
  case tits => exact absurd rfl ht
  case E6 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact (dvd_minus ho).mul_left _
    · exact ((dvd_minus ho).mul_left _).mul_right _
  case twistedE6 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact ((dvd_plus hr ho rfl (Nat.mul_pos q.exponent_pos (by norm_num))).mul_left _).mul_right _
    · exact (dvd_minus ho).mul_left _
  case E7 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact (dvd_minus ho).mul_left _
    · exact ((dvd_minus ho).mul_left _).mul_right _
  case E8 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact (dvd_minus ho).mul_left _
    · exact ((dvd_minus ho).mul_left _).mul_right _
  case F4 q =>
    refine Dvd.dvd.mul_left ?_ _
    rcases he with rfl | rfl
    · exact (dvd_minus ho).mul_left _
    · exact ((dvd_minus ho).mul_left _).mul_right _

theorem diag_mul (d : LieTypeIndex) (hv : d.Valid) : lieOrder d * diagNumber d = inndiagOrder d := by
  obtain ⟨R, r1, -, r3, -⟩ := inndiagOrder_form d hv
  have h6 : diagNumber d ∣ inndiagOrder d := by rw [r1]; exact r3.mul_left _
  rw [lieOrder, Nat.div_mul_cancel h6]

/-- A prime with the order `a h_i` divides `|T|`. -/
theorem table_dvd' (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) (ht : d ≠ .tits)
    {r e : ℕ} (hr : r.Prime) (he : e = (topIndex d).1 ∨ e = (topIndex d).2)
    (ho : orderOf (2 : ZMod r) = d.fieldExponent * e) : r ∣ lieOrder d := by
  have h1 := table_dvd d hv hc ht hr he ho
  rw [← diag_mul d hv] at h1
  refine (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hm : ∀ q : PrimePower, q.p = 2 → r ∣ q.card - 1 → orderOf (2 : ZMod r) ≤ q.exponent := by
    intro q hq h
    rw [card_eq_two_pow hq, ← pow_one (2 ^ q.exponent)] at h
    exact Nat.le_of_dvd q.exponent_pos (by simpa using tab_minus h)
  have hp : ∀ q : PrimePower, q.p = 2 → r ∣ q.card + 1 → orderOf (2 : ZMod r) ≤ q.exponent * 2 := by
    intro q hq h
    rw [card_eq_two_pow hq, ← pow_one (2 ^ q.exponent)] at h
    exact Nat.le_of_dvd (Nat.mul_pos q.exponent_pos two_pos) (by simpa using tab_plus h)
  rcases diag_two d hv hc with h | ⟨n, q, rfl, hn, h⟩ | ⟨q, rfl, h⟩ | ⟨n, q, rfl, h, h'⟩ | ⟨q, rfl, h⟩
  · rw [h] at h2; exact hr.one_lt.ne' (Nat.dvd_one.1 h2)
  · have := hm q (by simpa using hc) (h2.trans h)
    simp only [LieTypeIndex.fieldExponent, topIndex] at ho he
    have := q.exponent_pos
    have : 2 ≤ e := by omega
    nlinarith
  · have := hm q (by simpa using hc) (h2.trans h)
    simp only [LieTypeIndex.fieldExponent, topIndex] at ho he
    have := q.exponent_pos
    have : 2 ≤ e := by omega
    nlinarith
  · have h3 := hp q (by simpa using hc) (h2.trans h)
    simp only [LieTypeIndex.fieldExponent, topIndex] at ho he
    have := q.exponent_pos
    rw [ho] at h3
    have he2 : e ≤ 2 := by
      by_contra h4
      have := Nat.mul_le_mul_left q.exponent (show 3 ≤ e by omega)
      omega
    have : n = 2 ∧ e = 2 := by
      split_ifs at he with a1 a2 a3 <;> simp only at he <;> omega
    obtain ⟨rfl, rfl⟩ := this
    have h5 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (h2.trans h')
    subst h5
    have h6 : orderOf (2 : ZMod 3) = 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by decide) (by decide)
    rw [h6] at ho
    have h7 : q.exponent = 1 := by omega
    have h8 := hs.2 rfl
    rw [card_eq_two_pow (by simpa using hc), h7] at h8
    omega
  · have h3 := hp q (by simpa using hc) (h2.trans h)
    simp only [LieTypeIndex.fieldExponent, topIndex] at ho he
    have := q.exponent_pos
    have : 3 ≤ e := by omega
    nlinarith

theorem fieldExp_two {d : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic = 2) :
    (∀ q, d = .A 1 q → 2 ≤ q.exponent) := by
  rintro q rfl
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have h4 := hs.2 rfl
  have hp : q.p = 2 := by simpa using hc
  rw [card_eq_two_pow hp] at h4
  by_contra h
  have h1 : q.exponent = 1 := by have := q.exponent_pos; omega
  rw [h1] at h4; omega

theorem top_ge_two (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) :
    2 ≤ topOne d ∧ 2 ≤ topTwo d ∧ topTwo d < topOne d := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have ha := fieldExponent_pos d
  have key : 2 ≤ (topIndex d).1 ∧ (topIndex d).2 < (topIndex d).1 ∧
      (2 ≤ (topIndex d).2 ∨ (topIndex d).2 = 1 ∧ 2 ≤ d.fieldExponent) := by
    cases d <;> simp only [topIndex, LieTypeIndex.fieldExponent] <;> (try omega)
    case A n q =>
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        have := fieldExp_two hv hc q rfl
        omega
      · omega
    case twistedA n q => split_ifs <;> simp only <;> omega
    case suzuki m =>
      have h : 1 ≤ m := hs
      exact ⟨by norm_num, by norm_num, .inr ⟨trivial, by omega⟩⟩
  obtain ⟨k1, k2, k3⟩ := key
  unfold topOne topTwo
  refine ⟨?_, ?_, Nat.mul_lt_mul_of_pos_left k2 ha⟩
  · nlinarith
  · rcases k3 with h | ⟨h, h'⟩
    · nlinarith
    · rw [h]; omega

theorem iii_table : III_table := by
  intro hZ d hv hc ht
  obtain ⟨k1, k2, -⟩ := top_ge_two d hv hc
  refine ⟨?_, fun r hr hr2 hd ↦ table_ord d hv hc ht hr hr2 ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := rPart_char d hv
    rw [hc] at this
    rw [topM_eq d ht, this]
  · rw [← diag_mul d hv]; exact hd.mul_right _
  · obtain ⟨r, h1, h2⟩ := exists_ord_two hZ k1 h
    exact ⟨r, h1, table_dvd' d hv hc ht h1 (.inl rfl) h2, h2⟩
  · obtain ⟨r, h1, h2⟩ := exists_ord_two hZ k2 h
    exact ⟨r, h1, table_dvd' d hv hc ht h1 (.inr rfl) h2, h2⟩

end Kourovka.Blueprint
