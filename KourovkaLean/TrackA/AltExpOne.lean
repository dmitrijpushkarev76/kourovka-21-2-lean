import KourovkaLean.TrackA.AltPrimes
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Vol. II, Part II, 4.2: the classes `e` with `a(e) = 1`
-/

namespace Kourovka.Blueprint

open Allowed TauCeti Finset Polynomial

section Multiplicity

variable {e : ℕ}

theorem cyclotomic_prime (he : 1 ≤ e) : Prime (cyclotomic e ℤ) := (cyclotomic.irreducible he).prime

theorem em_cyclotomic (he : 1 ≤ e) {d : ℕ} (hd : 1 ≤ d) :
    emultiplicity (cyclotomic e ℤ) (cyclotomic d ℤ) = if d = e then 1 else 0 := by
  split_ifs with h
  · rw [h]
    have h1 : ((1 : ℕ) : ℕ∞) = 1 := rfl
    rw [← h1, emultiplicity_eq_coe, pow_one]
    refine ⟨dvd_rfl, fun h2 ↦ ?_⟩
    have h3 : cyclotomic e ℤ * cyclotomic e ℤ ∣ cyclotomic e ℤ * 1 := by
      rw [mul_one, ← pow_two]; exact h2
    exact (cyclotomic_prime he).not_unit
      (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (cyclotomic_ne_zero e ℤ)).1 h3))
  · rw [emultiplicity_eq_zero]
    intro h1
    have h2 := (cyclotomic.irreducible he).associated_of_dvd (cyclotomic.irreducible hd) h1
    exact h (cyclotomic_injective (R := ℤ)
      (eq_of_monic_of_associated (cyclotomic.monic e ℤ) (cyclotomic.monic d ℤ) h2)).symm

theorem em_sub (he : 1 ≤ e) {i : ℕ} (hi : 1 ≤ i) :
    emultiplicity (cyclotomic e ℤ) (X ^ i - 1) = ((if e ∣ i then 1 else 0 : ℕ) : ℕ∞) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hi, Finset.emultiplicity_prod (cyclotomic_prime he),
    sum_congr rfl (fun d hd ↦ em_cyclotomic he (Nat.pos_of_mem_divisors hd)), sum_ite_eq']
  have : i ≠ 0 := by omega
  by_cases h : e ∣ i <;> simp [h, this]

theorem enat_cancel {a b : ℕ} {y : ℕ∞} (h : (a : ℕ∞) = b + y) : y = ((a - b : ℕ) : ℕ∞) := by
  have h1 : y ≠ ⊤ := by
    rintro rfl
    rw [add_top] at h
    exact ENat.coe_ne_top a h
  lift y to ℕ using h1
  have h2 : a = b + y := by exact_mod_cast h
  congr 1; omega

theorem em_add (he : 1 ≤ e) {i : ℕ} (hi : 1 ≤ i) :
    emultiplicity (cyclotomic e ℤ) (X ^ i + 1) =
      ((if e ∣ 2 * i ∧ ¬ e ∣ i then 1 else 0 : ℕ) : ℕ∞) := by
  have h1 := em_sub he (show 1 ≤ 2 * i by omega)
  rw [show (X : ℤ[X]) ^ (2 * i) - 1 = (X ^ i - 1) * (X ^ i + 1) by ring,
    emultiplicity_mul (cyclotomic_prime he), em_sub he hi] at h1
  rw [enat_cancel h1.symm]
  congr 1
  by_cases h2 : e ∣ i
  · simp [h2, h2.mul_left 2]
  · simp [h2]

theorem em_pow (he : 1 ≤ e) (N : ℕ) : emultiplicity (cyclotomic e ℤ) (X ^ N) = 0 := by
  rw [emultiplicity_eq_zero]
  intro h
  have h1 := (cyclotomic_prime he).dvd_of_dvd_pow h
  have h2 : cyclotomic e ℤ ∣ X ^ e - (X ^ e - 1) :=
    dvd_sub (h1.trans (dvd_pow_self _ (by omega))) (cyclotomic.dvd_X_pow_sub_one e ℤ)
  rw [sub_sub_cancel] at h2
  exact (cyclotomic_prime he).not_unit (isUnit_of_dvd_one h2)

theorem em_eight (he : 1 ≤ e) : emultiplicity (cyclotomic e ℤ) (X ^ 8 + X ^ 4 + 1) =
    (((if e ∣ 12 then 1 else 0) - (if e ∣ 4 then 1 else 0) : ℕ) : ℕ∞) := by
  have h1 := em_sub he (show 1 ≤ 12 by norm_num)
  rw [show (X : ℤ[X]) ^ 12 - 1 = (X ^ 4 - 1) * (X ^ 8 + X ^ 4 + 1) by ring,
    emultiplicity_mul (cyclotomic_prime he), em_sub he (by norm_num)] at h1
  exact enat_cancel h1.symm

theorem expOne_iff {d : LieTypeIndex} (he : 1 ≤ e) {t : ℕ}
    (h : emultiplicity (cyclotomic e ℤ) (genericOrder d) = (t : ℕ∞)) : ExpOne d e ↔ t = 1 := by
  have h1 : ((1 : ℕ) : ℕ∞) = (t : ℕ∞) ↔ t = 1 := by rw [Nat.cast_inj, eq_comm]
  rw [← h1, ← h, eq_comm, emultiplicity_eq_coe, pow_one, ExpOne]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨he, h⟩⟩

end Multiplicity

/-! ### Divisibility classes -/

theorem eta_pos {e : ℕ} (he : 1 ≤ e) : 1 ≤ Item4.eta e ∧ e ≤ 2 * Item4.eta e ∧ Item4.eta e ≤ e := by
  unfold Item4.eta
  split_ifs with h
  · omega
  · rw [Nat.not_odd_iff_even] at h
    obtain ⟨c, rfl⟩ := h
    omega

theorem dvd_two_mul_iff {e : ℕ} (i : ℕ) : e ∣ 2 * i ↔ Item4.eta e ∣ i := by
  unfold Item4.eta
  split_ifs with h
  · exact Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 h)
  · rw [Nat.not_odd_iff_even] at h
    obtain ⟨c, rfl⟩ := h
    rw [show (c + c) / 2 = c by omega, ← two_mul]
    exact Nat.mul_dvd_mul_iff_left two_pos

theorem twistClass_pos {e : ℕ} (he : 1 ≤ e) : 1 ≤ twistClass e := by
  unfold twistClass; split_ifs <;> omega

theorem twistClass_twistClass {e : ℕ} (he : 1 ≤ e) : twistClass (twistClass e) = e := by
  simp only [twistClass, Nat.odd_iff]
  split_ifs <;> omega

theorem twist_dvd_iff {e i : ℕ} :
    (if Even i then e ∣ i else e ∣ 2 * i ∧ ¬ e ∣ i) ↔ twistClass e ∣ i := by
  unfold twistClass
  by_cases ho : Odd e
  · rw [if_pos ho]
    have h1 : e ∣ 2 * i ↔ e ∣ i := Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 ho)
    split_ifs with hi
    · obtain ⟨c, rfl⟩ := hi
      rw [← two_mul, Nat.mul_dvd_mul_iff_left two_pos]
      exact Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 ho)
    · rw [h1]
      refine ⟨fun h ↦ absurd h.1 h.2, fun h ↦ absurd ?_ hi⟩
      exact even_iff_two_dvd.2 ((Dvd.intro _ rfl).trans h)
  · rw [if_neg ho]
    rw [Nat.not_odd_iff_even] at ho
    obtain ⟨c, rfl⟩ := ho
    have h1 : c + c ∣ 2 * i ↔ c ∣ i := by rw [← two_mul]; exact Nat.mul_dvd_mul_iff_left two_pos
    by_cases h4 : (c + c) % 4 = 2
    · rw [if_pos h4, show (c + c) / 2 = c by omega]
      have hc : Odd c := Nat.odd_iff.2 (by omega)
      split_ifs with hi
      · obtain ⟨b, rfl⟩ := hi
        rw [← two_mul, ← two_mul, Nat.mul_dvd_mul_iff_left two_pos]
        exact (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 hc)).symm
      · rw [h1]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h2 ↦ hi ?_⟩⟩
        exact even_iff_two_dvd.2 ((show 2 ∣ c + c by omega).trans h2)
    · rw [if_neg h4]
      split_ifs with hi
      · rfl
      · have h2 : 2 ∣ c := by omega
        constructor
        · rintro ⟨h, -⟩
          exact absurd (even_iff_two_dvd.2 (h2.trans (h1.1 h))) hi
        · intro h
          exact absurd (even_iff_two_dvd.2 ((show 2 ∣ c + c by omega).trans h)) hi

theorem sum_dvd (c m : ℕ) : (∑ i ∈ Icc 1 m, if c ∣ i then 1 else 0) = m / c := by
  rw [← card_filter]
  exact Nat.Ioc_filter_dvd_card_eq_div m c

theorem sum_dvd_two (c m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Icc 2 m, if c ∣ i then 1 else 0) + (if c = 1 then 1 else 0) = m / c := by
  rw [← sum_dvd c m, ← Finset.add_sum_Ioc_eq_sum_Icc hm, add_comm]
  congr 1
  simp only [Nat.dvd_one]

theorem div_eq_one_iff' {m c : ℕ} (hc : 1 ≤ c) : m / c = 1 ↔ c ≤ m ∧ m < 2 * c := by
  rw [Nat.div_eq_iff (by omega)]; omega

/-- Exactly one multiple of `c` in `[2, m]`. -/
theorem one_multiple {c m : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) :
    (∑ i ∈ Icc 2 m, if c ∣ i then 1 else 0) = 1 ↔ if m = 2 then c = 1 ∨ c = 2 else c ≤ m ∧ m < 2 * c := by
  have h1 := sum_dvd_two c m (by omega)
  have h2 := div_eq_one_iff' (m := m) hc
  split_ifs at h1 with h
  · subst h
    rw [Nat.div_one] at h1
    split_ifs <;> omega
  · rw [add_zero] at h1
    rw [h1, h2]
    split_ifs <;> omega

/-! ### The families -/

theorem em_A {e : ℕ} (he : 1 ≤ e) (n : ℕ) (q : PrimePower) :
    emultiplicity (cyclotomic e ℤ) (genericOrder (.A n q)) =
      ((∑ i ∈ Icc 2 (n + 1), if e ∣ i then 1 else 0 : ℕ) : ℕ∞) := by
  rw [genericOrder, emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add,
    Finset.emultiplicity_prod (cyclotomic_prime he), Nat.cast_sum]
  exact sum_congr rfl fun i hi ↦ em_sub he (by rw [mem_Icc] at hi; omega)

theorem em_twistedA {e : ℕ} (he : 1 ≤ e) (n : ℕ) (q : PrimePower) :
    emultiplicity (cyclotomic e ℤ) (genericOrder (.twistedA n q)) =
      ((∑ i ∈ Icc 2 (n + 1), if twistClass e ∣ i then 1 else 0 : ℕ) : ℕ∞) := by
  rw [genericOrder, emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add,
    Finset.emultiplicity_prod (cyclotomic_prime he), Nat.cast_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : 1 ≤ i := by rw [mem_Icc] at hi; omega
  have h := twist_dvd_iff (e := e) (i := i)
  by_cases h2 : Even i
  · rw [if_pos h2] at h
    rw [h2.neg_one_pow, em_sub he hi]
    simp only [h]
  · rw [if_neg h2] at h
    rw [(Nat.not_even_iff_odd.1 h2).neg_one_pow, sub_neg_eq_add, em_add he hi]
    simp only [h]

theorem em_prod_two {e : ℕ} (he : 1 ≤ e) (n : ℕ) :
    emultiplicity (cyclotomic e ℤ) (∏ i ∈ Icc 1 n, (X ^ (2 * i) - 1)) =
      ((n / Item4.eta e : ℕ) : ℕ∞) := by
  rw [Finset.emultiplicity_prod (cyclotomic_prime he), ← sum_dvd, Nat.cast_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [em_sub he (by rw [mem_Icc] at hi; omega)]
  simp only [dvd_two_mul_iff]

theorem em_BC {e : ℕ} (he : 1 ≤ e) (l : ℕ) (q : PrimePower) :
    emultiplicity (cyclotomic e ℤ) (genericOrder (.B l q)) = ((l / Item4.eta e : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.C l q)) = ((l / Item4.eta e : ℕ) : ℕ∞) := by
  constructor <;>
    rw [genericOrder, emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add, em_prod_two he]

theorem em_exc {e : ℕ} (he : 1 ≤ e) (q : PrimePower) :
    emultiplicity (cyclotomic e ℤ) (genericOrder (.G2 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 6 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.trialityD4 q)) =
      ((((if e ∣ 12 then 1 else 0) - (if e ∣ 4 then 1 else 0)) + (if e ∣ 6 then 1 else 0) +
        (if e ∣ 2 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.F4 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 6 then 1 else 0) + (if e ∣ 8 then 1 else 0) +
        (if e ∣ 12 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.E6 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 5 then 1 else 0) + (if e ∣ 6 then 1 else 0) +
        (if e ∣ 8 then 1 else 0) + (if e ∣ 9 then 1 else 0) + (if e ∣ 12 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.twistedE6 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 2 * 5 ∧ ¬ e ∣ 5 then 1 else 0) +
        (if e ∣ 6 then 1 else 0) + (if e ∣ 8 then 1 else 0) +
        (if e ∣ 2 * 9 ∧ ¬ e ∣ 9 then 1 else 0) + (if e ∣ 12 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.E7 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 6 then 1 else 0) + (if e ∣ 8 then 1 else 0) +
        (if e ∣ 10 then 1 else 0) + (if e ∣ 12 then 1 else 0) + (if e ∣ 14 then 1 else 0) +
        (if e ∣ 18 then 1 else 0) : ℕ) : ℕ∞) ∧
    emultiplicity (cyclotomic e ℤ) (genericOrder (.E8 q)) =
      (((if e ∣ 2 then 1 else 0) + (if e ∣ 8 then 1 else 0) + (if e ∣ 12 then 1 else 0) +
        (if e ∣ 14 then 1 else 0) + (if e ∣ 18 then 1 else 0) + (if e ∣ 20 then 1 else 0) +
        (if e ∣ 24 then 1 else 0) + (if e ∣ 30 then 1 else 0) : ℕ) : ℕ∞) := by
  have hs : ∀ i : ℕ, 1 ≤ i → emultiplicity (cyclotomic e ℤ) (X ^ i - 1) =
      ((if e ∣ i then 1 else 0 : ℕ) : ℕ∞) := fun i hi ↦ em_sub he hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [genericOrder, emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add, em_eight he,
      em_add he (show 1 ≤ 5 by norm_num), em_add he (show 1 ≤ 9 by norm_num),
      hs 2 (by norm_num), hs 5 (by norm_num), hs 6 (by norm_num), hs 8 (by norm_num),
      hs 9 (by norm_num), hs 10 (by norm_num), hs 12 (by norm_num), hs 14 (by norm_num),
      hs 18 (by norm_num), hs 20 (by norm_num), hs 24 (by norm_num), hs 30 (by norm_num),
      Nat.cast_add]

theorem not_dvd_of_gt {e : ℕ} (h : 30 < e) : ∀ k : ℕ, 1 ≤ k → k ≤ 30 → ¬ e ∣ k := fun k h1 h2 h3 ↦ by
  have := Nat.le_of_dvd (by omega) h3; omega

theorem expOne_exc (d : LieTypeIndex) (q : PrimePower) (hd : d = .G2 q ∨ d = .trialityD4 q ∨
    d = .F4 q ∨ d = .E6 q ∨ d = .twistedE6 q ∨ d = .E7 q ∨ d = .E8 q) {e : ℕ} (he : 1 ≤ e) :
    ExpOne d e ↔ e ∈ expOneTable d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := em_exc he q
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [expOne_iff he h1, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp only [h0, mem_insert, mem_singleton, Nat.reduceMul, Nat.reduceLeDiff]; simp; omega
  · rw [expOne_iff he h2, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega
  · rw [expOne_iff he h3, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega
  · rw [expOne_iff he h4, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega
  · rw [expOne_iff he h5, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega
  · rw [expOne_iff he h6, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega
  · rw [expOne_iff he h7, expOneTable]
    by_cases h : e ≤ 30
    · clear h1 h2 h3 h4 h5 h6 h7; interval_cases e <;> decide
    · have h0 := not_dvd_of_gt (not_le.1 h)
      simp [h0]; omega

/-- **4.2**, the sets. -/
theorem alt_4_2 : Alt_4_2 := by
  intro d hd hh
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  -- everything but `D`
  have main : (∀ l q, d ≠ .D l q ∧ d ≠ .twistedD l q) → ∀ e : ℕ, 1 ≤ e →
      (ExpOne d e ↔ e ∈ expOneTable d) := by
    intro hD e he
    cases d with
    | A n q =>
      rw [expOne_iff he (em_A he n q), one_multiple he (by omega), expOneTable]
      split_ifs <;> simp only [mem_insert, mem_singleton, mem_filter, mem_Icc] <;> omega
    | twistedA n q =>
      rw [expOne_iff he (em_twistedA he n q), one_multiple (twistClass_pos he) (by omega),
        expOneTable, if_neg (by omega)]
      simp only [mem_image, mem_filter, mem_Icc]
      constructor
      · intro h
        exact ⟨twistClass e, ⟨⟨twistClass_pos he, h.1⟩, h.2⟩, twistClass_twistClass he⟩
      · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        rw [twistClass_twistClass h1]
        exact ⟨h2, h3⟩
    | B l q =>
      have h0 := eta_pos he
      rw [expOne_iff he (em_BC he l q).1, div_eq_one_iff' h0.1, expOneTable]
      simp only [mem_filter, mem_Icc]
      omega
    | C l q =>
      have h0 := eta_pos he
      rw [expOne_iff he (em_BC he l q).2, div_eq_one_iff' h0.1, expOneTable]
      simp only [mem_filter, mem_Icc]
      omega
    | D l q => exact absurd rfl (hD l q).1
    | twistedD l q => exact absurd rfl (hD l q).2
    | E6 q | E7 q | E8 q | F4 q | G2 q | twistedE6 q | trialityD4 q =>
      exact expOne_exc _ q (by simp) he
    | suzuki m | reeG2 m | reeF4 m | tits => exact absurd trivial hh
  refine ⟨fun e h ↦ ?_, fun hD e he ↦ ?_⟩
  · have he := h.1
    have h0 := eta_pos he
    cases d with
    | D l q =>
      have h1 : emultiplicity (cyclotomic e ℤ) (genericOrder (.D l q)) =
          (((if e ∣ l then 1 else 0) + (l - 1) / Item4.eta e : ℕ) : ℕ∞) := by
        rw [genericOrder, emultiplicity_mul (cyclotomic_prime he),
          emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add, em_prod_two he,
          em_sub he (by omega), Nat.cast_add]
      rw [expOne_iff he h1] at h
      simp only [expOneTable, mem_filter, mem_Icc]
      have h2 := div_eq_one_iff' (m := l - 1) h0.1
      have h3 : (l - 1) / Item4.eta e = 0 ↔ l - 1 < Item4.eta e := by
        rw [Nat.div_eq_zero_iff]; omega
      split_ifs at h with h4
      · have := Nat.le_of_dvd (by omega) h4
        omega
      · omega
    | twistedD l q =>
      have h1 : emultiplicity (cyclotomic e ℤ) (genericOrder (.twistedD l q)) =
          (((if e ∣ 2 * l ∧ ¬ e ∣ l then 1 else 0) + (l - 1) / Item4.eta e : ℕ) : ℕ∞) := by
        rw [genericOrder, emultiplicity_mul (cyclotomic_prime he),
          emultiplicity_mul (cyclotomic_prime he), em_pow he, zero_add, em_prod_two he,
          em_add he (by omega), Nat.cast_add]
      rw [expOne_iff he h1] at h
      simp only [expOneTable, mem_filter, mem_Icc]
      have h2 := div_eq_one_iff' (m := l - 1) h0.1
      have h3 : (l - 1) / Item4.eta e = 0 ↔ l - 1 < Item4.eta e := by
        rw [Nat.div_eq_zero_iff]; omega
      split_ifs at h with h4
      · have := Nat.le_of_dvd (by omega) ((dvd_two_mul_iff l).1 h4.1)
        omega
      · omega
    | _ => exact (main (by intros; simp) e he).1 h
  · have he1 : 1 ≤ e := by
      by_contra h0
      obtain rfl : e = 0 := by omega
      cases d with
      | A n q => simp [expOneTable] at he; split_ifs at he <;> simp at he
      | twistedA n q =>
        simp only [expOneTable, mem_image, mem_filter, mem_Icc] at he
        obtain ⟨j, ⟨⟨h1, -⟩, -⟩, h2⟩ := he
        have := twistClass_pos h1; omega
      | _ => simp [expOneTable] at he
    exact (main hD e he1).2 he

end Kourovka.Blueprint
