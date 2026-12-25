import KourovkaLean.Blueprint.TextL
import KourovkaLean.TrackE.IFacts
import KourovkaLean.TrackB.Val
import KourovkaLean.TrackD.LieGen

/-!
# TEXT L, Lemmas 3.3, 3.4: Euler's function, 2-parts
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex)

namespace TF

theorem le_totient_sq (k : ℕ) : k ≤ Nat.gcd 2 k * k.totient ^ 2 := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    rw [Nat.totient_prime_pow hp hn]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
    rcases hp.eq_two_or_odd' with rfl | ho
    · rw [Nat.gcd_eq_left (dvd_pow_self 2 (by omega)), pow_succ]
      nlinarith
    · have h3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m, rfl⟩ := ho; omega
      have h4 : Nat.gcd 2 (p ^ (n + 1)) = 1 := Nat.coprime_two_left.2 ho.pow
      rw [h4, one_mul, pow_succ, mul_pow]
      have h5 : p ≤ (p - 1) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
        rw [show m + 3 - 1 = m + 2 by omega]; nlinarith
      exact Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) h5
  | zero => exact Nat.zero_le _
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, Nat.Coprime.gcd_mul 2 hab, mul_pow]
    calc a * b ≤ _ := Nat.mul_le_mul iha ihb
      _ = _ := by ring

theorem le_two_totient_sq (k : ℕ) : k ≤ 2 * k.totient ^ 2 :=
  (le_totient_sq k).trans (Nat.mul_le_mul_right _ (Nat.gcd_le_left k two_pos))

/-- The first six primes, and the products of the first ones. -/
def pl : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 11 | 5 => 13 | _ => 0

/-- The largest of `j + 1` primes is at least the `(j+1)`-th prime. -/
theorem max_prime {s : Finset ℕ} {a : ℕ} (hs : ∀ p ∈ insert a s, p.Prime) (ha : ∀ x ∈ s, x < a)
    (h : s.card ≤ 5) : pl s.card ≤ a := by
  by_contra hlt
  have hna : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
  have h1 : insert a s ⊆ (range (pl s.card)).filter Nat.Prime := by
    intro p hp
    refine mem_filter.2 ⟨mem_range.2 ?_, hs p hp⟩
    rcases mem_insert.1 hp with rfl | h2
    · omega
    · have := ha p h2; omega
  have h2 := card_le_card h1
  rw [card_insert_of_notMem hna] at h2
  have h3 : ∀ j ≤ 5, ((range (pl j)).filter Nat.Prime).card = j := by decide
  rw [h3 _ h] at h2
  omega

theorem prod_ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h : s.card ≤ 5) :
    ∏ i ∈ range s.card, (1 - (pl i : ℚ)⁻¹) ≤ ∏ p ∈ s, (1 - (p : ℚ)⁻¹) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hna] at h ⊢
    have h1 := ih (fun p hp ↦ hs p (mem_insert_of_mem hp)) (by omega)
    have h2 := max_prime hs ha (by omega)
    rw [prod_insert hna, prod_range_succ, mul_comm]
    have h3 : 2 ≤ pl s.card := by
      have : ∀ j ≤ 5, 2 ≤ pl j := by decide
      exact this _ (by omega)
    have h4 : (a : ℚ)⁻¹ ≤ (pl s.card : ℚ)⁻¹ := by
      refine inv_anti₀ ?_ (by exact_mod_cast h2)
      exact_mod_cast (by omega : 0 < pl s.card)
    have h5 : (pl s.card : ℚ)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      exact_mod_cast (by omega : 1 ≤ pl s.card)
    refine mul_le_mul (by linarith) h1 (prod_nonneg fun i hi ↦ ?_) (by linarith)
    have h6 : 2 ≤ pl i := by
      have : ∀ j ≤ 5, 2 ≤ pl j := by decide
      exact this _ (by have := mem_range.1 hi; omega)
    have : (pl i : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ pl i))
    linarith

theorem prod_ge (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h : s.card ≤ 6) :
    ∏ i ∈ range s.card, pl i ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hna] at h ⊢
    have h1 := ih (fun p hp ↦ hs p (mem_insert_of_mem hp)) (by omega)
    have h2 := max_prime hs ha (by omega)
    rw [prod_insert hna, prod_range_succ, mul_comm]
    exact Nat.mul_le_mul h2 h1

theorem card_primeFactors_le {k : ℕ} (h0 : 0 < k) (hk : k < 30030) : k.primeFactors.card ≤ 5 := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (s := k.primeFactors) (n := 6) (by omega)
  have h1 := prod_ge s (fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)) hc.le
  rw [hc] at h1
  have h2 : ∏ i ∈ range 6, pl i = 30030 := by decide
  have h3 : ∏ p ∈ s, p ≤ k := Nat.le_of_dvd h0 ((prod_dvd_prod_of_subset _ _ _ hs).trans
    (Nat.prod_primeFactors_dvd k))
  omega

/-- `v₂(q^(2i) - 1) = v₂(q² - 1) + v₂(i)`, `q` odd. -/
theorem val_two {q i : ℕ} (hq : Odd q) (h1 : 1 < q) (hi : i ≠ 0) :
    (q ^ (2 * i) - 1).factorization 2 = (q ^ 2 - 1).factorization 2 + i.factorization 2 := by
  have h2 : ¬ 2 ∣ q := fun h ↦ (Nat.not_even_iff_odd.2 hq) (even_iff_two_dvd.2 h)
  have a1 := padicValNat.pow_two_sub_one h1 h2 (n := 2 * i) (by omega) (even_two_mul i)
  have a2 := padicValNat.pow_two_sub_one h1 h2 (n := 2) (by omega) even_two
  simp only [← Nat.factorization_def _ Nat.prime_two] at a1 a2
  rw [Nat.factorization_mul two_ne_zero hi, Finsupp.add_apply] at a1
  omega

theorem two_pow_gamma {q : ℕ} (hq : Odd q) (h1 : 1 < q) :
    2 ^ (q ^ 2 - 1).factorization 2 ≤ 2 * (q + 1) := by
  have h2 : ¬ 2 ∣ q := fun h ↦ (Nat.not_even_iff_odd.2 hq) (even_iff_two_dvd.2 h)
  have a2 := padicValNat.pow_two_sub_one h1 h2 (n := 2) (by omega) even_two
  simp only [← Nat.factorization_def _ Nat.prime_two] at a2
  rw [Nat.prime_two.factorization_self] at a2
  have e : (q ^ 2 - 1).factorization 2 = (q + 1).factorization 2 + (q - 1).factorization 2 := by
    omega
  have le1 : 2 ^ (q + 1).factorization 2 ≤ q + 1 := Nat.ordProj_le 2 (by omega)
  have le2 : 2 ^ (q - 1).factorization 2 ≤ q - 1 := Nat.ordProj_le 2 (by omega)
  have small : ∀ m, m ≠ 0 → m % 4 = 2 → m.factorization 2 ≤ 1 := fun m h0 h3 ↦ by
    by_contra h4
    have := (Nat.prime_two.pow_dvd_iff_le_factorization h0).2 (by omega : 2 ≤ _)
    omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨m, hm⟩ := hq; omega
  rw [e, pow_add]
  rcases hq4 with h | h
  · have h3 := Nat.pow_le_pow_right two_pos (small (q + 1) (by omega) (by omega))
    calc _ ≤ 2 ^ 1 * (q - 1) := Nat.mul_le_mul h3 le2
      _ ≤ _ := by omega
  · have h3 := Nat.pow_le_pow_right two_pos (small (q - 1) (by omega) (by omega))
    calc _ ≤ (q + 1) * 2 ^ 1 := Nat.mul_le_mul le1 h3
      _ = _ := by ring

theorem fam_q {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    3 ≤ d.fieldOrder ∧ Odd d.fieldOrder := by
  obtain ⟨hR, hq, hodd⟩ := TrackE.fam_facts h
  have := d.one_lt_fieldOrder
  exact ⟨by obtain ⟨m, hm⟩ := hodd; omega, hodd⟩

theorem fam_order_ne {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    lieOrder d ≠ 0 := by
  have ho := TrackE.fam_order h
  obtain ⟨hq, -⟩ := fam_q h
  have hf : ∀ i, 1 ≤ i → d.fieldOrder ^ i - 1 ≠ 0 := fun i hi ↦
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))).ne'
  have hp : ∀ m, ∏ i ∈ Icc 1 m, (d.fieldOrder ^ (2 * i) - 1) ≠ 0 := fun m ↦
    prod_ne_zero_iff.2 fun i hi ↦ hf _ (by have := (mem_Icc.1 hi).1; omega)
  intro h0
  rw [h0] at ho
  cases F with
  | BC =>
    rw [zero_mul] at ho
    exact (mul_ne_zero (pow_ne_zero _ (by omega)) (hp _)) ho.symm
  | Dplus =>
    rw [zero_mul] at ho
    have : 6 ≤ n := h.1
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by omega)) (hf n (by omega))) (hp _)) ho.symm

end TF

open TF

theorem l_33 : L_33 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k h3 hk ↦ ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h := le_two_totient_sq k
    have h1 : (k : ℝ) ≤ 2 * (k.totient : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp
    have hp : ∀ p ∈ k.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have h1 := card_primeFactors_le h0 hk
    have h2 := prod_ratio _ hp h1
    have h3 : (0.2077 : ℚ) ≤ ∏ i ∈ range k.primeFactors.card, (1 - (pl i : ℚ)⁻¹) := by
      generalize k.primeFactors.card = c at h1
      interval_cases c <;> simp only [prod_range_succ, prod_range_zero, pl] <;> norm_num
    have h4 : (0 : ℚ) < k := by exact_mod_cast h0
    have h5 : (0.2077 : ℚ) * k ≤ k.totient := by
      rw [Nat.totient_eq_mul_prod_factors, mul_comm]
      exact mul_le_mul_of_nonneg_left (h3.trans h2) h4.le
    have h6 : ((0.2077 * (k : ℚ) : ℚ) : ℝ) ≤ ((k.totient : ℚ) : ℝ) := by exact_mod_cast h5
    push_cast at h6
    norm_num at h6 ⊢
    linarith
  · have h1 := le_two_totient_sq k
    have h2 : k < 201 := by
      have : k.totient ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left hk 2
      omega
    have key : ∀ k < 201, 3 ≤ k → k.totient ≤ 10 →
        k ∈ ({3, 4, 6, 5, 8, 10, 12, 7, 9, 14, 18, 15, 16, 20, 24, 30, 11, 22} : Finset ℕ) := by
      decide +kernel
    exact key k h2 h3 hk

theorem l_34 : L_34 := by
  intro F d n h
  obtain ⟨hR, hq, hodd⟩ := TrackE.fam_facts h
  have hn := hR.n_ge
  dsimp only
  set q := d.fieldOrder
  have hq1 : 1 < q := d.one_lt_fieldOrder
  set γ := (q ^ 2 - 1).factorization 2 with hγ
  have hf : ∀ i, 1 ≤ i → q ^ (2 * i) - 1 ≠ 0 := fun i hi ↦
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hq1)).ne'
  have hqv : ∀ m, (q ^ m).factorization 2 = 0 := fun m ↦
    Nat.factorization_eq_zero_of_not_dvd fun h ↦
      (Nat.not_even_iff_odd.2 hodd.pow) (even_iff_two_dvd.2 h)
  have hsum : ∀ m, (∏ i ∈ Icc 1 m, (q ^ (2 * i) - 1)).factorization 2 =
      m * γ + m.factorial.factorization 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_Icc_succ_top (by omega), Nat.factorization_mul
        (prod_ne_zero_iff.2 fun i hi ↦ hf i (mem_Icc.1 hi).1) (hf _ (by omega)), Finsupp.add_apply, ih,
        val_two hodd hq1 (by omega), Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m), Finsupp.add_apply]
      ring
  have hP0 : ∀ m, ∏ i ∈ Icc 1 m, (q ^ (2 * i) - 1) ≠ 0 := fun m ↦
    prod_ne_zero_iff.2 fun i hi ↦ hf i (mem_Icc.1 hi).1
  have hq0 : ∀ m, q ^ m ≠ 0 := fun m ↦ pow_ne_zero _ (by omega)
  have hleg := legendre Nat.prime_two n
  rw [show 2 - 1 = 1 by norm_num, one_mul] at hleg
  have hT0 : lieOrder d ≠ 0 := fam_order_ne h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) (by
      have := hf 1 le_rfl; rwa [mul_one] at this)).1 (TrackE.sq_mod_eight hodd)
    exact h1
  · have ho := TrackE.fam_order h
    cases F with
    | BC =>
      have h1 := congrArg (fun m ↦ m.factorization 2) ho
      rw [Nat.factorization_mul hT0 two_ne_zero, Nat.factorization_mul (hq0 _) (hP0 _),
        Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_self, hqv, hsum] at h1
      omega
    | Dplus =>
      obtain ⟨h6, hev⟩ := hR.n_range
      obtain ⟨c, rfl⟩ := hev.two_dvd
      have h1 := congrArg (fun m ↦ m.factorization 2) ho
      have h4 : Nat.factorization 4 2 = 2 := by
        rw [show 4 = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      rw [Nat.factorization_mul hT0 (by norm_num), Nat.factorization_mul
        (Nat.mul_ne_zero (hq0 _) (hf _ (by omega))) (hP0 _), Nat.factorization_mul (hq0 _) (hf _ (by omega)),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, h4, hqv, hsum,
        val_two hodd hq1 (by omega)] at h1
      have h5 : (2 * c).factorial.factorization 2 =
          1 + c.factorization 2 + (2 * c - 1).factorial.factorization 2 := by
        obtain ⟨m, hm⟩ : ∃ m, 2 * c = m + 1 := ⟨2 * c - 1, by omega⟩
        rw [hm, Nat.factorial_succ, ← hm, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
          Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply, Finsupp.add_apply,
          Nat.prime_two.factorization_self, hm, Nat.add_sub_cancel]
      have h7 : 2 * c * γ = γ + (2 * c - 1) * γ := by
        obtain ⟨m, hm⟩ : ∃ m, 2 * c = m + 1 := ⟨2 * c - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]; ring
      omega
  · have h1 := two_pow_gamma hodd hq1
    have h2 : ((2 : ℝ) ^ γ) ≤ 2 * ((q : ℝ) + 1) := by exact_mod_cast h1
    have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at h3
    linarith

end Kourovka.Blueprint
