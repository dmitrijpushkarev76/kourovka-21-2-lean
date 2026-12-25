import KourovkaLean.Blueprint.GapNumbers

/-!
# Vol. II, Part VII, notation paragraph: `m`, `N`, `C`, `P` (Gap_notation, Gap_prime)
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

theorem range_bounds {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) :
    3 ≤ n ∧ 1 ≤ f ∧ 6 ≤ E.m n ∧ E.m n + 2 ≤ 2 * n + 2 ∧ 2 * n ≤ E.m n + 2 ∧ Even (E.m n) := by
  obtain ⟨hf, h⟩ := h
  cases E
  · obtain ⟨h1, -⟩ := h
    simp only [EvenFamily.m]
    exact ⟨h1, hf, by omega, by omega, by omega, even_two_mul n⟩
  · obtain ⟨h1, -, -⟩ := h
    simp only [EvenFamily.m]
    exact ⟨by omega, hf, by omega, by omega, by omega, ⟨n - 1, by omega⟩⟩

theorem mf_ge {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) : 8 ≤ E.m n * f := by
  obtain ⟨hf, h⟩ := h
  cases E
  · obtain ⟨h1, h2⟩ := h
    simp only [EvenFamily.m]
    by_cases h3 : 4 ≤ n
    · nlinarith
    · obtain rfl : n = 3 := by omega
      have : f ≠ 1 := fun e ↦ h2 (by rw [e])
      omega
  · obtain ⟨h1, ⟨a, ha⟩, h2⟩ := h
    simp only [EvenFamily.m]
    by_cases h3 : 5 ≤ n
    · have : 8 ≤ 2 * n - 2 := by omega
      nlinarith
    · obtain rfl : n = 4 := by omega
      have : f ≠ 1 := fun e ↦ h2 (by rw [e])
      omega

theorem odd_pow_sub_one {f i : ℕ} (hf : 1 ≤ f) (hi : 1 ≤ i) : ¬ 2 ∣ (2 ^ f) ^ i - 1 := by
  have h1 : 2 ∣ (2 ^ f) ^ i := (dvd_pow_self 2 (by omega)).trans (dvd_pow_self _ (by omega))
  have h2 : 1 ≤ (2 ^ f) ^ i := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  omega

/-- The odd part of `|S|`. -/
def oddPart : EvenFamily → ℕ → ℕ → ℕ
  | .Sp, n, f => ∏ i ∈ Icc 1 n, ((2 ^ f) ^ (2 * i) - 1)
  | .OmegaPlus, n, f => ((2 ^ f) ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), ((2 ^ f) ^ (2 * i) - 1)

theorem order_eq (E : EvenFamily) (n f : ℕ) : E.order n f = 2 ^ E.N n f * oddPart E n f := by
  cases E
  · simp only [EvenFamily.order, EvenFamily.N, oddPart, ← pow_mul, mul_comm f]
  · simp only [EvenFamily.order, EvenFamily.N, oddPart, ← pow_mul, mul_comm f, mul_assoc]

theorem not_two_dvd_oddPart {E : EvenFamily} {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) :
    ¬ 2 ∣ oddPart E n f := by
  have key : ∀ k, ¬ 2 ∣ ∏ i ∈ Icc 1 k, ((2 ^ f) ^ (2 * i) - 1) := by
    intro k h
    obtain ⟨i, hi, h⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h
    exact odd_pow_sub_one hf (by have := (mem_Icc.1 hi).1; omega) h
  cases E
  · exact key n
  · intro h
    rcases Nat.prime_two.dvd_mul.1 h with h | h
    · exact odd_pow_sub_one hf hn h
    · exact key _ h

theorem order_ne_zero {E : EvenFamily} {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) :
    E.order n f ≠ 0 := by
  rw [order_eq]
  refine mul_ne_zero (by positivity) fun h ↦ not_two_dvd_oddPart (E := E) hn hf ?_
  rw [h]; exact dvd_zero 2

theorem padicValNat_eq_of_dvd {r N a : ℕ} (hr : r.Prime) (h1 : r ^ a ∣ N)
    (h2 : ¬ r ^ (a + 1) ∣ N) : padicValNat r N = a := by
  have := Fact.mk hr
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd h1 h2

theorem padicValNat_eq_zero {r t : ℕ} (h : ¬ r ∣ t) : padicValNat r t = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

theorem padic_eq {r : ℕ} (hr : r.Prime) (t : ℕ) : padicValNat r t = t.factorization r := by
  rw [Nat.padicValNat_def, Nat.factorization_def _ hr]

theorem padic_two_order {E : EvenFamily} {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) :
    padicValNat 2 (E.order n f) = E.N n f := by
  rw [order_eq]
  refine padicValNat_eq_of_dvd Nat.prime_two (dvd_mul_right _ _) ?_
  rw [pow_succ]
  intro h
  exact not_two_dvd_oddPart hn hf (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)

theorem gap_notation : Gap_notation := by
  intro E n f h
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have h9 := mf_ge h
  refine ⟨h6, he, h9, padic_two_order (by omega) hf, ?_, ?_⟩
  · cases E
    · simp only [EvenFamily.m, EvenFamily.N] at *
      by_cases h4 : 4 ≤ n
      · nlinarith [Nat.mul_le_mul h4 h4, Nat.le_mul_of_pos_right (n ^ 2) hf]
      · obtain rfl : n = 3 := by omega
        omega
    · simp only [EvenFamily.m, EvenFamily.N] at *
      have h4 : (2 * n - 2) * f = 2 * ((n - 1) * f) := by
        rw [← mul_assoc]; congr 1; omega
      rw [mul_assoc]
      have : 4 ≤ (n - 1) * f := by omega
      have h4 : 4 ≤ n := h.2.1
      nlinarith
  · have ho : ∀ i, 1 ≤ i → Even ((2 ^ f) ^ i) := fun i hi ↦
      ((Nat.even_pow.2 ⟨even_two, by omega⟩).pow_of_ne_zero (by omega))
    cases E
    · exact (ho n (by omega)).add_one
    · refine Odd.mul (ho (n - 1) (by omega)).add_one ?_
      have := ho 1 le_rfl
      rw [pow_one] at this
      exact this.add_one

/-! ## The number `P` -/

theorem pow_m_dvd_order {E : EvenFamily} {n f : ℕ} (hn : 2 ≤ n) :
    (2 ^ f) ^ E.m n - 1 ∣ E.order n f := by
  rw [order_eq]
  refine Dvd.dvd.mul_left ?_ _
  cases E
  · exact dvd_prod_of_mem (fun i ↦ (2 ^ f) ^ (2 * i) - 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
  · refine Dvd.dvd.mul_left ?_ _
    have : EvenFamily.OmegaPlus.m n = 2 * (n - 1) := by simp only [EvenFamily.m]; omega
    rw [this]
    exact dvd_prod_of_mem (fun i ↦ (2 ^ f) ^ (2 * i) - 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)

theorem dvd_pow_sub_one_of_orderOf {u q m : ℕ} (hq : 1 ≤ q)
    (h : orderOf (q : ZMod u) = m) : u ∣ q ^ m - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  rw [← h, pow_orderOf_eq_one, sub_self]

theorem dvd_order_of_orderOf {E : EvenFamily} {n f u : ℕ} (hn : 2 ≤ n)
    (h : orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : u ∣ E.order n f :=
  (dvd_pow_sub_one_of_orderOf Nat.one_le_two_pow h).trans (pow_m_dvd_order hn)

theorem P_dvd_order {E : EvenFamily} {n f : ℕ} (h0 : E.order n f ≠ 0) :
    E.P n f ∣ E.order n f := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self h0]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem pow_dvd_P {E : EvenFamily} {n f u : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f) (hu : u.Prime)
    (h : orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : u ^ (E.order n f).factorization u ∣ E.P n f := by
  refine dvd_prod_of_mem (fun u ↦ u ^ (E.order n f).factorization u) (mem_filter.2 ⟨?_, h⟩)
  exact Nat.mem_primeFactors.2 ⟨hu, dvd_order_of_orderOf hn h, order_ne_zero (by omega) hf⟩

theorem dvd_P {E : EvenFamily} {n f u : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f) (hu : u.Prime)
    (h : orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : u ∣ E.P n f := by
  refine (dvd_pow_self u ?_).trans (pow_dvd_P hn hf hu h)
  exact (hu.factorization_pos_of_dvd (order_ne_zero (by omega) hf) (dvd_order_of_orderOf hn h)).ne'

theorem P_pos (E : EvenFamily) (n f : ℕ) : 0 < E.P n f :=
  prod_pos fun _ hu ↦ pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hu).1).pos _

theorem prime_dvd_P {E : EvenFamily} {n f r : ℕ} (hr : r.Prime) (h : r ∣ E.P n f) :
    orderOf ((2 ^ f : ℕ) : ZMod r) = E.m n := by
  obtain ⟨u, hu, h⟩ := (hr.prime.dvd_finsetProd_iff _).1 h
  obtain ⟨hu, ho⟩ := mem_filter.1 hu
  rwa [(Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hu)).1 (hr.dvd_of_dvd_pow h)]

theorem orderOf_two_pow {u m f : ℕ} (hf : 1 ≤ f) (h : orderOf (2 : ZMod u) = m * f) :
    orderOf ((2 ^ f : ℕ) : ZMod u) = m := by
  push_cast
  rw [orderOf_pow_of_dvd (by omega) (h ▸ dvd_mul_left f m), h, Nat.mul_div_cancel _ (by omega)]

theorem gap_prime : Gap_prime := by
  intro hZ E n f h
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have h9 := mf_ge h
  obtain ⟨u, hu, ho⟩ := hZ 2 (E.m n * f) le_rfl (by omega) (by simp; omega) (by simp; omega)
    (by rintro k ⟨hk, -⟩; omega)
  have ho' : orderOf (2 : ZMod u) = E.m n * f := by simpa using ho
  have h1 := orderOf_two_pow hf ho'
  have h2 := dvd_P (by omega) hf hu h1
  exact ⟨u, hu, ho', h1, h2, hu.one_lt.trans_le (Nat.le_of_dvd (P_pos _ _ _) h2)⟩

end Kourovka.Blueprint
