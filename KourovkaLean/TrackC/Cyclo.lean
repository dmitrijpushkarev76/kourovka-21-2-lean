import KourovkaLean.TrackC.Arith
import KourovkaLean.Lib.Zsigmondy
import KourovkaLean.Item3.Orders

/-!
# Vol. II, Part VII, Lemma VII.4: the lower bound for `P`
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset Polynomial Item3

/-- `Φ_m(q) = q^φ(m) ∏_{d ∣ m} (1 - q^{-d})^{μ(m/d)}`. -/
theorem cyclotomic_eval_eq {q : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : 0 < m) :
    (cyclotomic m ℝ).eval q / q ^ m.totient =
      ∏ x ∈ m.divisorsAntidiagonal, (1 - (1 / q) ^ x.2) ^ (ArithmeticFunction.moebius x.1) := by
  have h0 : q ≠ 0 := by positivity
  have hne : ∀ n : ℕ, 0 < n → 1 - (1 / q) ^ n ≠ 0 := fun n hn ↦ by
    have h1 : (1 / q) ^ n < 1 := pow_lt_one₀ (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith) (by omega)
    linarith
  refine ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := fun n ↦ (cyclotomic n ℝ).eval q / q ^ n.totient)
    (g := fun n ↦ 1 - (1 / q) ^ n) (fun n _ ↦ ?_) hne).1 (fun n hn ↦ ?_) m hm).symm
  · exact div_ne_zero (cyclotomic_pos' n (by linarith)).ne' (by positivity)
  · rw [prod_div_distrib, prod_pow_eq_pow_sum, Nat.sum_totient, ← eval_prod,
      prod_cyclotomic_eq_X_pow_sub_one hn]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    have h1 : q ^ n * (1 / q) ^ n = 1 := by rw [← mul_pow, mul_one_div_cancel h0, one_pow]
    rw [div_eq_iff (by positivity)]
    linarith

theorem half_prod_gt (m : ℕ) : (0.288 : ℝ) < ∏ i ∈ Icc 1 m, (1 - 1 / (2 : ℝ) ^ i) := by
  have h1 : ∏ i ∈ Icc 1 (m + 8), (1 - 1 / (2 : ℝ) ^ i) ≤ ∏ i ∈ Icc 1 m, (1 - 1 / (2 : ℝ) ^ i) := by
    refine prod_subset_ge (Icc_subset_Icc_right (by omega)) (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have := half_pow_le_one i; linarith
    · have : 0 < 1 / (2 : ℝ) ^ i := by positivity
      linarith
  have h2 := prod_half_ge (m + 8) (by omega)
  have h3 : ∏ i ∈ Icc 1 (m + 8), (1 - 1 / (2 : ℝ) ^ i) =
      (1 - 1 / 2 ^ 1) * ∏ i ∈ Icc 2 (m + 8), (1 - 1 / (2 : ℝ) ^ i) := by
    rw [show Icc 1 (m + 8) = insert 1 (Icc 2 (m + 8)) by ext; simp only [mem_insert, mem_Icc]; omega,
      prod_insert (by simp)]
  have h4 : 0 < 1 / (2 : ℝ) ^ (m + 8) := by positivity
  rw [h3] at h1
  nlinarith

/-- `Φ_m(q) > 0.288 q^φ(m)`. -/
theorem cyclotomic_gt {q : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : 0 < m) :
    0.288 * q ^ m.totient < (cyclotomic m ℝ).eval q := by
  have hq0 : 0 < q := by linarith
  have h1 := cyclotomic_eval_eq hq hm
  have h2 : ∏ x ∈ m.divisorsAntidiagonal, (1 - 1 / (2 : ℝ) ^ x.2) ≤
      ∏ x ∈ m.divisorsAntidiagonal, (1 - (1 / q) ^ x.2) ^ (ArithmeticFunction.moebius x.1) := by
    refine Finset.prod_le_prod₀ (fun x _ ↦ by have := half_pow_le_one x.2; linarith) fun x hx ↦ ?_
    have hx2 : x.2 ≠ 0 := fun h ↦ by
      have := (Nat.mem_divisorsAntidiagonal.1 hx).1
      rw [h, mul_zero] at this; omega
    have h3 : (1 / q) ^ x.2 ≤ 1 / 2 ^ x.2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hq) _
    have h4 : 1 / (2 : ℝ) ^ x.2 ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : 0 < (1 / q) ^ x.2 := by positivity
    have h6 : 0 < 1 - (1 / q) ^ x.2 := by linarith
    rcases ArithmeticFunction.moebius_eq_or x.1 with h | h | h
    · rw [h, zpow_zero]; linarith
    · rw [h, zpow_one]; linarith
    · rw [h, zpow_neg_one]
      have : 1 ≤ (1 - (1 / q) ^ x.2)⁻¹ := (one_le_inv₀ h6).2 (by linarith)
      linarith
  have h3 : ∏ x ∈ m.divisorsAntidiagonal, (1 - 1 / (2 : ℝ) ^ x.2) =
      ∏ d ∈ m.divisors, (1 - 1 / (2 : ℝ) ^ d) := by
    rw [← Nat.map_div_left_divisors, prod_map]; rfl
  have h4 : ∏ i ∈ Icc 1 m, (1 - 1 / (2 : ℝ) ^ i) ≤ ∏ d ∈ m.divisors, (1 - 1 / (2 : ℝ) ^ d) := by
    refine prod_subset_ge (fun d hd ↦ ?_) (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have := Nat.mem_divisors.1 hd
      exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos this.1 hm, Nat.le_of_dvd hm this.1⟩
    · have := half_pow_le_one i; linarith
    · have : 0 < 1 / (2 : ℝ) ^ i := by positivity
      linarith
  have h5 := half_prod_gt m
  rw [← h1, h3] at h2
  exact (lt_div_iff₀ (by positivity)).1 (h5.trans_le (h4.trans h2))

/-- `Φ_m(q)` as a natural number. -/
noncomputable def Phi (m q : ℕ) : ℕ := ((cyclotomic m ℤ).eval (q : ℤ)).natAbs

theorem Phi_cast {m q : ℕ} (hq : 2 ≤ q) : (Phi m q : ℝ) = (cyclotomic m ℝ).eval (q : ℝ) := by
  have h1 := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic m ℤ) (q : ℤ)
  rw [map_cyclotomic_int, Int.cast_natCast] at h1
  have h2 : 0 < (cyclotomic m ℤ).eval (q : ℤ) := cyclotomic_pos' m (by exact_mod_cast (by omega))
  rw [h1, Phi, Int.coe_castRingHom, ← Int.cast_natCast (n := Int.natAbs _), Int.natAbs_of_nonneg h2.le]
  simp

theorem Phi_gt {m q : ℕ} (hq : 2 ≤ q) (hm : 0 < m) : (0.288 : ℝ) * (q : ℝ) ^ m.totient < Phi m q := by
  rw [Phi_cast hq]
  exact cyclotomic_gt (by exact_mod_cast hq) hm

theorem Phi_dvd {m q : ℕ} (hq : 1 ≤ q) (hm : 0 < m) : Phi m q ∣ q ^ m - 1 := by
  have h := map_dvd (evalRingHom (q : ℤ)) (cyclotomic.dvd_X_pow_sub_one m ℤ)
  simp only [coe_evalRingHom, eval_sub, eval_pow, eval_X, eval_one] at h
  rw [Phi, ← Int.natCast_dvd_natCast, Int.dvd_natAbs.symm.trans Iff.rfl]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  exact (abs_dvd_abs _ _).2 h

/-- A prime divisor of `Φ_m(q)` that does not divide `m` is a primitive prime. -/
theorem orderOf_of_dvd_Phi {m q x : ℕ} (hx : x.Prime) (h : x ∣ Phi m q) (hxm : ¬ x ∣ m) :
    orderOf (q : ZMod x) = m := by
  have := Fact.mk hx
  have : NeZero (m : ZMod x) := ⟨fun h ↦ hxm ((ZMod.natCast_eq_zero_iff _ _).1 h)⟩
  refine (IsPrimitiveRoot.eq_orderOf (isRoot_cyclotomic_iff.1 ?_)).symm
  have h1 := eval_intCast_map (Int.castRingHom (ZMod x)) (cyclotomic m ℤ) (q : ℤ)
  rw [map_cyclotomic_int, Int.cast_natCast] at h1
  rw [IsRoot.def, h1, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.2 h

/-- Of two bad primes each would be smaller than the other. -/
theorem bad_prime_unique {m q x y : ℕ} (hm : 0 < m) (hx : x.Prime) (hy : y.Prime)
    (hx1 : x ∣ Phi m q) (hy1 : y ∣ Phi m q) (hx2 : x ∣ m) (hy2 : y ∣ m) : x = y := by
  have key : ∀ y z : ℕ, y.Prime → z.Prime → z ∣ Phi m q → y ∣ m → z ∣ m → y ≠ z → y < z := by
    intro y z hy hz hzN hym hzm hne
    obtain ⟨k, m₁, -, hmk, hm₁, -⟩ := cyclotomic_bad_prime hz hm (Int.natCast_dvd.2 hzN) hzm
    have h1 : y ∣ m₁ := by
      rw [hmk] at hym
      refine (hy.dvd_mul.1 hym).resolve_left fun h3 ↦ hne ?_
      exact (Nat.prime_dvd_prime_iff_eq hy hz).1 (hy.dvd_of_dvd_pow h3)
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hz.one_lt) (h1.trans hm₁)
    have := hz.one_lt
    omega
  by_contra hne
  have h1 := key x y hx hy hy1 hx2 hy2 hne
  have h2 := key y x hy hx hx1 hy2 hx2 (Ne.symm hne)
  omega

/-- `Φ_m(q)/P` is 1 or an odd prime divisor of `m`. -/
theorem Phi_dvd_P_mul {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) :
    ∃ r, (r = 1 ∨ (r.Prime ∧ r ∣ E.m n ∧ r ≠ 2)) ∧ Phi (E.m n) (2 ^ f) ∣ E.P n f * r := by
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have hq : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos hf
  have h0 : E.order n f ≠ 0 := order_ne_zero (by omega) hf
  have hPhi := (Phi_dvd (m := E.m n) (show 1 ≤ 2 ^ f by omega) (by omega)).trans
    (pow_m_dvd_order (E := E) (n := n) (f := f) (by omega))
  have hPhi0 : Phi (E.m n) (2 ^ f) ≠ 0 := fun h ↦ h0 (Nat.eq_zero_of_zero_dvd (h ▸ hPhi))
  have hgood : ∀ x : ℕ, x.Prime → ¬ x ∣ E.m n →
      (Phi (E.m n) (2 ^ f)).factorization x ≤ (E.P n f).factorization x := by
    intro x hx hxm
    by_cases hd : x ∣ Phi (E.m n) (2 ^ f)
    · have h1 := pow_dvd_P (E := E) (n := n) (f := f) (by omega) hf hx (orderOf_of_dvd_Phi hx hd hxm)
      exact ((Nat.factorization_le_iff_dvd hPhi0 h0).2 hPhi x).trans
        ((hx.pow_dvd_iff_le_factorization (P_pos _ _ _).ne').1 h1)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  by_cases hbad : ∃ x : ℕ, x.Prime ∧ x ∣ Phi (E.m n) (2 ^ f) ∧ x ∣ E.m n
  · obtain ⟨r, hr, hr1, hr2⟩ := hbad
    refine ⟨r, .inr ⟨hr, hr2, ?_⟩, ?_⟩
    · rintro rfl
      exact odd_pow_sub_one hf (by omega) (hr1.trans (Phi_dvd (by omega) (by omega)))
    · rw [← Nat.factorization_prime_le_iff_dvd hPhi0 (mul_ne_zero (P_pos _ _ _).ne' hr.ne_zero)]
      intro x hx
      rw [Nat.factorization_mul (P_pos _ _ _).ne' hr.ne_zero, add_apply]
      by_cases hxr : x = r
      · subst hxr
        rw [hr.factorization_self]
        by_contra hlt
        have h2 : x ^ 2 ∣ Phi (E.m n) (2 ^ f) :=
          (hx.pow_dvd_iff_le_factorization hPhi0).2 (by omega)
        refine cyclotomic_bad_prime_sq hq (by omega) hx (Int.natCast_dvd.2 hr1) hr2 ?_
        exact_mod_cast Int.natCast_dvd.2 h2
      · by_cases hxm : x ∣ E.m n
        · have : ¬ x ∣ Phi (E.m n) (2 ^ f) := fun hd ↦
            hxr (bad_prime_unique (by omega) hx hr hd hr1 hxm hr2)
          rw [Nat.factorization_eq_zero_of_not_dvd this]; exact Nat.zero_le _
        · exact (hgood x hx hxm).trans (Nat.le_add_right _ _)
  · push Not at hbad
    refine ⟨1, .inl rfl, ?_⟩
    rw [mul_one, ← Nat.factorization_prime_le_iff_dvd hPhi0 (P_pos _ _ _).ne']
    intro x hx
    by_cases hxm : x ∣ E.m n
    · have : ¬ x ∣ Phi (E.m n) (2 ^ f) := fun hd ↦ hbad x hx hd hxm
      rw [Nat.factorization_eq_zero_of_not_dvd this]; exact Nat.zero_le _
    · exact hgood x hx hxm

theorem Phi_le {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) :
    Phi (E.m n) (2 ^ f) ≤ E.P n f * n := by
  obtain ⟨r, hr, hd⟩ := Phi_dvd_P_mul h
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have hr0 : 0 < r := by
    rcases hr with rfl | hr
    · exact one_pos
    · exact hr.1.pos
  refine (Nat.le_of_dvd (Nat.mul_pos (P_pos _ _ _) hr0) hd).trans (Nat.mul_le_mul_left _ ?_)
  rcases hr with rfl | ⟨hr, hr1, hr2⟩
  · omega
  · have h9 : ∀ k, r ∣ 2 * k → 0 < k → r ≤ k := fun k hk h0 ↦ Nat.le_of_dvd h0
      ((hr.dvd_mul.1 hk).resolve_left fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h))
    cases E
    · exact h9 n hr1 (by omega)
    · have : EvenFamily.OmegaPlus.m n = 2 * (n - 1) := by simp only [EvenFamily.m]; omega
      rw [this] at hr1
      exact (h9 (n - 1) hr1 (by omega)).trans (by omega)

theorem lemma_VII4_lower : Lemma_VII4_lower := by
  intro E n f h
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos hf
  have h1 := Phi_gt (m := E.m n) hq (by omega)
  have h2 : (Phi (E.m n) (2 ^ f) : ℝ) ≤ E.P n f * n := by exact_mod_cast Phi_le h
  rw [div_lt_iff₀ hn, pow_mul]
  push_cast at h1
  linarith

end Kourovka.Blueprint
