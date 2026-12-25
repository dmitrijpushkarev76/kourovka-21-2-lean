import KourovkaLean.Blueprint.TextL
import KourovkaLean.TrackC.Cyclo
import KourovkaLean.Item4.TextI

/-!
# TEXT L, Lemmas 3.1, 3.2: cyclotomic values
-/

namespace Kourovka.Blueprint

open Finset

namespace TF

theorem Phi_pos {k b : ℕ} (hb : 2 ≤ b) (hk : 0 < k) : 0 < Phi k b :=
  Nat.pos_of_dvd_of_pos (Phi_dvd (by omega) hk)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by omega)))

/-- `b^k - 1 = ∏_{e ∣ k} Φ_e(b)` in `ℕ`. -/
theorem prod_Phi {k b : ℕ} (hb : 2 ≤ b) (hk : 0 < k) : ∏ e ∈ k.divisors, Phi e b = b ^ k - 1 := by
  have h := congrArg (Polynomial.eval (b : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℤ)
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
  have h1 := congrArg Int.natAbs h
  rw [← Int.natAbsHom_apply, map_prod] at h1
  have h2 : ((b : ℤ) ^ k - 1).natAbs = b ^ k - 1 := by
    have : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
    rw [show (b : ℤ) ^ k - 1 = ((b ^ k - 1 : ℕ) : ℤ) by push_cast [this]; ring, Int.natAbs_natCast]
  rw [h2] at h1
  exact h1

theorem ord_dvd_iff {b x i : ℕ} (hb : 0 < b) : x ∣ b ^ i - 1 ↔ orderOf (b : ZMod x) ∣ i :=
  Item4.dvd_pow_sub_one hb i

theorem Phi_val {k b x : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hx : x.Prime)
    (ho : orderOf (b : ZMod x) = k) : (Phi k b).factorization x = (b ^ k - 1).factorization x := by
  rw [← prod_Phi hb hk, ← Nat.insert_self_properDivisors hk.ne',
    prod_insert Nat.self_notMem_properDivisors]
  have h0 : ∀ e ∈ k.properDivisors, Phi e b ≠ 0 := fun e he ↦
    (Phi_pos hb (Nat.pos_of_mem_properDivisors he)).ne'
  rw [Nat.factorization_mul (Phi_pos hb hk).ne' (prod_ne_zero_iff.2 h0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (n := ∏ _ ∈ _, _), add_zero]
  intro h
  obtain ⟨e, he, h1⟩ := (hx.prime.dvd_finsetProd_iff _).1 h
  have h2 := (ord_dvd_iff (by omega)).1 (h1.trans (Phi_dvd (by omega)
    (Nat.pos_of_mem_properDivisors he)))
  rw [ho] at h2
  exact absurd (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors he) h2)
    (not_le.2 (Nat.mem_properDivisors.1 he).2)

theorem third_prod_gt (m : ℕ) : (0.56 : ℝ) ≤ ∏ i ∈ Icc 1 m, (1 - 1 / (3 : ℝ) ^ i) := by
  have hle : ∀ i : ℕ, 1 / (3 : ℝ) ^ i ≤ 1 := fun i ↦ by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h1 : ∏ i ∈ Icc 1 (m + 8), (1 - 1 / (3 : ℝ) ^ i) ≤ ∏ i ∈ Icc 1 m, (1 - 1 / (3 : ℝ) ^ i) := by
    refine Item3.prod_subset_ge (Icc_subset_Icc_right (by omega)) (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have := hle i; linarith
    · have : 0 < 1 / (3 : ℝ) ^ i := by positivity
      linarith
  have h2 : ∀ j : ℕ, 0.56 * (1 + 1 / (3 : ℝ) ^ (j + 8)) ≤
      ∏ i ∈ Icc 1 (j + 8), (1 - 1 / (3 : ℝ) ^ i) := by
    intro j
    induction j with
    | zero => simp only [zero_add, prod_Icc_succ_top (show 1 ≤ 8 by norm_num),
        prod_Icc_succ_top (show 1 ≤ 7 by norm_num), prod_Icc_succ_top (show 1 ≤ 6 by norm_num),
        prod_Icc_succ_top (show 1 ≤ 5 by norm_num), prod_Icc_succ_top (show 1 ≤ 4 by norm_num),
        prod_Icc_succ_top (show 1 ≤ 3 by norm_num), prod_Icc_succ_top (show 1 ≤ 2 by norm_num),
        Icc_self, prod_singleton]; norm_num
    | succ j ih =>
      rw [show j + 1 + 8 = (j + 8) + 1 by ring, prod_Icc_succ_top (by omega)]
      have h3 : 1 / (3 : ℝ) ^ (j + 8 + 1) = 1 / 3 ^ (j + 8) / 3 := by rw [pow_succ]; field_simp
      rw [h3]
      have h4 := hle (j + 8)
      have h5 : 0 < 1 / (3 : ℝ) ^ (j + 8) := by positivity
      generalize 1 / (3 : ℝ) ^ (j + 8) = x at *
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      nlinarith
  have h3 := h2 m
  have h4 : 0 < 1 / (3 : ℝ) ^ (m + 8) := by positivity
  linarith

/-- `Φ_m(q) ≥ 0.56 q^φ(m)` for `q ≥ 3`; the proof is that of `cyclotomic_gt`. -/
theorem cyclotomic_ge {q : ℝ} (hq : 3 ≤ q) {m : ℕ} (hm : 0 < m) :
    0.56 * q ^ m.totient ≤ (Polynomial.cyclotomic m ℝ).eval q := by
  have hq0 : 0 < q := by linarith
  have hle : ∀ i : ℕ, 1 / (3 : ℝ) ^ i ≤ 1 := fun i ↦ by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h1 := cyclotomic_eval_eq (by linarith : 2 ≤ q) hm
  have h2 : ∏ x ∈ m.divisorsAntidiagonal, (1 - 1 / (3 : ℝ) ^ x.2) ≤
      ∏ x ∈ m.divisorsAntidiagonal, (1 - (1 / q) ^ x.2) ^ (ArithmeticFunction.moebius x.1) := by
    refine Finset.prod_le_prod₀ (fun x _ ↦ by have := hle x.2; linarith) fun x hx ↦ ?_
    have hx2 : x.2 ≠ 0 := fun h ↦ by
      have := (Nat.mem_divisorsAntidiagonal.1 hx).1
      rw [h, mul_zero] at this; omega
    have h3 : (1 / q) ^ x.2 ≤ 1 / 3 ^ x.2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hq) _
    have h4 : 1 / (3 : ℝ) ^ x.2 ≤ 1 / 3 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : 0 < (1 / q) ^ x.2 := by positivity
    have h6 : 0 < 1 - (1 / q) ^ x.2 := by linarith
    rcases ArithmeticFunction.moebius_eq_or x.1 with h | h | h
    · rw [h, zpow_zero]; linarith
    · rw [h, zpow_one]; linarith
    · rw [h, zpow_neg_one]
      have : 1 ≤ (1 - (1 / q) ^ x.2)⁻¹ := (one_le_inv₀ h6).2 (by linarith)
      linarith
  have h3 : ∏ x ∈ m.divisorsAntidiagonal, (1 - 1 / (3 : ℝ) ^ x.2) =
      ∏ d ∈ m.divisors, (1 - 1 / (3 : ℝ) ^ d) := by
    rw [← Nat.map_div_left_divisors, prod_map]; rfl
  have h4 : ∏ i ∈ Icc 1 m, (1 - 1 / (3 : ℝ) ^ i) ≤ ∏ d ∈ m.divisors, (1 - 1 / (3 : ℝ) ^ d) := by
    refine Item3.prod_subset_ge (fun d hd ↦ ?_) (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have := Nat.mem_divisors.1 hd
      exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos this.1 hm, Nat.le_of_dvd hm this.1⟩
    · have := hle i; linarith
    · have : 0 < 1 / (3 : ℝ) ^ i := by positivity
      linarith
  have h5 := third_prod_gt m
  rw [← h1, h3] at h2
  exact (le_div_iff₀ (by positivity)).1 (h5.trans (h4.trans h2))

end TF

open TF

theorem l_31 : L_31 := by
  intro b k hb hbo hk
  have hb2 : 2 ≤ b := by omega
  have hk0 : 0 < k := by omega
  have hN0 : Phi k b ≠ 0 := (Phi_pos hb2 hk0).ne'
  have h1 : ∀ x : ℕ, x.Prime → x ∣ Phi k b → orderOf (b : ZMod x) ≠ k →
      x ∣ k ∧ ¬ x ^ 2 ∣ Phi k b := by
    intro x hx hxN hxo
    have hxk : x ∣ k := by
      by_contra h; exact hxo (orderOf_of_dvd_Phi hx hxN h)
    refine ⟨hxk, fun h ↦ cyclotomic_bad_prime_sq hb2 hk hx (Int.natCast_dvd.2 hxN) hxk ?_⟩
    have := Int.natCast_dvd.2 h
    exact_mod_cast this
  have h2 : ∃ g, g ∣ k ∧ Squarefree g ∧ Phi k b = classPart k b * g := by
    set B := (Phi k b).primeFactors.filter (fun x ↦ ¬ orderOf (b : ZMod x) = k) with hB
    have hBm : ∀ x ∈ B, x.Prime ∧ x ∣ Phi k b ∧ orderOf (b : ZMod x) ≠ k := fun x hx ↦ by
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      exact ⟨Nat.prime_of_mem_primeFactors h3, Nat.dvd_of_mem_primeFactors h3, h4⟩
    have hfac : Phi k b = classPart k b * ∏ x ∈ B, x ^ (Phi k b).factorization x := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0, Finsupp.prod,
        Nat.support_factorization]
      exact (prod_filter_mul_prod_filter_not _ (fun x ↦ orderOf (b : ZMod x) = k) _).symm
    have hB1 : B.card ≤ 1 := card_le_one.2 fun x hx y hy ↦ by
      obtain ⟨a1, a2, a3⟩ := hBm x hx
      obtain ⟨b1, b2, b3⟩ := hBm y hy
      exact bad_prime_unique hk0 a1 b1 a2 b2 (h1 x a1 a2 a3).1 (h1 y b1 b2 b3).1
    refine ⟨_, ?_, ?_, hfac⟩
    all_goals
      rcases card_le_one_iff_subset_singleton.1 hB1 with ⟨x, hx⟩
      rcases subset_singleton_iff.1 hx with h3 | h3
      · rw [h3, prod_empty]; first | exact one_dvd _ | exact squarefree_one
      · obtain ⟨a1, a2, a3⟩ := hBm x (by rw [h3]; exact mem_singleton_self x)
        obtain ⟨a4, a5⟩ := h1 x a1 a2 a3
        have a6 : (Phi k b).factorization x = 1 := by
          have h6 := (a1.dvd_iff_one_le_factorization hN0).1 a2
          have h7 := mt (a1.pow_dvd_iff_le_factorization hN0).2 a5
          omega
        rw [h3, prod_singleton, a6, pow_one]
        first | exact a4 | exact a1.prime.squarefree
  refine ⟨h1, h2, ?_, fun x hx ho ↦ Phi_val hb2 hk0 hx ho, fun h3 ↦ ?_⟩
  · obtain ⟨g, g1, -, g3⟩ := h2
    change Phi k b ≤ _
    rw [g3, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hk0 g1)
  · have ho : orderOf (b : ZMod 2) = 1 := by
      rw [orderOf_eq_one_iff]
      exact (ZMod.natCast_eq_one_iff_odd).2 hbo
    obtain ⟨j, m₁, h4, h5, h6, -⟩ := cyclotomic_bad_prime Nat.prime_two hk0 (Int.natCast_dvd.2 h3)
      (h1 2 Nat.prime_two h3 (by rw [ho]; omega)).1
    obtain rfl : m₁ = 1 := Nat.dvd_one.1 (by simpa using h6)
    rw [mul_one] at h5
    have h7 : 2 ≤ j := by
      by_contra h8
      obtain rfl : j = 1 := by omega
      omega
    rw [h5, show 4 = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 h7

theorem l_32 : L_32 := by
  intro b k hb hk
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hP : (cycAt k b : ℝ) = (Polynomial.cyclotomic k ℝ).eval (b : ℝ) := Phi_cast (by omega)
  refine ⟨?_, ?_⟩
  · have h1 := Polynomial.sub_one_pow_totient_le_cyclotomic_eval hb1 k
    rw [← hP] at h1
    have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by push_cast [show 1 ≤ b by omega]; ring
    rw [← h2] at h1
    exact_mod_cast h1
  · rw [hP]; exact cyclotomic_ge (by exact_mod_cast hb) (by omega)

end Kourovka.Blueprint
