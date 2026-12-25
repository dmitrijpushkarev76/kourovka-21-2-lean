import KourovkaLean.Item3.PParts2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Item 3: order bounds, and the small exponents of 5.3 (i), (ii)
-/

namespace Kourovka.Item3

open Finset

/-! ### Products -/

theorem prod_half_ge (M : ℕ) (hM : 8 ≤ M) :
    0.5795 * (1 - 1 / 2 ^ 8 + 1 / (2 : ℝ) ^ M) ≤
      ∏ i ∈ Icc 2 M, (1 - 1 / (2 : ℝ) ^ i) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [prod_Icc_succ_top]
  | succ M hM ih =>
    rw [prod_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < 1 / 2 ^ M := by positivity
    have h2 : 1 / (2 : ℝ) ^ M ≤ 1 / 2 ^ 8 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hM)
    have h3 : 1 / (2 : ℝ) ^ (M + 1) = 1 / 2 ^ M / 2 := by rw [pow_succ]; field_simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - 1 / (2 : ℝ) ^ M / 2 by
      have : (1 : ℝ) / 2 ^ 8 = 1 / 256 := by norm_num
      linarith)
    refine le_trans ?_ h4
    generalize (1 : ℝ) / 2 ^ M = b at *
    norm_num at h2 ⊢
    nlinarith

theorem prod_subset_ge {S T : Finset ℕ} (h : S ⊆ T) {f : ℕ → ℝ} (h0 : ∀ i ∈ T, 0 ≤ f i)
    (h1 : ∀ i ∈ T, f i ≤ 1) : ∏ i ∈ T, f i ≤ ∏ i ∈ S, f i := by
  rw [← prod_sdiff h]
  refine mul_le_of_le_one_left (prod_nonneg fun i hi ↦ h0 i (h hi)) ?_
  exact prod_le_one₀ (fun i hi ↦ h0 i (mem_sdiff.1 hi).1) fun i hi ↦ h1 i (mem_sdiff.1 hi).1

theorem inv_pow_le {w i : ℕ} (hw : 2 ≤ w) : 1 / (w : ℝ) ^ i ≤ 1 / 2 ^ i :=
  one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hw) i)

theorem half_pow_le_one (i : ℕ) : 1 / (2 : ℝ) ^ i ≤ 1 := by
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

theorem productBound : ProductBound := by
  intro w N S ε hw hS hε
  have hw0 : (0 : ℝ) < w := by positivity
  have h1 : (w : ℝ) ^ N * ∏ i ∈ S, ((w : ℝ) ^ i - ε i) =
      (w : ℝ) ^ (N + ∑ i ∈ S, i) * ∏ i ∈ S, (1 - ε i / (w : ℝ) ^ i) := by
    rw [pow_add, mul_assoc, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    field_simp
  have h2 : (0.577 : ℝ) ≤ ∏ i ∈ S, (1 - ε i / (w : ℝ) ^ i) := by
    let M := max 8 (S.sup id)
    have h3 := prod_half_ge M (le_max_left _ _)
    have h4 : S ⊆ Icc 2 M := fun i hi ↦
      mem_Icc.2 ⟨hS i hi, (le_sup (f := id) hi).trans (le_max_right _ _)⟩
    have h5 := prod_subset_ge (f := fun i ↦ 1 - 1 / (2 : ℝ) ^ i) h4
      (fun i _ ↦ sub_nonneg.2 (half_pow_le_one i))
      (fun i _ ↦ by have : (0 : ℝ) < 1 / 2 ^ i := by positivity
                    linarith)
    have h6 : ∏ i ∈ S, (1 - 1 / (2 : ℝ) ^ i) ≤ ∏ i ∈ S, (1 - ε i / (w : ℝ) ^ i) := by
      gcongr ∏ i ∈ S, ?_ with i hi
      · intro i _; exact sub_nonneg.2 (half_pow_le_one i)
      · refine sub_le_sub_left (le_trans ?_ (inv_pow_le hw)) 1
        gcongr
        rcases hε i with h | h <;> rw [h] <;> norm_num
    have h7 : (0 : ℝ) < 1 / 2 ^ M := by positivity
    refine le_trans ?_ (h3.trans (h5.trans h6))
    generalize (1 : ℝ) / 2 ^ M = b at h7
    norm_num
    linarith
  rw [h1, mul_comm]
  gcongr

theorem prod_quarter_ge (M : ℕ) (hM : 3 ≤ M) :
    0.692 * (1 - 1 / 192 + 1 / 3 * (1 / 4 ^ M)) ≤ ∏ i ∈ Icc 1 M, (1 - 1 / (4 : ℝ) ^ i) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [prod_Icc_succ_top]
  | succ M hM ih =>
    rw [prod_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < 1 / 4 ^ M := by positivity
    have h2 : 1 / (4 : ℝ) ^ M ≤ 1 / 4 ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hM)
    have h3 : 1 / (4 : ℝ) ^ (M + 1) = 1 / 4 ^ M / 4 := by rw [pow_succ]; field_simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - 1 / (4 : ℝ) ^ M / 4 by
      have : (1 : ℝ) / 4 ^ 3 = 1 / 64 := by norm_num
      linarith)
    refine le_trans ?_ h4
    generalize (1 : ℝ) / 4 ^ M = b at *
    norm_num at h2 ⊢
    nlinarith

theorem productBoundD : ProductBoundD := by
  intro w ℓ ε hw hℓ hε
  have h1 : ∏ i ∈ Icc 1 (ℓ - 1), (1 - 1 / (4 : ℝ) ^ i) ≤
      ∏ i ∈ Icc 1 (ℓ - 1), (1 - 1 / (w : ℝ) ^ (2 * i)) := by
    have hq : ∀ i : ℕ, 1 / (4 : ℝ) ^ i = 1 / 2 ^ (2 * i) := fun i ↦ by rw [pow_mul]; norm_num
    gcongr ∏ i ∈ _, ?_ with i hi
    · intro i _; rw [hq]; exact sub_nonneg.2 (half_pow_le_one _)
    · rw [hq]; exact sub_le_sub_left (inv_pow_le hw) 1
  have h2 := prod_quarter_ge (ℓ - 1) (by omega)
  have h3 : (15 / 16 : ℝ) ≤ 1 - ε / (w : ℝ) ^ ℓ := by
    have h4 : 1 / (w : ℝ) ^ ℓ ≤ 1 / 2 ^ 4 := (inv_pow_le hw).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hℓ))
    have h5 : ε / (w : ℝ) ^ ℓ ≤ 1 / (w : ℝ) ^ ℓ := by
      gcongr
      rcases hε with h | h <;> rw [h] <;> norm_num
    norm_num at h4 ⊢
    norm_num at h5
    linarith
  have h6 : (0 : ℝ) < 1 / 4 ^ (ℓ - 1) := by positivity
  have h7 : (0.688 : ℝ) ≤ ∏ i ∈ Icc 1 (ℓ - 1), (1 - 1 / (w : ℝ) ^ (2 * i)) := by
    refine le_trans ?_ (h2.trans h1)
    nlinarith
  calc (0.64 : ℝ) ≤ 0.688 * (15 / 16) := by norm_num
    _ ≤ _ := by gcongr

theorem sub_one_ge {x : ℝ} (hx : 2 ≤ x) (k : ℕ) : (1 - 1 / 2 ^ k) * x ^ k ≤ x ^ k - 1 := by
  have h1 : (2 : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (by norm_num) hx k
  have h2 : 1 ≤ 1 / 2 ^ k * x ^ k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  linarith

theorem add_one_le {x : ℝ} (hx : 2 ≤ x) (k : ℕ) : x ^ k + 1 ≤ (1 + 1 / 2 ^ k) * x ^ k := by
  have h1 : (2 : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (by norm_num) hx k
  have h2 : 1 ≤ 1 / 2 ^ k * x ^ k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  linarith

theorem twistedOrderBounds : TwistedOrderBounds := by
  constructor
  · intro w hw
    have hx : (2 : ℝ) ≤ w := by exact_mod_cast hw
    generalize (w : ℝ) = x at hx
    have h1 := sub_one_ge hx 6
    have h2 := sub_one_ge hx 2
    calc 0.73 * x ^ 28 ≤ x ^ 12 * x ^ 8 * ((1 - 1 / 2 ^ 6) * x ^ 6) * ((1 - 1 / 2 ^ 2) * x ^ 2) := by
          have : 0 ≤ x ^ 28 := by positivity
          have e : x ^ 12 * x ^ 8 * ((1 - 1 / 2 ^ 6) * x ^ 6) * ((1 - 1 / 2 ^ 2) * x ^ 2) =
            (63 / 64 * (3 / 4)) * x ^ 28 := by ring
          rw [e]; gcongr; norm_num
      _ ≤ _ := by
          have : (0 : ℝ) ≤ x ^ 4 + 1 := by positivity
          have h3 : (0 : ℝ) ≤ (1 - 1 / 2 ^ 6) * x ^ 6 := by
            have : (0 : ℝ) ≤ x ^ 6 := by positivity
            norm_num; linarith
          have h4 : (0 : ℝ) ≤ (1 - 1 / 2 ^ 2) * x ^ 2 := by
            have : (0 : ℝ) ≤ x ^ 2 := by positivity
            norm_num; linarith
          have h5 := h3.trans h1
          have h6 := h4.trans h2
          have h7 : x ^ 8 ≤ x ^ 8 + x ^ 4 + 1 := by linarith
          generalize x ^ 6 - 1 = A at h1 h5 ⊢
          generalize x ^ 2 - 1 = B at h2 h6 ⊢
          gcongr
  · intro w hw
    have hx : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have key : 0.46 * (w : ℝ) ^ 26 ≤ (w : ℝ) ^ 12 * ((w : ℝ) ^ 6 + 1) * ((w : ℝ) ^ 4 - 1) *
        ((w : ℝ) ^ 3 + 1) * ((w : ℝ) - 1) := by
      generalize (w : ℝ) = x at hx
      have h1 := sub_one_ge hx 4
      have h2 : x / 2 ≤ x - 1 := by linarith
      have h0 : 0 ≤ x := by linarith
      have h3 : (0 : ℝ) ≤ (1 - 1 / 2 ^ 4) * x ^ 4 := by
        have : (0 : ℝ) ≤ x ^ 4 := by positivity
        norm_num; linarith
      calc 0.46 * x ^ 26 ≤ x ^ 12 * x ^ 6 * ((1 - 1 / 2 ^ 4) * x ^ 4) * x ^ 3 * (x / 2) := by
            have e : x ^ 12 * x ^ 6 * ((1 - 1 / 2 ^ 4) * x ^ 4) * x ^ 3 * (x / 2) =
              (15 / 32) * x ^ 26 := by ring
            rw [e]; gcongr; norm_num
        _ ≤ _ := by
            have h5 := h3.trans h1
            have h6 : x ^ 6 ≤ x ^ 6 + 1 := by linarith
            have h7 : x ^ 3 ≤ x ^ 3 + 1 := by linarith
            generalize x ^ 4 - 1 = A at h1 h5 ⊢
            gcongr
    have h5 : (0 : ℝ) ≤ (w : ℝ) ^ 26 := by positivity
    split_ifs
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_one]; linarith

/-! ### 5.3 (i), (ii) -/

theorem two_mul_succ_le (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem sq_le (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have := two_mul_succ_le n
    rw [pow_succ 3]; nlinarith

theorem cube_le (n : ℕ) : n ^ 3 ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := sq_le n
    have h2 := two_mul_succ_le n
    have e : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [pow_succ 3 (n + 1)]
    nlinarith

theorem half_ge {n k : ℕ} (h : 2 * k ≤ n * (n - 1)) : k ≤ n * (n - 1) / 2 := by omega

theorem textC_53_i : TextC_53_i := by
  intro n p hn hp
  have h1 : n + 2 ≤ n * (n - 1) / 2 := by
    refine half_ge ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega]; nlinarith
  calc n ^ 2 ≤ 3 ^ n := sq_le n
    _ ≤ p ^ n := Nat.pow_le_pow_left hp n
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem textC_53_ii : TextC_53_ii := by
  intro n p hn hp
  have h1 : n + 5 ≤ n * (n - 1) / 2 := by
    refine half_ge ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega]; nlinarith
  calc n ^ 3 ≤ 3 ^ (n + 1) := cube_le n
    _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem suppH_53_i : SuppH_53_i := by
  intro n p f hn hp hf
  have h1 : 2 * n + 2 ≤ f * n ^ 2 := by nlinarith
  calc (2 * n + 1) ^ 2 ≤ (3 ^ n) ^ 2 := Nat.pow_le_pow_left (two_mul_succ_le n) 2
    _ = 3 ^ (2 * n) := by rw [← pow_mul, mul_comm]
    _ ≤ p ^ (2 * n) := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem suppH_53_ii : SuppH_53_ii := by
  intro n p f hn hp hf
  have h1 : 3 * n + 4 ≤ f * n ^ 2 := by nlinarith
  calc (2 * n + 1) ^ 3 ≤ (3 ^ n) ^ 3 := Nat.pow_le_pow_left (two_mul_succ_le n) 3
    _ = 3 ^ (3 * n) := by rw [← pow_mul, mul_comm]
    _ ≤ p ^ (3 * n) := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem gcd_le_two {a b : ℤ} (h : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ 2) : Int.gcd a b ≤ 2 := by
  have h1 := h (Int.gcd a b) (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  exact Nat.le_of_dvd (by norm_num) (by exact_mod_cast h1)

theorem torusGcd : TorusGcd := by
  refine ⟨fun w ↦ gcd_le_two fun d h1 h2 ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have := dvd_sub h2 h1; ring_nf at this; exact this
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 2 ^ m := ⟨_, rfl⟩
    have e1 : (2 : ℤ) ^ (2 * m + 1) = 2 * r ^ 2 := by rw [hr]; ring
    have e2 : (2 : ℤ) ^ (m + 1) = 2 * r := by rw [hr]; ring
    rw [e1, e2]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨gcd_le_two fun d h1 h2 ↦ ?_, gcd_le_two fun d h1 h2 ↦ ?_⟩,
      gcd_le_two fun d h1 h2 ↦ ?_⟩
    · have := dvd_sub (h2.mul_right (2 * r ^ 2 - 2 * r + 1)) (h1.mul_right (2 * r ^ 2 + 1))
      ring_nf at this; exact this
    · have := dvd_sub (h2.mul_right (2 * r ^ 2 + 2 * r + 1)) (h1.mul_right (2 * r ^ 2 + 1))
      ring_nf at this; exact this
    · -- `d` is odd and divides `4 r = 2^{m+2}`
      have h3 : d ∣ 2 ^ (m + 2) := by
        have := dvd_sub h1 h2
        convert this using 1; rw [pow_add, ← hr]; ring
      have h4 : IsCoprime (2 * r ^ 2 + 2 * r + 1) (2 ^ (m + 2)) :=
        IsCoprime.pow_right ⟨1, -(r ^ 2 + r), by ring⟩
      exact (h4.isUnit_of_dvd' h1 h3).dvd
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 3 ^ m := ⟨_, rfl⟩
    have e1 : (3 : ℤ) ^ (2 * m + 1) = 3 * r ^ 2 := by rw [hr]; ring
    have e2 : (3 : ℤ) ^ (m + 1) = 3 * r := by rw [hr]; ring
    rw [e1, e2]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    -- `(w + 3r + 1)(w - 3r + 1) = w² - w + 1`
    have k1 : ∀ d : ℤ, d ∣ 3 * r ^ 2 - 1 → d ∣ (3 * r ^ 2 + 3 * r + 1) * (3 * r ^ 2 - 3 * r + 1) →
        d ∣ 2 := fun d h1 h2 ↦ by
      have := dvd_sub h2 (h1.mul_right (3 * r ^ 2))
      ring_nf at this
      exact (isUnit_of_dvd_one this).dvd
    have k2 : ∀ d : ℤ, d ∣ 3 * r ^ 2 + 1 → d ∣ (3 * r ^ 2 + 3 * r + 1) * (3 * r ^ 2 - 3 * r + 1) →
        d ∣ 2 := fun d h1 h2 ↦ by
      have h3 := dvd_sub h2 (h1.mul_right (3 * r ^ 2 - 2))
      ring_nf at h3
      have h4 := dvd_sub h1 (h3.mul_right (r ^ 2))
      ring_nf at h4
      exact (isUnit_of_dvd_one h4).dvd
    refine ⟨⟨gcd_le_two fun d h1 h2 ↦ ?_, gcd_le_two fun d h1 h2 ↦ ?_,
      gcd_le_two fun d h1 h2 ↦ ?_⟩, ⟨gcd_le_two fun d h1 h2 ↦ ?_, gcd_le_two fun d h1 h2 ↦ ?_⟩,
      gcd_le_two fun d h1 h2 ↦ ?_⟩
    · have := dvd_sub h2 h1; ring_nf at this; exact this
    · exact k1 d h1 (h2.mul_right _)
    · exact k1 d h1 (h2.mul_left _)
    · exact k2 d h1 (h2.mul_right _)
    · exact k2 d h1 (h2.mul_left _)
    · have h3 : d ∣ 2 * 3 ^ (m + 1) := by
        have := dvd_sub h1 h2
        convert this using 1; rw [pow_add, ← hr]; ring
      have h4 : IsCoprime (3 * r ^ 2 + 3 * r + 1) (3 ^ (m + 1)) :=
        IsCoprime.pow_right ⟨1, -(r ^ 2 + r), by ring⟩
      exact (IsCoprime.of_isCoprime_of_dvd_left h4 h1).dvd_of_dvd_mul_right h3

end Kourovka.Item3
