import KourovkaLean.TrackF.LClass
import KourovkaLean.TrackC.Totient
import KourovkaLean.Blueprint.StatementM
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# TEXT L, Prop. 6.3, and section 4.3: the region

Instead of `φ(k) ≥ 0.2077 k` for `k < 30030` and `φ(k) ≥ √(k/2)` for larger `k`, one bound is used:
`k ≤ φ(k)(log₂ k + 1)`.
-/

namespace Kourovka.Blueprint

open Allowed Finset

namespace TF

theorem Jfin_card {F : Item4.Family} {n : ℕ} (hL : Item4.L F n ≤ n) : (Jfin F n).card ≤ n + 1 := by
  have h1 : Jfin F n ⊆ (Ioc (n / 2) n).image (fun m ↦ 2 * m) ∪ Ioc (n / 2) n := by
    intro k hk
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
    rw [mem_union, mem_image]
    rw [Item4.eta] at h1 h2
    split_ifs at h1 h2 with ho
    · right; rw [mem_Ioc]; omega
    · left
      have := (Nat.not_odd_iff_even.1 ho).two_dvd
      exact ⟨k / 2, by rw [mem_Ioc]; omega, by omega⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_image_le (s := Ioc (n / 2) n) (f := fun m ↦ 2 * m)
  rw [Nat.card_Ioc] at h2 h3
  omega

theorem sum_even {a b : ℕ} (h : a ≤ b) : ∑ m ∈ Ioc a b, 2 * m + a * (a + 1) = b * (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ioc_succ_top (by omega)]; linarith

theorem An_add {F : Item4.Family} {n : ℕ} :
    An F n + (Jfin F n).sup Nat.totient = ∑ k ∈ Jfin F n, k.totient := by
  rw [An]
  refine Nat.sub_add_cancel (Finset.sup_le fun k hk ↦ ?_)
  exact single_le_sum (f := Nat.totient) (fun _ _ ↦ Nat.zero_le _) hk

theorem sup_le_two {F : Item4.Family} {n : ℕ} : (Jfin F n).sup Nat.totient ≤ 2 * n :=
  Finset.sup_le fun k hk ↦ (Nat.totient_le k).trans (mem_Icc.1 (mem_filter.1 hk).1).2

/-- `ℓ (A_n + 2n) ≥ 3n²/4 - 3n/2` for `2n < 2^ℓ`. -/
theorem An_ge {F : Item4.Family} {n l : ℕ} (hn : 4 ≤ n) (hL : n - 1 ≤ Item4.L F n) (hl : 2 * n < 2 ^ l) :
    3 * n ^ 2 ≤ 4 * (l * (An F n + 2 * n)) + 6 * n := by
  have h1 : ∑ m ∈ Ioc (n / 2) (n - 1), (2 * m).totient ≤ An F n + 2 * n := by
    calc _ = ∑ k ∈ (Ioc (n / 2) (n - 1)).image (fun m ↦ 2 * m), k.totient := by
          rw [sum_image fun a _ b _ h ↦ by simpa using h]
      _ ≤ ∑ k ∈ Jfin F n, k.totient := by
          refine sum_le_sum_of_subset fun k hk ↦ ?_
          obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
          rw [mem_Ioc] at hm
          rw [Jfin, mem_filter, mem_Icc, Item4.eta,
            if_neg (Nat.not_odd_iff_even.2 (even_two_mul m))]
          omega
      _ = An F n + (Jfin F n).sup Nat.totient := An_add.symm
      _ ≤ _ := Nat.add_le_add_left sup_le_two _
  have h2 : ∑ m ∈ Ioc (n / 2) (n - 1), 2 * m ≤ l * ∑ m ∈ Ioc (n / 2) (n - 1), (2 * m).totient := by
    rw [mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    rw [mem_Ioc] at hm
    have h3 := le_totient_mul_log (2 * m) (by omega)
    have h4 := Nat.log_lt_of_lt_pow (b := 2) (x := l) (y := 2 * m) (by omega) (by omega)
    calc 2 * m ≤ (2 * m).totient * (Nat.log 2 (2 * m) + 1) := h3
      _ ≤ (2 * m).totient * l := Nat.mul_le_mul_left _ (by omega)
      _ = _ := mul_comm _ _
  have h3 := sum_even (a := n / 2) (b := n - 1) (by omega)
  have h4 := Nat.mul_le_mul_left l h1
  have h5 : n - 1 + 1 = n := by omega
  rw [h5] at h3
  have h6 : 4 * ((n / 2) * (n / 2 + 1)) ≤ n ^ 2 + 2 * n := by
    have h7 : 2 * (n / 2) ≤ n := Nat.mul_div_le _ _
    have h8 := Nat.mul_le_mul h7 h7
    nlinarith [h8, h7]
  have h7 : (n - 1) * n + n = n ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  omega

theorem An_four {F : Item4.Family} {p f n : ℕ} (hR : Item4.Range F p f n) : 4 ≤ An F n := by
  have hL := hR.L_ge
  have hn := hR.n_ge
  have hJ : ∀ k, k ∈ Jfin F n ↔ k ∈ Item4.J F n := fun k ↦ mem_Jfin (by omega) hL.2.1
  obtain ⟨-, h1, h2⟩ := i_15 F p f n hR
  have h3 : 3 ≤ (Jfin F n).card := by
    rw [← Set.ncard_coe_finset]
    convert h1 using 2
    ext k; exact hJ k
  obtain ⟨k₀, hk₀, h4⟩ := exists_mem_eq_sup (Jfin F n) (card_pos.1 (by omega)) Nat.totient
  have h5 := An_add (F := F) (n := n)
  rw [h4, ← add_sum_erase _ _ hk₀] at h5
  have h6 : ((Jfin F n).erase k₀).card • 2 ≤ ∑ k ∈ (Jfin F n).erase k₀, k.totient := by
    refine card_nsmul_le_sum _ _ _ fun k hk ↦ ?_
    have h7 := (h2 k ((hJ k).1 (mem_of_mem_erase hk))).1
    have h8 := Nat.totient_even (show 2 < k by omega)
    have h9 := Nat.totient_pos.2 (show 0 < k by omega)
    obtain ⟨c, hc⟩ := h8
    omega
  rw [card_erase_of_mem hk₀, smul_eq_mul] at h6
  omega

theorem Cn_le {F : Item4.Family} {n : ℕ} {t : ℝ} (hL : Item4.L F n ≤ n) (ht : 0 ≤ t)
    (h : Real.log (2 * n) ≤ t) : Cn F n ≤ (n + 1) * (t + 0.58) := by
  rw [Cn]
  have h1 : ∑ k ∈ Jfin F n, (Real.log k + 0.58) ≤ (Jfin F n).card • (t + 0.58) := by
    refine sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
    have h2 := mem_Icc.1 (mem_filter.1 hk).1
    have h3 : Real.log k ≤ Real.log (2 * n) := by
      refine Real.log_le_log (by exact_mod_cast h2.1) ?_
      exact_mod_cast h2.2
    linarith
  refine h1.trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact_mod_cast Jfin_card hL

theorem log_two_n {n l : ℕ} (hn : 0 < n) (hl : 2 * n < 2 ^ l) :
    Real.log (2 * n) ≤ l * 0.6932 := by
  have h1 : ((2 : ℝ) * n) ≤ 2 ^ l := by exact_mod_cast hl.le
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

/-- `(ln (2n²f + 3))² ≤ a² f/f₀` for `f ≥ f₀`, `a ≥ ln (4n² f₀)`, `a ≥ 2`. -/
theorem log_sq {n f f₀ : ℕ} {a : ℝ} (hn : 2 ≤ n) (h0 : 1 ≤ f₀) (hf : f₀ ≤ f) (ha : 2 ≤ a)
    (h : 2 * Real.log (2 * n) + Real.log f₀ ≤ a) :
    Real.log (2 * n ^ 2 * f + 3) ^ 2 * f₀ ≤ a ^ 2 * f := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf0 : (0 : ℝ) < f₀ := by exact_mod_cast h0
  have hff : (f₀ : ℝ) ≤ f := by exact_mod_cast hf
  have hf1 : (0 : ℝ) < f := by linarith
  have h1f : (1 : ℝ) ≤ f := by exact_mod_cast (h0.trans hf)
  set s := Real.sqrt (f / f₀) with hs
  have hs2 : s ^ 2 = f / f₀ := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [hs]; refine Real.one_le_sqrt.2 ?_
    rwa [le_div_iff₀ hf0, one_mul]
  have h2 : Real.log f = Real.log f₀ + 2 * Real.log s := by
    have : (f : ℝ) = f₀ * s ^ 2 := by rw [hs2]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have h3 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : Real.log (2 * n ^ 2 * f + 3) ≤ a * s := by
    have h5 : (2 * (n : ℝ) ^ 2 * f + 3) ≤ (2 * n) ^ 2 * f := by nlinarith
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h6
    push_cast at h6
    nlinarith
  have h5 : 0 ≤ Real.log (2 * n ^ 2 * f + 3) := Real.log_nonneg (by nlinarith)
  have h6 := pow_le_pow_left₀ h5 h4 2
  calc _ ≤ (a * s) ^ 2 * f₀ := mul_le_mul_of_nonneg_right h6 hf0.le
    _ = a ^ 2 * (s ^ 2 * f₀) := by ring
    _ = _ := by rw [hs2]; field_simp

theorem log_three : (1.09 : ℝ) ≤ Real.log 3 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : (12 : ℝ) ≤ Real.log (3 ^ 11) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h3 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 12).trans (by norm_num)
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

/-- `f ln p ≥ 1.09 f`. -/
theorem logp {F : Item4.Family} {p f n : ℕ} (hR : Item4.Range F p f n) :
    1.09 * (f : ℝ) ≤ f * Real.log p := by
  have h1 : Real.log 3 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hR.three_le)
  have h2 := log_three
  have h3 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  nlinarith

/-- Prop. 6.3 (a), the inequality. -/
theorem region_large {F : Item4.Family} {p f n : ℕ} (hR : Item4.Range F p f n) (hn : 220 ≤ n) :
    ¬ RegionIneq F p f n := by
  intro h
  rw [RegionIneq] at h
  have hL := hR.L_ge
  have hf := hR.f_pos
  set l := Nat.log 2 (2 * n) + 1 with hl
  have h1 : 2 * n < 2 ^ l := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (l - 1) ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
  have hl9 : 9 ≤ l := by
    by_contra h3
    have := Nat.pow_le_pow_right two_pos (show l ≤ 8 by omega)
    omega
  have hnl : 5 * l ^ 2 ≤ 2 * n := by
    rcases Nat.lt_or_ge l 10 with h3 | h3
    · have : l = 9 := by omega
      rw [this]; omega
    · refine le_trans ?_ h2
      have key : ∀ j, 5 * (j + 10) ^ 2 ≤ 2 ^ (j + 9) := by
        intro j
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [show j + 1 + 9 = (j + 9) + 1 by ring, pow_succ 2]
          have h4 : (j + 1 + 10) ^ 2 ≤ 2 * (j + 10) ^ 2 := by
            calc (j + 1 + 10) ^ 2 = j * j + 22 * j + 121 := by ring
              _ ≤ 2 * (j * j) + 40 * j + 200 := by omega
              _ = _ := by ring
          omega
      have h4 := key (l - 10)
      rwa [show l - 10 + 10 = l by omega, show l - 10 + 9 = l - 1 by omega] at h4
  have h3 := An_ge (F := F) (by omega) hL.1 h1
  have h4 := log_two_n (by omega) h1
  have h5 := Cn_le (F := F) hL.2.1 (by positivity : (0 : ℝ) ≤ l * 0.6932) h4
  have h6 := log_sq (n := n) (f := f) (f₀ := 1) (a := 2 * (l * 0.6932)) (by omega) le_rfl hf (by
    have : (9 : ℝ) ≤ l := by exact_mod_cast hl9
    linarith) (by rw [Nat.cast_one, Real.log_one]; linarith)
  have h7 := logp hR
  rw [Nat.cast_one, mul_one] at h6
  have e3 : (3 : ℝ) * n ^ 2 ≤ 4 * (l * (An F n + 2 * n)) + 6 * n := by exact_mod_cast h3
  have e9 : (9 : ℝ) ≤ l := by exact_mod_cast hl9
  have en : (5 : ℝ) * l ^ 2 ≤ 2 * n := by exact_mod_cast hnl
  have ef : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have en2 : (220 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := (An F n : ℝ)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  set N : ℝ := (n : ℝ)
  set l' : ℝ := (l : ℝ)
  set f' : ℝ := (f : ℝ)
  have h8 : A * (1.09 * f') ≤ A * (f' * Real.log p) := mul_le_mul_of_nonneg_left h7 hA0
  have h9 : A * f' * Real.log p = A * (f' * Real.log p) := by ring
  rw [h9] at h
  -- everything is at most a multiple of `f`
  have g1 : A * 1.09 * f' ≤ ((N + 1) * (l' * 0.6932 + 0.58) + 2 * N / 3 +
      3.8 * (2 * (l' * 0.6932)) ^ 2) * f' := by
    have : 0 ≤ (N + 1) * (l' * 0.6932 + 0.58) + 2 * N / 3 := by positivity
    nlinarith
  have g2 := le_of_mul_le_mul_right g1 (by linarith : 0 < f')
  have g3 : l' * (A * 1.09) ≤ l' * ((N + 1) * (l' * 0.6932 + 0.58) + 2 * N / 3 +
      3.8 * (2 * (l' * 0.6932)) ^ 2) := mul_le_mul_of_nonneg_left g2 (by linarith)
  -- everything in terms of `N²`
  have t4 : l' ^ 2 ≤ 0.4 * N := by linarith
  have t5 : l' ≤ 0.0445 * N := by nlinarith
  have t1 : l' * N ≤ 0.0445 * (N * N) := by nlinarith
  have t2 : l' ^ 2 * N ≤ 0.4 * (N * N) := by nlinarith
  have t3 : l' ^ 3 ≤ 0.4 * (l' * N) := by nlinarith
  have t6 : 220 * N ≤ N * N := by nlinarith
  have g3' : 1.09 * (l' * A) ≤ 0.6932 * (l' ^ 2 * N) + 0.6932 * l' ^ 2 + 0.58 * (l' * N) + 0.58 * l' +
      2 / 3 * (l' * N) + 3.8 * (2 * 0.6932) ^ 2 * l' ^ 3 := by
    refine le_of_eq_of_le ?_ (g3.trans (le_of_eq ?_)) <;> ring
  have e3' : 3 * (N * N) ≤ 4 * (l' * A) + 8 * (l' * N) + 6 * N := by
    refine le_of_eq_of_le ?_ (e3.trans (le_of_eq ?_)) <;> ring
  norm_num at g3'
  linarith

/-- Section 4.3. -/
theorem region_f {F : Item4.Family} {p f n : ℕ} (hR : Item4.Range F p f n) (hn : n < 220)
    (h : RegionIneq F p f n) : f ≤ 400 := by
  by_contra hf
  rw [RegionIneq] at h
  have hL := hR.L_ge
  have hn4 := hR.n_ge
  have h7 := logp hR
  have ef : (400 : ℝ) ≤ f := by exact_mod_cast (by omega : 400 ≤ f)
  have l400 : Real.log ((400 : ℕ) : ℝ) ≤ 6.2388 := by
    have h1 : (((400 : ℕ) : ℝ)) ≤ 2 ^ 9 := by norm_num
    have h2 := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2 ⊢; linarith
  have hA4 := An_four hR
  have key : ∀ l : ℕ, 2 * n < 2 ^ l → 4 ≤ l → (An F n : ℝ) * (1.09 * f) ≤
      (n + 1) * (l * 0.6932 + 0.58) + 2 * n / 3 +
        3.8 * ((2 * (l * 0.6932) + 6.2388) ^ 2 * f / 400) := by
    intro l h1 hl
    have el : (4 : ℝ) ≤ l := by exact_mod_cast hl
    have h4 := log_two_n (by omega) h1
    have h5 := Cn_le (F := F) hL.2.1 (by positivity : (0 : ℝ) ≤ l * 0.6932) h4
    have h6 := log_sq (n := n) (f := f) (f₀ := 400) (a := 2 * (l * 0.6932) + 6.2388) (by omega)
      (by norm_num) (by omega) (by linarith) (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (An F n) : (0 : ℝ) ≤ An F n)
    have h9 : (An F n : ℝ) * f * Real.log p = An F n * (f * Real.log p) := by ring
    rw [h9] at h
    have h10 : Real.log (2 * n ^ 2 * f + 3) ^ 2 ≤ (2 * (l * 0.6932) + 6.2388) ^ 2 * f / 400 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast h6
    linarith
  rcases Nat.lt_or_ge n 64 with h64 | h64
  · have h1 := key 7 (by omega) (by norm_num)
    have e1 : (4 : ℝ) ≤ An F n := by exact_mod_cast hA4
    have e2 : (n : ℝ) ≤ 63 := by exact_mod_cast (by omega : n ≤ 63)
    have e3 : (4 : ℝ) * (1.09 * f) ≤ An F n * (1.09 * f) :=
      mul_le_mul_of_nonneg_right e1 (by linarith)
    push_cast at h1
    norm_num at h1
    nlinarith
  · have h1 := key 9 (by omega) (by norm_num)
    have h3 := An_ge (F := F) (l := 9) (by omega) hL.1 (by omega)
    have e3 : (3 : ℝ) * n ^ 2 ≤ 4 * (9 * (An F n + 2 * n)) + 6 * n := by exact_mod_cast h3
    have e2 : (64 : ℝ) ≤ n := by exact_mod_cast h64
    have e4 : (n : ℝ) ≤ 220 := by exact_mod_cast hn.le
    have e5 : (100 : ℝ) ≤ An F n := by nlinarith
    have e6 : (100 : ℝ) * (1.09 * f) ≤ An F n * (1.09 * f) :=
      mul_le_mul_of_nonneg_right e5 (by linarith)
    push_cast at h1
    norm_num at h1
    nlinarith

end TF

open TF

theorem m_43 : M_43 := fun _ _ _ _ hR hn h ↦ region_f hR hn h

end Kourovka.Blueprint
