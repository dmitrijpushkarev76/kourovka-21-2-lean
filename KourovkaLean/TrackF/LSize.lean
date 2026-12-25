import KourovkaLean.TrackF.LRegion

/-!
# TEXT L, Prop. 6.3: the size inequality in logarithms
-/

namespace Kourovka.Blueprint

open Allowed Finset

namespace TF

theorem log_056 : (-0.58 : ℝ) ≤ Real.log 0.56 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp (-0.58) ^ 50 * Real.exp 1 ^ 29 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  by_contra h
  have h5 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (n := 50) (by norm_num)
  have h6 : (2.7182818283 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 := pow_le_pow_left₀ (by norm_num) h1.le 29
  have h7 : (1 : ℝ) < (0.56 : ℝ) ^ 50 * (2.7182818283 : ℝ) ^ 29 := by norm_num
  have h8 : (0.56 : ℝ) ^ 50 * (2.7182818283 : ℝ) ^ 29 ≤ Real.exp (-0.58) ^ 50 * Real.exp 1 ^ 29 :=
    mul_le_mul h5.le h6 (by positivity) (by positivity)
  linarith

theorem classPart_dvd_Phi {k b : ℕ} (hb : 2 ≤ b) (hk : 0 < k) : classPart k b ∣ Phi k b :=
  classPart_dvd (Phi_pos hb hk).ne' fun _ _ _ ↦ le_rfl

/-- `ln Z_k(q) ≥ φ(k) ln q - ln k - 0.58`. -/
theorem log_Z_ge {k q : ℕ} (hq : 3 ≤ q) (ho : Odd q) (hk : 3 ≤ k) :
    k.totient * Real.log q ≤ Real.log (classPart k q) + (Real.log k + 0.58) := by
  have hZ : (0 : ℝ) < classPart k q := by exact_mod_cast classPart_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := (l_32 q k hq (by omega)).2
  have h2 : (cycAt k q : ℝ) ≤ k * classPart k q := by
    exact_mod_cast (l_31 q k hq ho hk).2.2.1
  have h3 := Real.log_le_log (by positivity) (h1.trans h2)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hk0.ne' hZ.ne', Real.log_pow] at h3
  have := log_056
  linarith

/-- `ln Z_k(q) ≤ φ(k)(ln q + 1/3)`. -/
theorem log_Z_le {k q : ℕ} (hq : 3 ≤ q) (hk : 0 < k) :
    Real.log (classPart k q) ≤ k.totient * (Real.log q + 1 / 3) := by
  have hZ : (0 : ℝ) < classPart k q := by exact_mod_cast classPart_pos
  have hq0 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (classPart k q : ℝ) ≤ Phi k q := by
    exact_mod_cast Nat.le_of_dvd (Phi_pos (by omega) hk) (classPart_dvd_Phi (by omega) hk)
  rw [Phi_cast (by omega)] at h1
  have h2 := h1.trans (Polynomial.cyclotomic_eval_le_add_one_pow_totient (by linarith) k)
  have h3 := Real.log_le_log hZ h2
  rw [Real.log_pow] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h4 : (q : ℝ) + 1 = q * (1 + 1 / q) := by field_simp
  rw [h4, Real.log_mul (by linarith) (by positivity)]
  have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / q by positivity)
  have h6 : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq0
  linarith

theorem log_classProd {F : Item4.Family} {p f n : ℕ} (hR : Item4.Range F p f n) :
    0 < classProd F n (p ^ f) ∧
      An F n * f * Real.log p - Cn F n - 2 * n / 3 ≤ Real.log (classProd F n (p ^ f)) := by
  have hL := hR.L_ge
  have hn := hR.n_ge
  have hf := hR.f_pos
  set q := p ^ f with hq
  have hq3 : 3 ≤ q := hR.three_le.trans (Nat.le_self_pow (by omega) _)
  have ho : Odd q := (hR.prime.odd_of_ne_two hR.odd).pow
  have hJ : ∀ k, k ∈ Jfin F n ↔ k ∈ Item4.J F n := fun k ↦ mem_Jfin (by omega) hL.2.1
  have hk3 : ∀ k ∈ Jfin F n, 3 ≤ k := fun k hk ↦ ((i_15 F p f n hR).2.2 k ((hJ k).1 hk)).1
  obtain ⟨k₀, hk₀, h4⟩ := exists_mem_eq_sup (Jfin F n) ⟨_, (hJ _).2 (Item4.two_L_mem hR)⟩
    fun k ↦ classPart k q
  have hP : classProd F n q = ∏ k ∈ (Jfin F n).erase k₀, classPart k q := by
    rw [classProd, h4, ← mul_prod_erase _ _ hk₀]
    exact Nat.mul_div_cancel_left _ classPart_pos
  have hZ : ∀ k, (0 : ℝ) < classPart k q := fun k ↦ by exact_mod_cast classPart_pos
  refine ⟨by rw [hP]; exact prod_pos fun k _ ↦ classPart_pos, ?_⟩
  have h5 : Real.log (classProd F n q) =
      ∑ k ∈ Jfin F n, Real.log (classPart k q) - Real.log (classPart k₀ q) := by
    rw [hP, Nat.cast_prod, Real.log_prod (fun k _ ↦ (hZ k).ne'), ← add_sum_erase _ _ hk₀]
    ring
  have h6 : (∑ k ∈ Jfin F n, (k.totient : ℝ)) * Real.log q ≤
      ∑ k ∈ Jfin F n, Real.log (classPart k q) + Cn F n := by
    rw [sum_mul, Cn, ← sum_add_distrib]
    exact sum_le_sum fun k hk ↦ log_Z_ge hq3 ho (hk3 k hk)
  have h7 := log_Z_le hq3 (k := k₀) (by have := hk3 k₀ hk₀; omega)
  have h8 : (k₀.totient : ℝ) ≤ ((Jfin F n).sup Nat.totient : ℕ) := by
    exact_mod_cast le_sup (f := Nat.totient) hk₀
  have h9 : (k₀.totient : ℝ) ≤ 2 * n := by
    exact_mod_cast (le_sup (f := Nat.totient) hk₀).trans sup_le_two
  have h10 : ((An F n : ℕ) : ℝ) + ((Jfin F n).sup Nat.totient : ℕ) =
      ∑ k ∈ Jfin F n, (k.totient : ℝ) := by exact_mod_cast An_add (F := F) (n := n)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h11 : Real.log q = f * Real.log p := by rw [hq, Nat.cast_pow, Real.log_pow]
  rw [h5]
  rw [← h10, add_mul] at h6
  have h12 := mul_le_mul_of_nonneg_right h8 hlq
  have h13 : (An F n : ℝ) * f * Real.log p = An F n * Real.log q := by rw [h11]; ring
  rw [h13]
  linarith

theorem log_35 : (3.5 : ℝ) ≤ Real.log 35 ∧ Real.log 35 ≤ 3.6 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 3.5 ^ 2 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    by_contra h
    have h5 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (n := 2) (by norm_num)
    rw [h2] at h5
    have h6 : Real.exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 7
    norm_num at h5 h6; linarith
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 3.6 ^ 5 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    by_contra h
    have h5 := pow_lt_pow_left₀ (not_le.1 h) (Real.exp_pos _).le (n := 5) (by norm_num)
    rw [h2] at h5
    have h6 : (2.7182818283 : ℝ) ^ 18 ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1.le 18
    norm_num at h5 h6; linarith

/-- `ln Ω(X) ≤ 3.8 (ln X)²` for `X ≥ 35`. -/
theorem log_Omega {X : ℕ} (hX : 35 ≤ X) :
    0 < OmegaX X ∧ Real.log (OmegaX X) ≤ 3.8 * Real.log X ^ 2 := by
  have hX' : (35 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set t := Real.log X with ht
  set m := Real.logb 2 X with hm
  have hln := Real.log_two_gt_d9
  have hln' := Real.log_two_lt_d9
  obtain ⟨a1, a2⟩ := log_35
  have ht35 : 3.5 ≤ t := a1.trans (Real.log_le_log (by norm_num) hX')
  have hmt : m * Real.log 2 = t := by
    rw [hm, Real.logb, div_mul_cancel₀]; linarith
  have hm0 : 0 < m := by by_contra h; nlinarith
  have hm1 : m ≤ 1.4427 * t := by nlinarith
  have hm2 : 1 ≤ m := by nlinarith
  have hmX : m ≤ 0.1485 * X := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (X : ℝ) / 35 by positivity)
    rw [Real.log_div hX0.ne' (by norm_num)] at h1
    linarith
  have hO : OmegaX X = 12 * (2 * m + 1) * m * (X : ℝ) ^ (2 * m + 1) := rfl
  have hp : 0 < 12 * (2 * m + 1) * m := by positivity
  have hr : 0 < (X : ℝ) ^ (2 * m + 1) := Real.rpow_pos_of_pos hX0 _
  refine ⟨by rw [hO]; positivity, ?_⟩
  rw [hO, Real.log_mul hp.ne' hr.ne', Real.log_rpow hX0, ← ht]
  have h2 : 12 * (2 * m + 1) * m ≤ (X : ℝ) ^ 2 := by nlinarith
  have h3 := Real.log_le_log hp h2
  rw [Real.log_pow, ← ht] at h3
  push_cast at h3
  nlinarith

end TF

open TF

theorem l_63b : L_63b := by
  intro F p f n hR
  refine ⟨An_four hR, fun h ↦ ?_⟩
  have hL := hR.L_ge
  have hn := hR.n_ge
  have hf := hR.f_pos
  obtain ⟨h1, h2⟩ := log_classProd hR
  have hX : 35 ≤ X0 F f n := by
    have h3 : 4 * 4 ≤ n * Item4.L F n := Nat.mul_le_mul hn hL.2.2
    have h4 : 1 * 16 ≤ f * (n * Item4.L F n) := Nat.mul_le_mul hf h3
    have h5 : 2 * f * (n * Item4.L F n) = 2 * (f * (n * Item4.L F n)) := by ring
    rw [X0]; omega
  obtain ⟨h3, h4⟩ := log_Omega hX
  have h5 := Real.log_le_log (by exact_mod_cast h1) h
  have h6 : ((X0 F f n : ℕ) : ℝ) ≤ 2 * n ^ 2 * f + 3 := by
    have : X0 F f n ≤ 2 * n ^ 2 * f + 3 := by
      rw [X0]
      have h7 := Nat.mul_le_mul_left (2 * f) (Nat.mul_le_mul_left n hL.2.1)
      have h8 : 2 * f * (n * n) = 2 * n ^ 2 * f := by ring
      omega
    exact_mod_cast this
  have hX' : (35 : ℝ) ≤ (X0 F f n : ℕ) := by exact_mod_cast hX
  have h7 := Real.log_le_log (by linarith) h6
  have h8 : 0 ≤ Real.log ((X0 F f n : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h9 := pow_le_pow_left₀ h8 h7 2
  rw [RegionIneq]
  linarith

theorem l_63a : L_63a := by
  intro F p f n hR hn
  by_contra h
  exact region_large hR hn ((l_63b F p f n hR).2 (not_lt.1 h))

end Kourovka.Blueprint
