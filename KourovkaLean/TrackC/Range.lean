import KourovkaLean.TrackC.Arith
import KourovkaLean.TrackC.Totient

/-!
# Vol. II, Part VII, Lemma VII.4: the range (Lemma_VII4_range)

With `k = ⌊log₂ n⌋`, `j = ⌊log₂ f⌋`, `T = 2k + j + 4` one has `M < 2^T`, so all logarithms are
bounded by polynomials in `k, j`, and `(**)` fails by an induction on `k` and `j`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

theorem logb_three_two : Real.logb 3 2 ≤ 12 / 19 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  have h : (2 : ℝ) = ((2 : ℝ) ^ (19 : ℕ)) ^ ((1 : ℝ) / 19) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (3 : ℝ) ^ ((12 : ℝ) / 19) = ((3 : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 19) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h2]
  calc (2 : ℝ) = ((2 : ℝ) ^ (19 : ℕ)) ^ ((1 : ℝ) / 19) := h
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- `(**)` in integers. -/
theorem starStar_bound {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) (hs : StarStar E n f)
    {k j : ℕ} (hk : n < 2 ^ (k + 1)) (hj : f < 2 ^ (j + 1)) (hT : 7 ≤ 2 * k + j) :
    19 * (f * (E.m n).totient) < 24 * (2 * k + j + 4) ^ 2 + 38 * (2 * k + j + 4) + 19 * k + 95 := by
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  obtain ⟨T, hTd⟩ : ∃ T, T = 2 * k + j + 4 := ⟨_, rfl⟩
  have hN : 2 * E.N n f + 1 ≤ 2 ^ T := by
    have h1 : E.N n f ≤ n ^ 2 * f := by
      cases E
      · exact le_rfl
      · simp only [EvenFamily.N]
        refine Nat.mul_le_mul_right _ ?_
        rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : n ^ 2 * f < 2 ^ (2 * k + j + 3) := by
      calc n ^ 2 * f < (2 ^ (k + 1)) ^ 2 * 2 ^ (j + 1) :=
            Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hk.le 2) hj (by positivity)
        _ = 2 ^ (2 * k + j + 3) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h4 : 2 ^ T = 2 * 2 ^ (2 * k + j + 3) := by rw [hTd]; ring
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * E.N n f + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; have : (0 : ℝ) ≤ E.N n f := by positivity
                         linarith
  have hM2 : M ≤ 2 ^ T := by rw [hM]; exact_mod_cast hN
  have hT' : (11 : ℝ) ≤ T := by exact_mod_cast (by omega : 11 ≤ T)
  have hmu : Real.logb 2 M ≤ T := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]; exact hM2
  have hmu0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  have hL : Real.logb 3 M ≤ 12 / 19 * T := by
    calc Real.logb 3 M ≤ Real.logb 3 (2 ^ T) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hM2
      _ = T * Real.logb 3 2 := by rw [Real.logb_pow]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left logb_three_two (by linarith : (0 : ℝ) ≤ T)
          linarith
  have hM3 : 3 ≤ M := by
    have h1 : 1 ≤ E.N n f := by
      cases E
      · exact Nat.mul_pos (by positivity) hf
      · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hf
    have h2 : (1 : ℝ) ≤ E.N n f := by exact_mod_cast h1
    rw [hM]; linarith
  have hL1 : 1 ≤ Real.logb 3 M := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hM3
  have h6L : Real.logb 2 (6 * Real.logb 3 M) ≤ 2 + T := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    have h1 : (T : ℝ) ≤ 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ ((2 : ℝ) + T) = 4 * 2 ^ T := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num
    rw [h2]; linarith
  have hmax : max 9 (2 * Real.logb 3 M + 1) ≤ 24 / 19 * T + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlow : -(k + 3 : ℝ) ≤ Real.logb 2 (0.288 / n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_neg (by norm_num)]
    have h1 : (n : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast hk.le
    have h2 : (2 : ℝ) ^ ((k : ℝ) + 3) = 4 * 2 ^ (k + 1) := by
      rw [show (k : ℝ) + 3 = ((k + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
    rw [h2, inv_eq_one_div, div_le_div_iff₀ (by positivity) hn]
    linarith
  have hs' := hs
  unfold StarStar at hs'
  rw [← hM] at hs'
  have h9 : max 9 (2 * Real.logb 3 M + 1) * Real.logb 2 M ≤ (24 / 19 * T + 1) * T :=
    mul_le_mul hmax hmu hmu0 (by linarith)
  have h10 : (19 : ℝ) * (f * (E.m n).totient) < 24 * T ^ 2 + 38 * T + 19 * k + 95 := by
    nlinarith
  rw [← hTd]
  exact_mod_cast h10

/-- The polynomial on the right side. -/
def G (k j : ℕ) : ℕ := 24 * (2 * k + j + 4) ^ 2 + 38 * (2 * k + j + 4) + 19 * k + 95

theorem G_j (k j : ℕ) : G k (j + 1) ≤ 2 * G k j := by unfold G; nlinarith

theorem G_step (k j : ℕ) : G k (j + 1) ≤ 2 * G k j := G_j k j

theorem range_j {c k j₀ : ℕ} (h : G k j₀ ≤ 2 ^ j₀ * c) : ∀ j, j₀ ≤ j → G k j ≤ 2 ^ j * c := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    calc G k (j + 1) ≤ 2 * G k j := G_j k j
      _ ≤ 2 * (2 ^ j * c) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- `(k + 2) G(k, j) ≤ 19 · 2^j (2^{k+1} - 2)` for `k ≥ k₀`. -/
theorem range_k {j k₀ : ℕ} (hk₀ : 3 ≤ k₀)
    (h : (k₀ + 2) * G k₀ j + 38 * 2 ^ j ≤ 2 ^ j * (19 * 2 ^ (k₀ + 1))) :
    ∀ k, k₀ ≤ k → (k + 2) * G k j + 38 * 2 ^ j ≤ 2 ^ j * (19 * 2 ^ (k + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk' ih =>
    have h1 : (k + 1 + 2) * G (k + 1) j ≤ 2 * ((k + 2) * G k j) := by
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
      unfold G
      ring_nf
      nlinarith [Nat.zero_le (i ^ 2), Nat.zero_le (i * j), Nat.zero_le (j ^ 2), Nat.zero_le (i ^ 3),
        Nat.zero_le (i ^ 2 * j), Nat.zero_le (i * j ^ 2)]
    have h2 : 2 ^ j * (19 * 2 ^ (k + 1 + 1)) = 2 * (2 ^ j * (19 * 2 ^ (k + 1))) := by ring
    rw [h2]
    omega

theorem lemma_VII4_range : Lemma_VII4_range := by
  intro E n f h hs
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 f := ⟨_, rfl⟩
  have hk1 : 2 ^ k ≤ n := hk ▸ Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self one_lt_two n
  have hj1 : 2 ^ j ≤ f := hj ▸ Nat.pow_log_le_self 2 (by omega)
  have hj2 : f < 2 ^ (j + 1) := hj ▸ Nat.lt_pow_succ_log_self one_lt_two f
  have hφ : 2 ^ (k + 1) - 2 ≤ (E.m n).totient * (k + 2) := by
    refine totient_dyadic ?_ ?_ (by omega)
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
  have hφ2 : 2 ≤ (E.m n).totient := by
    have h1 := Nat.totient_pos.2 (show 0 < E.m n by omega)
    have h2 := Nat.totient_even (show 2 < E.m n by omega)
    obtain ⟨a, ha⟩ := h2
    omega
  have hk0 : 1 ≤ k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    omega
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = (E.m n).totient := ⟨_, rfl⟩
  rw [← hφd] at hφ hφ2
  have hfφ : 2 ^ j * φ ≤ f * φ := Nat.mul_le_mul_right _ hj1
  -- the contradiction for `k ≥ 3`
  have hbig : 7 ≤ 2 * k + j → (k + 2) * G k j + 38 * 2 ^ j ≤ 2 ^ j * (19 * 2 ^ (k + 1)) → False := by
    intro hT hG
    have h1 := starStar_bound h hs hk2 hj2 hT
    rw [← hφd] at h1
    have h2 : 19 * (2 ^ j * φ) < G k j := by unfold G; omega
    have h4 : (k + 2) * (19 * (2 ^ j * φ)) < (k + 2) * G k j :=
      Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have h5 : 2 ^ j * 19 * (2 ^ (k + 1) - 2) ≤ 2 ^ j * 19 * (φ * (k + 2)) :=
      Nat.mul_le_mul_left _ hφ
    have h6 : 2 ^ j * 19 * (2 ^ (k + 1) - 2) = 2 ^ j * (19 * 2 ^ (k + 1)) - 38 * 2 ^ j := by
      rw [Nat.mul_sub]; congr 1 <;> ring
    have h7 : 2 ^ j * 19 * (φ * (k + 2)) = (k + 2) * (19 * (2 ^ j * φ)) := by ring
    omega
  constructor
  · by_contra hn
    have hk14 : 14 ≤ k := by
      by_contra hc
      have : 2 ^ (k + 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    refine hbig (by omega) (range_k (k₀ := 14) (by norm_num) ?_ k hk14)
    have := range_j (c := 32766 * 19 / 16) (k := 14) (j₀ := 0) (by decide) j (Nat.zero_le _)
    norm_num at this ⊢
    omega
  · by_contra hf4
    have hj8 : 8 ≤ j := by
      by_contra hc
      have : 2 ^ (j + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    by_cases hk4 : 4 ≤ k
    · refine hbig (by omega) (range_k (k₀ := 4) (by norm_num) ?_ k hk4)
      have := range_j (c := 95) (k := 4) (j₀ := 8) (by decide) j hj8
      norm_num at this ⊢
      omega
    · have h1 := starStar_bound h hs hk2 hj2 (by omega)
      rw [← hφd] at h1
      have h2 : 19 * (2 ^ j * φ) < G k j := by unfold G; omega
      have h4 : 2 ^ j * 2 ≤ 2 ^ j * φ := Nat.mul_le_mul_left _ hφ2
      have h5 : G k j ≤ 2 ^ j * 38 := by
        interval_cases k
        · exact range_j (by decide) j hj8
        · exact range_j (by decide) j hj8
        · exact range_j (by decide) j hj8
      omega

end Kourovka.Blueprint
