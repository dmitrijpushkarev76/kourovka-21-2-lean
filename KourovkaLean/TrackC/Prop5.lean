import KourovkaLean.TrackC.Upper
import KourovkaLean.TrackC.Totient
import KourovkaLean.TrackC.Table

/-!
# Vol. II, Part VII, Proposition 5, numerical part

Difference from the source: inequality (1), which compares the 3-parts of `u!` and `|S|`, is
replaced by `2^u ≤ u!/2 ≤ |S|`. With `0.288 · 2^{f φ(2n)} < n P = n u` this leaves 12 pairs
`(n, f)`. In 11 of them `k ≥ w` for a prime `w` with `ord_w(q) = 2n`, and a prime `z ≤ w` does not
divide `|S|`; the last one is `Sp₁₂(2)`, as in the source.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

theorem two_pow_le_factorial {n : ℕ} (h : 5 ≤ n) : 2 ^ (n + 1) ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem order_Sp_le (n f : ℕ) : EvenFamily.order .Sp n f ≤ 2 ^ (f * (2 * n ^ 2 + n)) := by
  have h1 : ∏ i ∈ Icc 1 n, ((2 ^ f) ^ (2 * i) - 1) ≤ (2 ^ f) ^ (n * (n + 1)) := by
    rw [← sum_Icc_two_mul]
    exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
  calc EvenFamily.order .Sp n f ≤ (2 ^ f) ^ n ^ 2 * (2 ^ f) ^ (n * (n + 1)) :=
        Nat.mul_le_mul_left _ h1
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- A prime `u > 3` divides `k!` only once if `u ≤ k ≤ u + 3`. -/
theorem sq_not_dvd_factorial {u k : ℕ} (hu : u.Prime) (h3 : 3 < u) (h1 : u ≤ k) (h2 : k ≤ u + 3) :
    ¬ u ^ 2 ∣ k.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, k = u + j := ⟨k - u, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h0 : ¬ (v + 1) ∣ v.factorial := fun h ↦ by have := (hu.dvd_factorial).1 h; omega
  have hj : ∀ i, 0 < i → i ≤ 3 → ¬ (v + 1) ∣ v + 1 + i := fun i hi hi' h ↦ by
    have := Nat.le_of_dvd hi ((Nat.dvd_add_right dvd_rfl).1 h); omega
  have key : ∀ R, ¬ (v + 1) ∣ R → ¬ (v + 1) ^ 2 ∣ R * ((v + 1) * v.factorial) := by
    intro R hR h
    rw [pow_two, show R * ((v + 1) * v.factorial) = (v + 1) * (R * v.factorial) by ring] at h
    rcases hu.dvd_mul.1 (Nat.dvd_of_mul_dvd_mul_left hu.pos h) with h | h
    · exact hR h
    · exact h0 h
  have hm : ∀ a b, ¬ (v + 1) ∣ a → ¬ (v + 1) ∣ b → ¬ (v + 1) ∣ a * b := fun a b ha hb h ↦
    (hu.dvd_mul.1 h).elim ha hb
  have hj3 : j ≤ 3 := by omega
  have e0 : (v + 1).factorial = (v + 1) * v.factorial := Nat.factorial_succ v
  have e1 : (v + 1 + 1).factorial = (v + 1 + 1) * ((v + 1) * v.factorial) := by
    rw [Nat.factorial_succ, e0]
  have e2 : (v + 1 + 2).factorial = ((v + 1 + 2) * (v + 1 + 1)) * ((v + 1) * v.factorial) := by
    rw [Nat.factorial_succ, e1]; ring
  have e3 : (v + 1 + 3).factorial =
      ((v + 1 + 3) * ((v + 1 + 2) * (v + 1 + 1))) * ((v + 1) * v.factorial) := by
    rw [Nat.factorial_succ, e2]; ring
  have a1 := hj 1 one_pos (by norm_num)
  have a2 := hj 2 two_pos (by norm_num)
  have a3 := hj 3 (by norm_num) le_rfl
  interval_cases j
  · rw [add_zero, e0]
    simpa using key 1 (by simpa using hu.ne_one)
  · rw [e1]; exact key _ a1
  · rw [e2]; exact key _ (hm _ _ a2 a1)
  · rw [e3]; exact key _ (hm _ _ a3 (hm _ _ a2 a1))

/-- The pairs `(n, f)` with `288 · 2^{f φ(2n)} < 1000 n f (2n² + n)`. -/
theorem prop5_box {n f : ℕ} (hn : 4 ≤ n) (he : Even n) (hf : 1 ≤ f)
    (h : 288 * 2 ^ (f * (2 * n).totient) < 1000 * (n * (f * (2 * n ^ 2 + n)))) :
    (n, f) ∈ [(4, 1), (4, 2), (6, 1), (6, 2), (6, 3), (8, 1), (10, 1), (12, 1), (14, 1), (18, 1),
      (24, 1), (30, 1)] := by
  -- induction on `f`
  have step : ∀ f₀, 1 ≤ f₀ →
      1000 * (n * (f₀ * (2 * n ^ 2 + n))) ≤ 288 * 2 ^ (f₀ * (2 * n).totient) → f₀ ≤ f → False := by
    intro f₀ h0 h1 h2
    refine absurd h (not_lt.2 ?_)
    clear h
    induction f, h2 using Nat.le_induction with
    | base => exact h1
    | succ f hf' ih =>
      have h3 := ih (by omega)
      have h4 : 1 ≤ (2 * n).totient := Nat.totient_pos.2 (by omega)
      have h5 : 2 ^ (f * (2 * n).totient) * 2 ≤ 2 ^ ((f + 1) * (2 * n).totient) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega)
      have h6 : (f + 1) * (2 * n ^ 2 + n) ≤ 2 * (f * (2 * n ^ 2 + n)) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      calc 1000 * (n * ((f + 1) * (2 * n ^ 2 + n))) ≤ 1000 * (n * (2 * (f * (2 * n ^ 2 + n)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6)
        _ = 2 * (1000 * (n * (f * (2 * n ^ 2 + n)))) := by ring
        _ ≤ 2 * (288 * 2 ^ (f * (2 * n).totient)) := Nat.mul_le_mul_left _ h3
        _ = 288 * (2 ^ (f * (2 * n).totient) * 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h5
  by_cases hn1 : n < 128
  · have h1 : ∀ n < 128, 4 ≤ n → n % 2 = 0 → n ∉ [4, 6, 8, 10, 12, 14, 18, 24, 30] →
        1000 * (n * (1 * (2 * n ^ 2 + n))) ≤ 288 * 2 ^ (1 * (2 * n).totient) := by decide +kernel
    have h2 : ∀ n ∈ [8, 10, 12, 14, 18, 24, 30],
        1000 * (n * (2 * (2 * n ^ 2 + n))) ≤ 288 * 2 ^ (2 * (2 * n).totient) := by decide +kernel
    by_cases h3 : n ∈ [4, 6, 8, 10, 12, 14, 18, 24, 30]
    · by_cases h4 : n = 4
      · subst h4
        have : f < 3 := by
          by_contra hc
          exact step 3 (by norm_num) (by decide +kernel) (by omega)
        interval_cases f <;> decide
      · by_cases h5 : n = 6
        · subst h5
          have : f < 4 := by
            by_contra hc
            exact step 4 (by norm_num) (by decide +kernel) (by omega)
          interval_cases f <;> decide
        · have h6 : n ∈ [8, 10, 12, 14, 18, 24, 30] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢
            omega
          have : f < 2 := by
            by_contra hc
            exact step 2 (by norm_num) (h2 n h6) (by omega)
          obtain rfl : f = 1 := by omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact (step 1 le_rfl (h1 n hn1 hn (Nat.even_iff.1 he) h3) hf).elim
  · exfalso
    refine step 1 le_rfl ?_ hf
    obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
    have hk1 : 2 ^ k ≤ n := hk ▸ Nat.pow_log_le_self 2 (by omega)
    have hk2 : n < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self one_lt_two n
    have hk7 : 7 ≤ k := by
      by_contra hc
      have : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have h1 := le_totient_mul_log (2 * n) (by omega)
    have h2 : Nat.log 2 (2 * n) < k + 2 :=
      Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have h3 : 2 ^ (k + 1) ≤ (2 * n).totient * (k + 2) := by
      rw [pow_succ]
      exact (by omega : 2 ^ k * 2 ≤ 2 * n).trans (h1.trans (Nat.mul_le_mul_left _ (by omega)))
    have h4 : (3 * k + 6) * (k + 2) < 2 ^ (k + 1) := by
      clear h1 h2 h3 hk hk1 hk2
      induction k, hk7 using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; nlinarith
    have h5 : 3 * k + 7 ≤ (2 * n).totient := by
      by_contra hc
      have := Nat.mul_le_mul_right (k + 2) (by omega : (2 * n).totient ≤ 3 * k + 6)
      omega
    have h6 : 2 ^ (3 * k + 7) ≤ 2 ^ (2 * n).totient := Nat.pow_le_pow_right two_pos h5
    have h7 : n * n * n ≤ 2 ^ (k + 1) * 2 ^ (k + 1) * 2 ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hk2.le hk2.le) hk2.le
    have h8 : 2 ^ (3 * k + 7) = 16 * (2 ^ (k + 1) * 2 ^ (k + 1) * 2 ^ (k + 1)) := by ring
    have h9 : n * (1 * (2 * n ^ 2 + n)) ≤ 3 * (n * n * n) := by nlinarith [Nat.mul_le_mul_left (n * n) (by omega : 1 ≤ n)]
    rw [one_mul (2 * n).totient]
    omega

theorem prop5_num : Prop5_num := by
  intro hZ n f k hn he hf hk hN
  have hR : GapRange .Sp n f := ⟨hf, by omega, by simp; omega⟩
  obtain ⟨u, hu, ho2, ho, hPu, -⟩ := gap_prime hZ .Sp n f hR
  obtain ⟨hN1, hN2, hN3, hN4, hN5⟩ := hN
  have hm : EvenFamily.Sp.m n = 2 * n := rfl
  rw [hm] at ho ho2
  obtain ⟨hk1, hk2⟩ := hk u hu ho
  have h1 : ∀ w : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n → 2 * n ∣ w - 1 :=
    fun w hw h ↦ primitive_prime_dvd hw (by omega) h
  have hu9 : 9 ≤ u := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hu.one_lt) (h1 u hu ho); omega
  have huniq : ∀ w : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n → w = u := by
    intro w hw hwo
    obtain ⟨h2, h3⟩ := hk w hw hwo
    obtain ⟨a, ha⟩ := h1 w hw hwo
    obtain ⟨b, hb⟩ := h1 u hu ho
    have := hw.one_lt
    have := hu.one_lt
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : a < b := by by_contra hc; have := Nat.mul_le_mul_left (2 * n) (not_lt.1 hc); omega
      have := Nat.mul_le_mul_left (2 * n) (show a + 1 ≤ b from this)
      rw [mul_add] at this; omega
    · have : b < a := by by_contra hc; have := Nat.mul_le_mul_left (2 * n) (not_lt.1 hc); omega
      have := Nat.mul_le_mul_left (2 * n) (show b + 1 ≤ a from this)
      rw [mul_add] at this; omega
  have h2k : 2 * (k.factorial / 2) = k.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (by omega))
  have huo : ∀ c, 0 < c → c ≤ 4 → ¬ u ∣ c := fun c h0 h4 h ↦ by have := Nat.le_of_dvd h0 h; omega
  -- `P = u`
  have hP : EvenFamily.Sp.P n f = u := by
    have h2 := Nat.eq_prime_pow_of_unique_prime_dvd (P_pos .Sp n f).ne'
      (fun {w} hw hd ↦ huniq w hw (prime_dvd_P hw hd))
    obtain ⟨a, ha⟩ : ∃ a, a = (EvenFamily.Sp.P n f).primeFactorsList.length := ⟨_, rfl⟩
    rw [← ha] at h2
    have h3 : a < 2 := by
      by_contra hc
      have h4 : u ^ 2 ∣ k.factorial / 2 * (if k = 6 then 4 else 2) :=
        (pow_dvd_pow u (not_lt.1 hc)).trans (h2 ▸ hN4)
      have h5 : (u ^ 2).Coprime (if k = 6 then 4 else 2) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hu).2 (by
          split_ifs <;> exact huo _ (by norm_num) (by norm_num)))
      have h6 := h5.dvd_of_dvd_mul_right h4
      exact sq_not_dvd_factorial hu (by omega) hk1 hk2 (h2k ▸ h6.mul_left 2)
    interval_cases a
    · rw [h2] at hPu; exact absurd (Nat.dvd_one.1 (by simpa using hPu)) hu.ne_one
    · rw [h2, pow_one]
  -- the size of `u`
  have hsize : u ≤ f * (2 * n ^ 2 + n) := by
    have h2 : k.factorial / 2 ≤ 2 ^ (f * (2 * n ^ 2 + n)) :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (order_ne_zero (by omega) hf)) hN2).trans (order_Sp_le n f)
    have h3 : 2 ^ (u + 1) ≤ k.factorial :=
      (two_pow_le_factorial (by omega)).trans (Nat.factorial_le hk1)
    have h4 : 2 ^ u ≤ 2 ^ (f * (2 * n ^ 2 + n)) := by
      rw [pow_succ] at h3
      omega
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h4
  have hbox := prop5_box hn he hf (by
    have h2 := lemma_VII4_lower .Sp n f hR
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hP, hm, div_lt_iff₀ hn0] at h2
    have h3 : (u : ℝ) ≤ ((f * (2 * n ^ 2 + n) : ℕ) : ℝ) := by exact_mod_cast hsize
    have h4 : (288 : ℝ) * 2 ^ (f * (2 * n).totient) < 1000 * (n * ((f * (2 * n ^ 2 + n) : ℕ) : ℝ)) := by
      nlinarith
    exact_mod_cast h4)
  -- a prime `z ≤ k` that does not divide `|S|`
  have kill : ∀ w z : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n → z.Prime → 2 < z →
      z ≤ w → ¬ z ∣ EvenFamily.Sp.order n f → False := by
    intro w z hw hwo hz hz2 hzw hzd
    have h2 := (hk w hw hwo).1
    have h3 : z ∣ 2 * (k.factorial / 2) := by
      rw [h2k]; exact (hz.dvd_factorial).2 (hzw.trans h2)
    refine hzd (((hz.dvd_mul.1 h3).resolve_left fun h ↦ ?_).trans hN2)
    have := Nat.le_of_dvd two_pos h; omega
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hbox
  have c : ∀ w, 0 < 2 * n → (2 ^ f) ^ (2 * n) % w = 1 % w →
      (∀ k < 2 * n, 0 < k → (2 ^ f) ^ k % w ≠ 1 % w) → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n :=
    fun w ↦ orderOf_of_check
  rcases hbox with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact kill 17 11 (by norm_num) (c 17 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 257 11 (by norm_num) (c 257 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · -- `Sp₁₂(2)`
    have h13 := hk 13 (by norm_num) (c 13 (by norm_num) (by decide +kernel) (by decide +kernel))
    have h31 : ¬ 31 ∣ k.factorial / 2 := fun h ↦ by
      have h2 : 31 ∣ k.factorial := h2k ▸ h.mul_left 2
      have := (Nat.Prime.dvd_factorial (by norm_num)).1 h2
      omega
    refine hN5 ⟨31, kills_of_check (w := 13) (a := 1) (by norm_num) le_rfl (by norm_num)
      (c 13 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num)
      (by decide +kernel) h31 (by split_ifs <;> norm_num) le_rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩
  · exact kill 241 19 (by norm_num) (c 241 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 37 23 (by norm_num) (c 37 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 257 19 (by norm_num) (c 257 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 41 23 (by norm_num) (c 41 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 241 29 (by norm_num) (c 241 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 113 37 (by norm_num) (c 113 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 109 53 (by norm_num) (c 109 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 97 53 (by norm_num) (c 97 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact kill 1321 67 (by norm_num) (c 1321 (by norm_num) (by decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

end Kourovka.Blueprint
