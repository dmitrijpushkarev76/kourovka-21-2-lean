import KourovkaLean.TrackB.LemN2
import KourovkaLean.TrackB.Class

/-!
# Vol. II, Part III: L7
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

section V2

variable {Q : ℕ} (hQ1 : ¬ 2 ∣ Q) (hQ : 1 < Q)

/-- `v₂(Q - 1)`, `v₂(Q + 1)`: one of them is 1. -/
theorem st_one (hQ1 : ¬ 2 ∣ Q) (hQ : 1 < Q) : 1 ≤ (Q - 1).factorization 2 ∧ 1 ≤ (Q + 1).factorization 2 ∧
    ((Q - 1).factorization 2 = 1 ∨ (Q + 1).factorization 2 = 1) := by
  refine ⟨(Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (by omega),
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (by omega), ?_⟩
  by_cases h : 4 ∣ Q - 1
  · exact .inr (fact_two_of (by omega) (by omega))
  · exact .inl (fact_two_of (by omega) (by omega))

include hQ1 hQ

theorem val_plus_even {e : ℕ} (he : Even e) (he0 : e ≠ 0) : (Q ^ e + 1).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := he
  have h1 : Q ^ e % 4 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    have : Q ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have : Q % 4 = 1 ∨ Q % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    rw [this, one_pow]; norm_num
  exact fact_two_of (by omega) (by omega)

theorem val_plus_odd {e : ℕ} (he : Odd e) : (Q ^ e + 1).factorization 2 = (Q + 1).factorization 2 := by
  have he0 := he.pos
  have h1 := val_two_even hQ1 hQ (even_two_mul e) (by omega)
  have h2 := val_two_odd hQ1 hQ he
  have e1 := Nat.sq_sub_sq (Q ^ e) 1
  rw [one_pow, ← pow_mul, mul_comm e 2] at e1
  have h3 := Nat.one_lt_pow he0.ne' hQ
  rw [e1, Nat.factorization_mul (by omega) (by omega), add_apply, h2,
    Nat.factorization_mul (by norm_num) he0.ne', add_apply] at h1
  have h4 : (2 : ℕ).factorization 2 = 1 := by
    have := Nat.prime_two.factorization_pow (k := 1)
    rw [pow_one] at this; rw [this, Finsupp.single_eq_same]
  have h5 : e.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
    (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 h)
  rw [h4, h5] at h1
  omega

theorem val_sq : (Q ^ 2 - 1).factorization 2 = (Q - 1).factorization 2 + (Q + 1).factorization 2 := by
  have e1 := Nat.sq_sub_sq Q 1
  rw [one_pow] at e1
  rw [e1, Nat.factorization_mul (by omega) (by omega), add_apply, add_comm]

theorem val_B (k : ℕ) : (∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1)).factorization 2 =
    k * ((Q - 1).factorization 2 + (Q + 1).factorization 2) + k.factorial.factorization 2 := by
  have h1 : ¬ 2 ∣ Q ^ 2 := fun h ↦ hQ1 (Nat.prime_two.dvd_of_dvd_pow h)
  have h2 : 1 < Q ^ 2 := Nat.one_lt_pow (by norm_num) hQ
  have h3 := val_two_prod h1 h2 k
  rw [val_plus_even hQ1 hQ (by decide) (by norm_num), val_sq hQ1 hQ] at h3
  simp only [Nat.sub_self, mul_zero, add_zero] at h3
  have h4 : ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) = ∏ j ∈ Icc 1 k, ((Q ^ 2) ^ j - 1) :=
    prod_congr rfl fun i _ ↦ by rw [pow_mul]
  rw [h4, h3]

/-- `n g`, `g = v₂(Q²-1)`, bounds the exponents for `PSL^±_{n+1}`; `2g - 1` for `n = 2`. -/
theorem val_An {n : ℕ} (hn : 1 ≤ n) :
    ((∏ i ∈ Icc 2 (n + 1), (Q ^ i - 1)).factorization 2 ≤
        n * ((Q - 1).factorization 2 + (Q + 1).factorization 2) ∧
      (∏ i ∈ Icc 2 (n + 1), twistedFactor Q i).factorization 2 ≤
        n * ((Q - 1).factorization 2 + (Q + 1).factorization 2)) ∧
    (n = 2 → (∏ i ∈ Icc 2 (n + 1), (Q ^ i - 1)).factorization 2 + 1 ≤
        n * ((Q - 1).factorization 2 + (Q + 1).factorization 2) ∧
      (∏ i ∈ Icc 2 (n + 1), twistedFactor Q i).factorization 2 + 1 ≤
        n * ((Q - 1).factorization 2 + (Q + 1).factorization 2)) := by
  obtain ⟨s1, t1, st⟩ := st_one hQ1 hQ
  set s := (Q - 1).factorization 2 with hs
  set t := (Q + 1).factorization 2 with ht
  have one : ∀ i, 1 ≤ i → 1 < Q ^ i := fun i hi ↦ Nat.one_lt_pow (by omega) hQ
  have h1 : (∏ i ∈ Icc 2 (n + 1), (Q ^ i - 1)).factorization 2 =
      n * s + (n + 1) / 2 * (t - 1) + (n + 1).factorial.factorization 2 := by
    have h := val_two_prod hQ1 hQ (n + 1)
    rw [← mul_prod_Ioc_eq_prod_Icc (by omega), pow_one,
      show Ioc 1 (n + 1) = Icc 2 (n + 1) from rfl] at h
    have h0 : ∏ i ∈ Icc 2 (n + 1), (Q ^ i - 1) ≠ 0 := prod_ne_zero_iff.2 fun i hi ↦ by
      have := one i (by have := (mem_Icc.1 hi).1; omega); omega
    rw [Nat.factorization_mul (by omega) h0, add_apply, ← hs, ← ht] at h
    rw [add_mul, one_mul] at h
    omega
  have h2 : ∀ m, 1 ≤ m → (∏ i ∈ Icc 2 (m + 1), twistedFactor Q i).factorization 2 =
      m * t + (m + 1) / 2 * (s - 1) + (m + 1).factorial.factorization 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h3 : twistedFactor Q 2 = Q ^ 2 - 1 := rfl
      have h4 : (Nat.factorial (1 + 1)).factorization 2 = 1 := fact_two_of (by decide) (by decide)
      rw [show 1 + 1 = 2 by rfl, Icc_self, prod_singleton, h3, val_sq hQ1 hQ, ← hs, ← ht, h4]
      norm_num; omega
    | succ m hm ih =>
      have h0 : ∏ i ∈ Icc 2 (m + 1), twistedFactor Q i ≠ 0 := prod_ne_zero_iff.2 fun i hi ↦ by
        have := one i (by have := (mem_Icc.1 hi).1; omega)
        unfold twistedFactor; split_ifs <;> omega
      have h3 := one (m + 1 + 1) (by omega)
      have h0' : twistedFactor Q (m + 1 + 1) ≠ 0 := by unfold twistedFactor; split_ifs <;> omega
      rw [prod_Icc_succ_top (by omega), Nat.factorization_mul h0 h0', add_apply, ih,
        Nat.factorial_succ (m + 1), Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), add_apply]
      unfold twistedFactor
      split_ifs with h
      · have h4 := val_two_even hQ1 hQ h (by omega)
        have h5 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by obtain ⟨c, hc⟩ := h; omega
        rw [h5, add_mul, add_mul]; omega
      · have h := Nat.not_even_iff_odd.1 h
        have h4 := val_plus_odd hQ1 hQ h
        have h5 : (m + 1 + 1) / 2 = (m + 1) / 2 := by obtain ⟨c, hc⟩ := h; omega
        have h6 : (m + 1 + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h7 ↦
          (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h7)
        rw [h4, h5, h6, add_mul]; omega
  have hf : (n + 1).factorial.factorization 2 ≤ n := by
    have := legendre Nat.prime_two (n + 1); omega
  -- the common estimate
  have key : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (x = 1 ∨ y = 1) →
      n * x + (n + 1) / 2 * (y - 1) + n ≤ n * (x + y) := by
    intro x y hx hy hxy
    rcases hxy with rfl | rfl
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have h3 : (n + 1) / 2 * z ≤ n * z := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · simp; ring_nf; omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h1]; have := key s t s1 t1 st; omega
  · rw [h2 n hn]; have := key t s t1 s1 st.symm; rw [add_comm s t]; omega
  · rintro rfl
    have h4 : (Nat.factorial (2 + 1)).factorization 2 = 1 := fact_two_of (by decide) (by decide)
    rw [h1, h2 2 (by norm_num), h4]
    norm_num
    omega

end V2

/-- The final inequality in the form used. -/
theorem rpow_ge_of_lg {s M E : ℕ} (hs : 0 < s) (h : (E : ℝ) ≤ 1.45 * (M * lg s)) :
    ((2 ^ E : ℕ) : ℝ) ≤ ((s ^ M : ℕ) : ℝ) ^ (1.45 : ℝ) := by
  have h0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h1 : ((s ^ M : ℕ) : ℝ) ^ (1.45 : ℝ) = 2 ^ (1.45 * (M * lg s)) := by
    push_cast
    conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) h0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
    congr 1; ring
  rw [h1]; push_cast
  rw [← Real.rpow_natCast 2 E]
  exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le h

theorem lg_lower {a : ℝ} (ha : 0 < a) {n m : ℕ} (hn : 0 < n) (h : (2 : ℝ) ^ m ≤ a ^ n) :
    (m : ℝ) / n ≤ lg a := by
  have := lg_mono (by positivity) h
  rw [lg_two_pow, lg_pow] at this
  rw [div_le_iff₀ (by exact_mod_cast hn)]; linarith

theorem lg_mul' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lg (a * b) = lg a + lg b :=
  Real.logb_mul ha.ne' hb.ne'

/-- `g ≤ L + 1.42`, `g = v₂(Q²-1)`, `L = log₂ Q`; `Q ≥ 3` odd. -/
theorem g_le {Q : ℕ} (hQ1 : ¬ 2 ∣ Q) (hQ : 3 ≤ Q) :
    (((Q - 1).factorization 2 + (Q + 1).factorization 2 : ℕ) : ℝ) ≤ 1 + lg (Q + 1) ∧
      lg ((Q : ℝ) + 1) ≤ lg Q + 0.42 := by
  obtain ⟨s1, t1, st⟩ := st_one hQ1 (by omega)
  have hb : ∀ n : ℕ, n ≠ 0 → ((n.factorization 2 : ℕ) : ℝ) ≤ lg n := by
    intro n hn
    rw [← lg_two_pow]
    exact lg_mono (by positivity) (by exact_mod_cast Nat.ordProj_le 2 hn)
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  constructor
  · rcases st with h | h
    · rw [h]
      have := hb (Q + 1) (by omega)
      rw [Nat.cast_add_one] at this
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · rw [h]
      have h1 := hb (Q - 1) (by omega)
      have h2 : lg ((Q - 1 : ℕ) : ℝ) ≤ lg (Q + 1) :=
        lg_mono (by exact_mod_cast (by omega : 0 < Q - 1)) (by exact_mod_cast (by omega : Q - 1 ≤ Q + 1))
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  · have h1 := lg_mono (a := (Q : ℝ) + 1) (b := Q * (4 / 3)) (by linarith) (by linarith)
    rw [lg_mul' (by linarith) (by norm_num)] at h1
    have h2 := lg_le_of_pow (a := 4 / 3) (by norm_num) (n := 50) (m := 21) (by norm_num) (by norm_num)
    norm_num at h2 ⊢; linarith

/-- `v₂(b) + 1 ≤ b`. -/
theorem val_succ_le {b : ℕ} (hb : 1 ≤ b) : b.factorization 2 + 1 ≤ b := by
  have h4 := Nat.ordProj_le 2 (show b ≠ 0 by omega)
  have h5 := Nat.lt_two_pow_self (n := b.factorization 2)
  omega

/-- The case `PSL_2(Q)`, `Q = s^b ≠ 3, 9`. -/
theorem L7_A1 {s b : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hb : 1 ≤ b) (h3 : ¬ (s = 3 ∧ b ≤ 2)) :
    (((s ^ b - 1).factorization 2 + (s ^ b + 1).factorization 2 + b.factorization 2 : ℕ) : ℝ) ≤
      1.45 * (b * lg s) := by
  have hodd : ¬ 2 ∣ s := fun h ↦ hs2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).1 h).symm
  have hoddp : ∀ k, ¬ 2 ∣ s ^ k := fun k h ↦ hodd (Nat.prime_two.dvd_of_dvd_pow h)
  have hs3 : 3 ≤ s := by have := hs.two_le; omega
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have ls := lg_three_pos
  have l3 : lg 3 ≤ lg s := lg_mono (by norm_num) hsR
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rcases Nat.even_or_odd b with hev | hod
  · -- `Q = r²`
    obtain ⟨k, hk⟩ := hev
    have hk1 : 1 ≤ k := by omega
    have hc : b.factorization 2 ≤ k := by
      rcases Nat.lt_or_ge (b.factorization 2) 2 with h | h
      · omega
      · have h4 := Nat.ordProj_le 2 (show b ≠ 0 by omega)
        have h5 : 2 * b.factorization 2 ≤ 2 ^ b.factorization 2 := by
          obtain ⟨c, hc⟩ : ∃ c, b.factorization 2 = c + 1 := ⟨b.factorization 2 - 1, by omega⟩
          rw [hc, pow_succ]
          have := Nat.lt_two_pow_self (n := c); omega
        omega
    have hQ : s ^ b = (s ^ k) ^ 2 := by rw [hk, ← two_mul, mul_comm, pow_mul]
    have hr3 : 3 ≤ s ^ k := hs3.trans (Nat.le_self_pow (by omega) s)
    have h1 : (s ^ b + 1).factorization 2 = 1 := by
      rw [hQ]; exact val_plus_even (hoddp k) (by omega) (by decide) (by norm_num)
    have h2 : (s ^ b - 1).factorization 2 =
        (s ^ k - 1).factorization 2 + (s ^ k + 1).factorization 2 := by rw [hQ]; exact val_sq (hoddp k) (by omega)
    obtain ⟨g1, -⟩ := g_le (hoddp k) hr3
    rw [h1, h2]
    have hL : lg ((s ^ k : ℕ) : ℝ) = k * lg s := by push_cast; exact lg_pow _ _
    have hbk : (b : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    have hcR : ((b.factorization 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hc
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    -- `lg (r + 1) ≤ lg r + 0.27`, `r ≥ 5`
    have hr5 : 5 ≤ s ^ k := by
      rcases Nat.lt_or_ge s 5 with h | h
      · have : s ≠ 4 := by rintro rfl; exact hodd (by norm_num)
        obtain rfl : s = 3 := by omega
        have : 2 ≤ k := by omega
        calc 5 ≤ 3 ^ 2 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) this
      · exact h.trans (Nat.le_self_pow (by omega) s)
    have hr5R : (5 : ℝ) ≤ ((s ^ k : ℕ) : ℝ) := by exact_mod_cast hr5
    have g3 : lg (((s ^ k : ℕ) : ℝ) + 1) ≤ k * lg s + 0.27 := by
      have h1 := lg_mono (a := ((s ^ k : ℕ) : ℝ) + 1) (b := ((s ^ k : ℕ) : ℝ) * (6 / 5)) (by linarith) (by linarith)
      rw [lg_mul' (by linarith) (by norm_num), hL] at h1
      have h2 := lg_le_of_pow (a := 6 / 5) (by norm_num) (n := 100) (m := 27) (by norm_num) (by norm_num)
      norm_num at h2; linarith
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hbk]
    -- `k lg s ≥ 2.3`
    have hkl : 2.3 ≤ k * lg s := by
      rw [← hL]
      have h1 := lg_lower (a := 5) (by norm_num) (n := 10) (m := 23) (by norm_num) (by norm_num)
      have h2 := lg_mono (by norm_num) hr5R
      norm_num at h1; linarith
    have hkk : (k : ℝ) * 1.5 ≤ k * lg s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have hc : b.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
      (Nat.not_even_iff_odd.2 hod) (even_iff_two_dvd.2 h)
    rw [hc, add_zero]
    have hL : lg ((s ^ b : ℕ) : ℝ) = b * lg s := by push_cast; exact lg_pow _ _
    rw [← hL]
    have hQ5 : 5 ≤ s ^ b := by
      rcases Nat.lt_or_ge s 5 with h | h
      · have : s ≠ 4 := by rintro rfl; exact hodd (by norm_num)
        obtain rfl : s = 3 := by omega
        calc 5 ≤ 3 ^ 2 := by norm_num
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact h.trans (Nat.le_self_pow (by omega) s)
    have hoQ := hoddp b
    have h9 : s ^ b ≠ 9 := by
      intro h
      have h1 : s ∣ 3 ^ 2 := by rw [show 3 ^ 2 = 9 by norm_num, ← h]; exact dvd_pow_self s (by omega)
      have h2 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).1 (hs.dvd_of_dvd_pow h1)
      subst h2
      have : b = 2 := Nat.pow_right_injective (le_refl 3 |>.trans' (by norm_num)) (h.trans (by norm_num : 9 = 3 ^ 2))
      rw [this] at hod; exact absurd hod (by decide)
    generalize s ^ b = Q at hQ5 hoQ h9 ⊢
    obtain ⟨g1, -⟩ := g_le hoQ (by omega)
    by_cases h5 : Q = 5
    · subst h5
      have e1 : (5 - 1).factorization 2 = 2 := fact_two_of (by norm_num) (by norm_num)
      have e2 : (5 + 1).factorization 2 = 1 := fact_two_of (by norm_num) (by norm_num)
      rw [e1, e2]
      have h1 := lg_lower (a := 5) (by norm_num) (n := 10) (m := 23) (by norm_num) (by norm_num)
      norm_num at h1 ⊢; linarith
    by_cases h7 : Q = 7
    · subst h7
      have e1 : (7 - 1).factorization 2 = 1 := fact_two_of (by norm_num) (by norm_num)
      have e2 : (7 + 1).factorization 2 = 3 := fact_two_of (by norm_num) (by norm_num)
      rw [e1, e2]
      have h1 := lg_lower (a := 7) (by norm_num) (n := 10) (m := 28) (by norm_num) (by norm_num)
      norm_num at h1 ⊢; linarith
    · have h11 : 11 ≤ Q := by omega
      have h11R : (11 : ℝ) ≤ Q := by exact_mod_cast h11
      have h1 := lg_mono (a := (Q : ℝ) + 1) (b := Q * (12 / 11)) (by linarith) (by linarith)
      rw [lg_mul' (by linarith) (by norm_num)] at h1
      have h2 := lg_le_of_pow (a := 12 / 11) (by norm_num) (n := 100) (m := 13) (by norm_num) (by norm_num)
      have h3 := lg_lower (a := 11) (by norm_num) (n := 10) (m := 34) (by norm_num) (by norm_num)
      have h4 := lg_mono (by norm_num) h11R
      norm_num at h2 h3; linarith

end Kourovka.Blueprint
