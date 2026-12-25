import KourovkaLean.TrackB.LemN
import KourovkaLean.TrackB.Adj2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Vol. II, Part III: `III_LemmaN`, `III_L6`, `III_GL_bound`
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

theorem rPart_of {r N k m : ℕ} (hr : r.Prime) (h : N = r ^ k * m) (hm : ¬ r ∣ m) :
    rPart r N = r ^ k := by
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  rw [rPart, h, Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) h0, add_apply,
    hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem Pr_sq (q n : ℕ) (hq : 1 ≤ q) :
    Pr ((q : ℤ) ^ 2) n = ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) := by
  refine prod_congr rfl fun i _ ↦ ?_
  have h1 := Nat.one_le_pow (2 * i) q hq
  have h2 : ((q : ℤ) ^ 2) ^ i - 1 = ((q ^ (2 * i) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [h2, Int.natAbs_natCast]

theorem fact_two_pow {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (k : ℕ) : (2 ^ k).factorization r = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h ↦
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))

/-- The exponent of `r` in `|S|` for the types `B`, `D`, `²D`, characteristic 2. -/
theorem val_BD {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (hq : q.p = 2) (hn : 1 ≤ n)
    (hd : d = .B n q ∨ d = .D n q ∨ d = .twistedD n q) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (lieOrder d).factorization r ≤ (Pr (((2 ^ q.exponent : ℕ) : ℤ) ^ 2) n).factorization r := by
  have hc := card_eq_two_pow hq
  have hq2 := card_two_le q
  rw [← hc, Pr_sq _ _ (by omega)]
  set P := ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1) with hP
  have hP0 : P ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i hi ↦ ?_
    have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < q.card by omega)
    omega
  have hdvd : ∃ k, lieOrder d ∣ 2 ^ k * P := by
    have hs : P = (∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)) * (q.card ^ (2 * n) - 1) := by
      have := prod_Icc_succ_top (a := 1) (b := n - 1) (by omega) (fun i ↦ q.card ^ (2 * i) - 1)
      rw [show n - 1 + 1 = n by omega] at this
      exact this
    have hsq : q.card ^ (2 * n) - 1 = (q.card ^ n + 1) * (q.card ^ n - 1) := by
      have e := Nat.sq_sub_sq (q.card ^ n) 1
      rwa [one_pow, ← pow_mul, mul_comm n 2] at e
    rcases hd with rfl | rfl | rfl
    · refine ⟨q.exponent * n ^ 2, ?_⟩
      rw [lieOrder_B hq, spOrder, pow_mul, ← hc]
    · refine ⟨q.exponent * (n * (n - 1)), ?_⟩
      rw [(lieOrder_D hq hn).1, omegaOrder, if_neg (by omega), if_pos trivial, pow_mul 2, ← hc, hs, hsq]
      exact ⟨q.card ^ n + 1, by ring⟩
    · refine ⟨q.exponent * (n * (n - 1)), ?_⟩
      rw [(lieOrder_D hq hn).2, omegaOrder, if_neg (by omega), if_neg not_false, pow_mul 2, ← hc, hs, hsq]
      exact ⟨q.card ^ n - 1, by ring⟩
  obtain ⟨k, hk⟩ := hdvd
  have h1 := (Nat.factorization_le_iff_dvd (by rintro h; rw [h, zero_dvd_iff] at hk; exact mul_ne_zero (by positivity) hP0 hk)
    (mul_ne_zero (by positivity) hP0)).2 hk r
  rwa [Nat.factorization_mul (by positivity) hP0, add_apply, fact_two_pow hr hr2, zero_add] at h1

/-- The same for `PSL^±`. -/
theorem val_A {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (hv : d.Valid) (hq : q.p = 2) (hn : 1 ≤ n)
    (hd : d = .A n q ∨ d = .twistedA n q) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (lieOrder d).factorization r + (Nat.gcd (n + 1) (ordBase d - 1).natAbs).factorization r +
      (ordBase d - 1).natAbs.factorization r = (Pr (ordBase d) (n + 1)).factorization r := by
  have hc := card_eq_two_pow hq
  have hq2 := card_two_le q
  obtain ⟨R, r1, -, r3, -⟩ := inndiagOrder_form d hv
  have h6 : diagNumber d ∣ inndiagOrder d := by rw [r1]; exact r3.mul_left _
  have hdg : Nat.gcd (n + 1) (ordBase d - 1).natAbs = diagNumber d := by
    rcases hd with rfl | rfl
    · have : (ordBase (.A n q) - 1).natAbs = q.card - 1 := by
        have : ordBase (.A n q) = q.card := by simp [ordBase]
        rw [this]; omega
      rw [this]; rfl
    · have : (ordBase (.twistedA n q) - 1).natAbs = q.card + 1 := by
        have : ordBase (.twistedA n q) = -(q.card : ℤ) := rfl
        rw [this]; omega
      rw [this]; rfl
  have hP : Pr (ordBase d) (n + 1) =
      (ordBase d - 1).natAbs * ∏ i ∈ Icc 2 (n + 1), (ordBase d ^ i - 1).natAbs := by
    rw [Pr, ← mul_prod_Ioc_eq_prod_Icc (by omega), pow_one]
    rfl
  have hin : ∃ k, inndiagOrder d = 2 ^ k * ∏ i ∈ Icc 2 (n + 1), (ordBase d ^ i - 1).natAbs := by
    refine ⟨q.exponent * (n * (n + 1) / 2), ?_⟩
    rw [pow_mul, ← hc]
    rcases hd with rfl | rfl
    · simp only [inndiagOrder]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      have h1 := Nat.one_le_pow i q.card (by omega)
      have : (ordBase (.A n q) ^ i - 1) = ((q.card ^ i - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h1]; simp [ordBase, -PrimePower.card_def]
      rw [this, Int.natAbs_natCast]
    · simp only [inndiagOrder]
      congr 1
      exact prod_congr rfl fun i _ ↦ (natAbs_twisted (by omega)).symm
  obtain ⟨k, hk⟩ := hin
  have hQa : (ordBase d).natAbs = 2 ^ q.exponent := by
    rw [← hc]
    rcases hd with rfl | rfl
    · have : ordBase (.A n q) = q.card := by simp [ordBase]
      rw [this, Int.natAbs_natCast]
    · have : ordBase (.twistedA n q) = -(q.card : ℤ) := rfl
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hx1 := pow_ne_one_of q.exponent_pos hQa
  have h01 : (ordBase d - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 (by simpa using hx1 1 le_rfl))
  have h02 : ∏ i ∈ Icc 2 (n + 1), (ordBase d ^ i - 1).natAbs ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi ↦ Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx1 i (by
      have := (mem_Icc.1 hi).1; omega)))
  have h03 : inndiagOrder d ≠ 0 := by rw [hk]; exact mul_ne_zero (by positivity) h02
  have h04 : lieOrder d ≠ 0 := (lieOrder_pos' d hv).ne'
  have h05 : diagNumber d ≠ 0 := by rintro h; rw [h, zero_dvd_iff] at h6; exact h03 h6
  have e1 : (lieOrder d).factorization r + (diagNumber d).factorization r =
      (inndiagOrder d).factorization r := by
    rw [← add_apply, ← Nat.factorization_mul h04 h05, lieOrder, Nat.div_mul_cancel h6]
  rw [hdg, e1, hk, hP, Nat.factorization_mul (by positivity) h02, Nat.factorization_mul h01 h02,
    add_apply, add_apply, fact_two_pow hr hr2]
  omega

theorem lemmaN_main (d : LieTypeIndex) (hd : InA d ∨ InB d) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (hex : r = 3 → ∀ q, d = .twistedA 4 q ∨ d = .twistedA 5 q → q.card ≠ 2) :
    (rPart r (lieOrder d) : ℝ) ^ cr r < rPart 2 (lieOrder d) := by
  have hd' : InA d ∨ InA' d ∨ InB d := hd.imp id .inr
  obtain ⟨hv, hchar⟩ := inA_valid hd'
  rw [rPart_two hd', rPart]
  refine rpow_lt_of_lg hr.pos ?_
  have hf2 : ∀ q : PrimePower, q.p = 2 → q.exponent = 1 → q.card = 2 := fun q hp h ↦ by
    rw [card_eq_two_pow hp, h, pow_one]
  have caseA : ∀ n q, (d = .A n q ∨ d = .twistedA n q) → 3 ≤ n → (n = 3 → 4 ≤ q.card) → q.p = 2 →
      d.fieldExponent = q.exponent → lieN d = n * (n + 1) / 2 → (d = .A n q → True) →
      cr r * (((lieOrder d).factorization r : ℝ) * lg r) < ((d.fieldExponent * lieN d : ℕ) : ℝ) := by
    intro n q hdq hn hn3 hp hfe hN _
    have h1 := core_A (r := r) (N := n + 1) (f := q.exponent) (Q := ordBase d) hr hr2 q.exponent_pos
      (by omega) (fun h ↦ by
        have := hn3 (by omega)
        by_contra h2
        have := hf2 q hp (by have := q.exponent_pos; omega)
        omega) (by
        rcases hdq with rfl | rfl
        · left
          have : ordBase (.A n q) = q.card := by simp [ordBase]
          rw [this, card_eq_two_pow hp]; push_cast; rfl
        · right
          have : ordBase (.twistedA n q) = -(q.card : ℤ) := rfl
          rw [this, card_eq_two_pow hp]; push_cast; rfl) rfl (val_A hv hp (by omega) hdq hr hr2) (by
        rintro ⟨h1, h2, h3, h4⟩
        rcases hdq with rfl | rfl
        · have : ordBase (.A n q) = q.card := by simp [ordBase]
          rw [this] at h3
          have := card_two_le q
          have h5 : (0 : ℤ) < 2 ^ q.exponent := by positivity
          omega
        · refine hex h1 q ?_ (hf2 q hp h2)
          rcases h4 with h4 | h4
          · left; rw [show n = 4 by omega]
          · right; rw [show n = 5 by omega])
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have h3 : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) := by exact_mod_cast h2
    rw [hfe, hN]
    push_cast at h1 ⊢
    push_cast at h3
    nlinarith
  have caseB : ∀ n q, (d = .B n q ∨ d = .D n q ∨ d = .twistedD n q) → 3 ≤ n → q.p = 2 →
      d.fieldExponent = q.exponent → 3 * n ≤ lieN d →
      (q.exponent = 1 → 3.8 * (n : ℝ) - 1.2 ≤ lieN d) →
      cr r * (((lieOrder d).factorization r : ℝ) * lg r) < ((d.fieldExponent * lieN d : ℕ) : ℝ) := by
    intro n q hdq hn hp hfe hN hN1
    obtain ⟨h1, h2⟩ := core_BD (r := r) (n := n) hr hr2 q.exponent_pos hn
      (val_BD hp (by omega) hdq hr hr2)
    rw [hfe]
    push_cast
    by_cases h : r = 3 ∧ q.exponent = 1
    · refine (h2 h.1 h.2).trans_le ?_
      rw [h.2, Nat.cast_one, one_mul]; exact hN1 h.2
    · refine (h1 h).trans_le ?_
      have h3 : (3 : ℝ) * n ≤ lieN d := by exact_mod_cast hN
      have h4 : (0 : ℝ) ≤ q.exponent := by positivity
      nlinarith
  cases d with
  | A n q =>
    have h : q.p = 2 ∧ 3 ≤ n ∧ (n = 3 → 4 ≤ q.card) := by
      simp only [InA, InB, or_false] at hd; exact ⟨hd.1, by omega, by omega⟩
    exact caseA n q (.inl rfl) h.2.1 h.2.2 h.1 (by simp) rfl fun _ ↦ trivial
  | twistedA n q =>
    have h : q.p = 2 ∧ 3 ≤ n ∧ (n = 3 → 4 ≤ q.card) := by
      simp only [InA, InB, or_false] at hd; exact ⟨hd.1, by omega, by omega⟩
    exact caseA n q (.inr rfl) h.2.1 h.2.2 h.1 (by simp) rfl fun h ↦ trivial
  | B n q =>
    simp only [InA, InB, false_or] at hd
    obtain ⟨hp, hn, hx⟩ := hd
    refine caseB n q (.inl rfl) hn hp (by simp) (by simp only [lieN]; nlinarith) fun h ↦ ?_
    have h4 : 4 ≤ n := by
      by_contra h4; exact hx ⟨by omega, hf2 q hp h⟩
    have h4' : (4 : ℝ) ≤ n := by exact_mod_cast h4
    simp only [lieN]; push_cast; nlinarith
  | D n q =>
    have h : q.p = 2 ∧ 4 ≤ n ∧ ¬ (n = 4 ∧ q.card = 2) := by
      simp only [InA, InB] at hd
      rcases hd with hd | hd
      · exact ⟨hd.1, by omega, by omega⟩
      · exact ⟨hd.1, by omega, by omega⟩
    obtain ⟨hp, hn, hx⟩ := h
    have e : ((n * (n - 1) : ℕ) : ℝ) = n * (n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    refine caseB n q (.inr (.inl rfl)) (by omega) hp (by simp)
      (by simp only [lieN]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)) fun h ↦ ?_
    have h4 : 5 ≤ n := by
      by_contra h4; exact hx ⟨by omega, hf2 q hp h⟩
    have h4' : (5 : ℝ) ≤ n := by exact_mod_cast h4
    simp only [lieN]; rw [e]; nlinarith
  | twistedD n q =>
    simp only [InA, InB, or_false] at hd
    obtain ⟨hp, hn, hx⟩ := hd
    have e : ((n * (n - 1) : ℕ) : ℝ) = n * (n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    refine caseB n q (.inr (.inr rfl)) (by omega) hp (by simp)
      (by simp only [lieN]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)) fun h ↦ ?_
    have h4 : 5 ≤ n := by
      by_contra h4; exact hx ⟨by omega, hf2 q hp h⟩
    have h4' : (5 : ℝ) ≤ n := by exact_mod_cast h4
    simp only [lieN]; rw [e]; nlinarith
  | _ => simp only [InA, InB, or_self] at hd

/-! ### `GL_k(r)` -/

theorem card_GL (r : ℕ) [Fact r.Prime] (k : ℕ) :
    Nat.card (GL (Fin k) (ZMod r)) = ∏ i : Fin k, (r ^ k - r ^ (i : ℕ)) := by
  simp only [Matrix.card_GL_field, ZMod.card]

theorem GL3 : rPart 2 (Nat.card (GL (Fin 6) (ZMod 3))) = 2 ^ 13 ∧
    rPart 2 (Nat.card (GL (Fin 5) (ZMod 3))) = 2 ^ 10 ∧
    rPart 2 (Nat.card (GL (Fin 4) (ZMod 3))) = 2 ^ 9 ∧
    ∀ k ≤ 6, rPart 2 (Nat.card (GL (Fin k) (ZMod 3))) ≤ 2 ^ 13 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ k e : ℕ, 2 ^ e ∣ ∏ i : Fin k, (3 ^ k - 3 ^ (i : ℕ)) →
      ¬ 2 ∣ (∏ i : Fin k, (3 ^ k - 3 ^ (i : ℕ))) / 2 ^ e →
      rPart 2 (Nat.card (GL (Fin k) (ZMod 3))) = 2 ^ e := by
    intro k e h1 h2
    exact rPart_of Nat.prime_two (by rw [card_GL, Nat.mul_div_cancel' h1]) h2
  have k6 := key 6 13 (by decide +kernel) (by decide +kernel)
  have k5 := key 5 10 (by decide +kernel) (by decide +kernel)
  have k4 := key 4 9 (by decide +kernel) (by decide +kernel)
  have k3 := key 3 5 (by decide +kernel) (by decide +kernel)
  have k2 := key 2 4 (by decide +kernel) (by decide +kernel)
  have k1 := key 1 1 (by decide +kernel) (by decide +kernel)
  have k0 := key 0 0 (by decide +kernel) (by decide +kernel)
  refine ⟨k6, k5, k4, fun k hk ↦ ?_⟩
  interval_cases k
  · rw [k0]; norm_num
  · rw [k1]; norm_num
  · rw [k2]; norm_num
  · rw [k3]; norm_num
  · rw [k4]; norm_num
  · rw [k5]; norm_num
  · rw [k6]

theorem GL3small : rPart 2 (Nat.card (GL (Fin 1) (ZMod 3))) = 2 ^ 1 ∧
    rPart 2 (Nat.card (GL (Fin 2) (ZMod 3))) = 2 ^ 4 ∧
    rPart 2 (Nat.card (GL (Fin 3) (ZMod 3))) = 2 ^ 5 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ k e : ℕ, 2 ^ e ∣ ∏ i : Fin k, (3 ^ k - 3 ^ (i : ℕ)) →
      ¬ 2 ∣ (∏ i : Fin k, (3 ^ k - 3 ^ (i : ℕ))) / 2 ^ e →
      rPart 2 (Nat.card (GL (Fin k) (ZMod 3))) = 2 ^ e := by
    intro k e h1 h2
    exact rPart_of Nat.prime_two (by rw [card_GL, Nat.mul_div_cancel' h1]) h2
  exact ⟨key 1 1 (by decide +kernel) (by decide +kernel), key 2 4 (by decide +kernel) (by decide +kernel),
    key 3 5 (by decide +kernel) (by decide +kernel)⟩

theorem order_PSU {q : PrimePower} (hq : q.card = 2) :
    lieOrder (.twistedA 5 q) = 2 ^ 15 * 3 ^ 6 * 5 * 7 * 11 ∧
      lieOrder (.twistedA 4 q) = 2 ^ 10 * 3 ^ 5 * 5 * 11 := by
  simp only [lieOrder, inndiagOrder, diagNumber, hq]
  constructor <;> decide +kernel

theorem iii_LemmaN : III_LemmaN := by
  refine ⟨fun d hd r hr hr2 hex ↦ lemmaN_main d hd r hr hr2 hex, fun q hq ↦ ?_, ?_, GL3.1, GL3.2.2.2⟩
  · rw [(order_PSU hq).1]
    exact ⟨rPart_of (m := 2 ^ 15 * 5 * 7 * 11) Nat.prime_three (by norm_num) (by norm_num),
      rPart_of (m := 3 ^ 6 * 5 * 7 * 11) Nat.prime_two (by norm_num) (by norm_num)⟩
  · have h := rpow_lt_of_lg (r := 3) (v := 6) (N := 15) (c := 1.45) (by norm_num) (by
      have := lg_three
      push_cast; linarith)
    convert h using 1 <;> norm_num

/-! ### L6 -/

theorem val_two_odd {r j : ℕ} (hr1 : ¬ 2 ∣ r) (hr : 1 < r) (hj : Odd j) :
    (r ^ j - 1).factorization 2 = (r - 1).factorization 2 := by
  have h2 : 2 ∣ r - 1 := by omega
  have h := _root_.emultiplicity_pow_sub_pow_of_prime (p := (2 : ℤ)) Int.prime_two (x := r) (y := 1)
    (by omega) (by omega) (n := j) (by
      intro h; have h3 : 2 ∣ j := by exact_mod_cast h
      exact (Nat.not_even_iff_odd.2 hj) (even_iff_two_dvd.2 h3))
  have e1 : ((r : ℤ) ^ j - 1 ^ j) = ((r ^ j - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hr.le)]; push_cast; ring
  have e2 : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub hr.le]; push_cast; ring
  rw [e1, e2] at h
  have h3 : emultiplicity 2 (r ^ j - 1) = emultiplicity 2 (r - 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]; exact h
  have hj0 := hj.pos
  have h4 := Nat.one_lt_pow hj0.ne' hr
  rw [emult_eq Nat.prime_two (by omega), emult_eq Nat.prime_two (by omega)] at h3
  exact_mod_cast h3

theorem val_two_even {r j : ℕ} (hr1 : ¬ 2 ∣ r) (hr : 1 < r) (hj : Even j) (hj0 : j ≠ 0) :
    (r ^ j - 1).factorization 2 + 1 =
      (r + 1).factorization 2 + (r - 1).factorization 2 + j.factorization 2 := by
  have h := Int.two_pow_sub_pow (x := r) (y := 1) (n := j) (by omega) (by omega) hj
  have e1 : ((r : ℤ) ^ j - 1 ^ j) = ((r ^ j - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hr.le)]; push_cast; ring
  have e2 : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub hr.le]; push_cast; ring
  have e3 : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
  have e4 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  have h4 := Nat.one_lt_pow hj0 hr
  rw [e1, e2, e3, e4, Int.natCast_emultiplicity, Int.natCast_emultiplicity, Int.natCast_emultiplicity,
    Int.natCast_emultiplicity, emult_eq Nat.prime_two (by omega), emult_eq Nat.prime_two (by omega),
    emult_eq Nat.prime_two (by omega), emult_eq Nat.prime_two hj0] at h
  exact_mod_cast h

theorem val_two_prod {r : ℕ} (hr1 : ¬ 2 ∣ r) (hr : 1 < r) (k : ℕ) :
    (∏ j ∈ Icc 1 k, (r ^ j - 1)).factorization 2 = k * (r - 1).factorization 2 +
      k / 2 * ((r + 1).factorization 2 - 1) + k.factorial.factorization 2 := by
  have ht : 1 ≤ (r + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∏ j ∈ Icc 1 k, (r ^ j - 1) ≠ 0 := prod_ne_zero_iff.2 fun i hi ↦ by
      have := Nat.one_lt_pow (n := i) (by have := (mem_Icc.1 hi).1; omega) hr
      omega
    have h2 := Nat.one_lt_pow (n := k + 1) (by omega) hr
    rw [prod_Icc_succ_top (by omega), Nat.factorization_mul h1 (by omega), add_apply, ih,
      Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), add_apply]
    rcases Nat.even_or_odd (k + 1) with h | h
    · have h3 := val_two_even hr1 hr h (by omega)
      have h4 : (k + 1) / 2 = k / 2 + 1 := by obtain ⟨c, hc⟩ := h; omega
      rw [h4, add_mul, add_mul]; omega
    · have h3 := val_two_odd hr1 hr h
      have h4 : (k + 1) / 2 = k / 2 := by obtain ⟨c, hc⟩ := h; omega
      have h5 : (k + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h6 ↦
        (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h6)
      rw [h4, h3, h5, add_mul]; omega

theorem val_GL {r : ℕ} [hrp : Fact r.Prime] (hr2 : r ≠ 2) (k : ℕ) :
    2 * (Nat.card (GL (Fin k) (ZMod r))).factorization 2 ≤
      k * (2 * (r - 1).factorization 2 + (r + 1).factorization 2 + 1) := by
  have hr := hrp.out.one_lt
  have hr1 : ¬ 2 ∣ r := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp.out).1 h).symm
  have ht : 1 ≤ (r + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (by omega)
  have h1 : Nat.card (GL (Fin k) (ZMod r)) = (∏ i ∈ range k, r ^ i) * ∏ j ∈ Icc 1 k, (r ^ j - 1) := by
    rw [card_GL, Fin.prod_univ_eq_prod_range (fun i ↦ r ^ k - r ^ i) k]
    have e : ∏ j ∈ Icc 1 k, (r ^ j - 1) = ∏ i ∈ range k, (r ^ (k - i) - 1) := by
      rw [← prod_range_reflect (fun i ↦ r ^ (k - i) - 1) k]
      rw [show Icc 1 k = Ico 1 (k + 1) by ext i; rw [mem_Icc, mem_Ico]; omega, prod_Ico_eq_prod_range]
      refine prod_congr (by simp) fun i hi ↦ ?_
      have := mem_range.1 hi
      congr 2; omega
    rw [e, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [Nat.mul_sub, mul_one, ← pow_add, show i + (k - i) = k by omega]
  have h2 : (∏ i ∈ range k, r ^ i).factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
    obtain ⟨i, -, h⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h
    exact hr1 (Nat.prime_two.dvd_of_dvd_pow h)
  have h3 : ∏ i ∈ range k, r ^ i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (by omega)
  have h4 : ∏ j ∈ Icc 1 k, (r ^ j - 1) ≠ 0 := prod_ne_zero_iff.2 fun i hi ↦ by
    have := Nat.one_lt_pow (n := i) (by have := (mem_Icc.1 hi).1; omega) hr
    omega
  rw [h1, Nat.factorization_mul h3 h4, add_apply, h2, val_two_prod hr1 hr, zero_add]
  have h5 := legendre Nat.prime_two k
  obtain ⟨t, ht'⟩ : ∃ t, (r + 1).factorization 2 = t + 1 := ⟨(r + 1).factorization 2 - 1, by omega⟩
  rw [ht', Nat.add_sub_cancel]
  have h6 : 2 * (k / 2 * t) ≤ k * t := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le k 2)
  have h7 : k * (2 * (r - 1).factorization 2 + (t + 1) + 1) =
    2 * (k * (r - 1).factorization 2) + k * t + 2 * k := by ring
  rw [h7]; omega

theorem fact_two_of {n e : ℕ} (h1 : 2 ^ e ∣ n) (h2 : ¬ 2 ^ (e + 1) ∣ n) : n.factorization 2 = e :=
  (padic_eq Nat.prime_two n).symm.trans (padicValNat_eq_of_dvd Nat.prime_two h1 h2)

/-- The exponent in L6. -/
theorem lg_L6 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ((2 * (r - 1).factorization 2 + (r + 1).factorization 2 + 1 : ℕ) : ℝ) ≤
      2 * ((if r = 3 then 1.58 else 1.3) * lg r) := by
  have hr1 : ¬ 2 ∣ r := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h).symm
  have h1 := hr.one_lt
  have fac : ∀ n e : ℕ, n = 2 ^ e → n.factorization 2 = e := by
    rintro n e rfl; rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have lower : ∀ (a : ℝ) (n m : ℕ), 0 < a → 0 < n → (2 : ℝ) ^ m ≤ a ^ n → (m : ℝ) / n ≤ lg a := by
    intro a n m ha hn h
    have := lg_mono (by positivity) h
    rw [lg_two_pow, lg_pow] at this
    rw [div_le_iff₀ (by exact_mod_cast hn)]; linarith
  by_cases h3 : r = 3
  · subst h3
    rw [if_pos rfl, fac (3 - 1) 1 (by norm_num), fac (3 + 1) 2 (by norm_num)]
    have := lower 3 79 125 (by norm_num) (by norm_num) (by norm_num)
    push_cast; norm_num at this ⊢; linarith
  rw [if_neg h3]
  by_cases h5 : r = 5
  · subst h5
    rw [fac (5 - 1) 2 (by norm_num), fact_two_of (n := 5 + 1) (e := 1) (by norm_num) (by norm_num)]
    have := lower 5 13 30 (by norm_num) (by norm_num) (by norm_num)
    push_cast; norm_num at this ⊢; linarith
  have h7 : 7 ≤ r := by
    have : r ≠ 4 := by rintro rfl; exact absurd hr (by decide)
    have : r ≠ 6 := by rintro rfl; exact absurd hr (by decide)
    have := hr.two_le
    omega
  have hb : ∀ n : ℕ, n ≠ 0 → ((n.factorization 2 : ℕ) : ℝ) ≤ lg n := by
    intro n hn
    rw [← lg_two_pow]
    exact lg_mono (by positivity) (by exact_mod_cast Nat.ordProj_le 2 hn)
  have b1 := hb (r - 1) (by omega)
  have b2 := hb (r + 1) (by omega)
  have c1 : lg ((r - 1 : ℕ) : ℝ) ≤ lg r :=
    lg_mono (by exact_mod_cast (by omega : 0 < r - 1)) (by exact_mod_cast (by omega : r - 1 ≤ r))
  have c2 : lg ((r + 1 : ℕ) : ℝ) ≤ lg r + 1 := by
    have h8 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have := lg_mono (a := ((r + 1 : ℕ) : ℝ)) (b := r * 2) (by positivity)
      (by exact_mod_cast (by omega : r + 1 ≤ r * 2))
    rwa [lg, lg, Real.logb_mul h8.ne' (by norm_num), Real.logb_self_eq_one one_lt_two] at this
  by_cases h4 : 4 ∣ r - 1
  · -- `4 ∣ r - 1`, so `r ≥ 13`
    have h13 : 11 ≤ r := by
      have : r ≠ 9 := by rintro rfl; exact absurd hr (by decide)
      omega
    have h6 : (r + 1).factorization 2 = 1 := fact_two_of (by omega) (by omega)
    rw [h6]
    have h13' : (11 : ℝ) ≤ r := by exact_mod_cast h13
    have := lower r 3 10 (by linarith) (by norm_num) (by
      calc (2 : ℝ) ^ 10 ≤ 11 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h13' 3)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    norm_num at this; linarith
  · have h6 : (r - 1).factorization 2 = 1 := fact_two_of (by omega) (by omega)
    rw [h6]
    have h7' : (7 : ℝ) ≤ r := by exact_mod_cast h7
    have := lower r 2 5 (by linarith) (by norm_num) (by
      calc (2 : ℝ) ^ 5 ≤ 7 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h7' 2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    norm_num at this; linarith

theorem iii_L6 : III_L6 := by
  intro r k hr hr2 hk
  haveI := Fact.mk hr
  have h1 : (2 * (Nat.card (GL (Fin k) (ZMod r))).factorization 2 : ℝ) ≤
      k * ((2 * (r - 1).factorization 2 + (r + 1).factorization 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast val_GL hr2 k
  have h2 := mul_le_mul_of_nonneg_left (lg_L6 hr hr2) (show (0 : ℝ) ≤ k by positivity)
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  rw [rPart]
  push_cast
  conv_rhs => rw [← Real.rpow_logb two_pos (by norm_num) h0]
  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
  change _ ≤ lg r * _
  linarith

theorem iii_GL_bound : III_GL_bound := by
  refine ⟨fun d hd r k hr hr2 hex hk hrk ↦ ?_, GL3.2.2.1, GL3.2.1, fun q hq ↦ (order_PSU hq).2⟩
  by_cases h6 : r = 3 ∧ ∃ q, d = .twistedA 5 q ∧ q.card = 2
  · obtain ⟨rfl, q, rfl, hq⟩ := h6
    obtain ⟨h1, h2⟩ := iii_LemmaN.2.1 q hq
    rw [h1] at hrk
    rw [h2]
    have hk6 : k ≤ 6 := (Nat.pow_le_pow_iff_right (by norm_num)).1 hrk
    exact (GL3.2.2.2 k hk6).trans_lt (by norm_num)
  · have h1 := lemmaN_main d hd r hr hr2 (by
      rintro h3 q (h | h) hq
      · exact hex h3 q h hq
      · exact h6 ⟨h3, q, h, hq⟩)
    have h2 := iii_L6 r k hr hr2 hk
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
    have h3 : (r : ℝ) ^ ((if r = 3 then 1.58 else 1.3) * k : ℝ) ≤ ((r : ℝ) ^ k) ^ cr r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold cr; split_ifs <;> norm_num
    have h4 : ((r : ℝ) ^ k) ^ cr r ≤ (rPart r (lieOrder d) : ℝ) ^ cr r := by
      refine Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrk) ?_
      unfold cr; split_ifs <;> norm_num
    exact_mod_cast (h2.trans (h3.trans h4)).trans_lt h1

end Kourovka.Blueprint
