import KourovkaLean.Blueprint.T1
import KourovkaLean.Blueprint.TextB
import KourovkaLean.TrackC.Upper
import KourovkaLean.TrackC.Arith
import KourovkaLean.TrackB.General
import Mathlib.NumberTheory.Multiplicity

/-!
# The `p`-part of `|GL(k,r)|`: `T1_6` (Lemma 6 of Part T1) and `GL_rPart_14` (TEXT C, 7.2)

The lemmas `lte`, `val_Pr`, `legendre` repeat lemmas of `TrackB/Val.lean`.
-/

namespace Kourovka.Blueprint.TD

open Finset

theorem emult_eq {r : ℕ} (hr : r.Prime) {n : ℕ} (hn : n ≠ 0) :
    emultiplicity r n = (n.factorization r : ℕ) := by
  rw [emultiplicity_eq_coe]
  exact ⟨Nat.ordProj_dvd n r, Nat.pow_succ_factorization_not_dvd hn hr⟩

/-- LTE. -/
theorem lte {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {y : ℤ} (h1 : (r : ℤ) ∣ y - 1) {j : ℕ}
    (hj : j ≠ 0) (hy : y ^ j ≠ 1) :
    (y ^ j - 1).natAbs.factorization r = (y - 1).natAbs.factorization r + j.factorization r := by
  have hy1 : y ≠ 1 := by rintro rfl; exact hy (one_pow _)
  have hry : ¬ (r : ℤ) ∣ y := by
    intro h
    have h2 := dvd_sub h h1
    rw [sub_sub_cancel] at h2
    exact hr.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))
  have h := Int.emultiplicity_pow_sub_pow hr (hr.odd_of_ne_two hr2) (x := y) (y := 1) h1 hry j
  rw [one_pow, ← Int.emultiplicity_natAbs, ← Int.emultiplicity_natAbs,
    emult_eq hr (Int.natAbs_ne_zero.2 (sub_ne_zero.2 hy)),
    emult_eq hr (Int.natAbs_ne_zero.2 (sub_ne_zero.2 hy1)), emult_eq hr hj] at h
  exact_mod_cast h

/-- `∏_{i=1}^n |x^i - 1|`. -/
def Pr (x : ℤ) (n : ℕ) : ℕ := ∏ i ∈ Icc 1 n, (x ^ i - 1).natAbs

theorem Pr_ne_zero {x : ℤ} (hx : ∀ i : ℕ, 1 ≤ i → x ^ i ≠ 1) (n : ℕ) : Pr x n ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi ↦ Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx i (mem_Icc.1 hi).1))

theorem dvd_iff_ord {r : ℕ} {x : ℤ} {i : ℕ} :
    (r : ℤ) ∣ x ^ i - 1 ↔ orderOf (x : ZMod r) ∣ i := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

/-- The exponent of `r` in `∏ (x^i - 1)`. -/
theorem val_Pr {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x : ℤ} (hx : ∀ i : ℕ, 1 ≤ i → x ^ i ≠ 1)
    {e : ℕ} (he : orderOf (x : ZMod r) = e) (he0 : e ≠ 0) (n : ℕ) :
    (Pr x n).factorization r =
      n / e * (x ^ e - 1).natAbs.factorization r + (n / e).factorial.factorization r := by
  induction n with
  | zero => simp [Pr]
  | succ n ih =>
    have h0 : (x ^ (n + 1) - 1).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx (n + 1) (by omega)))
    have h1 : Pr x (n + 1) = Pr x n * (x ^ (n + 1) - 1).natAbs := prod_Icc_succ_top (by omega) _
    rw [h1, Nat.factorization_mul (Pr_ne_zero hx n) h0, add_apply, ih, Nat.succ_div]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hj0 : j ≠ 0 := by rintro rfl; omega
      have hdiv : n / e + 1 = j := by
        have := Nat.succ_div_of_dvd (a := n) (b := e) ⟨j, hj⟩
        rw [← this, hj, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0)]
      have h2 : (x ^ (n + 1) - 1).natAbs.factorization r =
          (x ^ e - 1).natAbs.factorization r + j.factorization r := by
        rw [hj, pow_mul]
        exact lte hr hr2 (dvd_iff_ord.2 (by rw [he])) hj0 (by rw [← pow_mul, ← hj]; exact hx _ (by omega))
      rw [h2, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        add_apply, hdiv]
      have : j * (x ^ e - 1).natAbs.factorization r =
          n / e * (x ^ e - 1).natAbs.factorization r + (x ^ e - 1).natAbs.factorization r := by
        rw [← hdiv]; ring
      omega
    · have h2 : (x ^ (n + 1) - 1).natAbs.factorization r = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun h3 ↦ h ?_
        rw [← he, ← dvd_iff_ord]
        exact Int.natCast_dvd.2 h3
      rw [h2]; simp

/-- Legendre. -/
theorem legendre {r : ℕ} (hr : r.Prime) (m : ℕ) : (r - 1) * m.factorial.factorization r ≤ m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact r.Prime := ⟨hr⟩
  have h1 := sub_one_mul_multiplicity_factorial_lt_of_ne_zero r (show m ≠ 0 by omega)
  rw [← Nat.padicValNat_def, padic_eq hr] at h1
  omega

/-- `|GL(k,r)| = r^{...} ∏ (r^j - 1)`. -/
theorem card_GL_eq (r : ℕ) [hrp : Fact r.Prime] (k : ℕ) :
    Nat.card (GL (Fin k) (ZMod r)) = (∏ i ∈ range k, r ^ i) * Pr r k := by
  have h0 : Nat.card (GL (Fin k) (ZMod r)) = ∏ i : Fin k, (r ^ k - r ^ (i : ℕ)) := by
    simp only [Matrix.card_GL_field, ZMod.card]
  have h1 : Pr r k = ∏ j ∈ Icc 1 k, (r ^ j - 1) := by
    refine prod_congr rfl fun i _ ↦ ?_
    have := Nat.one_le_pow i r hrp.out.pos
    zify [this]
    exact abs_of_nonneg (by have : (1 : ℤ) ≤ (r : ℤ) ^ i := by exact_mod_cast this
                            linarith)
  rw [h0, h1, Fin.prod_univ_eq_prod_range (fun i ↦ r ^ k - r ^ i) k]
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

/-- The `p`-part of `|GL(k,r)|`: `A^J v` with `J = ⌊k/e⌋`, `A` the `p`-part of `r^e - 1` and
`v` the `p`-part of `J!`. -/
theorem rPart_GL {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p ≠ r) (k : ℕ) :
    ∃ e J a v : ℕ, 1 ≤ e ∧ e * J ≤ k ∧ p ^ a ∣ r ^ e - 1 ∧ 2 ≤ r ^ e ∧ (p - 1) * v ≤ J - 1 ∧
      p ∣ r ^ e - 1 ∧ rPart p (Nat.card (GL (Fin k) (ZMod r))) = (p ^ a) ^ J * p ^ v := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hx : ∀ i : ℕ, 1 ≤ i → ((r : ℤ)) ^ i ≠ 1 := fun i hi h ↦ by
    have := Nat.one_lt_pow (n := i) (by omega) hr.one_lt
    have h' : r ^ i = 1 := by exact_mod_cast h
    omega
  set e := orderOf (((r : ℤ)) : ZMod p) with he
  have hr0 : ((r : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    intro h
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have he0 : e ≠ 0 := by
    rw [he, Ne, orderOf_eq_zero_iff', not_forall]
    exact ⟨p - 1, fun h ↦ h (by have := hp.two_le; omega) (ZMod.pow_card_sub_one_eq_one hr0)⟩
  have h1 := val_Pr hp hp2 hx he.symm he0 k
  have hge : 2 ≤ r ^ e := by
    have := Nat.one_lt_pow he0 hr.one_lt
    omega
  have hna : ((r : ℤ) ^ e - 1).natAbs = r ^ e - 1 := by
    have : (1 : ℤ) ≤ (r : ℤ) ^ e := by exact_mod_cast (by omega : 1 ≤ r ^ e)
    zify [(by omega : 1 ≤ r ^ e)]
    exact abs_of_nonneg (by linarith)
  rw [hna] at h1
  refine ⟨e, k / e, (r ^ e - 1).factorization p, (k / e).factorial.factorization p, by omega,
    Nat.mul_div_le _ _, Nat.ordProj_dvd _ _, hge, legendre hp _, ?_, ?_⟩
  · have := (dvd_iff_ord (r := p) (x := (r : ℤ)) (i := e)).2 (by rw [he])
    have h2 := Int.natCast_dvd.1 this
    rwa [hna] at h2
  · have h2 : (∏ i ∈ range k, r ^ i).factorization p = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
      obtain ⟨i, -, h⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
      exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow h))
    have h3 : ∏ i ∈ range k, r ^ i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ hr.ne_zero
    rw [rPart, card_GL_eq, Nat.factorization_mul h3 (Pr_ne_zero hx k), add_apply, h2, zero_add, h1,
      pow_add, mul_comm (k / e), pow_mul]

theorem t1_6 : T1_6 := by
  intro p r k hp hr hp2 hr2 hpr hk
  obtain ⟨e, J, a, v, he, hJ, ha, h2, hv, -, h⟩ := rPart_GL hp hr hp2 hpr k
  rw [h]
  have hp1 := hp.two_le
  have hv2 : p ^ v ≤ 2 ^ (J - 1) := by
    have h3 : p ≤ 2 ^ (p - 1) := by
      have := Nat.lt_two_pow_self (n := p - 1); omega
    calc p ^ v ≤ (2 ^ (p - 1)) ^ v := Nat.pow_le_pow_left h3 v
      _ = 2 ^ ((p - 1) * v) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right two_pos hv
  rcases Nat.eq_zero_or_pos J with rfl | hJ0
  · have : v = 0 := by
      have : (p - 1) * v = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    subst this
    simpa using Nat.one_lt_pow (by omega) hr.one_lt
  -- `2 p^a ≤ r^e - 1`
  have h3 : 2 * p ^ a < r ^ e := by
    have h4 : 2 ∣ r ^ e - 1 := (Nat.Odd.sub_odd ((hr.odd_of_ne_two hr2).pow) odd_one).two_dvd
    have h5 : 2 * p ^ a ∣ r ^ e - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).pow_right a) h4 ha
    have := Nat.le_of_dvd (by omega) h5
    omega
  calc (p ^ a) ^ J * p ^ v ≤ (p ^ a) ^ J * 2 ^ (J - 1) := Nat.mul_le_mul_left _ hv2
    _ ≤ (p ^ a) ^ J * 2 ^ J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
    _ = (2 * p ^ a) ^ J := by rw [mul_pow, mul_comm]
    _ < (r ^ e) ^ J := Nat.pow_lt_pow_left h3 (by omega)
    _ = r ^ (e * J) := by rw [pow_mul]
    _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hJ

theorem sq_le_three_pow {p : ℕ} (hp : 3 ≤ p) : p ^ 2 ≤ 3 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [Nat.add_sub_cancel]
    have : 3 ^ p = 3 * 3 ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; nlinarith

theorem gl_rPart_14 : GL_rPart_14 := by
  intro p r c hp hr hp2 hpr hc
  obtain ⟨e, J, a, v, he, hJ, ha, h2, hv, hd, h⟩ := rPart_GL hp hr hp2 hpr c
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have key : ((p ^ a) ^ J * p ^ v) ^ 10 < r ^ (14 * c) := by
    have hv2 : (p ^ v) ^ 10 ≤ 3 ^ (5 * (J - 1)) := by
      calc (p ^ v) ^ 10 = (p ^ 2) ^ (5 * v) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (3 ^ (p - 1)) ^ (5 * v) := Nat.pow_le_pow_left (sq_le_three_pow hp3) _
        _ = 3 ^ (5 * ((p - 1) * v)) := by rw [← pow_mul]; congr 1; ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · have h3 : (p ^ v) ^ 10 ≤ 1 := by simpa using hv2
      rw [mul_pow, pow_zero, one_pow, one_mul]
      exact h3.trans_lt (Nat.one_lt_pow (by omega) hr.one_lt)
    have hR : 4 ≤ r ^ e := by have := Nat.le_of_dvd (by omega) hd; omega
    have h4 : 3 ^ 5 ≤ (r ^ e) ^ 4 := by
      calc 3 ^ 5 ≤ 4 ^ 4 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left hR 4
    have h5 : p ^ a < r ^ e := by have := Nat.le_of_dvd (by omega) ha; omega
    calc ((p ^ a) ^ J * p ^ v) ^ 10 = (p ^ a) ^ (10 * J) * (p ^ v) ^ 10 := by
          rw [mul_pow, ← pow_mul (p ^ a), mul_comm J]
      _ ≤ (p ^ a) ^ (10 * J) * 3 ^ (5 * (J - 1)) := Nat.mul_le_mul_left _ hv2
      _ ≤ (p ^ a) ^ (10 * J) * ((r ^ e) ^ 4) ^ J := by
          refine Nat.mul_le_mul_left _ ?_
          rw [pow_mul]
          exact (Nat.pow_le_pow_left h4 _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
      _ < (r ^ e) ^ (10 * J) * ((r ^ e) ^ 4) ^ J :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h5 (by omega)) (by positivity)
      _ = r ^ (14 * (e * J)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right hr.pos (by omega)
  rw [h]
  have h6 : ((((p ^ a) ^ J * p ^ v : ℕ)) : ℝ) ^ 10 < ((r : ℝ) ^ (1.4 * c : ℝ)) ^ 10 := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ (1.4 * c : ℝ)), ← Real.rpow_mul (by positivity),
      show (1.4 * c : ℝ) * ((10 : ℕ) : ℝ) = ((14 * c : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast key
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h6

end Kourovka.Blueprint.TD
