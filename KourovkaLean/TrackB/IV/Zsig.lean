import KourovkaLean.TrackC.Cyclo
import KourovkaLean.TrackC.Totient
import KourovkaLean.TrackB.IV.Orders

/-!
# Zsigmondy's theorem for the base 2 and exponents `≥ 12`, without an external theorem
-/

namespace Kourovka.Blueprint.TB4

theorem totient_ge {m : ℕ} (hm : 13 ≤ m) : 6 ≤ m.totient := by
  by_contra h
  have h1 := le_totient_mul_log m (by omega)
  have h2 : m ≤ 5 * (Nat.log 2 m + 1) := h1.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ k, 5 ≤ k → 5 * (k + 1) < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have h4 : Nat.log 2 m < 5 := by
    by_contra h5
    have := key _ (not_lt.1 h5)
    omega
  have h5 : m ≤ 25 := by omega
  revert h
  have : ∀ m ≤ 25, 13 ≤ m → 6 ≤ m.totient := by decide +kernel
  exact fun h ↦ h (this m h5 hm)

theorem zsig_two {m : ℕ} (hm : 12 ≤ m) : ∃ u : ℕ, u.Prime ∧ orderOf (2 : ZMod u) = m := by
  by_contra hno
  push Not at hno
  have hm0 : 0 < m := by omega
  have hdvd : ∀ x : ℕ, x.Prime → x ∣ Phi m 2 → x ∣ m := by
    intro x hx h
    by_contra h1
    exact hno x hx (by simpa using orderOf_of_dvd_Phi hx h h1)
  have hgt := Phi_gt (m := m) (q := 2) le_rfl hm0
  push_cast at hgt
  have h16 : (2 : ℝ) ^ 4 ≤ 2 ^ m.totient := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.lt_or_ge m 13 with h | h
    · rw [show m = 12 by omega]; decide +kernel
    · exact (by norm_num : 4 ≤ 6).trans (totient_ge h)
  have h1 : Phi m 2 ≠ 1 := by
    intro h; rw [h] at hgt; norm_num at hgt h16; linarith
  obtain ⟨x, hx, hxP⟩ := Nat.exists_prime_and_dvd h1
  have hxm := hdvd x hx hxP
  have hP0 : Phi m 2 ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt h16; linarith
  have h2 := Nat.eq_prime_pow_of_unique_prime_dvd (n := Phi m 2) (p := x) hP0
    (fun {y} hy h ↦ bad_prime_unique hm0 hy hx h hxP (hdvd y hy h) hxm)
  set j := (Phi m 2).primeFactorsList.length
  have hj : j < 2 := by
    by_contra hj
    have h3 : x ^ 2 ∣ Phi m 2 := by rw [h2]; exact pow_dvd_pow x (by omega)
    refine cyclotomic_bad_prime_sq (a := 2) le_rfl (by omega) hx (Int.natCast_dvd.2 hxP) hxm ?_
    have := Int.natCast_dvd.2 h3
    push_cast at this ⊢; exact this
  have h3 : Phi m 2 ≤ x := by
    rw [h2]
    calc x ^ j ≤ x ^ 1 := Nat.pow_le_pow_right hx.pos (by omega)
      _ = x := pow_one x
  have h4 : (0.288 : ℝ) * 2 ^ m.totient < x := hgt.trans_le (by exact_mod_cast h3)
  have h5 : 5 ≤ x := by
    have : (4 : ℝ) < x := by norm_num at h16; linarith
    have : 4 < x := by exact_mod_cast this
    omega
  have hm13 : 13 ≤ m := by
    by_contra h
    rw [show m = 12 by omega] at hxm
    have : x ∣ 2 ^ 2 * 3 := hxm
    rcases hx.dvd_mul.1 this with h | h
    · have := Nat.le_of_dvd (by norm_num) (hx.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have h6 := totient_ge hm13
  have h7 : x - 1 ≤ m.totient := by
    rw [← Nat.totient_prime hx]
    exact Nat.le_of_dvd (Nat.totient_pos.2 hm0) (Nat.totient_dvd_of_dvd hxm)
  have key : ∀ k, 6 ≤ k → 4 * (k + 1) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have h8 : 4 * x ≤ 2 ^ m.totient := (by omega : 4 * x ≤ 4 * (m.totient + 1)).trans (key _ h6)
  have h9 : (4 : ℝ) * x ≤ 2 ^ m.totient := by exact_mod_cast h8
  have : (0 : ℝ) < x := by exact_mod_cast hx.pos
  linarith

theorem zsig_eight {m : ℕ} (hm : 8 ≤ m) : ∃ u : ℕ, u.Prime ∧ orderOf (2 : ZMod u) = m := by
  rcases Nat.lt_or_ge m 12 with h | h
  · have key : ∀ u e : ℕ, u.Prime → 0 < e → (2 : ZMod u) ^ e = 1 →
        (∀ r : ℕ, r.Prime → r ∣ e → (2 : ZMod u) ^ (e / r) ≠ 1) → orderOf (2 : ZMod u) = e :=
      fun u e _ _ h1 h2 ↦ orderOf_eq_of_pow_and_pow_div_prime h1 h2
    interval_cases m
    · refine ⟨17, by norm_num, key 17 8 (by norm_num) (by norm_num) (by decide) fun r hr h ↦ ?_⟩
      have h1 : r ∣ 2 ^ 3 := h
      rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h1)]; decide
    · refine ⟨73, by norm_num, key 73 9 (by norm_num) (by norm_num) (by decide) fun r hr h ↦ ?_⟩
      have h1 : r ∣ 3 ^ 2 := h
      rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h1)]; decide
    · refine ⟨11, by norm_num, key 11 10 (by norm_num) (by norm_num) (by decide) fun r hr h ↦ ?_⟩
      have h1 : r ∣ 2 * 5 := h
      rcases hr.dvd_mul.1 h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2]; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h2]; decide
    · refine ⟨23, by norm_num, key 23 11 (by norm_num) (by norm_num) (by decide) fun r hr h ↦ ?_⟩
      rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h]; decide
  · exact zsig_two h

end Kourovka.Blueprint.TB4
