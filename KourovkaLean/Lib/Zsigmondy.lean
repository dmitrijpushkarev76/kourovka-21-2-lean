import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Zsigmondy's theorem for bases `≥ 3` and exponents `≥ 3`

(E2) of TEXT I: "for p odd and m >= 3, p^m - 1 has a prime divisor x not dividing p^i - 1 for i < m
(a primitive prime); then ord_x(p) = m, so x = 1 (mod m)." Proved here for every integer base `≥ 3`.
-/

namespace Kourovka

open Polynomial

/-- A prime `x` dividing both `m` and `Φ_m(a)`: `m = x^k m₁` with `m₁ ∣ x - 1`, `k ≥ 1`. -/
theorem cyclotomic_bad_prime {a m x : ℕ} (hx : x.Prime) (hm : 0 < m)
    (hxN : (x : ℤ) ∣ (cyclotomic m ℤ).eval (a : ℤ)) (hxm : x ∣ m) :
    ∃ k m₁, 1 ≤ k ∧ m = x ^ k * m₁ ∧ m₁ ∣ x - 1 ∧ (a : ZMod x) ^ m₁ = 1 := by
  have := Fact.mk hx
  obtain ⟨k, m₁, hm₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' x hx.ne_one
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this, pow_zero, one_mul] at hxm
    exact hm₁ hxm
  have : NeZero (m₁ : ZMod x) := ⟨fun h ↦ hm₁ ((ZMod.natCast_eq_zero_iff _ _).1 h)⟩
  have hroot : (cyclotomic (x ^ k * m₁) (ZMod x)).IsRoot (a : ZMod x) := by
    have h1 := eval_intCast_map (Int.castRingHom (ZMod x)) (cyclotomic (x ^ k * m₁) ℤ) (a : ℤ)
    rw [map_cyclotomic_int, Int.cast_natCast] at h1
    rw [IsRoot.def, h1, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hxN
  have hprim := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.1 hroot
  have h0 : (a : ZMod x) ≠ 0 := by
    intro h
    have h1 := hprim.pow_eq_one
    have h2 : m₁ ≠ 0 := by rintro rfl; exact hm₁ (dvd_zero _)
    rw [h, zero_pow h2] at h1
    exact zero_ne_one h1
  refine ⟨k, m₁, hk, rfl, ?_, hprim.pow_eq_one⟩
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one h0

/-- A bad prime divides `Φ_m(a)` only once, for `m ≥ 3`. -/
theorem cyclotomic_bad_prime_sq {a m x : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) (hx : x.Prime)
    (hxN : (x : ℤ) ∣ (cyclotomic m ℤ).eval (a : ℤ)) (hxm : x ∣ m) :
    ¬ (x : ℤ) ^ 2 ∣ (cyclotomic m ℤ).eval (a : ℤ) := by
  have := Fact.mk hx
  obtain ⟨k, m₁, hk, hmk, hm₁, hpow⟩ := cyclotomic_bad_prime hx (by omega) hxN hxm
  obtain ⟨m', rfl⟩ := hxm
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm'eq : m' = x ^ (k - 1) * m₁ := by
    refine Nat.eq_of_mul_eq_mul_left hx.pos ?_
    rw [hmk, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  -- `(y - 1) Φ_m(a) ∣ y ^ x - 1` with `y = a ^ m'`
  let y : ℕ := a ^ m'
  have hy1 : 1 < y := Nat.one_lt_pow hm'0.ne' (by omega)
  have hdvd : ((y : ℤ) - 1) * (cyclotomic (x * m') ℤ).eval (a : ℤ) ∣ (y : ℤ) ^ x - 1 := by
    have h1 : m' ∈ (x * m').properDivisors :=
      Nat.mem_properDivisors.2 ⟨dvd_mul_left _ _, lt_mul_of_one_lt_left hm'0 hx.one_lt⟩
    have h2 := map_dvd (evalRingHom (a : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ h1)
    simp only [coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
    simpa [y, ← pow_mul, mul_comm m' x] using h2
  have hxy : (x : ℤ) ∣ (y : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [y]
    rw [hm'eq, mul_comm, pow_mul, hpow, one_pow, sub_self]
  have hy0 : (y : ℤ) - 1 ≠ 0 := by
    have : (1 : ℤ) < y := by exact_mod_cast hy1
    omega
  rcases hx.eq_two_or_odd' with rfl | hodd
  · -- `x = 2`: `m` is a power of 2 and `y` is an odd square
    have hm₁1 : m₁ = 1 := Nat.dvd_one.1 (by simpa using hm₁)
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      rw [this, hm₁1] at hmk
      omega
    have hsq : y = (a ^ (2 ^ (k - 2))) ^ 2 := by
      simp only [y]
      rw [hm'eq, hm₁1, mul_one, ← pow_mul, ← pow_succ]
      congr 2; omega
    intro h4
    have h5 : (cyclotomic (2 * m') ℤ).eval (a : ℤ) ∣ (y : ℤ) + 1 := by
      have : ((y : ℤ) - 1) * (cyclotomic (2 * m') ℤ).eval (a : ℤ) ∣ ((y : ℤ) - 1) * ((y : ℤ) + 1) := by
        convert hdvd using 1; ring
      exact (mul_dvd_mul_iff_left hy0).1 this
    have h6 : (4 : ℤ) ∣ (y : ℤ) + 1 := by
      have := h4.trans h5
      norm_num at this
      exact this
    have h7 : ∀ z : ℤ, ¬ (4 : ℤ) ∣ z ^ 2 + 1 := by
      intro z hz
      have h8 : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
      have h9 := Int.emod_emod_of_dvd (z ^ 2 + 1) (dvd_refl 4)
      rcases h8 with h | h | h | h <;>
        · have : (z ^ 2 + 1) % 4 = ((z % 4) ^ 2 + 1) % 4 := by simp [Int.add_emod, pow_two, Int.mul_emod]
          rw [h] at this
          omega
    refine h7 ((a : ℤ) ^ (2 ^ (k - 2))) ?_
    rw [hsq] at h6
    exact_mod_cast h6
  · -- `x` odd: lifting the exponent
    intro h2
    have hy' : ¬ (x : ℤ) ∣ (y : ℤ) := by
      intro h
      have h3 : (x : ℤ) ∣ 1 := by simpa using dvd_sub h hxy
      exact hx.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)
    have hlte := Int.emultiplicity_pow_sub_pow hx hodd (x := (y : ℤ)) (y := 1) hxy hy' x
    rw [one_pow] at hlte
    have hfin : FiniteMultiplicity (x : ℤ) ((y : ℤ) - 1) :=
      Int.finiteMultiplicity_iff.2 ⟨by simpa using hx.ne_one, hy0⟩
    have hself : emultiplicity x x = 1 := by
      simpa using (Nat.finiteMultiplicity_iff.2 ⟨hx.ne_one, hx.pos⟩).emultiplicity_self
    obtain ⟨c, hc⟩ : ∃ c, multiplicity (x : ℤ) ((y : ℤ) - 1) = c := ⟨_, rfl⟩
    have h3 : (x : ℤ) ^ (c + 2) ∣ (y : ℤ) ^ x - 1 := by
      rw [pow_add]
      exact (mul_dvd_mul (hc ▸ pow_multiplicity_dvd _ _) h2).trans hdvd
    have h4 := le_emultiplicity_of_pow_dvd h3
    rw [hlte, hself, hfin.emultiplicity_eq_multiplicity, hc] at h4
    have h5 : c + 2 ≤ c + 1 := by exact_mod_cast h4
    omega

/-- Zsigmondy's theorem for bases `a ≥ 3` and exponents `m ≥ 3`. -/
theorem exists_primitive_prime {a m : ℕ} (ha : 3 ≤ a) (hm : 3 ≤ m) :
    ∃ x : ℕ, x.Prime ∧ orderOf (a : ZMod x) = m := by
  by_contra hno
  push Not at hno
  set N := (cyclotomic m ℤ).eval (a : ℤ) with hN
  have hbad : ∀ x : ℕ, x.Prime → (x : ℤ) ∣ N → x ∣ m := by
    intro x hx hxN
    have := Fact.mk hx
    by_contra hxm
    have : NeZero (m : ZMod x) := ⟨fun h ↦ hxm ((ZMod.natCast_eq_zero_iff _ _).1 h)⟩
    refine hno x hx (IsPrimitiveRoot.eq_orderOf (isRoot_cyclotomic_iff.1 ?_)).symm
    have h1 := eval_intCast_map (Int.castRingHom (ZMod x)) (cyclotomic m ℤ) (a : ℤ)
    rw [map_cyclotomic_int, Int.cast_natCast] at h1
    rw [IsRoot.def, h1, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hxN
  have hlow : 2 ^ m.totient < N.natAbs := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _)
      (sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := m) (q := a) (by omega) (by omega))
  have hN1 : N.natAbs ≠ 1 := by
    have : 1 ≤ 2 ^ m.totient := Nat.one_le_two_pow
    omega
  let x := N.natAbs.minFac
  have hx : x.Prime := Nat.minFac_prime hN1
  have hxN : (x : ℤ) ∣ N := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have huniq : ∀ y : ℕ, y.Prime → y ∣ N.natAbs → y = x := by
    -- of two bad primes each would be smaller than the other
    have key : ∀ y z : ℕ, y.Prime → z.Prime → (y : ℤ) ∣ N → (z : ℤ) ∣ N → y ≠ z → y < z := by
      intro y z hy hz hyN hzN hne
      obtain ⟨k, m₁, -, hmk, hm₁, -⟩ := cyclotomic_bad_prime hz (by omega) hzN (hbad z hz hzN)
      have h1 : y ∣ m₁ := by
        have h2 := hbad y hy hyN
        rw [hmk] at h2
        refine (hy.dvd_mul.1 h2).resolve_left fun h3 ↦ hne ?_
        exact (Nat.prime_dvd_prime_iff_eq hy hz).1 (hy.dvd_of_dvd_pow h3)
      have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hz.one_lt) (h1.trans hm₁)
      have := hz.one_lt
      omega
    intro y hy hyN
    by_contra hne
    have h1 := key y x hy hx (Int.natCast_dvd.2 hyN) hxN hne
    have h2 := key x y hx hy hxN (Int.natCast_dvd.2 hyN) (Ne.symm hne)
    omega
  have hNx : N.natAbs = x := by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (n := N.natAbs) (p := x)
      (Nat.ne_zero_of_lt hlow)
      fun {y} hy hyN ↦ huniq y hy hyN
    have h2 := cyclotomic_bad_prime_sq (by omega) hm hx hxN (hbad x hx hxN)
    have h3 : N.natAbs.primeFactorsList.length < 2 := by
      by_contra h4
      refine h2 (Int.natCast_dvd.1 ?_ |> fun h ↦ by exact_mod_cast Int.natCast_dvd.2 h)
      rw [← hN, Int.natCast_dvd, h1]
      exact pow_dvd_pow x (not_lt.1 h4)
    interval_cases h5 : N.natAbs.primeFactorsList.length
    · simp at h1; omega
    · simpa using h1
  have h1 : x - 1 ≤ m.totient := by
    rw [← Nat.totient_prime hx]
    exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega))
      (Nat.totient_dvd_of_dvd (hbad x hx hxN))
  have h2 : x - 1 < 2 ^ (x - 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (x - 1) ≤ 2 ^ m.totient := Nat.pow_le_pow_right two_pos h1
  have := hx.pos
  omega

/-- A primitive prime is `1` modulo the exponent. -/
theorem primitive_prime_dvd {a m x : ℕ} (hx : x.Prime) (hm : 0 < m)
    (h : orderOf (a : ZMod x) = m) : m ∣ x - 1 := by
  have := Fact.mk hx
  rw [← h]
  refine ZMod.orderOf_dvd_card_sub_one fun h0 ↦ ?_
  rw [h0, orderOf_zero] at h
  omega

end Kourovka
