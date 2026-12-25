import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Frobenius complements, the prime 2: preparations

* `eq_of_involutions`: if a group acts on a finite nontrivial group so that only `1` has nontrivial
  fixed points, then it has at most one element of order 2;
* `nonempty_mulEquiv_quaternion`: recognition of the generalized quaternion groups;
* `arith_two_pow`: the congruences modulo `2 ^ k` for the action on a cyclic normal subgroup.
-/

namespace Kourovka.Proved

open Subgroup

/-- An involution without nontrivial fixed points inverts every element. Two such involutions have
a trivially acting product, so they are equal. -/
theorem eq_of_involutions {P R : Type*} [Group P] [Group R] [Finite R] [Nontrivial R]
    (a : P →* MulAut R) (hfix : ∀ g : P, g ≠ 1 → ∀ r : R, a g r = r → r = 1)
    {g h : P} (hg : g ^ 2 = 1) (hg1 : g ≠ 1) (hh : h ^ 2 = 1) (hh1 : h ≠ 1) : g = h := by
  have key : ∀ g : P, g ^ 2 = 1 → g ≠ 1 → ∀ r : R, a g r = r⁻¹ := by
    intro g hg hg1 r
    have hf : MonoidHom.FixedPointFree (a g) := fun r hr ↦ hfix g hg1 r hr
    have hi : Function.Involutive (a g) := fun r ↦ by
      rw [← MulAut.mul_apply, ← map_mul, ← sq, hg, map_one, MulAut.one_apply]
    exact congrFun (hf.coe_eq_inv_of_involutive hi) r
  have h1 : g * h = 1 := by
    by_contra h1
    obtain ⟨r, hr⟩ := exists_ne (1 : R)
    refine hr (hfix (g * h) h1 r ?_)
    rw [map_mul, MulAut.mul_apply, key h hh hh1, key g hg hg1, inv_inv]
  calc g = h⁻¹ := eq_inv_of_mul_eq_one_left h1
    _ = h := inv_eq_of_mul_eq_one_left (by rw [← sq, hh])

/-- Recognition of the generalized quaternion group of order `4 n`: `r` has order `2 n`,
`s ^ 2 = r ^ n`, `s` inverts `r`, and the group is `⟨r⟩ ∪ s⟨r⟩`. -/
theorem nonempty_mulEquiv_quaternion {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0) {r s : G}
    (hr : orderOf r = 2 * n) (hs : s ^ 2 = r ^ n) (hc : s * r * s⁻¹ = r⁻¹) (hsr : s ∉ zpowers r)
    (hgen : ∀ y : G, y ∈ zpowers r ∨ s⁻¹ * y ∈ zpowers r) :
    Nonempty (G ≃* QuaternionGroup n) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hmod : ∀ m : ℕ, r ^ (m % (2 * n)) = r ^ m := fun m ↦ by rw [← hr, pow_mod_orderOf]
  let φ : ZMod (2 * n) → G := fun i ↦ r ^ i.val
  have hadd : ∀ i j, φ (i + j) = φ i * φ j := fun i j ↦ by
    change r ^ (i + j).val = r ^ i.val * r ^ j.val
    rw [ZMod.val_add, hmod, pow_add]
  have hnat : ∀ m : ℕ, φ (m : ZMod (2 * n)) = r ^ m := fun m ↦ by
    change r ^ (m : ZMod (2 * n)).val = r ^ m
    rw [ZMod.val_natCast, hmod]
  have hsub : ∀ i j, φ (i - j) = (φ j)⁻¹ * φ i := fun i j ↦ by
    rw [eq_inv_mul_iff_mul_eq, ← hadd, add_sub_cancel]
  have hmove : ∀ i, φ i * s = s * (φ i)⁻¹ := fun i ↦ by
    have h1 : s * φ i * s⁻¹ = (φ i)⁻¹ := by
      change s * r ^ i.val * s⁻¹ = (r ^ i.val)⁻¹
      rw [← conj_pow, hc, inv_pow]
    calc φ i * s = (s * φ i * s⁻¹)⁻¹ * s := by rw [h1, inv_inv]
      _ = s * (φ i)⁻¹ := by group
  let f : QuaternionGroup n → G := fun q ↦ match q with
    | .a i => φ i
    | .xa i => s * φ i
  have hfa : ∀ i, f (.a i) = φ i := fun _ ↦ rfl
  have hfx : ∀ i, f (.xa i) = s * φ i := fun _ ↦ rfl
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · rw [QuaternionGroup.a_mul_a, hfa, hfa, hfa, hadd]
    · rw [QuaternionGroup.a_mul_xa, hfx, hfa, hfx, hsub, ← mul_assoc (φ i), hmove, mul_assoc]
    · rw [QuaternionGroup.xa_mul_a, hfx, hfx, hfa, hadd, mul_assoc]
    · rw [QuaternionGroup.xa_mul_xa, hfa, hfx, hfx, add_sub_assoc, hadd, hnat, hsub, ← hs, sq]
      calc s * s * ((φ i)⁻¹ * φ j) = s * (s * (φ i)⁻¹) * φ j := by simp only [mul_assoc]
        _ = s * (φ i * s) * φ j := by rw [hmove]
        _ = s * φ i * (s * φ j) := by simp only [mul_assoc]
  let F : QuaternionGroup n →* G := MonoidHom.mk' f hmul
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) hi
    · have h1 : r ^ i.val = 1 := hi
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [hr] at h2
      have h3 := Nat.eq_zero_of_dvd_of_lt h2 i.val_lt
      rw [(ZMod.val_eq_zero i).1 h3, QuaternionGroup.a_zero]
    · exfalso
      have h1 : s * r ^ i.val = 1 := hi
      apply hsr
      rw [eq_inv_of_mul_eq_one_left h1]
      exact inv_mem (pow_mem (mem_zpowers r) _)
  have hfin : IsOfFinOrder r := orderOf_pos_iff.1 (by omega)
  have hz : ∀ y ∈ zpowers r, ∃ i, φ i = y := by
    intro y hy
    obtain ⟨m, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 hy
    exact ⟨m, hnat m⟩
  have hsurj : Function.Surjective F := by
    intro y
    rcases hgen y with h | h
    · obtain ⟨i, hi⟩ := hz y h
      exact ⟨.a i, hi⟩
    · obtain ⟨i, hi⟩ := hz _ h
      refine ⟨.xa i, ?_⟩
      change s * φ i = y
      rw [hi, mul_inv_cancel_left]
  exact ⟨(MulEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩

/-- The congruences modulo `2 ^ k`. Here `s` is the exponent of the action of `x` on `⟨a⟩`, and
`x ^ 2 = a ^ m`; the last hypothesis says that no `a ^ t x` is an involution. -/
theorem arith_two_pow (k : ℕ) (s m : ℤ) (h1 : (2 : ℤ) ^ k ∣ (s - 1) * m)
    (h2 : (2 : ℤ) ^ k ∣ (s - 1) * (s + 1)) (h3 : ¬ (2 : ℤ) ^ k ∣ s - 1)
    (h4 : ∀ t : ℤ, ¬ (2 : ℤ) ^ k ∣ t * (s + 1) + m) :
    2 ≤ k ∧ (2 : ℤ) ^ k ∣ s + 1 ∧ (2 : ℤ) ^ k ∣ 2 * m := by
  have hco : ∀ u : ℤ, ¬ (2 : ℤ) ∣ u → IsCoprime ((2 : ℤ) ^ k) u := fun u hu ↦
    (Int.prime_two.coprime_iff_not_dvd.2 hu).pow_left
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h3 (by simp)
  have h2k : (2 : ℤ) ∣ 2 ^ k := dvd_pow_self _ hk0
  have hs : (2 : ℤ) ∣ s - 1 := by
    rcases Int.prime_two.dvd_or_dvd (h2k.trans h2) with h | h
    · exact h
    · omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact h3 (by simpa using hs)
  have hm : (2 : ℤ) ∣ m := by
    by_contra hm
    exact h3 ((hco m hm).dvd_of_dvd_mul_right h1)
  obtain ⟨m', rfl⟩ := hm
  obtain ⟨v, hv⟩ := hs
  have hs1 : s + 1 = 2 * (v + 1) := by linarith
  -- `s = 1` modulo 4 is impossible
  have hvodd : ¬ (2 : ℤ) ∣ v := by
    intro hv2
    obtain ⟨p, q, hpq⟩ := hco (v + 1) (by omega)
    refine h4 (-(m' * q)) ⟨2 * m' * p, ?_⟩
    rw [hs1]
    linear_combination (-(2 * m')) * hpq
  have h5 : (2 : ℤ) ^ k ∣ 2 * (2 * m') := by
    refine (hco v hvodd).dvd_of_dvd_mul_left ?_
    rw [hv] at h1
    convert h1 using 1
    ring
  have h6 : (2 : ℤ) ^ k ∣ 2 * (s + 1) := by
    refine (hco v hvodd).dvd_of_dvd_mul_left ?_
    rw [hv] at h2
    convert h2 using 1
    ring
  refine ⟨by omega, ?_, h5⟩
  obtain ⟨d, hd⟩ := h5
  obtain ⟨c, hc⟩ := h6
  rcases Int.even_or_odd' c with ⟨c', rfl | rfl⟩
  · exact ⟨c', by linarith⟩
  · exfalso
    refine h4 d ⟨d * (c' + 1), mul_left_cancel₀ (two_ne_zero' ℤ) ?_⟩
    linear_combination d * hc + hd

end Kourovka.Proved
