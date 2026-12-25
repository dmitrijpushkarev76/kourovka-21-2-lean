import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
# The region computation, part 1: primes of a given index

Pure number theory behind `Computation_region` (the program `region2.py`). If `d ∣ q ^ k - 1` is
coprime to all `q ^ (k / r) - 1`, `r` a prime divisor of `k`, then every prime divisor `x` of `d`
has `ord_x(q) = k`, so `x ≡ 1 (mod k)`. If `d > 1` is also coprime to all numbers `j k + 1 ≤ X`,
then `x > X`. The function `big` finds such a `d` and tests these conditions. Its value is computed
by the kernel, and only its soundness is needed.
-/

namespace Kourovka.Proved.Reg

theorem pow_eq_one_iff {q x : ℕ} (hq : 0 < q) (m : ℕ) :
    ((q : ℕ) : ZMod x) ^ m = 1 ↔ x ∣ q ^ m - 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq
  rw [← Nat.modEq_iff_dvd' h1, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

/-- A prime divisor `x` of `d ∣ q ^ k - 1` has index `k` if `d` is coprime to `q ^ (k / r) - 1` for
all primes `r ∣ k`. -/
theorem orderOf_eq_of_dvd {q k d x : ℕ} (hq : 0 < q) (hd : d ∣ q ^ k - 1)
    (hr : ∀ r, r.Prime → r ∣ k → Nat.Coprime d (q ^ (k / r) - 1)) (hx : x.Prime) (hxd : x ∣ d) :
    orderOf ((q : ℕ) : ZMod x) = k := by
  refine orderOf_eq_of_pow_and_pow_div_prime ((pow_eq_one_iff hq k).2 (hxd.trans hd))
    fun r hp hrk h ↦ ?_
  have h2 := Nat.dvd_gcd hxd ((pow_eq_one_iff hq _).1 h)
  rw [hr r hp hrk] at h2
  exact hx.one_lt.ne' (Nat.dvd_one.1 h2)

/-- A prime of index `k > 0` is `1` modulo `k`. -/
theorem index_dvd {x k : ℕ} (hx : x.Prime) (hk : 0 < k) {a : ZMod x} (h : orderOf a = k) :
    k ∣ x - 1 := by
  have : Fact x.Prime := ⟨hx⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [orderOf_zero] at h
    omega
  rw [← h]
  exact ZMod.orderOf_dvd_card_sub_one ha

/-- `∏_{1 ≤ j ≤ m} (j k + 1)`. -/
def smallP (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => ((m + 1) * k + 1) * smallP k m

theorem dvd_smallP {k j : ℕ} (hj : 1 ≤ j) : ∀ {m : ℕ}, j ≤ m → j * k + 1 ∣ smallP k m
  | 0, h => by omega
  | m + 1, h => by
    rcases Nat.lt_or_ge m j with h1 | h1
    · obtain rfl : j = m + 1 := by omega
      exact Dvd.intro _ rfl
    · exact (dvd_smallP hj h1).trans (Dvd.intro_left _ rfl)

/-- `∏_{r ∈ rs} (q ^ (k / r) - 1)`. -/
def lowP (k q : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: rs => (q ^ (k / r) - 1) * lowP k q rs

theorem dvd_lowP {k q r : ℕ} : ∀ {rs : List ℕ}, r ∈ rs → q ^ (k / r) - 1 ∣ lowP k q rs
  | [], h => by simp at h
  | s :: rs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Dvd.intro _ rfl
    · exact (dvd_lowP h).trans (Dvd.intro_left _ rfl)

/-- `1 < d` and `d` is coprime to `B`. -/
def big2 (d B : ℕ) : Bool := Nat.blt 1 d && Nat.beq (Nat.gcd d B) 1

/-- The part of `a` prime to `B` is `> 1`. -/
def big1 (a B : ℕ) : Bool := big2 (a / Nat.gcd a (B ^ 64)) B

/-- A test for "there is a prime `x > X` with `ord_x(q) = k`". Here `rs` are the primes dividing
`k`, and `S` is a multiple of all numbers `j k + 1 ≤ X`, `j ≥ 1`. -/
def big (k S : ℕ) (rs : List ℕ) (q : ℕ) : Bool := big1 (q ^ k - 1) (lowP k q rs * S)

theorem big_sound {k q S X : ℕ} {rs : List ℕ} (hk : 0 < k) (hq : 0 < q)
    (hrs : ∀ r, r.Prime → r ∣ k → r ∈ rs) (hS : ∀ j, 1 ≤ j → j * k + 1 ≤ X → j * k + 1 ∣ S)
    (h : big k S rs q = true) :
    ∃ x : ℕ, x.Prime ∧ orderOf ((q : ℕ) : ZMod x) = k ∧ X < x := by
  unfold big big1 big2 at h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  set B := lowP k q rs * S with hB
  set d := (q ^ k - 1) / Nat.gcd (q ^ k - 1) (B ^ 64) with hd
  obtain ⟨h1, h2⟩ := h
  have hda : d ∣ q ^ k - 1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hx : (Nat.minFac d).Prime := Nat.minFac_prime h1.ne'
  have hxd : Nat.minFac d ∣ d := Nat.minFac_dvd d
  have hord : orderOf ((q : ℕ) : ZMod (Nat.minFac d)) = k :=
    orderOf_eq_of_dvd hq hda (fun r hr hrk ↦ Nat.Coprime.coprime_dvd_right
      ((dvd_lowP (hrs r hr hrk)).trans (Dvd.intro _ rfl)) h2) hx hxd
  refine ⟨Nat.minFac d, hx, hord, ?_⟩
  by_contra hX
  obtain ⟨j, hj⟩ := index_dvd hx hk hord
  have h3 : Nat.minFac d = j * k + 1 := by
    have := hx.one_lt
    rw [mul_comm j k, ← hj]
    omega
  have h4 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · have := hx.one_lt
      omega
    · exact h
  have h5 : Nat.minFac d ∣ S := by
    rw [h3]
    exact hS j h4 (by omega)
  have h6 := Nat.dvd_gcd hxd (h5.trans (Dvd.intro_left (lowP k q rs) rfl))
  rw [h2] at h6
  exact hx.one_lt.ne' (Nat.dvd_one.1 h6)

/-! ## Loops for the kernel -/

/-- `g i` for all `i < n`. -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, g => g n && allB n g

theorem allB_sound {g : ℕ → Bool} : ∀ {n : ℕ}, allB n g = true → ∀ i < n, g i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    unfold allB at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact allB_sound h.2 i h1
    · obtain rfl : i = n := by omega
      exact h.1

end Kourovka.Proved.Reg
