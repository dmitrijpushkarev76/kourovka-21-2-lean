import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# The survivors of the region computation, arithmetic part

Pure number theory behind `Computation_survivors` (the program `surv2.py`). The three numbers
`surviveOrder F n` all divide `bigN = |PSp₁₂(3)|`. A prime power `r ^ k` with `r ≠ 3` dividing
`bigN` has small `r` and `k`, so for every family of groups of Lie type in characteristic `r ≠ 3`
only finitely many parameters remain. These are checked by `decide +kernel`.
-/

namespace Kourovka.Proved.Survivors

open Finset

/-- `|PSp₁₂(3)|`. -/
def bigN : ℕ := 7197966128645938515382156481789952000

theorem bigN_eq :
    bigN = 2 ^ 21 * 3 ^ 36 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 41 ^ 1 * 61 ^ 1 * 73 ^ 1 := by
  unfold bigN
  norm_num

/-- The primes `r ≠ 3` dividing `bigN`, with their exponents. -/
def rBound : List (ℕ × ℕ) :=
  [(2, 21), (5, 3), (7, 2), (11, 2), (13, 2), (41, 1), (61, 1), (73, 1)]

theorem rBound_not_dvd : ∀ re ∈ rBound, ¬ re.1 ^ (re.2 + 1) ∣ bigN := by decide +kernel

theorem rBound_le : ∀ re ∈ rBound, re.2 ≤ 21 := by decide +kernel

theorem exists_rBound {r k : ℕ} (hr : r.Prime) (h3 : r ≠ 3) (hk : k ≠ 0) (h : r ^ k ∣ bigN) :
    ∃ re ∈ rBound, re.1 = r ∧ k ≤ re.2 := by
  have h1 : r ∣ bigN := (dvd_pow_self r hk).trans h
  have key : ∀ q e : ℕ, q.Prime → r ∣ q ^ e → q = r := fun q e hq h ↦
    ((Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h)).symm
  have h2 : ∃ re ∈ rBound, re.1 = r := by
    rw [bigN_eq] at h1
    simp only [hr.dvd_mul] at h1
    rcases h1 with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact ⟨(2, 21), by decide, key 2 _ (by norm_num) h⟩
    · exact absurd (key 3 _ (by norm_num) h).symm h3
    · exact ⟨(5, 3), by decide, key 5 _ (by norm_num) h⟩
    · exact ⟨(7, 2), by decide, key 7 _ (by norm_num) h⟩
    · exact ⟨(11, 2), by decide, key 11 _ (by norm_num) h⟩
    · exact ⟨(13, 2), by decide, key 13 _ (by norm_num) h⟩
    · exact ⟨(41, 1), by decide, key 41 _ (by norm_num) h⟩
    · exact ⟨(61, 1), by decide, key 61 _ (by norm_num) h⟩
    · exact ⟨(73, 1), by decide, key 73 _ (by norm_num) h⟩
  obtain ⟨re, hre, rfl⟩ := h2
  refine ⟨re, hre, rfl, ?_⟩
  by_contra hlt
  exact rBound_not_dvd re hre ((pow_dvd_pow _ (by omega)).trans h)

/-- If `(p ^ f) ^ N` divides a divisor of `bigN`, then `p` is on the list and `f * N` is bounded. -/
theorem bounds {p f N o : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hN : 1 ≤ N)
    (h : (p ^ f) ^ N ∣ o) (ho : o ∣ bigN) :
    ∃ re ∈ rBound, re.1 = p ∧ f * N ≤ re.2 ∧ f * N ≤ 21 ∧ N ≤ 21 ∧ f ≤ 21 := by
  rw [← pow_mul] at h
  obtain ⟨re, hre, h1, h2⟩ := exists_rBound hp h3 (Nat.mul_ne_zero (by omega) (by omega))
    (h.trans ho)
  have h4 := rBound_le re hre
  have h5 : N ≤ f * N := Nat.le_mul_of_pos_left N hf
  have h6 : f ≤ f * N := Nat.le_mul_of_pos_right f hN
  exact ⟨re, hre, h1, h2, by omega, by omega, by omega⟩

/-- The two conditions "divisible by `u` and `s`" of the three survivors: by `11 · 61` or by `73`. -/
def Hit (o : ℕ) : Prop := 671 ∣ o ∨ 73 ∣ o

instance (o : ℕ) : Decidable (Hit o) := inferInstanceAs (Decidable (671 ∣ o ∨ 73 ∣ o))

theorem dvd_mul_div {a b c : ℕ} (h : c ∣ b) : a ∣ a * b / c := by
  rw [Nat.mul_div_assoc a h]
  exact dvd_mul_right _ _

theorem sub_one_dvd_sq (q : ℕ) : q - 1 ∣ q ^ 2 - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow q 1 2

theorem add_one_dvd_sq (q : ℕ) : q + 1 ∣ q ^ 2 - 1 := by
  have h := Nat.sq_sub_sq q 1
  rw [one_pow] at h
  rw [h]
  exact dvd_mul_right _ _

/-! ## Type A -/

/-- `|PSL_{n+1}(q)|`. -/
def ordA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), (q ^ i - 1)) / Nat.gcd (n + 1) (q - 1)

theorem pow_dvd_ordA {n : ℕ} (q : ℕ) (hn : 1 ≤ n) : q ^ (n * (n + 1) / 2) ∣ ordA n q :=
  dvd_mul_div <| (Nat.gcd_dvd_right _ _).trans <| (sub_one_dvd_sq q).trans <|
    dvd_prod_of_mem (fun i ↦ q ^ i - 1) (mem_Icc.2 ⟨le_rfl, by omega⟩)

theorem checkA : ∀ re ∈ rBound, ∀ n ∈ Icc 1 6, ∀ f ∈ Icc 1 21, f * (n * (n + 1) / 2) ≤ re.2 →
    ordA n (re.1 ^ f) ∣ bigN → Hit (ordA n (re.1 ^ f)) →
      (n = 1 ∧ re.1 = 11 ∧ f = 2) ∨ (n = 2 ∧ re.1 = 2 ∧ f = 3) := by
  decide +kernel

theorem tri_le {n : ℕ} (h : n * (n + 1) / 2 ≤ 21) : n ≤ 6 := by
  by_contra hn
  have h1 : 7 * 8 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem tri_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n * (n + 1) / 2 := by
  have h1 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem famA {n p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hn : 1 ≤ n)
    (ho : ordA n (p ^ f) ∣ bigN) (hs : Hit (ordA n (p ^ f))) :
    (n = 1 ∧ p = 11 ∧ f = 2) ∨ (n = 2 ∧ p = 2 ∧ f = 3) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ := bounds hp h3 hf (tri_pos hn) (pow_dvd_ordA _ hn) ho
  exact checkA re hre n (mem_Icc.2 ⟨hn, tri_le h4⟩) f (mem_Icc.2 ⟨hf, h5⟩) h1 ho hs

/-! ## Type ²A -/

/-- The factor `Q^i - (-1)^i`, a copy of `Allowed.twistedFactor`. -/
def twF (Q i : ℕ) : ℕ := if Even i then Q ^ i - 1 else Q ^ i + 1

/-- `|PSU_{n+1}(q)|`. -/
def ordTA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twF q i) / Nat.gcd (n + 1) (q + 1)

theorem pow_dvd_ordTA {n : ℕ} (q : ℕ) (hn : 1 ≤ n) : q ^ (n * (n + 1) / 2) ∣ ordTA n q :=
  dvd_mul_div <| (Nat.gcd_dvd_right _ _).trans <| (add_one_dvd_sq q).trans <|
    dvd_prod_of_mem (fun i ↦ twF q i) (mem_Icc.2 ⟨le_rfl, by omega⟩)

theorem checkTA : ∀ re ∈ rBound, ∀ n ∈ Icc 2 6, ∀ f ∈ Icc 1 21, f * (n * (n + 1) / 2) ≤ re.2 →
    ordTA n (re.1 ^ f) ∣ bigN → ¬ Hit (ordTA n (re.1 ^ f)) := by
  decide +kernel

theorem famTA {n p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hn : 2 ≤ n)
    (ho : ordTA n (p ^ f) ∣ bigN) : ¬ Hit (ordTA n (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (tri_pos (by omega)) (pow_dvd_ordTA _ (by omega)) ho
  exact checkTA re hre n (mem_Icc.2 ⟨hn, tri_le h4⟩) f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

/-! ## Types B and C -/

/-- `|Ω_{2n+1}(q)| = |PSp_{2n}(q)|`. -/
def ordB (n q : ℕ) : ℕ :=
  q ^ n ^ 2 * (∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1)) / Nat.gcd 2 (q - 1)

theorem pow_dvd_ordB {n : ℕ} (q : ℕ) (hn : 1 ≤ n) : q ^ n ^ 2 ∣ ordB n q :=
  dvd_mul_div <| (Nat.gcd_dvd_right _ _).trans <| (sub_one_dvd_sq q).trans <|
    dvd_prod_of_mem (fun i ↦ q ^ (2 * i) - 1) (mem_Icc.2 ⟨le_rfl, hn⟩)

theorem checkB : ∀ re ∈ rBound, ∀ n ∈ Icc 2 4, ∀ f ∈ Icc 1 21, f * n ^ 2 ≤ re.2 →
    ordB n (re.1 ^ f) ∣ bigN → ¬ Hit (ordB n (re.1 ^ f)) := by
  decide +kernel

theorem famB {n p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hn : 2 ≤ n)
    (ho : ordB n (p ^ f) ∣ bigN) : ¬ Hit (ordB n (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (Nat.one_le_pow _ _ (by omega)) (pow_dvd_ordB _ (by omega)) ho
  have hn4 : n ≤ 4 := by
    by_contra h
    have : 5 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact checkB re hre n (mem_Icc.2 ⟨hn, hn4⟩) f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

/-! ## Types D and ²D -/

/-- `|PΩ⁺_{2n}(q)|`. -/
def ordD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n - 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n - 1)

/-- `|PΩ⁻_{2n}(q)|`. -/
def ordTD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n + 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n + 1)

theorem pow_dvd_ordD (n q : ℕ) : q ^ (n * (n - 1)) ∣ ordD n q := by
  unfold ordD
  rw [mul_assoc]
  exact dvd_mul_div ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))

theorem pow_dvd_ordTD (n q : ℕ) : q ^ (n * (n - 1)) ∣ ordTD n q := by
  unfold ordTD
  rw [mul_assoc]
  exact dvd_mul_div ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))

theorem checkD : ∀ re ∈ rBound, ∀ n ∈ Icc 4 5, ∀ f ∈ Icc 1 21, f * (n * (n - 1)) ≤ re.2 →
    ordD n (re.1 ^ f) ∣ bigN → ¬ Hit (ordD n (re.1 ^ f)) := by
  decide +kernel

theorem checkTD : ∀ re ∈ rBound, ∀ n ∈ Icc 4 5, ∀ f ∈ Icc 1 21, f * (n * (n - 1)) ≤ re.2 →
    ordTD n (re.1 ^ f) ∣ bigN → ¬ Hit (ordTD n (re.1 ^ f)) := by
  decide +kernel

theorem dposRoots_pos {n : ℕ} (hn : 4 ≤ n) : 1 ≤ n * (n - 1) :=
  Nat.mul_pos (by omega) (by omega)

theorem dposRoots_le {n : ℕ} (h : n * (n - 1) ≤ 21) : n ≤ 5 := by
  by_contra hn
  have h1 : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem famD {n p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hn : 4 ≤ n)
    (ho : ordD n (p ^ f) ∣ bigN) : ¬ Hit (ordD n (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (dposRoots_pos hn) (pow_dvd_ordD _ _) ho
  exact checkD re hre n (mem_Icc.2 ⟨hn, dposRoots_le h4⟩) f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

theorem famTD {n p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hn : 4 ≤ n)
    (ho : ordTD n (p ^ f) ∣ bigN) : ¬ Hit (ordTD n (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (dposRoots_pos hn) (pow_dvd_ordTD _ _) ho
  exact checkTD re hre n (mem_Icc.2 ⟨hn, dposRoots_le h4⟩) f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

/-! ## The exceptional types -/

/-- A group with more than 21 positive roots does not occur. -/
theorem famBig {N p f P c : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f) (hN : 21 < N)
    (hc : c ∣ P) (ho : (p ^ f) ^ N * P / c ∣ bigN) : False := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ := bounds hp h3 hf (by omega) (dvd_mul_div hc) ho
  omega

/-- `|G₂(q)|`. -/
def ordG2 (q : ℕ) : ℕ := q ^ 6 * ((q ^ 2 - 1) * (q ^ 6 - 1)) / 1

theorem checkG2 : ∀ re ∈ rBound, ∀ f ∈ Icc 1 21, f * 6 ≤ re.2 →
    ordG2 (re.1 ^ f) ∣ bigN → ¬ Hit (ordG2 (re.1 ^ f)) := by
  decide +kernel

theorem famG2 {p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f)
    (ho : ordG2 (p ^ f) ∣ bigN) : ¬ Hit (ordG2 (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (by norm_num) (dvd_mul_div (one_dvd _)) ho
  exact checkG2 re hre f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

/-- `|³D₄(q)|`. -/
def ordD4 (q : ℕ) : ℕ := q ^ 12 * ((q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) / 1

theorem checkD4 : ∀ re ∈ rBound, ∀ f ∈ Icc 1 21, f * 12 ≤ re.2 →
    ordD4 (re.1 ^ f) ∣ bigN → ¬ Hit (ordD4 (re.1 ^ f)) := by
  decide +kernel

theorem famD4 {p f : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hf : 1 ≤ f)
    (ho : ordD4 (p ^ f) ∣ bigN) : ¬ Hit (ordD4 (p ^ f)) := by
  obtain ⟨re, hre, rfl, h1, h2, h4, h5⟩ :=
    bounds hp h3 hf (by norm_num) (dvd_mul_div (one_dvd _)) ho
  exact checkD4 re hre f (mem_Icc.2 ⟨hf, h5⟩) h1 ho

/-- `|Sz(q)|`. -/
def ordSz (q : ℕ) : ℕ := q ^ 2 * ((q ^ 2 + 1) * (q - 1)) / 1

theorem checkSz : ∀ f ∈ Icc 1 21, ordSz (2 ^ f) ∣ bigN → ¬ Hit (ordSz (2 ^ f)) := by
  decide +kernel

theorem famSz {f : ℕ} (hf : 1 ≤ f) (ho : ordSz (2 ^ f) ∣ bigN) : ¬ Hit (ordSz (2 ^ f)) := by
  obtain ⟨re, hre, -, h1, h2, h4, h5⟩ :=
    bounds Nat.prime_two (by norm_num) hf (by norm_num) (dvd_mul_div (one_dvd _)) ho
  exact checkSz f (mem_Icc.2 ⟨hf, h5⟩) ho

/-! ## Alternating groups -/

theorem famAlt {n : ℕ} (hn : 5 ≤ n) (ho : n.factorial / 2 ∣ bigN) : ¬ Hit (n.factorial / 2) := by
  intro hs
  have h2 : n.factorial / 2 ∣ n.factorial :=
    Nat.div_dvd_of_dvd (Nat.dvd_factorial (by norm_num) (by omega))
  have h61 : 61 ≤ n := by
    rcases hs with h | h
    · exact (Nat.Prime.dvd_factorial (by norm_num)).1
        (((show 61 ∣ 671 by norm_num).trans h).trans h2)
    · exact le_trans (by norm_num) ((Nat.Prime.dvd_factorial (by norm_num)).1 (h.trans h2))
  have h34 : 2 * 17 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
  have h17 : 17 ∣ bigN := (Nat.dvd_div_of_mul_dvd h34).trans ho
  exact absurd h17 (by decide +kernel)

end Kourovka.Proved.Survivors
