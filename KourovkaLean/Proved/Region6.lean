import KourovkaLean.Proved.Region5

/-!
# The region computation, part 6: the finite checks

The tables list, for each `(F, n)`, blocks of `f` (given by the last `f` of the block) with a bound
`P` for `p`. The kernel verifies these bounds and tests all odd `p < P`. For `n = 4` (BC) the cases
`f ≤ 2` are treated in part 7, for `n = 6` (D+) the case `f = 1` is treated below in pieces.
-/

namespace Kourovka.Proved.Reg

open Allowed Item4

/-- (BC), `n = 4`, `f ≥ 3`. -/
def tabBC4 : List (ℕ × ℕ) :=
  [(3, 1756), (4, 510), (5, 222), (6, 121), (7, 76), (8, 53), (9, 39), (10, 31), (11, 25),
   (12, 21), (13, 18), (14, 15), (15, 14), (16, 12), (17, 11), (18, 10), (19, 9), (20, 9),
   (21, 8), (22, 8), (23, 7), (24, 7), (25, 7), (26, 6), (27, 6), (28, 6), (29, 6), (30, 5),
   (31, 5), (32, 5), (33, 5), (34, 5), (35, 5), (36, 4), (37, 4), (38, 4), (39, 4), (40, 4),
   (41, 4), (42, 4), (43, 4), (44, 4), (45, 4), (46, 4), (47, 4), (48, 4), (49, 3), (52, 3),
   (63, 3), (106, 3), (400, 3)]

/-- (BC), `n = 5, 6, …, 24`. -/
def tabBC : List (List (ℕ × ℕ)) := [
  [(1, 522), (2, 57), (3, 23), (4, 13), (5, 9), (6, 7), (7, 6), (8, 5), (9, 5), (10, 4), (11, 4),
   (12, 4), (13, 4), (15, 3), (22, 3), (117, 3), (400, 3)],
  [(1, 1260), (2, 96), (3, 33), (4, 18), (5, 12), (6, 9), (7, 7), (8, 6), (9, 6), (10, 5),
   (11, 5), (12, 4), (13, 4), (14, 4), (15, 4), (17, 3), (29, 3), (215, 3), (400, 3)],
  [(1, 105), (2, 19), (3, 9), (4, 6), (5, 5), (6, 4), (7, 4), (8, 3), (12, 3), (61, 3), (400, 3)],
  [(1, 111), (2, 19), (3, 9), (4, 6), (5, 5), (6, 4), (7, 4), (8, 3), (12, 3), (61, 3), (400, 3)],
  [(1, 36), (2, 9), (3, 6), (4, 4), (5, 4), (9, 3), (107, 3), (400, 3)],
  [(1, 44), (2, 10), (3, 6), (4, 4), (5, 4), (7, 3), (20, 3), (400, 3)],
  [(1, 17), (2, 6), (3, 4), (5, 3), (30, 3), (400, 3)],
  [(1, 16), (2, 6), (3, 4), (5, 3), (30, 3), (400, 3)],
  [(1, 9), (2, 4), (4, 3), (54, 3), (400, 3)],
  [(1, 10), (2, 4), (4, 3), (54, 3), (400, 3)],
  [(1, 8), (2, 4), (9, 3), (400, 3)],
  [(1, 8), (2, 4), (9, 3), (400, 3)],
  [(1, 6), (3, 3), (202, 3), (400, 3)],
  [(1, 6), (3, 3), (103, 3), (400, 3)],
  [(1, 5), (8, 3), (400, 3)],
  [(1, 4), (8, 3), (400, 3)],
  [(1, 4), (14, 3), (400, 3)],
  [(1, 4), (14, 3), (400, 3)],
  [(1, 4), (26, 3), (400, 3)],
  [(1, 4), (26, 3), (400, 3)]]

/-- (D+), `n = 6`, `f ≥ 2`. -/
def tabD6 : List (ℕ × ℕ) :=
  [(2, 774), (3, 163), (4, 67), (5, 37), (6, 24), (7, 18), (8, 14), (9, 11), (10, 10), (11, 8),
   (12, 7), (13, 7), (14, 6), (15, 6), (16, 5), (17, 5), (18, 5), (19, 4), (20, 4), (21, 4),
   (22, 4), (23, 4), (24, 4), (25, 4), (26, 3), (29, 3), (41, 3), (221, 3), (400, 3)]

/-- (D+), `n = 8, 10, …, 24`. -/
def tabD : List (List (ℕ × ℕ)) := [
  [(1, 441), (2, 45), (3, 18), (4, 11), (5, 8), (6, 6), (7, 5), (8, 5), (9, 4), (10, 4), (11, 4),
   (15, 3), (40, 3), (400, 3)],
  [(1, 114), (2, 19), (3, 9), (4, 6), (5, 5), (6, 4), (7, 4), (9, 3), (22, 3), (400, 3)],
  [(1, 23), (2, 7), (3, 4), (4, 4), (8, 3), (204, 3), (400, 3)],
  [(1, 14), (2, 5), (3, 4), (7, 3), (400, 3)],
  [(1, 10), (2, 4), (4, 3), (54, 3), (400, 3)],
  [(1, 7), (2, 3), (15, 3), (400, 3)],
  [(1, 5), (5, 3), (400, 3)],
  [(1, 5), (8, 3), (400, 3)],
  [(1, 4), (26, 3), (400, 3)]]

/-- `chain` for all tables of a list, for `n, n + s, n + 2 s, …`. -/
def allT (F : Family) (s : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | n, t :: r => chain F n 1 t && allT F s (n + s) r

theorem allT_sound {F : Family} {s : ℕ} : ∀ {l : List (List (ℕ × ℕ))} {n : ℕ},
    allT F s n l = true → ∀ i < l.length, ∃ t, chain F (n + s * i) 1 t = true
  | [], _, _, i, hi => by simp at hi
  | t :: r, n, h, i, hi => by
    unfold allT at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨t, h.1⟩
    | succ i =>
      obtain ⟨t', ht'⟩ := allT_sound h.2 i (by simpa using hi)
      exact ⟨t', by rwa [show n + s * (i + 1) = n + s + s * i by ring]⟩

theorem chkBC4 : chain .BC 4 3 tabBC4 = true := by decide +kernel

theorem chkBC : allT .BC 1 5 tabBC = true := by decide +kernel

theorem chkD6 : chain .Dplus 6 2 tabD6 = true := by decide +kernel

theorem chkD : allT .Dplus 2 8 tabD = true := by decide +kernel

/-- (BC), `25 ≤ n ≤ 47`. -/
theorem chkBC3 : allB 23 (fun i ↦ chain3 .BC (i + 25) 1 [1, 15, 400]) = true := by decide +kernel

/-- (BC), `48 ≤ n ≤ 219`. -/
theorem chkBC3' : allB 172 (fun i ↦ chain3 .BC (i + 48) 1 [400]) = true := by decide +kernel

/-- (D+), `n = 26, 28, …, 46`. -/
theorem chkD3 : allB 11 (fun i ↦ chain3 .Dplus (2 * i + 26) 1 [1, 15, 400]) = true := by
  decide +kernel

/-- (D+), `n = 48, 50, …, 218`. -/
theorem chkD3' : allB 86 (fun i ↦ chain3 .Dplus (2 * i + 48) 1 [400]) = true := by decide +kernel

/-! ## (D+), `n = 6`, `f = 1` -/

theorem badD61 : bad .Dplus 6 1 1 30541 = true := by decide +kernel

/-- `test .Dplus 6 1` with the constants evaluated. -/
def testD61 (p : ℕ) : Bool :=
  t1 10 (smallP 10 6) [2, 5] 5 (smallP 5 12) [5] (p ^ 1) || exc .Dplus 6 1 p

theorem chkD61a :
    allB 10 (fun c ↦ allB 800 fun i ↦ testD61 (2 * (800 * c + i) + 3)) = true := by
  decide +kernel

theorem chkD61b :
    allB 10 (fun c ↦ allB 800 fun i ↦ testD61 (2 * (800 * (c + 10) + i) + 3)) = true := by
  decide +kernel

theorem D61_sound {p : ℕ} (hR : Region .Dplus p 1 6) (hF : FilterF1 .Dplus p 1 6) :
    exc .Dplus 6 1 p = true := by
  have hp := hR.1.prime
  have hP := bad_sound badD61 hR (by norm_num) le_rfl le_rfl (by norm_num)
  obtain ⟨i, hi, rfl⟩ := odd_eq hp hR.1.odd hP
  have h1 : testD61 (2 * i + 3) = true := by
    have h2 : 800 * (i / 800) + i % 800 = i := Nat.div_add_mod i 800
    have h3 : i % 800 < 800 := Nat.mod_lt _ (by norm_num)
    rcases Nat.lt_or_ge (i / 800) 10 with h | h
    · have h4 := allB_sound (allB_sound chkD61a _ h) _ h3
      rwa [h2] at h4
    · have h4 := allB_sound (allB_sound chkD61b (i / 800 - 10) (by omega)) _ h3
      rwa [Nat.sub_add_cancel h, h2] at h4
  unfold testD61 at h1
  rw [Bool.or_eq_true] at h1
  exact h1.resolve_left fun h2 ↦ t1_sound hp (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h2 hF

end Kourovka.Proved.Reg
