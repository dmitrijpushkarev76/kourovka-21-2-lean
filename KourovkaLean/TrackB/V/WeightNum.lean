import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.MinusculeWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.MinusculeWeight
import Mathlib.Tactic

/-!
# Finite checks for the 27 weights of `E6` and the 56 weights of `E7`

The main computations of the Weyl step. No enumeration of a Weyl group.
-/

namespace Kourovka.Blueprint.TB5

open TauCeti.DynkinType

/-! ### `E6` -/

/-- Bit `j` of entry `i`: `W_i + W_j + W_k = 0` for some `k`. -/
def e6Mask : List ℕ := [
  132812800, 131408896, 121391360, 112411200, 105857184, 95463952, 88909960, 61871440, 79929988,
  55317800, 69913218, 46339172, 68512385, 36327778, 29406236, 34948449, 19437850, 18099481,
  10654294, 9512533, 4886702, 4531373, 3165011, 805291, 213735, 43679, 5503]

/-- `W_i + W_j + W_k = 0` for some `k`. -/
def e6Adj (i j : Fin 27) : Bool := ((e6Mask.getD i 0) >>> (j : ℕ)) % 2 == 1

theorem e6Adj_iff (i j : Fin 27) : e6Adj i j = true ↔
    ∃ k, ∀ c, e6MinusculeWeight i c + e6MinusculeWeight j c + e6MinusculeWeight k c = 0 := by
  revert i j; decide +kernel

theorem e6Adj_card (i : Fin 27) : (Finset.univ.filter fun j ↦ e6Adj i j = true).card = 10 := by
  revert i; decide +kernel

/-- `W_i` and the 10 weights joined to it span the rest: `2 W_j = 3 W_i + ∑ W_k` over the 5 weights
`W_k` joined to `W_i` and not to `W_j`. -/
theorem e6_span (i j : Fin 27) (h : j ≠ i) (h2 : ¬ e6Adj i j = true) (c : Fin 6) :
    2 * e6MinusculeWeight j c = 3 * e6MinusculeWeight i c +
      ∑ k, if e6Adj i k = true ∧ ¬ e6Adj j k = true then e6MinusculeWeight k c else 0 := by
  revert i j c; decide +kernel

/-! ### `E7` -/

theorem e7_bd (i : Fin 56) (c : Fin 7) : -1 ≤ e7MinusculeWeight i c ∧ e7MinusculeWeight i c ≤ 1 := by
  rcases e7MinusculeWeight_apply_eq_neg_one_or_eq_zero_or_eq_one i c with h | h | h <;> omega

/-- `Q W_j` with `Q` twice the inverse of the Cartan matrix. -/
def e7Dual : Fin 56 → Fin 7 → ℤ := ![
  ![2, 3, 4, 6, 5, 4, 3], ![2, 3, 4, 6, 5, 4, 1], ![2, 3, 4, 6, 5, 2, 1], ![2, 3, 4, 6, 3, 2, 1],
  ![2, 3, 4, 4, 3, 2, 1], ![2, 1, 4, 4, 3, 2, 1], ![2, 3, 2, 4, 3, 2, 1], ![2, 1, 2, 4, 3, 2, 1],
  ![0, 3, 2, 4, 3, 2, 1], ![0, 1, 2, 4, 3, 2, 1], ![2, 1, 2, 2, 3, 2, 1], ![0, 1, 2, 2, 3, 2, 1],
  ![2, 1, 2, 2, 1, 2, 1], ![0, 1, 0, 2, 3, 2, 1], ![0, 1, 2, 2, 1, 2, 1], ![2, 1, 2, 2, 1, 0, 1],
  ![0, 1, 0, 2, 1, 2, 1], ![0, 1, 2, 2, 1, 0, 1], ![2, 1, 2, 2, 1, 0, -1],
  ![0, 1, 0, 0, 1, 2, 1], ![0, 1, 0, 2, 1, 0, 1], ![0, 1, 2, 2, 1, 0, -1],
  ![0, -1, 0, 0, 1, 2, 1], ![0, 1, 0, 0, 1, 0, 1], ![0, 1, 0, 2, 1, 0, -1],
  ![0, -1, 0, 0, 1, 0, 1], ![0, 1, 0, 0, -1, 0, 1], ![0, 1, 0, 0, 1, 0, -1],
  ![0, -1, 0, 0, -1, 0, 1], ![0, -1, 0, 0, 1, 0, -1], ![0, 1, 0, 0, -1, 0, -1],
  ![0, -1, 0, -2, -1, 0, 1], ![0, -1, 0, 0, -1, 0, -1], ![0, 1, 0, 0, -1, -2, -1],
  ![0, -1, -2, -2, -1, 0, 1], ![0, -1, 0, -2, -1, 0, -1], ![0, -1, 0, 0, -1, -2, -1],
  ![-2, -1, -2, -2, -1, 0, 1], ![0, -1, -2, -2, -1, 0, -1], ![0, -1, 0, -2, -1, -2, -1],
  ![-2, -1, -2, -2, -1, 0, -1], ![0, -1, -2, -2, -1, -2, -1], ![0, -1, 0, -2, -3, -2, -1],
  ![-2, -1, -2, -2, -1, -2, -1], ![0, -1, -2, -2, -3, -2, -1], ![-2, -1, -2, -2, -3, -2, -1],
  ![0, -1, -2, -4, -3, -2, -1], ![-2, -1, -2, -4, -3, -2, -1], ![0, -3, -2, -4, -3, -2, -1],
  ![-2, -3, -2, -4, -3, -2, -1], ![-2, -1, -4, -4, -3, -2, -1], ![-2, -3, -4, -4, -3, -2, -1],
  ![-2, -3, -4, -6, -3, -2, -1], ![-2, -3, -4, -6, -5, -2, -1], ![-2, -3, -4, -6, -5, -4, -1],
  ![-2, -3, -4, -6, -5, -4, -3]]

theorem e7Dual_eq (j : Fin 56) (a : Fin 7) :
    e7Dual j a = ∑ c, e7TwiceInverse a c * e7MinusculeWeight j c := by
  revert j a; decide +kernel

/-- Twice the scalar product of two weights. -/
def e7B (i j : Fin 56) : ℤ := ∑ a, e7MinusculeWeight i a * e7Dual j a

/-- Bit `k` of entry `j` of these lists: `e7B k j = 3, 1, -1, -3`. -/
def e7M3 : List ℕ := [
  1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072,
  262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728,
  268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368,
  68719476736, 137438953472, 274877906944, 549755813888, 1099511627776, 2199023255552,
  4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328,
  281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496,
  9007199254740992, 18014398509481984, 36028797018963968]

@[inherit_doc e7M3] def e7M1 : List ℕ := [
  157149822974, 1414813024253, 11622914895867, 57257638745079, 216100418542959, 849483099725471,
  1216361810212255, 2553431933171311, 1311864704952927, 2860041060444591, 4858521410386167,
  5217907095791415, 9381367482533115, 7893824208179143, 9751748284193595, 18391078257693949,
  12439210268586955, 18767231495228221, 36405772357244158, 14849371824815443, 21456102227157965,
  36782629965941566, 16608594275958435, 23866714741189973, 39471726156129230, 25625994057658021,
  28415945216872793, 41882366635683158, 30175226999591593, 43641648217075366, 46431598872973658,
  32585865717537841, 48190874993382058, 55448991167840604, 35274946890020033, 50601457449983026,
  57208153493111468, 35651684241468161, 53290087664661698, 59617834013461556, 53665416268573442,
  62303646730462404, 64159371783229496, 62667430462368516, 66822094756090056, 67163888255451912,
  69127184233305168, 69363424616401168, 70464254356264096, 70278282274294304, 70082211031359808,
  69589693805699712, 67496736771812352, 63038771868291072, 54041780715421696, 36028639869140992]

@[inherit_doc e7M3] def e7N1 : List ℕ := [
  36028639869140992, 54041780715421696, 63038771868291072, 67496736771812352, 69589693805699712,
  70082211031359808, 70278282274294304, 69363424616401168, 70464254356264096, 69127184233305168,
  67163888255451912, 66822094756090056, 62667430462368516, 64159371783229496, 62303646730462404,
  53665416268573442, 59617834013461556, 53290087664661698, 35651684241468161, 57208153493111468,
  50601457449983026, 35274946890020033, 55448991167840604, 48190874993382058, 32585865717537841,
  46431598872973658, 43641648217075366, 30175226999591593, 41882366635683158, 28415945216872793,
  25625994057658021, 39471726156129230, 23866714741189973, 16608594275958435, 36782629965941566,
  21456102227157965, 14849371824815443, 36405772357244158, 18767231495228221, 12439210268586955,
  18391078257693949, 9751748284193595, 7893824208179143, 9381367482533115, 5217907095791415,
  4858521410386167, 2860041060444591, 2553431933171311, 1311864704952927, 1216361810212255,
  849483099725471, 216100418542959, 57257638745079, 11622914895867, 1414813024253, 157149822974]

@[inherit_doc e7M3] def e7N3 : List ℕ := [
  36028797018963968, 18014398509481984, 9007199254740992, 4503599627370496, 2251799813685248,
  1125899906842624, 562949953421312, 140737488355328, 281474976710656, 70368744177664,
  35184372088832, 17592186044416, 8796093022208, 4398046511104, 2199023255552, 1099511627776,
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592,
  4294967296, 2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432,
  16777216, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384,
  8192, 4096, 2048, 1024, 512, 128, 256, 64, 32, 16, 8, 4, 2, 1]

/-- The value of `e7B k j` read off from the masks. -/
def e7Val (k j : Fin 56) : ℤ :=
  if (e7M3.getD j 0).testBit k then 3 else if (e7M1.getD j 0).testBit k then 1 else
    if (e7N1.getD j 0).testBit k then -1 else -3

theorem e7B_val (k j : Fin 56) : e7B k j = e7Val k j := by revert k j; decide +kernel

theorem e7Val_excl (j : Fin 56) : e7M3.getD j 0 &&& e7M1.getD j 0 = 0 ∧
    (e7M3.getD j 0 ||| e7M1.getD j 0) &&& e7N1.getD j 0 = 0 ∧
    (e7M3.getD j 0 ||| e7M1.getD j 0 ||| e7N1.getD j 0) &&& e7N3.getD j 0 = 0 ∧
    e7M3.getD j 0 ||| e7M1.getD j 0 ||| e7N1.getD j 0 ||| e7N3.getD j 0 = 2 ^ 56 - 1 := by
  revert j; decide +kernel

/-- The set of all `k` with `e7B k i - e7B k j = 2`, as a mask. -/
def e7S (i j : Fin 56) : ℕ := (e7M3.getD i 0 &&& e7M1.getD j 0) |||
  (e7M1.getD i 0 &&& e7N1.getD j 0) ||| (e7N1.getD i 0 &&& e7N3.getD j 0)

theorem e7S_bit (i j k : Fin 56) : (e7S i j).testBit k = true ↔ e7B k i - e7B k j = 2 := by
  have key : ∀ j : Fin 56, _ := fun j ↦ e7Val_excl j
  obtain ⟨a1, a2, a3, a4⟩ := key i
  obtain ⟨b1, b2, b3, b4⟩ := key j
  have t : ∀ {x y : ℕ}, x = y → x.testBit k = y.testBit k := fun h ↦ by rw [h]
  have f : (2 ^ 56 - 1).testBit k = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true k.2
  have a1 := t a1
  have a2 := t a2
  have a3 := t a3
  have a4 := t a4
  have b1 := t b1
  have b2 := t b2
  have b3 := t b3
  have b4 := t b4
  rw [f] at a4 b4
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at a1 a2 a3 a4 b1 b2 b3 b4
  rw [e7B_val, e7B_val, e7Val, e7Val, e7S]
  simp only [Nat.testBit_and, Nat.testBit_or]
  revert a1 a2 a3 a4 b1 b2 b3 b4
  generalize (e7M3.getD i 0).testBit k = x1
  generalize (e7M1.getD i 0).testBit k = x2
  generalize (e7N1.getD i 0).testBit k = x3
  generalize (e7N3.getD i 0).testBit k = x4
  generalize (e7M3.getD j 0).testBit k = y1
  generalize (e7M1.getD j 0).testBit k = y2
  generalize (e7N1.getD j 0).testBit k = y3
  generalize (e7N3.getD j 0).testBit k = y4
  revert x1 x2 x3 x4 y1 y2 y3 y4
  decide

/-- The number of `k` with `e7B k i - e7B k j = 2` is 12, 16 or 27 for `i ≠ j`: not divisible by 7. -/
theorem e7S_card (i j : Fin 56) (h : i ≠ j) :
    (Finset.univ.filter fun k : Fin 56 ↦ (e7S i j).testBit k = true).card % 7 ≠ 0 := by
  revert i j; decide +kernel

theorem e7_card (i j : Fin 56) (h : i ≠ j) :
    (Finset.univ.filter fun k ↦ e7B k i - e7B k j = 2).card % 7 ≠ 0 := by
  rw [← Finset.filter_congr fun k _ ↦ e7S_bit i j k]
  exact e7S_card i j h

theorem e7B_three (i f : Fin 56) : e7Val i f ≤ 3 ∧ (e7Val i f = 3 → i = f) := by
  revert i f; decide +kernel

theorem e7_mid (i j f : Fin 56) (h : ∀ c, e7MinusculeWeight i c + e7MinusculeWeight j c =
    2 * e7MinusculeWeight f c) : i = f := by
  have h1 : e7B i f + e7B j f = 2 * e7B f f := by
    simp only [e7B, ← Finset.sum_add_distrib, Finset.mul_sum, ← add_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [h c, mul_assoc]
  have h2 : ∀ f, e7Val f f = 3 := by decide +kernel
  rw [e7B_val, e7B_val, e7B_val, h2] at h1
  exact (e7B_three i f).2 (by have := (e7B_three j f).1; have := (e7B_three i f).1; omega)

/-- `∑ W_i(a) W_i(b)` is 24 times the inverse of `Q`. -/
theorem e7_gram (a c : Fin 7) : ∑ e, (∑ i, e7MinusculeWeight i a * e7MinusculeWeight i e) *
    e7TwiceInverse e c = if a = c then 24 else 0 := by
  revert a c; decide +kernel

def e7Comb : List (Fin 56 × Fin 56 × Fin 56) := [
  (1, 15, 18), (0, 18, 15), (0, 18, 12), (0, 18, 10), (0, 18, 7), (0, 18, 6), (0, 18, 5),
  (0, 18, 4), (0, 21, 5), (0, 21, 4), (0, 18, 3), (0, 21, 3), (0, 18, 2), (0, 24, 3), (0, 21, 2),
  (0, 18, 1), (0, 24, 2), (0, 21, 1), (1, 15, 0), (0, 27, 2), (0, 24, 1), (1, 17, 0), (0, 29, 2),
  (0, 27, 1), (1, 20, 0), (0, 29, 1), (0, 30, 1), (1, 23, 0), (0, 32, 1), (1, 25, 0), (1, 26, 0),
  (0, 35, 1), (1, 28, 0), (2, 26, 0), (0, 38, 1), (1, 31, 0), (2, 28, 0), (0, 40, 1), (1, 34, 0),
  (2, 31, 0), (1, 37, 0), (2, 34, 0), (3, 31, 0), (2, 37, 0), (3, 34, 0), (3, 37, 0), (4, 34, 0),
  (4, 37, 0), (5, 34, 0), (5, 37, 0), (6, 37, 0), (7, 37, 0), (10, 37, 0), (12, 37, 0),
  (15, 37, 0), (18, 40, 1)]

/-- Every weight is `W_a + W_b - W_c` with weights different from `±W_i`. -/
theorem e7_comb (i : Fin 56) : ∃ t : Fin 56 × Fin 56 × Fin 56,
    (∀ c, e7MinusculeWeight t.1 c + e7MinusculeWeight t.2.1 c =
      e7MinusculeWeight i c + e7MinusculeWeight t.2.2 c) ∧
    ∀ j ∈ [t.1, t.2.1, t.2.2], j ≠ i ∧ ∃ c, e7MinusculeWeight j c ≠ - e7MinusculeWeight i c := by
  refine ⟨e7Comb.getD i (0, 0, 0), ?_⟩
  revert i; decide +kernel

end Kourovka.Blueprint.TB5
