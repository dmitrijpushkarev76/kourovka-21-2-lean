import KourovkaLean.Proved.StatementC1Bridge3
import KourovkaLean.Proved.StatementC1Range
import KourovkaLean.Proved.StatementC1Real

/-!
# Statement C1 (Vol. II, VII.6), without hypotheses

`Computation_C1` follows from
* `key_real` (`StatementC1Real.lean`): `(**)` implies the integer test `64000 f φ(m) < bigR`;
* `reduce` (`StatementC1Range.lean`): the integer test forces `tripleCheck`, by the kernel
  computations of `StatementC1Chunk*.lean` (`n ≤ 2700`) and the blocks of `StatementC1Block.lean`;
* `tripleCheck_sound`, `dvd_P_of_cert` (`StatementC1Bridge1.lean`): a certified divisor `x` of `P`;
* `lie_false` (`StatementC1Bridge3.lean`): `x ∤ |T| d b g` for every admissible `T`.
-/

namespace Kourovka.Proved.C1

open Kourovka.Allowed TauCeti

theorem NN_le {sp : Bool} {n f : ℕ} (hn : n ≤ 20000) (hf : f ≤ 400) :
    NN sp n f ≤ 160000000000 := by
  unfold NN
  split_ifs
  · calc n ^ 2 * f ≤ 20000 ^ 2 * 400 := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hf
      _ = 160000000000 := by norm_num
  · calc n * (n - 1) * f ≤ 20000 * 20000 * 400 :=
          Nat.mul_le_mul (Nat.mul_le_mul hn (by omega)) hf
      _ = 160000000000 := by norm_num

theorem NN_pos {sp : Bool} {n f : ℕ} (hn : 3 ≤ n) (hf : 1 ≤ f) : 1 ≤ NN sp n f := by
  unfold NN
  split_ifs
  · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem beq_and_false {n f a b : ℕ} (h : ¬ (n = a ∧ f = b)) : (n == a && f == b) = false := by
  by_cases hn : n = a
  · have hf : f ≠ b := fun hf => h ⟨hn, hf⟩
    simp [hn, hf]
  · simp [hn]

theorem condB_sp {n f : ℕ} (h26 : 26 ≤ 2 * n * f) (h3 : 3 ≤ n) (hne : ¬ (n = 3 ∧ f = 1)) :
    condB true n f = true := by
  have e1 : decide (26 ≤ mm true n * f) = true := decide_eq_true h26
  have e2 : decide (3 ≤ n) = true := decide_eq_true h3
  simp only [condB, e1, e2, beq_and_false hne, ↓reduceIte, Bool.not_false, Bool.and_self]

theorem condB_op {n f : ℕ} (h26 : 26 ≤ (2 * n - 2) * f) (h4 : 4 ≤ n) (he : n % 2 = 0)
    (hne : ¬ (n = 4 ∧ f = 1)) : condB false n f = true := by
  have e1 : decide (26 ≤ mm false n * f) = true := decide_eq_true h26
  have e2 : decide (4 ≤ n) = true := decide_eq_true h4
  have e3 : (n % 2 == 0) = true := by simp [he]
  simp only [condB, e1, e2, e3, beq_and_false hne, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.and_self]

end Kourovka.Proved.C1

open Kourovka.Allowed TauCeti Kourovka.Proved.C1 in
/-- **Statement C1 (Vol. II, VII.6)**, the outcome of Script 1 / Script 2, proved. -/
theorem Kourovka.Proved.computation_C1 : Computation_C1 := by
  intro E n f hE hn2 hf1 hf2 h26 hineq d hd hchar hA1 hQ hdvd hv2 hP
  have hn3 : 3 ≤ n := by
    cases E
    · exact hE.1
    · have := hE.1; omega
  have hnc : nCond (toB E) n = true := by
    cases E
    · simp [nCond, toB, hn3]
    · obtain ⟨h4, he, -⟩ := hE
      have : n % 2 = 0 := Nat.even_iff.1 he
      simp [nCond, toB, h4, this]
  have hc : condB (toB E) n f = true := by
    cases E
    · obtain ⟨h3, hne⟩ := hE
      exact condB_sp h26 h3 fun ⟨a, b⟩ => hne (by rw [a, b])
    · obtain ⟨h4, he, hne⟩ := hE
      exact condB_op h26 h4 (Nat.even_iff.1 he) fun ⟨a, b⟩ => hne (by rw [a, b])
  have hN1 : 1 ≤ NN (toB E) n f := NN_pos hn3 hf1
  have hNle := NN_le (sp := toB E) hn2 hf2
  have hrel : 64000 * f * Nat.totient (mm (toB E) n) < bigR (toB E) n f := by
    have hM : 2 * E.N n f + 1 < 2 ^ 39 := by
      rw [N_eq]
      calc 2 * NN (toB E) n f + 1 ≤ 2 * 160000000000 + 1 := by omega
        _ < 2 ^ 39 := by norm_num
    have := key_real (f := f) (φ := Nat.totient (E.m n)) (n := n) (N := E.N n f) (by omega)
      (by rw [N_eq]; exact hN1) hM hineq
    rw [m_eq, N_eq] at this
    exact this
  have hcheck := reduce hn3 hn2 hnc hf1 hf2 hc hrel
  obtain ⟨x, B, hcert, hMB, hx, hcl, hexc, hree⟩ := tripleCheck_sound hcheck
  have hxP : x ∣ E.P n f := dvd_P_of_cert (by omega) hf1 hcert
  have hm1 : 1 ≤ mm (toB E) n := mm_pos (by omega)
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 := (certCheck_sound hm1 hcert).1
    rw [h0] at h1
    have h2 := Nat.eq_zero_of_zero_dvd h1
    have h3 : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf1
    have h4 : 2 ^ f ≤ (2 ^ f) ^ mm (toB E) n := Nat.le_self_pow (by omega) _
    omega
  exact lie_false hx0 hMB hx hcl hexc hree d hd hchar (by rw [← N_eq]; exact hQ)
    (by rw [← order_eq]; exact hdvd) (hxP.trans hP)
