import KourovkaLean.Proved.StatementC1ChunkA
import KourovkaLean.Proved.StatementC1ChunkB
import KourovkaLean.Proved.StatementC1ChunkC
import KourovkaLean.Proved.StatementC1ChunkD
import KourovkaLean.Proved.StatementC1ChunkE
import KourovkaLean.Proved.StatementC1Block

/-!
# Statement C1: all `n ≤ 20000`

The kernel computations of `StatementC1Chunk*.lean` (`n ≤ 2700`) and the blocks
(`2701 ≤ n ≤ 20000`) together: every triple satisfying the integer form of `(**)` passes
`tripleCheck`.
-/

namespace Kourovka.Proved.C1

theorem small_n {sp : Bool} {n : ℕ} (hn : 3 ≤ n) (hn2 : n ≤ 2700) (hnc : nCond sp n = true) :
    nCheck sp n = true := by
  cases sp
  · have h4 : 4 ≤ n := by
      simp only [nCond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hnc
      exact hnc.1
    rcases (show n ≤ 60 ∨ (61 ≤ n ∧ n ≤ 400) ∨ (401 ≤ n ∧ n ≤ 1400) ∨ 1401 ≤ n by omega)
      with h | ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact rangeCheck_sound 57 chunk_op1 n h4 (by omega)
    · exact rangeCheck_sound 340 chunk_op2 n a (by omega)
    · exact rangeCheck_sound 1000 chunk_op3 n a (by omega)
    · exact rangeCheck_sound 1300 chunk_op4 n h (by omega)
  · rcases (show n ≤ 42 ∨ (43 ≤ n ∧ n ≤ 120) ∨ (121 ≤ n ∧ n ≤ 400) ∨ (401 ≤ n ∧ n ≤ 1000) ∨
        (1001 ≤ n ∧ n ≤ 1800) ∨ 1801 ≤ n by omega)
      with h | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact rangeCheck_sound 40 chunk_sp1 n hn (by omega)
    · exact rangeCheck_sound 78 chunk_sp2 n a (by omega)
    · exact rangeCheck_sound 280 chunk_sp3 n a (by omega)
    · exact rangeCheck_sound 600 chunk_sp4 n a (by omega)
    · exact rangeCheck_sound 800 chunk_sp5 n a (by omega)
    · exact rangeCheck_sound 900 chunk_sp6 n h (by omega)

/-- The finite reduction: the integer form of `(**)` forces `tripleCheck`. -/
theorem reduce {sp : Bool} {n f : ℕ} (hn : 3 ≤ n) (hn2 : n ≤ 20000) (hnc : nCond sp n = true)
    (hf : 1 ≤ f) (hf2 : f ≤ 400) (hc : condB sp n f = true)
    (hrel : 64000 * f * Nat.totient (mm sp n) < bigR sp n f) : tripleCheck sp n f = true := by
  rcases Nat.lt_or_ge n 2701 with h | h
  · exact nCheck_sound (small_n hn (by omega) hnc) hn hn2 hnc hf hf2 hc hrel
  · have := large_n (sp := sp) h hn2 hf hf2
    omega

end Kourovka.Proved.C1
