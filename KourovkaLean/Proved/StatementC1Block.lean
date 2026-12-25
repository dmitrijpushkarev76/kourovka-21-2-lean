import KourovkaLean.Proved.StatementC1Sound3

/-!
# Statement C1: `2701 ≤ n ≤ 20000`

For a block `n₀ ≤ n ≤ n₁` it suffices that `64000 ⌊m(n₀)/7⌋ ≥ bigR(n₁, 1)` and
`128000 ⌊m(n₀)/7⌋ ≥ bigR(n₁, 400)`, since `φ(m) ≥ m/7`, and `bigR` and `m` are monotone in `n`.
Four blocks per family cover `2701 ≤ n ≤ 20000`; there the integer form of `(**)` never holds.
-/

namespace Kourovka.Proved.C1

def blockCheck (sp : Bool) (n0 n1 : ℕ) : Bool :=
  decide (bigR sp n1 1 ≤ 64000 * (mm sp n0 / 7)) &&
    decide (bigR sp n1 400 ≤ 64000 * 2 * (mm sp n0 / 7))

theorem bigRAux_mono_c (a : ℕ) {c c' : ℕ} (h : c ≤ c') : bigRAux a c ≤ bigRAux a c' := by
  unfold bigRAux
  omega

theorem NN_mono_n (sp : Bool) {n n' : ℕ} (f : ℕ) (h : n ≤ n') : NN sp n f ≤ NN sp n' f := by
  unfold NN
  split_ifs
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h (by omega))

theorem bigR_mono_n (sp : Bool) {n n' : ℕ} (f : ℕ) (h : n ≤ n') : bigR sp n f ≤ bigR sp n' f := by
  unfold bigR
  have h1 := NN_mono_n sp f h
  have h2 := log2_mono (Nat.pow_le_pow_left
    (show 2 * NN sp n f + 1 ≤ 2 * NN sp n' f + 1 by omega) 8)
  have h3 := log2_mono (Nat.pow_le_pow_left h 8)
  calc bigRAux _ _ ≤ bigRAux (Nat.log2 ((2 * NN sp n' f + 1) ^ 8) + 1) (Nat.log2 (n ^ 8) + 1) :=
        bigRAux_mono _ (by omega)
    _ ≤ _ := bigRAux_mono_c _ (by omega)

theorem mm_mono (sp : Bool) {n n' : ℕ} (h : n ≤ n') : mm sp n ≤ mm sp n' := by
  unfold mm
  split_ifs <;> omega

theorem blockCheck_sound {sp : Bool} {n0 n1 : ℕ} (hb : blockCheck sp n0 n1 = true)
    {n : ℕ} (h0 : n0 ≤ n) (h1 : n ≤ n1) (hn : 3 ≤ n) (hn2 : n ≤ 20000) {f : ℕ} (hf : 1 ≤ f)
    (hf2 : f ≤ 400) : bigR sp n f ≤ 64000 * f * Nat.totient (mm sp n) := by
  simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hphi : mm sp n0 / 7 ≤ Nat.totient (mm sp n) :=
    (Nat.div_le_div_right (mm_mono sp h0)).trans
      (div_seven_le_totient (mm_pos (by omega)) (mm_le hn2))
  rcases Nat.eq_or_lt_of_le hf with rfl | hf'
  · calc bigR sp n 1 ≤ bigR sp n1 1 := bigR_mono_n sp 1 h1
      _ ≤ 64000 * (mm sp n0 / 7) := hb.1
      _ ≤ 64000 * 1 * Nat.totient (mm sp n) := by rw [mul_one]; exact Nat.mul_le_mul_left _ hphi
  · calc bigR sp n f ≤ bigR sp n1 f := bigR_mono_n sp f h1
      _ ≤ bigR sp n1 400 := bigR_mono sp n1 hf2
      _ ≤ 64000 * 2 * (mm sp n0 / 7) := hb.2
      _ ≤ 64000 * f * Nat.totient (mm sp n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hphi

theorem blocks_sp : blockCheck true 2701 2773 = true ∧ blockCheck true 2774 3158 = true ∧
    blockCheck true 3159 5792 = true ∧ blockCheck true 5793 20000 = true := by
  decide +kernel

theorem blocks_op : blockCheck false 2701 2774 = true ∧ blockCheck false 2775 3158 = true ∧
    blockCheck false 3159 5793 = true ∧ blockCheck false 5794 20000 = true := by
  decide +kernel

/-- For `2701 ≤ n ≤ 20000` the integer form of `(**)` fails. -/
theorem large_n {sp : Bool} {n : ℕ} (hn : 2701 ≤ n) (hn2 : n ≤ 20000) {f : ℕ} (hf : 1 ≤ f)
    (hf2 : f ≤ 400) : bigR sp n f ≤ 64000 * f * Nat.totient (mm sp n) := by
  cases sp
  · obtain ⟨b1, b2, b3, b4⟩ := blocks_op
    rcases (show n ≤ 2774 ∨ (2775 ≤ n ∧ n ≤ 3158) ∨ (3159 ≤ n ∧ n ≤ 5793) ∨ 5794 ≤ n by omega)
      with h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | h
    · exact blockCheck_sound b1 hn h (by omega) hn2 hf hf2
    · exact blockCheck_sound b2 ha hb (by omega) hn2 hf hf2
    · exact blockCheck_sound b3 ha hb (by omega) hn2 hf hf2
    · exact blockCheck_sound b4 h hn2 (by omega) hn2 hf hf2
  · obtain ⟨b1, b2, b3, b4⟩ := blocks_sp
    rcases (show n ≤ 2773 ∨ (2774 ≤ n ∧ n ≤ 3158) ∨ (3159 ≤ n ∧ n ≤ 5792) ∨ 5793 ≤ n by omega)
      with h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | h
    · exact blockCheck_sound b1 hn h (by omega) hn2 hf hf2
    · exact blockCheck_sound b2 ha hb (by omega) hn2 hf hf2
    · exact blockCheck_sound b3 ha hb (by omega) hn2 hf hf2
    · exact blockCheck_sound b4 h hn2 (by omega) hn2 hf hf2

end Kourovka.Proved.C1
