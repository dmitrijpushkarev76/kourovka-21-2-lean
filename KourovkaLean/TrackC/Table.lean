import KourovkaLean.TrackC.Arith

/-!
# Vol. II, Part VII, Proposition 7: the table (Prop7_table)

The conditions are checked by kernel evaluation. In place of `P` one prime `w ∣ P` is used: if
`r ^ k` is not 1 modulo `w`, it is not 1 modulo `P`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

theorem orderOf_of_check {q w m : ℕ} (hm : 0 < m) (h1 : q ^ m % w = 1 % w)
    (h2 : ∀ k < m, 0 < k → q ^ k % w ≠ 1 % w) : orderOf (q : ZMod w) = m := by
  rw [orderOf_eq_iff hm]
  have key : ∀ k, (q : ZMod w) ^ k = 1 ↔ q ^ k % w = 1 % w := fun k ↦ by
    have := ZMod.natCast_eq_natCast_iff (q ^ k) 1 w
    push_cast at this
    exact this
  exact ⟨(key m).2 h1, fun k hk h0 h ↦ h2 k hk h0 ((key k).1 h)⟩

/-- For `m f ≤ 24` a prime `w` with `ord_w(2) = m f` (the table after line 1366). -/
def wtab : ℕ → ℕ
  | 8 => 17 | 10 => 11 | 12 => 13 | 14 => 43 | 16 => 257 | 18 => 19 | 20 => 41 | 22 => 683
  | 24 => 241 | 28 => 113 | 36 => 109 | _ => 0

/-- Sufficient conditions for `Kills`, all decidable. -/
theorem kills_of_check {E : EvenFamily} {n f t o r w a : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f)
    (hw : w.Prime) (ho : orderOf ((2 ^ f : ℕ) : ZMod w) = E.m n) (hr : r.Prime) (h2 : r ≠ 2)
    (hC : ¬ r ∣ gapC E n f) (ht : ¬ r ∣ t) (hout : ¬ r ∣ o) (ha : 1 ≤ a)
    (h3 : r ^ a ∣ E.order n f) (h4 : ¬ r ^ (a + 1) ∣ E.order n f)
    (h5 : ∀ k ∈ Icc 1 a, r ^ k % w ≠ 1 % w) : Kills E n f t o r := by
  have h6 : padicValNat r (E.order n f) = a := padicValNat_eq_of_dvd hr h3 h4
  refine ⟨hr, h2, hC, ?_, fun k hk hk' h ↦ ?_⟩
  · rw [h6, padicValNat_eq_zero ht, padicValNat_eq_zero hout]; omega
  · rw [h6] at hk'
    exact h5 k (mem_Icc.2 ⟨hk, by omega⟩) (h.of_dvd (dvd_P hn hf hw ho))

theorem prop7_table : Prop7_table := by
  have key : ∀ row ∈ gapTable, 2 ≤ row.2.1 ∧ 1 ≤ row.2.2.1 ∧ 0 < row.1.m row.2.1 ∧
      ((2 ^ row.2.2.1) ^ row.1.m row.2.1 % wtab (row.1.m row.2.1 * row.2.2.1) =
        1 % wtab (row.1.m row.2.1 * row.2.2.1) ∧
      (∀ k < row.1.m row.2.1, 0 < k → (2 ^ row.2.2.1) ^ k % wtab (row.1.m row.2.1 * row.2.2.1) ≠
        1 % wtab (row.1.m row.2.1 * row.2.2.1)) ∧
      row.2.2.2.1 ≠ 2 ∧ ¬ row.2.2.2.1 ∣ gapC row.1 row.2.1 row.2.2.1 ∧
      ∃ a ∈ Icc 1 2, row.2.2.2.1 ^ a ∣ row.1.order row.2.1 row.2.2.1 ∧
        ¬ row.2.2.2.1 ^ (a + 1) ∣ row.1.order row.2.1 row.2.2.1 ∧
        ∀ k ∈ Icc 1 a, row.2.2.2.1 ^ k % wtab (row.1.m row.2.1 * row.2.2.1) ≠
          1 % wtab (row.1.m row.2.1 * row.2.2.1)) := by decide +kernel
  have key2 : ∀ row ∈ gapTable, ∀ d ∈ row.2.2.2.2,
      ¬ row.2.2.2.1 ∣ lieOrder d ∧ ¬ row.2.2.2.1 ∣ lieOut d := by decide +kernel
  have key3 : ∀ row ∈ gapTable, (wtab (row.1.m row.2.1 * row.2.2.1)).Prime ∧
      row.2.2.2.1.Prime := by decide +kernel
  intro row hrow d hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, a, ha, h8, h9, h10⟩ := key row hrow
  obtain ⟨k1, k2⟩ := key2 row hrow d hd
  obtain ⟨p1, p2⟩ := key3 row hrow
  exact ⟨k1, k2, kills_of_check h1 h2 p1 (orderOf_of_check h3 h4 h5) p2 h6 h7 k1 k2
    (mem_Icc.1 ha).1 h8 h9 h10⟩

end Kourovka.Blueprint
