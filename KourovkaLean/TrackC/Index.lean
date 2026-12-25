import KourovkaLean.Blueprint.Gap

/-!
# Vol. II, Part VII: the index of `S`, the orders, `|Out T|` (Gap_index, Gap_order, Out_dvd_zbg)
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

theorem out_dvd_zbg : Out_dvd_zbg := by
  intro d hr hc
  cases d <;> simp only [lieOut, diagNumber, fieldNumber, graphNumber, gapG,
      LieTypeIndex.fieldExponent] <;>
    simp only [LieTypeIndex.characteristic] at hc
  all_goals (try split_ifs)
  all_goals (try exact absurd rfl hc)
  all_goals (try simp_all)
  all_goals first
    | exact Dvd.intro 1 (by ring1)
    | exact Dvd.intro 2 (by ring1)
    | exact Dvd.intro 3 (by ring1)
    | exact Dvd.intro 6 (by ring1)
    | exact Nat.mul_dvd_mul (Nat.mul_dvd_mul le_rfl.dvd le_rfl.dvd) (by norm_num)

theorem gap_index : Gap_index := by
  intro d
  constructor
  · intro h
    obtain ⟨d, hv⟩ := d
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
    cases d with
    | B n q =>
      simp only [part] at h
      split_ifs at h with h1 h2 h3
      refine ⟨.Sp, n, q.exponent, ⟨q, h1, rfl, rfl⟩, q.exponent_pos, ?_, ?_⟩
      · have := hv.1.1; omega
      · intro h4
        simp only [Prod.mk.injEq] at h4
        exact h3 ⟨h4.1, by simp [h1, h4.2]⟩
    | D n q =>
      simp only [part] at h
      split_ifs at h with h1 h2
      push Not at h2
      refine ⟨.OmegaPlus, n, q.exponent, ⟨q, h1, rfl, rfl⟩, q.exponent_pos, hv.1,
        by simpa using h2.1, ?_⟩
      intro h4
      simp only [Prod.mk.injEq] at h4
      exact h2.2 h4.1 (by simp [h1, h4.2])
    | suzuki m => exact absurd h (by simp [part])
    | reeG2 m => exact absurd h (by simp [part])
    | reeF4 m => exact absurd h (by simp [part])
    | tits => exact absurd h (by simp [part])
    | _ => simp only [part] at h; split_ifs at h
  · rintro ⟨E, n, f, ⟨q, hq, hf, hd⟩, h1, h2⟩
    cases E
    · simp only at hd h2
      have h3 : ¬ (n = 3 ∧ q.card = 2) := by
        rintro ⟨rfl, h⟩
        apply h2.2
        rw [PrimePower.card_def, hq, hf] at h
        have : f = 1 := Nat.pow_right_injective le_rfl (by simpa using h)
        rw [this]
      have : n ≠ 2 := by omega
      simp only [hd, part, hq, if_true, this, if_false, h3]
    · simp only at hd h2
      have h3 : ¬ (Odd n ∨ n = 4 ∧ q.card = 2) := by
        rintro (h | ⟨rfl, h⟩)
        · exact (Nat.not_odd_iff_even.2 h2.2.1) h
        · apply h2.2.2
          rw [PrimePower.card_def, hq, hf] at h
          have : f = 1 := Nat.pow_right_injective le_rfl (by simpa using h)
          rw [this]
      simp only [hd, part, hq, if_true, h3, if_false]

theorem gap_order : Gap_order := by
  intro n q hq
  have hc : q.card = 2 ^ q.exponent := by rw [PrimePower.card_def, hq]
  have h2 : 2 ∣ 2 ^ q.exponent := dvd_pow_self 2 q.exponent_pos.ne'
  have h1 : 1 ≤ 2 ^ q.exponent := Nat.one_le_two_pow
  constructor
  · have h : Nat.gcd 2 (2 ^ q.exponent - 1) = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    simp only [lieOrder, inndiagOrder, diagNumber, hc, h, Nat.div_one, EvenFamily.order]
  · intro hn
    have h3 : 2 ∣ (2 ^ q.exponent) ^ n := h2.trans (dvd_pow_self _ (by omega))
    have h4 : 1 ≤ (2 ^ q.exponent) ^ n := Nat.one_le_pow _ _ h1
    have h : Nat.gcd 4 ((2 ^ q.exponent) ^ n - 1) = 1 := by
      have : Nat.Coprime (2 ^ 2) ((2 ^ q.exponent) ^ n - 1) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
      exact this
    simp only [lieOrder, inndiagOrder, diagNumber, hc, h, Nat.div_one, EvenFamily.order]

theorem out_index : Out_index := by
  intro h d
  obtain ⟨D, E, -, -, h1, h2, -, h3, -, h4, h5⟩ := h.1 d
  rw [lieOut, ← h3, ← h4, ← h5, Subgroup.relIndex_mul_relIndex _ _ _ h1 h2,
    Subgroup.relIndex_mul_index (h1.trans h2)]

end Kourovka.Blueprint
