import KourovkaLean.Item1.Lemma1
import KourovkaLean.Item1.SolvableRadical

/-!
# Vol. I, TEXT I, Lemma 2

This differs from the written proof, which takes a Hall `{a, b}`-subgroup `H` of `K` and an
element of order `c` in `N_G(H)`. Here Lemma 1 is applied to the solvable group `K⟨y⟩`, where
`y ∈ G` has order `c`.
-/

universe u

namespace Kourovka

/-- Two of three pairwise nonadjacent primes cannot both divide the order of a solvable normal
subgroup. -/
theorem not_two_dvd_card_of_solvable_normal {G : Type u} [Group G] [Finite G] (K : Subgroup G)
    [K.Normal] (hK : Group.IsSolvable K) {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (dc : c ∣ Nat.card G)
    (nab : Nonadjacent G a b) (nac : Nonadjacent G a c) (nbc : Nonadjacent G b c) :
    ¬ (a ∣ Nat.card K ∧ b ∣ Nat.card K) := by
  rintro ⟨da, db⟩
  have := Fact.mk hc
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' c dc
  -- `X = K⟨y⟩`
  let X := K ⊔ Subgroup.zpowers y
  have hX : Group.IsSolvable X := isSolvable_sup K _ hK inferInstance
  have hKX : Nat.card K ∣ Nat.card X := Subgroup.card_dvd_of_le le_sup_left
  have hcX : c ∣ Nat.card X := by
    rw [← hy, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le le_sup_right
  exact volI_textI_lemma1 X hX ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨hab, hac, hbc⟩,
    ⟨da.trans hKX, db.trans hKX, hcX⟩, nab.subgroup X, nac.subgroup X, nbc.subgroup X⟩

/-- **Vol. I, TEXT I, Lemma 2.** -/
theorem volI_textI_lemma2 : VolI_TextI_Lemma2.{u} := by
  intro G _ _ a b c ha hb hc hab hac hbc da db dc nab nac nbc
  obtain ⟨hn, hs, -⟩ := solvableRadicalSpec G
  exact ⟨not_two_dvd_card_of_solvable_normal _ hs ha hb hc hab hac hbc dc nab nac nbc,
    not_two_dvd_card_of_solvable_normal _ hs ha hc hb hac hab hbc.symm db nac nab nbc.symm,
    not_two_dvd_card_of_solvable_normal _ hs hb hc ha hbc hab.symm hac.symm da nbc nab.symm
      nac.symm⟩

end Kourovka
