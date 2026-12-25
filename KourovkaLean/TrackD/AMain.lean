import KourovkaLean.TrackD.AOne

/-!
# TEXT A: Step 2 up to `m ≤ 4`, `Theorem_A`, `A_Fam`

`m = 2, 3, 4` are excluded by the orders (`noSimple`), so the counts 3.2 and 3.3 are not used for the
Theorem. They are used for `A_2`, in `ATwo.lean`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- Step 2 with 3.1: `m ≤ 4`. The nontrivial π-elements of `G` lie in `T`. -/
theorem a2_core (hTh : Ext_Thompson) (hGK : Ext_GruenbergKegel) (F : Type) [Field F] [Finite F]
    (ho : Odd (Nat.card F)) (G : Type) [Group G] (hG : Item4.InCl G (PSp4 F)) :
    ∃ T : Subgroup G, T.Normal ∧ NonabSimple T ∧ 1 ≤ T.index ∧ T.index ≤ 4 ∧
      Nat.card T * T.index = aN (Nat.card F) ∧
      (∀ x : G, IsPiElt (aPi (Nat.card F)) x → x ∈ T) ∧
      PiIsolated G (aPi (Nat.card F)) ∧
      piCount G (aPi (Nat.card F)) * (4 * aC (Nat.card F)) =
        aN (Nat.card F) * (aC (Nat.card F) - 1) := by
  haveI := InCl.finite hG
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  obtain ⟨-, a2, a3⟩ := a_15 F ho
  obtain ⟨c1, c2, c5, c4, c6⟩ := a_15_num (Nat.card F) ho h3
  obtain ⟨gi, gcount, -⟩ := t1_4_isolated (PSp4 F) G hG _ a2
  have hcG : Nat.card G = aN (Nat.card F) := by rw [hG.1, card_psp ho]
  set q := Nat.card F with hq
  have hord := aN_eq ho'
  have hc2 := aC_two ho'
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  have hev : Even (Nat.card G) := by
    rw [hcG, hord]
    refine Even.mul_right (Even.mul_left ((Nat.even_pow.2 ⟨?_, two_ne_zero⟩)) _) _
    rw [Nat.even_iff]
    have := Nat.pow_mod q 2 2
    rw [ho'] at this; norm_num at this; omega
  have h2 : (2 : ℕ) ∉ aPi q := fun h ↦ by
    have := h.2; rw [Nat.odd_iff] at c1; omega
  obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd (show aC q ≠ 1 by omega)
  obtain ⟨T, hT, hTs, hTi⟩ := t1_simpleNormal hTh hGK G (aPi q) hev h2
    ⟨t, ⟨ht, htc⟩, ht, by rw [hcG, hord]; exact htc.mul_left _⟩ gi (a_1 hTh F ho G hG)
  have hcop := (t1_4_index (PSp4 F) G hG T hT).1
  have hpiT : ∀ x : G, IsPiElt (aPi q) x → x ∈ T := by
    intro x hx
    refine hcop x (Nat.coprime_of_dvd fun r hr h4 h5 ↦ ?_)
    exact hTi r hr h5 (hx r hr h4)
  have hidx := T.card_mul_index
  have hi0 : T.index ≠ 0 := index_ne_zero_of_finite
  rw [hcG] at hidx
  have hcount : piCount G (aPi q) * (4 * aC q) = aN q * (aC q - 1) := by
    rw [gcount, a3, card_psp ho]
  -- `|π-elements| < |T|`
  have hlt : piCount G (aPi q) < Nat.card T := by
    have h4 : piCount G (aPi q) ≤ Nat.card {x : T // x ≠ 1} := by
      refine Nat.card_le_card_of_injective
        (fun x : {x : G // x ≠ 1 ∧ IsPiElt (aPi q) x} ↦
          (⟨⟨x.1, hpiT x.1 x.2.2⟩, fun h ↦ x.2.1 (congrArg Subtype.val h)⟩ : {x : T // x ≠ 1}))
        fun a b h ↦ Subtype.ext ?_
      exact congrArg (fun y : {x : T // x ≠ 1} ↦ ((y : T) : G)) h
    haveI := Fintype.ofFinite T
    have h5 : Nat.card {x : T // x ≠ 1} = Nat.card T - 1 := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card]
    have h6 : 0 < Nat.card T := Nat.card_pos
    omega
  refine ⟨T, hT, hTs, by omega, ?_, hidx, hpiT, gi, hcount⟩
  by_contra h4
  have h5 : Nat.card T * (5 * (aC q - 1)) ≤ aN q * (aC q - 1) := by
    rw [← hidx, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  rw [← hcount] at h5
  have h6 : piCount G (aPi q) * (4 * aC q) < Nat.card T * (4 * aC q) :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h7 := Nat.lt_of_mul_lt_mul_left (h5.trans_lt h6)
  omega

theorem theorem_A : Theorem_A := by
  intro hC hO hTh hGK _ _ F _ _ ho G _ hG
  obtain ⟨T, hT, hTs, h1, h4, hidx, -⟩ := a2_core hTh hGK F ho G hG
  obtain ⟨q, hqF, hq⟩ := exists_pp F ho
  rw [← hqF] at hidx
  have h5 : T.index = 1 := by
    by_contra h6
    exact noSimple hC hO hq (by omega) hTs hidx
  rw [Subgroup.index_eq_one] at h5
  subst h5
  exact isSimpleGroup_congr Subgroup.topEquiv.symm hTs.2.1

theorem a_Fam : A_Fam := by
  intro h1 h2 h3 h4 h5 h6 d hd
  have : ∃ q : PrimePower, q.p ≠ 2 ∧ d.val = .B 2 q := by
    obtain ⟨d, hv⟩ := d
    cases d <;> simp only [part] at hd <;> (try split_ifs at hd) <;> simp_all
  obtain ⟨q, hq, hdq⟩ := this
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := a_Link d q hdq
  intro G _ hG
  refine theorem_A h1 h2 h3 h4 h5 h6 F ?_ G (InCl.congr_right e hG)
  rw [hF, PrimePower.card_def]
  exact (q.prime_p.odd_of_ne_two hq).pow

end Kourovka.Blueprint.TD
