import KourovkaLean.Blueprint.Basic

/-!
# Vol. II, section 2: derivation of the Main Theorem from the families
-/

universe u v

namespace Kourovka.Blueprint

open Allowed TauCeti

/-- A connected prime graph of `G ∈ cl(S)` forces a connected prime graph of `S`. -/
theorem preconnected_of_inCl {S G : Type} [Group S] [Group G] [Finite S] (hc : Nat.card G = Nat.card S) (f : G ≃ S)
    (hf : ∀ x, orderOf x ∣ orderOf (f x)) (h : (primeGraph G).Preconnected) :
    (primeGraph S).Preconnected := by
  have e : ∀ v : {p : ℕ // p.Prime ∧ p ∣ Nat.card G}, v.1.Prime ∧ v.1 ∣ Nat.card S :=
    fun v ↦ ⟨v.2.1, by rw [← hc]; exact v.2.2⟩
  let φ : primeGraph G →g primeGraph S :=
    { toFun := fun v ↦ ⟨v.1, e v⟩
      map_rel' := by
        intro a b hab
        obtain ⟨hne, x, hx⟩ := hab
        refine ⟨fun h ↦ hne (Subtype.ext (by simpa using h)), ?_⟩
        have h1 : a.1 * b.1 ∣ orderOf (f x) := hx ▸ hf x
        obtain ⟨c, hcc⟩ := h1
        have hpos : 0 < orderOf (f x) := orderOf_pos _
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [hcc] at hpos
          simp at hpos
        refine ⟨f x ^ c, ?_⟩
        rw [orderOf_pow_of_dvd hc0 ⟨a.1 * b.1, by rw [hcc, mul_comm]⟩, hcc,
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)] }
  intro u v
  have hu : u.1.Prime ∧ u.1 ∣ Nat.card G := ⟨u.2.1, by rw [hc]; exact u.2.2⟩
  have hv : v.1.Prime ∧ v.1 ∣ Nat.card G := ⟨v.2.1, by rw [hc]; exact v.2.2⟩
  exact (h ⟨u.1, hu⟩ ⟨v.1, hv⟩).map φ

theorem good_type (h1 : Ext_CFSG) (h2 : Fam_Alt) (h3 : ∀ P, Fam P) (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] : Good S := by
  intro G _ hG
  haveI := InCl.finite hG
  rcases h1 S with ⟨_, hp⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · haveI : Fact (Nat.card S).Prime := ⟨hp⟩
    exact isSimpleGroup_of_prime_card hG.1
  · exact h2 n hn G (InCl.congr_right e hG)
  · exact h3 _ d rfl G (InCl.congr_right e hG)
  · obtain ⟨-, -, hd, hw, -⟩ := hs
    obtain ⟨hc, f, hf⟩ := hG
    have key : ¬ (primeGraph G).Preconnected := fun hpre ↦ hd (preconnected_of_inCl hc f hf hpre)
    obtain ⟨e⟩ := hw G hc key
    exact isSimpleGroup_congr e inferInstance

/-- The derivation of the Main Theorem from the families. -/
theorem assembly : Assembly.{u, v} := by
  intro h1 h2 h3 S G _ _ _ _ hG
  haveI := InCl.finite hG
  have iS : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have iG : Shrink.{0} G ≃* G := Shrink.mulEquiv
  haveI : Finite (Shrink.{0} S) := Finite.of_equiv S iS.symm.toEquiv
  haveI : IsSimpleGroup (Shrink.{0} S) := isSimpleGroup_congr iS inferInstance
  exact isSimpleGroup_congr iG.symm (good_type h1 h2 h3 (Shrink.{0} S) (Shrink.{0} G)
    (InCl.congr_left iG.symm (InCl.congr_right iS.symm hG)))

/-! ## Check of `part`

Every valid index lies in the range of the theorem of the part it is sent to. -/

/-- the ranges of the source theorems, typed independently of `part` -/
def Covers : Part → LieTypeIndex → Prop
  | .R1, .A n q => n = 1 ∧ 4 ≤ q.card
  | .R2, .tits => True
  | .III, .A n q => q.p = 2 ∧ (4 ≤ n ∨ n = 3 ∧ 4 ≤ q.card)
  | .III, .twistedA n q => q.p = 2 ∧ (4 ≤ n ∨ n = 3 ∧ 4 ≤ q.card)
  | .III, .twistedD n q => q.p = 2 ∧ 4 ≤ n
  | .III, .D n q => q.p = 2 ∧ (5 ≤ n ∧ Odd n ∨ n = 4 ∧ q.card = 2)
  | .III, .B n q => n = 3 ∧ q.card = 2
  | .IV, .A n q => n = 2 ∧ q.p = 2 ∧ 4 ≤ q.card
  | .IV, .twistedA n q => n = 2 ∧ q.p = 2 ∧ 4 ≤ q.card
  | .IV, .B n q => n = 2 ∧ q.p = 2 ∧ 4 ≤ q.card
  | .IV, .G2 q => q.p = 2 ∧ 4 ≤ q.card
  | .IV, .trialityD4 q => q.p = 2
  | .IV, .suzuki m => 1 ≤ m
  | .IV, .reeF4 m => 1 ≤ m
  | .V, .F4 q => q.p = 2
  | .V, .E6 q => q.p = 2
  | .V, .twistedE6 q => q.p = 2
  | .V, .E7 q => q.p = 2
  | .V, .E8 q => q.p = 2
  | .Gap, .B n q => q.p = 2 ∧ 3 ≤ n ∧ ¬ (n = 3 ∧ q.card = 2)
  | .Gap, .D n q => q.p = 2 ∧ 4 ≤ n ∧ Even n ∧ ¬ (n = 4 ∧ q.card = 2)
  | .VIII, .twistedA n q => n = 3 ∧ q.card = 2
  | .T1, .A n q => n = 2 ∧ q.p ≠ 2
  | .T1, .twistedA n q => n = 2 ∧ q.p ≠ 2
  | .A, .B n q => n = 2 ∧ q.p ≠ 2
  | .B, .A n q => n = 3 ∧ q.p ≠ 2
  | .B, .twistedA n q => n = 3 ∧ q.p ≠ 2
  | .C, .A n q => 4 ≤ n ∧ q.p ≠ 2
  | .C, .twistedA n q => 4 ≤ n ∧ q.p ≠ 2
  | .D, .B n q => n = 3 ∧ q.p ≠ 2
  | .D, .C n q => n = 3 ∧ q.p ≠ 2
  | .D, .D n q => n = 4 ∧ q.p ≠ 2
  | .E, .G2 q => q.p ≠ 2
  | .E, .trialityD4 q => q.p ≠ 2
  | .E, .reeG2 m => 1 ≤ m
  | .F, .twistedD n q => 4 ≤ n ∧ q.p ≠ 2
  | .F, .D n q => 5 ≤ n ∧ Odd n ∧ q.p ≠ 2
  | .G, .F4 q => q.p ≠ 2
  | .G, .E6 q => q.p ≠ 2
  | .G, .twistedE6 q => q.p ≠ 2
  | .G, .E7 q => q.p ≠ 2
  | .G, .E8 q => q.p ≠ 2
  | .M, .B n q => 4 ≤ n ∧ q.p ≠ 2
  | .M, .C n q => 4 ≤ n ∧ q.p ≠ 2
  | .M, .D n q => 6 ≤ n ∧ Even n ∧ q.p ≠ 2
  | _, _ => False

theorem PrimePower.two_le_card (q : PrimePower) : 2 ≤ q.card := by
  have h1 := q.prime_p.two_le
  have h2 := Nat.le_self_pow q.exponent_pos.ne' q.p
  rw [PrimePower.card_def]; omega

theorem PrimePower.card_ne_three (q : PrimePower) (h : q.p = 2) : q.card ≠ 3 := by
  rw [PrimePower.card_def, h]; intro h3
  have : 2 ∣ 2 ^ q.exponent := dvd_pow_self 2 q.exponent_pos.ne'
  omega

theorem coverage (d : LieTypeIndex) (h : d.Valid) : Covers (part d) d := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff] at h
  cases d <;> simp only [part] <;> (try split_ifs) <;> simp only [Covers] <;>
    (try simp only [] at h) <;> grind [PrimePower.two_le_card, PrimePower.card_ne_three]

end Kourovka.Blueprint
