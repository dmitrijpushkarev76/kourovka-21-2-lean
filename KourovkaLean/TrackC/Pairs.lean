import KourovkaLean.TrackC.Table
import KourovkaLean.TrackC.Upper

/-!
# Vol. II, Part VII, Proposition 7: the list of pairs (Prop7_pairs)

The source argues with the orders of `Q` modulo `w`. Here all 24 groups `S` with `mf ≤ 24`, all
odd prime powers `Q ≤ 289` and all types with `Q^h ≤ M` are run through in the kernel: `w ∣ |T|` and
`|T| ∣ |S|` hold only for the pairs of the table.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

/-- A code for the types with `h ≤ 5`: `(type, l, s, b)`. -/
def enc : LieTypeIndex → ℕ × ℕ × ℕ × ℕ
  | .A n q => (0, n, q.p, q.exponent)
  | .twistedA n q => (1, n, q.p, q.exponent)
  | .B n q => (2, n, q.p, q.exponent)
  | .C n q => (3, n, q.p, q.exponent)
  | .D n q => (4, n, q.p, q.exponent)
  | .twistedD n q => (5, n, q.p, q.exponent)
  | .G2 q => (6, 2, q.p, q.exponent)
  | .trialityD4 q => (7, 4, q.p, q.exponent)
  | .reeG2 m => (8, 1, 3, 2 * m + 1)
  | .E6 q => (9, 10, q.p, q.exponent)
  | .twistedE6 q => (10, 10, q.p, q.exponent)
  | .E7 q => (11, 16, q.p, q.exponent)
  | .E8 q => (12, 28, q.p, q.exponent)
  | .F4 q => (13, 7, q.p, q.exponent)
  | .suzuki m => (14, 0, 2, m)
  | .reeF4 m => (15, 0, 2, m)
  | .tits => (16, 0, 2, 0)

theorem enc_injective : Function.Injective enc := by
  intro d d' h
  have hq : ∀ q q' : PrimePower, q.p = q'.p → q.exponent = q'.exponent → q = q' :=
    fun q q' h1 h2 ↦ PrimePower.ext h1 h2
  cases d <;> cases d' <;> simp only [enc, Prod.mk.injEq] at h <;> first
    | (exfalso; omega)
    | (obtain ⟨-, rfl, h1, h2⟩ := h; rw [hq _ _ h1 h2])
    | (obtain ⟨-, -, h1, h2⟩ := h; rw [hq _ _ h1 h2])
    | (obtain ⟨-, -, -, h2⟩ := h; rw [h2])
    | (obtain ⟨-, -, -, h2⟩ := h; congr 1; omega)
    | rfl

/-- `|T|` from the type, `l` and `Q`. -/
def numOrder : ℕ → ℕ → ℕ → ℕ
  | 0, n, Q => (Q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (Q ^ i - 1)) / Nat.gcd (n + 1) (Q - 1)
  | 1, n, Q => (Q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), twistedFactor Q i) /
      Nat.gcd (n + 1) (Q + 1)
  | 2, n, Q | 3, n, Q => (Q ^ n ^ 2 * ∏ i ∈ Icc 1 n, (Q ^ (2 * i) - 1)) / Nat.gcd 2 (Q - 1)
  | 4, n, Q => (Q ^ (n * (n - 1)) * (Q ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (Q ^ (2 * i) - 1)) /
      Nat.gcd 4 (Q ^ n - 1)
  | 5, n, Q => (Q ^ (n * (n - 1)) * (Q ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (Q ^ (2 * i) - 1)) /
      Nat.gcd 4 (Q ^ n + 1)
  | 6, _, Q => Q ^ 6 * ((Q ^ 2 - 1) * (Q ^ 6 - 1)) / 1
  | 7, _, Q => Q ^ 12 * ((Q ^ 8 + Q ^ 4 + 1) * (Q ^ 6 - 1) * (Q ^ 2 - 1)) / 1
  | 8, _, Q => Q ^ 3 * ((Q ^ 3 + 1) * (Q - 1)) / 1
  | _, _, _ => 0

/-- The types with `h ≤ 5`, as `(type, l)`; `l = h`. -/
def typeList : List (ℕ × ℕ) :=
  [(0, 1), (8, 1), (0, 2), (1, 2), (2, 2), (6, 2), (0, 3), (1, 3), (2, 3), (3, 3), (0, 4), (1, 4),
    (2, 4), (3, 4), (4, 4), (5, 4), (7, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5)]

/-- The odd prime powers `≤ 289`, as `(s, b)`. -/
def ppList : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (11,
    2), (13, 1), (13, 2), (17, 1), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41,
    1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83,
    1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1),
    (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1),
    (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1),
    (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1),
    (281, 1), (283, 1)]

/-- The groups `S` with `mf ≤ 24`. -/
def sList : List (EvenFamily × ℕ × ℕ) :=
  [(.Sp, 3, 2), (.Sp, 3, 3), (.Sp, 3, 4), (.Sp, 4, 1), (.Sp, 4, 2), (.Sp, 4, 3), (.Sp, 5, 1),
    (.Sp, 5, 2), (.Sp, 6, 1), (.Sp, 6, 2), (.Sp, 7, 1), (.Sp, 8, 1), (.Sp, 9, 1), (.Sp, 10, 1),
    (.Sp, 11, 1), (.Sp, 12, 1), (.OmegaPlus, 4, 2), (.OmegaPlus, 4, 3), (.OmegaPlus, 4, 4),
    (.OmegaPlus, 6, 1), (.OmegaPlus, 6, 2), (.OmegaPlus, 8, 1), (.OmegaPlus, 10, 1),
    (.OmegaPlus, 12, 1)]

/-- The table says that the pair is allowed. -/
def inTable (E : EvenFamily) (n f : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Bool :=
  gapTable.any fun row ↦ decide (row.1 = E) && decide (row.2.1 = n) && decide (row.2.2.1 = f) &&
    (row.2.2.2.2.map enc).contains x

/-- The computation. -/
def pairsCheck : Bool :=
  sList.all fun S ↦ typeList.all fun t ↦ ppList.all fun Q ↦
    !decide ((Q.1 ^ Q.2) ^ t.2 ≤ 2 * S.1.N S.2.1 S.2.2 + 1) ||
    (!decide (wtab (S.1.m S.2.1 * S.2.2) ∣ numOrder t.1 t.2 (Q.1 ^ Q.2)) ||
    (!decide (numOrder t.1 t.2 (Q.1 ^ Q.2) ∣ S.1.order S.2.1 S.2.2) ||
      inTable S.1 S.2.1 S.2.2 (t.1, t.2, Q.1, Q.2)))

theorem pairsCheck_true : pairsCheck = true := by decide +kernel

theorem mem_ppList {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 1 ≤ e) (h : p ^ e ≤ 289) :
    (p, e) ∈ ppList := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : p ≤ 289 := (Nat.le_self_pow (by omega) p).trans h
  have h5 : e < 6 := by
    by_contra hc
    have h4 : 3 ^ 6 ≤ p ^ e := (Nat.pow_le_pow_left h3 6).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    norm_num at h4
    omega
  have key : ∀ p < 290, ∀ e < 6, (p.Prime ∧ p ≠ 2 ∧ 1 ≤ e ∧ p ^ e ≤ 289) →
      ppList.contains (p, e) = true := by decide +kernel
  exact List.contains_iff_mem.1 (key p (by omega) e h5 ⟨hp, h2, he, h⟩)

instance (E : EvenFamily) (n f : ℕ) : Decidable (GapRange E n f) := by
  cases E <;> unfold GapRange <;> infer_instance

theorem mem_sList {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) (hm : E.m n * f ≤ 24) :
    (E, n, f) ∈ sList := by
  obtain ⟨h3, hf, h6, h7, h8, he⟩ := range_bounds h
  have h1 : E.m n ≤ 24 := (Nat.le_mul_of_pos_right _ hf).trans hm
  have h2 : f < 5 := by
    by_contra hc
    have := Nat.mul_le_mul h6 (not_lt.1 hc); omega
  have key : ∀ E ∈ [EvenFamily.Sp, .OmegaPlus], ∀ n < 14, ∀ f < 5, GapRange E n f →
      E.m n * f ≤ 24 → sList.contains (E, n, f) = true := by decide +kernel
  exact List.contains_iff_mem.1 (key E (by cases E <;> simp) n (by omega) f h2 h hm)

theorem wtab_spec {E : EvenFamily} {n f : ℕ} (h : (E, n, f) ∈ sList) :
    (wtab (E.m n * f)).Prime ∧ orderOf ((2 ^ f : ℕ) : ZMod (wtab (E.m n * f))) = E.m n := by
  have key : ∀ S ∈ sList, (wtab (S.1.m S.2.1 * S.2.2)).Prime ∧ 0 < S.1.m S.2.1 ∧
      (2 ^ S.2.2) ^ S.1.m S.2.1 % wtab (S.1.m S.2.1 * S.2.2) = 1 % wtab (S.1.m S.2.1 * S.2.2) ∧
      ∀ k < S.1.m S.2.1, 0 < k → (2 ^ S.2.2) ^ k % wtab (S.1.m S.2.1 * S.2.2) ≠
        1 % wtab (S.1.m S.2.1 * S.2.2) := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := key _ h
  exact ⟨h1, orderOf_of_check h2 h3 h4⟩

theorem prop7_pairs : Prop7_pairs := by
  intro E n f h hm d hr hc hQ hw hd
  have hS := mem_sList h hm
  obtain ⟨w1, w2⟩ := wtab_spec hS
  have hwd := hw _ w1 w2
  have hM : 2 * E.N n f + 1 ≤ 289 := by
    have key : ∀ S ∈ sList, 2 * S.1.N S.2.1 S.2.2 + 1 ≤ 289 := by decide +kernel
    exact key _ hS
  -- it is enough to give the code of `d`
  have key : ∀ c l p e, enc d = (c, l, p, e) → (c, l) ∈ typeList → p.Prime → p ≠ 2 → 1 ≤ e →
      d.fieldOrder = p ^ e → gapH d = l → 1 ≤ l → lieOrder d = numOrder c l (p ^ e) →
      ∃ row ∈ gapTable, row.1 = E ∧ row.2.1 = n ∧ row.2.2.1 = f ∧ d ∈ row.2.2.2.2 := by
    intro c l p e h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h6, h7] at hQ
    have hp := mem_ppList h3 h4 h5 (((Nat.le_self_pow (by omega) _).trans hQ).trans hM)
    have hall := pairsCheck_true
    unfold pairsCheck at hall
    have h10 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hall _ hS) _ h2) _ hp
    rw [h9] at hwd hd
    simp only [hQ, hwd, hd, decide_true, Bool.not_true, Bool.false_or] at h10
    unfold inTable at h10
    obtain ⟨row, hrow, h11⟩ := List.any_eq_true.1 h10
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h11
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h11
    obtain ⟨d', a5, a6⟩ := List.mem_map.1 a4
    refine ⟨row, hrow, a1, a2, a3, ?_⟩
    rwa [← enc_injective (a6.trans h1.symm)]
  have h3Q : 3 ≤ d.fieldOrder := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
    have h1 := d.characteristic_prime.two_le
    calc 3 ≤ d.characteristic ^ 1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) d.fieldExponent_pos
  have hh : gapH d < 6 := by
    by_contra hc
    have h4 : 3 ^ 6 ≤ d.fieldOrder ^ gapH d := (Nat.pow_le_pow_left h3Q 6).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    norm_num at h4
    omega
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d with
  | A n q | twistedA n q | B n q | C n q | D n q | twistedD n q =>
    simp only [LieTypeIndex.characteristic] at hc
    simp only [gapH] at hh
    refine key _ _ _ _ rfl ?_ q.prime_p hc q.exponent_pos (by simp) rfl ?_ ?_
    · first | (have h1 := hr.1; interval_cases n <;> decide) | (have h1 : 4 ≤ n := hr; interval_cases n <;> decide)
    · first | (have h1 := hr.1; omega) | (have h1 : 4 ≤ n := hr; omega)
    · simp only [lieOrder, inndiagOrder, diagNumber, numOrder, PrimePower.card_def]
  | G2 q | trialityD4 q =>
    simp only [LieTypeIndex.characteristic] at hc
    refine key _ _ _ _ rfl (by decide) q.prime_p hc q.exponent_pos (by simp) rfl (by norm_num) ?_
    simp only [lieOrder, inndiagOrder, diagNumber, numOrder, PrimePower.card_def]
  | reeG2 m =>
    refine key _ _ _ _ rfl (by decide) Nat.prime_three (by norm_num) (by omega) (by simp) rfl
      le_rfl ?_
    simp only [lieOrder, inndiagOrder, diagNumber, numOrder]
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q => simp only [gapH] at hh; omega
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

end Kourovka.Blueprint
