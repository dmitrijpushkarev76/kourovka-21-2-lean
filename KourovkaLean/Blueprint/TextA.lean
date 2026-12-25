import KourovkaLean.Blueprint.T1

/-!
# Blueprint: Vol. I, TEXT A (`PSp(4,q)`, `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 627-794. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`; "F(G) = 1" is `solvableRadical G = ⊥`, as in
  `Blueprint/T1.lean`.
* `S` is the matrix group `PSp4 F = Sp_4(F)/Z`, `|F| = q` odd, `q = 3` included, as in the source.
  On the list `PSp(4,3)` occurs as `PSU(4,2)` (`twistedA 3 2`, Part VIII), and the index `B 2 q` is
  valid for `q ≥ 4`; `A_Link` identifies the two groups. So `Fam .A` uses only `q ≥ 5`.
* The lemmas shared with Part T1 are in `Blueprint/T1.lean`: 1.3 is `T1_4_index`, 1.4 is
  `T1_4_isolated`, 1.6 is `T1_6`, the first paragraph of section 3 is `T1_simpleNormal`, the bound
  of 4.3 is `Lie_cube`. 1.1 is `III_L1` (b), 1.2 is `Lemma_I1` (c).
* Zsigmondy's theorem (E3) is proved in `Lib/Zsigmondy.lean` for bases `≥ 3` and exponents `≥ 3`,
  the case used here, so it is not an argument.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ## 1. Notation and elementary facts -/

/-- `S = PSp(4,q)`, `q = |F|`. -/
abbrev PSp4 (F : Type) [Field F] : Type :=
  ↥(Matrix.symplecticGroup (Fin 2) F) ⧸ center ↥(Matrix.symplecticGroup (Fin 2) F)

/-- "n = |S| = q^4(q²−1)²(q²+1)/2" (line 645). -/
def aN (q : ℕ) : ℕ := q ^ 4 * (q ^ 2 - 1) ^ 2 * (q ^ 2 + 1) / 2

/-- "c = (q²+1)/2" (line 645). -/
def aC (q : ℕ) : ℕ := (q ^ 2 + 1) / 2

/-- "π = the set of primes dividing c" (line 645). -/
def aPi (q : ℕ) : Set ℕ := {t | t.Prime ∧ t ∣ aC q}

/-- The link between the models: the group with the index `B 2 q` of the list is `PSp(4,q)`. From
`TauCeti.TypeB2LieIndex.projectiveSymplecticEquivGroup`. -/
def A_Link : Prop :=
  ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .B 2 q →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧ Nonempty (d.Group ≃* PSp4 F)

/-- The order (line 645) and the simplicity of `S`, used throughout; and `n` is the number
`lieOrder` of the index `B 2 q`. No external hypothesis: the order of `Sp_4(q)` is
`Kourovka.card_symplectic`, simplicity is proved in TauCeti. -/
def A_order : Prop :=
  (∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) →
    Nat.card (PSp4 F) = aN (Nat.card F) ∧ NonabSimple (PSp4 F)) ∧
  ∀ q : PrimePower, q.p ≠ 2 → lieOrder (.B 2 q) = aN q.card

/-- **1.5**, the arithmetic (line 655). "c is odd and prime to q(q²−1), and n_π = c." Added: "c ≥ 5"
(line 698) and "q has order 4 mod t" for `t ∈ π`, with the converse. `n_π = c` is stated for each
prime of `π`. -/
def A_15_num : Prop :=
  ∀ q : ℕ, Odd q → 3 ≤ q →
    Odd (aC q) ∧ (aC q).Coprime (q * (q ^ 2 - 1)) ∧ 5 ≤ aC q ∧
    (∀ t : ℕ, t.Prime → (t ∣ aC q ↔ orderOf (q : ZMod t) = 4)) ∧
    ∀ t ∈ aPi q, rPart t (aN q) = rPart t (aC q)

/-- **1.5 (the torus)** (line 655). "Every nontrivial π-element of S has centralizer cyclic of order
c; so π is isolated in S. S has exactly n(c−1)/(4c) nontrivial π-elements." -/
def A_15 : Prop :=
  ∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) →
    (∀ x : PSp4 F, x ≠ 1 → IsPiElt (aPi (Nat.card F)) x →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = aC (Nat.card F)) ∧
    PiIsolated (PSp4 F) (aPi (Nat.card F)) ∧
    piCount (PSp4 F) (aPi (Nat.card F)) * (4 * aC (Nat.card F)) =
      Nat.card (PSp4 F) * (aC (Nat.card F) - 1)

/-- **(E4) Steinberg** (line 640) in the form used in 3.2 (line 700): "S has q^8 p-elements: by
(E4), as the unipotent elements of Sp(4,q) map bijectively onto the p-elements of S."

`Ext_ConnectedCentralizers`, with `s = 1`, says that `Sp_4` over `F̄_p` is connected reductive. For
`q = 3` the ambient group of the valid index `B 2 9` can be used. -/
def A_unipotent : Prop :=
  Ext_UnipotentCount → Ext_ConnectedCentralizers →
    ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p], p.Prime → p ≠ 2 →
      Nat.card {x : PSp4 F // IsPiElt {p} x} = Nat.card F ^ 8

/-! ## 2. Step 1: F(G) = 1 -/

/-- The arithmetic of Step 1 (lines 679-688): "r ∉ π … r^k ≡ 1 (mod c) … r^k < n_r" is possible only
for "(e) q = 3, N ≅ C_2^4". -/
def A_1_num : Prop :=
  ∀ q : PrimePower, q.p ≠ 2 → ∀ r k : ℕ, r.Prime → ¬ r ∣ aC q.card → 1 ≤ k →
    r ^ k < rPart r (aN q.card) → r ^ k ≡ 1 [MOD aC q.card] → q.card = 3 ∧ r = 2 ∧ k = 4

/-- **Step 1** (lines 673-692). "So F(G) = 1." Thompson's theorem is used for `q = 3` only. -/
def A_1 : Prop :=
  Ext_Thompson → ∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) →
    ∀ (G : Type) [Group G], Item4.InCl G (PSp4 F) → solvableRadical G = ⊥

/-! ## 3. Step 2 -/

/-- **3.3**, case `p = 3`, `q ≥ 9` (lines 705-707). "So the proportion of elements of S of order
prime to 3 is at least (q−3)/(4(q+1)) + (c−1)/(4c) … > 1/3." -/
def A_33 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 3], 9 ≤ Nat.card F →
    Nat.card (PSp4 F) < 3 * Nat.card {y : PSp4 F // (orderOf y).Coprime 3}

/-- **Step 2** (lines 694-709). "G has a nonabelian simple normal subgroup T with G/T a π_1-group.
Put m = |G:T|." "So m = 1, or m = 2, or m = 3 with p ≥ 5." -/
def A_2 : Prop :=
  Ext_Thompson → Ext_GruenbergKegel → Ext_UnipotentCount → Ext_ConnectedCentralizers →
    ∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) →
      ∀ (G : Type) [Group G], Item4.InCl G (PSp4 F) →
        ∃ T : Subgroup G, T.Normal ∧ NonabSimple T ∧
          (T.index = 1 ∨ T.index = 2 ∨ (T.index = 3 ∧ ¬ 3 ∣ Nat.card F))

/-! ## 4. Step 3: (∗) is impossible

(∗) (line 710): "|T|_p = q^4, |T|_{p'} = (q²−1)²(q²+1)/M, M = 2m ∈ {4, 6}", that is `|T| m = n`. -/

/-- "m = 2, or m = 3 with p ≥ 5" (line 709), for odd `q`. -/
def AIndex (q : PrimePower) (m : ℕ) : Prop := q.p ≠ 2 ∧ (m = 2 ∨ (m = 3 ∧ q.p ≠ 3))

/-- **4.1** (line 717): `T` is not alternating, for the numbers. -/
def A_41 : Prop :=
  ∀ (q : PrimePower) (m k : ℕ), AIndex q m → 5 ≤ k → k.factorial / 2 * m ≠ aN q.card

/-- **4.2** (line 720): `T` is not sporadic or the Tits group, for the numbers. -/
def A_42 : Prop :=
  ∀ (q : PrimePower) (m : ℕ), AIndex q m →
    (∀ s : SporadicName, sporadicOrder s * m ≠ aN q.card) ∧ lieOrder .tits * m ≠ aN q.card

/-- **4.3** (line 746): `T` is not of Lie type in characteristic `r ≠ p`, for the numbers. The Tits
group is included. -/
def A_43 : Prop :=
  ∀ (q : PrimePower) (m : ℕ), AIndex q m → ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic ≠ q.p → lieOrder d * m ≠ aN q.card

/-- **4.4, Claim** (line 764): "j = N", from "aj = 4f = aN". `aj` is `topOne d` ("let j be the
largest i that occurs", lines 762, 766-778), and `N` is `topM d`. It is a step of a proof by
contradiction: by `A_44` the hypothesis never holds. -/
def A_44_claim : Prop :=
  ∀ (q : PrimePower) (m : ℕ), AIndex q m → ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic = q.p → lieOrder d * m = aN q.card →
      topOne d = 4 * q.exponent ∧ d.fieldExponent * topM d = 4 * q.exponent

/-- **4.4** (lines 761-788): `T` is not of Lie type in characteristic `p`, for the numbers. "So (∗)
never holds." -/
def A_44 : Prop :=
  ∀ (q : PrimePower) (m : ℕ), AIndex q m → ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic = q.p → lieOrder d * m ≠ aN q.card

/-- **Theorem of TEXT A** (line 631). "Let q be an odd prime power, S = PSp(4,q) and G ∈ cl(S). Then
G is simple." -/
def Theorem_A : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Thompson → Ext_GruenbergKegel → Ext_UnipotentCount →
    Ext_ConnectedCentralizers → ∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) → Good (PSp4 F)

/-- The result for the Main Theorem: the family `A`. -/
def A_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Thompson → Ext_GruenbergKegel → Ext_UnipotentCount →
    Ext_ConnectedCentralizers → Fam .A

end Kourovka.Blueprint
