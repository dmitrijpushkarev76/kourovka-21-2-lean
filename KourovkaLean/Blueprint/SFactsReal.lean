import KourovkaLean.Blueprint.TextF
import KourovkaLean.Blueprint.TextH

/-!
# Blueprint: Vol. I, TEXT I, section 1: the facts about `S`, for the groups of Statement M

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 2164-2198. Statements only.

`Item4.SFacts` is the hypothesis under which TEXT I (3.1), (3.2) are proved in `Item4/`. `I_SFacts`
says that the real groups satisfy it.

Common differences:
* The common differences of `Blueprint/LinksOdd.lean`. The parameters `F`, `p`, `f`, `n` are those
  of `Item4/Statements.lean`: `FamIdx F d n` says that `d` is in the family `F` with rank `n`, and
  `p = d.characteristic`, `f = d.fieldExponent`. "Class k" is `Item4.index p f r = k`.
* (1.3) is contained in `Cl_centralizer`, `Cl_J` and `I_13_sq`; (1.2) is `Cl_p_elements`, (1.4) is
  `Cl_J`; (1.7) is a part of `I_SFacts`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- The groups of Statement M (lines 163, 164): "(BC) denotes PSp(2n,q) or Ω_{2n+1}(q) with n ≥ 4",
"(D+) denotes PΩ^+_{2n}(q) with n ≥ 6 even"; `q` odd. -/
def FamIdx : Item4.Family → LieTypeIndex → ℕ → Prop
  | .BC, d, n => InH d n
  | .Dplus, d, n => 6 ≤ n ∧ Even n ∧ ∃ q : PrimePower, q.p ≠ 2 ∧ d = .D n q

/-- The groups of the part `.M` of the Main Theorem are those of Statement M. Not a sentence of the
source; it is the coverage of cases 9 and 10 of section 3.2 (lines 180, 181). -/
def I_coverage : Prop :=
  ∀ d : ValidLieTypeIndex, part d.val = .M → ∃ F n, FamIdx F d.val n

/-- **(1.1) Indices** (line 2179). "Every prime r != p dividing |S| has ord_r(p) <= 2Lf." -/
def I_11 : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ), FamIdx F d n →
    ∀ r : ℕ, r.Prime → r ≠ d.characteristic → r ∣ lieOrder d →
      orderOf (d.characteristic : ZMod r) ≤ 2 * Item4.L F n * d.fieldExponent

/-- **(1.3)**, the consequence used in part (b) of the proof of (3.1) (line 2223): "S has an element
of order p^2 x; but by (1.3) such an element has its p-part in Isom(U) with U of dimension 2 (Sp) or
3 (Omega), i.e. in Sp_2(q) or SO_3(q), whose p-elements have order p", `x` of class `2n-2`. -/
def I_13_sq : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n →
    ∀ x : ℕ, x.Prime → orderOf (d.val.fieldOrder : ZMod x) = 2 * n - 2 →
      Nonadjacent d.Group (d.val.characteristic ^ 2) x

/-- **(1.5)** (line 2187) and TEXT H, Step 1 (line 2013). "|J| >= 3. (BC): J contains 2n, 2n-2 and
(n >= 5) 2n-4, (n = 4) 3. (D+), n >= 6: 2n-2, 2n-4, n-1. Each k in J is >= 3, and a primitive prime
of p^{kf}-1 (E2) has index k; so each class is nonempty."

That such an `x` divides `|S|` follows from `Item4.SFacts.order`; it is not repeated here. -/
def I_15 : Prop :=
  ∀ (F : Item4.Family) (p f n : ℕ), Item4.Range F p f n →
    (match F with
      | .BC => ({2 * n, 2 * n - 2, if n = 4 then 3 else 2 * n - 4} : Set ℕ) ⊆ Item4.J F n
      | .Dplus => ({2 * n - 2, 2 * n - 4, n - 1} : Set ℕ) ⊆ Item4.J F n) ∧
    3 ≤ (Item4.J F n).ncard ∧
    ∀ k ∈ Item4.J F n, 3 ≤ k ∧
      ∃ x : ℕ, x.Prime ∧ orderOf (p : ZMod x) = k * f ∧ Item4.index p f x = k

/-- **(1.6) |S|_r for J-class primes** (line 2189). "If r has class k in J then |S|_r =
(q^{2eta}-1)_r <= q^eta + 1." -/
def I_16 : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ), FamIdx F d n →
    ∀ r : ℕ, r.Prime → Item4.index d.characteristic d.fieldExponent r ∈ Item4.J F n →
      let eta := Item4.eta (Item4.index d.characteristic d.fieldExponent r)
      rPart r (lieOrder d) = rPart r (d.fieldOrder ^ (2 * eta) - 1) ∧
        rPart r (lieOrder d) ≤ d.fieldOrder ^ eta + 1

/-- **(1.8) The class u\*** (lines 2193-2198). "So in all cases there is u* in {2L, L} ∩ J (u* = L
only if L is odd) such that …: 2 ~/ class u* and p ~/ class u*. Every prime u of class u* satisfies
… u >= 7." It is not a part of `SFacts`, because (3.1) and (3.2) do not use it; (3.4) does.

Difference: "every element of S of prime order in class u* has a centralizer of odd order" is
replaced by its consequence `2 ~/ u*`. -/
def I_18 : Prop :=
  (∀ (F : Item4.Family) (p f n : ℕ), Item4.Range F p f n →
    Item4.uStar F p f n ∈ Item4.J F n ∧
      (Item4.uStar F p f n = 2 * Item4.L F n ∨
        (Item4.uStar F p f n = Item4.L F n ∧ Odd (Item4.L F n)))) ∧
  (Ext_Orders → Ext_Simple → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ),
    FamIdx F d.val n → ∀ u : ℕ, u.Prime →
      Item4.index d.val.characteristic d.val.fieldExponent u =
        Item4.uStar F d.val.characteristic d.val.fieldExponent n →
      Nonadjacent d.Group 2 u ∧ Nonadjacent d.Group d.val.characteristic u ∧ 7 ≤ u)

/-- **The hypothesis `SFacts`** of `Item4/Statements.lean`, for the groups `PSp_{2n}(q)`,
`Ω_{2n+1}(q)`, `PΩ⁺_{2n}(q)` of Statement M: (1.1) the orders (line 2179), (1.2), (1.3) in the form
`I_13_sq`, (1.4), (1.7) "p ~/ class 2L, and p ~/ class L when L is odd" (line 2191). -/
def I_SFacts : Prop :=
  Ext_Orders → Ext_Simple → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ),
    FamIdx F d.val n →
      Item4.Range F d.val.characteristic d.val.fieldExponent n ∧
        Item4.SFacts F d.val.characteristic d.val.fieldExponent n d.Group

end Kourovka.Blueprint
