import KourovkaLean.Blueprint.LinksOdd

/-!
# Blueprint: Vol. I, TEXT H (`PSp(2n,q)`, `Ω_{2n+1}(q)`, `n ≥ 4`, `q` odd, the case `p ∤ |K|`)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 1969-2093, with Supplement H′
(lines 2097-2157). Statements only.

Common differences:
* The common differences of `Blueprint/LinksOdd.lean`; "only omega(G) ⊆ omega(S)" and `|G| = |S|`
  are used, so `InOmega` is assumed.
* "Throughout this text p ∤ |K| is assumed from Step 3 on": an explicit hypothesis.
* Step 1 is `Cl_J`, (F2) is `Cl_p_elements`. `|J| ≥ 3` (line 2013) is `I_15` in
  `Blueprint/SFactsReal.lean`. (4.0) of TEXT C is `C_40`.
* The class `u*` is `Item4.uStar .BC p f n`: index `2n` if `n` is even or `q ≡ 1 mod 4`, else index
  `n`.
* In Step 5 the exponent 2.25 is replaced by the weaker 2.4 of TEXT C, for which `C_51`, `C_52`,
  `C_53` hold for every `|P| ≥ p^10`. The inequalities of Supplement H′ themselves are proved in
  `Item3/` (`suppH`), and its bound for `|S|` is `H_order`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `S = PSp(2n,q)` or `Ω_{2n+1}(q)`, `q` odd, `n ≥ 4` (line 1973). -/
def InH (d : LieTypeIndex) (n : ℕ) : Prop :=
  4 ≤ n ∧ ∃ q : PrimePower, q.p ≠ 2 ∧ (d = .C n q ∨ d = .B n q)

/-- `u` is a prime of index `2n` or of the class `u*`. -/
def HClass (d : LieTypeIndex) (n u : ℕ) : Prop :=
  u.Prime ∧ (orderOf (d.fieldOrder : ZMod u) = 2 * n ∨
    orderOf (d.fieldOrder : ZMod u) = Item4.uStar .BC d.characteristic d.fieldExponent n)

/-! ## Step 2 -/

/-- **Step 2** (lines 2015-2027). "So p ~/ index 2n, and p ~/ index n when n is odd." "2 ~/ index 2n
iff n is even or q ≡ 1 (mod 4)." "2 ~/ index n (n odd) iff q ≡ 3 (mod 4)." "Every prime of class u*
is at least 7." From `Cl_centralizer` and `Cl_two`.

Difference: only "if" of the two equivalences, in the form `2 ~/ u*`; "only if" is not used. -/
def H_2 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n → ∀ u : ℕ, u.Prime →
    (orderOf (d.val.fieldOrder : ZMod u) = 2 * n ∨
      (Odd n ∧ orderOf (d.val.fieldOrder : ZMod u) = n) →
        Nonadjacent d.Group d.val.characteristic u) ∧
    (orderOf (d.val.fieldOrder : ZMod u) =
        Item4.uStar .BC d.val.characteristic d.val.fieldExponent n →
      Nonadjacent d.Group 2 u ∧ 7 ≤ u)

/-- The primes used in Steps 3, 4 and 6: a primitive prime of `p^{2nf}-1`, "s_0" (line 2061), has
index `2n`; the class `u*` is not empty; all primes of these classes divide `|S|`. -/
def H_primes : Prop :=
  ∀ (d : LieTypeIndex) (n : ℕ), InH d n →
    (∃ s : ℕ, s.Prime ∧ orderOf (d.characteristic : ZMod s) = 2 * n * d.fieldExponent ∧
      orderOf (d.fieldOrder : ZMod s) = 2 * n) ∧
    (∃ u : ℕ, u.Prime ∧ orderOf (d.fieldOrder : ZMod u) =
      Item4.uStar .BC d.characteristic d.fieldExponent n) ∧
    ∀ u : ℕ, HClass d n u → 5 ≤ u ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d

/-! ## Steps 3, 4, 5 -/

/-- **Step 3** (line 2029). "If p ∤ |K|, then no prime s of index 2n, and no prime of class u*,
divides |K|." From `Item4.lemmaF`, proved, and `Cl_p_elements`. -/
def H_3 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
        ∀ u : ℕ, HClass d.val n u → ¬ u ∣ Nat.card (solvableRadical G)

/-- **Step 4** (line 2037). "soc(Gbar) = T is nonabelian simple and T ≤ Gbar ≤ Aut(T)." Added, from
the same proof: the primes of class `u*` divide `|T|`. -/
def H_4 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA → ∀ (d : ValidLieTypeIndex) (n : ℕ),
    InH d.val n → ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
        TauCeti.IsAlmostSimple (Rbar G) ∧
          ∀ u : ℕ, u.Prime → orderOf (d.val.fieldOrder : ZMod u) =
            Item4.uStar .BC d.val.characteristic d.val.fieldExponent n → u ∣ Nat.card (Soc G)

/-- The basic inputs of Step 5 and of Supplement H′ (lines 2047, 2102-2103). "|S| <
q^{n²}·q^{n(n+1)} = q^{2n²+n} ≤ |P|^{2.25}"; "f n^2 ≥ 16"; and `|P| = q^{n²}`. The
same bounds are stated in `Item3.SuppH_basic`; the proof of `H_order` does not use it. -/
def H_order : Prop :=
  ∀ (d : LieTypeIndex) (n : ℕ), InH d n → topM d = n ^ 2 ∧
    lieOrder d < d.fieldOrder ^ (2 * n ^ 2 + n) ∧
    (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (2.25 : ℝ) ∧
    16 ≤ d.fieldExponent * topM d ∧
    rPart d.characteristic (lieOrder d) = d.fieldOrder ^ topM d

/-- **Step 5** (line 2045). "If p does not divide |K|, then T is of Lie type in characteristic p."
The second clause says the same for every name of `T` on the list. -/
def H_5 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
          (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
            ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
              d'.val.characteristic = d.val.characteristic

/-! ## Step 6. Identification -/

/-- **Step 6 (a)**, the group-theoretic part (line 2061). "A primitive prime s_0 of p^{2nf}-1 does
not divide |K| (Step 3) and has p ~/ s_0. If s_0 did not divide |T|, then by (4.0) … impossible."
Stated for every prime of index `2n`. From `Socle_dvd`. -/
def H_6a : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
          ∀ s : ℕ, s.Prime → orderOf (d.val.fieldOrder : ZMod s) = 2 * n → s ∣ Nat.card (Soc G)

/-- The numerical hypotheses of Step 6: `T` has the type `d'` of characteristic `p`, `|Gbar| = |T|
k` divides `|S|`, `k` divides `|Out T|`, `|Gbar|_p = q^{n²}`, and every prime of index `2n` divides
`|T|`. -/
def H6Hyp (d d' : LieTypeIndex) (n k : ℕ) : Prop :=
  InH d n ∧ d'.InStandardRange ∧ d'.characteristic = d.characteristic ∧ k ∣ lieOut d' ∧
    lieOrder d' * k ∣ lieOrder d ∧ d.fieldOrder ^ n ^ 2 ∣ lieOrder d' * k ∧
    ∀ s : ℕ, s.Prime → orderOf (d.fieldOrder : ZMod s) = 2 * n → s ∣ lieOrder d'

/-- **Step 6 (a), (b), (c)** (lines 2061-2067), for the numbers. "aE = 2nf"; "b = 0 and 2N/E = n",
in the form `aN = f n²`; `b = v_p(|Gbar:T|)`. -/
def H_6bc : Prop :=
  ∀ (d d' : LieTypeIndex) (n k : ℕ), H6Hyp d d' n k →
    topOne d' = 2 * n * d.fieldExponent ∧
      d'.fieldExponent * topM d' = d.fieldExponent * n ^ 2 ∧ ¬ d.characteristic ∣ k

/-- **Step 6 (d)** (lines 2069-2087), for the numbers. "So T is PSp(2n,q) or Omega_{2n+1}(q)." -/
def H_6 : Prop :=
  ∀ (d d' : LieTypeIndex) (n k : ℕ), H6Hyp d d' n k → LikeS d d'

/-! ## The Theorem -/

/-- **Main Theorem A of TEXT H** (line 2091). "Let n ≥ 4, q odd, S = PSp(2n,q) or Omega_{2n+1}(q),
and G in cl(S). If p does not divide |K|, then G is isomorphic to PSp(2n,q) or to Omega_{2n+1}(q).
In particular G is simple."

Difference: `G ∈ cl(S)` is weakened to `InOmega`. The case `p ∣ |K|` is Statement M, so there is no
statement about `Fam .M` here. -/
def Theorem_H : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (n : ℕ), InH d.val n →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
          ∃ d' : ValidLieTypeIndex, LikeS d.val d'.val ∧ Nonempty (G ≃* d'.Group)

end Kourovka.Blueprint
