import KourovkaLean.Blueprint.LinksOdd

/-!
# Blueprint: Vol. I, TEXT F (`PΩ⁻_{2n}(q)`, `n ≥ 4`; `PΩ⁺_{2n}(q)`, `n ≥ 5`; `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 1693-1745. Statements only.

Cases: (A) `twistedD n q`, `n ≥ 4`; (B) `D n q`, `n ≥ 5` odd; (C) `D n q`, `n ≥ 6` even, where `p ∤
|K|` is a hypothesis.

Common differences:
* The common differences of `Blueprint/LinksOdd.lean`; as in TEXT C only `InOmega` is assumed.
* `π₁ ∪ π₂` is the set of the primes `u` with `IsU1 d u` or `IsU2 d u`. `ordOne d`, `ordTwo d` are
  the numbers `k₁`, `k₂` of the source in the cases (A) and (C), and `k₂`, `k₁` in the case (B).
* `M = n(n-1)` is `topM d`, `O f` is `topOne d`, `aE` is `topOne d'`, `N` is `topM d'`.
* Lemmas 1 and 2 are those of TEXT C. (1.1) is `Cl_centralizer`, the bound for the order of
  p-elements in (4.1) is `Cl_p_elements`. (4.0) and 5.1 to 5.3 of TEXT C are `C_40` and `C_51` to
  `C_53`, used as they are, because `fM ≥ 12` and `|S| < |P|^{7/3}`. (6.3) and (6.4) are parts of
  the proof of `F_51`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- The cases (A) and (B): `S = PΩ⁻_{2n}(q)`, `n ≥ 4`, or `S = PΩ⁺_{2n}(q)`, `n ≥ 5` odd (lines
1698, 1699). -/
def InFAB (d : LieTypeIndex) : Prop :=
  ∃ (n : ℕ) (q : PrimePower), q.p ≠ 2 ∧
    (d = .twistedD n q ∧ 4 ≤ n ∨ d = .D n q ∧ 5 ≤ n ∧ Odd n)

/-- The case (C): `S = PΩ⁺_{2n}(q)`, `n ≥ 6` even (line 1700). -/
def InFC (d : LieTypeIndex) : Prop :=
  ∃ (n : ℕ) (q : PrimePower), q.p ≠ 2 ∧ d = .D n q ∧ 6 ≤ n ∧ Even n

/-- All cases of TEXT F. -/
def InF (d : LieTypeIndex) : Prop := InFAB d ∨ InFC d

/-! ## Step 1. Two tori -/

/-- "Here k_1, k_2 ≥ 5, so by (E2) there are primitive prime divisors s of p^{k_1 f} - 1 and t of
p^{k_2 f} - 1. … Every prime in π_1 ∪ π_2 is … ≥ 7" (line 1711). Added: they divide `|S|`. -/
def F_primes : Prop :=
  ∀ d : LieTypeIndex, InF d → 5 ≤ ordOne d ∧ 5 ≤ ordTwo d ∧
    (∃ s, IsU1 d s ∧ orderOf (d.characteristic : ZMod s) = ordOne d * d.fieldExponent) ∧
    (∃ t, IsU2 d t ∧ orderOf (d.characteristic : ZMod t) = ordTwo d * d.fieldExponent) ∧
    ∀ u, IsU1 d u ∨ IsU2 d u → 7 ≤ u ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d

/-- The orders `A`, `B` (lines 1708-1710), for `e = ordOne d`, `ordTwo d`: "A = (q^n+1)/d", "B =
(q^{n-1}+1)(q-1)/d" in the case (A), and the analogues in (B) and (C). -/
def torO (d : LieTypeIndex) (e : ℕ) : ℕ := centOdd d e / diagNumber d

/-- **(1.2)** (line 1716). "gcd(A, B) = 1." With "AB is prime to p" from (1.3) (line 1719), and the
divisibility by `d`. -/
def F_12 : Prop :=
  ∀ d : LieTypeIndex, InF d →
    diagNumber d ∣ centOdd d (ordOne d) ∧ diagNumber d ∣ centOdd d (ordTwo d) ∧
    (torO d (ordOne d)).Coprime (torO d (ordTwo d)) ∧
    ¬ d.characteristic ∣ torO d (ordOne d) * torO d (ordTwo d)

/-- **(1.3)** (line 1719). "(a) p, s, t are pairwise nonadjacent for s ∈ π_1, t ∈ π_2 …. (b) Every
prime r ∉ π_1 ∪ π_2 is nonadjacent to all of π_1 or to all of π_2; in particular, by the 2-part
computation, 2 is." From `Cl_centralizer`, `Cl_two` and `F_12`. -/
def F_13 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InF d.val →
    (∀ s t : ℕ, IsU1 d.val s → IsU2 d.val t →
      s ≠ t ∧ Nonadjacent d.Group d.val.characteristic s ∧
        Nonadjacent d.Group d.val.characteristic t ∧ Nonadjacent d.Group s t) ∧
    ∀ r : ℕ, r.Prime → ¬ IsU1 d.val r → ¬ IsU2 d.val r →
      (∀ s, IsU1 d.val s → Nonadjacent d.Group r s) ∨
        ∀ t, IsU2 d.val t → Nonadjacent d.Group r t

/-! ## Step 3 -/

/-- **Step 3** (lines 1724-1725). "p ∤ |K| in (A), (B)." In (C) the two tori give only `2(n-1)f ≤
fM` (line 1745), so this case is not included. -/
def F_3 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InFAB d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)

/-! ## Step 4. From `p ∤ |K|`, all cases -/

/-- **(4.1)** (line 1728). "No u ∈ π_1 ∪ π_2 divides |K|." From `Item4.lemmaF`, proved, and
`Cl_p_elements`. -/
def F_41 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InF d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
        ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → ¬ u ∣ Nat.card (solvableRadical G)

/-- **(4.2)** (line 1729). "Ḡ has a unique minimal normal subgroup T, simple, T ≤ Ḡ ≤ Aut(T): as in
TEXT C (4.0)-(4.1), using the class π_u with 2 ≁ u from (1.3b), u ≥ 7." Added, from the same proof:
these `u` divide `|T|`. -/
def F_42 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA → ∀ d : ValidLieTypeIndex, InF d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
        TauCeti.IsAlmostSimple (Rbar G) ∧
          ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → Nonadjacent d.Group 2 u → u ∣ Nat.card (Soc G)

/-- The numerical facts (i) and (ii) of **(4.3)** (line 1730). "|S| < q^{2M+n} = |P|^{2+1/(n-1)} ≤
|P|^{7/3}"; "fM = n(n-1)f ≥ 12"; and `|P| = q^M`. -/
def F_order : Prop :=
  ∀ d : LieTypeIndex, InF d →
    (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (7 / 3 : ℝ) ∧
      12 ≤ d.fieldExponent * topM d ∧
      rPart d.characteristic (lieOrder d) = d.fieldOrder ^ topM d

/-- **(4.3)** (line 1730). "T is of Lie type in characteristic p." The second clause says the same
for every name of `T` on the list. -/
def F_43 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → ∀ d : ValidLieTypeIndex, InF d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
          (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
            ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
              d'.val.characteristic = d.val.characteristic

/-! ## Step 5. Identification -/

/-- "(6.1) primes of π_1 ∪ π_2 divide |T| (proof as there, using p ≁ v)" (line 1733). From
`Socle_dvd`. -/
def F_61 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InF d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) →
          ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → u ∣ Nat.card (Soc G)

/-- The numerical hypotheses of Step 5, as `C6Hyp` in `Blueprint/TextC.lean`: `T` has the type `d'`
of characteristic `p`, `|Ḡ| = |T| k` divides `|S|`, `k` divides `|Out T|`, `|Ḡ|_p = q^M`, and (6.1).
-/
def F5Hyp (d d' : LieTypeIndex) (k : ℕ) : Prop :=
  InF d ∧ d'.InStandardRange ∧ d'.characteristic = d.characteristic ∧ k ∣ lieOut d' ∧
    lieOrder d' * k ∣ lieOrder d ∧ d.fieldOrder ^ topM d ∣ lieOrder d' * k ∧
    ∀ u : ℕ, IsU1 d u ∨ IsU2 d u → u ∣ lieOrder d'

/-- **(5.1), (5.2)** (lines 1735-1736). "aE = Of." "b = 0 and 2N/E =: m_0 …, m_0 = n-1 in (A), m_0 =
n in (B), (C)", in the form `aN = fM`; `p^b = |Ḡ:T|_p`. -/
def F_51 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), F5Hyp d d' k →
    topOne d' = topOne d ∧ d'.fieldExponent * topM d' = d.fieldExponent * topM d ∧
      ¬ d.characteristic ∣ k

/-- **(5.3) with the lists (A), (B), (C)** (lines 1737-1740), for the numbers: "T ≅ S". The type
`PSL(n, q²)` in (A) is excluded by `|T| ≤ |S|`. -/
def F_5 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), F5Hyp d d' k → d' = d

/-! ## The Theorem -/

/-- **TEXT F, (A), (B)** (lines 1698-1699). "S = PΩ_{2n}^-(q), n ≥ 4, all odd q: G ∈ cl(S) implies G
≅ S." "S = PΩ_{2n}^+(q), n odd ≥ 5, all odd q: G ≅ S." -/
def Theorem_F_AB : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InFAB d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group → Nonempty (G ≃* d.Group)

/-- **TEXT F, (C)** (line 1700). "S = PΩ_{2n}^+(q), n even ≥ 6: PROVED that G ≅ S *provided p ∤
|K|*." -/
def Theorem_F_C : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InFC d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) → Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `F`. -/
def F_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Fam .F

end Kourovka.Blueprint
