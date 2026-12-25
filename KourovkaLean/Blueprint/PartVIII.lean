import KourovkaLean.Blueprint.PartIIIA

/-!
# Blueprint: Vol. II, Part VIII (`PSU_4(2)` and `PSU_3(3)`)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 1455-1495. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`: groups in `Type`, `cl(S)` is
  `Item4.InCl G S`, `K = solvableRadical G`, `Rbar G = G/K`, `Soc G = soc(G/K)`.
* `S` is the group with the index `twistedA 3 2` or `twistedA 2 3` of the list. The source works in
  `Sp_4(3)` for the first one. Here `PSU_4(2) = PSp_4(3)` is not used: `III_centralizers_A` for
  `twistedA 3 2` gives the same centralizer, because `-2` has order 4 modulo 5.
* Burnside's `p^a q^b` theorem is proved in TauCeti, so it is not an argument.
* `Fam .VIII` needs only `PSU_4(2)`; the list treats `PSU_3(3)` in the part `.T1`. Both groups are
  stated, as in the source.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `S` is `PSU_4(2)` or `PSU_3(3)` (line 1455). -/
def InVIII (d : LieTypeIndex) : Prop :=
  (∃ q, d = .twistedA 3 q ∧ q.card = 2) ∨ ∃ q, d = .twistedA 2 q ∧ q.card = 3

/-- "(S,u) be (PSU_4(2),5) or (PSU_3(3),7)" (line 1467). `0` for the other groups. -/
def viiiU : LieTypeIndex → ℕ
  | .twistedA n _ => if n = 3 then 5 else if n = 2 then 7 else 0
  | _ => 0

/-- **Lemma VIII.1** (line 1467), the orders. "The orders are |PSU_4(2)| = 25920 = 2^6.3^4.5 and
|PSU_3(3)| = 6048 = 2^5.3^3.7." A statement about the numbers `lieOrder d`. -/
def VIII_order : Prop :=
  ∀ q : PrimePower,
    (q.card = 2 → lieOrder (.twistedA 3 q) = 25920) ∧
    (q.card = 3 → lieOrder (.twistedA 2 q) = 6048) ∧
    25920 = 2 ^ 6 * 3 ^ 4 * 5 ∧ 6048 = 2 ^ 5 * 3 ^ 3 * 7

/-- **Lemma VIII.1** (line 1467). "Let (S,u) be (PSU_4(2),5) or (PSU_3(3),7). Then |S|_u = u and
|C_S(y)| = u for every y in S of order u." -/
def VIII_1 : Prop :=
  Ext_Orders → ∀ d : ValidLieTypeIndex, InVIII d.val →
    (viiiU d.val).Prime ∧ rPart (viiiU d.val) (Nat.card d.Group) = viiiU d.val ∧
    ∀ y : d.Group, orderOf y = viiiU d.val → Nat.card (centralizer {y}) = viiiU d.val

/-- **Lemma VIII.2**, the groups of Lie type (lines 1474-1476), as a statement about orders. `A 1 q`
is `PSL_2(q)`. In (a) the indices are those of `A_5 = PSL_2(4) = PSL_2(5)`, `A_6 = PSL_2(9)`,
`PSU_4(2) = PSp_4(3)`, in (b) those of `PSL_2(7) = PSL_3(2)`, `PSL_2(8)`, `PSU_3(3)`.

Difference: the derived groups `Sp_4(2)'`, `G_2(2)'`, `2G2(3)'` are not in the standard range, so
they do not occur under these names. The Tits group is included. -/
def VIII_2_num : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange →
    (lieOrder d ∣ 25920 →
      (∃ q, d = .A 1 q ∧ (q.card = 4 ∨ q.card = 5 ∨ q.card = 9)) ∨
      (∃ q, d = .twistedA 3 q ∧ q.card = 2) ∨ ∃ q, d = .B 2 q ∧ q.card = 3) ∧
    (lieOrder d ∣ 6048 →
      (∃ q, d = .A 1 q ∧ (q.card = 7 ∨ q.card = 8)) ∨ (∃ q, d = .A 2 q ∧ q.card = 2) ∨
        ∃ q, d = .twistedA 2 q ∧ q.card = 3)

/-- **Lemma VIII.2** (line 1472). "(a) A nonabelian simple group whose order divides 2^6.3^4.5 is
A_5, A_6 or PSU_4(2). (b) A nonabelian simple group whose order divides 2^5.3^3.7 is PSL_2(7),
PSL_2(8) or PSU_3(3)." The groups of Lie type are given by their indices on the list. -/
def VIII_2 : Prop :=
  Ext_CFSG → Ext_Orders → ∀ (T : Type) [Group T], NonabSimple T →
    (Nat.card T ∣ 25920 →
      Nonempty (T ≃* alternatingGroup (Fin 5)) ∨ Nonempty (T ≃* alternatingGroup (Fin 6)) ∨
        ∃ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .twistedA 3 q ∧ q.card = 2 ∧
          Nonempty (T ≃* d.Group)) ∧
    (Nat.card T ∣ 6048 →
      ∃ (d : ValidLieTypeIndex) (q : PrimePower),
        (d.val = .A 1 q ∧ (q.card = 7 ∨ q.card = 8) ∨ d.val = .twistedA 2 q ∧ q.card = 3) ∧
          Nonempty (T ≃* d.Group))

/-- **Theorem VIII, steps (2), (3) and the first half of (4)** (lines 1484-1490). "(2) G is not
solvable." "(3) u does not divide |K|." "(4) … there is only one factor T = soc(G/K) … So T <= G/K
<= Aut(T)", and u divides |T|.

Step (1) is `III_L5`. The source uses Burnside in (4), so `Ext_CA` (that is, `III_L4`) is not
needed. `III_L3` does not apply: `|S|_2 = 64 = 4E^2` for `PSU_4(2)`. -/
def VIII_reduction : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InVIII d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ Group.IsSolvable G ∧ ¬ viiiU d.val ∣ Nat.card (solvableRadical G) ∧
        TauCeti.IsAlmostSimple (Rbar G) ∧ viiiU d.val ∣ Nat.card (Soc G)

/-- **Theorem VIII, step (4)** (line 1490). "By (1) and (3), |K| = 2^a 3^b with 4 | a, 4 | b for S =
PSU_4(2), and with 3 | a, 6 | b for S = PSU_3(3)." -/
def VIII_K : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InVIII d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∃ a b : ℕ, Nat.card (solvableRadical G) = 2 ^ a * 3 ^ b ∧
        (viiiU d.val = 5 → 4 ∣ a ∧ 4 ∣ b) ∧ (viiiU d.val = 7 → 3 ∣ a ∧ 6 ∣ b)

/-- **Theorem VIII** (line 1478). "If S = PSU_4(2) or S = PSU_3(3), every G in cl(S) is isomorphic
to S." `Ext_Out` gives "|Out(T)| = 2, 4, 2, 3 for T = A_5, A_6, PSL_2(7), PSL_2(8)" (line 1464). -/
def Theorem_VIII : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → ∀ d : ValidLieTypeIndex, InVIII d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group → Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `VIII`. -/
def VIII_Fam : Prop := Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Fam .VIII

end Kourovka.Blueprint
