import KourovkaLean.Blueprint.PartIV

/-!
# Blueprint: Vol. II, Part V (`F4`, `E6`, `2E6`, `E7`, `E8` in characteristic 2)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 1018-1197. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean` and `PartIII.lean`: `K = solvableRadical G`,
  `Rbar G = G/K`, `Soc G = T`. `L1`-`L8` are `III_L1` to `III_L8`.
* `q = d.fieldOrder = 2^f`, `f = d.fieldExponent`, `d` of the source is `diagNumber d`, `N` is `topM
  d`. `(h1,h2)` of V.5 is `topIndex d`, and `X`, `Y` are `topOne d`, `topTwo d`.
* `u1`, `u2` are any primes with `ord_u(q) = e1`, `e2` (`IsV1`, `IsV2`). The source chooses
  primitive prime divisors of `2^{ef}-1`; they exist by `V_primes`.
* The structure of `C_X(x)` (roots, `Z(C)°`, steps (2) to (4) of the proof of Lemma A′) is not on
  the external list. It is replaced by the count of `F`-stable maximal tori (`IV_torus_sum`). (Stab)
  is not used in this form; what remains of (4) and (5) is `V_torus_order`, a statement on tori.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName fixedSubgroup)

/-! ## V.0, V.1. The primes `u1`, `u2` -/

/-- "S one of F4(q), E6(q), 2E6(q), E7(q), E8(q)", `q = 2^f`, `f >= 1` (line 1020). -/
def InV : LieTypeIndex → Prop
  | .F4 q | .E6 q | .twistedE6 q | .E7 q | .E8 q => q.p = 2
  | _ => False

/-- "(e1,e2) = (12,8), (9,12), (18,12), (18,7), (30,24) for F4, E6, 2E6, E7, E8" (line 1043). -/
def vIndex : LieTypeIndex → ℕ × ℕ
  | .F4 _ => (12, 8)
  | .E6 _ => (9, 12)
  | .twistedE6 _ => (18, 12)
  | .E7 _ => (18, 7)
  | .E8 _ => (30, 24)
  | _ => (0, 0)

/-- `u` can serve as `u1`: `ord_u(q) = e1` (line 1044). -/
def IsV1 (d : LieTypeIndex) (u : ℕ) : Prop :=
  u.Prime ∧ (vIndex d).1 ≠ 0 ∧ orderOf (d.fieldOrder : ZMod u) = (vIndex d).1

/-- `u` can serve as `u2`: `ord_u(q) = e2`. -/
def IsV2 (d : LieTypeIndex) (u : ℕ) : Prop :=
  u.Prime ∧ (vIndex d).2 ≠ 0 ∧ orderOf (d.fieldOrder : ZMod u) = (vIndex d).2

/-- **Choice of e, u** (lines 1043-1045). "let u = u1, u2 be a primitive prime divisor of 2^{ef} -
1. It exists since ef >= 7. Then ord_u(q) = e and u = 1 mod ef. … So u >= 13 always." Also "2, u1,
u2 divide |G| = |S|" (line 1110), and the numbers of V.3 (lines 1111, 1116): "|S|_2 = 2^{Nf}" and
"lcm(e1,e2) = 24, 36, 36, 126, 120", which is at least `N`. -/
def V_primes : Prop :=
  Ext_Zsigmondy → ∀ d : LieTypeIndex, InV d →
    (∃ u₁ u₂ : ℕ, IsV1 d u₁ ∧ IsV2 d u₂ ∧
      orderOf (2 : ZMod u₁) = (vIndex d).1 * d.fieldExponent ∧
      orderOf (2 : ZMod u₂) = (vIndex d).2 * d.fieldExponent) ∧
    (∀ u : ℕ, IsV1 d u ∨ IsV2 d u → 13 ≤ u ∧ u ∣ lieOrder d) ∧
    rPart 2 (lieOrder d) = 2 ^ (topM d * d.fieldExponent) ∧ 24 ≤ topM d ∧
    topM d ≤ Nat.lcm (vIndex d).1 (vIndex d).2

/-! ## V.1. Lemma A′ -/

/-- `P(q)` for `e1`, `e2` in the table of Lemma A′ (lines 1050-1056). For `E6`, `2E6` and `e2 = 12`
the source has "Phi12 * g, g a product of Phi_i with i in {1,2,3,4,6}". Here `g = Φ3`, resp. `Φ6`:
the only elements of W(E6) with an eigenvalue of order 12 are the Coxeter elements, with
characteristic polynomial `Φ3 Φ12`, and for `2E6` one takes the negative. -/
noncomputable def vTorus : LieTypeIndex → ℕ × ℕ
  | .F4 q => (cycVal 12 q.card, cycVal 8 q.card)
  | .E6 q => (cycVal 9 q.card, cycVal 12 q.card * cycVal 3 q.card)
  | .twistedE6 q => (cycVal 18 q.card, cycVal 12 q.card * cycVal 6 q.card)
  | .E7 q => (cycVal 18 q.card * cycVal 2 q.card, cycVal 7 q.card * cycVal 1 q.card)
  | .E8 q => (cycVal 30 q.card, cycVal 24 q.card)
  | _ => (0, 0)

/-- The tori `Y` of Lemma A′: "|Y^F| = P(q), where P is the characteristic polynomial of phi" (lines
1047-1056), for every `F`-stable maximal torus `Y` such that `u` divides `|Y^F|`.

For `F4`, `E8` and for `e1` in `E6`, `2E6` this is `IV_torus_order` and `φ(e) = n`. For `e2 = 12` in
`E6`, `2E6` and for `E7` it uses that `F` acts on `X(Y)` as `q w` with `w ∈ W`, resp. `-w ∈ W` for
`2E6` (line 1037). That fact is not on the external list. It is proved,
without any assumption, from the weights of the split torus in TauCeti's representations of
degree 27, 54 = 27 + 27* and 56: an element of `N(T₀)` permutes these weights. For `2E6` the two
summands of the representation are preserved, so the first 27 weights are permuted, and `F` acts on
`T₀` as `q` times the diagram permutation `γ`, with `-γ ∈ W(E6)`. The rest is a finite computation: `w
∈ W(E6)` with `Φ12` has `Φ12 Φ3`; `w ∈ W(E7)` with `Φ18`, `Φ7` has `Φ18 Φ2`, `Φ7 Φ1`. See
`DECISIONS.md`.

Difference: `q` may be odd (TEXT G). -/
def V_torus_order : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, ∀ T : Subgroup d.AmbientGroup, StableTorus d T → ∀ u : ℕ,
      u ∣ Nat.card (ambientFixed d T) →
        (IsV1 d.val u → Nat.card (ambientFixed d T) = (vTorus d.val).1) ∧
        (IsV2 d.val u → Nat.card (ambientFixed d T) = (vTorus d.val).2)

/-- **Lemma A′** (lines 1047-1056). "Let x in S have order u = u_i, and e = e_i. Then a preimage x~
of order u in X^F has C := C_X(x~) = Y, a maximal torus, C_S(x) = Y^F/Z, and |Y^F| = P(q)."

Differences: only the order, `|C_S(x)| d = P(q)`, and that `C_S(x)` is abelian. The proof is
`IV_torus_sum` with `V_torus_order`: `P(q)` is odd, so `C` has one `F`-stable maximal torus. -/
def V_LemmaA' : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InV d.val → ∀ (u : ℕ) (x : d.Group), orderOf x = u →
      (IsV1 d.val u → Nat.card (centralizer {x}) * diagNumber d.val = (vTorus d.val).1) ∧
      (IsV2 d.val u → Nat.card (centralizer {x}) * diagNumber d.val = (vTorus d.val).2) ∧
      (IsV1 d.val u ∨ IsV2 d.val u →
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a)

/-- The arithmetic of the **Corollaries** (lines 1099-1106). "All Phi_i(q) are odd"; `u2 ∤ P_1(q)`;
and no prime divides both `P_1(q)/d` and `P_2(q)/d`. `d` divides `P_i(q)`. -/
def V_cor_num : Prop :=
  ∀ d : LieTypeIndex, InV d →
    Odd (vTorus d).1 ∧ Odd (vTorus d).2 ∧
    diagNumber d ∣ (vTorus d).1 ∧ diagNumber d ∣ (vTorus d).2 ∧
    ((vTorus d).1 / diagNumber d).Coprime ((vTorus d).2 / diagNumber d)

/-- **Corollaries (i), (ii)** (lines 1099-1106). "(i) … |C_S(x)| is odd and u_i is not adjacent to
2." `u1 ≁ u2`. "(ii) No prime r is adjacent to both u1 and u2." This is all that V.2 to V.5 use of
V.1. -/
def V_adjacency : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InV d.val →
      (∀ u, IsV1 d.val u ∨ IsV2 d.val u → Nonadjacent d.Group 2 u) ∧
      ∀ u₁ u₂, IsV1 d.val u₁ → IsV2 d.val u₂ →
        u₁ ≠ u₂ ∧ Nonadjacent d.Group u₁ u₂ ∧ NoCommonNbr d.Group u₁ u₂

/-! ## V.2, V.3. Steps B and C -/

/-- "So |S|_2 > 4E^2" (line 1111), `E` the exponent of a Sylow 2-subgroup.

Difference: the source uses modules of dimension 26, 27, 27, 56, 248. TauCeti's representations for
`F4`, `2E6`, `E8` are of degree 52, 54, 248; `4·64² = 2^14 < 2^24` is still enough. -/
def V_twoExponent : Prop :=
  Ext_Orders → ∀ d : ValidLieTypeIndex, InV d.val →
    ∀ P : Sylow 2 d.Group, 4 * Monoid.exponent P ^ 2 < Nat.card P

/-- **Step B** (lines 1108-1112). "G is nonsolvable, u_i does not divide |K|, the socle is simple":
"T = soc(G/K) is nonabelian simple, T <= G/K <= Aut T, and u1 u2 | |T|." -/
def V_stepB : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo → Ext_CA →
    ∀ d : ValidLieTypeIndex, InV d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ Group.IsSolvable G ∧ TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u, IsV1 d.val u ∨ IsV2 d.val u →
          ¬ u ∣ Nat.card (solvableRadical G) ∧ u ∣ Nat.card (Soc G)

/-- **Step C** (lines 1114-1116). "|K| is odd." -/
def V_stepC : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo → Ext_CA →
    ∀ d : ValidLieTypeIndex, InV d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ 2 ∣ Nat.card (solvableRadical G)

/-! ## V.4. Step D -/

/-- **The claim of Step D** (line 1120). "|S|_r^{1.58} < |S|_2 for every odd prime r." -/
def V_4_claim : Prop :=
  ∀ d : LieTypeIndex, InV d → ∀ r : ℕ, r.Prime → r ≠ 2 →
    (rPart r (lieOrder d) : ℝ) ^ (1.58 : ℝ) < rPart 2 (lieOrder d)

/-- "By L6, |GL_k(r)|_2 <= r^{1.58k} <= |S|_r^{1.58} < |S|_2 whenever r^k <= |S|_r" (line 1136), the
numerical hypothesis of L8. -/
def V_4_GL : Prop :=
  ∀ d : LieTypeIndex, InV d → ∀ r k : ℕ, r.Prime → r ≠ 2 → 1 ≤ k → r ^ k ≤ rPart r (lieOrder d) →
    rPart 2 (Nat.card (GL (Fin k) (ZMod r))) < rPart 2 (lieOrder d)

/-- **Step D** (lines 1118-1136). "K = 1." Then `T <= G <= Aut T`, and `u1 u2 | |T|`. -/
def V_stepD : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo → Ext_CA →
    ∀ d : ValidLieTypeIndex, InV d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      solvableRadical G = ⊥ ∧ TauCeti.IsAlmostSimple G ∧
        ∀ u, IsV1 d.val u ∨ IsV2 d.val u → u ∣ Nat.card (Subgroup.socle G)

/-! ## V.5. Step E -/

/-- `T` is not alternating, sporadic, the Tits group, or of odd characteristic (lines 1140-1146).
"Suppose G != T."

Differences: `X` is `G`; of the source's hypotheses `|G| = |S|`, `T ≤ G ≤ Aut T`, `G ≠ T` are used,
and `G ≠ T` is "`X` is not simple". By `Ext_CFSG` the conclusion is what remains of the list. The
coincidences `A_5`, `A_6`, `A_8`, `PSL_2(7)`, `PSU_3(3)` with groups in characteristic 2 are not of
the form `d'` with characteristic 2; they are excluded here, as in the source. -/
def V_5_kind : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → ∀ d : LieTypeIndex, InV d →
    ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X → Nat.card X = lieOrder d →
      ¬ IsSimpleGroup X → ∃ d' : ValidLieTypeIndex, d'.val.characteristic = 2 ∧ d'.val ≠ .tits ∧
        Nonempty (Subgroup.socle X ≃* d'.Group)

/-- **A1 = X and A2 = Y** (lines 1148-1154), for `T` of characteristic 2.

Differences: a statement about the numbers. `|S| = |T| k` with `k = |G/T|` dividing `|Out T|`, and
`u1`, `u2` divide `|T|`. That the orders of 2 modulo the primes of `|S|` divide `X` or are at most
`Y`, and that primes with the orders `A1`, `A2` divide `|T|`, is `III_table`. -/
def V_5_top : Prop :=
  Ext_Zsigmondy → ∀ d d' : LieTypeIndex, InV d → d'.Valid → d'.characteristic = 2 → d' ≠ .tits →
    ∀ k : ℕ, lieOrder d = lieOrder d' * k → k ∣ lieOut d' →
      (∀ u, IsV1 d u ∨ IsV2 d u → u ∣ lieOrder d') →
        topOne d' = topOne d ∧ topTwo d' = topTwo d

/-- **The table and Test Z** (lines 1156-1195). "So h2(T)/h1(T) = h2/h1 … and a = X/h1(T)." The
2-parts exclude all rows but five, "order" and "Test Z" exclude four of these, and "Same type as S:
then a = f, |T| = |S|".

Difference: the conclusion is `d' = d`; "the prime power with exponent `a = f`" is the same `q`. -/
def V_5_table : Prop :=
  Ext_Zsigmondy → ∀ d d' : LieTypeIndex, InV d → d'.Valid → d'.characteristic = 2 → d' ≠ .tits →
    topOne d' = topOne d → topTwo d' = topTwo d →
      ∀ k : ℕ, lieOrder d = lieOrder d' * k → k ∣ lieOut d' → d' = d

/-- **Step E** (lines 1138-1197). "G = T … is simple." -/
def V_stepE : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Zsigmondy → ∀ d : LieTypeIndex, InV d →
    ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X → Nat.card X = lieOrder d →
      (∀ u, IsV1 d u ∨ IsV2 d u → u ∣ Nat.card (Subgroup.socle X)) → IsSimpleGroup X

/-! ## The Theorem -/

/-- **Theorem of Part V** (line 1020). "Let q = 2^f, f >= 1, and let S be one of F4(q), E6(q),
2E6(q), E7(q), E8(q). Then every G in cl(S) is simple." The result for the Main Theorem: the family
`V`. -/
def V_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Quasisimple → Ext_LangSteinberg →
    Ext_UnipotentCount → Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder →
    Ext_ConnectedCentralizers → Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo →
    Ext_CA → Fam .V

end Kourovka.Blueprint
