import KourovkaLean.Blueprint.PartV
import KourovkaLean.Blueprint.LinksOdd

/-!
# Blueprint: Vol. I, TEXT G (`F4(q)`, `E6(q)`, `2E6(q)`, `E7(q)`, `E8(q)`, `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 1750-1968. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`, `TextB.lean` and `PartV.lean`. `K =
  solvableRadical G`, `Ḡ = Rbar G`, `T = Soc G`; `q = d.fieldOrder = p^f`, `M = topM d`, `L` is
  `d.dynkinType.rank`, `z = diagNumber d`, `|S|_p = q^M` is `Lie_charPart`.
* The structure of `C = C_G(x̂)` (its roots, simple roots, and how `F` permutes them), used in the
  proof of Lemma A (lines 1797-1809), is not on the external list. It is replaced by the count of
  `F`-stable maximal tori (`IV_torus_sum`): all tori that contain `x̂` have one order `P(q)`, prime
  to `p`, so `|C^F| = P(q)·(|C^F|_p)²`, hence `|C^F|_p = 1` and `|C^F| = P(q)`. That `P(q)` may be
  even does not matter. What remains of (X6)-(X8) is `G_torus_order`, a statement on tori.
* Lemma 1 (line 1820) is `III_L2` and Lemma 2 (line 1826) is `volI_textI_lemma2`, both proved.
  Lemma 3 (line 1856) is `C_40` of TEXT C.
* The numbers of section 5 are those of TEXT C (`C_51`, `C_52`, `C_53`, `C_53_low`), with 2.4 for
  the exponent `13/6`. Zsigmondy's theorem is proved in `Lib/Zsigmondy.lean` for the exponents used.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ## 0. Notation and numbers -/

/-- "S one of F4(q), E6(q), 2E6(q), E7(q), E8(q)", `q` odd (line 1754). -/
def InG : LieTypeIndex → Prop
  | .F4 q | .E6 q | .twistedE6 q | .E7 q | .E8 q => q.p ≠ 2
  | _ => False

/-- The set `𝓒` in the table (lines 1773-1779). -/
def gClass : LieTypeIndex → Finset ℕ
  | .F4 _ => {12, 8}
  | .E6 _ => {12, 9}
  | .twistedE6 _ => {18, 12}
  | .E7 _ => {18, 14, 9, 7}
  | .E8 _ => {30, 24, 20, 15}
  | _ => ∅

/-- "The prime r is in class e (e ∈ 𝓒) if ord_r(q) = e" (line 1783). -/
def InClass (d : LieTypeIndex) (e r : ℕ) : Prop :=
  e ∈ gClass d ∧ r.Prime ∧ orderOf (d.fieldOrder : ZMod r) = e

/-- "a primitive prime of p^{ef}-1 is in class e. Every class prime satisfies r ≥ e+1 ≥ 8" (line
1783). Added: class primes are not `p` and divide `|S|`; `|𝓒| ≥ 2`. -/
def G_primes : Prop :=
  ∀ d : LieTypeIndex, InG d → 2 ≤ (gClass d).card ∧
    (∀ e ∈ gClass d, ∃ r : ℕ, InClass d e r ∧
      orderOf (d.characteristic : ZMod r) = e * d.fieldExponent) ∧
    ∀ e r : ℕ, InClass d e r → e + 1 ≤ r ∧ 8 ≤ e + 1 ∧ r ≠ d.characteristic ∧ r ∣ lieOrder d

/-- **(0.1)** (line 1787). "|S| < q^{2M+L} ≤ (q^M)^{13/6} … And L/M ≤ 1/6." The second inequality is
`6L ≤ M`. Added: "fM ≥ 24" (line 1865). -/
def G_01 : Prop :=
  ∀ d : LieTypeIndex, InG d → lieOrder d < d.fieldOrder ^ (2 * topM d + d.dynkinType.rank) ∧
    6 * d.dynkinType.rank ≤ topM d ∧ 24 ≤ d.fieldExponent * topM d

/-- **(0.2)** (line 1789). "Let p^k be the least power of p with p^k ≥ D. Then p-elements of S …
have order ≤ p^k, and p^{k-1} < D ≤ 248."

Differences: `D = 248` for all five families; the texts use only `p^{k-1} < 248`, and TauCeti's
representations for `F4`, `2E6` have degree 52, 54 instead of 26, 27. Only for `S`; for a section of
`G` this follows by `III_L1`. -/
def G_02 : Prop :=
  ∀ d : ValidLieTypeIndex, InG d.val →
    (∀ x : d.Group, IsPiElt {d.val.characteristic} x →
      orderOf x ∣ d.val.characteristic ^ Nat.clog d.val.characteristic 248) ∧
    d.val.characteristic ^ (Nat.clog d.val.characteristic 248 - 1) < 248

/-! ## 1. The torus classes -/

/-- `χ(q)` of Lemma A, the order of the `F`-stable maximal tori of `X^F` with a class-`e` prime in
their order. "For S = E7 it is Φ_eΦ_2 if e ∈ {18,14}, and Φ_eΦ_1 if e ∈ {9,7}" (line 1795); it is
`Φ_e` if `φ(e) = L`.

Difference: for `E6`, `2E6` and `e = 12` the source leaves the second factor open; it is `Φ3`, resp.
`Φ6`, as in `vTorus`. -/
noncomputable def gTorus : LieTypeIndex → ℕ → ℕ
  | .F4 q, e | .E8 q, e => cycVal e q.card
  | .E6 q, e => if e = 12 then cycVal 12 q.card * cycVal 3 q.card else cycVal e q.card
  | .twistedE6 q, e => if e = 12 then cycVal 12 q.card * cycVal 6 q.card else cycVal e q.card
  | .E7 q, e => cycVal e q.card * cycVal (if Even e then 2 else 1) q.card
  | _, _ => 0

/-- **The tori of Lemma A**: "Φ_e divides χ_w. (†)" (line 1799) and the **Claim** for `E7` (line
1807): "g = x+1 if e is even, and g = x-1 if e is odd", for every `F`-stable maximal torus `T`.

For `φ(e) = L` (`F4`, `E8`, and `e = 9`, `18` in `E6`, `2E6`) it is `IV_torus_order`. For `e = 12`
in `E6`, `2E6` and `e = 18`, `7` in `E7` it is `V_torus_order`. New are `e = 14`, `9` in `E7`: `F`
acts on the weights as `q w`, and `w`, `-w` both permute the 56 weights ("As -1 ∈ W(E7), replacing
w by -w reduces the claim"), so `Φ14 Φ1`, `Φ9 Φ2` for `w` would be `Φ7 Φ2`, `Φ18 Φ1` for `-w`. This
needs the lemma on weights inside the proof of `V_torus_order`, not only its statement. -/
def G_torus_order : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ T : Subgroup d.AmbientGroup, StableTorus d T →
      ∀ e r : ℕ, InClass d.val e r → r ∣ Nat.card (ambientFixed d T) →
        Nat.card (ambientFixed d T) = gTorus d.val e

/-- **Lemma A** (line 1795). "Let x ∈ S have prime order r in class e. Then C_S(x) has order
χ(q)/z".

Differences: `|C_S(x)| z = χ(q)`; "So C = T is a torus" (line 1809) is "`C_S(x)` is abelian". The
proof is `IV_torus_sum` with `G_torus_order`, see the header. -/
def G_A : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (e r : ℕ) (x : d.Group), InClass d.val e r →
      orderOf x = r → Nat.card (centralizer {x}) * diagNumber d.val = gTorus d.val e ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a

/-- `e*` of Corollary B (c) (line 1814): "e* = 12 (F4), 9 (E6), 18 (2E6), 30 (E8), and for E7, e* =
18 if q ≡ 1 (mod 4), e* = 9 if q ≡ 3 (mod 4)". -/
def gStar : LieTypeIndex → ℕ
  | .F4 _ => 12
  | .E6 _ => 9
  | .twistedE6 _ => 18
  | .E7 q => if q.card % 4 = 1 then 18 else 9
  | .E8 _ => 30
  | _ => 0

/-- The arithmetic of **Corollary B** (line 1816). "(a) χ(q) ≡ ±1 (mod p). (b) If a prime r' in
class e' ≠ e divides χ(q), then … φ(e)+φ(e') ≤ L", impossible. "(c) … |C_S(x)| is odd." -/
def G_B_num : Prop :=
  ∀ d : LieTypeIndex, InG d → gStar d ∈ gClass d ∧ Odd (gTorus d (gStar d) / diagNumber d) ∧
    ∀ e ∈ gClass d, 0 < gTorus d e ∧ diagNumber d ∣ gTorus d e ∧ ¬ d.characteristic ∣ gTorus d e ∧
      ∀ e' r : ℕ, InClass d e' r → e' ≠ e → ¬ r ∣ gTorus d e

/-- **Corollary B** (lines 1811-1814). "(a) p ≁ r for every class prime r. (b) Primes in different
classes are nonadjacent. (c) There is a class e* all of whose primes are nonadjacent to 2". This is
all that sections 2 to 6 use of section 1. Added in (b): the two primes are different. -/
def G_B : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val →
      (∀ e r : ℕ, InClass d.val e r → Nonadjacent d.Group d.val.characteristic r) ∧
      (∀ e e' r r' : ℕ, InClass d.val e r → InClass d.val e' r' → e ≠ e' →
        r ≠ r' ∧ Nonadjacent d.Group r r') ∧
      ∀ r : ℕ, InClass d.val (gStar d.val) r → Nonadjacent d.Group 2 r

/-! ## 3. `p` and all class primes are prime to `|K|` -/

/-- The numbers in **(3.1)** (lines 1835-1849). "k is divisible by f·lcm(𝓒), where … = 24, … = 36, …
= 36, … = 126, … = 120. But k ≤ fM. For E7, 126 > 63"; and for the others: "|G/A| is divisible by
|S|_r for all class primes r", so `|G/A| > q^L`. -/
def G_31_num : Prop :=
  ∀ d : LieTypeIndex, InG d → topM d ≤ (gClass d).lcm id ∧
    ((∃ q, d = .E7 q) → topM d < (gClass d).lcm id) ∧
    ((∀ q, d ≠ .E7 q) → ∀ n : ℕ, 0 < n →
      (∀ e r : ℕ, InClass d e r → rPart r (lieOrder d) ∣ n) → d.fieldOrder ^ d.dynkinType.rank < n)

/-- **(3.1)** (line 1834). "p does not divide |K|." The number of p-elements of `S`, (0.3) (line
1791), is `Lie_unipotent`; here `G ∈ cl(S)` is used, not only `ω(G) ⊆ ω(S)`. -/
def G_31 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)

/-- **(3.2)** (line 1851). "No class prime u divides |K|." -/
def G_32 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ e u : ℕ, InClass d.val e u → ¬ u ∣ Nat.card (solvableRadical G)

/-! ## 4. `Ḡ` is almost simple -/

/-- **(4.1)** (line 1860). "Ḡ has a unique minimal normal subgroup T; T is nonabelian simple and T
≤ Ḡ ≤ Aut(T)." Added, from the same proof: the primes of class `e*` divide `|T|`.

The proof is that of `III_L4` and `PSL_41`; `Ext_FeitThompson` gives the involutions. -/
def G_41 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_FeitThompson → Ext_CA →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u : ℕ, InClass d.val (gStar d.val) u → u ∣ Nat.card (Soc G)

/-! ## 5. `T` is of Lie type in characteristic `p` -/

/-- **Section 5** (lines 1867-1907). "So T is of Lie type in characteristic p." The second clause
says the same for every name of `T` on the list.

Difference: (4.2) (line 1865), "|T| < |P|^β, β = 2.17", is weakened to 2.4, so that `C_51`, `C_52`,
`C_53`, which hold for `|P| ≥ p^10`, apply; `C_53_low` gives (i), (ii). The source's own numbers in
5.1 to 5.3 are not stated. -/
def G_5 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
        ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
          d'.val.characteristic = d.val.characteristic

/-! ## 6. Identification of `T` -/

/-- **(6.1)** (line 1926). "Every class prime v divides |T|." From `Socle_dvd`. -/
def G_61 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ e v : ℕ, InClass d.val e v → v ∣ Nat.card (Soc G)

/-- The numerical hypotheses of section 6: `T` has the type `d'` of characteristic `p`, `|Ḡ| = |T|
k` divides `|S|`, `k` divides `|Out T|`, `|Ḡ|_p = q^M`, and (6.1). Compare `C6Hyp`. -/
def G6Hyp (d d' : LieTypeIndex) (k : ℕ) : Prop :=
  InG d ∧ d'.InStandardRange ∧ d'.characteristic = d.characteristic ∧ k ∣ lieOut d' ∧
    lieOrder d' * k ∣ lieOrder d ∧ d.fieldOrder ^ topM d ∣ lieOrder d' * k ∧
    ∀ e v : ℕ, InClass d e v → v ∣ lieOrder d'

/-- **(6.4), (6.5)** (lines 1932-1934). "aE = Hf." "p ∤ |Ḡ:T| and 2N/E = R, where R = 2M/H", in the
form `aN = fM`. `E`, `H` are the first entries of `topIndex d'`, `topIndex d`, so `aE = topOne d'`
and `Hf = topOne d`. (6.2) and (6.3) are steps of the proof and have no statement of their own. -/
def G_64 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), G6Hyp d d' k →
    topOne d' = topOne d ∧ d'.fieldExponent * topM d' = d.fieldExponent * topM d ∧
      ¬ d.characteristic ∣ k

/-- **Section 6** (lines 1936-1958), for the numbers. "In every case T ≅ S." The conclusion is `d' =
d`: "T is of type E7 and a = f", and so on. -/
def G_6 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), G6Hyp d d' k → d' = d

/-! ## The Theorem -/

/-- **Theorem of TEXT G** (line 1754). "Let q = p^f be odd, let S be one of F4(q), E6(q), 2E6(q),
E7(q), E8(q) (simple groups), and let G ∈ cl(S). Then G ≅ S; in particular G is simple." -/
def Theorem_G : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InG d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `G`. -/
def G_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers → Fam .G

end Kourovka.Blueprint
