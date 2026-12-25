import KourovkaLean.Blueprint.SFactsReal

/-!
# Blueprint: Vol. I, TEXT I, (3.3) to (3.8): consequences of `p ∣ |K|`

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 2228-2244. Statements only.
(3.1) and (3.2) are proved for the real groups: `textI_31_real`, `textI_32_real` in
`TrackE/TextIReal.lean`.

Common differences:
* The common differences of `Blueprint/SFactsReal.lean`. `T` is `Soc G`, `Gbar` is `Rbar G`.
* (3.3) (line 2228) has no statement here. It is (4.0) of TEXT C, `C_40`, with the additional clause
  "u | a", which no proof uses. (3.4) needs only the involution, which `Ext_CA` gives directly, so
  neither `C_40` nor `Socle_dvd` is needed for this family.
* Of the "Consequences" after (3.4) (line 2234), "|T| divides |S|" is contained in `III_index`; "the
  J-classes meeting |T| are pairwise nonadjacent in T" is not used.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex)

/-- The setting "P0" of section 3.2 and of TEXTS I, J, L (lines 2166, 2217, 2267, 2546): `S` is one
of the groups of Statement M, `G ∈ cl(S)`, and `p ∣ |K|`. It is the hypothesis that is refuted in
`Statement_M`. -/
def IsP0 (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G] : Prop :=
  FamIdx F d.val n ∧ Item4.InCl G d.Group ∧
    d.val.characteristic ∣ Nat.card (solvableRadical G)

/-- "x has class k", for the group with the index `d`: `ord_x(q) = k` (line 2166). -/
def HasClass (d : LieTypeIndex) (k x : ℕ) : Prop :=
  x.Prime ∧ Item4.index d.characteristic d.fieldExponent x = k

/-- `u*` for the group with the index `d`. -/
def starOf (F : Item4.Family) (d : LieTypeIndex) (n : ℕ) : ℕ :=
  Item4.uStar F d.characteristic d.fieldExponent n

/-- **(3.4) The socle** (line 2232), which contains TEXT L, **Lemma 2.1** (line 2571). "Gbar has a
unique minimal normal subgroup T, T is nonabelian simple, T <= Gbar <= Aut(T), and every prime of
class u* divides |T|."

From (3.1), `I_18` and `L4_aux` (`TrackB/Socle.lean`). `Ext_FeitThompson` replaces "of even order"
from the classification. The second assertion of Lemma 2.1, "|T|_u = |Ḡ|_u / |Ḡ:T|_u", is Lagrange's
theorem. -/
def I_34 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u : ℕ, HasClass d.val (starOf F d.val n) u → u ∣ Nat.card (Soc G)

/-- **(3.5)** (line 2236) and TEXT L, **Lemma 2.2 (iii)** (line 2582). "C_G(V) <= K for every
p-chief factor V = A/B of G inside K."

This is the hypothesis `hC` of `Item4.TextL_24`. From `III_centralizer`, proved, with a prime `u` of
class `u*` (`I_15`), `I_34`, (3.1) and `I_18`.

Difference: for every nontrivial normal section of `p`-power order, as in `III_centralizer`. -/
def I_35 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ A B : Subgroup G, A.Normal → B.Normal → B < A → A ≤ solvableRadical G →
        ∀ m : ℕ, B.relIndex A = d.val.characteristic ^ m →
          ∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G

/-- **(3.6) Centralizer lemma** (lines 2238-2239). "Let r != p be a prime dividing |K|, R in
Syl_r(K). Then either (i) for every prime y | |T| with y ∤ |K|, y != r, S has an element of order
ry; or (ii) |Gbar|_p < (|K|_r)^{1.4}." It is also the core of Step 3 of TEXT J (lines 2458-2467).

Differences: `G` is any finite group with `Gbar` almost simple, and `p` any odd prime; then the
element of order `ry` is in `G`. `R` does not occur in the statement. The bound for `|GL(c,r)|_p`
is `GL_rPart_14`, proved. -/
def I_36 : Prop :=
  Ext_BurnsideFrattini → ∀ (G : Type) [Group G] [Finite G], TauCeti.IsAlmostSimple (Rbar G) →
    ∀ p r : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ p → r ∣ Nat.card (solvableRadical G) →
      (∀ y : ℕ, y.Prime → y ∣ Nat.card (Soc G) → ¬ y ∣ Nat.card (solvableRadical G) → y ≠ r →
        ¬ Nonadjacent G r y) ∨
      (rPart p (Nat.card (Rbar G)) : ℝ) <
        (rPart r (Nat.card (solvableRadical G)) : ℝ) ^ (1.4 : ℝ)

/-- **(3.7)** (lines 2241-2242), used in Step 3 of TEXT J (line 2467: "m < 1.4"). "If a prime r of a
J-class divides |K|, then |Gbar|_p in {1, q^L}, the value q^L only for (BC), n odd." -/
def I_37 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA → Ext_BurnsideFrattini →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ k ∈ Item4.J F n, ∀ r : ℕ, HasClass d.val k r → r ∣ Nat.card (solvableRadical G) →
        rPart d.val.characteristic (Nat.card (Rbar G)) = 1 ∨
          (rPart d.val.characteristic (Nat.card (Rbar G)) = d.val.fieldOrder ^ Item4.L F n ∧
            F = .BC ∧ Odd n)

/-- **(3.8)** (line 2244) and the second sentence of TEXT L, **Lemma 6.1** (line 2818). "At most one
J-class meets |K|." From `volI_textI_lemma2`, `Cl_J` and `I_15`; `p ∣ |K|` is not needed. -/
def I_38 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ),
    FamIdx F d.val n → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ k ∈ Item4.J F n, ∀ k' ∈ Item4.J F n, ∀ x y : ℕ, HasClass d.val k x → HasClass d.val k' y →
        x ∣ Nat.card (solvableRadical G) → y ∣ Nat.card (solvableRadical G) → k = k'

end Kourovka.Blueprint
