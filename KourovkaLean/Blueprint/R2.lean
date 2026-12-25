import KourovkaLean.Blueprint.Alt

/-!
# Blueprint: Vol. II, Part I, section I.3 (the Tits group)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 248-311. Statements only.

`S = ²F₄(2)′` is `d.Group` for the index `d` with `d.val = .tits`. Groups are in `Type`, and `cl(S)`
is `Item4.InCl G S`. External theorems used in a proof are explicit arguments. A later lemma takes
`Tits13`, the conclusion of Lemma I.7, as an argument; `Theorem_R2` takes external theorems only.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- The conclusion of Lemma I.7 (line 252): "If x in S has order 13, then C_S(x) = <x>. So 13 is the
only element order of S divisible by 13." -/
def Tits13 : Prop :=
  ∀ d : ValidLieTypeIndex, d.val = .tits →
    (∀ x : d.Group, orderOf x = 13 → centralizer {x} = zpowers x) ∧
    ∀ y : d.Group, 13 ∣ orderOf y → orderOf y = 13

/-- **Lemma I.7** (line 252), with the external theorems of its proof (lines 254-264).
The source shows that the connected centralizer `C` of `x` is a torus, by the action of `F` on the
positive roots of `C`. Roots of `C` are not available from the list. The same conclusion
`|C^F| = 13` follows by counting `F`-stable maximal tori of `C` (`Ext_TorusCount`,
`Ext_TorusParametrization`). `Ext_UnipotentCount` gives `C(T₀) = T₀`, so the Weyl group is finite; the
rank is at most 4 by the order of `²F₄(32)` (`Ext_Orders`, `Ext_Quasisimple`) and the same count. The
route is in `DECISIONS.md`. `Ext_StableBorel` is not needed. -/
def Lemma_I7 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers → Tits13

/-- Line 266. "Let G be in cl(S). By Lemmas I.7 and I.1(a), an element of G of order divisible by 13
has order 13. So for R in Syl_13(G), |R| = 13, we have **C_G(R) = R**". The order is that of line
250. -/
def Lemma_I7_G : Prop :=
  Ext_Orders → Tits13 → ∀ d : ValidLieTypeIndex, d.val = .tits →
    Nat.card d.Group = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 ∧
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      Isolated G 13 ∧ ∀ R : Sylow 13 G, Nat.card R = 13 ∧ centralizer (R : Set G) = R

/-- **Lemma I.8** (line 268). "The solvable radical K of G is trivial." -/
def Lemma_I8 : Prop :=
  Ext_Orders → Ext_Simple → Tits13 → ∀ d : ValidLieTypeIndex, d.val = .tits →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group → solvableRadical G = ⊥

/-- **Lemma I.9** (line 274). "G has a nonabelian simple normal subgroup T with R <= T, and G/T is
cyclic of order e in {1, 2, 3}." -/
def Lemma_I9 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Thompson → Tits13 → ∀ d : ValidLieTypeIndex, d.val = .tits →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∃ (T : Subgroup G) (_ : T.Normal), NonabSimple T ∧ (∀ R : Sylow 13 G, (R : Subgroup G) ≤ T) ∧
        IsCyclic (G ⧸ T) ∧ (T.index = 1 ∨ T.index = 2 ∨ T.index = 3)

/-- **Lemma I.10** (line 282). "There is no simple group T of order |S|/2 = 2^10 · 3^3 · 5^2 · 13 or
|S|/3 = 2^11 · 3^2 · 5^2 · 13." -/
def Lemma_I10 : Prop :=
  Ext_CFSG → Ext_Orders → ∀ (T : Type) [Group T] [IsSimpleGroup T],
    Nat.card T ≠ 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 13 ∧ Nat.card T ≠ 2 ^ 11 * 3 ^ 2 * 5 ^ 2 * 13

/-- **Theorem R2** (line 309). "Every G in cl(2F4(2)') is simple." -/
def Theorem_R2 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_Thompson → Ext_LangSteinberg →
    Ext_UnipotentCount → Ext_TorusCount → Ext_TorusParametrization →
    Ext_TorusOrder → Ext_ConnectedCentralizers → Fam .R2

end Kourovka.Blueprint
