import KourovkaLean.External.Allowed

/-!
# The Main Theorem, statement only

Source, `latex/full.tex`, first chapter:
"Assume (H1) … (H4). Let S be a finite simple group and let G ∈ cl(S). Then G is simple."

`InCl G S` is the definition of `KourovkaLean/Item4/Statements.lean`: `|G| = |S|` and there is a
bijection `f : G → S` with `|x|` dividing `|f(x)|` for all `x`.

The hypotheses are exactly the 41 entries of `ALLOWED.md`. Many of them are proved later or are not
needed, see there. They are stated for groups in `Type`; the conclusion is for groups in any
universe.
-/

universe u v

namespace Kourovka

open Allowed

/-- **Main Theorem**, as a proposition. It is proved in `KourovkaLean/Top/MainTheorem.lean`. The
final form, with fewer hypotheses, is `kourovka_21_2` in `KourovkaLean/Main.lean`. -/
def MainTheorem : Prop :=
  -- H1, H3: the classification with the facts on sporadic groups, orders and Out
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out →
  -- H2: centres, multipliers, (CA)
  Ext_Quasisimple → Ext_Multiplier → Ext_CA →
  -- H2: finite groups
  Ext_Thompson → Ext_GruenbergKegel → Ext_GorensteinWalter → Ext_BrauerSuzuki →
  Ext_FrobeniusComplementTwo → Ext_FeitThompson → Ext_FrobeniusCount → Ext_BurnsidePQ →
  Ext_BurnsideFrattini → Ext_HallHigman → Ext_BrauerCharacter →
  -- H2: forms, reflection groups, numbers
  Ext_Witt → Ext_ReflectionStabilizer → Ext_Zsigmondy → Ext_Nagura → Ext_RosserSchoenfeld →
  -- H2: algebraic groups
  Ext_LangSteinberg → Ext_StableBorel → Ext_UnipotentCount → Ext_TorusCount →
  Ext_TorusParametrization →
  Ext_TorusOrder → Ext_ConnectedCentralizers → Ext_TorusTables → Ext_BroueMalle →
  -- H2: particular groups
  Ext_Containments → Ext_LandazuriSeitz → Ext_SuzukiCentre → Ext_SuzukiCentralizers →
  Ext_CyclicTori → Ext_Dickson →
  -- H4: the finite computations
  Computation_region → Computation_survivors → Computation_C1 →
  ∀ (S : Type u) (G : Type v) [Group S] [Group G] [Finite S] [IsSimpleGroup S],
    Item4.InCl G S → IsSimpleGroup G

end Kourovka
