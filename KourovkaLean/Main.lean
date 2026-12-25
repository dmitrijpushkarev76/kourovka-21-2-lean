import KourovkaLean.Top.MainTheorem
import KourovkaLean.Proved.ComplementTwo
import KourovkaLean.Proved.FeitThompson
import KourovkaLean.Proved.Library
import KourovkaLean.Proved.ReeDegree
import KourovkaLean.Proved.Region
import KourovkaLean.Proved.StatementC1
import KourovkaLean.Proved.SuzukiCentre
import KourovkaLean.Proved.Survivors2

/-!
# Problem 21.2 of the Kourovka Notebook

The question (M. Amiri): let `S` be a finite simple group and `G` a finite group with a bijection
`f : G → S` such that `|x|` divides `|f(x)|` for all `x` in `G`. Must `G` be simple?

`kourovka_21_2` answers it: yes, if the 24 statements in `ExternalFacts` hold. They are quoted from
the literature and assumed here, not proved; `ALLOWED.md` gives a source for each of them. The
finite computations of the paper are not among them: they are proved in `KourovkaLean/Proved/`.
-/

universe u v

namespace Kourovka

open Allowed Proved

/-- **What the theorem assumes**: 24 statements from the literature, all written out in
`KourovkaLean/External/Allowed.lean`. The definitions they use are there, in `Tables.lean` and
`AlgGroup.lean` of the same folder, and in `KourovkaLean/Item4/Statements.lean` (projective
representations). Those about groups of Lie type are about the groups
`d.AmbientGroup`, `d.FixedPoints` and `d.Group` of the library TauCeti, so they also say that these
are the groups of the literature. The sources are in `ALLOWED.md`. -/
structure ExternalFacts : Prop where
  /-- The classification of finite simple groups, with facts on the sporadic groups: order, `|Out|`,
  disconnected prime graph, an element of order 10 in `J₂`, and the theorem of Wang, Lv, Yan and
  Chen, which settles the problem for sporadic `S`. -/
  cfsg : Ext_CFSG
  /-- The orders of the groups of Lie type. -/
  orders : Ext_Orders
  /-- The groups of Lie type on the list are simple. -/
  simple : Ext_Simple
  /-- The outer automorphism groups of the groups of Lie type, and `|Out A_n|`. -/
  out : Ext_Out
  /-- The groups `X^F`, except that of the Tits group, are perfect; the orders of their centres. -/
  quasisimple : Ext_Quasisimple
  /-- Outside 12 listed groups and the Tits group, the characteristic does not divide the order of
  the Schur multiplier. -/
  multiplier : Ext_Multiplier
  /-- An automorphism of prime order `u ≥ 5` of a nonabelian simple group `T`, `u` not dividing
  `|T|`, is conjugate to a field automorphism and centralizes an involution. -/
  coprimeAutomorphisms : Ext_CA
  /-- Thompson: a finite group with a fixed-point-free automorphism of prime order is nilpotent. -/
  thompson : Ext_Thompson
  /-- Gruenberg and Kegel: finite groups of even order with a disconnected prime graph. -/
  gruenbergKegel : Ext_GruenbergKegel
  /-- Nagura: a prime between `x` and `6x/5` for `x ≥ 25`. -/
  nagura : Ext_Nagura
  /-- Rosser and Schoenfeld: a lower bound for the number of primes between `x` and `2x`. -/
  rosserSchoenfeld : Ext_RosserSchoenfeld
  /-- Lang and Steinberg: `x ↦ x⁻¹F(x)` is surjective on a connected group. -/
  langSteinberg : Ext_LangSteinberg
  /-- Steinberg: the number of unipotent elements. -/
  unipotentCount : Ext_UnipotentCount
  /-- Steinberg: the number of `F`-stable maximal tori. -/
  torusCount : Ext_TorusCount
  /-- The classes of `F`-stable maximal tori. -/
  torusParametrization : Ext_TorusParametrization
  /-- The order of the fixed points of a torus. -/
  torusOrder : Ext_TorusOrder
  /-- Steinberg: in the ambient groups of TauCeti, the centralizers of semisimple elements are
  connected, reductive and of maximal rank. This also says that these are linear algebraic groups
  with `d.steinberg` as a Steinberg endomorphism. -/
  connectedCentralizers : Ext_ConnectedCentralizers
  /-- The tables of maximal tori of `G₂`, `³D₄`, `²G₂`. -/
  torusTables : Ext_TorusTables
  /-- Broué and Malle: tori that contain a subgroup of order `Φ_e(q)^a`. -/
  broueMalle : Ext_BroueMalle
  /-- Some subgroups of the exceptional groups and of the Tits group. -/
  containments : Ext_Containments
  /-- The lower bound `q³(q²-1)` for the degree of a nontrivial irreducible projective
  representation of `³D₄(q)` in another characteristic. -/
  degreeTrialityD4 : Ext_DegreeTrialityD4
  /-- Suzuki: the centralizers of the nontrivial elements of `Sz(q)`. -/
  suzukiCentralizers : Ext_SuzukiCentralizers
  /-- Cyclic subgroups of the Suzuki and Ree groups, and `2 × PSL₂(q) ≤ ²G₂(q)`. -/
  cyclicTori : Ext_CyclicTori
  /-- Dickson: the partition of `PSL₂(q)`. -/
  dickson : Ext_Dickson

/-- **Problem 21.2 of the Kourovka Notebook.** Let `S` be a finite simple group, `G` a group and
`f : G → S` a bijection such that the order of `x` divides the order of `f x` for every `x`. Then
`G` is simple, if the statements in `ExternalFacts` hold. -/
theorem kourovka_21_2 (h : ExternalFacts) {S : Type u} {G : Type v} [Group S] [Group G] [Finite S]
    [IsSimpleGroup S] (f : G ≃ S) (hf : ∀ x, orderOf x ∣ orderOf (f x)) : IsSimpleGroup G :=
  Blueprint.mainTheorem_33 h.cfsg h.orders h.simple h.out h.quasisimple h.multiplier
    h.coprimeAutomorphisms h.thompson h.gruenbergKegel ext_FrobeniusComplementTwo
    (ext_FeitThompson h.cfsg h.orders) ext_FrobeniusCount ext_BurnsideFrattini ext_Zsigmondy
    h.nagura h.rosserSchoenfeld h.langSteinberg h.unipotentCount h.torusCount
    h.torusParametrization h.torusOrder h.connectedCentralizers h.torusTables h.broueMalle
    h.containments (ext_LandazuriSeitz h.multiplier h.degreeTrialityD4) (ext_SuzukiCentre h.orders)
    h.suzukiCentralizers h.cyclicTori h.dickson computation_region computation_survivors
    computation_C1 S G ⟨Nat.card_congr f, f, hf⟩

end Kourovka
