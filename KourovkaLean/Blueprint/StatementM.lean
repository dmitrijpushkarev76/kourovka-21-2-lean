import KourovkaLean.Blueprint.TextJ
import KourovkaLean.Blueprint.TextL
import KourovkaLean.Blueprint.TextM

/-!
# Blueprint: Vol. I, section 3.2 (the derivation), section 4 (the computation), and Statement M

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 159-208 and 3344-3614. Statements
only.

"**Statement M.** In cases 9 and 10, p ∤ |K|" (line 185). The family `Fam .M` follows with
`Theorem_H` and `Theorem_F_C`.

Common differences:
* The common differences of `Blueprint/TextI.lean`, `TextJ.lean`, `TextL.lean`, `TextM.lean`.
* Step (a) is `I_34`, `textI_31_real`, `I_38`, `I_35`, `L_22`, `textI_32_real`. Step (b) is `L_41`,
  `L_51`, `Theorem_J`. Step (c) is `L_24`.
* `X_0` is `Allowed.X0 F f n`, `X_s` is `Allowed.Xs F f n`. The computations are the external
  hypotheses `Computation_region`, `Computation_survivors`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex)

/-! ## Steps (d), (e) -/

/-- **Step (d)** (line 197) and TEXT M, section 8 (line 3303). "all primes of |T| are ≤ X_0 and |T|
≤ X_0^{2log_2 X_0 + 1}. In case (C) the same holds directly." From `L_24`, `Lemma_LS`, `LS_mono`.
The statements about `|Out T|` are `LS_iii`. -/
def M_d : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA → Ext_Quasisimple → Ext_Multiplier →
    Ext_Containments → Ext_LandazuriSeitz → Ext_SuzukiCentre →
      ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
        ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
          d'.val.characteristic ≠ d.val.characteristic →
            LSGood (Nat.card (Soc G)) (X0 F d.val.fieldExponent n)

/-- **Section 4.3** (lines 3577-3590), for the numbers. "So no (n, p) with f > 400 satisfies
6.3(b)." -/
def M_43 : Prop :=
  ∀ (F : Item4.Family) (p f n : ℕ), Item4.Range F p f n → n < 220 → RegionIneq F p f n → f ≤ 400

/-- **Step (e)** (line 198) with section 4.3. "n < 220, and (n,q) lies in the explicit region of
6.3(b)." From `M_d`, `L_62`, `L_63a`, `L_63b`, `M_43`. -/
def M_e : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz → Ext_SuzukiCentre →
      ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
        ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
          d'.val.characteristic ≠ d.val.characteristic →
            Region F d.val.characteristic d.val.fieldExponent n

/-! ## Step (f) -/

/-- **Step (f)**, the two filters (lines 199-201, 3349-3350). "(F1) The class-u* primes divide |T|
by (a), so all of them are ≤ X_0. (F2) Let k be a J-class that does not meet |K|. Any prime of class
k divides |Ḡ|, which divides |T|·|Out T|, so it is ≤ X_s …. The classes 2L and L (L odd) do not meet
|K|, and at most one J-class does." From `M_d`, `I_34`, `textI_31_real`, `I_38`, `III_index`,
`LS_iii`. -/
def M_filters : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz → Ext_SuzukiCentre →
      ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
        ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
          d'.val.characteristic ≠ d.val.characteristic →
            FilterF1 F d.val.characteristic d.val.fieldExponent n ∧
              FilterF2 F d.val.characteristic d.val.fieldExponent n

/-! ## Step (g) -/

/-- The three survivors of step (f), with the class-u* prime `u` and the class-2L prime `s` (lines
203, 3574): "PSp(10,3)/Ω_11(3): … u* = n = 5 (prime 11), class 2L = 10 (prime 61)";
"PSp(12,3)/Ω_13(3): u* = 12 (prime 73)"; "PΩ^+_12(3): u* = n-1 = 5 (prime 11), 2L = 10 (prime 61)".
The same list is the hypothesis of `Computation_survivors`. -/
def IsSurvivor (F : Item4.Family) (n u s : ℕ) : Prop :=
  (F = .BC ∧ n = 5 ∧ u = 11 ∧ s = 61) ∨ (F = .BC ∧ n = 6 ∧ u = 73 ∧ s = 73) ∨
    (F = .Dplus ∧ n = 6 ∧ u = 11 ∧ s = 61)

/-- The numbers of step (g) for the survivors (lines 203-206, 3574): the classes of `u` and `s`;
`surviveOrder` is `|S|`; and the bound that replaces "61, which is … larger than |Out T|": if `|T|`
divides `|S|`, then `a < 61`, so by `J_43` neither 61 nor 73 divides `|Out T|` without dividing
`|T|`. The source reads this off the output of `surv2.py`; it is not a part of
`Computation_survivors`. -/
def M_g_num : Prop :=
  ∀ (F : Item4.Family) (n u s : ℕ), IsSurvivor F n u s →
    u.Prime ∧ s.Prime ∧ Item4.index 3 1 u = Item4.uStar F 3 1 n ∧
    Item4.index 3 1 s = 2 * Item4.L F n ∧
    (∀ d : LieTypeIndex, FamIdx F d n → d.characteristic = 3 → d.fieldExponent = 1 →
      lieOrder d = surviveOrder F n) ∧
    ∀ d' : LieTypeIndex, d'.InStandardRange → lieOrder d' ∣ surviveOrder F n →
      d'.fieldExponent < 61

/-- **Steps (d) to (g)** together: "Claim II" of TEXT L (line 2540) for groups of Lie type. If `p ∣
|K|`, then `T` is not of Lie type in a characteristic `r ≠ p`. From `M_e`, `M_filters`,
`Computation_region`, `Computation_survivors`, `M_g_num`, `J_43`, `textI_31_real`, `textI_32_real`,
`III_index`. -/
def M_g : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz → Ext_SuzukiCentre →
      Computation_region → Computation_survivors →
        ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
          ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
            d'.val.characteristic = d.val.characteristic

/-! ## Statement M and the family -/

/-- **Statement M** (line 185). "In cases 9 and 10, p ∤ |K|." From `I_34`, `Ext_CFSG`, `L_41`,
`L_51`, `Theorem_J` and `M_g`. -/
def Statement_M : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_BurnsideFrattini → Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz →
      Ext_SuzukiCentre → Computation_region → Computation_survivors →
        ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ), FamIdx F d.val n →
          ∀ (G : Type) [Group G], Item4.InCl G d.Group →
            ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)

/-- **Cases 9 and 10 of section 3.2** (lines 180-181) with Statement M: "G is isomorphic to
PSp(2n,q) or to Ω_{2n+1}(q) when S is one of these two groups and n ≥ 3" (line 22), here `n ≥ 4`; `G
≅ S` for `PΩ^+_{2n}(q)`, `n ≥ 6` even. From `Statement_M`, `Theorem_H`, `Theorem_F_C`. -/
def Theorem_M : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_BurnsideFrattini → Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz →
      Ext_SuzukiCentre → Ext_Dickson → Ext_CyclicTori → Computation_region →
        Computation_survivors → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ),
          FamIdx F d.val n → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
            ∃ d' : ValidLieTypeIndex, LikeS d.val d'.val ∧ (F = .Dplus → d' = d) ∧
              Nonempty (G ≃* d'.Group)

/-- The result for the Main Theorem: the family `M`. From `Theorem_M`, `I_coverage`, `Ext_Simple`.
-/
def M_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Quasisimple →
    Ext_BurnsideFrattini → Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz →
      Ext_SuzukiCentre → Ext_Dickson → Ext_CyclicTori → Computation_region →
        Computation_survivors → Fam .M

end Kourovka.Blueprint
