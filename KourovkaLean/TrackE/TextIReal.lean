import KourovkaLean.TrackE.ISFacts

/-!
# TEXT I, (3.1) and (3.2), for the groups of Statement M

`Item4.textI_31`, `Item4.textI_32` are proved from the facts `SFacts` about `S`. `i_SFacts` proves these
facts for `S = d.Group`, so the theorems below do not assume them.
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (ValidLieTypeIndex)

/-- **(3.1)**: "No prime of class 2L, of class L (L odd) or of class u* divides |K|", if `p ∣ |K|`. -/
theorem textI_31_real (hO : Ext_Orders) (hS : Ext_Simple) (F : Item4.Family) (d : ValidLieTypeIndex)
    (n : ℕ) (h : FamIdx F d.val n) (G : Type) [Group G] (hG : Item4.InCl G d.Group)
    (hp : d.val.characteristic ∣ Nat.card (solvableRadical G)) (r : ℕ) (hr : r.Prime)
    (hc : Item4.index d.val.characteristic d.val.fieldExponent r = 2 * Item4.L F n ∨
      (Odd (Item4.L F n) ∧
        Item4.index d.val.characteristic d.val.fieldExponent r = Item4.L F n) ∨
      Item4.index d.val.characteristic d.val.fieldExponent r =
        Item4.uStar F d.val.characteristic d.val.fieldExponent n) :
    ¬ r ∣ Nat.card (solvableRadical G) := by
  haveI : Finite d.Group := d.finite
  haveI : Finite G := InCl.finite hG
  obtain ⟨hR, hF⟩ := i_SFacts hO hS F d n h
  exact Item4.textI_31 F _ _ n hR G d.Group hF hG hp r hr hc

/-- **(3.2)**: `|K|_p = q^{2Lj}`, `1 ≤ j ≤ n/2`, `|G/K|_p = q^{L(n-2j)}`, if `p ∣ |K|`. -/
theorem textI_32_real (hO : Ext_Orders) (hS : Ext_Simple) (F : Item4.Family) (d : ValidLieTypeIndex)
    (n : ℕ) (h : FamIdx F d.val n) (G : Type) [Group G] (hG : Item4.InCl G d.Group)
    (hp : d.val.characteristic ∣ Nat.card (solvableRadical G)) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ n ∧
      d.val.characteristic ^ (Nat.card (solvableRadical G)).factorization d.val.characteristic =
        (d.val.characteristic ^ d.val.fieldExponent) ^ (2 * Item4.L F n * j) ∧
      d.val.characteristic ^ (solvableRadical G).index.factorization d.val.characteristic =
        (d.val.characteristic ^ d.val.fieldExponent) ^ (Item4.L F n * (n - 2 * j)) := by
  haveI : Finite d.Group := d.finite
  haveI : Finite G := InCl.finite hG
  obtain ⟨hR, hF⟩ := i_SFacts hO hS F d n h
  exact (Item4.textI_32 F _ _ n hR G d.Group hF hG hp).2

end Kourovka.Blueprint
