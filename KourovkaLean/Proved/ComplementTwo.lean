import KourovkaLean.External.Allowed
import KourovkaLean.Proved.ComplementTwo2

/-!
# Frobenius complements, the prime 2

`Ext_FrobeniusComplementTwo` is proved without hypotheses. The group `P` has at most one element of
order 2 (`eq_of_involutions`), and a finite 2-group with this property is cyclic or generalized
quaternion (`isCyclic_or_quaternion`). The assumption that `|R|` is odd is not needed.
-/

namespace Kourovka.Proved

open Kourovka.Allowed

theorem ext_FrobeniusComplementTwo : Ext_FrobeniusComplementTwo := by
  intro P R _ _ _ _ _ a hP _ hfix
  exact isCyclic_or_quaternion hP fun g h hg hg1 hh hh1 ↦ eq_of_involutions a hfix hg hg1 hh hh1

end Kourovka.Proved
