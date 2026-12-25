import KourovkaLean.Main

/-!
Run `lake env lean scripts/axioms.lean` after `lake build`. It prints the statement of the final theorem
and the axioms behind it. Every list has to be `[propext, Classical.choice, Quot.sound]`.
-/

#check @Kourovka.kourovka_21_2
#print axioms Kourovka.kourovka_21_2
#print axioms Kourovka.Blueprint.mainTheorem

open Kourovka.Proved
#print axioms ext_FrobeniusComplementTwo
#print axioms ext_FeitThompson
#print axioms ext_FrobeniusCount
#print axioms ext_BurnsideFrattini
#print axioms ext_Zsigmondy
#print axioms ext_LandazuriSeitz
#print axioms ext_SuzukiCentre
#print axioms computation_region
#print axioms computation_survivors
#print axioms computation_C1
