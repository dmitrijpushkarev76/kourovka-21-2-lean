import KourovkaLean.Item3.Final
import KourovkaLean.Item3.Rows

/-!
# Item 3: every statement of `Statements.lean`, proved
-/

namespace Kourovka.Item3

/-- TEXT C, 5.1 to 5.3. -/
theorem textC_5 : StarDerivation ∧ ProductBound ∧ ProductBoundD ∧ TextC_53_iv ∧
    TwistedOrderBounds ∧ TextC_53_i ∧ TextC_53_ii ∧ TorusGcd ∧ RankTwoB ∧ FactorialPart ∧
    PowerBounds ∧ BoundA ∧ BoundB ∧ BoundD ∧ DegreeSums ∧ CyclotomicTables ∧ MultiplicityBounds ∧
    BoundExc ∧ BoundTwisted ∧ SmallGroups ∧ Alternating ∧ Sporadic :=
  ⟨starDerivation, productBound, productBoundD, textC_53_iv, twistedOrderBounds, textC_53_i,
    textC_53_ii, torusGcd, rankTwoB, factorialPart, powerBounds, boundA, boundB, boundD,
    degreeSums, cyclotomicTables, multiplicityBounds, boundExc, boundTwisted, smallGroups,
    alternating, sporadic⟩

/-- Supplement H′, as far as it is not contained in `textC_5`. -/
theorem suppH : SuppH_basic ∧ SuppH_53_i ∧ SuppH_53_ii ∧ SuppH_53_iv :=
  ⟨suppH_basic, suppH_53_i, suppH_53_ii, suppH_53_iv⟩

/-- TEXT M, 2.8. -/
theorem textM_28 : M28_untwisted ∧ M28_PSU ∧ M28_POmegaMinus ∧ M28_exceptional ∧ M28_degrees ∧
    M28_factors :=
  ⟨m28_untwisted, m28_PSU, m28_POmegaMinus, m28_exceptional, m28_degrees, m28_factors⟩

end Kourovka.Item3
