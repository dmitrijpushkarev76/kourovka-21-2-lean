import KourovkaLean.Proved.StatementC1Defs

/-! # Statement C1: kernel computation, `Sp_{2n}(2^f)` with `1001 ≤ n ≤ 2700` -/

namespace Kourovka.Proved.C1

/-- `n = 1001, …, 1800`. -/
theorem chunk_sp5 : rangeCheck true 1001 800 = true := by decide +kernel

/-- `n = 1801, …, 2700`. -/
theorem chunk_sp6 : rangeCheck true 1801 900 = true := by decide +kernel

end Kourovka.Proved.C1
