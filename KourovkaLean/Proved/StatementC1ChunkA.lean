import KourovkaLean.Proved.StatementC1Defs

/-! # Statement C1: kernel computation, `Sp_{2n}(2^f)` with `3 ≤ n ≤ 120` -/

namespace Kourovka.Proved.C1

/-- `n = 3, …, 42`. -/
theorem chunk_sp1 : rangeCheck true 3 40 = true := by decide +kernel

/-- `n = 43, …, 120`. -/
theorem chunk_sp2 : rangeCheck true 43 78 = true := by decide +kernel

end Kourovka.Proved.C1
