import KourovkaLean.Proved.StatementC1Defs

/-! # Statement C1: kernel computation, `Ω⁺_{2n}(2^f)` with `401 ≤ n ≤ 2700` -/

namespace Kourovka.Proved.C1

/-- `n = 401, …, 1400`. -/
theorem chunk_op3 : rangeCheck false 401 1000 = true := by decide +kernel

/-- `n = 1401, …, 2700`. -/
theorem chunk_op4 : rangeCheck false 1401 1300 = true := by decide +kernel

end Kourovka.Proved.C1
