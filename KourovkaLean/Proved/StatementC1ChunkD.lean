import KourovkaLean.Proved.StatementC1Defs

/-! # Statement C1: kernel computation, `Ω⁺_{2n}(2^f)` with `4 ≤ n ≤ 400` -/

namespace Kourovka.Proved.C1

/-- `n = 4, …, 60`. -/
theorem chunk_op1 : rangeCheck false 4 57 = true := by decide +kernel

/-- `n = 61, …, 400`. -/
theorem chunk_op2 : rangeCheck false 61 340 = true := by decide +kernel

end Kourovka.Proved.C1
