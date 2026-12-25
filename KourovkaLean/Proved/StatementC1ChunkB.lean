import KourovkaLean.Proved.StatementC1Defs

/-! # Statement C1: kernel computation, `Sp_{2n}(2^f)` with `121 ≤ n ≤ 1000` -/

namespace Kourovka.Proved.C1

/-- `n = 121, …, 400`. -/
theorem chunk_sp3 : rangeCheck true 121 280 = true := by decide +kernel

/-- `n = 401, …, 1000`. -/
theorem chunk_sp4 : rangeCheck true 401 600 = true := by decide +kernel

end Kourovka.Proved.C1
