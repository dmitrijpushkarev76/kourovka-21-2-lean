import KourovkaLean.Blueprint.Families

/-!
# Blueprint: Vol. II, Part VII (the Gap Lemma), the numerical part

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 1218-1452. Statements only. No group
occurs in this file: `|T|` and `|Out T|` are numbers `t`, `o`; for `T` of Lie type they are
`lieOrder d`, `lieOut d` (`External/Tables.lean`).

Notation of line 1224: `q = 2^f`, `m = E.m n`, `N = E.N n f`, `|S| = E.order n f`, `P = E.P n f`,
`M = 2N + 1`, `L = log₃ M`, `μ = log₂ M`, and `C = gapC E n f`. "ord_u(q) = m" is
`orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n`, as in the definition of `EvenFamily.P`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed

/-! ## Notation and conditions -/

/-- The groups `S` of the Gap Lemma (line 1220): "S = Sp_{2n}(q) with n >= 3, (n,q) != (3,2), or
S = Omega^+_{2n}(q) with n >= 4 even, (n,q) != (4,2)", `q = 2^f`, `f ≥ 1`. Same condition as in
`Computation_C1`. -/
def GapRange (E : EvenFamily) (n f : ℕ) : Prop :=
  1 ≤ f ∧ match E with
    | .Sp => 3 ≤ n ∧ (n, f) ≠ (3, 1)
    | .OmegaPlus => 4 ≤ n ∧ Even n ∧ (n, f) ≠ (4, 1)

/-- "C = q^n+1, resp. (q^{n-1}+1)(q+1)" (line 1224). -/
def gapC : EvenFamily → ℕ → ℕ → ℕ
  | .Sp, n, f => (2 ^ f) ^ n + 1
  | .OmegaPlus, n, f => ((2 ^ f) ^ (n - 1) + 1) * (2 ^ f + 1)

/-- The prime `r` contradicts (K-) (line 1243): "[an] odd prime r not dividing C such that
v_r|S| > v_r|T| + v_r|Out T| and r^k is not 1 mod P for every 1 <= k <= v_r|S| - v_r|T|", with
`t = |T|`, `o = |Out T|`. -/
def Kills (E : EvenFamily) (n f t o r : ℕ) : Prop :=
  r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ gapC E n f ∧
    padicValNat r t + padicValNat r o < padicValNat r (E.order n f) ∧
    ∀ k, 1 ≤ k → k ≤ padicValNat r (E.order n f) - padicValNat r t → ¬ r ^ k ≡ 1 [MOD E.P n f]

/-- The numerical part of Lemma VII.1 (lines 1238-1243), for `t = |T|` and `o = |Out T|`:
"Every prime u with ord_u(q) = m … divides |T|"; (a) "|T| divides |S|"; (b) "v_2|T| + mf <= v_2|S|";
(c) "P divides |T||Out T|"; (K-) "There is no odd prime r …". -/
def NumCond (E : EvenFamily) (n f t o : ℕ) : Prop :=
  (∀ u : ℕ, u.Prime → orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n → u ∣ t) ∧
    t ∣ E.order n f ∧
    padicValNat 2 t + E.m n * f ≤ padicValNat 2 (E.order n f) ∧
    E.P n f ∣ t * o ∧
    ¬ ∃ r, Kills E n f t o r

/-- "(**) f phi(m) + log2(0.288/n) < log2(6L) + max(9,2L+1) mu" (line 1313), written as in
`Computation_C1`. -/
def StarStar (E : EvenFamily) (n f : ℕ) : Prop :=
  f * (E.m n).totient + Real.logb 2 (0.288 / n) <
    Real.logb 2 (6 * Real.logb 3 (2 * E.N n f + 1)) +
      max 9 (2 * Real.logb 3 (2 * E.N n f + 1) + 1) * Real.logb 2 (2 * E.N n f + 1)

/-! ## The notation paragraph -/

/-- Line 1224 and line 1228: "m >= 6 is even, and mf != 6, hence mf >= 8", "N = v_2|S|", "Since
N >= 16, M >= 33"; `C` is odd (line 1245). -/
def Gap_notation : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f →
    6 ≤ E.m n ∧ Even (E.m n) ∧ 8 ≤ E.m n * f ∧ padicValNat 2 (E.order n f) = E.N n f ∧
      16 ≤ E.N n f ∧ Odd (gapC E n f)

/-- Line 1228: "By Zsigmondy there is a prime u with ord_u(2) = mf. It satisfies ord_u(q) = m, so
P > 1." The divisibility `u ∣ P` is what "so" uses. -/
def Gap_prime : Prop :=
  Ext_Zsigmondy → ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f →
    ∃ u : ℕ, u.Prime ∧ orderOf (2 : ZMod u) = E.m n * f ∧
      orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n ∧ u ∣ E.P n f ∧ 1 < E.P n f

/-- For `q` even the order in the table of the list is the number `|S|` of line 1226: the diagonal
part `d` is 1. `q.exponent` is `f`. -/
def Gap_order : Prop :=
  ∀ (n : ℕ) (q : PrimePower), q.p = 2 →
    lieOrder (.B n q) = EvenFamily.order .Sp n q.exponent ∧
      (1 ≤ n → lieOrder (.D n q) = EvenFamily.order .OmegaPlus n q.exponent)

/-! ## VII.3a: finiteness -/

/-- **Lemma VII.4, lower bound** (line 1317): "P > 0.288 * 2^{f phi(m)}/n." -/
def Lemma_VII4_lower : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f →
    (0.288 : ℝ) * 2 ^ (f * (E.m n).totient) / n < E.P n f

/-- **Lemma VII.4, upper bound** (line 1319): "h <= L and b <= log_3 Q <= L/h. |Out T| <= 6L … By
(c), P <= |T||Out T| < 6L M^{max(9,2L+1)}." Here `d` is any index of odd characteristic with `Q^h ≤
M`, and the bound for `|T||Out T|` is stated without `P`.

Difference: `PSL₂(5)`, `PSL₂(9)` are not excluded; the estimates of the source cover them. -/
def Lemma_VII4_upper : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f → ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic ≠ 2 → d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 →
    ((lieOrder d * lieOut d : ℕ) : ℝ) < 6 * Real.logb 3 (2 * E.N n f + 1) *
      (2 * E.N n f + 1 : ℝ) ^ max 9 (2 * Real.logb 3 (2 * E.N n f + 1) + 1)

/-- **Lemma VII.4, first half** (lines 1311-1313): "Let T be of odd characteristic. Then (**)". The
facts on `T` that are used are the bound of Lemma VII.3 and (c). -/
def Lemma_VII4_star : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f → ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic ≠ 2 → d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 →
    E.P n f ∣ lieOrder d * lieOut d → StarStar E n f

/-- **Lemma VII.4, second half** (line 1315 and "Range", lines 1321-1327): "and this implies n <=
20000 and f <= 400". -/
def Lemma_VII4_range : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f → StarStar E n f → n ≤ 20000 ∧ f ≤ 400

/-! ## VII.4: alternating, sporadic, Tits -/

/-- **Proposition 5, numerical part** (lines 1337-1350), for `S = Sp_{2n}(q)`, `n ≥ 4` even, and
`T = A_k`: the conditions of Lemma VII.1 for `|A_k| = k!/2` and `|Out A_k|`, together with the
conclusion `w ≤ k ≤ w + 3` of Lemma A2 for every prime `w` with `ord_w(q) = 2n`, are contradictory.

The steps of the source are: `P = u`, inequality (1), `f = 1`, `u = 2n + 1`, `x = 2n = 12`, and `r =
31` for `Sp₁₂(2)` and `13 ≤ k ≤ 16`. For odd `n` and for `Ω⁺` the source uses Theorem A3. -/
def Prop5_num : Prop :=
  Ext_Zsigmondy → ∀ n f k : ℕ, 4 ≤ n → Even n → 1 ≤ f →
    (∀ w : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n → w ≤ k ∧ k ≤ w + 3) →
    ¬ NumCond .Sp n f (k.factorial / 2) (if k = 6 then 4 else 2)

/-- **Proposition 6, numerical part** (lines 1352-1360): "from the known orders of the sporadic
groups". For the Tits group `lieOrder .tits = 17971200` and `lieOut .tits = 2`. -/
def Prop6_num : Prop :=
  Ext_Zsigmondy → ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f →
    (∀ s : SporadicName, ¬ NumCond E n f (sporadicOrder s) (sporadicOut s)) ∧
      ¬ NumCond E n f (lieOrder .tits) (lieOut .tits)

/-! ## VII.5: odd characteristic, `mf ≤ 24` -/

/-- The prime powers that occur in the table. -/
def q3 : PrimePower := ⟨3, 1, by norm_num, by norm_num⟩
/-- `5` -/
def q5 : PrimePower := ⟨5, 1, by norm_num, by norm_num⟩
/-- `7` -/
def q7 : PrimePower := ⟨7, 1, by norm_num, by norm_num⟩
/-- `9` -/
def q9 : PrimePower := ⟨3, 2, by norm_num, by norm_num⟩
/-- `11` -/
def q11 : PrimePower := ⟨11, 1, by norm_num, by norm_num⟩
/-- `13` -/
def q13 : PrimePower := ⟨13, 1, by norm_num, by norm_num⟩
/-- `17` -/
def q17 : PrimePower := ⟨17, 1, by norm_num, by norm_num⟩
/-- `19` -/
def q19 : PrimePower := ⟨19, 1, by norm_num, by norm_num⟩
/-- `25` -/
def q25 : PrimePower := ⟨5, 2, by norm_num, by norm_num⟩
/-- `27` -/
def q27 : PrimePower := ⟨3, 3, by norm_num, by norm_num⟩
/-- `41` -/
def q41 : PrimePower := ⟨41, 1, by norm_num, by norm_num⟩
/-- `43` -/
def q43 : PrimePower := ⟨43, 1, by norm_num, by norm_num⟩
/-- `81` -/
def q81 : PrimePower := ⟨3, 4, by norm_num, by norm_num⟩
/-- `241` -/
def q241 : PrimePower := ⟨241, 1, by norm_num, by norm_num⟩

/-- The table of lines 1405-1428 ("The table contains 38 pairs"): the entries are `(E, n, f, r,
Ts)`, for the columns S, r, T of the source. The columns P, C, v_r|S| and r^k mod P are values, not
data. -/
def gapTable : List (EvenFamily × ℕ × ℕ × ℕ × List LieTypeIndex) :=
  [(.Sp, 3, 2, 17, [.A 1 q13, .A 1 q25, .A 1 q27, .A 2 q3]),
    (.OmegaPlus, 4, 2, 17, [.A 1 q13, .A 1 q25, .A 1 q27, .A 2 q3, .B 2 q5]),
    (.Sp, 6, 1, 31, [.A 1 q13, .A 1 q25, .A 1 q27, .A 2 q3, .A 3 q3, .G2 q3]),
    (.Sp, 3, 3, 73, [.A 1 q19, .A 2 q7]),
    (.OmegaPlus, 4, 3, 73, [.A 1 q19, .A 2 q7]),
    (.Sp, 9, 1, 73, [.A 1 q19, .A 2 q7]),
    (.OmegaPlus, 10, 1, 73, [.A 1 q19, .A 2 q7]),
    (.Sp, 4, 1, 7, [.A 1 q17]),
    (.Sp, 5, 1, 31, [.A 1 q11]),
    (.OmegaPlus, 6, 1, 31, [.A 1 q11]),
    (.Sp, 5, 2, 257, [.A 1 q41, .A 1 q81]),
    (.OmegaPlus, 6, 2, 257, [.A 1 q41, .A 1 q81, .B 2 q9]),
    (.Sp, 10, 1, 73, [.A 1 q41, .A 1 q81, .B 2 q9, .twistedD 4 q3]),
    (.Sp, 7, 1, 127, [.A 1 q43]),
    (.OmegaPlus, 8, 1, 127, [.A 1 q43]),
    (.Sp, 12, 1, 73, [.A 1 q241])]

/-- **Proposition 7, the list of pairs** (lines 1364-1405): "By Lemma VII.1, w | |T|, and by Lemma
VII.3, Q^h <= M", "Now use (a)", "The pairs left".

Differences: every prime `w` with `ord_w(q) = m` is supposed to divide `|T|`, as Lemma VII.1 gives,
not only the one in the table after line 1366; `T` is an index in the standard range, so `PSp₄(3)`
is included; `PSL₂(5)`, `PSL₂(9)` need no exclusion, because no `w` divides their orders. -/
def Prop7_pairs : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f → E.m n * f ≤ 24 →
    ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
      d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 →
      (∀ w : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = E.m n → w ∣ lieOrder d) →
      lieOrder d ∣ E.order n f →
      ∃ row ∈ gapTable, row.1 = E ∧ row.2.1 = n ∧ row.2.2.1 = f ∧ d ∈ row.2.2.2.2

/-- **Proposition 7, the table** (line 1405): "a prime r contradicting (K-) for all T in the row. In
each row r does not divide C or |T| or |Out T|." That `r ∤ C` is part of `Kills`. -/
def Prop7_table : Prop :=
  ∀ row ∈ gapTable, ∀ d ∈ row.2.2.2.2,
    ¬ row.2.2.2.1 ∣ lieOrder d ∧ ¬ row.2.2.2.1 ∣ lieOut d ∧
      Kills row.1 row.2.1 row.2.2.1 (lieOrder d) (lieOut d) row.2.2.2.1

/-! ## VII.6: odd characteristic, `mf ≥ 26` -/

/-- Line 1432: "|Out T| divides zbg", with `z = |Outdiag T|`, `Q = s^b` and `g` as in C1. -/
def Out_dvd_zbg : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
    lieOut d ∣ diagNumber d * d.fieldExponent * gapG d

/-- **Propositions 7 and 8, numerical part** (lines 1364-1428 and 1436): there is no index of odd
characteristic with the conditions of Lemma VII.1 and the bound of Lemma VII.3.

Difference: `PSL₂(5)` and `PSL₂(9)` are excluded, as in C1; they are alternating. -/
def Prop78_num : Prop :=
  Computation_C1 → ∀ (E : EvenFamily) (n f : ℕ), GapRange E n f →
    ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
      (∀ q, d = .A 1 q → q.card ≠ 5 ∧ q.card ≠ 9) →
      d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 → ¬ NumCond E n f (lieOrder d) (lieOut d)

end Kourovka.Blueprint
