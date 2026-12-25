import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import KourovkaLean.Item4.Statements

/-!
# Numerical tables

Orders and outer automorphism numbers of the groups on the classification list. These are
definitions of numbers. That they are the orders of the groups is stated in `Allowed.lean`. The second
part of the file states the three finite computations of the paper (`Computation_…`).

The parameter conventions are those of `TauCeti.LieTypeIndex`: `A n q` is `PSL_{n+1}(q)`,
`twistedA n q` is `PSU_{n+1}(q)`, `B n q` is `Ω_{2n+1}(q)` (for `q` even `Sp_{2n}(q)`), `C n q` is
`PSp_{2n}(q)`, and `q` is the ATLAS parameter for the twisted groups.
-/

namespace Kourovka.Allowed

open Finset TauCeti

/-- The factor `Q^i - ε` with `ε = (-1)^i`: `Q^i - 1` for `i` even, `Q^i + 1` for `i` odd. -/
def twistedFactor (Q i : ℕ) : ℕ := if Even i then Q ^ i - 1 else Q ^ i + 1

/-- `d`, the order of the group of diagonal outer automorphisms (TEXT M, section 7, (E3)). -/
def diagNumber : LieTypeIndex → ℕ
  | .A n q => Nat.gcd (n + 1) (q.card - 1)
  | .twistedA n q => Nat.gcd (n + 1) (q.card + 1)
  | .B _ q | .C _ q | .E7 q => Nat.gcd 2 (q.card - 1)
  | .D n q => Nat.gcd 4 (q.card ^ n - 1)
  | .twistedD n q => Nat.gcd 4 (q.card ^ n + 1)
  | .E6 q => Nat.gcd 3 (q.card - 1)
  | .twistedE6 q => Nat.gcd 3 (q.card + 1)
  | .E8 _ | .F4 _ | .G2 _ | .trialityD4 _ | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1

/-- `f`, the field part: `a` for `w = r^a`, `2a` for ²A, ²D, ²E₆ and `3a` for ³D₄. -/
def fieldNumber : LieTypeIndex → ℕ
  | .A _ q | .B _ q | .C _ q | .D _ q | .E6 q | .E7 q | .E8 q | .F4 q | .G2 q => q.exponent
  | .twistedA _ q | .twistedD _ q | .twistedE6 q => 2 * q.exponent
  | .trialityD4 q => 3 * q.exponent
  | .suzuki m | .reeG2 m | .reeF4 m => 2 * m + 1
  | .tits => 1

/-- `g`, the graph part. For the Tits group the number is `|Out| = 2`. -/
def graphNumber : LieTypeIndex → ℕ
  | .A n _ => if n = 1 then 1 else 2
  | .B n q => if n = 2 ∧ q.p = 2 then 2 else 1
  | .D n _ => if n = 4 then 6 else 2
  | .E6 _ => 2
  | .F4 q => if q.p = 2 then 2 else 1
  | .G2 q => if q.p = 3 then 2 else 1
  | .tits => 2
  | .twistedA _ _ | .C _ _ | .twistedD _ _ | .E7 _ | .E8 _ | .twistedE6 _ | .trialityD4 _
  | .suzuki _ | .reeG2 _ | .reeF4 _ => 1

/-- `|Inndiag T|`: the order polynomial at `Q`, without the division by `d`. For the Tits
group the value is the order. -/
def inndiagOrder : LieTypeIndex → ℕ
  | .A n q => q.card ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1)
  | .twistedA n q => q.card ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i
  | .B n q | .C n q => q.card ^ n ^ 2 * ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1)
  | .D n q => q.card ^ (n * (n - 1)) * (q.card ^ n - 1) *
      ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)
  | .twistedD n q => q.card ^ (n * (n - 1)) * (q.card ^ n + 1) *
      ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)
  | .E6 q => q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 - 1) * (q.card ^ 12 - 1))
  | .twistedE6 q => q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 + 1) * (q.card ^ 12 - 1))
  | .E7 q => q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1))
  | .E8 q => q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) *
      (q.card ^ 30 - 1))
  | .F4 q => q.card ^ 24 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 12 - 1))
  | .G2 q => q.card ^ 6 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1))
  | .trialityD4 q => q.card ^ 12 * ((q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 2 - 1))
  | .suzuki m => (2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1))
  | .reeG2 m => (3 ^ (2 * m + 1)) ^ 3 * (((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1))
  | .reeF4 m => (2 ^ (2 * m + 1)) ^ 12 * (((2 ^ (2 * m + 1)) ^ 6 + 1) *
      ((2 ^ (2 * m + 1)) ^ 4 - 1) * ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1))
  | .tits => 17971200

/-- The order of the simple group `T` of Lie type. -/
def lieOrder (d : LieTypeIndex) : ℕ := inndiagOrder d / diagNumber d

/-- `|Out T| = d·f·g` (ATLAS convention). -/
def lieOut (d : LieTypeIndex) : ℕ := diagNumber d * fieldNumber d * graphNumber d

/-- The orders of the 26 sporadic groups. -/
def sporadicOrder : SporadicName → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .M22 => 443520
  | .M23 => 10200960
  | .M24 => 244823040
  | .J1 => 175560
  | .J2 => 604800
  | .J3 => 50232960
  | .J4 => 86775571046077562880
  | .HS => 44352000
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ONan => 460815505920
  | .Co1 => 4157776806543360000
  | .Co2 => 42305421312000
  | .Co3 => 495766656000
  | .Fi22 => 64561751654400
  | .Fi23 => 4089470473293004800
  | .Fi24Prime => 1255205709190661721292800
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000

/-- `|Out T|` for the 26 sporadic groups. -/
def sporadicOut : SporadicName → ℕ
  | .M12 | .M22 | .J2 | .J3 | .HS | .McL | .He | .Suz | .ONan | .Fi22 | .Fi24Prime | .HN => 2
  | .M11 | .M23 | .M24 | .J1 | .J4 | .Ru | .Co1 | .Co2 | .Co3 | .Fi23 | .Ly | .Th | .B | .M => 1

/-- The order attached to an index of the classification list. -/
def groupOrder : CFSGIndex → ℕ
  | .cyclic p _ => p
  | .alternating n _ => n.factorial / 2
  | .lie d => lieOrder d.val
  | .sporadic s => sporadicOrder s

/-- `|Out|` for the nonabelian members of the list; the value on cyclic groups is not used. -/
def groupOut : CFSGIndex → ℕ
  | .cyclic p _ => p - 1
  | .alternating n _ => if n = 6 then 4 else 2
  | .lie d => lieOut d.val
  | .sporadic s => sporadicOut s

/-! ## The finite computations of the paper -/

open Kourovka.Item4 (Family index eta J L uStar)

/-- `X₀ = 2fM + 3` with `M = nL` (Vol. I, §3.2). -/
def X0 (F : Family) (f n : ℕ) : ℕ := 2 * f * (n * L F n) + 3

/-- `X_s = max(X₀, (2 log₂ X₀ + 1) log₂ X₀)` (Vol. I, §3.2 (f)). -/
noncomputable def Xs (F : Family) (f n : ℕ) : ℝ :=
  max (X0 F f n : ℝ) ((2 * Real.logb 2 (X0 F f n) + 1) * Real.logb 2 (X0 F f n))

/-- `J` as a finite set: `{k : n/2 < η(k) ≤ L}`, all `k ≤ 2n`. -/
def Jfin (F : Family) (n : ℕ) : Finset ℕ :=
  (Icc 1 (2 * n)).filter fun k ↦ n < 2 * eta k ∧ eta k ≤ L F n

/-- `A_n = Σ_{k∈J} φ(k) - max_{k∈J} φ(k)` (TEXT L, Prop. 6.3 (b)). -/
def An (F : Family) (n : ℕ) : ℕ :=
  ∑ k ∈ Jfin F n, k.totient - (Jfin F n).sup Nat.totient

/-- `C_n = Σ_{k∈J} (ln k + 0.58)` (TEXT L, Prop. 6.3 (b)). -/
noncomputable def Cn (F : Family) (n : ℕ) : ℝ := ∑ k ∈ Jfin F n, (Real.log k + 0.58)

/-- The region of TEXT L, Prop. 6.3 (b), for `n < 220` and `f ≤ 400`. The bound `f ≤ 400` is part
of the computed range; that nothing is lost by it is Vol. I, §4.3, proved as `m_43` in
`TrackF/LRegion.lean`. -/
def Region (F : Family) (p f n : ℕ) : Prop :=
  Item4.Range F p f n ∧ n < 220 ∧ f ≤ 400 ∧
    An F n * f * Real.log p - Cn F n - 2 * n / 3 ≤ 3.8 * Real.log (2 * n ^ 2 * f + 3) ^ 2

/-- Filter (F1): "all class-u* primes are ≤ X₀". -/
def FilterF1 (F : Family) (p f n : ℕ) : Prop :=
  ∀ x : ℕ, x.Prime → index p f x = uStar F p f n → x ≤ X0 F f n

/-- `k` is a J-class containing a prime `> X_s`. -/
def BigClass (F : Family) (p f n k : ℕ) : Prop :=
  k ∈ J F n ∧ ∃ x : ℕ, x.Prime ∧ index p f x = k ∧ Xs F f n < x

/-- Filter (F2): the classes `2L` and `L` (`L` odd) have no prime `> X_s`, and at most one J-class
has one. -/
def FilterF2 (F : Family) (p f n : ℕ) : Prop :=
  ¬ BigClass F p f n (2 * L F n) ∧ (Odd (L F n) → ¬ BigClass F p f n (L F n)) ∧
    ∀ k k', BigClass F p f n k → BigClass F p f n k' → k = k'

/-- Vol. I, §3.2 (f), the outcome of `region2.py`. -/
def Computation_region : Prop :=
  ∀ (F : Family) (p f n : ℕ), Region F p f n → FilterF1 F p f n → FilterF2 F p f n →
    (F = .BC ∧ n = 5 ∧ p = 3 ∧ f = 1) ∨ (F = .BC ∧ n = 6 ∧ p = 3 ∧ f = 1) ∨
      (F = .Dplus ∧ n = 6 ∧ p = 3 ∧ f = 1)

/-- The order of `S` in cases (BC) and (D+) for `q = 3`. -/
def surviveOrder : Family → ℕ → ℕ
  | .BC, n => 3 ^ n ^ 2 * (∏ i ∈ Icc 1 n, (3 ^ (2 * i) - 1)) / 2
  | .Dplus, n => 3 ^ (n * (n - 1)) * (3 ^ n - 1) * (∏ i ∈ Icc 1 (n - 1), (3 ^ (2 * i) - 1)) / 4

/-- Vol. I, §3.2 (g), the outcome of `surv2.py`: for the three survivors `(F, n)`, with `u` the
class-u* prime and `s` the class-2L prime, every nonabelian group on the list, not of Lie type in
characteristic 3, whose order divides `|S|` and is divisible by `u`, either misses `s`, or
`v₃(|T|) + j` is never `L(n - 2i)` with `1 ≤ i ≤ n/2`, for `0 ≤ j ≤ v₃(|Out T|)`. -/
def Computation_survivors : Prop :=
  ∀ (F : Family) (n u s : ℕ),
    ((F = .BC ∧ n = 5 ∧ u = 11 ∧ s = 61) ∨ (F = .BC ∧ n = 6 ∧ u = 73 ∧ s = 73) ∨
      (F = .Dplus ∧ n = 6 ∧ u = 11 ∧ s = 61)) →
    ∀ i : CFSGIndex, (∀ p hp, i ≠ .cyclic p hp) →
      (∀ d : ValidLieTypeIndex, i = .lie d → d.val.characteristic ≠ 3) →
      groupOrder i ∣ surviveOrder F n → u ∣ groupOrder i →
      ¬ s ∣ groupOrder i ∨
        ∀ j k : ℕ, j ≤ padicValNat 3 (groupOut i) → 1 ≤ k → 2 * k ≤ n →
          padicValNat 3 (groupOrder i) + j ≠ L F n * (n - 2 * k)

/-- The two families of the Gap Lemma (Vol. II, Part VII): `Sp_{2n}(2^f)` and `Ω⁺_{2n}(2^f)`. -/
inductive EvenFamily
  | Sp
  | OmegaPlus
  deriving DecidableEq

/-- "m = 2n for Sp, m = 2n-2 for Ω⁺". -/
def EvenFamily.m : EvenFamily → ℕ → ℕ
  | .Sp, n => 2 * n
  | .OmegaPlus, n => 2 * n - 2

/-- "N = v₂|S| = n²f, resp. n(n-1)f". -/
def EvenFamily.N : EvenFamily → ℕ → ℕ → ℕ
  | .Sp, n, f => n ^ 2 * f
  | .OmegaPlus, n, f => n * (n - 1) * f

/-- `|S|` for `q = 2^f`. -/
def EvenFamily.order : EvenFamily → ℕ → ℕ → ℕ
  | .Sp, n, f => (2 ^ f) ^ n ^ 2 * ∏ i ∈ Icc 1 n, ((2 ^ f) ^ (2 * i) - 1)
  | .OmegaPlus, n, f => (2 ^ f) ^ (n * (n - 1)) * ((2 ^ f) ^ n - 1) *
      ∏ i ∈ Icc 1 (n - 1), ((2 ^ f) ^ (2 * i) - 1)

/-- "P = the part of |S| at the primes u with ord_u(q) = m". -/
noncomputable def EvenFamily.P (E : EvenFamily) (n f : ℕ) : ℕ :=
  ∏ u ∈ (E.order n f).primeFactors.filter (fun u ↦ orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n),
    u ^ (E.order n f).factorization u

/-- The number `h` of VII.3; `0` outside odd characteristic families. -/
def gapH : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ | .B n _ | .C n _ | .D n _ | .twistedD n _ => n
  | .G2 _ => 2
  | .trialityD4 _ => 4
  | .reeG2 _ => 1
  | .F4 _ => 7
  | .E6 _ | .twistedE6 _ => 10
  | .E7 _ => 16
  | .E8 _ => 28
  | .suzuki _ | .reeF4 _ | .tits => 0

/-- The number `g` in C1: "g is 6 for POmega^±_{2l}, 3 for 3D4, 2 for PSL, PSU, G2, E6, 2E6, and 1
otherwise". -/
def gapG : LieTypeIndex → ℕ
  | .D _ _ | .twistedD _ _ => 6
  | .trialityD4 _ => 3
  | .A _ _ | .twistedA _ _ | .G2 _ | .E6 _ | .twistedE6 _ => 2
  | _ => 1

/-- Statement C1 (Vol. II, VII.6), the outcome of Script 1, or of Script 2. `M = 2N + 1`,
`L = log₃ M`, `μ = log₂ M`; `(**)` is `f φ(m) + log₂(0.288/n) < log₂(6L) + max(9, 2L+1) μ`. The
index `d` runs over all Lie types in the standard range, so `PSp₄(3)` is included, and `b` is the
exponent in `Q = s^b`. -/
def Computation_C1 : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ),
    (match E with
      | .Sp => 3 ≤ n ∧ (n, f) ≠ (3, 1)
      | .OmegaPlus => 4 ≤ n ∧ Even n ∧ (n, f) ≠ (4, 1)) →
    n ≤ 20000 → 1 ≤ f → f ≤ 400 → 26 ≤ E.m n * f →
    (f * (E.m n).totient + Real.logb 2 (0.288 / n) <
      Real.logb 2 (6 * Real.logb 3 (2 * E.N n f + 1)) +
        max 9 (2 * Real.logb 3 (2 * E.N n f + 1) + 1) * Real.logb 2 (2 * E.N n f + 1)) →
    ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
      (∀ q, d = .A 1 q → q.card ≠ 5 ∧ q.card ≠ 9) →
      d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 → lieOrder d ∣ E.order n f →
      padicValNat 2 (lieOrder d) + E.m n * f ≤ padicValNat 2 (E.order n f) →
      ¬ E.P n f ∣ lieOrder d * diagNumber d * d.fieldExponent * gapG d

end Kourovka.Allowed
