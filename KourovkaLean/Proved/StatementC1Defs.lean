import Mathlib.Data.Nat.Factorial.Basic

/-!
# Statement C1: the computable test

Boolean functions on natural numbers that the kernel evaluates (`decide +kernel`) to prove
`Computation_C1` (Vol. II, VII.6). They mirror Script 1 of the text, with these changes:

* the family is a `Bool` (`true` = `Sp_{2n}(2^f)`, `false` = `Ω⁺_{2n}(2^f)`);
* `x = primPart m q` is the part of `q^m - 1` prime to all `q^d - 1`, `d ∣ m`, `d < m`; that it divides
  `P` is certified by `certCheck`, not by a proof about `primPart`;
* `T` runs over all odd `Q ≥ 3` with `Q^h ≤ M`, not only over prime powers;
* the test of a Lie family is "`x ∤ F(Q)`", where `F` is the order polynomial without the division by
  `d`; the loop over `Q` goes down from the largest admissible `Q` and stops as soon as `F(Q) < x`;
* the logarithmic inequality `(**)` is replaced by the integer test `64000 f φ(m) < bigR`, which it
  implies (`StatementC1Real.lean`), and `φ(m)` by a lower bound `phiLow m`.

Nothing here is a proof; the soundness lemmas are in `StatementC1Sound*.lean`.
-/

namespace Kourovka.Proved.C1

/-! ## Products and sums -/

/-- `∏_{i=1}^{k} g i`. -/
def prodR (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodR g k * g (k + 1)

/-- `∑_{i=1}^{k} e i`. -/
def sumR (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumR e k + e (k + 1)

/-- `Q^i - (-1)^i`. -/
def tw (Q i : ℕ) : ℕ := if i % 2 = 0 then Q ^ i - 1 else Q ^ i + 1

/-! ## The order polynomials (without the division by `d`) -/

def FA (l Q : ℕ) : ℕ := Q ^ (l * (l + 1) / 2) * prodR (fun j => Q ^ (j + 1) - 1) l
def F2A (l Q : ℕ) : ℕ := Q ^ (l * (l + 1) / 2) * prodR (fun j => tw Q (j + 1)) l
def FB (l Q : ℕ) : ℕ := Q ^ l ^ 2 * prodR (fun i => Q ^ (2 * i) - 1) l
def FD (l Q : ℕ) : ℕ := Q ^ (l * (l - 1)) * (Q ^ l - 1) * prodR (fun i => Q ^ (2 * i) - 1) (l - 1)
def F2D (l Q : ℕ) : ℕ :=
  Q ^ (l * (l - 1)) * (Q ^ l + 1) * prodR (fun i => Q ^ (2 * i) - 1) (l - 1)

/-- Exponents `D` with `F(Q) ≤ Q^D`. -/
def DA (l : ℕ) : ℕ := l * (l + 1) / 2 + sumR (fun j => j + 1) l
def D2A (l : ℕ) : ℕ := l * (l + 1) / 2 + sumR (fun j => j + 2) l
def DB (l : ℕ) : ℕ := l ^ 2 + sumR (fun i => 2 * i) l
def DD (l : ℕ) : ℕ := l * (l - 1) + l + sumR (fun i => 2 * i) (l - 1)
def D2D (l : ℕ) : ℕ := l * (l - 1) + (l + 1) + sumR (fun i => 2 * i) (l - 1)

def FG2 (Q : ℕ) : ℕ := Q ^ 6 * ((Q ^ 2 - 1) * (Q ^ 6 - 1))
def F3D4 (Q : ℕ) : ℕ := Q ^ 12 * ((Q ^ 8 + Q ^ 4 + 1) * (Q ^ 6 - 1) * (Q ^ 2 - 1))
def FF4 (Q : ℕ) : ℕ := Q ^ 24 * ((Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) * (Q ^ 12 - 1))
def FE6 (Q : ℕ) : ℕ := Q ^ 36 * ((Q ^ 2 - 1) * (Q ^ 5 - 1) * (Q ^ 6 - 1) *
  (Q ^ 8 - 1) * (Q ^ 9 - 1) * (Q ^ 12 - 1))
def F2E6 (Q : ℕ) : ℕ := Q ^ 36 * ((Q ^ 2 - 1) * (Q ^ 5 + 1) * (Q ^ 6 - 1) *
  (Q ^ 8 - 1) * (Q ^ 9 + 1) * (Q ^ 12 - 1))
def FE7 (Q : ℕ) : ℕ := Q ^ 63 * ((Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) *
  (Q ^ 10 - 1) * (Q ^ 12 - 1) * (Q ^ 14 - 1) * (Q ^ 18 - 1))
def FE8 (Q : ℕ) : ℕ := Q ^ 120 * ((Q ^ 2 - 1) * (Q ^ 8 - 1) * (Q ^ 12 - 1) *
  (Q ^ 14 - 1) * (Q ^ 18 - 1) * (Q ^ 20 - 1) * (Q ^ 24 - 1) * (Q ^ 30 - 1))
def FR (Q : ℕ) : ℕ := Q ^ 3 * ((Q ^ 3 + 1) * (Q - 1))

/-! ## The loop over `Q` -/

/-- Bisection: keeps `M < hi ^ h`. -/
def rootHi (M h : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else if ((lo + hi) / 2) ^ h ≤ M then rootHi M h k ((lo + hi) / 2) hi
    else rootHi M h k lo ((lo + hi) / 2)

/-- The largest odd number `< r` (or `0`). -/
def topOdd (r : ℕ) : ℕ := if (r - 1) % 2 = 1 then r - 1 else r - 2

/-- One step of the loop: `v = F Q`. -/
def downStep (x v : ℕ) (ex rest : Bool) : Bool :=
  if v < x then true else (v % x != 0 || ex) && rest

/-- All odd `Q ≤` start (same parity), going down by `2`, stopping when `F Q < x`. -/
def downLoop (F : ℕ → ℕ) (x : ℕ) (extra : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, Q => decide (Q < 3)
  | k + 1, Q => if Q < 3 then true else downStep x (F Q) (extra Q) (downLoop F x extra k (Q - 2))

def typeLoop (F : ℕ → ℕ) (x : ℕ) (extra : ℕ → Bool) (t : ℕ) : Bool :=
  downLoop F x extra (t / 2 + 1) t

/-- One Lie family with `F(Q) ≤ Q^D`, parameter bound `Q^h ≤ M`; `e = log₂ M`, `s = log₂ x`. -/
def typeCheck (F : ℕ → ℕ) (h D x M e s : ℕ) (extra : ℕ → Bool) : Bool :=
  if D * (e + 1) ≤ h * s then true
  else typeLoop F x extra (topOdd (rootHi M h 64 0 (2 ^ (e / h + 1))))

def noExtra : ℕ → Bool := fun _ => false

/-- The classical families of rank `l`. -/
def classStep (x M e s l : ℕ) (extra : ℕ → Bool) : Bool :=
  typeCheck (FA l) l (DA l) x M e s (if l = 1 then extra else noExtra) &&
  (decide (l < 2) || (typeCheck (F2A l) l (D2A l) x M e s noExtra &&
    typeCheck (FB l) l (DB l) x M e s noExtra)) &&
  (decide (l < 4) || (typeCheck (FD l) l (DD l) x M e s noExtra &&
    typeCheck (F2D l) l (D2D l) x M e s noExtra))

def classLoop (x M e s : ℕ) (extra : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, l => decide (M < 3 ^ l)
  | k + 1, l => if M < 3 ^ l then true else classStep x M e s l extra && classLoop x M e s extra k (l + 1)

def excCheck (x M e s : ℕ) : Bool :=
  typeCheck FG2 2 14 x M e s noExtra && typeCheck F3D4 4 29 x M e s noExtra &&
  typeCheck FF4 7 52 x M e s noExtra && typeCheck FE6 10 78 x M e s noExtra &&
  typeCheck F2E6 10 80 x M e s noExtra && typeCheck FE7 16 133 x M e s noExtra &&
  typeCheck FE8 28 248 x M e s noExtra

/-- `²G₂(3^(2j+1))`, `j ≥ 1`. -/
def reeLoop (x M : ℕ) : ℕ → ℕ → Bool
  | 0, j => decide (M < 3 ^ (2 * j + 1))
  | k + 1, j => if M < 3 ^ (2 * j + 1) then true else
      FR (3 ^ (2 * j + 1)) % x != 0 && reeLoop x M k (j + 1)

/-! ## The primitive part -/

/-- Divide `x` by `gcd(x, y)` until they are coprime. -/
def strip (y : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if Nat.gcd x y = 1 then x else strip y k (x / Nat.gcd x y)

def primStep (m q d x : ℕ) : ℕ :=
  if m % d = 0 then
    (if 1 < d then strip (q ^ (m / d) - 1) 64 else id) (if d < m then strip (q ^ d - 1) 64 x else x)
  else x

def primLoop (m q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, d, x => if m < d * d then x else primLoop m q k (d + 1) (primStep m q d x)

/-- The part of `q^m - 1` prime to all `q^d - 1`, `d ∣ m`, `d < m` (not certified). -/
def primPart (m q : ℕ) : ℕ := primLoop m q (m + 1) 1 (q ^ m - 1)

/-- `x` is coprime to `q^d - 1` for all `d ∣ m`, `d < m` (checked through `d * d ≤ m`). -/
def certLoop (m q x : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (m < d * d)
  | k + 1, d => if m < d * d then true else
      (m % d != 0 || ((decide (m ≤ d) || Nat.gcd x (q ^ d - 1) == 1) &&
        (decide (d ≤ 1) || Nat.gcd x (q ^ (m / d) - 1) == 1))) && certLoop m q x k (d + 1)

def certCheck (m q x : ℕ) : Bool := (q ^ m - 1) % x == 0 && certLoop m q x (m + 1) 1

/-- First `k` with `M < 3^k` (checked again where used). -/
def log3UB (M : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | j + 1, k => if M < 3 ^ k then k else log3UB M j (k + 1)

/-! ## The groups `S` -/

/-- `m = 2n` for `Sp`, `2n - 2` for `Ω⁺`. -/
def mm (sp : Bool) (n : ℕ) : ℕ := if sp then 2 * n else 2 * n - 2

/-- `N = v₂|S|`. -/
def NN (sp : Bool) (n f : ℕ) : ℕ := if sp then n ^ 2 * f else n * (n - 1) * f

/-- `|S|`. -/
def ord (sp : Bool) (n f : ℕ) : ℕ :=
  if sp then (2 ^ f) ^ n ^ 2 * prodR (fun i => (2 ^ f) ^ (2 * i) - 1) n
  else (2 ^ f) ^ (n * (n - 1)) * ((2 ^ f) ^ n - 1) * prodR (fun i => (2 ^ f) ^ (2 * i) - 1) (n - 1)

/-- The fallback for `PSL₂(Q)`: `|T| ∤ |S|`. -/
def extraA (sp : Bool) (n f Q : ℕ) : Bool := ord sp n f % (FA 1 Q / Nat.gcd 2 (Q - 1)) != 0

def tripleCore (sp : Bool) (n f x M e s : ℕ) : Bool :=
  classLoop x M e s (extraA sp n f) 64 1 && excCheck x M e s && reeLoop x M 64 1

def tripleAux (sp : Bool) (n f m q M x B : ℕ) : Bool :=
  certCheck m q x && decide (M < 3 ^ B) && Nat.gcd x (Nat.factorial (max 6 B)) == 1 &&
    tripleCore sp n f x M (Nat.log2 M) (Nat.log2 x)

/-- The test of one triple `(S, n, f)`. -/
def tripleCheck (sp : Bool) (n f : ℕ) : Bool :=
  tripleAux sp n f (mm sp n) (2 ^ f) (2 * NN sp n f + 1) (primPart (mm sp n) (2 ^ f))
    (log3UB (2 * NN sp n f + 1) 64 0)

/-! ## The inequality `(**)` -/

/-- Totient by trial division, a lower bound (`0` when the fuel runs out). -/
def phiTD : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, n, d =>
    if n < d * d then (if n ≤ 1 then 1 else n - 1)
    else if n % d = 0 then (if n / d % d = 0 then d else d - 1) * phiTD k (n / d) d
    else phiTD k n (d + 1)

def phiLow (m : ℕ) : ℕ := if m ≤ 5400 then phiTD 200 m 2 else m / 7

def bigRAux (a c : ℕ) : ℕ := 640000 + 8000 * c + max 72000 (1262 * a + 8000) * a

/-- `64000 · (8 + 2 + log₂ n + max(9, 2L+1) μ)`, rounded up. -/
def bigR (sp : Bool) (n f : ℕ) : ℕ :=
  bigRAux (Nat.log2 ((2 * NN sp n f + 1) ^ 8) + 1) (Nat.log2 (n ^ 8) + 1)

/-- The side conditions on `(n, f)` in C1. -/
def condB (sp : Bool) (n f : ℕ) : Bool :=
  decide (26 ≤ mm sp n * f) &&
    (if sp then decide (3 ≤ n) && !(n == 3 && f == 1)
     else decide (4 ≤ n) && n % 2 == 0 && !(n == 4 && f == 1))

def fLoop (sp : Bool) (n φ R : ℕ) : ℕ → ℕ → Bool
  | 0, f => decide (400 < f)
  | k + 1, f => if 400 < f then true else if R ≤ 64000 * f * φ then true else
      (!(decide (64000 * f * φ < bigR sp n f)) || !(condB sp n f) || tripleCheck sp n f) &&
        fLoop sp n φ R k (f + 1)

def nCond (sp : Bool) (n : ℕ) : Bool := if sp then decide (3 ≤ n) else decide (4 ≤ n) && n % 2 == 0

def fLoopTop (sp : Bool) (n φ R : ℕ) : Bool := fLoop sp n φ R 401 1

def nCheck (sp : Bool) (n : ℕ) : Bool := !(nCond sp n) || fLoopTop sp n (phiLow (mm sp n)) (bigR sp n 400)

/-- `nCheck` for `n = n0, …, n0 + k - 1`. -/
def rangeCheck (sp : Bool) (n0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => nCheck sp (n0 + k) && rangeCheck sp n0 k

end Kourovka.Proved.C1
