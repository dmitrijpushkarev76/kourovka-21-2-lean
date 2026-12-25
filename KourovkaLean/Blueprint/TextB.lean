import KourovkaLean.Blueprint.T1

/-!
# Blueprint: Vol. I, TEXT B (`PSL(4,q)`, `PSU(4,q)`, `q` odd), with the common part of TEXTS B, C

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 796-945 (TEXT B) and, for the
common part, lines 947-1009 and 1094-1105 (TEXT C). Statements only.

The first section treats `PSL(n,q)`, `PSU(n,q)` for all `n ≥ 4`. TEXT C states these facts for `n ≥
5`; its proofs of (1.1)-(4.1) and 7.2 work for `n = 4`, and TEXT B proves the same facts for `n =
4`. 
Common differences:
* The common differences of `Blueprint/PartIIIA.lean`. The source's `n` is `n + 1` here: `S` is
  `d.Group` for `d = A n q` or `twistedA n q`.
* `Q = eps q` is `ordBase d`; the class `π_s` (`ord(Q) = n`, in TEXT B `pi4`) is `IsU1 d`, the class
  `π_t` (`ord(Q) = n-1`, in TEXT B `pi3`) is `IsU2 d`; `q^M = |S|_p` is `d.fieldOrder ^ topM d`, by
  `Lie_charPart`.
* As in the source (lines 804, 955), only `|G| = |S|` and `ω(G) ⊆ ω(S)` are assumed (`InOmega`).
  `InCl` implies this by `III_L1` (a).
* `Ext_FeitThompson` is an argument. The source uses only that nonabelian simple groups have even
  order, which it takes from CFSG.
* The numerical statements are about `lieOrder d`, `lieOut d`. For `X = G/K` with socle `T` of the
  type `d'`, `|X| = lieOrder d' * k` with `k ∣ lieOut d'` is `III_index`.
* Lemmas 1 and 2 of both texts are `III_L2` and `volI_textI_lemma2`, both proved. Zsigmondy's
  theorem is proved in `Lib/Zsigmondy.lean` for bases `≥ 3` and exponents `≥ 3`, the case used here.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ## `PSL(n,q)`, `PSU(n,q)`, `n ≥ 4`, `q` odd -/

/-- "|G| = |S| and ω(G) ⊆ ω(S)" (lines 804, 953). -/
def InOmega (G S : Type) [Group G] [Group S] : Prop :=
  Nat.card G = Nat.card S ∧ ∀ x : G, ∃ y : S, orderOf y = orderOf x

/-- `S = PSL(n+1,q)` or `PSU(n+1,q)`, `n + 1 ≥ 4`, `q` odd. -/
def InPSL (d : LieTypeIndex) : Prop :=
  ∃ (n : ℕ) (q : PrimePower), 3 ≤ n ∧ q.p ≠ 2 ∧ (d = .A n q ∨ d = .twistedA n q)

/-- "For j >= 1 put e(j) = j if eps = 1, and for eps = -1 let e(j) = 2j, j, j/2 for j odd, 4 | j, j
≡ 2 (mod 4)" (line 973). -/
def eIdx : LieTypeIndex → ℕ → ℕ
  | .twistedA _ _, j => if Odd j then 2 * j else if 4 ∣ j then j else j / 2
  | _, j => j

/-- "For odd r, ord_r(Q) = j iff ord_r(q) = e(j) (e is an involution when eps = -1)" (line 973). For
`r = 2` both orders are `1`, so `r` odd is needed. -/
def PSL_eIdx : Prop :=
  ∀ d : LieTypeIndex, InPSL d → ∀ j : ℕ, 1 ≤ j → eIdx d (eIdx d j) = j ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 →
      (orderOf ((ordBase d : ℤ) : ZMod r) = j ↔ orderOf (d.fieldOrder : ZMod r) = eIdx d j)

/-- "a primitive prime of p^{e(n)f}-1 lies in π_s, one of p^{e(n-1)f}-1 lies in π_t. Every member of
π_s ∪ π_t is >= n >= 5" (line 973); TEXT B: "Primes in pi4 are >= 5, primes in pi3 are >= 7" (line
810). Added: such primes exist and divide `|S|`. For `n = 4` the bound is `≥ 5`. -/
def PSL_primes : Prop :=
  ∀ d : LieTypeIndex, InPSL d →
    (∃ s, IsU1 d s ∧
      orderOf (d.characteristic : ZMod s) = eIdx d (ordOne d) * d.fieldExponent) ∧
    (∃ t, IsU2 d t ∧
      orderOf (d.characteristic : ZMod t) = eIdx d (ordTwo d) * d.fieldExponent) ∧
    ∀ u, IsU1 d u ∨ IsU2 d u →
      5 ≤ u ∧ ordOne d ≤ u ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d

/-- "A = |(Q^n-1)/(Q-1)|/d" (line 975). -/
def torA (d : LieTypeIndex) : ℕ :=
  (ordBase d ^ ordOne d - 1).natAbs / ((ordBase d - 1).natAbs * diagNumber d)

/-- "B = |Q^{n-1}-1|/d" (line 975). -/
def torB (d : LieTypeIndex) : ℕ := (ordBase d ^ ordTwo d - 1).natAbs / diagNumber d

/-- **(1.2)** (line 978). "gcd(A,B) = 1." Added, from (1.3): "p does not divide AB".

(1.1) (line 975) and (0.1) of TEXT B (line 813), the orders `A`, `B` of the centralizers, are
`III_centralizers_A` with "divides" instead of `=`; this is all that (1.3) needs. -/
def PSL_12 : Prop :=
  ∀ d : LieTypeIndex, InPSL d → (torA d).Coprime (torB d) ∧ ¬ d.characteristic ∣ torA d * torB d

/-- **(1.3)** (line 981) and TEXT B, **(0.2)** (line 818). "(a) p, s, t are pairwise nonadjacent for
s ∈ π_s, t ∈ π_t. (b) Every prime r ∉ π_s ∪ π_t is nonadjacent to all of π_s or to all of π_t. In
particular this holds for r = 2." -/
def PSL_13 : Prop :=
  ∀ d : ValidLieTypeIndex, InPSL d.val →
    (∀ s t : ℕ, IsU1 d.val s → IsU2 d.val t →
      s ≠ t ∧ Nonadjacent d.Group d.val.characteristic s ∧
        Nonadjacent d.Group d.val.characteristic t ∧ Nonadjacent d.Group s t) ∧
    ∀ r : ℕ, r.Prime → ¬ IsU1 d.val r → ¬ IsU2 d.val r →
      (∀ s, IsU1 d.val s → Nonadjacent d.Group r s) ∨
        ∀ t, IsU2 d.val t → Nonadjacent d.Group r t

/-- **(0.2)** of TEXT C (line 969). "Let p^k be the least power of p with p^k >= n. Then p-elements
of S … have order at most p^k, and p^{k-1} < n."

Difference: only for `S`; for a section of `G` this follows by `III_L1`. -/
def PSL_exponent : Prop :=
  ∀ (d : ValidLieTypeIndex), InPSL d.val →
    (∀ x : d.Group, IsPiElt {d.val.characteristic} x →
      orderOf x ∣ d.val.characteristic ^ Nat.clog d.val.characteristic (ordOne d.val)) ∧
    d.val.characteristic ^ (Nat.clog d.val.characteristic (ordOne d.val) - 1) < ordOne d.val

/-- **(3.1)** (line 995) and TEXT B, section 2 (lines 849-852). "p does not divide |K|." -/
def PSL_31 : Prop :=
  Ext_Orders → ∀ d : ValidLieTypeIndex, InPSL d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)

/-- **(3.2)** (line 998). "No prime u ∈ π_s ∪ π_t divides |K|."

For `n = 4` this contains TEXT B, 3b (lines 862-869): "3b does not occur", there for the primes of
`pi_u` only, with the theorems of Gorenstein-Walter and Brauer-Suzuki. They are not needed: a Sylow
p-subgroup of `G` acts without fixed points on a Sylow u-subgroup of `K`, so it is cyclic, and `q^6
≤ p^k` contradicts `p^{k-1} < 4`. -/
def PSL_32 : Prop :=
  Ext_Orders → ∀ d : ValidLieTypeIndex, InPSL d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → ¬ u ∣ Nat.card (solvableRadical G)

/-- **(4.1)** (line 1006) and TEXT B, 3a with the conclusion of section 3 (lines 857-870). "Ḡ has a
unique minimal normal subgroup T, T is nonabelian simple, T <= Ḡ <= Aut(T)." "every prime of pi_u
divides |T|", where `π_u` is one of `π_s`, `π_t` with `2 ≁ u` for all its members (it exists by
`PSL_13`).

The proof is that of `III_L4`, so (4.0) is used through `Ext_CA`. `III_L4` itself is stated for `InCl`;
`L4_aux` in `TrackB/Socle.lean` needs only `u ∣ |Ḡ|`, `u ≁ 2` and a trivial radical. -/
def PSL_41 : Prop :=
  Ext_Orders → Ext_FeitThompson → Ext_CA → ∀ d : ValidLieTypeIndex, InPSL d.val →
    ∀ (G : Type) [Group G], InOmega G d.Group →
      ¬ Group.IsSolvable G ∧ TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → Nonadjacent d.Group 2 u → u ∣ Nat.card (Soc G)

/-- "|GL(c,r)|_p = … < r^{1.4c}" (lines 1102-1103), for an odd prime `p` and any prime `r ≠ p`. -/
def GL_rPart_14 : Prop :=
  ∀ p r c : ℕ, p.Prime → r.Prime → p ≠ 2 → p ≠ r → 1 ≤ c →
    (rPart p (Nat.card (GL (Fin c) (ZMod r))) : ℝ) < (r : ℝ) ^ (1.4 * c : ℝ)

/-- **7.2** (lines 1098-1105) and TEXT B, section 6 (lines 935-938): the case "S = PSL(n,v²), T =
PΩ_{2n}^-(v)" does not occur.

Difference: one statement for all `n ≥ 4`. TEXT B treats `n = 4` by a shorter computation; the proof
of TEXT C works for `n = 4` too (`4.28 > 2` in the bound for `|V|`, `9 > 8` at the end). The source
uses (6.1), so CFSG; here a prime of `π_s` or `π_t` that does not divide `|Out T|` is enough. -/
def PSL_72 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → ∀ (d d' : ValidLieTypeIndex) (n : ℕ) (q v : PrimePower),
    3 ≤ n → q.p ≠ 2 → d.val = .A n q → d'.val = .twistedD (n + 1) v → q.card = v.card ^ 2 →
      ∀ (G : Type) [Group G], InOmega G d.Group → TauCeti.IsAlmostSimple (Rbar G) →
        ¬ Nonempty (Soc G ≃* d'.Group)

/-! ## TEXT B, 0. Facts about `S` -/

/-- `S = PSL(4,q)` or `PSU(4,q)`, `q` odd (line 802). -/
def In4 (d : LieTypeIndex) : Prop :=
  ∃ q : PrimePower, q.p ≠ 2 ∧ (d = .A 3 q ∨ d = .twistedA 3 q)

/-- "c4 = (q^2+1)/2" (line 809). -/
def c4 (d : LieTypeIndex) : ℕ := (d.fieldOrder ^ 2 + 1) / 2

/-- "c3 = (q^2+eq+1)/gcd(3,q-e)" (line 809). -/
def c3 (d : LieTypeIndex) : ℕ :=
  (ordBase d ^ 2 + ordBase d + 1).natAbs / Nat.gcd 3 (ordBase d - 1).natAbs

/-- "Let (pi_u, c_u) = (pi4,c4) in the first case, (pi3,c3) in the second" (line 821); the first
case is "q = e mod 4", that is `Q ≡ 1 mod 4`. -/
def cU (d : LieTypeIndex) : ℕ := if ordBase d % 4 = 1 then c4 d else c3 d

/-- **Section 0** (lines 808-811). "|S| = … < q^15/2." "Both c4, c3 are odd and > 1; c3 is prime to
3 …; c4 is prime to 3. … For r in pi4 the order of eq mod r is 4, for r in pi3 it is 3. So |S|_{pi4}
= c4, |S|_{pi3} = c3." The last equalities are stated for each prime. -/
def B_0 : Prop :=
  ∀ d : LieTypeIndex, In4 d →
    2 * lieOrder d < d.fieldOrder ^ 15 ∧
    Odd (c4 d) ∧ Odd (c3 d) ∧ 1 < c4 d ∧ 1 < c3 d ∧ ¬ 3 ∣ c4 d ∧ ¬ 3 ∣ c3 d ∧
    (∀ r : ℕ, r.Prime → (r ∣ c4 d ↔ IsU1 d r) ∧ (r ∣ c3 d ↔ IsU2 d r)) ∧
    (∀ r, IsU1 d r → rPart r (lieOrder d) = rPart r (c4 d)) ∧
    ∀ r, IsU2 d r → rPart r (lieOrder d) = rPart r (c3 d)

/-- **(0.3)** (line 820). "If q = e mod 4 … 2 is not adjacent to any prime of pi4. If q = -e mod 4 …
2 is not adjacent to any prime of pi3." -/
def B_03 : Prop :=
  ∀ d : ValidLieTypeIndex, In4 d.val → ∀ u : ℕ, u.Prime → u ∣ cU d.val → Nonadjacent d.Group 2 u

/-- **(0.4)** (lines 823-825). "Let 2^k = (q-e)_2 if q = e mod 4, 2^k = (q+e)_2 otherwise. Then
|S|_2 = 2^{3k+1} resp. 2^{2k+3}. For r odd: |S|_r <= 3(q+1)^3/8." Here `r ≠ p`. -/
def B_04 : Prop :=
  ∀ d : LieTypeIndex, In4 d →
    rPart 2 (lieOrder d) =
      (if ordBase d % 4 = 1 then 2 * rPart 2 (ordBase d - 1).natAbs ^ 3
        else 8 * rPart 2 (ordBase d + 1).natAbs ^ 2) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ d.characteristic →
      8 * rPart r (lieOrder d) ≤ 3 * (d.fieldOrder + 1) ^ 3

/-- **(0.5)** (lines 827-828). "The orders of p modulo the primes r != p dividing |S| are: divisors
of 4f or of 3f (e=1); divisors of 4f, or divisors of 6f that do not divide 3f, or divisors of 2f
(e=-1; the last are divisors of 4f). In particular for e=-1 no prime r for which p has order 3f
divides |S|." -/
def B_05 : Prop :=
  ∀ q : PrimePower, q.p ≠ 2 → ∀ r : ℕ, r.Prime → r ≠ q.p →
    (r ∣ lieOrder (.A 3 q) →
      orderOf (q.p : ZMod r) ∣ 4 * q.exponent ∨ orderOf (q.p : ZMod r) ∣ 3 * q.exponent) ∧
    (r ∣ lieOrder (.twistedA 3 q) →
      (orderOf (q.p : ZMod r) ∣ 4 * q.exponent ∨
        (orderOf (q.p : ZMod r) ∣ 6 * q.exponent ∧ ¬ orderOf (q.p : ZMod r) ∣ 3 * q.exponent)) ∧
      orderOf (q.p : ZMod r) ≠ 3 * q.exponent)

/-- **Lemma 3**, second half (line 843). "|Out(T)|_{2'} <= log_r |T|_r."

Differences: written as `r^{|Out T|_{2'}} ≤ |T|_r`; the Tits group is included. The first half is
`Lie_cube`. -/
def Lie_oddOut : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange →
    d.characteristic ^ (lieOut d / rPart 2 (lieOut d)) ≤ rPart d.characteristic (lieOrder d)

/-! ## TEXT B, 4. `T` is of Lie type in characteristic `p` -/

/-- Section 4, alternating groups (line 873), for the numbers. `|Out(T)|` is a power of 2, so `q^6 =
|G/K|_p` divides `m!`. -/
def B_4_alt : Prop :=
  ∀ d : LieTypeIndex, In4 d → ∀ m : ℕ, 5 ≤ m → d.fieldOrder ^ 6 ∣ m.factorial →
    ¬ m.factorial / 2 ∣ lieOrder d

/-- Section 4, sporadic groups (lines 875-877), for the numbers. The Tits group is in `B_4_lie`. -/
def B_4_spor : Prop :=
  ∀ d : LieTypeIndex, In4 d → ∀ s : SporadicName, d.fieldOrder ^ 6 ∣ sporadicOrder s →
    ¬ sporadicOrder s ∣ lieOrder d

/-- Section 4, "Lie type, characteristic r != p" (lines 879-898), for the numbers.

Difference: (3.1) (line 870), "|T|_p |T|_{pi_u} = q^6 c_u / |G/K:T|_{p, pi_u}", is the hypothesis
that `q^6 c_u` divides `|G/K| = |T| k`. The Tits group is included. -/
def B_4_lie : Prop :=
  ∀ d d' : LieTypeIndex, In4 d → d'.InStandardRange → d'.characteristic ≠ d.characteristic →
    ∀ k : ℕ, k ∣ lieOut d' → lieOrder d' * k ∣ lieOrder d →
      ¬ d.fieldOrder ^ 6 * cU d ∣ lieOrder d' * k

/-- **Section 4** (lines 872-900). "So T is of Lie type in characteristic p." The second clause says
the same for every name of `T` on the list. -/
def B_4 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ d : ValidLieTypeIndex, In4 d.val → ∀ (G : Type) [Group G], InOmega G d.Group →
      (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
        ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
          d'.val.characteristic = d.val.characteristic

/-! ## TEXT B, 5, 6. Identification of `T` -/

/-- **Section 5** (lines 902-932), for the numbers. "Result: T = PSL(4,q), or q = v^2 and T =
POmega_8^-(v)" (Case A), "T = PSL(4,q)" (Case B), "T = PSU(4,q)" (Cases C, D).

Hypotheses: `|G/K| = |T| k` divides `|S|`, `|G/K|_p = q^6`, and "By Section 3 u0 divides |T|", for
all primes of `pi_u`. -/
def B_5 : Prop :=
  ∀ d d' : LieTypeIndex, In4 d → d'.InStandardRange → d'.characteristic = d.characteristic →
    ∀ k : ℕ, k ∣ lieOut d' → lieOrder d' * k ∣ lieOrder d →
      d.fieldOrder ^ 6 ∣ lieOrder d' * k →
      (∀ u : ℕ, u.Prime → u ∣ cU d → u ∣ lieOrder d') →
        d' = d ∨ ∃ q v : PrimePower, d = .A 3 q ∧ d' = .twistedD 4 v ∧ q.card = v.card ^ 2

/-- **Theorem 1 of TEXT B** (lines 801-804). "Let q = p^f be odd, e = +1 or -1, S = PSL(4,q) (e=1)
or PSU(4,q) (e=-1), and G in cl(S). Then G is isomorphic to S. In particular G is simple. No
exceptions on q. Only |G| = |S| and w(G) contained in w(S) are used."

Gorenstein-Walter and Brauer-Suzuki are not used (see `PSL_32`). -/
def Theorem_B : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ d : ValidLieTypeIndex, In4 d.val → ∀ (G : Type) [Group G], InOmega G d.Group →
      Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `B`. -/
def B_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Fam .B

end Kourovka.Blueprint
