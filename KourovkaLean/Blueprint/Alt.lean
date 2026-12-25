import KourovkaLean.Blueprint.R1
import TauCeti.GroupTheory.NormalSubgroup.Socle

/-!
# Blueprint: Vol. II, Part II (the alternating groups `A_n`, `n ≥ 5`)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 314-512. Statements only.

Common differences from the source.
* Groups are in `Type`. `cl(S)` is `Item4.InCl G S`; `G` is finite because `S` is.
* `K` is `solvableRadical G` (`Item1/Statements.lean`), and `Ḡ` is `G ⧸ solvableRadical G`.
* "a ~ b" is `∃ x, orderOf x = a * b`.
* External theorems used in a proof are explicit arguments. Burnside's transfer and fusion theorems,
  Hall's theorem, the Frattini argument and coprime action (line 326-327) are not on the external
  list. They are proved in Mathlib, in TauCeti or in this project.
* The remark on `n = 8` (line 391, `G ≅ A₈`) is not stated: the theorem of Part II does not claim it
  and no proof uses it. The results table (line 15) claims it too.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-! ## II.1. Notation and basics -/

/-- `S = A_n` (line 335). -/
abbrev Alt (n : ℕ) : Type := alternatingGroup (Fin n)

/-- "P = set of primes in (n/2, n]" (line 335). -/
def PSet (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun p ↦ p.Prime ∧ n < 2 * p

/-- "p is *isolated* (adjacent to nothing)" (line 340): no element of order `p s`, `s ≠ p` prime. -/
def Isolated (X : Type) [Group X] (p : ℕ) : Prop :=
  ∀ s : ℕ, s.Prime → s ≠ p → ¬ ∃ x : X, orderOf x = p * s

/-- Line 335: "v_r(n!) <= (n-1)/(r-1), and v_2(n!/2) <= n-2". -/
def Alt_val : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∀ r : ℕ, r.Prime → (r - 1) * padicValNat r n.factorial ≤ n - 1) ∧
    padicValNat 2 (n.factorial / 2) ≤ n - 2

/-- **1.1** (lines 337-338). "(a) If a section of G has an element of order k, then so has S."
"(b) For a set σ of primes, G has at least as many σ-elements as S. More generally, for a
divisor-closed set D, #{x in G: |x| in D} >= #{s in S: |s| in D}."
Differences: `S` is any finite group; only the general form of (b) is stated, the σ-elements are the
case `D = {k : all primes dividing k are in σ}`. -/
def Alt_1_1 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    (∀ (H : Subgroup G) (N : Subgroup H) [N.Normal] (x : H ⧸ N), ∃ y : S, orderOf y = orderOf x) ∧
    ∀ D : Set ℕ, (∀ a ∈ D, ∀ b, b ∣ a → b ∈ D) →
      Nat.card {s : S // orderOf s ∈ D} ≤ Nat.card {x : G // orderOf x ∈ D}

/-- **1.2 (adjacency)** (line 340). "Let p in P be odd. p divides n! exactly once. For an odd prime
s ≠ p, p ~ s iff p+s <= n; p ~ 2 iff p+4 <= n. … In particular distinct members of P are
nonadjacent, and p is *isolated* (adjacent to nothing) if n-p <= 2."
Difference: `n ≥ 5` as in the theorem of Part II; then every member of `P` is odd, and this is
stated instead of assumed. -/
def Alt_1_2 : Prop :=
  ∀ n p : ℕ, 5 ≤ n → p ∈ PSet n →
    Odd p ∧ (p ∣ n.factorial ∧ ¬ p ^ 2 ∣ n.factorial) ∧
    (∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ p → ((∃ x : Alt n, orderOf x = p * s) ↔ p + s ≤ n)) ∧
    ((∃ x : Alt n, orderOf x = p * 2) ↔ p + 4 ≤ n) ∧
    (∀ p' ∈ PSet n, p' ≠ p → ¬ ∃ x : Alt n, orderOf x = p * p') ∧
    (n ≤ p + 2 → Isolated (Alt n) p)

/-- **1.3 (normalizer count)** (lines 342-344). "Let p in P be odd and let P_0 be a Sylow p-subgroup
of G (order p). S has n!/(p(n-p)!) elements of order p. G has |G|(p-1)/|N_G(P_0)|. By 1.1(b)
|N_G(P_0)| <= p(p-1)(n-p)!/2. (*)" The divisions are multiplied out. -/
def Alt_1_3 : Prop :=
  ∀ n p : ℕ, 5 ≤ n → p ∈ PSet n →
    Nat.card {s : Alt n // orderOf s = p} * (p * (n - p).factorial) = n.factorial ∧
    ∀ (G : Type) [Group G], Item4.InCl G (Alt n) → ∀ P₀ : Sylow p G,
      Nat.card P₀ = p ∧
      Nat.card {x : G // orderOf x = p} * Nat.card (normalizer (P₀ : Set G)) =
        Nat.card G * (p - 1) ∧
      2 * Nat.card (normalizer (P₀ : Set G)) ≤ p * (p - 1) * (n - p).factorial

/-- **1.4** (line 346). "If |P| >= 2, no member of P divides |K|." -/
def Alt_1_4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → 2 ≤ (PSet n).card → ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
    ∀ p ∈ PSet n, ¬ p ∣ Nat.card (solvableRadical G)

/-! ## II.2. Automorphisms of order p and the socle -/

/-- `N`, the exponent of `q` in `|T|_r = q^N` (line 351; the values are those of lines 290-295 and
422-435). For the Tits group, which the source treats apart, it is `v₂|T| = 11`. -/
def lieN : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ => n * (n + 1) / 2
  | .B n _ | .C n _ => n ^ 2
  | .D n _ | .twistedD n _ => n * (n - 1)
  | .E6 _ | .twistedE6 _ => 36
  | .E7 _ => 63
  | .E8 _ => 120
  | .F4 _ => 24
  | .G2 _ => 6
  | .trialityD4 _ => 12
  | .suzuki _ => 2
  | .reeG2 _ => 3
  | .reeF4 _ => 12
  | .tits => 11

/-- **2.1 Convention** (line 351). "For T simple of Lie type in characteristic r, q = r^a and
|T|_r = q^N = r^{aN}. If |T| divides n!/2 then (r-1)aN <= n-1, and aN <= n-2 when r = 2. … N = 1
only for PSL(2,q)." Here `|T|` is the number `lieOrder d`; `r` is `characteristic`, `a` is
`fieldExponent`. -/
def Alt_2_1 : Prop :=
  ∀ d : LieTypeIndex, d.Valid →
    padicValNat d.characteristic (lieOrder d) = d.fieldExponent * lieN d ∧
    (lieN d = 1 ↔ ∃ q, d = .A 1 q) ∧
    ∀ n : ℕ, 2 ≤ n → lieOrder d ∣ n.factorial / 2 →
      (d.characteristic - 1) * (d.fieldExponent * lieN d) ≤ n - 1 ∧
      (d.characteristic = 2 → d.fieldExponent * lieN d ≤ n - 2)

/-- `W` is a direct product of (finitely many) nonabelian finite simple groups. -/
def IsProdNonabSimple (W : Type) [Group W] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (U : ι → Type) (_ : ∀ i, Group (U i)),
    (∀ i, NonabSimple (U i)) ∧ Nonempty (W ≃* ∀ i, U i)

/-- **2.2 Lemma (CFSG)** (line 353). "Let n >= 7, p in P, let W be a direct product of nonabelian
simple groups with |W| dividing n!/2 and p not dividing |W|. Then W has no automorphism x of order
p." The step "each of order divisible by 4" of the proof needs no external theorem: an odd prime `s`
dividing a factor would give `p ≤ v_s(n!) ≤ (n-1)/2 < p`. -/
def Alt_2_2 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out →
    ∀ n p : ℕ, 7 ≤ n → p ∈ PSet n → ∀ (W : Type) [Group W], IsProdNonabSimple W →
      Nat.card W ∣ n.factorial / 2 → ¬ p ∣ Nat.card W → ∀ x : MulAut W, orderOf x ≠ p

/-- **2.3 Proposition (CFSG)** (line 356). "Let n >= 7 and assume no member of P divides |K|. Put
Ḡ = G/K. There is a nonabelian simple normal subgroup T of Ḡ with |T| divisible by every p in P. No
other simple factor of soc(Ḡ) has order divisible by a member of P." A simple factor of the socle is
a simple normal subgroup of the socle. -/
def Alt_2_3 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out →
    ∀ n : ℕ, 7 ≤ n → ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
      (∀ p ∈ PSet n, ¬ p ∣ Nat.card (solvableRadical G)) →
      ∃ T : Subgroup (G ⧸ solvableRadical G), T.Normal ∧ NonabSimple T ∧
        (∀ p ∈ PSet n, p ∣ Nat.card T) ∧
        ∀ U ≤ socle (G ⧸ solvableRadical G),
          (U.subgroupOf (socle (G ⧸ solvableRadical G))).Normal → IsSimpleGroup U → U ≠ T →
            ∀ p ∈ PSet n, ¬ p ∣ Nat.card U

/-! ## II.3. Small n -/

/-- **3.1 Lemma** (line 361). "Let p be a prime with p || |G|, p isolated in S, and P_0 in Syl_p(G).
Then C_G(P_0) = P_0 and |N_G(P_0)| = pe with e | p-1. Every normal p'-subgroup of G is nilpotent and
each of its Sylow s-subgroups has order ≡ 1 mod p. If K = 1, then T := soc(G) is simple, contains
all Sylow p-subgroups of G, |N_T(P_0)| = pe' with 1 < e' | e, and |G:T| = e/e'."
Differences: `X` is any finite group in which `p` is isolated; by 1.1 (a) this holds for `G` in
cl(S) if `p` is isolated in `S`. Added: `T` is nonabelian, and `X/T` is cyclic (it is a quotient of
`N_X(P₀)/P₀`, as in line 280). The Tits group uses the same lemma. -/
def Alt_3_1 : Prop :=
  Ext_Thompson → ∀ (X : Type) [Group X] [Finite X] (p : ℕ), p.Prime → p ∣ Nat.card X →
    ¬ p ^ 2 ∣ Nat.card X → Isolated X p → ∀ P₀ : Sylow p X,
    centralizer (P₀ : Set X) = P₀ ∧
    (∀ N : Subgroup X, N.Normal → ¬ p ∣ Nat.card N → Group.IsNilpotent N ∧
      ∀ s : ℕ, s.Prime → ∀ R : Sylow s N, Nat.card R ≡ 1 [MOD p]) ∧
    ∃ e : ℕ, e ∣ p - 1 ∧ Nat.card (normalizer (P₀ : Set X)) = p * e ∧
      (solvableRadical X = ⊥ → NonabSimple (socle X) ∧
        (∀ Q : Sylow p X, (Q : Subgroup X) ≤ socle X) ∧ IsCyclic (X ⧸ socle X) ∧
        ∃ e' : ℕ, 1 < e' ∧ e' ∣ e ∧
          Nat.card ↥(socle X ⊓ normalizer (P₀ : Set X)) = p * e' ∧ (socle X).index = e / e')

/-- "|N_G(P_0)| = pe" for all `G ∈ cl(A_n)` and `P₀ ∈ Syl_p(G)`. -/
def SmallNorm (n p e : ℕ) : Prop :=
  ∀ (G : Type) [Group G], Item4.InCl G (Alt n) → ∀ P₀ : Sylow p G,
    Nat.card (normalizer (P₀ : Set G)) = p * e

/-- "K = 1" for all `G ∈ cl(A_n)`. -/
def SmallRad (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G], Item4.InCl G (Alt n) → solvableRadical G = ⊥

/-- **n = 5, 6** (lines 364-366). "|N_G(P_0)| = 10 … G is simple." -/
def Alt_n5_n6 : Prop :=
  Ext_Thompson → SmallNorm 5 5 2 ∧ SmallNorm 6 5 2 ∧ Good (Alt 5) ∧ Good (Alt 6)

/-- **n = 7** (line 368). "So e = 3. … so K = 1. By 3.1 e' = 3 and G = T is simple." -/
def Alt_n7 : Prop := Ext_Thompson → SmallNorm 7 7 3 ∧ SmallRad 7 ∧ Good (Alt 7)

/-- **n = 8** (line 370). "so e = 3 … so K = 1. By 3.1 G = T is simple." -/
def Alt_n8 : Prop := Ext_Thompson → SmallNorm 8 7 3 ∧ SmallRad 8 ∧ Good (Alt 8)

/-- **n = 9**, first part (lines 372-373). "So e = 6. *K = 1.*" Feit-Thompson is used here. -/
def Alt_n9_rad : Prop := Ext_Thompson → Ext_FeitThompson → SmallNorm 9 7 6 ∧ SmallRad 9

/-- **n = 9**, the counts in `A₉` (lines 375-377). "The number of permutations of 9 points with all
cycles odd is (1·3·5·7)²·9 = 99225, all even." "The 3'-elements of A_9 … Total 58240." -/
def Alt_n9_counts : Prop :=
  Nat.card {s : Alt 9 // Odd (orderOf s)} = 99225 ∧
  Nat.card {s : Alt 9 // ¬ 3 ∣ orderOf s} = 58240

/-- **n = 9**, second part (lines 374-382). "We exclude index 2 and 3." Difference: stated for every
normal subgroup, not only for the simple socle `T`; the proof uses only normality. -/
def Alt_n9_index : Prop :=
  Ext_FrobeniusCount → ∀ (G : Type) [Group G], Item4.InCl G (Alt 9) → ∀ T : Subgroup G, T.Normal →
    T.index ≠ 2 ∧ T.index ≠ 3

/-- **n = 9** (line 383). "So |G:T| = 1 and G is simple." -/
def Alt_n9 : Prop := Ext_Thompson → Ext_FeitThompson → Ext_FrobeniusCount → Good (Alt 9)

/-- **n = 11** (line 385). "So e = 5. … So K = 1. … G = T is simple." -/
def Alt_n11 : Prop := Ext_Thompson → SmallNorm 11 11 5 ∧ SmallRad 11 ∧ Good (Alt 11)

/-- **n = 12** (line 387). "so e = 5 again. … So K = 1 and G = T is simple as before." -/
def Alt_n12 : Prop := Ext_Thompson → SmallNorm 12 11 5 ∧ SmallRad 12 ∧ Good (Alt 12)

/-- **n = 10**, the radical (lines 393-395). "*7 ∤ |K|.*" "*5 ∤ |K|.*" -/
def Alt_n10_rad : Prop :=
  ∀ (G : Type) [Group G], Item4.InCl G (Alt 10) →
    ¬ 7 ∣ Nat.card (solvableRadical G) ∧ ¬ 5 ∣ Nat.card (solvableRadical G)

/-- **n = 10**, the socle (lines 396-397). "By 2.3 there is T normal simple in Ḡ with 7 | |T|. … So
T <= Ḡ <= Aut(T). *25 | |T|.*" "`Ḡ ≤ Aut(T)`" is `C_Ḡ(T) = 1`. -/
def Alt_n10_socle : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out → ∀ (G : Type) [Group G], Item4.InCl G (Alt 10) →
    ∃ T : Subgroup (G ⧸ solvableRadical G), T.Normal ∧ NonabSimple T ∧
      7 ∣ Nat.card T ∧ 25 ∣ Nat.card T ∧ centralizer (T : Set (G ⧸ solvableRadical G)) = ⊥

/-- **n = 10**, *Identification* (lines 398-405). "|T| divides 2^7·3^4·5²·7 and is divisible by
25·7." Then `T = A₁₀` or `T = J₂`. "T = J₂" is `IsSporadicLike .J2 T`, the properties of `J₂` on
the list. -/
def Alt_n10_ident : Prop :=
  Ext_CFSG → Ext_Orders → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    Nat.card T ∣ 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 → 25 * 7 ∣ Nat.card T →
      Nonempty (T ≃* Alt 10) ∨ IsSporadicLike .J2 T

/-- **n = 10**, *T = J_2* (line 406). The contradiction. The order, `|Out(J_2)| = 2` and the element
of order 10 come from `IsSporadicLike .J2 T`. -/
def Alt_n10_J2 : Prop :=
  ∀ (G : Type) [Group G], Item4.InCl G (Alt 10) → ∀ T : Subgroup (G ⧸ solvableRadical G),
    T.Normal → NonabSimple T → centralizer (T : Set (G ⧸ solvableRadical G)) = ⊥ →
      ¬ IsSporadicLike .J2 T

/-- **n = 10** (line 407). "So G = A_10." -/
def Alt_n10 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out → ∀ (G : Type) [Group G], Item4.InCl G (Alt 10) →
    Nonempty (G ≃* Alt 10)

/-! ## II.4. n ≥ 13: T is alternating -/

/-- The properties of `T` that section II.4 uses (line 411): "|T| dividing n!/2 and divisible by
all p in P; by 1.1(a) distinct members of P are nonadjacent in T". -/
def IsCandidate (n : ℕ) (T : Type) [Group T] : Prop :=
  Nat.card T ∣ n.factorial / 2 ∧ (∀ p ∈ PSet n, p ∣ Nat.card T) ∧
    ∀ p ∈ PSet n, ∀ p' ∈ PSet n, p ≠ p' → ¬ ∃ x : T, orderOf x = p * p'

/-- Line 411. "By 1.4 (|P| >= 2, seen from the values below and from the bound in 4.4 for large n)
and 2.3 we have T, normal simple in Ḡ, with |T| dividing n!/2 and divisible by all p in P; by 1.1(a)
distinct members of P are nonadjacent in T." -/
def Alt_4_0 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out → Ext_RosserSchoenfeld →
    ∀ n : ℕ, 13 ≤ n → 2 ≤ (PSet n).card ∧ ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
      ∃ T : Subgroup (G ⧸ solvableRadical G), T.Normal ∧ NonabSimple T ∧ IsCandidate n T

open Polynomial in
/-- `a(e) = 1`: the multiplicity of `Φ_e` in the generic order (line 413) is one. For the Suzuki and
Ree groups and the Tits group `genericOrder` is `0`, and no `e` has this property. -/
def ExpOne (d : LieTypeIndex) (e : ℕ) : Prop :=
  1 ≤ e ∧ cyclotomic e ℤ ∣ genericOrder d ∧ ¬ cyclotomic e ℤ ^ 2 ∣ genericOrder d

/-- **4.1 Lemma** (lines 413-416). "Let n >= 19, p in P, p ≠ r, e = ord_p(q) (so p >= 11). Then e in
E(T), a(e) = 1, and ord_p(r) divides a·e. Distinct members of P∖{r} have distinct e." `T` is "of Lie
type, not a Suzuki or Ree group", nor the Tits group; `q` is `fieldOrder`. -/
def Alt_4_1 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_BroueMalle →
    ∀ n : ℕ, 19 ≤ n → ∀ d : ValidLieTypeIndex, ¬ d.val.UsesHalfFrobenius → IsCandidate n d.Group →
      ∀ p ∈ PSet n, p ≠ d.val.characteristic →
        11 ≤ p ∧ ExpOne d.val (orderOf (d.val.fieldOrder : ZMod p)) ∧
        orderOf (d.val.characteristic : ZMod p) ∣
          d.val.fieldExponent * orderOf (d.val.fieldOrder : ZMod p) ∧
        ∀ p' ∈ PSet n, p' ≠ d.val.characteristic → p' ≠ p →
          orderOf (d.val.fieldOrder : ZMod p') ≠ orderOf (d.val.fieldOrder : ZMod p)

/-- Line 418. "If r in P then v_r(n!) = 1, so T = PSL(2,r). Any other p in P … p = (r+1)/2. So P
has at most the two members r and (r+1)/2, and |P| <= 2. For n >= 19, |P| >= 3 (4.3), so **r ∉ P for
n >= 19**". Difference: the last sentence is not repeated; it follows from `|P| ≤ 2` here and the
values in `Alt_4_3`, `Alt_4_3_large`. Difference: `n ≥ 5`, and a statement on numbers only. -/
def Alt_4_1_char : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : LieTypeIndex, d.Valid → lieOrder d ∣ n.factorial / 2 →
    (∀ p ∈ PSet n, p ∣ lieOrder d) → d.characteristic ∈ PSet n →
      (∃ q, d = .A 1 q ∧ q.exponent = 1) ∧
      (∀ p ∈ PSet n, p ≠ d.characteristic → 2 * p = d.characteristic + 1) ∧
      (PSet n).card ≤ 2

/-- The class `e` of `PSU(m,q)` that corresponds to `j` (line 422): "j in (m/2, m] corresponds to
e = 2j (j odd), j/2 (j ≡ 2 mod 4), j (4 | j)". -/
def twistClass (j : ℕ) : ℕ := if Odd j then 2 * j else if j % 4 = 2 then j / 2 else j

/-- The set `{e : a(e) = 1}` of section 4.2; for `PΩ^±` the set that the source uses as an upper
bound. The rank of `A`, `²A` is `m - 1`. Empty for the Suzuki and Ree groups and the Tits group. -/
def expOneTable : LieTypeIndex → Finset ℕ
  | .A n _ => if n = 1 then {1, 2} else (Finset.Icc 1 (n + 1)).filter fun e ↦ n + 1 < 2 * e
  | .twistedA n _ => ((Finset.Icc 1 (n + 1)).filter fun j ↦ n + 1 < 2 * j).image twistClass
  | .B l _ | .C l _ =>
      (Finset.Icc 1 (2 * l)).filter fun e ↦ l < 2 * Item4.eta e ∧ Item4.eta e ≤ l
  | .D l _ | .twistedD l _ =>
      (Finset.Icc 1 (2 * l)).filter fun e ↦ l - 1 < 2 * Item4.eta e ∧ Item4.eta e ≤ l
  | .G2 _ => {3, 6}
  | .trialityD4 _ => {12}
  | .F4 _ => {8, 12}
  | .E6 _ => {5, 8, 9, 12}
  | .twistedE6 _ => {8, 10, 12, 18}
  | .E7 _ => {5, 7, 8, 9, 10, 12, 14, 18}
  | .E8 _ => {7, 9, 14, 15, 18, 20, 24, 30}
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => ∅

/-- `f(T) = #{e : a(e) = 1}` (line 418), with the upper bound for `PΩ^±` and the bounds of line 434
for the Suzuki and Ree groups: "Sz(2^a): f <= 3 … ²G₂(3^a): f <= 4 … ²F₄(2^a): … f <= 3". The value
at the Tits group is not used. -/
def fBound : LieTypeIndex → ℕ
  | .suzuki _ | .reeF4 _ => 3
  | .reeG2 _ => 4
  | d => (expOneTable d).card

/-- **4.2 Values of f(T)**, the sets (lines 420-433). For `PΩ^±`: "a(e) >= floor((l-1)/η(e)), so
f <= #{e : (l-1)/2 < η(e) <= l}", which is an inclusion. -/
def Alt_4_2 : Prop :=
  ∀ d : LieTypeIndex, d.Valid → ¬ d.UsesHalfFrobenius →
    (∀ e : ℕ, ExpOne d e → e ∈ expOneTable d) ∧
    ((∀ l q, d ≠ .D l q ∧ d ≠ .twistedD l q) → ∀ e ∈ expOneTable d, ExpOne d e)

/-- **4.2 Values of f(T)**, the numbers (lines 421-433). "PSL(2,q): f <= 2." "PSL^±(m,q), m >= 3: …
**f = ceil(m/2)**" and "9 | e only if 9 | j"; the table for `2 ≤ l ≤ 17`; "In general
f <= (3l+5)/4 for B/C and f <= 3l/4 + 2 for D^±"; the exceptional groups: "f = 2, 1, 2, 4, 4, 8,
8". -/
def Alt_4_2_card : Prop :=
  ∀ q : PrimePower,
    fBound (.A 1 q) = 2 ∧
    (∀ m : ℕ, 3 ≤ m → fBound (.A (m - 1) q) = (m + 1) / 2 ∧
      fBound (.twistedA (m - 1) q) = (m + 1) / 2) ∧
    (∀ j : ℕ, 9 ∣ twistClass j → 9 ∣ j) ∧
    (List.range' 2 16).map (fun l ↦ fBound (.B l q)) =
      [1, 3, 3, 5, 4, 6, 6, 8, 7, 9, 9, 11, 10, 12, 12, 14] ∧
    (List.range' 4 14).map (fun l ↦ fBound (.D l q)) =
      [4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 12, 12, 13, 14] ∧
    (∀ l : ℕ, 2 ≤ l → 4 * fBound (.B l q) ≤ 3 * l + 5 ∧ 4 * fBound (.C l q) ≤ 3 * l + 5) ∧
    (∀ l : ℕ, 4 ≤ l → 4 * fBound (.D l q) ≤ 3 * l + 8 ∧ 4 * fBound (.twistedD l q) ≤ 3 * l + 8) ∧
    [fBound (.G2 q), fBound (.trialityD4 q), fBound (.F4 q), fBound (.E6 q), fBound (.twistedE6 q),
      fBound (.E7 q), fBound (.E8 q)] = [2, 1, 2, 4, 4, 8, 8]

/-- Lines 418 and 434. "|P| <= f(T), where f(T) = #{e : a(e) = 1}, or the bound below for Suzuki and
Ree groups." The Suzuki and Ree groups use the cyclic subgroups, and `²G₂(q)` also uses
`2 × PSL(2,q)` with the cyclic subgroups of `PSL(2,q)` (Dickson).
Difference: `|P| ≥ 3`, which the source has from 4.3 for all `n ≥ 19`, is a hypothesis; it gives
`r ∉ P`. -/
def Alt_4_2_P : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori → Ext_Dickson →
    ∀ n : ℕ, 19 ≤ n → 3 ≤ (PSet n).card → ∀ d : ValidLieTypeIndex, d.val ≠ .tits →
      IsCandidate n d.Group → (PSet n).card ≤ fBound d.val

/-- The values of `|P|` for `13 ≤ n ≤ 70` (line 437), as blocks `(first n, last n, |P|)`. -/
def pTable : List (ℕ × ℕ × ℕ) :=
  [(13, 13, 3), (14, 16, 2), (17, 18, 3), (19, 21, 4), (22, 22, 3), (23, 25, 4), (26, 28, 3),
    (29, 30, 4), (31, 33, 5), (34, 36, 4), (37, 37, 5), (38, 40, 4), (41, 42, 5), (43, 45, 6),
    (46, 46, 5), (47, 52, 6), (53, 57, 7), (58, 58, 6), (59, 60, 7), (61, 61, 8), (62, 66, 7),
    (67, 70, 8)]

/-- **4.3 Values of |P|**, `13 ≤ n ≤ 300` (lines 436-441). "71–106: at least 9, and equal to 9 only
for n = 71, 72, 74–78, 82, 86–88, 94–96. … 107–126: at least 12 … 127–201: at least 13 … 202–300:
at least 18". A finite check. -/
def Alt_4_3 : Prop :=
  (∀ b ∈ pTable, ∀ n : ℕ, b.1 ≤ n → n ≤ b.2.1 → (PSet n).card = b.2.2) ∧
  (∀ n : ℕ, 71 ≤ n → n ≤ 106 → 9 ≤ (PSet n).card ∧ ((PSet n).card = 9 →
    n ∈ ({71, 72, 74, 75, 76, 77, 78, 82, 86, 87, 88, 94, 95, 96} : Finset ℕ))) ∧
  (∀ n : ℕ, 107 ≤ n → n ≤ 126 → 12 ≤ (PSet n).card) ∧
  (∀ n : ℕ, 127 ≤ n → n ≤ 201 → 13 ≤ (PSet n).card) ∧
  ∀ n : ℕ, 202 ≤ n → n ≤ 300 → 18 ≤ (PSet n).card

/-- **4.3**, last line (442). "n >= 300: |P| > 0.3n/ln(n/2) (Rosser–Schoenfeld)." -/
def Alt_4_3_large : Prop :=
  Ext_RosserSchoenfeld → ∀ n : ℕ, 300 ≤ n →
    0.3 * (n : ℝ) / Real.log ((n : ℝ) / 2) < ((PSet n).card : ℝ)

/-- **4.4**, the numerical part (lines 445-455). For `n ≥ 300`: "in all cases
f(T) <= max(8, 0.75·sqrt(n) + 2.75)", and this is less than `|P|`. For `71 ≤ n ≤ 300`: "So only
D^±_10 survives, with N = 90, n >= 92 and |P| = 9, so 94 <= n <= 96, r = 2, a = 1." -/
def Alt_4_4_num : Prop :=
  Ext_RosserSchoenfeld → ∀ n : ℕ, 71 ≤ n → ∀ d : LieTypeIndex, d.Valid → d ≠ .tits →
    lieOrder d ∣ n.factorial / 2 →
      (300 ≤ n → (fBound d : ℝ) ≤ max 8 (0.75 * Real.sqrt n + 2.75)) ∧
      (fBound d < (PSet n).card ∨
        (94 ≤ n ∧ n ≤ 96 ∧ d.fieldOrder = 2 ∧ ∃ q, d = .D 10 q ∨ d = .twistedD 10 q))

/-- **4.4** (line 444). "T of Lie type, n >= 71: impossible." The Tits group is in 4.8. -/
def Alt_4_4 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori → Ext_Dickson →
    Ext_RosserSchoenfeld → ∀ n : ℕ, 71 ≤ n → ∀ d : ValidLieTypeIndex, d.val ≠ .tits →
      ¬ IsCandidate n d.Group

/-- **4.5** (line 457). "T of Lie type, 37 <= n <= 70: impossible." -/
def Alt_4_5 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori → Ext_Dickson →
    ∀ n : ℕ, 37 ≤ n → n ≤ 70 → ∀ d : ValidLieTypeIndex, d.val ≠ .tits → ¬ IsCandidate n d.Group

/-- **4.6** (line 465). "T of Lie type, 19 <= n <= 36: impossible." -/
def Alt_4_6 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori → Ext_Dickson →
    ∀ n : ℕ, 19 ≤ n → n ≤ 36 → ∀ d : ValidLieTypeIndex, d.val ≠ .tits → ¬ IsCandidate n d.Group

/-- **4.7** (lines 473-476). "T of Lie type, 13 <= n <= 18: impossible. 11, 13 in P. (4.1's Lemma is
not used …)" Difference: a statement on numbers. Only `|T|` and its divisibility by 11 and 13 are
used, not the nonadjacency. -/
def Alt_4_7 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 18 → ∀ d : LieTypeIndex, d.Valid → d ≠ .tits →
    lieOrder d ∣ n.factorial / 2 → ¬ (11 ∣ lieOrder d ∧ 13 ∣ lieOrder d)

/-- **4.8** (lines 478-486). "T is not sporadic and not the Tits group." Difference: a statement on
numbers; only orders are used. -/
def Alt_4_8 : Prop :=
  ∀ n : ℕ, 13 ≤ n →
    (∀ s : SporadicName, sporadicOrder s ∣ n.factorial / 2 → ¬ ∀ p ∈ PSet n, p ∣ sporadicOrder s) ∧
    ¬ ∀ p ∈ PSet n, p ∣ lieOrder .tits

/-- **4.9 Conclusion** (line 488). "T = A_m. Let p be the largest prime <= n. p | m! gives
m >= p >= 13, and |T| | n!/2 gives m <= n." -/
def Alt_4_9 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori → Ext_Dickson →
    Ext_RosserSchoenfeld → ∀ n : ℕ, 13 ≤ n → ∀ (T : Type) [Group T], NonabSimple T →
      IsCandidate n T →
      ∃ m : ℕ, Nonempty (T ≃* Alt m) ∧ 13 ≤ m ∧ (∀ p : ℕ, p.Prime → p ≤ n → p ≤ m) ∧ m ≤ n

/-! ## II.5. n ≥ 13: end of the proof -/

/-- Line 492. "Let H be the preimage in G of C_Ḡ(T), and G_0 the preimage of T·C_Ḡ(T). G_0/H ≅ A_m,
G/H is A_m or S_m". Difference: stated for any finite group `X` (for `Ḡ`), `m ≥ 5`, `m ≠ 6`, as a
homomorphism `φ : X → S_m` with kernel `C_X(T)` that maps `T` onto `A_m`. The composite of `φ` with
`G → Ḡ` has the kernel `H`, and its image contains `A_m`, so it is `A_m` or `S_m`. -/
def Alt_5_0 : Prop :=
  Ext_Out → ∀ m : ℕ, 5 ≤ m → m ≠ 6 → ∀ (X : Type) [Group X] [Finite X] (T : Subgroup X), T.Normal →
    Nonempty (T ≃* Alt m) → ∃ φ : X →* Equiv.Perm (Fin m),
      φ.ker = centralizer (T : Set X) ∧ T.map φ = alternatingGroup (Fin m)

/-- Line 492. "put δ = |G/H : A_m| in {1,2}. So |H| = n!/(δ·m!), and p ∤ |H|." In the source
`p` is the largest prime `≤ n` (line 488); here it is any member of `P` with `p ≤ m`. `H` is the kernel of `φ : G → S_m`, whose image contains
`A_m`. -/
def Alt_5_H : Prop :=
  ∀ n m p : ℕ, 13 ≤ n → p ∈ PSet n → p ≤ m → m ≤ n →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n.factorial / 2 →
      ∀ φ : G →* Equiv.Perm (Fin m), alternatingGroup (Fin m) ≤ φ.range →
        ∃ δ : ℕ, (δ = 1 ∨ δ = 2) ∧ (alternatingGroup (Fin m)).relIndex φ.range = δ ∧
          Nat.card φ.ker * (δ * m.factorial) = n.factorial ∧ ¬ p ∣ Nat.card φ.ker

/-- **5.1 Proposition** (line 494). "x centralizes H." `x` has order `p`, the largest prime `≤ n`.
Difference: `G` is any group of order `n!/2` with a homomorphism to `S_m` as in 5.0; the proof does
not use `G ∈ cl(S)`. CFSG, orders and Out enter through 2.2. -/
def Alt_5_1 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out → Ext_Nagura →
    ∀ n m p : ℕ, 13 ≤ n → p.Prime → p ≤ n → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) → p ≤ m → m ≤ n →
      ∀ (G : Type) [Group G] [Finite G], Nat.card G = n.factorial / 2 →
        ∀ φ : G →* Equiv.Perm (Fin m), alternatingGroup (Fin m) ≤ φ.range →
          ∀ x : G, orderOf x = p → ∀ h ∈ φ.ker, h * x = x * h

/-- **5.2 End** (lines 504-508). From 5.1 and (*): "This forces m = n. Then |H| = 1/δ, so δ = 1, H
= 1 and G ≅ A_n." The conclusion of 5.1 is a hypothesis here. -/
def Alt_5_2 : Prop :=
  ∀ n m p : ℕ, 13 ≤ n → p ∈ PSet n → p ≤ m → m ≤ n →
    ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
      ∀ φ : G →* Equiv.Perm (Fin m), alternatingGroup (Fin m) ≤ φ.range →
        (∀ x : G, orderOf x = p → ∀ h ∈ φ.ker, h * x = x * h) →
          m = n ∧ φ.ker = ⊥ ∧ Nonempty (G ≃* Alt n)

/-- **The theorem of Part II** (line 316). "Let n >= 5 and G in cl(A_n). Then G is simple. For n =
10 and for n >= 13, moreover G ≅ A_n." -/
def Theorem_Alt : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Out → Ext_Quasisimple → Ext_BroueMalle → Ext_CyclicTori →
    Ext_Dickson → Ext_Thompson → Ext_FeitThompson → Ext_FrobeniusCount → Ext_Nagura →
    Ext_RosserSchoenfeld →
      Fam_Alt ∧ ∀ n : ℕ, n = 10 ∨ 13 ≤ n → ∀ (G : Type) [Group G], Item4.InCl G (Alt n) →
        Nonempty (G ≃* Alt n)

end Kourovka.Blueprint
