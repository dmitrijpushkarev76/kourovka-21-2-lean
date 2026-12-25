import KourovkaLean.Blueprint.PartIII

/-!
# Blueprint: Vol. I, Part T1 (`PSL(3,q)`, `PSU(3,q)`, `q` odd), with the lemmas shared by TEXTS A-C

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 222-626. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`. `Item4.InCl G S` is "|G| = |S| and there is
  a bijection φ : G → S such that |x| divides |φ(x)|" (line 235).
* `S` is `d.Group` for `d = A 2 q` or `twistedA 2 q`, and `n = |S|` is `lieOrder d`
  (`Ext_Orders`). Its simplicity, a textbook fact in the source (line 253), is `Ext_Simple`.
* `εq` is `ordBase d`, `d` of the source is `diagNumber d`, and the set `π` of line 263 is the set
  of the primes `t` with `IsU1 d t`, that is `ord_t(εq) = 3`; `T1_1` contains that these are the
  prime divisors of `c`.
* "F(G) = 1" is `solvableRadical G = ⊥`. For a finite group both say that there is no minimal normal
  subgroup which is elementary abelian.
* `a(r)` is `(lieOrder d).factorization r`, `n_r` is `rPart r (lieOrder d)`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ## Lemmas shared by Part T1 and TEXTS A, B, C -/

/-- "The set σ is *isolated* in a group X if every element of X whose order is divisible by some
prime of σ is a σ-element" (line 275; TEXT A, 1.4, line 653). -/
def PiIsolated (X : Type) [Group X] (s : Set ℕ) : Prop :=
  ∀ x : X, (∃ t ∈ s, t.Prime ∧ t ∣ orderOf x) → IsPiElt s x

/-- The number of nontrivial σ-elements. -/
noncomputable def piCount (X : Type) [Group X] (s : Set ℕ) : ℕ :=
  Nat.card {x : X // x ≠ 1 ∧ IsPiElt s x}

/-- **Lemma 4 (d), (e)** (lines 355-356) and TEXT A, **1.4** (line 653). "(d) π is isolated in G,
and G has exactly n(c−1)/(3c) nontrivial π-elements. (e) If y is a nontrivial π-element of G, then
C_G(y) is a π-group." "If π is isolated in S, it is isolated in G, and G and S have equally many
nontrivial π-elements."

Differences: `S` is any finite group and `π` any set of numbers isolated in `S`; the number itself
is in `T1_2`, resp. `A_15`. Parts (a) and (b) of Lemma 4 are proved: (a) is `Alt_1_1` (b) and
`III_L1` (b), (b) is `Lemma_I1` (c). -/
def T1_4_isolated : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S → ∀ s : Set ℕ, PiIsolated S s →
    PiIsolated G s ∧ piCount G s = piCount S s ∧
      ∀ y : G, y ≠ 1 → IsPiElt s y → ∀ z ∈ centralizer {y}, IsPiElt s z

/-- **Lemma 4 (c)** (line 354) and TEXT A, **1.3** (line 651). "If M is a normal subgroup of G of
index m, then every element of G of order prime to m lies in M. Hence S has at most n/m elements of
order prime to m." The case of a prime index is in `Lemma_I1`. -/
def T1_4_index : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    ∀ M : Subgroup G, M.Normal →
      (∀ x : G, (orderOf x).Coprime M.index → x ∈ M) ∧
        Nat.card {y : S // (orderOf y).Coprime M.index} * M.index ≤ Nat.card S

/-- **Lemma 6** (line 403) and TEXT A, **1.6** (line 671). "Let p and r be different odd primes and
let k ≥ 1. Then |GL(k,r)|ₚ < r^k." -/
def T1_6 : Prop :=
  ∀ p r k : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → p ≠ r → 1 ≤ k →
    rPart p (Nat.card (GL (Fin k) (ZMod r))) < r ^ k

/-- The common part of **Proposition 8** (lines 427-431) and TEXT A, section 3 (line 696): "GK(G) is
disconnected, and the component π₁ containing 2 is disjoint from π." "G is neither Frobenius nor
2-Frobenius." "Then T is a nonabelian simple normal subgroup of G. As m is a π₁-number and π₁ ∩ π =
∅, m is prime to c."

Differences: `G` is any finite group of even order with `F(G) = 1` and `π` any set isolated in `G`,
without 2, containing a prime divisor of `|G|`. "R nilpotent" is not a part of `Ext_GruenbergKegel`;
it follows from Thompson's theorem, because an element of prime order `t ∈ π` acts on the normal
π₁-subgroup `R` without fixed points. -/
def T1_simpleNormal : Prop :=
  Ext_Thompson → Ext_GruenbergKegel → ∀ (G : Type) [Group G] [Finite G] (s : Set ℕ),
    Even (Nat.card G) → 2 ∉ s → (∃ t ∈ s, t.Prime ∧ t ∣ Nat.card G) → PiIsolated G s →
      solvableRadical G = ⊥ →
        ∃ T : Subgroup G, T.Normal ∧ NonabSimple T ∧ ∀ r : ℕ, r.Prime → r ∣ T.index → r ∉ s

/-- "|T|ᵣ = u^N" (line 473), with `N = topM` from the table (lines 445-461). For characteristic 2
this is contained in `III_table`. Also used in TEXT A, 4.4, TEXT B, sections 4 and 5, TEXT C,
sections 5 and 6. The Tits group is excluded (`|T|_2 = 2^11`). -/
def Lie_charPart : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → d ≠ .tits →
    rPart d.characteristic (lieOrder d) = d.fieldOrder ^ topM d

/-- **(7)** (line 475): "|T| < (|T|ᵣ)³ if T is a group of Lie type of characteristic r." The same is
the bound of TEXT A, 4.3 (line 747) and the first half of TEXT B, Lemma 3 (line 843).

Difference: the Tits group is included. -/
def Lie_cube : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange →
    lieOrder d < rPart d.characteristic (lieOrder d) ^ 3

/-! ## 1, 2. Facts about `S` -/

/-- `S = PSL(3,q)` or `PSU(3,q)`, `q` odd (line 261). -/
def InT1 (d : LieTypeIndex) : Prop :=
  ∃ q : PrimePower, q.p ≠ 2 ∧ (d = .A 2 q ∨ d = .twistedA 2 q)

/-- "D = q² + εq + 1, c = D/d" (line 263). -/
def t1C (d : LieTypeIndex) : ℕ := (ordBase d ^ 2 + ordBase d + 1).natAbs / diagNumber d

/-- **(1), (2)** (lines 267, 271). "n = … = q³(q−ε)²(q+ε)c", "n < q⁸/d ≤ q⁸". -/
def T1_order : Prop :=
  ∀ d : LieTypeIndex, InT1 d →
    lieOrder d = d.fieldOrder ^ 3 * (ordBase d - 1).natAbs ^ 2 * (ordBase d + 1).natAbs * t1C d ∧
      lieOrder d * diagNumber d < d.fieldOrder ^ 8

/-- **Lemma 1** (lines 281-285). "(a) gcd(c, 6q(q²−1)) = 1. Hence c is odd, 3 ∤ c, 2 ∉ π, and
gcd(c, n/c) = 1; so n_t = c_t for every t ∈ π. (b) If t ∈ π, then εq has multiplicative order 3
modulo t. Hence t ≡ 1 (mod 6). (c) c ≥ 7. In particular π is not empty."

Difference: the converse in (b) is added, because `π` is given by the order here. -/
def T1_1 : Prop :=
  ∀ d : LieTypeIndex, InT1 d →
    (t1C d).Coprime (6 * d.fieldOrder * (d.fieldOrder ^ 2 - 1)) ∧
    (∀ t : ℕ, t.Prime → (t ∣ t1C d ↔ IsU1 d t)) ∧
    (∀ t : ℕ, IsU1 d t → t % 6 = 1 ∧ rPart t (lieOrder d) = rPart t (t1C d)) ∧
    7 ≤ t1C d

/-- **Lemma 2** (lines 293-300). "Let t ∈ π, let x ∈ S have order t, and put C = C_S(x). (a) C is
cyclic of order c. (b) C_S(u) = C for every 1 ≠ u ∈ C. Hence two different conjugates of C meet
trivially. (c) If x′ ∈ S has prime order t′ ∈ π, then C_S(x′) is conjugate to C in S. (d) π is
isolated in S, and every nontrivial π-element of S lies in exactly one conjugate of C. (e) |N_S(C) :
C| = 3. (f) S has exactly n(c−1)/(3c) nontrivial π-elements."

The equality `|C| = c` is needed for (f). `III_centralizers_A` gives `|C| ∣ c`, and `TrackD/TorusS.lean`
gives a cyclic subgroup of `C` of order at least `c`. Later proofs use only (d) and (f). -/
def T1_2 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InT1 d.val →
    (∀ (t : ℕ) (x : d.Group), IsU1 d.val t → orderOf x = t →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = t1C d.val ∧
      (∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x}) ∧
      (∀ (t' : ℕ) (x' : d.Group), IsU1 d.val t' → orderOf x' = t' →
        ∃ g : d.Group, centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom) ∧
      (∀ w : d.Group, w ≠ 1 → IsPiElt {t | IsU1 d.val t} w →
        ∃! H : Subgroup d.Group, w ∈ H ∧
          ∃ g : d.Group, H = (centralizer {x}).map (MulAut.conj g).toMonoidHom) ∧
      Nat.card (normalizer (centralizer {x} : Set d.Group)) = 3 * t1C d.val) ∧
    PiIsolated d.Group {t | IsU1 d.val t} ∧
    piCount d.Group {t | IsU1 d.val t} * (3 * t1C d.val) = Nat.card d.Group * (t1C d.val - 1)

/-- **Lemma 3** (line 326). "More than n/3 elements of S have order prime to 3." -/
def T1_3 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InT1 d.val →
    Nat.card d.Group < 3 * Nat.card {y : d.Group // (orderOf y).Coprime 3}

/-! ## 4. The arithmetic lemma -/

/-- **Lemma 5** (line 372). "Let r be a prime with r ∤ c, and let b be an integer with 0 < b < a(r)
and r^b ≡ 1 (mod c). Then r = 2, b = 3, c = 7, and S = PSU(3,3) or S = PSU(3,5)." -/
def T1_5 : Prop :=
  ∀ d : LieTypeIndex, InT1 d → ∀ r b : ℕ, r.Prime → ¬ r ∣ t1C d → 0 < b →
    b < (lieOrder d).factorization r → r ^ b ≡ 1 [MOD t1C d] →
      r = 2 ∧ b = 3 ∧ t1C d = 7 ∧ ∃ q, d = .twistedA 2 q ∧ (q.card = 3 ∨ q.card = 5)

/-! ## 5, 6. Steps 1 and 2 -/

/-- **Proposition 7** (line 409). "If G ∈ cl(S), then F(G) = 1." -/
def T1_7 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InT1 d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group → solvableRadical G = ⊥

/-- **Proposition 8** (line 425). "If G ∈ cl(S), then G has a normal subgroup T that is a nonabelian
simple group, and |G : T| ∈ {1, 2}." -/
def T1_8 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Thompson → Ext_GruenbergKegel →
    ∀ d : ValidLieTypeIndex, InT1 d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∃ T : Subgroup G, T.Normal ∧ NonabSimple T ∧ (T.index = 1 ∨ T.index = 2)

/-! ## 7. Simple groups of order `|S|` or `|S|/2` -/

/-- **Proposition 9 (A)** (line 481): "T is not an alternating group", for the numbers. -/
def T1_9A : Prop :=
  ∀ d : LieTypeIndex, InT1 d → ∀ k m : ℕ, 5 ≤ k → (m = 1 ∨ m = 2) →
    k.factorial / 2 * m ≠ lieOrder d

/-- **Proposition 9 (B)** (line 489): "T is neither a sporadic group nor the Tits group", for the
numbers. -/
def T1_9B : Prop :=
  ∀ d : LieTypeIndex, InT1 d → ∀ m : ℕ, (m = 1 ∨ m = 2) →
    (∀ s : SporadicName, sporadicOrder s * m ≠ lieOrder d) ∧ lieOrder .tits * m ≠ lieOrder d

/-- **Proposition 9 (C)** (line 534): "T is not a group of Lie type of characteristic r ≠ p", for
the numbers. The Tits group is included. -/
def T1_9C : Prop :=
  ∀ d d' : LieTypeIndex, InT1 d → d'.InStandardRange → d'.characteristic ≠ d.characteristic →
    ∀ m : ℕ, (m = 1 ∨ m = 2) → lieOrder d' * m ≠ lieOrder d

/-- **Proposition 9 (D)** (line 551), for the numbers: a group of Lie type of characteristic `p` and
order `n` or `n/2` has the type of `S`, and `m = 1` ("so m = 1. This is the assertion of the
proposition", line 583). -/
def T1_9D : Prop :=
  ∀ d d' : LieTypeIndex, InT1 d → d'.InStandardRange → d'.characteristic = d.characteristic →
    ∀ m : ℕ, (m = 1 ∨ m = 2) → lieOrder d' * m = lieOrder d → m = 1 ∧ d' = d

/-- **Proposition 9** (line 439). "Let m ∈ {1, 2}, and let T be a nonabelian finite simple group of
order n/m. Then m = 1 and T ≅ S." -/
def T1_9 : Prop :=
  Ext_CFSG → Ext_Orders → ∀ d : ValidLieTypeIndex, InT1 d.val →
    ∀ (T : Type) [Group T], NonabSimple T → ∀ m : ℕ, (m = 1 ∨ m = 2) →
      Nat.card T * m = lieOrder d.val → m = 1 ∧ Nonempty (T ≃* d.Group)

/-! ## 8. The Theorem -/

/-- **Theorem of Part T1** (lines 239, 595). "Let q be an odd prime power, let S = PSL(3,q) or S =
PSU(3,q), and let G ∈ cl(S). Then G ≅ S. In particular, G is simple." -/
def Theorem_T1 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Thompson → Ext_GruenbergKegel →
    ∀ d : ValidLieTypeIndex, InT1 d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `T1`. -/
def T1_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Thompson → Ext_GruenbergKegel → Fam .T1

end Kourovka.Blueprint
