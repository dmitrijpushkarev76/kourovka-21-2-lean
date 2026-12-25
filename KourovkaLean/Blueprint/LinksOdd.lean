import KourovkaLean.Blueprint.TextC
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Basic

/-!
# Blueprint: symplectic and orthogonal groups in odd characteristic, the links and the facts about
# `S` shared by TEXTS D, F, H, I

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`: the proofs for item 13 of section 3.1
(lines 95-101), TEXT D 1.2, 1.3 (lines 1158-1173), TEXT F Step 1 (lines 1706-1719), TEXT H Steps 1,
2 (lines 1994-2027), TEXT I section 1 (lines 2177-2198). Statements only.

The four texts prove the same facts about centralizers of elements of prime order for the four
families `PSp_{2n}(q)`, `Ω_{2n+1}(q)`, `PΩ⁺_{2n}(q)`, `PΩ⁻_{2n}(q)`. They are stated once here, for
all `n ≥ 3` (`IsCl`), and in the weak form that the texts use.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean` and `Blueprint/TextB.lean`.
* `S` is `d.Group` with `d = C n q`, `B n q`, `D n q`, `twistedD n q`; `q = d.fieldOrder`, `p =
  d.characteristic`, `f = d.fieldExponent`. "The index of `r`" is `orderOf (q : ZMod r)`, and
  `η(k)` (`Item4.eta`) is `lcm(2,k)/2`.
* The equality `|C_S(x)| = A` is replaced by "divides, up to the prime 2" (`Cl_centralizer`) and a
  criterion for `2 ≁ x` (`Cl_two`).
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Module
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ## The four families -/

/-- `S = PSp_{2n}(q)`, `Ω_{2n+1}(q)`, `PΩ⁺_{2n}(q)` or `PΩ⁻_{2n}(q)`, `q` odd, `n ≥ 3`. -/
def IsCl (d : LieTypeIndex) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ q : PrimePower, q.p ≠ 2 ∧
    (d = .C n q ∨ d = .B n q ∨ d = .D n q ∨ d = .twistedD n q)

/-- "D_nat = natural dimension (2n, 2n+1, 2n)" (line 2166): `2n+1` for `Ω_{2n+1}(q)`, `2n` for the
others. -/
def natDim : LieTypeIndex → ℕ → ℕ
  | .B _ _, n => 2 * n + 1
  | _, n => 2 * n

/-- `T` is `S`, or `S` and `T` are the two groups `PSp_{2n}(q)`, `Ω_{2n+1}(q)` with the same `n`,
`q`: "G is isomorphic to PSp(2n,q) or to Ω_{2n+1}(q) when S is one of these two groups" (line 22).
-/
def LikeS (d d' : LieTypeIndex) : Prop :=
  d' = d ∨ ∃ (n : ℕ) (q : PrimePower), (d = .B n q ∧ d' = .C n q) ∨ (d = .C n q ∧ d' = .B n q)

/-! ## The links -/

/-- `PSp_{2n}(q)`: the group with the index `C n q` is `Sp_{2n}(q)/Z`. From
`TauCeti.TypeCLieIndex.projectiveSymplecticEquivGroup`. -/
def Link_C : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower), d.val = .C n q →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧
      Nonempty (d.Group ≃* Matrix.symplecticGroup (Fin n) F ⧸
        center (Matrix.symplecticGroup (Fin n) F))

/-- The natural module of `Ω_{2n+1}(q)`, `PΩ^{+-}_{2n}(q)`, `q` odd, `n ≥ 3`: a nondegenerate
quadratic form on `F_q^D`, for `D = 2n` of type `+` iff `d = D n q`, and a group `X` of isometries
of determinant 1 and trivial spinor norm, with a homomorphism onto `d.Group` whose kernel is
contained in `{1, -1}`.

TauCeti builds these groups in the spin representation (degree `2^n`) and has no map to the natural
module. Difference: "Omega(U) = ker theta" (line 2174) gives `X = Ω`; only the inclusion of `X` in
the kernel of the spinor norm is needed. `Ext_Simple` and `Ext_Orders` make `d.Group` perfect, and
so every isometry group that maps onto it with kernel in `{1, -1}` contains such an `X`. -/
def Link_BD : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsCl d.val n →
    (∀ q, d.val ≠ .C n q) →
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Invertible (2 : F))
        (Q : QuadraticForm F (Fin (natDim d.val n) → F)) (hQ : Q.Nondegenerate),
        Nat.card F = d.val.fieldOrder ∧
        ((∀ q, d.val ≠ .B n q) → ((∃ q, d.val = .D n q) ↔
          ∃ U : Submodule F (Fin (natDim d.val n) → F), finrank F U = n ∧ ∀ u ∈ U, Q u = 0)) ∧
        ∃ (X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)) (π : X →* d.Group),
          X ≤ (CliffordAlgebra.spinorNorm Q hQ).ker ∧ Function.Surjective π ∧
          ∀ g : X, π g = 1 →
            (∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
              (Fin (natDim d.val n) → F) ≃ₗ[F] (Fin (natDim d.val n) → F)) v = v) ∨
            ∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
              (Fin (natDim d.val n) → F) ≃ₗ[F] (Fin (natDim d.val n) → F)) v = -v

/-! ## Quadratic forms (section 3.1, proofs for item 13) -/

/-- "dimension 2m, type ε: N(0) = q^{2m−1} + ε(q^m − q^{m−1})" (line 97), `m ≥ 1`: the number of
vectors with `Q(v) = 0`. The source uses "every nondegenerate space is H^m …, H^{m−1} ⊥ E" and
proves the count by induction.

Differences: type `+` means that there is a totally singular subspace of dimension `m`. The numbers
`N(c)`, `c ≠ 0`, and the odd dimensions are not stated, because no proof needs them here. -/
def Quad_count : Prop :=
  ∀ (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (Q : QuadraticForm F V) (m : ℕ), Q.Nondegenerate → 1 ≤ m → finrank F V = 2 * m →
      ((∃ U : Submodule F V, finrank F U = m ∧ ∀ u ∈ U, Q u = 0) →
        Nat.card {v : V // Q v = 0} + Nat.card F ^ (m - 1) =
          Nat.card F ^ (2 * m - 1) + Nat.card F ^ m) ∧
      ((¬ ∃ U : Submodule F V, finrank F U = m ∧ ∀ u ∈ U, Q u = 0) →
        Nat.card {v : V // Q v = 0} + Nat.card F ^ m =
          Nat.card F ^ (2 * m - 1) + Nat.card F ^ (m - 1))

/-- "It has plus type exactly when (−1)^m·disc is a square" (line 100; also (E6) of TEXT I, line
2174), `q` odd. The discriminant is the product of the `Q(b_i)` for an orthogonal basis `b`, modulo
squares. -/
def Quad_type : Prop :=
  ∀ (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (m : ℕ)
    (b : Basis (Fin (2 * m)) F V), Odd (Nat.card F) → Q.Nondegenerate →
      (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) →
      ((∃ U : Submodule F V, finrank F U = m ∧ ∀ u ∈ U, Q u = 0) ↔
        IsSquare ((-1 : F) ^ m * ∏ i, Q (b i)))

/-! ## Centralizers -/

/-- The order of `Isom(C_V(x))` for `x` of prime order `u` with index `e` and `lcm(2,e) > n`: of
`Sp_{2m}(q)`, `SO_{2m+1}(q)`, `SO^{+-}_{2m}(q)`, `m = n - lcm(2,e)/2`. `[V,x]` has type `-` for `e`
even and `+` for `e` odd, and `C_V(x)` has type `+` iff the types of `V` and `[V,x]` are equal.
`omegaOrder` is `|SO^{+-}_{2m}(q)|` for `q` odd. Compare `centOrder` in `Blueprint/PartIIIA.lean`.
-/
def isoOrder : LieTypeIndex → ℕ → ℕ
  | .C n q, e | .B n q, e => spOrder q.card (n - Nat.lcm 2 e / 2)
  | .D n q, e => omegaOrder (Odd e) q.card (n - Nat.lcm 2 e / 2)
  | .twistedD n q, e => omegaOrder (Even e) q.card (n - Nat.lcm 2 e / 2)
  | _, _ => 0

/-- `|C_W| · |Isom(C_V(x))|` with `C_W` cyclic of order `q^{e*/2} + 1` for `e` even, `q^{e*/2} - 1`
for `e` odd, `e* = lcm(2,e)`. -/
def centOdd (d : LieTypeIndex) (e : ℕ) : ℕ := cycOrder d.fieldOrder e * isoOrder d e

/-- `C_V(x)` is so small that `Isom(C_V(x))` is a `p'`-group: `dim [V,x] = 2n`, or `2n-2` for the
types `D`, `²D`. These are the cases of TEXT D, 1.2, TEXT F, (1.1), TEXT H, Step 2, TEXT I, (1.7),
(1.8). -/
def SmallU (d : LieTypeIndex) (n e : ℕ) : Prop :=
  Nat.lcm 2 e = 2 * n ∨ (Nat.lcm 2 e + 2 = 2 * n ∧ ∃ q, d = .D n q ∨ d = .twistedD n q)

/-- **Centralizers**: TEXT D, **1.2** (line 1158), TEXT F, **(1.1)** (line 1713), TEXT H, Step 2
(line 2017: "Then C(g) = C_W …, and it has order prime to p"), TEXT I, **(1.3)**, **(1.7)** (lines
2183, 2191: "In all cases C(g) = C_W × Isom(U), C_W cyclic of determinant 1").

Difference: the source has `|C_S(x)| = centOdd / d`, `d = diagNumber`, with Lang's theorem for the
last factor 2. Here "divides `centOdd`". The division by `d` matters only for the prime 2, and that
is `Cl_two`. -/
def Cl_centralizer : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsCl d.val n →
    ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u → n < Nat.lcm 2 (orderOf
      (d.val.fieldOrder : ZMod u)) → SmallU d.val n (orderOf (d.val.fieldOrder : ZMod u)) →
        Nat.card (centralizer {x}) ∣ centOdd d.val (orderOf (d.val.fieldOrder : ZMod u))

/-- **Nonadjacency to 2**: TEXT D, **1.3 (c)** (line 1171), the 2-part of TEXT F, **(1.2)** and (1.3
b) (lines 1716, 1719), TEXT H, Step 2 (lines 2019-2027), TEXT I, **(1.8)** (lines 2193-2198).

If neither `|C_W|` nor `|Isom(C_V(x))|` is divisible by 4, no element of order 2 commutes with `x`.
The involutions of `C_Ω(x)` are among `-1`, `-1_W`, `-1_U`, and `-1_W ∉ Ω`: "-1_W is not in Omega iff
disc(W) is a nonsquare" (line 2021). If `-1` is in the group `X` of `Link_BD`, its image is central in the simple group
`d.Group`, so it is trivial. -/
def Cl_two : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsCl d.val n →
    ∀ u : ℕ, u.Prime → n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) →
      SmallU d.val n (orderOf (d.val.fieldOrder : ZMod u)) →
      ¬ 4 ∣ cycOrder d.val.fieldOrder (orderOf (d.val.fieldOrder : ZMod u)) →
      ¬ 4 ∣ isoOrder d.val (orderOf (d.val.fieldOrder : ZMod u)) → Nonadjacent d.Group 2 u

/-- **Distinct J-classes are nonadjacent**: TEXT H, **Step 1** (line 1994), TEXT I, **(1.4)** (line
2185). "Primes with distinct indices in J are nonadjacent", `J = {k : n/2 < eta(k) <= n}`.

Difference: also for `PΩ⁻_{2n}(q)`, and for `PΩ⁺_{2n}(q)` with any `n ≥ 3`; the proof is the same.
For a prime `x` dividing `|S|` the condition `eta(k) ≤ n` holds. -/
def Cl_J : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsCl d.val n →
    ∀ x y : ℕ, x.Prime → y.Prime → n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod x)) →
      n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod y)) →
      orderOf (d.val.fieldOrder : ZMod x) ≠ orderOf (d.val.fieldOrder : ZMod y) →
        Nonadjacent d.Group x y

/-- **Orders of p-elements**: TEXT F, (4.1) (line 1728), TEXT H, **(F2)** (line 1989), TEXT I,
**(1.2)** (line 2181). "p-elements of S have order at most p^kappa, where p^kappa is the least power
of p with p^kappa >= D_nat; so p^kappa < p*D_nat."

Difference: only for `S`; for sections of `G` this follows by `III_L1`, resp. `InOmega`. -/
def Cl_p_elements : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsCl d.val n →
    (∀ x : d.Group, IsPiElt {d.val.characteristic} x →
      orderOf x ∣ d.val.characteristic ^ Nat.clog d.val.characteristic (natDim d.val n)) ∧
    d.val.characteristic ^ (Nat.clog d.val.characteristic (natDim d.val n) - 1) < natDim d.val n

/-! ## General lemmas -/

/-- **(E3) Steinberg** (line 1133: "A finite reductive group in characteristic p has exactly (its
p-part)^2 p-elements") for the simple groups on the list; used in TEXT D, 3.5 (line 1214: "S is
Spin_8^+(q) modulo a central p'-subgroup, so it has the same number q^24 of p-elements").

Difference: for every group on the list except the Tits group. `Ext_ConnectedCentralizers`, with `s
= 1`, says that the ambient group is connected reductive; `Ext_Quasisimple` says that `X^F` is
perfect and `|Z(X^F)| = d`, a number prime to `p`. -/
def Lie_unipotent : Prop :=
  Ext_UnipotentCount → Ext_ConnectedCentralizers → Ext_Quasisimple →
    ∀ d : ValidLieTypeIndex, d.val ≠ .tits →
      Nat.card {x : d.Group // IsPiElt {d.val.characteristic} x} =
        rPart d.val.characteristic (Nat.card d.Group) ^ 2

/-- **Semiregular action**: TEXT D, **3.1** (line 1201), TEXT I, **Lemma FP** (line 2211). "Let V =
X/Y be an r-chief factor of G with X ≤ K, and v ≠ r a prime not dividing |K| and nonadjacent to r.
Then no element of order v in G centralizes a nonzero element of V, and |V| ≡ 1 mod |S|_v."

Differences: any normal section of `r`-power order, only `v ∤ |Y|` is assumed, and nonadjacency is
in `G`. -/
def Semiregular : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (r v : ℕ), r.Prime → v.Prime → r ≠ v → Nonadjacent G r v →
    ∀ A B : Subgroup G, A.Normal → B.Normal → B ≤ A → ¬ v ∣ Nat.card B →
      ∀ m : ℕ, B.relIndex A = r ^ m →
        (∀ y : G, orderOf y = v → ∀ a ∈ A, y * a * y⁻¹ * a⁻¹ ∈ B → a ∈ B) ∧
        r ^ m ≡ 1 [MOD rPart v (Nat.card G)]

/-- **(6.1)** of TEXT C (line 1048), used in TEXT F, Step 5 (line 1733) and TEXT H, Step 6 (a) (line
2061: "If s_0 did not divide |T|, then by (4.0) an element of order s_0 would centralize a p-element
of T, which is impossible"), for any finite group `G` and a prime `v` with `p ≁ v`. From `C_40`.

Difference: the hypothesis is that every name of `T` on the list has characteristic `p`. The second
clauses of `F_43` and `H_5` give this. `C_40` gives only some name of `T`, and that a group has no two
names in different characteristics is not on the external list. -/
def Socle_dvd : Prop :=
  Ext_CA → Ext_Simple → Ext_Quasisimple → ∀ (G : Type) [Group G] [Finite G],
    TauCeti.IsAlmostSimple (Rbar G) → ∀ p : ℕ,
      (∀ d : ValidLieTypeIndex, Nonempty (Soc G ≃* d.Group) → d.val.characteristic = p) →
        ∀ v : ℕ, v.Prime → 5 ≤ v → v ∣ Nat.card (Rbar G) → Nonadjacent G p v →
          v ∣ Nat.card (Soc G)

end Kourovka.Blueprint
