import KourovkaLean.Item1.Statements
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Item 4: statements only

Sources (`kourovka-21-2/text/volume_1_odd_characteristic.md`):
* TEXT I, (3.1) and (3.2) (lines 2219 and 2225), with section 0 and section 1 of TEXT I;
* TEXT L, Proposition 2.4 (line 2615), with sections 1 and 2 of TEXT L.
-/

universe u v

namespace Kourovka.Item4

open Finset

/-! ## TEXT I -/

/-- "G ∈ cl(S) means |G| = |S| and there is a bijection f : G → S with |x| dividing |f(x)| for every
x ∈ G" (Vol. I, line 3). -/
def InCl (G : Type u) (S : Type v) [Group G] [Group S] : Prop :=
  Nat.card G = Nat.card S ∧ ∃ f : G ≃ S, ∀ x, orderOf x ∣ orderOf (f x)

/-- The two families of Statement M: "(BC) denotes PSp(2n,q) or Ω_{2n+1}(q) with n ≥ 4", "(D+)
denotes PΩ^+_{2n}(q) with n ≥ 6 even". -/
inductive Family
  | BC
  | Dplus

/-- "p odd", `q = p^f`, and the range of `n`. -/
structure Range (F : Family) (p f n : ℕ) : Prop where
  prime : p.Prime
  odd : p ≠ 2
  f_pos : 1 ≤ f
  n_range : match F with
    | .BC => 4 ≤ n
    | .Dplus => 6 ≤ n ∧ Even n

/-- "L = n (BC), L = n-1 (D+)". -/
def L (F : Family) (n : ℕ) : ℕ :=
  match F with
  | .BC => n
  | .Dplus => n - 1

/-- "the *index* of r is ord_r(q)", `q = p^f`. -/
noncomputable def index (p f r : ℕ) : ℕ := orderOf ((p ^ f : ℕ) : ZMod r)

/-- "eta(k) = k (k odd), k/2 (k even)". -/
def eta (k : ℕ) : ℕ := if Odd k then k else k / 2

/-- "J = {k : n/2 < eta(k) <= L}". -/
def J (F : Family) (n : ℕ) : Set ℕ := {k | n < 2 * eta k ∧ eta k ≤ L F n}

/-- The class u* (§3.2): "in (BC), u* = 2n if n is even or q ≡ 1 mod 4, and u* = n otherwise; in
(D+), u* = 2n−2 if q ≡ 1 mod 4, and u* = n−1 otherwise". -/
def uStar (F : Family) (p f n : ℕ) : ℕ :=
  match F with
  | .BC => if Even n ∨ p ^ f % 4 = 1 then 2 * n else n
  | .Dplus => if p ^ f % 4 = 1 then 2 * n - 2 else n - 1

/-- The facts about `S` from section 1 of TEXT I that the proofs of (3.1) and (3.2) use. In the
source `S` is one of the groups PSp_{2n}(q), Ω_{2n+1}(q), PΩ^+_{2n}(q) and these facts are proved
in section 1, from the order formulas (E1) and linear algebra. Here `S` is any finite group with
these properties. They are proved for the groups of the source in `TrackE/ISFacts.lean`. -/
structure SFacts (F : Family) (p f n : ℕ) (S : Type v) [Group S] : Prop where
  /-- (1.1): the orders `q^{n²} ∏_{i≤n}(q^{2i}-1)/2` and `q^{n(n-1)}(q^n-1) ∏_{i≤n-1}(q^{2i}-1)/4`. -/
  order : match F with
    | .BC => Nat.card S * 2 = (p ^ f) ^ n ^ 2 * ∏ i ∈ Icc 1 n, ((p ^ f) ^ (2 * i) - 1)
    | .Dplus => Nat.card S * 4 = (p ^ f) ^ (n * (n - 1)) * ((p ^ f) ^ n - 1) *
        ∏ i ∈ Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1)
  /-- (1.2): "p-elements of S have order at most p^kappa … p^kappa < p*D_nat <= p(2n+1)". -/
  p_elements : ∀ (x : S) (k : ℕ), orderOf x = p ^ k → p ^ k < p * (2 * n + 1)
  /-- Part (b) of the proof of (3.1), from (1.3), for (BC): no element of order `p²x` for a prime
  `x` of class `2n-2`. -/
  no_p_sq : F = .BC → ∀ x : ℕ, x.Prime → index p f x = 2 * n - 2 → Nonadjacent S (p ^ 2) x
  /-- (1.4): "Distinct J-classes are nonadjacent." -/
  classes : ∀ x y : ℕ, x.Prime → y.Prime → index p f x ∈ J F n → index p f y ∈ J F n →
    index p f x ≠ index p f y → Nonadjacent S x y
  /-- (1.7): "p ~/ class 2L, and p ~/ class L when L is odd". -/
  p_classes : ∀ x : ℕ, x.Prime →
    (index p f x = 2 * L F n ∨ (Odd (L F n) ∧ index p f x = L F n)) → Nonadjacent S p x

/-- **TEXT I, (3.1).** "No prime of class 2L, of class L (L odd) or of class u* divides |K|", under
"From now on assume p | |K|."

Differences:
1. `S` is not a concrete classical group but any finite group with `SFacts`.
2. No hypothesis for Zsigmondy (E2), Frobenius complements (E3) or Hall's theorem (E4). -/
def TextI_31 : Prop :=
  ∀ (F : Family) (p f n : ℕ), Range F p f n →
    ∀ (G : Type u) (S : Type v) [Group G] [Group S] [Finite G] [Finite S],
      SFacts F p f n S → InCl G S → p ∣ Nat.card (solvableRadical G) →
      ∀ r : ℕ, r.Prime →
        (index p f r = 2 * L F n ∨ (Odd (L F n) ∧ index p f r = L F n) ∨
          index p f r = uStar F p f n) →
        ¬ r ∣ Nat.card (solvableRadical G)

/-- `A/B` is a chief factor of `G`: `B < A` are normal and no normal subgroup lies strictly
between. -/
structure IsChiefFactor {G : Type u} [Group G] (A B : Subgroup G) : Prop where
  normal_top : A.Normal
  normal_bot : B.Normal
  lt : B < A
  min : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A

/-- **TEXT I, (3.2).** "Every G-chief factor V = A/B, B < A <= K, of p-power order has
F_p-dimension divisible by 2Lf. Hence |K|_p = q^{2Lj} with 1 <= j <= n/2, and
|Gbar|_p = q^{L(n-2j)}."

Differences: as in (3.1). The dimension of `V` is the `m` with `|A : B| = p^m`; `|X|_p` is
`p ^ (Nat.card X).factorization p`; `j ≤ n/2` is `2j ≤ n`. -/
def TextI_32 : Prop :=
  ∀ (F : Family) (p f n : ℕ), Range F p f n →
    ∀ (G : Type u) (S : Type v) [Group G] [Group S] [Finite G] [Finite S],
      SFacts F p f n S → InCl G S → p ∣ Nat.card (solvableRadical G) →
      (∀ A B : Subgroup G, IsChiefFactor A B → A ≤ solvableRadical G →
        ∀ m : ℕ, B.relIndex A = p ^ m → 2 * L F n * f ∣ m) ∧
      ∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ n ∧
        p ^ (Nat.card (solvableRadical G)).factorization p = (p ^ f) ^ (2 * L F n * j) ∧
        p ^ (solvableRadical G).index.factorization p = (p ^ f) ^ (L F n * (n - 2 * j))

/-! ## TEXT L, Proposition 2.4 -/

/-- The solvable radical is normal, so `G/K` is a group. -/
instance solvableRadical_normal (G : Type u) [Group G] : (solvableRadical G).Normal :=
  Subgroup.sSup_normal _ fun _ h ↦ h.1

/-- The field `F̄_p`. -/
abbrev Fbar (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

/-- A linear representation is irreducible: the space is nonzero and has no proper nonzero
invariant subspace. -/
def Irred {K X W : Type*} [Field K] [Group X] [AddCommGroup W] [Module K W]
    (ρ : X →* Module.End K W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule K W, (∀ x, ∀ w ∈ U, ρ x w ∈ U) → U = ⊥ ∨ U = ⊤

/-- "T has a nontrivial irreducible projective representation over F̄_p of degree" `d`: a nontrivial
homomorphism `T → PGL_d` such that no proper nonzero subspace is invariant under all matrices
lying over its image. -/
def HasIrredProjRep (p : ℕ) [Fact p.Prime] (T : Type v) [Group T] (d : ℕ) : Prop :=
  ∃ θ : T →* Matrix.ProjGenLinGroup (Fin d) (Fbar p), (∃ t, θ t ≠ 1) ∧ 0 < d ∧
    ∀ U : Submodule (Fbar p) (Fin d → Fbar p),
      (∀ (t : T) (g : GL (Fin d) (Fbar p)), Matrix.ProjGenLinGroup.mk g = θ t →
        ∀ w ∈ U, (g : Matrix (Fin d) (Fin d) (Fbar p)).mulVec w ∈ U) → U = ⊥ ∨ U = ⊤

/-- First alternative in (A): "X̄ is a perfect central extension of T acting faithfully and
irreducibly on W (dim W <= D)". -/
def CentralExtRep (p : ℕ) [Fact p.Prime] (T : Type v) [Group T] (D : ℕ) : Prop :=
  ∃ (X : Type) (_ : Group X) (_ : Finite X) (φ : X →* T) (d : ℕ)
    (ρ : X →* Module.End (Fbar p) (Fin d → Fbar p)),
    Function.Surjective φ ∧ φ.ker ≤ Subgroup.center X ∧ ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ ∧
      d ≤ D ∧ Function.Injective ρ ∧ Irred ρ

/-- Second alternative in (A): "T acts faithfully and transitively on a set of t points,
2 <= t <= D, and then T has a nontrivial irreducible F̄_p-representation of degree <= t - 1". -/
def PermRep (p : ℕ) [Fact p.Prime] (T : Type v) [Group T] (D : ℕ) : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ t ≤ D ∧
    (∃ σ : T →* Equiv.Perm (Fin t), Function.Injective σ ∧ ∀ i j, ∃ x, σ x i = j) ∧
    ∃ (d : ℕ) (ρ : T →* Module.End (Fbar p) (Fin d → Fbar p)),
      d ≤ t - 1 ∧ Irred ρ ∧ ∃ x, ρ x ≠ 1

/-- Alternative (C): "There are a prime r ≠ p and m' >= 1 with r^{m'} <= D such that T is a quotient
of a subgroup of Sp(2m', r). In particular every prime dividing |T| is at most
r^{m'} + 1 <= D + 1, and |T| <= |Sp(2m', r)| < r^{m'(2m'+1)} <= D^{2m'+1}, m' <= log_2 D." The last
bound is written `2^{m'} ≤ D`. -/
def SymplecticCase (p : ℕ) (T : Type v) [Group T] (D : ℕ) : Prop :=
  ∃ r m : ℕ, r.Prime ∧ r ≠ p ∧ 1 ≤ m ∧ r ^ m ≤ D ∧
    (∃ (H : Subgroup (Matrix.symplecticGroup (Fin m) (ZMod r))) (φ : H →* T),
      Function.Surjective φ) ∧
    (∀ l : ℕ, l.Prime → l ∣ Nat.card T → l ≤ r ^ m + 1) ∧ r ^ m + 1 ≤ D + 1 ∧
    Nat.card T ≤ Nat.card (Matrix.symplecticGroup (Fin m) (ZMod r)) ∧
    Nat.card (Matrix.symplecticGroup (Fin m) (ZMod r)) < r ^ (m * (2 * m + 1)) ∧
    r ^ (m * (2 * m + 1)) ≤ D ^ (2 * m + 1) ∧ 2 ^ m ≤ D

/-- **TEXT L, Proposition 2.4 (dichotomy).** "One of the following holds. (A) T has a nontrivial
irreducible projective representation over F̄_p of degree <= D. More precisely: either …, or …. (C) …"

Setting (TEXT L, sections 1 and 2): `p` an odd prime, `K` the solvable radical of `G`, `T` a normal
nonabelian simple subgroup of `Ḡ = G/K`, `V = A/B` a `p`-chief factor of `G` with `A ≤ K`,
`|V| = p^D`.

Differences:
1. The source works under (H1)-(H3) for `G ∈ cl(S)`. The proof uses them only through
   Lemma 2.2 (iii), "C_G(V) <= K". That is the hypothesis `hC` here; (H1)-(H3) do not appear. So
   the statement is about any finite `G` with such a `T` and `V`.
2. In (H2) `T` is also the unique minimal normal subgroup of `Ḡ` with `C_Ḡ(T) = 1`. This is not
   needed and not assumed.
3. The objects `X̄`, `W` of Lemma 2.3 are existentially quantified in `CentralExtRep`, with
   `W = F̄_p^d` and `X̄` in `Type`.
4. The standing hypothesis "p divides |K|" is not repeated: it follows from the existence of `V`.
5. `p ≠ 2` is kept from the source although the proof does not need it. -/
def TextL_24 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [Group G] [Finite G]
    (T : Subgroup (G ⧸ solvableRadical G)) (A B : Subgroup G) (D : ℕ),
    T.Normal → IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    IsChiefFactor A B → A ≤ solvableRadical G → B.relIndex A = p ^ D →
    (∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G) →
      ((∃ d ≤ D, HasIrredProjRep p T d) ∧ (CentralExtRep p T D ∨ PermRep p T D)) ∨
        SymplecticCase p T D

end Kourovka.Item4
