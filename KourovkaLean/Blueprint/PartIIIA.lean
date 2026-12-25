import KourovkaLean.Blueprint.R1
import TauCeti.GroupTheory.AlmostSimple
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Blueprint: Vol. II, Part III, sections III.0, III.1, III.2 and the primes of III.7

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 513-585 and 704-714. Statements only.
Sections III.3-III.9 are in `Blueprint/PartIII.lean`.

Common differences:
* Groups are in `Type`; `G` is finite because `S` is and `|G| = |S|`. `cl(S)` is `Item4.InCl G S`.
* "a !~ b" is `Nonadjacent S a b` (`S` has no element of order `ab`); that `a ≠ b` are primes is a
  separate hypothesis or conclusion.
* `K` is `solvableRadical G`, `Gbar = G/K` is `Rbar G`, `T = soc(Gbar)` is `Soc G`. "T is nonabelian
  simple and T <= Gbar <= Aut(T)" is `TauCeti.IsAlmostSimple (Rbar G)`: the socle is nonabelian
  simple and has trivial centralizer.
* `|X|_r` is `rPart r |X|`. Orders `|S|` and `|Out T|` are the numbers `lieOrder`, `lieOut` of
  `External/Tables.lean`.
* External theorems used in a proof are explicit arguments, as in `Blueprint/R1.lean`. The theorems
  proved in `Lib/`, Mathlib or TauCeti (Hall subgroups, Frobenius complements for an odd prime,
  coprime action) are not arguments.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ## Notation -/

/-- `Gbar = G/K`. -/
abbrev Rbar (G : Type) [Group G] : Type := G ⧸ solvableRadical G

/-- `T = soc(G/K)`. -/
abbrev Soc (G : Type) [Group G] : Type := ↥(Subgroup.socle (Rbar G))

/-- "|X|_r is the r-part", here of a number. -/
def rPart (r n : ℕ) : ℕ := r ^ n.factorization r

/-- No prime is adjacent in `S` to both `a` and `b`. For `a = b`: `a` is adjacent to no prime. -/
def NoCommonNbr (S : Type) [Group S] (a b : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≠ a → r ≠ b → Nonadjacent S r a ∨ Nonadjacent S r b

/-- "C_S(x) = <x> for |x| = u" (line 675). -/
def SelfCent (S : Type) [Group S] (u : ℕ) : Prop :=
  ∀ x : S, orderOf x = u → centralizer {x} = zpowers x

/-! ## III.1. General lemmas -/

/-- **L1** (line 531). "(a) omega(G) is contained in omega(S); if a section of G has an element of
order ab (a != b primes) then a ~ b in S. (b) for a set sigma of primes, G has at least as many
sigma-elements as S."

Differences: `S` is any finite group. A section is `X/Y` with `Y` normal in `X ≤ G`. -/
def III_L1 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    (∀ x : G, ∃ y : S, orderOf y = orderOf x) ∧
    (∀ (X : Subgroup G) (Y : Subgroup X) [Y.Normal] (a b : ℕ), a.Prime → b.Prime → a ≠ b →
      (∃ z : X ⧸ Y, orderOf z = a * b) → ¬ Nonadjacent S a b) ∧
    ∀ s : Set ℕ, Nat.card {y : S // IsPiElt s y} ≤ Nat.card {x : G // IsPiElt s x}

/-- **L2** (line 536) is `VolII_PartIII_L2`, proved as `volII_partIII_L2`. -/
def III_L2 : Prop := VolII_PartIII_L2.{0}

/-- **L3 (radical)** (line 539). "Let u be an odd prime dividing |S|, u !~ 2, |S|_2 > 4E^2, and G
nonsolvable. Then u does not divide |K|." "E = exponent of a Sylow 2-subgroup of S" (line 517).

Differences: `S` is any finite group; the Sylow 2-subgroup `P` is a variable, `|S|_2 = |P|`.
(FC) is used for the prime 2 (an argument) and for an odd prime (proved in `Lib/Cyclic.lean`). -/
def III_L3 : Prop :=
  Ext_FeitThompson → Ext_FrobeniusComplementTwo →
    ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
      ∀ (u : ℕ) (P : Sylow 2 S), u.Prime → u ≠ 2 → u ∣ Nat.card S → Nonadjacent S 2 u →
        4 * Monoid.exponent P ^ 2 < Nat.card P → ¬ Group.IsSolvable G →
        ¬ u ∣ Nat.card (solvableRadical G)

/-- **L4 (socle; CFSG through CA)** (line 542). "Let u >= 5 be a prime dividing |S|, u !~ 2, u not
dividing |K|, G nonsolvable. Then soc(Gbar) = T is nonabelian simple, T <= Gbar <= Aut(T), and u
divides |T|."

Difference: `S` is any finite group. -/
def III_L4 : Prop :=
  Ext_FeitThompson → Ext_CA →
    ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
      ∀ u : ℕ, u.Prime → 5 ≤ u → u ∣ Nat.card S → Nonadjacent S 2 u →
        ¬ u ∣ Nat.card (solvableRadical G) → ¬ Group.IsSolvable G →
        TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G)

/-- **L5 (2-chief factors)** (line 545). "Let u !~ 2 be an odd prime dividing |G| but not |K|. If
V = A/B is a chief factor of G, A <= K, V a 2-group, then ord_u(2) divides dim V."

Differences (more general; the source's L5 is `r = 2`, `A ≤ K`): `r` is any prime `≠ u`, because
section III.6 and Parts V, VII use the same argument for odd `r`; `A/B` is any normal section; only
`u ∤ |B|` is assumed; "u !~ r" is in `G`, which follows from the same in `S`. `|V| = r^m`. -/
def III_L5 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (r u : ℕ), r.Prime → u.Prime → r ≠ u → u ∣ Nat.card G →
    Nonadjacent G r u → ∀ A B : Subgroup G, A.Normal → B.Normal → B ≤ A → ¬ u ∣ Nat.card B →
      ∀ m : ℕ, B.relIndex A = r ^ m → orderOf (r : ZMod u) ∣ m

/-- **L6** (line 548). "For r an odd prime and k >= 1: |GL_k(r)|_2 <= r^{1.58k} if r=3 and
<= r^{1.3k} if r >= 5." -/
def III_L6 : Prop :=
  ∀ r k : ℕ, r.Prime → r ≠ 2 → 1 ≤ k →
    (rPart 2 (Nat.card (GL (Fin k) (ZMod r))) : ℝ) ≤
      (r : ℝ) ^ ((if r = 3 then 1.58 else 1.3) * k : ℝ)

/-- **L7** (line 551). "Let T be simple of Lie type over F_{s0}, s0 = s^b, s odd. Then
|Aut(T)|_2 <= |T|_s^{1.45}, except for T = PSL_2(9), where |Aut(T)|_2 = 32."

Differences: a statement about the numbers `|T| = lieOrder d` and `|Aut T| = |T||Out T|` for every
Lie type `d` in the standard range (so `PSL_2(5)`, `PSL_2(9)`, `PSp_4(3)`, which the list carries
under other names, are included). That `|Aut T|` is this number is `III_card_Aut`. -/
def III_L7 : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
    ((∀ q, d = .A 1 q → q.card ≠ 9) →
      (rPart 2 (lieOrder d * lieOut d) : ℝ) ≤
        (rPart d.characteristic (lieOrder d) : ℝ) ^ (1.45 : ℝ)) ∧
    ∀ q, d = .A 1 q → q.card = 9 → rPart 2 (lieOrder d * lieOut d) = 32

/-- `|Aut T| = |T||Out T|`: the link between L7 and the group. Not a separate sentence of the
source. -/
def III_card_Aut : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → ∀ d : ValidLieTypeIndex,
    Nat.card (MulAut d.Group) = lieOrder d.val * lieOut d.val

/-- The step "If C_G(V) is not in K, then C_G(V)K/K … contains T, and u1,u2 divide |C_G(V)| … so
r ~ u1" of L8 (line 557), used again in III.6 (line 679), 8b (line 743), III.9 (i) (line 753) and
VII.1. Let `u` be a prime dividing `|T|` but not `|K|`, and `A/B` a nontrivial normal section of `G`
inside `K` of `r`-power order with `r !~ u`. Then `C_G(A/B) ≤ K`. -/
def III_centralizer : Prop :=
  ∀ (G : Type) [Group G] [Finite G], TauCeti.IsAlmostSimple (Rbar G) →
    ∀ r u : ℕ, r.Prime → u.Prime → u ∣ Nat.card (Soc G) → ¬ u ∣ Nat.card (solvableRadical G) →
      Nonadjacent G r u → ∀ A B : Subgroup G, A.Normal → B.Normal → B < A →
        A ≤ solvableRadical G → ∀ m : ℕ, B.relIndex A = r ^ m →
          ∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G

/-- **L8 (|K| odd implies K=1)** (line 556). "Suppose |K| is odd, T = soc(Gbar) is simple with
T <= Gbar <= Aut T, and u1,u2 are primes dividing |T| but not |K|, such that no prime is adjacent in
S to both. Suppose for each odd prime r and each k with r^k <= |S|_r we have |GL_k(r)|_2 < |S|_2.
Then K=1."

Differences: `S` is any finite group. `u1 = u2` is allowed; then the hypothesis says that `u1` has
no neighbour, the form used for `Sp_8(2)` (line 727). `k ≥ 1`. -/
def III_L8 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    ¬ 2 ∣ Nat.card (solvableRadical G) → TauCeti.IsAlmostSimple (Rbar G) →
    ∀ u₁ u₂ : ℕ, u₁.Prime → u₂.Prime → u₁ ∣ Nat.card (Soc G) → u₂ ∣ Nat.card (Soc G) →
      ¬ u₁ ∣ Nat.card (solvableRadical G) → ¬ u₂ ∣ Nat.card (solvableRadical G) →
      NoCommonNbr S u₁ u₂ →
      (∀ r k : ℕ, r.Prime → r ≠ 2 → 1 ≤ k → r ^ k ≤ rPart r (Nat.card S) →
        rPart 2 (Nat.card (GL (Fin k) (ZMod r))) < rPart 2 (Nat.card S)) →
      solvableRadical G = ⊥

/-- **L9** (line 706). "If three primes dividing |G| are pairwise nonadjacent in S, at most one of
them divides |K|." The same for `G` is `VolI_TextI_Lemma2`, proved as `volI_textI_lemma2`. -/
def III_L9 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      a ∣ Nat.card G → b ∣ Nat.card G → c ∣ Nat.card G →
      Nonadjacent S a b → Nonadjacent S a c → Nonadjacent S b c →
        ¬ (a ∣ Nat.card (solvableRadical G) ∧ b ∣ Nat.card (solvableRadical G)) ∧
        ¬ (a ∣ Nat.card (solvableRadical G) ∧ c ∣ Nat.card (solvableRadical G)) ∧
        ¬ (b ∣ Nat.card (solvableRadical G) ∧ c ∣ Nat.card (solvableRadical G))

/-! ## The groups S

`A n q` is `PSL_{n+1}(q)`, `twistedA n q` is `PSU_{n+1}(q)`, `B n q` with `q` even is `Sp_{2n}(q)`,
`D n q` is `Omega^+_{2n}(q)`, `twistedD n q` is `Omega^-_{2n}(q)`. -/

/-- The list of Theorem A (lines 562-567): "PSL_n(q), n >= 5, (n,q) != (6,2),(7,2); PSL_4(q),
q >= 4; PSU_n(q), n >= 5; PSU_4(q), q >= 4; Omega^-_{2n}(q), n >= 4, (n,q) != (4,2);
Omega^+_{2n}(q), n >= 5 odd", `q = 2^f`. -/
def InA : LieTypeIndex → Prop
  | .A n q => q.p = 2 ∧ (n = 3 ∧ 4 ≤ q.card ∨
      4 ≤ n ∧ ¬ (n = 5 ∧ q.card = 2) ∧ ¬ (n = 6 ∧ q.card = 2))
  | .twistedA n q => q.p = 2 ∧ (n = 3 ∧ 4 ≤ q.card ∨ 4 ≤ n)
  | .twistedD n q => q.p = 2 ∧ 4 ≤ n ∧ ¬ (n = 4 ∧ q.card = 2)
  | .D n q => q.p = 2 ∧ 5 ≤ n ∧ Odd n
  | _ => False

/-- The groups of Theorem A′ (line 672) that the classification list carries as groups of Lie type:
"PSL_6(2), PSL_7(2), Omega^-_8(2), Omega^+_8(2) or Sp_6(2)". -/
def InA' : LieTypeIndex → Prop
  | .A n q => (n = 5 ∨ n = 6) ∧ q.card = 2
  | .twistedD n q | .D n q => n = 4 ∧ q.card = 2
  | .B n q => n = 3 ∧ q.card = 2
  | _ => False

/-- The groups of Theorem B other than `Sp_6(2)`, `Omega^+_8(2)` (lines 696, 702): "S = Sp_{2n}(q),
n>=3, or S = Omega^+_{2n}(q), n>=4 even", `q = 2^f`. -/
def InB : LieTypeIndex → Prop
  | .B n q => q.p = 2 ∧ 3 ≤ n ∧ ¬ (n = 3 ∧ q.card = 2)
  | .D n q => q.p = 2 ∧ 4 ≤ n ∧ Even n ∧ ¬ (n = 4 ∧ q.card = 2)
  | _ => False

/-! ## III.2, III.7. The primes u1, u2, y1, y2 -/

/-- `Q = eps q` for `PSL^eps_n(q)` (line 571), and `q` for the other groups. -/
def ordBase : LieTypeIndex → ℤ
  | .twistedA _ q => -(q.card : ℤ)
  | d => d.fieldOrder

/-- `ord_{u1}(Q)`: `n` for `PSL^eps_n`, `2n` for `Omega^-_{2n}`, `2n-2` for `Omega^+_{2n}` (lines
571, 578-580), `2n` for `Sp_{2n}` (line 709). -/
def ordOne : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ => n + 1
  | .twistedD n _ | .B n _ => 2 * n
  | .D n _ => 2 * n - 2
  | _ => 0

/-- `ord_{u2}(Q)`: `n-1` for `PSL^eps_n`, `2n-2` for `Omega^-_{2n}`, `n` or `n-1` for
`Omega^+_{2n}`, `n` odd or even. For `Sp_{2n}` this is `ord(q)` of `y2`: `n` or `n-1` (line 709). -/
def ordTwo : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ => n
  | .twistedD n _ => 2 * n - 2
  | .D n _ | .B n _ => if Odd n then n else n - 1
  | _ => 0

/-- `u` can serve as `u1`. The source chooses one such prime; the statements below hold for all. -/
def IsU1 (d : LieTypeIndex) (u : ℕ) : Prop :=
  u.Prime ∧ ordOne d ≠ 0 ∧ orderOf ((ordBase d : ℤ) : ZMod u) = ordOne d

/-- `u` can serve as `u2`, for `Sp_{2n}` as `y2`. -/
def IsU2 (d : LieTypeIndex) (u : ℕ) : Prop :=
  u.Prime ∧ ordTwo d ≠ 0 ∧ orderOf ((ordBase d : ℤ) : ZMod u) = ordTwo d

/-- `u` can serve as `y1` for `Sp_{2n}(q)`: `ord_u(q) = 2n-2`. -/
def IsY1 (d : LieTypeIndex) (u : ℕ) : Prop :=
  ∃ n q, d = .B n q ∧ u.Prime ∧ 2 ≤ n ∧ orderOf (q.card : ZMod u) = 2 * n - 2

/-- `S = Sp_{2n}(q)` with `n` even: here `C_S(y2)` has even order. -/
def EvenSp (d : LieTypeIndex) : Prop := ∃ n q, d = .B n q ∧ Even n

/-- Existence of the primes, with "2^L > |S|_2" (lines 575, 583) for Theorem A, `L =
lcm(ord_{u1}(2), ord_{u2}(2))`; and, for Theorem B (lines 583, 709), `u1` with
`ord(2) = ord(q) f` (this is `X0`, line 714), `u2` or `y2` with the same unless `ord(q) f = 6`
(then `u2 = 7`), and `y1` with the same unless `S = Sp_8(2)`. -/
def III_primes_exist : Prop :=
  Ext_Zsigmondy → ∀ d : LieTypeIndex,
    (InA d → ∃ u₁ u₂ : ℕ, IsU1 d u₁ ∧ IsU2 d u₂ ∧
      rPart 2 (lieOrder d) < 2 ^ Nat.lcm (orderOf (2 : ZMod u₁)) (orderOf (2 : ZMod u₂))) ∧
    (InB d →
      (∃ u₁, IsU1 d u₁ ∧ orderOf (2 : ZMod u₁) = ordOne d * d.fieldExponent) ∧
      (∃ u₂, IsU2 d u₂ ∧ (ordTwo d * d.fieldExponent ≠ 6 →
        orderOf (2 : ZMod u₂) = ordTwo d * d.fieldExponent)) ∧
      ∀ n q, d = .B n q → ¬ (n = 4 ∧ q.card = 2) →
        ∃ y₁, IsY1 d y₁ ∧ orderOf (2 : ZMod y₁) = (2 * n - 2) * q.exponent)

/-! ### Centralizers

For `A`, `twistedA` the group `d.Group` is a matrix group by theorems of TauCeti (`III_Link_A`,
`III_Link_twistedA`). For `B` of rank `≥ 3` in characteristic 2, `D` and `twistedD`, TauCeti builds
the group in the spin representation (degree `2^n`) and has no map to the natural module of
dimension `2n`; `III_Link_B` and `III_Link_D` are that missing step. -/

/-- `PSL_{n+1}(q)`. From `TauCeti.TypeALieIndex.projectiveSpecialLinearEquivGroup`, as `Link_A1`. -/
def III_Link_A : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower), d.val = .A n q →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧
      Nonempty (d.Group ≃* Matrix.ProjectiveSpecialLinearGroup (Fin (n + 1)) F)

/-- `PSU_{n+1}(q)`: `SU` is the group of the matrices of determinant 1 over `F`, `|F| = q²`, with
`g̅ᵀ J g = J`, for some invertible `J`, `g̅` the entrywise `q`-th power. From
`TauCeti.TypeALieIndex.projectiveSpecialUnitaryEquivGroup`. -/
def III_Link_twistedA : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower), d.val = .twistedA n q →
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      (H : Subgroup (Matrix.SpecialLinearGroup (Fin (n + 1)) F)), Nat.card F = q.card ^ 2 ∧
      IsUnit J.det ∧
      (∀ g, g ∈ H ↔ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).map (· ^ q.card)).transpose * J *
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = J) ∧
      Nonempty (d.Group ≃* H ⧸ center H)

/-- The natural module of `Sp_{2n}(q)`, `q` even: an embedding of `d.Group` in the matrix group. The
source uses equality; by the orders (`Ext_Orders`, `Matrix.card_symplecticGroup_field`) the
embedding is an isomorphism, and only the embedding is needed. Not in TauCeti for `n ≥ 3`. -/
def III_Link_B : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower), d.val = .B n q → q.p = 2 →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧
      ∃ j : d.Group →* Matrix.symplecticGroup (Fin n) F, Function.Injective j

/-- The natural module of `Omega^{+-}_{2n}(q)`, `q` even: an embedding in the isometry group of a
nondegenerate quadratic form in dimension `2n`. The type is `+` iff there is a totally singular
subspace of dimension `n`. Not in TauCeti. -/
def III_Link_D : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower), (d.val = .D n q ∨ d.val = .twistedD n q) →
    q.p = 2 → ∃ (F : Type) (_ : Field F) (_ : Finite F)
      (f : QuadraticForm F (Fin (2 * n) → F)), Nat.card F = q.card ∧
      (∀ x, (∀ y, QuadraticMap.polar f x y = 0) → x = 0) ∧
      (d.val = .D n q ↔ ∃ U : Submodule F (Fin (2 * n) → F), Module.finrank F U = n ∧
        ∀ u ∈ U, f u = 0) ∧
      ∃ j : d.Group →* ((Fin (2 * n) → F) ≃ₗ[F] (Fin (2 * n) → F)), Function.Injective j ∧
        ∀ g v, f (j g v) = f v

/-- `|C_S(x)|` for `PSL^eps_n(q)` (lines 571-572): "|C_S(x)| = c1 = |Q^n-1|/(|Q-1|d), resp.
c2 = |Q^{n-1}-1|/d", `d = gcd(n, q-eps)`, for `x` of prime order `u` with `ord_u(Q) = n`, resp.
`n-1`.

Differences: the index `n` is `n+1` in the source. `=` is weakened to "divides", in the form
`|C| d |Q-1|` divides `|Q^n-1|`; the uses need only this. The equality is in
`III_centralizers_exact`, which is not proved. `q` need not be even. For `ord_u(Q) = n-1` it must be `≥ 2`. -/
def III_centralizers_A : Prop :=
  ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower),
    d.val = .A n q ∨ d.val = .twistedA n q →
    ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u →
      (orderOf ((ordBase d.val : ℤ) : ZMod u) = n + 1 →
        Nat.card (centralizer {x}) * ((ordBase d.val - 1).natAbs * diagNumber d.val) ∣
          (ordBase d.val ^ (n + 1) - 1).natAbs) ∧
      (2 ≤ n → orderOf ((ordBase d.val : ℤ) : ZMod u) = n →
        Nat.card (centralizer {x}) * diagNumber d.val ∣ (ordBase d.val ^ n - 1).natAbs)

/-- `|Sp_{2m}(q)|`; `1` for `m = 0`. -/
def spOrder (q m : ℕ) : ℕ := q ^ m ^ 2 * ∏ i ∈ Icc 1 m, (q ^ (2 * i) - 1)

/-- `|Omega^{+-}_{2m}(q)|`, `q` even, the subgroup of index 2 of `O^{+-}_{2m}(q)`. For `m = 1` this
is "its cyclic subgroup of order q-tau'" (line 577); `1` for `m = 0`. -/
def omegaOrder (plus : Prop) [Decidable plus] (q m : ℕ) : ℕ :=
  if m = 0 then 1 else
    q ^ (m * (m - 1)) * (if plus then q ^ m - 1 else q ^ m + 1) *
      ∏ i ∈ Icc 1 (m - 1), (q ^ (2 * i) - 1)

/-- "(cyclic of order q^{e*/2}+1, resp. q^{e*/2}-1)", for `e` even, resp. odd; `e* = lcm(2,e)`. -/
def cycOrder (q e : ℕ) : ℕ :=
  if Even e then q ^ (Nat.lcm 2 e / 2) + 1 else q ^ (Nat.lcm 2 e / 2) - 1

/-- The order of `C_S(x)` for `S = Sp_{2n}(q)`, `Omega^{+-}_{2n}(q)`, `ord_u(q) = e`, `e* > n`: the
cyclic factor times the group of `C_V(x)`, of dimension `2n-e*`. `[V,x]` has type `-` for `e` even
and `+` for `e` odd, so `C_V(x)` has type `+` iff the types of `V` and `[V,x]` are equal. -/
def centOrder : LieTypeIndex → ℕ → ℕ
  | .B n q, e => cycOrder q.card e * spOrder q.card (n - Nat.lcm 2 e / 2)
  | .D n q, e => cycOrder q.card e * omegaOrder (Odd e) q.card (n - Nat.lcm 2 e / 2)
  | .twistedD n q, e => cycOrder q.card e * omegaOrder (Even e) q.card (n - Nat.lcm 2 e / 2)
  | _, _ => 0

/-- `S = Sp_{2n}(q)` (`n ≥ 3`) or `Omega^{+-}_{2n}(q)`, `q` even, with natural module of dimension
`2n`. -/
def IsBD (d : LieTypeIndex) (n : ℕ) : Prop :=
  ∃ q : PrimePower, q.p = 2 ∧ (d = .B n q ∧ 3 ≤ n ∨ d = .D n q ∨ d = .twistedD n q)

/-- `|C_S(x)|` for `Omega^tau_{2n}(q)` (lines 577-580) and `Sp_{2n}(q)` (line 709): "If e* > n there
is one orbit, [V,x] is nondegenerate of dimension e*, of type - if e is even and + if e is odd, and
C_O(x) = (cyclic of order q^{e*/2}+1, resp. q^{e*/2}-1) x O(C_V(x))." The rows listed there are the
values of `centOrder` for `e* = 2n` and `2n-2`; line 745 uses also `e* = 2n-4`.

Differences: "divides" instead of `=`, as in `III_centralizers_A`; only `e* ≥ 2n-4`, the cases used
in Parts III, VI, VII. -/
def III_centralizers_BD : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsBD d.val n →
    ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u →
      n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) →
      2 * n ≤ Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) + 4 →
        Nat.card (centralizer {x}) ∣ centOrder d.val (orderOf (d.val.fieldOrder : ZMod u))

/-- The source's equalities for all centralizers of section III.2 and III.7 (lines 572, 577-580,
709). Not proved here, and no proof uses it; it is recorded so that the two statements above can be
compared with the source. -/
def III_centralizers_exact : Prop :=
  Ext_Orders → Ext_Simple →
    (∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower),
      d.val = .A n q ∨ d.val = .twistedA n q → ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u →
        (orderOf ((ordBase d.val : ℤ) : ZMod u) = n + 1 →
          Nat.card (centralizer {x}) * ((ordBase d.val - 1).natAbs * diagNumber d.val) =
            (ordBase d.val ^ (n + 1) - 1).natAbs) ∧
        (2 ≤ n → orderOf ((ordBase d.val : ℤ) : ZMod u) = n →
          Nat.card (centralizer {x}) * diagNumber d.val = (ordBase d.val ^ n - 1).natAbs)) ∧
    ∀ (d : ValidLieTypeIndex) (n : ℕ), IsBD d.val n →
      ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u →
        n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) →
          Nat.card (centralizer {x}) = centOrder d.val (orderOf (d.val.fieldOrder : ZMod u))

/-- The consequences of the centralizer orders that the proofs use (lines 572-585, 709-712).
(1) `u1 >= 5` divides `|S|` and `u1 !~ 2`. (2) The same for `u2`, and for `y2` if `n` is odd; for
`n` even `C_S(y2)` has even order. (3) "no prime is adjacent to both u1 and u2 …, and u1 !~ u2";
for `Sp_{2n}`: "(*) no prime is adjacent to both u1 and y". (4) For `Sp_{2n}(q)`: "u1,y1,y2 are
pairwise nonadjacent", and (*) for `y = y1`, `n` even.

Difference: for all primes with the given `ord_u(Q)`, not only the chosen ones. For the groups of
Theorem A′ some of these primes do not exist, and the statement about them is empty. -/
def III_adjacency : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InA d.val ∨ InA' d.val ∨ InB d.val →
    (∀ u, IsU1 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧ Nonadjacent d.Group 2 u) ∧
    (∀ u, IsU2 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧
      (¬ EvenSp d.val → Nonadjacent d.Group 2 u)) ∧
    (∀ u₁ u₂, IsU1 d.val u₁ → IsU2 d.val u₂ →
      u₁ ≠ u₂ ∧ Nonadjacent d.Group u₁ u₂ ∧ NoCommonNbr d.Group u₁ u₂) ∧
    ∀ y, IsY1 d.val y → 5 ≤ y ∧ y ∣ Nat.card d.Group ∧
      (∀ u₂, IsU2 d.val u₂ → y ≠ u₂ ∧ Nonadjacent d.Group y u₂) ∧
      ∀ u₁, IsU1 d.val u₁ → u₁ ≠ y ∧ Nonadjacent d.Group u₁ y ∧
        (EvenSp d.val → NoCommonNbr d.Group u₁ y)

/-- The prime `u` of section III.6 (line 675): "31, 127, 17, 7, 7 respectively"; and `17` for
`Sp_8(2)` (line 711). `0` for the other groups. -/
def smallU : LieTypeIndex → ℕ
  | .A n _ => if n = 5 then 31 else if n = 6 then 127 else 0
  | .twistedD n _ => if n = 4 then 17 else 0
  | .D n _ => if n = 4 then 7 else 0
  | .B n _ => if n = 3 then 7 else if n = 4 then 17 else 0
  | _ => 0

/-- The small groups (lines 675-677, 711). "C_S(x) = <x> for |x|=u …. So u is adjacent to no prime";
"L2 with the primes {31,5,7}, {127,31,7}, {17,5,7}", for which the other nonadjacency is 5 !~ 7,
31 !~ 7, 5 !~ 7; for `Sp_8(2)`: "17 (centralizer of order 17), 7 …, and 5: pairwise nonadjacent".
For `PSL_6(2)` and `PSL_7(2)` the nonadjacency comes from dimensions (line 677: 4+3 > 6, 5+3 > 7), so
from `III_Link_A` and not from `III_centralizers_A`. -/
def III_adjacency_small : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex,
    (InA' d.val ∨ ∃ q, d.val = .B 4 q ∧ q.card = 2) →
      (smallU d.val).Prime ∧ smallU d.val ∣ Nat.card d.Group ∧ SelfCent d.Group (smallU d.val) ∧
      ((∃ q, d.val = .A 5 q ∨ d.val = .twistedD 4 q ∨ d.val = .B 4 q) →
        5 ∣ Nat.card d.Group ∧ 7 ∣ Nat.card d.Group ∧ Nonadjacent d.Group 5 7) ∧
      ((∃ q, d.val = .A 6 q) →
        31 ∣ Nat.card d.Group ∧ 7 ∣ Nat.card d.Group ∧ Nonadjacent d.Group 31 7)

/-- The number of `y1`-elements (lines 737-738), for `Sp_{2n}(q)`: "each nontrivial y1-element has
centralizer order c(y1) and has at most 2n-2 conjugates in U", so that `S` has at least
`(|S|/c(y1)) (|U|-1)/(2n-2) >= |S|/c(y1)` of them; the same for 7 in `Sp_8(2)` (line 741) and for
the `w`-elements of `Omega^+_{2n}(q)`, `n >= 6`, `ord_w(q) = 2n-4` (line 745).

Difference: one statement for every prime `u` dividing `|S|` with `n < e*` and `e* >= 2n-4`. -/
def III_count_BD : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (n : ℕ), IsBD d.val n → ∀ u : ℕ, u.Prime →
    u ∣ Nat.card d.Group → n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) →
    2 * n ≤ Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) + 4 →
      Nat.card d.Group ≤ centOrder d.val (orderOf (d.val.fieldOrder : ZMod u)) *
        Nat.card {x : d.Group // x ≠ 1 ∧ IsPiElt {u} x}

/-- The case `n = 4` (line 745): "For n=4, f>=2, w | q^2+1: the elements of order w with dim [V,x]=4
have centralizer order (q^2+1)q^2(q^4-1) …, and there are at least |S|/((q^2+1)q^2(q^4-1)) * (w-1)/4
of them." Only the number is stated, for all elements of order `w`. -/
def III_count_D4 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .D 4 q → q.p = 2 →
    ∀ w : ℕ, w.Prime → orderOf (q.card : ZMod w) = 4 →
      Nat.card d.Group * (w - 1) ≤ 4 * ((q.card ^ 2 + 1) * (q.card ^ 2 * (q.card ^ 4 - 1))) *
        Nat.card {x : d.Group // orderOf x = w}

/-- "A unipotent element of GL_N has order <= 2^{ceil(log2 N)} <= 2(N-1)" (line 590), characteristic
2. The second inequality is for `N ≥ 2`. -/
def III_unipotent : Prop :=
  (∀ (N : ℕ) (F : Type) [Field F] [CharP F 2] (g : GL (Fin N) F), 1 ≤ N →
    IsPiElt {2} g → orderOf g ∣ 2 ^ Nat.clog 2 N) ∧
  ∀ N : ℕ, 2 ≤ N → 2 ^ Nat.clog 2 N ≤ 2 * (N - 1)

/-- "|S|_2 > 4E^2" for all groups of Theorems A, A′, B (lines 590, 679, 714, and 1245 in Part VII).

Difference: the source's bound for `E` in terms of the natural module is not part of the statement.
For `B`, `D`, `twistedD` the spin representation of degree `2^n` of TauCeti is enough: `E ≤ 2^n` and
`|S|_2 > 4^{n+1}`. -/
def III_twoExponent : Prop :=
  Ext_Orders → ∀ d : ValidLieTypeIndex, InA d.val ∨ InA' d.val ∨ InB d.val →
    ∀ P : Sylow 2 d.Group, 4 * Monoid.exponent P ^ 2 < Nat.card P

end Kourovka.Blueprint
