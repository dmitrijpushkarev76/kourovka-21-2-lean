import KourovkaLean.Blueprint.T1

/-!
# Blueprint: Vol. II, Part IV (small-rank groups in characteristic 2)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 759-1015. Statements only.

`S` is `Sz(q)`, `PSL(3,q)`, `PSU(3,q)`, `Sp(4,q)`, `G2(q)`, `3D4(q)` or `2F4(q)`, `q` even.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`. The orders `|S|`, `|Out T|` are the numbers
  `lieOrder`, `lieOut`.
* The set `π` of the source is always `π(m)`, the set of the prime divisors of a number `m` with
  `|S|_π = m`. Here `m` is given, `π` is `piOf m`, and `|S|_π = m` is "`m` divides `|S|` and is
  prime to `|S|/m`". A `π'`-group is a group of order prime to `m`.
* The situation "(c) of (GK) with the additions of 1.3" is the predicate `KegelC`.
* (Spr) and the structure of `C_X(x)` (roots, `Z(C)`, connection indices) are not on the external
  list. Section 0 below replaces them by a count of `F`-stable maximal tori, as in `Lemma_I7`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName fixedSubgroup)

/-! ## 0. `F`-stable maximal tori of the exceptional groups

These statements are used in IV.7 and in V.1. They are not sentences of the source; they are the
part of Steinberg's theory (entries 26 to 30 of `ALLOWED.md`) that replaces the roots of `C_X(x)`. They
hold in every characteristic, so TEXTS E and G can use them. -/

/-- The groups for which section 0 is stated. For `G2`, `3D4`, `2F4` see IV.7, for the others V.1.
-/
def TorusCase : LieTypeIndex → Prop
  | .G2 _ | .trialityD4 _ | .reeF4 _ | .F4 _ | .E6 _ | .twistedE6 _ | .E7 _ | .E8 _ => True
  | _ => False

/-- `ι` has the properties of the embedding in `Ext_ConnectedCentralizers`: this is the body of
that statement, for one `d` and one `ι`. -/
def IsRealization (d : ValidLieTypeIndex) (N : ℕ) (ι : d.AmbientGroup →* GL (Fin N) d.Closure) :
    Prop :=
  Function.Injective ι ∧
    (∀ g i j, (ι (d.primeFrobenius g) : Matrix (Fin N) (Fin N) d.Closure) i j =
      (ι g : Matrix (Fin N) (Fin N) d.Closure) i j ^ d.val.characteristic) ∧
    (∃ F : ι.range →* ι.range, IsSteinberg d.val.characteristic F ∧
      ∀ g, ((F ⟨ι g, g, rfl⟩ : ι.range) : GL (Fin N) d.Closure) = ι (d.steinberg g)) ∧
    ∀ s ∈ ι.range, IsSemisimpleElt s →
      IsConnReductive (centralizer {s} ⊓ ι.range) ∧
        ∀ T, IsMaxTorus T (centralizer {s} ⊓ ι.range) → s ∈ T ∧ IsMaxTorus T ι.range

/-- The maximal tori of the ambient group are the conjugates of the split torus of TauCeti.
`Ext_Orders` and `Ext_Quasisimple`, for larger fields, give the
rank: the average of `|T^F|` over the `F`-stable maximal tori is `|X^F| / (|X^F|_p)²`. All elements
of a torus over `F̄_p` have finite order, so a split torus of the same rank inside a maximal torus
is the whole torus. -/
def IV_torus_link : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → ∀ d : ValidLieTypeIndex, TorusCase d.val →
      ∀ (N : ℕ) (ι : d.AmbientGroup →* GL (Fin N) d.Closure), IsRealization d N ι →
        ∀ T : Subgroup d.AmbientGroup, IsMaxTorus (T.map ι) ι.range ↔ IsAmbientTorus d T

/-- `T` is an `F`-stable maximal torus of the ambient group. -/
def StableTorus (d : ValidLieTypeIndex) (T : Subgroup d.AmbientGroup) : Prop :=
  IsAmbientTorus d T ∧ T.map d.steinberg = T

/-- **The count.** Let `x ∈ X^F` have order prime to `p`, and `C = C_X(x)`. The `F`-stable maximal
tori of `C` are those of `X` that contain `x`; their number is `(|C^F|_p)²`, and `∑ |T^F| = |C^F|`.
So, if all these `T^F` have one order `M`, prime to `p`, then `|C^F| = M`. Proved in
`TrackB/IV/TorSum.lean`, with the count `torus_sum` of `TrackA/TorusWeyl.lean` for a connected reductive
group. -/
def IV_torus_sum : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, TorusCase d.val → ∀ x : d.AmbientGroup, d.steinberg x = x →
      (orderOf x).Coprime d.val.characteristic →
      ∃ s : Finset (Subgroup d.AmbientGroup), (∀ T, T ∈ s ↔ StableTorus d T ∧ x ∈ T) ∧
        s.card = rPart d.val.characteristic
          (Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) ^ 2 ∧
        ∑ T ∈ s, Nat.card (ambientFixed d T) =
          Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})

/-- `Φ_e(q)`. -/
noncomputable def cycVal (e q : ℕ) : ℕ := ((Polynomial.cyclotomic e ℤ).eval (q : ℤ)).natAbs

/-- "F acts on the character group X(Y) as q.g with g of finite order, and |Y^F| = |det(q - g)| … is
a product of values Phi_i(q)" (line 973; lines 1035-1036 in Part V). The sum of the `φ(i)` is the
rank. Not for `2F4`. That `g` is in the Weyl group is not part of this statement. -/
def IV_torus_order : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, TorusCase d.val → ¬ d.val.UsesHalfFrobenius →
      ∀ T : Subgroup d.AmbientGroup, StableTorus d T →
        ∃ l : Multiset ℕ, (∀ i ∈ l, 1 ≤ i) ∧ (l.map Nat.totient).sum = d.val.dynkinType.rank ∧
          Nat.card (ambientFixed d T) = (l.map fun i ↦ cycVal i d.val.fieldOrder).prod

/-- "m_+ = q^2+q+1 + sqrt(2q)(q+1)" (line 967), `q = 2^{2n+1}`, `sqrt(2q) = 2^{n+1}`. -/
def reePlus (n : ℕ) : ℕ :=
  (2 ^ (2 * n + 1)) ^ 2 + 2 ^ (2 * n + 1) + 1 + 2 ^ (n + 1) * (2 ^ (2 * n + 1) + 1)

/-- "m_- = q^2+q+1 - sqrt(2q)(q+1)" (line 967). -/
def reeMinus (n : ℕ) : ℕ :=
  (2 ^ (2 * n + 1)) ^ 2 + 2 ^ (2 * n + 1) + 1 - 2 ^ (n + 1) * (2 ^ (2 * n + 1) + 1)

/-- Case (c) of the proof of Lemma 7.1 (line 974): "so |Y^F| is m_+ or m_-", for the `F`-stable
maximal tori `Y` of `2F4(q)` such that a prime `u` divides `|Y^F|` and `q^4-q^2+1`.

Difference: it is said which of the two occurs. `u` divides exactly one of `m_+`, `m_-`. -/
def IV_torus_ree : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ (d : ValidLieTypeIndex) (n : ℕ), d.val = .reeF4 n →
      ∀ T : Subgroup d.AmbientGroup, StableTorus d T → ∀ u : ℕ, u.Prime →
        u ∣ Nat.card (ambientFixed d T) →
          (u ∣ reePlus n → Nat.card (ambientFixed d T) = reePlus n) ∧
          (u ∣ reeMinus n → Nat.card (ambientFixed d T) = reeMinus n)

/-! ## IV.1. General lemmas -/

/-- `π(m)`: "the set of prime divisors of m". Only the primes in it matter. -/
def piOf (m : ℕ) : Set ℕ := {t | t ∣ m}

/-- "pi is a set of odd primes isolated in S, m = |S|_pi > 1" (lines 801, 806), `π = π(m)`. -/
def HallIsolated (S : Type) [Group S] (m : ℕ) : Prop :=
  1 < m ∧ Odd m ∧ m ∣ Nat.card S ∧ m.Coprime (Nat.card S / m) ∧ PiIsolated S (piOf m)

/-- **1.1 (b)** (line 797). "For a divisor-closed set D of integers, #{x in G : |x| in D} >= #{s in
S : |s| in D}." The rest of 1.1 is stated elsewhere: (a) is `III_L1`, (c) is `T1_4_isolated`, (d) is
`Lemma_I1` (c). -/
def IV_11 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S → ∀ D : Set ℕ,
    (∀ a ∈ D, ∀ b, b ∣ a → b ∈ D) →
      Nat.card {s : S // orderOf s ∈ D} ≤ Nat.card {x : G // orderOf x ∈ D}

/-- **1.2** (lines 801-802). "Let pi be a set of odd primes isolated in S, m = |S|_pi > 1, and L a
normal nilpotent pi'-subgroup of G. For every prime r put s = |O_r(L)|. Then s = 1 mod m, and s <
|S|_r if s > 1. If r is odd and s > 1, then s >= 2m+1. More generally, if u is a prime nonadjacent
to r in S, u not dividing |L|, then s = 1 mod |S|_u."

Difference: instead of `O_r(L)` any normal `r`-subgroup `R` of `G`, `|R| = r^k`, `r ∤ m`, resp.
`r ≠ u`; so `L` does not occur. -/
def IV_12 : Prop :=
  ∀ (S G : Type) [Group S] [Group G], NonabSimple S → Item4.InCl G S →
    ∀ (r k : ℕ) (R : Subgroup G), r.Prime → R.Normal → Nat.card R = r ^ k →
      (∀ m : ℕ, HallIsolated S m → ¬ r ∣ m → r ^ k ≡ 1 [MOD m] ∧
        (k ≠ 0 → r ^ k < rPart r (Nat.card S) ∧ (r ≠ 2 → 2 * m + 1 ≤ r ^ k))) ∧
      ∀ u : ℕ, u.Prime → u ≠ r → Nonadjacent S r u → r ^ k ≡ 1 [MOD rPart u (Nat.card S)]

/-- The conclusion of 1.3 (line 810): "(c) of (GK) holds for G, with N a pi'-group", that is, `N <
M` are normal in `G`, `N` is nilpotent and `T = M/N` nonabelian simple. "Moreover G/N embeds in
Aut(T), m divides |T|, G/M is a pi'-group, and all pi-elements of G lie in M."

"G/N embeds in Aut(T)" is written as "only `N/N` centralizes `M/N`". -/
def KegelC (G : Type) [Group G] (m : ℕ) (N M : Subgroup G) : Prop :=
  ∃ _ : N.Normal, M.Normal ∧ N ≤ M ∧ Group.IsNilpotent N ∧ (Nat.card N).Coprime m ∧
    NonabSimple (↥M ⧸ N.subgroupOf M) ∧ m ∣ Nat.card (↥M ⧸ N.subgroupOf M) ∧ M.index.Coprime m ∧
    (∀ g : G, (∀ a ∈ M, g * a * g⁻¹ * a⁻¹ ∈ N) → g ∈ N) ∧ ∀ x : G, IsPiElt (piOf m) x → x ∈ M

/-- **1.3 (reduction)** (lines 806-810). "Suppose (H) for every normal nilpotent pi'-subgroup L of
G, |S|/(m|L|) >= m. Then (c) of (GK) holds for G …"

Differences: (H) is `m (m |L|) ≤ |S|`. That `|S|` is even is a hypothesis (it follows from
Feit-Thompson, and from the orders for the groups of this part). -/
def IV_13 : Prop :=
  Ext_Thompson → Ext_GruenbergKegel → ∀ (S G : Type) [Group S] [Group G], NonabSimple S →
    Even (Nat.card S) → Item4.InCl G S → ∀ m : ℕ, HallIsolated S m →
      (∀ L : Subgroup G, L.Normal → Group.IsNilpotent L → (Nat.card L).Coprime m →
        m * (m * Nat.card L) ≤ Nat.card S) → ∃ N M : Subgroup G, KegelC G m N M

/-- **1.4 (index)** (lines 820-822). "In the situation of 1.3: (a) If r is a prime dividing |G/M|
and (Sch) is assumed, then for some prime r' dividing |G/M|, S has at most |S|/r' elements of order
prime to r'. (b) If S has at least c|S| pi-elements, then |G/M| <= 1/c."

Difference: (a) has `M ≠ ⊤` for "a prime r dividing |G/M|". (b) is `|G/M| · #{pi-elements of S} ≤ |S|`. (Sch) is `Schreier`. -/
def IV_14 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G], Item4.InCl G S →
    ∀ (m : ℕ) (N M : Subgroup G), KegelC G m N M →
      (Ext_CFSG → Ext_Out → M ≠ ⊤ → ∃ r : ℕ, r.Prime ∧ r ∣ M.index ∧
        Nat.card {y : S // (orderOf y).Coprime r} * r ≤ Nat.card S) ∧
      M.index * Nat.card {y : S // IsPiElt (piOf m) y} ≤ Nat.card S

/-- **(O1)-(O4)** (lines 826-832), `q = 2^f`. "(O1) If m = (q^2+q+1)/d with d = gcd(3,q-1) and q !=
2, 4, then ord_m(2) = 3f. (O2) If m = (q^2-q+1)/d with d in {1, gcd(3,q+1)}, m > 1 and m prime to 3,
q >= 4, then ord_m(2) = 6f. (O3) ord of 2 modulo q^2+1 is 4f. (O4) ord of 2 modulo m = q^4-q^2+1 is
12f." -/
def IV_O : Prop :=
  ∀ f : ℕ, 1 ≤ f →
    (f ≠ 1 → f ≠ 2 →
      orderOf (2 : ZMod (((2 ^ f) ^ 2 + 2 ^ f + 1) / Nat.gcd 3 (2 ^ f - 1))) = 3 * f) ∧
    (2 ≤ f → ∀ d m : ℕ, (d = 1 ∨ d = Nat.gcd 3 (2 ^ f + 1)) → m * d = (2 ^ f) ^ 2 - 2 ^ f + 1 →
      1 < m → ¬ 3 ∣ m → orderOf (2 : ZMod m) = 6 * f) ∧
    orderOf (2 : ZMod ((2 ^ f) ^ 2 + 1)) = 4 * f ∧
    orderOf (2 : ZMod ((2 ^ f) ^ 4 - (2 ^ f) ^ 2 + 1)) = 12 * f

/-! ## IV.2. `Sz(q)` -/

/-- **(3')** (line 785). "A nonabelian finite simple group of order prime to 3 is Sz(q') with q' =
2^{odd} >= 8 (Thompson; also immediate from CFSG)." -/
def IV_3prime : Prop :=
  Ext_CFSG → Ext_Orders → ∀ (T : Type) [Group T], NonabSimple T → ¬ 3 ∣ Nat.card T →
    ∃ (d : ValidLieTypeIndex) (n : ℕ), d.val = .suzuki n ∧ Nonempty (T ≃* d.Group)

/-- Section 2, first half (line 836). "these three odd numbers are pairwise coprime with product
(q-1)(q^2+1). So S has four isolated sets, {2} among them", the others being the sets of the primes
of `q-1`, `q+r+1`, `q-r+1`, `r = 2^{n+1}`. -/
def IV_2_isolated : Prop :=
  Ext_Orders → Ext_Simple → Ext_SuzukiCentralizers →
    ∀ (d : ValidLieTypeIndex) (n a b c : ℕ), d.val = .suzuki n → a = 2 ^ (2 * n + 1) - 1 →
      b = 2 ^ (2 * n + 1) + 2 ^ (n + 1) + 1 → c = 2 ^ (2 * n + 1) + 1 - 2 ^ (n + 1) →
        Nat.card d.Group = (2 ^ (2 * n + 1)) ^ 2 * (a * b * c) ∧
        a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧ Odd (a * b * c) ∧ 1 < a ∧ 1 < b ∧ 1 < c ∧
        PiIsolated d.Group {2} ∧ PiIsolated d.Group (piOf a) ∧ PiIsolated d.Group (piOf b) ∧
        PiIsolated d.Group (piOf c)

/-- **Section 2** (lines 765, 836), the theorem for `Sz(q)`. -/
def IV_2 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Thompson → Ext_GruenbergKegel →
    Ext_SuzukiCentralizers → ∀ (d : ValidLieTypeIndex) (n : ℕ), d.val = .suzuki n → Good d.Group

/-! ## The number `m` for the other groups -/

/-- `PSL(3,q)`, `PSU(3,q)`, `Sp(4,q)`, `q = 2^f >= 4` (sections 3-5). -/
def InIVcl : LieTypeIndex → Prop
  | .A n q | .twistedA n q | .B n q => n = 2 ∧ q.p = 2 ∧ 4 ≤ q.card
  | _ => False

/-- `G2(q)`, `q >= 4`, `3D4(q)`, `q >= 2`, `2F4(q)`, `q >= 8` (sections 6-10), `q` even. -/
def InIVex : LieTypeIndex → Prop
  | .G2 q => q.p = 2 ∧ 4 ≤ q.card
  | .trialityD4 q => q.p = 2
  | .reeF4 n => 1 ≤ n
  | _ => False

/-- `m`: `(q^2+εq+1)/d` for `PSL(3,q)`, `PSU(3,q)` (lines 840, 859), `q^2+1` for `Sp(4,q)` (line
876), `q^2-εq+1` with `3 | q-ε` for `G2(q)` (line 965), `q^4-q^2+1` for `3D4(q)`, `2F4(q)` (lines
966, 967). -/
def ivM : LieTypeIndex → ℕ
  | .A n q => t1C (.A n q)
  | .twistedA n q => t1C (.twistedA n q)
  | .B _ q => q.card ^ 2 + 1
  | .G2 q => if q.card % 3 = 1 then q.card ^ 2 - q.card + 1 else q.card ^ 2 + q.card + 1
  | .trialityD4 q => q.card ^ 4 - q.card ^ 2 + 1
  | .reeF4 n => (2 ^ (2 * n + 1)) ^ 4 - (2 ^ (2 * n + 1)) ^ 2 + 1
  | _ => 1

/-- `|S|_π = m` for `π = π(m)`, `m` odd, and (H) for the `L` that occur (lines 848, 865, 880, 991,
1001, 1015): "|S|/m > m", and "|S|/(m|L|) > 13" for `3D4(2)`, `|L| = 27`.

Difference: (H) with `|L| ≤ 27` is stated for all groups, which is more than needed. -/
def IV_m : Prop :=
  ∀ d : LieTypeIndex, InIVcl d ∨ InIVex d →
    1 < ivM d ∧ Odd (ivM d) ∧ ivM d ∣ lieOrder d ∧ (ivM d).Coprime (lieOrder d / ivM d) ∧
      Even (lieOrder d) ∧ ivM d * (ivM d * 27) ≤ lieOrder d

/-- The numerical part of "Normal nilpotent pi'-subgroups L are trivial" (lines 846, 863, 880, 991,
995-999, 1009-1013): the prime powers `s = r^k > 1`, `r ∤ m`, with `s < |S|_r` and `s = 1 mod m`.
There are none, except: `q = 4`, `s = 2^3` for `PSL(3,4)`, excluded by "|N| = 1 mod 35" (line 844);
`s = 27` for `3D4(2)`; `s = q^3` for `G2(q)`, `ε = -1`, excluded by "|L| = 1 mod m'", `m' =
(q^2-q+1)/3 > 1` (line 1013). -/
def IV_L_num : Prop :=
  (∀ d : LieTypeIndex, InIVcl d ∨ InIVex d → ∀ r k : ℕ, r.Prime → ¬ r ∣ ivM d → 1 ≤ k →
    r ^ k < rPart r (lieOrder d) → r ^ k ≡ 1 [MOD ivM d] →
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent) ∧
  ¬ 2 ^ 3 ≡ 1 [MOD 5] ∧
  ∀ q : PrimePower, q.p = 2 → 4 ≤ q.card → q.card % 3 = 2 → ∃ u : ℕ, u.Prime ∧ u ≠ 3 ∧
    u ∣ q.card ^ 2 - q.card + 1 ∧ ¬ 2 ^ (3 * q.exponent) ≡ 1 [MOD u]

/-! ## IV.3, IV.4, IV.5. `PSL(3,q)`, `PSU(3,q)`, `Sp(4,q)` -/

/-- The order of the automizer of the torus: "|N_S(H)/H| = 3" (lines 842, 861), "with automizer of
order 4" (line 878). -/
def ivC : LieTypeIndex → ℕ
  | .B _ _ => 4
  | _ => 3

/-- **Isolation** in sections 3, 4, 5 (lines 842, 861, 878). "So C_S(x) is the image of the torus …,
of order m. Thus pi is isolated, |S|_pi = m, and the torus image H satisfies |N_S(H)/H| = 3 with
N_S(H)/H acting freely on H \ {1}. So S has (m-1)|S|/(3m) nontrivial pi-elements." The same for
`PSU(3,q)`, and with 4 for `Sp(4,q)`, where "C_S(x) is the cyclic torus of order m".

Differences: "acting freely" is `C_S(y) = C_S(x)` for `1 ≠ y ∈ C_S(x)`. `IsCyclic` is stated for all
three. For `q` odd, `PSL(3,q)`, `PSU(3,q)`, this is `T1_2`. -/
def IV_345_centralizer : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InIVcl d.val →
    (∀ (u : ℕ) (x : d.Group), u.Prime → u ∣ ivM d.val → orderOf x = u →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = ivM d.val ∧
      (∀ y ∈ centralizer {x}, y ≠ 1 → centralizer {y} = centralizer {x}) ∧
      Nat.card (normalizer (centralizer {x} : Set d.Group)) = ivC d.val * ivM d.val) ∧
    PiIsolated d.Group (piOf (ivM d.val)) ∧
    piCount d.Group (piOf (ivM d.val)) * (ivC d.val * ivM d.val) =
      Nat.card d.Group * (ivM d.val - 1)

/-- **The counts for "G = T"** (lines 850-853, 867-870, 882-892). "it is enough to show that S has
more than |S|/r elements of order prime to r, for each prime r not in pi", for `PSL(3,q)`, `q >= 8`,
`PSU(3,q)` and `Sp(4,q)`, `q >= 4`.

(St) is `Ext_UnipotentCount`; `Ext_ConnectedCentralizers`, with `s = 1`, says that `X` is connected
reductive, and `Ext_Quasisimple` serves to pass from `X^F` to `S`.

Not proved here, and no proof uses it; it is recorded for the comparison with the source. -/
def IV_345_count : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_UnipotentCount → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InIVcl d.val → (∀ q, d.val = .A 2 q → q.card ≠ 4) →
      ∀ r : ℕ, r.Prime → ¬ r ∣ ivM d.val →
        Nat.card d.Group < r * Nat.card {y : d.Group // (orderOf y).Coprime r}

/-- **`q = 4`** in section 3 (line 844). "|S| = 20160 = 2^6.3^2.5.7." "So {2}, {3}, {5}, {7} are all
isolated"; "8064 elements of order 5", "5760 elements of order 7". -/
def IV_3_four : Prop :=
  Ext_Orders → Ext_Simple → ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .A 2 q →
    q.card = 4 → Nat.card d.Group = 20160 ∧ 20160 = 2 ^ 6 * 3 ^ 2 * 5 * 7 ∧
      (∀ s ∈ ({2, 3, 5, 7} : Set ℕ), PiIsolated d.Group {s}) ∧
      Nat.card {y : d.Group // orderOf y = 5} = 8064 ∧
      Nat.card {y : d.Group // orderOf y = 7} = 5760

/-- The theorem for `PSL(3,4)` (lines 767, 844): "PROVED ASSUMING (GK), no CFSG". -/
def IV_3_four_good : Prop :=
  Ext_Orders → Ext_Simple → Ext_Thompson → Ext_GruenbergKegel →
    ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .A 2 q → q.card = 4 → Good d.Group

/-- **Sections 3, 4, 5** (lines 766, 768, 769, 838-894), the theorem for `PSL(3,q)`, `PSU(3,q)`,
`Sp(4,q)`. `Ext_CFSG` and `Ext_Out` only give (Sch). -/
def IV_345 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Thompson → Ext_GruenbergKegel →
    Ext_Quasisimple → Ext_UnipotentCount → Ext_ConnectedCentralizers →
      ∀ d : ValidLieTypeIndex, InIVcl d.val → Good d.Group

/-! ## IV.6. Identification lemma for `G2`, `3D4`, `2F4`

Common difference: the source assumes `k = |G/T| ≤ 6` (`≤ 4` for `3D4`) and that no prime `u` with
`ord_u(2) = E` divides `k`. Here `k` is only a divisor of `|Out T|`, so the statements are stronger:
`E ≤ a N + v_2|Out T|` and `a N ≤ E` already bound `a`, and in odd characteristic `III_L7` is used
instead of `|T| < |T|_p^3`. So the bounds for `|G/M|` in section 7 are not needed. -/

/-- **6.1**, "T alternating" (line 909). -/
def IV_61_alt : Prop :=
  ∀ d : LieTypeIndex, InIVex d → ∀ n k : ℕ, 5 ≤ n → k ∣ (if n = 6 then 4 else 2) →
    lieOrder d = n.factorial / 2 * k → k = 1

/-- **6.1**, "T sporadic or 2F4(2)'" (line 911). -/
def IV_61_sporadic : Prop :=
  ∀ d : LieTypeIndex, InIVex d →
    (∀ (s : SporadicName) (k : ℕ), k ∣ sporadicOut s → lieOrder d = sporadicOrder s * k → k = 1) ∧
    ∀ k : ℕ, k ∣ lieOut .tits → lieOrder d = lieOrder .tits * k → k = 1

/-- **6.1**, "T of Lie type in odd characteristic p (including A_6 = PSL(2,9) and G2(2)' =
PSU(3,3))" (lines 913-918). -/
def IV_61_odd : Prop :=
  ∀ d d' : LieTypeIndex, InIVex d → d'.InStandardRange → d'.characteristic ≠ 2 →
    ∀ k : ℕ, k ∣ lieOut d' → lieOrder d = lieOrder d' * k → k = 1

/-- **6.1**, "T of Lie type in characteristic 2" (lines 920-960). Because `k` is not bounded by 6 here,
lines 948 and 957 (`T = 2F4`) have to be replaced: for `S = G2(q)`, `b²+b+1 > |Out T|`; for `S =
3D4(q)` the quotient of the orders is not an integer. -/
def IV_61_even : Prop :=
  ∀ d d' : LieTypeIndex, InIVex d → d'.InStandardRange → d'.characteristic = 2 → d' ≠ .tits →
    ∀ k : ℕ, k ∣ lieOut d' → lieOrder d = lieOrder d' * k → k = 1

/-- **Lemma 6.1** (line 905). "Let T be nonabelian simple, T <= G <= Aut(T), |G| = |S| … Then k =
1."

Difference: `G` is an almost simple group `X`, and `k = 1` is "`X` is simple". -/
def IV_61 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → ∀ d : LieTypeIndex, InIVex d →
    ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X → Nat.card X = lieOrder d →
      IsSimpleGroup X

/-! ## IV.7. Isolated tori -/

/-- **Lemma 7.1**, centralizers (lines 965-967). "(a) Let S = G2(q), q >= 4, and let u != 3 be a
prime dividing q^2+q+1 or q^2-q+1. If x in S has order u, then C_S(x) is a torus of order q^2+q+1 or
q^2-q+1 respectively. In particular u is not adjacent to 2." For (b) and (c): `|C_S(x)| = |Y^F|` is
`m`, resp. `m_+` or `m_-` (lines 973-976).

Differences: "a torus" is "abelian". The proof is by `IV_torus_sum`, not by (Spr) or roots. -/
def IV_71_centralizer : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InIVex d.val → ∀ (u : ℕ) (x : d.Group), u.Prime → orderOf x = u →
      (∀ q, d.val = .G2 q → u ≠ 3 →
        (u ∣ q.card ^ 2 + q.card + 1 → Nat.card (centralizer {x}) = q.card ^ 2 + q.card + 1) ∧
        (u ∣ q.card ^ 2 - q.card + 1 → Nat.card (centralizer {x}) = q.card ^ 2 - q.card + 1)) ∧
      (∀ q, d.val = .trialityD4 q → u ∣ ivM d.val → Nat.card (centralizer {x}) = ivM d.val) ∧
      (∀ n, d.val = .reeF4 n →
        (u ∣ reePlus n → Nat.card (centralizer {x}) = reePlus n) ∧
        (u ∣ reeMinus n → Nat.card (centralizer {x}) = reeMinus n)) ∧
      (u ∣ ivM d.val ∨ (∃ q, d.val = .G2 q ∧ u ≠ 3 ∧
          (u ∣ q.card ^ 2 + q.card + 1 ∨ u ∣ q.card ^ 2 - q.card + 1)) →
        Nonadjacent d.Group 2 u ∧ ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a)

/-- "m = q^4-q^2+1 = m_+ m_-" (line 967), "they are coprime" (line 980), and `m_-, m_+ > 1`. -/
def IV_71_num : Prop :=
  ∀ n : ℕ, 1 ≤ n → reePlus n * reeMinus n = ivM (.reeF4 n) ∧
    (reePlus n).Coprime (reeMinus n) ∧ 1 < reeMinus n ∧ reeMinus n < reePlus n

/-- **Lemma 7.1**, isolation (lines 965-967, 978). "pi = pi(m) is isolated, |S|_pi = m". The second
part is `IV_m`. This and `Nonadjacent … 2 u` in `IV_71_centralizer` are all that sections 8 to 10
use. -/
def IV_71_isolated : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InIVex d.val → PiIsolated d.Group (piOf (ivM d.val))

/-- **Lemma 7.1**, the counts (lines 965-967, 980). "S has at least (m-1)|S|/(6m) nontrivial
pi-elements" for `G2(q)`, "(m-1)|S|/(4m)" for `3D4(q)`, "(|S|/12)(2 - 1/m_+ - 1/m_-)" for `2F4(q)`.

Not proved here, and no proof uses it: it serves only for the bounds `|G/M| <= 6, 4, 6` (lines
983-985), and `IV_61` does without them. It is recorded for the comparison with the source. (Spr) enters here: for
`G2`, `3D4` the numbers 6 and 4 are in `Ext_TorusTables`; for `2F4` the bound 12 for `|C_{W,F}(w)|`
needs a finite computation in W(F4). -/
def IV_71_count : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → ∀ d : ValidLieTypeIndex, InIVex d.val →
      (∀ q, d.val = .G2 q → Nat.card d.Group * (ivM d.val - 1) ≤
        6 * ivM d.val * piCount d.Group (piOf (ivM d.val))) ∧
      (∀ q, d.val = .trialityD4 q → Nat.card d.Group * (ivM d.val - 1) ≤
        4 * ivM d.val * piCount d.Group (piOf (ivM d.val))) ∧
      ∀ n, d.val = .reeF4 n → Nat.card d.Group * (2 * ivM d.val - reeMinus n - reePlus n) ≤
        12 * ivM d.val * piCount d.Group (piOf (ivM d.val))

/-! ## IV.8, IV.9, IV.10 -/

/-- "Normal nilpotent pi'-subgroups L are trivial" (lines 846, 863, 880, 991, 995-999, 1009-1015),
for all groups of sections 3 to 10. For `3D4(2)`: "So |L| is 1 or 27" (line 999). -/
def IV_L : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ d : ValidLieTypeIndex, InIVcl d.val ∨ InIVex d.val → ∀ (G : Type) [Group G],
      Item4.InCl G d.Group → ∀ L : Subgroup G, L.Normal → Group.IsNilpotent L →
        (Nat.card L).Coprime (ivM d.val) →
          L = ⊥ ∨ ((∃ q, d.val = .trialityD4 q ∧ q.card = 2) ∧ Nat.card L = 27)

/-- Section 9, `q = 2` (line 1003). "Suppose q = 2 and |N| = 27. … Then an element of order 13
centralizes N, against the isolation of 13. So N = 1."

Difference: a statement about any finite group `G` in the situation of 1.3 with `m = 13`; of `|G| =
|S|` only "7^2 divides |G|" is used. -/
def IV_9_two : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N M : Subgroup G), 7 ^ 2 ∣ Nat.card G →
    PiIsolated G (piOf 13) → KegelC G 13 N M → Nat.card N ≠ 27

/-- **Sections 8, 9, 10** (lines 770-772, 989-1015), the theorem for `G2(q)`, `3D4(q)`, `2F4(q)`. -/
def IV_8910 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Thompson → Ext_GruenbergKegel →
    Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
      ∀ d : ValidLieTypeIndex, InIVex d.val → Good d.Group

/-! ## The Theorem -/

/-- **Theorem of Part IV** (line 761). "Let S be one of the groups below and G in cl(S). Then G is
simple." The result for the Main Theorem: the family `IV`. -/
def IV_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Thompson → Ext_GruenbergKegel →
    Ext_SuzukiCentralizers → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
      Fam .IV

end Kourovka.Blueprint
