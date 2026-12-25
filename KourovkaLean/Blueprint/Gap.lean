import KourovkaLean.Blueprint.R1
import KourovkaLean.Blueprint.GapNumbers
import KourovkaLean.Blueprint.GapDegree

/-!
# Blueprint: Vol. II, Part VI (T is not alternating) and Part VII (the Gap Lemma)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 1200-1452. Statements only. The purely
numerical statements are in `Blueprint/GapNumbers.lean`, section VII.3 is in
`Blueprint/GapDegree.lean`.

Common differences: groups are in `Type`; `G` is finite because `InCl G S` holds and `S` is finite.
`S` is `d.Group` for an index `d` of the part `.Gap`; the parameters `E, n, f` of `d` are given by
`GapS`. `|S|` is written `E.order n f`; it is `Nat.card d.Group` by `Ext_Orders` and `Gap_order`.
`|Out T|` is the index of `Inn T` in `Aut T`, as in `External/Allowed.lean`.

What is needed from Part III (`TrackB/`) is stated below, in the section on input from Part III, as
propositions `III_…`. They are explicit arguments of the statements that use them. They are not
external hypotheses: Part III proves them, and the external theorems that its proofs use are named
in the docstrings.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

/-! ## Notation -/

/-- `d` is the index of `S = Sp_{2n}(2^f)`, resp. `S = Omega^+_{2n}(2^f)`. On the list
`Sp_{2n}(q)`, `q` even, has the name `B n q`. -/
def IsGapIndex (d : LieTypeIndex) (E : EvenFamily) (n f : ℕ) : Prop :=
  ∃ q : PrimePower, q.p = 2 ∧ q.exponent = f ∧
    match E with
    | .Sp => d = .B n q
    | .OmegaPlus => d = .D n q

/-- `d.Group` is the group `S` of the Gap Lemma with the parameters `E, n, f`. -/
def GapS (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ) : Prop :=
  IsGapIndex d.val E n f ∧ GapRange E n f

/-- The groups of the part `.Gap` are the groups `S` of the Gap Lemma (line 1220). -/
def Gap_index : Prop :=
  ∀ d : ValidLieTypeIndex, part d.val = .Gap ↔ ∃ E n f, GapS d E n f

/-- The socle of a finite group: the join of the minimal normal subgroups. -/
def socle (X : Type) [Group X] : Subgroup X :=
  sSup {N : Subgroup X | N.Normal ∧ N ≠ ⊥ ∧ ∀ N' : Subgroup X, N'.Normal → N' ≤ N →
    N' = ⊥ ∨ N' = N}

/-- "T = soc(G/K)", up to isomorphism, with `K` the solvable radical of `G`. That `K` is normal is
proved in `Item1/SolvableRadical.lean`. -/
def SocleIs (G T : Type) [Group G] [Group T] : Prop :=
  ∃ _ : (solvableRadical G).Normal, Nonempty (socle (G ⧸ solvableRadical G) ≃* T)

/-- "T <= G/K <= Aut T" for `T = soc(G/K)` nonabelian simple. The source has it from L4 (line 1202,
line 1245); it needs only that `G/K` has no solvable normal subgroup. `φ` maps `G/K` into `Aut T`,
and `H` is the preimage of `T` in `G`. -/
def Socle_almostSimple : Prop :=
  ∀ (G T : Type) [Group G] [Finite G] [Group T], NonabSimple T → SocleIs G T →
    ∃ _ : (solvableRadical G).Normal,
      (∃ φ : G ⧸ solvableRadical G →* MulAut T, Function.Injective φ ∧ Inn T ≤ φ.range) ∧
      ∃ (H : Subgroup G) (ψ : H →* T), H.Normal ∧ solvableRadical G ≤ H ∧ Function.Surjective ψ ∧
        ψ.ker = (solvableRadical G).subgroupOf H

/-- The hypotheses on `G` and `T` in the Gap Lemma (line 1220), without the kind of `T`: "|G| = |S|
… there is a bijection f0: G -> S with |x| dividing |f0(x)|; the solvable radical K of G has even
order; T = soc(G/K) is nonabelian simple". -/
def GapGroup (S G T : Type) [Group S] [Group G] [Group T] : Prop :=
  Item4.InCl G S ∧ Even (Nat.card (solvableRadical G)) ∧ NonabSimple T ∧ SocleIs G T

/-- The kinds of `T` in the Gap Lemma (line 1220): "T … is alternating, sporadic, 2F4(2)', or of Lie
type in odd characteristic (and not of characteristic 2)".

Difference: "of Lie type in odd characteristic" is read on the list, and "and not of characteristic
2" is dropped. So `PSL₂(7) = PSL₃(2)` and `PSU₃(3) = G₂(2)′` are included, and the Gap Lemma below
is slightly stronger than in the source; the proof of the source covers these groups. `PSp₄(3)`,
with the name `PSU₄(2)`, and `²G₂(3)′ = PSL₂(8)` are groups of characteristic 2 here, as in the
source. -/
def GapKind (T : Type) [Group T] : Prop :=
  (∃ k : ℕ, 5 ≤ k ∧ Nonempty (T ≃* alternatingGroup (Fin k))) ∨
    (∃ s : SporadicName, IsSporadicLike s T) ∨
    (∃ d : ValidLieTypeIndex, d.val = .tits ∧ Nonempty (T ≃* d.Group)) ∨
    ∃ d : ValidLieTypeIndex, d.val.characteristic ≠ 2 ∧ Nonempty (T ≃* d.Group)

/-! ## Input from Part III -/

/-- `u` is one of the second primes of III.9 (ii) (line 755): "For Omega^+ … every u with ord_u(q) =
n-1 >= 3, and for Sp with n odd … every u with ord_u(q) = n". -/
def SecondPrime (E : EvenFamily) (n f u : ℕ) : Prop :=
  match E with
  | .Sp => Odd n ∧ orderOf ((2 ^ f : ℕ) : ZMod u) = n
  | .OmegaPlus => orderOf ((2 ^ f : ℕ) : ZMod u) = n - 1

/-- From Part III, sections 2 and 7 (centralizers): "Every element of order u in S has centralizer
of order C" (line 1245), for `ord_u(q) = m`. Weak form: the primes adjacent to `u` divide `C`. It
gives `u ≁ 2`, because `C` is odd. Part III uses the geometry of the natural module. -/
def III_adjacent : Prop :=
  ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
    ∀ u r : ℕ, u.Prime → r.Prime → r ≠ u → orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n →
      ¬ Nonadjacent d.Group u r → r ∣ gapC E n f

/-- From Part III, sections 2 and 7: the second primes are not adjacent to 2 (line 1214: "the
centralizers in S of these elements are cyclic of the odd orders …, so u ≁ 2 and u' ≁ 2"). -/
def III_nonadjacent_two : Prop :=
  ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
    ∀ u : ℕ, u.Prime → SecondPrime E n f u → Nonadjacent d.Group u 2

/-- From Part III, section 9, (ii) (line 755): "Every prime u with ord_u(q) = 2n (Sp), resp. 2n-2
(Omega^+), divides |T| and not |K| … For Omega^+ the same holds for every u with ord_u(q) = n-1 >=
3, and for Sp with n odd for every u with ord_u(q) = n." Here `|K|` may be odd. The proofs of L2,
L3, L4 use Feit-Thompson, (FC) (`Ext_FrobeniusComplementTwo` and `Lib/Cyclic.lean`) and `Ext_CA`;
the primes and the order of `S` need `Ext_Zsigmondy` and `Ext_Orders`. -/
def III_ii : Prop :=
  ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ u : ℕ, u.Prime →
        orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n ∨ SecondPrime E n f u →
          ¬ u ∣ Nat.card (solvableRadical G) ∧
            ∀ (T : Type) [Group T], SocleIs G T → u ∣ Nat.card T

/-- From Part III, section 9, (i) (line 753), that is L5 with the remark on `C_G(V)` (lines 1249,
1251): "If |K| is even, every 2-chief factor V of G in K has X0 | dim V <= log2|S|_2, where X0 = …
2nf, resp. (2n-2)f, and C_G(V) <= K, so T is a section of GL(V)." Weak form: there is one `V`, given
by the action `ρ` of `G` on a basis of it; `2^e` divides `|K|`, which gives the bound for `e`. Its
proof uses `Ext_Zsigmondy` (a prime u with ord_u(2) = mf), `III_adjacent` and `III_ii`. -/
def III_i : Prop :=
  ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group → Even (Nat.card (solvableRadical G)) →
      ∃ e : ℕ, 1 ≤ e ∧ E.m n * f ∣ e ∧ 2 ^ e ∣ Nat.card (solvableRadical G) ∧
        ∃ ρ : G →* GL (Fin e) (ZMod 2), ρ.ker ≤ solvableRadical G

/-- Theorem B of Part III (line 696), for `S` as in the Gap Lemma: "T = soc(G/K) is nonabelian
simple, and either G ≅ S, or |K| is even and T is alternating, sporadic, ²F₄(2)′ or of odd
characteristic only" (line 56). Used only in `Fam_Gap_of`. Its proof uses `Ext_CFSG`, `Ext_Orders`,
`Ext_Simple`, `Ext_Out` and what `III_ii` uses. -/
def III_TheoremB : Prop :=
  ∀ d : ValidLieTypeIndex, part d.val = .Gap → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
    Nonempty (G ≃* d.Group) ∨
      ∃ (T : Type) (_ : Group T), GapGroup d.Group G T ∧ GapKind T

/-! ## Part VI -/

/-- **Lemma A1** (line 1204). "In A_m, an odd prime u with u <= m is adjacent to 2 iff m >= u+4." -/
def Lemma_A1 : Prop :=
  ∀ m u : ℕ, u.Prime → u ≠ 2 → u ≤ m →
    (¬ Nonadjacent (alternatingGroup (Fin m)) u 2 ↔ u + 4 ≤ m)

/-- **Lemma A2** (line 1207). "Let G in cl(S) with T = soc(G/K) ≅ A_m, and let u be a prime with
u ≁ 2 in S and u | |T|. Then u <= m <= u+3."

Differences: `u ≠ 2` is explicit ("a ≁ b" is defined for different primes, line 7). `S` is any
finite group. L1(a) is used only for the section `T` and is part of the proof. -/
def Lemma_A2 : Prop :=
  ∀ (S G : Type) [Group S] [Finite S] [Group G] (m u : ℕ), Item4.InCl G S →
    SocleIs G (alternatingGroup (Fin m)) → u.Prime → u ≠ 2 → Nonadjacent S u 2 →
    u ∣ Nat.card (alternatingGroup (Fin m)) → u ≤ m ∧ m ≤ u + 3

/-- **Theorem A3** (lines 1210-1212). "(a) Let S = Sp_{2n}(q) with n >= 3 odd and (n,q) != (3,2).
Then no G in cl(S) has T ≅ A_m. (b) Let S = Omega^+_{2n}(q) with n >= 4 even and (n,q) != (4,2).
Then no G in cl(S) has T ≅ A_m." `|K|` is not supposed to be even. -/
def Theorem_A3 : Prop :=
  Ext_Zsigmondy → III_adjacent → III_nonadjacent_two → III_ii →
    ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f → (E = .Sp → Odd n) →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ m : ℕ,
        ¬ SocleIs G (alternatingGroup (Fin m))

/-! ## VII.1 and VII.2 -/

/-- (sec) (line 1242): "T is a quotient of a subgroup of GL_d(2) for some d <= N." -/
def IsSectionGL2 (T : Type) [Group T] (N : ℕ) : Prop :=
  ∃ d ≤ N, ∃ (H : Subgroup (GL (Fin d) (ZMod 2))) (φ : H →* T), Function.Surjective φ

/-- **Lemma VII.1** (lines 1238-1243). "Every prime u with ord_u(q) = m satisfies u >= 7, divides
|T| and does not divide |K|." Moreover (a), (b), (c), (sec) and (K-) hold. The clause "divides |T|" and
(a), (b), (c), (K-) are `NumCond` for `|T|` and `|Out T|`.

Difference: the kind of `T` is not used, so it is not a hypothesis. -/
def Lemma_VII1 : Prop :=
  Ext_Orders → III_adjacent → III_ii → III_i →
    ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
      ∀ (G T : Type) [Group G] [Group T], GapGroup d.Group G T →
        (∀ u : ℕ, u.Prime → orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n →
          7 ≤ u ∧ u ∣ Nat.card T ∧ ¬ u ∣ Nat.card (solvableRadical G)) ∧
        NumCond E n f (Nat.card T) (Inn T).index ∧
        IsSectionGL2 T (E.N n f)

/-- **The consequence of Lemma VII.2** (line 1281): "By (sec), Lemma VII.2 applies with d <= N: T
embeds in PGL_d(F) for some d <= N." Lemma VII.2 is `Kourovka.volII_lemmaVII2`. -/
def Cor_VII2 : Prop :=
  ∀ (T : Type) [Group T] (N : ℕ), NonabSimple T → IsSectionGL2 T N → ∃ d ≤ N, EmbedsPGL T d

/-! ## VII.3, last statement -/

/-- `|Out T|` for `T` on the list: the numbers of `External/Tables.lean`. -/
def Out_index : Prop :=
  Ext_Out → ∀ d : ValidLieTypeIndex, (Inn d.Group).index = lieOut d.val

/-- **Lemma VII.3, last statement** (lines 1287, 1307): "Consequently, for the T of a violator,
Q^h <= M in all cases." The groups `PSU₄(3)`, `Ω₇(3)`, `G₂(3)` are included. -/
def Cor_VII3 : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz →
    III_adjacent → III_ii → III_i →
    ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f →
      ∀ (G T : Type) [Group G] [Group T], GapGroup d.Group G T →
        ∀ d' : ValidLieTypeIndex, d'.val.characteristic ≠ 2 → Nonempty (T ≃* d'.Group) →
          d'.val.fieldOrder ^ gapH d'.val ≤ 2 * E.N n f + 1

/-! ## VII.4 to VII.7 -/

/-- **Proposition 5** (line 1335). "T is not alternating." -/
def Prop_5 : Prop :=
  Ext_Orders → Ext_Out → Ext_Zsigmondy → III_adjacent → III_nonadjacent_two → III_ii → III_i →
    ∀ d : ValidLieTypeIndex, part d.val = .Gap → ∀ (G T : Type) [Group G] [Group T],
      GapGroup d.Group G T → ∀ k : ℕ, ¬ Nonempty (T ≃* alternatingGroup (Fin k))

/-- **Proposition 6** (line 1352). "T is not sporadic and not 2F4(2)'." -/
def Prop_6 : Prop :=
  Ext_Orders → Ext_Out → Ext_Zsigmondy → III_adjacent → III_ii → III_i →
    ∀ d : ValidLieTypeIndex, part d.val = .Gap → ∀ (G T : Type) [Group G] [Group T],
      GapGroup d.Group G T → (∀ s : SporadicName, ¬ IsSporadicLike s T) ∧
        ∀ d' : ValidLieTypeIndex, d'.val = .tits → ¬ Nonempty (T ≃* d'.Group)

/-- **Proposition 7** (line 1364). "If mf <= 24, then T is not of odd characteristic." -/
def Prop_7 : Prop :=
  Ext_Orders → Ext_Out → Ext_Quasisimple → Ext_Multiplier → Ext_Containments →
    Ext_LandazuriSeitz → III_adjacent → III_ii → III_i →
    ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f → E.m n * f ≤ 24 →
      ∀ (G T : Type) [Group G] [Group T], GapGroup d.Group G T →
        ∀ d' : ValidLieTypeIndex, d'.val.characteristic ≠ 2 → ¬ Nonempty (T ≃* d'.Group)

/-- **Proposition 8** (line 1436). "If mf >= 26, T is not of odd characteristic." It uses the
outcome of the computation C1. -/
def Prop_8 : Prop :=
  Ext_Orders → Ext_Out → Ext_Quasisimple → Ext_Multiplier → Ext_Containments →
    Ext_LandazuriSeitz → Computation_C1 → III_adjacent → III_ii → III_i →
    ∀ (d : ValidLieTypeIndex) (E : EvenFamily) (n f : ℕ), GapS d E n f → 26 ≤ E.m n * f →
      ∀ (G T : Type) [Group G] [Group T], GapGroup d.Group G T →
        ∀ d' : ValidLieTypeIndex, d'.val.characteristic ≠ 2 → ¬ Nonempty (T ≃* d'.Group)

/-- The conclusion of the Gap Lemma: "There is no group G with …" (line 1220). -/
def NoViolator : Prop :=
  ∀ d : ValidLieTypeIndex, part d.val = .Gap → ∀ (G T : Type) [Group G] [Group T],
    GapGroup d.Group G T → ¬ GapKind T

/-- **The Gap Lemma** (lines 1220 and 1449). "The Gap Lemma holds."

Difference: `Ext_CFSG` is not an argument. The kind of `T` is a hypothesis, and in Part III the
classification enters through `Ext_CA`. -/
def Gap_Lemma : Prop :=
  Ext_Orders → Ext_Out → Ext_Quasisimple → Ext_Multiplier → Ext_Containments →
    Ext_LandazuriSeitz → Ext_Zsigmondy → Computation_C1 →
    III_adjacent → III_nonadjacent_two → III_ii → III_i → NoViolator

/-- Section 2, item 7 of the derivation (line 56): "The Gap Lemma of Part VII … excludes the second
alternative. So G ≅ S." -/
def Fam_Gap_of : Prop :=
  Ext_Simple → III_TheoremB → NoViolator → Fam .Gap

end Kourovka.Blueprint
