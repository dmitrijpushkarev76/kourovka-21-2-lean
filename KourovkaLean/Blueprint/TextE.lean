import KourovkaLean.Blueprint.PartIV

/-!
# Blueprint: Vol. I, TEXT E (`G2(q)`, `3D4(q)`, `2G2(q)`, `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 1381-1692. Statements only.

**Left out.** TEXT E also treats `PSL^±(5,q)`, `PSL^±(7,q)`. These groups are covered by TEXT C
(`Fam .C`), as the source says itself (line 174: "TEXT E also covers n = 5, 7"). So all lines about
`PSL^ε(l,q)` (1.1, Lemma 2 (ii), and the `PSL` cases of Propositions 3, 4, 7 and of section 5) have
no statement here.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean`, `T1.lean` and `PartIV.lean`. `|S|`, `|Out T|`
  are the numbers `lieOrder`, `lieOut`; `|S|_p = q^M` is `Lie_charPart` with `M = topM d`.
* `c` is a variable with `IsEC d c`, because "either one if 3 | q" and "c = c₊ or c = c₋" (lines
  1407, 1409) allow two values, and the proofs use both. `π` is `piOf c`.
* "(c) There are normal subgroups R ≤ K of G …" (line 1452) with the additions of (2.3) is `KegelC G
  c R K` of `PartIV.lean`.
* Lemma 6 (line 1520), `|GL(k,r)|_p ≤ (r^k)^{3/2}`, is contained in `GL_rPart_14` of `TextB.lean`
  (exponent 1.4).
* The structure of `C_X(x)` is used in 1.2 only in the form of a count of tori, by the source
  itself (line 1432: `N_C = |C^F|/c` and `N_C = |C^F|_p²`). Replaced: the source then uses that a
  connected reductive group with `|C^F|_p = 1` is a torus and equals the connected centralizer of
  `C^F`. Here: there is exactly one stable maximal torus `T` that contains `x`, `C^F = T^F`, and by
  uniqueness the normalizer of `C^F` normalizes `T`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName fixedSubgroup)

/-! ## 1. The isolated set `π` -/

/-- `G2(q)`, `3D4(q)`, `q` odd, `2G2(q)`, `q = 3^{2m+1} ≥ 27` (line 1385). -/
def InE : LieTypeIndex → Prop
  | .G2 q | .trialityD4 q => q.p ≠ 2
  | .reeG2 m => 1 ≤ m
  | _ => False

/-- The values of `c` (lines 1407-1409). "G2(q): c = q²+q+1 if q ≡ 2 mod 3; c = q²−q+1 if q ≡ 1 mod
3; either one if 3 | q; 3D4(q): c = q^4−q²+1; 2G2(q): c = c₊ or c = c₋", `c± = q ± √(3q) + 1`,
`q = 3^{2m+1}`, `√(3q) = 3^{m+1}`. -/
def IsEC : LieTypeIndex → ℕ → Prop
  | .G2 q, c => (q.card % 3 ≠ 1 ∧ c = q.card ^ 2 + q.card + 1) ∨
      (q.card % 3 ≠ 2 ∧ c = q.card ^ 2 - q.card + 1)
  | .trialityD4 q, c => c = q.card ^ 4 - q.card ^ 2 + 1
  | .reeG2 m, c => c = 3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1 ∨ c = 3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1)
  | _, _ => False

/-- "e = 6, 4, 6 … for G2, 3D4, 2G2" (line 1414). -/
def eAut : LieTypeIndex → ℕ
  | .trialityD4 _ => 4
  | _ => 6

/-- The numbers in **Lemma 1** (line 1414) and the **Remark** (line 1436). "c is prime to 6p and
|S|_π = c." "In every case c ≥ e+1." Added: `|S|` is even, and from the proof of Proposition 3 (line
1477): "c ≤ q²+q+1 < q³ for G2; c ≤ c₊ < q³ for 2G2; c < q^4 for 3D4", in the form in which `IV_13`
uses it. -/
def E_1_num : Prop :=
  ∀ d : LieTypeIndex, InE d → (∃ c, IsEC d c) ∧ Even (lieOrder d) ∧ ∀ c : ℕ, IsEC d c →
    c.Coprime (6 * d.characteristic) ∧ c ∣ lieOrder d ∧ c.Coprime (lieOrder d / c) ∧
      eAut d + 1 ≤ c ∧ c < d.fieldOrder ^ (if topM d = 12 then 4 else 3)

/-- **1.2**, the tori (lines 1420-1432). "Orders of the F-stable maximal tori T^F, with
|N_S(T):T^F| in brackets"; "c is prime to every other torus order in the list"; "its order is
divisible by s and therefore equals c"; "|N_S(C):C^F| is the bracketed number".

Differences: only the consequence, for an `F`-stable maximal torus `T` with a prime `s ∣ c` dividing
`|T^F|`. The table is `Ext_TorusTables`. -/
def E_torus : Prop :=
  Ext_TorusTables → ∀ d : ValidLieTypeIndex, InE d.val → ∀ c : ℕ, IsEC d.val c →
    ∀ T : Subgroup d.AmbientGroup, StableTorus d T → ∀ s : ℕ, s.Prime → s ∣ c →
      s ∣ Nat.card (ambientFixed d T) →
        Nat.card (ambientFixed d T) = c ∧
        (ambientFixed d T).relIndex
          (fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)) = eAut d.val

/-- The maximal tori of the ambient group of `2G2(q)` are the conjugates of the split torus: the
statement `IV_torus_link` for the case that `TorusCase` leaves out. Not a sentence of the source. The
order of the group itself gives the rank 2: `(q³+1)(q-1)/q³ < (√q-1)³`. -/
def E_ree_link : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → ∀ (d : ValidLieTypeIndex) (m : ℕ),
      d.val = .reeG2 m → ∀ (N : ℕ) (ι : d.AmbientGroup →* GL (Fin N) d.Closure),
        IsRealization d N ι →
          ∀ T : Subgroup d.AmbientGroup, IsMaxTorus (T.map ι) ι.range ↔ IsAmbientTorus d T

/-- **The count of 1.2** (line 1432) for `2G2(q)`: the statement `IV_torus_sum` for the case that
`TorusCase` leaves out. "An F-stable maximal torus of C is one of X and contains x"; "By Steinberg
N_C = |C^F|_p²"; the sum of `|T^F|` over these tori is `|C^F|`. -/
def E_ree_sum : Prop :=
  Ext_Orders → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    ∀ (d : ValidLieTypeIndex) (m : ℕ), d.val = .reeG2 m → ∀ x : d.AmbientGroup,
      d.steinberg x = x → (orderOf x).Coprime d.val.characteristic →
      ∃ s : Finset (Subgroup d.AmbientGroup), (∀ T, T ∈ s ↔ StableTorus d T ∧ x ∈ T) ∧
        s.card = rPart d.val.characteristic
          (Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) ^ 2 ∧
        ∑ T ∈ s, Nat.card (ambientFixed d T) =
          Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})

/-- **Lemma 1** (line 1414) for `G2`, `3D4`, `2G2`. "Every x ∈ S of prime order s ∈ π has |C_S(x)| =
c with C_S(x) abelian. Hence π is isolated in S. If H = C_S(x), then H = C_S(y) for all 1 ≠ y ∈ H,
and |N_S(H):H| ≤ e …. S has at least |S|(c−1)/(ce) nontrivial π-elements."

All `F`-stable maximal tori that contain `x` have order `c`, so `|C^F| = c·|C^F|_p²` by the count;
"comparing p-parts, |C^F|_p = 1" (line 1432).

Difference: stated for each `c` separately; the bound for `|N_S(H):H|` as in the header. -/
def E_1 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → ∀ d : ValidLieTypeIndex, InE d.val → ∀ c : ℕ, IsEC d.val c →
      (∀ (s : ℕ) (x : d.Group), s.Prime → s ∣ c → orderOf x = s →
        Nat.card (centralizer {x}) = c ∧
        (∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) ∧
        (∀ y ∈ centralizer {x}, y ≠ 1 → centralizer {y} = centralizer {x}) ∧
        Nat.card (normalizer (centralizer {x} : Set d.Group)) ≤ eAut d.val * c) ∧
      PiIsolated d.Group (piOf c) ∧
      Nat.card d.Group * (c - 1) ≤ c * eAut d.val * piCount d.Group (piOf c)

/-! ## 2. Structure of `G`

(2.1) is `III_L1` and `T1_4_isolated`, (2.2) is `Lemma_I1` (c), (2.4) is `IV_12`: "|M| ≡ 1 mod c".
-/

/-- **(2.5)** (line 1460). "In case (c), let N ≤ O_r(F) be a minimal normal subgroup of G, N ≅
C_r^k. … G/F embeds in GL(k,r)."

Differences: a statement about any finite group `G` with a set `π(m)` isolated in `G`; `F` is `N`
and the source's `N` is `V`. That `V` is an `r`-group and `r ∤ m` is part of the conclusion. -/
def E_25 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (N M : Subgroup G) [N.Normal], 1 < m →
    PiIsolated G (piOf m) → KegelC G m N M → ∀ V : Subgroup G, V.Normal → V ≠ ⊥ → V ≤ N →
      (∀ W : Subgroup G, W.Normal → W ≤ V → W = ⊥ ∨ W = V) →
        ∃ r k : ℕ, r.Prime ∧ ¬ r ∣ m ∧ 1 ≤ k ∧ Nat.card V = r ^ k ∧
          ∃ j : G ⧸ N →* GL (Fin k) (ZMod r), Function.Injective j

/-! ## 3. `G` is not 2-Frobenius; `O_p(F) = 1` -/

/-- The numbers in **Lemma 2** (lines 1468-1472), `p^k ≡ 1 mod c` with `1 < p^k < |S|_p`. "G2, q ≢ 2
mod 3: … 6f | k, |M| ≥ q^6 = |S|_p, impossible. G2, q ≡ 2 mod 3: … k = 3f. 3D4: … 12f | k …
impossible. 2G2: … Both choices of π are allowed in (2.4) …. So |M| ≥ q^6 > q³, impossible." -/
def E_2_num : Prop :=
  ∀ d : LieTypeIndex, InE d → ∀ k : ℕ, 1 ≤ k →
    d.characteristic ^ k < rPart d.characteristic (lieOrder d) →
    (∀ c : ℕ, IsEC d c → d.characteristic ^ k ≡ 1 [MOD c]) →
      ∃ q : PrimePower, d = .G2 q ∧ q.card % 3 = 2 ∧ k = 3 * q.exponent

/-- **Lemma 2** (lines 1464-1465). "Let M ≠ 1 be a normal p-subgroup of G in case (b) or (c), |M| =
p^k. Then |M| < |S|_p, and … (i) S = G2(q), q ≡ 2 mod 3, |M| = q³".

Difference: for every `G ∈ cl(S)`; "the argument of (2.4) uses only isolation" (line 1472). -/
def E_2 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ (M : Subgroup G) (k : ℕ), M.Normal →
        M ≠ ⊥ → Nat.card M = d.val.characteristic ^ k →
          Nat.card M < rPart d.val.characteristic (Nat.card d.Group) ∧
            ∃ q : PrimePower, d.val = .G2 q ∧ q.card % 3 = 2 ∧ Nat.card M = q.card ^ 3

/-- **(2.3)** and **Proposition 3 (7a)** (lines 1446-1454, 1475-1479). "GK(G) is disconnected, and
by Gruenberg-Kegel one of the following holds." (a) is excluded, "G is not 2-Frobenius", and "From
now on we are in case (c)", with the additions "G/K a π'-group", "T ≤ G/R ≤ Aut(T)", "|T|_π = c".

Difference: the proof is `IV_13`. Its hypothesis `c²|L| ≤ |S|` holds for every normal nilpotent
`π'`-subgroup `L`, because `|O_p(L)| ≤ q³` for `G2` and `O_p(L) = 1` for the others by `E_2`, and
the other primes contribute at most `|S|_{p'}/c`; so `c ≤ q³` is enough. This is the inequality of
the proof of Proposition 3, `|C| ≥ q³` against `|C| < c`. "Not 2-Frobenius" is a step in the proof
of `IV_13`, not a part of this statement. -/
def E_3 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → Ext_Thompson → Ext_GruenbergKegel →
    ∀ d : ValidLieTypeIndex, InE d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ c : ℕ, IsEC d.val c → ∃ N M : Subgroup G, KegelC G c N M

/-- **Proposition 4** (line 1481). "O_p(F) = 1." For `G2(q)`, `q ≡ 2 mod 3`, by (2.5), a Zsigmondy
prime `t` of `p^{6f}-1` and `|S|_t ≤ q²−q+1 < c` (line 1485). -/
def E_4 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ c : ℕ, IsEC d.val c →
        ∀ N M : Subgroup G, KegelC G c N M → ¬ d.val.characteristic ∣ Nat.card N

/-! ## 4. `F(G) = 1` -/

/-- `β` (line 1498): "G2(q): β = 4(q+1)²; 3D4(q): β = (q²+q+1)²; 2G2(q): β = c₊". -/
def eBeta : LieTypeIndex → ℕ
  | .G2 q => 4 * (q.card + 1) ^ 2
  | .trialityD4 q => (q.card ^ 2 + q.card + 1) ^ 2
  | .reeG2 m => 3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1
  | _ => 0

/-- **Lemma 5** (line 1497). "For every prime r ≠ p, |S|_r ≤ β". -/
def E_5 : Prop :=
  ∀ d : LieTypeIndex, InE d → ∀ r : ℕ, r.Prime → r ≠ d.characteristic →
    rPart r (lieOrder d) ≤ eBeta d

/-- The numbers in **Proposition 7** (lines 1526-1529): "Lemma 6 gives |S|_p ≤ β^{3/2}. We refute
this." Written as `β³ < (|S|_p)²`. -/
def E_7_num : Prop :=
  ∀ d : LieTypeIndex, InE d → eBeta d ^ 3 < (d.fieldOrder ^ topM d) ^ 2

/-- **Proposition 7 (7b, 7c)** (line 1524). "F = 1." -/
def E_7 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → ∀ d : ValidLieTypeIndex, InE d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ∀ c : ℕ, IsEC d.val c →
        ∀ N M : Subgroup G, KegelC G c N M → N = ⊥

/-! ## 5. `m = 1` -/

/-- The end of section 4 (line 1534) and **Lemma 8** (line 1540). "So G is almost simple with socle
T, and |S| = |T|·m, m | |Out(T)|, c = |T|_π." "m ≤ e. So m ≤ 6, 4, 6 … for G2, 3D4, 2G2".

Difference: "c divides |T|", for every admissible `c`, instead of `c = |T|_π`; together with
`E_1_num` the two are equivalent. `m` divides `|Out T|` by `III_index`, resp. `Ext_Out`. -/
def E_8 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount →
    Ext_TorusCount → Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers →
    Ext_TorusTables → Ext_Thompson → Ext_GruenbergKegel →
    ∀ d : ValidLieTypeIndex, InE d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      TauCeti.IsAlmostSimple G ∧ (Subgroup.socle G).index ≤ eAut d.val ∧
        ∀ c : ℕ, IsEC d.val c → c ∣ Nat.card (Subgroup.socle G)

/-- **5.1** (lines 1559-1569), for the numbers. "If n ≥ s+3, T has an element of order 3s,
impossible, as 3 ∉ π and π is isolated in T. So n−2 ≤ s ≤ n for all s ∈ π"; "In all cases |T| >
|S|". The hypotheses are for every admissible `c`: "For q = 3 choose c = 13". -/
def E_51 : Prop :=
  ∀ d : LieTypeIndex, InE d → ∀ n : ℕ, 5 ≤ n →
    (∀ c : ℕ, IsEC d c → c ∣ n.factorial / 2 ∧ ∀ s : ℕ, s.Prime → s ∣ c → n ≤ s + 2) →
      lieOrder d < n.factorial / 2

/-- **5.2** (lines 1571-1586), for the numbers: `T` is not "sporadic or 2F4(2)'". -/
def E_52 : Prop :=
  ∀ d : LieTypeIndex, InE d →
    (∀ (s : SporadicName) (k : ℕ), k ∣ sporadicOut s → lieOrder d ≠ sporadicOrder s * k) ∧
    ∀ k : ℕ, k ∣ lieOut .tits → lieOrder d ≠ lieOrder .tits * k

/-- **5.3** (lines 1588-1593), for the numbers: `T` is not "of Lie type in characteristic r ≠ p".

Difference: the Tits group is included; it is excluded in 5.2. Lemma 9 (line 1544) is used only here
and in 5.4; `Lie_cube` and `Lie_oddOut` are similar bounds, so it has no statement of its own. -/
def E_53 : Prop :=
  ∀ d d' : LieTypeIndex, InE d → d'.InStandardRange → d'.characteristic ≠ d.characteristic →
    ∀ k : ℕ, k ∣ lieOut d' → lieOrder d ≠ lieOrder d' * k

/-- **5.4** (lines 1598-1656, 1673), "T of Lie type in characteristic p", for the numbers. "Every
case is contradictory. So m = 1". `k = m`; the bound `k ≤ e` is Lemma 8. -/
def E_54 : Prop :=
  ∀ d d' : LieTypeIndex, InE d → d'.InStandardRange → d'.characteristic = d.characteristic →
    ∀ k : ℕ, k ∣ lieOut d' → k ≤ eAut d → lieOrder d = lieOrder d' * k → k = 1

/-! ## 0. The Theorem -/

/-- **Theorem of TEXT E** (line 1385) for `G2(q)`, `3D4(q)`, `2G2(q)`. "If G ∈ cl(S), then G is
simple." -/
def Theorem_E : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Thompson → Ext_GruenbergKegel →
    Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers → Ext_TorusTables →
      ∀ d : ValidLieTypeIndex, InE d.val → Good d.Group

/-- The result for the Main Theorem: the family `E`. -/
def E_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_Thompson → Ext_GruenbergKegel →
    Ext_Quasisimple → Ext_LangSteinberg → Ext_UnipotentCount → Ext_TorusCount →
    Ext_TorusParametrization → Ext_TorusOrder → Ext_ConnectedCentralizers → Ext_TorusTables →
      Fam .E

end Kourovka.Blueprint
