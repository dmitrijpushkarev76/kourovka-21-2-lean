import KourovkaLean.Blueprint.PartIIIA

/-!
# Blueprint: Vol. II, Part III, sections III.3 to III.9 (Theorems A, A′, B)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 587-757. Statements only. The lemmas
L1-L9 and the primes `u1, u2, y1, y2` are in `Blueprint/PartIIIA.lean`; the common differences
listed there apply here too.

The arithmetic part of sections 4, 5, 6, 8a is stated for the numbers `lieOrder d`, `lieOut d`; the
groups enter through `III_section4` and `III_index`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ## III.3. Reduction to almost simple groups -/

/-- **Proposition 1** (line 589). "For S as in Theorem A: K=1, T=soc(G) is simple, T <= G <= Aut(T),
and u1 u2 | |T|."

Difference: the last clause is stated for every prime that can serve as `u1` or `u2`. -/
def III_Prop1 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo →
    Ext_CA → ∀ d : ValidLieTypeIndex, InA d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      solvableRadical G = ⊥ ∧ TauCeti.IsAlmostSimple G ∧
        ∀ u, IsU1 d.val u ∨ IsU2 d.val u → u ∣ Nat.card (Subgroup.socle G)

/-- **Lemma N (numerical)** (line 592), with line 722 for the groups of Theorem B. "Let S be as in
Theorem A, r an odd prime, c_3 = 1.58, c_r = 1.45 for r >= 5. Then |S|_r^{c_r} < |S|_2, except for
r=3 and S = PSU_5(2), PSU_6(2). For S = PSU_6(2), |S|_3 = 3^6, |S|_3^{1.45} < 2^15 = |S|_2 and
|GL_k(3)|_2 <= |GL_6(3)|_2 = 2^13 < |S|_2 for k <= 6." Line 722: "Lemma N holds for these S". -/
def III_LemmaN : Prop :=
  (∀ d : LieTypeIndex, InA d ∨ InB d → ∀ r : ℕ, r.Prime → r ≠ 2 →
    (r = 3 → ∀ q, d = .twistedA 4 q ∨ d = .twistedA 5 q → q.card ≠ 2) →
      (rPart r (lieOrder d) : ℝ) ^ (if r = 3 then 1.58 else 1.45 : ℝ) < rPart 2 (lieOrder d)) ∧
  (∀ q : PrimePower, q.card = 2 → rPart 3 (lieOrder (.twistedA 5 q)) = 3 ^ 6 ∧
    rPart 2 (lieOrder (.twistedA 5 q)) = 2 ^ 15) ∧
  ((3 ^ 6 : ℕ) : ℝ) ^ (1.45 : ℝ) < 2 ^ 15 ∧
  rPart 2 (Nat.card (GL (Fin 6) (ZMod 3))) = 2 ^ 13 ∧
  ∀ k ≤ 6, rPart 2 (Nat.card (GL (Fin k) (ZMod 3))) ≤ 2 ^ 13

/-- "By L6, |GL_k(r)|_2 <= (r^k)^{c_r} <= |S|_r^{c_r} < |S|_2, which is the numerical hypothesis of
L8 except for S=PSU_5(2), r=3" (line 605), and for `PSU_5(2)`: "|GL_4(3)|_2=2^9 and |GL_5(3)|_2 =
2^10" (line 606). -/
def III_GL_bound : Prop :=
  (∀ d : LieTypeIndex, InA d ∨ InB d → ∀ r k : ℕ, r.Prime → r ≠ 2 →
    (r = 3 → ∀ q, d = .twistedA 4 q → q.card ≠ 2) → 1 ≤ k → r ^ k ≤ rPart r (lieOrder d) →
      rPart 2 (Nat.card (GL (Fin k) (ZMod r))) < rPart 2 (lieOrder d)) ∧
  rPart 2 (Nat.card (GL (Fin 4) (ZMod 3))) = 2 ^ 9 ∧
  rPart 2 (Nat.card (GL (Fin 5) (ZMod 3))) = 2 ^ 10 ∧
  ∀ q : PrimePower, q.card = 2 → lieOrder (.twistedA 4 q) = 2 ^ 10 * 3 ^ 5 * 5 * 11

/-! ## III.4. T is not alternating, sporadic, or of odd characteristic -/

/-- For an almost simple `X` with socle `T` on the list, `|X| = |T| k` with `k` dividing `|Out T|`.
Used throughout ("|S|/|T| divides |Out T|", line 646). -/
def III_index : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X →
    ∀ d : ValidLieTypeIndex, Nonempty (Subgroup.socle X ≃* d.Group) →
      ∃ k, Nat.card X = lieOrder d.val * k ∧ k ∣ lieOut d.val

/-- **Section 4** (lines 608-617) and the first half of **8a** (lines 721-726): 4a, T is not
alternating; 4b, T is not sporadic or the Tits group; 4c, T is not of odd characteristic. "So T is
of characteristic 2."

Differences: one statement for the groups of Theorems A and B. `X` is `G` in section 4 and `G/K` in
8a; only `|X|` divides `|S|` and `|X|_2 = |S|_2` are assumed. For `S = PSU_5(2)` line 617 uses also
"11 | |T|". Because only divisibility is assumed, `²F₄(2)′.2` for `PSL_4(4)`, `PSU_4(4)` (line 614,
excluded there by `|G| = |S|`) has to be excluded by the primes 13 and 3. By `Ext_CFSG` the conclusion is what remains of the list. The coincidences
`A_5 = PSL_2(4)`, `A_6 = Sp_4(2)'`, `A_8 = PSL_4(2)`, `PSL_2(7) = PSL_3(2)`, `PSU_3(3) = G_2(2)'`
are not of the form `d'` with `characteristic 2`, so they are excluded here as in the source. -/
def III_section4 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out →
    ∀ d : LieTypeIndex, InA d ∨ InB d →
      ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X → Nat.card X ∣ lieOrder d →
        rPart 2 (Nat.card X) = rPart 2 (lieOrder d) →
        (∀ q, d = .twistedA 4 q → q.card = 2 → 11 ∣ Nat.card (Subgroup.socle X)) →
        ∃ d' : ValidLieTypeIndex, d'.val.characteristic = 2 ∧ d'.val ≠ .tits ∧
          Nonempty (Subgroup.socle X ≃* d'.Group)

/-! ## III.5. T of characteristic 2 -/

/-- `(h1, h2)` of the table (lines 621-637): "Let h1>h2 be the two largest elements of e(T)", with
`PSL_m = A (m-1)`, `PSU_m = twistedA (m-1)`. For the Suzuki and Ree groups "read h1,h2 as 4,1 and
12,6"; the Tits group gets the values of `²F₄(2)`. Vol. I, TEXTS A to C, use it in odd characteristic too. -/
def topIndex : LieTypeIndex → ℕ × ℕ
  | .A n _ => (n + 1, n)
  | .twistedA n _ => if n = 2 then (6, 2) else if n = 3 then (6, 4) else
      if Even n then (2 * n + 2, 2 * n - 2) else (2 * n, 2 * n - 4)
  | .B n _ | .C n _ | .twistedD n _ => (2 * n, 2 * n - 2)
  | .D n _ => (2 * n - 2, 2 * n - 4)
  | .G2 _ | .reeG2 _ => (6, 3)
  | .trialityD4 _ => (12, 6)
  | .F4 _ => (12, 8)
  | .E6 _ => (12, 9)
  | .twistedE6 _ => (18, 12)
  | .E7 _ => (18, 14)
  | .E8 _ => (30, 24)
  | .suzuki _ => (4, 1)
  | .reeF4 _ | .tits => (12, 6)

/-- "A1=ah1" (line 637). For `S` this is `X` (line 640). -/
def topOne (d : LieTypeIndex) : ℕ := d.fieldExponent * (topIndex d).1

/-- "A2=ah2" (line 637). For `S` this is `Y` (line 640). -/
def topTwo (d : LieTypeIndex) : ℕ := d.fieldExponent * (topIndex d).2

/-- `M` of the table (lines 621-635): "|T|_2=2^{aM}". In characteristic `p` it is the exponent of |T|_p. -/
def topM : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ => n * (n + 1) / 2
  | .B n _ | .C n _ => n ^ 2
  | .D n _ | .twistedD n _ => n * (n - 1)
  | .G2 _ => 6
  | .reeG2 _ => 3
  | .trialityD4 _ | .reeF4 _ | .tits => 12
  | .F4 _ => 24
  | .E6 _ | .twistedE6 _ => 36
  | .E7 _ => 63
  | .E8 _ => 120
  | .suzuki _ => 2

/-- The facts about the table (lines 621-644), for every `T` of characteristic 2 on the list except
the Tits group: "|T|_2=2^{aM}"; "every ord_r(2), r | |S| an odd prime, is a divisor of X or <= Y"
(line 640, there for `S`); "If A1 != 6, a primitive prime divisor of 2^{A1}-1 divides |T|", and the
same for `A2` (line 643 with the Remark, line 644).

Difference: the second fact is stated for `T`. It is not true that the order is `A1` or at most
`A2`: for `²B₂(8)` and `r = 5` it is `4`, with `A1 = 12`, `A2 = 3`. -/
def III_table : Prop :=
  Ext_Zsigmondy → ∀ d : LieTypeIndex, d.Valid → d.characteristic = 2 → d ≠ .tits →
    rPart 2 (lieOrder d) = 2 ^ (d.fieldExponent * topM d) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ lieOrder d →
      orderOf (2 : ZMod r) ∣ topOne d ∨ orderOf (2 : ZMod r) ≤ topTwo d) ∧
    (topOne d ≠ 6 → ∃ r : ℕ, r.Prime ∧ r ∣ lieOrder d ∧ orderOf (2 : ZMod r) = topOne d) ∧
    (topTwo d ≠ 6 → ∃ r : ℕ, r.Prime ∧ r ∣ lieOrder d ∧ orderOf (2 : ZMod r) = topTwo d)

/-- The five groups of 5.3: "PSL_5(2), PSL_4(4), PSU_5(2), PSU_6(2), Omega^+_10(2)" (line 642). -/
def IsFive : LieTypeIndex → Prop
  | .A n q => n = 4 ∧ q.card = 2 ∨ n = 3 ∧ q.card = 4
  | .twistedA n q => (n = 4 ∨ n = 5) ∧ q.card = 2
  | .D n q => n = 5 ∧ q.card = 2
  | _ => False

/-- **L10** (lines 716-717), with the part of **5.1** that it repeats (line 643). "Suppose T is of
characteristic 2, S != Sp_8(2). Let w be a prime with ord_w(2)=Y (so w=y1 for Sp). Then A1=X; w does
not divide |Out T|; and if w | |T| then A2=Y." "|T| divides |S| and u1 | |T|; this is all that was
used in the proof of 5.1".

Differences: also for the groups of Theorem A, except `PSL_5(2)`. For the other four groups of 5.3
and for `Sp_8(2)` one has `Y = 6`, so there is no `w` and only `A1 = X` remains; the proof of 5.1
gives this. `u1 | |T|` enters as a prime `w₁` dividing `|T|` with `ord(2) = X`. -/
def III_L10 : Prop :=
  Ext_Zsigmondy → ∀ d d' : LieTypeIndex, InA d ∨ InB d → (∀ q, d = .A 4 q → q.card ≠ 2) →
    d'.Valid → d'.characteristic = 2 → d' ≠ .tits → lieOrder d' ∣ lieOrder d →
    ∀ w₁ : ℕ, w₁.Prime → orderOf (2 : ZMod w₁) = topOne d → w₁ ∣ lieOrder d' →
      topOne d' = topOne d ∧
      ∀ w : ℕ, w.Prime → orderOf (2 : ZMod w) = topTwo d →
        ¬ w ∣ lieOut d' ∧ (w ∣ lieOrder d' → topTwo d' = topTwo d)

/-- **5.1 Claim** (line 642). "If S is not one of PSL_5(2), PSL_4(4), PSU_5(2), PSU_6(2),
Omega^+_10(2), then A1=X, A2=Y."

Differences: the hypotheses on `T` are those of the section: `|S| = |T| k`, `k` divides `|Out T|`,
and `u1 u2 | |T|`. Stated also for the groups of Theorem B other than `Sp_8(2)`, with `u1 | |T|`
only (8a, line 728: "Otherwise w | |S|=|T||G:T|, so w | |T| and A2=Y by L10"). For Theorem A `u2` is
`w1` in the cases `PSU_n`, `n` even. -/
def III_51 : Prop :=
  Ext_Zsigmondy → ∀ d d' : LieTypeIndex, InA d ∨ InB d → ¬ IsFive d →
    (∀ q, d = .B 4 q → q.card ≠ 2) → d'.Valid → d'.characteristic = 2 → d' ≠ .tits →
    ∀ k : ℕ, lieOrder d = lieOrder d' * k → k ∣ lieOut d' →
      (∀ u, IsU1 d u → u ∣ lieOrder d') → (InA d → ∀ u, IsU2 d u → u ∣ lieOrder d') →
        topOne d' = topOne d ∧ topTwo d' = topTwo d

/-- **5.2 Conclusion in the generic case** (lines 646-658) and its analogue in 8a (lines 728-730).
"Now h2/h1=Y/X, ah1=X, and |T|_2 | |S|_2 | |T|_2 |Out T|_2, |S|/|T| divides |Out T|. … We run
through the table. … So T=S." -/
def III_52 : Prop :=
  ∀ d d' : LieTypeIndex, InA d ∨ InB d → d'.Valid → d'.characteristic = 2 → d' ≠ .tits →
    topOne d' = topOne d → topTwo d' = topTwo d →
    ∀ k : ℕ, lieOrder d = lieOrder d' * k → k ∣ lieOut d' → d' = d

/-- **5.3 The five remaining groups** (lines 660-666), and `Sp_8(2)` (line 728): "So T=S." -/
def III_53 : Prop :=
  ∀ d d' : LieTypeIndex, (IsFive d ∨ ∃ q, d = .B 4 q ∧ q.card = 2) → d'.Valid →
    d'.characteristic = 2 → d' ≠ .tits →
    ∀ k : ℕ, lieOrder d = lieOrder d' * k → k ∣ lieOut d' →
      (∀ u, IsU1 d u → u ∣ lieOrder d') → (InA d → ∀ u, IsU2 d u → u ∣ lieOrder d') → d' = d

/-- **Theorem A** (lines 561-567). "Let S be one of … Then every G in cl(S) is isomorphic to S; in
particular it is simple." -/
def III_TheoremA : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex, InA d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → Nonempty (G ≃* d.Group)

/-! ## III.6. The small groups excluded from Theorem A -/

/-- "G is nonsolvable" and "K is a 2-group" (lines 677-679), for the five groups of Lie type: "u
does not divide |K| (L3) and T=soc(Gbar) is simple with u | |T| (L4). … So K is a 2-group and
|Gbar|_{2'} = |S|_{2'}." The remaining sentence, "every 2-chief factor V in K has C_G(V) <= K", is
`III_centralizer`. -/
def III_6_radical : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_FrobeniusComplementTwo → Ext_CA →
    ∀ d : ValidLieTypeIndex, InA' d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ Group.IsSolvable G ∧ (∃ k, Nat.card (solvableRadical G) = 2 ^ k) ∧
        TauCeti.IsAlmostSimple (Rbar G) ∧ smallU d.val ∣ Nat.card (Soc G)

/-- "Identification of T" (lines 681-688). "T has order dividing |S|, |S|_{2'} | |T||Out T|. … So
T=S and G=T."

Difference: the case `S = Sp_6(2)`, `T = A_9` (line 686) passes these two conditions and is excluded
afterwards by a property of `K`, so it is a second alternative here. "u | |T|" is assumed. -/
def III_6_identify : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out →
    ∀ d : ValidLieTypeIndex, InA' d.val → ∀ (T : Type) [Group T], NonabSimple T →
      Nat.card T ∣ lieOrder d.val → smallU d.val ∣ Nat.card T →
      (∀ r : ℕ, r.Prime → r ≠ 2 → rPart r (lieOrder d.val) ∣ Nat.card T * (Inn T).index) →
        Nonempty (T ≃* d.Group) ∨
          (∃ q, d.val = .B 3 q) ∧ Nonempty (T ≃* alternatingGroup (Fin 9))

/-- **Theorem A′** (line 672), the groups that the list carries as groups of Lie type. "If S is
PSL_6(2), PSL_7(2), Omega^-_8(2), Omega^+_8(2) or Sp_6(2), every G in cl(S) is isomorphic to S." -/
def III_TheoremA' : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex, InA' d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → Nonempty (G ≃* d.Group)

/-- **Theorem A′**, last sentence (line 672, proof line 690). "If S = PSL_4(2) = A_8, every G in
cl(S) is simple." The list carries this group as `A_8`, so `Fam_Alt` contains this statement and
`Fam .III` does not need it. In the form below it is not proved here, and no proof uses it. -/
def III_TheoremA'_PSL42 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_FeitThompson →
    Good (Matrix.ProjectiveSpecialLinearGroup (Fin 4) (ZMod 2))

/-- The result of the first half for the Main Theorem (line 692): the family `III`. -/
def III_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → Fam .III

/-! ## III.7. Preliminaries, and III.9 (ii)

L9 is `III_L9`, L10 is `III_L10`, the primes and (*) are in `III_adjacency`, `III_primes_exist` and
`III_adjacency_small`. -/

/-- Section 7 (line 714) and **III.9 (ii)** (line 755). "G is nonsolvable … So by L3, L4: u1 does
not divide |K|, T is simple, u1 | |T|; the same for u2 (Omega^+) and for y2 (Sp, n odd)." "(ii)
Every prime u with ord_u(q) = 2n (Sp), resp. 2n-2 (Omega^+), divides |T| and not |K| …. For Omega^+
the same holds for every u with ord_u(q) = n-1 >= 3, and for Sp with n odd for every u with ord_u(q)
= n." -/
def III_9_primes : Prop :=
  Ext_Orders → Ext_Simple → Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo →
    Ext_CA → ∀ d : ValidLieTypeIndex, InB d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ¬ Group.IsSolvable G ∧ TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u, IsU1 d.val u ∨ (IsU2 d.val u ∧ ¬ EvenSp d.val) →
          u ∣ Nat.card (Soc G) ∧ ¬ u ∣ Nat.card (solvableRadical G)

/-- **III.9 (i)** (line 753). "If |K| is even, every 2-chief factor V of G in K has X0 | dim V <=
log2|S|_2, where X0 = ord_{u1}(2) = 2nf, resp. (2n-2)f, and C_G(V) <= K, so T is a section of
GL(V)."

Differences: `V = A/B`, `|V| = 2^m`; the action of `G` on a basis of `V` is `ρ`. `X0` is
`ordOne d * f`. -/
def III_9_factor : Prop :=
  Ext_Orders → Ext_Simple → Ext_Zsigmondy → Ext_FeitThompson → Ext_FrobeniusComplementTwo →
    Ext_CA → ∀ d : ValidLieTypeIndex, InB d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ A B : Subgroup G, Item4.IsChiefFactor A B → A ≤ solvableRadical G →
        ∀ m : ℕ, B.relIndex A = 2 ^ m →
          ordOne d.val * d.val.fieldExponent ∣ m ∧ m ≤ (lieOrder d.val).factorization 2 ∧
          (∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G) ∧
          ∃ ρ : G →* GL (Fin m) (ZMod 2),
            ∀ g, ρ g = 1 ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B

/-! ## III.8. Proof of Theorem B -/

/-- "|T| > |T|_2^2 for every such T" (line 735), for `T` of characteristic 2.

Difference: a statement about the numbers. The source uses Steinberg's count of unipotent elements
(St); from the order formulas it is elementary, so `Ext_UnipotentCount` is not used. The Tits group
is included. The derived groups `Sp_4(2)'`, `G_2(2)'` are not (`360 > 2^6`, `6048 > 2^10`). -/
def III_order_gt_sq : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic = 2 →
    rPart 2 (lieOrder d) ^ 2 < lieOrder d

/-- **8a** (lines 721-731). "|K| odd. … K=1. … So G=T=S." -/
def III_8a : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex, InB d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ¬ 2 ∣ Nat.card (solvableRadical G) →
        solvableRadical G = ⊥ ∧ Nonempty (G ≃* d.Group)

/-- **8b** (lines 733-745). "|K| even, T of characteristic 2: contradiction."

Differences: `T` is a group on the list, the Tits group included (the source treats it too, lines
739, 745). The coincidences `A_5`, `A_6`, `A_8`, `PSL_2(7)`, `PSU_3(3)` are left to `III_no_small`.
-/
def III_8b : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex, InB d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → 2 ∣ Nat.card (solvableRadical G) →
        ∀ d' : ValidLieTypeIndex, d'.val.characteristic = 2 → ¬ Nonempty (Soc G ≃* d'.Group)

/-- `T` is isomorphic to a group of Lie type in characteristic 2, the derived groups `Sp_4(2)'`,
`G_2(2)'` included, `²F₄(2)'` not. The list carries `PSL_2(4)`, `Sp_4(2)'`, `PSL_4(2)`, `PSL_3(2)`,
`G_2(2)'` as `A_5`, `A_6`, `A_8`, `PSL_2(7)`, `PSU_3(3)`. -/
def IsCharTwo (T : Type) [Group T] : Prop :=
  (∃ d : ValidLieTypeIndex, d.val.characteristic = 2 ∧ d.val ≠ .tits ∧ Nonempty (T ≃* d.Group)) ∨
    (∃ n, (n = 5 ∨ n = 6 ∨ n = 8) ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    ∃ (d : ValidLieTypeIndex) (q : PrimePower),
      (d.val = .A 1 q ∧ q.card = 7 ∨ d.val = .twistedA 2 q ∧ q.card = 3) ∧
        Nonempty (T ≃* d.Group)

/-- "(These two groups do not occur here, because no prime u with ord_u(2) = X0 >= 8 divides their
orders.)" (line 735), for all five coincidences of `IsCharTwo`. -/
def III_no_small : Prop :=
  Ext_Orders → ∀ (T : Type) [Group T] (u : ℕ), u.Prime → 8 ≤ orderOf (2 : ZMod u) →
    u ∣ Nat.card T →
      (∀ n, n = 5 ∨ n = 6 ∨ n = 8 → ¬ Nonempty (T ≃* alternatingGroup (Fin n))) ∧
      ∀ (d : ValidLieTypeIndex) (q : PrimePower),
        (d.val = .A 1 q ∧ q.card = 7 ∨ d.val = .twistedA 2 q ∧ q.card = 3) →
          ¬ Nonempty (T ≃* d.Group)

/-- The kinds of `T` in case (2) of Theorem B: "T is alternating, sporadic, ^2F_4(2)', or of Lie
type in odd characteristic and not isomorphic to a group of Lie type in characteristic 2" (line
698). The last condition is imposed on the alternating groups too ("In particular, … if T is of
characteristic 2, then G = S", line 699). -/
def GapSocle (T : Type) [Group T] : Prop :=
  ((∃ n, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    (∃ s : SporadicName, IsSporadicLike s T) ∨
    (∃ d : ValidLieTypeIndex, d.val = .tits ∧ Nonempty (T ≃* d.Group)) ∨
    ∃ d : ValidLieTypeIndex, d.val.characteristic ≠ 2 ∧ Nonempty (T ≃* d.Group)) ∧
  ¬ IsCharTwo T

/-- **Theorem B** (lines 696-699). "Let S = Sp_{2n}(q), n>=3, or S = Omega^+_{2n}(q), n>=4 even, G
in cl(S). Then T=soc(G/K) is nonabelian simple, T <= G/K <= Aut T, and one of the following holds:
(1) G is isomorphic to S; (2) |K| is even and T is alternating, sporadic, ^2F_4(2)', or of Lie type
in odd characteristic and not isomorphic to a group of Lie type in characteristic 2. In particular,
if |K| is odd, or if T is of characteristic 2, then G = S."

`Sp_6(2)` and `Omega^+_8(2)` are included, as in the source; for them Theorem A′ gives (1). -/
def III_TheoremB_full : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex,
      (InB d.val ∨ ∃ q, (d.val = .B 3 q ∨ d.val = .D 4 q) ∧ q.card = 2) →
        ∀ (G : Type) [Group G], Item4.InCl G d.Group →
          TauCeti.IsAlmostSimple (Rbar G) ∧
            (Nonempty (G ≃* d.Group) ∨ (2 ∣ Nat.card (solvableRadical G) ∧ GapSocle (Soc G)))

/-! ## A summary for Parts VI and VII -/

/-- A summary for the groups of the part `.Gap`: a `G ∈ cl(S)` that is not simple
has `|K|` even and `T = soc(G/K)` as in case (2) of Theorem B, together with III.9 (ii) and III.9
(i) for one 2-chief factor, given by the action `ρ` of `G`. No other proof uses this summary: what
Parts VI and VII need from Part III is stated in `Blueprint/Gap.lean`. -/
def III_for_Gap : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_CA → Ext_Zsigmondy → Ext_FeitThompson →
    Ext_FrobeniusComplementTwo → ∀ d : ValidLieTypeIndex, part d.val = .Gap →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group → ¬ IsSimpleGroup G →
        2 ∣ Nat.card (solvableRadical G) ∧ TauCeti.IsAlmostSimple (Rbar G) ∧ GapSocle (Soc G) ∧
        (∀ u, IsU1 d.val u ∨ (IsU2 d.val u ∧ ¬ EvenSp d.val) →
          u ∣ Nat.card (Soc G) ∧ ¬ u ∣ Nat.card (solvableRadical G)) ∧
        ∃ m, 1 ≤ m ∧ ordOne d.val * d.val.fieldExponent ∣ m ∧
          2 ^ m ∣ Nat.card (solvableRadical G) ∧
          ∃ ρ : G →* GL (Fin m) (ZMod 2), ρ.ker ≤ solvableRadical G

end Kourovka.Blueprint
