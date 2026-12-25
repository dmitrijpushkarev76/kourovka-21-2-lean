import KourovkaLean.Blueprint.TextB

/-!
# Blueprint: Vol. I, TEXT C (`PSL(n,q)`, `PSU(n,q)`, `n ≥ 5`, `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 947-1115. Statements only.

Sections 1 to 4 and 7.2 are in `Blueprint/TextB.lean` (`PSL_…`), because they hold for `n ≥ 4`. The
numerical inequalities of section 5 are proved in `Item3/` (`Kourovka.Item3.textC_5`); the
statements of section 5 below are what these inequalities give for the orders `lieOrder`, `lieOut`.

Common differences: those of `Blueprint/TextB.lean`. The source's `n` is `ordOne d`, and its `aE`
(line 1050) is `topOne d'`: `E` is the first entry of `topIndex d'` and `N` is `topM d'`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-- `S = PSL(n+1,q)` or `PSU(n+1,q)`, `n + 1 ≥ 5`, `q` odd (line 953). -/
def InC (d : LieTypeIndex) : Prop :=
  ∃ (n : ℕ) (q : PrimePower), 4 ≤ n ∧ q.p ≠ 2 ∧ (d = .A n q ∨ d = .twistedA n q)

/-- **Order bound (0.1)** (line 966). "|S| < q^{2M+n-1} = (q^M)^{2+2/n} <= |P|^{2.4}." Only the
bound `|S| < |P|^{2.4}` is stated, `|P| = q^M`. -/
def C_01 : Prop :=
  ∀ d : LieTypeIndex, InC d →
    (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (2.4 : ℝ)

/-- **(4.0)** (line 1003). "Let T_1 be nonabelian simple, u >= 5 a prime not dividing |T_1|, x ∈
Aut(T_1) of order u. Then T_1 is of Lie type, and C_{T_1}(x) has even order and order divisible by
the characteristic of T_1."

`Ext_CA` gives everything except the divisibility by the characteristic. That follows from the
description of the field automorphism in `Ext_CA`, because the group over the prime field has a
nontrivial unipotent element fixed by the Steinberg endomorphism; `Ext_Quasisimple` is used to pass
to `d.Group`. -/
def C_40 : Prop :=
  Ext_CA → Ext_Simple → Ext_Quasisimple → ∀ (T : Type) [Group T], NonabSimple T →
    ∀ (u : ℕ) (x : MulAut T), u.Prime → 5 ≤ u → ¬ u ∣ Nat.card T → orderOf x = u →
      ∃ d : ValidLieTypeIndex, Nonempty (T ≃* d.Group) ∧
        Even (Nat.card {t : T // x t = t}) ∧ d.val.characteristic ∣ Nat.card {t : T // x t = t}

/-! ## 5. `T` is of Lie type in characteristic `p` -/

/-- **5.1** (line 1015), for the numbers: `|T| ≥ |P|^{2.4}` for `T = A_m`. `|P| = p^e` with `e = fM
≥ 10` (line 1013); `|Out(T)|` is a power of 2, so `p^e` divides `m!`. From `Item3.Alternating` and
`Item3.FactorialPart`. -/
def C_51 : Prop :=
  ∀ p e m : ℕ, p.Prime → p ≠ 2 → 10 ≤ e → 5 ≤ m → p ^ e ∣ m.factorial →
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (m.factorial / 2 : ℕ)

/-- **5.2** (line 1017), for the numbers: `|T| ≥ |P|^{2.4}` for sporadic `T`.

Difference: for every `e ≥ 10`, not only for `e = fM`; the exponents 13 and 16, which the source
excludes by `fM ∈ {10, 15, 20, 21, ...}`, satisfy the bound too. -/
def C_52 : Prop :=
  ∀ (p e : ℕ) (s : SporadicName), p.Prime → p ≠ 2 → 10 ≤ e → p ^ e ∣ sporadicOrder s →
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (sporadicOrder s : ℝ)

/-- The cases **5.3 (i)**: "PSL(2,w), 2B2(w), 2G2(w)". -/
def IsCyclicCase : LieTypeIndex → Prop
  | .A n _ => n = 1
  | .suzuki _ | .reeG2 _ => True
  | _ => False

/-- The cases **5.3 (ii)**: "T = PSL(3,w) or PSU(3,w)". -/
def IsRankTwoCase : LieTypeIndex → Prop
  | .A n _ | .twistedA n _ => n = 2
  | _ => False

/-- **5.3 (i), (ii)** (lines 1021-1023). "(i) … Inndiag(T) has cyclic Sylow p-subgroups …, and P/(P
∩ Inndiag) is cyclic (field automorphisms). Both have order <= p^k by (0.2)." "(ii) … So B <=
p^{2k+1}. The field part is cyclic, of order <= p^k. So M <= fM <= 3k+1."

Differences: `X` is any almost simple group whose `p`-elements have orders dividing `p^k`; `|X|_p`
stands for `|P|`. The contradictions "3^{M-2} >= n²" and "3^{M-4} >= n³" are `Item3.TextC_53_i`,
`Item3.TextC_53_ii`. For `PSL(2,w)` the cyclic subgroups come from `Ext_Dickson`, for the Suzuki and
Ree groups from `Ext_CyclicTori`, for rank 2 from matrices. -/
def C_53_low : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_Dickson → Ext_CyclicTori →
    ∀ (X : Type) [Group X] [Finite X], TauCeti.IsAlmostSimple X →
      ∀ d : ValidLieTypeIndex, Nonempty (Subgroup.socle X ≃* d.Group) →
        ∀ p k : ℕ, p.Prime → p ≠ 2 → p ≠ d.val.characteristic →
          (∀ x : X, IsPiElt {p} x → orderOf x ∣ p ^ k) →
            (IsCyclicCase d.val → rPart p (Nat.card X) ≤ p ^ (2 * k)) ∧
            (IsRankTwoCase d.val → rPart p (Nat.card X) ≤ p ^ (3 * k + 1))

/-- **5.3 (iii), (iv)** (lines 1025-1040), for the numbers: `|T| ≥ |P|^{2.4}` for all other types in
characteristic `r ≠ p`; `|P| = p^e` divides `|Aut T|`. "We show (*) fails except in a few small
cases"; those are excluded by `|P| ≥ p^10`. The Tits group is included.

From `Item3.textC_5`: `BoundA`, `BoundB`, `BoundD`, `BoundExc`, `BoundTwisted`, `StarDerivation`,
the rows, `ProductBound`, `ProductBoundD`, `TwistedOrderBounds`, `SmallGroups`. -/
def C_53 : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → ¬ IsCyclicCase d → ¬ IsRankTwoCase d →
    ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ d.characteristic → 10 ≤ e →
      p ^ e ∣ lieOrder d * lieOut d → ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ)

/-- **Section 5** (lines 1011-1042). "So T is of Lie type in characteristic p." The second clause
says the same for every name of `T` on the list. -/
def C_5 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → ∀ d : ValidLieTypeIndex, InC d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
          ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
            d'.val.characteristic = d.val.characteristic

/-! ## 6. Identification of `T` -/

/-- **(6.1)** (line 1048). "Every prime in π_s ∪ π_t divides |T|." -/
def C_61 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InC d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group →
        ∀ u : ℕ, IsU1 d.val u ∨ IsU2 d.val u → u ∣ Nat.card (Soc G)

/-- The numerical hypotheses of section 6: `T` has the type `d'` of characteristic `p`, `|Ḡ| = |T|
k` divides `|S|`, `k` divides `|Out T|`, `|Ḡ|_p = q^M`, and (6.1). -/
def C6Hyp (d d' : LieTypeIndex) (k : ℕ) : Prop :=
  InC d ∧ d'.InStandardRange ∧ d'.characteristic = d.characteristic ∧ k ∣ lieOut d' ∧
    lieOrder d' * k ∣ lieOrder d ∧ d.fieldOrder ^ topM d ∣ lieOrder d' * k ∧
    ∀ u : ℕ, IsU1 d u ∨ IsU2 d u → u ∣ lieOrder d'

/-- **(6.2)** with the first results of 6A and 6B (lines 1050, 1058, 1071). "|Ḡ:T| is prime to p,
and 2aN = f·n(n-1)", "aE = nf" for `PSL(n,q)`, "aE = 2j_0f" for `PSU(n,q)`, `j_0` the odd member of
`{n-1,n}`. In both cases the right side is `topOne d`. -/
def C_62 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), C6Hyp d d' k →
    topOne d' = topOne d ∧ d'.fieldExponent * topM d' = d.fieldExponent * topM d ∧
      ¬ d.characteristic ∣ k

/-- **Section 6** (lines 1044-1092), for the numbers. 6A: "T ≅ S", or "T = PΩ_{2n}^-(v), q = v²";
6B: "So T ≅ S when eps = -1." -/
def C_6 : Prop :=
  ∀ (d d' : LieTypeIndex) (k : ℕ), C6Hyp d d' k →
    d' = d ∨ ∃ (n : ℕ) (q v : PrimePower), d = .A n q ∧ d' = .twistedD (n + 1) v ∧
      q.card = v.card ^ 2

/-- **Theorem of TEXT C** (line 953). "Let q = p^f be odd, n >= 5, S = PSL(n,q) (eps = 1) or
PSU(n,q) (eps = -1). If |G| = |S| and ω(G) ⊆ ω(S), then G ≅ S. In particular every G ∈ cl(S) is
isomorphic to S, hence simple." The case 7.2 is `PSL_72`. -/
def Theorem_C : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InC d.val →
      ∀ (G : Type) [Group G], InOmega G d.Group → Nonempty (G ≃* d.Group)

/-- The result for the Main Theorem: the family `C`. -/
def C_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_Dickson →
    Ext_CyclicTori → Ext_Quasisimple → Fam .C

end Kourovka.Blueprint
