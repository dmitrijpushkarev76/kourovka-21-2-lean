import KourovkaLean.Blueprint.LinksOdd

/-!
# Blueprint: Vol. I, TEXT D (`PSp(6,q)`, `Ω₇(q)`, `PΩ₈⁺(q)`, `q` odd)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 1118-1378. Statements only.

Common differences:
* The common differences of `Blueprint/PartIIIA.lean` and `Blueprint/LinksOdd.lean`.
* `S` is `d.Group` for `d = C 3 q`, `B 3 q` or `D 4 q`; `q = d.fieldOrder`, `p = d.characteristic`,
  `f = d.fieldExponent`, and `M` is `topM d` (9 or 12). `A = G/K` is `Rbar G`, `T` is `Soc G`.
* The numerical statements are about `lieOrder d`, `lieOut d`. By 4.4 the numbers satisfy `|T| · |A
  : T| · |K| = |S|` with `|A : T| ∣ |Out T|` (`III_index`) and `|K| = 1` or `q⁶ 2^i` (`DHyp`).
* Lemmas 1 and 2 (lines 1177, 1185) are `volI_textI_lemma1` and `volI_textI_lemma2`, proved, with
  `III_L9` for `cl(S)`. Lemma 3 (i) (line 1189) is `T1_6`, (ii) is contained in `GL_rPart_14`. 1.1
  is `III_L1`. 1.2 is `Cl_centralizer` and `Cl_two`; 3.1 is `Semiregular`.
* Zsigmondy's theorem is proved in `Lib/Zsigmondy.lean` for the case used here.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ## 0. Notation and bounds -/

/-- `S = PSp(6,q)`, `Ω₇(q)` or `PΩ₈⁺(q)`, `q` odd (line 1122). -/
def InD (d : LieTypeIndex) : Prop :=
  ∃ q : PrimePower, q.p ≠ 2 ∧ (d = .C 3 q ∨ d = .B 3 q ∨ d = .D 4 q)

/-- "c_s = (q²−q+1)/(3,q+1)" (line 1141). -/
def dS (q : ℕ) : ℕ := (q ^ 2 - q + 1) / Nat.gcd 3 (q + 1)

/-- "c_t = (q²+q+1)/(3,q−1)" (line 1141). -/
def dT (q : ℕ) : ℕ := (q ^ 2 + q + 1) / Nat.gcd 3 (q - 1)

/-- "c_w = (q²+1)/2" (line 1141). -/
def dW (q : ℕ) : ℕ := (q ^ 2 + 1) / 2

/-- "π_u = π_s if q ≡ 1 mod 4 and π_u = π_t if q ≡ 3 mod 4" (line 1171): the number `c_u`. -/
def dU (q : ℕ) : ℕ := if q % 4 = 1 then dS q else dT q

/-- **Section 0, the orders** (lines 1137-1143). "|S| = q^9(q²−1)(q⁴−1)(q⁶−1)/2 (M = 9), |S| =
q^12(q²−1)(q⁴−1)²(q⁶−1)/4 (M = 12)." "These numbers are > 1, odd, prime to 3, pairwise coprime, and
coprime to p(q²−1): a prime dividing them has ord(q) = 6, 3, 4 respectively." "So |S|_{π_s} = c_s,
|S|_{π_t} = c_t, |S|_{π_w} = c_w (M = 9) or c_w² (M = 12). Every other prime divisor of |S| is p or
divides q²−1. Primes in π_s ∪ π_t are … ≥ 7. … there are primes in π_s, π_t, π_w with ord(p) = 6f,
3f, 4f."

Differences: the equalities of `π`-parts are stated for each prime; the converse for `ord(q)` is
added. -/
def D_0 : Prop :=
  ∀ d : LieTypeIndex, InD d →
    (∀ q, d = .B 3 q ∨ d = .C 3 q → topM d = 9 ∧ lieOrder d * 2 =
      q.card ^ 9 * (q.card ^ 2 - 1) * (q.card ^ 4 - 1) * (q.card ^ 6 - 1)) ∧
    (∀ q, d = .D 4 q → topM d = 12 ∧ lieOrder d * 4 =
      q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 4 - 1) ^ 2 * (q.card ^ 6 - 1)) ∧
    (∀ c ∈ ({dS d.fieldOrder, dT d.fieldOrder, dW d.fieldOrder} : Set ℕ),
      1 < c ∧ Odd c ∧ ¬ 3 ∣ c ∧ c.Coprime (d.characteristic * (d.fieldOrder ^ 2 - 1))) ∧
    (dS d.fieldOrder).Coprime (dT d.fieldOrder) ∧ (dS d.fieldOrder).Coprime (dW d.fieldOrder) ∧
    (dT d.fieldOrder).Coprime (dW d.fieldOrder) ∧
    (∀ r : ℕ, r.Prime →
      (r ∣ dS d.fieldOrder ↔ orderOf (d.fieldOrder : ZMod r) = 6) ∧
      (r ∣ dT d.fieldOrder ↔ orderOf (d.fieldOrder : ZMod r) = 3) ∧
      (r ∣ dW d.fieldOrder ↔ orderOf (d.fieldOrder : ZMod r) = 4) ∧
      (r ∣ dS d.fieldOrder → 7 ≤ r ∧ rPart r (lieOrder d) = rPart r (dS d.fieldOrder)) ∧
      (r ∣ dT d.fieldOrder → 7 ≤ r ∧ rPart r (lieOrder d) = rPart r (dT d.fieldOrder)) ∧
      (r ∣ dW d.fieldOrder → rPart r (lieOrder d) =
        rPart r (dW d.fieldOrder) ^ (if topM d = 9 then 1 else 2)) ∧
      (r ∣ lieOrder d → r = d.characteristic ∨ r ∣ d.fieldOrder ^ 2 - 1 ∨
        r ∣ dS d.fieldOrder * dT d.fieldOrder * dW d.fieldOrder)) ∧
    ∀ j ∈ ({6, 3, 4} : Set ℕ), ∃ v : ℕ, v.Prime ∧
      orderOf (d.characteristic : ZMod v) = j * d.fieldExponent ∧
      orderOf (d.fieldOrder : ZMod v) = j ∧ v ∣ lieOrder d

/-- **(B1), (B2), (B3)** (lines 1148-1150). "(B1) |S| ≥ 0.438 q^21 (M = 9), |S| ≥ 0.2164 q^28 (M =
12)." "(B2) Put y = (q²−1)_2 ≤ 2(q+1). Then |S|_2 = y³ … ≤ 18.97q³ (M = 9), |S|_2 = y⁴ … ≤ 50.58q⁴
(M = 12). Also y = (p²−1)_2·f_2 ≤ 2(p+1)f." "(B3) Let r ≠ p be odd. Then |S|_r < 0.889q³ (M = 9),
|S|_r < 0.593q⁴ (M = 12)." -/
def D_B : Prop :=
  ∀ d : LieTypeIndex, InD d →
    (topM d = 9 → 0.438 * (d.fieldOrder : ℝ) ^ 21 ≤ lieOrder d ∧
      rPart 2 (lieOrder d) = rPart 2 (d.fieldOrder ^ 2 - 1) ^ 3 ∧
      (rPart 2 (lieOrder d) : ℝ) ≤ 18.97 * (d.fieldOrder : ℝ) ^ 3 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ d.characteristic →
        (rPart r (lieOrder d) : ℝ) < 0.889 * (d.fieldOrder : ℝ) ^ 3) ∧
    (topM d = 12 → 0.2164 * (d.fieldOrder : ℝ) ^ 28 ≤ lieOrder d ∧
      rPart 2 (lieOrder d) = rPart 2 (d.fieldOrder ^ 2 - 1) ^ 4 ∧
      (rPart 2 (lieOrder d) : ℝ) ≤ 50.58 * (d.fieldOrder : ℝ) ^ 4 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ d.characteristic →
        (rPart r (lieOrder d) : ℝ) < 0.593 * (d.fieldOrder : ℝ) ^ 4) ∧
    rPart 2 (d.fieldOrder ^ 2 - 1) = rPart 2 (d.characteristic ^ 2 - 1) * rPart 2 d.fieldExponent ∧
    rPart 2 (d.fieldOrder ^ 2 - 1) ≤ 2 * (d.characteristic + 1) * d.fieldExponent

/-! ## 1. Facts about `S` -/

/-- **1.3** (lines 1168-1171). "(a) for s ∈ π_s, t ∈ π_t, w ∈ π_w, the sets {p,s,t} and {w,s,t} are
independent; (b) for every prime r ≠ p, either (r ∉ π_s and r is nonadjacent to every prime of π_s)
or (r ∉ π_t and r is nonadjacent to every prime of π_t); (c) 2 is nonadjacent to all of π_u."

Difference: only for `S`; "hence in G and all its sections" is `III_L1`. -/
def D_13 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InD d.val →
    (∀ s t w : ℕ, s.Prime → t.Prime → w.Prime → s ∣ dS d.val.fieldOrder → t ∣ dT d.val.fieldOrder →
      w ∣ dW d.val.fieldOrder →
        Nonadjacent d.Group d.val.characteristic s ∧ Nonadjacent d.Group d.val.characteristic t ∧
        Nonadjacent d.Group s t ∧ Nonadjacent d.Group w s ∧ Nonadjacent d.Group w t) ∧
    (∀ r : ℕ, r.Prime → r ≠ d.val.characteristic →
      (¬ r ∣ dS d.val.fieldOrder ∧
        ∀ s : ℕ, s.Prime → s ∣ dS d.val.fieldOrder → Nonadjacent d.Group r s) ∨
      (¬ r ∣ dT d.val.fieldOrder ∧
        ∀ t : ℕ, t.Prime → t ∣ dT d.val.fieldOrder → Nonadjacent d.Group r t)) ∧
    ∀ u : ℕ, u.Prime → u ∣ dU d.val.fieldOrder → Nonadjacent d.Group 2 u

/-! ## 3. The solvable radical, first part -/

/-- **3.2, 3.3** (lines 1204-1208). "3.2. No prime in π_s ∪ π_t divides |K|." "3.3. No prime in π_w
divides |K|." -/
def D_32 : Prop :=
  Ext_Orders → Ext_Simple → ∀ d : ValidLieTypeIndex, InD d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ u : ℕ, u.Prime → u ∣ dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder →
        ¬ u ∣ Nat.card (solvableRadical G)

/-- **3.4, 3.5** (lines 1210-1216). "3.4. |K|_p ∈ {1, q⁶} for M = 9 and |K|_p ∈ {1, q⁶, q^12} for
M = 12." "3.5. |K|_p ≠ q^12." "So |K|_p = q^e with e ∈ {0,6}." From `D_32`. The number of `p`-elements
(`Lie_unipotent` with `III_L1` (b)) is used in 3.5 only. -/
def D_35 : Prop :=
  Ext_Orders → Ext_Simple → Ext_UnipotentCount → Ext_ConnectedCentralizers → Ext_Quasisimple →
    ∀ d : ValidLieTypeIndex, InD d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      rPart d.val.characteristic (Nat.card (solvableRadical G)) = 1 ∨
        rPart d.val.characteristic (Nat.card (solvableRadical G)) = d.val.fieldOrder ^ 6

/-! ## 4. `G/K` is almost simple -/

/-- **4.1** (line 1224). "A has a unique minimal normal subgroup T, T is nonabelian simple, T ≤ A ≤
Aut(T), and every prime of π_u (see 1.3(c)) divides |T|." From `D_32` and `L4_aux` in
`TrackB/Socle.lean`. -/
def D_41 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA → ∀ d : ValidLieTypeIndex, InD d.val →
    ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      TauCeti.IsAlmostSimple (Rbar G) ∧
        ∀ u : ℕ, u.Prime → u ∣ dU d.val.fieldOrder → u ∣ Nat.card (Soc G)

/-- **4.2** (line 1234). "Each of the sets π_s, π_t contains a prime dividing |T|. If T has
characteristic p, all primitive primes (orders 6f, 3f, 4f) divide |T|."

The proof needs the table of section 5 for the characteristic `p`, and (B2), (B3) for `r ≠ p`. -/
def D_42 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ d : ValidLieTypeIndex, InD d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      (∃ s : ℕ, s.Prime ∧ s ∣ dS d.val.fieldOrder ∧ s ∣ Nat.card (Soc G)) ∧
      (∃ t : ℕ, t.Prime ∧ t ∣ dT d.val.fieldOrder ∧ t ∣ Nat.card (Soc G)) ∧
      ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
        d'.val.characteristic = d.val.characteristic →
          ∀ (v j : ℕ), v.Prime → (j = 6 ∨ j = 3 ∨ j = 4) →
            orderOf (d.val.characteristic : ZMod v) = j * d.val.fieldExponent →
              v ∣ Nat.card (Soc G)

/-- **4.3 (faithful action)** (line 1245). "Let r ≠ p and let W be an r-chief factor of G inside K.
Then C_G(W) ≤ K. So |A| divides |GL(j,r)|, where |W| = r^j."

Difference: `W = A/B` is any nontrivial normal section of `r`-power order that is elementary
abelian, because chief factors inside `K` are. From `III_centralizer`. -/
def D_43 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ d : ValidLieTypeIndex, InD d.val → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      ∀ A B : Subgroup G, A.Normal → B.Normal → B < A → A ≤ solvableRadical G →
        ∀ r j : ℕ, r.Prime → r ≠ d.val.characteristic → B.relIndex A = r ^ j →
          (∀ a ∈ A, a ^ r ∈ B) → (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ B) →
            (∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G) ∧
            Nat.card (Rbar G) ∣ Nat.card (GL (Fin j) (ZMod r))

/-- **4.4** (line 1248). "If e = 0, then K = 1. If e = 6, then |K| = q⁶·2^i for some i ≥ 0." -/
def D_44 : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_UnipotentCount →
    Ext_ConnectedCentralizers → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InD d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group →
        solvableRadical G = ⊥ ∨
          ∃ i : ℕ, Nat.card (solvableRadical G) = d.val.fieldOrder ^ 6 * 2 ^ i

/-! ## 5-8. The simple groups `T`, for the numbers -/

/-- The numbers of sections 5 and 6: `|T| · |A : T| · |K| = |S|`, `|A : T|` divides `|Out T|`, and
`|K| = 1` or `|K| = q⁶ 2^i` (4.4), for `T` of the type `d'`. -/
def DHyp (d d' : LieTypeIndex) (k e i : ℕ) : Prop :=
  InD d ∧ d'.InStandardRange ∧ k ∣ lieOut d' ∧ (e = 0 ∧ i = 0 ∨ e = 6) ∧
    lieOrder d' * k * (d.fieldOrder ^ e * 2 ^ i) = lieOrder d

/-- **Section 5** (lines 1255-1309). "T of Lie type in characteristic p: then e = 0, K = 1 and G =
T, with T ≅ PSp(6,q) or Ω_7(q) (M = 9), T ≅ PΩ_8^+(q) (M = 12)."

The hypothesis on primes is 4.2: "all primitive primes (orders 6f, 3f, 4f) divide |T|". "c_w²
divides |A| if M = 12" follows from `DHyp`. -/
def D_5 : Prop :=
  ∀ (d d' : LieTypeIndex) (k e i : ℕ), DHyp d d' k e i → d'.characteristic = d.characteristic →
    (∀ v j : ℕ, v.Prime → (j = 6 ∨ j = 3 ∨ j = 4) →
      orderOf (d.characteristic : ZMod v) = j * d.fieldExponent → v ∣ lieOrder d') →
        LikeS d d' ∧ k = 1 ∧ e = 0

/-- **6.1** (line 1315). "With R = |T|_r we have |Aut(T)| ≤ R³·log_r R."

Differences: `log_r R` is `v_r(|T|)`; `|Aut T| = |T||Out T|` (`III_card_Aut`); the Tits group is
included. -/
def D_61 : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange →
    lieOrder d * lieOut d ≤
      rPart d.characteristic (lieOrder d) ^ 3 * (lieOrder d).factorization d.characteristic

/-- **Section 6** (lines 1311-1345): "T of Lie type in characteristic r ≠ p" is impossible, for the
numbers. The Tits group is included.

The hypothesis on `π_u` is 4.1 with 3.1: a 2-chief factor of order `2^j` in `K` has `2^j ≡ 1 mod u`,
so `ord_u(2) ≤ j ≤ i`. In 6.4 it is used for `u = 13`: "j ≥ 12 (ord_13(2) = 12)". -/
def D_6 : Prop :=
  ∀ (d d' : LieTypeIndex) (k e i : ℕ), DHyp d d' k e i → d'.characteristic ≠ d.characteristic →
    ¬ ∀ u : ℕ, u.Prime → u ∣ dU d.fieldOrder →
      u ∣ lieOrder d' ∧ (i = 0 ∨ orderOf (2 : ZMod u) ≤ i)

/-- **Section 7** (lines 1347-1354): `T` is not alternating, for the numbers. "Out(T) is a 2-group,
so |T|_p = q^k with k ≥ 3 (M = 9), k ≥ 6 (M = 12), and c_s c_t divides |T|." -/
def D_7 : Prop :=
  ∀ d : LieTypeIndex, InD d → ∀ m : ℕ, 5 ≤ m → m.factorial / 2 ∣ lieOrder d →
    d.fieldOrder ^ (topM d - 6) ∣ m.factorial →
      ¬ dS d.fieldOrder * dT d.fieldOrder ∣ m.factorial / 2

/-- **Section 8** (lines 1356-1367): `T` is not sporadic, for the numbers. "|Out(T)| ≤ 2, so |T|_p =
p^{kf} with 3 | k, k ≥ 3, and c_s c_t c_w divides |T|." -/
def D_8 : Prop :=
  ∀ d : LieTypeIndex, InD d → ∀ (s : SporadicName) (k : ℕ), sporadicOrder s ∣ lieOrder d →
    3 ∣ k → 3 ≤ k → rPart d.characteristic (sporadicOrder s) = d.fieldOrder ^ k →
      ¬ dS d.fieldOrder * dT d.fieldOrder * dW d.fieldOrder ∣ sporadicOrder s

/-! ## The Theorem -/

/-- **Theorem of TEXT D** (lines 1122-1124). "Let q = p^f be odd, let S be PSp(6,q), Ω_7(q) or
PΩ_8^+(q), and let G ∈ cl(S). Then G is simple. More precisely: if S = PSp(6,q) or Ω_7(q), then G is
isomorphic to PSp(6,q) or Ω_7(q); if S = PΩ_8^+(q), then G ≅ S." -/
def Theorem_D : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_UnipotentCount →
    Ext_ConnectedCentralizers → Ext_Quasisimple → ∀ d : ValidLieTypeIndex, InD d.val →
      ∀ (G : Type) [Group G], Item4.InCl G d.Group →
        ∃ d' : ValidLieTypeIndex, LikeS d.val d'.val ∧ Nonempty (G ≃* d'.Group)

/-- The result for the Main Theorem: the family `D`. -/
def D_Fam : Prop :=
  Ext_CFSG → Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_UnipotentCount →
    Ext_ConnectedCentralizers → Ext_Quasisimple → Fam .D

end Kourovka.Blueprint
