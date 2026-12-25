import KourovkaLean.Blueprint.TextI

/-!
# Blueprint: Vol. I, TEXT L (`T` is not alternating and not sporadic; Prop. 2.4 for the real groups;
# the size inequality and the finite region)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 2538-2872. Statements only.

Common differences:
* The common differences of `Blueprint/TextI.lean`. The setting of section 1 is `IsP0`.
* (H1) is `III_L1` (a); (H2) and Lemma 2.1 are `I_34`; (H3), (H4) are `textI_31_real`, `I_18` and
  the field `p_classes` of `I_SFacts`. (4.0) of TEXT C is used in 2.1 only, there through `Ext_CA`.
* Lemma 2.2 (i) is `Semiregular`, proved; (iii) is `I_35`. Lemma 2.3 (i), (ii) are parts of the
  proof of `Item4.textL_24`; 2.3 (iii) is not used.
* `Z_k(b)` is `classPart k b`, `Φ_k(b)` is `cycAt k b`; `J`, `X_0`, `A_n`, `C_n` are `Jfin`, `X0`,
  `An`, `Cn` of `External/Tables.lean`. Real inequalities use `Real.logb 2` and `Real.log`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex SporadicName)

/-! ## 2. The reduction -/

/-- **Lemma 2.2 (ii)** (line 2581). "N_* divides D, and D <= fM - log_p |Ḡ|_p - log_p |K_2|_p <=
fM", `N_* = k_* f`, `M = nL`, `V = A/B`, `|V| = p^D`. Added: `2Lf ∣ D`, from TEXT I (3.2), the form
of section 3.2 (a) (line 188). -/
def L_22 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type)
    [Group G], IsP0 F d n G → ∀ (A B : Subgroup G) (D : ℕ), Item4.IsChiefFactor A B →
      A ≤ solvableRadical G → B.relIndex A = d.val.characteristic ^ D →
        starOf F d.val n * d.val.fieldExponent ∣ D ∧
        2 * Item4.L F n * d.val.fieldExponent ∣ D ∧
        D + (Nat.card (Rbar G)).factorization d.val.characteristic +
          (Nat.card B).factorization d.val.characteristic ≤
            d.val.fieldExponent * (n * Item4.L F n)

/-- **Proposition 2.4 (dichotomy)** (line 2615), without the hypothesis `C_G(V) ≤ K`:
`Item4.TextL_24` for `G ∈ cl(S)`, `p ∣ |K|`. "One of the following holds. (A) T has a nontrivial
irreducible projective representation over F̄_p of degree <= D. … (C) …"

From `Item4.textL_24`, proved, with `I_35`, `L_22` and the existence of a p-chief factor (line 2577;
`exists_chief` in `TrackB/Chief.lean`). `D ≤ fM` is part of the statement. -/
def L_24 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ (p : ℕ) [Fact p.Prime], p = d.val.characteristic →
        ∃ D : ℕ, 1 ≤ D ∧ D ≤ d.val.fieldExponent * (n * Item4.L F n) ∧
          (((∃ e ≤ D, Item4.HasIrredProjRep p (Soc G) e) ∧
              (Item4.CentralExtRep p (Soc G) D ∨ Item4.PermRep p (Soc G) D)) ∨
            Item4.SymplecticCase p (Soc G) D)

/-! ## 3. Arithmetic lemmas -/

/-- `Φ_k(b)`, "the k-th cyclotomic polynomial at b" (line 2668). -/
noncomputable def cycAt (k b : ℕ) : ℕ := ((Polynomial.cyclotomic k ℤ).eval (b : ℤ)).natAbs

/-- "Z_k(b) := ∏_{ord_x(b) = k} x^{v_x(Φ_k(b))}" (line 2671). -/
noncomputable def classPart (k b : ℕ) : ℕ :=
  ∏ x ∈ (cycAt k b).primeFactors.filter (fun x ↦ orderOf (b : ZMod x) = k),
    x ^ (cycAt k b).factorization x

/-- **Lemma 3.1** (lines 2670-2673). "Let b >= 3 be odd and k >= 3. If a prime x divides Φ_k(b) and
ord_x(b) ≠ k, then x | k and x^2 ∤ Φ_k(b). Hence Φ_k(b) = Z_k(b)·g, where … g is a squarefree
divisor of k; in particular Φ_k(b) <= k·Z_k(b). Moreover v_x(Φ_k(b)) = v_x(b^k - 1) when ord_x(b) =
k."

Added, from the proof (line 2682) and used in section 5: "2 | Φ_k(b) forces 4 | k". -/
def L_31 : Prop :=
  ∀ b k : ℕ, 3 ≤ b → Odd b → 3 ≤ k →
    (∀ x : ℕ, x.Prime → x ∣ cycAt k b → orderOf (b : ZMod x) ≠ k →
      x ∣ k ∧ ¬ x ^ 2 ∣ cycAt k b) ∧
    (∃ g, g ∣ k ∧ Squarefree g ∧ cycAt k b = classPart k b * g) ∧
    cycAt k b ≤ k * classPart k b ∧
    (∀ x : ℕ, x.Prime → orderOf (b : ZMod x) = k →
      (cycAt k b).factorization x = (b ^ k - 1).factorization x) ∧
    (2 ∣ cycAt k b → 4 ∣ k)

/-- **Lemma 3.2** (line 2685). "For b >= 3 and k >= 1, Φ_k(b) >= (b-1)^{φ(k)} and Φ_k(b) >=
0.56·b^{φ(k)}." -/
def L_32 : Prop :=
  ∀ b k : ℕ, 3 ≤ b → 1 ≤ k → (b - 1) ^ k.totient ≤ cycAt k b ∧
    0.56 * (b : ℝ) ^ k.totient ≤ cycAt k b

/-- **Lemma 3.3** (lines 2691-2692). "φ(k) >= √(k/2) for all k; φ(k)/k >= 0.2077 for k < 30030; φ(k)
<= 10 and k >= 3 imply k ∈ {3,4,6} (φ = 2), {5,8,10,12} (4), {7,9,14,18} (6), {15,16,20,24,30} (8),
{11,22} (10)." -/
def L_33 : Prop :=
  (∀ k : ℕ, Real.sqrt (k / 2) ≤ k.totient) ∧
  (∀ k : ℕ, k < 30030 → 0.2077 * (k : ℝ) ≤ k.totient) ∧
  ∀ k : ℕ, 3 ≤ k → k.totient ≤ 10 →
    k ∈ ({3, 4, 6, 5, 8, 10, 12, 7, 9, 14, 18, 15, 16, 20, 24, 30, 11, 22} : Finset ℕ)

/-- **Lemma 3.4 (2-parts)** (line 2700). "Put γ := v_2(q^2 - 1) (>= 3). Then v_2(|S|) <= nγ + n - 2,
and γ <= log_2(q+1) + 1." -/
def L_34 : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ), FamIdx F d n →
    let γ := (d.fieldOrder ^ 2 - 1).factorization 2
    3 ≤ γ ∧ (lieOrder d).factorization 2 + 2 ≤ n * γ + n ∧
      (γ : ℝ) ≤ Real.logb 2 (d.fieldOrder + 1) + 1

/-! ## 4. `T` is not alternating -/

/-- **Section 4, Steps 1, 2** (lines 2714-2723). "every prime x with ord_x(q) = k satisfies x <= m
<= x + 3"; "Φ_k(q) = u·g with g a squarefree divisor of k; u <= m", `k = k_* = u*`. Added: `|T| =
m!/2` divides `|S|`.

`Ext_Out` gives `|Out(A_m)|`, 2 or 4. -/
def L_41_12 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ m : ℕ, 5 ≤ m → Nonempty (Soc G ≃* alternatingGroup (Fin m)) →
        m.factorial / 2 ∣ lieOrder d.val ∧
        ∃ u g : ℕ, HasClass d.val (starOf F d.val n) u ∧ u ≤ m ∧ m ≤ u + 3 ∧
          g ∣ starOf F d.val n ∧ Squarefree g ∧
            cycAt (starOf F d.val n) d.val.fieldOrder = u * g

/-- **Section 4, Steps 3, 4, 5** (lines 2725-2759), for the numbers: the conclusions of Steps 1 and
2 are impossible. From `L_32`, `L_33`, `L_34`. -/
def L_41_num : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n m u g : ℕ), FamIdx F d n →
    HasClass d (starOf F d n) u → u ≤ m → m ≤ u + 3 → g ∣ starOf F d n → Squarefree g →
      cycAt (starOf F d n) d.fieldOrder = u * g → ¬ m.factorial / 2 ∣ lieOrder d

/-- **Proposition 4.1** (line 2709). "T is not an alternating group." -/
def L_41 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ m : ℕ, 5 ≤ m → ¬ Nonempty (Soc G ≃* alternatingGroup (Fin m))

/-! ## 5. `T` is not sporadic -/

/-- **Proposition 5.1**, for the numbers (lines 2774-2807). "every prime x of that class with x odd
satisfies |T|_x = |Ḡ|_x = |S|_x by (Sp1). Applied to k = 2L (H4), and also k = L if L is odd."
(Sp2), (Sp3), (Sp4) are properties of the table `sporadicOrder`. "|T| <= |S|" is needed for the
Monster and `(n,q) = (4,3)` only. -/
def L_51_num : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ) (s : SporadicName), FamIdx F d n →
    (∀ x : ℕ, HasClass d (2 * Item4.L F n) x ∨
        (Odd (Item4.L F n) ∧ HasClass d (Item4.L F n) x) →
      rPart x (sporadicOrder s) = rPart x (lieOrder d)) →
        ¬ sporadicOrder s ≤ lieOrder d

/-- **Proposition 5.1** (line 2772). "T is not sporadic." A sporadic group is given by the
properties in `Ext_CFSG`: its order and `|Out(T)| ≤ 2` (Sp1). The Tits group is treated in TEXT M,
as a group of Lie type in characteristic 2. -/
def L_51 : Prop :=
  Ext_Orders → Ext_Simple → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ s : SporadicName, ¬ IsSporadicLike s (Soc G)

/-! ## 6. The size inequality and the region -/

/-- "P_J(n,q) := ∏_{k∈J} Z_k(q) / max_{k∈J} Z_k(q)" (line 2815). -/
noncomputable def classProd (F : Item4.Family) (n q : ℕ) : ℕ :=
  (∏ k ∈ Jfin F n, classPart k q) / (Jfin F n).sup fun k ↦ classPart k q

/-- "Ω(X_0) := 12 (2 log_2 X_0 + 1)(log_2 X_0) · X_0^{2 log_2 X_0 + 1}" (line 2831). -/
noncomputable def OmegaX (X : ℕ) : ℝ :=
  12 * (2 * Real.logb 2 X + 1) * Real.logb 2 X * (X : ℝ) ^ (2 * Real.logb 2 X + 1)

/-- **Lemma 6.1**, first sentence (line 2817), for the numbers. "For k ∈ J, the part of |S| at the
primes x with ord_x(q) = k is exactly Z_k(q)." -/
def L_61_num : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ), FamIdx F d n → ∀ k ∈ Jfin F n,
    ∏ x ∈ (lieOrder d).primeFactors.filter (fun x ↦ orderOf (d.fieldOrder : ZMod x) = k),
      x ^ (lieOrder d).factorization x = classPart k d.fieldOrder

/-- **Lemma 6.1** (lines 2817-2819). "the product of Z_k(q) over the other classes divides |Ḡ|; in
particular P_J(n,q) <= |Ḡ|." That at most one class meets `|K|` is `I_38`; for the others, `Z_k(q)`
divides `|Ḡ|`. -/
def L_61 : Prop :=
  Ext_Orders → Ext_Simple → ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ),
    FamIdx F d.val n → ∀ (G : Type) [Group G], Item4.InCl G d.Group →
      (∃ k₀ ∈ Jfin F n, ∏ k ∈ (Jfin F n).erase k₀, classPart k d.val.fieldOrder ∣
        Nat.card (Rbar G)) ∧
      classProd F n d.val.fieldOrder ≤ Nat.card (Rbar G)

/-- **Proposition 6.2** (lines 2829-2831). "Suppose T is of Lie type in characteristic r ≠ p and |T|
<= X_0^{2 log_2 X_0 + 1}, where X_0 := 2fM + 3. Then P_J(n,q) <= Ω(X_0)." From `L_61`, `III_index`
and `LS_iii`, which is (O).

Difference: `r ≠ p` is not needed. -/
def L_62 : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) →
        (Nat.card (Soc G) : ℝ) ≤ (X0 F d.val.fieldExponent n : ℝ) ^
          (2 * Real.logb 2 (X0 F d.val.fieldExponent n) + 1) →
        (classProd F n d.val.fieldOrder : ℝ) ≤ OmegaX (X0 F d.val.fieldExponent n)

/-- The inequality of 6.3 (b) (line 2847): "A_n·f·ln p - C_n - 2n/3 <= 3.8·(ln(2n^2 f + 3))^2". The
same expression is in `Allowed.Region`. -/
def RegionIneq (F : Item4.Family) (p f n : ℕ) : Prop :=
  An F n * f * Real.log p - Cn F n - 2 * n / 3 ≤ 3.8 * Real.log (2 * n ^ 2 * f + 3) ^ 2

/-- **Proposition 6.3 (a)** (line 2845). "If n >= 220, then P_J(n,q) > Ω(X_0) for every odd prime
power q." -/
def L_63a : Prop :=
  ∀ (F : Item4.Family) (p f n : ℕ), Item4.Range F p f n → 220 ≤ n →
    OmegaX (X0 F f n) < classProd F n (p ^ f)

/-- **Proposition 6.3 (b)** (lines 2846-2848). "For 4 <= n < 220, P_J(n,q) <= Ω(X_0) implies
A_n·f·ln p - C_n - 2n/3 <= 3.8·(ln(2n^2 f + 3))^2, where A_n … >= 4." Stated for every `n`; the
proof does not use `n < 220`. That the region is finite is contained in `M_43` and
`Computation_region`. -/
def L_63b : Prop :=
  ∀ (F : Item4.Family) (p f n : ℕ), Item4.Range F p f n → 4 ≤ An F n ∧
    ((classProd F n (p ^ f) : ℝ) ≤ OmegaX (X0 F f n) → RegionIneq F p f n)

end Kourovka.Blueprint
