import KourovkaLean.Blueprint.TextI

/-!
# Blueprint: Vol. I, TEXT J (if `p ∣ |K|`, then `T` is not of Lie type in characteristic `p`)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 2249-2534. Statements only.

Sections 4 and 5 use no representation theory: no tensor product theorem, no minimal degrees, no
maximal tori. The source uses Brauer characters and Maschke's theorem only in (3.1), (3.2), which are
proved (`textI_31_real`, `textI_32_real`). The text uses the orders, `|Out T|`, primitive primes, and one Singer cycle.

Common differences:
* The common differences of `Blueprint/TextI.lean`. The name of `T` on the list is `d'`; `u = p^a`
  is `d'.fieldOrder`, `a = d'.fieldExponent`, `N = topM d'`, `E = (topIndex d').1`, `aE = topOne
  d'`, `μ = 2N/E`. `|Ḡ| = |T| k` with `k ∣ |Out T|` is `III_index`.
* Sections 1 to 3 repeat TEXT I. (1.0), (1.2), (1.4) are parts of the proofs of the `Cl_…` lemmas;
  (1.1) is `I_11`, (1.3) is `Cl_J` with `I_15`, (1.6) is `Cl_p_elements`; Lemmas 1 and 2 are
  `volI_textI_lemma1`, `volI_textI_lemma2`; (3.1), (3.2) are `textI_31_real`, `textI_32_real`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ## 1. A strict bound -/

/-- **(1.5) r-parts** (line 2339). "If r has class k ∈ J with η(k) <= L-1, then |S|_r < q^{η(k)}."
-/
def J_15 : Prop :=
  ∀ (F : Item4.Family) (d : LieTypeIndex) (n : ℕ), FamIdx F d n → ∀ k ∈ Item4.J F n,
    Item4.eta k ≤ Item4.L F n - 1 → ∀ r : ℕ, HasClass d k r →
      rPart r (lieOrder d) < d.fieldOrder ^ Item4.eta k

/-! ## 4. Facts about `T = X(u)`, `u = p^a` -/

/-- The set `𝓔 = {e : Φ_e divides P}` of **Table 4.1** (lines 2400-2417). Empty for the groups that
exist only in characteristic 2. -/
def InCycE : LieTypeIndex → ℕ → Prop
  | .A n _, e => 1 ≤ e ∧ e ≤ n + 1
  | .B n _, e | .C n _, e => 1 ≤ e ∧ (Odd e ∧ e ≤ n ∨ Even e ∧ e ≤ 2 * n)
  | .D n _, e => 1 ≤ e ∧ (Odd e ∧ (e ≤ n - 1 ∨ e ∣ n) ∨ Even e ∧ e ≤ 2 * n - 2)
  | .twistedA n _, e => 1 ≤ e ∧
      (Odd e ∧ 2 * e ≤ n + 1 ∨ e % 4 = 2 ∧ e ≤ 2 * n + 2 ∨ 4 ∣ e ∧ e ≤ n + 1)
  | .twistedD n _, e => 1 ≤ e ∧ (Odd e ∧ e ≤ n - 1 ∨ Even e ∧ e ≤ 2 * n - 2 ∨ e = 2 * n)
  | .G2 _, e => e ∈ ({1, 2, 3, 6} : Finset ℕ)
  | .reeG2 _, e => e ∈ ({1, 2, 6} : Finset ℕ)
  | .trialityD4 _, e => e ∈ ({1, 2, 3, 6, 12} : Finset ℕ)
  | .F4 _, e => e ∈ ({1, 2, 3, 4, 6, 8, 12} : Finset ℕ)
  | .E6 _, e => e ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 12} : Finset ℕ)
  | .twistedE6 _, e => e ∈ ({1, 2, 3, 4, 6, 8, 10, 12, 18} : Finset ℕ)
  | .E7 _, e => e ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18} : Finset ℕ)
  | .E8 _, e => e ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 24, 30} : Finset ℕ)
  | .suzuki _, _ | .reeF4 _, _ | .tits, _ => False

/-- **Table 4.1**, the column `E = max 𝓔` (lines 2400-2417). The column `N` is `topM`, with
`Lie_charPart`; the column `μ = 2N/E` is not repeated. -/
def J_41 : Prop :=
  ∀ d' : LieTypeIndex, d'.InStandardRange → d'.characteristic ≠ 2 →
    InCycE d' (topIndex d').1 ∧ ∀ e, InCycE d' e → e ≤ (topIndex d').1

/-- **(4.2) Lemma Φ** (line 2426). "If a prime x ≠ p divides |T|, then x | Φ_e(u) for some e ∈ 𝓔,
and therefore ord_x(p) divides ae." -/
def J_42 : Prop :=
  ∀ d' : LieTypeIndex, d'.InStandardRange → d'.characteristic ≠ 2 → ∀ x : ℕ, x.Prime →
    x ≠ d'.characteristic → x ∣ lieOrder d' →
      ∃ e, InCycE d' e ∧ (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (d'.fieldOrder : ℤ) ∧
        orderOf (d'.characteristic : ZMod x) ∣ d'.fieldExponent * e

/-- **(4.3) Lemma O** (line 2429). "Let x >= 5 be a prime dividing |Ḡ| with x > a. Then x | |T|."
For the numbers, `|Ḡ| = |T| k`. In every characteristic; the Tits group is included. -/
def J_43 : Prop :=
  ∀ (d' : LieTypeIndex) (k x : ℕ), d'.InStandardRange → k ∣ lieOut d' → x.Prime → 5 ≤ x →
    d'.fieldExponent < x → x ∣ lieOrder d' * k → x ∣ lieOrder d'

/-- **(4.4) Outer p-part** (line 2437). "|Ḡ:T|_p = p^b with b <= v_p(a) + 1." -/
def J_44 : Prop :=
  ∀ (d' : LieTypeIndex) (k : ℕ), d'.InStandardRange → d'.characteristic ≠ 2 → k ∣ lieOut d' →
    k.factorization d'.characteristic ≤ d'.fieldExponent.factorization d'.characteristic + 1

/-! ## 5. Proof of Claim I -/

/-- The numerical hypotheses of section 5: `S` has the type `d`, `T` the type `d'` of the same
characteristic `p`, `|Ḡ| = |T| k` divides `|S|`, `k` divides `|Out T|`, `|Ḡ|_p = q^{Lm}` with `m = n
- 2j`, `1 ≤ j ≤ n/2` ((3.2)), and the primes of class `2L`, and of class `L` for `L` odd, divide
`|Ḡ|` ((3.1)). For (BC) the source states (3.1) without the class `L`; TEXT I (3.1) contains it. -/
def JHyp (F : Item4.Family) (d d' : LieTypeIndex) (n k m : ℕ) : Prop :=
  FamIdx F d n ∧ d'.InStandardRange ∧ d'.characteristic = d.characteristic ∧ k ∣ lieOut d' ∧
    lieOrder d' * k ∣ lieOrder d ∧
    (∃ j, 1 ≤ j ∧ 2 * j ≤ n ∧ m = n - 2 * j) ∧
    rPart d.characteristic (lieOrder d' * k) = d.fieldOrder ^ (Item4.L F n * m) ∧
    ∀ s : ℕ, HasClass d (2 * Item4.L F n) s ∨ (Odd (Item4.L F n) ∧ HasClass d (Item4.L F n) s) →
      s ∣ lieOrder d' * k

/-- **Step 1** (line 2442). "aE = 2Lf, and so a <= Lf." -/
def J_51 : Prop :=
  ∀ (F : Item4.Family) (d d' : LieTypeIndex) (n k m : ℕ), JHyp F d d' n k m →
    topOne d' = 2 * Item4.L F n * d.fieldExponent ∧
      d'.fieldExponent ≤ Item4.L F n * d.fieldExponent

/-- **Step 2** (line 2448). "b = 0 and μ = m. In particular μ <= n-2 …, with μ even in (D+)."
`b = v_p(k)`; `μ = m` is `2N = E m`. The bounds for `μ` follow from the form of `m`. -/
def J_52 : Prop :=
  ∀ (F : Item4.Family) (d d' : LieTypeIndex) (n k m : ℕ), JHyp F d d' n k m →
    ¬ d.characteristic ∣ k ∧ 2 * topM d' = (topIndex d').1 * m ∧
      d'.fieldExponent * topM d' = d.fieldExponent * (Item4.L F n * m)

/-- **Step 3 (Case B)**, the end (lines 2471-2478), for the numbers. "In (BC), n is odd, so n >= 5,
and μ = 1. … So n-2 | n, hence n-2 | 2 and n <= 4. Contradiction."

The first half, "m < 1.4", is `I_37`, whose value `|Ḡ|_p = 1` is impossible because `p` divides
`|T|`. The hypothesis is that the primes of class `2n-4` divide `|Ḡ|`; by `I_38` they do not divide
`|K|` when `x_1` does. -/
def J_53 : Prop :=
  ∀ (d d' : LieTypeIndex) (n k : ℕ), 5 ≤ n → JHyp .BC d d' n k 1 →
    ¬ ∀ y : ℕ, HasClass d (2 * n - 4) y → y ∣ lieOrder d' * k

/-- **Step 4 (Case A)** (lines 2480-2512), for the numbers. If the primes of class `2L-2` divide
`|Ḡ|`, all types are excluded except, in (D+), "T = PSL(n-1, q^2)", which is excluded by
`J_54_Singer`. "T = PΩ^-_{2n-2}(q)" in (D+) is excluded by the primes of class `n-1`, as in the
source. -/
def J_54 : Prop :=
  ∀ (F : Item4.Family) (d d' : LieTypeIndex) (n k m : ℕ), JHyp F d d' n k m →
    (∀ x : ℕ, HasClass d (2 * Item4.L F n - 2) x → x ∣ lieOrder d' * k) →
      F = .Dplus ∧ ∃ q' : PrimePower, d' = .A (n - 2) q' ∧ q'.card = d.fieldOrder ^ 2

/-- **Step 4, A_ℓ in (D+)** (line 2486). "Let x, y be primitive primes of q^{2n-2}-1 and q^{n-1}-1
in the sense p^{(2n-2)f}-1 and p^{(n-1)f}-1. Both divide … |C ∩ SL| …, where C is a Singer cycle of
GL(n-1, q^2). … So the image of z in T has order xy."

Difference: for every `N = n-1 ≥ 3` odd and all primes with `ord_x(Q) = 2N`, `ord_y(Q) = N`, `Q` the
order of a subfield of index 2. -/
def J_54_Singer : Prop :=
  ∀ (d' : ValidLieTypeIndex) (N Q : ℕ) (q' : PrimePower), 3 ≤ N → Odd N → d'.val = .A (N - 1) q' →
    q'.card = Q ^ 2 → ∀ x y : ℕ, x.Prime → y.Prime → orderOf (Q : ZMod x) = 2 * N →
      orderOf (Q : ZMod y) = N → ∃ z : d'.Group, orderOf z = x * y

/-- **Claim I of TEXT J** (lines 2249, 2269). "If p | |K|, then T = soc(Ḡ) is not of Lie type in
characteristic p", for every name of `T` on the list. -/
def Theorem_J : Prop :=
  Ext_Orders → Ext_Simple → Ext_Out → Ext_FeitThompson → Ext_CA → Ext_BurnsideFrattini →
    ∀ (F : Item4.Family) (d : ValidLieTypeIndex) (n : ℕ) (G : Type) [Group G], IsP0 F d n G →
      ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
        d'.val.characteristic ≠ d.val.characteristic

end Kourovka.Blueprint
