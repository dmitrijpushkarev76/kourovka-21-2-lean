import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Item 3: numerical inequalities, statements only

Sources (`kourovka-21-2/text/volume_1_odd_characteristic.md`):
* TEXT C, 5.1 to 5.3 (from line 1015),
* Supplement H′ (from line 2097),
* TEXT M, "Order bounds 2.8" (from line 2982).

Only statements about numbers appear. Facts about groups used next to them (which torus contains
what, that a group has a given order, `|P| ≤ B a_p g`, `|T| < |P|^κ`) are in `Blueprint/TextC.lean` and
`TrackD/`; where an inequality needs one, it is an explicit numerical hypothesis here.

Conventions:
* `κ` is the exponent: `12/5` in TEXT C, `9/4` in Supplement H′.
* `w` is any integer `≥ 2` (or `≥ 3`); in the source it is a prime power. This is more general.
* The source shows that an inequality `(*) X < Y` is false; here this is `Y ≤ X`.
* The source bounds `a_p` by `log₂ w`; here `log₂ w` stands in place of `a_p`.
-/

namespace Kourovka.Item3

open Real Finset

/-- The `p`-part of an integer, `(z)_p` in the source (for `z ≠ 0`). -/
noncomputable def pPart (p : ℕ) (z : ℤ) : ℕ := p ^ padicValInt p z

/-! ## The inequality (*) -/

/-- The negation of
"(*) ℓ(h+1) ln w < 2.4[ln B + ln a_p + ln g] + ln(d_T/0.577)" (TEXT C, 5.3 (iv)), with exponent
`κ`, `D = ℓ(h+1)`, `a_p` replaced by `log₂ w`, and `c = 0.577` (another constant for ³D₄, ²F₄). -/
def StarFails (κ D : ℝ) (w : ℕ) (B g d c : ℝ) : Prop :=
  κ * (log B + log (logb 2 w) + log g) + log (d / c) ≤ D * log w

/-- Derivation of (*). Source: "|T| >= 0.577·w^{ℓ(h+1)}/d_T, and |T| < |P|^{2.4} gives (*)",
with "|P| <= B·a_p·g". Here `t = |T|`, `P = |P|`. -/
def StarDerivation : Prop :=
  ∀ (κ D w B a g d c t P : ℝ), 0 < κ → 0 < w → 0 < B → 0 < a → 0 < g → 0 < d → 0 < c → 0 < P →
    c * w ^ D / d ≤ t → t < P ^ κ → P ≤ B * a * g →
      D * log w < κ * (log B + log a + log g) + log (d / c)

/-- "∏(1 ∓ w^{-d_i}) >= 0.577: for distinct d_i >= 2". Written for the order itself: for a finite
set `S` of degrees `≥ 2` and signs `ε = ±1`, `w^N ∏ (w^i - ε_i) ≥ 0.577 w^{N + Σ S}`. -/
def ProductBound : Prop :=
  ∀ (w N : ℕ) (S : Finset ℕ) (ε : ℕ → ℝ), 2 ≤ w → (∀ i ∈ S, 2 ≤ i) → (∀ i, ε i = 1 ∨ ε i = -1) →
    0.577 * (w : ℝ) ^ (N + ∑ i ∈ S, i) ≤ (w : ℝ) ^ N * ∏ i ∈ S, ((w : ℝ) ^ i - ε i)

/-- "for D_ℓ it is >= ∏_{i>=1}(1-4^{-i})·(1-2^{-4}) > 0.64" (degrees `2, 4, …, 2ℓ-2` and `ℓ`).
Stated for the finite products that occur, `ℓ ≥ 4`. -/
def ProductBoundD : Prop :=
  ∀ (w ℓ : ℕ) (ε : ℝ), 2 ≤ w → 4 ≤ ℓ → (ε = 1 ∨ ε = -1) →
    0.64 ≤ (∏ i ∈ Icc 1 (ℓ - 1), (1 - 1 / (w : ℝ) ^ (2 * i))) * (1 - ε / (w : ℝ) ^ ℓ)

/-- `w = 2`, types A_ℓ, ²A_ℓ: `h+1 = ℓ+2`, `d_T ≤ 3`, `B ≤ 3^ℓ·3^{ℓ/2}`. TEXT C: "at ℓ = 5:
24.2 < 21.5 is false, and it stays false for larger ℓ" (so `ℓ₀ = 5`); H′ also claims ℓ = 4. -/
def RowA2 (κ : ℝ) (ℓ₀ : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → StarFails κ (ℓ * (ℓ + 2)) 2 (3 ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ)) 1 3 0.577

/-- `w = 2`, types B_ℓ = C_ℓ, `ℓ ≥ 3`: `h+1 = 2ℓ+1`, `d_T = 1`. -/
def RowB2 (κ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → StarFails κ (ℓ * (2 * ℓ + 1)) 2 (3 ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ)) 1 1 0.577

/-- `w = 2`, types D_ℓ, ²D_ℓ, `ℓ ≥ 4`: `h+1 = 2ℓ-1`, `d_T = 1`, `g = 3` for `ℓ = 4` and `g = 1`
otherwise. -/
def RowD2 (κ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 4 ≤ ℓ → StarFails κ (ℓ * (2 * ℓ - 1)) 2 (3 ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ))
    (if ℓ = 4 then 3 else 1) 1 0.577

/-- `(ℓ, h, bound for d_T)` for F₄, E₆ and ²E₆, E₇, E₈. -/
def exceptional : List (ℕ × ℕ × ℕ) := [(4, 12, 1), (6, 12, 3), (7, 18, 2), (8, 30, 1)]

/-- `w = 2`, "F4, E6, 2E6, E7, E8 (h+1 >= 13)", with `B ≤ 3^ℓ·3^{2ℓ/3}` and `d_T ≤ 3`. -/
def RowExc2 (κ : ℝ) : Prop :=
  ∀ x ∈ exceptional,
    StarFails κ (x.1 * (x.2.1 + 1)) 2 (3 ^ (x.1 : ℝ) * 3 ^ (2 * x.1 / 3 : ℝ)) 1 3 0.577

/-- `w ≥ 3`, exceptional types, G₂ included: `B ≤ (w+1)^ℓ·3^{2ℓ/3}`. -/
def RowExc (κ : ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ x ∈ (2, 6, 1) :: exceptional,
    StarFails κ (x.1 * (x.2.1 + 1)) w (((w : ℝ) + 1) ^ (x.1 : ℝ) * 3 ^ (2 * x.1 / 3 : ℝ)) 1
      x.2.2 0.577

/-- `w ≥ 3`, types B_ℓ, C_ℓ, `ℓ ≥ 3`: `d_T ≤ 4` as in the source. -/
def RowB (κ : ℝ) : Prop :=
  ∀ w ℓ : ℕ, 3 ≤ w → 3 ≤ ℓ →
    StarFails κ (ℓ * (2 * ℓ + 1)) w (((w : ℝ) + 1) ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ)) 1 4 0.577

/-- `w ≥ 3`, types D_ℓ, ²D_ℓ, `ℓ ≥ 4`: `d_T ≤ 4`, `g = 3` for `ℓ = 4`. -/
def RowD (κ : ℝ) : Prop :=
  ∀ w ℓ : ℕ, 3 ≤ w → 4 ≤ ℓ →
    StarFails κ (ℓ * (2 * ℓ - 1)) w (((w : ℝ) + 1) ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ))
      (if ℓ = 4 then 3 else 1) 4 0.577

/-- `w ≥ 3`, type B₂ = C₂: "h+1 = 5, B <= (w+1)², d_T <= 2". -/
def RowRank2 (κ : ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → StarFails κ (2 * 5) w (((w : ℝ) + 1) ^ (2 : ℝ)) 1 2 0.577

/-- `w ≥ 3`, types A₃, ²A₃: `B ≤ 3(w+1)³`, `d_T ≤ 4`. -/
def RowA3 (κ : ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → StarFails κ (3 * 5) w (((w : ℝ) + 1) ^ (3 : ℝ) * 3) 1 4 0.577

/-- `w ≥ 3`, types A_ℓ, ²A_ℓ, `ℓ ≥ 4`: `d_T ≤ ℓ+1`. -/
def RowA (κ : ℝ) : Prop :=
  ∀ w ℓ : ℕ, 3 ≤ w → 4 ≤ ℓ →
    StarFails κ (ℓ * (ℓ + 2)) w (((w : ℝ) + 1) ^ (ℓ : ℝ) * 3 ^ (ℓ / 2 : ℝ)) 1 (ℓ + 1) 0.577

/-- ³D₄(w): "28 ln w < 2.4[ln 9 + 2 ln(w²+w+1) + ln(3 log_2 w)] + .32" is false for `w ≥ 2`.
The `.32` is `ln(1/.73)`; the factor 3 in `ln(3 log_2 w)` is the argument `g = 3`. -/
def Row3D4 (κ : ℝ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → StarFails κ 28 w (9 * ((w : ℝ) ^ 2 + w + 1) ^ 2) 3 1 0.73

/-- ²F₄(w): "26 ln w < 2.4[ln 3+2 ln(w²+1)+ln log_2 w]+1.5" is false, here for all `w ≥ 2`
(source: `w = 2^odd`). The `1.5` is `ln(1/.23)` rounded up. -/
def Row2F4 (κ : ℝ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → StarFails κ 26 w (3 * ((w : ℝ) ^ 2 + 1) ^ 2) 1 1 0.23

/-- All comparisons of 5.3 (iv) with exponent `κ`. -/
def Rows (κ : ℝ) (ℓ₀ : ℕ) : Prop :=
  RowA2 κ ℓ₀ ∧ RowB2 κ ∧ RowD2 κ ∧ RowExc2 κ ∧ RowExc κ ∧ RowB κ ∧ RowD κ ∧ RowRank2 κ ∧
    RowA3 κ ∧ RowA κ ∧ Row3D4 κ ∧ Row2F4 κ

/-- **TEXT C, 5.3 (iv).** -/
def TextC_53_iv : Prop := Rows (12 / 5) 5

/-- **Supplement H′, 5.3 (iv)**, the table. Its first line also claims `ℓ = 4`. -/
def SuppH_53_iv : Prop := Rows (9 / 4) 4

/-- Orders of ³D₄(w) and ²F₄(w): "|T| = w^{12}Φ1²Φ2²Φ3²Φ6²Φ12 >= .73w^{28}" and "|T| >= .23w^{26}",
half of the order for the Tits group (`w = 2`). Differences: the orders are written as in TEXT M,
2.8, not with cyclotomic polynomials; the second bound is stated for all `w ≥ 2`, not only for
`w = 2^{2m+1}`. -/
def TwistedOrderBounds : Prop :=
  (∀ w : ℕ, 2 ≤ w → 0.73 * (w : ℝ) ^ 28 ≤
      (w : ℝ) ^ 12 * ((w : ℝ) ^ 8 + (w : ℝ) ^ 4 + 1) * ((w : ℝ) ^ 6 - 1) * ((w : ℝ) ^ 2 - 1)) ∧
  (∀ w : ℕ, 2 ≤ w → 0.23 * (w : ℝ) ^ 26 ≤ (w : ℝ) ^ 12 * ((w : ℝ) ^ 6 + 1) *
      ((w : ℝ) ^ 4 - 1) * ((w : ℝ) ^ 3 + 1) * ((w : ℝ) - 1) / (if w = 2 then 2 else 1))

/-! ## 5.3 (i), (ii): cyclic cases and rank 2 -/

/-- TEXT C (i): "p^{M-2} <= p^{2(k-1)} < n², while 3^{M-2} >= n² for n >= 5", `M = n(n-1)/2`. -/
def TextC_53_i : Prop :=
  ∀ n p : ℕ, 5 ≤ n → 3 ≤ p → n ^ 2 ≤ p ^ (n * (n - 1) / 2 - 2)

/-- TEXT C (ii): "3^{M-4} >= n³ for n >= 5". -/
def TextC_53_ii : Prop :=
  ∀ n p : ℕ, 5 ≤ n → 3 ≤ p → n ^ 3 ≤ p ^ (n * (n - 1) / 2 - 4)

/-- H′ (i): "p^{fn²−2} < D² ≤ (2n+1)². This is false for every n ≥ 4". -/
def SuppH_53_i : Prop :=
  ∀ n p f : ℕ, 4 ≤ n → 3 ≤ p → 1 ≤ f → (2 * n + 1) ^ 2 ≤ p ^ (f * n ^ 2 - 2)

/-- H′ (ii): "p^{fn²−4} < D³ ≤ (2n+1)³. This is false for every n ≥ 4". -/
def SuppH_53_ii : Prop :=
  ∀ n p f : ℕ, 4 ≤ n → 3 ≤ p → 1 ≤ f → (2 * n + 1) ^ 3 ≤ p ^ (f * n ^ 2 - 4)

/-- TEXT C (i), Suzuki and Ree: "w-1, w±√(2w)+1; w-1, w+1, w±√(3w)+1, with pairwise gcd at most
2". Here `w = 2^{2m+1}`, `√(2w) = 2^{m+1}`, resp. `w = 3^{2m+1}`, `√(3w) = 3^{m+1}`. -/
def TorusGcd : Prop :=
  (∀ w : ℤ, Int.gcd (w - 1) (w + 1) ≤ 2) ∧
  (∀ m : ℕ, [(2 : ℤ) ^ (2 * m + 1) - 1, 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1,
      2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1].Pairwise fun a b ↦ Int.gcd a b ≤ 2) ∧
  (∀ m : ℕ, [(3 : ℤ) ^ (2 * m + 1) - 1, 3 ^ (2 * m + 1) + 1, 3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1,
      3 ^ (2 * m + 1) - 3 ^ (m + 1) + 1].Pairwise fun a b ↦ Int.gcd a b ≤ 2)

/-- TEXT C (ii), `T = PSL(3,w)` or `PSU(3,w)`, `W = ±w`: the three values of
`B = ((W²-1)(W³-1))_p` for `ord_p(W) = 1, 2, 3`, the value `B = 1` otherwise, and "So
B <= p^{2k+1}", where `p^k` bounds the orders `(W-1)_p`, `(W+1)_p`, `(W²+W+1)_p` of the elements
that the source exhibits. -/
def RankTwoB : Prop :=
  ∀ (p w : ℕ) (W : ℤ), p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w → (W = w ∨ W = -w) →
    ((p : ℤ) ∣ W - 1 →
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W - 1) ^ 2 * pPart p 3) ∧
    ((p : ℤ) ∣ W + 1 → pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W + 1)) ∧
    ((p : ℤ) ∣ W ^ 2 + W + 1 → ¬ (p : ℤ) ∣ W - 1 → p ≠ 3 ∧
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W ^ 2 + W + 1)) ∧
    (¬ (p : ℤ) ∣ W - 1 → ¬ (p : ℤ) ∣ W + 1 → ¬ (p : ℤ) ∣ W ^ 2 + W + 1 →
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = 1) ∧
    ∀ k : ℕ, (pPart p (W - 1) ≤ p ^ k) → (pPart p (W + 1) ≤ p ^ k) →
      (p ≠ 3 → pPart p (W ^ 2 + W + 1) ≤ p ^ k) →
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) ≤ p ^ (2 * k + 1)

/-! ## 5.3 (iii): bounds for B -/

/-- "(c!)_p <= p^{(c-1)/(p-1)} <= 3^{(c-1)/2} for c >= 1". -/
def FactorialPart : Prop :=
  ∀ p c : ℕ, p.Prime → p ≠ 2 → 1 ≤ c →
    (pPart p (c.factorial : ℤ) : ℝ) ≤ (p : ℝ) ^ (((c : ℝ) - 1) / ((p : ℝ) - 1)) ∧
    (p : ℝ) ^ (((c : ℝ) - 1) / ((p : ℝ) - 1)) ≤ 3 ^ (((c : ℝ) - 1) / 2)

/-- "w^e+1 <= (w+1)^e" and, for `e ≥ 3`, "w^e+1 <= (w-1)(w+1)^{e-1}", `w ≥ 2`. -/
def PowerBounds : Prop :=
  (∀ w e : ℕ, 1 ≤ e → w ^ e + 1 ≤ (w + 1) ^ e) ∧
  (∀ w e : ℕ, 2 ≤ w → 3 ≤ e → w ^ e + 1 ≤ (w - 1) * (w + 1) ^ (e - 1))

/-- A_ℓ, ²A_ℓ, `ℓ ≥ 2`, `W = ±w`: "So always B <= (w+1)^ℓ·3^{ℓ/2}. For ℓ = 3 the factorial part is
at most 3", with `B = |∏_{i=2}^{ℓ+1} (W^i - 1)|_p`. -/
def BoundA : Prop :=
  ∀ (p w ℓ : ℕ) (W : ℤ), p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w → (W = w ∨ W = -w) → 2 ≤ ℓ →
    (pPart p (∏ i ∈ Icc 2 (ℓ + 1), (W ^ i - 1)) : ℝ) ≤ ((w : ℝ) + 1) ^ ℓ * 3 ^ (ℓ / 2 : ℝ) ∧
    (ℓ = 3 → pPart p (∏ i ∈ Icc 2 (ℓ + 1), (W ^ i - 1)) ≤ (w + 1) ^ 3 * 3)

/-- B_ℓ, C_ℓ: "B <= (w+1)^ℓ(c!)_p <= (w+1)^ℓ 3^{ℓ/2}; for ℓ = 2, B <= (w+1)²". -/
def BoundB : Prop :=
  ∀ p w ℓ : ℕ, p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w → 2 ≤ ℓ →
    (pPart p (∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1)) : ℝ) ≤
      ((w : ℝ) + 1) ^ ℓ * 3 ^ (ℓ / 2 : ℝ) ∧
    (ℓ = 2 → pPart p (∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1)) ≤ (w + 1) ^ 2)

/-- D_ℓ, ²D_ℓ: the same bound; "The factor w^ℓ ∓ 1 in types D divides w^{2ℓ}-1". -/
def BoundD : Prop :=
  ∀ (p w ℓ : ℕ) (ε : ℤ), p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w → 4 ≤ ℓ → (ε = 1 ∨ ε = -1) →
    (pPart p ((∏ i ∈ Icc 1 (ℓ - 1), ((w : ℤ) ^ (2 * i) - 1)) * ((w : ℤ) ^ ℓ - ε)) : ℝ) ≤
      ((w : ℝ) + 1) ^ ℓ * 3 ^ (ℓ / 2 : ℝ)

/-- An exceptional type: rank, degrees `d_i`, and the source's list of pairs `(e, μ(e))`. -/
structure ExcType where
  rank : ℕ
  degrees : List ℕ
  cyclo : List (ℕ × ℕ)

/-- "G2: Φ1²Φ2²Φ3Φ6". -/
def typeG2 : ExcType := ⟨2, [2, 6], [(1, 2), (2, 2), (3, 1), (6, 1)]⟩

/-- "F4: Φ1⁴Φ2⁴Φ3²Φ4²Φ6²Φ8Φ12". -/
def typeF4 : ExcType :=
  ⟨4, [2, 6, 8, 12], [(1, 4), (2, 4), (3, 2), (4, 2), (6, 2), (8, 1), (12, 1)]⟩

/-- "E6: Φ1⁶Φ2⁴Φ3³Φ4²Φ5Φ6²Φ8Φ9Φ12". -/
def typeE6 : ExcType :=
  ⟨6, [2, 5, 6, 8, 9, 12],
    [(1, 6), (2, 4), (3, 3), (4, 2), (5, 1), (6, 2), (8, 1), (9, 1), (12, 1)]⟩

/-- "E7: Φ1⁷Φ2⁷Φ3³Φ4²Φ5Φ6³Φ7Φ8Φ9Φ10Φ12Φ14Φ18". -/
def typeE7 : ExcType :=
  ⟨7, [2, 6, 8, 10, 12, 14, 18],
    [(1, 7), (2, 7), (3, 3), (4, 2), (5, 1), (6, 3), (7, 1), (8, 1), (9, 1), (10, 1), (12, 1),
      (14, 1), (18, 1)]⟩

/-- "E8: Φ1⁸Φ2⁸Φ3⁴Φ4⁴Φ5²Φ6⁴Φ7Φ8²Φ9Φ10²Φ12²Φ14Φ15Φ18Φ20Φ24Φ30". -/
def typeE8 : ExcType :=
  ⟨8, [2, 8, 12, 14, 18, 20, 24, 30],
    [(1, 8), (2, 8), (3, 4), (4, 4), (5, 2), (6, 4), (7, 1), (8, 2), (9, 1), (10, 2), (12, 2),
      (14, 1), (15, 1), (18, 1), (20, 1), (24, 1), (30, 1)]⟩

/-- The five types. ²E₆ is E₆ at `-w`. -/
def excTypes : List ExcType := [typeG2, typeF4, typeE6, typeE7, typeE8]

/-- `μ(e)` read off the source's list. -/
def ExcType.mu (T : ExcType) (e : ℕ) : ℕ :=
  ((T.cyclo.filter fun x ↦ x.1 = e).map Prod.snd).sum

/-- "N = ℓh/2, … Σ d_i = N+ℓ" (TEXT C, 5.3), so that `N + Σ d_i = ℓ(h+1)`, the `D` of `StarFails`:
for A_ℓ, for B_ℓ and C_ℓ, for D_ℓ, and for the exceptional types with their `h`. -/
def DegreeSums : Prop :=
  (∀ ℓ : ℕ, ℓ * (ℓ + 1) / 2 + ∑ i ∈ Icc 2 (ℓ + 1), i = ℓ * (ℓ + 2)) ∧
  (∀ ℓ : ℕ, ℓ * (2 * ℓ) / 2 + ∑ i ∈ Icc 1 ℓ, 2 * i = ℓ * (2 * ℓ + 1)) ∧
  (∀ ℓ : ℕ, ℓ * (2 * ℓ - 2) / 2 + (∑ i ∈ Icc 1 (ℓ - 1), 2 * i + ℓ) = ℓ * (2 * ℓ - 1)) ∧
  ∀ x ∈ [(typeG2, 6), (typeF4, 12), (typeE6, 12), (typeE7, 18), (typeE8, 30)],
    x.1.rank * x.2 / 2 + x.1.degrees.sum = x.1.rank * (x.2 + 1)

/-- "The order polynomials (without w^N) are: …": each listed product of cyclotomic polynomials
is `∏ (X^{d_i} - 1)`. -/
def CyclotomicTables : Prop :=
  ∀ T ∈ excTypes, (T.degrees.map fun d ↦ (Polynomial.X ^ d - 1 : Polynomial ℤ)).prod =
    (T.cyclo.map fun x ↦ Polynomial.cyclotomic x.1 ℤ ^ x.2).prod

/-- "the multiplicity μ(e) … satisfies μ(e)φ(e) <= ℓ", and "The extra power of p is at most …. All
are <= 3^{2ℓ/3}", i.e. `(p^{Σ_{i≥1} μ(e p^i)})³ ≤ 3^{2ℓ}`; the sum has no term with `i > 4`, since
`3^4 > 30`. The individual maxima: 3, 3², 3⁴, 3⁴, 3⁵ for `p = 3`; 5, 5, 25 (E6, E7, E8) and 7
(E7, E8) otherwise. -/
def MultiplicityBounds : Prop :=
  (∀ T ∈ excTypes, ∀ e : ℕ, T.mu e * e.totient ≤ T.rank) ∧
  (∀ T ∈ excTypes, ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → ¬ p ∣ e →
    (p ^ ∑ i ∈ Icc 1 4, T.mu (e * p ^ i)) ^ 3 ≤ 3 ^ (2 * T.rank)) ∧
  (∀ e : ℕ, 1 ≤ e → ¬ 3 ∣ e →
    ∑ i ∈ Icc 1 4, typeG2.mu (e * 3 ^ i) ≤ 1 ∧ ∑ i ∈ Icc 1 4, typeF4.mu (e * 3 ^ i) ≤ 2 ∧
    ∑ i ∈ Icc 1 4, typeE6.mu (e * 3 ^ i) ≤ 4 ∧ ∑ i ∈ Icc 1 4, typeE7.mu (e * 3 ^ i) ≤ 4 ∧
    ∑ i ∈ Icc 1 4, typeE8.mu (e * 3 ^ i) ≤ 5) ∧
  (∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e → ¬ p ∣ e →
    ∑ i ∈ Icc 1 4, typeG2.mu (e * p ^ i) = 0 ∧ ∑ i ∈ Icc 1 4, typeF4.mu (e * p ^ i) = 0 ∧
    ∑ i ∈ Icc 1 4, typeE6.mu (e * p ^ i) ≤ (if p = 5 then 1 else 0) ∧
    ∑ i ∈ Icc 1 4, typeE7.mu (e * p ^ i) ≤ (if p = 5 ∨ p = 7 then 1 else 0) ∧
    ∑ i ∈ Icc 1 4, typeE8.mu (e * p ^ i) ≤ (if p = 5 then 2 else if p = 7 then 1 else 0))

/-- "Φ_e(w) <= (w+1)^{φ(e)}" and "So B <= (w+1)^ℓ·3^{2ℓ/3}" for G₂, F₄, E₆, E₇, E₈ (`W = w`) and
²E₆ (`W = -w`). -/
def BoundExc : Prop :=
  (∀ w e : ℕ, 2 ≤ w → 1 ≤ e →
    (Polynomial.cyclotomic e ℤ).eval (w : ℤ) ≤ ((w : ℤ) + 1) ^ e.totient) ∧
  ∀ (p w : ℕ) (W : ℤ), p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w →
    ∀ T ∈ excTypes, (W = w ∨ (W = -w ∧ T = typeE6)) →
      (pPart p (T.degrees.map fun d ↦ W ^ d - 1).prod : ℝ) ≤
        ((w : ℝ) + 1) ^ T.rank * 3 ^ (2 * T.rank / 3 : ℝ)

/-- ³D₄: "|T|_p <= 9(w²+w+1)²"; ²F₄: "|T|_p <= 3(w²+1)²" (here for every `w ≥ 2`). -/
def BoundTwisted : Prop :=
  ∀ p w : ℕ, p.Prime → p ≠ 2 → 2 ≤ w → ¬ p ∣ w →
    pPart p (((w : ℤ) ^ 8 + w ^ 4 + 1) * (w ^ 6 - 1) * (w ^ 2 - 1)) ≤
      9 * (w ^ 2 + w + 1) ^ 2 ∧
    pPart p (((w : ℤ) ^ 6 + 1) * (w ^ 4 - 1) * (w ^ 3 + 1) * (w - 1)) ≤ 3 * (w ^ 2 + 1) ^ 2

/-- "T is PSL(4,2), PSL(5,2), PSU(4,2), PSU(5,2), whose odd prime power parts are at most 3^5". The
orders are computed from the order formulas. -/
def SmallGroups : Prop :=
  ∀ N ∈ [2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1),
      2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1) * (2 ^ 5 - 1),
      2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1),
      2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1) * (2 ^ 5 + 1)],
    ∀ p : ℕ, p.Prime → p ≠ 2 → pPart p N ≤ 3 ^ 5

/-! ## 5.1 and 5.2 -/

/-- 5.1 in both texts. "v_p(m!) <= (m-1)/(p-1)", "|P| <= p^{(m-1)/(p-1)} <= 3^{(m-1)/2}" is
`FactorialPart`. Here: `v_p(m!) ≥ 10` gives `m ≥ 21` (TEXT C), `v_p(m!) ≥ 16` gives `m ≥ 33` (H′),
and "m!/2 < 3^{1.2(m-1)} < 3.74^{m-1}" (H′: `3^{1.125(m-1)}`) is false for `m ≥ 21`. -/
def Alternating : Prop :=
  (∀ p m : ℕ, p.Prime → p ≠ 2 → 1 ≤ m → padicValNat p m.factorial * (p - 1) ≤ m - 1) ∧
  (∀ p m : ℕ, p.Prime → p ≠ 2 → 1 ≤ m →
    (10 ≤ padicValNat p m.factorial → 21 ≤ m) ∧ (16 ≤ padicValNat p m.factorial → 33 ≤ m)) ∧
  (∀ m : ℕ, 2 ≤ m → (3 : ℝ) ^ (1.125 * ((m : ℝ) - 1)) < 3.74 ^ (m - 1) ∧
    (3 : ℝ) ^ (1.2 * ((m : ℝ) - 1)) < 3.74 ^ (m - 1)) ∧
  (∀ m : ℕ, 21 ≤ m → (3.74 : ℝ) ^ (m - 1) ≤ (m.factorial : ℝ) / 2) ∧
  ((10 : ℝ) ^ 19 < (Nat.factorial 21 : ℝ) / 2 ∧ (3.74 : ℝ) ^ 20 < 10 ^ 12)

/-- 5.2 in both texts: the exponents `fM`, and the order comparisons. The orders of the sporadic
groups Th, Fi₂₃, Fi₂₄′, B, M are external data, written here as numbers. -/
def Sporadic : Prop :=
  -- 3-parts "3^{10} (Th), 3^{13} (Fi_23, B), 3^{16} (Fi_24'), 3^{20} (M)"
  (padicValNat 3 90745943887872000 = 10 ∧ padicValNat 3 4089470473293004800 = 13 ∧
    padicValNat 3 4154781481226426191177580544000000 = 13 ∧
    padicValNat 3 1255205709190661721292800 = 16 ∧
    padicValNat 3 808017424794512875886459904961710757005754368000000000 = 20) ∧
  -- TEXT C, `M = n(n-1)/2`, `n ≥ 5`
  (∀ n f : ℕ, 5 ≤ n → 1 ≤ f → 10 ≤ f * (n * (n - 1) / 2) ∧
    f * (n * (n - 1) / 2) ≠ 13 ∧ f * (n * (n - 1) / 2) ≠ 16 ∧
    (f * (n * (n - 1) / 2) = 10 → n = 5 ∧ f = 1) ∧
    (f * (n * (n - 1) / 2) = 20 → n = 5 ∧ f = 2)) ∧
  (3 ^ 24 < 3 * 10 ^ 11 ∧ 3 * 10 ^ 11 < 90745943887872000 ∧ 3 ^ 48 < 10 ^ 23 ∧
    10 ^ 23 < 808017424794512875886459904961710757005754368000000000) ∧
  -- H′, `fn²`, `n ≥ 4`
  (∀ n f : ℕ, 4 ≤ n → 1 ≤ f → 16 ≤ f * n ^ 2 ∧ f * n ^ 2 ≠ 20 ∧
    (f * n ^ 2 = 16 → n = 4 ∧ f = 1)) ∧
  3 ^ 16 * (3 ^ 2 - 1) * (3 ^ 4 - 1) * (3 ^ 6 - 1) * (3 ^ 8 - 1) / 2 < 1255205709190661721292800

/-- H′, basic inputs: "|S| < q^{n²}·q^{n(n+1)} = q^{2n²+n} ≤ |P|^{2.25}. The last inequality is
2n² + n ≤ 2.25n², which holds iff n ≥ 4" (for `n ≥ 1`). -/
def SuppH_basic : Prop :=
  (∀ n q : ℕ, 1 ≤ n → 2 ≤ q →
    (q : ℝ) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((q : ℝ) ^ (2 * i) - 1)) / 2 < (q : ℝ) ^ (2 * n ^ 2 + n)) ∧
  (∀ n : ℕ, 1 ≤ n → (2 * (n : ℝ) ^ 2 + n ≤ 2.25 * (n : ℝ) ^ 2 ↔ 4 ≤ n))

/-! ## TEXT M, 2.8 -/

/-- "Untwisted groups: |T| < w^{dim G}, because |G_sc(w)| = w^N ∏(w^{d_i}-1) and
N + Σd_i = dim G." Here for any nonempty list of degrees `≥ 1`. -/
def M28_untwisted : Prop :=
  ∀ (w N : ℕ) (ds : List ℕ), 2 ≤ w → ds ≠ [] → (∀ d ∈ ds, 1 ≤ d) →
    (w : ℝ) ^ N * (ds.map fun d ↦ (w : ℝ) ^ d - 1).prod < (w : ℝ) ^ (N + ds.sum)

/-- "|PSU_n(w)| < w^{n^2-1}·e^{1/6} < w^{n^2}", `n ≥ 3`. -/
def M28_PSU : Prop :=
  ∀ w n : ℕ, 2 ≤ w → 3 ≤ n →
    (w : ℝ) ^ (n * (n - 1) / 2) * ∏ i ∈ Icc 2 n, ((w : ℝ) ^ i - (-1) ^ i) <
      (w : ℝ) ^ (n ^ 2 - 1) * exp (1 / 6) ∧
    (w : ℝ) ^ (n ^ 2 - 1) * exp (1 / 6) < (w : ℝ) ^ n ^ 2

/-- "|PΩ^-_{2n}(w)| < w^{n(2n-1)+1}", `n ≥ 4`. -/
def M28_POmegaMinus : Prop :=
  ∀ w n : ℕ, 2 ≤ w → 4 ≤ n →
    (w : ℝ) ^ (n * (n - 1)) * ((w : ℝ) ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), ((w : ℝ) ^ (2 * i) - 1) <
      (w : ℝ) ^ (n * (2 * n - 1) + 1)

/-- "|^2E_6(w)| < w^{79}, |^3D_4(w)| < w^{29}, |^2B_2(w)| < w^5, |^2G_2(w)| < w^7,
|^2F_4(w)| < w^{27}", here for every `w ≥ 2`. -/
def M28_exceptional : Prop :=
  ∀ w : ℕ, 2 ≤ w →
    (w : ℝ) ^ 36 * ((w : ℝ) ^ 12 - 1) * ((w : ℝ) ^ 9 + 1) * ((w : ℝ) ^ 8 - 1) *
      ((w : ℝ) ^ 6 - 1) * ((w : ℝ) ^ 5 + 1) * ((w : ℝ) ^ 2 - 1) < (w : ℝ) ^ 79 ∧
    (w : ℝ) ^ 12 * ((w : ℝ) ^ 8 + (w : ℝ) ^ 4 + 1) * ((w : ℝ) ^ 6 - 1) * ((w : ℝ) ^ 2 - 1) <
      (w : ℝ) ^ 29 ∧
    (w : ℝ) ^ 2 * ((w : ℝ) ^ 2 + 1) * ((w : ℝ) - 1) < (w : ℝ) ^ 5 ∧
    (w : ℝ) ^ 3 * ((w : ℝ) ^ 3 + 1) * ((w : ℝ) - 1) < (w : ℝ) ^ 7 ∧
    (w : ℝ) ^ 12 * ((w : ℝ) ^ 6 + 1) * ((w : ℝ) ^ 4 - 1) * ((w : ℝ) ^ 3 + 1) * ((w : ℝ) - 1) <
      (w : ℝ) ^ 27

/-- "D is the degree of |G_σ| as a polynomial in w": `n²-1`, `n(2n-1)`, 78, 28, 5, 7, 26. -/
def M28_degrees : Prop :=
  (∀ n : ℕ, 3 ≤ n → n * (n - 1) / 2 + ∑ i ∈ Icc 2 n, i = n ^ 2 - 1) ∧
  (∀ n : ℕ, 4 ≤ n → n * (n - 1) + n + ∑ i ∈ Icc 1 (n - 1), 2 * i = n * (2 * n - 1)) ∧
  36 + 12 + 9 + 8 + 6 + 5 + 2 = 78 ∧ 12 + 8 + 6 + 2 = 28 ∧ 2 + 2 + 1 = 5 ∧ 3 + 3 + 1 = 7 ∧
  12 + 6 + 4 + 3 + 1 = 26

/-- "The product of the factors greater than 1 is < 2 <= w": the individual bounds. -/
def M28_factors : Prop :=
  (∀ w n : ℕ, 2 ≤ w → ∏ j ∈ (Icc 3 n).filter Odd, (1 + 1 / (w : ℝ) ^ j) < exp (1 / 6)) ∧
  exp (1 / 6 : ℝ) < 2 ∧
  ∀ w : ℝ, 2 ≤ w →
    1 + 1 / w ^ 4 + 1 / w ^ 8 ≤ 1 + 1 / 16 + 1 / 256 ∧ (1 + 1 / w ^ 5) * (1 + 1 / w ^ 9) < 2 ∧
    (1 + 1 / w ^ 3) * (1 + 1 / w ^ 6) < 2 ∧ (∀ n : ℕ, 1 ≤ n → 1 + 1 / w ^ n < 2) ∧
    (1 + 1 / w ^ 2) * (1 - 1 / w) < 1 ∧ (1 + 1 / w ^ 3) * (1 - 1 / w) < 1

end Kourovka.Item3
