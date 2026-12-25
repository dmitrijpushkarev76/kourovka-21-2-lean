import KourovkaLean.Item3.Statements
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# `p`-parts of `W^i - 1` and the bounds of TEXT C, 5.3 (ii), (iii)
-/

namespace Kourovka.Item3

open Finset

theorem sq_le_three_pow (k : ℕ) : (k + 3) ^ 2 ≤ 3 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ 3]
    nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le k]

theorem sq_le_three_pow' {p : ℕ} (h : 3 ≤ p) : p ^ 2 ≤ 3 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  exact sq_le_three_pow k

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem pPart_pos (z : ℤ) : 0 < pPart p z := pow_pos hp.out.pos _

theorem pPart_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    pPart p (a * b) = pPart p a * pPart p b := by
  rw [pPart, padicValInt.mul ha hb, pow_add]; rfl

theorem pPart_dvd (z : ℤ) : (pPart p z : ℤ) ∣ z := by
  rw [pPart]; push_cast; exact padicValInt_dvd z

theorem pPart_le {z : ℤ} (hz : z ≠ 0) : pPart p z ≤ z.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natCast_dvd.1 (pPart_dvd z))

theorem pPart_eq_one {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : pPart p z = 1 := by
  have h1 := pPart_dvd (p := p) z
  by_contra h2
  refine h (dvd_trans ?_ h1)
  rw [pPart] at h2 ⊢
  push_cast
  exact dvd_pow_self _ fun h3 ↦ h2 (by rw [h3, pow_zero])

theorem pPart_one : pPart p 1 = 1 := pPart_eq_one fun h ↦
  hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

theorem pow_dvd_pPart {z : ℤ} (hz : z ≠ 0) {k : ℕ} (h : (p : ℤ) ^ k ∣ z) : p ^ k ≤ pPart p z :=
  Nat.pow_le_pow_right hp.out.pos (((padicValInt_dvd_iff k z).1 h).resolve_left hz)

theorem pPart_mono {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) : pPart p a ≤ pPart p b := by
  refine pow_dvd_pPart hb ?_
  have := (pPart_dvd (p := p) a).trans h
  rw [pPart] at this
  exact_mod_cast this

theorem pPart_natAbs (z : ℤ) : pPart p (z.natAbs : ℤ) = pPart p z := by
  rw [pPart, pPart, padicValInt, padicValInt, Int.natAbs_natCast]

theorem pPart_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (h : ∀ i ∈ s, f i ≠ 0) :
    pPart p (∏ i ∈ s, f i) = ∏ i ∈ s, pPart p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pPart_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, pPart_mul (h a (mem_insert_self _ _))
      (prod_ne_zero_iff.2 fun i hi ↦ h i (mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (mem_insert_of_mem hi)]

theorem emultiplicity_eq {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = padicValInt p z := by
  refine emultiplicity_eq_coe.2 ⟨padicValInt_dvd z, fun h ↦ ?_⟩
  have := ((padicValInt_dvd_iff _ z).1 h).resolve_left hz
  omega

/-- Lifting the exponent: `(x^n - 1)_p = (x-1)_p (n)_p`. -/
theorem pPart_lte (hp2 : p ≠ 2) {x : ℤ} (hx : (p : ℤ) ∣ x - 1) {n : ℕ} (hn : x ^ n - 1 ≠ 0) :
    pPart p (x ^ n - 1) = pPart p (x - 1) * pPart p n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hx1 : x - 1 ≠ 0 := by
    intro h
    have : x = 1 := by omega
    rw [this] at hn; simp at hn
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro h
    have h3 : (p : ℤ) ∣ 1 := by simpa using dvd_sub h hx
    exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)
  have h1 := Int.emultiplicity_pow_sub_pow hp.out (hp.out.odd_of_ne_two hp2) (x := x) (y := 1)
    hx hpx n
  rw [one_pow, emultiplicity_eq hn, emultiplicity_eq hx1, ← Int.natCast_emultiplicity,
    emultiplicity_eq (by exact_mod_cast hn0)] at h1
  have h2 : padicValInt p (x ^ n - 1) = padicValInt p (x - 1) + padicValInt p n := by
    exact_mod_cast h1
  rw [pPart, h2, pow_add]; rfl

theorem pow_sub_one_ne_zero {W : ℤ} (hW : 2 ≤ W.natAbs) {i : ℕ} (hi : i ≠ 0) : W ^ i - 1 ≠ 0 := by
  intro h
  have h1 : (W ^ i).natAbs = 1 := by rw [sub_eq_zero.1 h]; rfl
  rw [Int.natAbs_pow] at h1
  have := Nat.one_lt_pow hi (show 1 < W.natAbs by omega)
  omega

/-- The order of `W` modulo `p`. -/
noncomputable def ord (p : ℕ) (W : ℤ) : ℕ := orderOf (W : ZMod p)

theorem dvd_pow_sub_one_iff {W : ℤ} (i : ℕ) : (p : ℤ) ∣ W ^ i - 1 ↔ ord p W ∣ i := by
  rw [ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

theorem ord_pos {W : ℤ} (hW : ¬ (p : ℤ) ∣ W) : 0 < ord p W := by
  have h : (W : ZMod p) ≠ 0 := fun h ↦ hW ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  rw [ord, orderOf_pos_iff]
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨p - 1, Nat.sub_pos_of_lt hp.out.one_lt,
    ZMod.pow_card_sub_one_eq_one h⟩

/-- `(W^i - 1)_p` in terms of the order `e` of `W`. -/
theorem pPart_pow_sub_one (hp2 : p ≠ 2) {W : ℤ} (hW : 2 ≤ W.natAbs) {i : ℕ} (hi : i ≠ 0) :
    pPart p (W ^ i - 1) =
      if ord p W ∣ i then pPart p (W ^ ord p W - 1) * pPart p ((i / ord p W : ℕ) : ℤ) else 1 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have he : ord p W ≠ 0 := by rintro h0; rw [h0, zero_mul] at hi; exact hi rfl
    rw [Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero he), pow_mul]
    refine pPart_lte hp2 ((dvd_pow_sub_one_iff _).2 dvd_rfl) ?_
    rw [← pow_mul]
    exact pow_sub_one_ne_zero hW hi
  · exact pPart_eq_one fun h1 ↦ h ((dvd_pow_sub_one_iff i).1 h1)

/-- `∏_{i ≤ m} (W^i - 1)_p = ((W^e - 1)_p)^c (c!)_p`, `c = ⌊m/e⌋`. -/
theorem prod_pPart (hp2 : p ≠ 2) {W : ℤ} (hW : 2 ≤ W.natAbs) (hpW : ¬ (p : ℤ) ∣ W) (m : ℕ) :
    ∏ i ∈ Icc 1 m, pPart p (W ^ i - 1) =
      pPart p (W ^ ord p W - 1) ^ (m / ord p W) * pPart p ((m / ord p W).factorial : ℤ) := by
  have he := ord_pos hpW
  induction m with
  | zero => simp [pPart_one]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih, pPart_pow_sub_one hp2 hW (i := m + 1) (by omega)]
    split_ifs with h
    · have h1 : (m + 1) / ord p W = m / ord p W + 1 := Nat.succ_div_of_dvd h
      rw [h1, Nat.factorial_succ, Nat.cast_mul, pPart_mul (by positivity) (by positivity), pow_succ]
      ring
    · rw [Nat.succ_div_of_not_dvd h, mul_one]

theorem factorial_val (c : ℕ) (hc : 1 ≤ c) :
    padicValNat p c.factorial * (p - 1) ≤ c - 1 := by
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := c) hp.out
  rw [← Nat.padicValNat_def] at h1
  have h2 : 1 ≤ (p.digits c).sum := by
    by_contra h
    have h3 : (p.digits c).sum = 0 := by omega
    have h4 := Nat.ofDigits_digits p c
    have h5 : ∀ x ∈ p.digits c, x = 0 := fun x hx ↦
      Nat.eq_zero_of_le_zero (h3 ▸ List.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx)
    have h6 : p.digits c = [] := by
      by_contra h7
      have h8 := Nat.getLast_digit_ne_zero p (show c ≠ 0 by omega)
      exact h8 (h5 _ (List.getLast_mem _))
    rw [h6] at h4
    simp at h4
    omega
  rw [mul_comm, h1]
  omega

/-- `(c!)_p² ≤ 3^(c-1)`. -/
theorem factorial_sq (hp2 : p ≠ 2) (c : ℕ) :
    pPart p (c.factorial : ℤ) ^ 2 ≤ 3 ^ (c - 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [pPart_one]
  have h1 := factorial_val (p := p) c hc
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  -- `p² ≤ 3^(p-1)`
  have h4 := sq_le_three_pow' h3
  rw [pPart, padicValInt.of_nat, ← Nat.padicValNat_def, ← pow_mul, mul_comm, pow_mul]
  calc (p ^ 2) ^ padicValNat p c.factorial ≤ (3 ^ (p - 1)) ^ padicValNat p c.factorial :=
        Nat.pow_le_pow_left h4 _
    _ = 3 ^ (padicValNat p c.factorial * (p - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by norm_num) h1

theorem factorial_small (c : ℕ) (hc : c ≤ 2) (hp2 : p ≠ 2) : pPart p (c.factorial : ℤ) = 1 := by
  refine pPart_eq_one fun h ↦ ?_
  have h1 : p ∣ c.factorial := by exact_mod_cast h
  have h2 := (Nat.Prime.dvd_factorial hp.out).1 h1
  have := hp.out.two_le
  omega

/-- From a bound on squares to a bound with `3^{ℓ/2}`. -/
theorem real_of_sq {N a k : ℕ} (h : N ^ 2 ≤ a ^ 2 * 3 ^ k) : (N : ℝ) ≤ a * 3 ^ ((k : ℝ) / 2) := by
  have h1 : (3 : ℝ) ^ ((k : ℝ) / 2) * 3 ^ ((k : ℝ) / 2) = 3 ^ k := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  have h2 : ((N : ℝ)) ^ 2 ≤ (a * 3 ^ ((k : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, sq ((3 : ℝ) ^ _), h1]
    exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

end

theorem powerBounds : PowerBounds := by
  constructor
  · intro w e he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      calc w ^ (k + 1 + 1) + 1 ≤ (w ^ (k + 1) + 1) * (w + 1) := by
            rw [pow_succ w (k + 1)]; nlinarith [Nat.zero_le (w ^ (k + 1)), Nat.zero_le w]
        _ ≤ (w + 1) ^ (k + 1) * (w + 1) := Nat.mul_le_mul_right _ this
        _ = _ := (pow_succ _ _).symm
  · intro w e hw he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
    induction k with
    | zero =>
      simp only [Nat.zero_add, show v + 2 - 1 = v + 1 by omega, show 3 - 1 = 2 by rfl]
      nlinarith [Nat.zero_le v, Nat.zero_le (v ^ 2)]
    | succ k ih =>
      have := ih (by omega)
      have e : k + 1 + 3 - 1 = (k + 3 - 1) + 1 := by omega
      rw [e, pow_succ (v + 2 + 1), ← mul_assoc]
      refine le_trans ?_ (Nat.mul_le_mul_right _ this)
      rw [show k + 1 + 3 = (k + 3) + 1 by ring, pow_succ (v + 2)]
      nlinarith [Nat.zero_le ((v + 2) ^ (k + 3)), Nat.zero_le v]

theorem factorialPart : FactorialPart := by
  intro p c hp hp2 hc
  have := Fact.mk hp
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    linarith
  have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  constructor
  · rw [pPart, padicValInt.of_nat, ← Nat.padicValNat_def]
    push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
    rw [le_div_iff₀ hp1]
    have h1 := factorial_val (p := p) c hc
    have h2 : ((padicValNat p c.factorial * (p - 1) : ℕ) : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub hc, Nat.cast_one] at h2
  · -- `p^(1/(p-1)) ≤ 3^(1/2)`
    have h4 := sq_le_three_pow' h3
    have h5 : (p : ℝ) ≤ 3 ^ (((p : ℝ) - 1) / 2) := by
      have := real_of_sq (N := p) (a := 1) (k := p - 1) (by simpa using h4)
      rwa [Nat.cast_one, one_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
    calc (p : ℝ) ^ (((c : ℝ) - 1) / ((p : ℝ) - 1))
        ≤ (3 ^ (((p : ℝ) - 1) / 2)) ^ (((c : ℝ) - 1) / ((p : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) h5 (by positivity)
      _ = 3 ^ (((c : ℝ) - 1) / 2) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; field_simp

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem natAbs_eq {w : ℕ} {W : ℤ} (h : W = w ∨ W = -w) : W.natAbs = w := by
  rcases h with rfl | rfl <;> simp

omit hp in
theorem not_dvd_W {w : ℕ} {W : ℤ} (h : W = w ∨ W = -w) (hpw : ¬ p ∣ w) : ¬ (p : ℤ) ∣ W := by
  rcases h with rfl | rfl
  · exact_mod_cast hpw
  · rw [dvd_neg]; exact_mod_cast hpw

theorem natAbs_pow_sub_one_le {w : ℕ} {W : ℤ} (h : W.natAbs = w) (e : ℕ) :
    (W ^ e - 1).natAbs ≤ w ^ e + 1 := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_pow, h]; rfl

/-- For `e = ord_p(W) ≥ 2`: `(W^e - 1)_p ≤ (w+1)^{e-1}`. This contains the cases `e = 2` and `e ≥ 3`
of the source. -/
theorem pPart_ord_le {w : ℕ} (hw : 2 ≤ w) {W : ℤ} (hW : W.natAbs = w) (he : 2 ≤ ord p W) :
    pPart p (W ^ ord p W - 1) ≤ (w + 1) ^ (ord p W - 1) := by
  have hW1 : ¬ (p : ℤ) ∣ W - 1 := by
    intro h
    have := (dvd_pow_sub_one_iff (p := p) (W := W) 1).1 (by simpa using h)
    have := Nat.dvd_one.1 this
    omega
  have hne := pow_sub_one_ne_zero (W := W) (by omega) (i := ord p W) (by omega)
  -- the `p`-part times `|W - 1|` divides `|W^e - 1|`
  have h1 : pPart p (W ^ ord p W - 1) * (W - 1).natAbs ≤ (W ^ ord p W - 1).natAbs := by
    refine Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
      (Int.natCast_dvd.1 (pPart_dvd _)) (Int.natAbs_dvd_natAbs.2 (sub_one_dvd_pow_sub_one W _)))
    rw [pPart]
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h ↦ hW1 ?_)
    exact Int.natCast_dvd.2 h
  rcases eq_or_lt_of_le he with h2 | h3
  · rw [← h2] at h1 ⊢
    have h3 : (W ^ 2 - 1).natAbs = (W + 1).natAbs * (W - 1).natAbs := by
      rw [← Int.natAbs_mul]; congr 1; ring
    rw [h3] at h1
    have h4 : 0 < (W - 1).natAbs := by omega
    have h5 := Nat.le_of_mul_le_mul_right h1 h4
    simp only [show 2 - 1 = 1 by rfl, pow_one]
    omega
  · have h4 := h1.trans (natAbs_pow_sub_one_le hW _)
    have h5 := h4.trans (powerBounds.2 w _ hw h3)
    have h6 : w - 1 ≤ (W - 1).natAbs := by omega
    have h7 : (w - 1) * pPart p (W ^ ord p W - 1) ≤ (w - 1) * (w + 1) ^ (ord p W - 1) := by
      refine le_trans ?_ h5
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ h6
    exact Nat.le_of_mul_le_mul_left h7 (by omega)

end

theorem boundA : BoundA := by
  intro p w ℓ W hp hp2 hw hpw hWw hℓ
  have := Fact.mk hp
  have hW := natAbs_eq hWw
  have hpW := not_dvd_W hWw hpw
  have hW2 : 2 ≤ W.natAbs := by omega
  have hne : ∀ i ∈ Icc 2 (ℓ + 1), W ^ i - 1 ≠ 0 := fun i hi ↦
    pow_sub_one_ne_zero hW2 (by have := mem_Icc.1 hi; omega)
  have he := ord_pos hpW
  -- the product from 1
  have h1 : pPart p (W ^ 1 - 1) * ∏ i ∈ Icc 2 (ℓ + 1), pPart p (W ^ i - 1) =
      pPart p (W ^ ord p W - 1) ^ ((ℓ + 1) / ord p W) *
        pPart p (((ℓ + 1) / ord p W).factorial : ℤ) := by
    rw [← prod_pPart hp2 hW2 hpW, ← Finset.mul_prod_Ioc_eq_prod_Icc (a := 1) (by omega)]
    congr 2
  rw [pPart_prod _ _ hne]
  have key : ∃ q c : ℕ, ∏ i ∈ Icc 2 (ℓ + 1), pPart p (W ^ i - 1) = q * pPart p (c.factorial : ℤ) ∧
      q ≤ (w + 1) ^ ℓ ∧ c ≤ ℓ + 1 ∧ (c ≤ 4 ∧ (c = 4 ∨ c ≤ 2) ∨ ℓ ≠ 3) := by
    rcases Nat.lt_or_ge 1 (ord p W) with h2 | h2
    · refine ⟨pPart p (W ^ ord p W - 1) ^ ((ℓ + 1) / ord p W), (ℓ + 1) / ord p W, ?_, ?_,
        Nat.div_le_self _ _, ?_⟩
      · rw [← h1, pPart_eq_one (z := W ^ 1 - 1), one_mul]
        intro h
        have := Nat.dvd_one.1 ((dvd_pow_sub_one_iff 1).1 h)
        omega
      · refine (Nat.pow_le_pow_left (pPart_ord_le hw hW h2) _).trans ?_
        rw [← pow_mul]
        refine Nat.pow_le_pow_right (by omega) ?_
        obtain ⟨e, he'⟩ : ∃ e, ord p W = e + 1 := ⟨ord p W - 1, by omega⟩
        rw [he'] at h2 ⊢
        have h3 := Nat.div_mul_le_self (ℓ + 1) (e + 1)
        simp only [Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos ((ℓ + 1) / (e + 1)) with h4 | h4
        · rw [h4]; omega
        · nlinarith
      · by_cases hl : ℓ = 3
        · left
          subst hl
          have : (3 + 1) / ord p W ≤ 2 := Nat.div_le_of_le_mul (by omega)
          exact ⟨by omega, .inr this⟩
        · exact .inr hl
    · have h3 : ord p W = 1 := by omega
      rw [h3, Nat.div_one, pow_one, pow_succ', mul_assoc] at h1
      refine ⟨pPart p (W - 1) ^ ℓ, ℓ + 1, Nat.eq_of_mul_eq_mul_left (pPart_pos _) h1, ?_, le_rfl,
        by omega⟩
      refine Nat.pow_le_pow_left ((pPart_le (by omega)).trans ?_) _
      omega
  obtain ⟨q, c, h2, h3, h4, h5⟩ := key
  rw [h2]
  constructor
  · have h6 := factorial_sq (p := p) hp2 c
    have h7 : (q * pPart p (c.factorial : ℤ)) ^ 2 ≤ ((w + 1) ^ ℓ) ^ 2 * 3 ^ ℓ := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h3 2)
        (h6.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := real_of_sq h7
    push_cast at this ⊢
    exact this
  · rintro rfl
    refine Nat.mul_le_mul h3 ?_
    rcases h5 with ⟨-, rfl | h6⟩ | h6
    · -- `(4!)_p ≤ 3`
      have h7 := factorial_sq (p := p) hp2 4
      rw [show 3 ^ (4 - 1) = 27 by norm_num] at h7
      have h8 : pPart p ((Nat.factorial 4 : ℕ) : ℤ) ∣ 24 := by
        have := pPart_dvd (p := p) ((Nat.factorial 4 : ℕ) : ℤ)
        exact_mod_cast this
      have h9 : pPart p ((Nat.factorial 4 : ℕ) : ℤ) ≤ 5 := by
        by_contra h
        have : 6 ≤ pPart p ((Nat.factorial 4 : ℕ) : ℤ) := by omega
        nlinarith
      have h10 : Odd (pPart p ((Nat.factorial 4 : ℕ) : ℤ)) := (hp.odd_of_ne_two hp2).pow
      generalize pPart p ((Nat.factorial 4 : ℕ) : ℤ) = x at *
      interval_cases x <;> first | omega | (revert h10; decide)
    · rw [factorial_small c h6 hp2]; norm_num
    · exact absurd rfl h6

end Kourovka.Item3
