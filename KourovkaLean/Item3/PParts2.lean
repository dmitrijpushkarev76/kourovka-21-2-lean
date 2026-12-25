import KourovkaLean.Item3.PParts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# TEXT C, 5.3 (ii), (iii): types B, C, D and the exceptional types except ³D₄, ²F₄
-/

namespace Kourovka.Item3

open Finset

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem not_dvd_two (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (by exact_mod_cast h))

/-- For `e = ord_p(w²)`: `(w^{2e} - 1)_p ≤ (w+1)^e`, "since p is odd". -/
theorem pPart_sq_ord_le (hp2 : p ≠ 2) {w : ℕ} (hw : 2 ≤ w) {e : ℕ} (he : 1 ≤ e) :
    pPart p (((w : ℤ) ^ 2) ^ e - 1) ≤ (w + 1) ^ e := by
  have hwe : (2 : ℤ) ≤ (w : ℤ) ^ e := by
    have : 2 ≤ w ^ e := hw.trans (Nat.le_self_pow (by omega) w)
    exact_mod_cast this
  have h1 : ((w : ℤ) ^ 2) ^ e - 1 = ((w : ℤ) ^ e - 1) * ((w : ℤ) ^ e + 1) := by
    rw [← pow_mul, mul_comm 2 e, pow_mul]; ring
  have h2 := powerBounds.1 w e he
  rw [h1, pPart_mul (by omega) (by omega)]
  refine le_trans ?_ h2
  by_cases h : (p : ℤ) ∣ (w : ℤ) ^ e - 1
  · rw [pPart_eq_one (z := (w : ℤ) ^ e + 1) fun h3 ↦ not_dvd_two (p := p) hp2 (by
      have := dvd_sub h3 h; ring_nf at this; exact this), mul_one]
    refine (pPart_le (by omega)).trans ?_
    zify
    rw [abs_of_nonneg (by omega)]
    omega
  · rw [pPart_eq_one h, one_mul]
    refine (pPart_le (by omega)).trans ?_
    zify
    rw [abs_of_nonneg (by omega)]

end

theorem boundB_aux (p w ℓ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hw : 2 ≤ w) (hpw : ¬ p ∣ w) :
    ∃ q c : ℕ, pPart p (∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1)) = q * pPart p (c.factorial : ℤ) ∧
      q ≤ (w + 1) ^ ℓ ∧ c ≤ ℓ := by
  have := Fact.mk hp
  have hW2 : 2 ≤ ((w : ℤ) ^ 2).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]; nlinarith
  have hpW : ¬ (p : ℤ) ∣ (w : ℤ) ^ 2 := fun h ↦ hpw (by
    have := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h
    exact_mod_cast this)
  have he := ord_pos hpW
  have h1 := prod_pPart hp2 hW2 hpW ℓ
  refine ⟨pPart p (((w : ℤ) ^ 2) ^ ord p ((w : ℤ) ^ 2) - 1) ^ (ℓ / ord p ((w : ℤ) ^ 2)),
    ℓ / ord p ((w : ℤ) ^ 2), ?_, ?_, Nat.div_le_self _ _⟩
  · rw [← h1, pPart_prod]
    · exact prod_congr rfl fun i _ ↦ by rw [pow_mul]
    · intro i hi
      rw [pow_mul]
      exact pow_sub_one_ne_zero hW2 (by have := mem_Icc.1 hi; omega)
  · refine (Nat.pow_le_pow_left (pPart_sq_ord_le hp2 hw he) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)

theorem boundB_real (p w ℓ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hw : 2 ≤ w) (hpw : ¬ p ∣ w) :
    (pPart p (∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1)) : ℝ) ≤
      ((w : ℝ) + 1) ^ ℓ * 3 ^ (ℓ / 2 : ℝ) := by
  have := Fact.mk hp
  obtain ⟨q, c, h1, h2, h3⟩ := boundB_aux p w ℓ hp hp2 hw hpw
  have h7 : (q * pPart p (c.factorial : ℤ)) ^ 2 ≤ ((w + 1) ^ ℓ) ^ 2 * 3 ^ ℓ := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h2 2)
      ((factorial_sq hp2 c).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have := real_of_sq h7
  rw [h1]
  push_cast at this ⊢
  exact this

theorem boundB : BoundB := by
  intro p w ℓ hp hp2 hw hpw _
  refine ⟨boundB_real p w ℓ hp hp2 hw hpw, ?_⟩
  rintro rfl
  have := Fact.mk hp
  obtain ⟨q, c, h1, h2, h3⟩ := boundB_aux p w 2 hp hp2 hw hpw
  rw [h1, factorial_small c h3 hp2, mul_one]
  exact h2

theorem boundD : BoundD := by
  intro p w ℓ ε hp hp2 hw hpw hℓ hε
  have := Fact.mk hp
  have hW2 : 2 ≤ (w : ℤ).natAbs := by simpa using hw
  have hne : ∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1) ≠ 0 := prod_ne_zero_iff.2 fun i hi ↦
    pow_sub_one_ne_zero hW2 (by have := mem_Icc.1 hi; omega)
  refine le_trans ?_ (boundB_real p w ℓ hp hp2 hw hpw)
  have h1 : pPart p ((∏ i ∈ Icc 1 (ℓ - 1), ((w : ℤ) ^ (2 * i) - 1)) * ((w : ℤ) ^ ℓ - ε)) ≤
      pPart p (∏ i ∈ Icc 1 ℓ, ((w : ℤ) ^ (2 * i) - 1)) := by
    refine pPart_mono ?_ hne
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    rw [prod_Icc_succ_top (by omega), Nat.add_sub_cancel]
    refine mul_dvd_mul_left _ ⟨(w : ℤ) ^ (k + 1) + ε, ?_⟩
    have h2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [mul_comm 2, pow_mul]
    linear_combination h2
  exact_mod_cast h1

theorem rankTwoB : RankTwoB := by
  intro p w W hp hp2 hw hpw hWw
  have := Fact.mk hp
  have hW := natAbs_eq hWw
  have hpW := not_dvd_W hWw hpw
  have hW2 : 2 ≤ W.natAbs := by omega
  have h1 : W - 1 ≠ 0 := by omega
  have h2 : W + 1 ≠ 0 := by omega
  have h3 : W ^ 2 + W + 1 ≠ 0 := by nlinarith [sq_nonneg (W + 1), sq_nonneg W]
  have hB : pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) =
      pPart p (W - 1) ^ 2 * pPart p (W + 1) * pPart p (W ^ 2 + W + 1) := by
    rw [show (W ^ 2 - 1) * (W ^ 3 - 1) = (W - 1) * (W - 1) * (W + 1) * (W ^ 2 + W + 1) by ring,
      pPart_mul (by positivity) h3, pPart_mul (by positivity) h2, pPart_mul h1 h1]
    ring
  have d2 := not_dvd_two (p := p) hp2
  have c1 : (p : ℤ) ∣ W - 1 → ¬ (p : ℤ) ∣ W + 1 := fun h h' ↦ d2 (by
    have := dvd_sub h' h; ring_nf at this; exact this)
  have c2 : (p : ℤ) ∣ W + 1 → ¬ (p : ℤ) ∣ W ^ 2 + W + 1 := fun h h' ↦ by
    have h4 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h' (h.mul_left W); ring_nf at this; exact this
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h4)
  have p1 : (p : ℤ) ∣ W - 1 →
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W - 1) ^ 2 * pPart p 3 := by
    intro h
    have h4 := pPart_lte hp2 h (n := 3) (pow_sub_one_ne_zero hW2 (by norm_num))
    rw [show W ^ 3 - 1 = (W - 1) * (W ^ 2 + W + 1) by ring, pPart_mul h1 h3] at h4
    rw [hB, pPart_eq_one (c1 h), mul_one, Nat.eq_of_mul_eq_mul_left (pPart_pos _) h4]
    rfl
  have p2 : (p : ℤ) ∣ W + 1 → pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W + 1) := by
    intro h
    rw [hB, pPart_eq_one fun h' ↦ c1 h' h, pPart_eq_one (c2 h)]; ring
  have p3 : (p : ℤ) ∣ W ^ 2 + W + 1 → ¬ (p : ℤ) ∣ W - 1 → p ≠ 3 ∧
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = pPart p (W ^ 2 + W + 1) := by
    intro h h'
    constructor
    · rintro rfl
      refine h' ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := 2) ?_)
      have := dvd_sub h (dvd_mul_right (((3 : ℕ) : ℤ)) W)
      push_cast at this ⊢
      ring_nf at this ⊢
      convert this using 1
    · rw [hB, pPart_eq_one h', pPart_eq_one fun h4 ↦ c2 h4 h]; ring
  have p4 : ¬ (p : ℤ) ∣ W - 1 → ¬ (p : ℤ) ∣ W + 1 → ¬ (p : ℤ) ∣ W ^ 2 + W + 1 →
      pPart p ((W ^ 2 - 1) * (W ^ 3 - 1)) = 1 := by
    intro h h' h''
    rw [hB, pPart_eq_one h, pPart_eq_one h', pPart_eq_one h'']; norm_num
  refine ⟨p1, p2, p3, p4, fun k k1 k2 k3 ↦ ?_⟩
  have hk : p ^ k ≤ p ^ (2 * k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  by_cases h : (p : ℤ) ∣ W - 1
  · rw [p1 h, pow_succ p (2 * k), mul_comm 2 k, pow_mul]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left k1 2) ?_
    by_cases h4 : (p : ℤ) ∣ 3
    · have h5 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast h4)
      refine (pPart_le (by norm_num)).trans ?_
      rw [h5]; rfl
    · rw [pPart_eq_one h4]; exact hp.one_le
  by_cases h' : (p : ℤ) ∣ W + 1
  · rw [p2 h']; exact k2.trans hk
  by_cases h'' : (p : ℤ) ∣ W ^ 2 + W + 1
  · rw [(p3 h'' h).2]; exact (k3 (p3 h'' h).1).trans hk
  · rw [p4 h h' h'']; exact Nat.one_le_pow _ _ hp.pos

/-! ### Cyclotomic polynomials -/

open Polynomial in
/-- `|Φ_e(W)| ≤ (|W|+1)^{φ(e)}` for every integer `W`. -/
theorem cyclotomic_bound (W : ℤ) {e : ℕ} (he : 1 ≤ e) :
    ((cyclotomic e ℤ).eval W).natAbs ≤ (W.natAbs + 1) ^ e.totient := by
  have hprim := Complex.isPrimitiveRoot_exp e (by omega)
  have h1 : (((cyclotomic e ℤ).eval W : ℤ) : ℂ) =
      ∏ μ ∈ primitiveRoots e ℂ, ((W : ℂ) - μ) := by
    have h2 := eval_intCast_map (Int.castRingHom ℂ) (cyclotomic e ℤ) W
    rw [map_cyclotomic_int, cyclotomic_eq_prod_X_sub_primitiveRoots hprim, eval_prod] at h2
    simpa using h2.symm
  have h2 : ‖(((cyclotomic e ℤ).eval W : ℤ) : ℂ)‖ ≤ ((W.natAbs : ℝ) + 1) ^ e.totient := by
    rw [h1, norm_prod, ← Complex.card_primitiveRoots, ← prod_const]
    gcongr with μ hμ
    have h3 : ‖μ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      ((mem_primitiveRoots he).1 hμ).pow_eq_one (by omega)
    refine (norm_sub_le _ _).trans ?_
    rw [h3, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)] at h2
  exact_mod_cast h2

section

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
/-- For `e = ord_p(W)`: `(W^e - 1)_p` divides `Φ_e(W)`, so it is at most `|Φ_e(W)|`. -/
theorem pPart_le_cyclotomic {W : ℤ} (hW : 2 ≤ W.natAbs) (hpW : ¬ (p : ℤ) ∣ W) :
    pPart p (W ^ ord p W - 1) ≤ ((cyclotomic (ord p W) ℤ).eval W).natAbs := by
  have he := ord_pos hpW
  have hne := pow_sub_one_ne_zero hW he.ne'
  have h1 : W ^ ord p W - 1 = ∏ d ∈ (ord p W).divisors, (cyclotomic d ℤ).eval W := by
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one he]; simp
  have hne' : ∀ d ∈ (ord p W).divisors, (cyclotomic d ℤ).eval W ≠ 0 := by
    rw [h1] at hne
    exact prod_ne_zero_iff.1 hne
  have h2 : pPart p (W ^ ord p W - 1) = pPart p ((cyclotomic (ord p W) ℤ).eval W) := by
    rw [h1, pPart_prod _ _ hne']
    refine prod_eq_single_of_mem _ (Nat.mem_divisors_self _ he.ne') fun d hd hde ↦ ?_
    refine pPart_eq_one fun h ↦ hde ?_
    have h3 : (p : ℤ) ∣ W ^ d - 1 := by
      refine h.trans ?_
      have := map_dvd (evalRingHom W) (cyclotomic.dvd_X_pow_sub_one d ℤ)
      simpa using this
    exact Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hd) ((dvd_pow_sub_one_iff d).1 h3)
  rw [h2]
  exact pPart_le (hne' _ (Nat.mem_divisors_self _ he.ne'))

theorem pPart_ord_le' {W : ℤ} (hW : 2 ≤ W.natAbs) (hpW : ¬ (p : ℤ) ∣ W) :
    pPart p (W ^ ord p W - 1) ≤ (W.natAbs + 1) ^ (ord p W).totient :=
  (pPart_le_cyclotomic hW hpW).trans (cyclotomic_bound W (ord_pos hpW))

theorem pPart_self : pPart p (p : ℤ) = p := by
  have h1 := pPart_le (p := p) (z := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
  have h2 := pow_dvd_pPart (p := p) (z := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero) (k := 1)
    (by simp)
  rw [pow_one] at h2
  exact le_antisymm (by simpa using h1) h2

end

/-- A computable `p`-part, correct for `0 < n < p⁴`. -/
def pp (p n : ℕ) : ℕ :=
  if n % p ≠ 0 then 1 else if n / p % p ≠ 0 then p else if n / p / p % p ≠ 0 then p ^ 2 else p ^ 3

theorem pPart_eq_pp {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n < p ^ 4) :
    pPart p (n : ℤ) = pp p n := by
  have := Fact.mk hp
  have step : ∀ n : ℕ, 0 < n → n % p = 0 → pPart p (n : ℤ) = p * pPart p ((n / p : ℕ) : ℤ) ∧
      0 < n / p ∧ n = p * (n / p) := by
    intro n hn h0
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    rw [Nat.mul_div_cancel_left m hp.pos, Nat.cast_mul,
      pPart_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hm.ne'), pPart_self]
    exact ⟨rfl, hm, rfl⟩
  have base : ∀ n : ℕ, n % p ≠ 0 → pPart p (n : ℤ) = 1 := fun n h0 ↦
    pPart_eq_one fun h1 ↦ h0 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h1))
  rw [pp]
  split_ifs with h1 h2 h3
  · exact base n h1
  · obtain ⟨e, -, -⟩ := step n hn (by omega)
    rw [e, base _ h2, mul_one]
  · obtain ⟨e, h4, -⟩ := step n hn (by omega)
    obtain ⟨e', -, -⟩ := step _ h4 (by omega)
    rw [e, e', base _ h3]; ring
  · obtain ⟨e, h4, k1⟩ := step n hn (by omega)
    obtain ⟨e', h5, k2⟩ := step _ h4 (by omega)
    obtain ⟨e'', h6, k3⟩ := step _ h5 (by omega)
    have h7 : n / p / p / p < p := by
      by_contra h8
      have h9 : p ^ 4 ≤ n := by
        rw [k1, k2, k3]
        calc p ^ 4 = p * (p * (p * p)) := by ring
          _ ≤ _ := by gcongr; omega
      omega
    rw [e, e', e'', base _ (by rw [Nat.mod_eq_of_lt h7]; omega)]; ring

theorem exc_degrees : ∀ T ∈ excTypes, ∀ d ∈ T.degrees, 0 < d ∧ d ≤ 30 := by decide

theorem exc_count : ∀ T ∈ excTypes, ∀ e < 31, 0 < e →
    (T.degrees.filter fun d ↦ e ∣ d).length * e.totient ≤ T.rank := by decide +kernel

theorem exc_extra : ∀ T ∈ excTypes, ∀ e < 31, 0 < e →
    ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29],
      (((T.degrees.filter fun d ↦ e ∣ d).map fun d ↦ pp p (d / e)).prod) ^ 3 ≤
        3 ^ (2 * T.rank) := by decide +kernel

theorem prime_lt_31 : ∀ p < 31, p.Prime → p ≠ 2 → p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29] := by
  decide +kernel

theorem pPart_list {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {W : ℤ} (hW : 2 ≤ W.natAbs)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (ds.map fun d ↦ W ^ d - 1).prod ≠ 0 ∧
    pPart p (ds.map fun d ↦ W ^ d - 1).prod =
      pPart p (W ^ ord p W - 1) ^ (ds.filter fun d ↦ ord p W ∣ d).length *
        ((ds.filter fun d ↦ ord p W ∣ d).map fun d ↦ pPart p ((d / ord p W : ℕ) : ℤ)).prod := by
  induction ds with
  | nil => simp [pPart_one]
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := ih fun d hd ↦ hds d (List.mem_cons_of_mem _ hd)
    have hd0 := pow_sub_one_ne_zero hW (hds d List.mem_cons_self).ne'
    rw [List.map_cons, List.prod_cons]
    refine ⟨mul_ne_zero hd0 h1, ?_⟩
    rw [pPart_mul hd0 h1, h2, pPart_pow_sub_one hp2 hW (hds d List.mem_cons_self).ne']
    by_cases h : ord p W ∣ d
    · simp only [h, ite_true, List.filter_cons, decide_true, List.length_cons, List.map_cons,
        List.prod_cons, pow_succ]
      ring
    · simp [h]

theorem real_of_cube {N a k : ℕ} (h : N ^ 3 ≤ a ^ 3 * 3 ^ k) :
    (N : ℝ) ≤ a * 3 ^ ((k : ℝ) / 3) := by
  have h1 : ((3 : ℝ) ^ ((k : ℝ) / 3)) ^ 3 = 3 ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
  have h2 : ((N : ℝ)) ^ 3 ≤ (a * 3 ^ ((k : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, h1]
    exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).1 h2

theorem boundExc : BoundExc := by
  constructor
  · intro w e _ he
    have h1 := cyclotomic_bound (w : ℤ) he
    rw [Int.natAbs_natCast] at h1
    refine Int.le_natAbs.trans ?_
    exact_mod_cast h1
  · intro p w W hp hp2 hw hpw T hT hWT
    have := Fact.mk hp
    have hWw : W = w ∨ W = -w := hWT.imp id And.left
    have hW := natAbs_eq hWw
    have hpW := not_dvd_W hWw hpw
    have hW2 : 2 ≤ W.natAbs := by omega
    have he := ord_pos hpW
    have hds := exc_degrees T hT
    obtain ⟨-, h1⟩ := pPart_list hp2 hW2 T.degrees fun d hd ↦ (hds d hd).1
    set e := ord p W with hedef
    set fs := T.degrees.filter fun d ↦ e ∣ d with hfs
    have hq := pPart_ord_le' hW2 hpW
    rw [← hedef, hW] at hq
    -- both factors
    have h2 : pPart p (W ^ e - 1) ^ fs.length ≤ (w + 1) ^ T.rank ∧
        ((fs.map fun d ↦ pPart p ((d / e : ℕ) : ℤ)).prod) ^ 3 ≤ 3 ^ (2 * T.rank) := by
      by_cases he31 : e < 31
      · constructor
        · refine (Nat.pow_le_pow_left hq _).trans ?_
          rw [← pow_mul]
          refine Nat.pow_le_pow_right (by omega) ?_
          rw [mul_comm]
          exact exc_count T hT e he31 he
        · have hmem : ∀ d ∈ fs, 0 < d / e ∧ d / e ≤ 30 := by
            intro d hd
            obtain ⟨hd1, hd2⟩ := List.mem_filter.1 hd
            obtain ⟨k1, k2⟩ := hds d hd1
            exact ⟨Nat.div_pos (Nat.le_of_dvd k1 (by simpa using hd2)) he,
              (Nat.div_le_self _ _).trans k2⟩
          by_cases hp31 : p < 31
          · have h3 : (fs.map fun d ↦ pPart p ((d / e : ℕ) : ℤ)) =
                fs.map fun d ↦ pp p (d / e) := by
              refine List.map_congr_left fun d hd ↦ pPart_eq_pp hp (hmem d hd).1 ?_
              have h4 : 3 ≤ p := by have := hp.two_le; omega
              have h5 : 3 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left h4 4
              have := (hmem d hd).2
              omega
            rw [h3]
            exact exc_extra T hT e he31 he p (prime_lt_31 p hp31 hp hp2)
          · have h3 : (fs.map fun d ↦ pPart p ((d / e : ℕ) : ℤ)) = fs.map fun _ ↦ 1 := by
              refine List.map_congr_left fun d hd ↦ pPart_eq_one fun h ↦ ?_
              have h4 := Nat.le_of_dvd (hmem d hd).1 (by exact_mod_cast h)
              have := (hmem d hd).2
              omega
            rw [h3]
            simp only [List.map_const', List.prod_replicate, one_pow]
            exact Nat.one_le_pow _ _ (by norm_num)
      · have h3 : fs = [] := by
          rw [hfs, List.filter_eq_nil_iff]
          intro d hd h
          have := Nat.le_of_dvd (hds d hd).1 (by simpa using h)
          have := (hds d hd).2
          omega
        rw [h3]
        simp only [List.length_nil, pow_zero, List.map_nil, List.prod_nil, one_pow]
        exact ⟨Nat.one_le_pow _ _ (by omega), Nat.one_le_pow _ _ (by norm_num)⟩
    rw [h1]
    have h3 : (pPart p (W ^ e - 1) ^ fs.length *
        (fs.map fun d ↦ pPart p ((d / e : ℕ) : ℤ)).prod) ^ 3 ≤
        ((w + 1) ^ T.rank) ^ 3 * 3 ^ (2 * T.rank) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h2.1 3) h2.2
    have h4 := real_of_cube h3
    push_cast at h4 ⊢
    exact h4

end Kourovka.Item3
