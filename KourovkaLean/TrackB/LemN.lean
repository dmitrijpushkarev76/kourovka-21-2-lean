import KourovkaLean.TrackB.Val

/-!
# Vol. II, Part III: Lemma N
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

theorem ord_ne_zero {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x : ℤ} {k : ℕ}
    (hx : x.natAbs = 2 ^ k) : orderOf (x : ZMod r) ≠ 0 := by
  haveI := Fact.mk hr
  have h0 : (x : ZMod r) ≠ 0 := by
    intro h
    have h1 := Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    rw [hx] at h1
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h1))
  have h1 : IsOfFinOrder (Units.mk0 _ h0) := isOfFinOrder_of_finite _
  have h2 := h1.orderOf_pos
  rw [← orderOf_units, Units.val_mk0] at h2
  exact h2.ne'

theorem pow_ne_one_of {x : ℤ} {k : ℕ} (hk : 1 ≤ k) (hx : x.natAbs = 2 ^ k) (i : ℕ) (hi : 1 ≤ i) :
    x ^ i ≠ 1 := by
  intro h
  have h1 := congrArg Int.natAbs h
  rw [Int.natAbs_pow, hx, ← pow_mul] at h1
  have := Nat.one_lt_two_pow (n := k * i) (Nat.mul_pos hk hi).ne'
  simp at h1
  omega

/-- The `r`-part of `(a-1)(a+1)`. -/
theorem part_sq {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {a : ℤ} {k : ℕ} (h : r ^ k ∣ (a ^ 2 - 1).natAbs) :
    (r ^ k ∣ (a - 1).natAbs) ∨ (r ^ k ∣ (a + 1).natAbs) := by
  have h1 : (a ^ 2 - 1).natAbs = (a - 1).natAbs * (a + 1).natAbs := by
    rw [← Int.natAbs_mul]; congr 1; ring
  rw [h1] at h
  by_cases h2 : r ∣ (a - 1).natAbs
  · left
    refine (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2 fun h3 ↦ ?_)).dvd_of_dvd_mul_right h
    have h4 := dvd_sub (Int.natCast_dvd.2 h3) (Int.natCast_dvd.2 h2)
    rw [show a + 1 - (a - 1) = 2 by ring] at h4
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (by exact_mod_cast h4))
  · exact .inr ((Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2 h2)).dvd_of_dvd_mul_left h)

/-- `w ℓ ≤ m X / 4` for `r ≥ 5`. -/
theorem five_total {r m α w : ℕ} (h5 : 5 ≤ r) (hw : (r - 1) * w ≤ m - 1) (hα : 1 ≤ α) :
    ((m * α + w : ℕ) : ℝ) * lg r ≤ 5 / 4 * (m * (α * lg r)) := by
  have hl : 0 ≤ lg (r : ℝ) := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ r))
  have h1 : 4 * w ≤ m := by
    have := Nat.mul_le_mul_right w (show 4 ≤ r - 1 by omega)
    omega
  have h2 : (4 : ℝ) * w ≤ m := by exact_mod_cast h1
  have h3 : lg (r : ℝ) ≤ α * lg r := by
    have : (1 : ℝ) ≤ α := by exact_mod_cast hα
    nlinarith
  push_cast
  have h4 : (w : ℝ) * lg r ≤ m / 4 * (α * lg r) := by
    calc (w : ℝ) * lg r ≤ m / 4 * lg r := mul_le_mul_of_nonneg_right (by linarith) hl
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

theorem lg_le_of_le {r α k : ℕ} (hr : 0 < r) (h : r ^ α ≤ 2 ^ k + 1) : (α : ℝ) * lg r ≤ lg (2 ^ k + 1) := by
  rw [← lg_pow]
  exact lg_mono (by exact_mod_cast pow_pos hr α) (by exact_mod_cast h)

/-- `X ≤ 7k/6` when `5 ≤ r ^ α ≤ 2^k + 1`. -/
theorem X_five {r α k : ℕ} (h5 : 5 ≤ r) (hα : 1 ≤ α) (h : r ^ α ≤ 2 ^ k + 1) :
    (α : ℝ) * lg r ≤ 7 / 6 * k := by
  have h1 : r ≤ r ^ α := Nat.le_self_pow (by omega) r
  have hk : 2 ≤ k := by
    by_contra hk
    have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  exact (lg_le_of_le (by omega) h).trans (lg_succ hk)

theorem X_three {α k : ℕ} (hk : 1 ≤ k) (h : 3 ^ α ≤ 2 ^ k + 1) :
    (k = 1 → α ≤ 1) ∧ (2 ≤ k → (α : ℝ) * lg 3 ≤ 7 / 6 * k) ∧ (3 ≤ k → (α : ℝ) * lg 3 ≤ k + 0.17) := by
  refine ⟨?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · rintro rfl
    by_contra h1
    have : 3 ^ 2 ≤ 3 ^ α := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact (by simpa using lg_le_of_le (r := 3) (by norm_num) h : (α : ℝ) * lg 3 ≤ lg (2 ^ k + 1)).trans
      (lg_succ hk)
  · exact (by simpa using lg_le_of_le (r := 3) (by norm_num) h : (α : ℝ) * lg 3 ≤ lg (2 ^ k + 1)).trans
      (lg_succ' hk)

theorem lg_three_pos : 1.5 < lg 3 := by
  have h := lg_mono (a := (2 : ℝ) ^ 3) (b := 3 ^ 2 * 1) (by norm_num) (by norm_num)
  have h2 : lg (2 ^ 3) < lg 3 ^ 1 * 2 := by
    have := Real.logb_lt_logb (b := 2) one_lt_two (x := 2 ^ 3) (y := 3 ^ 2) (by norm_num) (by norm_num)
    have h3 := lg_pow 3 2
    push_cast at h3
    change lg (2 ^ 3) < lg (3 ^ 2) at this
    linarith
  rw [lg_two_pow] at h2
  push_cast at h2
  norm_num at h2 ⊢; linarith

/-- The exponent `c_r`. -/
noncomputable def cr (r : ℕ) : ℝ := if r = 3 then 1.58 else 1.45

/-- Lemma N for `Sp_{2n}`, `Ω^±_{2n}`: `|S|_r` is at most the `r`-part of `∏ (q^{2i} - 1)`. -/
theorem core_BD {r n f v : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hf : 1 ≤ f) (hn : 3 ≤ n)
    (hv : v ≤ (Pr (((2 ^ f : ℕ) : ℤ) ^ 2) n).factorization r) :
    (¬ (r = 3 ∧ f = 1) → cr r * (v * lg r) < 3 * n * f) ∧
      (r = 3 → f = 1 → cr r * (v * lg r) < 3.8 * n - 1.2) := by
  set x : ℤ := ((2 ^ f : ℕ) : ℤ) ^ 2 with hx
  have hxa : x.natAbs = 2 ^ (f * 2) := by rw [hx, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
  have hx1 := pow_ne_one_of (by omega) hxa
  set t := orderOf (x : ZMod r) with ht
  have ht0 := ord_ne_zero hr hr2 hxa
  rw [val_Pr hr hr2 hx1 ht.symm ht0] at hv
  set α := (x ^ t - 1).natAbs.factorization r with hα
  set m := n / t with hm
  have hmt : m * t ≤ n := Nat.div_mul_le_self n t
  have hne : (x ^ t - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx1 t (by omega)))
  have hα1 : 1 ≤ α := (hr.dvd_iff_one_le_factorization hne).1
    (Int.natCast_dvd.1 (dvd_iff_ord.2 dvd_rfl))
  have hA : r ^ α ≤ 2 ^ (f * t) + 1 := by
    have h1 : r ^ α ∣ (x ^ t - 1).natAbs := Nat.ordProj_dvd _ r
    have h2 : x ^ t = ((2 ^ (f * t) : ℕ) : ℤ) ^ 2 := by rw [hx]; push_cast; ring
    rw [h2] at h1
    have h3 : 2 ≤ 2 ^ (f * t) := Nat.le_self_pow (Nat.mul_pos hf (by omega)).ne' 2
    have e1 : (((2 ^ (f * t) : ℕ) : ℤ) - 1).natAbs = 2 ^ (f * t) - 1 := by omega
    have e2 : (((2 ^ (f * t) : ℕ) : ℤ) + 1).natAbs = 2 ^ (f * t) + 1 := by omega
    rcases part_sq hr hr2 h1 with h | h
    · rw [e1] at h; have := Nat.le_of_dvd (by omega) h; omega
    · rw [e2] at h; exact Nat.le_of_dvd (by omega) h
  have hw := legendre hr m
  set w := m.factorial.factorization r with hwd
  have hl : 0 ≤ lg (r : ℝ) := Real.logb_nonneg one_lt_two (by exact_mod_cast hr.one_lt.le)
  have hv' : (v : ℝ) * lg r ≤ ((m * α + w : ℕ) : ℝ) * lg r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hl
  have hnf : (0 : ℝ) < n * f := by
    have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 : (0 : ℝ) < f := by exact_mod_cast hf
    positivity
  by_cases h3 : r = 3
  · have hr3 : cr r = 1.58 := by rw [cr, if_pos h3]
    rw [hr3]
    subst h3
    have ht1 : t = 1 := by
      refine Nat.dvd_one.1 (orderOf_dvd_of_pow_eq_one ?_)
      have h4 : ((2 ^ f : ℕ) : ZMod 3) ≠ 0 := by
        intro h
        exact absurd (Nat.prime_three.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by norm_num)
      rw [hx, pow_one]; push_cast at h4 ⊢
      generalize (2 : ZMod 3) ^ f = y at h4; revert h4; revert y; decide
    rw [ht1, mul_one] at hA
    rw [ht1, Nat.div_one] at hm
    rw [hm] at hw hv'
    obtain ⟨a1, a2, a3⟩ := X_three hf hA
    have hw2 : (2 : ℝ) * w ≤ n - 1 := by
      have : 2 * w + 1 ≤ n := by omega
      have : (2 : ℝ) * w + 1 ≤ n := by exact_mod_cast this
      linarith
    push_cast at hv'
    have l3 := lg_three
    have l3' := lg_three_pos
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · intro hf1
      have hf2 : 2 ≤ f := by
        rcases Nat.lt_or_ge f 2 with h | h
        · exact absurd ⟨rfl, by omega⟩ hf1
        · exact h
      have b1 := a2 hf2
      have hf2' : (2 : ℝ) ≤ f := by exact_mod_cast hf2
      have c1 : (n : ℝ) * (α * lg 3) ≤ n * (7 / 6 * f) := mul_le_mul_of_nonneg_left b1 (by linarith)
      have c2 : (w : ℝ) * lg 3 ≤ (n - 1) / 2 * 1.585 :=
        mul_le_mul (by linarith) l3 (by linarith) (by linarith)
      have c3 : (n : ℝ) * 2 ≤ n * f := mul_le_mul_of_nonneg_left hf2' (by linarith)
      nlinarith
    · intro _ hf1
      have b1 : (α : ℝ) ≤ 1 := by exact_mod_cast a1 hf1
      have c2 : (w : ℝ) * lg 3 ≤ (n - 1) / 2 * 1.585 :=
        mul_le_mul (by linarith) l3 (by linarith) (by linarith)
      have c1 : (n : ℝ) * (α * lg 3) ≤ n * (1 * 1.585) :=
        mul_le_mul_of_nonneg_left (mul_le_mul b1 l3 (by linarith) (by norm_num)) (by linarith)
      nlinarith
  · have hr3 : cr r = 1.45 := by rw [cr, if_neg h3]
    rw [hr3]
    have h5 : 5 ≤ r := by
      have := hr.two_le
      have : r ≠ 4 := by rintro rfl; exact absurd hr (by decide)
      omega
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h h3⟩
    have c1 := five_total h5 hw hα1
    have c2 := X_five h5 hα1 hA
    have c3 : (m : ℝ) * (α * lg r) ≤ m * (7 / 6 * ((f * t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left c2 (by positivity)
    have c4 : (m : ℝ) * ((f * t : ℕ) : ℝ) ≤ n * f := by
      have : m * (f * t) ≤ n * f := by
        calc m * (f * t) = m * t * f := by ring
          _ ≤ n * f := Nat.mul_le_mul_right _ hmt
      exact_mod_cast this
    nlinarith

set_option maxHeartbeats 3200000 in
/-- Lemma N for `PSL^±_N`, `Q = ±2^f`, `D = gcd(N, Q - 1)`; `v` is the exponent of `r` in `|S|`. -/
theorem core_A {r N f v D : ℕ} {Q : ℤ} (hr : r.Prime) (hr2 : r ≠ 2) (hf : 1 ≤ f)
    (hN : 4 ≤ N) (hN4 : N = 4 → 2 ≤ f)
    (hQ : Q = 2 ^ f ∨ Q = -(2 ^ f)) (hD : D = Nat.gcd N (Q - 1).natAbs)
    (hv : v + D.factorization r + (Q - 1).natAbs.factorization r = (Pr Q N).factorization r)
    (hex : ¬ (r = 3 ∧ f = 1 ∧ Q = -(2 ^ f) ∧ (N = 5 ∨ N = 6))) :
    2 * (cr r * (v * lg r)) < N * (N - 1) * f := by
  have hQa : Q.natAbs = 2 ^ f := by
    rcases hQ with rfl | rfl
    · rw [Int.natAbs_pow]; rfl
    · rw [Int.natAbs_neg, Int.natAbs_pow]; rfl
  have hx1 := pow_ne_one_of hf hQa
  obtain ⟨e, he⟩ : ∃ e, orderOf (Q : ZMod r) = e := ⟨_, rfl⟩
  have he0 := ord_ne_zero hr hr2 hQa
  rw [he] at he0
  rw [val_Pr hr hr2 hx1 he he0] at hv
  set α := (Q ^ e - 1).natAbs.factorization r with hα
  set m := N / e with hm
  have hme : m * e ≤ N := Nat.div_mul_le_self N e
  have hne : (Q ^ e - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 (hx1 e (by omega)))
  have hα1 : 1 ≤ α := (hr.dvd_iff_one_le_factorization hne).1
    (Int.natCast_dvd.1 (dvd_iff_ord.2 (by rw [he])))
  have hdv : r ^ α ∣ (Q ^ e - 1).natAbs := Nat.ordProj_dvd _ r
  -- `|Q^h ± 1| ≤ 2^{fh} + 1`
  have habs : ∀ h : ℕ, (Q ^ h - 1).natAbs ≤ 2 ^ (f * h) + 1 ∧ (Q ^ h + 1).natAbs ≤ 2 ^ (f * h) + 1 := by
    intro h
    have : (Q ^ h).natAbs = 2 ^ (f * h) := by rw [Int.natAbs_pow, hQa, ← pow_mul]
    omega
  have hAe : r ^ α ≤ 2 ^ (f * e) + 1 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdv).trans (habs e).1
  have hAeven : ∀ h, e = 2 * h → r ^ α ≤ 2 ^ (f * h) + 1 := by
    intro h hh
    have h0 : Q ^ h ≠ 1 := hx1 h (by omega)
    have h0' : Q ^ h ≠ -1 := fun h1 ↦ hx1 (h * 2) (by omega) (by rw [pow_mul, h1]; norm_num)
    rw [hh, mul_comm 2 h, pow_mul] at hdv
    rcases part_sq hr hr2 hdv with h1 | h1
    · exact (Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 h0)) h1).trans (habs h).1
    · exact (Nat.le_of_dvd (Int.natAbs_pos.2 (fun h2 ↦ h0' (by linarith))) h1).trans (habs h).2
  have hw := legendre hr m
  set w := m.factorial.factorization r with hwd
  have hl : 0 < lg (r : ℝ) := Real.logb_pos one_lt_two (by exact_mod_cast hr.one_lt)
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hfr : (1 : ℝ) ≤ f := by exact_mod_cast hf
  by_cases h3 : r = 3
  · have hr3 : cr r = 1.58 := by rw [cr, if_pos h3]
    rw [hr3]
    subst h3
    have l3 := lg_three
    have l3' := lg_three_pos
    have he12 : e = 1 ∨ e = 2 := by
      have : e ∣ 2 := by
        rw [← he]
        refine orderOf_dvd_of_pow_eq_one ?_
        have h4 : (Q : ZMod 3) ≠ 0 := by
          intro h; rw [h, orderOf_zero] at he; exact he0 he.symm
        generalize (Q : ZMod 3) = y at h4; revert h4; revert y; decide
      exact (Nat.dvd_prime Nat.prime_two).1 this
    rcases he12 with rfl | rfl
    · -- `3 ∣ Q - 1`
      rw [Nat.div_one] at hm
      rw [hm] at hw hv hwd
      rw [pow_one] at hα hdv
      rw [← hα] at hv
      have hv1 : v + D.factorization 3 = (N - 1) * α + w := by
        have : N * α = (N - 1) * α + α := by
          conv_lhs => rw [show N = N - 1 + 1 by omega]
          ring
        omega
      have hv2 : v ≤ (N - 1) * α + w := by omega
      have hv2' : (v : ℝ) ≤ (N - 1) * α + w := by
        have : (v : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * α + w := by exact_mod_cast hv2
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have hv3 : (v : ℝ) * lg 3 ≤ (N - 1) * (α * lg 3) + w * lg 3 := by
        have := mul_le_mul_of_nonneg_right hv2' hl.le
        push_cast at this ⊢
        linarith
      have hw2 : (w : ℝ) * lg 3 ≤ (N - 1) / 2 * 1.585 := by
        have h1 : 2 * w + 1 ≤ N := by omega
        have h2 : (2 : ℝ) * w + 1 ≤ N := by exact_mod_cast h1
        push_cast at hl
        exact mul_le_mul (by linarith) l3 hl.le (by linarith)
      -- the bound for `X`
      have hX : (2 ≤ f ∧ (α : ℝ) * lg 3 ≤ f) ∨ (3 ≤ f ∧ (α : ℝ) * lg 3 ≤ f + 0.17) ∨
          (f = 1 ∧ α ≤ 1 ∧ Q = -(2 ^ f)) := by
        rcases hQ with h | h
        · left
          have h1 : (Q - 1).natAbs = 2 ^ f - 1 := by
            have := Nat.one_le_two_pow (n := f)
            have h2 : Q = ((2 ^ f : ℕ) : ℤ) := by rw [h]; push_cast; rfl
            omega
          rw [h1] at hdv
          have h2 := Nat.one_lt_two_pow (n := f) (by omega)
          have h3 := Nat.le_of_dvd (by omega) hdv
          have h4 : 3 ≤ 3 ^ α := Nat.le_self_pow (by omega) 3
          refine ⟨?_, ?_⟩
          · by_contra h5
            have : f = 1 := by omega
            rw [this] at h3; omega
          · rw [← lg_pow, ← lg_two_pow f]
            exact lg_mono (by positivity) (by exact_mod_cast (by omega : 3 ^ α ≤ 2 ^ f))
        · right
          obtain ⟨a1, -, a3⟩ := X_three hf (by simpa using hAe)
          rcases Nat.lt_or_ge f 3 with h1 | h1
          · right
            rcases Nat.lt_or_ge f 2 with h2 | h2
            · exact ⟨by omega, a1 (by omega), h⟩
            · exfalso
              obtain rfl : f = 2 := by omega
              have h4 : 3 ∣ (Q - 1).natAbs := (dvd_pow_self 3 (by omega)).trans hdv
              rw [h] at h4
              exact absurd h4 (by decide)
          · exact .inl ⟨h1, a3 h1⟩
      rcases Nat.lt_or_ge 4 N with h5 | h5
      · have h5' : (5 : ℝ) ≤ N := by exact_mod_cast h5
        rcases hX with ⟨h2, hX⟩ | ⟨h2, hX⟩ | ⟨h2, hX, hQm⟩
        · have h2' : (2 : ℝ) ≤ f := by exact_mod_cast h2
          have k1 : ((N : ℝ) - 1) * (α * lg 3) ≤ (N - 1) * f :=
            mul_le_mul_of_nonneg_left hX (by linarith)
          have k2 : ((N : ℝ) - 1) * 2 ≤ (N - 1) * f := mul_le_mul_of_nonneg_left h2' (by linarith)
          have k3 : 5 * (((N : ℝ) - 1) * f) ≤ N * ((N - 1) * f) :=
            mul_le_mul_of_nonneg_right h5' (by nlinarith)
          push_cast at hv3 ⊢
          nlinarith
        · have h2' : (3 : ℝ) ≤ f := by exact_mod_cast h2
          have k1 : ((N : ℝ) - 1) * (α * lg 3) ≤ (N - 1) * (f + 0.17) :=
            mul_le_mul_of_nonneg_left hX (by linarith)
          have k2 : ((N : ℝ) - 1) * 3 ≤ (N - 1) * f := mul_le_mul_of_nonneg_left h2' (by linarith)
          have k3 : 5 * (((N : ℝ) - 1) * f) ≤ N * ((N - 1) * f) :=
            mul_le_mul_of_nonneg_right h5' (by nlinarith)
          push_cast at hv3 ⊢
          nlinarith
        · subst h2
          have hX' : (α : ℝ) * lg 3 ≤ 1 * 1.585 := by
            have : (α : ℝ) ≤ 1 := by exact_mod_cast hX
            exact mul_le_mul this l3 (by push_cast at hl; exact hl.le) (by norm_num)
          rcases Nat.lt_or_ge N 8 with h8 | h8
          · have hN7 : N = 7 := by
              have : ¬ (N = 5 ∨ N = 6) := fun h ↦ hex ⟨rfl, rfl, hQm, h⟩
              omega
            subst hN7
            have hw7 : w = 2 := by
              rw [hwd, show Nat.factorial 7 = 5040 by rfl]
              rw [show 5040 = 3 ^ 2 * 560 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), add_apply, Nat.prime_three.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
            push_cast at hv3 ⊢
            rw [hw7] at hv3
            push_cast at hv3
            nlinarith
          · have h8' : (8 : ℝ) ≤ N := by exact_mod_cast h8
            have k1 : ((N : ℝ) - 1) * (α * lg 3) ≤ (N - 1) * (1 * 1.585) :=
              mul_le_mul_of_nonneg_left hX' (by linarith)
            push_cast at hv3 ⊢
            nlinarith
      · obtain rfl : N = 4 := by omega
        have hw4 : w ≤ 1 := by omega
        have hw4' : (w : ℝ) * lg 3 ≤ 1 * 1.585 := by
          have : (w : ℝ) ≤ 1 := by exact_mod_cast hw4
          exact mul_le_mul this l3 (by push_cast at hl; exact hl.le) (by norm_num)
        push_cast at hv3 ⊢
        rcases hX with ⟨h2, hX⟩ | ⟨h2, hX⟩ | ⟨h2, hX, hQm⟩
        · have h2' : (2 : ℝ) ≤ f := by exact_mod_cast h2
          nlinarith
        · have h2' : (3 : ℝ) ≤ f := by exact_mod_cast h2
          nlinarith
        · have := hN4 rfl; omega
    · -- `3 ∣ Q + 1`
      have hA := hAeven 1 rfl
      rw [mul_one] at hA
      obtain ⟨a1, a2, -⟩ := X_three hf hA
      have hm1 : 1 ≤ m := by omega
      have hw2 : (w : ℝ) * lg 3 ≤ (m - 1) / 2 * 1.585 := by
        have h1 : 2 * w + 1 ≤ m := by omega
        have h2 : (2 : ℝ) * w + 1 ≤ m := by exact_mod_cast h1
        push_cast at hl
        exact mul_le_mul (by linarith) l3 hl.le (by linarith)
      have hm2 : (2 : ℝ) * m ≤ N := by exact_mod_cast (by omega : 2 * m ≤ N)
      have hv3 : (v : ℝ) * lg 3 ≤ m * (α * lg 3) + w * lg 3 := by
        have h1 : v ≤ m * α + w := by omega
        have h2 : (v : ℝ) ≤ m * α + w := by exact_mod_cast h1
        have := mul_le_mul_of_nonneg_right h2 hl.le
        push_cast at this ⊢
        linarith
      push_cast at hv3 ⊢
      rcases Nat.lt_or_ge f 2 with h2 | h2
      · obtain rfl : f = 1 := by omega
        have h5' : (5 : ℝ) ≤ N := by
          have : N ≠ 4 := fun h ↦ by have := hN4 h; omega
          exact_mod_cast (by omega : 5 ≤ N)
        have hX' : (α : ℝ) * lg 3 ≤ 1 * 1.585 := by
          have : (α : ℝ) ≤ 1 := by exact_mod_cast a1 rfl
          exact mul_le_mul this l3 (by push_cast at hl; exact hl.le) (by norm_num)
        have k1 : (m : ℝ) * (α * lg 3) ≤ m * (1 * 1.585) := mul_le_mul_of_nonneg_left hX' (by positivity)
        push_cast
        nlinarith
      · have h2' : (2 : ℝ) ≤ f := by exact_mod_cast h2
        have k1 : (m : ℝ) * (α * lg 3) ≤ m * (7 / 6 * f) := mul_le_mul_of_nonneg_left (a2 h2) (by positivity)
        have k2 : (2 : ℝ) * m * f ≤ N * f := mul_le_mul_of_nonneg_right hm2 (by linarith)
        have k3 : (m : ℝ) * 2 ≤ m * f := mul_le_mul_of_nonneg_left h2' (by positivity)
        have k4 : 3 * ((N : ℝ) * f) ≤ (N - 1) * (N * f) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have k5 : (0 : ℝ) < N * f := by positivity
        nlinarith
  · have hr3 : cr r = 1.45 := by rw [cr, if_neg h3]
    rw [hr3]
    have h5 : 5 ≤ r := by
      have := hr.two_le
      have : r ≠ 4 := by rintro rfl; exact absurd hr (by decide)
      omega
    have hNf : (0 : ℝ) < N * f := by positivity
    rcases Nat.lt_or_ge 1 e with he1 | he1
    · -- `e ≥ 2`
      have hv1 : v ≤ m * α + w := by omega
      have hv3 : (v : ℝ) * lg r ≤ ((m * α + w : ℕ) : ℝ) * lg r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hv1) hl.le
      have c4 : (m : ℝ) * ((f * e : ℕ) : ℝ) ≤ N * f := by
        have : m * (f * e) ≤ N * f := by
          calc m * (f * e) = m * e * f := by ring
            _ ≤ N * f := Nat.mul_le_mul_right _ hme
        exact_mod_cast this
      have c2 := X_five h5 hα1 hAe
      have c3 : (m : ℝ) * (α * lg r) ≤ m * (7 / 6 * ((f * e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left c2 (by positivity)
      rcases Nat.lt_or_ge N 6 with h6 | h6
      · have hm2 : m ≤ 2 := by
          have := Nat.mul_le_mul_left m he1
          omega
        have hw0 : w = 0 := by
          have : 4 * w ≤ (r - 1) * w := Nat.mul_le_mul_right w (by omega)
          omega
        rw [hw0, add_zero] at hv3
        push_cast at hv3
        rcases Nat.lt_or_ge N 5 with h4 | h4
        · obtain rfl : N = 4 := by omega
          have hf2 : (2 : ℝ) ≤ f := by exact_mod_cast hN4 rfl
          have hme4 : m * e ≤ 4 := hme
          -- `e = 2, 3, 4`
          have : e = 2 ∨ e = 3 ∨ e = 4 ∨ 5 ≤ e := by omega
          rcases this with rfl | rfl | rfl | h7
          · have c5 := X_five h5 hα1 (hAeven 1 rfl)
            have c6 : (m : ℝ) * (α * lg r) ≤ 2 * (7 / 6 * ((f * 1 : ℕ) : ℝ)) :=
              mul_le_mul (by exact_mod_cast hm2) c5 (by positivity) (by norm_num)
            have c7 := hv3.trans ((mul_assoc _ _ _).le.trans c6)
            push_cast at c7 ⊢
            linarith
          · have hm3 : m ≤ 1 := by omega
            have c6 : (m : ℝ) * (α * lg r) ≤ 1 * (7 / 6 * ((f * 3 : ℕ) : ℝ)) :=
              mul_le_mul (by exact_mod_cast hm3) c2 (by positivity) (by norm_num)
            have c7 := hv3.trans ((mul_assoc _ _ _).le.trans c6)
            push_cast at c7 ⊢
            linarith
          · have hm3 : m ≤ 1 := by omega
            have c5 := X_five h5 hα1 (hAeven 2 rfl)
            have c6 : (m : ℝ) * (α * lg r) ≤ 1 * (7 / 6 * ((f * 2 : ℕ) : ℝ)) :=
              mul_le_mul (by exact_mod_cast hm3) c5 (by positivity) (by norm_num)
            have c7 := hv3.trans ((mul_assoc _ _ _).le.trans c6)
            push_cast at c7 ⊢
            linarith
          · have hm3 : m = 0 := Nat.div_eq_of_lt (by omega)
            rw [hm3] at hv3
            push_cast at hv3 ⊢
            nlinarith
        · obtain rfl : N = 5 := by omega
          push_cast at c4 ⊢
          push_cast at c3
          nlinarith
      · have h6' : (6 : ℝ) ≤ N := by exact_mod_cast h6
        have c1 := five_total h5 hw hα1
        have k4 : 5 * ((N : ℝ) * f) ≤ (N - 1) * (N * f) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith
    · -- `e = 1`
      obtain rfl : e = 1 := by omega
      rw [Nat.div_one] at hm
      rw [hm] at hw hv hwd
      rw [pow_one] at hα hdv
      rw [← hα] at hv
      have hv2 : v ≤ (N - 1) * α + w := by
        have : N * α = (N - 1) * α + α := by
          conv_lhs => rw [show N = N - 1 + 1 by omega]
          ring
        omega
      have hv3 : (v : ℝ) * lg r ≤ (((N - 1) * α + w : ℕ) : ℝ) * lg r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hv2) hl.le
      have c2 := X_five h5 hα1 hAe
      rw [mul_one] at c2
      have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have c3 : ((N : ℝ) - 1) * (α * lg r) ≤ (N - 1) * (7 / 6 * f) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      have k5 : (0 : ℝ) < (N - 1) * f := by nlinarith
      rcases Nat.lt_or_ge 4 N with h4 | h4
      · have h5' : (5 : ℝ) ≤ N := by exact_mod_cast h4
        have h1 : (5 : ℝ) / 4 * (((N - 1 : ℕ) : ℝ) * (α * lg r)) ≥ (((N - 1) * α + w : ℕ) : ℝ) * lg r := by
          -- `4 w ≤ N - 1`
          have h1 : 4 * w ≤ N - 1 := by
            have := Nat.mul_le_mul_right w (show 4 ≤ r - 1 by omega)
            omega
          have h2 : (4 : ℝ) * w ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          have h3 : lg (r : ℝ) ≤ α * lg r := by
            have : (1 : ℝ) ≤ α := by exact_mod_cast hα1
            nlinarith
          have h4 : (w : ℝ) * lg r ≤ ((N - 1 : ℕ) : ℝ) / 4 * (α * lg r) := by
            calc (w : ℝ) * lg r ≤ ((N - 1 : ℕ) : ℝ) / 4 * lg r :=
                  mul_le_mul_of_nonneg_right (by linarith) hl.le
              _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
          push_cast at h4 ⊢
          nlinarith
        rw [hN1] at h1
        have k3 : 5 * (((N : ℝ) - 1) * f) ≤ N * ((N - 1) * f) :=
          mul_le_mul_of_nonneg_right h5' k5.le
        nlinarith
      · obtain rfl : N = 4 := by omega
        have hw0 : w = 0 := by
          have : 4 * w ≤ (r - 1) * w := Nat.mul_le_mul_right w (by omega)
          omega
        rw [hw0, add_zero] at hv3
        push_cast at hv3 c3 ⊢
        norm_num at c3
        nlinarith

end Kourovka.Blueprint
