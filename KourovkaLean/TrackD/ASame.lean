import KourovkaLean.TrackD.ALie
import KourovkaLean.TrackD.CSix

/-!
# TEXT A, 4.4: `T` of Lie type in characteristic `p`; `A_41` to `A_44`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ### The six equations -/

section
variable {V m D : ℤ}

theorem eq_A2 (hV : 9 ≤ V) (hm : 2 ≤ m) (hD : D ≤ 3)
    (h : 2 * m * ((V ^ 4 - 1) * (V ^ 6 - 1)) = D * ((V ^ 3 - 1) ^ 2 * (V ^ 3 + 1))) : False := by
  have h3 : 729 ≤ V ^ 3 := by nlinarith [sq_nonneg (V - 9), sq_nonneg V]
  have h1 : ((V ^ 3 - 1) * (V ^ 3 + 1)) * (2 * m * (V ^ 4 - 1)) =
      ((V ^ 3 - 1) * (V ^ 3 + 1)) * (D * (V ^ 3 - 1)) := by linear_combination h
  have h2 := mul_left_cancel₀ (ne_of_gt (mul_pos (by linarith) (by linarith))) h1
  have h4 : V ^ 3 ≤ V ^ 4 := by nlinarith
  nlinarith

theorem eq_G2 (hV : 9 ≤ V) (h : 2 * m * ((V ^ 2 - 1) * (V ^ 6 - 1)) = (V ^ 3 - 1) ^ 2 * (V ^ 3 + 1)) :
    False := by
  have h3 : 729 ≤ V ^ 3 := by nlinarith [sq_nonneg (V - 9), sq_nonneg V]
  have h1 : ((V ^ 3 - 1) * (V ^ 3 + 1) * (V - 1)) * (2 * m * (V + 1)) =
      ((V ^ 3 - 1) * (V ^ 3 + 1) * (V - 1)) * (V ^ 2 + V + 1) := by linear_combination h
  have h2 := mul_left_cancel₀ (ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))) h1
  have h4 : (V + 1) ∣ 1 := ⟨2 * m - V, by linear_combination -h2⟩
  have := Int.le_of_dvd one_pos h4
  omega

theorem eq_U4 (hV : 9 ≤ V) (hm : 2 ≤ m) (h : 2 * m * ((V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1)) =
    2 * ((V ^ 3 - 1) ^ 2 * (V ^ 3 + 1))) : False := by
  have h3 : 729 ≤ V ^ 3 := by nlinarith [sq_nonneg (V - 9), sq_nonneg V]
  have h1 : (2 * (V ^ 3 + 1) * (V - 1) ^ 2) * (m * ((V + 1) ^ 2 * (V ^ 2 + 1))) =
      (2 * (V ^ 3 + 1) * (V - 1) ^ 2) * ((V ^ 2 + V + 1) ^ 2) := by linear_combination h
  have h2 := mul_left_cancel₀ (ne_of_gt (mul_pos (by linarith) (pow_pos (by linarith) 2))) h1
  have h4 : 0 < (V + 1) ^ 2 * (V ^ 2 + 1) := by positivity
  have h5 : 2 * ((V + 1) ^ 2 * (V ^ 2 + 1)) ≤ (V ^ 2 + V + 1) ^ 2 := by rw [← h2]; nlinarith
  nlinarith [sq_nonneg (V ^ 2), sq_nonneg V, pow_pos (show 0 < V by linarith) 3]

theorem eq_U5 (hV : 9 ≤ V) (hm : 0 ≤ m) (hm4 : m ≤ 4) (hD : 1 ≤ D)
    (h : 2 * m * ((V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1) * (V ^ 5 + 1)) =
      D * ((V ^ 5 - 1) ^ 2 * (V ^ 5 + 1))) : False := by
  have h3 : 729 ≤ V ^ 3 := by nlinarith [sq_nonneg (V - 9), sq_nonneg V]
  have h4 : V ^ 3 * 9 ≤ V ^ 4 := by nlinarith
  have h5 : V ^ 4 * 9 ≤ V ^ 5 := by nlinarith
  have h1 : (V ^ 5 + 1) * (2 * m * ((V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1))) =
      (V ^ 5 + 1) * (D * (V ^ 5 - 1) ^ 2) := by linear_combination h
  have h2 := mul_left_cancel₀ (ne_of_gt (show 0 < V ^ 5 + 1 by linarith)) h1
  have h6 : (V ^ 2 - 1) * (V ^ 3 + 1) ≤ V ^ 5 := by nlinarith [sq_nonneg V]
  have h6' : 0 ≤ (V ^ 2 - 1) * (V ^ 3 + 1) := mul_nonneg (by nlinarith) (by linarith)
  have h7 : (V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1) ≤ V ^ 5 * V ^ 4 :=
    mul_le_mul h6 (by linarith) (by linarith) (by linarith)
  have h7' : 0 ≤ (V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1) := mul_nonneg h6' (by linarith)
  have h8 : (V ^ 5 - 1) ^ 2 ≤ D * (V ^ 5 - 1) ^ 2 := by nlinarith [sq_nonneg (V ^ 5 - 1)]
  have h9 : 2 * m * ((V ^ 2 - 1) * (V ^ 3 + 1) * (V ^ 4 - 1)) ≤ 8 * (V ^ 5 * V ^ 4) := by nlinarith
  nlinarith

theorem eq_D4 (hV : 9 ≤ V) (hm4 : m ≤ 4) (h : 2 * m * ((V ^ 4 + V ^ 2 + 1) * (V ^ 3 - 1) * (V - 1)) =
    (V ^ 3 - 1) ^ 2 * (V ^ 3 + 1)) : False := by
  have h3 : 729 ≤ V ^ 3 := by nlinarith [sq_nonneg (V - 9), sq_nonneg V]
  have h1 : ((V ^ 3 - 1) * (V ^ 4 + V ^ 2 + 1) * (V - 1)) * (2 * m) =
      ((V ^ 3 - 1) * (V ^ 4 + V ^ 2 + 1) * (V - 1)) * (V + 1) := by linear_combination h
  have h2 := mul_left_cancel₀ (ne_of_gt (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith))) h1
  linarith

end

theorem lieOrder_B2 {q : PrimePower} (hq : q.p ≠ 2) : lieOrder (.B 2 q) = aN q.card := by
  obtain ⟨ho, h3⟩ := pp_odd hq
  have h1 : Nat.gcd 2 (q.card - 1) = 2 := Nat.gcd_eq_left (by omega)
  have h9 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [lieOrder, inndiagOrder, diagNumber, h1]
  rw [aN]
  congr 1
  obtain ⟨y, hy⟩ : ∃ y, q.card ^ 2 = y + 1 := ⟨q.card ^ 2 - 1, by omega⟩
  have h4 : q.card ^ 4 = (y + 1) ^ 2 := by rw [← hy]; ring
  have h5 : q.card ^ (2 * 2) - 1 = y * (y + 2) := by
    rw [show 2 * 2 = 4 by norm_num, h4]; exact Nat.sub_eq_of_eq_add (by ring)
  rw [prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton, h5,
    show (2 : ℕ) ^ 2 = 4 from rfl, show 2 * 1 = 2 from rfl, hy, h4, Nat.add_sub_cancel]
  ring

/-- **4.4**, extended. -/
theorem noSame {q : PrimePower} (hq : q.p ≠ 2) {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    {d : LieTypeIndex} (hd : d.InStandardRange) (hc : d.characteristic = q.p) :
    lieOrder d * m ≠ aN q.card := by
  intro h
  obtain ⟨ho, h3⟩ := pp_odd hq
  have hp := q.prime_p
  haveI := Fact.mk hp
  have f0 := q.exponent_pos
  have a0 := d.fieldExponent_pos
  have hT0 := order_pos d hd
  have hc2 : d.characteristic ≠ 2 := hc ▸ hq
  have hpq : q.p ∣ q.card := p_dvd_card q
  -- `4f ≤ aJ`
  have h1 : 4 * q.exponent ≤ d.fieldExponent * J1 d := by
    obtain ⟨l, hl, hl5, hlc, hlo⟩ := prime_4f hq
    have h4 : l ∣ lieOrder d := by
      refine (hl.dvd_mul.1 (h ▸ ?_ : l ∣ lieOrder d * m)).resolve_right fun h5 ↦ ?_
      · rw [aN_eq ho]; exact hlc.mul_left _
      · have := Nat.le_of_dvd (by omega) h5; omega
    obtain ⟨i, h5, h6, h7⟩ := tab_le d hd hc2 hl (by
      rintro rfl
      rw [hc, ZMod.natCast_self, orderOf_zero] at hlo; omega)
      (by rw [← order_mul_diag d hd]; exact h4.mul_right _)
    rw [hc, hlo] at h7
    exact (Nat.le_of_dvd (Nat.mul_pos a0 h5) h7).trans (Nat.mul_le_mul_left _ h6)
  -- `aJ ≤ 4f`
  have h2 : d.fieldExponent * J1 d ≤ 4 * q.exponent := by
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d hd hc2 (by omega) (J1_cond d hd hc2)
      fun r hr h ↦ tab_top d hd hc2 hr h
    rw [hc] at hrp hro
    have h4 : r ∣ q.card ^ 4 * (q.card ^ 2 - 1) ^ 2 * aC q.card := by
      rw [← aN_eq ho, ← h]; exact hrT.mul_right _
    have h5 : orderOf (q.p : ZMod r) ∣ q.exponent * 4 := by
      rcases hr.dvd_mul.1 h4 with h4 | h4
      · rcases hr.dvd_mul.1 h4 with h4 | h4
        · exfalso
          have h5 := hr.dvd_of_dvd_pow h4
          rw [q.card_def] at h5
          exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h5))
        · have h5 := hr.dvd_of_dvd_pow h4
          rw [q.card_def] at h5
          exact (em hp.pos h5).trans ⟨2, by ring⟩
      · have h5 : r ∣ q.card ^ 2 + 1 := aC_two ho ▸ h4.mul_left 2
        rw [q.card_def] at h5
        exact ep h5
    rw [hro] at h5
    have := Nat.le_of_dvd (by omega) h5
    omega
  have hE := le_antisymm h2 h1
  -- `aN = 4f`, or `aN + 1 = 4f`
  have hm3 : rPart q.p m = 1 ∨ rPart q.p m = q.p := by
    by_cases h4 : q.p ∣ m
    · right
      have h5 : m = q.p := by
        rcases hm with rfl | rfl | rfl
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4) hq
        · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4).symm
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
            (hp.dvd_of_dvd_pow (show q.p ∣ 2 ^ 2 from h4))) hq
      rw [h5, rPart, hp.factorization_self, pow_one]
    · exact .inl (rPart_one_of h4)
  have hv : d.fieldExponent * lieN d = 4 * q.exponent ∨
      d.fieldExponent * lieN d + 1 = 4 * q.exponent := by
    have h4 := rPart_mul (r := q.p) hT0.ne' (show m ≠ 0 by omega)
    have h5 := rPart_char d hd
    rw [hc] at h5
    rw [h, aN_char hq, h5] at h4
    rcases hm3 with h6 | h6 <;> rw [h6] at h4
    · rw [mul_one] at h4
      exact .inl (Nat.pow_right_injective hp.two_le h4).symm
    · rw [← pow_succ] at h4
      exact .inr (Nat.pow_right_injective hp.two_le h4).symm
  have hNJ : lieN d = J1 d ∨ (lieN d + 1 = J1 d ∧ d.fieldExponent = 1) := by
    rw [← hE] at hv
    rcases hv with h4 | h4
    · exact .inl (Nat.eq_of_mul_eq_mul_left a0 h4)
    · right
      have h5 : d.fieldExponent ∣ 1 :=
        (Nat.dvd_add_right (dvd_mul_right _ _)).1 (h4 ▸ dvd_mul_right _ _)
      have h6 := Nat.dvd_one.1 h5
      rw [h6] at h4 ⊢
      omega
  -- the equation without denominators
  have key : 2 * m * inndiagOrder d = diagNumber d *
      (q.card ^ 4 * ((q.card ^ 2 - 1) ^ 2 * (q.card ^ 2 + 1))) := by
    rw [← order_mul_diag d hd, ← aC_two ho]
    calc 2 * m * (lieOrder d * diagNumber d) = 2 * diagNumber d * (lieOrder d * m) := by ring
      _ = _ := by rw [h, aN_eq ho]; ring
  have hmZ : (2 : ℤ) ≤ m ∧ (m : ℤ) ≤ 4 := by omega
  -- powers of `v`
  have vpow : ∀ (q' : PrimePower) (i j : ℕ), q'.p = q.p → q'.exponent * i = q.exponent * j →
      q'.card ^ i = q.card ^ j := fun q' i j h1 h2 ↦ by
    rw [q'.card_def, q.card_def, ← pow_mul, ← pow_mul, h1, h2]
  -- `u = V`, `q² = V³`
  have cast2 : ∀ (V : ℕ), 1 ≤ V → ∀ i, ((V ^ i - 1 : ℕ) : ℤ) = (V : ℤ) ^ i - 1 := fun V h i ↦ by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ h)]; push_cast; ring
  have hq2 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
  have sq9 : ∀ (q' : PrimePower) (t : ℕ), q'.p = q.p → q'.exponent = 2 * t → 0 < t → 9 ≤ q'.card := by
    intro q' t h1 h2 h4
    rw [q'.card_def, h1, h2, pow_mul]
    have h5 : 3 ≤ q.p := by have := hp.two_le; omega
    calc 9 = (3 ^ 2) ^ 1 := by norm_num
      _ ≤ (q.p ^ 2) ^ 1 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h5 2) 1
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) h4
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q' =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    have h4 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    rcases hNJ with h5 | ⟨h5, h6⟩
    · rw [h5] at h4
      obtain rfl : n = 2 := (Nat.eq_of_mul_eq_mul_right (by omega) h4).symm
      obtain ⟨t, ht⟩ : ∃ t, q'.exponent = 4 * t := ⟨q'.exponent / 4, by omega⟩
      have hf : q.exponent = 3 * t := by omega
      -- `V = v²`
      set V := q.p ^ (2 * t) with hV
      have e1 : q'.card = V ^ 2 := by rw [q'.card_def, hc, ht, hV, ← pow_mul]; congr 1; ring
      have e2 : q.card ^ 2 = V ^ 3 := by rw [q.card_def, hf, hV, ← pow_mul, ← pow_mul]; congr 1; ring
      have hV9 : 9 ≤ V := by
        have h5 : 3 ≤ q.p := by have := hp.two_le; omega
        rw [hV, pow_mul]
        calc 9 = (3 ^ 2) ^ 1 := by norm_num
          _ ≤ (q.p ^ 2) ^ 1 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h5 2) 1
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
      have e3 : inndiagOrder (.A 2 q') = V ^ 6 * ((V ^ 4 - 1) * (V ^ 6 - 1)) := by
        simp only [inndiagOrder, e1]
        rw [prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton, ← pow_mul, ← pow_mul, ← pow_mul]
      have hD : diagNumber (.A 2 q') ≤ 3 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left _ _)
      rw [e3, show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring, e2, show (V ^ 3) ^ 2 = V ^ 6 by ring] at key
      have key' : 2 * m * ((V ^ 4 - 1) * (V ^ 6 - 1)) = diagNumber (.A 2 q') *
          ((V ^ 3 - 1) ^ 2 * (V ^ 3 + 1)) :=
        Nat.eq_of_mul_eq_mul_left (show 0 < V ^ 6 by positivity) (by linarith)
      have key2 := congrArg (Nat.cast : ℕ → ℤ) key'
      push_cast [cast2 V (by omega)] at key2
      exact eq_A2 (by exact_mod_cast hV9) hmZ.1 (by exact_mod_cast hD) key2
    · have h7 : n * (n + 1) = 2 * n := by rw [← h4]; omega
      have h8 : n = 1 := by nlinarith
      subst h8; omega
  | twistedA n q' =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN] at *
    have h4 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    by_cases hn : Even n
    · rw [if_pos hn] at hNJ hE
      rcases hNJ with h5 | ⟨h5, h6⟩
      · rw [h5] at h4
        obtain rfl : n = 4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by linarith)
        obtain ⟨t, ht⟩ : ∃ t, q'.exponent = 2 * t := ⟨q'.exponent / 2, by omega⟩
        have hV9 := sq9 q' t hc ht (by omega)
        have e2 : q.card ^ 2 = q'.card ^ 5 := (vpow q' 5 2 hc (by omega)).symm
        have e3 : inndiagOrder (.twistedA 4 q') = q'.card ^ 10 *
            ((q'.card ^ 2 - 1) * (q'.card ^ 3 + 1) * (q'.card ^ 4 - 1) * (q'.card ^ 5 + 1)) := by
          simp only [inndiagOrder]
          rw [prod_Icc_succ_top (by norm_num), prod_Icc_succ_top (by norm_num),
            prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
          simp only [twistedFactor]
          norm_num [Nat.even_iff]
        have hD := diag_pos (.twistedA 4 q')
        rw [e3, show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring, e2,
          show (q'.card ^ 5) ^ 2 = q'.card ^ 10 by ring] at key
        have key' : 2 * m * ((q'.card ^ 2 - 1) * (q'.card ^ 3 + 1) * (q'.card ^ 4 - 1) *
            (q'.card ^ 5 + 1)) = diagNumber (.twistedA 4 q') *
            ((q'.card ^ 5 - 1) ^ 2 * (q'.card ^ 5 + 1)) :=
          Nat.eq_of_mul_eq_mul_left (show 0 < q'.card ^ 10 by positivity) (by linarith)
        have key2 := congrArg (Nat.cast : ℕ → ℤ) key'
        push_cast [cast2 q'.card (by omega)] at key2
        exact eq_U5 (by exact_mod_cast hV9) (by omega) hmZ.2 (by exact_mod_cast hD) key2
      · have h7 : n * (n + 1) = 2 * (2 * n + 1) := by rw [← h4]; omega
        have h8 : n < 4 := by nlinarith
        have h9 : 2 ≤ n := hd.1
        interval_cases n <;> omega
    · rw [if_neg hn] at hNJ hE
      rcases hNJ with h5 | ⟨h5, h6⟩
      · rw [h5] at h4
        have hn3 : n + 1 = 4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by linarith)
        obtain rfl : n = 3 := by omega
        obtain ⟨t, ht⟩ : ∃ t, q'.exponent = 2 * t := ⟨q'.exponent / 2, by omega⟩
        have hV9 := sq9 q' t hc ht (by omega)
        have e2 : q.card ^ 2 = q'.card ^ 3 := (vpow q' 3 2 hc (by omega)).symm
        have e3 : inndiagOrder (.twistedA 3 q') = q'.card ^ 6 *
            ((q'.card ^ 2 - 1) * (q'.card ^ 3 + 1) * (q'.card ^ 4 - 1)) := by
          simp only [inndiagOrder]
          rw [prod_Icc_succ_top (by norm_num), prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
          simp only [twistedFactor]
          norm_num [Nat.even_iff]
        have hD : diagNumber (.twistedA 3 q') = 2 := by
          have h7 : q'.card % 4 = 1 := by
            rw [q'.card_def, ht, hc, pow_mul, Nat.pow_mod]
            have h8 : q.p ^ 2 % 4 = 1 := sq_mod_four (by
              rcases hp.eq_two_or_odd with h | h
              · exact absurd h hq
              · exact h)
            rw [h8, one_pow]; norm_num
          change Nat.gcd 4 (q'.card + 1) = 2
          rw [Nat.gcd_rec, show (q'.card + 1) % 4 = 2 by omega]; rfl
        rw [e3, hD, show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring, e2,
          show (q'.card ^ 3) ^ 2 = q'.card ^ 6 by ring] at key
        have key' : 2 * m * ((q'.card ^ 2 - 1) * (q'.card ^ 3 + 1) * (q'.card ^ 4 - 1)) =
            2 * ((q'.card ^ 3 - 1) ^ 2 * (q'.card ^ 3 + 1)) :=
          Nat.eq_of_mul_eq_mul_left (show 0 < q'.card ^ 6 by positivity) (by linarith)
        have key2 := congrArg (Nat.cast : ℕ → ℤ) key'
        push_cast [cast2 q'.card (by omega)] at key2
        exact eq_U4 (by exact_mod_cast hV9) hmZ.1 key2
      · have h7 : n * (n + 1) + 2 = 4 * n := by rw [← h4]; omega
        have h8 : n < 4 := by nlinarith
        have h9 : 2 ≤ n := hd.1
        interval_cases n
        · exact hn (by decide)
        · omega
  | B n q' =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, J1, lieN] at *
    have h9 : 2 ≤ n := hd.1
    rcases hNJ with h5 | ⟨h5, h6⟩
    · obtain rfl : n = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (by linarith [sq n])
      have h6 : q' = q := PrimePower.ext hc (by omega)
      rw [h6, lieOrder_B2 hq] at h
      have h7 := aN_pos ho h3
      have h8 : aN q.card * 2 ≤ aN q.card * m := Nat.mul_le_mul_left _ (by omega)
      omega
    · have h8 : 2 * n ≤ n ^ 2 := by nlinarith
      omega
  | C n q' =>
    simp only [J1, lieN] at hNJ
    have h9 : 3 ≤ n := hd.1
    have h8 : 3 * n ≤ n ^ 2 := by nlinarith
    omega
  | D n q' =>
    simp only [J1, lieN] at hNJ
    have h9 : 4 ≤ n := hd
    have h8 : 4 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hd
    omega
  | twistedD n q' =>
    simp only [J1, lieN] at hNJ
    have h9 : 4 ≤ n := hd
    have h8 : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  | G2 q' =>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1, lieN] at *
    obtain ⟨t, ht⟩ : ∃ t, q'.exponent = 2 * t := ⟨q'.exponent / 2, by omega⟩
    have hV9 := sq9 q' t hc ht (by omega)
    have e2 : q.card ^ 2 = q'.card ^ 3 := (vpow q' 3 2 hc (by omega)).symm
    simp only [inndiagOrder, diagNumber] at key
    rw [show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring, e2,
      show (q'.card ^ 3) ^ 2 = q'.card ^ 6 by ring] at key
    have key' : 2 * m * ((q'.card ^ 2 - 1) * (q'.card ^ 6 - 1)) =
        (q'.card ^ 3 - 1) ^ 2 * (q'.card ^ 3 + 1) :=
      Nat.eq_of_mul_eq_mul_left (show 0 < q'.card ^ 6 by positivity) (by linarith)
    have key2 := congrArg (Nat.cast : ℕ → ℤ) key'
    push_cast [cast2 q'.card (by omega)] at key2
    exact eq_G2 (by exact_mod_cast hV9) key2
  | trialityD4 q' =>
    simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1,
      lieN] at *
    set V := q'.card ^ 2 with hV
    have hV9 : 9 ≤ V := by
      have h5 : 3 ≤ q'.card := (pp_odd (q := q') (hc ▸ hq)).2
      rw [hV]; nlinarith
    have e2 : q.card ^ 2 = V ^ 3 := by
      rw [hV, ← pow_mul]; exact (vpow q' 6 2 hc (by omega)).symm
    simp only [inndiagOrder, diagNumber] at key
    rw [show q'.card ^ 12 = V ^ 6 by rw [hV]; ring, show q'.card ^ 8 = V ^ 4 by rw [hV]; ring,
      show q'.card ^ 4 = V ^ 2 by rw [hV]; ring, show q'.card ^ 6 = V ^ 3 by rw [hV]; ring,
      ← hV, show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring, e2, show (V ^ 3) ^ 2 = V ^ 6 by ring] at key
    have key' : 2 * m * ((V ^ 4 + V ^ 2 + 1) * (V ^ 3 - 1) * (V ^ 1 - 1)) =
        (V ^ 3 - 1) ^ 2 * (V ^ 3 + 1) := by
      rw [pow_one]
      exact Nat.eq_of_mul_eq_mul_left (show 0 < V ^ 6 by positivity) (by linarith)
    have key2 := congrArg (Nat.cast : ℕ → ℤ) key'
    push_cast [cast2 V (by omega)] at key2
    rw [pow_one] at key2
    exact eq_D4 (by exact_mod_cast hV9) hmZ.2 key2
  | E6 q' | E7 q' | E8 q' | F4 q' | twistedE6 q' | reeG2 m => simp only [J1, lieN] at hNJ; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

/-! ### The statements of the blueprint -/

theorem aIndex_three {q : PrimePower} {m : ℕ} (h : AIndex q m) : m = 2 ∨ m = 3 ∨ m = 4 := by
  rcases h.2 with h | h
  · exact .inl h
  · exact .inr (.inl h.1)

theorem a_41 : A_41 := fun _ _ _ h hk ↦ noAlt h.1 (aIndex_three h) hk

theorem a_42 : A_42 := fun _ _ h ↦ noSpor h.1 (aIndex_three h)

theorem a_43 : A_43 := fun _ _ h _ hd hc ↦ noCross h.1 (aIndex_three h) hd hc

theorem a_44 : A_44 := fun _ _ h _ hd hc ↦ noSame h.1 (aIndex_three h) hd hc

/-- The hypothesis never holds (`a_44`); the equations of the claim are proved inside `noSame`. -/
theorem a_44_claim : A_44_claim := fun q m h d hd hc he ↦ absurd he (a_44 q m h d hd hc)

/-- No simple group on the list has order `|PSp(4,q)|/m`, `m = 2, 3, 4`. -/
theorem noSimple (hC : Ext_CFSG) (hO : Ext_Orders) {q : PrimePower} (hq : q.p ≠ 2) {m : ℕ}
    (hm : m = 2 ∨ m = 3 ∨ m = 4) {T : Type} [Group T] (hT : NonabSimple T) :
    Nat.card T * m ≠ aN q.card := by
  haveI := hT.1
  haveI := hT.2.1
  rcases hC T with ⟨hcy, -⟩ | ⟨k, hk, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · rw [Nat.card_congr e.toEquiv, card_Alt k (by omega)]
    exact noAlt hq hm hk
  · rw [Nat.card_congr e.toEquiv, hO d]
    by_cases hc : d.val.characteristic = q.p
    · exact noSame hq hm d.2.1 hc
    · exact noCross hq hm d.2.1 hc
  · rw [hs.1]; exact (noSpor hq hm).1 s

end Kourovka.Blueprint.TD
