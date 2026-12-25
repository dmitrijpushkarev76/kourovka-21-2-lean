import KourovkaLean.TrackB.Table

/-!
# Vol. II, Part III: L10 and the claim 5.1
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

theorem two_sq_three : (2 : ZMod 3) ^ 2 = 1 := by decide

theorem no_ord_six {w : ℕ} (hw : w.Prime) : orderOf (2 : ZMod w) ≠ 6 := by
  intro h
  haveI := Fact.mk hw
  have h1 : w ∣ 63 := by
    have h2 : ((63 : ℕ) : ZMod w) = 0 := by
      have h3 : (2 : ZMod w) ^ 6 = 1 := by rw [← h, pow_orderOf_eq_one]
      push_cast; linear_combination h3
    exact (ZMod.natCast_eq_zero_iff _ _).1 h2
  have h3 : w = 3 ∨ w = 7 := by
    rcases (hw.dvd_mul.1 (show w ∣ 9 * 7 by exact h1)) with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hw Nat.prime_three).1 (hw.dvd_of_dvd_pow (show w ∣ 3 ^ 2 by exact h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).1 h)
  rcases h3 with rfl | rfl
  · have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one two_sq_three)
    omega
  · rw [ord_seven] at h; omega

theorem exp_card {q : PrimePower} (hq : q.p = 2) :
    (q.card = 2 ↔ q.exponent = 1) ∧ (4 ≤ q.card ↔ 2 ≤ q.exponent) := by
  have h := card_eq_two_pow hq
  have hf := q.exponent_pos
  rcases Nat.lt_or_ge q.exponent 2 with h1 | h1
  · have : q.exponent = 1 := by omega
    rw [this] at h ⊢; omega
  · have : 2 ^ 2 ≤ 2 ^ q.exponent := Nat.pow_le_pow_right two_pos h1
    omega

/-- `X`, `Y` for the groups `S`. -/
theorem S_nums (d : LieTypeIndex) (hd : InA d ∨ InB d) (h4 : ∀ q, d = .A 4 q → q.card ≠ 2) :
    7 ≤ topOne d ∧ topOne d < 2 * topTwo d ∧ topTwo d < topOne d ∧
      (topTwo d = 6 ∨ 7 ≤ topTwo d) ∧
      (topTwo d = 6 → IsFive d ∨ ∃ q, d = .B 4 q ∧ q.card = 2) := by
  have mk : ∀ f h1 h2 : ℕ, 1 ≤ f → h2 < h1 → h1 < 2 * h2 →
      ((f = 1 ∧ (h2 = 6 ∨ 7 ≤ h2) ∧ 7 ≤ h1) ∨ (2 ≤ f ∧ 4 ≤ h2)) →
      7 ≤ f * h1 ∧ f * h1 < 2 * (f * h2) ∧ f * h2 < f * h1 ∧ (f * h2 = 6 ∨ 7 ≤ f * h2) ∧
        (f * h2 = 6 → f = 1 ∧ h2 = 6) := by
    intro f h1 h2 hf h12 h21 hc
    refine ⟨?_, ?_, Nat.mul_lt_mul_of_pos_left h12 hf, ?_, ?_⟩
    · rcases hc with ⟨rfl, -, h⟩ | ⟨h, h'⟩
      · omega
      · nlinarith
    · calc f * h1 < f * (2 * h2) := Nat.mul_lt_mul_of_pos_left h21 hf
        _ = _ := by ring
    · rcases hc with ⟨rfl, h, -⟩ | ⟨h, h'⟩
      · omega
      · right; nlinarith
    · rcases hc with ⟨rfl, h, -⟩ | ⟨h, h'⟩
      · intro h; omega
      · intro h; nlinarith
  unfold topOne topTwo
  cases d <;> simp only [InA, InB, or_false, false_or, or_self] at hd <;>
    simp only [LieTypeIndex.fieldExponent, topIndex, IsFive]
  case A n q =>
    obtain ⟨hp, hn⟩ := hd
    obtain ⟨e1, e2⟩ := exp_card hp
    have hf := q.exponent_pos
    have h4' : n = 4 → q.card ≠ 2 := by rintro rfl; exact h4 q rfl
    by_cases h36 : n = 3 ∧ q.exponent = 2
    · obtain ⟨rfl, h⟩ := h36
      rw [h]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ .inl (.inr ⟨rfl, ?_⟩)⟩
      rw [card_eq_two_pow hp, h]; norm_num
    · rcases Nat.lt_or_ge q.exponent 2 with h1 | h1
      · obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (n + 1) n hf (by omega) (by omega) (by omega)
        exact ⟨k1, k2, k3, k4, fun h ↦ by have := k5 h; omega⟩
      · refine ⟨by nlinarith [show 3 ≤ n by omega], ?_, Nat.mul_lt_mul_of_pos_left (by omega) hf, .inr ?_, fun h ↦ ?_⟩
        · calc q.exponent * (n + 1) < q.exponent * (2 * n) := Nat.mul_lt_mul_of_pos_left (by omega) hf
            _ = _ := by ring
        · rcases Nat.lt_or_ge 3 n with h | h
          · nlinarith
          · have : 3 ≤ q.exponent := by omega
            have : n = 3 := by omega
            nlinarith
        · rcases Nat.lt_or_ge 3 n with h' | h'
          · nlinarith
          · have : 3 ≤ q.exponent := by omega
            have : n = 3 := by omega
            nlinarith
  case twistedA n q =>
    obtain ⟨hp, hn⟩ := hd
    obtain ⟨e1, e2⟩ := exp_card hp
    have hf := q.exponent_pos
    split_ifs with a1 a2 a3 <;> simp only
    · omega
    · obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent 6 4 hf (by omega) (by omega) (by omega)
      exact ⟨k1, k2, k3, k4, fun h ↦ by have := k5 h; omega⟩
    · obtain ⟨j, hj⟩ := a3
      obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (2 * n + 2) (2 * n - 2) hf (by omega) (by omega) (by omega)
      exact ⟨k1, k2, k3, k4, fun h ↦ by have := k5 h; left; omega⟩
    · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
      obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (2 * n) (2 * n - 4) hf (by omega) (by omega) (by omega)
      exact ⟨k1, k2, k3, k4, fun h ↦ by have := k5 h; left; omega⟩
  case B n q =>
    obtain ⟨hp, hn, hx⟩ := hd
    obtain ⟨e1, e2⟩ := exp_card hp
    have hf := q.exponent_pos
    obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (2 * n) (2 * n - 2) hf (by omega) (by omega) (by omega)
    refine ⟨k1, k2, k3, k4, fun h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := k5 h
    exact .inr ⟨q, by rw [show n = 4 by omega], e1.2 h1⟩
  case D n q =>
    have h : q.p = 2 ∧ 4 ≤ n ∧ ¬ (n = 4 ∧ q.card = 2) := by
      rcases hd with hd | hd
      · exact ⟨hd.1, by omega, by omega⟩
      · exact ⟨hd.1, by omega, by omega⟩
    obtain ⟨hp, hn, hx⟩ := h
    obtain ⟨e1, e2⟩ := exp_card hp
    have hf := q.exponent_pos
    obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (2 * n - 2) (2 * n - 4) hf (by omega) (by omega) (by omega)
    refine ⟨k1, k2, k3, k4, fun h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := k5 h
    exact .inl ⟨by omega, e1.2 h1⟩
  case twistedD n q =>
    obtain ⟨hp, hn, hx⟩ := hd
    obtain ⟨e1, e2⟩ := exp_card hp
    have hf := q.exponent_pos
    obtain ⟨k1, k2, k3, k4, k5⟩ := mk q.exponent (2 * n) (2 * n - 2) hf (by omega) (by omega) (by omega)
    exact ⟨k1, k2, k3, k4, fun h ↦ by have := k5 h; omega⟩

theorem S_valid {d : LieTypeIndex} (hd : InA d ∨ InB d) :
    d.Valid ∧ d.characteristic = 2 ∧ d ≠ .tits := by
  obtain ⟨h1, h2⟩ := inA_valid (hd.imp id .inr)
  refine ⟨h1, h2, ?_⟩
  rintro rfl
  simp only [InA, InB, or_self] at hd

/-- `h1 ≥ 2`, and `h1 ≥ m` for `PSL^±_m`. -/
theorem h1_ge (d : LieTypeIndex) (hv : d.Valid) : 2 ≤ (topIndex d).1 ∧
    ∀ n q, (d = .A n q ∨ d = .twistedA n q) → n + 1 ≤ (topIndex d).1 := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  constructor
  · cases d <;> simp only [topIndex] <;> (try omega)
    case twistedA n q => split_ifs <;> simp only <;> omega
  · rintro n q (rfl | rfl)
    · exact le_rfl
    · simp only [topIndex]; split_ifs <;> simp only <;> omega

theorem iii_L10 : III_L10 := by
  intro hZ d d' hd h4 hv' hc' ht' hdvd w₁ hw₁ ho₁ hw₁d
  obtain ⟨hv, hc, ht⟩ := S_valid hd
  obtain ⟨x7, x2, xy, y6, -⟩ := S_nums d hd h4
  obtain ⟨-, t2, t3, t4⟩ := iii_table hZ d' hv' hc' ht'
  obtain ⟨-, s2, -, -⟩ := iii_table hZ d hv hc ht
  obtain ⟨z1, z2, z3⟩ := top_ge_two d' hv' hc'
  have ne2 : ∀ r : ℕ, 1 ≤ orderOf (2 : ZMod r) → r ≠ 2 := by
    rintro r h rfl
    have h1 : (2 : ZMod 2) = 0 := by decide
    rw [h1, orderOf_zero] at h; omega
  have hA1 : topOne d' = topOne d := by
    have h1 : topOne d ≤ topOne d' := by
      rcases t2 w₁ hw₁ (ne2 _ (by omega)) hw₁d with h | h
      · rw [ho₁] at h; exact Nat.le_of_dvd (by omega) h
      · rw [ho₁] at h; omega
    refine le_antisymm ?_ h1
    obtain ⟨r, r1, r2, r3⟩ := t3 (by omega)
    rcases s2 r r1 (ne2 _ (by omega)) (r2.trans hdvd) with h | h
    · rw [r3] at h; exact Nat.le_of_dvd (by omega) h
    · omega
  refine ⟨hA1, fun w hw ho ↦ ?_⟩
  have hy7 : 7 ≤ topTwo d := by
    rcases y6 with h | h
    · exact absurd (ho.trans h) (no_ord_six hw)
    · exact h
  haveI := Fact.mk hw
  have hw8 : topTwo d + 1 ≤ w := by
    have h0 : (2 : ZMod w) ≠ 0 := by
      intro h; rw [h, orderOf_zero] at ho; omega
    have := Nat.le_of_dvd (by have := hw.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h0)
    omega
  obtain ⟨g1, g2⟩ := h1_ge d' hv'
  have ha := fieldExponent_pos d'
  have hX : topOne d' = d'.fieldExponent * (topIndex d').1 := rfl
  constructor
  · intro h
    rw [lieOut, hw.dvd_mul, hw.dvd_mul] at h
    rcases h with (h | h) | h
    · obtain ⟨⟨n, q, h1, h2⟩, -⟩ := dvd_of_dvd_diagNumber hw (by omega) d' h
      have h3 := g2 n q h1
      have h4 := Nat.le_of_dvd (by omega) h2
      have hq : q.p = 2 := by rcases h1 with rfl | rfl <;> simpa using hc'
      have hfe : d'.fieldExponent = q.exponent := by rcases h1 with rfl | rfl <;> simp
      have h5 : topTwo d ≤ q.exponent * 2 := by
        rw [← ho]
        refine Nat.le_of_dvd (Nat.mul_pos q.exponent_pos two_pos) ?_
        have h6 : w ∣ (2 ^ q.exponent) ^ 2 - 1 := by
          rw [← card_eq_two_pow hq]
          have e := Nat.sq_sub_sq q.card 1
          rw [one_pow] at e
          rw [e]
          rcases h1 with rfl | rfl
          · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_left _
          · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_right _
        exact tab_minus h6
      have h7 : q.exponent * (topTwo d + 1) ≤ topOne d := by
        rw [← hA1, hX, hfe]; exact Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · have h1 := Nat.le_of_dvd ha (dvd_fieldExponent hw (by omega) d' h)
      have h2 : d'.fieldExponent * 2 ≤ topOne d := by
        rw [← hA1, hX]; exact Nat.mul_le_mul_left _ g1
      omega
    · have hg : graphNumber d' ≤ 6 ∧ 0 < graphNumber d' := by
        cases d' <;> simp only [graphNumber] <;> (try split_ifs) <;> omega
      have := Nat.le_of_dvd hg.2 h
      omega
  · intro h
    have h1 : topTwo d ≤ topTwo d' := by
      rcases t2 w hw (ne2 _ (by omega)) h with h | h
      · rw [ho, hA1] at h
        obtain ⟨k, hk⟩ := h
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · interval_cases k <;> omega
        · nlinarith
      · omega
    refine le_antisymm ?_ h1
    obtain ⟨r, r1, r2, r3⟩ := t4 (by omega)
    rcases s2 r r1 (ne2 _ (by omega)) (r2.trans hdvd) with h | h
    · rw [r3, ← hA1] at h
      obtain ⟨k, hk⟩ := h
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · interval_cases k <;> omega
      · nlinarith
    · omega

theorem ord_neg_of_odd {u m : ℕ} (hu : u.Prime) (hu2 : u ≠ 2) {x : ZMod u} (hm : Odd m)
    (h : orderOf x = 2 * m) : orderOf (-x) = m := by
  haveI := Fact.mk hu
  have hm0 := hm.pos
  have h1 : (x ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← h, pow_orderOf_eq_one]
  have h3 : x ^ m = -1 := by
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h1) with h3 | h3
    · have := Nat.le_of_dvd hm0 (h ▸ orderOf_dvd_of_pow_eq_one h3)
      omega
    · exact h3
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [hm.neg_pow, h3, neg_neg]
  · exact Nat.dvd_of_mul_dvd_mul_left two_pos (neg_order_aux h)

/-- A prime with `ord(2) = X` serves as `u1` or `u2`. -/
theorem w1_is (d : LieTypeIndex) (hd : InA d ∨ InB d) {w : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (h : orderOf (2 : ZMod w) = topOne d) : IsU1 d w ∨ (InA d ∧ IsU2 d w) := by
  have base : ∀ (q : PrimePower) (m : ℕ), q.p = 2 → orderOf (2 : ZMod w) = q.exponent * m →
      orderOf (q.card : ZMod w) = m := by
    intro q m hq h
    rw [card_eq_two_pow hq]
    exact orderOf_two_pow q.exponent_pos (by rw [h, mul_comm])
  unfold topOne at h
  cases d <;> simp only [InA, InB, or_false, false_or, or_self] at hd <;>
    simp only [LieTypeIndex.fieldExponent, topIndex] at h
  case A n q =>
    left
    exact ⟨hw, by simp [ordOne], by simpa [ordBase, ordOne] using base q _ hd.1 h⟩
  case twistedA n q =>
    have key : ∀ m, Odd m → orderOf (2 : ZMod w) = q.exponent * (2 * m) →
        orderOf (((ordBase (.twistedA n q) : ℤ)) : ZMod w) = m := by
      intro m hm h
      have h1 := ord_neg_of_odd hw hw2 hm (base q _ hd.1 h)
      have : ordBase (.twistedA n q) = -(q.card : ℤ) := rfl
      rw [this]; push_cast; exact h1
    split_ifs at h with a1 a2 a3
    · omega
    · right
      subst a2
      exact ⟨hd, hw, by simp [ordTwo], key 3 (by decide) h⟩
    · left
      exact ⟨hw, by simp [ordOne], key (n + 1) a3.add_one (by rw [h]; ring)⟩
    · right
      exact ⟨hd, hw, by simp [ordTwo]; omega, key n (Nat.not_even_iff_odd.1 a3) h⟩
  case B n q =>
    left
    exact ⟨hw, by simp [ordOne]; omega, by simpa [ordBase, ordOne] using base q _ hd.1 h⟩
  case D n q =>
    left
    have hp : q.p = 2 := hd.elim (·.1) (·.1)
    refine ⟨hw, ?_, by simpa [ordBase, ordOne] using base q _ hp h⟩
    simp only [ordOne]
    rcases hd with hd | hd <;> omega
  case twistedD n q =>
    left
    exact ⟨hw, by simp [ordOne]; omega, by simpa [ordBase, ordOne] using base q _ hd.1 h⟩

theorem iii_51 : III_51 := by
  intro hZ d d' hd h5 h84 hv' hc' ht' k hk hkd hu1 hu2
  obtain ⟨hv, hc, ht⟩ := S_valid hd
  have h4 : ∀ q, d = .A 4 q → q.card ≠ 2 := by
    rintro q rfl hq; exact h5 (.inl ⟨rfl, hq⟩)
  obtain ⟨x7, x2, xy, y6, y6'⟩ := S_nums d hd h4
  have hy6 : topTwo d ≠ 6 := by
    intro h
    rcases y6' h with h | ⟨q, h, h'⟩
    · exact h5 h
    · exact h84 q h h'
  have ne2 : ∀ r : ℕ, 1 ≤ orderOf (2 : ZMod r) → r ≠ 2 := by
    rintro r h rfl
    have h1 : (2 : ZMod 2) = 0 := by decide
    rw [h1, orderOf_zero] at h; omega
  obtain ⟨w₁, a1, a2⟩ := exists_ord_two hZ (m := topOne d) (by omega) (by omega)
  have hw₁ : w₁ ∣ lieOrder d' := by
    rcases w1_is d hd a1 (ne2 _ (by omega)) a2 with h | ⟨h, h'⟩
    · exact hu1 _ h
    · exact hu2 h _ h'
  obtain ⟨b1, b2⟩ := iii_L10 hZ d d' hd h4 hv' hc' ht' ⟨k, hk⟩ w₁ a1 a2 hw₁
  obtain ⟨-, -, -, s4⟩ := iii_table hZ d hv hc ht
  obtain ⟨w, w1, w2, w3⟩ := s4 hy6
  obtain ⟨c1, c2⟩ := b2 w w1 w3
  rw [hk] at w2
  exact ⟨b1, c2 ((w1.dvd_mul.1 w2).resolve_right fun h ↦ c1 (h.trans hkd))⟩

end Kourovka.Blueprint
