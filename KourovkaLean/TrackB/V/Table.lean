import KourovkaLean.TrackB.V.Primes
import KourovkaLean.TrackB.Class

/-!
# Part V: the numbers of step E (`V_5_top`, `V_5_table`)
-/

namespace Kourovka.Blueprint.TB5

open Allowed Finset TB4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- L10 of Part III for any `S` of characteristic 2 with `7 ≤ Y < X < 2 Y`; the same proof. -/
theorem L10_gen (hZ : Ext_Zsigmondy) {d d' : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic = 2)
    (ht : d ≠ .tits) (x2 : topOne d < 2 * topTwo d) (xy : topTwo d < topOne d) (hy7 : 7 ≤ topTwo d)
    (hv' : d'.Valid) (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits)
    (hdvd : lieOrder d' ∣ lieOrder d) {w₁ : ℕ} (hw₁ : w₁.Prime)
    (ho₁ : orderOf (2 : ZMod w₁) = topOne d) (hw₁d : w₁ ∣ lieOrder d') :
    topOne d' = topOne d ∧ ∀ w : ℕ, w.Prime → orderOf (2 : ZMod w) = topTwo d →
      ¬ w ∣ lieOut d' ∧ (w ∣ lieOrder d' → topTwo d' = topTwo d) := by
  have x7 : 7 ≤ topOne d := by omega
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

theorem v_top_nums {d : LieTypeIndex} (hd : InV d) : topOne d < 2 * topTwo d ∧
    topTwo d < topOne d ∧ 7 ≤ topTwo d ∧ (topIndex d).1 = (vIndex d).1 ∨
    topOne d < 2 * topTwo d ∧ topTwo d < topOne d ∧ 7 ≤ topTwo d ∧ (topIndex d).1 = (vIndex d).2 := by
  cases d <;> simp only [InV] at hd <;> rename_i q <;>
    simp only [topOne, topTwo, topIndex, vIndex, LieTypeIndex.fieldExponent,
      and_true] <;>
    have := q.exponent_pos <;> omega

theorem v_5_top : V_5_top := by
  intro hZ d d' hd hv' hc' ht' k hk hkd hu
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  obtain ⟨x2, xy, y7, hidx⟩ : topOne d < 2 * topTwo d ∧ topTwo d < topOne d ∧ 7 ≤ topTwo d ∧
      ((topIndex d).1 = (vIndex d).1 ∨ (topIndex d).1 = (vIndex d).2) := by
    rcases v_top_nums hd with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
    · exact ⟨a, b, c, .inl e⟩
    · exact ⟨a, b, c, .inr e⟩
  obtain ⟨w₁, a1, a2⟩ := exists_ord_two hZ (m := topOne d) (by omega) (by omega)
  have ho : orderOf (d.fieldOrder : ZMod w₁) = (topIndex d).1 := by
    rw [hq]; exact ord_pow_two hf (by rw [a2, topOne, mul_comm])
  have h0 : (topIndex d).1 ≠ 0 := by
    intro h; rw [topOne, h, mul_zero] at xy; omega
  have hw₁ : w₁ ∣ lieOrder d' := by
    refine hu w₁ ?_
    rcases hidx with h | h
    · exact .inl ⟨a1, h ▸ h0, h ▸ ho⟩
    · exact .inr ⟨a1, h ▸ h0, h ▸ ho⟩
  obtain ⟨b1, b2⟩ := L10_gen hZ hv hc ht x2 xy y7 hv' hc' ht' ⟨k, hk⟩ a1 a2 hw₁
  obtain ⟨-, -, -, s4⟩ := iii_table hZ d hv hc ht
  obtain ⟨w, w1, w2, w3⟩ := s4 (by omega)
  obtain ⟨c1, c2⟩ := b2 w w1 w3
  rw [hk] at w2
  exact ⟨b1, c2 ((w1.dvd_mul.1 w2).resolve_right fun h ↦ c1 (h.trans hkd))⟩

/-- What remains by the 2-parts. -/
theorem v_classify {d d' : LieTypeIndex} (hd : InV d) (hv' : d'.Valid)
    (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits) (h1 : topOne d' = topOne d)
    (h2 : topTwo d' = topTwo d) {k : ℕ} (hk : lieOrder d = lieOrder d' * k) (hkd : k ∣ lieOut d') :
    d' = d ∨ (∃ q q', d = .F4 q ∧ d' = .D 4 q' ∧ q'.exponent = 2 * q.exponent) ∨
      (∃ q q', d = .F4 q ∧ d' = .twistedE6 q' ∧ 3 * q'.exponent = 2 * q.exponent) ∨
      (∃ q q', d = .twistedE6 q ∧ d' = .D 4 q' ∧ q'.exponent = 3 * q.exponent) ∨
      ∃ q q', d = .twistedE6 q ∧ d' = .F4 q' ∧ 2 * q'.exponent = 3 * q.exponent := by
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  obtain ⟨c, lo, hi⟩ := cross hv hc hv' hc' h1 h2 hk hkd
  have hs' := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  unfold topOne at h1
  cases d <;> simp only [InV] at hd <;> rename_i q <;> simp only [tI] at c lo hi <;>
    cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex]
      at c lo hi hc' h1 <;>
    first
    | exact absurd hc' hs'.2
    | exact absurd rfl ht'
    | (exfalso; omega)
    | (left; congr 1; exact PP_ext (hc'.trans hd.symm) (by omega))
    | (right; left; exact ⟨_, _, rfl, rfl, by omega⟩)
    | (right; right; left; exact ⟨_, _, rfl, rfl, by omega⟩)
    | (right; right; right; right; exact ⟨_, _, rfl, rfl, by omega⟩)
    | skip
  -- the classical groups: the ratio `h2/h1` gives the rank
  all_goals
    rename_i m q'
    (try split_ifs at c lo hi h1 with a1 a2 a3) <;> (try simp only at c lo hi h1) <;>
      have hm : m ≤ 40 := by omega
    all_goals
      interval_cases m <;> first
        | (exfalso; omega)
        | (exfalso; push_cast at c lo hi; omega)
        | (exfalso; exact absurd (by decide) a3)
        | (exfalso; exact absurd a3 (by decide))
        | (right; left; exact ⟨_, _, rfl, rfl, by omega⟩)
        | (right; right; right; left; exact ⟨_, _, rfl, rfl, by omega⟩)

/-- A prime with `ord_r(2) ≥ 7` divides `|T|`, if it divides the order polynomial. -/
theorem dvd_lie {d : LieTypeIndex} (hv : d.Valid) {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ orderOf (2 : ZMod r))
    (hd : diagNumber d ∣ 6) (h : r ∣ inndiagOrder d) : r ∣ lieOrder d := by
  haveI := Fact.mk hr
  rw [← diag_mul d hv] at h
  refine (hr.dvd_mul.1 h).resolve_right fun h1 ↦ ?_
  have h0 : (2 : ZMod r) ≠ 0 := by intro h; rw [h, orderOf_zero] at h7; omega
  have h2 := Nat.le_of_dvd (by have := hr.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h0)
  have h3 := Nat.le_of_dvd (by norm_num) (h1.trans hd)
  omega

theorem ne_two_of_ord {r : ℕ} (h7 : 7 ≤ orderOf (2 : ZMod r)) : r ≠ 2 := by
  rintro rfl
  have h1 : (2 : ZMod 2) = 0 := by decide
  rw [h1, orderOf_zero] at h7; omega

/-- A prime of `|2E6(q)|` whose order divides `9f` has an order that divides `f i`, `i ≤ 12`. -/
theorem no_2E6 {q : PrimePower} (hq : q.p = 2) {r : ℕ} (hr : r.Prime)
    (h7 : 7 ≤ orderOf (2 : ZMod r)) (h9 : orderOf (2 : ZMod r) ∣ q.exponent * 9)
    (h : r ∣ inndiagOrder (.twistedE6 q)) :
    ∃ i ∈ [2, 10, 6, 8, 12], orderOf (2 : ZMod r) ∣ q.exponent * i := by
  have hr2 := ne_two_of_ord h7
  have h2 : ∀ a k, ¬ r ∣ (2 ^ a) ^ k := fun a k h ↦
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h)))
  simp only [inndiagOrder, card_eq_two_pow hq] at h
  have h1 := (hr.dvd_mul.1 h).resolve_left (h2 _ _)
  simp only [hr.dvd_mul] at h1
  rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact ⟨2, by simp, tab_minus h1⟩
  · exact ⟨10, by simp, tab_plus h1⟩
  · exact ⟨6, by simp, tab_minus h1⟩
  · exact ⟨8, by simp, tab_minus h1⟩
  · exfalso
    have h3 := dvd_pow_of_ord (q := 2) (u := r) one_le_two (by push_cast; rfl) h9
    rw [pow_mul] at h3
    have h4 := Nat.dvd_sub h1 h3
    have h5 : 1 ≤ (2 ^ q.exponent) ^ 9 := Nat.one_le_pow _ _ (by positivity)
    rw [show (2 ^ q.exponent) ^ 9 + 1 - ((2 ^ q.exponent) ^ 9 - 1) = 2 by omega] at h4
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h4)
  · exact ⟨12, by simp, tab_minus h1⟩

theorem v_5_table : V_5_table := by
  intro hZ d d' hd hv' hc' ht' h1 h2 k hk hkd
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  have hdv : lieOrder d' ∣ lieOrder d := ⟨k, hk⟩
  have hin : lieOrder d ∣ inndiagOrder d := ⟨_, (diag_mul d hv).symm⟩
  have cancel : ∀ {o t f i A B : ℕ}, 0 < f → f * i = o * t → B * o = A * f → B * i = A * t := by
    intro o t f i A B hf e1 e2
    refine Nat.eq_of_mul_eq_mul_left hf ?_
    calc f * (B * i) = B * (f * i) := by ring
      _ = B * o * t := by rw [e1]; ring
      _ = f * (A * t) := by rw [e2]; ring
  rcases v_classify hd hv' hc' ht' h1 h2 hk hkd with h | ⟨q, q', rfl, rfl, he⟩ | ⟨q, q', rfl, rfl, he⟩ |
    ⟨q, q', rfl, rfl, he⟩ | ⟨q, q', rfl, rfl, he⟩
  · exact h
  · -- `F4(q)` and `Ω8+(q²)`: the order
    exfalso
    have hp : q.p = 2 := hd
    have hp' : q'.p = 2 := hc'
    have hdg : diagNumber (.D 4 q') = 1 := by
      rcases diag_two _ hv' hc' with h | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩
      · exact h
      all_goals exact absurd h (by simp)
    have h3 := Nat.le_of_dvd (lieOrder_pos' _ hv) hdv
    have h4 := diag_mul _ hv'
    rw [hdg, mul_one] at h4
    have h5 := diag_mul _ hv
    change lieOrder (.F4 q) * 1 = _ at h5
    rw [mul_one] at h5
    rw [h4, h5] at h3
    have hx : q'.card = q.card ^ 2 := by
      rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    have e3 : ∏ i ∈ Icc 1 3, (q'.card ^ (2 * i) - 1) =
        (q'.card ^ 2 - 1) * (q'.card ^ 4 - 1) * (q'.card ^ 6 - 1) := by
      rw [show 3 = 2 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 2 = 1 + 1 from rfl,
        prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
    simp only [inndiagOrder] at h3
    rw [show 4 - 1 = 3 from rfl, e3, hx] at h3
    simp only [← pow_mul] at h3
    simp only [Nat.reduceMul] at h3
    have p : ∀ {a b : ℕ}, a < b → q.card ^ a < q.card ^ b := fun h ↦ Nat.pow_lt_pow_right (by omega) h
    have a1 := p (show 2 < 4 by norm_num)
    have a2 := p (show 6 < 8 by norm_num)
    have a0 : 1 < q.card ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    have a6 : 1 < q.card ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
    have a12 : 1 < q.card ^ 12 := Nat.one_lt_pow (by norm_num) (by omega)
    have b1 : (q.card ^ 2 - 1) * (q.card ^ 6 - 1) < (q.card ^ 4 - 1) * (q.card ^ 8 - 1) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have b2 : 0 < q.card ^ 24 * ((q.card ^ 8 - 1) * (q.card ^ 12 - 1)) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (by omega) (by omega))
    have b3 := Nat.mul_lt_mul_of_pos_left b1 b2
    refine absurd h3 (not_le.2 (lt_of_eq_of_lt ?_ (b3.trans_eq ?_)))
    · ring
    · ring
  · -- `F4(q)` and `2E6(2^a)`, `3a = 2f`: the index 10
    exfalso
    have hp : q.p = 2 := hd
    have hp' : q'.p = 2 := hc'
    have ha := q'.exponent_pos
    have hf := q.exponent_pos
    obtain ⟨r, hr, ho⟩ := exists_ord_two hZ (m := q'.exponent * 10) (by omega) (by omega)
    have h7 : 7 ≤ orderOf (2 : ZMod r) := by rw [ho]; omega
    have hr2 := ne_two_of_ord h7
    have h2' : ∀ a k, ¬ r ∣ (2 ^ a) ^ k := fun a k h ↦
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h)))
    have h3 : r ∣ inndiagOrder (.twistedE6 q') := by
      simp only [inndiagOrder, card_eq_two_pow hp']
      have := dvd_plus hr ho (i := 5) rfl (by omega)
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) _) _) _) _
    have h4 := ((dvd_lie hv' hr h7 ((Nat.gcd_dvd_left _ _).trans (by norm_num)) h3).trans hdv).trans hin
    simp only [inndiagOrder, card_eq_two_pow hp] at h4
    have h5 := (hr.dvd_mul.1 h4).resolve_left (h2' _ _)
    simp only [hr.dvd_mul] at h5
    have key : ∀ i ∈ [2, 6, 8, 12], ¬ orderOf (2 : ZMod r) ∣ q.exponent * i := by
      rintro i hi ⟨t, ht⟩
      have := cancel (A := 20) (B := 3) hf ht (by rw [ho]; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    rcases h5 with ((h5 | h5) | h5) | h5
    · exact key 2 (by simp) (tab_minus h5)
    · exact key 6 (by simp) (tab_minus h5)
    · exact key 8 (by simp) (tab_minus h5)
    · exact key 12 (by simp) (tab_minus h5)
  · -- `2E6(q)` and `Ω8+(q³)`: the index 3
    exfalso
    have hp : q.p = 2 := hd
    have hp' : q'.p = 2 := hc'
    have ha := q'.exponent_pos
    have hf := q.exponent_pos
    obtain ⟨r, hr, ho⟩ := exists_ord_two hZ (m := q'.exponent * 3) (by omega) (by omega)
    have h7 : 7 ≤ orderOf (2 : ZMod r) := by rw [ho]; omega
    have hdg : diagNumber (.D 4 q') = 1 := by
      rcases diag_two _ hv' hc' with h | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩
      · exact h
      all_goals exact absurd h (by simp)
    have h3 : r ∣ inndiagOrder (.D 4 q') := by
      simp only [inndiagOrder, card_eq_two_pow hp']
      refine Dvd.dvd.mul_left ?_ _
      refine Dvd.dvd.trans ?_ (dvd_prod_of_mem _ (show 3 ∈ Icc 1 (4 - 1) by decide))
      have := dvd_pow_of_ord (q := 2) (u := r) (i := q'.exponent * (2 * 3)) one_le_two
        (by push_cast; exact ho) ⟨2, by ring⟩
      rwa [pow_mul] at this
    have h4 := ((dvd_lie hv' hr h7 (by rw [hdg]; exact one_dvd _) h3).trans hdv).trans hin
    obtain ⟨i, hi, t, ht⟩ := no_2E6 hp hr h7 (by rw [ho]; exact ⟨1, by omega⟩) h4
    have := cancel (A := 9) (B := 1) hf ht (by rw [ho]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · -- `2E6(q)` and `F4(2^a)`, `2a = 3f`: the index 3
    exfalso
    have hp : q.p = 2 := hd
    have hp' : q'.p = 2 := hc'
    have ha := q'.exponent_pos
    have hf := q.exponent_pos
    obtain ⟨r, hr, ho⟩ := exists_ord_two hZ (m := q'.exponent * 3) (by omega) (by omega)
    have h7 : 7 ≤ orderOf (2 : ZMod r) := by rw [ho]; omega
    have h3 : r ∣ inndiagOrder (.F4 q') := by
      simp only [inndiagOrder, card_eq_two_pow hp']
      have := dvd_pow_of_ord (q := 2) (u := r) (i := q'.exponent * 6) one_le_two
        (by push_cast; exact ho) ⟨2, by ring⟩
      rw [pow_mul] at this
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) _) _
    have h4 := ((dvd_lie hv' hr h7 (one_dvd _) h3).trans hdv).trans hin
    obtain ⟨i, hi, t, ht⟩ := no_2E6 hp hr h7 (by rw [ho]; exact ⟨2, by omega⟩) h4
    have := cancel (A := 9) (B := 2) hf ht (by rw [ho]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega

end Kourovka.Blueprint.TB5
