import KourovkaLean.TrackE.DSoc
import KourovkaLean.TrackE.OddNum

/-!
# TEXT D, section 5: `D_5`

`aE = 6f` and `2N = cE` with `c = (M - e)/3 ∈ {1, 2, 3, 4}`. For `c = 3, 4` the rows of `OddNum.lean`
with one more exponent decide, except for `F₄` and `²E₆`; for `c = 1, 2` the primes of order `4f`, `3f`.
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

/-- From `aJ = 6f` and `m f ∣ a i`: `m J ∣ 6 i`. -/
theorem idx {a J f i m : ℕ} (h : a * J = 6 * f) (ha : 0 < a) (h1 : m * f ∣ a * i) : m * J ∣ 6 * i := by
  have hf : 0 < f ∨ J = 0 := by
    rcases Nat.eq_zero_or_pos f with rfl | h2
    · right; rw [mul_zero] at h; exact (Nat.mul_eq_zero.1 h).resolve_left ha.ne'
    · exact .inl h2
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  calc a * (6 * i) = 6 * (a * i) := by ring
    _ = m * (6 * f) * k := by rw [hk]; ring
    _ = _ := by rw [← h]; ring

theorem icc2 : Icc 2 (1 + 1) = {2} ∧ Icc 2 (2 + 1) = {2, 3} ∧ Icc 2 (3 + 1) = {2, 3, 4} ∧
    Icc 2 (4 + 1) = {2, 3, 4, 5} := by decide

/-- The order test for the factors `Q^i - 1`, `Q^i + 1` of `|T|`. -/
structure Tst (p a : ℕ) (r m f : ℕ) : Prop where
  pr : r.Prime
  ne : r ≠ p
  hp : p.Prime
  ord : orderOf (p : ZMod r) = m * f

theorem Tst.minus {q' : PrimePower} {r m f J i : ℕ} (h : Tst q'.p q'.exponent r m f)
    (hE : q'.exponent * J = 6 * f) (h1 : r ∣ q'.card ^ i - 1) : m * J ∣ 6 * i :=
  idx hE q'.exponent_pos (h.ord ▸ em q'.prime_p.pos (pp_card q' ▸ h1))

theorem Tst.plus {q' : PrimePower} {r m f J i : ℕ} (h : Tst q'.p q'.exponent r m f)
    (hE : q'.exponent * J = 6 * f) (h1 : r ∣ q'.card ^ i + 1) : m * J ∣ 6 * (2 * i) :=
  idx hE q'.exponent_pos (h.ord ▸ ep (pp_card q' ▸ h1))

theorem Tst.q {q' : PrimePower} {r m f N R : ℕ} (h : Tst q'.p q'.exponent r m f)
    (h1 : r ∣ q'.card ^ N * R) : r ∣ R :=
  (h.pr.dvd_mul.1 h1).resolve_left fun h2 ↦ not_dvd_Q h.pr h.ne (h.pr.dvd_of_dvd_pow h2)

/-- The types with `2N = E` or `2N = 2E` (`M - e = 3, 6`), except `PSL(3,q²)`. -/
theorem low_types {d' : LieTypeIndex} (hd' : d'.InStandardRange) (hc2 : d'.characteristic ≠ 2) {f c : ℕ}
    (hc : c = 1 ∨ c = 2) (hN : 2 * lieN d' = c * J1 d') (hE : d'.fieldExponent * J1 d' = 6 * f)
    {w t : ℕ} (hw : Tst d'.characteristic d'.fieldExponent w 4 f) (hwT : w ∣ inndiagOrder d')
    (ht : Tst d'.characteristic d'.fieldExponent t 3 f) (ht2 : t ≠ 2) (htT : t ∣ inndiagOrder d') :
    ∃ q', d' = .A 2 q' ∧ c = 2 := by
  have hr' := (LieTypeIndex.inStandardRange_iff _).1 hd'
  obtain ⟨i1, i2, i3, i4⟩ := icc2
  have t2 : ∀ Q, twistedFactor Q 2 = Q ^ 2 - 1 := fun Q ↦ by simp [twistedFactor]
  have t3 : ∀ Q, twistedFactor Q 3 = Q ^ 3 + 1 := fun Q ↦ by
    simp [twistedFactor, show ¬ Even 3 by decide]
  have t4 : ∀ Q, twistedFactor Q 4 = Q ^ 4 - 1 := fun Q ↦ by
    simp [twistedFactor, show Even 4 by decide]
  have t5 : ∀ Q, twistedFactor Q 5 = Q ^ 5 + 1 := fun Q ↦ by
    simp [twistedFactor, show ¬ Even 5 by decide]
  cases d' with
  | A l q' =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    have hl : l = c := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
      exact Nat.eq_of_mul_eq_mul_right (by omega) hN
    subst hl
    rcases hc with rfl | rfl
    · exfalso
      have h1 := hw.q hwT
      rw [i1, prod_singleton] at h1
      have := hw.minus hE h1; omega
    · exact ⟨q', rfl, rfl⟩
  | twistedA l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
      at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
    have hl : l = 2 ∧ c = 1 ∨ l = 3 ∧ c = 2 ∨ l = 4 ∧ c = 2 := by
      by_cases hl : Even l
      · rw [if_pos hl] at hN
        have hl2 : l = 2 * c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hN]; ring)
        omega
      · rw [if_neg hl] at hN
        have hl2 : l + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hN]; ring)
        omega
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos (by decide)] at hE
      have h1 := hw.q hwT
      rw [i2, prod_pair (by norm_num), t2, t3] at h1
      rcases hw.pr.dvd_mul.1 h1 with h | h
      · have := hw.minus hE h; omega
      · have := hw.plus hE h; omega
    · rw [if_neg (by decide)] at hE
      have h1 := ht.q htT
      rw [i3, prod_insert (by decide), prod_pair (by norm_num), t2, t3, t4] at h1
      rcases ht.pr.dvd_mul.1 h1 with h | h
      · have := ht.minus hE h; omega
      rcases ht.pr.dvd_mul.1 h with h | h
      · -- `t ∣ q³ + 1` and `t ∣ q³ - 1`
        have hf : q'.exponent = f := by omega
        have h2 : t ∣ q'.card ^ 3 - 1 := by
          rw [pp_card q']; exact dm q'.prime_p.pos (by rw [ht.ord, hf, mul_comm])
        exact no_common ht.pr ht2 ((z_sub (by have := two_le_card q'; omega) h2).symm.trans (z_add h))
      · have := ht.minus hE h; omega
    · rw [if_pos (by decide)] at hE
      have h1 := hw.q hwT
      rw [i4, prod_insert (by decide), prod_insert (by decide), prod_pair (by norm_num), t2, t3, t4, t5]
        at h1
      rcases hw.pr.dvd_mul.1 h1 with h | h
      · have := hw.minus hE h; omega
      rcases hw.pr.dvd_mul.1 h with h | h
      · have := hw.plus hE h; omega
      rcases hw.pr.dvd_mul.1 h with h | h
      · have := hw.minus hE h; omega
      · have := hw.plus hE h; omega
  | B l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, J1, lieN] at *
    have hl : l = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    obtain rfl : l = 2 := by omega
    have h1 := hw.q hwT
    rw [show Icc 1 2 = {1, 2} by decide, prod_pair (by norm_num)] at h1
    rcases hw.pr.dvd_mul.1 h1 with h | h
    · have := hw.minus hE h; omega
    · have := hw.minus hE h; omega
  | C l q' =>
    exfalso
    simp only [J1, lieN] at *
    have hl : l = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    omega
  | D l q' =>
    exfalso
    simp only [J1, lieN] at *
    have hl : l = c := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hN, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    omega
  | twistedD l q' =>
    exfalso
    simp only [J1, lieN] at *
    have hl : l - 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    omega
  | G2 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1, lieN] at *
    rcases hw.pr.dvd_mul.1 (hw.q hwT) with h | h
    · have := hw.minus hE h; omega
    · have := hw.minus hE h; omega
  | trialityD4 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1, lieN]
      at *
    have h1 := hw.q hwT
    rcases hw.pr.dvd_mul.1 h1 with h | h
    · rcases hw.pr.dvd_mul.1 h with h | h
      · have h2 : w ∣ q'.card ^ 12 - 1 := by
          refine h.trans ?_
          have e : q'.card ^ 12 - 1 = (q'.card ^ 8 + q'.card ^ 4 + 1) * (q'.card ^ 4 - 1) := by
            have h3 : 1 ≤ q'.card ^ 4 := Nat.one_le_pow _ _ (one_le_two.trans (two_le_card q'))
            have h4 : 1 ≤ q'.card ^ 12 := Nat.one_le_pow _ _ (one_le_two.trans (two_le_card q'))
            zify [h3, h4]; ring
          rw [e]; exact dvd_mul_right _ _
        have := hw.minus hE h2; omega
      · have := hw.minus hE h; omega
    · have := hw.minus hE h; omega
  | reeG2 m =>
    exfalso
    simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2, J1, lieN] at *
    have h1 : w ∣ (((3 : ℕ) ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1) :=
      (hw.pr.dvd_mul.1 hwT).resolve_left fun h ↦ hw.ne
        ((Nat.prime_dvd_prime_iff_eq hw.pr Nat.prime_three).1 (hw.pr.dvd_of_dvd_pow
          (hw.pr.dvd_of_dvd_pow h)))
    rcases hw.pr.dvd_mul.1 h1 with h | h
    · have h2 := idx (m := 4) hE (by omega) (hw.ord ▸ ep (p := 3) h); omega
    · have h2 := idx (m := 4) (i := 1) hE (by omega)
        (hw.ord ▸ em (p := 3) (by norm_num) (by rwa [pow_one])); omega
  | E6 q' => simp only [J1, lieN] at hN; omega
  | E7 q' => simp only [J1, lieN] at hN; omega
  | E8 q' => simp only [J1, lieN] at hN; omega
  | F4 q' => simp only [J1, lieN] at hN; omega
  | twistedE6 q' => simp only [J1, lieN] at hN; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

/-- The rows with `c = 3`. -/
theorem Row.three {d' : LieTypeIndex} {J e k j : ℕ} (h : Row d' 3 J e)
    (hj : j = 2 ∨ j = 4 ∨ j = 6) (h1 : 6 * e * k = J * j) : ∃ q', d' = .B 3 q' ∨ d' = .C 3 q' := by
  cases h with
  | B q h => exact ⟨q, h⟩
  | A q h => omega
  | Ue => omega
  | Uo => omega
  | D q h4 h => omega
  | twistedD q h => omega
  | F4 h => omega
  | twistedE6 h => omega
  | E6 h => omega
  | E7 h => omega
  | E8 h => omega

/-- The rows with `c = 4`. -/
theorem Row.four {d' : LieTypeIndex} {J e k j : ℕ} (h : Row d' 4 J e)
    (hj : j = 2 ∨ j = 4 ∨ j = 6) (h1 : 6 * e * k = J * j) :
    ∃ q', d' = .D 4 q' ∨ d' = .F4 q' ∨ d' = .twistedE6 q' := by
  cases h with
  | D q _ h => exact ⟨q, .inl h⟩
  | F4 h => obtain ⟨-, q, h⟩ := h; exact ⟨q, .inr (.inl h)⟩
  | twistedE6 h => obtain ⟨-, q, h⟩ := h; exact ⟨q, .inr (.inr h)⟩
  | A q h => omega
  | Ue => omega
  | Uo => omega
  | B q h => omega
  | twistedD q h => omega
  | E6 h => omega
  | E7 h => omega
  | E8 h => omega

/-- `F₄(u)`, `q = u²`: `4 |S:T| (q²+q+1) = (q+1)²(q²+1)`, too large. -/
theorem no_F4 {q q' : PrimePower} {k : ℕ} (hQ : q.card = q'.card ^ 2) (h3 : 3 ≤ q.card)
    (hk : k ≤ q'.exponent)
    (h : lieOrder (.F4 q') * k * 4 = q.card ^ 12 * ((q.card ^ 2 - 1) ^ 4 * (q.card ^ 2 + 1) ^ 2 *
      ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1)))) : False := by
  have hT : lieOrder (.F4 q') = q'.card ^ 24 * ((q'.card ^ 2 - 1) * (q'.card ^ 6 - 1) *
      (q'.card ^ 8 - 1) * (q'.card ^ 12 - 1)) / 1 := rfl
  have u4 := two_le_card q'
  have hexp : q'.exponent < q'.card := by
    rw [q'.card_def]; exact Nat.lt_pow_self q'.prime_p.one_lt
  rw [hT, Nat.div_one] at h
  set u := q'.card with hu
  set Q := q.card with hQd
  have e24 : u ^ 24 = Q ^ 12 := by rw [hQ]; ring
  have e6 : u ^ 6 = Q ^ 3 := by rw [hQ]; ring
  have e8 : u ^ 8 = Q ^ 4 := by rw [hQ]; ring
  have e12 : u ^ 12 = Q ^ 6 := by rw [hQ]; ring
  obtain ⟨f6, f4⟩ := fact_six h3
  rw [e24, e6, e8, e12, ← hQ, f6, f4] at h
  obtain ⟨x, hx⟩ : ∃ x, Q = x + 1 := ⟨Q - 1, by omega⟩
  have g2 : Q ^ 2 - 1 = x * (Q + 1) := by
    rw [mul_comm]; have := Nat.sq_sub_sq Q 1; simp only [one_pow] at this; rw [this]; congr 1; omega
  have g3 : Q ^ 3 - 1 = x * (Q ^ 2 + Q + 1) := by
    rw [hx]; refine Nat.sub_eq_of_eq_add ?_; ring
  rw [g2, g3, show Q - 1 = x by omega] at h
  set st := (Q ^ 2 - Q + 1) with hst
  have x0 : 0 < x := by omega
  have st0 : 0 < st := Nat.succ_pos _
  have hC : 0 < Q ^ 12 * x ^ 4 * (Q + 1) ^ 2 * (Q ^ 2 + 1) * st * (Q ^ 2 + Q + 1) := by positivity
  have h2 : 4 * k * (Q ^ 2 + Q + 1) = (Q + 1) ^ 2 * (Q ^ 2 + 1) := by
    refine Nat.eq_of_mul_eq_mul_left hC ?_
    linear_combination h
  have h4 : u ≤ Q := by rw [hQ]; nlinarith
  have h5 : k * 4 ≤ 4 * Q := by omega
  nlinarith [Nat.mul_le_mul_right (Q ^ 2 + Q + 1) h5]

/-- `PSL(3,q²)`: `w ∣ c_w` divides `|S|` twice and `|T|` once, so `w` divides `|Out T|`. -/
theorem no_A2 {d : LieTypeIndex} (hd : InD d) (hM : topM d = 12) {q' : PrimePower} {k e i : ℕ}
    (hQ : q'.card = d.fieldOrder ^ 2) (ha : q'.exponent = 2 * d.fieldExponent)
    (hk : k ∣ lieOut (.A 2 q')) (h : lieOrder (.A 2 q') * k * (d.fieldOrder ^ e * 2 ^ i) = lieOrder d) :
    False := by
  obtain ⟨-, -, -, -, -, -, hpr, hv⟩ := d_0 d hd
  obtain ⟨q, hq, a2, a3, a4, hst, -, h3, ho, -⟩ := InD.data hd
  obtain ⟨w, hw, ow, ow', -⟩ := hv 4 (by simp)
  have hwd := (hpr w hw).2.2.1.2 ow'
  have hS := (hpr w hw).2.2.2.2.2.1 hwd
  rw [if_neg (by omega)] at hS
  rw [a2] at hS ow' hwd hQ h
  obtain ⟨w1, w2, w3, w4⟩ := ord_facts hw h3 ow' (by norm_num)
  have hwQ := not_dvd_Q hw w1
  have hf := d.fieldExponent_pos
  have hw5 := Nat.le_of_dvd (by have := hw.two_le; omega) (primitive_prime_dvd hw (by omega) ow)
  -- `|T|_w ∣ c_w`
  have hT0 : lieOrder (.A 2 q') * k * (q.card ^ e * 2 ^ i) ≠ 0 := by
    rw [h]; exact (order_pos d hst).ne'
  have hTk : lieOrder (.A 2 q') * k ≠ 0 := left_ne_zero_of_mul hT0
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hTk
  have hTT : lieOrder (.A 2 q') ≠ 0 := left_ne_zero_of_mul hTk
  have h2' : ¬ w ∣ 2 := fun h ↦ w3 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).1 h)
  have hc0 : ¬ w ∣ q.card ^ e * 2 ^ i := ndm hw (fun h ↦ hwQ (hw.dvd_of_dvd_pow h))
    (fun h ↦ h2' (hw.dvd_of_dvd_pow h))
  obtain ⟨f6, f4⟩ := fact_six h3
  have hTw : rPart w (lieOrder (.A 2 q')) ≤ rPart w (dW q.card) := by
    have hst2 : (LieTypeIndex.A 2 q').InStandardRange := by
      rw [LieTypeIndex.inStandardRange_iff]; exact ⟨by norm_num, by norm_num⟩
    have h1 := order_mul_diag _ hst2
    have h4 : inndiagOrder (.A 2 q') = (q.card ^ 2) ^ 3 * ((q.card ^ 2 - 1) *
        ((q.card ^ 2 - 1) * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1))) * (q.card ^ 2 + 1)) := by
      have : inndiagOrder (.A 2 q') = q'.card ^ (2 * (2 + 1) / 2) *
        ∏ i ∈ Icc 2 (2 + 1), (q'.card ^ i - 1) := rfl
      rw [this, icc2.2.1, prod_pair (by norm_num), hQ, ← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl,
        show 2 * 3 = 6 by rfl, f4, f6]
      ring
    have hg0 : diagNumber (.A 2 q') ≠ 0 := (diag_pos _).ne'
    have hs0 : ∀ x y : ℕ, x * y ≠ 0 → rPart w x ≤ rPart w (x * y) := fun x y h ↦
      rPart_mono hw h (dvd_mul_right _ _)
    refine (hs0 _ _ (mul_ne_zero hTT hg0)).trans ?_
    have ndS : ¬ w ∣ q.card ^ 2 - q.card + 1 := fun h ↦ by
      have := (dS_iff h3 ho hw).1 ((val_na h3 ho hw w3 w2 hwQ).2.1 h); omega
    have ndT : ¬ w ∣ q.card ^ 2 + q.card + 1 := fun h ↦ by
      have := (dT_iff h3 ho hw).1 ((val_na h3 ho hw w3 w2 hwQ).2.2 h); omega
    have w4' := (dW_facts h3 ho).2.2.2
    have hb0 : q.card ^ 2 + 1 ≠ 0 := Nat.succ_ne_zero _
    have ha0 : q.card ^ 2 - 1 ≠ 0 := by have : 9 ≤ q.card ^ 2 := by nlinarith
                                        omega
    have hall : ¬ w ∣ (q.card ^ 2 - 1) *
        ((q.card ^ 2 - 1) * ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1))) :=
      ndm hw w2 (ndm hw w2 (ndm hw ndS ndT))
    rw [h1, h4, rPart_mul_left (fun h ↦ hwQ (hw.dvd_of_dvd_pow (hw.dvd_of_dvd_pow h)))
      (mul_ne_zero (fun h ↦ hall (by rw [h]; exact dvd_zero _)) hb0), rPart_mul_left hall hb0, ← w4',
      mul_comm (dW q.card), rPart_mul_left h2' (by rintro h0; rw [h0] at w4'; omega)]
  have h5 : rPart w (dW q.card) ^ 2 = rPart w (lieOrder (.A 2 q')) * rPart w k := by
    rw [← hS, ← h, TD.rPart_mul hTk (right_ne_zero_of_mul hT0), rPart_one_of hc0, mul_one,
      TD.rPart_mul hTT hk0]
  have hW0 : 0 < rPart w (dW q.card) := rPart_pos hw _
  have h6 : rPart w (dW q.card) ≤ rPart w k := by
    refine Nat.le_of_mul_le_mul_left ?_ hW0
    calc rPart w (dW q.card) * rPart w (dW q.card) = rPart w (dW q.card) ^ 2 := by ring
      _ ≤ _ := h5 ▸ Nat.mul_le_mul_right _ hTw
  have hwW : w ≤ rPart w (dW q.card) := by
    have hW : dW q.card ≠ 0 := by have := (dW_facts h3 ho).1; omega
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ _ := Nat.pow_le_pow_right hw.pos ((hw.dvd_iff_one_le_factorization hW).1 hwd)
  have hwk : w ∣ k := by
    by_contra h7
    rw [rPart_one_of h7] at h6; have := hw.two_le; omega
  have h8 := hwk.trans hk
  have h9 : lieOut (.A 2 q') = Nat.gcd (2 + 1) (q'.card - 1) * q'.exponent * 2 := rfl
  rw [h9] at h8
  rcases hw.dvd_mul.1 h8 with h8 | h8
  · rcases hw.dvd_mul.1 h8 with h8 | h8
    · exact w4 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_three).1 (h8.trans (Nat.gcd_dvd_left _ _)))
    · have := Nat.le_of_dvd q'.exponent_pos h8
      have := hw.two_le
      omega
  · exact h2' h8

end TrackE

open TrackE

theorem d_5 : D_5 := by
  intro d d' k e i ⟨hd, hd', hk, hei, h⟩ hch hprim
  obtain ⟨-, -, -, -, -, -, hpr, hv⟩ := d_0 d hd
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, htt, h3, ho, hM, hM', hSS⟩ := InD.form hd
  have hp := d.characteristic_prime
  have hc2' : d.characteristic ≠ 2 := by rw [a3]; exact hq
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  have a0 := d'.fieldExponent_pos
  have f0 := d.fieldExponent_pos
  have hS0 := (order_pos d hst).ne'
  have hT0 := (order_pos d' hd').ne'
  have hTS : lieOrder d' ∣ lieOrder d := h ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero, zero_mul] at h; exact hS0 h.symm
  have hTin : ∀ v : ℕ, v ∣ lieOrder d' → v ∣ inndiagOrder d' := fun v hv ↦ by
    rw [← order_mul_diag d' hd']; exact hv.mul_right _
  have ne_p : ∀ v j : ℕ, v.Prime → 3 ≤ j → orderOf (d.fieldOrder : ZMod v) = j →
      v ≠ d.characteristic ∧ v ≠ 2 := fun v j hv hj ho' ↦ by
    rw [a2] at ho'; rw [a3]
    have := ord_facts hv h3 ho' hj; exact ⟨this.1, this.2.2.1⟩
  obtain ⟨s, hs, os, os', -⟩ := hv 6 (by simp)
  obtain ⟨t, ht, ot, ot', -⟩ := hv 3 (by simp)
  obtain ⟨w, hw, ow, ow', -⟩ := hv 4 (by simp)
  have sT := hprim s 6 hs (by simp) os
  have tT := hprim t 3 ht (by simp) ot
  have wT := hprim w 4 hw (by simp) ow
  -- `aE = 6f`
  have hE : d'.fieldExponent * J1 d' = 6 * d.fieldExponent := by
    refine le_antisymm ?_ ?_
    · have := InD.a_le hd hd' hch hTS; omega
    · obtain ⟨j, h1, h2, h4⟩ := tab_le d' hd' hc2 hs (by rw [hch]; exact (ne_p s 6 hs (by norm_num) os').1)
        (hTin s sT)
      rw [hch, os] at h4
      exact (Nat.le_of_dvd (Nat.mul_pos a0 h1) h4).trans (Nat.mul_le_mul_left _ h2)
  -- the `p`-parts
  have v1 : (lieOrder d').factorization d.characteristic = d'.fieldExponent * lieN d' := by
    have := TD.rPart_char d' hd'
    rw [hch] at this; exact Nat.pow_right_injective hp.two_le this
  have v2 : (lieOrder d).factorization d.characteristic = d.fieldExponent * M := by
    have := TD.rPart_char d hst
    rw [← topM_eq d htt, hM] at this; exact Nat.pow_right_injective hp.two_le this
  have hQe : (d.fieldOrder ^ e * 2 ^ i).factorization d.characteristic = d.fieldExponent * e := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul]
    refine Nat.pow_right_injective hp.two_le (rPart_of_form hp (m := 2 ^ i) rfl fun h1 ↦ hc2' ?_)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1)
  have hQe0 : d.fieldOrder ^ e * 2 ^ i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by rw [a2]; omega)) (by positivity)
  have hb : d'.fieldExponent * lieN d' + k.factorization d.characteristic + d.fieldExponent * e =
      d.fieldExponent * M := by
    rw [← v1, ← v2, ← hQe, ← h, Nat.factorization_mul (mul_ne_zero hT0 hk0) hQe0,
      Nat.factorization_mul hT0 hk0]
    rfl
  obtain ⟨c, hc, hcM⟩ : ∃ c, M = 3 * c + e ∧ (c = 1 ∧ M = 9 ∨ c = 2 ∧ M = 12 ∨ c = 3 ∧ M = 9 ∧ e = 0 ∨
      c = 4 ∧ M = 12 ∧ e = 0) := by
    rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hei with ⟨rfl, -⟩ | rfl
    · exact ⟨3, rfl, by simp⟩
    · exact ⟨1, rfl, by simp⟩
    · exact ⟨4, rfl, by simp⟩
    · exact ⟨2, rfl, by simp⟩
  have hN : 2 * lieN d' = c * J1 d' := by
    refine index_prime_to_p d' hd' hc2 (b := k.factorization d.characteristic)
      (by rw [hch]; exact (Nat.ordProj_dvd k _).trans hk) ?_
    rw [hE]
    have : d.fieldExponent * M = 3 * (d.fieldExponent * c) + d.fieldExponent * e := by rw [hc]; ring
    have h1 : c * (6 * d.fieldExponent) = 6 * (d.fieldExponent * c) := by ring
    omega
  have tw : Tst d'.characteristic d'.fieldExponent w 4 d.fieldExponent :=
    ⟨hw, by rw [hch]; exact (ne_p w 4 hw (by norm_num) ow').1, by rw [hch]; exact hp, by rw [hch, ow]⟩
  have tt : Tst d'.characteristic d'.fieldExponent t 3 d.fieldExponent :=
    ⟨ht, by rw [hch]; exact (ne_p t 3 ht le_rfl ot').1, by rw [hch]; exact hp, by rw [hch, ot]⟩
  have hp' : ∀ q' : PrimePower, q'.p = q.p → q'.exponent = q.exponent → q' = q := fun q' h1 h2 ↦
    PrimePower.ext h1 h2
  -- the last step
  have fin : LikeS d d' → e = 0 → LikeS d d' ∧ k = 1 ∧ e = 0 := by
    intro hL he
    have hi : i = 0 := by rcases hei with ⟨-, h⟩ | h
                          · exact h
                          · omega
    refine ⟨hL, ?_, he⟩
    have ho' : lieOrder d' = lieOrder d := by
      rcases hL with rfl | ⟨n, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl
    rw [ho', he, hi, pow_zero, pow_zero, mul_one, mul_one] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hS0) (by rw [h, mul_one])
  by_cases hlow : c = 1 ∨ c = 2
  · exfalso
    obtain ⟨q', rfl, rfl⟩ := low_types hd' hc2 hlow hN hE tw (hTin w wT) tt
      (ne_p t 3 ht le_rfl ot').2 (hTin t tT)
    have ha : q'.exponent = 2 * d.fieldExponent := by
      have h1 : q'.exponent * (2 + 1) = 6 * d.fieldExponent := hE
      omega
    refine no_A2 hd (by omega) (q' := q') ?_ ha hk h
    have h1 : q'.p = d.characteristic := hch
    rw [q'.card_def, h1, ha, LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul, mul_comm]
  have hc34 : c = 3 ∧ M = 9 ∧ e = 0 ∨ c = 4 ∧ M = 12 ∧ e = 0 := by omega
  obtain ⟨e', hR, r, hr, hrp, hrT, hro⟩ := exists_row d' hd' hc2 (by omega) hN
  rw [hch] at hrp hro
  obtain ⟨J, hJJ⟩ : ∃ J, J = J1 d' := ⟨_, rfl⟩
  rw [← hJJ] at hR hE
  -- the order of `p` modulo `r`
  obtain ⟨j, hj, hrj⟩ : ∃ j, (j = 2 ∨ j = 4 ∨ j = 6) ∧
      orderOf (d.characteristic : ZMod r) ∣ d.fieldExponent * j := by
    have hQ : ∀ j, orderOf (d.fieldOrder : ZMod r) ∣ j →
        orderOf (d.characteristic : ZMod r) ∣ d.fieldExponent * j := fun j h1 ↦ by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← Nat.cast_pow,
        ← LieTypeIndex.fieldOrder_eq_characteristic_pow]
      exact orderOf_dvd_iff_pow_eq_one.1 h1
    obtain ⟨r1, r2, r3, -, -, -, r7⟩ := hpr r hr
    rcases r7 (hrT.trans hTS) with h1 | h1 | h1
    · exact absurd h1 hrp
    · exact ⟨2, by simp, hQ 2 ((Item4.dvd_pow_sub_one (by rw [a2]; omega) 2).1 h1)⟩
    · rcases hr.dvd_mul.1 h1 with h1 | h1
      · rcases hr.dvd_mul.1 h1 with h1 | h1
        · exact ⟨6, by simp, hQ 6 (r1.1 h1).dvd⟩
        · exact ⟨6, by simp, hQ 6 (by rw [r2.1 h1]; norm_num)⟩
      · exact ⟨4, by simp, hQ 4 (r3.1 h1).dvd⟩
  rw [hro] at hrj
  obtain ⟨k', hk'⟩ := index_test (J := 6) (by rw [hE]; ring) f0 (by norm_num) hrj
  rcases hc34 with ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, he⟩
  · refine fin ?_ he
    obtain ⟨q', h4⟩ := Row.three hR hj hk'
    obtain ⟨-, h5⟩ : _ ∧ (d = .C 3 q ∨ d = .B 3 q) := by
      rcases hM' with ⟨-, -, -, -, h5⟩ | ⟨h5, -⟩
      · exact ⟨trivial, h5⟩
      · omega
    have hJ6 : J = 6 := by rw [hJJ]; rcases h4 with rfl | rfl <;> rfl
    have hqq : q' = q := by
      refine hp' q' ?_ ?_
      · rcases h4 with rfl | rfl <;> exact hch.trans a3
      · have h6 : d'.fieldExponent = q'.exponent := by rcases h4 with rfl | rfl <;> rfl
        rw [hJ6, h6, a4] at hE; omega
    subst hqq
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl
    · exact .inr ⟨3, q', .inr ⟨rfl, rfl⟩⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨3, q', .inl ⟨rfl, rfl⟩⟩
  · refine fin ?_ he
    obtain ⟨-, rfl, rfl, rfl, h5⟩ : _ ∧ g = 4 ∧ m = 4 ∧ n = 2 ∧ d = .D 4 q := by
      rcases hM' with ⟨h5, -⟩ | ⟨-, h5⟩
      · omega
      · exact ⟨trivial, h5⟩
    have hi : i = 0 := by rcases hei with ⟨-, h⟩ | h
                          · exact h
                          · omega
    obtain ⟨q', rfl | rfl | rfl⟩ := Row.four hR hj hk'
    · left
      have hJ6 : J = 6 := hJJ
      have h6 : q'.exponent * J = 6 * d.fieldExponent := hE
      rw [hJ6, a4] at h6
      rw [h5, hp' q' (hch.trans a3) (by omega)]
    · exfalso
      have hJ6 : J = 12 := hJJ
      have h6 : q'.exponent * J = 6 * d.fieldExponent := hE
      rw [hJ6] at h6
      have h7 : q'.p = q.p := hch.trans a3
      have h8 : lieOut (.F4 q') = 1 * q'.exponent * (if q'.p = 2 then 2 else 1) := rfl
      rw [h8, h7, if_neg hq, one_mul, mul_one] at hk
      refine no_F4 (q := q) (q' := q') (k := k) ?_ h3 (Nat.le_of_dvd q'.exponent_pos hk) ?_
      · rw [q.card_def, q'.card_def, h7, ← pow_mul, ← a4]; congr 1; omega
      · rw [he, hi, pow_zero, pow_zero, mul_one, mul_one] at h
        rw [h]; exact hSS
    · exfalso
      have hJ6 : J = 18 := hJJ
      have h6 : q'.exponent * J = 6 * d.fieldExponent := hE
      rw [hJ6] at h6
      have t2 := (ne_p t 3 ht le_rfl ot').2
      have h9 : t ∣ inndiagOrder (.twistedE6 q') := hTin t tT
      simp only [inndiagOrder] at h9
      have h9 := Tst.q (q' := q') tt h9
      have h6' : q'.exponent * 18 = 6 * d.fieldExponent := h6
      have cm : ∀ {i}, t ∣ q'.card ^ i - 1 → 3 * 18 ∣ 6 * i := fun h ↦ Tst.minus (q' := q') tt h6' h
      have cp : ∀ {i}, t ∣ q'.card ^ i + 1 → 3 * 18 ∣ 6 * (2 * i) := fun h ↦ Tst.plus (q' := q') tt h6' h
      rcases ht.dvd_mul.1 h9 with h9 | h9
      · rcases ht.dvd_mul.1 h9 with h9 | h9
        · rcases ht.dvd_mul.1 h9 with h9 | h9
          · rcases ht.dvd_mul.1 h9 with h9 | h9
            · rcases ht.dvd_mul.1 h9 with h9 | h9
              · have := cm h9; omega
              · have := cp h9; omega
            · have := cm h9; omega
          · have := cm h9; omega
        · have h10 : t ∣ q'.card ^ 9 - 1 := by
            rw [pp_card q']
            refine dm q'.prime_p.pos ?_
            have h11 : (LieTypeIndex.twistedE6 q').characteristic = q'.p := rfl
            rw [← h11, tt.ord]; exact dvd_of_eq (by omega)
          exact TrackE.no_common ht t2 ((z_sub (by have := two_le_card q'; omega) h10).symm.trans (z_add h9))
      · have := cm h9; omega

end Kourovka.Blueprint
