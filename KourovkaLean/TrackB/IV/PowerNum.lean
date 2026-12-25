import KourovkaLean.TrackB.IV.Numbers
import KourovkaLean.TrackB.IV.Orders

/-!
# Part IV: `IV_L_num` and `IV_71_num`
-/

namespace Kourovka.Blueprint.TB4

open Allowed TD
open TauCeti (LieTypeIndex PrimePower)

theorem rp_odd {r f a N R m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : a + 1 = 2 ^ f) (hrm : ¬ r ∣ m)
    (hR : R ≠ 0) (hm : m ≠ 0) : rPart r ((a + 1) ^ N * R * m) = rPart r R := by
  have h1 : ¬ r ∣ (a + 1) ^ N := by
    rw [ha, ← pow_mul]
    exact fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
  rw [rPart_mul (mul_ne_zero (by positivity) hR) hm, rPart_mul (by positivity) hR,
    rPart_one_of h1, rPart_one_of hrm, one_mul, mul_one]

theorem rp_two {f a N R m : ℕ} (ha : a + 1 = 2 ^ f) (hR : ¬ 2 ∣ R) (hm : ¬ 2 ∣ m) :
    rPart 2 ((a + 1) ^ N * R * m) = 2 ^ (f * N) :=
  rPart_two_of_form (m := R * m) (by rw [ha, ← pow_mul, mul_assoc])
    (fun h ↦ (Nat.prime_two.dvd_mul.1 h).elim hR hm)

theorem rp_mul_le {r a b A B : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : rPart r a ≤ A)
    (h2 : rPart r b ≤ B) : rPart r (a * b) ≤ A * B := by
  rw [rPart_mul ha hb]; exact Nat.mul_le_mul h1 h2

/-- `r = 2`: no power between. -/
theorem two_none {f N k m n : ℕ} (hk : 1 ≤ k) (hn : rPart 2 n = 2 ^ (f * N)) (h1 : 2 ^ k < rPart 2 n)
    (h2 : 2 ^ k ≡ 1 [MOD m]) (he : orderOf (2 : ZMod m) = N * f) : False := by
  obtain ⟨h3, h4⟩ := two_pow_bound hn h1 h2 he
  have := Nat.le_of_dvd hk h3
  rw [mul_comm f N] at h4; omega

theorem odd_dvd {n : ℕ} (h : n % 2 = 1) : ¬ 2 ∣ n := by omega

set_option maxHeartbeats 2000000 in
theorem num_A (n : ℕ) (q : PrimePower) (d : LieTypeIndex) (hdd : d = .A n q) (hd : InIVcl (.A n q)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inl hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.A n q) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.A n q) ≠ 0 := by have := hiv.1; omega
  obtain ⟨rfl, hp, h4⟩ := hd
  obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
  obtain ⟨m, D, e1, -, hD, e2, e3, e4, e5⟩ := data_A ha ho
  rw [e1] at hrm h2 hm2 hm0 hmodd
  obtain ⟨o2, -, -⟩ := odd_quad ho
  have h3a : 3 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have hge : a ^ 2 + 3 * a + 3 ≤ m * 3 := e2 ▸ Nat.mul_le_mul_left _ (by omega)
  by_cases hr2 : r = 2
  · subst hr2
    have hn : rPart 2 (lieOrder (.A 2 q)) = 2 ^ (q.exponent * 3) := by
      rw [e5]
      exact rp_two haf (odd_dvd (by rw [Nat.mul_mod, o2]; omega)) hm2
    rcases Nat.lt_or_ge 2 q.exponent with h5 | h5
    · refine (two_none hk hn h1 h2 ?_).elim
      have := (iv_O q.exponent (by omega)).1 (by omega) (by omega)
      rw [← haf, ← e4] at this; exact this
    · have h6 : q.exponent = 2 := by omega
      rw [h6] at haf hn
      have h7 : a = 3 := by omega
      subst h7
      have h8 : m = 7 := by
        rcases hD with rfl | rfl <;> omega
      rw [hn] at h1
      have h9 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).1 h1
      rw [h8] at h2
      have : k = 3 := by
        interval_cases k <;> first | rfl | exact absurd h2 (by decide)
      exact .inl ⟨q, rfl, ha, rfl, this⟩
  · exfalso
    obtain ⟨-, -, h5⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
    rw [e5, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5
    have h6 := h5.trans (rp_max hr (by positivity) (by positivity)
      (fun h ↦ hr2 (ab (dvd_pow' hr h.1) h.2)))
    have h7 : rPart r (a ^ 2) ≤ a ^ 2 := rPart_le (by positivity)
    have h8 : rPart r (a + 2) ≤ a + 2 := rPart_le (by positivity)
    rcases le_max_iff.1 h6 with h | h <;> nlinarith

set_option maxHeartbeats 2000000 in
theorem num_twistedA (n : ℕ) (q : PrimePower) (d : LieTypeIndex) (hdd : d = .twistedA n q) (hd : InIVcl (.twistedA n q)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inl hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.twistedA n q) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.twistedA n q) ≠ 0 := by have := hiv.1; omega
  obtain ⟨rfl, hp, h4⟩ := hd
  obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
  obtain ⟨m, D, e1, e0, hD, e2, e3, e5⟩ := data_2A ha (by omega)
  have hm1 := hiv.1
  rw [e1] at hrm h2 hm2 hm0 hmodd hm1
  obtain ⟨o2, -, -⟩ := odd_quad ho
  have h3a : 3 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have hge : a ^ 2 + a + 1 ≤ m * 3 := e2 ▸ Nat.mul_le_mul_left _ (by omega)
  by_cases hr2 : r = 2
  · subst hr2
    exfalso
    have hn : rPart 2 (lieOrder (.twistedA 2 q)) = 2 ^ (q.exponent * 3) := by
      rw [e5]
      exact rp_two haf (odd_dvd (by rw [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, ho])) hm2
    obtain ⟨h5, h6⟩ := two_pow_bound hn h1 h2 ((iv_O q.exponent (by omega)).2.1 hf2 D m
      (by rw [← haf]; exact .inr e0) (by rw [e2, ← haf, tri_e]) hm1 e3)
    have := Nat.le_of_dvd hk h5
    omega
  · exfalso
    obtain ⟨-, -, h5⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
    rw [e5, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5
    have h6 := h5.trans (rp_max hr (by positivity) (by positivity)
      (fun h ↦ hr2 (ab h.2 (dvd_pow' hr h.1))))
    have h7 : rPart r ((a + 2) ^ 2) ≤ (a + 2) ^ 2 := rPart_le (by positivity)
    have h8 : rPart r a ≤ a := rPart_le (by omega)
    rcases le_max_iff.1 h6 with h | h <;> nlinarith

set_option maxHeartbeats 2000000 in
theorem num_B (n : ℕ) (q : PrimePower) (d : LieTypeIndex) (hdd : d = .B n q) (hd : InIVcl (.B n q)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inl hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.B n q) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.B n q) ≠ 0 := by have := hiv.1; omega
  obtain ⟨rfl, hp, h4⟩ := hd
  obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
  obtain ⟨e1, e5⟩ := data_B ha ho
  have ha0 : 0 < a := by omega
  rw [e1] at hrm h2 hm2 hm0 hmodd
  obtain ⟨o2, -, -⟩ := odd_quad ho
  by_cases hr2 : r = 2
  · subst hr2
    refine (two_none hk (N := 4) (f := q.exponent) ?_ h1 h2 ?_).elim
    · rw [e5]
      exact rp_two haf (odd_dvd (by rw [Nat.mul_mod, o2, Nat.pow_mod, Nat.add_mod, ho])) hm2
    · have := (iv_O q.exponent (by omega)).2.2.1
      rw [← haf, show (a + 1) ^ 2 + 1 = a ^ 2 + 2 * a + 2 by ring] at this
      exact this
  · exfalso
    obtain ⟨-, -, h5⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
    rw [e5, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5
    have h6 := h5.trans (rp_max hr (by positivity) (by positivity)
      (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2))))
    have h7 : rPart r ((a + 2) ^ 2) ≤ (a + 2) ^ 2 := rPart_le (by positivity)
    have h8 : rPart r (a ^ 2) ≤ a ^ 2 := rPart_le (by positivity)
    rcases le_max_iff.1 h6 with h | h <;> nlinarith

set_option maxHeartbeats 2000000 in
theorem num_G2 (q : PrimePower) (d : LieTypeIndex) (hdd : d = .G2 q) (hd : InIVex (.G2 q)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inr hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.G2 q) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.G2 q) ≠ 0 := by have := hiv.1; omega
  obtain ⟨hp, h4⟩ := hd
  obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
  obtain ⟨e1, e5⟩ := data_G ha
  obtain ⟨o2, -, -⟩ := odd_quad ho
  have h3a : 3 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have o3 : ¬ 2 ∣ a ^ 2 * (a + 2) ^ 2 :=
    odd_dvd (by rw [Nat.mul_mod, o2, Nat.pow_mod, Nat.add_mod, ho])
  have h7 : rPart r ((a + 2) ^ 2) ≤ (a + 2) ^ 2 := rPart_le (by positivity)
  have h8 : rPart r (a ^ 2) ≤ a ^ 2 := rPart_le (by positivity)
  have h9 : rPart r (a ^ 2 + 3 * a + 3) ≤ a ^ 2 + 3 * a + 3 := rPart_le (by positivity)
  have h10 : rPart r (a ^ 2 + a + 1) ≤ a ^ 2 + a + 1 := rPart_le (by positivity)
  split_ifs at e1 with h3
  · rw [e1] at hrm h2 hm2 hm0 hmodd
    exfalso
    have e6 : lieOrder (.G2 q) = (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + 3 * a + 3)) *
        (a ^ 2 + a + 1) := by rw [e5]; ring
    by_cases hr2 : r = 2
    · subst hr2
      refine two_none hk (N := 6) (f := q.exponent) ?_ h1 h2 ?_
      · rw [e6]
        exact rp_two haf (fun h ↦ (Nat.prime_two.dvd_mul.1 h).elim o3 (odd_dvd (by omega))) hm2
      · refine (iv_O q.exponent (by omega)).2.1 hf2 1 _ (.inl rfl) (by rw [← haf, tri_e, mul_one])
          (by nlinarith) ?_
        obtain ⟨b, hb⟩ : ∃ b, a = 3 * b := ⟨a / 3, by omega⟩
        subst hb
        rw [show (3 * b) ^ 2 = 3 * (3 * b ^ 2) by ring]
        omega
    obtain ⟨h5, h5', h6⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
    rw [e6, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5' h6
    have hx := rp_max hr (show a ^ 2 ≠ 0 by positivity) (show (a + 2) ^ 2 ≠ 0 by positivity)
      (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
    by_cases hr3 : r = 3
    · subst hr3
      have hx1 : rPart 3 ((a + 2) ^ 2) = 1 := rPart_one_of fun h ↦ by
        have := dvd_pow' hr h; omega
      have hx2 := three_part (show a ^ 2 + 3 * a + 3 ≠ 0 by positivity) (nine_c a)
      have hx3 : rPart 3 (a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + 3 * a + 3)) ≤ a ^ 2 * 1 * 3 :=
        rp_mul_le (by positivity) (by positivity)
          (rp_mul_le (by positivity) (by positivity) h8 hx1.le) hx2
      nlinarith
    · have hy := h6.trans (rp_max hr (by positivity) (by positivity) (fun h ↦ by
        rcases hr.dvd_mul.1 h.1 with h' | h'
        · exact hr3 (ac (dvd_pow' hr h') h.2)
        · exact bc (dvd_pow' hr h') h.2))
      rcases le_max_iff.1 hy with h | h
      · rcases le_max_iff.1 (h.trans hx) with h | h <;> nlinarith
      · nlinarith
  · rw [e1] at hrm h2 hm2 hm0 hmodd
    have hq3 : ¬ 3 ∣ a + 1 := by
      intro h
      rw [haf] at h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    have e6 : lieOrder (.G2 q) = (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + a + 1)) *
        (a ^ 2 + 3 * a + 3) := by rw [e5]; ring
    by_cases hr2 : r = 2
    · subst hr2
      have hn : rPart 2 (lieOrder (.G2 q)) = 2 ^ (q.exponent * 6) := by
        rw [e6]
        exact rp_two haf (fun h ↦ (Nat.prime_two.dvd_mul.1 h).elim o3 (odd_dvd (by omega))) hm2
      have hf3 : q.exponent ≠ 2 := by rintro h; rw [h] at haf; omega
      have h11 := (iv_O q.exponent (by omega)).1 (by omega) hf3
      have hg : Nat.gcd 3 (a + 1 - 1) = 1 := by
        rw [Nat.add_sub_cancel]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
      rw [← haf, hg, Nat.div_one, tri_c] at h11
      obtain ⟨⟨j, hj⟩, h12⟩ := two_pow_bound hn h1 h2 h11
      refine .inr (.inr ⟨q, rfl, by omega, rfl, ?_⟩)
      have hj1 : j = 1 := by
        rcases Nat.lt_or_ge j 2 with h | h
        · interval_cases j <;> omega
        · have := Nat.mul_le_mul_left (3 * q.exponent) h
          omega
      rw [hj, hj1, mul_one]
    exfalso
    obtain ⟨h5, h5', h6⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
    rw [e6, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5' h6
    have hx := rp_max hr (show a ^ 2 ≠ 0 by positivity) (show (a + 2) ^ 2 ≠ 0 by positivity)
      (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
    by_cases hr3 : r = 3
    · subst hr3
      have hx1 : rPart 3 (a ^ 2) = 1 := rPart_one_of fun h ↦ by
        have := dvd_pow' hr h; omega
      have hx2 := three_part (show a ^ 2 + a + 1 ≠ 0 by positivity) (nine_e a)
      have hx3 : rPart 3 (a ^ 2 * (a + 2) ^ 2 * (a ^ 2 + a + 1)) ≤ 1 * (a + 2) ^ 2 * 3 :=
        rp_mul_le (by positivity) (by positivity)
          (rp_mul_le (by positivity) (by positivity) hx1.le h7) hx2
      nlinarith
    · have hy := h6.trans (rp_max hr (by positivity) (by positivity) (fun h ↦ by
        rcases hr.dvd_mul.1 h.1 with h' | h'
        · exact ae (dvd_pow' hr h') h.2
        · exact hr3 (be (dvd_pow' hr h') h.2)))
      rcases le_max_iff.1 hy with h | h
      · rcases le_max_iff.1 (h.trans hx) with h | h <;> nlinarith
      · nlinarith

set_option maxHeartbeats 2000000 in
theorem num_trialityD4 (q : PrimePower) (d : LieTypeIndex) (hdd : d = .trialityD4 q) (hd : InIVex (.trialityD4 q)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inr hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.trialityD4 q) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.trialityD4 q) ≠ 0 := by have := hiv.1; omega
  obtain ⟨a, ha, haf, hf1, -, ho⟩ := card_form (k := 1) hd (two_le_card q)
  obtain ⟨e1, e5⟩ := data_D ha
  rw [e1] at hrm h2 hm2 hm0 hmodd
  obtain ⟨o2, o3, o4⟩ := odd_quad ho
  have ha1 : 1 ≤ a := by omega
  have ha0 : 0 < a := by omega
  by_cases hr2 : r = 2
  · subst hr2
    refine (two_none hk (N := 12) (f := q.exponent) ?_ h1 h2 ?_).elim
    · rw [e5]
      refine rp_two haf (odd_dvd ?_) hm2
      have c1 : (a ^ 2 + 3 * a + 3) % 2 = 1 := by omega
      have c2 : (a ^ 2 + a + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, Nat.mul_mod (a ^ 2), o2, Nat.mul_mod ((a ^ 2 + 3 * a + 3) ^ 2),
        Nat.pow_mod (a + 2), Nat.add_mod a 2, ho, Nat.pow_mod (a ^ 2 + 3 * a + 3), c1,
        Nat.pow_mod (a ^ 2 + a + 1), c2]
    · have := (iv_O q.exponent hf1).2.2.2
      rw [← haf, tri_h] at this; exact this
  obtain ⟨h5, h5', h6⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
  rw [e5, rp_odd hr hr2 haf hrm (by positivity) hm0] at h5' h6
  have h7 : rPart r ((a + 2) ^ 2) ≤ (a + 2) ^ 2 := rPart_le (by positivity)
  have h8 : rPart r (a ^ 2) ≤ a ^ 2 := rPart_le (by positivity)
  have h9 : rPart r ((a ^ 2 + 3 * a + 3) ^ 2) ≤ (a ^ 2 + 3 * a + 3) ^ 2 := rPart_le (by positivity)
  have h10 : rPart r ((a ^ 2 + a + 1) ^ 2) ≤ (a ^ 2 + a + 1) ^ 2 := rPart_le (by positivity)
  have hx := rp_max hr (show a ^ 2 ≠ 0 by positivity) (show (a + 2) ^ 2 ≠ 0 by positivity)
    (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
  have hx' := rp_max hr (show (a ^ 2 + 3 * a + 3) ^ 2 ≠ 0 by positivity)
    (show (a ^ 2 + a + 1) ^ 2 ≠ 0 by positivity)
    (fun h ↦ hr2 (ce (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
  by_cases hr3 : r = 3
  · subst hr3
    have hq3 : ¬ 3 ∣ a + 1 := by
      intro h
      rw [haf] at h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    have hxc := three_part (show a ^ 2 + 3 * a + 3 ≠ 0 by positivity) (nine_c a)
    have hxe := three_part (show a ^ 2 + a + 1 ≠ 0 by positivity) (nine_e a)
    have hxc' : rPart 3 ((a ^ 2 + 3 * a + 3) ^ 2) ≤ 9 := by
      rw [rPart_pow]; exact (Nat.pow_le_pow_left hxc 2).trans (by norm_num)
    have hxe' : rPart 3 ((a ^ 2 + a + 1) ^ 2) ≤ 9 := by
      rw [rPart_pow]; exact (Nat.pow_le_pow_left hxe 2).trans (by norm_num)
    have hxt : rPart 3 (a ^ 2 * (a + 2) ^ 2 * ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2)) ≤
        (a + 2) ^ 2 * 9 := by
      refine rp_mul_le (by positivity) (by positivity) (hx.trans (max_le (h8.trans ?_) h7))
        (hx'.trans (max_le hxc' hxe'))
      nlinarith
    have h11 : 3 ^ k ≤ 3 * (a + 2) ^ 2 := by
      have := h5'.trans hxt; omega
    have ha1' : a = 1 := by
      by_contra h
      have h3a : 3 ≤ a := by omega
      have h12 := h5.trans h11
      have h13 : 9 * a ^ 2 ≤ a ^ 4 := by nlinarith [Nat.mul_le_mul_right (a ^ 2) (Nat.pow_le_pow_left h3a 2)]
      nlinarith
    subst ha1'
    have h12 : 3 ^ k = 3 ^ 3 := by norm_num at h5 h11 ⊢; omega
    exact .inr (.inl ⟨q, rfl, ha, rfl, Nat.pow_right_injective (by norm_num) h12⟩)
  · exfalso
    have hy := h6.trans (rp_max hr (by positivity) (by positivity) (fun h ↦ by
        rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
        · exact hr3 (ac (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact ae (dvd_pow' hr h') (dvd_pow' hr h'')
        · exact bc (dvd_pow' hr h') (dvd_pow' hr h'')
        · exact hr3 (be (dvd_pow' hr h') (dvd_pow' hr h''))))
    have b1 : (a ^ 2 + 3 * a + 3) ^ 2 = a ^ 4 + 6 * a ^ 3 + 15 * a ^ 2 + 18 * a + 9 := by ring
    have b2 : (a ^ 2 + a + 1) ^ 2 = a ^ 4 + 2 * a ^ 3 + 3 * a ^ 2 + 2 * a + 1 := by ring
    have b3 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    have b4 : a ≤ a ^ 2 := by nlinarith
    have b5 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha1 (by norm_num)
    have b6 : a ^ 3 ≤ a ^ 4 := Nat.pow_le_pow_right ha1 (by norm_num)
    replace h9 := h9.trans b1.le; replace h10 := h10.trans b2.le; replace h7 := h7.trans b3.le
    have hz := hy.trans (max_le_max hx hx')
    simp only [le_max_iff] at hz
    rcases hz with (h | h) | (h | h) <;> omega

set_option maxHeartbeats 2000000 in
theorem num_reeF4 (n : ℕ) (d : LieTypeIndex) (hdd : d = .reeF4 n) (hd : InIVex (.reeF4 n)) (r k : ℕ)
    (hr : r.Prime) (hrm : ¬ r ∣ ivM d) (hk : 1 ≤ k) (h1 : r ^ k < rPart r (lieOrder d))
    (h2 : r ^ k ≡ 1 [MOD ivM d]) :
      (∃ q, d = .A 2 q ∧ q.card = 4 ∧ r = 2 ∧ k = 3) ∨
      (∃ q, d = .trialityD4 q ∧ q.card = 2 ∧ r = 3 ∧ k = 3) ∨
      ∃ q, d = .G2 q ∧ q.card % 3 = 2 ∧ r = 2 ∧ k = 3 * q.exponent := by
  subst hdd
  haveI := Fact.mk hr
  have hiv := iv_m _ (.inr hd)
  have hmodd := hiv.2.1
  have hm2 : ¬ 2 ∣ ivM (.reeF4 n) := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmodd
  have hm0 : ivM (.reeF4 n) ≠ 0 := by have := hiv.1; omega
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 ^ (2 * n + 1) :=
    ⟨2 ^ (2 * n + 1) - 1, by have := Nat.one_le_two_pow (n := 2 * n + 1); omega⟩
  have ho : a % 2 = 1 := by have := pow_succ 2 (2 * n); omega
  obtain ⟨e1, e5⟩ := data_F ha.symm
  rw [e1] at hrm h2 hm2 hm0 hmodd
  obtain ⟨o2, o3, o4⟩ := odd_quad ho
  have ha1 : 1 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have h3 : a % 3 = 1 := by
    have h6 : (2 ^ (2 * n + 1)) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
    omega
  exfalso
  by_cases hr2 : r = 2
  · subst hr2
    refine two_none hk (N := 12) (f := 2 * n + 1) ?_ h1 h2 ?_
    · rw [e5]
      refine rp_two ha (odd_dvd ?_) hm2
      have c1 : (a ^ 2 + 2 * a + 2) % 2 = 1 := by omega
      have c2 : (a ^ 2 + a + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, Nat.mul_mod (a ^ 2), o2, Nat.mul_mod ((a ^ 2 + 2 * a + 2) ^ 2),
        Nat.pow_mod (a + 2), Nat.add_mod a 2, ho, Nat.pow_mod (a ^ 2 + 2 * a + 2), c1, c2]
    · have := (iv_O (2 * n + 1) (by omega)).2.2.2
      rw [← ha, tri_h] at this; exact this
  obtain ⟨h5, h5', h6⟩ := odd_pow_bound hr hr2 hk hmodd h1 h2
  rw [e5, rp_odd hr hr2 ha hrm (by positivity) hm0] at h5' h6
  have h7 : rPart r ((a + 2) ^ 2) ≤ (a + 2) ^ 2 := rPart_le (by positivity)
  have h8 : rPart r (a ^ 2) ≤ a ^ 2 := rPart_le (by positivity)
  have h9 : rPart r ((a ^ 2 + 2 * a + 2) ^ 2) ≤ (a ^ 2 + 2 * a + 2) ^ 2 := rPart_le (by positivity)
  have h10 : rPart r (a ^ 2 + a + 1) ≤ a ^ 2 + a + 1 := rPart_le (by positivity)
  have hx := rp_max hr (show a ^ 2 ≠ 0 by positivity) (show (a + 2) ^ 2 ≠ 0 by positivity)
    (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
  have hx' := rp_max hr (show (a ^ 2 + 2 * a + 2) ^ 2 ≠ 0 by positivity)
    (show a ^ 2 + a + 1 ≠ 0 by positivity) (fun h ↦ eg h.2 (dvd_pow' hr h.1))
  have b1 : (a ^ 2 + 2 * a + 2) ^ 2 = a ^ 4 + 4 * a ^ 3 + 8 * a ^ 2 + 8 * a + 4 := by ring
  have b3 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
  have b4 : a ≤ a ^ 2 := by nlinarith
  have b5 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha1 (by norm_num)
  have b6 : a ^ 3 ≤ a ^ 4 := Nat.pow_le_pow_right ha1 (by norm_num)
  by_cases hr3 : r = 3
  · subst hr3
    have hxe := three_part (show a ^ 2 + a + 1 ≠ 0 by positivity) (nine_e a)
    have hg : rPart 3 ((a ^ 2 + 2 * a + 2) ^ 2) = 1 := rPart_one_of fun h ↦ by
      have h6 := Nat.mod_eq_zero_of_dvd (dvd_pow' hr h)
      rw [Nat.add_mod, Nat.add_mod (a ^ 2), Nat.pow_mod, Nat.mul_mod, h3] at h6
      norm_num at h6
    have ha3 : rPart 3 (a ^ 2) = 1 := rPart_one_of fun h ↦ by
      have := dvd_pow' hr h; omega
    have hxt : rPart 3 (a ^ 2 * (a + 2) ^ 2 * ((a ^ 2 + 2 * a + 2) ^ 2 * (a ^ 2 + a + 1))) ≤
        1 * (a + 2) ^ 2 * (1 * 3) :=
      rp_mul_le (by positivity) (by positivity)
        (rp_mul_le (by positivity) (by positivity) ha3.le h7)
        (rp_mul_le (by positivity) (by positivity) hg.le hxe)
    have := h5'.trans hxt
    rw [b3] at this
    omega
  · have hy := h6.trans (rp_max hr (by positivity) (by positivity) (fun h ↦ by
        rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
        · exact hr2 (ag (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact ae (dvd_pow' hr h') h''
        · exact hr2 (bg (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact hr3 (be (dvd_pow' hr h') h'')))
    replace h9 := h9.trans b1.le; replace h7 := h7.trans b3.le
    have hz := hy.trans (max_le_max hx hx')
    simp only [le_max_iff] at hz
    rcases hz with (h | h) | (h | h) <;> omega

theorem iv_L_num : IV_L_num := by
  refine ⟨fun d hd r k hr hrm hk h1 h2 ↦ ?_, by decide, fun q hp h4 h3 ↦ ?_⟩
  · cases d <;> simp only [InIVcl, InIVex, or_false, false_or] at hd
    case A n q => exact num_A n q _ rfl hd r k hr hrm hk h1 h2
    case twistedA n q => exact num_twistedA n q _ rfl hd r k hr hrm hk h1 h2
    case B n q => exact num_B n q _ rfl hd r k hr hrm hk h1 h2
    case G2 q => exact num_G2 q _ rfl hd r k hr hrm hk h1 h2
    case trialityD4 q => exact num_trialityD4 q _ rfl hd r k hr hrm hk h1 h2
    case reeF4 n => exact num_reeF4 n _ rfl hd r k hr hrm hk h1 h2
  · obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨o2, -, -⟩ := odd_quad ho
    have h3a : 3 ≤ a := by omega
    rw [ha, tri_e]
    have h5 : ∃ u : ℕ, u.Prime ∧ u ≠ 3 ∧ u ∣ a ^ 2 + a + 1 := by
      by_contra hno
      push Not at hno
      have h6 := Nat.eq_prime_pow_of_unique_prime_dvd (n := a ^ 2 + a + 1) (p := 3) (by omega)
        (fun {d} hd h ↦ by_contra fun h' ↦ hno d hd h' h)
      set j := (a ^ 2 + a + 1).primeFactorsList.length
      have h7 : j < 2 := by
        by_contra h7
        refine nine_e a ?_
        rw [h6]; exact pow_dvd_pow 3 (show 2 ≤ j by omega)
      have h8 : 3 ^ j ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← h6] at h8
      nlinarith
    obtain ⟨u, hu, hu3, hud⟩ := h5
    refine ⟨u, hu, hu3, hud, fun h6 ↦ ?_⟩
    have h7 : u ∣ (a + 1) ^ 3 + 1 := hud.trans ⟨a + 2, by ring⟩
    have h8 : u ∣ (a + 1) ^ 3 - 1 := by
      have := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).1 h6.symm
      rwa [mul_comm 3, pow_mul, ← haf] at this
    have h9 : u ∣ 2 := by
      have h10 := Nat.dvd_sub h7 h8
      have : (a + 1) ^ 3 + 1 - ((a + 1) ^ 3 - 1) = 2 := by have := pw a 3; omega
      rwa [this] at h10
    have := (Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 h9
    subst this
    omega

theorem iv_71_num : IV_71_num := by
  intro n hn
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (n + 1) := ⟨_, rfl⟩
  have h1 : s ^ 2 = 2 * x := by rw [hs, hx, ← pow_mul, ← pow_succ']; congr 1; ring
  have h2 : 2 * s ≤ x := by
    rw [hs, hx, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have h3 : 4 ≤ s := by
    rw [hs]; calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hle : s * (x + 1) ≤ x ^ 2 + x := by nlinarith
  rw [reePlus, reeMinus, ivM, ← hx, ← hs]
  obtain ⟨M, hM⟩ : ∃ M, M = x ^ 2 + x + 1 - s * (x + 1) := ⟨_, rfl⟩
  have hM' : M + s * (x + 1) = x ^ 2 + x + 1 := by omega
  rw [← hM]
  have hx4 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · have e : x ^ 4 - x ^ 2 + 1 + x ^ 2 = x ^ 4 + 1 := by omega
    have : ((x ^ 2 + x + 1 + s * (x + 1)) * M + x ^ 2 : ℤ) = x ^ 4 + 1 := by
      have e1 : (M : ℤ) = x ^ 2 + x + 1 - s * (x + 1) := by linarith [show ((M : ℤ) + s * (x + 1) = x ^ 2 + x + 1) by exact_mod_cast hM']
      have e2 : (s : ℤ) ^ 2 = 2 * x := by exact_mod_cast h1
      rw [e1]
      linear_combination (-(x + 1 : ℤ) ^ 2) * e2
    have : (x ^ 2 + x + 1 + s * (x + 1)) * M + x ^ 2 = x ^ 4 + 1 := by exact_mod_cast this
    omega
  · refine Nat.coprime_of_dvd fun t ht h4 h5 ↦ ?_
    have h6 : t ∣ s * (x + 1) := by
      have h7 : t ∣ 2 * (s * (x + 1)) := by
        have h8 := Nat.dvd_sub h4 h5
        rwa [show x ^ 2 + x + 1 + s * (x + 1) - M = 2 * (s * (x + 1)) by omega] at h8
      rcases ht.dvd_mul.1 h7 with h | h
      · refine (h.trans ?_)
        exact Dvd.dvd.mul_right (by rw [hs]; exact dvd_pow_self 2 (by omega)) _
      · exact h
    have h7 : t ∣ x ^ 2 + x + 1 := (Nat.dvd_add_left h6).1 h4
    have h8 : t ∣ x * (x + 1) := by
      rcases ht.dvd_mul.1 h6 with h | h
      · have h9 : t ∣ 2 := by rw [hs] at h; exact ht.dvd_of_dvd_pow h
        have : t ∣ x := h9.trans (by rw [hx]; exact dvd_pow_self 2 (by omega))
        exact this.mul_right _
      · exact h.mul_left _
    have h9 : t ∣ 1 := by
      rw [show x ^ 2 + x + 1 = x * (x + 1) + 1 by ring] at h7
      exact (Nat.dvd_add_right h8).1 h7
    exact ht.one_lt.not_ge (Nat.le_of_dvd one_pos h9)

end Kourovka.Blueprint.TB4
