import KourovkaLean.TrackG.ENum
import KourovkaLean.TrackB.IV.Six

/-!
# TEXT E, numbers: `E_5`, `E_7_num`
-/

namespace Kourovka.Blueprint.TG

open Allowed TD
open TauCeti (LieTypeIndex PrimePower SporadicName)

theorem rp_ndvd {r x N R : ℕ} (hr : r.Prime) (hx : ¬ r ∣ x) (hR : R ≠ 0) :
    rPart r (x ^ N * R) = rPart r R := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  rw [rPart_mul (pow_ne_zero _ h0) hR, rPart_one_of (fun h ↦ hx (hr.dvd_of_dvd_pow h)), one_mul]

theorem ndvd_card {r : ℕ} {q : PrimePower} (hr : r.Prime) (h : r ≠ q.p) : ¬ r ∣ q.card := by
  rw [q.card_def]
  exact fun h1 ↦ h ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow h1))

theorem two_ab {a : ℕ} (h2 : 2 ≤ a) (he : a % 2 = 0) : rPart 2 a * rPart 2 (a + 2) ≤ 2 * (a + 2) := by
  have h3 : a % 4 = 0 ∨ a % 4 = 2 := by omega
  rcases h3 with h | h
  · rw [rPart_of_form (r := 2) (N := a + 2) (M := 1) (m := (a + 2) / 2) Nat.prime_two (by omega) (by omega)]
    have := rPart_le (r := 2) (show a ≠ 0 by omega)
    omega
  · rw [rPart_of_form (r := 2) (N := a) (M := 1) (m := a / 2) Nat.prime_two (by omega) (by omega)]
    have := rPart_le (r := 2) (show a + 2 ≠ 0 by omega)
    omega

theorem rp_half {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x % 2 = 0) (h0 : 0 < x) :
    2 * rPart r x ≤ x := by
  refine Nat.le_of_dvd h0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.dvd_of_mod_eq_zero hx) (rPart_dvd r x))
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm)

/-- `|S|_r` for the part `(q²-1)²`. -/
theorem rp_ab_half {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (he : a % 2 = 0) (h2 : 2 ≤ a) :
    4 * rPart r (a ^ 2 * (a + 2) ^ 2) ≤ (a + 2) ^ 2 := by
  haveI := Fact.mk hr
  have h1 := TB4.rp_max hr (show a ^ 2 ≠ 0 by positivity) (show (a + 2) ^ 2 ≠ 0 by positivity)
    (fun h ↦ hr2 (TB4.ab (TB4.dvd_pow' hr h.1) (TB4.dvd_pow' hr h.2)))
  rw [rPart_pow, rPart_pow] at h1
  have h3 := rp_half hr hr2 he (by omega)
  have h4 := rp_half hr hr2 (x := a + 2) (by omega) (by omega)
  have h5 : 4 * rPart r a ^ 2 ≤ (a + 2) ^ 2 := by
    calc _ = (2 * rPart r a) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have h6 : 4 * rPart r (a + 2) ^ 2 ≤ (a + 2) ^ 2 := by
    calc _ = (2 * rPart r (a + 2)) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  rcases le_max_iff.1 h1 with h | h <;> omega

theorem rp_ab_two {a : ℕ} (he : a % 2 = 0) (h2 : 2 ≤ a) :
    rPart 2 (a ^ 2 * (a + 2) ^ 2) ≤ 4 * (a + 2) ^ 2 := by
  rw [rPart_mul (by positivity) (by positivity), rPart_pow, rPart_pow, ← mul_pow]
  exact (Nat.pow_le_pow_left (two_ab h2 he) 2).trans (le_of_eq (by ring))

theorem e_5 : E_5 := by
  intro d hd r hr hrp
  haveI := Fact.mk hr
  cases d <;> simp only [InE] at hd
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have ha0 : 0 < a := by omega
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hrq := ndvd_card hr hrp
    rw [ha] at hrq
    rw [(TB4.data_G ha).2, mul_assoc, rp_ndvd hr hrq (by positivity)]
    simp only [eBeta]
    rw [ha, show a + 1 + 1 = a + 2 by ring]
    by_cases hr2 : r = 2
    · subst hr2
      have h1 : rPart 2 ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) = 1 := rPart_one_of fun h ↦ by
        rcases Nat.prime_two.dvd_mul.1 h with h | h <;> omega
      rw [rPart_mul (by positivity) (by positivity), h1, mul_one]
      exact rp_ab_two he h2a
    have h1 := TB4.rp_ab hr hr2 ha0
    have h2 := TB4.rp_max hr (show a ^ 2 + 3 * a + 3 ≠ 0 by positivity)
      (show a ^ 2 + a + 1 ≠ 0 by positivity) (fun h ↦ hr2 (TB4.ce h.1 h.2))
    have b2 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    by_cases hr3 : r = 3
    · subst hr3
      have h3 := h2.trans (max_le (TB4.three_part (by positivity) (TB4.nine_c a))
        (TB4.three_part (by positivity) (TB4.nine_e a)))
      refine (TB4.rp_mul_le (by positivity) (by positivity) h1 h3).trans ?_
      omega
    · refine (TB4.rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans
        (max_le (h1.trans (by omega)) (h2.trans (max_le ((rPart_le (by positivity)).trans (by omega))
          ((rPart_le (by positivity)).trans (by omega)))))
      rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
      · exact hr3 (TB4.ac (TB4.dvd_pow' hr h') h'')
      · exact TB4.ae (TB4.dvd_pow' hr h') h''
      · exact TB4.bc (TB4.dvd_pow' hr h') h''
      · exact hr3 (TB4.be (TB4.dvd_pow' hr h') h'')
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have ha0 : 0 < a := by omega
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hrq := ndvd_card hr hrp
    rw [ha] at hrq
    rw [(TB4.data_D ha).2, mul_assoc, rp_ndvd hr hrq (by positivity)]
    simp only [eBeta]
    rw [ha, TB4.tri_c]
    have hsq : 2 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2a
    have b2 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    have bc : 4 * (a + 2) ^ 2 ≤ (a ^ 2 + 3 * a + 3) ^ 2 := by
      calc 4 * (a + 2) ^ 2 = (2 * (a + 2)) ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
    by_cases hh : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1
    · have hr2 : r ≠ 2 := by rintro rfl; have := (h_mod he).1; omega
      have h3 : ¬ r ∣ a ^ 2 * (a + 2) ^ 2 * ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2) := by
        intro h
        rcases hr.dvd_mul.1 h with h | h <;> rcases hr.dvd_mul.1 h with h | h
        · exact TB4.ah (TB4.dvd_pow' hr h) hh
        · exact TB4.bh (TB4.dvd_pow' hr h) hh
        · exact hr2 (TB4.ch (TB4.dvd_pow' hr h) hh)
        · exact hr2 (TB4.eh (TB4.dvd_pow' hr h) hh)
      rw [rPart_mul (by positivity) (by positivity), rPart_one_of h3, one_mul]
      refine (rPart_le (by positivity)).trans ?_
      have : (a ^ 2 + 3 * a + 3) ^ 2 = a ^ 4 + 6 * a ^ 3 + 15 * a ^ 2 + 18 * a + 9 := by ring
      omega
    rw [rPart_mul (by positivity) (by positivity), rPart_one_of hh, mul_one]
    by_cases hr2 : r = 2
    · subst hr2
      have h1 : rPart 2 ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2) = 1 := rPart_one_of fun h ↦ by
        rcases Nat.prime_two.dvd_mul.1 h with h | h <;> have := TB4.dvd_pow' Nat.prime_two h <;> omega
      rw [rPart_mul (by positivity) (by positivity), h1, mul_one]
      exact (rp_ab_two he h2a).trans bc
    have h1 := TB4.rp_ab hr hr2 ha0
    have h2 := TB4.rp_max hr (show (a ^ 2 + 3 * a + 3) ^ 2 ≠ 0 by positivity)
      (show (a ^ 2 + a + 1) ^ 2 ≠ 0 by positivity)
      (fun h ↦ hr2 (TB4.ce (TB4.dvd_pow' hr h.1) (TB4.dvd_pow' hr h.2)))
    by_cases hr3 : r = 3
    · subst hr3
      have h3 : rPart 3 ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2) ≤ 9 := by
        refine h2.trans (max_le ?_ ?_)
        · rw [rPart_pow]
          exact (Nat.pow_le_pow_left (TB4.three_part (by positivity) (TB4.nine_c a)) 2).trans (by norm_num)
        · rw [rPart_pow]
          exact (Nat.pow_le_pow_left (TB4.three_part (by positivity) (TB4.nine_e a)) 2).trans (by norm_num)
      have h4 := rp_ab_half hr hr2 he h2a
      refine (TB4.rp_mul_le (by positivity) (by positivity) le_rfl h3).trans ?_
      omega
    · have c4 : (a ^ 2 + a + 1) ^ 2 ≤ (a ^ 2 + 3 * a + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      refine (TB4.rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans
        (max_le (h1.trans (by omega)) (h2.trans (max_le (rPart_le (by positivity))
          ((rPart_le (by positivity)).trans c4))))
      rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
      · exact hr3 (TB4.ac (TB4.dvd_pow' hr h') (TB4.dvd_pow' hr h''))
      · exact TB4.ae (TB4.dvd_pow' hr h') (TB4.dvd_pow' hr h'')
      · exact TB4.bc (TB4.dvd_pow' hr h') (TB4.dvd_pow' hr h'')
      · exact hr3 (TB4.be (TB4.dvd_pow' hr h') (TB4.dvd_pow' hr h''))
  case reeG2 m =>
    simp only [LieTypeIndex.characteristic_reeG2] at hrp
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, d2, h5⟩ := data_R e1 e2
    have hrq : ¬ r ∣ 3 * (s + 1) ^ 2 := by
      rw [← e1]
      exact fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h))
    simp only [eBeta]
    rw [d1, h5, mul_assoc, rp_ndvd hr hrq (by positivity)]
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨j, rfl⟩ : ∃ j, s = 2 * j := ⟨s / 2, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i, j * (j + 1) = 2 * i := (Nat.even_mul_succ_self j).two_dvd
      have g1 : 3 * (2 * j) ^ 2 + 6 * (2 * j) + 2 = 2 ^ 1 * (12 * i + 1) := by nlinarith
      have g2 : 3 * (2 * j) ^ 2 + 6 * (2 * j) + 4 = 2 ^ 2 * (6 * i + 1) := by nlinarith
      have g3 : (3 * (2 * j) ^ 2 + 9 * (2 * j) + 7) * (3 * (2 * j) ^ 2 + 3 * (2 * j) + 1) % 2 = 1 := by
        have : (2 * j) ^ 2 = 2 * (2 * j ^ 2) := by ring
        rw [Nat.mul_mod, show (3 * (2 * j) ^ 2 + 9 * (2 * j) + 7) % 2 = 1 by omega,
          show (3 * (2 * j) ^ 2 + 3 * (2 * j) + 1) % 2 = 1 by omega]
      rw [g1, g2, rPart_of_form (r := 2) (M := 3) (m := (12 * i + 1) * (6 * i + 1) *
        ((3 * (2 * j) ^ 2 + 9 * (2 * j) + 7) * (3 * (2 * j) ^ 2 + 3 * (2 * j) + 1))) Nat.prime_two
        (by ring) (fun h ↦ ?_)]
      · have : 1 ≤ j := by omega
        have := Nat.one_le_pow 2 (2 * j) (by omega)
        omega
      · rcases Nat.prime_two.dvd_mul.1 h with h | h
        · rcases Nat.prime_two.dvd_mul.1 h with h | h <;> omega
        · omega
    have k1 : 3 * s ^ 2 + 6 * s + 2 ≤ 3 * s ^ 2 + 9 * s + 7 := by omega
    have k2 : 3 * s ^ 2 + 6 * s + 4 ≤ 3 * s ^ 2 + 9 * s + 7 := by omega
    have k3 : 3 * s ^ 2 + 3 * s + 1 ≤ 3 * s ^ 2 + 9 * s + 7 := by omega
    refine (TB4.rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans (max_le
      ((TB4.rp_max hr (by positivity) (by positivity) fun h ↦ ?_).trans (max_le
        ((rPart_le (by positivity)).trans k1) ((rPart_le (by positivity)).trans k2)))
      ((TB4.rp_max hr (by positivity) (by positivity) fun h ↦ ?_).trans (max_le
        (rPart_le (by positivity)) ((rPart_le (by positivity)).trans k3))))
    · obtain ⟨c, hc, hrc⟩ : ∃ c, (c = 3 * s ^ 2 + 9 * s + 7 ∨ c = 3 * s ^ 2 + 3 * s + 1) ∧ r ∣ c :=
        (hr.dvd_mul.1 h.2).elim (fun h ↦ ⟨_, .inl rfl, h⟩) (fun h ↦ ⟨_, .inr rfl, h⟩)
      obtain ⟨-, g2, g3⟩ := ree_cop hc hrc
      rcases hr.dvd_mul.1 h.1 with h' | h'
      · exact g2 h'
      · exact hrp (g3 h')
    · have h3 := (Nat.dvd_sub h.2 h.1)
      rw [show 3 * s ^ 2 + 6 * s + 4 - (3 * s ^ 2 + 6 * s + 2) = 2 by omega] at h3
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h3)
    · rcases ree_pm h.1 h.2 with h | h
      · exact hr2 h
      · exact hrp h

theorem e_7_num : E_7_num := by
  intro d hd
  cases d <;> simp only [InE] at hd <;> simp only [eBeta, topM, LieTypeIndex.fieldOrder_G2,
    LieTypeIndex.fieldOrder_trialityD4, LieTypeIndex.fieldOrder_reeG2]
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    rw [ha]
    have h1 : 4 * (a + 1 + 1) ^ 2 < (a + 1) ^ 4 := by
      calc 4 * (a + 1 + 1) ^ 2 = (2 * (a + 2)) ^ 2 := by ring
        _ < ((a + 1) ^ 2) ^ 2 := Nat.pow_lt_pow_left (by nlinarith) (by norm_num)
        _ = _ := by ring
    calc _ < ((a + 1) ^ 4) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = _ := by ring
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    rw [ha, TB4.tri_c]
    have h1 : a ^ 2 + 3 * a + 3 < (a + 1) ^ 4 := by
      have : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
      have : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h2a 2
      omega
    calc _ = (a ^ 2 + 3 * a + 3) ^ 6 := by ring
      _ < ((a + 1) ^ 4) ^ 6 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = _ := by ring
  case reeG2 m =>
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, -, -⟩ := data_R e1 e2
    rw [d1, e1]
    have h1 : 3 * s ^ 2 + 9 * s + 7 < (3 * (s + 1) ^ 2) ^ 2 := by
      have : (3 * (s + 1) ^ 2) ^ 2 = 9 * s ^ 4 + 36 * s ^ 3 + 54 * s ^ 2 + 36 * s + 9 := by ring
      omega
    calc _ < ((3 * (s + 1) ^ 2) ^ 2) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = _ := by ring

end Kourovka.Blueprint.TG
