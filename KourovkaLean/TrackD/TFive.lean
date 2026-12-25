import KourovkaLean.TrackD.QNum

/-!
# Part T1, Lemma 5 (`T1_5`): the congruence `r^b ≡ 1 (mod c)`
-/

namespace Kourovka.Blueprint.TD

open Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem rPart_eq (r n : ℕ) : r ^ n.factorization r = rPart r n := rfl

/-- `2 r^v ≤ N` for the `r`-part of an even number `N`, `r` odd. -/
theorem two_rPart_le {r N : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h0 : N ≠ 0) (h2 : 2 ∣ N) :
    2 * rPart r N ≤ N :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm).pow_right _) h2 (rPart_dvd r N))

/-- Case 1: `r = p`. -/
theorem five_char {q : PrimePower} (hq : q.p ≠ 2) {Q : ℤ} (hQ : Q = q.card ∨ Q = -q.card) {b : ℕ}
    (hb : 0 < b) (hb3 : b < 3 * q.exponent) (h : qc Q ∣ q.p ^ b - 1) : False := by
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have hp := q.prime_p
  have hp3 : 3 ≤ q.p := by have := hp.two_le; omega
  have f0 := q.exponent_pos
  have c7 := qc_ge hQ hq3 ho
  have hD := qc_mul Q
  have hcD : (qc Q : ℤ) ∣ Q ^ 3 - 1 := by
    rw [show Q ^ 3 - 1 = (Q ^ 2 + Q + 1) * (Q - 1) by ring]
    exact (Int.natCast_dvd.2 (Dvd.intro _ hD)).mul_right _
  have hg3 : Nat.gcd 3 (Q - 1).natAbs ≤ 3 := Nat.gcd_le_left _ (by norm_num)
  have hf2 : 9 ≤ q.card ∨ q.exponent = 1 := by
    rcases Nat.lt_or_ge q.exponent 2 with h1 | h1
    · exact .inr (by omega)
    · left; rw [q.card_def]
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ q.p ^ 2 := Nat.pow_le_pow_left hp3 2
        _ ≤ _ := Nat.pow_le_pow_right hp.pos h1
  have gcdl : ∀ M, qc Q ∣ q.p ^ M - 1 → qc Q ∣ q.p ^ Nat.gcd b M - 1 := fun M h1 ↦ by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]; exact Nat.dvd_gcd h h1
  have le1 : ∀ g, 0 < g → qc Q ∣ q.p ^ g - 1 → qc Q + 1 ≤ q.p ^ g := fun g hg h1 ↦ by
    have h2 := Nat.one_lt_pow (n := g) (by omega) hp.one_lt
    have := Nat.le_of_dvd (by omega) h1; omega
  rcases hQ with hQ | hQ
  · -- `ε = 1`
    have h1 : qc Q ∣ q.p ^ (3 * q.exponent) - 1 := by
      have h2 := Int.natCast_dvd.1 hcD
      rwa [hQ, natAbs_pow_sub (by omega), q.card_def, ← pow_mul, mul_comm q.exponent, ← q.card_def,
        ← hQ] at h2
    have h2 := gcdl _ h1
    set g := Nat.gcd b (3 * q.exponent) with hg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hb
    have hgb : g ≤ b := Nat.gcd_le_left _ hb
    obtain ⟨k, hk⟩ : g ∣ 3 * q.exponent := Nat.gcd_dvd_right _ _
    have hk2 : 2 ≤ k := by
      by_contra h3
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hg2 : 2 * g ≤ 3 * q.exponent := by rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ hk2
    have h3 := le1 g hg0 h2
    have hD' : q.card ^ 2 + q.card + 1 ≤ 3 * qc Q := by
      have : (Q ^ 2 + Q + 1).natAbs = q.card ^ 2 + q.card + 1 := by
        rw [hQ]; exact_mod_cast Int.natAbs_natCast (q.card ^ 2 + q.card + 1)
      rw [← this, ← hD, mul_comm]; exact Nat.mul_le_mul_right _ hg3
    rcases hf2 with h9 | h1f
    · have h4 : (qc Q + 1) ^ 2 ≤ q.card ^ 3 := by
        calc (qc Q + 1) ^ 2 ≤ (q.p ^ g) ^ 2 := Nat.pow_le_pow_left h3 2
          _ = q.p ^ (2 * g) := by rw [← pow_mul, mul_comm]
          _ ≤ q.p ^ (3 * q.exponent) := Nat.pow_le_pow_right hp.pos hg2
          _ = _ := by rw [q.card_def, ← pow_mul, mul_comm]
      have h5 : (q.card ^ 2) ^ 2 < (3 * (qc Q + 1)) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have h6 : (q.card ^ 2) ^ 2 = q.card ^ 3 * q.card := by ring
      have h7 : q.card ^ 3 * 9 ≤ q.card ^ 3 * q.card := Nat.mul_le_mul_left _ h9
      rw [mul_pow] at h5
      omega
    · have h4 : g = 1 := by omega
      have h5 : q.card = q.p := by rw [q.card_def, h1f, pow_one]
      rw [h4, pow_one, ← h5] at h3
      nlinarith
  · -- `ε = -1`
    have e3 : qc Q ∣ q.p ^ (3 * q.exponent) + 1 := by
      have h2 := Int.natCast_dvd.1 hcD
      rw [hQ, natAbs_neg_pow_sub (by omega)] at h2
      rw [hQ]
      simpa [twistedFactor, show ¬ Even 3 by decide, q.card_def, ← pow_mul, mul_comm] using h2
    have h1 : qc Q ∣ q.p ^ (6 * q.exponent) - 1 := by
      have : q.p ^ (6 * q.exponent) - 1 = (q.p ^ (3 * q.exponent) + 1) * (q.p ^ (3 * q.exponent) - 1) := by
        rw [show 6 * q.exponent = 3 * q.exponent * 2 by ring, pow_mul]
        simpa using Nat.sq_sub_sq (q.p ^ (3 * q.exponent)) 1
      rw [this]; exact e3.mul_right _
    have h2 := gcdl _ h1
    set g := Nat.gcd b (6 * q.exponent) with hg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hb
    have hgb : g ≤ b := Nat.gcd_le_left _ hb
    obtain ⟨k, hk⟩ : g ∣ 6 * q.exponent := Nat.gcd_dvd_right _ _
    have hk3 : 3 ≤ k := by
      by_contra h3
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have hko : k % 2 = 1 := by
      by_contra h3
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      have h4 : 3 * q.exponent = g * j := by
        have : 2 * (3 * q.exponent) = 2 * (g * j) := by linarith
        omega
      have h5 : q.p ^ g - 1 ∣ q.p ^ (3 * q.exponent) - 1 := by
        rw [h4, pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (q.p ^ g) 1 j
      have h6 := Nat.dvd_sub e3 (h2.trans h5)
      have h7 : 1 ≤ q.p ^ (3 * q.exponent) := Nat.one_le_pow _ _ hp.pos
      rw [show q.p ^ (3 * q.exponent) + 1 - (q.p ^ (3 * q.exponent) - 1) = 2 by omega] at h6
      have := Nat.le_of_dvd two_pos h6; omega
    rcases (by omega : k = 3 ∨ 5 ≤ k) with rfl | hk5
    · have h4 : g = 2 * q.exponent := by omega
      rw [h4, mul_comm, pow_mul, ← q.card_def] at h2
      -- `c` is prime to `q² - 1`
      obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd (by omega : qc Q ≠ 1)
      have h5 := not_dvd_pow_of_ord ((order_three_iff ht).1 htc) (i := 2) (by norm_num)
      refine h5 (htc.trans (h2.trans (dvd_of_eq ?_)))
      rw [hQ, natAbs_neg_pow_sub (by omega)]; simp [twistedFactor]
    · have hg5 : 5 * g ≤ 6 * q.exponent := by rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ hk5
      have h3 := le1 g hg0 h2
      have h4 : (qc Q + 1) ^ 5 ≤ q.card ^ 6 := by
        calc (qc Q + 1) ^ 5 ≤ (q.p ^ g) ^ 5 := Nat.pow_le_pow_left h3 5
          _ = q.p ^ (5 * g) := by rw [← pow_mul, mul_comm]
          _ ≤ q.p ^ (6 * q.exponent) := Nat.pow_le_pow_right hp.pos hg5
          _ = _ := by rw [q.card_def, ← pow_mul, mul_comm]
      have h5 : 7 * q.card ^ 2 ≤ 27 * (qc Q + 1) := by
        have := (qc_bounds (Q := Q) (.inr hQ)).2; nlinarith
      have h6 := Nat.pow_le_pow_left h5 5
      rw [mul_pow, mul_pow] at h6
      rcases hf2 with h9 | h1f
      · have h7 : q.card ^ 6 * 9 ^ 4 ≤ (q.card ^ 2) ^ 5 := by
          rw [show (q.card ^ 2) ^ 5 = q.card ^ 6 * q.card ^ 4 by ring]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 4)
        have h8 : 0 < q.card ^ 6 := by positivity
        omega
      · rw [h1f] at hk hg5
        have h7 : g = 1 := by omega
        rw [h7] at hk; omega

set_option maxHeartbeats 1600000 in
theorem t1_5 : T1_5 := by
  intro d hd r b hr hrc hb hba hbc
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have c7 := qc_ge b0 hq3 ho
  rw [t1C_eq h] at hrc hbc ⊢
  rw [t1_ord_eq h hq] at hba
  set Q := ordBase d with hQ
  set A := (Q - 1).natAbs with hA
  set B := (Q + 1).natAbs with hB
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have hA2 : 2 ∣ A := by omega
  have hB2 : 2 ∣ B := by omega
  have hq0 : q.card ≠ 0 := by omega
  have hc0 : qc Q ≠ 0 := by omega
  have hb1 : 1 < r ^ b := Nat.one_lt_pow (by omega) hr.one_lt
  have hcd : qc Q ∣ r ^ b - 1 := (Nat.modEq_iff_dvd' hb1.le).1 hbc.symm
  have hle : qc Q + 1 ≤ r ^ b := by have := Nat.le_of_dvd (by omega) hcd; omega
  rw [Nat.factorization_mul (by positivity) hc0, Nat.factorization_mul (by positivity) hB0,
    Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow] at hba
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hrc, add_zero] at hba
  have hD := qc_mul Q
  rw [← hA] at hD
  have hDc := trinom_cast Q
  have hg3 : Nat.gcd 3 A ≤ 3 := Nat.gcd_le_left _ (by norm_num)
  have hD3 : (Q ^ 2 + Q + 1 : ℤ) ≤ 3 * qc Q := by
    rw [← hDc, ← hD]; push_cast
    have : (Nat.gcd 3 A : ℤ) ≤ 3 := by exact_mod_cast hg3
    nlinarith
  have hqz : (3 : ℤ) ≤ q.card := by exact_mod_cast hq3
  by_cases hrq : r ∣ q.card
  · -- `r = p`
    exfalso
    have hrp : r = q.p := (Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
      (hr.dvd_of_dvd_pow (q.card_def ▸ hrq))
    have n1 : ¬ r ∣ A := by
      have := p_not_dvd h (i := 1) le_rfl; rw [pow_one] at this; rw [hrp]; exact this
    have n2 : ¬ r ∣ B := by
      have := p_not_dvd h (i := 2) (by norm_num)
      rw [show ordBase d ^ 2 - 1 = (Q - 1) * (Q + 1) by rw [← hQ]; ring, Int.natAbs_mul] at this
      rw [hrp]; exact fun h ↦ this (h.mul_left _)
    have n3 : q.card.factorization r = q.exponent := by
      rw [q.card_def, hrp, q.prime_p.factorization_pow, Finsupp.single_eq_same]
    rw [Nat.factorization_eq_zero_of_not_dvd n1, Nat.factorization_eq_zero_of_not_dvd n2, n3] at hba
    exact five_char hq b0 hb (by omega) (hrp ▸ hcd)
  rw [Nat.factorization_eq_zero_of_not_dvd hrq] at hba
  by_cases hr2 : r = 2
  · -- `r = 2`
    subst hr2
    have hA_abs : (Q = 1 + A) ∨ (Q = 1 - A) := by omega
    by_cases h4 : A % 4 = 2
    · -- Case 4
      have v1 : A.factorization 2 = 1 := by
        have := rPart_eq 2 A ▸ (rPart_of_form Nat.prime_two (N := A) (M := 1) (m := A / 2) (by omega)
          (by omega))
        exact Nat.pow_right_injective le_rfl this
      rw [v1] at hba
      have h5 : 2 ^ b ≤ 2 * B := by
        calc 2 ^ b ≤ 2 ^ (1 + B.factorization 2) := Nat.pow_le_pow_right two_pos (by omega)
          _ = 2 * rPart 2 B := by rw [pow_add, pow_one]; rfl
          _ ≤ 2 * B := Nat.mul_le_mul_left _ (rPart_le hB0)
      have h6 : qc Q + 1 ≤ 2 * B := hle.trans h5
      have h7 : (Q ^ 2 + Q + 1).natAbs = q.card * B + 1 := by
        have key : (((Q ^ 2 + Q + 1).natAbs : ℕ) : ℤ) = ((q.card * B + 1 : ℕ) : ℤ) := by
         rw [hDc]; push_cast
         rcases b0 with h | h
         · have : (B : ℤ) = q.card + 1 := by omega
           rw [this, h]; ring
         · have : (B : ℤ) = q.card - 1 := by omega
           rw [this, h]; ring
        exact_mod_cast key
      have hBq : B ≤ q.card + 1 ∧ q.card ≤ B + 1 := by omega
      have h8 : q.card ≤ 5 := by
        by_contra h9
        have h10 : 6 * B ≤ q.card * B := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hg : Nat.gcd 3 A = 3 := by
        rcases gcd3 A with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exfalso
          rw [h, mul_one, h7] at hD
          have h10 : 3 * B ≤ q.card * B := Nat.mul_le_mul_right _ hq3
          omega
      have h3A : 3 ∣ A := hg ▸ Nat.gcd_dvd_right 3 A
      have hQ5 : Q = -5 := by omega
      have hqc : qc Q = 7 := by rw [hQ5]; decide +kernel
      have hB4 : B = 4 := by omega
      have hq5 : q.card = 5 := by omega
      have v2 : B.factorization 2 = 2 := by
        rw [hB4, show 4 = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      rw [hqc] at hcd ⊢
      have hb3 : b = 3 := by
        have : b ≤ 3 := by omega
        interval_cases b <;> first | rfl | (norm_num at hcd)
      refine ⟨rfl, hb3, rfl, q, ?_, .inr hq5⟩
      rcases h with h | h
      · exfalso; rw [hQ, h] at hQ5; simp only [ordBase, LieTypeIndex.fieldOrder_A] at hQ5; omega
      · exact h
    · -- Case 5
      have hB4 : B % 4 = 2 := by omega
      have v1 : B.factorization 2 = 1 := by
        have := rPart_eq 2 B ▸ (rPart_of_form Nat.prime_two (N := B) (M := 1) (m := B / 2) (by omega)
          (by omega))
        exact Nat.pow_right_injective le_rfl this
      rw [v1] at hba
      obtain ⟨e, v, hv, hAv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hA0 2 (by norm_num)
      have he : A.factorization 2 = e := by
        have := rPart_eq 2 A ▸ rPart_of_form Nat.prime_two hAv hv
        exact Nat.pow_right_injective le_rfl this
      rw [he] at hba
      have h5 : 2 ^ b ≤ (2 ^ e) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
      have h6 : qc Q < (2 ^ e) ^ 2 := by omega
      set E := 2 ^ e with hE
      have hA4 : 4 ≤ A := by omega
      have hAz : (4 : ℤ) ≤ A := by exact_mod_cast hA4
      -- `D = A² ± 3A + 3`
      have h7 : (A : ℤ) ^ 2 - 3 * A + 3 ≤ 3 * qc Q ∧ (Nat.gcd 3 A = 1 → (A : ℤ) ^ 2 - 3 * A + 3 ≤ qc Q) ∧
          (Nat.gcd 3 A = 1 → Q = 1 + A → (A : ℤ) ^ 2 < qc Q) ∧
          (Nat.gcd 3 A = 1 → Q = 1 - A → (qc Q : ℤ) = A ^ 2 - 3 * A + 3) := by
        have hD1 : Nat.gcd 3 A = 1 → (qc Q : ℤ) = Q ^ 2 + Q + 1 := fun h1 ↦ by
          rw [← hDc, ← hD, h1, mul_one]
        refine ⟨?_, fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
        · have e : Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 + 3 * A + 3 ∨ Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 - 3 * A + 3 := by
            rcases hA_abs with h | h
            · left; rw [h]; ring
            · right; rw [h]; ring
          rcases e with e | e <;> rw [e] at hD3 <;> linarith
        · rw [hD1 h1]
          rcases hA_abs with h | h
          · have e : Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 + 3 * A + 3 := by rw [h]; ring
            rw [e]; linarith
          · have e : Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 - 3 * A + 3 := by rw [h]; ring
            rw [e]
        · have e : Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 + 3 * A + 3 := by rw [h2]; ring
          rw [hD1 h1, e]; linarith
        · have e : Q ^ 2 + Q + 1 = (A : ℤ) ^ 2 - 3 * A + 3 := by rw [h2]; ring
          rw [hD1 h1, e]
      obtain ⟨k1, k2, k3, k4⟩ := h7
      have h6z : (qc Q : ℤ) < (E : ℤ) ^ 2 := by exact_mod_cast h6
      have big : 3 ≤ v → 9 * (E : ℤ) ^ 2 ≤ (A : ℤ) ^ 2 := fun h1 ↦ by
        have : 3 * E ≤ A := by rw [hAv, mul_comm]; exact Nat.mul_le_mul_left _ h1
        have h2 : (3 * E : ℤ) ≤ A := by exact_mod_cast this
        nlinarith [(by positivity : (0 : ℤ) ≤ E)]
      have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero _)
      rcases gcd3 A with ⟨hg, h3A⟩ | ⟨hg, h3A⟩
      · exfalso
        have hv3 : 3 ≤ v := by
          rw [hAv] at h3A
          have := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right e (by norm_num : Nat.Coprime 3 2)) h3A
          exact Nat.le_of_dvd (by omega) this
        have h8 := big hv3
        have h9 : 12 ≤ A := by
          have : 12 ∣ A := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) (by omega) h3A
          exact Nat.le_of_dvd (by omega) this
        have h9z : (12 : ℤ) ≤ A := by exact_mod_cast h9
        nlinarith
      · by_cases hv1 : v = 1
        · rw [hv1, mul_one] at hAv
          rcases hA_abs with h8 | h8
          · exfalso; have := k3 hg h8; rw [hAv] at this; linarith
          · have hcA := k4 hg h8
            have he2 : 2 ≤ e := by
              by_contra h9
              have : E ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
              omega
            rcases (by omega : e = 2 ∨ 3 ≤ e) with rfl | he3
            · have hA4 : A = 4 := by rw [hAv, hE]; norm_num
              have hQ3 : Q = -3 := by rw [h8, hA4]; norm_num
              have hqc : qc Q = 7 := by rw [hQ3]; decide +kernel
              have hq5 : q.card = 3 := by omega
              rw [hqc] at hcd ⊢
              have hb3 : b = 3 := by
                have : b ≤ 4 := by omega
                interval_cases b <;> first | rfl | (norm_num at hcd)
              refine ⟨rfl, hb3, rfl, q, ?_, .inl hq5⟩
              rcases h with h | h
              · exfalso; rw [hQ, h] at hQ3; simp only [ordBase, LieTypeIndex.fieldOrder_A] at hQ3; omega
              · exact h
            · exfalso
              have hA8 : 8 ≤ A := by
                rw [hAv, hE]
                calc 8 = 2 ^ 3 := by norm_num
                  _ ≤ _ := Nat.pow_le_pow_right two_pos he3
              have hA8z : (8 : ℤ) ≤ A := by exact_mod_cast hA8
              have hbe : b = 2 * e := by
                by_contra h9
                have h10 : 2 ^ (b + 1) ≤ E ^ 2 := by
                  rw [hE, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
                rw [pow_succ] at h10
                have h11 : (qc Q + 1) * 2 ≤ A ^ 2 := by rw [hAv]; omega
                have h12 : ((qc Q : ℤ) + 1) * 2 ≤ (A : ℤ) ^ 2 := by exact_mod_cast h11
                nlinarith
              have h10 : qc Q ∣ A ^ 2 - 1 := by
                rw [hAv, hE, ← pow_mul, mul_comm e]; rwa [hbe] at hcd
              obtain ⟨j, hj⟩ := h10
              have h11 : (A : ℤ) ^ 2 - 1 = qc Q * j := by
                have : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ (by omega)
                zify [this] at hj; exact hj
              rw [hcA] at h11
              rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
              · push_cast at h11; nlinarith
              · push_cast at h11; nlinarith
              · have hj2z : (2 : ℤ) ≤ j := by exact_mod_cast hj2
                have h12 : (0 : ℤ) < A ^ 2 - 3 * A + 3 := by nlinarith
                have h13 := mul_le_mul_of_nonneg_left hj2z h12.le
                nlinarith
        · exfalso
          have h8 := big (by omega)
          have h9 := k2 hg
          nlinarith
  · -- `r` odd
    exfalso
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    by_cases hrA : r ∣ A
    · have hrB : ¬ r ∣ B := by
        intro h1
        have h2 := dvd_sub (Int.natCast_dvd.2 h1) (Int.natCast_dvd.2 hrA)
        rw [show Q + 1 - (Q - 1) = ((2 : ℕ) : ℤ) by push_cast; ring] at h2
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h2))
      rw [Nat.factorization_eq_zero_of_not_dvd hrB] at hba
      have h5 : r ^ b * 3 ≤ rPart r A ^ 2 := by
        calc r ^ b * 3 ≤ r ^ b * r := Nat.mul_le_mul_left _ hr3
          _ = r ^ (b + 1) := (pow_succ _ _).symm
          _ ≤ r ^ (A.factorization r * 2) := Nat.pow_le_pow_right hr.pos (by omega)
          _ = _ := by rw [pow_mul]; rfl
      have h6 := Nat.pow_le_pow_left (two_rPart_le hr hr2 hA0 hA2) 2
      rw [mul_pow] at h6
      have h7 : 12 * (qc Q + 1) ≤ A ^ 2 := by omega
      have h8 : (12 : ℤ) * (qc Q + 1) ≤ (A : ℤ) ^ 2 := by exact_mod_cast h7
      have h9 : (A : ℤ) ^ 2 = (Q - 1) ^ 2 := by rw [hA]; exact Int.natAbs_sq _
      nlinarith [sq_nonneg (Q + 1)]
    · rw [Nat.factorization_eq_zero_of_not_dvd hrA] at hba
      have h5 : r ^ b * 3 ≤ rPart r B := by
        calc r ^ b * 3 ≤ r ^ b * r := Nat.mul_le_mul_left _ hr3
          _ = r ^ (b + 1) := (pow_succ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right hr.pos (by omega)
      have h6 := two_rPart_le hr hr2 hB0 hB2
      have h7 : 6 * (qc Q + 1) ≤ B := by omega
      have h8 := (qc_bounds b0).2
      have h9 : B ≤ q.card + 1 := by omega
      nlinarith

end Kourovka.Blueprint.TD
