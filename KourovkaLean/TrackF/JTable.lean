import KourovkaLean.Blueprint.TextJ
import KourovkaLean.TrackE.OddNum
import KourovkaLean.TrackE.IFacts
import KourovkaLean.TrackB.Class

/-!
# TEXT J, (1.5) and section 4: the table, Lemma Φ, Lemma O, the outer `p`-part
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TF

theorem cyc_pow (i : ℕ) (hi : 0 < i) (u : ℤ) :
    ∏ e ∈ i.divisors, (Polynomial.cyclotomic e ℤ).eval u = u ^ i - 1 := by
  have h := congrArg (Polynomial.eval u) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hi ℤ)
  rw [Polynomial.eval_prod] at h
  simpa using h

theorem cyc_dvd (i : ℕ) (hi : 0 < i) (u : ℤ) :
    (Polynomial.cyclotomic i ℤ).eval u ∣ u ^ i - 1 := by
  rw [← cyc_pow i hi u]
  exact dvd_prod_of_mem (fun e ↦ (Polynomial.cyclotomic e ℤ).eval u) (Nat.mem_divisors_self i hi.ne')

/-- A prime dividing `u^i - 1` divides some `Φ_e(u)`, `e ∣ i`. -/
theorem mem_minus {u x i : ℕ} (hx : x.Prime) (hu : 1 ≤ u) (hi : 0 < i) (h : x ∣ u ^ i - 1) :
    ∃ e, e ∣ i ∧ (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (u : ℤ) := by
  have h1 : (x : ℤ) ∣ (u : ℤ) ^ i - 1 := by
    have := Int.natCast_dvd_natCast.2 h
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ hu), Nat.cast_pow, Nat.cast_one] at this
  rw [← cyc_pow i hi] at h1
  obtain ⟨e, he, h2⟩ := (Nat.prime_iff_prime_int.1 hx).exists_mem_finset_dvd h1
  exact ⟨e, (Nat.mem_divisors.1 he).1, h2⟩

/-- A prime dividing `u^i + 1` divides some `Φ_e(u)`, `e ∣ 2i`, `e ∤ i`. -/
theorem mem_plus {u x i : ℕ} (hx : x.Prime) (hu : 2 ≤ u) (hi : 0 < i) (h : x ∣ u ^ i + 1) :
    ∃ e, e ∣ 2 * i ∧ ¬ e ∣ i ∧ (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (u : ℤ) := by
  have hs : i.divisors ⊆ (2 * i).divisors :=
    Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left _ _)
  have h0 : (u : ℤ) ^ i - 1 ≠ 0 := by
    have : 1 < u ^ i := Nat.one_lt_pow hi.ne' (by omega)
    have h2 : (1 : ℤ) < (u : ℤ) ^ i := by exact_mod_cast this
    omega
  have h1 : ∏ e ∈ (2 * i).divisors \ i.divisors, (Polynomial.cyclotomic e ℤ).eval (u : ℤ) =
      (u : ℤ) ^ i + 1 := by
    refine mul_right_cancel₀ h0 ?_
    have h3 := prod_sdiff (f := fun e ↦ (Polynomial.cyclotomic e ℤ).eval (u : ℤ)) hs
    rw [cyc_pow i hi, cyc_pow (2 * i) (by omega)] at h3
    rw [h3]; ring
  have h2 : (x : ℤ) ∣ (u : ℤ) ^ i + 1 := by exact_mod_cast Int.natCast_dvd_natCast.2 h
  rw [← h1] at h2
  obtain ⟨e, he, h3⟩ := (Nat.prime_iff_prime_int.1 hx).exists_mem_finset_dvd h2
  rw [mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at he
  exact ⟨e, he.1.1, fun h4 ↦ he.2 ⟨h4, hi.ne'⟩, h3⟩

end TF

open TF TrackE TD

theorem j_15 : J_15 := by
  intro F d n h k hk _ r hr
  obtain ⟨hR, hq, hodd⟩ := fam_facts h
  obtain ⟨hrp, hrk⟩ := hr
  have hn := hR.n_ge
  have hkJ := J_iff.1 hk
  have hk3 := ((i_15 F _ _ n hR).2.2 k hk).1
  have h3 := (Item4.index_facts hR hrp (by omega)).2.1
  have h16 := (i_16 F d n h r hrp (by rw [hrk]; exact hk)).1
  rw [hrk] at h16
  set e := Item4.eta k with he
  have he1 : 1 ≤ e := by omega
  have hq0 : 0 < d.fieldOrder := hodd.pos
  have hQ1 : 1 ≤ d.fieldOrder ^ e := Nat.one_le_pow _ _ hq0
  have hfac : d.fieldOrder ^ (2 * e) - 1 = (d.fieldOrder ^ e - 1) * (d.fieldOrder ^ e + 1) := by
    rw [mul_comm 2 e, pow_mul]
    generalize d.fieldOrder ^ e = Q at hQ1 ⊢
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hQ1
    rw [show (1 + Q) ^ 2 = 1 + Q * (1 + Q + 1) by ring, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
  have hq3 : 3 ≤ d.fieldOrder := by
    rw [hq]; exact hR.three_le.trans (Nat.le_self_pow (by have := hR.f_pos; omega) _)
  have hQ3 : 3 ≤ d.fieldOrder ^ e := hq3.trans (Nat.le_self_pow (by omega) _)
  have hdvd : rPart r (lieOrder d) ∣ d.fieldOrder ^ (2 * e) - 1 := by
    rw [h16]; exact Nat.ordProj_dvd _ _
  rw [hfac] at hdvd
  -- `r` divides only one of the factors
  have hone : ∀ i, r ∣ d.fieldOrder ^ i - 1 ↔ k ∣ i := fun i ↦ by
    rw [hq, Item4.dvd_pow_sub_one (pow_pos hR.prime.pos _)]
    change Item4.index _ _ _ ∣ _ ↔ _
    rw [hrk]
  by_cases hko : Odd k
  · have hek : e = k := by rw [he, Item4.eta, if_pos hko]
    have h5 : r ∣ d.fieldOrder ^ e - 1 := (hone e).2 (by rw [hek])
    have h6 : ¬ r ∣ d.fieldOrder ^ e + 1 := fun h7 ↦ by
      have h8 := Nat.dvd_sub h7 h5
      have := Nat.le_of_dvd (by omega) h8
      omega
    have h7 : rPart r (lieOrder d) ∣ d.fieldOrder ^ e - 1 :=
      Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _ ((hrp.coprime_iff_not_dvd).2 h6)) hdvd
    have := Nat.le_of_dvd (by omega) h7
    omega
  · have hek : k = 2 * e := by
      have := (Nat.not_odd_iff_even.1 hko).two_dvd
      rw [he, Item4.eta, if_neg hko]; omega
    have h5 : ¬ r ∣ d.fieldOrder ^ e - 1 := fun h ↦ by
      have := Nat.le_of_dvd (by omega) ((hone e).1 h); omega
    have h7 : rPart r (lieOrder d) ∣ d.fieldOrder ^ e + 1 :=
      Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ ((hrp.coprime_iff_not_dvd).2 h5)) hdvd
    obtain ⟨c, hc⟩ := h7
    have hc2 : c ≠ 1 := by
      rintro rfl
      have h8 : Even (d.fieldOrder ^ e + 1) := (hodd.pow).add_odd odd_one
      rw [hc, mul_one, rPart] at h8
      exact (Nat.not_even_iff_odd.2 ((hrp.odd_of_ne_two (by omega)).pow)) h8
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have : rPart r (lieOrder d) * 2 ≤ rPart r (lieOrder d) * c := Nat.mul_le_mul_left _ (by omega)
    omega

theorem j_41 : J_41 := by
  intro d' hd hc
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d' with
  | A n q => exact ⟨⟨by simp [topIndex], le_rfl⟩, fun e he ↦ he.2⟩
  | B n q | C n q =>
    refine ⟨⟨by simp only [topIndex]; omega, .inr ⟨even_two_mul n, le_rfl⟩⟩, fun e he ↦ ?_⟩
    obtain ⟨_, h | h⟩ := he <;> simp only [topIndex] <;> omega
  | D n q =>
    refine ⟨⟨by simp only [topIndex]; omega, .inr ⟨⟨n - 1, by simp only [topIndex]; omega⟩, le_rfl⟩⟩,
      fun e he ↦ ?_⟩
    obtain ⟨_, ⟨_, h | h⟩ | h⟩ := he
    · simp only [topIndex]; omega
    · have := Nat.le_of_dvd (by omega) h; simp only [topIndex]; omega
    · simp only [topIndex]; omega
  | twistedD n q =>
    refine ⟨⟨by simp only [topIndex]; omega, .inr (.inr rfl)⟩, fun e he ↦ ?_⟩
    obtain ⟨_, h | h | h⟩ := he <;> simp only [topIndex] <;> omega
  | twistedA n q =>
    have key : ∀ E, (E = if Even n then 2 * n + 2 else 2 * n) →
        InCycE (.twistedA n q) E ∧ ∀ e, InCycE (.twistedA n q) e → e ≤ E := by
      intro E hE
      split_ifs at hE with h
      · rw [Nat.even_iff] at h
        refine ⟨⟨by omega, .inr (.inl (by omega))⟩, fun e he ↦ ?_⟩
        obtain ⟨_, h | h | h⟩ := he <;> omega
      · rw [Nat.not_even_iff] at h
        refine ⟨⟨by omega, .inr (.inl (by omega))⟩, fun e he ↦ ?_⟩
        obtain ⟨_, h | h | h⟩ := he <;> omega
    refine key _ ?_
    simp only [topIndex]
    split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | (subst h1; rfl) | (subst h2; rfl) |
      (subst h1; exact absurd (by decide) h2) | (subst h1; exact absurd (by decide) h3) |
      (subst h2; exact absurd h3 (by decide)) | (subst h3; exact absurd h4 (by decide)) | simp_all
  | suzuki m => simp at hc
  | reeF4 m => simp at hc
  | tits => simp at hc
  | G2 q | F4 q | E6 q | E7 q | E8 q | twistedE6 q | trialityD4 q | reeG2 m =>
    refine ⟨by simp only [InCycE, topIndex]; decide, fun e he ↦ ?_⟩
    simp only [InCycE, mem_insert, mem_singleton] at he
    simp only [topIndex]; omega

theorem j_42 : J_42 := by
  intro d' hd hc x hx hxp hxT
  have hp := d'.characteristic_prime
  have hq := LieTypeIndex.fieldOrder_eq_characteristic_pow d'
  have hu2 : 2 ≤ d'.fieldOrder := d'.one_lt_fieldOrder
  have hxI : x ∣ inndiagOrder d' := by rw [← order_mul_diag d' hd]; exact hxT.mul_right _
  suffices h : ∃ e, InCycE d' e ∧ 0 < e ∧
      (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (d'.fieldOrder : ℤ) by
    obtain ⟨e, h1, h0, h2⟩ := h
    refine ⟨e, h1, h2, ?_⟩
    have h3 : (x : ℤ) ∣ ((d'.fieldOrder ^ e - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      push_cast
      exact h2.trans (cyc_dvd e h0 _)
    have h4 := Int.natCast_dvd_natCast.1 h3
    rw [hq, ← pow_mul, Item4.dvd_pow_sub_one hp.pos] at h4
    exact h4
  have np : ∀ k, ¬ x ∣ d'.fieldOrder ^ k := fun k h ↦ hxp
    ((Nat.prime_dvd_prime_iff_eq hx hp).1 (hx.dvd_of_dvd_pow (hx.dvd_of_dvd_pow (hq ▸ h))))
  -- the factors `u^i - 1` and `u^i + 1`
  have hm : ∀ i, 0 < i → (∀ e, 0 < e → e ∣ i → InCycE d' e) → x ∣ d'.fieldOrder ^ i - 1 →
      ∃ e, InCycE d' e ∧ 0 < e ∧
        (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (d'.fieldOrder : ℤ) := by
    intro i hi h1 h2
    obtain ⟨e, h3, h4⟩ := mem_minus hx (by omega) hi h2
    exact ⟨e, h1 e (Nat.pos_of_dvd_of_pos h3 hi) h3, Nat.pos_of_dvd_of_pos h3 hi, h4⟩
  have hpl : ∀ i, 0 < i → (∀ e, 0 < e → e ∣ 2 * i → ¬ e ∣ i → InCycE d' e) →
      x ∣ d'.fieldOrder ^ i + 1 → ∃ e, InCycE d' e ∧ 0 < e ∧
        (x : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (d'.fieldOrder : ℤ) := by
    intro i hi h1 h2
    obtain ⟨e, h3, h4, h5⟩ := mem_plus hx hu2 hi h2
    have h0 := Nat.pos_of_dvd_of_pos h3 (by omega : 0 < 2 * i)
    exact ⟨e, h1 e h0 h3 h4, h0, h5⟩
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → ℕ), x ∣ ∏ i ∈ s, g i → ∃ i ∈ s, x ∣ g i := fun s g h ↦
    (hx.prime.dvd_finsetProd_iff g).1 h
  have odd_half : ∀ e i, Odd e → e ∣ 2 * i → e ∣ i := fun e i h1 h2 ↦
    (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 h1)).1 h2
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d' with
  | A n q =>
    simp only [LieTypeIndex.fieldOrder_A] at *
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hx.dvd_mul.1 hxI).resolve_left (np _))
    rw [mem_Icc] at hi
    exact hm i (by omega) (fun e h0 h1 ↦ ⟨h0, (Nat.le_of_dvd (by omega) h1).trans hi.2⟩) h
  | twistedA n q =>
    simp only [LieTypeIndex.fieldOrder_twistedA] at *
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hx.dvd_mul.1 hxI).resolve_left (np _))
    rw [mem_Icc] at hi
    rw [twistedFactor] at h
    split_ifs at h with hev
    · refine hm i (by omega) (fun e h0 h1 ↦ ⟨h0, ?_⟩) h
      have h2 := Nat.le_of_dvd (by omega) h1
      rcases Nat.even_or_odd e with h3 | h3
      · rw [Nat.even_iff] at h3; omega
      · have h4 : 2 * e ∣ i := (Nat.coprime_two_left.2 h3).mul_dvd_of_dvd_of_dvd hev.two_dvd h1
        have := Nat.le_of_dvd (by omega) h4
        exact .inl ⟨h3, by omega⟩
    · refine hpl i (by omega) (fun e h0 h1 h2 ↦ ⟨h0, .inr (.inl ?_)⟩) h
      have h4 : ¬ Odd e := fun h3 ↦ h2 (odd_half e i h3 h1)
      have h5 := Nat.le_of_dvd (by omega) h1
      obtain ⟨c, rfl⟩ := (Nat.not_odd_iff_even.1 h4).two_dvd
      have h6 := Nat.dvd_of_mul_dvd_mul_left two_pos h1
      have h7 : Odd c := Odd.of_dvd_nat (Nat.not_even_iff_odd.1 hev) h6
      rw [Nat.odd_iff] at h7
      omega
  | B n q | C n q =>
    simp only [LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C] at *
    obtain ⟨i, hi, h⟩ := hprod _ _ ((hx.dvd_mul.1 hxI).resolve_left (np _))
    rw [mem_Icc] at hi
    refine hm (2 * i) (by omega) (fun e h0 h1 ↦ ⟨h0, ?_⟩) h
    rcases Nat.even_or_odd e with h3 | h3
    · exact .inr ⟨h3, (Nat.le_of_dvd (by omega) h1).trans (by omega)⟩
    · exact .inl ⟨h3, (Nat.le_of_dvd (by omega) (odd_half e i h3 h1)).trans hi.2⟩
  | D n q =>
    simp only [LieTypeIndex.fieldOrder_D] at *
    rcases hx.dvd_mul.1 hxI with h | h
    · refine hm n (by omega) (fun e h0 h1 ↦ ⟨h0, ?_⟩) ((hx.dvd_mul.1 h).resolve_left (np _))
      rcases Nat.even_or_odd e with h3 | h3
      · exact .inr ⟨h3, (Nat.le_of_dvd (by omega) h1).trans (by omega)⟩
      · exact .inl ⟨h3, .inr h1⟩
    · obtain ⟨i, hi, h⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      refine hm (2 * i) (by omega) (fun e h0 h1 ↦ ⟨h0, ?_⟩) h
      rcases Nat.even_or_odd e with h3 | h3
      · exact .inr ⟨h3, (Nat.le_of_dvd (by omega) h1).trans (by omega)⟩
      · exact .inl ⟨h3, .inl ((Nat.le_of_dvd (by omega) (odd_half e i h3 h1)).trans hi.2)⟩
  | twistedD n q =>
    simp only [LieTypeIndex.fieldOrder_twistedD] at *
    rcases hx.dvd_mul.1 hxI with h | h
    · refine hpl n (by omega) (fun e h0 h1 h2 ↦ ⟨h0, .inr ?_⟩)
        ((hx.dvd_mul.1 h).resolve_left (np _))
      have h4 : ¬ Odd e := fun h3 ↦ h2 (odd_half e n h3 h1)
      obtain ⟨c, hc'⟩ := h1
      rcases Nat.lt_or_ge c 2 with h5 | h5
      · right
        have : c ≠ 0 := by rintro rfl; omega
        obtain rfl : c = 1 := by omega
        omega
      · left
        refine ⟨Nat.not_odd_iff_even.1 h4, ?_⟩
        have := Nat.mul_le_mul_left e h5
        omega
    · obtain ⟨i, hi, h⟩ := hprod _ _ h
      rw [mem_Icc] at hi
      refine hm (2 * i) (by omega) (fun e h0 h1 ↦ ⟨h0, ?_⟩) h
      rcases Nat.even_or_odd e with h3 | h3
      · exact .inr (.inl ⟨h3, (Nat.le_of_dvd (by omega) h1).trans (by omega)⟩)
      · exact .inl ⟨h3, (Nat.le_of_dvd (by omega) (odd_half e i h3 h1)).trans hi.2⟩
  | suzuki m => simp at hc
  | reeF4 m => simp at hc
  | tits => simp at hc
  | trialityD4 q =>
    simp only [LieTypeIndex.fieldOrder_trialityD4] at *
    have dm : ∀ i, 0 < i → (∀ e ∈ i.divisors, e ∈ ({1, 2, 3, 6, 12} : Finset ℕ)) →
        ∀ e, 0 < e → e ∣ i → InCycE (.trialityD4 q) e := fun i hi h e _ h1 ↦
      h e (Nat.mem_divisors.2 ⟨h1, hi.ne'⟩)
    have h := (hx.dvd_mul.1 hxI).resolve_left (np _)
    rcases hx.dvd_mul.1 h with h | h
    · rcases hx.dvd_mul.1 h with h | h
      · -- `Q^8 + Q^4 + 1 = (Q^4 - Q^2 + 1)(Q^4 + Q^2 + 1)`
        set Q := q.card
        have hQ2 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have e1 : Q ^ 8 + Q ^ 4 + 1 = (Q ^ 4 - Q ^ 2 + 1) * (Q ^ 4 + Q ^ 2 + 1) := by
          zify [hQ2]; ring
        rw [e1] at h
        rcases hx.dvd_mul.1 h with h | h
        · have h6 : x ∣ Q ^ 6 + 1 := by
            have e2 : Q ^ 6 + 1 = (Q ^ 4 - Q ^ 2 + 1) * (Q ^ 2 + 1) := by zify [hQ2]; ring
            rw [e2]; exact h.mul_right _
          obtain ⟨e, h3, h4, h5⟩ := mem_plus hx hu2 (by norm_num) h6
          have h7 : e = 4 ∨ e = 12 := by
            have : ∀ e ∈ (2 * 6).divisors, ¬ e ∣ 6 → e = 4 ∨ e = 12 := by decide
            exact this e (Nat.mem_divisors.2 ⟨h3, by norm_num⟩) h4
          rcases h7 with rfl | rfl
          · exfalso
            have h8 : x ∣ Q ^ 2 + 1 := by
              have h9 : (Polynomial.cyclotomic 4 ℤ).eval (Q : ℤ) ∣ (Q : ℤ) ^ 2 + 1 := by
                have h10 := cyc_pow 4 (by norm_num) (Q : ℤ)
                have h11 := cyc_pow 2 (by norm_num) (Q : ℤ)
                rw [show Nat.divisors 4 = insert 4 (Nat.divisors 2) by decide,
                  prod_insert (by decide), h11] at h10
                have h12 : (Q : ℤ) ^ 2 - 1 ≠ 0 := by
                  have : 1 < Q ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
                  have h2 : (1 : ℤ) < (Q : ℤ) ^ 2 := by exact_mod_cast this
                  omega
                refine dvd_of_eq (mul_right_cancel₀ h12 (h10.trans (by ring)))
              exact_mod_cast h5.trans h9
            have h9 : x ∣ 3 := by
              have e3 : Q ^ 4 - Q ^ 2 + 1 + 3 * Q ^ 2 = (Q ^ 2 + 1) * (Q ^ 2 + 1) := by
                zify [hQ2]; ring
              have h10 : x ∣ 3 * Q ^ 2 := (Nat.dvd_add_right h).1 (by rw [e3]; exact h8.mul_right _)
              exact (hx.dvd_mul.1 h10).resolve_right (np _)
            obtain rfl := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_three).1 h9
            have h11 : (Q ^ 2 + 1) % 3 ≠ 0 := by
              rw [Nat.add_mod, Nat.pow_mod]
              have : Q % 3 < 3 := Nat.mod_lt _ (by norm_num)
              interval_cases Q % 3 <;> norm_num
            exact h11 (Nat.mod_eq_zero_of_dvd h8)
          · exact ⟨12, by simp only [InCycE]; decide, by norm_num, h5⟩
        · refine hm 6 (by norm_num) (dm 6 (by norm_num) (by decide)) (h.trans ⟨Q ^ 2 - 1, ?_⟩)
          have h7 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ (by omega)
          have h8 : 1 ≤ Q ^ 6 := Nat.one_le_pow _ _ (by omega)
          zify [h7, h8]; ring
      · exact hm 6 (by norm_num) (dm 6 (by norm_num) (by decide)) h
    · exact hm 2 (by norm_num) (dm 2 (by norm_num) (by decide)) h
  | reeG2 m =>
    simp only [LieTypeIndex.fieldOrder_reeG2] at *
    have h := (hx.dvd_mul.1 hxI).resolve_left (np _)
    rcases hx.dvd_mul.1 h with h | h
    · refine hpl 3 (by norm_num) (fun e _ h1 h2 ↦ ?_) h
      have : ∀ e ∈ (2 * 3).divisors, ¬ e ∣ 3 → e ∈ ({1, 2, 6} : Finset ℕ) := by decide
      exact this e (Nat.mem_divisors.2 ⟨h1, by norm_num⟩) h2
    · refine hm 1 (by norm_num) (fun e _ h1 ↦ ?_) (by rwa [pow_one])
      rw [Nat.dvd_one.1 h1]; simp [InCycE]
  | G2 q | F4 q | E6 q | E7 q | E8 q | twistedE6 q =>
    simp only [LieTypeIndex.fieldOrder_G2, LieTypeIndex.fieldOrder_F4, LieTypeIndex.fieldOrder_E6,
      LieTypeIndex.fieldOrder_E7, LieTypeIndex.fieldOrder_E8, LieTypeIndex.fieldOrder_twistedE6] at *
    have h := (hx.dvd_mul.1 hxI).resolve_left (np _)
    simp only [hx.dvd_mul] at h
    casesm* _ ∨ _
    all_goals
      first
      | exact hm _ (by norm_num) (fun e _ h1 ↦ by
          have h3 := Nat.le_of_dvd (by norm_num) h1
          simp only [InCycE]; interval_cases e <;> revert h1 <;> decide) h
      | exact hpl _ (by norm_num) (fun e _ h1 h2 ↦ by
          have h3 := Nat.le_of_dvd (by norm_num) h1
          simp only [InCycE]; interval_cases e <;> revert h1 h2 <;> decide) h

/-- `x ∣ gcd(m, u ∓ 1)`, `x ∤ |T|`, `(u ∓ 1)² ∣ |T| d_T`, `d_T ∣ u ∓ 1`: impossible. -/
theorem TF.diag_aux {x v T D : ℕ} (hx : x.Prime) (hv : 0 < v) (hxv : x ∣ v) (hT : ¬ x ∣ T)
    (hD : D ∣ v) (h : v * v ∣ T * D) : False := by
  set c := v.factorization x
  have hc : 1 ≤ c := (hx.dvd_iff_one_le_factorization hv.ne').1 hxv
  have h1 : x ^ c ∣ v := Nat.ordProj_dvd v x
  have h2 : x ^ (c + c) ∣ T * D := by rw [pow_add]; exact (mul_dvd_mul h1 h1).trans h
  have h3 : x ^ (c + c) ∣ D :=
    (Nat.Coprime.pow_left _ (hx.coprime_iff_not_dvd.2 hT)).dvd_of_dvd_mul_left h2
  have := (hx.pow_dvd_iff_le_factorization hv.ne').1 (h3.trans hD)
  omega

theorem j_43 : J_43 := by
  intro d' k x hd hk hx h5 hax h
  refine (hx.dvd_mul.1 h).elim id fun hxk ↦ ?_
  by_contra hT
  have h1 : x ∣ diagNumber d' * (6 * d'.fieldExponent) := (hxk.trans hk).trans (out_dvd_six d')
  have small : ∀ m, 0 < m → m ≤ 4 → ¬ x ∣ m := fun m h0 h1 h2 ↦ by
    have := Nat.le_of_dvd h0 h2; omega
  have h2 : x ∣ diagNumber d' := by
    refine (hx.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
    rcases hx.dvd_mul.1 h2 with h3 | h3
    · rw [show 6 = 2 * 3 by norm_num] at h3
      exact (hx.dvd_mul.1 h3).elim (small 2 (by norm_num) (by norm_num))
        (small 3 (by norm_num) (by norm_num))
    · have := Nat.le_of_dvd d'.fieldExponent_pos h3; omega
  have hmul := order_mul_diag d' hd
  rw [LieTypeIndex.inStandardRange_iff] at hd
  have g : ∀ m b, 0 < m → m ≤ 4 → ¬ x ∣ Nat.gcd m b := fun m b h0 h4 h6 ↦
    small m h0 h4 (h6.trans (Nat.gcd_dvd_left _ _))
  cases d' with
  | A n q =>
    have hq := q.isPrimePow_card.one_lt
    have hn : 5 ≤ n + 1 := by
      have := Nat.le_of_dvd (by omega) (h2.trans (Nat.gcd_dvd_left _ _)); omega
    refine diag_aux (D := diagNumber (.A n q)) hx (by omega : 0 < q.card - 1) (h2.trans (Nat.gcd_dvd_right _ _)) hT
      (Nat.gcd_dvd_right _ _) ?_
    rw [hmul]
    refine Dvd.dvd.mul_left ?_ _
    have hs : ({2, 3} : Finset ℕ) ⊆ Icc 2 (n + 1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i ↦ q.card ^ i - 1) hs)
    rw [prod_pair (by norm_num)]
    have h6 : ∀ i, q.card - 1 ∣ q.card ^ i - 1 := fun i ↦ by
      simpa using Nat.sub_dvd_pow_sub_pow q.card 1 i
    exact mul_dvd_mul (h6 2) (h6 3)
  | twistedA n q =>
    have hq := q.isPrimePow_card.one_lt
    have hn : 5 ≤ n + 1 := by
      have := Nat.le_of_dvd (by omega) (h2.trans (Nat.gcd_dvd_left _ _)); omega
    refine diag_aux (D := diagNumber (.twistedA n q)) hx (by omega : 0 < q.card + 1) (h2.trans (Nat.gcd_dvd_right _ _)) hT
      (Nat.gcd_dvd_right _ _) ?_
    rw [hmul]
    refine Dvd.dvd.mul_left ?_ _
    have hs : ({2, 3} : Finset ℕ) ⊆ Icc 2 (n + 1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i ↦ twistedFactor q.card i) hs)
    rw [prod_pair (by norm_num)]
    refine mul_dvd_mul ?_ ?_
    · rw [twistedFactor, if_pos (by decide)]
      refine ⟨q.card - 1, ?_⟩
      have h7 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h8 : 1 ≤ q.card := by omega
      zify [h7, h8]; ring
    · rw [twistedFactor, if_neg (by decide)]
      have := Odd.nat_add_dvd_pow_add_pow q.card 1 (n := 3) (by decide)
      simpa using this
  | B n q | C n q | E7 q => exact g 2 _ (by norm_num) (by norm_num) h2
  | D n q | twistedD n q => exact g 4 _ (by norm_num) (by norm_num) h2
  | E6 q | twistedE6 q => exact g 3 _ (by norm_num) (by norm_num) h2
  | E8 q | F4 q | G2 q | trialityD4 q | suzuki m | reeG2 m | reeF4 m | tits =>
    exact small 1 (by norm_num) (by norm_num) h2

theorem j_44 : J_44 := by
  intro d' k hd hc hk
  set p := d'.characteristic with hpd
  have hp : p.Prime := d'.characteristic_prime
  obtain ⟨-, -, -, -, hdg⟩ := form d' hd
  have h0 := (diag_pos d').ne'
  have ha := d'.fieldExponent_pos.ne'
  have h1 := hk.trans (out_dvd_six d')
  have h2 := (Nat.factorization_le_iff_dvd (fun h ↦ (lieOut_pos d').ne' (by
    rw [h] at hk; exact zero_dvd_iff.1 hk)) (Nat.mul_ne_zero h0
      (Nat.mul_ne_zero (by norm_num) ha))).2 h1 p
  rw [Nat.factorization_mul h0 (Nat.mul_ne_zero (by norm_num) ha), Nat.factorization_mul (by norm_num) ha,
    add_apply, add_apply, Nat.factorization_eq_zero_of_not_dvd hdg] at h2
  have h3 : Nat.factorization 6 p ≤ 1 := by
    by_contra h4
    have h5 := (hp.pow_dvd_iff_le_factorization (by norm_num : (6 : ℕ) ≠ 0)).2 (by omega : 2 ≤ _)
    have h6 : p ≤ 2 := by
      by_contra h7
      have := Nat.le_of_dvd (by norm_num) h5
      nlinarith
    have := hp.two_le
    omega
  omega

end Kourovka.Blueprint
