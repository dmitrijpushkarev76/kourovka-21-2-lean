import KourovkaLean.TrackE.DZero

/-!
# TEXT D, sections 7, 8 and 6.1: `D_7`, `D_8`, `D_61`
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

namespace TrackE

theorem two_digits (m : ℕ) : 2 ^ (Nat.digits 2 m).sum ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.digits_def' (by norm_num) hm, List.sum_cons, pow_add]
      have h1 := ih (m / 2) (by omega)
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases this with h | h
      · rw [h, pow_zero, one_mul]; omega
      · rw [h, pow_one]; omega

/-- "v_2(n!) ≥ n − log_2(n+1)". -/
theorem two_factorial (m : ℕ) : 2 ^ m ≤ (m + 1) * rPart 2 m.factorial := by
  haveI := Fact.mk Nat.prime_two
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two (n := m)
  rw [← Nat.padicValNat_def, padic_eq Nat.prime_two] at h1
  have h2 := two_digits m
  have h3 := Nat.digit_sum_le 2 m
  calc 2 ^ m = 2 ^ (Nat.digits 2 m).sum * 2 ^ m.factorial.factorization 2 := by
        rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_right _ h2

theorem two_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a * (b + 1) ≤ 2 ^ b * (a + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have h2 : 2 ^ b ≤ 2 ^ b * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
    calc 2 ^ a * (b + 1 + 1) = 2 ^ a * (b + 1) + 2 ^ a := by ring
      _ ≤ 2 ^ b * (a + 1) + 2 ^ b * (a + 1) := by omega
      _ = _ := by ring

theorem alt_nine : ∀ x : ℕ, 8 ≤ x → (3 * x + 2) * (128 * x ^ 3) < 2 ^ (3 * x + 1) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h1 : (3 * (x + 1) + 2) ≤ 2 * (3 * x + 2) := by omega
    have h2 : (x + 1) ^ 3 ≤ 2 * x ^ 3 := by
      have : 2 * x ^ 3 = (x * x ^ 2) * 2 := by ring
      have h3 : 8 * x ^ 2 ≤ x * x ^ 2 := Nat.mul_le_mul_right _ hx
      nlinarith
    calc (3 * (x + 1) + 2) * (128 * (x + 1) ^ 3) ≤ 2 * (3 * x + 2) * (128 * (2 * x ^ 3)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 4 * ((3 * x + 2) * (128 * x ^ 3)) := by ring
      _ < 8 * 2 ^ (3 * x + 1) := by omega
      _ = _ := by rw [show 3 * (x + 1) + 1 = 3 * x + 1 + 3 by ring, pow_add]; ring

theorem alt_twelve : ∀ x : ℕ, 4 ≤ x → (6 * x + 2) * (512 * x ^ 4) < 2 ^ (6 * x + 1) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h1 : (6 * (x + 1) + 2) ≤ 2 * (6 * x + 2) := by omega
    have h2 : (x + 1) ^ 4 ≤ 16 * x ^ 4 := by
      calc (x + 1) ^ 4 ≤ (2 * x) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = _ := by ring
    calc (6 * (x + 1) + 2) * (512 * (x + 1) ^ 4) ≤ 2 * (6 * x + 2) * (512 * (16 * x ^ 4)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = 32 * ((6 * x + 2) * (512 * x ^ 4)) := by ring
      _ < 64 * 2 ^ (6 * x + 1) := by omega
      _ = _ := by rw [show 6 * (x + 1) + 1 = 6 * x + 1 + 6 by ring, pow_add]; ring

end TrackE

open TrackE

theorem d_7 : D_7 := by
  intro d hd m hm h1 h2 h4
  obtain ⟨b9, b12, -, by2⟩ := d_B d hd
  obtain ⟨q, g, M, m₁, n, hq, a2, a3, a4, hst, ht, h3, ho, hM, hM', hS⟩ := InD.form hd
  rw [a2] at h2 h4
  rw [a2, a3, a4] at by2
  rw [a2] at b9 b12
  have hp := q.prime_p
  have hp3 : 3 ≤ q.p := by have := hp.two_le; omega
  have hf := q.exponent_pos
  set x := (q.p - 1) * q.exponent with hx
  have hy : rPart 2 (q.card ^ 2 - 1) ≤ 4 * x := by
    refine by2.trans ?_
    have : 2 * (q.p + 1) ≤ 4 * (q.p - 1) := by omega
    calc 2 * (q.p + 1) * q.exponent ≤ 4 * (q.p - 1) * q.exponent := Nat.mul_le_mul_right _ this
      _ = _ := by rw [hx]; ring
  have hS0 := (order_pos d hst).ne'
  have hm2 := Nat.div_mul_cancel (Nat.dvd_factorial two_pos (by omega : 2 ≤ m))
  have hm0 : m.factorial / 2 ≠ 0 := fun h ↦ by rw [h] at hm2; exact m.factorial_ne_zero (by omega)
  have h5 : rPart 2 m.factorial ≤ 2 * rPart 2 (lieOrder d) := by
    rw [← hm2, TD.rPart_mul hm0 two_ne_zero, mul_comm]
    exact Nat.mul_le_mul (rPart_le two_ne_zero) (rPart_mono Nat.prime_two hS0 h1)
  -- the last step
  have fin : ∀ P, P.Prime → 11 ≤ P → P ∣ dS q.card * dT q.card → ¬ 11 ∣ q.card →
      ¬ 11 ∣ q.card ^ 2 - 1 → ¬ 11 ∣ q.card ^ 2 + 1 → ¬ 11 ∣ q.card ^ 2 - q.card + 1 →
      ¬ 11 ∣ q.card ^ 2 + q.card + 1 → False := by
    intro P hP h11 hPd n0 n1 n2 n3 n4
    have p11 : Nat.Prime 11 := by norm_num
    have hPm : P ≤ m := (hP.dvd_factorial).1 ((hPd.trans h4).trans (Nat.div_dvd_of_dvd
      (Nat.dvd_factorial two_pos (by omega))))
    have h6 : 11 ∣ m.factorial / 2 := by
      refine (p11.dvd_mul.1 (hm2 ▸ Nat.dvd_factorial (by norm_num) (by omega))).resolve_right (by norm_num)
    have h7 := (h6.trans h1).mul_right g
    rw [hS] at h7
    have w : ∀ {a b : ℕ}, ¬ 11 ∣ a → ¬ 11 ∣ a ^ b := fun ha h ↦ ha (p11.dvd_of_dvd_pow h)
    exact ndm p11 (w n0) (ndm p11 (ndm p11 (w n1) (w n2)) (ndm p11 n3 n4)) h7
  have small : x < 8 → False := by
    intro h8
    have hpf : q.p - 1 ≤ x := Nat.le_mul_of_pos_right _ hf
    have hfx : 2 * q.exponent ≤ x := Nat.mul_le_mul_right _ (by omega)
    have hp8 : q.p < 9 := by omega
    have hf4 : q.exponent < 4 := by omega
    have hc := q.card_def
    generalize hP : q.p = P at *
    generalize hF : q.exponent = F at *
    generalize q.card = c at *
    interval_cases P <;> interval_cases F <;> (try omega) <;> (try (exfalso; revert hp; norm_num))
    · subst hc; exact fin 13 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · subst hc; exact fin 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · subst hc; exact fin 37 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · subst hc; exact fin 31 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · subst hc; exact fin 43 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
  refine small ?_
  by_contra hx8
  push Not at hx8
  have h6 := two_factorial m
  rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [hM, show 9 - 6 = 3 by rfl, q.card_def, ← pow_mul] at h2
    have h7 := pow_dvd_factorial hp h2
    have h8 : 3 * x + 1 ≤ m := by
      have : (q.p - 1) * (q.exponent * 3) = 3 * x := by rw [hx]; ring
      omega
    have h9 := two_mono h8
    have h10 := (b9 hM).2.1
    have h11 : rPart 2 m.factorial ≤ 128 * x ^ 3 := by
      refine h5.trans ?_
      rw [h10]
      calc 2 * rPart 2 (q.card ^ 2 - 1) ^ 3 ≤ 2 * (4 * x) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 3)
        _ = _ := by ring
    have h12 := alt_nine x hx8
    have h13 : 2 ^ (3 * x + 1) * (m + 1) ≤ (3 * x + 2) * (128 * x ^ 3) * (m + 1) := by
      calc _ ≤ 2 ^ m * (3 * x + 1 + 1) := h9
        _ ≤ (m + 1) * rPart 2 m.factorial * (3 * x + 1 + 1) := Nat.mul_le_mul_right _ h6
        _ ≤ (m + 1) * (128 * x ^ 3) * (3 * x + 1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h11)
        _ = _ := by ring
    exact absurd (Nat.le_of_mul_le_mul_right h13 (Nat.succ_pos m)) (not_le.2 h12)
  · rw [hM, show 12 - 6 = 6 by rfl, q.card_def, ← pow_mul] at h2
    have h7 := pow_dvd_factorial hp h2
    have h8 : 6 * x + 1 ≤ m := by
      have : (q.p - 1) * (q.exponent * 6) = 6 * x := by rw [hx]; ring
      omega
    have h9 := two_mono h8
    have h10 := (b12 hM).2.1
    have h11 : rPart 2 m.factorial ≤ 512 * x ^ 4 := by
      refine h5.trans ?_
      rw [h10]
      calc 2 * rPart 2 (q.card ^ 2 - 1) ^ 4 ≤ 2 * (4 * x) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 4)
        _ = _ := by ring
    have h12 := alt_twelve x (by omega)
    have h13 : 2 ^ (6 * x + 1) * (m + 1) ≤ (6 * x + 2) * (512 * x ^ 4) * (m + 1) := by
      calc _ ≤ 2 ^ m * (6 * x + 1 + 1) := h9
        _ ≤ (m + 1) * rPart 2 m.factorial * (6 * x + 1 + 1) := Nat.mul_le_mul_right _ h6
        _ ≤ (m + 1) * (512 * x ^ 4) * (6 * x + 1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h11)
        _ = _ := by ring
    exact absurd (Nat.le_of_mul_le_mul_right h13 (Nat.succ_pos m)) (not_le.2 h12)

namespace TrackE

set_option maxRecDepth 100000 in
theorem spor_D (s : SporadicName) : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 7, 1 ≤ f → p ≠ 2 → p ^ (f * 3) ∣ sporadicOrder s →
      dS (p ^ f) * dT (p ^ f) * dW (p ^ f) ∣ sporadicOrder s →
        ¬ sporadicOrder s * 2 ∣ (p ^ f) ^ 9 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 4 - 1) * ((p ^ f) ^ 6 - 1) ∧
        ¬ sporadicOrder s * 4 ∣ (p ^ f) ^ 12 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 4 - 1) ^ 2 *
          ((p ^ f) ^ 6 - 1) := by
  cases s <;> decide +kernel

end TrackE

theorem d_8 : D_8 := by
  intro d hd s k h1 _ hk hr h2
  obtain ⟨o9, o12, -⟩ := d_0 d hd
  obtain ⟨q, hq, a2, a3, -, -, -, -, -, hM⟩ := InD.data hd
  rw [a2] at h2 hr
  rw [a3] at hr
  have h3 : q.p ^ (q.exponent * 3) ∣ sporadicOrder s := by
    rw [pow_mul, ← q.card_def]
    exact (pow_dvd_pow _ hk).trans (hr ▸ rPart_dvd _ _)
  have h4 := spor_prime q.prime_p ((dvd_pow_self _ (by have := q.exponent_pos; omega)).trans
    (h3.trans (spor_dvd s)))
  have h5 : q.exponent < 7 := by
    by_contra h6
    have h7 : q.p ^ 21 ∣ sporM := (pow_dvd_pow _ (by omega)).trans (h3.trans (spor_dvd s))
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 21 ∣ sporM) _ h4 hq h7
  have h6 := spor_D s _ h4 _ h5 q.exponent_pos hq h3 (by rw [← q.card_def]; exact h2)
  rw [← q.card_def] at h6
  rcases hM with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h6.1 ((o9 q h.symm).2 ▸ Nat.mul_dvd_mul_right h1 2)
  · exact h6.2 ((o12 q h).2 ▸ Nat.mul_dvd_mul_right h1 4)

theorem d_61 : D_61 := by
  intro d hd
  obtain ⟨m, h1, h2⟩ := order_form d hd
  have hf : (lieOrder d).factorization d.characteristic = d.fieldExponent * lieN d :=
    Nat.pow_right_injective d.characteristic_prime.two_le (rPart_char d hd)
  rw [hf, rPart_char d hd]
  by_cases ht : d = .tits
  · subst ht
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber,
      LieTypeIndex.characteristic_tits, LieTypeIndex.fieldExponent_tits, lieN]
    norm_num
  have h3 : lieOrder d * lieOut d = inndiagOrder d * (fieldNumber d * graphNumber d) := by
    rw [lieOut, ← order_mul_diag d hd]; ring
  have h4 : inndiagOrder d ≤ (d.characteristic ^ (d.fieldExponent * lieN d)) ^ 3 := by
    refine (inndiag_lt_cube d hd ht).le.trans (le_of_eq ?_)
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [h3]
  refine Nat.mul_le_mul h4 ?_
  have w : ∀ a c N : ℕ, c ≤ N → a * c ≤ a * N := fun a c N h ↦ Nat.mul_le_mul_left a h
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_A]
    have h6 : 1 ≤ n := hd.1
    split_ifs with h
    · subst h; exact w _ _ _ (by norm_num)
    · refine w _ _ _ ?_
      have h7 : 2 ≤ n := by omega
      rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
  | twistedA n q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedA]
    have h6 : 2 ≤ n := hd.1
    rw [mul_one, mul_comm 2]
    refine w _ _ _ ?_
    rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
  | B n q | C n q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.fieldExponent_C]
    refine w _ _ _ ?_
    have h6 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    (try split_ifs) <;> omega
  | D n q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_D]
    refine w _ _ _ ?_
    have h6 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hd (by omega)
    split_ifs <;> omega
  | twistedD n q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedD]
    have h6 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hd (by omega)
    rw [mul_one, mul_comm 2]
    exact w _ _ _ (by omega)
  | twistedE6 q | trialityD4 q =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_trialityD4]
    omega
  | tits => exact absurd rfl ht
  | _ =>
    simp only [fieldNumber, graphNumber, lieN, LieTypeIndex.fieldExponent_E6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.fieldExponent_G2, LieTypeIndex.fieldExponent_suzuki,
      LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4]
    refine w _ _ _ ?_
    (try split_ifs) <;> norm_num

end Kourovka.Blueprint
