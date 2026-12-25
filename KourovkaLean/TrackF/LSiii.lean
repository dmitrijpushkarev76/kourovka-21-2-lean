import KourovkaLean.Blueprint.TextM
import KourovkaLean.TrackD.LieGen
import KourovkaLean.TrackB.Class

/-!
# TEXT M, Lemma LS (iii): `|Out T| ≤ 12 log₂ |T|`, for the numbers
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower)

namespace TF

theorem order_ge (d : LieTypeIndex) (hd : d.InStandardRange) :
    2 ^ (d.fieldExponent * lieN d) ≤ lieOrder d := by
  obtain ⟨m, h1, h2⟩ := TD.order_form d hd
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact h2 (dvd_zero _))
  rw [h1]
  exact (Nat.pow_le_pow_left d.characteristic_prime.two_le _).trans (Nat.le_mul_of_pos_right _ hm)

/-- `|Out T| ≤ 12 a N`; a prime divisor of `|Out T|` is at most 3 or at most `a N`. -/
theorem out_bounds (d : LieTypeIndex) (hd : d.InStandardRange) (ht : d ≠ .tits) :
    lieOut d ≤ 12 * (d.fieldExponent * lieN d) ∧
      ∀ x : ℕ, x.Prime → x ∣ lieOut d → x ≤ 3 ∨ x ≤ d.fieldExponent * lieN d := by
  have a0 := d.fieldExponent_pos
  have hN : 1 ≤ lieN d ∧ (diagNumber d ≤ 4 ∨ diagNumber d ≤ lieN d) ∧
      (diagNumber d * (fieldNumber d * graphNumber d) ≤ d.fieldExponent * (12 * lieN d)) := by
    rw [LieTypeIndex.inStandardRange_iff] at hd
    have g1 : ∀ a b : ℕ, 0 < a → Nat.gcd a b ≤ a := fun a b h ↦ Nat.gcd_le_left b h
    have key : ∀ z c a g N : ℕ, z * (c * g) ≤ 12 * N → z * (c * a * g) ≤ a * (12 * N) :=
      fun z c a g N h ↦ by
        calc z * (c * a * g) = a * (z * (c * g)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h
    have key1 : ∀ z a g N : ℕ, z * g ≤ 12 * N → z * (a * g) ≤ a * (12 * N) :=
      fun z a g N h ↦ by
        calc z * (a * g) = a * (z * g) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h
    cases d with
    | A n q =>
      have h1 := g1 (n + 1) (q.card - 1) (by omega)
      have h2 : 1 ≤ n := hd.1
      have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      have h4 : n + 1 ≤ 2 * (n * (n + 1) / 2) := by rw [h3]; nlinarith
      refine ⟨by omega, ?_, key1 _ _ _ _ ?_⟩
      · rcases Nat.lt_or_ge n 2 with h | h
        · left; omega
        · right
          have : 2 * (n + 1) ≤ 2 * (n * (n + 1) / 2) := by rw [h3]; nlinarith
          omega
      · split_ifs <;> omega
    | twistedA n q =>
      have h1 := g1 (n + 1) (q.card + 1) (by omega)
      have h2 : 2 ≤ n := hd.1
      have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      have h4 : 2 * (n + 1) ≤ 2 * (n * (n + 1) / 2) := by rw [h3]; nlinarith
      exact ⟨by omega, .inr (by omega), key _ _ _ _ _ (by omega)⟩
    | B n q | C n q =>
      have h1 := g1 2 (q.card - 1) (by omega)
      have h2 : 2 ≤ n := by omega
      have h4 : 4 ≤ n ^ 2 := by nlinarith
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      refine ⟨by omega, .inl (by omega), key1 _ _ _ _ ?_⟩
      first | (split_ifs <;> omega) | omega
    | D n q =>
      have h1 := g1 4 (q.card ^ n - 1) (by omega)
      have h2 : 4 ≤ n := hd
      have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul h2 (by omega)
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      refine ⟨by omega, .inl (by omega), key1 _ _ _ _ ?_⟩
      split_ifs <;> omega
    | twistedD n q =>
      have h1 := g1 4 (q.card ^ n + 1) (by omega)
      have h2 : 4 ≤ n := hd
      have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul h2 (by omega)
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), key _ _ _ _ _ (by omega)⟩
    | E6 q =>
      have h1 := g1 3 (q.card - 1) (by omega)
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), key1 _ _ _ _ (by omega)⟩
    | twistedE6 q =>
      have h1 := g1 3 (q.card + 1) (by omega)
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), key _ _ _ _ _ (by omega)⟩
    | E7 q =>
      have h1 := g1 2 (q.card - 1) (by omega)
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), key1 _ _ _ _ (by omega)⟩
    | E8 q | F4 q | G2 q =>
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      refine ⟨by omega, .inl (by omega), key1 _ _ _ _ ?_⟩
      first | (split_ifs <;> omega) | omega
    | trialityD4 q =>
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), key _ _ _ _ _ (by omega)⟩
    | suzuki m | reeG2 m | reeF4 m =>
      simp only [lieN, diagNumber, fieldNumber, graphNumber, LieTypeIndex.fieldExponent]
      exact ⟨by omega, .inl (by omega), by omega⟩
    | tits => exact absurd rfl ht
  obtain ⟨h1, h2, h3⟩ := hN
  refine ⟨?_, fun x hx hxd ↦ ?_⟩
  · rw [lieOut, mul_assoc]; linarith [h3]
  · have h4 := hxd.trans (out_dvd_six d)
    have hD := TD.diag_pos d
    have hle : lieN d ≤ d.fieldExponent * lieN d := Nat.le_mul_of_pos_left _ a0
    rcases hx.dvd_mul.1 h4 with h5 | h5
    · rcases h2 with h2 | h2
      · left
        have h6 := Nat.le_of_dvd hD h5
        by_contra h7
        have : x = 4 := by omega
        rw [this] at hx; exact absurd hx (by norm_num)
      · right; exact (Nat.le_of_dvd hD h5).trans (h2.trans hle)
    · rcases hx.dvd_mul.1 h5 with h6 | h6
      · left
        rw [show 6 = 2 * 3 by norm_num] at h6
        rcases hx.dvd_mul.1 h6 with h7 | h7
        · have := Nat.le_of_dvd (by norm_num) h7; omega
        · exact Nat.le_of_dvd (by norm_num) h7
      · right
        exact (Nat.le_of_dvd a0 h6).trans (Nat.le_mul_of_pos_right _ h1)

theorem order_ge_eight (d : LieTypeIndex) (hd : d.InStandardRange) (ht : d ≠ .tits) :
    8 ≤ lieOrder d := by
  have a0 := d.fieldExponent_pos
  by_cases hA : ∃ q, d = .A 1 q
  · obtain ⟨q, rfl⟩ := hA
    have hq : 4 ≤ q.card := ((LieTypeIndex.inStandardRange_iff _).1 hd).2 rfl
    have h1 := TD.order_mul_diag _ hd
    have h2 : diagNumber (.A 1 q) ≤ 2 := Nat.gcd_le_left _ two_pos
    have h3 : inndiagOrder (.A 1 q) = q.card * (q.card ^ 2 - 1) := by
      simp [inndiagOrder]
    rw [h3] at h1
    have h4 : 4 * 15 ≤ q.card * (q.card ^ 2 - 1) :=
      Nat.mul_le_mul hq (by have := Nat.pow_le_pow_left hq 2; omega)
    have h5 := Nat.mul_le_mul_left (lieOrder (.A 1 q)) h2
    omega
  · have h3 : 3 ≤ d.fieldExponent * lieN d := by
      suffices h : 3 ≤ lieN d ∨ (3 ≤ d.fieldExponent ∧ 1 ≤ lieN d) by
        rcases h with h | h <;> nlinarith
      rw [LieTypeIndex.inStandardRange_iff] at hd
      cases d with
      | A n q =>
        left
        have h2 : 2 ≤ n := by
          have := hd.1
          by_contra h; exact hA ⟨q, by congr 1; omega⟩
        simp only [lieN]
        exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)
      | twistedA n q =>
        left
        have h2 : 2 ≤ n := hd.1
        simp only [lieN]
        exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)
      | B n q | C n q => left; have h2 : 2 ≤ n := by omega
                         simp only [lieN]; nlinarith
      | D n q | twistedD n q =>
        left
        have h2 : 4 ≤ n := hd
        have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul h2 (by omega)
        simp only [lieN]; omega
      | suzuki m => right; simp only [lieN, LieTypeIndex.fieldExponent]; have : 1 ≤ m := hd; omega
      | tits => exact absurd rfl ht
      | _ => left; simp only [lieN]; omega
    exact (Nat.pow_le_pow_right two_pos h3).trans (order_ge d hd)

end TF

open TF

theorem lS_iii : LS_iii := by
  intro d hd
  by_cases ht : d = .tits
  · subst ht
    have h1 : (2 : ℝ) ≤ Real.logb 2 (lieOrder .tits) := by
      rw [show (lieOrder .tits : ℝ) = 17971200 by
        have : lieOrder .tits = 17971200 := by simp [lieOrder, inndiagOrder, diagNumber]
        rw [this]; norm_num]
      rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
      norm_num
    have h2 : lieOut .tits = 2 := by simp [lieOut, diagNumber, fieldNumber, graphNumber]
    rw [h2]
    refine ⟨by push_cast; linarith, fun x hx hd ↦ ?_⟩
    have h3 : (x : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd two_pos hd
    linarith
  · obtain ⟨h1, h2⟩ := out_bounds d hd ht
    have h8 := order_ge_eight d hd ht
    have hpos : (0 : ℝ) < lieOrder d := by exact_mod_cast (by omega : 0 < lieOrder d)
    have hl : ((d.fieldExponent * lieN d : ℕ) : ℝ) ≤ Real.logb 2 (lieOrder d) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hpos, Real.rpow_natCast]
      exact_mod_cast order_ge d hd
    have hl3 : (3 : ℝ) ≤ Real.logb 2 (lieOrder d) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hpos]
      have : (8 : ℝ) ≤ lieOrder d := by exact_mod_cast h8
      norm_num; linarith
    refine ⟨?_, fun x hx hxd ↦ ?_⟩
    · have : (lieOut d : ℝ) ≤ 12 * ((d.fieldExponent * lieN d : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · rcases h2 x hx hxd with h | h
      · have : (x : ℝ) ≤ 3 := by exact_mod_cast h
        linarith
      · have : (x : ℝ) ≤ ((d.fieldExponent * lieN d : ℕ) : ℝ) := by exact_mod_cast h
        linarith

end Kourovka.Blueprint
