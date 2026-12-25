import KourovkaLean.TrackA.AltOut

/-!
# Vol. II, Part II, 4.7: `T` of Lie type, `13 ≤ n ≤ 18`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

set_option maxRecDepth 100000

/-- `18!/2`. -/
def X18 : ℕ := Nat.factorial 18 / 2

def Good47 (o : ℕ) : Prop := ¬ (11 ∣ o ∧ 13 ∣ o)

instance (o : ℕ) : Decidable (Good47 o) := by unfold Good47; infer_instance

theorem good47A : ∀ r ∈ [2, 3, 5, 7, 11, 13, 17], ∀ n < 6, ∀ a < 16, 1 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ X18 →
    Good47 ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((r ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (r ^ a - 1)) ∧
    Good47 ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (r ^ a) i) /
        Nat.gcd (n + 1) (r ^ a + 1)) := by decide +kernel

theorem good47B : ∀ r ∈ [2, 3, 5, 7, 11, 13, 17], ∀ n < 4, ∀ a < 16, 2 ≤ n → 1 ≤ a →
    r ^ (a * n ^ 2) ∣ X18 →
    Good47 ((r ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((r ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (r ^ a - 1)) := by decide +kernel

theorem good47D : ∀ r ∈ [2, 3, 5, 7, 11, 13, 17], r ^ 12 ∣ X18 →
    Good47 ((r ^ 1) ^ (4 * (4 - 1)) * ((r ^ 1) ^ 4 - 1) *
      (∏ i ∈ Icc 1 (4 - 1), ((r ^ 1) ^ (2 * i) - 1)) / Nat.gcd 4 ((r ^ 1) ^ 4 - 1)) ∧
    Good47 ((r ^ 1) ^ (4 * (4 - 1)) * ((r ^ 1) ^ 4 + 1) *
      (∏ i ∈ Icc 1 (4 - 1), ((r ^ 1) ^ (2 * i) - 1)) / Nat.gcd 4 ((r ^ 1) ^ 4 + 1)) ∧
    Good47 ((r ^ 1) ^ 12 * (((r ^ 1) ^ 8 + (r ^ 1) ^ 4 + 1) * ((r ^ 1) ^ 6 - 1) *
      ((r ^ 1) ^ 2 - 1)) / 1) := by decide +kernel

theorem good47G : ∀ r ∈ [2, 3, 5, 7, 11, 13, 17], ∀ a < 3, 1 ≤ a → r ^ (a * 6) ∣ X18 →
    Good47 ((r ^ a) ^ 6 * (((r ^ a) ^ 2 - 1) * ((r ^ a) ^ 6 - 1)) / 1) := by decide +kernel

theorem good47Sz : ∀ m < 4,
    Good47 ((2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1)) / 1) := by
  decide +kernel

theorem good47_lie (d : LieTypeIndex) (hd : d.Valid) (ht : d ≠ .tits) (h : lieOrder d ∣ X18) :
    Good47 (lieOrder d) := by
  have hr := d.characteristic_prime
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  obtain ⟨m, hm, -⟩ := lieOrder_form d hd
  have hdv : d.characteristic ^ (d.fieldExponent * lieN d) ∣ X18 := (Dvd.intro _ hm.symm).trans h
  have hmem : 1 ≤ d.fieldExponent * lieN d →
      d.characteristic ∈ [2, 3, 5, 7, 11, 13, 17] ∧ d.fieldExponent * lieN d < 16 := by
    intro h1
    have h2 : d.characteristic ∣ X18 := (dvd_pow_self _ (by omega)).trans hdv
    have h3 : d.characteristic ∈ [2, 3, 5, 7, 11, 13, 17] := by
      have h4 : d.characteristic ≤ 18 := hr.dvd_factorial.1
        (h2.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by norm_num))))
      have h5 : ∀ r ≤ 18, r.Prime → r ∈ [2, 3, 5, 7, 11, 13, 17] := by decide +kernel
      exact h5 _ h4 hr
    refine ⟨h3, ?_⟩
    by_contra h4
    have h5 : d.characteristic ^ 16 ∣ X18 := (pow_dvd_pow _ (by omega)).trans hdv
    exact (by decide +kernel : ∀ r ∈ [2, 3, 5, 7, 11, 13, 17], ¬ r ^ 16 ∣ X18) _ h3 h5
  clear hm
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 15 := by nlinarith
    have h7 : q.exponent ≤ 15 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 6 := by
      by_contra hn
      have := Nat.mul_le_mul (show 6 ≤ n by omega) (show 7 ≤ n + 1 by omega)
      omega
    have := (good47A _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv).1
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, lieN]
      at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 15 := by nlinarith
    have h7 : q.exponent ≤ 15 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 6 := by
      by_contra hn
      have := Nat.mul_le_mul (show 6 ≤ n by omega) (show 7 ≤ n + 1 by omega)
      omega
    have := (good47A _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv).2
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 1 * 1 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h7 : q.exponent ≤ 15 := by nlinarith
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 4 ≤ n by omega) 2
      nlinarith
    have := good47B _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | D n q | twistedD n q =>
    simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedD,
      LieTypeIndex.characteristic_D, LieTypeIndex.characteristic_twistedD, lieN] at hmem hdv
    have h0 := q.exponent_pos
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul h0 h2
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : q.exponent = 1 := by
      by_contra h
      have : 2 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul (by omega) h2
      omega
    have h7 : n = 4 := by
      by_contra h
      have : 5 * 4 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [h6] at h5; omega
    subst h7
    rw [h6] at hdv
    have := good47D _ h4 hdv
    first
      | simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def, h6] using this.1
      | simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def, h6] using this.2.1
  | trialityD4 q =>
    simp only [LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.characteristic_trialityD4,
      lieN] at hmem hdv
    have h0 := q.exponent_pos
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : q.exponent = 1 := by omega
    rw [h6] at hdv
    have := (good47D _ h4 hdv).2.2
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def, h6] using this
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q =>
    exfalso
    have h0 := q.exponent_pos
    simp only [LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, lieN] at hdv hmem
    have h0 := q.exponent_pos
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have := good47G _ h4 q.exponent (by omega) h0 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | suzuki m =>
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hmem
    have := (hmem (by omega)).2
    have := good47Sz m (by omega)
    simpa only [lieOrder, inndiagOrder, diagNumber] using this
  | reeG2 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.characteristic_reeG2, lieN]
      at hmem hdv
    have h2 : 3 ^ 9 ∣ X18 := (pow_dvd_pow 3 (by omega)).trans hdv
    exact absurd h2 (by decide +kernel)
  | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeF4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | tits => exact absurd rfl ht

/-- `n!/2` divides `m!/2` for `2 ≤ n ≤ m`. -/
theorem half_factorial_dvd {n m : ℕ} (hn : 2 ≤ n) (h : n ≤ m) :
    n.factorial / 2 ∣ m.factorial / 2 :=
  Nat.div_dvd_div (Nat.dvd_factorial two_pos hn) (Nat.factorial_dvd_factorial h)

/-- **4.7.** -/
theorem alt_4_7 : Alt_4_7 := fun _ hn hn18 d hd ht hdv ↦
  good47_lie d hd ht (hdv.trans (half_factorial_dvd (by omega) hn18))

end Kourovka.Blueprint
