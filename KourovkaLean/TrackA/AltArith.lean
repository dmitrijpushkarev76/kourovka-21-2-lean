import KourovkaLean.TrackA.AltLieNumbers
import KourovkaLean.Blueprint.R2

/-!
# Simple groups of two orders (Lemma I.10), and of orders dividing `10!/2` (n = 10)
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

set_option maxRecDepth 100000

/-- A common multiple of `|S|`, `S` the Tits group, and of `10!/2`. -/
def bigX : ℕ := 2 ^ 11 * 3 ^ 4 * 5 ^ 2 * 7 * 13

/-- What has to be shown for the orders of the groups of Lie type. -/
def GoodOrder (o : ℕ) : Prop :=
  o ≠ 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 13 ∧ o ≠ 2 ^ 11 * 3 ^ 2 * 5 ^ 2 * 13 ∧
    ¬ (o ∣ 2 ^ 7 * 3 ^ 4 * 5 ^ 2 * 7 ∧ 25 * 7 ∣ o)

instance (o : ℕ) : Decidable (GoodOrder o) := by unfold GoodOrder; infer_instance

theorem goodA : ∀ r ∈ [2, 3, 5, 7, 13], ∀ n < 5, ∀ a < 12, 1 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ bigX →
    GoodOrder ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((r ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (r ^ a - 1)) ∧
    GoodOrder ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (r ^ a) i) /
        Nat.gcd (n + 1) (r ^ a + 1)) := by decide +kernel

theorem goodB : ∀ r ∈ [2, 3, 5, 7, 13], ∀ n < 4, ∀ a < 12, 2 ≤ n → 1 ≤ a →
    r ^ (a * n ^ 2) ∣ bigX →
    GoodOrder ((r ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((r ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (r ^ a - 1)) := by decide +kernel

theorem goodG : ∀ r ∈ [2, 3, 5, 7, 13], r ^ 6 ∣ bigX →
    GoodOrder ((r ^ 1) ^ 6 * (((r ^ 1) ^ 2 - 1) * ((r ^ 1) ^ 6 - 1)) / 1) := by decide +kernel

theorem goodSz : ∀ m < 6,
    GoodOrder ((2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1)) / 1) := by
  decide +kernel

theorem goodOrder_lie (d : LieTypeIndex) (hd : d.Valid) (h : lieOrder d ∣ bigX) :
    GoodOrder (lieOrder d) := by
  have hr := d.characteristic_prime
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  obtain ⟨m, hm, -⟩ := lieOrder_form d hd
  have hdv : d.characteristic ^ (d.fieldExponent * lieN d) ∣ bigX := (Dvd.intro _ hm.symm).trans h
  have hmem : 1 ≤ d.fieldExponent * lieN d →
      d.characteristic ∈ [2, 3, 5, 7, 13] ∧ d.fieldExponent * lieN d < 12 := by
    intro h1
    have h2 : d.characteristic ∣ bigX := (dvd_pow_self _ (by omega)).trans hdv
    have h3 : d.characteristic ∈ [2, 3, 5, 7, 13] := by
      have h4 : d.characteristic ∈ bigX.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hr, h2, by decide +kernel⟩
      have h5 : bigX.primeFactors = {2, 3, 5, 7, 13} := by
        rw [bigX, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
          Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
          Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five,
          (by norm_num : Nat.Prime 7).primeFactors, (by norm_num : Nat.Prime 13).primeFactors]
        decide
      rw [h5] at h4
      simpa using h4
    refine ⟨h3, ?_⟩
    by_contra h4
    have h5 : d.characteristic ^ 12 ∣ bigX := (pow_dvd_pow _ (by omega)).trans hdv
    exact (by decide +kernel : ∀ r ∈ [2, 3, 5, 7, 13], ¬ r ^ 12 ∣ bigX) _ h3 h5
  clear hm
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 11 := by nlinarith
    have h7 : q.exponent ≤ 11 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 5 := by
      by_contra hn
      have := Nat.mul_le_mul (show 5 ≤ n by omega) (show 6 ≤ n + 1 by omega)
      omega
    have := (goodA _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv).1
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, lieN]
      at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 11 := by nlinarith
    have h7 : q.exponent ≤ 11 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 5 := by
      by_contra hn
      have := Nat.mul_le_mul (show 5 ≤ n by omega) (show 6 ≤ n + 1 by omega)
      omega
    have := (goodA _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv).2
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 1 * 1 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h7 : q.exponent ≤ 11 := by nlinarith
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 4 ≤ n by omega) 2
      nlinarith
    have := goodB _ h4 n h8 q.exponent (by omega) (by omega) h0 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using this
  | D n q | twistedD n q =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedD, lieN] at hmem
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul q.exponent_pos h2
    have := (hmem (by omega)).2
    omega
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q | trialityD4 q =>
    exfalso
    have h0 := q.exponent_pos
    simp only [LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.fieldExponent_trialityD4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, lieN] at hdv hmem
    have h0 := q.exponent_pos
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : q.exponent = 1 := by omega
    rw [h6] at hdv
    have := goodG _ h4 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def, h6] using this
  | suzuki m =>
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hmem
    have := (hmem (by omega)).2
    have := goodSz m (by omega)
    simpa only [lieOrder, inndiagOrder, diagNumber] using this
  | reeG2 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.characteristic_reeG2, lieN]
      at hmem hdv
    have h2 : 3 ^ 9 ∣ bigX := (pow_dvd_pow 3 (by omega)).trans hdv
    exact absurd h2 (by decide +kernel)
  | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeF4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | tits => exact (by decide +kernel : GoodOrder (lieOrder .tits))

theorem lemma_I10 : Lemma_I10 := by
  intro hC hO T _ _
  have key : ∀ M : ℕ, (M = 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 13 ∨ M = 2 ^ 11 * 3 ^ 2 * 5 ^ 2 * 13) →
      Nat.card T ≠ M := by
    intro M hM hT
    have hX : M ∣ bigX ∧ ¬ M.Prime ∧ 13 ∣ M ∧ ¬ 7 ∣ M ∧ M ≠ 0 ∧
        ∀ s : SporadicName, sporadicOrder s ≠ M := by
      rcases hM with rfl | rfl
      · refine ⟨by decide +kernel, fun h ↦ ?_, by decide +kernel, by decide +kernel,
          by decide +kernel, fun s ↦ by cases s <;> decide +kernel⟩
        exact absurd ((Nat.dvd_prime h).1 (by decide +kernel : 2 ∣ _)) (by decide +kernel)
      · refine ⟨by decide +kernel, fun h ↦ ?_, by decide +kernel, by decide +kernel,
          by decide +kernel, fun s ↦ by cases s <;> decide +kernel⟩
        exact absurd ((Nat.dvd_prime h).1 (by decide +kernel : 2 ∣ _)) (by decide +kernel)
    haveI : Finite T := Nat.finite_of_card_ne_zero (hT ▸ hX.2.2.2.2.1)
    rcases hC T with ⟨-, h⟩ | ⟨m, hm5, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
    · exact hX.2.1 (hT ▸ h)
    · have hc : 2 * M = m.factorial := by
        rw [← hT, Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
      have h13 : 13 ≤ m := ((by norm_num : Nat.Prime 13).dvd_factorial).1
        (hc ▸ hX.2.2.1.mul_left 2)
      have h7 : 7 ∣ 2 * M := hc ▸ Nat.dvd_factorial (by norm_num) (by omega)
      exact hX.2.2.2.1 ((Nat.Coprime.dvd_mul_left (by norm_num)).1 h7)
    · have hc : lieOrder d.val = M := by rw [← hO d, ← hT, Nat.card_congr e.toEquiv]
      have := goodOrder_lie d.val d.2 (hc ▸ hX.1)
      rw [hc] at this
      exact hM.elim this.1 this.2.1
    · exact hX.2.2.2.2.2 s (hs.1.symm.trans hT)
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

theorem alt_n10_ident : Alt_n10_ident := by
  intro hC hO T _ _ _ h1 h2
  rcases hC T with ⟨-, h⟩ | ⟨m, hm5, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h).1
      ((by norm_num : 5 ∣ 25 * 7).trans h2)
    have h7 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) h).1
      ((by norm_num : 7 ∣ 25 * 7).trans h2)
    omega
  · have hc : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
    have hm11 : m < 11 := by
      by_contra h
      have h3 : 11 ∣ 2 * Nat.card T := hc ▸ Nat.dvd_factorial (by norm_num) (by omega)
      exact absurd (h3.trans (Nat.mul_dvd_mul_left 2 h1)) (by decide +kernel)
    have h3 : 25 ∣ m.factorial := hc ▸ ((by norm_num : 25 ∣ 25 * 7).trans h2).mul_left 2
    have : m = 10 := by
      revert h3 hm11 hm5
      clear * -
      revert m
      decide +kernel
    subst this
    exact .inl ⟨e⟩
  · exfalso
    have hc : lieOrder d.val = Nat.card T := by rw [← hO d, Nat.card_congr e.toEquiv]
    rw [← hc] at h1 h2
    exact (goodOrder_lie d.val d.2 (h1.trans (by decide +kernel))).2.2 ⟨h1, h2⟩
  · right
    rw [hs.1] at h1 h2
    have : s = .J2 := by
      revert h1 h2
      cases s <;> decide +kernel
    exact this ▸ hs

end Kourovka.Blueprint
