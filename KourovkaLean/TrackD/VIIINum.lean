import KourovkaLean.TrackD.LieGen
import KourovkaLean.Blueprint.PartVIII

/-!
# Part VIII: orders (`VIII_order`, `VIII_1`, `VIII_2_num`, `VIII_2`)

`VIII_1` is conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`).
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

set_option maxRecDepth 100000

theorem viii_order : VIII_order := by
  intro q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by norm_num, by norm_num⟩
  · simp only [lieOrder, inndiagOrder, diagNumber, h]; decide +kernel
  · simp only [lieOrder, inndiagOrder, diagNumber, h]; decide +kernel

/-- The two cases, with the numbers. -/
theorem viii_cases {d : LieTypeIndex} (h : InVIII d) :
    (viiiU d = 5 ∧ lieOrder d = 25920 ∧ ∃ q, d = .twistedA 3 q ∧ q.card = 2) ∨
      (viiiU d = 7 ∧ lieOrder d = 6048 ∧ ∃ q, d = .twistedA 2 q ∧ q.card = 3) := by
  rcases h with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
  · exact .inl ⟨rfl, (viii_order q).1 hq, q, rfl, hq⟩
  · exact .inr ⟨rfl, (viii_order q).2.1 hq, q, rfl, hq⟩

theorem orderOf_eq_of_check {u n : ℕ} {x : ZMod u} (hn : 0 < n) (h1 : x ^ n = 1)
    (h2 : ∀ m < n, 0 < m → x ^ m ≠ 1) : orderOf x = n :=
  (orderOf_eq_iff hn).2 ⟨h1, h2⟩

theorem viii_1 (hA : III_centralizers_A) : VIII_1 := by
  intro hO d hd
  have hdvd : ∀ y : d.Group, orderOf y = viiiU d.val → viiiU d.val ∣ Nat.card (centralizer {y}) := by
    intro y hy
    have hm : y ∈ centralizer {y} := mem_centralizer_singleton_iff.2 rfl
    rw [← hy, ← Subgroup.orderOf_mk y hm]
    exact orderOf_dvd_natCard _
  rw [hO d]
  rcases viii_cases hd with ⟨h1, h2, q, hdq, hq⟩ | ⟨h1, h2, q, hdq, hq⟩ <;> rw [h1] at hdvd ⊢ <;> rw [h2]
  · refine ⟨Nat.prime_five, by
      rw [rPart_of_form Nat.prime_five (M := 1) (m := 5184) (by norm_num) (by norm_num), pow_one], ?_⟩
    intro y hy
    refine Nat.dvd_antisymm ?_ (hdvd y hy)
    have hb : ordBase d.val = -2 := by rw [hdq]; simp only [ordBase, hq]; norm_num
    have hg : diagNumber d.val = 1 := by rw [hdq]; simp only [diagNumber, hq]; norm_num
    have h := (hA d 3 q (.inr hdq) 5 y Nat.prime_five hy).1 (by
      rw [hb]; exact orderOf_eq_of_check (by norm_num) (by decide) (by decide))
    rw [hb, hg] at h
    norm_num at h
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 3) h
  · refine ⟨by norm_num, by
      rw [rPart_of_form (by norm_num : Nat.Prime 7) (M := 1) (m := 864) (by norm_num) (by norm_num),
        pow_one], ?_⟩
    intro y hy
    refine Nat.dvd_antisymm ?_ (hdvd y hy)
    have hb : ordBase d.val = -3 := by rw [hdq]; simp only [ordBase, hq]; norm_num
    have hg : diagNumber d.val = 1 := by rw [hdq]; simp only [diagNumber, hq]; norm_num
    have h := (hA d 2 q (.inr hdq) 7 y (by norm_num) hy).1 (by
      rw [hb]; exact orderOf_eq_of_check (by norm_num) (by decide) (by decide))
    rw [hb, hg] at h
    norm_num at h
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 4) h

/-! ### Lemma VIII.2 -/

/-- A common multiple of the two orders. -/
def X8 : ℕ := 2 ^ 6 * 3 ^ 4 * 5 * 7

def G8A (n Q o : ℕ) : Prop :=
  (n = 1 ∧ Q < 4) ∨ (o ∣ 25920 → n = 1 ∧ (Q = 4 ∨ Q = 5 ∨ Q = 9)) ∧
    (o ∣ 6048 → n = 1 ∧ (Q = 7 ∨ Q = 8) ∨ n = 2 ∧ Q = 2)

def G8tA (n Q o : ℕ) : Prop :=
  (n = 2 ∧ Q < 3) ∨ (o ∣ 25920 → n = 3 ∧ Q = 2) ∧ (o ∣ 6048 → n = 2 ∧ Q = 3)

def G8B (n Q o : ℕ) : Prop :=
  (n = 2 ∧ Q = 2) ∨ (o ∣ 25920 → n = 2 ∧ Q = 3) ∧ ¬ o ∣ 6048

instance (n Q o : ℕ) : Decidable (G8A n Q o) := by unfold G8A; infer_instance
instance (n Q o : ℕ) : Decidable (G8tA n Q o) := by unfold G8tA; infer_instance
instance (n Q o : ℕ) : Decidable (G8B n Q o) := by unfold G8B; infer_instance

theorem v8A : ∀ r ∈ [2, 3, 5, 7], ∀ n < 4, ∀ a < 7, 1 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ X8 →
    G8A n (r ^ a) ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((r ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (r ^ a - 1)) := by
  decide +kernel

theorem v8tA : ∀ r ∈ [2, 3, 5, 7], ∀ n < 4, ∀ a < 7, 2 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ X8 →
    G8tA n (r ^ a) ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (r ^ a) i) /
        Nat.gcd (n + 1) (r ^ a + 1)) := by
  decide +kernel

theorem v8B : ∀ r ∈ [2, 3, 5, 7], ∀ n < 3, ∀ a < 7, 2 ≤ n → 1 ≤ a →
    r ^ (a * n ^ 2) ∣ X8 →
    G8B n (r ^ a) ((r ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((r ^ a) ^ (2 * i) - 1)) /
      Nat.gcd 2 (r ^ a - 1)) := by
  decide +kernel

theorem viii_2_num : VIII_2_num := by
  intro d hd
  by_cases hX : lieOrder d ∣ X8
  swap
  · exact ⟨fun h ↦ absurd (h.trans (by decide +kernel)) hX,
      fun h ↦ absurd (h.trans (by decide +kernel)) hX⟩
  have hr := d.characteristic_prime
  obtain ⟨m, hm, -⟩ := order_form d hd
  have hdv : d.characteristic ^ (d.fieldExponent * lieN d) ∣ X8 := (Dvd.intro _ hm.symm).trans hX
  clear hm
  have hmem : 1 ≤ d.fieldExponent * lieN d →
      d.characteristic ∈ [2, 3, 5, 7] ∧ d.fieldExponent * lieN d < 7 := by
    intro h1
    have h2 : d.characteristic ∣ X8 := (dvd_pow_self _ (by omega)).trans hdv
    have h3 : d.characteristic ∈ [2, 3, 5, 7] := by
      simp only [X8, hr.dvd_mul] at h2
      rcases h2 with ((h | h) | h) | h
      · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).1 h; simp [this]
    refine ⟨h3, ?_⟩
    by_contra h4
    have h5 : d.characteristic ^ 7 ∣ X8 := (pow_dvd_pow _ (by omega)).trans hdv
    exact (by decide +kernel : ∀ r ∈ [2, 3, 5, 7], ¬ r ^ 7 ∣ X8) _ h3 h5
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 6 := by nlinarith
    have h7 : q.exponent < 7 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.mul_le_mul (show 4 ≤ n by omega) (show 5 ≤ n + 1 by omega)
      omega
    obtain ⟨k1, k2⟩ := (v8A _ h4 n h8 q.exponent h7 (by omega) h0 hdv).resolve_left
      (by rw [← q.card_def]; have := hd.2; omega)
    simp only [lieOrder, inndiagOrder, diagNumber, q.card_def]
    refine ⟨fun h ↦ .inl ?_, fun h ↦ ?_⟩
    · obtain ⟨rfl, h'⟩ := k1 h; exact ⟨q, rfl, by rw [q.card_def]; exact h'⟩
    · rcases k2 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact .inl ⟨q, rfl, by rw [q.card_def]; exact h'⟩
      · exact .inr (.inl ⟨q, rfl, by rw [q.card_def]; exact h'⟩)
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, lieN]
      at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : n * (n + 1) / 2 ≤ 6 := by nlinarith
    have h7 : q.exponent < 7 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.mul_le_mul (show 4 ≤ n by omega) (show 5 ≤ n + 1 by omega)
      omega
    obtain ⟨k1, k2⟩ := (v8tA _ h4 n h8 q.exponent h7 (by omega) h0 hdv).resolve_left
      (by rw [← q.card_def]; have := hd.2; omega)
    simp only [lieOrder, inndiagOrder, diagNumber, q.card_def]
    refine ⟨fun h ↦ .inr (.inl ?_), fun h ↦ .inr (.inr ?_)⟩
    · obtain ⟨rfl, h'⟩ := k1 h; exact ⟨q, rfl, by rw [q.card_def]; exact h'⟩
    · obtain ⟨rfl, h'⟩ := k2 h; exact ⟨q, rfl, by rw [q.card_def]; exact h'⟩
  | B n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, lieN] at hdv hmem
    have h0 := q.exponent_pos
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 1 * 1 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h7 : q.exponent < 7 := by nlinarith
    have h8 : n < 3 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 2
      nlinarith
    obtain ⟨k1, k2⟩ := (v8B _ h4 n h8 q.exponent h7 (by omega) h0 hdv).resolve_left
      (by rw [← q.card_def]; exact hd.2)
    simp only [lieOrder, inndiagOrder, diagNumber, q.card_def]
    refine ⟨fun h ↦ .inr (.inr ?_), fun h ↦ absurd h k2⟩
    obtain ⟨rfl, h'⟩ := k1 h; exact ⟨q, rfl, by rw [q.card_def]; exact h'⟩
  | C n q =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_C, lieN] at hmem
    have h2 : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 1 * 9 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul q.exponent_pos (by omega)
    have := (hmem (by omega)).2
    omega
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
    exfalso
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, lieN] at hdv hmem
    have h0 := q.exponent_pos
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : q.exponent = 1 := by omega
    rw [h6] at hdv
    have h7 : q.p = 2 := (by decide +kernel : ∀ r ∈ [2, 3, 5, 7], r ^ (1 * 6) ∣ X8 → r = 2) _ h4 hdv
    have h8 : q.card = 2 := by rw [q.card_def, h6, h7]; norm_num
    omega
  | suzuki m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hmem
    have := (hmem (by omega)).2
    obtain rfl : m = 1 := by omega
    exact absurd hX (by decide +kernel)
  | reeG2 m | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | tits => exact absurd hX (by decide +kernel)

theorem viii_2 : VIII_2 := by
  intro hC hO T _ hT
  haveI := hT.1
  haveI := hT.2.1
  rcases hC T with ⟨hcy, -⟩ | ⟨m, hm5, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · have hc : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
    constructor
    · intro h
      have hm7 : m < 7 := by
        by_contra h7
        have h3 : 7 ∣ 2 * Nat.card T := hc ▸ Nat.dvd_factorial (by norm_num) (by omega)
        exact absurd (h3.trans (Nat.mul_dvd_mul_left 2 h)) (by norm_num)
      have : m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl
      · exact .inl ⟨e⟩
      · exact .inr (.inl ⟨e⟩)
    · intro h
      have h3 : 5 ∣ 2 * Nat.card T := hc ▸ Nat.dvd_factorial (by norm_num) (by omega)
      exact absurd (h3.trans (Nat.mul_dvd_mul_left 2 h)) (by norm_num)
  · have hc : Nat.card T = lieOrder d.val := by rw [← hO d, Nat.card_congr e.toEquiv]
    have hdup := d.2.2
    rw [LieTypeIndex.isDuplicateRepresentative_iff] at hdup
    obtain ⟨k1, k2⟩ := viii_2_num d.val d.2.1
    rw [hc]
    constructor
    · intro h
      rcases k1 h with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
      · rw [h1] at hdup; exact absurd (Or.inl ⟨rfl, h2⟩) hdup
      · exact .inr (.inr ⟨d, q, h1, h2, ⟨e⟩⟩)
      · rw [h1] at hdup; exact absurd ⟨rfl, h2⟩ hdup
    · intro h
      rcases k2 h with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
      · exact ⟨d, q, .inl ⟨h1, h2⟩, ⟨e⟩⟩
      · rw [h1] at hdup; exact absurd (Or.inr (Or.inl ⟨rfl, h2⟩)) hdup
      · exact ⟨d, q, .inr ⟨h1, h2⟩, ⟨e⟩⟩
  · rw [hs.1]
    constructor <;> intro h <;> exact absurd h (by cases s <;> decide +kernel)

end Kourovka.Blueprint.TD
