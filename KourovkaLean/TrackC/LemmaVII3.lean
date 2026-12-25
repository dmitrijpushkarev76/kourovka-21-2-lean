import KourovkaLean.TrackC.Chain
import KourovkaLean.TrackC.TypeA
import KourovkaLean.TrackC.TypeC
import KourovkaLean.TrackC.TwistedOrthogonal
import KourovkaLean.TrackC.TwistedESix
import KourovkaLean.TrackC.LandazuriSeitz

/-!
# Vol. II, Part VII: Lemma VII.3, from its parts
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

/-- The group of the list is perfect: `T = X^F / Z` with `X^F` perfect (`Ext_Quasisimple`). -/
theorem commutator_group_eq_top (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (hd : d.val ≠ .tits) :
    commutator d.Group = ⊤ := by
  have h1 := (hq d hd).1
  have h2 : commutator (commutator d.FixedPoints) = ⊤ := by
    apply map_injective (commutator d.FixedPoints).subtype_injective
    rw [map_subtype_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, h1,
      ← _root_.commutator_def, h1]
  have h3 := map_commutator_eq (QuotientGroup.mk' (center (commutator d.FixedPoints)))
  rw [h2, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)]
    at h3
  exact (_root_.commutator_def _).trans h3.symm

theorem lemma_VII3_of (h2A : VII3_twistedA) : Lemma_VII3 := by
  have hO := lemma_VII3_O; have hA := vii3_A; have hC := vii3_C; have hB2 := vii3_B2
  have hB := vii3_B; have hD := vii3_D; have hG := vii3_G2; have hE := vii3_exceptional
  have hLS := vii3_LandazuriSeitz
  have hfin : ∀ d : ValidLieTypeIndex, Finite d.Group := fun d ↦ d.finite
  have hperf : Ext_Quasisimple → ∀ d : ValidLieTypeIndex, d.val ≠ .tits →
      commutator d.Group = ⊤ := commutator_group_eq_top
  intro hq hm hc hl d hd x1 x2 x3 e he
  have hr := d.2.1
  have hdup := d.2.2
  have fin : DegreeInput d → ¬ IsExceptionalMultiplier d.val → d.val.fieldOrder ^ gapH d.val ≤ 2 * e + 1 := by
    intro hi hx
    have := hfin d
    have h := hO d.Group _ _ e d.val.characteristic_prime hd
      (hperf hq d (by intro h; rw [h] at hd; exact hd (by simp)))
      (fun X _ _ π a b c ↦ hm d hx X π a b c) hi he
    have hodd : Odd (d.val.fieldOrder ^ gapH d.val) := by
      apply Odd.pow
      rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
      exact (d.val.characteristic_prime.odd_of_ne_two hd).pow
    obtain ⟨a, ha⟩ := hodd
    omega
  obtain ⟨d, hv⟩ := d
  simp only at *
  cases d with
  | A l q => exact fin (hA _ l q rfl (by simpa using hd)) (by
      rintro ⟨_, h⟩; apply hd
      have h1 : q.p ∣ 2 ^ 2 := by rw [PrimePower.card_def] at h; norm_num; rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
      simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow h1))
  | twistedA l q => exact fin (h2A hq _ l q rfl (by simpa using hd)) (by
      rintro (⟨rfl, h | h⟩ | ⟨rfl, h⟩)
      · apply hd; rw [PrimePower.card_def] at h
        have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
        simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this
      · exact x1 q rfl h
      · apply hd; rw [PrimePower.card_def] at h
        have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
        simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this)
  | B l q =>
    by_cases h2 : l = 2
    · subst h2; exact fin (hB2 _ q rfl (by simpa using hd)) (by simp [IsExceptionalMultiplier])
    · have : 3 ≤ l := by
        have := ((LieTypeIndex.inStandardRange_iff _).1 hr).1; omega
      exact fin (hB hq _ l q rfl this (by simpa using hd)) (by
        rintro ⟨rfl, h | h⟩
        · apply hd; rw [PrimePower.card_def] at h
          have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
          simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this
        · exact x2 q rfl h)
  | C l q => exact fin (hC _ l q rfl) (by simp [IsExceptionalMultiplier])
  | D l q => exact fin (hD hq _ l q (.inl rfl) (by simpa using hd)) (by
      rintro ⟨_, h⟩; apply hd; rw [PrimePower.card_def] at h
      have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
      simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this)
  | twistedD l q => exact fin (hD hq _ l q (.inr rfl) (by simpa using hd)) (by simp [IsExceptionalMultiplier])
  | G2 q => exact fin (hG hc _ q rfl (by simpa using hd)) (by
      rintro (h | h)
      · exact x3 q rfl h
      · apply hd
        have h1 : q.p ∣ 2 ^ 2 := by rw [PrimePower.card_def] at h; norm_num; rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
        simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow h1))
  | F4 q => exact fin (hE hq _ q (.inl rfl) (by simpa using hd)) (by
      intro h; apply hd; have h : q.card = 2 := h; rw [PrimePower.card_def] at h
      have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
      simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this)
  | E6 q => exact fin (hE hq _ q (.inr (.inl rfl)) (by simpa using hd)) (by simp [IsExceptionalMultiplier])
  | twistedE6 q => exact fin (hE hq _ q (.inr (.inr (.inl rfl))) (by simpa using hd)) (by
      intro h; apply hd; have h : q.card = 2 := h; rw [PrimePower.card_def] at h
      have : q.p ∣ 2 := by rw [← h]; exact dvd_pow_self _ q.exponent_pos.ne'
      simpa using (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 this)
  | E7 q => exact fin (hE hq _ q (.inr (.inr (.inr (.inl rfl)))) (by simpa using hd)) (by simp [IsExceptionalMultiplier])
  | E8 q => exact fin (hE hq _ q (.inr (.inr (.inr (.inr rfl)))) (by simpa using hd)) (by simp [IsExceptionalMultiplier])
  | trialityD4 q => exact hLS hl _ (.inl ⟨q, rfl, by simpa using hd⟩) e he
  | reeG2 m => exact hLS hl _ (.inr ⟨m, rfl⟩) e he
  | suzuki m => exact absurd (by simp) hd
  | reeF4 m => exact absurd (by simp) hd
  | tits => exact absurd (by simp) hd

end Kourovka.Blueprint

namespace Kourovka.Blueprint

theorem cor_VII3_of_twistedA (h2A : VII3_twistedA) : Cor_VII3 := cor_VII3_of (lemma_VII3_of h2A)

theorem prop_7_of_twistedA (h2A : VII3_twistedA) : Prop_7 := prop_7_of (lemma_VII3_of h2A)

theorem prop_8_of_twistedA (h2A : VII3_twistedA) : Prop_8 := prop_8_of (lemma_VII3_of h2A)

theorem gap_Lemma_of_twistedA (h2A : VII3_twistedA) : Gap_Lemma := gap_Lemma_of (lemma_VII3_of h2A)

end Kourovka.Blueprint
