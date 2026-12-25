import KourovkaLean.External.Tables
import KourovkaLean.Proved.Survivors1

/-!
# The survivors of the region computation

`Computation_survivors` without hypotheses. The arithmetic is in `Survivors1.lean`; here it is
applied to the 17 constructors of `LieTypeIndex`, to the alternating and to the sporadic groups.
-/

namespace Kourovka.Proved.Survivors

open Finset TauCeti Allowed

/-! ## Groups of Lie type -/

/-- Among the groups of Lie type in characteristic `≠ 3` whose order divides `|PSp₁₂(3)|` and is
divisible by `11 · 61` or by `73`, there are only `L₂(121)` and `L₃(8)`. -/
theorem lie_cases (d : LieTypeIndex) (hv : d.Valid) (h3 : d.characteristic ≠ 3)
    (ho : lieOrder d ∣ bigN) (hs : Hit (lieOrder d)) :
    (∃ q : PrimePower, d = .A 1 q ∧ q.p = 11 ∧ q.exponent = 2) ∨
      ∃ q : PrimePower, d = .A 2 q ∧ q.p = 2 ∧ q.exponent = 3 := by
  have hr := ((LieTypeIndex.valid_iff d).1 hv).1
  rw [LieTypeIndex.inStandardRange_iff] at hr
  cases d with
  | A n q =>
    rw [LieTypeIndex.characteristic_A] at h3
    change ordA n q.card ∣ bigN at ho
    change Hit (ordA n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    rcases famA q.prime_p h3 q.exponent_pos hr.1 ho hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact .inl ⟨q, rfl, h1, h2⟩
    · exact .inr ⟨q, rfl, h1, h2⟩
  | twistedA n q =>
    rw [LieTypeIndex.characteristic_twistedA] at h3
    change ordTA n q.card ∣ bigN at ho
    change Hit (ordTA n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famTA q.prime_p h3 q.exponent_pos hr.1 ho)
  | B n q =>
    rw [LieTypeIndex.characteristic_B] at h3
    change ordB n q.card ∣ bigN at ho
    change Hit (ordB n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famB q.prime_p h3 q.exponent_pos hr.1 ho)
  | C n q =>
    rw [LieTypeIndex.characteristic_C] at h3
    change ordB n q.card ∣ bigN at ho
    change Hit (ordB n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famB q.prime_p h3 q.exponent_pos (le_trans (by norm_num) hr.1) ho)
  | D n q =>
    rw [LieTypeIndex.characteristic_D] at h3
    change ordD n q.card ∣ bigN at ho
    change Hit (ordD n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famD q.prime_p h3 q.exponent_pos hr ho)
  | twistedD n q =>
    rw [LieTypeIndex.characteristic_twistedD] at h3
    change ordTD n q.card ∣ bigN at ho
    change Hit (ordTD n q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famTD q.prime_p h3 q.exponent_pos hr ho)
  | E6 q =>
    rw [LieTypeIndex.characteristic_E6] at h3
    refine (famBig (N := 36) (c := Nat.gcd 3 (q.card - 1)) q.prime_p h3 q.exponent_pos
      (by norm_num) ?_ (by rw [← PrimePower.card_def]; exact ho)).elim
    simp only [mul_assoc]
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans (dvd_mul_right _ _))
  | E7 q =>
    rw [LieTypeIndex.characteristic_E7] at h3
    refine (famBig (N := 63) (c := Nat.gcd 2 (q.card - 1)) q.prime_p h3 q.exponent_pos
      (by norm_num) ?_ (by rw [← PrimePower.card_def]; exact ho)).elim
    simp only [mul_assoc]
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans (dvd_mul_right _ _))
  | E8 q =>
    rw [LieTypeIndex.characteristic_E8] at h3
    exact (famBig (N := 120) (c := 1) q.prime_p h3 q.exponent_pos
      (by norm_num) (one_dvd _) (by rw [← PrimePower.card_def]; exact ho)).elim
  | F4 q =>
    rw [LieTypeIndex.characteristic_F4] at h3
    exact (famBig (N := 24) (c := 1) q.prime_p h3 q.exponent_pos
      (by norm_num) (one_dvd _) (by rw [← PrimePower.card_def]; exact ho)).elim
  | G2 q =>
    rw [LieTypeIndex.characteristic_G2] at h3
    change ordG2 q.card ∣ bigN at ho
    change Hit (ordG2 q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famG2 q.prime_p h3 q.exponent_pos ho)
  | twistedE6 q =>
    rw [LieTypeIndex.characteristic_twistedE6] at h3
    refine (famBig (N := 36) (c := Nat.gcd 3 (q.card + 1)) q.prime_p h3 q.exponent_pos
      (by norm_num) ?_ (by rw [← PrimePower.card_def]; exact ho)).elim
    simp only [mul_assoc]
    exact (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq _).trans (dvd_mul_right _ _))
  | trialityD4 q =>
    rw [LieTypeIndex.characteristic_trialityD4] at h3
    change ordD4 q.card ∣ bigN at ho
    change Hit (ordD4 q.card) at hs
    rw [PrimePower.card_def] at ho hs
    exact absurd hs (famD4 q.prime_p h3 q.exponent_pos ho)
  | suzuki m =>
    change ordSz (2 ^ (2 * m + 1)) ∣ bigN at ho
    change Hit (ordSz (2 ^ (2 * m + 1))) at hs
    exact absurd hs (famSz (by omega) ho)
  | reeG2 m => exact absurd (LieTypeIndex.characteristic_reeG2 m) h3
  | reeF4 m =>
    obtain ⟨re, -, -, h1, h2, h4, h5⟩ := bounds (N := 12) (f := 2 * m + 1) Nat.prime_two
      (by norm_num) (by omega) (by norm_num) (dvd_mul_div (one_dvd _)) ho
    have hm : 1 ≤ m := hr
    omega
  | tits =>
    change Hit (17971200 / 1) at hs
    exact absurd hs (by decide +kernel)

/-! ## The 3-adic valuations -/

theorem val_le {a k : ℕ} (ha : a ≠ 0) (h : ¬ 3 ^ (k + 1) ∣ a) : padicValNat 3 a ≤ k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.padicValNat_def]
  by_contra hlt
  exact h ((multiplicity_dvd_iff_le ha).2 (by omega))

theorem le_val {a k : ℕ} (ha : a ≠ 0) (h : 3 ^ k ∣ a) : k ≤ padicValNat 3 a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le ha).1 h

/-- The conclusion for one group: `1 ≤ v₃(|T|)` and `v₃(|T|) + v₃(|Out T|) ≤ 3`. -/
def Small (o out : ℕ) : Prop := 1 ≤ padicValNat 3 o ∧ padicValNat 3 o + padicValNat 3 out ≤ 3

theorem lie_small (d : LieTypeIndex) (hv : d.Valid) (h3 : d.characteristic ≠ 3)
    (ho : lieOrder d ∣ bigN) (hs : Hit (lieOrder d)) : Small (lieOrder d) (lieOut d) := by
  rcases lie_cases d hv h3 ho hs with ⟨q, rfl, h1, h2⟩ | ⟨q, rfl, h1, h2⟩
  · have e1 : lieOrder (.A 1 q) = 885720 := by
      change ordA 1 q.card = _
      rw [PrimePower.card_def, h1, h2]
      decide +kernel
    have e2 : lieOut (.A 1 q) = 4 := by
      change Nat.gcd (1 + 1) (q.card - 1) * q.exponent * 1 = _
      rw [PrimePower.card_def, h1, h2]
      decide +kernel
    rw [e1, e2]
    have a1 := le_val (a := 885720) (k := 1) (by norm_num) (by norm_num)
    have a2 := val_le (a := 885720) (k := 1) (by norm_num) (by norm_num)
    have a3 := val_le (a := 4) (k := 0) (by norm_num) (by norm_num)
    exact ⟨a1, by omega⟩
  · have e1 : lieOrder (.A 2 q) = 16482816 := by
      change ordA 2 q.card = _
      rw [PrimePower.card_def, h1, h2]
      decide +kernel
    have e2 : lieOut (.A 2 q) = 6 := by
      change Nat.gcd (2 + 1) (q.card - 1) * q.exponent * 2 = _
      rw [PrimePower.card_def, h1, h2]
      decide +kernel
    rw [e1, e2]
    have a1 := le_val (a := 16482816) (k := 2) (by norm_num) (by norm_num)
    have a2 := val_le (a := 16482816) (k := 2) (by norm_num) (by norm_num)
    have a3 := val_le (a := 6) (k := 1) (by norm_num) (by norm_num)
    exact ⟨by omega, by omega⟩

/-! ## Sporadic groups -/

theorem sporadic_not_hit (s : SporadicName) (ho : sporadicOrder s ∣ bigN) :
    ¬ Hit (sporadicOrder s) := by
  revert ho
  cases s <;> decide +kernel

/-! ## All groups on the list -/

theorem all_small (i : CFSGIndex) (hc : ∀ p hp, i ≠ .cyclic p hp)
    (h3 : ∀ d : ValidLieTypeIndex, i = .lie d → d.val.characteristic ≠ 3)
    (ho : groupOrder i ∣ bigN) (hs : Hit (groupOrder i)) :
    Small (groupOrder i) (groupOut i) := by
  cases i with
  | cyclic p hp => exact absurd rfl (hc p hp)
  | alternating n hn => exact absurd hs (famAlt hn ho)
  | lie d => exact lie_small d.val d.property (h3 d rfl) ho hs
  | sporadic s => exact absurd hs (sporadic_not_hit s ho)

theorem survive_dvd :
    surviveOrder .BC 5 ∣ bigN ∧ surviveOrder .BC 6 ∣ bigN ∧ surviveOrder .Dplus 6 ∣ bigN := by
  decide +kernel

end Survivors

open Allowed Item4 Survivors in
/-- **Vol. I, §3.2 (g), the outcome of `surv2.py`.** -/
theorem computation_survivors : Computation_survivors := by
  intro F n u s hF i hc h3 hdvd hu
  by_cases hs : s ∣ groupOrder i
  swap
  · exact .inl hs
  right
  have hkey : Small (groupOrder i) (groupOut i) := by
    refine all_small i hc h3 ?_ ?_
    · rcases hF with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · exact hdvd.trans survive_dvd.1
      · exact hdvd.trans survive_dvd.2.1
      · exact hdvd.trans survive_dvd.2.2
    · rcases hF with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact .inl (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hu hs)
      · exact .inr hs
      · exact .inl (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hu hs)
  obtain ⟨h1, h2⟩ := hkey
  intro j k hj hk1 hk2 h
  rcases hF with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · rw [show L .BC 5 = 5 from rfl] at h
    omega
  · rw [show L .BC 6 = 6 from rfl] at h
    omega
  · rw [show L .Dplus 6 = 5 from rfl] at h
    omega

end Kourovka.Proved
