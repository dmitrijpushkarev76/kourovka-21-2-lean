import KourovkaLean.Blueprint.TextC
import KourovkaLean.TrackD.BFive

/-!
# TEXT C, section 6, numbers: `C_62`

With `J1` the largest exponent, `hJ1(T) = fJ1(S)`; `J1(S) = n` or `2j₀`. The source's integrality of
`2N/E` is replaced by the equation `2 h N + 2 b = c h J1`, `c = n-1` or `m/2`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `2M/J1` for `S`: `n - 1`, resp. `m/2`. -/
def cS : LieTypeIndex → ℕ
  | .A n _ => n
  | .twistedA n _ => if Even n then n / 2 else (n + 1) / 2
  | _ => 0

theorem topOne_J1 (d : LieTypeIndex) (hc : d.characteristic ≠ 2) :
    topOne d = d.fieldExponent * J1 d := by
  cases d with
  | twistedA n q =>
    simp only [topOne, topIndex, J1]
    split_ifs with h1 h2 h3 h4 h5 <;>
      first | (subst h3; exact absurd h4 (by decide)) | simp_all
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc
  | _ => rfl

theorem InC.typeA {d : LieTypeIndex} (h : InC d) : ∃ n q, 4 ≤ n ∧ q.p ≠ 2 ∧ TypeA d n q := h

theorem InC.inPSL {d : LieTypeIndex} (h : InC d) : InPSL d := by
  obtain ⟨n, q, hn, h⟩ := h; exact ⟨n, q, by omega, h⟩

theorem cS_eq {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) :
    2 * lieN d = cS d * J1 d := by
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  rcases h with rfl | rfl
  · simp only [lieN, cS, J1]; exact h1
  · simp only [lieN, cS, J1]
    rw [h1]
    split_ifs with hn
    · obtain ⟨m, rfl⟩ := hn
      rw [show (m + m) / 2 = m by omega]; ring
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hn
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; ring

/-- `eq_of_b` without the bound for `c`. -/
theorem eq_of_b' (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {b c : ℕ}
    (hb : d.characteristic ^ b ∣ lieOut d)
    (h : 2 * (d.fieldExponent * lieN d) + 2 * b = c * (d.fieldExponent * J1 d)) :
    2 * lieN d = c * J1 d := by
  have hp := d.characteristic_prime
  have hp3 : 3 ≤ d.characteristic := by have := hp.two_le; omega
  have h0 := d.fieldExponent_pos
  obtain ⟨-, -, -, -, hdg⟩ := form d hd
  have hcd : Nat.Coprime (d.characteristic ^ b) (diagNumber d) :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hdg)
  have hc2 : Nat.Coprime (d.characteristic ^ b) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hc)
  have h3b := three_pow_gt b
  have cop : ∀ x y : ℕ, lieOut d ∣ diagNumber d * (2 ^ x * y) → 0 < y → 3 ^ b ≤ y := by
    intro x y hx hy
    have h1 := (hc2.pow_right x).dvd_of_dvd_mul_left (hcd.dvd_of_dvd_mul_left (hb.trans hx))
    exact (Nat.pow_le_pow_left hp3 b).trans (Nat.le_of_dvd hy h1)
  -- the general case
  have key : ∀ x, lieOut d ∣ diagNumber d * (2 ^ x * d.fieldExponent) → 2 * lieN d = c * J1 d := by
    intro x hx
    have h3 := cop x _ hx h0
    set a := d.fieldExponent
    have h4 : a * (2 * lieN d) ≤ a * (c * J1 d) := by nlinarith
    have h5 : a * (c * J1 d) < a * (2 * lieN d + 1) := by nlinarith
    have h6 := Nat.le_of_mul_le_mul_left h4 h0
    have h7 := Nat.lt_of_mul_lt_mul_left h5
    omega
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    refine key 1 ?_
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_A]
    split_ifs
    · exact ⟨2, by ring⟩
    · exact dvd_of_eq (by ring)
  | B n q =>
    refine key 1 ?_
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_B]
    split_ifs
    · exact dvd_of_eq (by ring)
    · exact ⟨2, by ring⟩
  | D n q =>
    by_cases hn : n = 4
    · subst hn
      have h3 := cop 1 (3 * q.exponent) (by
        simp only [lieOut, fieldNumber, graphNumber, if_true]; exact dvd_of_eq (by ring))
        (Nat.mul_pos (by norm_num) q.exponent_pos)
      simp only [lieN, J1, LieTypeIndex.fieldExponent_D] at h h0 ⊢
      have h4 : c ≤ 4 := by
        by_contra h5
        have : 5 * (q.exponent * (2 * 4 - 2)) ≤ c * (q.exponent * (2 * 4 - 2)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      interval_cases c <;> omega
    · refine key 1 ?_
      simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_D, if_neg hn]
      exact dvd_of_eq (by ring)
  | trialityD4 q =>
    have h3 := cop 0 (3 * q.exponent) (by
      simp only [lieOut, fieldNumber, graphNumber]; exact dvd_of_eq (by ring))
      (Nat.mul_pos (by norm_num) q.exponent_pos)
    simp only [lieN, J1, LieTypeIndex.fieldExponent_trialityD4] at h h0 ⊢
    have h4 : c ≤ 2 := by
      by_contra h5
      have : 3 * (q.exponent * 12) ≤ c * (q.exponent * 12) := Nat.mul_le_mul_right _ (by omega)
      omega
    interval_cases c <;> omega
  | twistedA n q | twistedD n q | twistedE6 q | E6 q =>
    refine key 1 ?_
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E6]
    exact dvd_of_eq (by ring)
  | C n q | E7 q | E8 q | reeG2 m =>
    refine key 0 ?_
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_C,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_reeG2]
    exact dvd_of_eq (by ring)
  | F4 q =>
    refine key 0 ?_
    simp only [LieTypeIndex.characteristic_F4] at hc
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_F4, if_neg hc]
    exact dvd_of_eq (by ring)
  | G2 q =>
    refine key 1 ?_
    simp only [lieOut, fieldNumber, graphNumber, LieTypeIndex.fieldExponent_G2]
    split_ifs
    · exact dvd_of_eq (by ring)
    · exact ⟨2, by ring⟩
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

/-- `ex_prime` with a weaker condition on `d_T`. -/
theorem ex_prime' (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {m : ℕ}
    (h3 : 3 ≤ m) (hmd : ¬ m ∣ d.fieldExponent * 2 ∨ diagNumber d ∣ 12)
    (hdiv : ∀ r : ℕ, r.Prime → orderOf (d.characteristic : ZMod r) = m → r ∣ inndiagOrder d) :
    ∃ r, r.Prime ∧ r ≠ d.characteristic ∧ r ∣ lieOrder d ∧ orderOf (d.characteristic : ZMod r) = m := by
  rcases hmd with hmd | hmd
  · exact ex_prime d hd hc h3 (.inl hmd) hdiv
  have hp := d.characteristic_prime
  obtain ⟨r, hr, ho⟩ := exists_primitive_prime (a := d.characteristic) (m := m)
    (by have := hp.two_le; omega) h3
  have h5 := five_le hr (x := (d.characteristic : ZMod r)) (by omega)
  refine ⟨r, hr, ?_, ?_, ho⟩
  · rintro rfl
    rw [ZMod.natCast_self, orderOf_zero] at ho; omega
  · have h1 := hdiv r hr ho
    rw [← order_mul_diag d hd] at h1
    refine (hr.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
    have h4 := h2.trans hmd
    rw [show 12 = 2 ^ 2 * 3 by norm_num] at h4
    rcases hr.dvd_mul.1 h4 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h; omega

/-- `hJ1(T) ≠ 2h` or `d_T ∣ 4`: the condition of `ex_prime` for the largest exponent. -/
theorem J1_cond (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    ¬ d.fieldExponent * J1 d ∣ d.fieldExponent * 2 ∨ diagNumber d ∣ 4 := by
  by_cases hA1 : ∃ q', d = .A 1 q'
  · obtain ⟨q', rfl⟩ := hA1
    exact .inr ((Nat.gcd_dvd_left _ _).trans (by norm_num))
  · left
    intro h1
    have h2 := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left d.fieldExponent_pos h1)
    rw [LieTypeIndex.inStandardRange_iff] at hd
    cases d <;> simp only [J1] at h2 <;> (try split_ifs at h2) <;> (try simp at hc) <;>
      first | omega | (exact hA1 ⟨_, by congr 1; omega⟩)

/-- The equations of (6.2). -/
theorem c62_basic {d d' : LieTypeIndex} {k : ℕ} (h : C6Hyp d d' k) :
    d'.fieldExponent * J1 d' = d.fieldExponent * J1 d ∧ 2 * lieN d' = cS d * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * lieN d ∧ ¬ d.characteristic ∣ k := by
  obtain ⟨hd, hd', hch, hk, hdiv, hcon, hU⟩ := h
  obtain ⟨n, q, hn, hq, hA⟩ := InC.typeA hd
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs hA
  have hdst := hA.standard (by omega)
  have hS0 := (order_pos d hdst).ne'
  have hT0 := (order_pos d' hd').ne'
  have hc2' : d.characteristic ≠ 2 := b2 ▸ hq
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  have a0 := d'.fieldExponent_pos
  have f0 := d.fieldExponent_pos
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  have hp := d.characteristic_prime
  -- a prime of order `f J1(S)` divides `|T|`
  obtain ⟨u, hu, hup, huT, huo⟩ : ∃ u, u.Prime ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d' ∧
      orderOf (d.characteristic : ZMod u) = d.fieldExponent * J1 d := by
    obtain ⟨⟨s, hs, hos⟩, ⟨t, ht, hot⟩, h4⟩ := psl_primes d (InC.inPSL hd)
    rw [b4] at hos
    rw [b5] at hot
    rcases hA with rfl | rfl
    · exact ⟨s, hs.1, (h4 s (.inl hs)).2.2.1, hU s (.inl hs), by rw [hos]; simp only [eIdx, J1]; ring⟩
    · by_cases he : Even n
      · refine ⟨s, hs.1, (h4 s (.inl hs)).2.2.1, hU s (.inl hs), ?_⟩
        rw [hos]; simp only [eIdx, J1, if_pos he, if_pos he.add_one]; ring
      · refine ⟨t, ht.1, (h4 t (.inr ht)).2.2.1, hU t (.inr ht), ?_⟩
        rw [hot]; simp only [eIdx, J1, if_neg he, if_pos (Nat.not_even_iff_odd.1 he)]; ring
  have h1 : d.fieldExponent * J1 d ≤ d'.fieldExponent * J1 d' := by
    obtain ⟨i, h1, h2, h3⟩ := tab_le d' hd' hc2 hu (hch ▸ hup)
      (by rw [← order_mul_diag d' hd']; exact huT.mul_right _)
    rw [hch, huo] at h3
    exact (Nat.le_of_dvd (Nat.mul_pos a0 h1) h3).trans (Nat.mul_le_mul_left _ h2)
  have hJ3 : 3 ≤ d.fieldExponent * J1 d := by
    have : 3 ≤ J1 d := by
      rcases hA with rfl | rfl <;> simp only [J1]
      · omega
      · split_ifs <;> omega
    nlinarith
  have h2 : d'.fieldExponent * J1 d' ≤ d.fieldExponent * J1 d := by
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2 (hJ3.trans h1) (J1_cond d' hd' hc2)
      fun r hr h ↦ tab_top d' hd' hc2 hr h
    rw [hch] at hrp hro
    obtain ⟨i, h3, h4, h5⟩ := tab_le d hdst hc2' hr hrp
      (by rw [← order_mul_diag d hdst]; exact (hrT.trans hTS).mul_right _)
    rw [hro] at h5
    exact (Nat.le_of_dvd (Nat.mul_pos f0 h3) h5).trans (Nat.mul_le_mul_left _ h4)
  have hE := le_antisymm h2 h1
  -- the `p`-parts
  have hk0 : k ≠ 0 := by rintro rfl; exact (lieOut_pos d').ne' (zero_dvd_iff.1 hk)
  have ht : d ≠ .tits := by rcases hA with h | h <;> rw [h] <;> simp
  have v1 : (lieOrder d').factorization d.characteristic = d'.fieldExponent * lieN d' := by
    have := rPart_char d' hd'
    rw [hch] at this; exact Nat.pow_right_injective hp.two_le this
  have v2 : (lieOrder d).factorization d.characteristic = d.fieldExponent * lieN d :=
    Nat.pow_right_injective hp.two_le (rPart_char d hdst)
  have hb : d'.fieldExponent * lieN d' + k.factorization d.characteristic =
      d.fieldExponent * lieN d := by
    refine le_antisymm ?_ ?_
    · rw [← v1, ← v2, ← add_apply, ← Nat.factorization_mul hT0 hk0]
      exact (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hT0 hk0) hS0).2 hdiv _
    · rw [← v1, ← add_apply, ← Nat.factorization_mul hT0 hk0]
      refine (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hT0 hk0)).1 ?_
      rw [pow_mul, ← LieTypeIndex.fieldOrder_eq_characteristic_pow, ← topM_eq d ht]; exact hcon
  have h2N := cS_eq hA
  have hc := eq_of_b' d' hd' hc2 (b := k.factorization d.characteristic) (c := cS d)
    (by rw [hch]; exact (Nat.ordProj_dvd k _).trans hk) (by
      rw [hE, ← mul_add, hb]
      calc 2 * (d.fieldExponent * lieN d) = d.fieldExponent * (2 * lieN d) := by ring
        _ = _ := by rw [h2N]; ring)
  have hN : d'.fieldExponent * lieN d' = d.fieldExponent * lieN d := by
    have : 2 * (d'.fieldExponent * lieN d') = 2 * (d.fieldExponent * lieN d) := by
      calc 2 * (d'.fieldExponent * lieN d') = d'.fieldExponent * (2 * lieN d') := by ring
        _ = cS d * (d'.fieldExponent * J1 d') := by rw [hc]; ring
        _ = d.fieldExponent * (2 * lieN d) := by rw [hE, h2N]; ring
        _ = _ := by ring
    omega
  refine ⟨hE, hc, hN, fun h ↦ ?_⟩
  have := (hp.dvd_iff_one_le_factorization hk0).1 h
  omega

theorem c_62 : C_62 := by
  intro d d' k h
  obtain ⟨h1, -, h2, h3⟩ := c62_basic h
  obtain ⟨hd, hd', hch, -⟩ := h
  obtain ⟨n, q, hn, hq, hA⟩ := InC.typeA hd
  have hc2' : d.characteristic ≠ 2 := (ordBase_abs hA).2.2.1 ▸ hq
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  have ht : d ≠ .tits := by rcases hA with h | h <;> rw [h] <;> simp
  have ht' : d' ≠ .tits := by rintro rfl; simp at hc2
  exact ⟨by rw [topOne_J1 _ hc2, topOne_J1 _ hc2', h1], by rw [topM_eq _ ht, topM_eq _ ht', h2], h3⟩

end Kourovka.Blueprint.TD
