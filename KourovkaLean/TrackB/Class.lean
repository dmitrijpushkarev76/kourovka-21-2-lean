import KourovkaLean.TrackB.L10

/-!
# Vol. II, Part III: 5.2, the comparison of `S` and `T` through the table
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

theorem PP_ext {q q' : PrimePower} (h1 : q.p = q'.p) (h2 : q.exponent = q'.exponent) : q = q' := by
  cases q; cases q'; simp only at h1 h2; subst h1; subst h2; rfl

theorem fact_two (d : LieTypeIndex) (hv : d.Valid) (hc : d.characteristic = 2) :
    (lieOrder d).factorization 2 = d.fieldExponent * lieN d := by
  have h := rPart_char d hv
  rw [hc] at h
  exact Nat.pow_right_injective le_rfl h

theorem out_dvd_six (d : LieTypeIndex) : lieOut d ∣ diagNumber d * (6 * d.fieldExponent) := by
  rw [lieOut, mul_assoc]
  refine Nat.mul_dvd_mul_left _ ?_
  cases d <;> simp only [fieldNumber, graphNumber, LieTypeIndex.fieldExponent] <;> (try split_ifs) <;>
    first
      | exact ⟨6, by ring1⟩
      | exact ⟨3, by ring1⟩
      | exact ⟨2, by ring1⟩
      | exact ⟨1, by ring1⟩

/-- The 2-parts. -/
theorem two_part {d d' : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic = 2)
    (hv' : d'.Valid) (hc' : d'.characteristic = 2) {k : ℕ} (hk : lieOrder d = lieOrder d' * k)
    (hkd : k ∣ lieOut d') : d'.fieldExponent * lieN d' ≤ d.fieldExponent * lieN d ∧
      d.fieldExponent * lieN d ≤ d'.fieldExponent * lieN d' + d'.fieldExponent := by
  have h0 := (lieOrder_pos' d hv).ne'
  have h0' := (lieOrder_pos' d' hv').ne'
  have hk0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have ha := fieldExponent_pos d'
  have h1 := fact_two d hv hc
  rw [hk, Nat.factorization_mul h0' hk0, add_apply, fact_two d' hv' hc'] at h1
  have hdg : (diagNumber d').factorization 2 = 0 := by
    obtain ⟨R, -, -, -, h⟩ := inndiagOrder_form d' hv'
    rw [hc'] at h
    exact Nat.factorization_eq_zero_of_not_dvd h
  have hdg0 : diagNumber d' ≠ 0 := by
    intro h
    have := diag_mul d' hv'
    rw [h, mul_zero] at this
    obtain ⟨R, r1, r2, -, -⟩ := inndiagOrder_form d' hv'
    rw [r1] at this
    rcases mul_eq_zero.1 this.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ d'.characteristic_prime.ne_zero)
    · exact r2 (h3 ▸ dvd_zero _)
  have h2 : k.factorization 2 ≤ d'.fieldExponent := by
    have h3 := (Nat.factorization_le_iff_dvd hk0 (mul_ne_zero hdg0 (by positivity))).2
      (hkd.trans (out_dvd_six d')) 2
    rw [Nat.factorization_mul hdg0 (by positivity), add_apply, hdg, zero_add,
      Nat.factorization_mul (by norm_num) ha.ne', add_apply] at h3
    have h6 : (6 : ℕ).factorization 2 = 1 := by
      rw [show 6 = 2 ^ 1 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [h6] at h3
    have h4 := Nat.ordProj_le 2 ha.ne'
    have h5 := Nat.lt_two_pow_self (n := d'.fieldExponent.factorization 2)
    omega
  omega

/-- `(h1, h2, 2M)` as integers. -/
def tI : LieTypeIndex → ℤ × ℤ × ℤ
  | .A m _ => (m + 1, m, m * (m + 1))
  | .twistedA m _ => if m = 2 then (6, 2, 6) else if m = 3 then (6, 4, 12) else
      if Even m then (2 * m + 2, 2 * m - 2, m * (m + 1)) else (2 * m, 2 * m - 4, m * (m + 1))
  | .B m _ | .C m _ => (2 * m, 2 * m - 2, 2 * m ^ 2)
  | .D m _ => (2 * m - 2, 2 * m - 4, 2 * (m * (m - 1)))
  | .twistedD m _ => (2 * m, 2 * m - 2, 2 * (m * (m - 1)))
  | .E6 _ => (12, 9, 72)
  | .twistedE6 _ => (18, 12, 72)
  | .E7 _ => (18, 14, 126)
  | .E8 _ => (30, 24, 240)
  | .F4 _ => (12, 8, 48)
  | .G2 _ => (6, 3, 12)
  | .trialityD4 _ => (12, 6, 24)
  | .suzuki _ => (4, 1, 4)
  | .reeF4 _ => (12, 6, 24)
  | .reeG2 _ => (6, 3, 6)
  | .tits => (12, 6, 22)

theorem tI_spec (d : LieTypeIndex) (hv : d.Valid) : ((topIndex d).1 : ℤ) = (tI d).1 ∧
    ((topIndex d).2 : ℤ) = (tI d).2.1 ∧ 2 * (lieN d : ℤ) = (tI d).2.2 := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have tri : ∀ m : ℕ, 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = m * (m + 1) := fun m ↦ by
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    exact_mod_cast this
  cases d
  case A m q => exact ⟨by simp [topIndex, tI], rfl, tri m⟩
  case twistedA m q =>
    simp only [topIndex, tI, lieN]
    split_ifs with a1 a2 a3
    · subst a1; exact ⟨rfl, rfl, rfl⟩
    · subst a2; exact ⟨rfl, rfl, rfl⟩
    · refine ⟨by push_cast; ring, by simp only; omega, tri m⟩
    · refine ⟨by push_cast; ring, by simp only; omega, tri m⟩
  case B m q => simp only [topIndex, tI, lieN]; refine ⟨by push_cast; ring, by omega, by push_cast; ring⟩
  case C m q => simp only [topIndex, tI, lieN]; refine ⟨by push_cast; ring, by omega, by push_cast; ring⟩
  case D m q =>
    simp only [topIndex, tI, lieN]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  case twistedD m q =>
    simp only [topIndex, tI, lieN]
    refine ⟨by push_cast; ring, by omega, ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The relations between `S` and `T` without the field exponents. -/
theorem cross {d d' : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic = 2)
    (hv' : d'.Valid) (hc' : d'.characteristic = 2) (h1 : topOne d' = topOne d)
    (h2 : topTwo d' = topTwo d) {k : ℕ} (hk : lieOrder d = lieOrder d' * k) (hkd : k ∣ lieOut d') :
    (tI d').1 * (tI d).2.1 = (tI d').2.1 * (tI d).1 ∧
      (tI d).1 * (tI d').2.2 ≤ (tI d').1 * (tI d).2.2 ∧
      (tI d').1 * (tI d).2.2 ≤ (tI d).1 * ((tI d').2.2 + 2) := by
  obtain ⟨s1, s2, s3⟩ := tI_spec d hv
  obtain ⟨t1, t2, t3⟩ := tI_spec d' hv'
  obtain ⟨e1, e2⟩ := two_part hv hc hv' hc' hk hkd
  rw [← s1, ← s2, ← s3, ← t1, ← t2, ← t3]
  have ha : (0 : ℤ) < d'.fieldExponent := by exact_mod_cast fieldExponent_pos d'
  have hH := (h1_ge d hv).1
  have hh : (0 : ℤ) < (topIndex d).1 := by exact_mod_cast (by omega : 0 < (topIndex d).1)
  unfold topOne at h1
  unfold topTwo at h2
  have h1' : (d'.fieldExponent : ℤ) * (topIndex d').1 = d.fieldExponent * (topIndex d).1 := by
    exact_mod_cast h1
  have h2' : (d'.fieldExponent : ℤ) * (topIndex d').2 = d.fieldExponent * (topIndex d).2 := by
    exact_mod_cast h2
  have e1' : (d'.fieldExponent : ℤ) * lieN d' ≤ d.fieldExponent * lieN d := by exact_mod_cast e1
  have e2' : (d.fieldExponent : ℤ) * lieN d ≤ d'.fieldExponent * lieN d' + d'.fieldExponent := by
    exact_mod_cast e2
  refine ⟨?_, ?_, ?_⟩
  · refine mul_left_cancel₀ ha.ne' ?_
    linear_combination ((topIndex d).2 : ℤ) * h1' - ((topIndex d).1 : ℤ) * h2'
  · refine le_of_mul_le_mul_left ?_ ha
    have := mul_le_mul_of_nonneg_left e1' hh.le
    linear_combination 2 * this - 2 * (lieN d : ℤ) * h1'
  · refine le_of_mul_le_mul_left ?_ ha
    have := mul_le_mul_of_nonneg_left e2' hh.le
    linear_combination 2 * this + 2 * (lieN d : ℤ) * h1'

set_option maxHeartbeats 3200000 in
/-- What remains by the table. -/
theorem classify {d d' : LieTypeIndex} (hd : InA d ∨ InB d) (hv' : d'.Valid)
    (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits) (h1 : topOne d' = topOne d)
    (h2 : topTwo d' = topTwo d) {k : ℕ} (hk : lieOrder d = lieOrder d' * k) (hkd : k ∣ lieOut d') :
    d' = d ∨ (∃ n q q', d = .A n q ∧ d' = .twistedD (n + 1) q' ∧ q.exponent = 2 * q'.exponent) ∨
      (∃ q q', d = .twistedA 3 q ∧ d' = .A 2 q' ∧ q'.exponent = 2 * q.exponent) ∨
      (∃ n q q', d = .twistedD (n + 1) q ∧ d' = .A n q' ∧ q'.exponent = 2 * q.exponent) ∨
      (∃ q q', d = .D 4 q ∧ d' = .F4 q' ∧ q.exponent = 2 * q'.exponent) ∨
      ∃ q q', d = .D 4 q ∧ d' = .twistedE6 q' ∧ q.exponent = 3 * q'.exponent := by
  obtain ⟨hv, hc, ht⟩ := S_valid hd
  obtain ⟨c, lo, hi⟩ := cross hv hc hv' hc' h1 h2 hk hkd
  have hs' := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  unfold topOne at h1
  have same : ∀ (q q' : PrimePower) (h : ℕ), 0 < h → q.p = 2 → q'.p = 2 →
      q'.exponent * h = q.exponent * h → q' = q := fun q q' h hh hq hq' he ↦
    PP_ext (hq'.trans hq.symm) (Nat.eq_of_mul_eq_mul_right hh he)
  cases d <;> simp only [InA, InB, or_false, false_or, or_self] at hd
  case A n q =>
    have hn : 3 ≤ n := by omega
    simp only [tI] at c lo hi
    cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
    case A m q' =>
      left
      obtain rfl : m = n := by have : (m : ℤ) = n := by linarith
                               omega
      rw [same q q' (m + 1) (by omega) hd.1 hc' h1]
    case twistedA m q' =>
      exfalso
      split_ifs at c with a1 a2 a3 <;> simp only at c
      · omega
      · omega
      · obtain ⟨j, hj⟩ := a3
        have : (4 : ℤ) * n = 2 * m - 2 := by linarith
        omega
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
        have : (4 : ℤ) * n = 2 * m - 4 := by linarith
        omega
    case B m q' =>
      exfalso
      have h3 : (m : ℤ) = n + 1 := by linarith
      rw [h3] at lo
      nlinarith [sq_nonneg ((n : ℤ) + 1)]
    case C m q' => exact absurd hc' hs'.2
    case D m q' =>
      exfalso
      have h3 : (m : ℤ) = n + 2 := by linarith
      rw [h3] at lo
      nlinarith [sq_nonneg ((n : ℤ) + 1)]
    case twistedD m q' =>
      right; left
      have h3 : (m : ℤ) = n + 1 := by linarith
      obtain rfl : m = n + 1 := by omega
      refine ⟨n, q, q', rfl, rfl, ?_⟩
      exact Nat.eq_of_mul_eq_mul_right (show 0 < n + 1 by omega) (by rw [← h1]; ring)
    case tits => exact absurd rfl ht'
    case reeG2 => exact absurd hc' (by norm_num)
    all_goals
      exfalso
      first
        | omega
        | (rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl <;> omega)
  case twistedA n q =>
    simp only [tI] at c lo hi
    by_cases h3 : n = 3
    · subst h3
      simp only [show ¬ (3 = 2) by norm_num, if_true, if_false] at c lo hi
      change _ = q.exponent * 6 at h1
      cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
      case A m q' =>
        right; right; left
        obtain rfl : m = 2 := by omega
        refine ⟨q, q', rfl, rfl, ?_⟩
        norm_num at h1; omega
      case twistedA m q' =>
        split_ifs at c h1 with a1 a2 a3 <;> simp only at c
        · omega
        · left; subst a2
          norm_num at h1
          rw [PP_ext (hc'.trans hd.1.symm) h1]
        · exfalso; obtain ⟨j, hj⟩ := a3; omega
        · exfalso; obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3; omega
      case B m q' =>
        exfalso
        obtain rfl : m = 3 := by omega
        norm_num at lo
      case C m q' => exact absurd hc' hs'.2
      case D m q' =>
        exfalso
        obtain rfl : m = 4 := by omega
        norm_num at lo
      case tits => exact absurd rfl ht'
      case reeG2 => exact absurd hc' (by norm_num)
      all_goals exfalso; first | omega | norm_num at lo
    · have hn4 : 4 ≤ n := by omega
      simp only [show ¬ (n = 2) by omega, h3, if_false] at c lo hi
      by_cases hev : Even n
      · simp only [hev, if_true] at c lo hi
        obtain ⟨i, hi'⟩ := id hev
        cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
        case A m q' =>
          exfalso
          have : (4 : ℤ) * m = 2 * n - 2 := by linarith
          omega
        case twistedA m q' =>
          split_ifs at c h1 lo hi with a1 a2 a3 b1 b2 b3 <;> simp only at c lo hi
          all_goals first
            | omega
            | (exfalso; omega)
            | skip
          · left
            have : (m : ℤ) = n := by linarith
            obtain rfl : m = n := by omega
            simp only at h1
            rw [same q q' (2 * m + 2) (by omega) hd.1 hc' h1]
          · exfalso
            have : (m : ℤ) = n + 1 := by linarith
            rw [this] at lo
            nlinarith
        case B m q' =>
          exfalso
          have : (2 : ℤ) * m = n + 1 := by linarith
          omega
        case C m q' => exact absurd hc' hs'.2
        case D m q' =>
          exfalso
          have : (2 : ℤ) * m = n + 3 := by linarith
          omega
        case twistedD m q' =>
          exfalso
          have : (2 : ℤ) * m = n + 1 := by linarith
          omega
        case tits => exact absurd rfl ht'
        case reeG2 => exact absurd hc' (by norm_num)
        all_goals
          exfalso
          first
            | omega
            | (obtain rfl : n = 8 := by omega
               norm_num at lo)
      · have hodd := Nat.not_even_iff_odd.1 hev
        simp only [hev, if_false] at c lo hi
        obtain ⟨i, hi'⟩ := id hodd
        cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
        case A m q' =>
          exfalso
          have : (4 : ℤ) * m = 2 * n - 4 := by linarith
          omega
        case twistedA m q' =>
          split_ifs at c h1 lo hi with a1 a2 a3 b1 b2 b3 <;> simp only at c lo hi
          all_goals first
            | omega
            | (exfalso; omega)
            | skip
          · exfalso
            have h4 : (n : ℤ) = m + 1 := by linarith
            rw [h4] at hi
            nlinarith
          · left
            have : (m : ℤ) = n := by linarith
            obtain rfl : m = n := by omega
            simp only at h1
            rw [same q q' (2 * m) (by omega) hd.1 hc' h1]
        case B m q' =>
          exfalso
          have : (2 : ℤ) * m = n := by linarith
          omega
        case C m q' => exact absurd hc' hs'.2
        case D m q' =>
          exfalso
          have : (2 : ℤ) * m = n + 2 := by linarith
          omega
        case twistedD m q' =>
          exfalso
          have : (2 : ℤ) * m = n := by linarith
          omega
        case tits => exact absurd rfl ht'
        case reeG2 => exact absurd hc' (by norm_num)
        all_goals
          exfalso
          first
            | omega
            | (obtain rfl : n = 9 := by omega
               norm_num at lo)
  case B n q =>
    have hn : 3 ≤ n := hd.2.1
    simp only [tI] at c lo hi
    cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
    case A m q' =>
      exfalso
      have h3 : (n : ℤ) = m + 1 := by linarith
      rw [h3] at hi
      nlinarith
    case twistedA m q' =>
      exfalso
      split_ifs at c lo hi with a1 a2 a3 <;> simp only at c lo hi
      · omega
      · obtain rfl : n = 3 := by omega
        norm_num at hi
      · obtain ⟨j, hj⟩ := a3
        have : (4 : ℤ) * m = 8 * n - 4 := by linarith
        omega
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
        have : (4 : ℤ) * m = 8 * n := by linarith
        omega
    case B m q' =>
      left
      have : (m : ℤ) = n := by linarith
      obtain rfl : m = n := by omega
      rw [same q q' (2 * m) (by omega) hd.1 hc' h1]
    case C m q' => exact absurd hc' hs'.2
    case D m q' =>
      exfalso
      have h3 : (m : ℤ) = n + 1 := by linarith
      rw [h3] at lo
      nlinarith
    case twistedD m q' =>
      exfalso
      have h3 : (m : ℤ) = n := by linarith
      rw [h3] at hi
      nlinarith
    case tits => exact absurd rfl ht'
    case reeG2 => exact absurd hc' (by norm_num)
    all_goals
      exfalso
      first
        | omega
        | (rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> omega)
  case D n q =>
    have hn : 4 ≤ n := by omega
    have hp : q.p = 2 := hd.elim (·.1) (·.1)
    simp only [tI] at c lo hi
    cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
    case A m q' =>
      exfalso
      have h3 : (n : ℤ) = m + 2 := by linarith
      rw [h3] at hi
      nlinarith
    case twistedA m q' =>
      exfalso
      split_ifs at c lo hi with a1 a2 a3 <;> simp only at c lo hi
      · omega
      · obtain rfl : n = 4 := by omega
        norm_num at hi
      · obtain ⟨j, hj⟩ := a3
        have : (4 : ℤ) * m = 8 * n - 12 := by linarith
        omega
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
        have : (4 : ℤ) * m = 8 * n - 8 := by linarith
        omega
    case B m q' =>
      exfalso
      have h3 : (n : ℤ) = m + 1 := by linarith
      rw [h3] at hi
      nlinarith
    case C m q' => exact absurd hc' hs'.2
    case D m q' =>
      left
      have : (m : ℤ) = n := by linarith
      obtain rfl : m = n := by omega
      rw [same q q' (2 * m - 2) (by omega) hp hc' h1]
    case twistedD m q' =>
      exfalso
      have h3 : (n : ℤ) = m + 1 := by linarith
      rw [h3] at hi
      nlinarith
    case F4 q' =>
      right; right; right; right; left
      obtain rfl : n = 4 := by omega
      exact ⟨q, q', rfl, rfl, by norm_num at h1; omega⟩
    case twistedE6 q' =>
      right; right; right; right; right
      obtain rfl : n = 4 := by omega
      exact ⟨q, q', rfl, rfl, by norm_num at h1; omega⟩
    case tits => exact absurd rfl ht'
    case reeG2 => exact absurd hc' (by norm_num)
    all_goals
      exfalso
      first
        | omega
        | (rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl <;> omega)
  case twistedD n q =>
    have hn : 4 ≤ n := hd.2.1
    simp only [tI] at c lo hi
    cases d' <;> simp only [tI, LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, topIndex] at c lo hi hc' h1
    case A m q' =>
      right; right; right; left
      have h3 : (n : ℤ) = m + 1 := by linarith
      obtain rfl : n = m + 1 := by omega
      refine ⟨m, q, q', rfl, rfl, ?_⟩
      exact Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega) (by rw [h1]; ring)
    case twistedA m q' =>
      exfalso
      split_ifs at c lo hi with a1 a2 a3 <;> simp only at c lo hi
      · omega
      · omega
      · obtain ⟨j, hj⟩ := a3
        have : (4 : ℤ) * m = 8 * n - 4 := by linarith
        omega
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
        have : (4 : ℤ) * m = 8 * n := by linarith
        omega
    case B m q' =>
      exfalso
      have h3 : (m : ℤ) = n := by linarith
      rw [h3] at lo
      nlinarith
    case C m q' => exact absurd hc' hs'.2
    case D m q' =>
      exfalso
      have h3 : (m : ℤ) = n + 1 := by linarith
      rw [h3] at lo
      nlinarith
    case twistedD m q' =>
      left
      have : (m : ℤ) = n := by linarith
      obtain rfl : m = n := by omega
      rw [same q q' (2 * m) (by omega) hd.1 hc' h1]
    case tits => exact absurd rfl ht'
    case reeG2 => exact absurd hc' (by norm_num)
    all_goals
      exfalso
      first
        | omega
        | (rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl <;> omega)

end Kourovka.Blueprint
