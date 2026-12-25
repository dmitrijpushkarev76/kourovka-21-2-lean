import KourovkaLean.Blueprint.TextF
import KourovkaLean.Blueprint.TextH
import KourovkaLean.TrackD.BFive

/-!
# TEXTS F and H, identification of `T`, numbers: the largest exponent and `|G/K : T|_p = 1`

`J1 d` is the largest exponent (`E` of the source), `lieN d` is `N`. The source's integrality of `2N/E` is
replaced by the equation `2aN + 2b = c·aE`. `topOne_top`, `index_prime_to_p`, `top_cond` repeat lemmas of
`TrackD/CSix.lean`.
-/

namespace Kourovka.Blueprint.TrackE

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem topOne_top (d : LieTypeIndex) (hc : d.characteristic ≠ 2) :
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

/-- `eq_of_b` without the bound for `c`. -/
theorem index_prime_to_p (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) {b c : ℕ}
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

/-- `hJ1(T) ≠ 2h` or `d_T ∣ 4`: the condition of `ex_prime` for the largest exponent. -/
theorem top_cond (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) :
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

/-- "aE = 2nf", "b = 0 and 2N/E = c". `T` has the type `d'`, `|G/K| = |T| k` divides `|S|`, and
`|G/K|_p = |S|_p`. -/
theorem same_top {d d' : LieTypeIndex} {k c : ℕ} (hdst : d.InStandardRange) (ht : d ≠ .tits)
    (hc2' : d.characteristic ≠ 2) (h2N : 2 * lieN d = c * J1 d) (hJ : 3 ≤ J1 d)
    (hd' : d'.InStandardRange) (hch : d'.characteristic = d.characteristic) (hk : k ∣ lieOut d')
    (hdiv : lieOrder d' * k ∣ lieOrder d) (hcon : d.fieldOrder ^ topM d ∣ lieOrder d' * k)
    (hu : ∃ u, u.Prime ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d' ∧
      orderOf (d.characteristic : ZMod u) = d.fieldExponent * J1 d) :
    d'.fieldExponent * J1 d' = d.fieldExponent * J1 d ∧ 2 * lieN d' = c * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * lieN d ∧ ¬ d.characteristic ∣ k := by
  have hS0 := (order_pos d hdst).ne'
  have hT0 := (order_pos d' hd').ne'
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  have a0 := d'.fieldExponent_pos
  have f0 := d.fieldExponent_pos
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  have hp := d.characteristic_prime
  obtain ⟨u, hu, hup, huT, huo⟩ := hu
  have h1 : d.fieldExponent * J1 d ≤ d'.fieldExponent * J1 d' := by
    obtain ⟨i, h1, h2, h3⟩ := tab_le d' hd' hc2 hu (hch ▸ hup)
      (by rw [← order_mul_diag d' hd']; exact huT.mul_right _)
    rw [hch, huo] at h3
    exact (Nat.le_of_dvd (Nat.mul_pos a0 h1) h3).trans (Nat.mul_le_mul_left _ h2)
  have hJ3 : 3 ≤ d.fieldExponent * J1 d := by nlinarith
  have h2 : d'.fieldExponent * J1 d' ≤ d.fieldExponent * J1 d := by
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2 (hJ3.trans h1) (top_cond d' hd' hc2)
      fun r hr h ↦ tab_top d' hd' hc2 hr h
    rw [hch] at hrp hro
    obtain ⟨i, h3, h4, h5⟩ := tab_le d hdst hc2' hr hrp
      (by rw [← order_mul_diag d hdst]; exact (hrT.trans hTS).mul_right _)
    rw [hro] at h5
    exact (Nat.le_of_dvd (Nat.mul_pos f0 h3) h5).trans (Nat.mul_le_mul_left _ h4)
  have hE := le_antisymm h2 h1
  -- the `p`-parts
  have hk0 : k ≠ 0 := by rintro rfl; exact (lieOut_pos d').ne' (zero_dvd_iff.1 hk)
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
  have hc := index_prime_to_p d' hd' hc2 (b := k.factorization d.characteristic) (c := c)
    (by rw [hch]; exact (Nat.ordProj_dvd k _).trans hk) (by
      rw [hE, ← mul_add, hb]
      calc 2 * (d.fieldExponent * lieN d) = d.fieldExponent * (2 * lieN d) := by ring
        _ = _ := by rw [h2N]; ring)
  have hN : d'.fieldExponent * lieN d' = d.fieldExponent * lieN d := by
    have : 2 * (d'.fieldExponent * lieN d') = 2 * (d.fieldExponent * lieN d) := by
      calc 2 * (d'.fieldExponent * lieN d') = d'.fieldExponent * (2 * lieN d') := by ring
        _ = c * (d'.fieldExponent * J1 d') := by rw [hc]; ring
        _ = d.fieldExponent * (2 * lieN d) := by rw [hE, h2N]; ring
        _ = _ := by ring
    omega
  refine ⟨hE, hc, hN, fun h ↦ ?_⟩
  have := (hp.dvd_iff_one_le_factorization hk0).1 h
  omega

theorem hmi {p : ℕ} (q' : PrimePower) (i r : ℕ) (h1 : q'.p = p)
    (h2 : orderOf (p : ZMod r) = q'.exponent * i) : r ∣ q'.card ^ i - 1 := by
  rw [pp_card q']; exact dm q'.prime_p.pos (by rw [h1, h2])

theorem hpi {p : ℕ} (q' : PrimePower) (i r : ℕ) (h1 : q'.p = p) (h2 : r.Prime) (h3 : 1 ≤ i)
    (h4 : orderOf (p : ZMod r) = q'.exponent * (2 * i)) : r ∣ q'.card ^ i + 1 := by
  rw [pp_card q']; exact dp h2 (by rw [h1, h4]) (Nat.mul_pos q'.exponent_pos h3)

/-- The rows of the tables of TEXTS F and H: the type `d'`, `c = 2N/E`, `J = E` and one more exponent `e`
of `T`, `E/2 < e < E`. -/
inductive Row (d' : LieTypeIndex) (c : ℕ) : ℕ → ℕ → Prop
  | A (q) : d' = .A c q → Row d' c (c + 1) c
  | Ue : Row d' c (4 * c + 2) (4 * c - 2)
  | Uo : Row d' c (4 * c - 2) (4 * c - 6)
  | B (q) : d' = .B c q ∨ d' = .C c q → Row d' c (2 * c) (2 * c - 2)
  | D (q) : 4 ≤ c → d' = .D c q → Row d' c (2 * c - 2) (2 * c - 4)
  | twistedD (q) : d' = .twistedD (c + 1) q → Row d' c (2 * c + 2) (2 * c)
  | F4 : (c = 4 ∧ ∃ q, d' = .F4 q) → Row d' c 12 8
  | twistedE6 : (c = 4 ∧ ∃ q, d' = .twistedE6 q) → Row d' c 18 12
  | E6 : c = 6 → Row d' c 12 9
  | E7 : c = 7 → Row d' c 18 14
  | E8 : c = 8 → Row d' c 30 24

/-- Every type with `2N = cE`, `c ≥ 3`, is in one row, and a primitive prime of `p^{ae} - 1` divides
`|T|`. -/
theorem exists_row (d' : LieTypeIndex) (hd' : d'.InStandardRange) (hc2 : d'.characteristic ≠ 2) {c : ℕ}
    (hc3 : 3 ≤ c) (hc : 2 * lieN d' = c * J1 d') :
    ∃ e, Row d' c (J1 d') e ∧ ∃ r, r.Prime ∧ r ≠ d'.characteristic ∧ r ∣ lieOrder d' ∧
      orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e := by
  have a0 := d'.fieldExponent_pos
  have fin : ∀ e, 3 ≤ e → Row d' c (J1 d') e →
      (∀ r : ℕ, r.Prime → orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e →
        r ∣ inndiagOrder d') →
      ∃ e, Row d' c (J1 d') e ∧ ∃ r, r.Prime ∧ r ≠ d'.characteristic ∧ r ∣ lieOrder d' ∧
        orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e := by
    intro e he hR hm
    refine ⟨e, hR, ex_prime d' hd' hc2 (by nlinarith) (.inl fun h1 ↦ ?_) hm⟩
    have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h1); omega
  have odd : ∀ m, ¬ Even (2 * m + 1) := fun m h ↦ by rw [Nat.even_iff] at h; omega
  have hr' := (LieTypeIndex.inStandardRange_iff _).1 hd'
  cases d' with
  | A l q' =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    obtain rfl : l = c := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
      exact Nat.eq_of_mul_eq_mul_right (by omega) hc
    exact fin l hc3 (.A q' rfl) fun r hr hro ↦
      (mem_prod (i := l) (mem_Icc.2 ⟨by omega, by omega⟩) (hmi q' _ r rfl hro)).mul_left _
  | twistedA l q' =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
      at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
    by_cases hl : Even l
    · rw [if_pos hl] at hc fin ⊢
      obtain rfl : l = 2 * c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hc]; ring)
      refine fin (2 * (2 * c - 1)) (by omega) ?_ fun r hr hro ↦
        (mem_prod (i := 2 * c - 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by
            have := odd (c - 1); rwa [show 2 * (c - 1) + 1 = 2 * c - 1 by omega] at this)]
          exact hpi q' _ r rfl hr (by omega) hro)).mul_left _
      rw [show 2 * (2 * c) + 2 = 4 * c + 2 by ring, show 2 * (2 * c - 1) = 4 * c - 2 by omega]
      exact .Ue
    · rw [if_neg hl] at hc fin ⊢
      have hl2 : l + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hc]; ring)
      obtain rfl : l = 2 * c - 1 := by omega
      refine fin (2 * (2 * c - 1 - 2)) (by omega) ?_ fun r hr hro ↦
        (mem_prod (i := 2 * c - 1 - 2) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by
            have := odd (c - 2); rwa [show 2 * (c - 2) + 1 = 2 * c - 1 - 2 by omega] at this)]
          exact hpi q' _ r rfl hr (by omega) hro)).mul_left _
      rw [show 2 * (2 * c - 1) = 4 * c - 2 by omega, show 2 * (2 * c - 1 - 2) = 4 * c - 6 by omega]
      exact .Uo
  | B l q' | C l q' =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
    obtain rfl : l = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    exact fin (2 * l - 2) (by omega) (.B q' (by simp)) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
        (hmi q' _ r rfl (by rw [hro]; congr 1; omega))).mul_left _
  | D l q' =>
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1, lieN] at *
    obtain rfl : l = c := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hc, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    exact fin (2 * l - 4) (by omega) (.D q' hr' rfl) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 2) (mem_Icc.2 ⟨by omega, by omega⟩)
        (hmi q' _ r rfl (by rw [hro]; congr 1; omega))).mul_left _
  | twistedD l q' =>
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
      at *
    have hl : l - 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    obtain rfl : l = c + 1 := by omega
    exact fin (2 * c) (by omega) (.twistedD q' rfl) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := c) (mem_Icc.2 ⟨by omega, by omega⟩)
        (hmi q' _ r rfl hro)).mul_left _
  | F4 q' =>
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, J1, lieN] at *
    exact fin 8 (by norm_num) (.F4 ⟨by omega, q', rfl⟩) fun r hr hro ↦
      (((hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | E6 q' =>
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, J1, lieN] at *
    exact fin 9 (by norm_num) (.E6 (by omega)) fun r hr hro ↦
      (((hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | E7 q' =>
    simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, J1, lieN] at *
    exact fin 14 (by norm_num) (.E7 (by omega)) fun r hr hro ↦
      (((hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | E8 q' =>
    simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, J1, lieN] at *
    exact fin 24 (by norm_num) (.E8 (by omega)) fun r hr hro ↦
      (((hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | twistedE6 q' =>
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1, lieN]
      at *
    exact fin 12 (by norm_num) (.twistedE6 ⟨by omega, q', rfl⟩) fun r hr hro ↦
      ((hmi q' _ r rfl hro).mul_left _).mul_left _
  | G2 q' => simp only [J1, lieN] at hc; omega
  | trialityD4 q' => simp only [J1, lieN] at hc; omega
  | reeG2 m => simp only [J1, lieN] at hc; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

/-- The index test: a prime `r` with `ord_r(p) = a e` that divides `q^j - 1`, `aE = f J`. -/
theorem index_test {a e f E J j : ℕ} (hE : a * E = f * J) (hf : 0 < f) (hJ : 0 < J)
    (h : a * e ∣ f * j) : ∃ k, J * e * k = E * j := by
  refine ratio (x := E) (m := a * e) (f := f) ?_ hf (by rw [mul_comm j]; exact h)
  calc E * (a * e) = a * E * e := by ring
    _ = _ := by rw [hE]; ring

end Kourovka.Blueprint.TrackE
