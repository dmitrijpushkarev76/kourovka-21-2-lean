import KourovkaLean.TrackD.CSix
import KourovkaLean.TrackD.CSixNum

/-!
# TEXT C, 6A: `S = PSL(n,q)`

One more exponent `e` of `T` than the largest decides every type.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem c6_hmi {p : ℕ} (q' : PrimePower) (i r : ℕ) (h1 : q'.p = p)
    (h2 : orderOf (p : ZMod r) = q'.exponent * i) : r ∣ q'.card ^ i - 1 := by
  rw [pp_card q']; exact dm q'.prime_p.pos (by rw [h1, h2])

theorem c6_hpi {p : ℕ} (q' : PrimePower) (i r : ℕ) (h1 : q'.p = p) (h2 : r.Prime) (h3 : 1 ≤ i)
    (h4 : orderOf (p : ZMod r) = q'.exponent * (2 * i)) : r ∣ q'.card ^ i + 1 := by
  rw [pp_card q']; exact dp h2 (by rw [h1, h4]) (Nat.mul_pos q'.exponent_pos h3)

theorem c6_nd {a j : ℕ} (ha : 0 < a) (hj : 3 ≤ j) : ¬ a * j ∣ a * 2 := fun h1 ↦ by
  have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left ha h1); omega

theorem c6_j3 {a j : ℕ} (ha : 0 < a) (hj : 3 ≤ j) : 3 ≤ a * j := by nlinarith

/-- 6A. -/
theorem c6_A {d' : LieTypeIndex} {n k : ℕ} {q : PrimePower} (h : C6Hyp (.A n q) d' k) :
    d' = .A n q ∨ ∃ v : PrimePower, d' = .twistedD (n + 1) v ∧ q.card = v.card ^ 2 := by
  obtain ⟨hE, hc, -, -⟩ := c62_basic h
  obtain ⟨hd, hd', hch, hk, hdiv, -, -⟩ := h
  obtain ⟨n₁, q₁, hn, hq, hA⟩ := InC.typeA hd
  obtain ⟨rfl, rfl⟩ : n = n₁ ∧ q = q₁ := by
    rcases hA with h | h
    · simpa using h
    · simp at h
  have hdst := hA.standard (by omega)
  simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A] at hE hch
  have hJd : J1 (.A n q) = n + 1 := rfl
  have hcd : cS (.A n q) = n := rfl
  rw [hJd] at hE
  rw [hcd] at hc
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hq
  have a0 := d'.fieldExponent_pos
  have f0 := q.exponent_pos
  have hTS : lieOrder d' ∣ lieOrder (.A n q) := (dvd_mul_right _ _).trans hdiv
  have same : ∀ q' : PrimePower, q'.p = q.p → q'.exponent = q.exponent → q' = q := fun q' h1 h2 ↦
    PrimePower.ext h1 h2
  have fin : ∀ e, 3 ≤ e →
      (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = d'.fieldExponent * e → r ∣ inndiagOrder d') →
      ∃ i k, 1 ≤ i ∧ i ≤ n + 1 ∧ (n + 1) * e * k = J1 d' * i := by
    intro e he hm
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2 (c6_j3 a0 he) (.inl (c6_nd a0 he))
      (by rw [hch]; exact hm)
    rw [hch] at hrp hro
    obtain ⟨i, h3, h4, h5⟩ := tab_le (.A n q) hdst (by simpa using hq) hr (by simpa using hrp)
      (by rw [← order_mul_diag _ hdst]; exact (hrT.trans hTS).mul_right _)
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A] at h5
    rw [hro] at h5
    obtain ⟨k, hk⟩ := ratio (x := J1 d') (y := (n + 1) * e) (m := d'.fieldExponent * e)
      (f := q.exponent) (z := i) (by
        calc J1 d' * (d'.fieldExponent * e) = d'.fieldExponent * J1 d' * e := by ring
          _ = _ := by rw [hE]; ring) f0 (by rw [mul_comm i]; exact h5)
    exact ⟨i, k, h3, h4, hk⟩
  have odd : ∀ m, ¬ Even (2 * m + 1) := fun m h ↦ by rw [Nat.even_iff] at h; omega
  have hr' := (LieTypeIndex.inStandardRange_iff _).1 hd'
  cases d' with
  | A l q' =>
    left
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    have hl : l = n := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
      exact Nat.eq_of_mul_eq_mul_right (by omega) hc
    subst hl
    rw [same q' hch (Nat.eq_of_mul_eq_mul_right (by omega) hE)]
  | twistedA l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
      at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
    by_cases hl : Even l
    · rw [if_pos hl] at hc fin
      have hl2 : l = 2 * n := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hc]; ring)
      subst hl2
      obtain ⟨i, k, h1, h2, h3⟩ := fin (2 * (2 * n - 1)) (by omega) fun r hr hro ↦
        (mem_prod (i := 2 * n - 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by have := odd (n - 1); rwa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at this)]
          exact c6_hpi q' _ r hch hr (by omega) hro)).mul_left _
      exact n6a_Ue hn h1 h2 h3
    · rw [if_neg hl] at hc fin
      have hl2 : l + 1 = 2 * n := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hc]; ring)
      obtain rfl : l = 2 * n - 1 := by omega
      obtain ⟨i, k, h1, h2, h3⟩ := fin (2 * (2 * n - 1 - 2)) (by omega) fun r hr hro ↦
        (mem_prod (i := 2 * n - 1 - 2) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by
            have := odd (n - 2); rwa [show 2 * (n - 2) + 1 = 2 * n - 1 - 2 by omega] at this)]
          exact c6_hpi q' _ r hch hr (by omega) hro)).mul_left _
      exact n6a_Uo hn h1 h2 h3
  | B l q' | C l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
    have hl : l = n := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    subst hl
    obtain ⟨i, k, h1, h2, h3⟩ := fin (2 * (l - 1)) (by omega) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
        (c6_hmi q' _ r hch hro)).mul_left _
    exact n6a_B hn h1 h2 h3
  | D l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1, lieN] at *
    have hl : l = n := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hc, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    subst hl
    obtain ⟨i, k, h1, h2, h3⟩ := fin (2 * (l - 2)) (by omega) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 2) (mem_Icc.2 ⟨by omega, by omega⟩)
        (c6_hmi q' _ r hch hro)).mul_left _
    exact n6a_D hn h1 h2 h3
  | twistedD l q' =>
    right
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
      at *
    have hl : l - 1 = n := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    obtain rfl : l = n + 1 := by omega
    refine ⟨q', rfl, ?_⟩
    have h1 : q.exponent = q'.exponent * 2 :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by rw [← hE]; ring)
    rw [q.card_def, q'.card_def, ← pow_mul, hch, h1]
  | F4 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, J1, lieN] at *
    obtain ⟨i, k, h1, h2, h3⟩ := fin 8 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : n = 4 := by omega
    omega
  | E6 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, J1, lieN] at *
    obtain ⟨i, k, h1, h2, h3⟩ := fin 9 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : n = 6 := by omega
    omega
  | E7 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, J1, lieN] at *
    obtain ⟨i, k, h1, h2, h3⟩ := fin 14 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : n = 7 := by omega
    omega
  | E8 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, J1, lieN] at *
    obtain ⟨i, k, h1, h2, h3⟩ := fin 24 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : n = 8 := by omega
    omega
  | twistedE6 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1, lieN]
      at *
    obtain ⟨i, k, h1, h2, h3⟩ := fin 12 (by norm_num) fun r hr hro ↦
      ((c6_hmi q' _ r hch hro).mul_left _).mul_left _
    obtain rfl : n = 4 := by omega
    omega
  | G2 q' => simp only [J1, lieN] at hc; omega
  | trialityD4 q' => simp only [J1, lieN] at hc; omega
  | reeG2 m => simp only [J1, lieN] at hc; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

end Kourovka.Blueprint.TD
