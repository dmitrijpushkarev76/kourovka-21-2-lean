import KourovkaLean.TrackE.FNum

/-!
# TEXT F, Step 5, numbers: `F_51`, `F_5`

As in TEXT H, one more exponent `e > E/2` of `T` decides every type; the source's second test ("the index
`2n-2`, resp. `n`") is not needed. `PSL(n,q²)` is excluded by the order, as in the source.
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

/-- `c = 2N/E` for `S`. -/
def topC : LieTypeIndex → ℕ
  | .twistedD n _ => n - 1
  | .D n _ => n
  | _ => 0

theorem InF.top {d : LieTypeIndex} (h : InF d) :
    J1 d = ordOne d ∧ 2 * lieN d = topC d * J1 d ∧ 3 ≤ topC d := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h
  · refine ⟨rfl, ?_, by simp only [topC]; omega⟩
    simp only [lieN, topC, J1]; ring
  · refine ⟨rfl, ?_, by simp only [topC]; omega⟩
    simp only [lieN, topC, J1]
    rw [show 2 * n - 2 = 2 * (n - 1) by omega]; ring

theorem F5Hyp.same {d d' : LieTypeIndex} {k : ℕ} (h : F5Hyp d d' k) :
    d'.fieldExponent * J1 d' = d.fieldExponent * J1 d ∧ 2 * lieN d' = topC d * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * lieN d ∧ ¬ d.characteristic ∣ k := by
  obtain ⟨hd, hd', hch, hk, hdiv, hcon, hU⟩ := h
  obtain ⟨hst, ht, hc⟩ := InF.std hd
  obtain ⟨hJ, hN, -⟩ := InF.top hd
  obtain ⟨h5, -, ⟨s, hs, hs1⟩, -, h3⟩ := f_primes d hd
  refine same_top hst ht hc hN (by omega) hd' hch hk hdiv hcon
    ⟨s, hs.1, (h3 s (.inl hs)).2.1, hU s (.inl hs), ?_⟩
  rw [hs1, hJ, mul_comm]

/-- The orders of `p` modulo the primes dividing `|S|`. -/
theorem orders_tD {n r : ℕ} {q : PrimePower} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ q.p)
    (h : r ∣ inndiagOrder (.twistedD n q)) :
    (∃ i, 1 ≤ i ∧ i ≤ n - 1 ∧ orderOf (q.p : ZMod r) ∣ q.exponent * (2 * i)) ∨
      (orderOf (q.p : ZMod r) ∣ q.exponent * (2 * n) ∧ ¬ orderOf (q.p : ZMod r) ∣ q.exponent * n) := by
  simp only [inndiagOrder, mul_assoc] at h
  rcases hr.dvd_mul.1 h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
      (hr.dvd_of_dvd_pow (pp_card q ▸ hr.dvd_of_dvd_pow h))) hrp
  rcases hr.dvd_mul.1 h with h | h
  · refine .inr ⟨ep (pp_card q ▸ h), fun h1 ↦ ?_⟩
    have h2 := dm (h := q.exponent) (i := n) q.prime_p.pos h1
    rw [← pp_card q] at h2
    exact no_common hr hr2 ((z_sub (by have := two_le_card q; omega) h2).symm.trans (z_add h))
  · obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h
    rw [mem_Icc] at hi
    exact .inl ⟨i, hi.1, hi.2, em q.prime_p.pos (pp_card q ▸ h2)⟩

theorem orders_D {n r : ℕ} {q : PrimePower} (hr : r.Prime) (hrp : r ≠ q.p)
    (h : r ∣ inndiagOrder (.D n q)) :
    (∃ i, 1 ≤ i ∧ i ≤ n - 1 ∧ orderOf (q.p : ZMod r) ∣ q.exponent * (2 * i)) ∨
      orderOf (q.p : ZMod r) ∣ q.exponent * n := by
  simp only [inndiagOrder, mul_assoc] at h
  rcases hr.dvd_mul.1 h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
      (hr.dvd_of_dvd_pow (pp_card q ▸ hr.dvd_of_dvd_pow h))) hrp
  rcases hr.dvd_mul.1 h with h | h
  · exact .inr (em q.prime_p.pos (pp_card q ▸ h))
  · obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h
    rw [mem_Icc] at hi
    exact .inl ⟨i, hi.1, hi.2, em q.prime_p.pos (pp_card q ▸ h2)⟩

theorem Row.e_bd {d' : LieTypeIndex} {c J e : ℕ} (h : Row d' c J e) (hc : 3 ≤ c) : 3 ≤ e ∧ e < J := by
  cases h <;> constructor <;> omega

/-- The list (A); `n = c + 1`. -/
theorem Row.fA {d' : LieTypeIndex} {c J e i : ℕ} (h : Row d' c J e) (hc : 3 ≤ c)
    (h1 : (c + 1) * e = J * i) :
    (∃ q', d' = .A c q' ∧ J = c + 1) ∨ ∃ q', d' = .twistedD (c + 1) q' := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
  cases h with
  | A q h => exact .inl ⟨q, h, rfl⟩
  | twistedD q h => exact .inr ⟨q, h⟩
  | Ue =>
    rw [show 4 * (m + 3) - 2 = 4 * m + 10 by omega] at h1
    exact (sandwich rfl h1 (t := m + 2) (by nlinarith) (by nlinarith)).elim
  | Uo =>
    rw [show 4 * (m + 3) - 2 = 4 * m + 10 by omega, show 4 * (m + 3) - 6 = 4 * m + 6 by omega] at h1
    exact (sandwich rfl h1 (t := m + 2) (by nlinarith) (by nlinarith)).elim
  | B q h =>
    rw [show 2 * (m + 3) - 2 = 2 * m + 4 by omega] at h1
    exact (sandwich rfl h1 (t := m + 2) (by nlinarith) (by nlinarith)).elim
  | D q h4 h =>
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (l + 1 + 3) - 2 = 2 * l + 6 by omega, show 2 * (l + 1 + 3) - 4 = 2 * l + 4 by omega]
      at h1
    exact (sandwich rfl h1 (t := l + 3) (by nlinarith) (by nlinarith)).elim
  | F4 h => obtain rfl : m = 1 := by omega
            omega
  | twistedE6 h => obtain rfl : m = 1 := by omega
                   omega
  | E6 h => obtain rfl : m = 3 := by omega
            omega
  | E7 h => obtain rfl : m = 4 := by omega
            omega
  | E8 h => obtain rfl : m = 5 := by omega
            omega

/-- The lists (B) and (C). -/
theorem Row.fD {d' : LieTypeIndex} {n J e : ℕ} (h : Row d' n J e) (hn : 5 ≤ n)
    (h1 : (∃ i, (n - 1) * e = J * i) ∨ (2 * n - 2) * e = J * n) : ∃ q', d' = .D n q' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show 2 * (m + 5) - 2 = 2 * m + 8 by omega] at h1
  cases h with
  | D q _ h => exact ⟨q, h⟩
  | A q h =>
    rcases h1 with ⟨i, h1⟩ | h1
    · exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
    · nlinarith
  | twistedD q h =>
    rcases h1 with ⟨i, h1⟩ | h1
    · exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
    · nlinarith
  | Ue =>
    rw [show 4 * (m + 5) - 2 = 4 * m + 18 by omega] at h1
    rcases h1 with ⟨i, h1⟩ | h1
    · exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
    · nlinarith
  | Uo =>
    rw [show 4 * (m + 5) - 2 = 4 * m + 18 by omega, show 4 * (m + 5) - 6 = 4 * m + 14 by omega] at h1
    rcases h1 with ⟨i, h1⟩ | h1
    · exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
    · nlinarith
  | B q h =>
    rw [show 2 * (m + 5) - 2 = 2 * m + 8 by omega] at h1
    rcases h1 with ⟨i, h1⟩ | h1
    · exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
    · nlinarith
  | F4 h => omega
  | twistedE6 h => omega
  | E6 h => obtain rfl : m = 1 := by omega
            rcases h1 with ⟨i, h1⟩ | h1 <;> omega
  | E7 h => obtain rfl : m = 2 := by omega
            rcases h1 with ⟨i, h1⟩ | h1 <;> omega
  | E8 h => obtain rfl : m = 3 := by omega
            rcases h1 with ⟨i, h1⟩ | h1 <;> omega

/-- "|S|/|T| = (q²-1)gcd(n,q²-1)/((q^n-1)d) < 1" for `T = PSL(n,q²)`. -/
theorem A_large {m : ℕ} (hm : 3 ≤ m) {q q' : PrimePower} (hq : q.p ≠ 2) (hQ : q'.card = q.card ^ 2) :
    lieOrder (.twistedD (m + 1) q) < lieOrder (.A m q') := by
  have hstA : (LieTypeIndex.A m q').InStandardRange := by
    rw [LieTypeIndex.inStandardRange_iff]; exact ⟨by omega, by omega⟩
  have h1 := order_mul_diag _ hstA
  have q3 := (q_facts q hq).2.1
  set g := diagNumber (.A m q') with hg
  have hgm : g ≤ m + 1 := Nat.gcd_le_left _ (by omega)
  set P := ∏ i ∈ Icc 2 m, (q.card ^ (2 * i) - 1) with hP
  have hP0 : 0 < P := prod_pos fun i hi ↦ by
    have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < q.card by omega)
    omega
  set N := q.card ^ ((m + 1) * m) with hN
  have hN0 : 0 < N := by positivity
  have e1 : inndiagOrder (.A m q') = N * (P * ((q.card ^ (m + 1) + 1) * (q.card ^ (m + 1) - 1))) := by
    simp only [inndiagOrder]
    rw [prod_Icc_succ_top (by omega), hQ]
    have e2 : ∀ i, (q.card ^ 2) ^ i = q.card ^ (2 * i) := fun i ↦ by rw [pow_mul]
    simp only [e2]
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd, mul_comm m (m + 1), ← hN, ← hP]
    congr 2
    rw [mul_comm 2, pow_mul]
    simpa using Nat.sq_sub_sq (q.card ^ (m + 1)) 1
  have e3 : inndiagOrder (.twistedD (m + 1) q) =
      N * (P * ((q.card ^ (m + 1) + 1) * (q.card ^ 2 - 1))) := by
    simp only [inndiagOrder, Nat.add_sub_cancel]
    have h6 : (1 : ℕ) ∈ Icc 1 m := mem_Icc.2 ⟨le_rfl, by omega⟩
    have h7 : (Icc 1 m).erase 1 = Icc 2 m := by ext i; simp only [mem_erase, mem_Icc]; omega
    rw [← mul_prod_erase _ _ h6, h7, mul_one, ← hN, ← hP]; ring
  -- `(m+1)(q²-1) < q^{m+1} - 1`
  have h4 : (m + 1) * (q.card ^ 2 - 1) < q.card ^ (m + 1) - 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 3 := ⟨m - 3, by omega⟩
    have h5 : l + 4 < q.card ^ (l + 2) := by
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left q3 _)
      clear * -
      induction l with
      | zero => norm_num
      | succ l ih => rw [show l + 1 + 2 = l + 2 + 1 by ring, pow_succ]; omega
    have h6 : 9 ≤ q.card ^ 2 := by nlinarith
    obtain ⟨x, hx⟩ : ∃ x, q.card ^ 2 = x + 1 := ⟨q.card ^ 2 - 1, by omega⟩
    rw [show l + 3 + 1 = l + 2 + 2 by ring, pow_add _ (l + 2) 2, hx, Nat.add_sub_cancel]
    have h7 : (l + 2 + 2) * x < q.card ^ (l + 2) * x := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h8 : q.card ^ (l + 2) * (x + 1) = q.card ^ (l + 2) * x + q.card ^ (l + 2) := by ring
    omega
  have h9 : lieOrder (.twistedD (m + 1) q) ≤ inndiagOrder (.twistedD (m + 1) q) := Nat.div_le_self _ _
  by_contra h10
  push Not at h10
  have h11 : inndiagOrder (.A m q') ≤ (m + 1) * inndiagOrder (.twistedD (m + 1) q) := by
    rw [← h1, mul_comm]; exact Nat.mul_le_mul hgm (h10.trans h9)
  rw [e1, e3, show (m + 1) * (N * (P * ((q.card ^ (m + 1) + 1) * (q.card ^ 2 - 1)))) =
    N * (P * ((q.card ^ (m + 1) + 1) * ((m + 1) * (q.card ^ 2 - 1)))) by ring] at h11
  have h12 := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h11 hN0)
    hP0) (Nat.succ_pos _)
  omega

end TrackE

open TrackE

theorem f_51 : F_51 := by
  intro d d' k h
  obtain ⟨h1, -, h2, h3⟩ := F5Hyp.same h
  obtain ⟨hst, ht, hc⟩ := InF.std h.1
  have hc2 : d'.characteristic ≠ 2 := by rw [h.2.2.1]; exact hc
  have ht' : d' ≠ .tits := by rintro rfl; simp at hc2
  exact ⟨by rw [topOne_top _ hc2, topOne_top _ hc, h1], by rw [topM_eq _ ht', topM_eq _ ht, h2], h3⟩

theorem f_5 : F_5 := by
  intro d d' k h
  obtain ⟨hE, hc, -, -⟩ := F5Hyp.same h
  obtain ⟨hd, hd', hch, hk, hdiv, -, -⟩ := h
  obtain ⟨hst, ht, hc2'⟩ := InF.std hd
  obtain ⟨hJ, hN, hc3⟩ := InF.top hd
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  obtain ⟨e, hR, r, hr, hrp, hrT, hro⟩ := exists_row d' hd' (by rw [hch]; exact hc2') hc3 hc
  rw [hch] at hrp hro
  obtain ⟨J, hJJ⟩ : ∃ J, J = J1 d' := ⟨_, rfl⟩
  rw [← hJJ] at hR hE
  obtain ⟨hJ0, hJe⟩ := Row.e_lt hR hc3
  obtain ⟨e3, eJ⟩ := Row.e_bd hR hc3
  have he3 : 3 ≤ d'.fieldExponent * e := by
    exact e3.trans (Nat.le_mul_of_pos_left _ d'.fieldExponent_pos)
  have hr5 := five_le hr (x := (d.characteristic : ZMod r)) (by omega)
  have hrS : r ∣ inndiagOrder d := by
    rw [← order_mul_diag d hst]; exact (hrT.trans hTS).mul_right _
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases hd
  · obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    simp only [topC, Nat.add_sub_cancel, J1, LieTypeIndex.fieldExponent_twistedD,
      LieTypeIndex.characteristic_twistedD] at *
    have key : ∃ i, (c + 1) * e = J * i := by
      rcases orders_tD hr (by omega) hrp hrS with ⟨i, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [hro] at h3
        obtain ⟨k', hk'⟩ := index_test hE q.exponent_pos (by omega) h3
        exact ⟨i, k_one (k := k') (by nlinarith) hJ0 h1 (by omega) hJe⟩
      · exfalso
        rw [hro] at h1 h2
        obtain ⟨k', hk'⟩ := index_test hE q.exponent_pos (by omega) h1
        have h3 : e * k' = J := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (c + 1)) (by
          rw [← mul_assoc, hk']; ring)
        have h4 : k' < 2 := by
          by_contra h4
          have : e * 2 ≤ e * k' := Nat.mul_le_mul_left _ (by omega)
          omega
        interval_cases k' <;> omega
    obtain ⟨i, hi⟩ := key
    rcases Row.fA hR hc3 hi with ⟨q', rfl, hJ'⟩ | ⟨q', rfl⟩
    · exfalso
      rw [hJ'] at hE
      have h1 : q'.exponent = q.exponent * 2 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < c + 1) (by
          simp only [LieTypeIndex.fieldExponent_A] at hE; rw [hE]; ring)
      have h2 : q'.card = q.card ^ 2 := by
        rw [q.card_def, q'.card_def, ← pow_mul, h1]; congr 1
      exact absurd (Nat.le_of_dvd (order_pos _ hst) hTS) (not_le.2 (A_large hc3 hq h2))
    · subst hJJ
      congr 1
      refine PrimePower.ext hch (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * (c + 1)) hE)
  · simp only [topC, J1, LieTypeIndex.fieldExponent_D, LieTypeIndex.characteristic_D] at *
    have key : (∃ i, (n - 1) * e = J * i) ∨ (2 * n - 2) * e = J * n := by
      rcases orders_D hr hrp hrS with ⟨i, h1, h2, h3⟩ | h1
      · rw [hro] at h3
        obtain ⟨k', hk'⟩ := index_test hE q.exponent_pos (by omega) h3
        refine .inl ⟨i, k_one (k := k') ?_ hJ0 h1 h2 hJe⟩
        rw [show 2 * n - 2 = 2 * (n - 1) by omega] at hk'
        nlinarith
      · rw [hro] at h1
        obtain ⟨k', hk'⟩ := index_test hE q.exponent_pos (by omega) h1
        exact .inr (k_one hk' hJ0 (by omega) (by omega) hJe)
    obtain ⟨q', rfl⟩ := Row.fD hR hn key
    subst hJJ
    congr 1
    exact PrimePower.ext hch (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n - 2) hE)

end Kourovka.Blueprint
