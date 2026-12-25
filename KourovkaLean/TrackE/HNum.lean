import KourovkaLean.TrackE.OddNum
import KourovkaLean.TrackE.ISFacts

/-!
# TEXT H, numbers: `H_primes`, `H_order`, `H_6bc`, `H_6`

The source's table of Step 6 (d) is used with the exponent `e > E/2` of `Row`; then `E ∣ n e` is
the condition that the index of a prime is at most `2n`.
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

theorem InH.fam {d : LieTypeIndex} {n : ℕ} (h : InH d n) : FamIdx .BC d n := h

theorem InH.isCl {d : LieTypeIndex} {n : ℕ} (h : InH d n) : IsCl d n := fam_isCl (F := .BC) h

/-- `J1`, `N` and the standard range for `S`. -/
theorem InH.basic {d : LieTypeIndex} {n : ℕ} (h : InH d n) :
    d.InStandardRange ∧ d ≠ .tits ∧ d.characteristic ≠ 2 ∧ J1 d = 2 * n ∧ lieN d = n ^ 2 ∧
      topM d = n ^ 2 := by
  obtain ⟨hn, q, hq, rfl | rfl⟩ := h
  · exact ⟨by rw [LieTypeIndex.inStandardRange_iff]; exact ⟨by omega, hq⟩, by simp, hq, rfl, rfl, rfl⟩
  · exact ⟨by rw [LieTypeIndex.inStandardRange_iff]; exact ⟨by omega, by omega⟩, by simp, hq, rfl,
      rfl, rfl⟩

/-- The classes `2n` and `u*`. -/
theorem InH.class {d : LieTypeIndex} {n : ℕ} (h : InH d n) {k : ℕ}
    (hk : k = 2 * n ∨ k = Item4.uStar .BC d.characteristic d.fieldExponent n) :
    k = 2 * n ∨ (Odd n ∧ k = n) := by
  rcases hk with hk | hk
  · exact .inl hk
  · rcases Item4.uStar_cases (fam_facts (InH.fam h)).1 with h1 | ⟨h1, h2⟩
    · exact .inl (hk.trans h1)
    · exact .inr ⟨h1, hk.trans h2⟩

end TrackE

open TrackE

theorem h_primes : H_primes := by
  intro d n h
  obtain ⟨hR, hq, -⟩ := fam_facts (InH.fam h)
  have hn := h.1
  have hidx : ∀ x, orderOf (d.fieldOrder : ZMod x) = Item4.index d.characteristic d.fieldExponent x :=
    fun x ↦ by rw [Item4.index, ← hq]
  refine ⟨?_, ?_, fun u hu ↦ ?_⟩
  · obtain ⟨s, hs, h1, h2, -⟩ := Item4.exists_class hR (k := 2 * n) (by omega)
    exact ⟨s, hs, h2, (hidx s).trans h1⟩
  · obtain ⟨s, hs, h1, -, -⟩ := Item4.exists_class hR
      (k := Item4.uStar .BC d.characteristic d.fieldExponent n) (by
        rcases InH.class h (.inr rfl) with h1 | ⟨-, h1⟩ <;> omega)
    exact ⟨s, hs, (hidx s).trans h1⟩
  · obtain ⟨hup, hk⟩ := hu
    have hk' := InH.class h hk
    have h3 : 3 ≤ orderOf (d.fieldOrder : ZMod u) := by rcases hk' with h1 | ⟨-, h1⟩ <;> omega
    obtain ⟨u1, u2, -⟩ := Item4.index_facts hR hup (hidx u ▸ h3)
    have u5 : 5 ≤ u := by
      by_contra h4
      obtain rfl : u = 4 := by omega
      exact absurd hup (by norm_num)
    refine ⟨u5, u1, ?_⟩
    have hq0 : 0 < d.fieldOrder := by have := d.one_lt_fieldOrder; omega
    have h4 : u ∣ d.fieldOrder ^ (2 * n) - 1 := by
      rw [Item4.dvd_pow_sub_one hq0]
      rcases hk' with h1 | ⟨-, h1⟩ <;> rw [h1]
      exact dvd_mul_left _ _
    have h5 : u ∣ lieOrder d * 2 := by
      rw [fam_order (InH.fam h)]
      exact (h4.trans (dvd_prod_of_mem (fun i ↦ d.fieldOrder ^ (2 * i) - 1)
        (mem_Icc.2 ⟨by omega, le_rfl⟩))).mul_left _
    exact (hup.dvd_mul.1 h5).resolve_right fun h6 ↦ by
      have := Nat.le_of_dvd two_pos h6; omega

theorem h_order : H_order := by
  intro d n h
  obtain ⟨hst, ht, hc, hJ, hN, hM⟩ := InH.basic h
  have hn := h.1
  have hQ := d.one_lt_fieldOrder
  have h1 : lieOrder d < d.fieldOrder ^ (2 * n ^ 2 + n) := by
    have h2 := fam_order (InH.fam h)
    have h3 : ∏ i ∈ Icc 1 n, (d.fieldOrder ^ (2 * i) - 1) ≤ d.fieldOrder ^ (n * (n + 1)) := by
      rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
    have h4 : lieOrder d * 2 ≤ d.fieldOrder ^ (2 * n ^ 2 + n) := by
      refine (h2.trans_le (Nat.mul_le_mul_left _ h3)).trans (le_of_eq ?_)
      rw [← pow_add]; congr 1; ring
    have := order_pos d hst
    omega
  refine ⟨hM, h1, ?_, ?_, lie_charPart d hst ht⟩
  · rw [hM]
    calc (lieOrder d : ℝ) < ((d.fieldOrder ^ (2 * n ^ 2 + n) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (d.fieldOrder : ℝ) ^ ((2 * n ^ 2 + n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ (d.fieldOrder : ℝ) ^ (((n ^ 2 : ℕ) : ℝ) * 2.25) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ.le) ?_
          have : (4 : ℝ) ≤ n := by exact_mod_cast hn
          push_cast; nlinarith
      _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; push_cast; ring
  · rw [hM]
    have h2 : 4 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    exact h2.trans (Nat.le_mul_of_pos_left _ d.fieldExponent_pos)

namespace TrackE

theorem H6Hyp.same {d d' : LieTypeIndex} {n k : ℕ} (h : H6Hyp d d' n k) :
    d'.fieldExponent * J1 d' = d.fieldExponent * J1 d ∧ 2 * lieN d' = n * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * lieN d ∧ ¬ d.characteristic ∣ k := by
  obtain ⟨hd, hd', hch, hk, hdiv, hcon, hU⟩ := h
  obtain ⟨hst, ht, hc, hJ, hN, hM⟩ := InH.basic hd
  obtain ⟨⟨s, hs, hs1, hs2⟩, -, h3⟩ := h_primes d n hd
  refine same_top hst ht hc (by rw [hJ, hN]; ring) (by have := hd.1; omega) hd' hch hk hdiv
    (by rw [hM]; exact hcon) ⟨s, hs, (h3 s ⟨hs, .inl hs2⟩).2.1, hU s hs hs2, ?_⟩
  rw [hs1, hJ]; ring

/-- The index test for `PSp_{2n}(q)`, `Ω_{2n+1}(q)`. -/
theorem InH.orders {d : LieTypeIndex} {n r : ℕ} (h : InH d n) (hr : r.Prime)
    (hrp : r ≠ d.characteristic) (hd : r ∣ lieOrder d) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ orderOf (d.characteristic : ZMod r) ∣ d.fieldExponent * (2 * i) := by
  obtain ⟨hR, hq, -⟩ := fam_facts (InH.fam h)
  have h1 : r ∣ d.fieldOrder ^ n ^ 2 * ∏ i ∈ Icc 1 n, (d.fieldOrder ^ (2 * i) - 1) := by
    rw [← fam_order (InH.fam h)]; exact hd.mul_right 2
  rcases hr.dvd_mul.1 h1 with h1 | h1
  · rw [hq, ← pow_mul] at h1
    exact absurd ((Nat.prime_dvd_prime_iff_eq hr hR.prime).1 (hr.dvd_of_dvd_pow h1)) hrp
  · obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h1
    rw [mem_Icc] at hi
    exact ⟨i, hi.1, hi.2, em hR.prime.pos (hq ▸ h2)⟩

theorem sandwich {a b t : ℕ} (h : a = b) {J i : ℕ} (hb : b = J * i) (h1 : J * t < a)
    (h2 : a < J * (t + 1)) : False := by
  rw [h, hb] at h1 h2
  have := Nat.lt_of_mul_lt_mul_left h1
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- From `m e k = J i`, `i ≤ m`, `J < 2e`: `k = 1`. -/
theorem k_one {m e k J i : ℕ} (h : m * e * k = J * i) (hJ : 0 < J) (hi : 1 ≤ i) (him : i ≤ m)
    (he : J < 2 * e) : m * e = J * i := by
  have h1 : k ≠ 0 := by
    rintro rfl
    have := Nat.mul_pos hJ hi; omega
  have h2 : k < 2 := by
    by_contra h2
    have h3 : m * e * 2 ≤ m * e * k := Nat.mul_le_mul_left _ (by omega)
    have h4 : J * i ≤ J * m := Nat.mul_le_mul_left _ him
    have h5 : m * J < m * (2 * e) := Nat.mul_lt_mul_of_pos_left he (by omega)
    nlinarith
  obtain rfl : k = 1 := by omega
  simpa using h

theorem Row.e_lt {d' : LieTypeIndex} {c J e : ℕ} (h : Row d' c J e) (hc : 3 ≤ c) :
    0 < J ∧ J < 2 * e := by
  cases h <;> constructor <;> omega

/-- The table of Step 6 (d). -/
theorem Row.h {d' : LieTypeIndex} {n J e i : ℕ} (h : Row d' n J e) (hn : 4 ≤ n)
    (h1 : n * e = J * i) : ∃ q', d' = .B n q' ∨ d' = .C n q' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  cases h with
  | B q h => exact ⟨q, h⟩
  | A q h => exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
  | Ue =>
    rw [show 4 * (m + 4) - 2 = 4 * m + 14 by omega] at h1
    exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
  | Uo =>
    rw [show 4 * (m + 4) - 2 = 4 * m + 14 by omega, show 4 * (m + 4) - 6 = 4 * m + 10 by omega] at h1
    exact (sandwich rfl h1 (t := m + 2) (by nlinarith) (by nlinarith)).elim
  | D q _ h =>
    rw [show 2 * (m + 4) - 2 = 2 * m + 6 by omega, show 2 * (m + 4) - 4 = 2 * m + 4 by omega] at h1
    exact (sandwich rfl h1 (t := m + 2) (by nlinarith) (by nlinarith)).elim
  | twistedD q h => exact (sandwich rfl h1 (t := m + 3) (by nlinarith) (by nlinarith)).elim
  | F4 h => omega
  | twistedE6 h => omega
  | E6 h => omega
  | E7 h => omega
  | E8 h => omega

end TrackE

theorem h_6bc : H_6bc := by
  intro d d' n k h
  obtain ⟨h1, -, h2, h3⟩ := H6Hyp.same h
  obtain ⟨hst, ht, hc, hJ, hN, hM⟩ := InH.basic h.1
  have hc2 : d'.characteristic ≠ 2 := by rw [h.2.2.1]; exact hc
  have ht' : d' ≠ .tits := by rintro rfl; simp at hc2
  exact ⟨by rw [topOne_top _ hc2, h1, hJ]; ring, by rw [topM_eq _ ht', h2, hN], h3⟩

theorem h_6 : H_6 := by
  intro d d' n k h
  obtain ⟨hE, hc, -, -⟩ := H6Hyp.same h
  obtain ⟨hd, hd', hch, hk, hdiv, -, -⟩ := h
  obtain ⟨hst, ht, hc2', hJ, hN, hM⟩ := InH.basic hd
  have hn := hd.1
  obtain ⟨e, hR, r, hr, hrp, hrT, hro⟩ := exists_row d' hd' (by rw [hch]; exact hc2') (by omega) hc
  rw [hch] at hrp hro
  obtain ⟨i, h1, h2, h3⟩ := InH.orders hd hr hrp (hrT.trans ((dvd_mul_right _ _).trans hdiv))
  rw [hro] at h3
  rw [hJ] at hE
  obtain ⟨k', hk'⟩ := index_test hE d.fieldExponent_pos (by omega) h3
  obtain ⟨hJ0, hJe⟩ := Row.e_lt hR (by omega)
  obtain ⟨q', h4⟩ := Row.h hR hn (k_one (k := k') (by nlinarith) hJ0 h1 h2 hJe)
  obtain ⟨-, q, hq, h5⟩ := hd
  have hqq : q' = q := by
    refine PrimePower.ext ?_ ?_
    · rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> exact hch
    · refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) ?_
      rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> exact hE
  subst hqq
  rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl
  · exact .inr ⟨n, q', .inr ⟨rfl, rfl⟩⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨n, q', .inl ⟨rfl, rfl⟩⟩

end Kourovka.Blueprint
