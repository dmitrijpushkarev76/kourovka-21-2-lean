import KourovkaLean.TrackD.CSixA

/-!
# TEXT C, 6B: `S = PSU(n,q)`, and `C_6`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- (o) of the source: the orders of `p` modulo the primes dividing `|PSU(n+1,q)|`. -/
theorem c6_ordU {n r : ℕ} {q : PrimePower} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ q.p)
    (h : r ∣ inndiagOrder (.twistedA n q)) :
    ∃ i, 2 ≤ i ∧ i ≤ n + 1 ∧ ((Even i ∧ orderOf (q.p : ZMod r) ∣ q.exponent * i) ∨
      (i % 2 = 1 ∧ orderOf (q.p : ZMod r) ∣ q.exponent * (2 * i) ∧
        ¬ orderOf (q.p : ZMod r) ∣ q.exponent * i)) := by
  simp only [inndiagOrder] at h
  have h0 : ¬ r ∣ q.card ^ (n * (n + 1) / 2) := fun h2 ↦
    hrp ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow
      (pp_card q ▸ h2))))
  obtain ⟨i, hi, h1⟩ := (hr.prime.dvd_finsetProd_iff _).1 ((hr.dvd_mul.1 h).resolve_left h0)
  rw [mem_Icc] at hi
  refine ⟨i, hi.1, hi.2, ?_⟩
  unfold twistedFactor at h1
  split_ifs at h1 with he
  · exact .inl ⟨he, em q.prime_p.pos (pp_card q ▸ h1)⟩
  · refine .inr ⟨by rw [Nat.even_iff] at he; omega, ep (pp_card q ▸ h1), fun h2 ↦ ?_⟩
    have h3 := dm (i := i) q.prime_p.pos h2
    rw [← pp_card q] at h3
    have h4 : 1 ≤ q.card ^ i := Nat.one_le_pow _ _ (by have := two_le_card q; omega)
    have h5 := (Nat.dvd_sub h1 h3)
    rw [show q.card ^ i + 1 - (q.card ^ i - 1) = 2 by omega] at h5
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h5)

/-- 6B. -/
theorem c6_U {d' : LieTypeIndex} {n k : ℕ} {q : PrimePower} (h : C6Hyp (.twistedA n q) d' k) :
    d' = .twistedA n q := by
  obtain ⟨hE, hc, -, -⟩ := c62_basic h
  obtain ⟨hd, hd', hch, hk, hdiv, -, -⟩ := h
  obtain ⟨n₁, q₁, hn, hq, hA⟩ := InC.typeA hd
  obtain ⟨rfl, rfl⟩ : n = n₁ ∧ q = q₁ := by
    rcases hA with h | h
    · simp at h
    · simpa using h
  have hdst := hA.standard (by omega)
  simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA] at hE hch
  -- `c` and `j`
  obtain ⟨c, j, hU, hJd, hcd⟩ : ∃ c j, UCase n c j ∧ J1 (.twistedA n q) = 2 * j ∧
      cS (.twistedA n q) = c := by
    simp only [J1, cS, UCase]
    split_ifs with he
    · obtain ⟨m, rfl⟩ := he
      exact ⟨m, 2 * m + 1, .inl ⟨by ring, rfl, by omega⟩, by ring, by omega⟩
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 he
      exact ⟨m + 1, 2 * m + 1, .inr ⟨by omega, by omega, by omega⟩, rfl, by omega⟩
  rw [hJd] at hE
  rw [hcd] at hc
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hq
  have a0 := d'.fieldExponent_pos
  have f0 := q.exponent_pos
  have hTS : lieOrder d' ∣ lieOrder (.twistedA n q) := (dvd_mul_right _ _).trans hdiv
  have same : ∀ q' : PrimePower, q'.p = q.p → q'.exponent = q.exponent → q' = q := fun q' h1 h2 ↦
    PrimePower.ext h1 h2
  -- the conditions given by one exponent `e` of `T`
  have fin0 : ∀ e, 3 ≤ d'.fieldExponent * e →
      (¬ d'.fieldExponent * e ∣ d'.fieldExponent * 2 ∨ diagNumber d' ∣ 12) →
      (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = d'.fieldExponent * e → r ∣ inndiagOrder d') →
      ∃ i k, 1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2 * c ∧ 2 * j * e * k = J1 d' * i) ∨
        (i % 2 = 1 ∧ i ≤ j ∧ 2 * j * e * k = J1 d' * (2 * i) ∧ ∀ k', 2 * j * e * k' ≠ J1 d' * i)) := by
    intro e he hcond hm
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime' d' hd' hc2 he hcond (by rw [hch]; exact hm)
    rw [hch] at hrp hro
    have hr5 := five_le hr (x := (q.p : ZMod r)) (by omega)
    obtain ⟨i, h3, h4, h5⟩ := c6_ordU hr (by omega) hrp
      (by rw [← order_mul_diag _ hdst]; exact (hrT.trans hTS).mul_right _)
    rw [hro] at h5
    have hx : J1 d' * (d'.fieldExponent * e) = 2 * j * e * q.exponent := by
      calc J1 d' * (d'.fieldExponent * e) = d'.fieldExponent * J1 d' * e := by ring
        _ = _ := by rw [hE]; ring
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
    · obtain ⟨k, hk⟩ := ratio hx f0 (z := i) (by rw [mul_comm i]; exact h6)
      refine ⟨i, k, by omega, .inl ⟨Nat.even_iff.1 h5, ?_, hk⟩⟩
      rw [Nat.even_iff] at h5; unfold UCase at hU; omega
    · obtain ⟨k, hk⟩ := ratio hx f0 (z := 2 * i) (by rw [mul_comm (2 * i)]; exact h6)
      refine ⟨i, k, by omega, .inr ⟨h5, by unfold UCase at hU; omega, hk, fun k' hk' ↦ h7 ⟨k', ?_⟩⟩⟩
      have hJ0 : 0 < J1 d' := by
        by_contra h0
        have h0 : J1 d' = 0 := by omega
        rw [h0, mul_zero] at hE
        have := Nat.mul_pos f0 (show 0 < 2 * j by unfold UCase at hU; omega)
        omega
      refine Nat.eq_of_mul_eq_mul_left hJ0 ?_
      calc J1 d' * (q.exponent * i) = J1 d' * i * q.exponent := by ring
        _ = 2 * j * e * q.exponent * k' := by rw [← hk']; ring
        _ = _ := by rw [← hx]; ring
  have fin : ∀ e, 3 ≤ e →
      (∀ r : ℕ, r.Prime → orderOf (q.p : ZMod r) = d'.fieldExponent * e → r ∣ inndiagOrder d') →
      ∃ i k, 1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2 * c ∧ 2 * j * e * k = J1 d' * i) ∨
        (i % 2 = 1 ∧ i ≤ j ∧ 2 * j * e * k = J1 d' * (2 * i) ∧ ∀ k', 2 * j * e * k' ≠ J1 d' * i)) :=
    fun e he hm ↦ fin0 e (c6_j3 a0 he) (.inl (c6_nd a0 he)) hm
  have odd : ∀ m, ¬ Even (2 * m + 1) := fun m h ↦ by rw [Nat.even_iff] at h; omega
  have hU' := hU
  have hr' := (LieTypeIndex.inStandardRange_iff _).1 hd'
  cases d' with
  | A l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    have hl : l = c := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
      exact Nat.eq_of_mul_eq_mul_right (by omega) hc
    subst hl
    have hl2 : 2 ≤ l := by unfold UCase at hU; omega
    obtain ⟨i, k, h1, h2⟩ := fin0 l (by
      rcases hl2.eq_or_lt with h | h
      · subst h
        have : j = 5 := by unfold UCase at hU; omega
        subst this; omega
      · exact c6_j3 a0 h) (by
      rcases hl2.eq_or_lt with h | h
      · subst h
        exact .inr ((Nat.gcd_dvd_left _ _).trans (by norm_num))
      · exact .inl (c6_nd a0 h)) fun r hr hro ↦
      (mem_prod (i := l) (mem_Icc.2 ⟨by omega, by omega⟩) (c6_hmi q' _ r hch hro)).mul_left _
    rcases h2 with ⟨-, h2, h3⟩ | ⟨-, h2, h3, -⟩
    · exact n6u_A_even hU h1 h2 h3
    · exact n6u_A_odd hU h1 h2 h3
  | twistedA l q' =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
      at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
    by_cases hl : Even l
    · rw [if_pos hl] at hc hE
      simp only [if_pos hl] at fin
      have hl2 : l = 2 * c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hc]; ring)
      subst hl2
      rcases hU with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h1, same q' hch (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * j)
          (by rw [← hE, h2]; ring))]
      · exfalso
        obtain ⟨i, k, h4, h5⟩ := fin (2 * (2 * c - 1)) (by omega) fun r hr hro ↦
          (mem_prod (i := 2 * c - 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by
            rw [twistedFactor, if_neg (by
              have := odd (c - 1); rwa [show 2 * (c - 1) + 1 = 2 * c - 1 by omega] at this)]
            exact c6_hpi q' _ r hch hr (by omega) hro)).mul_left _
        rw [h2] at h5
        rcases h5 with ⟨-, h5, h6⟩ | ⟨-, h5, h6, -⟩
        · exact (n6u_Ue h3 h4).1 h5 h6
        · exact (n6u_Ue h3 h4).2 h5 h6
    · rw [if_neg hl] at hc hE
      simp only [if_neg hl] at fin
      have hl2 : l + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hc]; ring)
      obtain rfl : l = 2 * c - 1 := by omega
      rcases hU with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exfalso
        rcases h3.eq_or_lt with h4 | h4
        · subst h4
          subst h2
          obtain ⟨i, k, h4, h5⟩ := fin 4 (by omega) fun r hr hro ↦
            (mem_prod (i := 4) (mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by
              rw [twistedFactor, if_pos (by decide)]
              exact c6_hmi q' _ r hch hro)).mul_left _
          rcases h5 with ⟨-, h5, h6⟩ | ⟨-, h5, h6, -⟩ <;> omega
        · obtain ⟨i, k, h4', h5⟩ := fin (2 * (2 * c - 1 - 2)) (by omega) fun r hr hro ↦
            (mem_prod (i := 2 * c - 1 - 2) (mem_Icc.2 ⟨by omega, by omega⟩) (by
              rw [twistedFactor, if_neg (by
                have := odd (c - 2); rwa [show 2 * (c - 2) + 1 = 2 * c - 1 - 2 by omega] at this)]
              exact c6_hpi q' _ r hch hr (by omega) hro)).mul_left _
          rw [h2] at h5
          rcases h5 with ⟨-, h5, h6⟩ | ⟨-, h5, h6, -⟩
          · exact (n6u_Uo h4 h4').1 h5 h6
          · exact (n6u_Uo h4 h4').2 h5 h6
      · rw [h1, same q' hch (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * j) (by rw [← hE, h2]))]
  | B l q' | C l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
    have hl : l = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    subst hl
    have hl2 : 2 ≤ l := by unfold UCase at hU; omega
    rcases hl2.eq_or_lt with h | h
    · subst h
      have hj : j = 5 := by unfold UCase at hU; omega
      subst hj
      obtain ⟨i, k, h1, h2⟩ := fin0 2 (by omega)
        (.inr ((Nat.gcd_dvd_left _ _).trans (by norm_num))) fun r hr hro ↦
        (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 1) (mem_Icc.2 ⟨by norm_num, by norm_num⟩)
          (c6_hmi q' _ r hch hro)).mul_left _
      rcases h2 with ⟨-, h2, h3⟩ | ⟨h0, h2, h3, h4⟩
      · omega
      · have := h4 1; omega
    · obtain ⟨i, k, h1, h2⟩ := fin (2 * (l - 1)) (by omega) fun r hr hro ↦
        (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
          (c6_hmi q' _ r hch hro)).mul_left _
      rcases h2 with ⟨-, h2, h3⟩ | ⟨-, h2, h3, -⟩
      · exact n6u_B_even hU h h1 h2 h3
      · exact n6u_B_odd hU h h1 h2 h3
  | D l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1, lieN] at *
    have hl : l = c := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hc, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    subst hl
    obtain ⟨i, k, h1, h2⟩ := fin (2 * (l - 2)) (by omega) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 2) (mem_Icc.2 ⟨by omega, by omega⟩)
        (c6_hmi q' _ r hch hro)).mul_left _
    rcases h2 with ⟨-, h2, h3⟩ | ⟨h0, h2, h3, -⟩
    · exact n6u_D_even hU hr' h1 h2 h3
    · exact n6u_D_odd hU hr' h0 h2 h3
  | twistedD l q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
      at *
    have hl : l - 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    obtain rfl : l = c + 1 := by omega
    obtain ⟨i, k, h1, h2⟩ := fin (2 * c) (by omega) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := c) (mem_Icc.2 ⟨by omega, by omega⟩)
        (c6_hmi q' _ r hch hro)).mul_left _
    rcases h2 with ⟨-, h2, h3⟩ | ⟨-, h2, h3, -⟩
    · exact n6u_A_even hU h1 h2 (k := k) (Nat.eq_of_mul_eq_mul_left two_pos (by linarith))
    · exact n6u_A_odd hU h1 h2 (k := k) (Nat.eq_of_mul_eq_mul_left two_pos (by linarith))
  | F4 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, J1, lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 8 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : c = 4 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | E6 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, J1, lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 9 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : c = 6 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | E7 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, J1, lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 14 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : c = 7 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | E8 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, J1, lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 24 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : c = 8 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | twistedE6 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1, lieN]
      at *
    obtain ⟨i, k, h1, h2⟩ := fin 12 (by norm_num) fun r hr hro ↦
      ((c6_hmi q' _ r hch hro).mul_left _).mul_left _
    obtain rfl : c = 4 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | G2 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, J1, lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 3 (by norm_num) fun r hr hro ↦ by
      have h3 := c6_hmi q' 6 r hch
      have h4 := em (p := q'.p) (h := q'.exponent) (i := 3) (r := r) q'.prime_p.pos
      refine ((?_ : r ∣ q'.card ^ 6 - 1).mul_left _).mul_left _
      rw [pp_card q']
      exact dm q'.prime_p.pos (by rw [hch, hro]; exact ⟨2, by ring⟩)
    obtain rfl : c = 2 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, h⟩
    · rcases h2 with ⟨-, h2, h3⟩ | ⟨h0, h2, h3, h4⟩
      · omega
      · have := h4 1; omega
    · omega
  | trialityD4 q' =>
    exfalso
    simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, J1,
      lieN] at *
    obtain ⟨i, k, h1, h2⟩ := fin 6 (by norm_num) fun r hr hro ↦
      (((c6_hmi q' _ r hch hro).mul_left _).mul_right _).mul_left _
    obtain rfl : c = 2 := by omega
    rcases hU with ⟨-, rfl, -⟩ | ⟨-, rfl, h⟩
    · rcases h2 with ⟨-, h2, h3⟩ | ⟨h0, h2, h3, h4⟩
      · omega
      · have := h4 1; omega
    · omega
  | reeG2 m => simp only [J1, lieN] at hc; unfold UCase at hU; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

theorem c_6 : C_6 := by
  intro d d' k h
  obtain ⟨n, q, hn, hq, hA⟩ := InC.typeA h.1
  rcases hA with rfl | rfl
  · rcases c6_A h with h1 | ⟨v, h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨n, q, v, rfl, h1, h2⟩
  · exact .inl (c6_U h)

end Kourovka.Blueprint.TD
