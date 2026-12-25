import KourovkaLean.TrackD.CNum

/-!
# TEXT C, 5.3 (iii), (iv): lemmas for `C_53` (proved in `CExc.lean`)

The inequality `(*)` of the source for the orders `lieOrder d`, `lieOut d`, from `Item3.textC_5`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open Item3 (pPart StarFails)
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem pPart_eq_rPart {p : ℕ} (hp : p.Prime) (z : ℤ) : pPart p z = rPart p z.natAbs := by
  rw [pPart, rPart, padicValInt, ← Nat.factorization_def _ hp]

theorem le_rPart {p e m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ^ e ∣ m) : p ^ e ≤ rPart p m :=
  Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hm).1 h)

/-- The part of `|T||Out T|` at `p` divides that of the order polynomial times the field and graph
numbers. -/
theorem c53_dvd {d : LieTypeIndex} (hd : d.InStandardRange) {p e w N M a g j : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hin : inndiagOrder d = w ^ N * M) (hpw : ¬ p ∣ w)
    (hfg : fieldNumber d * graphNumber d ∣ 2 ^ j * (a * g))
    (h : p ^ e ∣ lieOrder d * lieOut d) : p ^ e ∣ M * (a * g) := by
  have h1 : lieOrder d * lieOut d = w ^ N * (M * (fieldNumber d * graphNumber d)) := by
    rw [lieOut, ← mul_assoc, ← mul_assoc, order_mul_diag d hd, hin]; ring
  have c1 : Nat.Coprime (p ^ e) (w ^ N) :=
    Nat.Coprime.pow _ _ (hp.coprime_iff_not_dvd.2 hpw)
  have c2 : Nat.Coprime (p ^ e) (2 ^ j) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h2 := c1.dvd_of_dvd_mul_left (h1 ▸ h)
  refine c2.dvd_of_dvd_mul_left ((h2.trans (Nat.mul_dvd_mul_left _ hfg)).trans (dvd_of_eq ?_))
  ring

theorem c53_core {d : LieTypeIndex} (hd : d.InStandardRange) {p e w N a g' j Dn : ℕ} {R : ℤ}
    {B g dT c D : ℝ} (star : StarFails (12 / 5) D w B g dT c) (hD : D = Dn) (hw : 2 ≤ w)
    (hin : inndiagOrder d = w ^ N * R.natAbs) (hp : p.Prime) (hp2 : p ≠ 2) (hpw : ¬ p ∣ w)
    (hB : (pPart p R : ℝ) ≤ B) (ha : 1 ≤ a) (haw : 2 ^ a ≤ w)
    (hfg : fieldNumber d * graphNumber d ∣ 2 ^ j * (a * g')) (hg0 : 1 ≤ g') (hg : (g' : ℝ) ≤ g)
    (hdT : (diagNumber d : ℝ) ≤ dT) (hc : 0 < c)
    (hlow : c * (w : ℝ) ^ Dn ≤ (inndiagOrder d : ℕ))
    (h : p ^ e ∣ lieOrder d * lieOut d) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ) := by
  have h1 := c53_dvd hd hp hp2 hin hpw hfg h
  have hT0 := order_pos d hd
  have hdg := diag_pos d
  have hR0 : R.natAbs ≠ 0 := by
    intro h0
    have := order_mul_diag d hd
    rw [hin, h0, mul_zero] at this
    exact (Nat.mul_pos hT0 hdg).ne' this
  have hag : a * g' ≠ 0 := (Nat.mul_pos ha hg0).ne'
  have h2 : p ^ e ≤ pPart p R * (a * g') := by
    refine (le_rPart hp (Nat.mul_ne_zero hR0 hag) h1).trans ?_
    rw [rPart_mul hR0 hag, pPart_eq_rPart hp]
    exact Nat.mul_le_mul_left _ (rPart_le hag)
  have hBp : 0 < (pPart p R : ℝ) := by
    rw [pPart_eq_rPart hp]; exact_mod_cast rPart_pos hp _
  have hB0 := hBp.trans_le hB
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hg1 : (0 : ℝ) < g' := by exact_mod_cast hg0
  have hP : ((p ^ e : ℕ) : ℝ) ≤ B * a * g := by
    calc ((p ^ e : ℕ) : ℝ) ≤ (pPart p R : ℝ) * (a * g') := by exact_mod_cast h2
      _ ≤ B * (a * g) := by gcongr
      _ = _ := by ring
  have hd0 : (0 : ℝ) < dT := (by exact_mod_cast hdg : (0 : ℝ) < diagNumber d).trans_le hdT
  by_contra hlt
  push Not at hlt
  have hw0 : (0 : ℝ) < w := by positivity
  have key := Item3.starDerivation (12 / 5) D w B a g dT c (lieOrder d) ((p ^ e : ℕ) : ℝ)
    (by norm_num) hw0 hB0 ha0 (hg1.trans_le hg) hd0 hc (by exact_mod_cast pow_pos hp.pos e) (by
      rw [div_le_iff₀ hd0, hD, Real.rpow_natCast]
      calc c * (w : ℝ) ^ Dn ≤ ((lieOrder d * diagNumber d : ℕ) : ℝ) := by
            rw [order_mul_diag d hd]; exact hlow
        _ = (lieOrder d : ℝ) * diagNumber d := by push_cast; ring
        _ ≤ _ := by gcongr) (by convert hlt using 2; norm_num) hP
  have hlog : Real.log a ≤ Real.log (Real.logb 2 w) := by
    refine Real.log_le_log ha0 ?_
    rw [Real.le_logb_iff_rpow_le (by norm_num) hw0, Real.rpow_natCast]
    exact_mod_cast haw
  unfold StarFails at star
  nlinarith

theorem c53_low {w N : ℕ} (hw : 2 ≤ w) (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ i ∈ S, 2 ≤ i)
    (hf : ∀ i ∈ S, f i = w ^ i - 1 ∨ f i = w ^ i + 1) :
    0.577 * (w : ℝ) ^ (N + ∑ i ∈ S, i) ≤ ((w ^ N * ∏ i ∈ S, f i : ℕ) : ℝ) := by
  have h1 := Item3.productBound w N S (fun i ↦ if f i = w ^ i - 1 then 1 else -1) hw hS
    (fun i ↦ by split_ifs <;> simp)
  refine h1.trans (le_of_eq ?_)
  push_cast
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  have h2 : 1 ≤ w ^ i := Nat.one_le_pow _ _ (by omega)
  split_ifs with h
  · rw [h, Nat.cast_sub h2]; push_cast; ring
  · rw [(hf i hi).resolve_left h]; push_cast; ring

theorem two_pow_exp (q : PrimePower) : 2 ^ q.exponent ≤ q.card := by
  rw [q.card_def]; exact Nat.pow_le_pow_left q.prime_p.two_le _

theorem p_not_dvd_card {q : PrimePower} {p : ℕ} (hp : p.Prime) (h : p ≠ q.p) : ¬ p ∣ q.card := by
  rw [q.card_def]; intro h1
  exact h ((Nat.prime_dvd_prime_iff_eq hp q.prime_p).1 (hp.dvd_of_dvd_pow h1))

theorem natAbs_prod_eq (s : Finset ℕ) (f : ℕ → ℤ) : (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
  map_prod Int.natAbsHom f s

/-- `w ≥ 3` or `w = 2`. -/
theorem card_cases (q : PrimePower) : 3 ≤ q.card ∨ (q.card = 2 ∧ q.exponent = 1) := by
  have h1 := two_le_card q
  rcases Nat.lt_or_ge q.card 3 with h | h
  · right
    have h2 : q.card = 2 := by omega
    refine ⟨h2, ?_⟩
    have h3 := two_pow_exp q
    have h4 := q.exponent_pos
    rw [h2] at h3
    have := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 (h3.trans (pow_one 2).ge)
    omega
  · exact .inl h

/-- Types `A`, `²A`, rank at least 3. -/
theorem c53_A {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (hn : 3 ≤ n) (h : TypeA d n q) {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : p ≠ d.characteristic) (he : 10 ≤ e)
    (hdv : p ^ e ∣ lieOrder d * lieOut d) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ) := by
  obtain ⟨-, -, -, rows, -, -, -, -, -, -, -, bA, -, -, dS, -, -, -, -, sm, -, -⟩ := Item3.textC_5
  obtain ⟨rA2, -, -, -, -, -, -, -, rA3, rA, -, -⟩ := rows
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hd := h.standard hn
  have hw := two_le_card q
  have hpw : ¬ p ∣ q.card := p_not_dvd_card hp (b2 ▸ hpc)
  have hin : inndiagOrder d = q.card ^ (n * (n + 1) / 2) *
      (∏ i ∈ Icc 2 (n + 1), (ordBase d ^ i - 1)).natAbs := by
    rw [natAbs_prod_eq]; exact inndiag_Q h
  have hfac : ∀ i, (ordBase d ^ i - 1).natAbs = q.card ^ i - 1 ∨
      (ordBase d ^ i - 1).natAbs = q.card ^ i + 1 := fun i ↦ by
    rcases b0 with b | b <;> rw [b]
    · exact .inl (natAbs_pow_sub (by omega) i)
    · rw [natAbs_neg_pow_sub (by omega) i, twistedFactor]; split_ifs <;> simp
  have hlow : 0.577 * (q.card : ℝ) ^ (n * (n + 2)) ≤ (inndiagOrder d : ℕ) := by
    rw [hin, natAbs_prod_eq, ← dS.1 n]
    exact c53_low hw _ _ (fun i hi ↦ (mem_Icc.1 hi).1) fun i _ ↦ hfac i
  have hfg : fieldNumber d * graphNumber d ∣ 2 ^ 1 * (q.exponent * 1) := by
    rcases h with rfl | rfl
    · simp only [fieldNumber, graphNumber, if_neg (show n ≠ 1 by omega)]
      exact dvd_of_eq (by ring)
    · simp only [fieldNumber, graphNumber]; exact dvd_of_eq (by ring)
  obtain ⟨hB, hB3⟩ := bA p q.card n (ordBase d) hp hp2 hw hpw b0 (by omega)
  have hdn : diagNumber d ≤ n + 1 := by
    rw [diag_Q h]; exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  -- the small groups
  have small : q.card = 2 → n < 5 → False := by
    intro hq h5
    have h1 := c53_dvd hd hp hp2 hin hpw hfg hdv
    have he1 : q.exponent = 1 := by rcases card_cases q with h | h <;> omega
    rw [he1, mul_one, mul_one, natAbs_prod_eq] at h1
    set M := ∏ i ∈ Icc 2 (n + 1), (ordBase d ^ i - 1).natAbs with hM
    have hM2 : ∃ N ∈ [(2 : ℤ) ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1),
      2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1) * (2 ^ 5 - 1),
      2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1),
      2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1) * (2 ^ 5 + 1)], M ∣ N.natAbs ∧ N.natAbs ≠ 0 := by
      have hn' : n = 3 ∨ n = 4 := by omega
      rw [hq] at b0
      rcases hn' with rfl | rfl <;> rcases b0 with b | b <;> rw [hM, b]
      · exact ⟨2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1), by simp, by decide, by norm_num⟩
      · exact ⟨2 ^ 6 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1), by simp, by decide, by norm_num⟩
      · exact ⟨2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 - 1) * (2 ^ 4 - 1) * (2 ^ 5 - 1), by simp, by decide,
          by norm_num⟩
      · exact ⟨2 ^ 10 * (2 ^ 2 - 1) * (2 ^ 3 + 1) * (2 ^ 4 - 1) * (2 ^ 5 + 1), by simp, by decide,
          by norm_num⟩
    obtain ⟨N, hN, hMN, hN0⟩ := hM2
    have h2 := sm N hN p hp hp2
    rw [pPart_eq_rPart hp] at h2
    have h3 := (le_rPart hp hN0 (h1.trans hMN)).trans h2
    have h4 : 3 ^ 10 ≤ p ^ e := (Nat.pow_le_pow_left (by have := hp.two_le; omega) 10).trans
      (Nat.pow_le_pow_right hp.pos he)
    norm_num at h4 h3; omega
  have nnpos : (1 : ℕ) ≤ 1 := le_rfl
  rcases card_cases q with h3 | ⟨h2, -⟩
  · rcases Nat.lt_or_ge n 4 with h4 | h4
    · obtain rfl : n = 3 := by omega
      refine c53_core hd (rA3 q.card h3) (Dn := 15) (by norm_num) hw hin hp hp2 hpw ?_ q.exponent_pos
        (two_pow_exp q) hfg le_rfl (by norm_num) (by exact_mod_cast hdn) (by norm_num)
        (by simpa using hlow) hdv
      have := hB3 rfl
      calc (pPart p (∏ i ∈ Icc 2 (3 + 1), (ordBase d ^ i - 1)) : ℝ)
          ≤ (((q.card + 1) ^ 3 * 3 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
    · refine c53_core hd (rA q.card n h3 h4) (Dn := n * (n + 2)) (by push_cast; ring) hw hin hp hp2
        hpw ?_ q.exponent_pos (two_pow_exp q) hfg le_rfl (by norm_num) (by exact_mod_cast hdn)
        (by norm_num) hlow hdv
      rw [Real.rpow_natCast]; exact hB
  · have h5 : 5 ≤ n := by by_contra h5; exact small h2 (by omega)
    have h6 : diagNumber d ≤ 3 := by
      rw [diag_Q h]
      have h7 : (ordBase d - 1).natAbs ∣ 3 ∧ 0 < (ordBase d - 1).natAbs := by
        rw [h2] at b0; rcases b0 with b | b <;> rw [b] <;> norm_num
      exact (Nat.le_of_dvd h7.2 (Nat.gcd_dvd_right _ _)).trans (Nat.le_of_dvd (by norm_num) h7.1)
    have h7 := rA2 n h5
    refine c53_core hd (w := q.card) (D := n * (n + 2)) (B := 3 ^ (n : ℝ) * 3 ^ (n / 2 : ℝ)) (g := 1)
      (dT := 3) (c := 0.577) (by rw [h2]; exact_mod_cast h7) (Dn := n * (n + 2)) (by push_cast; ring)
      hw hin hp hp2 hpw ?_ q.exponent_pos (two_pow_exp q) hfg le_rfl (by norm_num)
      (by exact_mod_cast h6) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]
    refine hB.trans (le_of_eq ?_)
    rw [h2]; norm_num

theorem sum_two_mul_image (n : ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ Icc 1 n, f (2 * i) = ∏ j ∈ (Icc 1 n).image (2 * ·), f j := by
  rw [prod_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h]

/-- Types `B`, `C`. -/
theorem c53_BC {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (hd : d.InStandardRange)
    (h : d = .B n q ∨ d = .C n q) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : p ≠ d.characteristic) (hdv : p ^ e ∣ lieOrder d * lieOut d) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ) := by
  obtain ⟨-, -, -, rows, -, -, -, -, -, -, -, -, bB, -, dS, -, -, -, -, -, -, -⟩ := Item3.textC_5
  obtain ⟨-, rB2, -, -, -, rB, -, r2, -, -, -, -⟩ := rows
  have hw := two_le_card q
  have hpq : p ≠ q.p := by rcases h with rfl | rfl <;> simpa using hpc
  have hpw := p_not_dvd_card hp hpq
  have hdg : diagNumber d = Nat.gcd 2 (q.card - 1) := by rcases h with rfl | rfl <;> rfl
  have hnn : 2 ≤ n ∧ ¬ (n = 2 ∧ q.card = 2) := by
    rw [LieTypeIndex.inStandardRange_iff] at hd
    rcases h with rfl | rfl
    · exact hd
    · have : 3 ≤ n := hd.1
      exact ⟨by omega, by omega⟩
  obtain ⟨hn, hn2⟩ := hnn
  have hcast : ∀ i, ((q.card : ℤ) ^ (2 * i) - 1).natAbs = q.card ^ (2 * i) - 1 := fun i ↦
    natAbs_pow_sub (by omega) _
  have hin : inndiagOrder d = q.card ^ n ^ 2 *
      (∏ i ∈ Icc 1 n, ((q.card : ℤ) ^ (2 * i) - 1)).natAbs := by
    rw [natAbs_prod_eq, prod_congr rfl fun i _ ↦ hcast i]
    rcases h with rfl | rfl <;> rfl
  have hlow : 0.577 * (q.card : ℝ) ^ (n * (2 * n + 1)) ≤ (inndiagOrder d : ℕ) := by
    have h1 := c53_low (N := n ^ 2) hw ((Icc 1 n).image (2 * ·)) (fun j ↦ q.card ^ j - 1)
      (fun j hj ↦ by obtain ⟨i, hi, rfl⟩ := mem_image.1 hj; rw [mem_Icc] at hi; omega)
      (fun _ _ ↦ .inl rfl)
    rw [sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h,
      ← sum_two_mul_image n fun j ↦ q.card ^ j - 1] at h1
    have h2 := dS.2.1 n
    rw [show n * (2 * n) / 2 = n ^ 2 by rw [show n * (2 * n) = n ^ 2 * 2 by ring]; simp] at h2
    rw [h2] at h1
    rw [hin, natAbs_prod_eq, prod_congr rfl fun i _ ↦ hcast i]
    exact h1
  have hfg : fieldNumber d * graphNumber d ∣ 2 ^ 1 * (q.exponent * 1) := by
    rcases h with rfl | rfl
    · simp only [fieldNumber, graphNumber]
      split_ifs
      · exact dvd_of_eq (by ring)
      · exact ⟨2, by ring⟩
    · simp only [fieldNumber, graphNumber]; exact ⟨2, by ring⟩
  have hd2 : diagNumber d ≤ 2 := by
    rw [hdg]; exact Nat.le_of_dvd two_pos (Nat.gcd_dvd_left _ _)
  have hd2' : (diagNumber d : ℝ) ≤ 2 := by exact_mod_cast hd2
  obtain ⟨hB, hB2⟩ := bB p q.card n hp hp2 hw hpw hn
  rcases card_cases q with h3 | ⟨h2, -⟩
  · rcases Nat.lt_or_ge n 3 with h4 | h4
    · obtain rfl : n = 2 := by omega
      refine c53_core hd (r2 q.card h3) (Dn := 10) (by norm_num) hw hin hp hp2 hpw ?_ q.exponent_pos
        (two_pow_exp q) hfg le_rfl (by norm_num) hd2' (by norm_num) (by simpa using hlow) hdv
      have := hB2 rfl
      calc (pPart p (∏ i ∈ Icc 1 2, ((q.card : ℤ) ^ (2 * i) - 1)) : ℝ)
          ≤ (((q.card + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
    · refine c53_core hd (rB q.card n h3 h4) (Dn := n * (2 * n + 1)) (by push_cast; ring) hw hin hp hp2
        hpw ?_ q.exponent_pos (two_pow_exp q) hfg le_rfl (by norm_num) (hd2'.trans (by norm_num))
        (by norm_num) hlow hdv
      rw [Real.rpow_natCast]; exact hB
  · have h5 : 3 ≤ n := by by_contra h5; exact hn2 ⟨by omega, h2⟩
    have h7 := rB2 n h5
    refine c53_core hd (w := q.card) (D := n * (2 * n + 1)) (B := 3 ^ (n : ℝ) * 3 ^ (n / 2 : ℝ))
      (g := 1) (dT := 1) (c := 0.577) (by rw [h2]; exact_mod_cast h7) (Dn := n * (2 * n + 1))
      (by push_cast; ring) hw hin hp hp2 hpw ?_ q.exponent_pos (two_pow_exp q) hfg le_rfl
      (by norm_num) (by rw [hdg, h2]; norm_num) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]
    refine hB.trans (le_of_eq ?_)
    rw [h2]; norm_num

/-- Types `D`, `²D`. -/
theorem c53_D {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (hd : d.InStandardRange)
    (h : d = .D n q ∨ d = .twistedD n q) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : p ≠ d.characteristic) (hdv : p ^ e ∣ lieOrder d * lieOut d) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ) := by
  obtain ⟨-, -, pbD, rows, -, -, -, -, -, -, -, -, -, bD, dS, -, -, -, -, -, -, -⟩ := Item3.textC_5
  obtain ⟨-, -, rD2, -, -, -, rD, -, -, -, -, -⟩ := rows
  have hw := two_le_card q
  have hpq : p ≠ q.p := by rcases h with rfl | rfl <;> simpa using hpc
  have hpw := p_not_dvd_card hp hpq
  have hn : 4 ≤ n := by
    rw [LieTypeIndex.inStandardRange_iff] at hd
    rcases h with rfl | rfl <;> exact hd
  have hw1 : ∀ i, 1 ≤ q.card ^ i := fun i ↦ Nat.one_le_pow _ _ (by omega)
  -- the sign
  obtain ⟨ε, hε, hin'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ inndiagOrder d = q.card ^ (n * (n - 1)) *
      (((q.card : ℤ) ^ n - ε).natAbs * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)) := by
    rcases h with rfl | rfl
    · exact ⟨1, .inl rfl, by rw [natAbs_pow_sub (by omega)]; simp only [inndiagOrder]; ring⟩
    · refine ⟨-1, .inr rfl, ?_⟩
      have : ((q.card : ℤ) ^ n - -1).natAbs = q.card ^ n + 1 := by
        rw [sub_neg_eq_add]; exact_mod_cast Int.natAbs_natCast (q.card ^ n + 1)
      rw [this]; simp only [inndiagOrder]; ring
  have hcast : ∀ i, ((q.card : ℤ) ^ (2 * i) - 1).natAbs = q.card ^ (2 * i) - 1 := fun i ↦
    natAbs_pow_sub (by omega) _
  have hin : inndiagOrder d = q.card ^ (n * (n - 1)) *
      ((∏ i ∈ Icc 1 (n - 1), ((q.card : ℤ) ^ (2 * i) - 1)) * ((q.card : ℤ) ^ n - ε)).natAbs := by
    rw [hin', Int.natAbs_mul, natAbs_prod_eq, prod_congr rfl fun i _ ↦ hcast i]; ring
  have hw0 : (0 : ℝ) < q.card := by positivity
  have hlow : 0.577 * (q.card : ℝ) ^ (n * (2 * n - 1)) ≤ (inndiagOrder d : ℕ) := by
    have h1 := pbD q.card n (ε : ℝ) hw hn (by rcases hε with rfl | rfl <;> simp)
    have h2 := dS.2.2.1 n
    rw [show n * (2 * n - 2) / 2 = n * (n - 1) by
      rw [show 2 * n - 2 = (n - 1) * 2 by omega, ← mul_assoc]; simp] at h2
    have hge : (0 : ℝ) ≤ (q.card : ℝ) ^ n - ε := by
      have : (1 : ℝ) ≤ (q.card : ℝ) ^ n := by exact_mod_cast hw1 n
      rcases hε with rfl | rfl <;> push_cast <;> linarith
    have h3 : (((q.card : ℤ) ^ n - ε).natAbs : ℝ) = (q.card : ℝ) ^ n - ε := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact abs_of_nonneg hge
    have h4 : ((inndiagOrder d : ℕ) : ℝ) = (q.card : ℝ) ^ (n * (2 * n - 1)) *
        ((∏ i ∈ Icc 1 (n - 1), (1 - 1 / (q.card : ℝ) ^ (2 * i))) * (1 - ε / (q.card : ℝ) ^ n)) := by
      rw [hin', ← h2, pow_add, pow_add, ← prod_pow_eq_pow_sum]
      have h5 : (∏ i ∈ Icc 1 (n - 1), (1 - 1 / (q.card : ℝ) ^ (2 * i))) *
          (∏ i ∈ Icc 1 (n - 1), (q.card : ℝ) ^ (2 * i)) =
          ((∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1) : ℕ) : ℝ) := by
        rw [← prod_mul_distrib]; push_cast
        refine prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (hw1 _)]; push_cast; field_simp
      have h6 : (1 - ε / (q.card : ℝ) ^ n) * (q.card : ℝ) ^ n = (q.card : ℝ) ^ n - ε := by field_simp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, h3, ← h5, ← h6]; ring
    rw [h4, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) h1) (by positivity)
  have hB := bD p q.card n ε hp hp2 hw hpw hn hε
  have hfg : fieldNumber d * graphNumber d ∣ 2 ^ 1 * (q.exponent * (if n = 4 then 3 else 1)) := by
    rcases h with rfl | rfl
    · simp only [fieldNumber, graphNumber]
      split_ifs <;> exact dvd_of_eq (by ring)
    · simp only [fieldNumber, graphNumber]
      split_ifs
      · exact ⟨3, by ring⟩
      · exact dvd_of_eq (by ring)
  have hg1 : 1 ≤ (if n = 4 then 3 else 1) := by split_ifs <;> norm_num
  have hg2 : (((if n = 4 then 3 else 1 : ℕ)) : ℝ) ≤ (if n = 4 then 3 else 1 : ℝ) := by
    split_ifs <;> norm_num
  have hdg : diagNumber d ∣ 4 ∧ (q.card = 2 → diagNumber d ∣ 2 ^ n + 1 ∨ diagNumber d ∣ 2 ^ n - 1) := by
    rcases h with rfl | rfl
    · exact ⟨Nat.gcd_dvd_left _ _, fun h ↦ .inr (h ▸ Nat.gcd_dvd_right _ _)⟩
    · exact ⟨Nat.gcd_dvd_left _ _, fun h ↦ .inl (h ▸ Nat.gcd_dvd_right _ _)⟩
  have hDn : (n : ℝ) * (2 * n - 1) = ((n * (2 * n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rcases card_cases q with h3 | ⟨h2, -⟩
  · refine c53_core hd (rD q.card n h3 hn) (Dn := n * (2 * n - 1)) hDn hw hin hp hp2
      hpw ?_ q.exponent_pos (two_pow_exp q) hfg hg1 hg2
      (by exact_mod_cast Nat.le_of_dvd (by norm_num) hdg.1) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]; exact hB
  · have h7 := rD2 n hn
    have h8 : diagNumber d = 1 := by
      have h9 : ¬ 2 ∣ diagNumber d := fun h9 ↦ by
        have h10 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        have h11 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rcases hdg.2 h2 with h | h <;> have := h9.trans h <;> omega
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2
        ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h9)))) hdg.1
    refine c53_core hd (w := q.card) (D := n * (2 * n - 1)) (B := 3 ^ (n : ℝ) * 3 ^ (n / 2 : ℝ))
      (g := if n = 4 then 3 else 1) (dT := 1) (c := 0.577) (by rw [h2]; exact_mod_cast h7)
      (Dn := n * (2 * n - 1)) hDn hw hin hp hp2 hpw ?_ q.exponent_pos (two_pow_exp q) hfg hg1 hg2
      (by rw [h8]; norm_num) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]
    refine hB.trans (le_of_eq ?_)
    rw [h2]; norm_num

end Kourovka.Blueprint.TD
