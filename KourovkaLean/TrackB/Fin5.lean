import KourovkaLean.TrackB.Class
import KourovkaLean.TrackB.CentBD2

/-!
# Vol. II, Part III: 5.2, 5.3
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

set_option maxRecDepth 100000

theorem three_mul_le_pow {t : ℕ} (ht : 4 ≤ t) : 3 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem two_mul_le_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · norm_num
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := b)
    rw [pow_succ]; omega

/-- The quotient for `S = PSL_N(q)`, `T = Ω^-_{2N}(q₀)`. -/
theorem num1 {a N D k : ℕ} (ha : 1 ≤ a) (hN : 4 ≤ N) (hD : D ≤ N) (hD4 : N = 4 → D = 1)
    (hk : k ≤ 2 * a) (h : ((2 ^ a) ^ 2 - 1) * (k * D) = (2 ^ a) ^ N - 1) : False := by
  have h2 := two_mul_le_pow a
  have hx : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  set x := 2 ^ a with hxd
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  rcases Nat.lt_or_ge N 5 with h5 | h5
  · obtain rfl : N = 4 := by omega
    rw [hD4 rfl, mul_one] at h
    have e := Nat.sq_sub_sq (x ^ 2) 1
    rw [one_pow, ← pow_mul] at e
    rw [show x ^ 4 - 1 = (x ^ 2 - 1) * (x ^ 2 + 1) by rw [mul_comm]; exact e] at h
    have := Nat.eq_of_mul_eq_mul_left (by omega) h
    nlinarith
  · have hkD : k * D ≤ 2 * a * N := Nat.mul_le_mul hk hD
    have hbig : 2 * a * N ≤ x ^ (N - 2) ∨ (N = 5 ∧ a = 1) := by
      rcases Nat.lt_or_ge N 6 with h6 | h6
      · obtain rfl : N = 5 := by omega
        rcases Nat.lt_or_ge a 2 with h7 | h7
        · right; omega
        · left
          have h8 : 8 * a ≤ x ^ 2 * 2 := by
            have := three_mul_le_pow (t := 2 * a) (by omega)
            rw [pow_mul, mul_comm 2 a] at *
            have e : x ^ 2 = (2 ^ 2) ^ a := by rw [hxd, ← pow_mul, ← pow_mul, mul_comm]
            rw [e]; omega
          have : 5 - 2 = 3 := rfl
          rw [this, pow_succ]
          have h9 : 4 ≤ x := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos h7
          nlinarith
      · left
        have h7 : 4 ≤ a * (N - 2) := by nlinarith [show 4 ≤ N - 2 by omega]
        have h8 := three_mul_le_pow h7
        rw [pow_mul] at h8
        refine le_trans ?_ h8
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 6 := ⟨N - 6, by omega⟩
        rw [show m + 6 - 2 = m + 4 by omega]
        nlinarith
    rcases hbig with hbig | ⟨rfl, rfl⟩
    · have h7 : x ^ N = x ^ (N - 2) * x ^ 2 := by rw [← pow_add]; congr 1; omega
      have h8 : (x ^ 2 - 1) * (k * D) ≤ (x ^ 2 - 1) * x ^ (N - 2) :=
        Nat.mul_le_mul_left _ (hkD.trans hbig)
      have h9 : (x ^ 2 - 1) * x ^ (N - 2) = x ^ N - x ^ (N - 2) := by
        rw [Nat.sub_mul, one_mul, h7, mul_comm]
      have h10 : 2 ≤ x ^ (N - 2) := by
        calc 2 ≤ x := hx
          _ ≤ x ^ (N - 2) := Nat.le_self_pow (by omega) x
      have h11 : x ^ (N - 2) ≤ x ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hx2' : x = 2 := by rw [hxd]; norm_num
      rw [hx2'] at h
      norm_num at h
      omega

/-- The quotient for `S = Ω^-_{2N}(q)`, `T = PSL_N(q²)`. -/
theorem num3 {x N D k : ℕ} (hx : 2 ≤ x) (hN : 4 ≤ N) (hD : D ≤ N) (hk : 1 ≤ k)
    (h : (x ^ N - 1) * k ≤ (x ^ 2 - 1) * D) : False := by
  have h1 : N ≤ x ^ (N - 2) := by
    have h2 : N ≤ 2 ^ (N - 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
      rw [show m + 4 - 2 = m + 2 by omega, pow_add]
      have := Nat.lt_two_pow_self (n := m)
      omega
    exact h2.trans (Nat.pow_le_pow_left hx _)
  have h7 : x ^ N = x ^ (N - 2) * x ^ 2 := by rw [← pow_add]; congr 1; omega
  have h8 : (x ^ 2 - 1) * D ≤ (x ^ 2 - 1) * x ^ (N - 2) := Nat.mul_le_mul_left _ (hD.trans h1)
  have h9 : (x ^ 2 - 1) * x ^ (N - 2) = x ^ N - x ^ (N - 2) := by
    rw [Nat.sub_mul, one_mul, h7, mul_comm]
  have h10 : (x ^ N - 1) * 1 ≤ (x ^ N - 1) * k := Nat.mul_le_mul_left _ hk
  have h11 : x ^ (N - 2) ≤ x ^ N := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem lieOut_le_of {d : LieTypeIndex} {k m : ℕ} (hk : k ∣ lieOut d) (h : lieOut d = m) (hm : 0 < m) :
    k ≤ m := Nat.le_of_dvd hm (h ▸ hk)

theorem iii_52 : III_52 := by
  intro d d' hd hv' hc' ht' h1 h2 k hk hkd
  obtain ⟨hv, hc, ht⟩ := S_valid hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl; exact (lieOrder_pos' d hv).ne' (by rw [hk, mul_zero]))
  have m1 := diag_mul d hv
  have m2 := diag_mul d' hv'
  have hle : lieOrder d ≤ inndiagOrder d := Nat.div_le_self _ _
  rcases classify hd hv' hc' ht' h1 h2 hk hkd with h | ⟨n, q, q', rfl, rfl, he⟩ |
    ⟨q, q', rfl, rfl, he⟩ | ⟨n, q, q', rfl, rfl, he⟩ | ⟨q, q', rfl, rfl, he⟩ | ⟨q, q', rfl, rfl, he⟩
  · exact h
  · exfalso
    have hp : q.p = 2 := by simpa using hc
    have hp' : q'.p = 2 := by simpa using hc'
    have hn : 3 ≤ n := by simp only [InA, InB, or_false] at hd; omega
    have ha := q'.exponent_pos
    have hcq : q.card = (2 ^ q'.exponent) ^ 2 := by rw [card_eq_two_pow hp, he, ← pow_mul, mul_comm]
    have hcq' := card_eq_two_pow hp'
    have hq2 := card_two_le q'
    have hcop : diagNumber (.twistedD (n + 1) q') = 1 := by
      rcases diag_two _ hv' hc' with h | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals cases h
    have hkle : k ≤ 2 * q'.exponent := by
      refine lieOut_le_of hkd ?_ (by omega)
      rw [lieOut, hcop]; simp [fieldNumber, graphNumber]
    set D := diagNumber (.A n q) with hD
    have hDle : D ≤ n + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hD4 : n + 1 = 4 → D = 1 := by
      intro h4
      obtain rfl : n = 3 := by omega
      have : Nat.Coprime (2 ^ 2) (q.card - 1) := Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
          have := two_dvd_card hp; have := card_two_le q; omega))
      exact this
    rw [hcop, mul_one] at m2
    simp only [inndiagOrder] at m1 m2
    set P := ∏ i ∈ Icc 2 n, ((2 ^ q'.exponent) ^ (2 * i) - 1) with hP
    have hP0 : 0 < P := prod_pos fun i hi ↦ by
      have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < 2 ^ q'.exponent by omega)
      omega
    have p1 : ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) = P * ((2 ^ q'.exponent) ^ (2 * (n + 1)) - 1) := by
      have pw : ∀ i, ((2 ^ q'.exponent) ^ 2) ^ i = (2 ^ q'.exponent) ^ (2 * i) := fun i ↦
        (pow_mul _ 2 i).symm
      rw [prod_Icc_succ_top (by omega), hcq, pw]
      congr 1
      exact prod_congr rfl fun i _ ↦ by rw [pw]
    have p2 : ∏ i ∈ Icc 1 (n + 1 - 1), (q'.card ^ (2 * i) - 1) = ((2 ^ q'.exponent) ^ 2 - 1) * P := by
      rw [Nat.add_sub_cancel, ← mul_prod_Ioc_eq_prod_Icc (by omega), hcq', mul_one]
      rfl
    have p3 : q.card ^ (n * (n + 1) / 2) = (2 ^ q'.exponent) ^ ((n + 1) * n) := by
      rw [hcq, ← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd, mul_comm n]
    rw [p1, p3, hk, m2, p2, Nat.add_sub_cancel, hcq'] at m1
    set x := 2 ^ q'.exponent with hx
    have e := Nat.sq_sub_sq (x ^ (n + 1)) 1
    rw [one_pow, ← pow_mul, mul_comm (n + 1) 2] at e
    rw [e] at m1
    refine num1 ha (show 4 ≤ n + 1 by omega) hDle hD4 hkle ?_
    have hpos : 0 < x ^ ((n + 1) * n) * (x ^ (n + 1) + 1) * P :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) hP0
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc _ = x ^ ((n + 1) * n) * (x ^ (n + 1) + 1) * ((x ^ 2 - 1) * P) * k * D := by ring
      _ = x ^ ((n + 1) * n) * (P * ((x ^ (n + 1) + 1) * (x ^ (n + 1) - 1))) := m1
      _ = _ := by ring
  · exfalso
    have hp : q.p = 2 := by simpa using hc
    have hp' : q'.p = 2 := by simpa using hc'
    have hn : 4 ≤ q.card := by simp only [InA, InB, or_false] at hd; omega
    have hcq : q'.card = q.card ^ 2 := by
      rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
    set D := diagNumber (.A 2 q') with hD
    have hDle : D ≤ 3 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have h3 : inndiagOrder (.A 2 q') * k ≤ inndiagOrder (.twistedA 3 q) * D := by
      calc _ = lieOrder (.twistedA 3 q) * D := by rw [← m2, hk]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hle
    have e1 : inndiagOrder (.A 2 q') = q.card ^ 6 * ((q.card ^ 4 - 1) * (q.card ^ 6 - 1)) := by
      simp only [inndiagOrder]
      rw [show Icc 2 (2 + 1) = {2, 3} by decide, prod_pair (by norm_num), hcq, ← pow_mul, ← pow_mul]
    have e2 : inndiagOrder (.twistedA 3 q) =
        q.card ^ 6 * ((q.card ^ 2 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 4 - 1))) := by
      simp only [inndiagOrder]
      rw [show Icc 2 (3 + 1) = {2, 3, 4} by decide, prod_insert (by decide), prod_pair (by norm_num)]
      rfl
    rw [e1, e2] at h3
    have x3 : 1 < q.card ^ 3 := Nat.one_lt_pow (by norm_num) (by omega)
    have x4 : 1 < q.card ^ 4 := Nat.one_lt_pow (by norm_num) (by omega)
    have x2 : 4 * q.card ≤ q.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    have e := Nat.sq_sub_sq (q.card ^ 3) 1
    rw [one_pow, ← pow_mul] at e
    rw [e] at h3
    have hpos : 0 < q.card ^ 6 * ((q.card ^ 4 - 1) * (q.card ^ 3 + 1)) :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (by omega) (by omega))
    have h4 : (q.card ^ 3 - 1) * k ≤ (q.card ^ 2 - 1) * D := by
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc _ = q.card ^ 6 * ((q.card ^ 4 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 3 - 1))) * k := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h5 : (q.card ^ 2 - 1) * D ≤ (q.card ^ 2 - 1) * 3 := Nat.mul_le_mul_left _ hDle
    have h6 : (q.card ^ 3 - 1) * 1 ≤ (q.card ^ 3 - 1) * k := Nat.mul_le_mul_left _ hk0
    have h7 : q.card ^ 3 = q.card ^ 2 * q.card := by ring
    have h8 : q.card ^ 2 * 4 ≤ q.card ^ 2 * q.card := Nat.mul_le_mul_left _ hn
    omega
  · exfalso
    have hp : q.p = 2 := by simpa using hc
    have hp' : q'.p = 2 := by simpa using hc'
    have hn : 4 ≤ n + 1 := by simp only [InA, InB, or_false] at hd; omega
    have hcq : q'.card = q.card ^ 2 := by
      rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
    have hq2 := card_two_le q
    set D := diagNumber (.A n q') with hD
    have hDle : D ≤ n + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have h3 : inndiagOrder (.A n q') * k ≤ inndiagOrder (.twistedD (n + 1) q) * D := by
      calc _ = lieOrder (.twistedD (n + 1) q) * D := by rw [← m2, hk]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hle
    set P := ∏ i ∈ Icc 2 n, (q.card ^ (2 * i) - 1) with hP
    have hP0 : 0 < P := prod_pos fun i hi ↦ by
      have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < q.card by omega)
      omega
    have p1 : ∏ i ∈ Icc 2 (n + 1), (q'.card ^ i - 1) = P * (q.card ^ (2 * (n + 1)) - 1) := by
      rw [prod_Icc_succ_top (by omega), hcq, ← pow_mul]
      congr 1
      exact prod_congr rfl fun i _ ↦ by rw [← pow_mul]
    have p2 : ∏ i ∈ Icc 1 (n + 1 - 1), (q.card ^ (2 * i) - 1) = (q.card ^ 2 - 1) * P := by
      rw [Nat.add_sub_cancel, ← mul_prod_Ioc_eq_prod_Icc (by omega), mul_one]
      rfl
    have p3 : q'.card ^ (n * (n + 1) / 2) = q.card ^ ((n + 1) * n) := by
      rw [hcq, ← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd, mul_comm n]
    simp only [inndiagOrder] at h3
    have e := Nat.sq_sub_sq (q.card ^ (n + 1)) 1
    rw [one_pow, ← pow_mul, mul_comm (n + 1) 2] at e
    rw [p1, p2, p3, e, Nat.add_sub_cancel] at h3
    refine num3 hq2 hn hDle hk0 ?_
    have hpos : 0 < q.card ^ ((n + 1) * n) * (q.card ^ (n + 1) + 1) * P :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) hP0
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc _ = q.card ^ ((n + 1) * n) * (P * ((q.card ^ (n + 1) + 1) * (q.card ^ (n + 1) - 1))) * k := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  · exfalso
    have hp : q.p = 2 := by simpa using hc
    have hp' : q'.p = 2 := by simpa using hc'
    have hcq : q.card = q'.card ^ 2 := by
      rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
    have hq2 := card_two_le q'
    have hkle : k ≤ 2 * q'.exponent := by
      refine lieOut_le_of hkd ?_ (by have := q'.exponent_pos; omega)
      simp [lieOut, diagNumber, fieldNumber, graphNumber, hp', mul_comm]
    have h2a := two_mul_le_pow q'.exponent
    rw [← card_eq_two_pow hp'] at h2a
    have e1 : lieOrder (.D 4 q) = q'.card ^ 24 *
        ((q'.card ^ 8 - 1) * ((q'.card ^ 4 - 1) * ((q'.card ^ 8 - 1) * (q'.card ^ 12 - 1)))) := by
      rw [(lieOrder_D hp (by norm_num)).1, omegaOrder, if_neg (by norm_num), if_pos trivial,
        show Icc 1 (4 - 1) = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by norm_num), hcq]
      simp only [← pow_mul]
      norm_num [mul_assoc]
    have e2 : lieOrder (.F4 q') = q'.card ^ 24 *
        ((q'.card ^ 2 - 1) * (q'.card ^ 6 - 1) * (q'.card ^ 8 - 1) * (q'.card ^ 12 - 1)) := by
      simp only [lieOrder, inndiagOrder, diagNumber, Nat.div_one]
    rw [e1, e2] at hk
    generalize q'.card = x at *
    have y2 : 1 < x ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    have y6 : 1 < x ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
    have y8 : 1 < x ^ 8 := Nat.one_lt_pow (by norm_num) (by omega)
    have y12 : 1 < x ^ 12 := Nat.one_lt_pow (by norm_num) (by omega)
    have e := Nat.sq_sub_sq (x ^ 2) 1
    rw [one_pow, ← pow_mul] at e
    rw [e] at hk
    have hpos : 0 < x ^ 24 * ((x ^ 2 - 1) * ((x ^ 8 - 1) * (x ^ 12 - 1))) :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    have h5 : (x ^ 2 + 1) * (x ^ 8 - 1) = (x ^ 6 - 1) * k := by
      refine Nat.eq_of_mul_eq_mul_left hpos ?_
      calc _ = x ^ 24 * ((x ^ 8 - 1) * ((x ^ 2 + 1) * (x ^ 2 - 1) * ((x ^ 8 - 1) * (x ^ 12 - 1)))) := by ring
        _ = _ := hk
        _ = _ := by ring
    have h6 : (x ^ 6 - 1) * k ≤ (x ^ 6 - 1) * x := Nat.mul_le_mul_left _ (hkle.trans h2a)
    have h7 : (x ^ 6 - 1) * x ≤ (x ^ 8 - 1) * x := Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_right (show 0 < x by omega) (show 6 ≤ 8 by norm_num); omega)
    have h8 : (x ^ 8 - 1) * x < (x ^ 8 - 1) * (x ^ 2 + 1) :=
      Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
    rw [mul_comm (x ^ 2 + 1)] at h5
    omega
  · exfalso
    have hp : q.p = 2 := by simpa using hc
    have hp' : q'.p = 2 := by simpa using hc'
    have hcq : q.card = q'.card ^ 3 := by
      rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
    have hq2 := card_two_le q'
    set D := diagNumber (.twistedE6 q') with hD
    have hD0 : 0 < D := Nat.gcd_pos_of_pos_left _ (by norm_num)
    have hkle : k ≤ D * (2 * q'.exponent) := by
      refine lieOut_le_of hkd ?_ (Nat.mul_pos hD0 (by have := q'.exponent_pos; omega))
      simp [lieOut, fieldNumber, graphNumber, hD]
    have h2a := two_mul_le_pow q'.exponent
    rw [← card_eq_two_pow hp'] at h2a
    have e1 : lieOrder (.D 4 q) = q'.card ^ 36 *
        ((q'.card ^ 12 - 1) * ((q'.card ^ 6 - 1) * ((q'.card ^ 12 - 1) * (q'.card ^ 18 - 1)))) := by
      rw [(lieOrder_D hp (by norm_num)).1, omegaOrder, if_neg (by norm_num), if_pos trivial,
        show Icc 1 (4 - 1) = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by norm_num), hcq]
      simp only [← pow_mul]
      norm_num [mul_assoc]
    simp only [inndiagOrder] at m2
    have h3 : lieOrder (.D 4 q) * D = q'.card ^ 36 * ((q'.card ^ 2 - 1) * (q'.card ^ 5 + 1) *
        (q'.card ^ 6 - 1) * (q'.card ^ 8 - 1) * (q'.card ^ 9 + 1) * (q'.card ^ 12 - 1)) * k := by
      rw [← m2, hk]; ring
    rw [e1] at h3
    generalize q'.card = x at *
    have y : ∀ i, i ≠ 0 → 2 ≤ x ^ i := fun i hi ↦ Nat.one_lt_pow hi (by omega)
    have y2 := y 2 (by norm_num)
    have y5 := y 5 (by norm_num)
    have y6 := y 6 (by norm_num)
    have y8 := y 8 (by norm_num)
    have y9 := y 9 (by norm_num)
    have y12 := y 12 (by norm_num)
    have e := Nat.sq_sub_sq (x ^ 9) 1
    rw [one_pow, ← pow_mul] at e
    rw [e] at h3
    have hpos : 0 < x ^ 36 * ((x ^ 6 - 1) * ((x ^ 12 - 1) * (x ^ 9 + 1))) :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    have h5 : (x ^ 12 - 1) * (x ^ 9 - 1) * D = (x ^ 2 - 1) * (x ^ 5 + 1) * (x ^ 8 - 1) * k := by
      refine Nat.eq_of_mul_eq_mul_left hpos ?_
      calc _ = x ^ 36 * ((x ^ 12 - 1) * ((x ^ 6 - 1) * ((x ^ 12 - 1) * ((x ^ 9 + 1) * (x ^ 9 - 1))))) * D := by ring
        _ = _ := h3
        _ = _ := by ring
    have h6 : (x ^ 12 - 1) * (x ^ 9 - 1) ≤ (x ^ 2 - 1) * (x ^ 5 + 1) * (x ^ 8 - 1) * x := by
      refine Nat.le_of_mul_le_mul_left (c := D) ?_ hD0
      calc D * ((x ^ 12 - 1) * (x ^ 9 - 1)) = (x ^ 2 - 1) * (x ^ 5 + 1) * (x ^ 8 - 1) * k := by rw [← h5]; ring
        _ ≤ (x ^ 2 - 1) * (x ^ 5 + 1) * (x ^ 8 - 1) * (D * x) :=
            Nat.mul_le_mul_left _ (hkle.trans (Nat.mul_le_mul_left _ h2a))
        _ = _ := by ring
    -- `(x²-1)(x⁸-1)x ≤ x^11 - 1`, `x^5 + 1 ≤ x^9 - 1`
    have h7 : (x ^ 2 - 1) * (x ^ 8 - 1) * x < x ^ 12 - 1 := by
      have h8 : (x ^ 2 - 1) * (x ^ 8 - 1) ≤ x ^ 2 * (x ^ 8 - 1) := Nat.mul_le_mul_right _ (by omega)
      have h9 : x ^ 2 * (x ^ 8 - 1) * x = x ^ 11 - x ^ 3 := by
        rw [Nat.mul_sub, Nat.sub_mul]; congr 1 <;> ring
      have h10 := Nat.mul_le_mul_right x h8
      have h11 : x ^ 11 ≤ x ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have := y 3 (by norm_num)
      omega
    have h8 : x ^ 5 + 1 ≤ x ^ 9 - 1 := by
      have h9 : x ^ 5 * 2 ≤ x ^ 5 * x ^ 4 := Nat.mul_le_mul_left _ (y 4 (by norm_num))
      have h10 : x ^ 9 = x ^ 5 * x ^ 4 := by ring
      omega
    have h9 : (x ^ 2 - 1) * (x ^ 5 + 1) * (x ^ 8 - 1) * x =
        ((x ^ 2 - 1) * (x ^ 8 - 1) * x) * (x ^ 5 + 1) := by ring
    rw [h9] at h6
    have h10 : ((x ^ 2 - 1) * (x ^ 8 - 1) * x) * (x ^ 5 + 1) < (x ^ 12 - 1) * (x ^ 9 - 1) :=
      Nat.mul_lt_mul_of_lt_of_le h7 h8 (by omega)
    omega

end Kourovka.Blueprint
