import KourovkaLean.TrackD.QNum

/-!
# TEXT B, section 0: `B_0`, `B_03`, `B_04`, `B_05`

`B_03` is conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`).
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem _root_.Kourovka.Blueprint.In4.typeA {d : LieTypeIndex} (h : In4 d) : ∃ q, q.p ≠ 2 ∧ TypeA d 3 q := h

theorem _root_.Kourovka.Blueprint.In4.inPSL {d : LieTypeIndex} (h : In4 d) : InPSL d := by
  obtain ⟨q, hq, h⟩ := h; exact ⟨3, q, le_rfl, hq, h⟩

theorem sq_mod_four {q : ℕ} (h : q % 2 = 1) : q ^ 2 % 4 = 1 := by
  have : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases this with h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_three (q : ℕ) : q ^ 2 % 3 = 0 ∨ q ^ 2 % 3 = 1 := by
  have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [Nat.pow_mod, h]

theorem diag4 {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 3 q) :
    diagNumber d = Nat.gcd 4 (ordBase d - 1).natAbs := diag_Q h

theorem inndiag4 {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 3 q) :
    inndiagOrder d = q.card ^ 6 * ((ordBase d ^ 2 - 1).natAbs * ((ordBase d ^ 3 - 1).natAbs *
      (ordBase d ^ 4 - 1).natAbs)) := by
  rw [inndiag_Q h, show Finset.Icc 2 (3 + 1) = {2, 3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_pair (by norm_num)]

/-- The order in terms of `A = |Q-1|`, `B = |Q+1|`. -/
theorem ord4_eq {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 3 q) :
    lieOrder d * diagNumber d = q.card ^ 6 * (ordBase d - 1).natAbs ^ 3 *
      (ordBase d + 1).natAbs ^ 2 * (q.card ^ 2 + 1) *
        (qc (ordBase d) * Nat.gcd 3 (ordBase d - 1).natAbs) := by
  obtain ⟨b0, -⟩ := ordBase_abs h
  have hs : (ordBase d ^ 2 + 1).natAbs = q.card ^ 2 + 1 := by
    rcases b0 with h | h <;> rw [h]
    · norm_cast
    · rw [neg_sq]; norm_cast
  rw [order_mul_diag d (h.standard le_rfl), inndiag4 h, qc_mul, ← hs,
    show ordBase d ^ 2 - 1 = (ordBase d - 1) * (ordBase d + 1) by ring,
    show ordBase d ^ 3 - 1 = (ordBase d - 1) * (ordBase d ^ 2 + ordBase d + 1) by ring,
    show ordBase d ^ 4 - 1 = (ordBase d - 1) * (ordBase d + 1) * (ordBase d ^ 2 + 1) by ring]
  simp only [Int.natAbs_mul]
  ring

/-- `r ∣ (q²+1)/2` iff `ord_r(Q) = 4`. -/
theorem order_four_iff {Q : ℤ} {q : ℕ} (hQ : Q = q ∨ Q = -q) (ho : q % 2 = 1) {r : ℕ}
    (hr : r.Prime) : r ∣ (q ^ 2 + 1) / 2 ↔ orderOf (Q : ZMod r) = 4 := by
  haveI := Fact.mk hr
  haveI := Fact.mk Nat.prime_two
  have h8 : q ^ 2 % 4 = 1 := by
    have : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hm : 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := by omega
  have hQ2 : (Q : ZMod r) ^ 2 = (q : ZMod r) ^ 2 := by
    rcases hQ with h | h <;> rw [h] <;> push_cast <;> ring
  constructor
  · intro h
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have h1 : (Q : ZMod r) ^ 2 = -1 := by
      rw [hQ2]
      have := (ZMod.natCast_eq_zero_iff _ _).2 (hm ▸ h.mul_left 2)
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, h1]
      intro h2
      have h3 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h2
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h3))
    · rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, h1]; ring
  · intro h
    have h0 : (Q : ZMod r) ≠ 0 := by intro h9; rw [h9, orderOf_zero] at h; omega
    have h1 := h ▸ ZMod.orderOf_dvd_card_sub_one h0
    have h2 : ((Q : ZMod r) ^ 2) ^ 2 = 1 := by
      have h9 := pow_orderOf_eq_one (Q : ZMod r)
      rw [h] at h9
      calc ((Q : ZMod r) ^ 2) ^ 2 = (Q : ZMod r) ^ 4 := by ring
        _ = 1 := h9
    have h3 : (Q : ZMod r) ^ 2 = -1 := by
      refine (sq_eq_one_iff.1 h2).resolve_left fun h4 ↦ ?_
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h4); omega
    have h4 : r ∣ 2 * ((q ^ 2 + 1) / 2) := by
      rw [hm]
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      push_cast; rw [← hQ2, h3]; ring
    refine (hr.dvd_mul.1 h4).resolve_left fun h5 ↦ ?_
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h5
    rw [this] at h1; omega

theorem rPart_mul_left {r a b : ℕ} (h : ¬ r ∣ a) (hb : b ≠ 0) : rPart r (a * b) = rPart r b := by
  rw [rPart_mul (by rintro rfl; exact h (dvd_zero _)) hb, rPart_one_of h, one_mul]

/-- The data of section 0, for `Q = ordBase d`. -/
theorem data4 {d : LieTypeIndex} {q : PrimePower} (hq : q.p ≠ 2) (h : TypeA d 3 q) :
    3 ≤ q.card ∧ q.card % 2 = 1 ∧ (ordBase d = q.card ∨ ordBase d = -q.card) ∧
      d.fieldOrder = q.card ∧ 7 ≤ qc (ordBase d) ∧ ¬ 2 ∣ qc (ordBase d) ∧
      2 * c4 d = q.card ^ 2 + 1 ∧ c4 d % 2 = 1 := by
  obtain ⟨b0, b1, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have h8 := sq_mod_four ho
  refine ⟨hq3, ho, b0, b1, qc_ge b0 hq3 ho, qc_odd b0 ho, ?_, ?_⟩ <;> rw [c4, b1] <;> omega

theorem isU_iff {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 3 q) (t : ℕ) :
    (IsU1 d t ↔ t.Prime ∧ orderOf ((ordBase d : ℤ) : ZMod t) = 4) ∧
      (IsU2 d t ↔ t.Prime ∧ orderOf ((ordBase d : ℤ) : ZMod t) = 3) := by
  obtain ⟨-, -, -, -, b4, b5, -⟩ := ordBase_abs h
  rw [IsU1, b4, IsU2, b5]
  exact ⟨⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, by norm_num, b⟩⟩,
    ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, by norm_num, b⟩⟩⟩

theorem not_dvd_card_of_ord {Q : ℤ} {q : ℕ} (hQ : Q = q ∨ Q = -q) {t j : ℕ}
    (h : orderOf (Q : ZMod t) = j) (hj : j ≠ 0) (hj1 : t.Prime) : ¬ t ∣ q := by
  intro h3
  haveI := Fact.mk hj1
  have h4 : (Q : ZMod t) = 0 := by
    have h5 : ((q : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h3
    rcases hQ with h | h <;> rw [h] <;> push_cast [h5] <;> simp
  rw [h4, orderOf_zero] at h; exact hj h.symm

theorem b_0 : B_0 := by
  intro d hd
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, k7, k2, k4, k4o⟩ := data4 hq h
  have hst := h.standard le_rfl
  have hc3 : c3 d = qc (ordBase d) := rfl
  have hq0 : q.card ≠ 0 := by omega
  have hA0 : (ordBase d - 1).natAbs ≠ 0 := by omega
  have hB0 : (ordBase d + 1).natAbs ≠ 0 := by omega
  have hg0 : Nat.gcd 3 (ordBase d - 1).natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
  have hS0 := (order_pos d hst).ne'
  have hD0 := (diag_pos d).ne'
  have h9 : 9 ≤ q.card ^ 2 := by nlinarith
  have key := ord4_eq h
  have hdA : diagNumber d ∣ (ordBase d - 1).natAbs := by rw [diag4 h]; exact Nat.gcd_dvd_right _ _
  have hgA : Nat.gcd 3 (ordBase d - 1).natAbs ∣ (ordBase d - 1).natAbs := Nat.gcd_dvd_right _ _
  -- a prime `r` with `ord_r(Q) = j ≥ 3` divides none of `q`, `Q - 1`, `Q + 1`
  have hn : ∀ r j : ℕ, r.Prime → orderOf ((ordBase d : ℤ) : ZMod r) = j → 3 ≤ j →
      ¬ r ∣ q.card ∧ ¬ r ∣ (ordBase d - 1).natAbs ∧ ¬ r ∣ (ordBase d + 1).natAbs := by
    intro r j hr hj h3
    have h2 := not_dvd_pow_of_ord hj (i := 2) (fun h ↦ by have := Nat.le_of_dvd two_pos h; omega)
    rw [show ordBase d ^ 2 - 1 = (ordBase d - 1) * (ordBase d + 1) by ring, Int.natAbs_mul] at h2
    exact ⟨not_dvd_card_of_ord b0 hj (by omega) hr, fun h ↦ h2 (h.mul_right _),
      fun h ↦ h2 (h.mul_left _)⟩
  refine ⟨?_, by rw [Nat.odd_iff]; exact k4o, ?_, by omega, by rw [hc3]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := order_mul_diag d hst
    have h2 : 2 ≤ diagNumber d := by
      rw [diag4 h]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by norm_num)) (Nat.dvd_gcd (by norm_num) (by omega))
    have h4 : (ordBase d ^ 4 - 1).natAbs < q.card ^ 4 := by
      have : (ordBase d ^ 4 - 1).natAbs = q.card ^ 4 - 1 := by
        rw [← natAbs_pow_sub (by omega) 4]
        rcases b0 with h | h <;> rw [h]
        rw [Even.neg_pow (by decide)]
      rw [this]; exact Nat.sub_lt (by positivity) one_pos
    rw [b1]
    calc 2 * lieOrder d ≤ lieOrder d * diagNumber d := by nlinarith
      _ = q.card ^ 6 * ((ordBase d ^ 2 - 1).natAbs * (ordBase d ^ 3 - 1).natAbs *
          (ordBase d ^ 4 - 1).natAbs) := by rw [h1, inndiag4 h]; ring
      _ < q.card ^ 6 * (q.card ^ 5 * q.card ^ 4) := by
          refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
          exact Nat.mul_lt_mul_of_lt_of_le (q5_lt b0 hq3) h4.le (by positivity)
      _ = q.card ^ 15 := by ring
  · rw [hc3, ← Nat.not_even_iff_odd, even_iff_two_dvd]; exact k2
  · intro h3
    have h1 : 3 ∣ q.card ^ 2 + 1 := k4 ▸ h3.mul_left 2
    have h2 := sq_mod_three q.card
    omega
  · rw [hc3]; exact not_three_dvd_qc _
  · intro r hr
    constructor
    · rw [(isU_iff h r).1, c4, b1, order_four_iff b0 ho hr]
      exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
    · rw [(isU_iff h r).2, hc3, order_three_iff hr]; exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
  · intro r hr
    obtain ⟨hr, hro⟩ := (isU_iff h r).1.1 hr
    obtain ⟨n1, n2, n3⟩ := hn r 4 hr hro (by norm_num)
    have n4 : ¬ r ∣ qc (ordBase d) := fun h ↦ by
      have := (order_three_iff hr).1 h; omega
    have n5 : ¬ r ∣ 2 := by
      intro h2
      rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2] at n2; omega
    rw [← k4, show q.card ^ 6 * (ordBase d - 1).natAbs ^ 3 * (ordBase d + 1).natAbs ^ 2 *
      (2 * c4 d) * (qc (ordBase d) * Nat.gcd 3 (ordBase d - 1).natAbs) =
        (q.card ^ 6 * (ordBase d - 1).natAbs ^ 3 * (ordBase d + 1).natAbs ^ 2 *
        2 * (qc (ordBase d) * Nat.gcd 3 (ordBase d - 1).natAbs)) * c4 d by ring, mul_comm] at key
    have := congrArg (rPart r) key
    rw [rPart_mul_left (fun h ↦ n2 (h.trans hdA)) hS0, rPart_mul_left ?_ (by omega)] at this
    · exact this
    · simp only [hr.dvd_mul, not_or]
      exact ⟨⟨⟨⟨fun h ↦ n1 (hr.dvd_of_dvd_pow h), fun h ↦ n2 (hr.dvd_of_dvd_pow h)⟩,
        fun h ↦ n3 (hr.dvd_of_dvd_pow h)⟩, n5⟩, n4, fun h ↦ n2 (h.trans hgA)⟩
  · intro r hr
    obtain ⟨hr, hro⟩ := (isU_iff h r).2.1 hr
    obtain ⟨n1, n2, n3⟩ := hn r 3 hr hro le_rfl
    have n4 : ¬ r ∣ q.card ^ 2 + 1 := fun h5 ↦ by
      rw [← k4] at h5
      rcases hr.dvd_mul.1 h5 with h6 | h6
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h6] at n2; omega
      · rw [c4, b1] at h6; have := (order_four_iff b0 ho hr).1 h6; omega
    rw [show ∀ a b c e f g : ℕ, a * b * c * e * (f * g) = (a * b * c * e * g) * f by
      intros; ring, mul_comm] at key
    have := congrArg (rPart r) key
    rw [rPart_mul_left (fun h ↦ n2 (h.trans hdA)) hS0, rPart_mul_left ?_ (by omega)] at this
    · exact this
    · simp only [hr.dvd_mul, not_or]
      exact ⟨⟨⟨⟨fun h ↦ n1 (hr.dvd_of_dvd_pow h), fun h ↦ n2 (hr.dvd_of_dvd_pow h)⟩,
        fun h ↦ n3 (hr.dvd_of_dvd_pow h)⟩, n4⟩, fun h ↦ n2 (h.trans hgA)⟩

theorem b_03 (hA : III_centralizers_A) : B_03 := by
  intro d hd u hu huc
  haveI : Finite d.Group := inferInstance
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, k7, k2, k4, k4o⟩ := data4 hq h
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := b_0 d.val hd
  refine nonadj_of_cent Nat.prime_two hu fun x hx h2 ↦ ?_
  have hA0 : (ordBase d.val - 1).natAbs ≠ 0 := by omega
  have hdg := diag4 h
  rw [cU] at huc
  split_ifs at huc with h1
  · -- `Q ≡ 1 mod 4`
    obtain ⟨-, ho4⟩ := (isU_iff h u).1.1 ((hc u hu).1.1 huc)
    have h3 := (hA d 3 q h u x hu hx).1 ho4
    have h4 : diagNumber d.val = 4 := by
      rw [hdg]; exact Nat.gcd_eq_left (by omega)
    rw [h4, show ordBase d.val ^ (3 + 1) - 1 = (ordBase d.val - 1) *
      ((ordBase d.val + 1) * (ordBase d.val ^ 2 + 1)) by ring, Int.natAbs_mul,
      show ∀ a b c : ℕ, a * (b * c) = b * (a * c) by intros; ring] at h3
    have h5 := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hA0) h3
    have h6 := (Nat.mul_dvd_mul_right h2 4).trans h5
    have h7 : (ordBase d.val ^ 2 + 1) % 4 = 2 := by
      have : ordBase d.val ^ 2 % 4 = 1 := by simp [pow_two, Int.mul_emod, h1]
      omega
    have h8 : (8 : ℤ) ∣ (ordBase d.val + 1) * (ordBase d.val ^ 2 + 1) := Int.natCast_dvd.2 h6
    obtain ⟨a, ha⟩ : ∃ a, ordBase d.val + 1 = 4 * a + 2 := ⟨(ordBase d.val + 1) / 4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, ordBase d.val ^ 2 + 1 = 4 * b + 2 := ⟨(ordBase d.val ^ 2 + 1) / 4, by omega⟩
    rw [ha, hb, show (4 * a + 2) * (4 * b + 2) = 8 * (2 * a * b + a + b) + 4 by ring] at h8
    omega
  · -- `Q ≡ 3 mod 4`
    obtain ⟨-, ho3⟩ := (isU_iff h u).2.1 ((hc u hu).2.1 huc)
    have h3 := (hA d 3 q h u x hu hx).2 (by norm_num) ho3
    have h0 : ordBase d.val % 4 = 3 := by omega
    have h4 : 2 ∣ diagNumber d.val := by
      rw [hdg]; exact Nat.dvd_gcd (by norm_num) (by omega)
    have h6 : (2 * 2 : ℕ) ∣ (ordBase d.val ^ 3 - 1).natAbs := (Nat.mul_dvd_mul h2 h4).trans h3
    have h8 := Int.natCast_dvd.2 h6
    have h7 : ordBase d.val ^ 3 % 4 = 3 := by
      simp [pow_succ, Int.mul_emod, h0]
    push_cast at h8
    omega

theorem rPart_two_mod {n : ℕ} (h : n % 4 = 2) : rPart 2 n = 2 := by
  have := rPart_of_form Nat.prime_two (N := n) (M := 1) (m := n / 2) (by omega) (by omega)
  rwa [pow_one] at this

theorem b_04 : B_04 := by
  intro d hd
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, k7, k2, k4, k4o⟩ := data4 hq h
  obtain ⟨-, -, b2, -⟩ := ordBase_abs h
  have hst := h.standard le_rfl
  have hq0 : q.card ≠ 0 := by omega
  have hA0 : (ordBase d - 1).natAbs ≠ 0 := by omega
  have hB0 : (ordBase d + 1).natAbs ≠ 0 := by omega
  have hg0 : Nat.gcd 3 (ordBase d - 1).natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by norm_num)).ne'
  have hS0 := (order_pos d hst).ne'
  have hD0 := (diag_pos d).ne'
  have hc0 : qc (ordBase d) ≠ 0 := by omega
  have hdg := diag4 h
  have h9 : 9 ≤ q.card ^ 2 := by nlinarith
  have main : ∀ r, rPart r (lieOrder d) * rPart r (diagNumber d) = rPart r q.card ^ 6 *
      rPart r (ordBase d - 1).natAbs ^ 3 * rPart r (ordBase d + 1).natAbs ^ 2 *
      rPart r (q.card ^ 2 + 1) * (rPart r (qc (ordBase d)) *
        rPart r (Nat.gcd 3 (ordBase d - 1).natAbs)) := by
    intro r
    rw [← rPart_mul hS0 hD0, ord4_eq h, rPart_mul (by positivity) (by positivity),
      rPart_mul (by positivity) (by positivity), rPart_mul (by positivity) (by positivity),
      rPart_mul (by positivity) (by positivity), rPart_mul hc0 hg0, rPart_pow, rPart_pow, rPart_pow]
  constructor
  · have m2 := main 2
    have e1 : rPart 2 q.card = 1 := rPart_one_of (by omega)
    have e2 : rPart 2 (q.card ^ 2 + 1) = 2 := rPart_two_mod (by omega)
    have e3 : rPart 2 (qc (ordBase d)) = 1 := rPart_one_of k2
    have e4 : rPart 2 (Nat.gcd 3 (ordBase d - 1).natAbs) = 1 :=
      rPart_one_of fun h ↦ absurd (h.trans (Nat.gcd_dvd_left _ _)) (by norm_num)
    rw [e1, e2, e3, e4] at m2
    split_ifs with h1
    · have e5 : diagNumber d = 4 := by rw [hdg]; exact Nat.gcd_eq_left (by omega)
      have e6 : rPart 2 (ordBase d + 1).natAbs = 2 := rPart_two_mod (by omega)
      have e7 : rPart 2 4 = 4 := rPart_of_form Nat.prime_two (M := 2) (m := 1) (by norm_num) (by norm_num)
      rw [e5, e6, e7] at m2
      omega
    · have e5 : diagNumber d = 2 := by
        rw [hdg]
        have h2 : (ordBase d - 1).natAbs % 4 = 2 := by omega
        rw [Nat.gcd_rec, h2]; norm_num
      have e6 : rPart 2 (ordBase d - 1).natAbs = 2 := rPart_two_mod (by omega)
      have e7 : rPart 2 2 = 2 := rPart_two_mod (by norm_num)
      rw [e5, e6, e7] at m2
      omega
  · intro r hr hr2 hrp
    haveI := Fact.mk hr
    rw [b2] at hrp
    rw [b1]
    have hr2' : ¬ r ∣ 2 := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
    have mr := main r
    rw [rPart_one_of (a := q.card) (by
      rw [q.card_def]; exact fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
        (hr.dvd_of_dvd_pow h))), one_pow, one_mul] at mr
    have hX : rPart r (lieOrder d) ≤ rPart r (lieOrder d) * rPart r (diagNumber d) :=
      Nat.le_mul_of_pos_right _ (rPart_pos hr _)
    rw [mr] at hX
    -- `2 r^k ≤ N` for the `r`-part `r^k` of an even `N`
    have half : ∀ N : ℕ, N ≠ 0 → 2 ∣ N → 2 * rPart r N ≤ N := fun N h0 h2 ↦
      Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (((Nat.coprime_primes Nat.prime_two hr).2 hr2.symm).pow_right _) h2 (rPart_dvd r N))
    have hAle : (ordBase d - 1).natAbs ≤ q.card + 1 := by omega
    have hBle : (ordBase d + 1).natAbs ≤ q.card + 1 := by omega
    have hQ1 : r ∣ (ordBase d - 1).natAbs → ((ordBase d : ℤ) : ZMod r) = 1 := fun h ↦ by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 h)
      push_cast at this; exact sub_eq_zero.1 this
    have hQ2 : r ∣ (ordBase d + 1).natAbs → ((ordBase d : ℤ) : ZMod r) = -1 := fun h ↦ by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 h)
      push_cast at this; exact eq_neg_of_add_eq_zero_left this
    have hone : orderOf (-1 : ZMod r) = 2 := by
      rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hr2]
    have hc4 : r ∣ q.card ^ 2 + 1 → orderOf ((ordBase d : ℤ) : ZMod r) = 4 := fun h5 ↦ by
      rw [← k4] at h5
      have h6 := (hr.dvd_mul.1 h5).resolve_left hr2'
      rw [c4, b1] at h6; exact (order_four_iff b0 ho hr).1 h6
    have hg3 : rPart r (Nat.gcd 3 (ordBase d - 1).natAbs) ≤ 3 :=
      (rPart_le hg0).trans (Nat.gcd_le_left _ (by norm_num))
    by_cases rA : r ∣ (ordBase d - 1).natAbs
    · have e1 := hQ1 rA
      rw [rPart_one_of (a := (ordBase d + 1).natAbs) (fun h5 ↦ by
          have := hQ2 h5; rw [← this, e1, orderOf_one] at hone; omega),
        rPart_one_of (a := q.card ^ 2 + 1) (fun h5 ↦ by
          have := hc4 h5; rw [e1, orderOf_one] at this; omega),
        rPart_one_of (a := qc _) (fun h5 ↦ by
          have := (order_three_iff hr).1 h5; rw [e1, orderOf_one] at this; omega)] at hX
      simp only [one_pow, mul_one, one_mul] at hX
      have h5 := half _ hA0 (by omega)
      have h6 : (2 * rPart r (ordBase d - 1).natAbs) ^ 3 ≤ (q.card + 1) ^ 3 :=
        Nat.pow_le_pow_left (h5.trans hAle) 3
      have h7 := Nat.mul_le_mul_left (rPart r (ordBase d - 1).natAbs ^ 3) hg3
      rw [mul_pow] at h6
      omega
    · have rg : rPart r (Nat.gcd 3 (ordBase d - 1).natAbs) = 1 :=
        rPart_one_of fun h ↦ rA (h.trans (Nat.gcd_dvd_right _ _))
      rw [rPart_one_of rA, rg] at hX
      by_cases rB : r ∣ (ordBase d + 1).natAbs
      · have e1 := hQ2 rB
        rw [rPart_one_of (a := q.card ^ 2 + 1) (fun h5 ↦ by
            have := hc4 h5; rw [e1, hone] at this; omega),
          rPart_one_of (a := qc _) (fun h5 ↦ by
            have := (order_three_iff hr).1 h5; rw [e1, hone] at this; omega)] at hX
        have h5 := half _ hB0 (by omega)
        have h6 : (2 * rPart r (ordBase d + 1).natAbs) ^ 2 ≤ (q.card + 1) ^ 2 :=
          Nat.pow_le_pow_left (h5.trans hBle) 2
        rw [mul_pow] at h6
        have h7 : (q.card + 1) ^ 3 = (q.card + 1) ^ 2 * (q.card + 1) := by ring
        have h8 : (q.card + 1) ^ 2 * 4 ≤ (q.card + 1) ^ 2 * (q.card + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [rPart_one_of rB] at hX
        have h7 : 4 * (q.card + 1) ^ 2 ≤ (q.card + 1) ^ 3 := by
          rw [pow_succ _ 2, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have h8 : (q.card + 1) ^ 2 = q.card ^ 2 + 2 * q.card + 1 := by ring
        by_cases r4 : r ∣ q.card ^ 2 + 1
        · rw [rPart_one_of (a := qc _) (fun h5 ↦ by
            have := (order_three_iff hr).1 h5; have := hc4 r4; omega)] at hX
          have h5 := rPart_le (r := r) (a := q.card ^ 2 + 1) (by omega)
          have h6 := half (q.card ^ 2 + 1) (by omega) (by omega)
          omega
        · rw [rPart_one_of r4] at hX
          have h5 := rPart_le (r := r) hc0
          have h6 := (qc_bounds b0).1
          omega

theorem b_05 : B_05 := by
  intro q hq r hr hrp
  haveI := Fact.mk hr
  have f0 := q.exponent_pos
  have hrq : ¬ r ∣ q.card := by
    rw [q.card_def]; exact fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
      (hr.dvd_of_dvd_pow h))
  have key : ∀ d, TypeA d 3 q → r ∣ lieOrder d → ∃ i, (i = 2 ∨ i = 3 ∨ i = 4) ∧
      ((ordBase d : ℤ) : ZMod r) ^ i = 1 := by
    intro d h hd
    have h1 : r ∣ inndiagOrder d := by
      rw [← order_mul_diag d (h.standard le_rfl)]; exact hd.mul_right _
    rw [inndiag4 h] at h1
    have h2 := (hr.dvd_mul.1 h1).resolve_left fun h ↦ hrq (hr.dvd_of_dvd_pow h)
    have h3 : ∀ i : ℕ, r ∣ (ordBase d ^ i - 1).natAbs → ((ordBase d : ℤ) : ZMod r) ^ i = 1 := by
      intro i hi
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 hi)
      push_cast at this; exact sub_eq_zero.1 this
    rcases hr.dvd_mul.1 h2 with h4 | h4
    · exact ⟨2, by simp, h3 2 h4⟩
    · rcases hr.dvd_mul.1 h4 with h4 | h4
      · exact ⟨3, by simp, h3 3 h4⟩
      · exact ⟨4, by simp, h3 4 h4⟩
  have hcast : ((q.card : ℕ) : ZMod r) = (q.p : ZMod r) ^ q.exponent := by
    rw [q.card_def]; push_cast; rfl
  constructor
  · intro hd
    obtain ⟨i, hi, h1⟩ := key _ (.inl rfl) hd
    simp only [ordBase, LieTypeIndex.fieldOrder_A] at h1
    rw [Int.cast_natCast, hcast, ← pow_mul] at h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rcases hi with rfl | rfl | rfl
    · exact .inl (h2.trans ⟨2, by ring⟩)
    · exact .inr (h2.trans (dvd_of_eq (by ring)))
    · exact .inl (h2.trans (dvd_of_eq (by ring)))
  · intro hd
    obtain ⟨i, hi, h1⟩ := key _ (.inr rfl) hd
    simp only [ordBase] at h1
    rw [Int.cast_neg, Int.cast_natCast, hcast] at h1
    have h4 : ∀ j, j = 2 ∨ j = 4 → (-(q.p : ZMod r) ^ q.exponent) ^ j = 1 →
        orderOf (q.p : ZMod r) ∣ 4 * q.exponent := by
      intro j hj h2
      have he : Even j := by rcases hj with rfl | rfl <;> decide
      rw [he.neg_pow, ← pow_mul] at h2
      refine (orderOf_dvd_of_pow_eq_one h2).trans ?_
      rcases hj with rfl | rfl
      · exact ⟨2, by ring⟩
      · exact dvd_of_eq (by ring)
    have main : orderOf (q.p : ZMod r) ∣ 4 * q.exponent ∨
        (orderOf (q.p : ZMod r) ∣ 6 * q.exponent ∧ ¬ orderOf (q.p : ZMod r) ∣ 3 * q.exponent) := by
      rcases hi with rfl | rfl | rfl
      · exact .inl (h4 2 (by simp) h1)
      · by_cases hr2 : r = 2
        · left
          subst hr2
          have hp1 : (q.p : ZMod 2) = 1 := by
            have h5 : q.p % 2 = 1 := Nat.odd_iff.1 (q.prime_p.odd_of_ne_two hq)
            rw [← Nat.div_add_mod q.p 2, h5]; push_cast
            rw [show (2 : ZMod 2) = 0 from rfl]; ring
          rw [hp1, orderOf_one]; exact one_dvd _
        · right
          have h5 : (q.p : ZMod r) ^ (3 * q.exponent) = -1 := by
            rw [Odd.neg_pow (by decide), ← pow_mul] at h1
            rw [mul_comm, ← h1, neg_neg]
          constructor
          · refine orderOf_dvd_of_pow_eq_one ?_
            rw [show 6 * q.exponent = 3 * q.exponent * 2 by ring, pow_mul, h5]; ring
          · intro h6
            rw [orderOf_dvd_iff_pow_eq_one, h5] at h6
            have h7 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h6
            exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1
              ((ZMod.natCast_eq_zero_iff _ _).1 h7))
      · exact .inl (h4 4 (by simp) h1)
    refine ⟨main, fun h5 ↦ ?_⟩
    rcases main with h6 | ⟨-, h6⟩
    · rw [h5] at h6
      have := Nat.dvd_of_mul_dvd_mul_right f0 h6
      omega
    · exact h6 h5.dvd

end Kourovka.Blueprint.TD
