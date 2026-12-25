import KourovkaLean.Blueprint.PartV
import KourovkaLean.TrackB.IV.TorCent

/-!
# Part V: the primes `u1`, `u2` and the numbers `P(q)` (`V_primes`)
-/

namespace Kourovka.Blueprint.TB5

open Allowed TB4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem v_valid {d : LieTypeIndex} (hd : InV d) : d.Valid ∧ d.characteristic = 2 ∧ d ≠ .tits ∧
    d.fieldOrder = 2 ^ d.fieldExponent := by
  cases d <;> simp only [InV] at hd <;>
    refine ⟨⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp⟩, hd, by simp, ?_⟩ <;>
    exact card_eq_two_pow hd

/-- the list of the cases -/
theorem v_index {d : LieTypeIndex} (hd : InV d) :
    vIndex d = (12, 8) ∨ vIndex d = (9, 12) ∨ vIndex d = (18, 12) ∨ vIndex d = (18, 7) ∨
      vIndex d = (30, 24) := by
  cases d <;> simp only [InV] at hd <;> simp [vIndex]

theorem ord_pow_two {u e f : ℕ} (hf : 1 ≤ f) (ho : orderOf (2 : ZMod u) = e * f) :
    orderOf ((2 ^ f : ℕ) : ZMod u) = e := by
  push_cast
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [zero_mul] at ho
    by_contra h
    have h1 : 0 < orderOf ((2 : ZMod u) ^ f) := Nat.pos_of_ne_zero h
    have h2 := pow_orderOf_eq_one ((2 : ZMod u) ^ f)
    rw [← pow_mul] at h2
    exact orderOf_eq_zero_iff'.1 ho _ (Nat.mul_pos hf h1) h2
  · rw [orderOf_pow_of_dvd (by omega) (ho ▸ dvd_mul_left f e), ho, Nat.mul_div_cancel _ hf]

theorem ge_thirteen {u q e : ℕ} (hu : u.Prime) (ho : orderOf (q : ZMod u) = e)
    (he : e ∈ [12, 8, 9, 18, 7, 30, 24]) : 13 ≤ u ∧ e + 1 ≤ u := by
  haveI := Fact.mk hu
  have he0 : 2 ≤ e := by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; omega
  have h1 : e ∣ u - 1 := by
    rw [← ho]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h0
    rw [h0, orderOf_zero] at ho; omega
  have h2 := hu.two_le
  have h3 := Nat.le_of_dvd (by omega) h1
  refine ⟨?_, by omega⟩
  by_contra h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
  all_goals
    interval_cases u <;> first | omega | exact absurd hu (by norm_num)

theorem dvd_pow_of_ord {u q e i : ℕ} (hq : 1 ≤ q) (ho : orderOf (q : ZMod u) = e) (h : e ∣ i) :
    u ∣ q ^ i - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero]
  push_cast
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul, ← ho, pow_orderOf_eq_one, one_pow]

theorem v_dvd {d : LieTypeIndex} (hd : InV d) {u : ℕ} (h : IsV1 d u ∨ IsV2 d u) :
    13 ≤ u ∧ u ∣ lieOrder d := by
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hu : u.Prime := h.elim (·.1) (·.1)
  have h13 : 13 ≤ u := by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact (ge_thirteen hu h (by rcases v_index hd with h | h | h | h | h <;> rw [h] <;> simp)).1
    · exact (ge_thirteen hu h (by rcases v_index hd with h | h | h | h | h <;> rw [h] <;> simp)).1
  refine ⟨h13, ?_⟩
  have h1 : u ∣ inndiagOrder d := by
    cases d <;> simp only [InV] at hd <;>
      simp only [IsV1, IsV2, vIndex, LieTypeIndex.fieldOrder] at h <;>
      rename_i q <;> have hq1 : 1 ≤ q.card := (one_le_two.trans (TD.two_le_card q))
    · refine Dvd.dvd.mul_left ?_ _
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact ((dvd_pow_of_ord hq1 h dvd_rfl).mul_left _).mul_right _
      · exact (dvd_pow_of_ord hq1 h dvd_rfl).mul_left _
    · refine Dvd.dvd.mul_left ?_ _
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact (dvd_pow_of_ord hq1 h dvd_rfl).mul_left _
      · exact ((dvd_pow_of_ord hq1 h (show 7 ∣ 14 by norm_num)).mul_left _).mul_right _
    · refine Dvd.dvd.mul_left ?_ _
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact (dvd_pow_of_ord hq1 h dvd_rfl).mul_left _
      · exact ((dvd_pow_of_ord hq1 h dvd_rfl).mul_left _).mul_right _
    · refine Dvd.dvd.mul_left ?_ _
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact (dvd_pow_of_ord hq1 h dvd_rfl).mul_left _
      · exact ((dvd_pow_of_ord hq1 h dvd_rfl).mul_left _).mul_right _
    · refine Dvd.dvd.mul_left ?_ _
      rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
      · have h2 := dvd_pow_of_ord hq1 h dvd_rfl
        have h3 : q.card ^ 18 - 1 = (q.card ^ 9 - 1) * (q.card ^ 9 + 1) := by
          have := Nat.sq_sub_sq (q.card ^ 9) 1
          rw [← pow_mul, one_pow] at this
          rw [this, mul_comm]
        rw [h3] at h2
        have h4 : ¬ u ∣ q.card ^ 9 - 1 := by
          intro h5
          have h6 : ((q.card : ZMod u)) ^ 9 = 1 := by
            have := (ZMod.natCast_eq_zero_iff _ _).2 h5
            rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1), sub_eq_zero] at this
            push_cast at this; exact this
          have := orderOf_dvd_of_pow_eq_one h6
          rw [h] at this; omega
        exact (((hu.dvd_mul.1 h2).resolve_left h4).mul_left _).mul_right _
      · exact (dvd_pow_of_ord hq1 h dvd_rfl).mul_left _
  rw [← diag_mul d hv] at h1
  refine (hu.dvd_mul.1 h1).resolve_right fun h2 ↦ ?_
  have h3 : diagNumber d ∣ 6 := by
    cases d <;> simp only [InV] at hd <;> simp only [diagNumber] <;>
      first | exact one_dvd _ | exact (Nat.gcd_dvd_left _ _).trans (by norm_num)
  have := Nat.le_of_dvd (by norm_num) (h2.trans h3)
  omega

theorem v_primes : V_primes := by
  intro hZ d hd
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  have hidx := v_index hd
  have ex : ∀ e ∈ [12, 8, 9, 18, 7, 30, 24], ∃ u : ℕ, u.Prime ∧
      orderOf (2 : ZMod u) = e * d.fieldExponent ∧ orderOf (d.fieldOrder : ZMod u) = e := by
    intro e he
    have h1 : 7 ≤ e := by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; omega
    have h2 : 7 * 1 ≤ e * d.fieldExponent := Nat.mul_le_mul h1 hf
    obtain ⟨u, hu, ho⟩ := exists_ord_two hZ (m := e * d.fieldExponent) (by omega) (by omega)
    exact ⟨u, hu, ho, by rw [hq]; exact ord_pow_two hf ho⟩
  refine ⟨?_, fun u h ↦ v_dvd hd h, ?_, ?_, ?_⟩
  · obtain ⟨u₁, h1, h2, h3⟩ := ex (vIndex d).1 (by rcases hidx with h | h | h | h | h <;> rw [h] <;> simp)
    obtain ⟨u₂, g1, g2, g3⟩ := ex (vIndex d).2 (by rcases hidx with h | h | h | h | h <;> rw [h] <;> simp)
    exact ⟨u₁, u₂, ⟨h1, by rcases hidx with h | h | h | h | h <;> rw [h] <;> simp, h3⟩,
      ⟨g1, by rcases hidx with h | h | h | h | h <;> rw [h] <;> simp, g3⟩, h2, g2⟩
  · have := rPart_char d hv
    rw [hc] at this
    rw [this, topM_eq d ht, mul_comm]
  · cases d <;> simp only [InV] at hd <;> simp [topM]
  · cases d <;> simp only [InV] at hd <;> simp only [topM, vIndex] <;> first | decide | skip

/-! ### The numbers `P(q)` -/

/-- `Φ_i(q)` is odd for `q` even. -/
theorem cyc_odd {i q : ℕ} (hi : 0 < i) (hq : q % 2 = 0) : ¬ 2 ∣ cycVal i q := by
  intro h
  have h1 : (2 : ℤ) ∣ (Polynomial.cyclotomic i ℤ).eval (q : ℤ) := by
    have := Int.natCast_dvd.2 h; exact this
  have h2 : (2 : ℤ) ∣ (q : ℤ) - 0 := by omega
  have h3 := h2.trans (Polynomial.sub_dvd_eval_sub (q : ℤ) 0 (Polynomial.cyclotomic i ℤ))
  have h4 := (dvd_sub_right h1).1 h3
  rcases Nat.lt_or_ge i 2 with h5 | h5
  · obtain rfl : i = 1 := by omega
    simp at h4
  · have h6 : (Polynomial.cyclotomic i ℤ).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ h5]
    rw [h6] at h4; omega

/-- A common prime of `Φ_a(q)`, `Φ_b(q)`, `a ≠ b`, divides `a` or `b`. -/
theorem two_cyc {r a b q : ℕ} (hr : r.Prime) (hab : a ≠ b) (h1 : r ∣ cycVal a q)
    (h2 : r ∣ cycVal b q) : r ∣ a ∨ r ∣ b := by
  by_contra h
  rw [not_or] at h
  exact hab ((orderOf_of_dvd_Phi hr h1 h.1).symm.trans (orderOf_of_dvd_Phi hr h2 h.2))

/-- The values as integers. -/
theorem cyc_int (q : ℕ) :
    ((Polynomial.cyclotomic 8 ℤ).eval (q : ℤ) = (q : ℤ) ^ 4 + 1) ∧
    ((Polynomial.cyclotomic 12 ℤ).eval (q : ℤ) = (q : ℤ) ^ 4 - q ^ 2 + 1) ∧
    ((Polynomial.cyclotomic 9 ℤ).eval (q : ℤ) = (q : ℤ) ^ 6 + q ^ 3 + 1) ∧
    ((Polynomial.cyclotomic 18 ℤ).eval (q : ℤ) = (q : ℤ) ^ 6 - q ^ 3 + 1) ∧
    ((Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) = (q : ℤ) ^ 2 + q + 1) ∧
    ((Polynomial.cyclotomic 6 ℤ).eval (q : ℤ) = (q : ℤ) ^ 2 - q + 1) ∧
    ((Polynomial.cyclotomic 1 ℤ).eval (q : ℤ) = (q : ℤ) - 1) ∧
    ((Polynomial.cyclotomic 2 ℤ).eval (q : ℤ) = (q : ℤ) + 1) ∧
    ((Polynomial.cyclotomic 24 ℤ).eval (q : ℤ) = (q : ℤ) ^ 8 - q ^ 4 + 1) ∧
    ((Polynomial.cyclotomic 7 ℤ).eval (q : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ 7 - 1) ∧
    ((Polynomial.cyclotomic 30 ℤ).eval (q : ℤ) * ((q : ℤ) ^ 5 + 1) * ((q : ℤ) ^ 2 - q + 1) =
      (q : ℤ) ^ 10 - q ^ 5 + 1 + ((Polynomial.cyclotomic 30 ℤ).eval (q : ℤ) * ((q : ℤ) ^ 5 + 1) * ((q : ℤ) ^ 2 - q + 1) -
        ((q : ℤ) ^ 10 - q ^ 5 + 1))) := by
  have e2 : ∀ n, 2 ∣ n → (Polynomial.cyclotomic (n * 2) ℤ).eval (q : ℤ) =
      (Polynomial.cyclotomic n ℤ).eval ((q : ℤ) ^ 2) := fun n hn ↦ by
    rw [← Polynomial.expand_cyclotomic_of_dvd hn ℤ, Polynomial.expand_eval]
  have e3 : ∀ n, 3 ∣ n → (Polynomial.cyclotomic (n * 3) ℤ).eval (q : ℤ) =
      (Polynomial.cyclotomic n ℤ).eval ((q : ℤ) ^ 3) := fun n hn ↦ by
    rw [← Polynomial.expand_cyclotomic_of_dvd hn ℤ, Polynomial.expand_eval]
  have e6 : ∀ x : ℤ, (Polynomial.cyclotomic 6 ℤ).eval x = x ^ 2 - x + 1 := fun x ↦ by
    rw [Polynomial.cyclotomic_six]; simp
  have e3' : ∀ x : ℤ, (Polynomial.cyclotomic 3 ℤ).eval x = x ^ 2 + x + 1 := fun x ↦ by
    rw [Polynomial.cyclotomic_three]; simp
  have e12 : ∀ x : ℤ, (Polynomial.cyclotomic 12 ℤ).eval x = x ^ 4 - x ^ 2 + 1 := fun x ↦ by
    rw [show (12 : ℕ) = 6 * 2 from rfl,
      ← Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℤ,
      Polynomial.expand_eval, e6]; ring
  have e4 : ∀ x : ℤ, (Polynomial.cyclotomic 4 ℤ).eval x = x ^ 2 + 1 := fun x ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl,
      ← Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 2 by norm_num) ℤ,
      Polynomial.expand_eval, Polynomial.cyclotomic_two]; simp
  refine ⟨?_, e12 _, ?_, ?_, e3' _, e6 _, by simp, by rw [Polynomial.cyclotomic_two]; simp, ?_, ?_, by ring⟩
  · rw [show (8 : ℕ) = 4 * 2 from rfl, e2 4 (by norm_num), e4]; ring
  · rw [show (9 : ℕ) = 3 * 3 from rfl, e3 3 (by norm_num), e3']; ring
  · rw [show (18 : ℕ) = 6 * 3 from rfl, e3 6 (by norm_num), e6]; ring
  · rw [show (24 : ℕ) = 12 * 2 from rfl, e2 12 (by norm_num), e12]; ring
  · haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have := congrArg (Polynomial.eval (q : ℤ)) (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ 7)
    simpa using this

end Kourovka.Blueprint.TB5
