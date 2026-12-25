import KourovkaLean.TrackB.V.Primes
import KourovkaLean.TrackB.LemN2
import KourovkaLean.TrackB.IV.Kind
import KourovkaLean.TrackB.IV.Six

/-!
# Part V: the numbers (`V_cor_num`, `V_4_claim`, `V_4_GL`, `V_5_kind`)

The odd parts of `|S|` are bounded by `core_BD` (Part III): every factor `q^i ± 1` of `|S|` divides
some `q^{2j} - 1`, `j ≤ m`, with different `j`.
-/

namespace Kourovka.Blueprint.TB5

open Allowed Finset TB4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem prod6 (g : ℕ → ℕ) : ∏ j ∈ Icc 1 6, g j = g 1 * g 2 * g 3 * g 4 * g 5 * g 6 := by
  rw [show 6 = 5 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 5 = 4 + 1 from rfl,
    prod_Icc_succ_top (by norm_num), show 4 = 3 + 1 from rfl, prod_Icc_succ_top (by norm_num),
    show 3 = 2 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 2 = 1 + 1 from rfl,
    prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]

theorem prod9 (g : ℕ → ℕ) : ∏ j ∈ Icc 1 9, g j =
    g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 := by
  rw [show 9 = 8 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 8 = 7 + 1 from rfl,
    prod_Icc_succ_top (by norm_num), show 7 = 6 + 1 from rfl, prod_Icc_succ_top (by norm_num), prod6]

theorem prod15 (g : ℕ → ℕ) : ∏ j ∈ Icc 1 15, g j =
    g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 * g 10 * g 11 * g 12 * g 13 * g 14 * g 15 := by
  rw [show 15 = 14 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 14 = 13 + 1 from rfl,
    prod_Icc_succ_top (by norm_num), show 13 = 12 + 1 from rfl, prod_Icc_succ_top (by norm_num),
    show 12 = 11 + 1 from rfl, prod_Icc_succ_top (by norm_num), show 11 = 10 + 1 from rfl,
    prod_Icc_succ_top (by norm_num), show 10 = 9 + 1 from rfl, prod_Icc_succ_top (by norm_num), prod9]

/-- `|S| = q^N R` up to `d`, and `R` divides `∏_{j ≤ m} (q^{2j} - 1)`. -/
theorem v_data {d : LieTypeIndex} (hd : InV d) : ∃ m N R : ℕ, 3 ≤ m ∧
    inndiagOrder d = d.fieldOrder ^ N * R ∧ R ∣ ∏ j ∈ Icc 1 m, (d.fieldOrder ^ (2 * j) - 1) ∧
    topM d = N ∧ 4 * m ≤ N ∧ 24 ≤ N := by
  have cz : ∀ (q : PrimePower) (i : ℕ), q.card ^ i - 1 ∣ q.card ^ (2 * i) - 1 := fun q i ↦ by
    rw [mul_comm, pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (q.card ^ i) 1 2
  have cp : ∀ (q : PrimePower) (i : ℕ), q.card ^ i + 1 ∣ q.card ^ (2 * i) - 1 := fun q i ↦ by
    rw [mul_comm, pow_mul]
    have := Nat.sq_sub_sq (q.card ^ i) 1
    rw [one_pow] at this
    rw [this]; exact dvd_mul_right _ _
  cases d <;> simp only [InV] at hd <;> rename_i q <;>
    simp only [inndiagOrder, LieTypeIndex.fieldOrder, topM]
  case E6 =>
    refine ⟨9, 36, _, by norm_num, rfl, ?_, rfl, by norm_num, by norm_num⟩
    obtain ⟨a, ha⟩ := cz q 5
    obtain ⟨b, hb⟩ := cz q 9
    rw [prod9]
    simp only [Nat.reduceMul] at ha hb ⊢
    rw [ha, hb]
    exact ⟨a * b * (q.card ^ 4 - 1) * (q.card ^ 14 - 1) * (q.card ^ 16 - 1), by ring⟩
  case E7 =>
    refine ⟨9, 63, _, by norm_num, rfl, ?_, rfl, by norm_num, by norm_num⟩
    rw [prod9]
    simp only [Nat.reduceMul]
    exact ⟨(q.card ^ 4 - 1) * (q.card ^ 16 - 1), by ring⟩
  case E8 =>
    refine ⟨15, 120, _, by norm_num, rfl, ?_, rfl, by norm_num, by norm_num⟩
    rw [prod15]
    simp only [Nat.reduceMul]
    exact ⟨(q.card ^ 4 - 1) * (q.card ^ 6 - 1) * (q.card ^ 10 - 1) * (q.card ^ 16 - 1) *
      (q.card ^ 22 - 1) * (q.card ^ 26 - 1) * (q.card ^ 28 - 1), by ring⟩
  case F4 =>
    refine ⟨6, 24, _, by norm_num, rfl, ?_, rfl, by norm_num, by norm_num⟩
    rw [prod6]
    simp only [Nat.reduceMul]
    exact ⟨(q.card ^ 4 - 1) * (q.card ^ 10 - 1), by ring⟩
  case twistedE6 =>
    refine ⟨9, 36, _, by norm_num, rfl, ?_, rfl, by norm_num, by norm_num⟩
    obtain ⟨a, ha⟩ := cp q 5
    obtain ⟨b, hb⟩ := cp q 9
    rw [prod9]
    simp only [Nat.reduceMul] at ha hb ⊢
    rw [ha, hb]
    exact ⟨a * b * (q.card ^ 4 - 1) * (q.card ^ 14 - 1) * (q.card ^ 16 - 1), by ring⟩

theorem v_two {d : LieTypeIndex} (hd : InV d) :
    rPart 2 (lieOrder d) = 2 ^ (d.fieldExponent * topM d) := by
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  have := rPart_char d hv
  rwa [hc, ← topM_eq d ht] at this

/-- `1.58 · log_2 |S|_r < log_2 |S|_2`. -/
theorem claim_lg {d : LieTypeIndex} (hd : InV d) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    1.58 * (((lieOrder d).factorization r : ℝ) * lg r) < ((d.fieldExponent * topM d : ℕ) : ℝ) := by
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  obtain ⟨m, N, R, hm, h1, h2, h3, h4, hN⟩ := v_data hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  have hx : ∀ j ∈ Icc 1 m, ((((2 ^ d.fieldExponent : ℕ) : ℤ) ^ 2) ^ j - 1).natAbs =
      d.fieldOrder ^ (2 * j) - 1 := by
    intro j _
    have h5 : 1 ≤ d.fieldOrder ^ (2 * j) := Nat.one_le_pow _ _ (by rw [hq]; positivity)
    rw [← hq, ← pow_mul]
    have h6 : ((d.fieldOrder ^ (2 * j) : ℕ) : ℤ) = (d.fieldOrder : ℤ) ^ (2 * j) := by push_cast; rfl
    omega
  have hR : R ∣ Pr (((2 ^ d.fieldExponent : ℕ) : ℤ) ^ 2) m := by
    rw [Pr, prod_congr rfl hx]; exact h2
  have hxa : (((2 ^ d.fieldExponent : ℕ) : ℤ) ^ 2).natAbs = 2 ^ (d.fieldExponent * 2) := by
    rw [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
  have hP0 := Pr_ne_zero (pow_ne_one_of (by omega) hxa) m
  have hR0 : R ≠ 0 := by rintro rfl; exact hP0 (Nat.eq_zero_of_zero_dvd hR)
  have hL0 := (lieOrder_pos' d hv).ne'
  have hle : (lieOrder d).factorization r ≤
      (Pr (((2 ^ d.fieldExponent : ℕ) : ℤ) ^ 2) m).factorization r := by
    have h5 : lieOrder d ∣ inndiagOrder d := ⟨_, (diag_mul d hv).symm⟩
    have h6 : inndiagOrder d ≠ 0 := by
      rw [h1]; exact mul_ne_zero (pow_ne_zero _ (by rw [hq]; positivity)) hR0
    refine ((Nat.factorization_le_iff_dvd hL0 h6).2 h5 r).trans ?_
    rw [h1, Nat.factorization_mul (pow_ne_zero _ (by rw [hq]; positivity)) hR0, add_apply, hq,
      ← pow_mul, fact_two_pow hr hr2, zero_add]
    exact (Nat.factorization_le_iff_dvd hR0 hP0).2 hR r
  obtain ⟨c1, c2⟩ := core_BD (r := r) (n := m) hr hr2 hf hm hle
  have hl : 0 ≤ lg (r : ℝ) := Real.logb_nonneg one_lt_two (by exact_mod_cast hr.one_lt.le)
  set z := ((lieOrder d).factorization r : ℝ) * lg r with hz
  have hz0 : 0 ≤ z := mul_nonneg (by positivity) hl
  have hcr : 1.45 ≤ cr r := by unfold cr; split_ifs <;> norm_num
  have hNr : (4 : ℝ) * m ≤ N := by exact_mod_cast h4
  have hN' : (24 : ℝ) ≤ N := by exact_mod_cast hN
  have hfr : (1 : ℝ) ≤ d.fieldExponent := by exact_mod_cast hf
  rw [h3]
  push_cast
  by_cases h : r = 3 ∧ d.fieldExponent = 1
  · have h5 := c2 h.1 h.2
    rw [cr, if_pos h.1] at h5
    rw [h.2, Nat.cast_one, one_mul]
    nlinarith
  · have h5 := c1 h
    have h6 : 1.45 * z ≤ cr r * z := mul_le_mul_of_nonneg_right hcr hz0
    have h7 : (m : ℝ) * 4 * d.fieldExponent ≤ N * d.fieldExponent :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

theorem v_4_claim : V_4_claim := by
  intro d hd r hr hr2
  rw [v_two hd, rPart]
  exact rpow_lt_of_lg hr.pos (claim_lg hd hr hr2)

theorem v_4_GL : V_4_GL := by
  intro d hd r k hr hr2 hk hrk
  have h1 := v_4_claim d hd r hr hr2
  have h2 := iii_L6 r k hr hr2 hk
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  have h3 : (r : ℝ) ^ ((if r = 3 then 1.58 else 1.3) * k : ℝ) ≤ ((r : ℝ) ^ k) ^ (1.58 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)
  have h4 : ((r : ℝ) ^ k) ^ (1.58 : ℝ) ≤ (rPart r (lieOrder d) : ℝ) ^ (1.58 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrk) (by norm_num)
  exact_mod_cast (h2.trans (h3.trans h4)).trans_lt h1

/-! ### `V_5_kind` -/

/-- `|S|² < |S|_2^5`. -/
theorem v_sq {d : LieTypeIndex} (hd : InV d) :
    lieOrder d ^ 2 < 2 ^ (5 * (d.fieldExponent * topM d)) := by
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  obtain ⟨x, hx⟩ : ∃ x, x = d.fieldOrder := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by rw [hx, hq]; exact Nat.le_self_pow (by omega) 2
  have key : ∃ e, inndiagOrder d ≤ x ^ e ∧ 2 * e < 5 * topM d := by
    have s : ∀ i, x ^ i - 1 ≤ x ^ i := fun i ↦ Nat.sub_le _ _
    have t : ∀ i, x ^ i + 1 ≤ x ^ (i + 1) := fun i ↦ by
      have := Nat.one_le_pow i x (by omega)
      rw [pow_succ]; nlinarith
    cases d <;> simp only [InV] at hd <;> rename_i q <;>
      simp only [LieTypeIndex.fieldOrder] at hx <;>
      simp only [inndiagOrder, ← hx, topM]
    case E6 =>
      refine ⟨36 + (2 + 5 + 6 + 8 + 9 + 12), ?_, by norm_num⟩
      simp only [pow_add]
      gcongr <;> exact s _
    case E7 =>
      refine ⟨63 + (2 + 6 + 8 + 10 + 12 + 14 + 18), ?_, by norm_num⟩
      simp only [pow_add]
      gcongr <;> exact s _
    case E8 =>
      refine ⟨120 + (2 + 8 + 12 + 14 + 18 + 20 + 24 + 30), ?_, by norm_num⟩
      simp only [pow_add]
      gcongr <;> exact s _
    case F4 =>
      refine ⟨24 + (2 + 6 + 8 + 12), ?_, by norm_num⟩
      simp only [pow_add]
      gcongr <;> exact s _
    case twistedE6 =>
      refine ⟨36 + (2 + (5 + 1) + 6 + 8 + (9 + 1) + 12), ?_, by norm_num⟩
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (s 2) (t 5)) (s 6)) (s 8)) (t 9)) (s 12))).trans (le_of_eq ?_)
      ring
  obtain ⟨e, he, hlt⟩ := key
  calc lieOrder d ^ 2 ≤ (x ^ e) ^ 2 := Nat.pow_le_pow_left ((Nat.div_le_self _ _).trans he) 2
    _ = x ^ (2 * e) := by rw [← pow_mul, mul_comm]
    _ < x ^ (5 * topM d) := Nat.pow_lt_pow_right (by omega) hlt
    _ = _ := by rw [hx, hq, ← pow_mul]; congr 1; ring

theorem v_numOK {d : LieTypeIndex} (hd : InV d) :
    TB4.NumOK (lieOrder d) (d.fieldExponent * topM d) := by
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  obtain ⟨m, N, R, -, -, -, h3, -, hN⟩ := v_data hd
  have h24 : 24 ≤ d.fieldExponent * topM d := by
    rw [h3]; exact hN.trans (Nat.le_mul_of_pos_left _ hf)
  refine ⟨(lieOrder_pos' d hv).ne', v_two hd, by omega, v_sq hd, fun r hr hr2 ↦ ?_, fun h ↦ ?_⟩
  · have h1 := v_4_claim d hd r hr hr2
    rw [v_two hd] at h1
    have h2 : (1 : ℝ) ≤ rPart r (lieOrder d) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hr.ne_zero)
    refine (Real.rpow_le_rpow_of_exponent_le h2 (by norm_num : (1.45 : ℝ) ≤ 1.58)).trans_lt ?_
    exact_mod_cast h1
  · have h1 := v_two hd
    rw [h, TB4.fact_part] at h1
    have := Nat.pow_right_injective le_rfl h1
    omega

theorem v_5_kind : V_5_kind := by
  intro hC hO _ hOut d hd X _ _ hX hc _
  obtain ⟨d', k, h1, h2, h3, -⟩ := TB4.kind_group hC hO hOut (v_numOK hd) X hX hc
  exact ⟨d', h1, h2, h3⟩

/-! ### `V_cor_num` -/

/-- `9 ∤ Φ9(q)`, and `3 | Φ9(q)` only if `3 | q - 1`; the same for `Φ18(q)` and `q + 1`. -/
theorem nine_mod (q : ℕ) : (3 ∣ q ^ 6 + q ^ 3 + 1 → 3 ∣ q + 2 ∧ ¬ 9 ∣ q ^ 6 + q ^ 3 + 1) ∧
    (3 ∣ q ^ 6 + 8 * q ^ 3 + 1 → 3 ∣ q + 1 ∧ ¬ 9 ∣ q ^ 6 + 8 * q ^ 3 + 1) := by
  have h : ∀ r < 9, (3 ∣ r ^ 6 + r ^ 3 + 1 → 3 ∣ r + 2 ∧ ¬ 9 ∣ r ^ 6 + r ^ 3 + 1) ∧
      (3 ∣ r ^ 6 + 8 * r ^ 3 + 1 → 3 ∣ r + 1 ∧ ¬ 9 ∣ r ^ 6 + 8 * r ^ 3 + 1) := by decide
  have h9 := h (q % 9) (Nat.mod_lt _ (by norm_num))
  have e : (q % 9) ≡ q [MOD 9] := Nat.mod_modEq q 9
  have e1 := ((e.pow 6).add (e.pow 3)).add_right 1
  have e2 := ((e.pow 6).add ((e.pow 3).mul_left 8)).add_right 1
  have d3 : 3 ∣ 9 := by norm_num
  rw [(e1.of_dvd d3).dvd_iff dvd_rfl, e1.dvd_iff dvd_rfl, (e2.of_dvd d3).dvd_iff dvd_rfl,
    e2.dvd_iff dvd_rfl, ((e.of_dvd d3).add_right 2).dvd_iff dvd_rfl,
    ((e.of_dvd d3).add_right 1).dvd_iff dvd_rfl] at h9
  exact h9

theorem cyc_nat (q : ℕ) (hq : 1 ≤ q) : cycVal 9 q = q ^ 6 + q ^ 3 + 1 ∧
    cycVal 18 q + q ^ 3 = q ^ 6 + 1 := by
  obtain ⟨-, -, h9, h18, -⟩ := cyc_int q
  constructor
  · rw [cycVal, h9]
    zify; rw [abs_of_nonneg (by positivity)]
  · rw [cycVal, h18]
    have h1 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 6 := by exact_mod_cast Nat.pow_le_pow_right hq (by norm_num)
    zify; rw [abs_of_nonneg (by linarith)]; ring

/-- A prime that divides `Φ_a(q)`: the part of `a` prime to `r` is less than `r`. -/
theorem pp {r a q : ℕ} (hr : r.Prime) (ha : 0 < a) (h : r ∣ cycVal a q) :
    ∃ k m, a = r ^ k * m ∧ m ≤ r - 1 ∧ (q : ZMod r) ^ m = 1 := by
  haveI := Fact.mk hr
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  by_cases h1 : r ∣ a
  · obtain ⟨k, m, -, h2, h3, h4⟩ := cyclotomic_bad_prime (a := q) hr ha (Int.natCast_dvd.2 h) h1
    exact ⟨k, m, h2, Nat.le_of_dvd hr1 h3, h4⟩
  · have h2 := orderOf_of_dvd_Phi hr h h1
    refine ⟨0, a, by simp, ?_, by rw [← h2, pow_orderOf_eq_one]⟩
    rw [← h2]
    refine Nat.le_of_dvd hr1 (ZMod.orderOf_dvd_card_sub_one ?_)
    intro h0; rw [h0, orderOf_zero] at h2; omega

/-- The common primes that do not occur. -/
theorem pp_no {r a q : ℕ} (hc : (r = 3 ∧ a ∈ [8, 12, 24, 30, 7]) ∨ (r = 5 ∧ a = 24) ∨ (r = 7 ∧ a = 18)) :
    ¬ r ∣ cycVal a q := by
  intro h
  have hr : r.Prime := by rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have ha : 0 < a ∧ a ≤ 30 := by
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    · omega
    · omega
  obtain ⟨k, m, h1, h2, -⟩ := pp hr ha.1 h
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hk : k < 4 := by
    by_contra hk
    have h3 : 3 ^ 4 ≤ r ^ k := (Nat.pow_le_pow_left (by omega) 4).trans
      (Nat.pow_le_pow_right hr.pos (not_lt.1 hk))
    have : r ^ k ≤ r ^ k * m := Nat.le_mul_of_pos_right _ hm
    omega
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    interval_cases k <;> omega
  · interval_cases k <;> omega
  · interval_cases k <;> omega

theorem prime_of_small {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h : r ∣ n)
    (hn : n ∈ [12, 8, 9, 18, 3, 6, 2, 1, 30, 24, 7]) : r = 3 ∨ (r = 5 ∧ n = 30) ∨ (r = 7 ∧ n = 7) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  have h3 : r ≤ 30 := (Nat.le_of_dvd (by omega) h).trans (by omega)
  have h2 := hr.two_le
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases r <;> first | omega | exact absurd hr (by norm_num)

theorem v_cor_num : V_cor_num := by
  intro d hd
  obtain ⟨hv, hc, ht, hq⟩ := v_valid hd
  have hf : 1 ≤ d.fieldExponent := exp_pos d
  have hq0 : d.fieldOrder % 2 = 0 := by
    rw [hq]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have odd1 : ∀ i, 0 < i → ¬ 2 ∣ cycVal i d.fieldOrder := fun i hi ↦ cyc_odd hi hq0
  have o : ∀ {n : ℕ}, ¬ 2 ∣ n → Odd n := fun h ↦ Nat.not_even_iff_odd.1 fun h' ↦ h h'.two_dvd
  have om : ∀ {a b : ℕ}, ¬ 2 ∣ a → ¬ 2 ∣ b → ¬ 2 ∣ a * b := fun h1 h2 h ↦
    (Nat.prime_two.dvd_mul.1 h).elim h1 h2
  cases d <;> simp only [InV] at hd <;> rename_i q <;>
    replace odd1 : ∀ i, 0 < i → ¬ 2 ∣ cycVal i q.card := odd1 <;>
    replace hq0 : q.card % 2 = 0 := hq0 <;>
    have hq2 : 2 ≤ q.card := TD.two_le_card q
  case F4 =>
    refine ⟨o (odd1 12 (by norm_num)), o (odd1 8 (by norm_num)), one_dvd _, one_dvd _, ?_⟩
    simp only [vTorus, diagNumber, Nat.div_one]
    refine Nat.coprime_of_dvd fun r hr h12 h8 ↦ ?_
    have hr2 : r ≠ 2 := by rintro rfl; exact odd1 8 (by norm_num) h8
    rcases two_cyc hr (by norm_num) h12 h8 with h | h
    · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨-, h⟩
      · exact pp_no (.inl ⟨rfl, by simp⟩) h8
      · omega
      · omega
    · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨-, h⟩
      · exact pp_no (.inl ⟨rfl, by simp⟩) h8
      · omega
      · omega
  case E8 =>
    refine ⟨o (odd1 30 (by norm_num)), o (odd1 24 (by norm_num)), one_dvd _, one_dvd _, ?_⟩
    simp only [vTorus, diagNumber, Nat.div_one]
    refine Nat.coprime_of_dvd fun r hr h30 h24 ↦ ?_
    have hr2 : r ≠ 2 := by rintro rfl; exact odd1 24 (by norm_num) h24
    rcases two_cyc hr (by norm_num) h30 h24 with h | h
    · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨rfl, h⟩ | ⟨-, h⟩
      · exact pp_no (.inl ⟨rfl, by simp⟩) h24
      · exact pp_no (.inr (.inl ⟨rfl, rfl⟩)) h24
      · omega
    · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨-, h⟩
      · exact pp_no (.inl ⟨rfl, by simp⟩) h24
      · omega
      · omega
  case E7 =>
    have hd1 : diagNumber (.E7 q) = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    refine ⟨o (om (odd1 18 (by norm_num)) (odd1 2 (by norm_num))),
      o (om (odd1 7 (by norm_num)) (odd1 1 (by norm_num))), hd1 ▸ one_dvd _, hd1 ▸ one_dvd _, ?_⟩
    rw [hd1, Nat.div_one, Nat.div_one]
    simp only [vTorus]
    obtain ⟨-, -, -, -, -, -, i1, i2, -⟩ := cyc_int q.card
    have v1 : cycVal 1 q.card + 1 = q.card := by
      rw [cycVal, i1]; omega
    have v2 : cycVal 2 q.card = q.card + 1 := by
      rw [cycVal, i2]; omega
    refine Nat.coprime_of_dvd fun r hr h1 h2 ↦ ?_
    have hr2 : r ≠ 2 := by rintro rfl; exact om (odd1 7 (by norm_num)) (odd1 1 (by norm_num)) h2
    rcases hr.dvd_mul.1 h1 with h1 | h1 <;> rcases hr.dvd_mul.1 h2 with h2 | h2
    · rcases two_cyc hr (by norm_num) h1 h2 with h | h
      · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨-, h⟩
        · exact pp_no (.inl ⟨rfl, by simp⟩) h2
        · omega
        · omega
      · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨rfl, -⟩
        · exact pp_no (.inl ⟨rfl, by simp⟩) h2
        · omega
        · exact pp_no (.inr (.inr ⟨rfl, rfl⟩)) h1
    · rcases two_cyc hr (by norm_num) h1 h2 with h | h
      · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨-, h⟩
        · have h3 := (cyc_nat q.card (by omega)).2
          have h4 := ((nine_mod q.card).2 (by
            have : q.card ^ 6 + 8 * q.card ^ 3 + 1 = cycVal 18 q.card + 3 * (3 * q.card ^ 3) := by omega
            rw [this]; exact dvd_add h1 (dvd_mul_right _ _))).1
          omega
        · omega
        · omega
      · have := Nat.le_of_dvd one_pos h; have := hr.two_le; omega
    · rcases two_cyc hr (by norm_num) h1 h2 with h | h
      · have := Nat.le_of_dvd two_pos h; have := hr.two_le; omega
      · rcases prime_of_small hr hr2 h (by simp) with rfl | ⟨-, h⟩ | ⟨rfl, -⟩
        · exact pp_no (.inl ⟨rfl, by simp⟩) h2
        · omega
        · obtain ⟨k, m, e1, e2, e3⟩ := pp hr (by norm_num) h2
          have hm : m = 1 := by
            rcases k with _ | _ | k
            · omega
            · omega
            · have : 7 ^ (k + 2) = 49 * 7 ^ k := by ring
              have h5 := Nat.one_le_pow k 7 (by norm_num)
              have h6 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
              nlinarith
          rw [hm, pow_one] at e3
          rw [v2, ← ZMod.natCast_eq_zero_iff] at h1
          push_cast at h1
          rw [e3] at h1
          exact absurd h1 (by decide)
    · rw [v2] at h1
      have h3 := Nat.dvd_sub h1 h2
      rw [show q.card + 1 - cycVal 1 q.card = 2 by omega] at h3
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h3)
  case E6 =>
    obtain ⟨h9, -⟩ := cyc_nat q.card (by omega)
    have n1 := (nine_mod q.card).1
    have c3 := (TB4.cyc_vals q.card (by omega)).1
    have hdg : diagNumber (.E6 q) = 1 ∨ (diagNumber (.E6 q) = 3 ∧ 3 ∣ q.card - 1) := by
      have h1 : diagNumber (.E6 q) ∣ 3 := Nat.gcd_dvd_left _ _
      have h2 : diagNumber (.E6 q) ∣ q.card - 1 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
      · exact .inl h
      · exact .inr ⟨h, h ▸ h2⟩
    have dv : diagNumber (.E6 q) ∣ cycVal 9 q.card ∧ diagNumber (.E6 q) ∣ cycVal 3 q.card := by
      rcases hdg with h | ⟨h, h'⟩
      · rw [h]; exact ⟨one_dvd _, one_dvd _⟩
      · obtain ⟨t, ht⟩ := h'
        have e : q.card = 3 * t + 1 := by omega
        rw [h, h9, c3, e]
        exact ⟨⟨243 * t ^ 6 + 486 * t ^ 5 + 405 * t ^ 4 + 189 * t ^ 3 + 54 * t ^ 2 + 9 * t + 1, by ring⟩,
          ⟨3 * t ^ 2 + 3 * t + 1, by ring⟩⟩
    refine ⟨o (odd1 9 (by norm_num)), o (om (odd1 12 (by norm_num)) (odd1 3 (by norm_num))), dv.1,
      dv.2.mul_left _, ?_⟩
    refine Nat.coprime_of_dvd fun r hr h1 h2 ↦ ?_
    have h1' : r ∣ cycVal 9 q.card := h1.trans (Nat.div_dvd_of_dvd dv.1)
    have h2' : r ∣ cycVal 12 q.card * cycVal 3 q.card :=
      h2.trans (Nat.div_dvd_of_dvd (dv.2.mul_left _))
    have hr2 : r ≠ 2 := by rintro rfl; exact odd1 9 (by norm_num) h1'
    have h3 : r = 3 := by
      have key : r ∣ 9 ∨ r ∣ 12 ∨ r ∣ 3 := by
        rcases hr.dvd_mul.1 h2' with h | h
        · rcases two_cyc hr (by norm_num) h1' h with h | h <;> tauto
        · rcases two_cyc hr (by norm_num) h1' h with h | h <;> tauto
      rcases key with h | h | h <;>
        rcases prime_of_small hr hr2 h (by simp) with h | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    subst h3
    rw [h9] at h1'
    have h4 := n1 h1'
    rcases hdg with h | ⟨h, -⟩
    · have h5 : 3 ∣ diagNumber (.E6 q) := Nat.dvd_gcd dvd_rfl (by omega)
      rw [h] at h5; omega
    · refine h4.2 ?_
      have h5 := Nat.mul_dvd_mul_left 3 h1
      change 3 * 3 ∣ 3 * (cycVal 9 q.card / diagNumber (.E6 q)) at h5
      rw [← h, Nat.mul_div_cancel' dv.1, h, h9] at h5
      exact h5
  case twistedE6 =>
    obtain ⟨-, h18⟩ := cyc_nat q.card (by omega)
    have n1 := (nine_mod q.card).2
    have e18 : q.card ^ 6 + 8 * q.card ^ 3 + 1 = cycVal 18 q.card + 9 * q.card ^ 3 := by omega
    rw [e18] at n1
    have c6 := (TB4.cyc_vals q.card (by omega)).2.1
    have hdg : diagNumber (.twistedE6 q) = 1 ∨ (diagNumber (.twistedE6 q) = 3 ∧ 3 ∣ q.card + 1) := by
      have h1 : diagNumber (.twistedE6 q) ∣ 3 := Nat.gcd_dvd_left _ _
      have h2 : diagNumber (.twistedE6 q) ∣ q.card + 1 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
      · exact .inl h
      · exact .inr ⟨h, h ▸ h2⟩
    have dv : diagNumber (.twistedE6 q) ∣ cycVal 18 q.card ∧
        diagNumber (.twistedE6 q) ∣ cycVal 6 q.card := by
      rcases hdg with h | ⟨h, h'⟩
      · rw [h]; exact ⟨one_dvd _, one_dvd _⟩
      · rw [h]
        have hz : (q.card : ZMod 3) = -1 := by
          have := (ZMod.natCast_eq_zero_iff _ _).2 h'
          push_cast at this; exact eq_neg_of_add_eq_zero_left this
        constructor
        · rw [← ZMod.natCast_eq_zero_iff]
          have h5 := congrArg (Nat.cast : ℕ → ZMod 3) h18
          push_cast at h5
          rw [hz] at h5
          revert h5; generalize ((cycVal 18 q.card : ℕ) : ZMod 3) = y; revert y; decide
        · have h6 : cycVal 6 q.card + q.card = q.card ^ 2 + 1 := by
            have : q.card ≤ q.card ^ 2 := Nat.le_self_pow (by norm_num) _
            omega
          rw [← ZMod.natCast_eq_zero_iff]
          have h5 := congrArg (Nat.cast : ℕ → ZMod 3) h6
          push_cast at h5
          rw [hz] at h5
          revert h5; generalize ((cycVal 6 q.card : ℕ) : ZMod 3) = y; revert y; decide
    refine ⟨o (odd1 18 (by norm_num)), o (om (odd1 12 (by norm_num)) (odd1 6 (by norm_num))), dv.1,
      dv.2.mul_left _, ?_⟩
    refine Nat.coprime_of_dvd fun r hr h1 h2 ↦ ?_
    have h1' : r ∣ cycVal 18 q.card := h1.trans (Nat.div_dvd_of_dvd dv.1)
    have h2' : r ∣ cycVal 12 q.card * cycVal 6 q.card :=
      h2.trans (Nat.div_dvd_of_dvd (dv.2.mul_left _))
    have hr2 : r ≠ 2 := by rintro rfl; exact odd1 18 (by norm_num) h1'
    have h3 : r = 3 := by
      have key : r ∣ 18 ∨ r ∣ 12 ∨ r ∣ 6 := by
        rcases hr.dvd_mul.1 h2' with h | h
        · rcases two_cyc hr (by norm_num) h1' h with h | h <;> tauto
        · rcases two_cyc hr (by norm_num) h1' h with h | h <;> tauto
      rcases key with h | h | h <;>
        rcases prime_of_small hr hr2 h (by simp) with h | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    subst h3
    have h4 := n1 (dvd_add h1' (Dvd.dvd.mul_right (by norm_num) _))
    rcases hdg with h | ⟨h, -⟩
    · have h5 : 3 ∣ diagNumber (.twistedE6 q) := Nat.dvd_gcd dvd_rfl h4.1
      rw [h] at h5; omega
    · refine h4.2 (dvd_add ?_ (dvd_mul_right _ _))
      have h5 := Nat.mul_dvd_mul_left 3 h1
      change 3 * 3 ∣ 3 * (cycVal 18 q.card / diagNumber (.twistedE6 q)) at h5
      rw [← h, Nat.mul_div_cancel' dv.1, h] at h5
      exact h5

end Kourovka.Blueprint.TB5
