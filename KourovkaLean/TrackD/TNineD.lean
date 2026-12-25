import KourovkaLean.TrackD.TNineA
import KourovkaLean.TrackD.BFive

/-!
# Part T1, Proposition 9: `T1_9D`, `T1_9`

The bound (10) of the source is replaced by: `|Inndiag T|³ u⁶ ≤ u^{8N}` for all types except `A₁`,
`A₂`, `A₃`, `²A₂`, `²A₃`, `B₂`, `²G₂`, against `|S| ≥ q⁸/4`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

set_option maxRecDepth 100000

/-- (6): `(u^i - 1)(u^j + 1) ≤ u^{i+j}` for `i ≤ j`. -/
theorem pair_le {u i j : ℕ} (hu : 1 ≤ u) (hij : i ≤ j) : (u ^ i - 1) * (u ^ j + 1) ≤ u ^ (i + j) := by
  have h1 : u ^ i ≤ u ^ j := Nat.pow_le_pow_right hu hij
  have h2 := Nat.one_le_pow i u hu
  obtain ⟨x, hx⟩ : ∃ x, u ^ i = x + 1 := ⟨u ^ i - 1, by omega⟩
  rw [pow_add, hx, Nat.add_sub_cancel]
  rw [hx] at h1
  nlinarith

/-- The types that need a separate argument. -/
def Small : LieTypeIndex → Prop
  | .A n _ | .twistedA n _ => n ≤ 3
  | .B n _ => n = 2
  | .reeG2 _ => True
  | _ => False

theorem inndiag_cube (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2)
    (hs : ¬ Small d) : inndiagOrder d ^ 3 * d.fieldOrder ^ 6 ≤ d.fieldOrder ^ (8 * lieN d) := by
  have key : ∀ (Q N a R : ℕ), 1 ≤ Q → R ≤ Q ^ a → 3 * (N + a) + 6 ≤ 8 * N →
      (Q ^ N * R) ^ 3 * Q ^ 6 ≤ Q ^ (8 * N) := by
    intro Q N a R hQ h1 h2
    calc (Q ^ N * R) ^ 3 * Q ^ 6 ≤ (Q ^ N * Q ^ a) ^ 3 * Q ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 3)
      _ = Q ^ (3 * (N + a) + 6) := by ring
      _ ≤ _ := Nat.pow_le_pow_right hQ h2
  have s : ∀ (Q i : ℕ), Q ^ i - 1 ≤ Q ^ i := fun Q i ↦ Nat.sub_le _ _
  have hB : ∀ (Q k : ℕ), ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) ≤ Q ^ (k * (k + 1)) := fun Q k ↦ by
    rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ s _ _
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q =>
    simp only [LieTypeIndex.characteristic_A] at hc
    simp only [Small] at hs
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_A, lieN]
    have h1 : ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) ≤ q.card ^ ∑ i ∈ Icc 2 (n + 1), i :=
      prod_pow_le _ _ _ fun i _ ↦ s _ _
    have h2 := sum_Icc_two n
    have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    refine key _ _ _ _ (by omega) h1 ?_
    nlinarith
  | twistedA n q =>
    simp only [LieTypeIndex.characteristic_twistedA] at hc
    simp only [Small] at hs
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedA, lieN]
    have p1 := pair_le (u := q.card) (i := 2) (j := 3) (by omega) (by norm_num)
    have p2 := pair_le (u := q.card) (i := 4) (j := 5) (by omega) (by norm_num)
    have e2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := by simp [twistedFactor]
    have e3 : twistedFactor q.card 3 = q.card ^ 3 + 1 := by
      simp [twistedFactor, show ¬ Even 3 by decide]
    have e4 : twistedFactor q.card 4 = q.card ^ 4 - 1 := by
      simp [twistedFactor, show Even 4 by decide]
    have e5 : twistedFactor q.card 5 = q.card ^ 5 + 1 := by
      simp [twistedFactor, show ¬ Even 5 by decide]
    have e6 : twistedFactor q.card 6 = q.card ^ 6 - 1 := by
      simp [twistedFactor, show Even 6 by decide]
    have e14 : ∏ i ∈ Icc 2 5, twistedFactor q.card i ≤ q.card ^ 14 := by
      rw [show Icc 2 5 = {2, 3, 4, 5} by decide, prod_insert (by decide), prod_insert (by decide),
        prod_pair (by norm_num), e2, e3, e4, e5, ← mul_assoc]
      calc _ ≤ q.card ^ (2 + 3) * q.card ^ (4 + 5) := Nat.mul_le_mul p1 p2
        _ = _ := by rw [← pow_add]
    rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | h6
    · exact key _ _ 14 _ (by omega) e14 (by norm_num)
    · refine key _ _ 20 _ (by omega) ?_ (by norm_num)
      rw [show Icc 2 (5 + 1) = insert 6 (Icc 2 5) by decide, prod_insert (by decide), e6]
      calc _ ≤ q.card ^ 6 * q.card ^ 14 := Nat.mul_le_mul (s _ _) e14
        _ = _ := by rw [← pow_add]
    · have h1 : ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i ≤ q.card ^ ∑ i ∈ Icc 2 (n + 1), (i + 1) :=
        prod_pow_le _ _ _ fun i _ ↦ twistedFactor_le hQ _
      have h2 := sum_Icc_two n
      have h3 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      refine key _ _ _ _ (by omega) h1 ?_
      rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        show n + 1 + 1 - 2 = n by omega]
      nlinarith
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.characteristic_C] at hc
    simp only [Small] at hs
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, lieN]
    have h3 : 3 ≤ n := by omega
    exact key _ _ _ _ (by omega) (hB _ _) (by nlinarith)
  | D n q =>
    simp only [LieTypeIndex.characteristic_D] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_D, lieN]
    have h6 : 4 ≤ n := hd
    rw [mul_assoc]
    refine key _ _ (n + (n - 1) * (n - 1 + 1)) _ (by omega) ?_ ?_
    · rw [pow_add]; exact Nat.mul_le_mul (s _ _) (hB _ _)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | twistedD n q =>
    simp only [LieTypeIndex.characteristic_twistedD] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedD, lieN]
    have h6 : 4 ≤ n := hd
    rw [mul_assoc]
    refine key _ _ (n + 1 + (n - 1) * (n - 1 + 1)) _ (by omega) ?_ ?_
    · rw [pow_add]; exact Nat.mul_le_mul (add_one_le_pow hQ _) (hB _ _)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  | E6 q =>
    simp only [LieTypeIndex.characteristic_E6] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E6, lieN]
    refine key _ _ (2 + 5 + 6 + 8 + 9 + 12) _ (by omega) ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact s _ _
  | twistedE6 q =>
    simp only [LieTypeIndex.characteristic_twistedE6] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedE6, lieN]
    refine key _ _ (2 + (5 + 1) + 6 + 8 + (9 + 1) + 12) _ (by omega) ?_ (by norm_num)
    calc _ ≤ q.card ^ 2 * q.card ^ (5 + 1) * q.card ^ 6 * q.card ^ 8 *
          q.card ^ (9 + 1) * q.card ^ 12 := by
          gcongr <;> first | exact s _ _ | exact add_one_le_pow hQ _
      _ = _ := by simp only [pow_add]
  | E7 q =>
    simp only [LieTypeIndex.characteristic_E7] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E7, lieN]
    refine key _ _ (2 + 6 + 8 + 10 + 12 + 14 + 18) _ (by omega) ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact s _ _
  | E8 q =>
    simp only [LieTypeIndex.characteristic_E8] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_E8, lieN]
    refine key _ _ (2 + 8 + 12 + 14 + 18 + 20 + 24 + 30) _ (by omega) ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact s _ _
  | F4 q =>
    simp only [LieTypeIndex.characteristic_F4] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_F4, lieN]
    refine key _ _ (2 + 6 + 8 + 12) _ (by omega) ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact s _ _
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_G2, lieN]
    refine key _ _ (2 + 6) _ (by omega) ?_ (by norm_num)
    simp only [pow_add]
    gcongr <;> exact s _ _
  | trialityD4 q =>
    simp only [LieTypeIndex.characteristic_trialityD4] at hc
    have hQ := three_le_card hc
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_trialityD4, lieN]
    refine key _ _ (10 + 6 + 2) _ (by omega) ?_ (by norm_num)
    have h1 : q.card ^ 8 + q.card ^ 4 + 1 ≤ q.card ^ 10 := by
      have := add_one_le_pow hQ 4
      have h2 : q.card ^ (4 + 1) ≤ q.card ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : q.card ^ 10 = q.card ^ 8 * (q.card * q.card) := by ring
      have h4 := Nat.mul_le_mul_left (q.card ^ 8) (Nat.mul_le_mul hQ hQ)
      rw [h3]
      omega
    have e : q.card ^ (10 + 6 + 2) = q.card ^ 10 * q.card ^ 6 * q.card ^ 2 := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 (s _ _)) (s _ _)
  | reeG2 m => exact absurd trivial hs
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

/-- `|S| ≥ q⁸/4`. -/
theorem t1_lower {d : LieTypeIndex} {q : PrimePower} (hq : q.p ≠ 2) (h : TypeA d 2 q) :
    q.card ^ 8 ≤ 4 * lieOrder d := by
  have hq3 := three_le_card hq
  have h1 := order_mul_diag d (h.standard2 hq)
  have h2 : diagNumber d ≤ 3 := by rw [diag_Q h]; exact Nat.gcd_le_left _ (by norm_num)
  have h3 : q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) ≤ inndiagOrder d := by
    have hI : Icc 2 (2 + 1) = {2, 3} := by decide
    rcases h with rfl | rfl
    · simp only [inndiagOrder, hI]
      rw [prod_pair (by norm_num)]
    · simp only [inndiagOrder, hI]
      rw [prod_pair (by norm_num)]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp [twistedFactor]) ?_)
      simp only [twistedFactor, show ¬ Even 3 by decide, if_false]; omega
  obtain ⟨x, hx⟩ : ∃ x, q.card ^ 2 = x + 1 := ⟨q.card ^ 2 - 1, by
    have := Nat.one_le_pow 2 q.card (by omega); omega⟩
  obtain ⟨y, hy⟩ : ∃ y, q.card ^ 3 = y + 1 := ⟨q.card ^ 3 - 1, by
    have := Nat.one_le_pow 3 q.card (by omega); omega⟩
  have h9 : 9 ≤ q.card ^ 2 := by nlinarith
  have h27 : 27 ≤ q.card ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hq3 3
  -- `3 q⁵ ≤ 4 (q²-1)(q³-1)`
  have h4 : 3 * (q.card ^ 2 * q.card ^ 3) ≤ 4 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) := by
    rw [hx, hy, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hx] at h9; rw [hy] at h27
    nlinarith
  have h5 : 3 * q.card ^ 8 ≤ 4 * (lieOrder d * diagNumber d) := by
    calc 3 * q.card ^ 8 = q.card ^ 3 * (3 * (q.card ^ 2 * q.card ^ 3)) := by ring
      _ ≤ q.card ^ 3 * (4 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1))) := Nat.mul_le_mul_left _ h4
      _ = 4 * (q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1))) := by ring
      _ ≤ 4 * inndiagOrder d := Nat.mul_le_mul_left _ h3
      _ = _ := by rw [h1]
  have h6 : lieOrder d * diagNumber d ≤ lieOrder d * 3 := Nat.mul_le_mul_left _ h2
  omega

/-- `A₃(u)`, `²A₃(u)`, `u = 3, 5, 7`, against `q = u²`. -/
theorem A3_check : ∀ u ∈ [3, 5, 7], ∀ m ∈ [1, 2],
    ∀ o ∈ [u ^ 6 * (∏ i ∈ Icc 2 4, (u ^ i - 1)) / Nat.gcd 4 (u - 1),
      u ^ 6 * (∏ i ∈ Icc 2 4, twistedFactor u i) / Nat.gcd 4 (u + 1)],
    o * m ≠ ord3A (u ^ 2) ∧ o * m ≠ ord3U (u ^ 2) := by
  decide +kernel

/-- `|PSL_3(q)|` and `|PSU_3(q)|` are different, also up to a factor 2. -/
theorem cross {q : PrimePower} (hq : q.p ≠ 2) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    lieOrder (.A 2 q) * m ≠ lieOrder (.twistedA 2 q) ∧
      lieOrder (.twistedA 2 q) * m ≠ lieOrder (.A 2 q) := by
  have hq3 := three_le_card hq
  have h1 := order_mul_diag (.A 2 q) (TypeA.standard2 (.inl rfl) hq)
  have h2 := order_mul_diag (.twistedA 2 q) (TypeA.standard2 (.inr rfl) hq)
  have hI : Icc 2 (2 + 1) = {2, 3} := by decide
  simp only [inndiagOrder, hI] at h1 h2
  rw [prod_pair (by norm_num)] at h1 h2
  have e2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := by simp [twistedFactor]
  have e3 : twistedFactor q.card 3 = q.card ^ 3 + 1 := by
    simp [twistedFactor, show ¬ Even 3 by decide]
  rw [e2, e3] at h2
  set P := lieOrder (.A 2 q)
  set U := lieOrder (.twistedA 2 q)
  have h27 : 27 ≤ q.card ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hq3 3
  have hpos : 0 < q.card ^ (2 * (2 + 1) / 2) * (q.card ^ 2 - 1) := by
    have : 9 ≤ q.card ^ 2 := by nlinarith
    exact Nat.mul_pos (by positivity) (by omega)
  set Z := q.card ^ (2 * (2 + 1) / 2) * (q.card ^ 2 - 1) with hZ
  have h1' : P * diagNumber (.A 2 q) = Z * (q.card ^ 3 - 1) := by rw [h1, hZ]; ring
  have h2' : U * diagNumber (.twistedA 2 q) = Z * (q.card ^ 3 + 1) := by rw [h2, hZ]; ring
  have hd1 : diagNumber (.A 2 q) = Nat.gcd 3 (q.card - 1) := rfl
  have hd2 : diagNumber (.twistedA 2 q) = Nat.gcd 3 (q.card + 1) := rfl
  rw [hd1] at h1'; rw [hd2] at h2'
  constructor
  · intro h
    have h3 : Z * ((q.card ^ 3 - 1) * m * Nat.gcd 3 (q.card + 1)) =
        Z * ((q.card ^ 3 + 1) * Nat.gcd 3 (q.card - 1)) := by
      calc _ = Z * (q.card ^ 3 - 1) * m * Nat.gcd 3 (q.card + 1) := by ring
        _ = P * m * Nat.gcd 3 (q.card + 1) * Nat.gcd 3 (q.card - 1) := by rw [← h1']; ring
        _ = _ := by rw [h, h2']; ring
    have h4 := Nat.eq_of_mul_eq_mul_left hpos h3
    rcases gcd3 (q.card - 1) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases gcd3 (q.card + 1) with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;> rw [g1, g3] at h4 <;>
      rcases hm with rfl | rfl <;> omega
  · intro h
    have h3 : Z * ((q.card ^ 3 + 1) * m * Nat.gcd 3 (q.card - 1)) =
        Z * ((q.card ^ 3 - 1) * Nat.gcd 3 (q.card + 1)) := by
      calc _ = Z * (q.card ^ 3 + 1) * m * Nat.gcd 3 (q.card - 1) := by ring
        _ = U * m * Nat.gcd 3 (q.card - 1) * Nat.gcd 3 (q.card + 1) := by rw [← h2']; ring
        _ = _ := by rw [h, h1']; ring
    have h4 := Nat.eq_of_mul_eq_mul_left hpos h3
    rcases gcd3 (q.card - 1) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases gcd3 (q.card + 1) with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;> rw [g1, g3] at h4 <;>
      rcases hm with rfl | rfl <;> omega

theorem t1_9D : T1_9D := by
  intro d d' hd hd' hch m hm heq
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, b2, b3, -, -, b6⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have hst := h.standard2 hq
  rw [b2] at hch
  have hp := q.prime_p
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hq
  have hp3 : 3 ≤ q.p := by have := hp.two_le; omega
  have a0 := d'.fieldExponent_pos
  have hT0 := order_pos d' hd'
  -- `hN = 3f`
  have hN : d'.fieldExponent * lieN d' = q.exponent * 3 := by
    have ht : d ≠ .tits := by rcases h with h | h <;> rw [h] <;> simp
    have v1 := rPart_char d hst
    rw [b2, b3, ← topM_eq d ht, b6] at v1
    have v2 := rPart_char d' hd'
    rw [hch] at v2
    have hm0 : m ≠ 0 := by omega
    have hpm : ¬ q.p ∣ m := fun h1 ↦ by have := Nat.le_of_dvd (by omega) h1; omega
    rw [← heq, rPart_mul hT0.ne' hm0, rPart_one_of hpm, mul_one, v2] at v1
    exact Nat.pow_right_injective hp.two_le v1
  have hu : d'.fieldOrder ^ lieN d' = q.card ^ 3 := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, hch, ← pow_mul, hN, q.card_def, ← pow_mul]
  have hu3 : 3 ≤ d'.fieldOrder := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, hch]
    exact hp3.trans (Nat.le_self_pow a0.ne' _)
  have hlow := t1_lower hq h
  have hin : lieOrder d' ≤ inndiagOrder d' := Nat.div_le_self _ _
  -- `q⁸ ≤ 8 |Inndiag T|`
  have h8 : q.card ^ 8 ≤ 8 * inndiagOrder d' := by
    rcases hm with rfl | rfl <;> omega
  have h8c := Nat.pow_le_pow_left h8 3
  rw [mul_pow] at h8c
  have hq24 : (q.card ^ 8) ^ 3 = d'.fieldOrder ^ (8 * lieN d') := by
    rw [mul_comm 8, pow_mul _ (lieN d'), hu]; ring
  by_cases hs : Small d'
  swap
  · exfalso
    have h1 := inndiag_cube d' hd' hc2 hs
    rw [← hq24] at h1
    have h2 : 729 ≤ d'.fieldOrder ^ 6 := by
      calc 729 = 3 ^ 6 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left hu3 6
    have h3 := Nat.mul_le_mul_left (inndiagOrder d' ^ 3) h2
    have h4 : 0 < inndiagOrder d' ^ 3 := by have := hT0.trans_le hin; positivity
    omega
  have hor := t1_ord_or h
  have hm' : m ∈ [1, 2] := by rcases hm with rfl | rfl <;> simp
  have same : ∀ q' : PrimePower, q'.p = q.p → q'.exponent = q.exponent → q' = q := fun q' h1 h2 ↦
    PrimePower.ext h1 h2
  have m1 : lieOrder d * m = lieOrder d → m = 1 := fun h1 ↦
    Nat.eq_of_mul_eq_mul_left (order_pos d hst) (by rw [h1, mul_one])
  have sm : ∀ u : ℕ, 3 ≤ u → u ^ 3 ≤ 512 → u % 2 = 1 → u ∈ [3, 5, 7] := by
    intro u h1 h2 h3
    have : u < 9 := by
      by_contra h4
      have := Nat.pow_le_pow_left (by omega : 9 ≤ u) 3
      omega
    have : u = 3 ∨ u = 5 ∨ u = 7 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rw [LieTypeIndex.inStandardRange_iff] at hd'
  cases d' with
  | A n q' =>
    simp only [Small, LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A,
      LieTypeIndex.fieldOrder_A, lieN] at *
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · -- `A₁(q³)`
      exfalso
      have e1 : q'.card = q.card ^ 3 := by simpa using hu
      have h1 := order_mul_diag (.A 1 q') (by rw [LieTypeIndex.inStandardRange_iff]; exact hd')
      have h2 : diagNumber (.A 1 q') ≤ 2 := Nat.gcd_le_left _ two_pos
      simp only [inndiagOrder, Icc_self, prod_singleton, e1] at h1
      have h3 : lieOrder d ≤ q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) := by
        rcases h with h | h
        · rw [h, (t1_ord3 q).1]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
        · rw [h, (t1_ord3 q).2]; exact Nat.div_le_self _ _
      obtain ⟨y, hy⟩ : ∃ y, q.card ^ 3 = y + 1 := ⟨q.card ^ 3 - 1, by
        have := Nat.one_le_pow 3 q.card (by omega); omega⟩
      have e2 : (q.card ^ 3) ^ (1 + 1) - 1 = (q.card ^ 3 - 1) * (q.card ^ 3 + 1) := by
        rw [mul_comm]; simpa using Nat.sq_sub_sq (q.card ^ 3) 1
      have e3 : (q.card ^ 3) ^ (1 * (1 + 1) / 2) = q.card ^ 3 := by norm_num
      rw [e2, e3] at h1
      have h4 : lieOrder (.A 1 q') ≤ lieOrder d := by
        rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h5 : q.card ^ 3 * (q.card ^ 3 + 1) * (q.card ^ 3 - 1) ≤
          q.card ^ 3 * (q.card ^ 3 + 1) * (2 * (q.card ^ 2 - 1)) := by
        calc _ = lieOrder (.A 1 q') * diagNumber (.A 1 q') := by rw [h1]; ring
          _ ≤ q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) * 2 :=
              Nat.mul_le_mul (h4.trans h3) h2
          _ = _ := by ring
      have h6 := Nat.le_of_mul_le_mul_left h5 (by positivity)
      have h7 : q.card ^ 3 = q.card ^ 2 * q.card := by ring
      have h9 : q.card ^ 2 * 3 ≤ q.card ^ 2 * q.card := Nat.mul_le_mul_left _ hq3
      have h10 : 9 ≤ q.card ^ 2 := by nlinarith
      omega
    · -- `A₂(q)`
      have e1 := same q' hch (by omega)
      rw [e1] at heq ⊢
      rcases h with h | h
      · exact ⟨m1 (by rw [h] at heq ⊢; exact heq), h.symm⟩
      · exact absurd (h ▸ heq) (cross hq hm).1
    · -- `A₃(u)`, `q = u²`
      exfalso
      have e1 : q.card = q'.card ^ 2 := by
        rw [q.card_def, q'.card_def, hch, ← pow_mul]; congr 1; omega
      have h1 : inndiagOrder (.A 3 q') ≤ q'.card ^ 15 := by
        simp only [inndiagOrder]
        rw [show Icc 2 (3 + 1) = {2, 3, 4} by decide, prod_insert (by decide), prod_pair (by norm_num)]
        calc _ ≤ q'.card ^ (3 * (3 + 1) / 2) * (q'.card ^ 2 * (q'.card ^ 3 * q'.card ^ 4)) := by
              gcongr <;> exact Nat.sub_le _ _
          _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
      have h2 := Nat.pow_le_pow_left h1 3
      have h4 : q'.card ^ 45 * q'.card ^ 3 ≤ q'.card ^ 45 * 512 := by
        calc _ = q'.card ^ (8 * (3 * (3 + 1) / 2)) := by rw [← pow_add]
          _ ≤ 512 * (q'.card ^ 15) ^ 3 := by rw [← hq24]; omega
          _ = _ := by ring
      have h5 := sm _ hu3 (Nat.le_of_mul_le_mul_left h4 (by positivity)) (odd_card hc2)
      have h6 := A3_check _ h5 m hm' (lieOrder (.A 3 q')) (by
        simp only [lieOrder, inndiagOrder, diagNumber]; simp)
      rw [heq, ← e1] at h6
      exact hor.elim h6.1 h6.2
  | twistedA n q' =>
    simp only [Small, LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldOrder_twistedA, lieN] at *
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · have e1 := same q' hch (by omega)
      rw [e1] at heq ⊢
      rcases h with h | h
      · exact absurd (h ▸ heq) (cross hq hm).2
      · exact ⟨m1 (by rw [h] at heq ⊢; exact heq), h.symm⟩
    · exfalso
      have e1 : q.card = q'.card ^ 2 := by
        rw [q.card_def, q'.card_def, hch, ← pow_mul]; congr 1; omega
      have h1 : inndiagOrder (.twistedA 3 q') ≤ q'.card ^ 15 := by
        simp only [inndiagOrder]
        have e2 : twistedFactor q'.card 2 = q'.card ^ 2 - 1 := by simp [twistedFactor]
        have e3 : twistedFactor q'.card 3 = q'.card ^ 3 + 1 := by
          simp [twistedFactor, show ¬ Even 3 by decide]
        have e4 : twistedFactor q'.card 4 = q'.card ^ 4 - 1 := by
          simp [twistedFactor, show Even 4 by decide]
        rw [show Icc 2 (3 + 1) = {2, 3, 4} by decide, prod_insert (by decide), prod_pair (by norm_num),
          e2, e3, e4, ← mul_assoc (q'.card ^ 2 - 1)]
        calc _ ≤ q'.card ^ (3 * (3 + 1) / 2) * (q'.card ^ (2 + 3) * q'.card ^ 4) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair_le (by omega) (by norm_num))
                (Nat.sub_le _ _))
          _ = _ := by rw [← pow_add, ← pow_add]
      have h2 := Nat.pow_le_pow_left h1 3
      have h4 : q'.card ^ 45 * q'.card ^ 3 ≤ q'.card ^ 45 * 512 := by
        calc _ = q'.card ^ (8 * (3 * (3 + 1) / 2)) := by rw [← pow_add]
          _ ≤ 512 * (q'.card ^ 15) ^ 3 := by rw [← hq24]; omega
          _ = _ := by ring
      have h5 := sm _ hu3 (Nat.le_of_mul_le_mul_left h4 (by positivity)) (odd_card hc2)
      have h6 := A3_check _ h5 m hm' (lieOrder (.twistedA 3 q')) (by
        simp only [lieOrder, inndiagOrder, diagNumber]; simp)
      rw [heq, ← e1] at h6
      exact hor.elim h6.1 h6.2
  | B n q' =>
    exfalso
    simp only [Small, LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.fieldOrder_B, lieN] at *
    subst hs
    have h1 : inndiagOrder (.B 2 q') ≤ q'.card ^ 10 := by
      simp only [inndiagOrder]
      rw [show Icc 1 2 = {1, 2} by decide, prod_pair (by norm_num)]
      calc _ ≤ q'.card ^ 2 ^ 2 * (q'.card ^ (2 * 1) * q'.card ^ (2 * 2)) := by
            gcongr <;> exact Nat.sub_le _ _
        _ = _ := by ring
    have h2 := Nat.pow_le_pow_left h1 3
    have h4 : q'.card ^ 30 * q'.card ^ 2 ≤ q'.card ^ 30 * 512 := by
      calc _ = q'.card ^ (8 * 2 ^ 2) := by ring
        _ ≤ 512 * (q'.card ^ 10) ^ 3 := by rw [← hq24]; omega
        _ = _ := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
    have h6 : 27 ≤ q'.card := by
      rw [q'.card_def, hch]
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ q.p ^ 3 := Nat.pow_le_pow_left hp3 3
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    nlinarith
  | reeG2 k =>
    exfalso
    simp only [LieTypeIndex.fieldOrder_reeG2, lieN] at *
    have h6 : 27 ≤ 3 ^ (2 * k + 1) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : inndiagOrder (.reeG2 k) ≤ (3 ^ (2 * k + 1)) ^ 7 := by
      simp only [inndiagOrder]
      set u := 3 ^ (2 * k + 1)
      have := pair_le (u := u) (i := 1) (j := 3) (by omega) (by norm_num)
      rw [pow_one, mul_comm] at this
      calc _ ≤ u ^ 3 * u ^ (1 + 3) := Nat.mul_le_mul_left _ this
        _ = _ := by rw [← pow_add]
    set u := 3 ^ (2 * k + 1)
    have h2 := Nat.pow_le_pow_left h1 3
    have h4 : u ^ 21 * u ^ 3 ≤ u ^ 21 * 512 := by
      calc _ = u ^ (8 * 3) := by rw [← pow_add]
        _ ≤ 512 * (u ^ 7) ^ 3 := by rw [← hq24]; omega
        _ = _ := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
    have h7 := Nat.pow_le_pow_left h6 3
    omega
  | C n q' | D n q' | twistedD n q' | E6 q' | twistedE6 q' | E7 q' | E8 q' | F4 q' | G2 q'
  | trialityD4 q' | suzuki k | reeF4 k | tits => exact absurd hs id

theorem t1_9 : T1_9 := by
  intro hC hO d hd T _ hT m hm heq
  haveI := hT.1
  haveI := hT.2.1
  rcases hC T with ⟨hcy, -⟩ | ⟨k, hk5, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · have hcA : Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 := card_Alt k (by omega)
    rw [Nat.card_congr e.toEquiv, hcA] at heq
    exact absurd heq (t1_9A d.val hd k m hk5 hm)
  · rw [Nat.card_congr e.toEquiv, hO d'] at heq
    by_cases hch : d'.val.characteristic = d.val.characteristic
    · obtain ⟨h1, h2⟩ := t1_9D d.val d'.val hd d'.2.1 hch m hm heq
      obtain rfl : d' = d := Subtype.ext h2
      exact ⟨h1, ⟨e⟩⟩
    · exact absurd heq (t1_9C d.val d'.val hd d'.2.1 hch m hm)
  · rw [hs.1] at heq
    exact absurd heq ((t1_9B d.val hd m hm).1 s)

end Kourovka.Blueprint.TD
