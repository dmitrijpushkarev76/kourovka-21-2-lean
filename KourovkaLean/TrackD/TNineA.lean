import KourovkaLean.TrackD.QNum
import KourovkaLean.TrackD.BSmall

/-!
# Part T1, Proposition 9: `T1_9A`, `T1_9B`, `T1_9C`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

set_option maxRecDepth 100000

/-- `|PSL_3(Q)|`, `|PSU_3(Q)|`. -/
def ord3A (Q : ℕ) : ℕ := Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) / Nat.gcd 3 (Q - 1)
def ord3U (Q : ℕ) : ℕ := Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 + 1)) / Nat.gcd 3 (Q + 1)

theorem t1_ord3 (q : PrimePower) :
    lieOrder (.A 2 q) = ord3A q.card ∧ lieOrder (.twistedA 2 q) = ord3U q.card := by
  have h : Icc 2 (2 + 1) = {2, 3} := by decide
  constructor
  · simp only [lieOrder, inndiagOrder, diagNumber, h, ord3A]
    rw [prod_pair (by norm_num)]
  · simp only [lieOrder, inndiagOrder, diagNumber, h, ord3U]
    rw [prod_pair (by norm_num)]
    simp [twistedFactor, show ¬ Even 3 by decide]

theorem t1_ord_or {d : LieTypeIndex} {q : PrimePower} (h : TypeA d 2 q) :
    lieOrder d = ord3A q.card ∨ lieOrder d = ord3U q.card := by
  rcases h with rfl | rfl
  · exact .inl (t1_ord3 q).1
  · exact .inr (t1_ord3 q).2

/-- `q³` divides `|S|`, `|S| < q⁸`. -/
theorem t1_q3 {d : LieTypeIndex} (hd : InT1 d) {q : PrimePower} (hq : q.p ≠ 2) (h : TypeA d 2 q) :
    q.card ^ 3 ∣ lieOrder d ∧ lieOrder d < q.card ^ 8 := by
  have h1 := (t1_order d hd).2
  rw [(ordBase_abs h).2.1] at h1
  exact ⟨t1_ord_eq h hq ▸ ((dvd_mul_right _ _).mul_right _).mul_right _,
    (Nat.le_mul_of_pos_right _ (diag_pos d)).trans_lt h1⟩

theorem coprime_two {q : PrimePower} (hq : q.p ≠ 2) (k : ℕ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    Nat.Coprime (q.card ^ k) m := by
  rcases hm with rfl | rfl
  · exact Nat.coprime_one_right _
  · refine Nat.Coprime.pow_left _ ?_
    rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff]; exact odd_card hq

theorem fact_cube_gt : ∀ k : ℕ, 9 ≤ k → 8 * 81 ^ (k - 1) < k.factorial ^ 3 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, Nat.add_sub_cancel]
    have h1 : 81 ^ k = 81 * 81 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have h2 : 81 ≤ (k + 1) ^ 3 := by
      calc 81 ≤ 10 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
    calc 8 * 81 ^ k = 81 * (8 * 81 ^ (k - 1)) := by rw [h1]; ring
      _ < 81 * k.factorial ^ 3 := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ _ := Nat.mul_le_mul_right _ h2

theorem t1_9A : T1_9A := by
  intro d hd k m hk hm heq
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨h3, h8⟩ := t1_q3 hd hq h
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  have f0 := q.exponent_pos
  have hf2 := Nat.div_mul_cancel (Nat.dvd_factorial two_pos (by omega : 2 ≤ k))
  have h1 : (q.p - 1) * (q.exponent * 3) ≤ k - 1 := by
    refine pow_dvd_factorial q.prime_p ?_
    rw [pow_mul, ← q.card_def]
    refine Dvd.dvd.trans ?_ (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega : 2 ≤ k)))
    exact (coprime_two hq 3 hm).dvd_of_dvd_mul_right (heq ▸ h3)
  have h2 : k.factorial / 2 ≤ lieOrder d := by
    rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
  rcases Nat.lt_or_ge k 9 with hk9 | hk9
  · -- `q = 3`
    have h4 : q.p = 3 := by
      by_contra h5
      have : 3 * (1 * 3) ≤ (q.p - 1) * (q.exponent * 3) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 3 f0)
      omega
    have h5 : q.exponent = 1 := by rw [h4] at h1; omega
    have h6 : q.card = 3 := by rw [q.card_def, h4, h5]; norm_num
    have h7 := t1_ord_or h
    rw [h6] at h7
    have : ∀ k < 9, 5 ≤ k → ∀ m ∈ [1, 2], k.factorial / 2 * m ≠ ord3A 3 ∧
        k.factorial / 2 * m ≠ ord3U 3 := by decide +kernel
    have h9 := this k hk9 hk m (by rcases hm with rfl | rfl <;> simp)
    rw [heq] at h9
    exact h7.elim h9.1 h9.2
  · have h4 : (q.card ^ 8) ^ 3 ≤ 81 ^ (k - 1) := by
      calc (q.card ^ 8) ^ 3 = (q.p ^ 2) ^ (4 * (q.exponent * 3)) := by
            rw [q.card_def, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (3 ^ (q.p - 1)) ^ (4 * (q.exponent * 3)) := Nat.pow_le_pow_left (sq_le_three_pow hp3) _
        _ = 3 ^ (4 * ((q.p - 1) * (q.exponent * 3))) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 3 ^ (4 * (k - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = _ := by rw [pow_mul]; norm_num
    have h5 := fact_cube_gt k hk9
    have h6 : k.factorial < 2 * q.card ^ 8 := by omega
    have h7 := Nat.pow_lt_pow_left h6 (by norm_num : 3 ≠ 0)
    rw [mul_pow] at h7
    omega

/-! ### Sporadic groups -/

theorem spor_check3 (s : SporadicName) : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 8, ∀ m ∈ [1, 2], sporadicOrder s * m ≠ ord3A (p ^ f) ∧
      sporadicOrder s * m ≠ ord3U (p ^ f) := by
  cases s <;> decide +kernel

theorem tits_check3 : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ f < 8, ∀ m ∈ [1, 2], lieOrder .tits * m ≠ ord3A (p ^ f) ∧
      lieOrder .tits * m ≠ ord3U (p ^ f) := by
  decide +kernel

theorem t1_9B : T1_9B := by
  intro d hd m hm
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨h3, -⟩ := t1_q3 hd hq h
  have f0 := q.exponent_pos
  have hm' : m ∈ [1, 2] := by rcases hm with rfl | rfl <;> simp
  have key : ∀ N : ℕ, N ∣ sporM → N * m = lieOrder d →
      q.p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 71] ∧ q.exponent < 8 := by
    intro N hN heq
    have h1 : q.card ^ 3 ∣ sporM :=
      ((coprime_two hq 3 hm).dvd_of_dvd_mul_right (heq ▸ h3)).trans hN
    have h4 := spor_prime q.prime_p (((p_dvd_card q).trans (dvd_pow_self _ (by norm_num))).trans h1)
    refine ⟨h4, ?_⟩
    by_contra h6
    have h7 : q.p ^ 24 ∣ sporM := by
      refine Dvd.dvd.trans ?_ h1
      rw [q.card_def, ← pow_mul]; exact pow_dvd_pow _ (by omega)
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 24 ∣ sporM) _ h4 hq h7
  constructor
  · intro s heq
    obtain ⟨h1, h2⟩ := key _ (spor_dvd s) heq
    have h9 := spor_check3 s _ h1 _ h2 m hm'
    rw [heq, ← q.card_def] at h9
    exact (t1_ord_or h).elim h9.1 h9.2
  · intro heq
    obtain ⟨h1, h2⟩ := key _ (by decide +kernel) heq
    have h9 := tits_check3 _ h1 _ h2 m hm'
    rw [heq, ← q.card_def] at h9
    exact (t1_ord_or h).elim h9.1 h9.2

/-! ### Lie type, characteristic `r ≠ p` -/

/-- `(|S|, p)` for `q = 3, 5, 7`. -/
def list6 : List (ℕ × ℕ) := [(5616, 3), (6048, 3), (372000, 5), (126000, 5), (1876896, 7),
  (5663616, 7)]

def M6 : ℕ := 2 ^ 7 * 3 ^ 3 * 5 ^ 3 * 7 ^ 3 * 13 * 19 * 31 * 43

def Ne6 (r o : ℕ) : Prop := ∀ x ∈ list6, r = x.2 ∨ (o * 1 ≠ x.1 ∧ o * 2 ≠ x.1)

instance (r o : ℕ) : Decidable (Ne6 r o) := by unfold Ne6; infer_instance

theorem n6A : ∀ r ∈ [2, 3, 5, 7, 13, 19, 31, 43], ∀ n < 4, ∀ a < 8, 1 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ M6 →
    Ne6 r ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((r ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (r ^ a - 1)) ∧
    Ne6 r ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (r ^ a) i) /
        Nat.gcd (n + 1) (r ^ a + 1)) := by
  decide +kernel

theorem n6B : ∀ r ∈ [2, 3, 5, 7, 13, 19, 31, 43], ∀ n < 3, ∀ a < 8, 2 ≤ n → 1 ≤ a →
    r ^ (a * n ^ 2) ∣ M6 →
    Ne6 r ((r ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((r ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (r ^ a - 1)) := by
  decide +kernel

theorem n6G : (∀ r ∈ [2, 3, 5, 7, 13, 19, 31, 43], r ^ 6 ∣ M6 →
      Ne6 r ((r ^ 1) ^ 6 * (((r ^ 1) ^ 2 - 1) * ((r ^ 1) ^ 6 - 1)) / 1)) ∧
    ∀ m < 2, Ne6 2 ((2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) *
      (2 ^ (2 * m + 1) - 1)) / 1) := by
  decide +kernel

theorem six_lie {d : LieTypeIndex} (hd : d.InStandardRange) {x : ℕ × ℕ} (hx : x ∈ list6)
    (hdx : lieOrder d ∣ x.1) (hc : d.characteristic ≠ x.2) :
    lieOrder d * 1 ≠ x.1 ∧ lieOrder d * 2 ≠ x.1 := by
  suffices h : Ne6 d.characteristic (lieOrder d) from (h x hx).resolve_left hc
  have hX : lieOrder d ∣ M6 := hdx.trans ((by decide +kernel : ∀ x ∈ list6, x.1 ∣ M6) x hx)
  have hr := d.characteristic_prime
  obtain ⟨m, hm, -⟩ := order_form d hd
  have hdv : d.characteristic ^ (d.fieldExponent * lieN d) ∣ M6 := (Dvd.intro _ hm.symm).trans hX
  clear hm hdx hc
  have hmem : 1 ≤ d.fieldExponent * lieN d →
      d.characteristic ∈ [2, 3, 5, 7, 13, 19, 31, 43] ∧ d.fieldExponent * lieN d < 8 := by
    intro h1
    have h2 : d.characteristic ∣ M6 := (dvd_pow_self _ (by omega)).trans hdv
    have h3 : d.characteristic ∈ [2, 3, 5, 7, 13, 19, 31, 43] := by
      have pp : ∀ {s : ℕ}, s.Prime → d.characteristic ∣ s → d.characteristic = s := fun hs h ↦
        (Nat.prime_dvd_prime_iff_eq hr hs).1 h
      simp only [M6, hr.dvd_mul] at h2
      rcases h2 with ((((((h | h) | h) | h) | h) | h) | h) | h
      · have := pp Nat.prime_two (hr.dvd_of_dvd_pow h); simp [this]
      · have := pp Nat.prime_three (hr.dvd_of_dvd_pow h); simp [this]
      · have := pp Nat.prime_five (hr.dvd_of_dvd_pow h); simp [this]
      · have := pp (by norm_num : Nat.Prime 7) (hr.dvd_of_dvd_pow h); simp [this]
      · have := pp (by norm_num : Nat.Prime 13) h; simp [this]
      · have := pp (by norm_num : Nat.Prime 19) h; simp [this]
      · have := pp (by norm_num : Nat.Prime 31) h; simp [this]
      · have := pp (by norm_num : Nat.Prime 43) h; simp [this]
    refine ⟨h3, ?_⟩
    by_contra h4
    have h5 : d.characteristic ^ 8 ∣ M6 := (pow_dvd_pow _ (by omega)).trans hdv
    exact (by decide +kernel : ∀ r ∈ [2, 3, 5, 7, 13, 19, 31, 43], ¬ r ^ 8 ∣ M6) _ h3 h5
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | A n q | twistedA n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A,
      LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, lieN] at hdv hmem ⊢
    have h0 := q.exponent_pos
    have hn1 : 1 ≤ n := by omega
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    have h3 : 1 * 1 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h7 : q.exponent < 8 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.mul_le_mul (show 4 ≤ n by omega) (show 5 ≤ n + 1 by omega)
      nlinarith [show 10 ≤ n * (n + 1) / 2 by omega]
    have h := n6A _ h4 n h8 q.exponent h7 hn1 h0 hdv
    simp only [lieOrder, inndiagOrder, diagNumber, q.card_def]
    first | exact h.1 | exact h.2
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, lieN] at hdv hmem ⊢
    have h0 := q.exponent_pos
    have hn2 : 2 ≤ n := by omega
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have h3 : 1 * 1 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul h0 (by omega)
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h7 : q.exponent < 8 := by nlinarith
    have h8 : n < 3 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 2
      nlinarith
    have h := n6B _ h4 n h8 q.exponent h7 hn2 h0 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def] using h
  | D n q | twistedD n q =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedD, lieN] at hmem
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul q.exponent_pos h2
    have := (hmem (by omega)).2
    omega
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q | trialityD4 q =>
    exfalso
    have h0 := q.exponent_pos
    simp only [LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.fieldExponent_trialityD4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, lieN] at hdv hmem ⊢
    have h0 := q.exponent_pos
    obtain ⟨h4, h5⟩ := hmem (by omega)
    have h6 : q.exponent = 1 := by omega
    rw [h6, one_mul] at hdv
    have h := n6G.1 _ h4 hdv
    simpa only [lieOrder, inndiagOrder, diagNumber, q.card_def, h6] using h
  | suzuki m =>
    simp only [LieTypeIndex.characteristic_suzuki, LieTypeIndex.fieldExponent_suzuki, lieN] at hmem ⊢
    have := (hmem (by omega)).2
    have h := n6G.2 m (by omega)
    simpa only [lieOrder, inndiagOrder, diagNumber] using h
  | reeG2 m | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4, lieN] at hmem
    have := (hmem (by omega)).2
    omega
  | tits =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_tits, lieN] at hmem
    have := (hmem (by omega)).2
    omega

/-! The inequalities (C1) to (C5), with `x = q`, `A = |Q-1|`, `B = |Q+1|`, `X = |T|_r`. -/

section
variable {x A B c X : ℕ} (hx : 9 ≤ x) (hAB : (A = x - 1 ∧ B = x + 1) ∨ (A = x + 1 ∧ B = x - 1))
include hx hAB

theorem c_one (hc : c ≤ x ^ 2 + x + 1) (h1 : X ≤ c) (h : x ^ 3 * A ^ 2 * B * c < 2 * X ^ 3) :
    False := by
  have h2 : x ^ 3 * A ^ 2 * B * c < 2 * c ^ 2 * c := by
    calc _ < 2 * X ^ 3 := h
      _ ≤ 2 * c ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h4 : c ^ 2 ≤ (2 * x ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
  have h8 : x ≤ 2 * A := by omega
  have h9 : 8 * 8 ≤ A * B := Nat.mul_le_mul (by omega) (by omega)
  have h10 : A * 64 ≤ A * (A * B) := Nat.mul_le_mul_left _ h9
  have h7 : 8 * x ≤ A ^ 2 * B := by rw [pow_two, mul_assoc]; omega
  have h11 : x ^ 3 * (8 * x) ≤ x ^ 3 * (A ^ 2 * B) := Nat.mul_le_mul_left _ h7
  have e1 : (2 * x ^ 2) ^ 2 = 4 * (x ^ 3 * x) := by ring
  have e2 : x ^ 3 * (8 * x) = 8 * (x ^ 3 * x) := by ring
  rw [e1] at h4
  rw [mul_assoc] at h3
  rw [e2] at h11
  omega

theorem c_four (c7 : 7 ≤ c) (h1 : X ≤ 4 * B) (h : x ^ 3 * A ^ 2 * B * c < 2 * X ^ 3) : False := by
  have h2 : x ^ 3 * A ^ 2 * c * B < 128 * B ^ 2 * B := by
    calc _ = x ^ 3 * A ^ 2 * B * c := by ring
      _ < 2 * X ^ 3 := h
      _ ≤ 2 * (4 * B) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h5 : B ^ 2 ≤ (2 * A) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : 9 ^ 3 * 7 ≤ x ^ 3 * c := Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) c7
  have h7 : 9 ^ 3 * 7 * A ^ 2 ≤ x ^ 3 * c * A ^ 2 := Nat.mul_le_mul_right _ h6
  have h8 : x ^ 3 * A ^ 2 * c = x ^ 3 * c * A ^ 2 := by ring
  have hA0 : 0 < A := by omega
  have h9 : 0 < A ^ 2 := by positivity
  rw [mul_pow] at h5
  omega

theorem c_five (hA4 : A % 4 = 0) (hc : x ^ 2 + 1 ≤ 3 * c + x) (h1 : X ≤ 2 * A ^ 2)
    (h : x ^ 3 * A ^ 2 * B * c < 2 * X ^ 3) : False := by
  have h2 : x ^ 3 * B * c * A ^ 2 < 16 * A ^ 4 * A ^ 2 := by
    calc _ = x ^ 3 * A ^ 2 * B * c := by ring
      _ < 2 * X ^ 3 := h
      _ ≤ 2 * (2 * A ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have h5 : A ^ 3 * A ≤ x ^ 3 * B := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by omega)
    have h6 : 16 ≤ c := by nlinarith
    have h7 := Nat.mul_le_mul h5 h6
    have h8 : A ^ 3 * A * 16 = 16 * A ^ 4 := by ring
    omega
  · have hA12 : 12 ≤ A := by omega
    have h5 : 11 * A ≤ 12 * x := by omega
    have h6 : 10 * A ≤ 12 * B := by omega
    have h7 : 36 ≤ c := by
      have : 11 ≤ x := by omega
      nlinarith
    have h8 := Nat.pow_le_pow_left h5 3
    rw [mul_pow, mul_pow] at h8
    have h9 := Nat.mul_le_mul (Nat.mul_le_mul h8 h6) h7
    have e3 : 11 ^ 3 * A ^ 3 * (10 * A) * 36 = 479160 * A ^ 4 := by ring
    have e4 : 12 ^ 3 * x ^ 3 * (12 * B) * c = 20736 * (x ^ 3 * B * c) := by ring
    rw [e3, e4] at h9
    omega

theorem c_two (c7 : 7 ≤ c) (h1 : 4 * X ≤ A ^ 2) (h : x ^ 3 * A ^ 2 * B * c < 2 * X ^ 3) : False := by
  have hA0 : 0 < A := by omega
  have h2 : 32 * (x ^ 3 * B * c) * (2 * A ^ 2) < 2 * A ^ 4 * (2 * A ^ 2) := by
    calc _ = 64 * (x ^ 3 * A ^ 2 * B * c) := by ring
      _ < 64 * (2 * X ^ 3) := by omega
      _ = 2 * (4 * X) ^ 3 := by ring
      _ ≤ 2 * (A ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ ≤ 2 * A ^ 4 * (2 * A ^ 2) := by
        have : 0 ≤ A ^ 6 := Nat.zero_le _
        calc 2 * (A ^ 2) ^ 3 = 2 * A ^ 6 := by ring
          _ ≤ 4 * A ^ 6 := by omega
          _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h5 : A ^ 3 * A ≤ (2 * x) ^ 3 * (2 * B) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by omega)
  have e1 : (2 * x) ^ 3 * (2 * B) = 16 * (x ^ 3 * B) := by ring
  have e2 : A ^ 4 = A ^ 3 * A := by ring
  have h6 : x ^ 3 * B * 7 ≤ x ^ 3 * B * c := Nat.mul_le_mul_left _ c7
  omega

theorem c_three (c7 : 7 ≤ c) (h1 : 2 * X ≤ B) (h : x ^ 3 * A ^ 2 * B * c < 2 * X ^ 3) : False := by
  have h2 : 4 * (x ^ 3 * A ^ 2 * c) * (2 * B) < B ^ 2 * (2 * B) := by
    calc _ = 8 * (x ^ 3 * A ^ 2 * B * c) := by ring
      _ < 8 * (2 * X ^ 3) := by omega
      _ = 2 * (2 * X) ^ 3 := by ring
      _ ≤ 2 * B ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h5 : B ^ 2 ≤ (2 * A) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : 1 * 7 ≤ x ^ 3 * c := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) c7
  have h7 : 7 * A ^ 2 ≤ x ^ 3 * c * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h8 : x ^ 3 * A ^ 2 * c = x ^ 3 * c * A ^ 2 := by ring
  rw [mul_pow] at h5
  omega

end

theorem t1_9C : T1_9C := by
  intro d d' hd hd' hch m hm heq
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ho := odd_card hq
  have hdv : lieOrder d' ∣ lieOrder d := heq ▸ dvd_mul_right _ _
  rcases Nat.lt_or_ge q.card 9 with hq9 | hq9
  · -- `q = 3, 5, 7`
    have h1 := t1_ord_or h
    have hp : ∀ p : ℕ, p.Prime → q.card = p → d'.characteristic ≠ p := by
      intro p hp h2 h3
      refine hch ?_
      rw [h3, b2, ← (Nat.prime_dvd_prime_iff_eq q.prime_p hp).1 (h2 ▸ p_dvd_card q)]
    have key : ∀ x ∈ list6, lieOrder d = x.1 → d'.characteristic ≠ x.2 → False := by
      intro x hx h2 h3
      have h4 := six_lie hd' hx (h2 ▸ hdv) h3
      rw [← h2] at h4
      rcases hm with rfl | rfl
      · exact h4.1 heq
      · exact h4.2 heq
    have hq' : q.card = 3 ∨ q.card = 5 ∨ q.card = 7 := by omega
    rcases hq' with e | e | e <;> rw [e] at h1
    · have hp' := hp 3 Nat.prime_three e
      rcases h1 with h1 | h1
      · exact key (5616, 3) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
      · exact key (6048, 3) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
    · have hp' := hp 5 Nat.prime_five e
      rcases h1 with h1 | h1
      · exact key (372000, 5) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
      · exact key (126000, 5) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
    · have hp' := hp 7 (by norm_num) e
      rcases h1 with h1 | h1
      · exact key (1876896, 7) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
      · exact key (5663616, 7) (by simp [list6]) (h1.trans (by decide +kernel)) hp'
  -- `q ≥ 9`
  have hord := t1_ord_eq h hq
  have hr := d'.characteristic_prime
  rw [b2] at hch
  set r := d'.characteristic with hrd
  set Q := ordBase d with hQ
  set A := (Q - 1).natAbs with hA
  set B := (Q + 1).natAbs with hB
  have hS0 : lieOrder d ≠ 0 := (order_pos d (h.standard2 hq)).ne'
  have hAB : (A = q.card - 1 ∧ B = q.card + 1) ∨ (A = q.card + 1 ∧ B = q.card - 1) :=
    AB b0 (by omega)
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have c7 := qc_ge b0 hq3 ho
  have hc0 : qc Q ≠ 0 := by omega
  obtain ⟨c1, c2⟩ := qc_bounds b0
  have hq0 : q.card ≠ 0 := by omega
  have hrq : ¬ r ∣ q.card := by
    rw [q.card_def]; exact fun h ↦ hch ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
      (hr.dvd_of_dvd_pow h))
  -- `|S| < 2 X³`, `X ≤ |S|_r`
  obtain ⟨X, hX1, hX2, hX3⟩ : ∃ X, 1 < X ∧ X ≤ rPart r (lieOrder d) ∧ lieOrder d < 2 * X ^ 3 := by
    refine ⟨rPart r (lieOrder d'), ?_, rPart_mono hr hS0 hdv, ?_⟩
    · rw [rPart_char d' hd']
      refine Nat.one_lt_pow ?_ hr.one_lt
      have h1 := d'.fieldExponent_pos
      intro h2
      have h3 := lie_cube d' hd'
      rw [rPart_char d' hd', h2] at h3
      have h4 := order_pos d' hd'
      norm_num at h3; omega
    · rw [← heq]
      have := lie_cube d' hd'
      rw [← hrd] at this
      rcases hm with rfl | rfl <;> omega
  have hrp : rPart r (lieOrder d) = rPart r A ^ 2 * rPart r B * rPart r (qc Q) := by
    rw [hord, rPart_mul (by positivity) hc0, rPart_mul (by positivity) hB0,
      rPart_mul (by positivity) (by positivity), rPart_pow, rPart_pow, rPart_one_of hrq, one_pow,
      one_mul]
  rw [hrp] at hX2
  rw [hord] at hX3
  have hcop : ∀ t : ℕ, t.Prime → t ∣ qc Q → ¬ t ∣ A ∧ ¬ t ∣ B := by
    intro t ht h1
    have h2 := not_dvd_pow_of_ord ((order_three_iff ht).1 h1) (i := 2) (by norm_num)
    rw [show Q ^ 2 - 1 = (Q - 1) * (Q + 1) by ring, Int.natAbs_mul] at h2
    exact ⟨fun h3 ↦ h2 (h3.mul_right _), fun h3 ↦ h2 (h3.mul_left _)⟩
  by_cases hrc : r ∣ qc Q
  · obtain ⟨n1, n2⟩ := hcop r hr hrc
    rw [rPart_one_of n1, rPart_one_of n2, one_pow, one_mul, one_mul] at hX2
    exact c_one hq9 hAB c1 (hX2.trans (rPart_le hc0)) hX3
  rw [rPart_one_of hrc, mul_one] at hX2
  by_cases hr2 : r = 2
  · rw [hr2] at hX2
    by_cases h4 : A % 4 = 2
    · rw [rPart_two_mod h4] at hX2
      exact c_four hq9 hAB c7 (by have := rPart_le (r := 2) hB0; omega) hX3
    · have hB4 : B % 4 = 2 := by omega
      rw [rPart_two_mod hB4] at hX2
      refine c_five hq9 hAB (by omega) c2 ?_ hX3
      have := Nat.pow_le_pow_left (rPart_le (r := 2) hA0) 2; omega
  · have half := fun N h0 h2 ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (((Nat.coprime_primes Nat.prime_two hr).2 (Ne.symm hr2)).pow_right (N.factorization r)) h2
          (rPart_dvd r N)) : 2 * rPart r N ≤ N)
    have hA2 := half A hA0 (by omega)
    have hB2 := half B hB0 (by omega)
    by_cases hrA : r ∣ A
    · have hrB : ¬ r ∣ B := by
        intro h1
        have h2 := dvd_sub (Int.natCast_dvd.2 h1) (Int.natCast_dvd.2 hrA)
        rw [show Q + 1 - (Q - 1) = ((2 : ℕ) : ℤ) by push_cast; ring] at h2
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h2))
      rw [rPart_one_of hrB, mul_one] at hX2
      refine c_two hq9 hAB c7 ?_ hX3
      have := Nat.pow_le_pow_left hA2 2
      rw [mul_pow] at this; omega
    · rw [rPart_one_of hrA, one_pow, one_mul] at hX2
      exact c_three hq9 hAB c7 (by omega) hX3

end Kourovka.Blueprint.TD
