import KourovkaLean.TrackB.L7b
import KourovkaLean.TrackB.Aut
import KourovkaLean.TrackB.L10
import KourovkaLean.TrackB.General
import KourovkaLean.TrackC.Upper

/-!
# Vol. II, Part III, III.4: `T` is not alternating, sporadic, or of odd characteristic
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti
open TauCeti (SporadicName)

set_option maxRecDepth 100000

/-- An almost simple group and its socle. -/
theorem index_gen {X : Type} [Group X] [Finite X] (hX : TauCeti.IsAlmostSimple X) :
    NonabSimple (Subgroup.socle X) ∧ ∃ k, Nat.card X = Nat.card (Subgroup.socle X) * k ∧
      k ∣ (Inn (Subgroup.socle X)).index := by
  obtain ⟨h1, h2, h3⟩ := TauCeti.isAlmostSimple_iff_socle.1 hX
  have hT : NonabSimple (Subgroup.socle X) := by
    refine ⟨inferInstance, h1, ?_⟩
    by_contra hc
    push_neg at hc
    exact h2 ⟨⟨fun x y => hc x y⟩⟩
  refine ⟨hT, ?_⟩
  haveI := finite_mulAut (U := Subgroup.socle X)
  obtain ⟨φ, a1, a2⟩ := embeds_aut hT (MulEquiv.subgroupCongr (socle_eq X))
  refine ⟨(Inn (Subgroup.socle X)).relIndex φ.range, ?_, Subgroup.relIndex_dvd_index_of_normal _ _⟩
  have h3 : Nat.card φ.range = Nat.card X := (Nat.card_congr (Equiv.ofInjective _ a1)).symm
  have h4 := (Inn (Subgroup.socle X)).relIndex_mul_card φ.range
  rw [inf_eq_left.2 a2, card_Inn hT, h3] at h4
  rw [← h4, mul_comm]

/-! ### `|S| < 2^{2.5 N}` -/

theorem sumI (n : ℕ) : 2 * ∑ i ∈ Icc 2 (n + 1), i = n * (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem pair_le {q i : ℕ} (hq : 2 ≤ q) : (q ^ i - 1) * (q ^ (i + 1) + 1) < q ^ (i + (i + 1)) := by
  have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ (by omega)
  have h2 : q ^ i ≤ q ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (q ^ i - 1) * (q ^ (i + 1) + 1) + (q ^ (i + 1) + 1) = q ^ (i + (i + 1)) + q ^ i := by
    rw [pow_add q i (i + 1)]
    calc _ = (q ^ i - 1 + 1) * (q ^ (i + 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel h1]; ring
  omega

theorem prod_tw {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    ∏ i ∈ Icc 2 (2 * (j + 1) + 1), twistedFactor q i < q ^ ∑ i ∈ Icc 2 (2 * (j + 1) + 1), i ∧
    ∏ i ∈ Icc 2 (2 * (j + 1) + 1 + 1), twistedFactor q i < q ^ ∑ i ∈ Icc 2 (2 * (j + 1) + 1 + 1), i := by
  have ev : ∀ i, Even i → twistedFactor q i = q ^ i - 1 := fun i h ↦ if_pos h
  have od : ∀ i, Odd i → twistedFactor q i = q ^ i + 1 := fun i h ↦ if_neg (Nat.not_even_iff_odd.2 h)
  have step : ∀ m, Even (m + 1) → ∏ i ∈ Icc 2 m, twistedFactor q i < q ^ ∑ i ∈ Icc 2 m, i → 1 ≤ m →
      ∏ i ∈ Icc 2 (m + 1), twistedFactor q i < q ^ ∑ i ∈ Icc 2 (m + 1), i := by
    intro m hm h h1
    rw [prod_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), pow_add, ev _ hm]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) _))
  have sp : ∀ s x, q ^ (s + x + (x + 1)) = q ^ s * q ^ (x + (x + 1)) := fun s x ↦ by
    rw [add_assoc, pow_add]
  have main : ∏ i ∈ Icc 2 (2 * (j + 1) + 1), twistedFactor q i < q ^ ∑ i ∈ Icc 2 (2 * (j + 1) + 1), i := by
    induction j with
    | zero =>
      rw [show Icc 2 (2 * (0 + 1) + 1) = {2, 3} by decide, prod_pair (by norm_num),
        sum_pair (by norm_num), ev 2 (by decide), od 3 (by decide)]
      exact pair_le hq
    | succ j ih =>
      rw [show 2 * (j + 1 + 1) + 1 = 2 * (j + 1) + 1 + 1 + 1 by ring, prod_Icc_succ_top (by omega),
        prod_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
        ev (2 * (j + 1) + 1 + 1) ⟨j + 2, by ring⟩, od (2 * (j + 1) + 1 + 1 + 1) ⟨j + 2, by ring⟩,
        mul_assoc, sp]
      exact (Nat.mul_le_mul_left _ (pair_le hq).le).trans_lt
        (Nat.mul_lt_mul_of_pos_right ih (pow_pos (by omega) _))
  exact ⟨main, step _ ⟨j + 2, by ring⟩ main (by omega)⟩

theorem size_S (d : LieTypeIndex) (hd : InA d ∨ InB d) :
    lieOrder d ^ 2 < 2 ^ (5 * (d.fieldExponent * lieN d)) := by
  have hle : lieOrder d ≤ inndiagOrder d := Nat.div_le_self _ _
  -- from a bound `q^D` with `2D ≤ 5M`
  have key : ∀ (q : PrimePower) (D : ℕ), q.p = 2 → d.fieldExponent = q.exponent →
      inndiagOrder d < q.card ^ D → 2 * D ≤ 5 * lieN d →
      lieOrder d ^ 2 < 2 ^ (5 * (d.fieldExponent * lieN d)) := by
    intro q D hp hf h1 h2
    calc lieOrder d ^ 2 < (q.card ^ D) ^ 2 := Nat.pow_lt_pow_left (hle.trans_lt h1) (by norm_num)
      _ = 2 ^ (q.exponent * (2 * D)) := by rw [card_eq_two_pow hp, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by
          rw [hf]
          calc q.exponent * (2 * D) ≤ q.exponent * (5 * lieN d) := Nat.mul_le_mul_left _ h2
            _ = _ := by ring)
  have hB : ∀ q k : ℕ, 2 ≤ q → ∏ i ∈ Icc 1 k, (q ^ (2 * i) - 1) ≤ q ^ (k * (k + 1)) := fun q k _ ↦ by
    rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
  cases d <;> simp only [InA, InB, or_false, false_or, or_self] at hd
  case A n q =>
    have hq := card_two_le q
    have hn : 3 ≤ n := by omega
    have h0 := sumI n
    refine key q (n * (n + 1) / 2 + ∑ i ∈ Icc 2 (n + 1), i) hd.1 (by simp) ?_ ?_
    · simp only [inndiagOrder]
      rw [pow_add]
      refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
      have h1 := prod_Icc_succ_top (show 2 ≤ n + 1 by omega) (fun i ↦ q.card ^ i - 1)
      rw [h1, sum_Icc_succ_top (by omega), pow_add q.card _ (n + 1)]
      have h2 : ∏ i ∈ Icc 2 n, (q.card ^ i - 1) ≤ q.card ^ ∑ i ∈ Icc 2 n, i :=
        prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
      have h3 : 0 < q.card ^ (n + 1) := pow_pos (by omega) _
      calc _ ≤ q.card ^ (∑ i ∈ Icc 2 n, i) * (q.card ^ (n + 1) - 1) := Nat.mul_le_mul_right _ h2
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
    · have := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      simp only [lieN]
      have h3 : 2 * (n * (n + 3)) ≤ 3 * (n * (n + 1)) := by nlinarith
      omega
  case twistedA n q =>
    have hq := card_two_le q
    have hn : 3 ≤ n := by omega
    have h0 := sumI n
    refine key q (n * (n + 1) / 2 + ∑ i ∈ Icc 2 (n + 1), i) hd.1 (by simp) ?_ ?_
    · simp only [inndiagOrder]
      rw [pow_add]
      refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
      rcases Nat.even_or_odd n with ⟨c, hc⟩ | ⟨c, hc⟩
      · have := (prod_tw hq (c - 1)).1
        rwa [show 2 * (c - 1 + 1) + 1 = n + 1 by omega] at this
      · have := (prod_tw hq (c - 1)).2
        rwa [show 2 * (c - 1 + 1) + 1 + 1 = n + 1 by omega] at this
    · have := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      simp only [lieN]
      have h3 : 2 * (n * (n + 3)) ≤ 3 * (n * (n + 1)) := by nlinarith
      omega
  case B n q =>
    have hq := card_two_le q
    obtain ⟨hp, hn, -⟩ := hd
    refine key q (n ^ 2 + n * (n + 1)) hp (by simp) ?_ (by simp only [lieN]; nlinarith)
    simp only [inndiagOrder]
    rw [pow_add]
    refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [prod_Icc_succ_top (by omega)]
    have h3 : 0 < q.card ^ (2 * (m + 1)) := pow_pos (by omega) _
    calc _ ≤ q.card ^ (m * (m + 1)) * (q.card ^ (2 * (m + 1)) - 1) := Nat.mul_le_mul_right _ (hB _ m hq)
      _ < q.card ^ (m * (m + 1)) * q.card ^ (2 * (m + 1)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
      _ = _ := by rw [← pow_add]; congr 1; ring
  case D n q =>
    have hq := card_two_le q
    have h : q.p = 2 ∧ 4 ≤ n := by
      rcases hd with hd | hd
      · exact ⟨hd.1, by omega⟩
      · exact ⟨hd.1, hd.2.1⟩
    obtain ⟨hp, hn⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine key q ((m + 1) * m + (m + 1) + m * (m + 1)) hp (by simp) ?_ (by
      simp only [lieN, Nat.add_sub_cancel]; nlinarith)
    simp only [inndiagOrder, Nat.add_sub_cancel]
    rw [pow_add q.card ((m + 1) * m + (m + 1)), pow_add q.card ((m + 1) * m)]
    have h3 : 0 < q.card ^ (m + 1) := pow_pos (by omega) _
    calc _ ≤ q.card ^ ((m + 1) * m) * (q.card ^ (m + 1) - 1) * q.card ^ (m * (m + 1)) :=
          Nat.mul_le_mul_left _ (hB _ m hq)
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega)
          (pow_pos (by omega) _)) (pow_pos (by omega) _)
  case twistedD n q =>
    have hq := card_two_le q
    obtain ⟨hp, hn, -⟩ := hd
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine key q ((m + 2) * (m + 1) + (m + 2) + (m + 1) * (m + 2)) hp (by simp) ?_ (by
      simp only [lieN]; rw [show m + 2 - 1 = m + 1 by omega]; nlinarith)
    simp only [inndiagOrder]
    rw [show m + 2 - 1 = m + 1 by omega, ← mul_prod_Ioc_eq_prod_Icc (show 1 ≤ m + 1 by omega)]
    have h1 : ∏ i ∈ Ioc 1 (m + 1), (q.card ^ (2 * i) - 1) ≤ q.card ^ (m * (m + 3)) := by
      rw [show Ioc 1 (m + 1) = Icc 2 (m + 1) from rfl, ← sumI, mul_sum]
      exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
    have h2 : (q.card ^ (m + 2) + 1) * (q.card ^ (2 * 1) - 1) < q.card ^ (m + 4) := by
      have a1 : q.card ^ 2 ≤ q.card ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have a2 : 4 ≤ q.card ^ 2 := by nlinarith
      have a3 : (q.card ^ (m + 2) + 1) * (q.card ^ 2 - 1) + (q.card ^ (m + 2) + 1) =
          q.card ^ (m + 4) + q.card ^ 2 := by
        calc _ = (q.card ^ (m + 2) + 1) * (q.card ^ 2 - 1 + 1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]; ring
      rw [mul_one]; omega
    calc _ = q.card ^ ((m + 2) * (m + 1)) * (((q.card ^ (m + 2) + 1) * (q.card ^ (2 * 1) - 1)) *
          ∏ i ∈ Ioc 1 (m + 1), (q.card ^ (2 * i) - 1)) := by ring
      _ ≤ q.card ^ ((m + 2) * (m + 1)) * (((q.card ^ (m + 2) + 1) * (q.card ^ (2 * 1) - 1)) *
          q.card ^ (m * (m + 3))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ < q.card ^ ((m + 2) * (m + 1)) * (q.card ^ (m + 4) * q.card ^ (m * (m + 3))) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h2 (pow_pos (by omega) _))
            (pow_pos (by omega) _)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- `N = log₂|S|_2`: at least 10, not 11, and 12 only for `PSL_4(4)`, `PSU_4(4)`. -/
theorem N_values (d : LieTypeIndex) (hd : InA d ∨ InB d) :
    10 ≤ d.fieldExponent * lieN d ∧ d.fieldExponent * lieN d ≠ 11 ∧
      (d.fieldExponent * lieN d = 12 → ∃ q, (d = .A 3 q ∨ d = .twistedA 3 q) ∧ q.card = 4) := by
  have A : ∀ n (q : PrimePower), q.p = 2 → 3 ≤ n → (n = 3 → 4 ≤ q.card) →
      10 ≤ q.exponent * (n * (n + 1) / 2) ∧ q.exponent * (n * (n + 1) / 2) ≠ 11 ∧
        (q.exponent * (n * (n + 1) / 2) = 12 → n = 3 ∧ q.card = 4) := by
    intro n q hp hn h3
    have hf := q.exponent_pos
    have tri := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · have := (exp_card hp).2.1 (h3 rfl)
        refine ⟨by omega, by omega, fun h ↦ ⟨rfl, ?_⟩⟩
        rw [card_eq_two_pow hp, show q.exponent = 2 by omega]; norm_num
      · omega
      · omega
    · have h4 : 6 * 7 ≤ n * (n + 1) := Nat.mul_le_mul h (by omega)
      have : 21 ≤ n * (n + 1) / 2 := by omega
      have : 1 * 21 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul hf this
      omega
  have D : ∀ n (q : PrimePower), q.p = 2 → 4 ≤ n → ¬ (n = 4 ∧ q.card = 2) →
      13 ≤ q.exponent * (n * (n - 1)) := by
    intro n q hp hn hx
    have hf := q.exponent_pos
    rcases Nat.lt_or_ge n 5 with h | h
    · obtain rfl : n = 4 := by omega
      have : q.exponent ≠ 1 := fun h ↦ hx ⟨rfl, (exp_card hp).1.2 h⟩
      omega
    · have h4 : 5 * 4 ≤ n * (n - 1) := Nat.mul_le_mul h (by omega)
      have : 1 * 20 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul hf h4
      omega
  cases d <;> simp only [InA, InB, or_false, false_or, or_self] at hd <;>
    simp only [LieTypeIndex.fieldExponent, lieN]
  case A n q =>
    obtain ⟨a1, a2, a3⟩ := A n q hd.1 (by omega) (by omega)
    exact ⟨a1, a2, fun h ↦ by obtain ⟨rfl, h'⟩ := a3 h; exact ⟨q, .inl rfl, h'⟩⟩
  case twistedA n q =>
    obtain ⟨a1, a2, a3⟩ := A n q hd.1 (by omega) (by omega)
    exact ⟨a1, a2, fun h ↦ by obtain ⟨rfl, h'⟩ := a3 h; exact ⟨q, .inr rfl, h'⟩⟩
  case B n q =>
    obtain ⟨hp, hn, hx⟩ := hd
    have hf := q.exponent_pos
    have : 13 ≤ q.exponent * n ^ 2 := by
      rcases Nat.lt_or_ge n 4 with h | h
      · obtain rfl : n = 3 := by omega
        have : q.exponent ≠ 1 := fun h ↦ hx ⟨rfl, (exp_card hp).1.2 h⟩
        omega
      · have h4 : 4 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
        have : 1 * 4 ^ 2 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul hf h4
        omega
    omega
  case D n q =>
    have := D n q (hd.elim (·.1) (·.1)) (by omega) (by omega)
    omega
  case twistedD n q =>
    have := D n q hd.1 hd.2.1 hd.2.2
    omega

/-- `(N+1)!² ≥ 2^{5N}` for `N ≥ 10`. -/
theorem fact_big {N : ℕ} (hN : 10 ≤ N) : 2 ^ (5 * N) ≤ (N + 1).factorial ^ 2 := by
  induction N, hN using Nat.le_induction with
  | base => decide +kernel
  | succ N hN ih =>
    rw [Nat.factorial_succ, mul_pow, show 5 * (N + 1) = 5 + 5 * N by ring, pow_add]
    exact Nat.mul_le_mul (by nlinarith) ih

/-- 4b, the sporadic groups. -/
theorem spor_big : ∀ s : SporadicName, ∀ j ∈ [1, 2], j ∣ sporadicOut s →
    ¬ 2 ^ 10 ∣ sporadicOrder s * j ∨
      ∃ e < 60, 2 ^ e ∣ sporadicOrder s * j ∧ ¬ 2 ^ (e + 1) ∣ sporadicOrder s * j ∧
        2 ^ (5 * e) ≤ sporadicOrder s ^ 2 := by
  intro s
  cases s <;> decide +kernel

/-- 4c for `S = PSU_5(2)`: groups of Lie type in characteristic 3. -/
theorem three_check : ∀ s ∈ [2 ^ 10 * 3 ^ 5 * 5 * 11], ∀ a < 6, 1 ≤ a →
    (∀ n < 3, 1 ≤ n → a * (n * (n + 1) / 2) ≤ 5 →
      ¬ (11 ∣ (3 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((3 ^ a) ^ i - 1)) /
          Nat.gcd (n + 1) (3 ^ a - 1) ∧ (3 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((3 ^ a) ^ i - 1)) /
          Nat.gcd (n + 1) (3 ^ a - 1) ∣ s) ∧
      ¬ (11 ∣ (3 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (3 ^ a) i) /
          Nat.gcd (n + 1) (3 ^ a + 1) ∧ (3 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (3 ^ a) i) /
          Nat.gcd (n + 1) (3 ^ a + 1) ∣ s)) ∧
    (a * 2 ^ 2 ≤ 5 → ¬ 11 ∣ (3 ^ a) ^ 2 ^ 2 * (∏ i ∈ Icc 1 2, ((3 ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (3 ^ a - 1)) := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem iii_section4 : III_section4 := by
  intro hC hO hS hOut d hd X _ _ hX hdvd h2 h11
  obtain ⟨hT, k, hk, hkd⟩ := index_gen hX
  obtain ⟨hv, hc, ht⟩ := S_valid hd
  obtain ⟨n10, n11, n12⟩ := N_values d hd
  have hs2 := size_S d hd
  set T := Subgroup.socle X with hTd
  haveI := hT.1
  haveI := hT.2.1
  have hd0 := (lieOrder_pos' d hv).ne'
  have hTc : Nat.card T ∣ lieOrder d := (Dvd.intro k hk.symm).trans hdvd
  have hTle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hTc
  have hXle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  have hT0 : Nat.card T ≠ 0 := Nat.card_pos.ne'
  have hN : (Nat.card X).factorization 2 = d.fieldExponent * lieN d := by
    have h3 := rPart_char d hv
    rw [hc] at h3
    rw [h3] at h2
    exact Nat.pow_right_injective le_rfl h2
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hk.trans (mul_zero _))
  rcases hC T with ⟨h, -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · -- alternating
    exfalso
    rw [index_Inn_congr e, hOut.2 m hm] at hkd
    have hc2 : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
    have hm6 : m ≠ 6 := by
      rintro rfl
      have h3 : Nat.card T = 360 := by
        have : (6 : ℕ).factorial = 720 := rfl
        omega
      rw [if_pos rfl] at hkd
      have h4 : Nat.card X ∣ 360 * 4 := by rw [hk, h3]; exact Nat.mul_dvd_mul_left _ hkd
      have h5 : 2 ^ 10 ∣ 360 * 4 := (pow_dvd_pow 2 (hN ▸ n10)).trans ((Nat.ordProj_dvd _ 2).trans h4)
      norm_num at h5
    rw [if_neg hm6] at hkd
    have hval := legendre Nat.prime_two m
    have hXm : (Nat.card X).factorization 2 + 2 = m.factorial.factorization 2 + k.factorization 2 + 1 := by
      rw [hk, Nat.factorization_mul hT0 hk0, add_apply, ← hc2, Nat.factorization_mul (by norm_num) hT0,
        add_apply, fact_two_of (n := 2) (e := 1) (by norm_num) (by norm_num)]
      omega
    have hbig := fact_big n10
    have hfac : (d.fieldExponent * lieN d + 1).factorial ≤ Nat.card X := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hkd with rfl | rfl
      · rw [Nat.factorization_one] at hXm
        simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at hXm
        have h3 : (d.fieldExponent * lieN d + 2).factorial ≤ m.factorial := Nat.factorial_le (by omega)
        rw [Nat.factorial_succ] at h3
        have : 2 * (d.fieldExponent * lieN d + 1).factorial ≤
            (d.fieldExponent * lieN d + 1 + 1) * (d.fieldExponent * lieN d + 1).factorial :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [fact_two_of (n := 2) (e := 1) (by norm_num) (by norm_num)] at hXm
        have h3 : (d.fieldExponent * lieN d + 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
        omega
    have := Nat.pow_le_pow_left (hfac.trans hXle) 2
    omega
  · -- Lie type
    have hTd' : Nat.card T = lieOrder d'.val := by rw [← hO d', Nat.card_congr e.toEquiv]
    rw [index_Inn_congr e, out_index hOut d'] at hkd
    by_cases ht' : d'.val = .tits
    · exfalso
      rw [ht'] at hTd' hkd
      have h3 : lieOrder .tits = 2 ^ 11 * 8775 := by decide +kernel
      have h4 : lieOut .tits = 2 := by decide
      rw [h4] at hkd
      have h5 : (Nat.card X).factorization 2 = 11 + k.factorization 2 := by
        rw [hk, Nat.factorization_mul hT0 hk0, add_apply, hTd', h3,
          fact_two_of (n := 2 ^ 11 * 8775) (e := 11) (by norm_num) (by norm_num)]
      have h13 : 3 ^ 3 * 13 ∣ lieOrder d := by
        refine Dvd.dvd.trans ?_ hTc
        rw [hTd', h3]; norm_num
      rcases (Nat.dvd_prime Nat.prime_two).1 hkd with rfl | rfl
      · simp at h5; omega
      · rw [fact_two_of (n := 2) (e := 1) (by norm_num) (by norm_num)] at h5
        obtain ⟨q, hq | hq, hq4⟩ := n12 (by omega)
        · rw [hq] at h13
          simp only [lieOrder, inndiagOrder, diagNumber, hq4] at h13
          revert h13; decide +kernel
        · rw [hq] at h13
          simp only [lieOrder, inndiagOrder, diagNumber, hq4] at h13
          revert h13; decide +kernel
    by_cases hc' : d'.val.characteristic = 2
    · exact ⟨d', hc', ht', ⟨e⟩⟩
    -- odd characteristic
    exfalso
    have hr := d'.val.characteristic_prime
    have hNE : 2 ^ (d.fieldExponent * lieN d) ≤ rPart 2 (lieOrder d'.val * lieOut d'.val) := by
      rw [← hN]
      refine Nat.le_of_dvd (by unfold rPart; positivity) (pow_dvd_rPart Nat.prime_two ?_ ?_)
      · exact mul_ne_zero (hTd' ▸ hT0) (lieOut_pos _).ne'
      · refine (Nat.ordProj_dvd _ 2).trans ?_
        rw [hk, hTd']; exact Nat.mul_dvd_mul_left _ hkd
    have hL7 := (iii_L7 d'.val d'.2.1 hc').1 (by
      intro q hq h9
      have := d'.2.2
      rw [hq, LieTypeIndex.isDuplicateRepresentative_iff] at this
      exact this (.inl ⟨rfl, .inr (.inr h9)⟩))
    set s := d'.val.characteristic with hsd
    have hrp : rPart s (lieOrder d'.val) ≤ rPart s (lieOrder d) := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero)) (pow_dvd_rPart hr hd0 ?_)
      exact (Nat.ordProj_dvd _ _).trans (hTd' ▸ hTc)
    have hrp1 : 1 ≤ rPart s (lieOrder d) := Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero)
    have hcomb : ((2 ^ (d.fieldExponent * lieN d) : ℕ) : ℝ) ≤ (rPart s (lieOrder d) : ℝ) ^ (1.45 : ℝ) := by
      refine le_trans (by exact_mod_cast hNE) (hL7.trans ?_)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrp) (by norm_num)
    have hR2 := rPart_char d hv
    rw [hc] at hR2
    by_cases hex : s = 3 ∧ ∃ q, (d = .twistedA 4 q ∨ d = .twistedA 5 q) ∧ q.card = 2
    · obtain ⟨hs3, q, hq, hq2⟩ := hex
      rcases hq with rfl | rfl
      · -- `PSU_5(2)`
        have h11' := h11 q rfl hq2
        rw [hTd'] at h11' hTc
        rw [(order_PSU hq2).2] at hTc
        have hN' := (Dvd.intro _ (lieOrder_form d'.val d'.2).choose_spec.1.symm).trans hTc
        rw [← hsd, hs3] at hN'
        have hN5 : d'.val.fieldExponent * lieN d'.val ≤ 5 := by
          by_contra h
          have := (pow_dvd_pow 3 (by omega : 6 ≤ d'.val.fieldExponent * lieN d'.val)).trans hN'
          revert this; norm_num
        have hs' := d'.2.1
        rw [LieTypeIndex.inStandardRange_iff] at hs'
        have tri : ∀ n, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
          Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
        have card3 : ∀ q : PrimePower, q.p = 3 → q.card = 3 ^ q.exponent := fun q h ↦ by
          rw [q.card_def, h]
        cases hdv : d'.val <;> rw [hdv] at hN5 hs' h11' hTc hsd <;>
          simp only [lieN, LieTypeIndex.fieldExponent] at hN5 <;>
          simp only [LieTypeIndex.characteristic] at hsd
        case A n q' =>
          have hp3 : q'.p = 3 := hsd.symm.trans hs3
          have hf := q'.exponent_pos
          have h1 := tri n
          have hn : n < 3 := by
            by_contra h
            have : 3 * 4 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
            nlinarith
          have h2' : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hs'.1 (by omega)
          simp only [lieOrder, inndiagOrder, diagNumber, card3 q' hp3] at h11' hTc
          exact ((three_check _ (by simp) q'.exponent (by nlinarith) hf).1 n hn hs'.1 hN5).1 ⟨h11', hTc⟩
        case twistedA n q' =>
          have hp3 : q'.p = 3 := hsd.symm.trans hs3
          have hf := q'.exponent_pos
          have h1 := tri n
          have hn : n < 3 := by
            by_contra h
            have : 3 * 4 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
            nlinarith
          have h2' : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
          simp only [lieOrder, inndiagOrder, diagNumber, card3 q' hp3] at h11' hTc
          exact ((three_check _ (by simp) q'.exponent (by nlinarith) hf).1 n hn (by omega) hN5).2 ⟨h11', hTc⟩
        case B n q' =>
          have hp3 : q'.p = 3 := hsd.symm.trans hs3
          have hf := q'.exponent_pos
          have hn : n = 2 := by
            by_contra h
            have : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
            nlinarith
          subst hn
          simp only [lieOrder, inndiagOrder, diagNumber, card3 q' hp3] at h11'
          exact (three_check (2 ^ 10 * 3 ^ 5 * 5 * 11) (by simp) q'.exponent (by omega) hf).2 hN5 h11'
        case C n q' =>
          have hf := q'.exponent_pos
          have : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs'.1 2
          nlinarith
        case D n q' =>
          have hf := q'.exponent_pos
          have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs' (by omega)
          nlinarith
        case twistedD n q' =>
          have hf := q'.exponent_pos
          have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs' (by omega)
          nlinarith
        case reeG2 m => have : 1 ≤ m := hs'; omega
        case suzuki m => omega
        case reeF4 m => omega
        case tits => omega
        all_goals rename_i q'; have := q'.exponent_pos; omega
      · -- `PSU_6(2)`
        rw [hs3, (iii_LemmaN.2.1 q hq2).1] at hcomb
        have h15 : LieTypeIndex.fieldExponent (.twistedA 5 q) * lieN (.twistedA 5 q) = 15 := by
          have hp := (inA_valid (d := .twistedA 5 q) (hd.imp id .inr)).2
          have := (exp_card (q := q) (by simpa using hp)).1.1 hq2
          simp [lieN, this]
        rw [h15] at hcomb
        have := iii_LemmaN.2.2.1
        push_cast at hcomb this
        linarith
    · have hLN := lemmaN_main d hd s hr (by rw [hsd]; exact hc') (by
        intro h3 q hq hq2; exact hex ⟨h3, q, hq, hq2⟩)
      rw [hR2] at hLN
      have h6 : (rPart s (lieOrder d) : ℝ) ^ (1.45 : ℝ) ≤ (rPart s (lieOrder d) : ℝ) ^ cr s := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hrp1) ?_
        unfold cr; split_ifs <;> norm_num
      linarith
  · -- sporadic
    exfalso
    rw [hs.2.1] at hkd
    have hk2 : k ∈ [1, 2] := by
      have h3 : sporadicOut s = 1 ∨ sporadicOut s = 2 := by cases s <;> simp [sporadicOut]
      rcases h3 with h3 | h3 <;> rw [h3] at hkd
      · simp [Nat.dvd_one.1 hkd]
      · rcases (Nat.dvd_prime Nat.prime_two).1 hkd with h | h <;> simp [h]
    rw [hs.1] at hk hTle
    rcases spor_big s k hk2 hkd with h | ⟨e, -, h3, h4, h5⟩
    · refine h ?_
      rw [← hk]
      exact (pow_dvd_pow 2 (hN ▸ n10)).trans (Nat.ordProj_dvd _ 2)
    · rw [← hk] at h3 h4
      have h6 := fact_two_of h3 h4
      rw [hN] at h6
      rw [h6] at hs2
      have := Nat.pow_le_pow_left hTle 2
      omega

end Kourovka.Blueprint
