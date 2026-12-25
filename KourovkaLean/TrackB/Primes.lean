import KourovkaLean.TrackB.Aut
import KourovkaLean.TrackB.Fam
import KourovkaLean.TrackC.Arith

/-!
# Vol. II, Part III, III.2 and III.7: existence of the primes `u1, u2, y1, y2`
-/

namespace Kourovka.Blueprint

open Allowed TauCeti

theorem card_eq_two_pow {q : PrimePower} (h : q.p = 2) : q.card = 2 ^ q.exponent := by
  rw [q.card_def, h]

/-- Zsigmondy for the base 2. -/
theorem exists_ord_two (hZ : Ext_Zsigmondy) {m : ℕ} (h2 : 2 ≤ m) (h6 : m ≠ 6) :
    ∃ u : ℕ, u.Prime ∧ orderOf (2 : ZMod u) = m := by
  have := hZ 2 m le_rfl (by omega) (by simp; omega) (by simpa using h6) (by
    rintro k ⟨-, h⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      omega)
  exact_mod_cast this

theorem ord_seven : orderOf (2 : ZMod 7) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem ord_four_seven : orderOf ((2 : ZMod 7) ^ 2) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem neg_order_aux {u : ℕ} {x : ZMod u} {o : ℕ} (h : orderOf x = o) : o ∣ 2 * orderOf (-x) := by
  rw [← h]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [pow_mul, ← neg_sq, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

/-- `ord_u(-x)` from `ord_u(x) = m'`, with `m' = 2m`, `m`, `m/2` for `m` odd, `m ≡ 0`,
`m ≡ 2 mod 4`. -/
theorem exists_neg_order (m : ℕ) (hm : 3 ≤ m) : ∃ m' : ℕ, 3 ≤ m' ∧ (m' ≤ 2 * m) ∧
    m ∣ Nat.lcm m' 2 ∧ (Odd m → 2 ∣ m') ∧ (m' = 6 → m = 3) ∧ (m' = 3 → m = 6) ∧
      ∀ (u : ℕ) (x : ZMod u), u.Prime → u ≠ 2 → orderOf x = m' → orderOf (-x) = m := by
  have ne : ∀ u : ℕ, u.Prime → u ≠ 2 → (-1 : ZMod u) ≠ 1 := by
    intro u hu h2 h
    haveI := Fact.mk hu
    haveI : Fact (2 < u) := ⟨by have := hu.two_le; omega⟩
    exact ZMod.neg_one_ne_one h
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := he
    rcases Nat.even_or_odd k with he' | ho'
    · refine ⟨m, hm, by omega, Nat.dvd_lcm_left _ _, fun h ↦ ⟨k, by omega⟩, ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := he'; omega
      · obtain ⟨j, hj⟩ := he'; omega
      · intro u x hu h2 h
        have h1 := neg_order_aux h
        have h3 : orderOf (-x) ∣ m := by
          refine orderOf_dvd_of_pow_eq_one ?_
          rw [Even.neg_pow ⟨k, hk⟩, ← h, pow_orderOf_eq_one]
        obtain ⟨c, hc⟩ := h1
        obtain ⟨c', hc'⟩ := h3
        have hpos : 0 < orderOf (-x) := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hc'; omega)
        have : c' * c = 2 := by
          have : orderOf (-x) * (c' * c) = orderOf (-x) * 2 := by rw [← mul_assoc, ← hc']; linarith
          exact Nat.eq_of_mul_eq_mul_left hpos this
        have hc2 : c' ∣ 2 := ⟨c, this.symm⟩
        rcases (Nat.dvd_prime Nat.prime_two).1 hc2 with h4 | h4
        · rw [h4] at hc'; omega
        · exfalso
          rw [h4] at hc'
          have h5 : orderOf (-x) = k := by omega
          have h6 : x ^ k = 1 := by rw [← he'.neg_pow, ← h5, pow_orderOf_eq_one]
          have := Nat.le_of_dvd (by omega) (h ▸ orderOf_dvd_of_pow_eq_one h6)
          omega
    · have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := ho'; omega
      refine ⟨k, hk3, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · have : Nat.Coprime k 2 := Nat.coprime_two_right.2 ho'
        rw [this.lcm_eq_mul, hk, ← mul_two]
      · rintro ⟨j, hj⟩; exfalso; omega
      · rintro rfl; exact absurd ho' (by decide)
      · omega
      · intro u x hu h2 h
        obtain ⟨c, hc⟩ := neg_order_aux h
        have h3 : orderOf (-x) ∣ 2 * k := by
          refine orderOf_dvd_of_pow_eq_one ?_
          rw [Even.neg_pow (even_two_mul k), mul_comm, pow_mul, ← h, pow_orderOf_eq_one, one_pow]
        have h4 : k ∣ orderOf (-x) :=
          (Nat.coprime_two_right.2 ho').dvd_of_dvd_mul_left ⟨c, hc⟩
        obtain ⟨a, ha⟩ := h4
        rw [ha, mul_comm 2 k] at h3
        have h5 := Nat.dvd_of_mul_dvd_mul_left (by omega) h3
        rcases (Nat.dvd_prime Nat.prime_two).1 h5 with h6 | h6
        · exfalso
          rw [h6, mul_one] at ha
          have h7 : (-x) ^ k = 1 := by rw [← ha, pow_orderOf_eq_one]
          rw [ho'.neg_pow, ← h, pow_orderOf_eq_one] at h7
          exact ne u hu h2 h7
        · rw [ha, h6]; omega
  · refine ⟨2 * m, by omega, le_rfl, (Dvd.intro_left 2 rfl).trans (Nat.dvd_lcm_left _ _),
      fun _ ↦ Dvd.intro _ rfl, by omega, by omega, ?_⟩
    intro u x hu h2 h
    haveI := Fact.mk hu
    have h1 : (x ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← h, pow_orderOf_eq_one]
    have h3 : x ^ m = -1 := by
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h1) with h3 | h3
      · have := Nat.le_of_dvd (by omega) (h ▸ orderOf_dvd_of_pow_eq_one h3)
        omega
      · exact h3
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [ho.neg_pow, h3, neg_neg]
    · exact Nat.dvd_of_mul_dvd_mul_left two_pos (neg_order_aux h)

/-- `|S|_2 = 2 ^ (a N)` in characteristic 2. -/
theorem rPart_char (d : LieTypeIndex) (hd : d.Valid) :
    rPart d.characteristic (lieOrder d) = d.characteristic ^ (d.fieldExponent * lieN d) := by
  obtain ⟨m, h1, h2⟩ := lieOrder_form d hd
  have hr := d.characteristic_prime
  have hm : m ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  rw [rPart, h1, Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hm, add_apply,
    hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2, add_zero]

/-- `|S|_2`, without validity of the index. -/
theorem rPart_two_of_form {N M m : ℕ} (h : N = 2 ^ M * m) (hm : ¬ 2 ∣ m) : rPart 2 N = 2 ^ M := by
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  rw [rPart, h, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) h0, add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem inA_valid {d : LieTypeIndex} (h : InA d ∨ InA' d ∨ InB d) : d.Valid ∧ d.characteristic = 2 := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  have hp : ∀ q : PrimePower, q.card = 2 → q.p = 2 := fun q hq ↦ by
    have h1 : q.p ∣ 2 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  cases d <;> simp only [InA, InA', InB, LieTypeIndex.characteristic] at h ⊢ <;>
    first
      | (exfalso; tauto)
      | (rename_i n q; have := hp q; have := card_two_le q; refine ⟨?_, ?_⟩ <;> first | tauto | grind)

theorem rPart_two {d : LieTypeIndex} (h : InA d ∨ InA' d ∨ InB d) :
    rPart 2 (lieOrder d) = 2 ^ (d.fieldExponent * lieN d) := by
  obtain ⟨h1, h2⟩ := inA_valid h
  have := rPart_char d h1
  rwa [h2] at this

theorem iii_primes_exist : III_primes_exist := by
  intro hZ d
  have base : ∀ (q : PrimePower) (m u : ℕ), q.p = 2 → orderOf (2 : ZMod u) = m * q.exponent →
      orderOf (q.card : ZMod u) = m := by
    intro q m u hq h
    rw [card_eq_two_pow hq]
    exact orderOf_two_pow q.exponent_pos h
  have base7 : ∀ q : PrimePower, q.p = 2 → q.exponent = 2 → orderOf (q.card : ZMod 7) = 3 := by
    intro q hq h
    rw [card_eq_two_pow hq, h]
    have := ord_four_seven
    push_cast
    exact this
  have odd : ∀ u : ℕ, u.Prime → orderOf (2 : ZMod u) ≠ 0 → u ≠ 2 := by
    rintro u hu h rfl
    exact h (by
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, orderOf_zero])
  have cop : ∀ {f a b L : ℕ}, a.Coprime b → a * f ∣ L → b * f ∣ L → a * b * f ∣ L := by
    rintro f a b L h ⟨x, hx⟩ ⟨y, hy⟩
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simpa using hx
    · have h1 : a * x = b * y := Nat.eq_of_mul_eq_mul_right hf (by linarith)
      obtain ⟨z, rfl⟩ := h.dvd_of_dvd_mul_left ⟨x, h1.symm⟩
      exact ⟨z, by rw [hy]; ring⟩
  have lcm_pos : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → 0 < Nat.lcm a b := fun ha hb ↦
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha hb)
  constructor
  · intro hd
    rw [rPart_two (.inl hd)]
    suffices h : ∃ u₁ u₂ : ℕ, IsU1 d u₁ ∧ IsU2 d u₂ ∧ d.fieldExponent * lieN d <
        Nat.lcm (orderOf (2 : ZMod u₁)) (orderOf (2 : ZMod u₂)) by
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      exact ⟨u₁, u₂, h1, h2, Nat.pow_lt_pow_right (by norm_num) h3⟩
    cases d with
    | A n q =>
      obtain ⟨hp, hn⟩ := hd
      have hf := q.exponent_pos
      have hc := card_eq_two_pow hp
      have hn3 : 3 ≤ n := by omega
      have hf1 : n = 3 → 2 ≤ q.exponent := by
        intro h
        by_contra h1
        have : q.exponent = 1 := by omega
        rw [this] at hc; omega
      have hf2 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [hc, h, pow_one]
      have hs : n * (n + 1) / 2 * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
      obtain ⟨u₁, h1, h1'⟩ := exists_ord_two hZ (m := (n + 1) * q.exponent) (by nlinarith) (by
        intro h
        have : q.exponent < 2 := by nlinarith
        have h3 : q.exponent = 1 := by omega
        rw [h3] at h
        have := hf2 h3
        omega)
      have hu1 : IsU1 (.A n q) u₁ := ⟨h1, by simp [ordOne], by
        simpa [ordBase, ordOne] using base q (n + 1) u₁ hp h1'⟩
      by_cases h6 : n * q.exponent = 6
      · have hf3 : q.exponent = 2 := by
          have : q.exponent ≤ 2 := by nlinarith
          have : q.exponent ≠ 1 := fun h ↦ by have := hf2 h; rw [h] at h6; omega
          omega
        obtain rfl : n = 3 := by rw [hf3] at h6; omega
        refine ⟨u₁, 7, hu1, ⟨by norm_num, by simp [ordTwo], by
          simpa [ordBase, ordTwo] using base7 q hp hf3⟩, ?_⟩
        rw [h1', ord_seven, hf3]
        simp only [LieTypeIndex.fieldExponent_A, lieN, hf3]
        decide
      · obtain ⟨u₂, h2, h2'⟩ := exists_ord_two hZ (m := n * q.exponent) (by nlinarith) h6
        refine ⟨u₁, u₂, hu1, ⟨h2, by simp [ordTwo]; omega, by
          simpa [ordBase, ordTwo] using base q n u₂ hp h2'⟩, ?_⟩
        rw [h1', h2']
        simp only [LieTypeIndex.fieldExponent_A, lieN]
        have h3 := cop (a := n + 1) (b := n) (by simp) (Nat.dvd_lcm_left ((n + 1) * q.exponent)
          (n * q.exponent)) (Nat.dvd_lcm_right _ _)
        have h4 := Nat.le_of_dvd (lcm_pos (by positivity) (by positivity)) h3
        nlinarith [Nat.mul_pos (show 0 < n by omega) hf]
    | twistedA n q =>
      obtain ⟨hp, hn⟩ := hd
      have hf := q.exponent_pos
      have hc := card_eq_two_pow hp
      have hn3 : 3 ≤ n := by omega
      have hf2 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [hc, h, pow_one]
      have hs : n * (n + 1) / 2 * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
      -- one prime for each `m`
      have one : ∀ m, 3 ≤ m → (m = 3 → 4 ≤ q.card) → ∃ u, u.Prime ∧
          orderOf (((-(q.card : ℤ) : ℤ)) : ZMod u) = m ∧
          (orderOf (2 : ZMod u) = 3 ∧ m = 6 ∧ q.exponent = 2 ∨
            m * q.exponent ∣ Nat.lcm (orderOf (2 : ZMod u)) (2 * q.exponent) ∧
            (Odd m → 2 * q.exponent ∣ orderOf (2 : ZMod u)) ∧ orderOf (2 : ZMod u) ≠ 0) := by
        intro m hm hm3
        obtain ⟨m', a1, a2, a3, a4, a5, a6, a7⟩ := exists_neg_order m hm
        by_cases h6 : m' * q.exponent = 6
        · have hf3 : q.exponent = 2 := by
            have : q.exponent ≤ 2 := by nlinarith
            have : q.exponent ≠ 1 := fun h ↦ by
              have h7 := hf2 h; rw [h] at h6
              have := hm3 (a5 (by omega)); omega
            omega
          have h7 : m' = 3 := by rw [hf3] at h6; omega
          refine ⟨7, by norm_num, ?_, .inl ⟨ord_seven, a6 h7, hf3⟩⟩
          push_cast
          exact a7 7 _ (by norm_num) (by norm_num) (by rw [h7]; exact base7 q hp hf3)
        · have h8 : 3 * 1 ≤ m' * q.exponent := Nat.mul_le_mul a1 hf
          obtain ⟨u, h1, h2⟩ := exists_ord_two hZ (m := m' * q.exponent) (by omega) h6
          refine ⟨u, h1, ?_, .inr ⟨?_, fun h ↦ ?_, by omega⟩⟩
          · push_cast
            exact a7 u _ h1 (odd u h1 (by omega)) (base q m' u hp h2)
          · rw [h2, Nat.lcm_mul_right]; exact Nat.mul_dvd_mul_right a3 _
          · rw [h2]; exact Nat.mul_dvd_mul_right (a4 h) _
      obtain ⟨u₁, b1, b2, b3⟩ := one (n + 1) (by omega) (by omega)
      obtain ⟨u₂, c1, c2, c3⟩ := one n hn3 (by omega)
      refine ⟨u₁, u₂, ⟨b1, by simp [ordOne], b2⟩, ⟨c1, by simp [ordTwo]; omega, c2⟩, ?_⟩
      simp only [LieTypeIndex.fieldExponent_twistedA, lieN]
      rcases b3 with ⟨b3, b4, b5⟩ | ⟨b3, b4, b5⟩ <;> rcases c3 with ⟨c3, c4, c5⟩ | ⟨c3, c4, c5⟩
      · omega
      · obtain rfl : n = 5 := by omega
        rw [b3, b5] at *
        have h1 : 5 * 2 ∣ Nat.lcm (Nat.lcm 3 (orderOf (2 : ZMod u₂))) (2 * 2) :=
          c3.trans (Nat.lcm_dvd ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
            (Nat.dvd_lcm_right _ _))
        have h2 : 2 * 2 ∣ Nat.lcm 3 (orderOf (2 : ZMod u₂)) :=
          (c4 (by decide)).trans (Nat.dvd_lcm_right _ _)
        rw [Nat.lcm_eq_left h2] at h1
        have h3 : 3 ∣ Nat.lcm 3 (orderOf (2 : ZMod u₂)) := Nat.dvd_lcm_left _ _
        have h4 : 60 ∣ Nat.lcm 3 (orderOf (2 : ZMod u₂)) := by omega
        have := Nat.le_of_dvd (lcm_pos (by norm_num) c5) h4
        omega
      · obtain rfl : n = 6 := by omega
        rw [c3, c5] at *
        have h1 : 7 * 2 ∣ Nat.lcm (Nat.lcm (orderOf (2 : ZMod u₁)) 3) (2 * 2) :=
          b3.trans (Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
            (Nat.dvd_lcm_right _ _))
        have h2 : 2 * 2 ∣ Nat.lcm (orderOf (2 : ZMod u₁)) 3 :=
          (b4 (by decide)).trans (Nat.dvd_lcm_left _ _)
        rw [Nat.lcm_eq_left h2] at h1
        have h3 : 3 ∣ Nat.lcm (orderOf (2 : ZMod u₁)) 3 := Nat.dvd_lcm_right _ _
        have h4 : 84 ∣ Nat.lcm (orderOf (2 : ZMod u₁)) 3 := by omega
        have := Nat.le_of_dvd (lcm_pos b5 (by norm_num)) h4
        omega
      · set L := Nat.lcm (orderOf (2 : ZMod u₁)) (orderOf (2 : ZMod u₂)) with hL
        have h2 : 2 * q.exponent ∣ L := by
          rcases Nat.even_or_odd n with h | h
          · exact (b4 h.add_one).trans (Nat.dvd_lcm_left _ _)
          · exact (c4 h).trans (Nat.dvd_lcm_right _ _)
        have h3 : (n + 1) * q.exponent ∣ L := b3.trans (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) h2)
        have h4 : n * q.exponent ∣ L := c3.trans (Nat.lcm_dvd (Nat.dvd_lcm_right _ _) h2)
        have h5 := Nat.le_of_dvd (lcm_pos b5 c5) (cop (by simp) h3 h4)
        nlinarith [Nat.mul_pos (show 0 < n by omega) hf]
    | twistedD n q =>
      obtain ⟨hp, hn, hx⟩ := hd
      have hf := q.exponent_pos
      have hc := card_eq_two_pow hp
      have hf2 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [hc, h, pow_one]
      obtain ⟨u₁, h1, h1'⟩ := exists_ord_two hZ (m := 2 * n * q.exponent) (by nlinarith) (by nlinarith)
      obtain ⟨u₂, h2, h2'⟩ := exists_ord_two hZ (m := (2 * n - 2) * q.exponent)
        (by nlinarith [show 6 ≤ 2 * n - 2 by omega]) (by
          intro h
          have h7 : 6 ≤ 2 * n - 2 := by omega
          have h8 : q.exponent = 1 := by nlinarith
          rw [h8] at h
          exact hx ⟨by omega, hf2 h8⟩)
      refine ⟨u₁, u₂, ⟨h1, by simp [ordOne]; omega, ?_⟩, ⟨h2, by simp [ordTwo]; omega, ?_⟩, ?_⟩
      · simpa [ordBase, ordOne] using base q (2 * n) u₁ hp h1'
      · simpa [ordBase, ordTwo] using base q (2 * n - 2) u₂ hp h2'
      · rw [h1', h2']
        simp only [LieTypeIndex.fieldExponent_twistedD, lieN]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have e : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [e]
        have h3 := cop (f := 2 * q.exponent) (a := k + 1) (b := k)
          (L := Nat.lcm (2 * (k + 1) * q.exponent) (2 * k * q.exponent)) (by simp)
          (by have := Nat.dvd_lcm_left (2 * (k + 1) * q.exponent) (2 * k * q.exponent); convert this using 1; ring)
          (by have := Nat.dvd_lcm_right (2 * (k + 1) * q.exponent) (2 * k * q.exponent); convert this using 1; ring)
        have h4 := Nat.le_of_dvd (lcm_pos (by positivity) (by
          have : 0 < k := by omega
          positivity)) h3
        rw [Nat.add_sub_cancel]
        nlinarith [Nat.mul_pos (show 0 < (k + 1) * k by nlinarith) hf]
    | D n q =>
      obtain ⟨hp, hn, ho⟩ := hd
      have hf := q.exponent_pos
      obtain ⟨u₁, h1, h1'⟩ := exists_ord_two hZ (m := (2 * n - 2) * q.exponent)
        (by nlinarith [show 8 ≤ 2 * n - 2 by omega]) (by nlinarith [show 8 ≤ 2 * n - 2 by omega])
      obtain ⟨u₂, h2, h2'⟩ := exists_ord_two hZ (m := n * q.exponent) (by nlinarith) (by
        intro h
        have h8 : q.exponent = 1 := by nlinarith
        rw [h8, mul_one] at h
        rw [h] at ho; exact absurd ho (by decide))
      refine ⟨u₁, u₂, ⟨h1, by simp [ordOne]; omega, ?_⟩, ⟨h2, by simp [ordTwo, ho]; omega, ?_⟩, ?_⟩
      · simpa [ordBase, ordOne] using base q (2 * n - 2) u₁ hp h1'
      · simpa [ordBase, ordTwo, ho] using base q n u₂ hp h2'
      · rw [h1', h2']
        simp only [LieTypeIndex.fieldExponent_D, lieN]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have e : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [e]
        have h3 := cop (f := q.exponent) (a := 2 * k) (b := k + 1)
          (L := Nat.lcm (2 * k * q.exponent) ((k + 1) * q.exponent)) (by
            refine Nat.Coprime.mul_left (Nat.coprime_two_left.2 ho) (by simp))
          (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
        have h4 := Nat.le_of_dvd (lcm_pos (by
          have : 0 < k := by omega
          positivity) (by positivity)) h3
        rw [Nat.add_sub_cancel]
        nlinarith [Nat.mul_pos (show 0 < (k + 1) * k by nlinarith) hf]
    | _ => exact hd.elim
  · intro hd
    have two : ∀ (q : PrimePower) (t : ℕ), q.p = 2 → 3 ≤ t → Odd t → ∃ u₂ : ℕ, u₂.Prime ∧
        orderOf (q.card : ZMod u₂) = t ∧ (t * q.exponent ≠ 6 →
          orderOf (2 : ZMod u₂) = t * q.exponent) := by
      intro q t hp ht ho
      have hf := q.exponent_pos
      by_cases h6 : t * q.exponent = 6
      · have : q.exponent ≤ 2 := by nlinarith
        have : q.exponent ≠ 1 := fun h ↦ by
          rw [h, mul_one] at h6; rw [h6] at ho; exact absurd ho (by decide)
        have h2 : q.exponent = 2 := by omega
        have h3 : t = 3 := by rw [h2] at h6; omega
        exact ⟨7, by norm_num, by rw [h3]; exact base7 q hp h2, fun h ↦ absurd h6 h⟩
      · obtain ⟨u, h1, h2⟩ := exists_ord_two hZ (m := t * q.exponent) (by nlinarith) h6
        exact ⟨u, h1, base q t u hp h2, fun _ ↦ h2⟩
    cases d with
    | B n q =>
      obtain ⟨hp, hn, hx⟩ := hd
      have hf := q.exponent_pos
      have hc := card_eq_two_pow hp
      have hf2 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [hc, h, pow_one]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨u, h1, h2⟩ := exists_ord_two hZ (m := 2 * n * q.exponent) (by nlinarith) (by
          intro h
          have h8 : q.exponent = 1 := by nlinarith
          rw [h8] at h
          exact hx ⟨by omega, hf2 h8⟩)
        exact ⟨u, ⟨h1, by simp [ordOne]; omega, by
          simpa [ordBase, ordOne] using base q (2 * n) u hp h2⟩, by simpa [ordOne] using h2⟩
      · have ho : Odd (ordTwo (.B n q)) := by
          simp only [ordTwo]
          split_ifs with h
          · exact h
          · exact Nat.Even.sub_odd (by omega) (Nat.not_odd_iff_even.1 h) odd_one
        have h3 : 3 ≤ ordTwo (.B n q) := by
          simp only [ordTwo]
          split_ifs with h
          · exact hn
          · have : n ≠ 3 := by rintro rfl; exact h (by decide)
            omega
        obtain ⟨u, h1, h2, h4⟩ := two q _ hp h3 ho
        exact ⟨u, ⟨h1, by omega, by simpa [ordBase] using h2⟩, by simpa using h4⟩
      · intro n' q' he hx'
        injection he with e1 e2
        subst e1; subst e2
        have h7 : 4 ≤ 2 * n - 2 := by omega
        obtain ⟨u, h1, h2⟩ := exists_ord_two hZ (m := (2 * n - 2) * q.exponent) (by nlinarith) (by
          intro h
          have h8 : q.exponent = 1 := by
            by_contra h9
            have : 4 * 2 ≤ (2 * n - 2) * q.exponent := Nat.mul_le_mul h7 (by omega)
            omega
          rw [h8] at h
          exact hx' ⟨by omega, hf2 h8⟩)
        exact ⟨u, ⟨n, q, rfl, h1, by omega, base q _ u hp h2⟩, h2⟩
    | D n q =>
      obtain ⟨hp, hn, he, hx⟩ := hd
      have hf := q.exponent_pos
      have hc := card_eq_two_pow hp
      have hf2 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [hc, h, pow_one]
      have h7 : 6 ≤ 2 * n - 2 := by omega
      refine ⟨?_, ?_, fun n q h ↦ by cases h⟩
      · obtain ⟨u, h1, h2⟩ := exists_ord_two hZ (m := (2 * n - 2) * q.exponent) (by nlinarith) (by
          intro h
          have h8 : q.exponent = 1 := by nlinarith
          rw [h8] at h
          exact hx ⟨by omega, hf2 h8⟩)
        exact ⟨u, ⟨h1, by simp [ordOne]; omega, by
          simpa [ordBase, ordOne] using base q (2 * n - 2) u hp h2⟩, by simpa [ordOne] using h2⟩
      · have ho' : ¬ Odd n := Nat.not_odd_iff_even.2 he
        have ho : Odd (n - 1) := Nat.Even.sub_odd (by omega) he odd_one
        obtain ⟨u, h1, h2, h4⟩ := two q (n - 1) hp (by omega) ho
        exact ⟨u, ⟨h1, by simp [ordTwo, ho']; omega, by simpa [ordBase, ordTwo, ho'] using h2⟩, by
          simpa [ordTwo, ho'] using h4⟩
    | _ => exact hd.elim

end Kourovka.Blueprint
