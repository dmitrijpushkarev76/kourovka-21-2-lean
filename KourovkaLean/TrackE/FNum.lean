import KourovkaLean.TrackE.HNum

/-!
# TEXT F, Step 1 and the order: `F_primes`, `F_12`, `F_order`
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

/-- The parameters: (A), or (B) and (C) together. -/
theorem InF.cases {d : LieTypeIndex} (h : InF d) : ∃ (n : ℕ) (q : PrimePower), q.p ≠ 2 ∧
    (d = .twistedD n q ∧ 4 ≤ n ∨ d = .D n q ∧ 5 ≤ n) := by
  rcases h with ⟨n, q, hq, h | ⟨h, hn, -⟩⟩ | ⟨n, q, hq, h, hn, -⟩
  · exact ⟨n, q, hq, .inl h⟩
  · exact ⟨n, q, hq, .inr ⟨h, hn⟩⟩
  · exact ⟨n, q, hq, .inr ⟨h, by omega⟩⟩

theorem q_facts (q : PrimePower) (hq : q.p ≠ 2) :
    q.p ∣ q.card ∧ 3 ≤ q.card ∧ (q.card % 4 = 1 ∨ q.card % 4 = 3) := by
  have h1 : q.p ∣ q.card := by rw [q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
  have h2 : Odd q.card := by rw [q.card_def]; exact (q.prime_p.odd_of_ne_two hq).pow
  have h3 := two_le_card q
  obtain ⟨k, hk⟩ := h2
  exact ⟨h1, by omega, by omega⟩

theorem lcm_two_mul (m : ℕ) : Nat.lcm 2 (2 * m) = 2 * m := Nat.lcm_eq_right (dvd_mul_right _ _)

theorem lcm_two_odd {m : ℕ} (h : Odd m) : Nat.lcm 2 m = 2 * m :=
  Nat.Coprime.lcm_eq_mul (Nat.coprime_two_left.2 h)

theorem cyc_even (Q m : ℕ) : cycOrder Q (2 * m) = Q ^ m + 1 := by
  rw [cycOrder, if_pos (even_two_mul m), lcm_two_mul, Nat.mul_div_cancel_left _ two_pos]

theorem cyc_odd (Q : ℕ) {m : ℕ} (h : Odd m) : cycOrder Q m = Q ^ m - 1 := by
  rw [cycOrder, if_neg (Nat.not_even_iff_odd.2 h), lcm_two_odd h, Nat.mul_div_cancel_left _ two_pos]

/-- The data of one torus class: `e`, `|C_W|`, `|Isom(C_V(x))|`. -/
structure Tor (d : LieTypeIndex) (e c i : ℕ) : Prop where
  cyc : cycOrder d.fieldOrder e = c
  iso : isoOrder d e = i

theorem tor_D_top {n : ℕ} (hn : 5 ≤ n) (q : PrimePower) :
    Tor (.D n q) (2 * (n - 1)) (q.card ^ (n - 1) + 1) (q.card + 1) := by
  refine ⟨cyc_even _ _, ?_⟩
  change omegaOrder (Odd (2 * (n - 1))) q.card (n - Nat.lcm 2 (2 * (n - 1)) / 2) = _
  rw [lcm_two_mul, show n - 2 * (n - 1) / 2 = 1 by omega, omega_one,
    if_neg (by rw [Nat.not_odd_iff_even]; exact even_two_mul _)]

theorem tor_D_odd {n : ℕ} (hn : Odd n) (q : PrimePower) :
    Tor (.D n q) n (q.card ^ n - 1) 1 := by
  refine ⟨cyc_odd _ hn, ?_⟩
  change omegaOrder (Odd n) q.card (n - Nat.lcm 2 n / 2) = _
  rw [lcm_two_odd hn, show n - 2 * n / 2 = 0 by omega, omega_zero]

theorem tor_D_even {n : ℕ} (hn : 5 ≤ n) (hn' : Odd (n - 1)) (q : PrimePower) :
    Tor (.D n q) (n - 1) (q.card ^ (n - 1) - 1) (q.card - 1) := by
  refine ⟨cyc_odd _ hn', ?_⟩
  change omegaOrder (Odd (n - 1)) q.card (n - Nat.lcm 2 (n - 1) / 2) = _
  rw [lcm_two_odd hn', show n - 2 * (n - 1) / 2 = 1 by omega, omega_one, if_pos hn']

theorem tor_tD_top (n : ℕ) (q : PrimePower) : Tor (.twistedD n q) (2 * n) (q.card ^ n + 1) 1 := by
  refine ⟨cyc_even _ _, ?_⟩
  change omegaOrder (Even (2 * n)) q.card (n - Nat.lcm 2 (2 * n) / 2) = _
  rw [lcm_two_mul, show n - 2 * n / 2 = 0 by omega, omega_zero]

theorem tor_tD_snd {n : ℕ} (hn : 4 ≤ n) (q : PrimePower) :
    Tor (.twistedD n q) (2 * (n - 1)) (q.card ^ (n - 1) + 1) (q.card - 1) := by
  refine ⟨cyc_even _ _, ?_⟩
  change omegaOrder (Even (2 * (n - 1))) q.card (n - Nat.lcm 2 (2 * (n - 1)) / 2) = _
  rw [lcm_two_mul, show n - 2 * (n - 1) / 2 = 1 by omega, omega_one, if_pos (even_two_mul _)]

/-- `x` and `q x`, `q ≡ ±1`: no odd prime divides both products. For `ZMod r`. -/
theorem no_common {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : (1 : ZMod r) ≠ -1 := by
  haveI := Fact.mk hr
  intro h
  have h1 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h1))

theorem z_add {r Q k : ℕ} (h : r ∣ Q ^ k + 1) : (Q : ZMod r) ^ k = -1 := by
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at this; exact eq_neg_of_add_eq_zero_left this

theorem z_sub {r Q k : ℕ} (hQ : 0 < Q) (h : r ∣ Q ^ k - 1) : (Q : ZMod r) ^ k = 1 := by
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hQ)] at this
  push_cast at this; exact sub_eq_zero.1 this

/-- `|C| /d` is odd if both factors are `2 mod 4` and `d = 4`. -/
theorem odd_div_four {a b g : ℕ} (hg : g = 4) (ha : a % 4 = 2) (hb : b % 4 = 2) : Odd (a * b / g) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = 2 * (2 * x + 1) := ⟨a / 4, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = 2 * (2 * y + 1) := ⟨b / 4, by omega⟩
  rw [hg, show 2 * (2 * x + 1) * (2 * (2 * y + 1)) = 4 * ((2 * x + 1) * (2 * y + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
  exact (odd_two_mul_add_one x).mul (odd_two_mul_add_one y)

theorem gcd_two {a : ℕ} (ha : a % 4 = 2) : Nat.gcd 4 a = 2 := by
  rw [Nat.gcd_rec, ha]; norm_num

theorem odd_div_two {a g : ℕ} (hg : g = Nat.gcd 4 a) (ha : a % 4 = 2) : Odd (a * 1 / g) := by
  rw [hg, gcd_two ha, Nat.odd_iff]; omega

/-- All facts about the two tori. -/
structure Two (d : LieTypeIndex) (n c₁ i₁ c₂ i₂ : ℕ) : Prop where
  t₁ : Tor d (ordOne d) c₁ i₁
  t₂ : Tor d (ordTwo d) c₂ i₂
  h5 : 5 ≤ ordOne d ∧ 5 ≤ ordTwo d ∧ ordOne d ≠ ordTwo d
  cl : IsCl d n
  s₁ : n < Nat.lcm 2 (ordOne d) ∧ SmallU d n (ordOne d)
  s₂ : n < Nat.lcm 2 (ordTwo d) ∧ SmallU d n (ordTwo d)
  dv : diagNumber d ∣ 4 ∧ diagNumber d ∣ c₁ * i₁ ∧ diagNumber d ∣ c₂ * i₂
  odd : ∀ r, r.Prime → r ≠ 2 → r ∣ c₁ * i₁ → ¬ r ∣ c₂ * i₂
  two : ¬ 4 ∣ c₁ ∧ ¬ 4 ∣ i₁ ∧ Odd (c₁ * i₁ / diagNumber d) ∨
    ¬ 4 ∣ c₂ ∧ ¬ 4 ∣ i₂ ∧ Odd (c₂ * i₂ / diagNumber d)
  p : ¬ d.characteristic ∣ c₁ * i₁ ∧ ¬ d.characteristic ∣ c₂ * i₂

theorem two_pow_facts (q : PrimePower) (hq : q.p ≠ 2) (k : ℕ) (hk : k ≠ 0) :
    ¬ q.p ∣ q.card ^ k - 1 ∧ ¬ q.p ∣ q.card ^ k + 1 ∧ q.card ^ k % 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := q_facts q hq
  refine ⟨not_dvd_sub q.prime_p h1 (by omega) hk, not_dvd_add q.prime_p h1 hk, ?_⟩
  have : Odd q.card := by rw [Nat.odd_iff]; omega
  exact Nat.odd_iff.1 this.pow

theorem pnd1 (q : PrimePower) (hq : q.p ≠ 2) : ¬ q.p ∣ q.card - 1 ∧ ¬ q.p ∣ q.card + 1 := by
  have := two_pow_facts q hq 1 one_ne_zero
  rw [pow_one] at this; exact ⟨this.1, this.2.1⟩

theorem ndm {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b := fun h ↦
  (hp.dvd_mul.1 h).elim ha hb

theorem two_tD {n : ℕ} (hn : 4 ≤ n) {q : PrimePower} (hq : q.p ≠ 2) :
    Two (.twistedD n q) n (q.card ^ n + 1) 1 (q.card ^ (n - 1) + 1) (q.card - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have o1 : ordOne (.twistedD (m + 1) q) = 2 * (m + 1) := rfl
  have o2 : ordTwo (.twistedD (m + 1) q) = 2 * (m + 1 - 1) := by
    simp only [ordTwo]; omega
  obtain ⟨-, q3, q4⟩ := q_facts q hq
  have hp := q.prime_p
  obtain ⟨a1, a2, a3⟩ := two_pow_facts q hq (m + 1) (by omega)
  obtain ⟨b1, b2, b3⟩ := two_pow_facts q hq m (by omega)
  have hodd : Odd q.card := by rw [Nat.odd_iff]; omega
  have hd : diagNumber (.twistedD (m + 1) q) = Nat.gcd 4 (q.card ^ (m + 1) + 1) := rfl
  refine ⟨o1 ▸ tor_tD_top _ q, o2 ▸ tor_tD_snd hn q, by omega, ⟨by omega, q, hq, by simp⟩, ?_, ?_,
    ⟨hd ▸ Nat.gcd_dvd_left _ _, by rw [mul_one, hd]; exact Nat.gcd_dvd_right _ _, ?_⟩, ?_, ?_, ?_⟩
  · rw [o1, SmallU, lcm_two_mul]; exact ⟨by omega, .inl rfl⟩
  · rw [o2, SmallU, lcm_two_mul]; exact ⟨by omega, .inr ⟨by omega, q, .inr rfl⟩⟩
  · refine (hd ▸ Nat.gcd_dvd_left _ _ : _ ∣ 4).trans ?_
    exact Nat.mul_dvd_mul (a := 2) (c := 2) (by rw [Nat.add_sub_cancel]; omega) (by omega)
  · intro r hr hr2 h1 h2
    have key := no_common hr hr2
    rw [mul_one] at h1
    have e1 := z_add h1
    rw [Nat.add_sub_cancel] at h2
    rw [pow_succ] at e1
    rcases hr.dvd_mul.1 h2 with h2 | h2
    · rw [z_add h2] at e1
      have e2 : (q.card : ZMod r) = 1 := by linear_combination -e1
      have e3 := z_add h2
      rw [e2, one_pow] at e3; exact key e3
    · have e2 := z_sub (r := r) (Q := q.card) (k := 1) (by omega) (by rwa [pow_one])
      rw [pow_one] at e2
      rw [e2, one_pow, mul_one] at e1; exact key e1
  · rcases Nat.even_or_odd (m + 1) with he | ho
    · have := pow_mod_four_even hodd he
      exact .inl ⟨by omega, by norm_num, odd_div_two hd (by omega)⟩
    · rcases q4 with h4 | h4
      · have := pow_mod_four h4 (m + 1)
        exact .inl ⟨by omega, by norm_num, odd_div_two hd (by omega)⟩
      · have h5 := pow_mod_four_odd h4 ho
        have h6 : q.card ^ m % 4 = 1 := pow_mod_four_even hodd (by
          obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩)
        rw [Nat.add_sub_cancel]
        exact .inr ⟨by omega, by omega, odd_div_four (hd.trans (Nat.gcd_eq_left (by omega)))
          (by omega) (by omega)⟩
  · rw [mul_one, Nat.add_sub_cancel]
    exact ⟨a2, ndm hp b2 (pnd1 q hq).1⟩

theorem two_D_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {q : PrimePower} (hq : q.p ≠ 2) :
    Two (.D n q) n (q.card ^ (n - 1) + 1) (q.card + 1) (q.card ^ n - 1) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have o1 : ordOne (.D (m + 1) q) = 2 * (m + 1 - 1) := by simp only [ordOne]; omega
  have o2 : ordTwo (.D (m + 1) q) = m + 1 := by simp only [ordTwo, if_pos ho]
  obtain ⟨-, q3, q4⟩ := q_facts q hq
  have hp := q.prime_p
  obtain ⟨a1, a2, a3⟩ := two_pow_facts q hq (m + 1) (by omega)
  obtain ⟨b1, b2, b3⟩ := two_pow_facts q hq m (by omega)
  have hodd : Odd q.card := by rw [Nat.odd_iff]; omega
  have he : Even m := by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
  have h6 : q.card ^ m % 4 = 1 := pow_mod_four_even hodd he
  have hd : diagNumber (.D (m + 1) q) = Nat.gcd 4 (q.card ^ (m + 1) - 1) := rfl
  refine ⟨o1 ▸ tor_D_top hn q, ⟨by rw [o2]; exact (tor_D_odd ho q).cyc, by rw [o2]; exact (tor_D_odd ho q).iso⟩,
    by omega, ⟨by omega, q, hq, by simp⟩, ?_, ?_,
    ⟨hd ▸ Nat.gcd_dvd_left _ _, ?_, by rw [mul_one, hd]; exact Nat.gcd_dvd_right _ _⟩, ?_, ?_, ?_⟩
  · rw [o1, SmallU, lcm_two_mul]; exact ⟨by omega, .inr ⟨by omega, q, .inl rfl⟩⟩
  · rw [o2, SmallU, lcm_two_odd ho]; exact ⟨by omega, .inl rfl⟩
  · refine (hd ▸ Nat.gcd_dvd_left _ _ : _ ∣ 4).trans ?_
    exact Nat.mul_dvd_mul (a := 2) (c := 2) (by rw [Nat.add_sub_cancel]; omega) (by omega)
  · intro r hr hr2 h1 h2
    have key := no_common hr hr2
    rw [mul_one] at h2
    have e1 := z_sub (by omega) h2
    rw [Nat.add_sub_cancel] at h1
    rw [pow_succ] at e1
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · rw [z_add h1] at e1
      have e2 : (q.card : ZMod r) = -1 := by linear_combination -e1
      have e3 := z_add h1
      rw [e2, he.neg_one_pow] at e3; exact key e3
    · have e2 := z_add (r := r) (Q := q.card) (k := 1) (by rwa [pow_one])
      rw [pow_one] at e2
      rw [e2, he.neg_one_pow, one_mul] at e1; exact key e1.symm
  · rcases q4 with h4 | h4
    · have := pow_mod_four h4 (m + 1)
      rw [Nat.add_sub_cancel]
      exact .inl ⟨by omega, by omega, odd_div_four (hd.trans (Nat.gcd_eq_left (by omega)))
        (by omega) (by omega)⟩
    · have h5 := pow_mod_four_odd h4 ho
      exact .inr ⟨by omega, by norm_num, odd_div_two hd (by omega)⟩
  · rw [mul_one, Nat.add_sub_cancel]
    exact ⟨ndm hp b2 (pnd1 q hq).2, a1⟩

theorem two_D_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) {q : PrimePower} (hq : q.p ≠ 2) :
    Two (.D n q) n (q.card ^ (n - 1) + 1) (q.card + 1) (q.card ^ (n - 1) - 1) (q.card - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have o1 : ordOne (.D (m + 1) q) = 2 * (m + 1 - 1) := by simp only [ordOne]; omega
  have o2 : ordTwo (.D (m + 1) q) = m + 1 - 1 := by
    simp only [ordTwo, if_neg (Nat.not_odd_iff_even.2 he)]
  have ho : Odd (m + 1 - 1) := by obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩
  have hm5 : 5 ≤ m := by obtain ⟨k, hk⟩ := he; omega
  obtain ⟨-, q3, q4⟩ := q_facts q hq
  have hp := q.prime_p
  obtain ⟨b1, b2, b3⟩ := two_pow_facts q hq m (by omega)
  have hodd : Odd q.card := by rw [Nat.odd_iff]; omega
  have h7 : q.card ^ (m + 1) % 4 = 1 := pow_mod_four_even hodd he
  have h8 : 4 ∣ q.card ^ (m + 1) - 1 := by omega
  have hd : diagNumber (.D (m + 1) q) = 4 := Nat.gcd_eq_left h8
  refine ⟨o1 ▸ tor_D_top hn q, o2 ▸ tor_D_even hn ho q,
    ⟨by rw [o1]; omega, by rw [o2]; omega, by rw [o1, o2]; omega⟩, ⟨by omega, q, hq, by simp⟩, ?_, ?_,
    ⟨hd ▸ dvd_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [o1, SmallU, lcm_two_mul]; exact ⟨by omega, .inr ⟨by omega, q, .inl rfl⟩⟩
  · rw [o2, SmallU, lcm_two_odd ho]; exact ⟨by omega, .inr ⟨by omega, q, .inl rfl⟩⟩
  · rw [hd]
    exact Nat.mul_dvd_mul (a := 2) (c := 2) (by rw [Nat.add_sub_cancel]; omega) (by omega)
  · rw [hd]
    exact Nat.mul_dvd_mul (a := 2) (c := 2) (by rw [Nat.add_sub_cancel]; omega) (by omega)
  · intro r hr hr2 h1 h2
    have key := no_common hr hr2
    rw [Nat.add_sub_cancel] at h1 h2 ho
    have e2 : (q.card : ZMod r) ^ m = 1 := by
      rcases hr.dvd_mul.1 h2 with h2 | h2
      · exact z_sub (by omega) h2
      · have := z_sub (r := r) (Q := q.card) (k := 1) (by omega) (by rwa [pow_one])
        rw [pow_one] at this; rw [this, one_pow]
    have e1 : (q.card : ZMod r) ^ m = -1 := by
      rcases hr.dvd_mul.1 h1 with h1 | h1
      · exact z_add h1
      · have := z_add (r := r) (Q := q.card) (k := 1) (by rwa [pow_one])
        rw [pow_one] at this; rw [this, ho.neg_one_pow]
    exact key (e2.symm.trans e1)
  · rw [Nat.add_sub_cancel] at ho ⊢
    rcases q4 with h4 | h4
    · have := pow_mod_four h4 m
      exact .inl ⟨by omega, by omega, odd_div_four hd (by omega) (by omega)⟩
    · have := pow_mod_four_odd h4 ho
      exact .inr ⟨by omega, by omega, odd_div_four hd (by omega) (by omega)⟩
  · rw [Nat.add_sub_cancel]
    exact ⟨ndm hp b2 (pnd1 q hq).2, ndm hp b1 (pnd1 q hq).1⟩

theorem InF.two {d : LieTypeIndex} (h : InF d) : ∃ n c₁ i₁ c₂ i₂, 4 ≤ n ∧ Two d n c₁ i₁ c₂ i₂ := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h
  · exact ⟨n, _, _, _, _, hn, two_tD hn hq⟩
  · rcases Nat.even_or_odd n with he | ho
    · exact ⟨n, _, _, _, _, by omega, two_D_even hn he hq⟩
    · exact ⟨n, _, _, _, _, by omega, two_D_odd hn ho hq⟩

theorem ordBase_D {d : LieTypeIndex} (h : InF d) (u : ℕ) :
    ((ordBase d : ℤ) : ZMod u) = (d.fieldOrder : ZMod u) := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h <;> simp [ordBase]

theorem isU1_iff {d : LieTypeIndex} (h : InF d) {u : ℕ} :
    IsU1 d u ↔ u.Prime ∧ orderOf (d.fieldOrder : ZMod u) = ordOne d := by
  obtain ⟨_, _, _, _, _, _, h2⟩ := InF.two h
  have := h2.h5
  rw [IsU1, ordBase_D h]; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by omega, h.2⟩⟩

theorem isU2_iff {d : LieTypeIndex} (h : InF d) {u : ℕ} :
    IsU2 d u ↔ u.Prime ∧ orderOf (d.fieldOrder : ZMod u) = ordTwo d := by
  obtain ⟨_, _, _, _, _, _, h2⟩ := InF.two h
  have := h2.h5
  rw [IsU2, ordBase_D h]; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by omega, h.2⟩⟩

theorem InF.std {d : LieTypeIndex} (h : InF d) : d.InStandardRange ∧ d ≠ .tits ∧ d.characteristic ≠ 2 := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h
  · exact ⟨by rw [LieTypeIndex.inStandardRange_iff]; exact hn, by simp, hq⟩
  · exact ⟨by rw [LieTypeIndex.inStandardRange_iff]; change 4 ≤ n; omega, by simp, hq⟩

/-- A prime of one of the two classes divides `|Inndiag S|`. -/
theorem InF.dvd {d : LieTypeIndex} (h : InF d) {u : ℕ} (hu : u.Prime)
    (hk : orderOf (d.fieldOrder : ZMod u) = ordOne d ∨ orderOf (d.fieldOrder : ZMod u) = ordTwo d) :
    u ∣ inndiagOrder d := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h
  · simp only [LieTypeIndex.fieldOrder_twistedD, ordOne, ordTwo] at hk
    rcases hk with hk | hk
    · have : u ∣ q.card ^ n + 1 := by
        have := dp (p := q.card) (h := 1) (i := n) hu (by rw [hk, one_mul]) (by omega)
        rwa [pow_one] at this
      exact (this.mul_left _).mul_right _
    · have : u ∣ q.card ^ (2 * (n - 1)) - 1 := by
        rw [Item4.dvd_pow_sub_one (by have := two_le_card q; omega), hk]
        exact dvd_of_eq (by omega)
      exact (mem_prod (g := fun i ↦ q.card ^ (2 * i) - 1) (i := n - 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
        this).mul_left _
  · simp only [LieTypeIndex.fieldOrder_D, ordOne, ordTwo] at hk
    have h1 : ∀ i, 1 ≤ i → i ≤ n - 1 → orderOf (q.card : ZMod u) ∣ 2 * i → u ∣ inndiagOrder (.D n q) := by
      intro i h1 h2 h3
      refine (mem_prod (g := fun i ↦ q.card ^ (2 * i) - 1) (i := i) (mem_Icc.2 ⟨h1, h2⟩) ?_).mul_left _
      rwa [Item4.dvd_pow_sub_one (by have := two_le_card q; omega)]
    rcases hk with hk | hk
    · exact h1 (n - 1) (by omega) le_rfl (dvd_of_eq (by omega))
    · split_ifs at hk with ho
      · have : u ∣ q.card ^ n - 1 := by
          rw [Item4.dvd_pow_sub_one (by have := two_le_card q; omega), hk]
        exact (this.mul_left _).mul_right _
      · exact h1 (n - 1) (by omega) le_rfl (by rw [hk]; exact dvd_mul_left _ _)

end TrackE

open TrackE

theorem f_primes : F_primes := by
  intro d h
  obtain ⟨n, _, _, _, _, _, h2⟩ := InF.two h
  obtain ⟨a1, a2, -⟩ := h2.h5
  obtain ⟨hst, -, hc⟩ := InF.std h
  have hp := d.characteristic_prime
  have hq : d.fieldOrder = d.characteristic ^ d.fieldExponent := d.fieldOrder_eq_characteristic_pow
  have hf := d.fieldExponent_pos
  have ex : ∀ k, 5 ≤ k → ∃ s, s.Prime ∧ orderOf (d.fieldOrder : ZMod s) = k ∧
      orderOf (d.characteristic : ZMod s) = k * d.fieldExponent := by
    intro k hk
    have hkf : 3 ≤ k * d.fieldExponent := by nlinarith
    obtain ⟨s, hs, ho⟩ := exists_primitive_prime (a := d.characteristic)
      (by have := hp.two_le; omega) hkf
    refine ⟨s, hs, ?_, ho⟩
    rw [hq, Nat.cast_pow, orderOf_pow' _ hf.ne', ho, Nat.gcd_eq_right (dvd_mul_left _ _),
      Nat.mul_div_cancel _ hf]
  refine ⟨a1, a2, ?_, ?_, fun u hu ↦ ?_⟩
  · obtain ⟨s, h3, h4, h5⟩ := ex _ a1
    exact ⟨s, (isU1_iff h).2 ⟨h3, h4⟩, h5⟩
  · obtain ⟨s, h3, h4, h5⟩ := ex _ a2
    exact ⟨s, (isU2_iff h).2 ⟨h3, h4⟩, h5⟩
  · rw [isU1_iff h, isU2_iff h] at hu
    have hup : u.Prime := hu.elim (·.1) (·.1)
    have hk : orderOf (d.fieldOrder : ZMod u) = ordOne d ∨ orderOf (d.fieldOrder : ZMod u) = ordTwo d :=
      hu.imp (·.2) (·.2)
    have h5 : 5 ≤ orderOf (d.fieldOrder : ZMod u) := by omega
    have h6 := Nat.le_of_dvd (by have := hup.two_le; omega)
      (primitive_prime_dvd hup (by omega : 0 < orderOf (d.fieldOrder : ZMod u)) rfl)
    have h7 : 7 ≤ u := by
      by_contra h8
      obtain rfl : u = 6 := by omega
      exact absurd hup (by norm_num)
    refine ⟨h7, ?_, ?_⟩
    · rintro rfl
      have h0 : (d.fieldOrder : ZMod d.characteristic) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (hq ▸ dvd_pow_self _ hf.ne')
      haveI := Fact.mk hp
      rw [h0, orderOf_zero] at h5; omega
    · have h8 := InF.dvd h hup hk
      rw [← order_mul_diag d hst] at h8
      refine (hup.dvd_mul.1 h8).resolve_right fun h9 ↦ ?_
      have := Nat.le_of_dvd (by norm_num) (h9.trans h2.dv.1); omega

theorem f_12 : F_12 := by
  intro d h
  obtain ⟨n, c₁, i₁, c₂, i₂, -, h2⟩ := InF.two h
  have e1 : centOdd d (ordOne d) = c₁ * i₁ := by rw [centOdd, h2.t₁.cyc, h2.t₁.iso]
  have e2 : centOdd d (ordTwo d) = c₂ * i₂ := by rw [centOdd, h2.t₂.cyc, h2.t₂.iso]
  obtain ⟨-, d1, d2⟩ := h2.dv
  rw [torO, torO, e1, e2]
  have k1 := Nat.div_dvd_of_dvd d1
  have k2 := Nat.div_dvd_of_dvd d2
  refine ⟨d1, d2, Nat.coprime_of_dvd fun r hr h3 h4 ↦ ?_, ?_⟩
  · by_cases hr2 : r = 2
    · subst hr2
      rcases h2.two with ⟨-, -, h5⟩ | ⟨-, -, h5⟩
      · exact (Nat.not_even_iff_odd.2 h5) (even_iff_two_dvd.2 h3)
      · exact (Nat.not_even_iff_odd.2 h5) (even_iff_two_dvd.2 h4)
    · exact h2.odd r hr hr2 (h3.trans k1) (h4.trans k2)
  · exact ndm d.characteristic_prime (fun h ↦ h2.p.1 (h.trans k1)) (fun h ↦ h2.p.2 (h.trans k2))

theorem f_order : F_order := by
  intro d h
  obtain ⟨hst, ht, hc⟩ := InF.std h
  have hQ := d.one_lt_fieldOrder
  have hf := d.fieldExponent_pos
  have key : ∀ n : ℕ, 4 ≤ n → topM d = n * (n - 1) →
      inndiagOrder d < d.fieldOrder ^ (2 * (n * (n - 1)) + n) →
      (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (7 / 3 : ℝ) ∧
        12 ≤ d.fieldExponent * topM d := by
    intro n hn hM h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at *
    constructor
    · rw [hM]
      calc (lieOrder d : ℝ) < ((d.fieldOrder ^ (2 * ((m + 1) * m) + (m + 1)) : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_le_self _ _).trans_lt h1
        _ = (d.fieldOrder : ℝ) ^ ((2 * ((m + 1) * m) + (m + 1) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; ring
        _ ≤ (d.fieldOrder : ℝ) ^ ((((m + 1) * m : ℕ) : ℝ) * (7 / 3)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ.le) ?_
            have : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
            push_cast; nlinarith
        _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; push_cast; ring
    · rw [hM]
      have h2 : 4 * 3 ≤ (m + 1) * m := Nat.mul_le_mul hn (by omega)
      exact h2.trans (Nat.le_mul_of_pos_left _ hf)
  have hprod : ∀ (Q k : ℕ), ∏ i ∈ Icc 1 k, (Q ^ (2 * i) - 1) ≤ Q ^ (k * (k + 1)) := fun Q k ↦ by
    rw [← sum_Icc_two_mul]; exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
  suffices h1 : (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (7 / 3 : ℝ) ∧
      12 ≤ d.fieldExponent * topM d from ⟨h1.1, h1.2, lie_charPart d hst ht⟩
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := InF.cases h
  · refine key n hn rfl ?_
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_twistedD] at hQ ⊢
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    -- `(q^n + 1)(q² - 1) < q^{n+2}`
    have h2 : (q.card ^ (m + 1) + 1) * (q.card ^ 2 - 1) < q.card ^ (m + 1 + 2) := by
      have h3 : q.card ^ 2 ≤ q.card ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
      obtain ⟨x, hx⟩ : ∃ x, q.card ^ 2 = x + 1 := ⟨q.card ^ 2 - 1, by omega⟩
      rw [pow_add _ (m + 1) 2, hx, Nat.add_sub_cancel]
      rw [hx] at h3
      nlinarith
    have h5 : ∏ i ∈ Icc 1 m, (q.card ^ (2 * i) - 1) ≤ (q.card ^ 2 - 1) * q.card ^ (m * (m + 1) - 2) := by
      have h6 : (1 : ℕ) ∈ Icc 1 m := mem_Icc.2 ⟨le_rfl, by omega⟩
      rw [← mul_prod_erase _ _ h6, mul_one]
      refine Nat.mul_le_mul_left _ ?_
      have h7 : ∑ i ∈ (Icc 1 m).erase 1, 2 * i = m * (m + 1) - 2 := by
        have := sum_erase_add _ (fun i ↦ 2 * i) h6
        rw [sum_Icc_two_mul] at this; omega
      rw [← h7]; exact prod_pow_le _ _ _ fun i _ ↦ Nat.sub_le _ _
    have h8 : 3 * 4 ≤ m * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc _ ≤ q.card ^ ((m + 1) * m) * (q.card ^ (m + 1) + 1) *
          ((q.card ^ 2 - 1) * q.card ^ (m * (m + 1) - 2)) := Nat.mul_le_mul_left _ h5
      _ = q.card ^ ((m + 1) * m) * q.card ^ (m * (m + 1) - 2) *
          ((q.card ^ (m + 1) + 1) * (q.card ^ 2 - 1)) := by ring
      _ < q.card ^ ((m + 1) * m) * q.card ^ (m * (m + 1) - 2) * q.card ^ (m + 1 + 2) :=
          Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by
          rw [← pow_add, ← pow_add]; congr 1
          have : (m + 1) * m = m * (m + 1) := mul_comm _ _
          omega
  · refine key n (by omega) rfl ?_
    simp only [inndiagOrder, LieTypeIndex.fieldOrder_D] at hQ ⊢
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2 : q.card ^ (m + 1) - 1 < q.card ^ (m + 1) := Nat.sub_lt (by positivity) one_pos
    calc _ ≤ q.card ^ ((m + 1) * m) * (q.card ^ (m + 1) - 1) * q.card ^ (m * (m + 1)) :=
          Nat.mul_le_mul_left _ (hprod _ _)
      _ = q.card ^ ((m + 1) * m) * q.card ^ (m * (m + 1)) * (q.card ^ (m + 1) - 1) := by ring
      _ < q.card ^ ((m + 1) * m) * q.card ^ (m * (m + 1)) * q.card ^ (m + 1) :=
          Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

end Kourovka.Blueprint
