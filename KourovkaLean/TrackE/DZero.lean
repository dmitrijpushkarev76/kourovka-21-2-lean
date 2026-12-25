import KourovkaLean.TrackE.DOrd
import Mathlib.NumberTheory.Multiplicity

/-!
# TEXT D, section 0: `D_0`, `D_B`
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

namespace TrackE

/-- The multiplicities `(g, m, n)` of the order formula together. -/
theorem InD.form {d : LieTypeIndex} (h : InD d) : ∃ (q : PrimePower) (g M m n : ℕ), q.p ≠ 2 ∧
    d.fieldOrder = q.card ∧ d.characteristic = q.p ∧ d.fieldExponent = q.exponent ∧
    d.InStandardRange ∧ d ≠ .tits ∧ 3 ≤ q.card ∧ q.card % 2 = 1 ∧ topM d = M ∧
    (M = 9 ∧ g = 2 ∧ m = 3 ∧ n = 1 ∧ (d = .C 3 q ∨ d = .B 3 q) ∨
      M = 12 ∧ g = 4 ∧ m = 4 ∧ n = 2 ∧ d = .D 4 q) ∧
    lieOrder d * g = q.card ^ M * ((q.card ^ 2 - 1) ^ m * (q.card ^ 2 + 1) ^ n *
      ((q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1))) := by
  obtain ⟨q, a1, a2, a3, a4, a5, a6, a7, a8, h | h⟩ := InD.data h
  · exact ⟨q, 2, 9, 3, 1, a1, a2, a3, a4, a5, a6, a7, a8, h.1, .inl ⟨rfl, rfl, rfl, rfl, h.2.1⟩, h.2.2⟩
  · exact ⟨q, 4, 12, 4, 2, a1, a2, a3, a4, a5, a6, a7, a8, h.1, .inr ⟨rfl, rfl, rfl, rfl, h.2.1⟩, h.2.2⟩

theorem not_dvd_Q {q : PrimePower} {r : ℕ} (hr : r.Prime) (h : r ≠ q.p) : ¬ r ∣ q.card := by
  rw [q.card_def]
  exact fun h1 ↦ h ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow h1))

/-- A prime of order `≥ 3` mod which `q` lives is not `p` and does not divide `q² - 1`. -/
theorem ord_facts {q : PrimePower} {r j : ℕ} (hr : r.Prime) (hq3 : 3 ≤ q.card)
    (h : orderOf (q.card : ZMod r) = j) (hj : 3 ≤ j) :
    r ≠ q.p ∧ ¬ r ∣ q.card ^ 2 - 1 ∧ r ≠ 2 ∧ r ≠ 3 := by
  haveI := Fact.mk hr
  have h5 := five_le hr (x := (q.card : ZMod r)) (by omega)
  refine ⟨?_, fun h1 ↦ ?_, by omega, by omega⟩
  · rintro rfl
    rw [(ZMod.natCast_eq_zero_iff _ _).2 (p_dvd_card q), orderOf_zero] at h; omega
  · rw [Item4.dvd_pow_sub_one (by omega), h] at h1
    have := Nat.le_of_dvd two_pos h1; omega

/-- The orders `6f`, `3f`, `4f`. -/
theorem exists_v (q : PrimePower) (hq : q.p ≠ 2) {j : ℕ} (hj : 3 ≤ j) : ∃ v : ℕ, v.Prime ∧
    orderOf (q.p : ZMod v) = j * q.exponent ∧ orderOf (q.card : ZMod v) = j := by
  have hf := q.exponent_pos
  have h3 : 3 ≤ j * q.exponent := by nlinarith
  obtain ⟨s, hs, ho⟩ := exists_primitive_prime (a := q.p)
    (by have := q.prime_p.two_le; omega) h3
  refine ⟨s, hs, ho, ?_⟩
  rw [q.card_def, Nat.cast_pow, orderOf_pow' _ hf.ne', ho, Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ hf]

theorem g_not_dvd {g M m n r : ℕ} {P R : Prop} (h : M = 9 ∧ g = 2 ∧ m = 3 ∧ n = 1 ∧ P ∨
    M = 12 ∧ g = 4 ∧ m = 4 ∧ n = 2 ∧ R) (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ g := by
  have h2 : ¬ r ∣ 2 := fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact h2
  · exact fun h ↦ h2 (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h))

/-- The product of `c_s c_t c_w`-parts: a prime dividing `c_s c_t c_w` divides `|S|`. -/
theorem InD.dvd {d : LieTypeIndex} (h : InD d) {r : ℕ} (hr : r.Prime)
    (h1 : r ∣ dS d.fieldOrder ∨ r ∣ dT d.fieldOrder ∨ r ∣ dW d.fieldOrder) : r ∣ lieOrder d := by
  obtain ⟨q, g, M, m, n, hq, a2, -, -, -, -, h3, ho, -, hM, hS⟩ := InD.form h
  rw [a2] at h1
  obtain ⟨-, s2, -, s4⟩ := dS_facts h3 ho
  obtain ⟨-, t2, -, t4⟩ := dT_facts h3 ho
  obtain ⟨-, w2, -, w4⟩ := dW_facts h3 ho
  have hr2 : r ≠ 2 := by
    rintro rfl; rcases h1 with h | h | h
    exacts [s2 h, t2 h, w2 h]
  have h2 : r ∣ lieOrder d * g := by
    rw [hS]
    refine Dvd.dvd.mul_left ?_ _
    rcases h1 with h | h | h
    · exact ((s4 ▸ h.mul_right _ : r ∣ q.card ^ 2 - q.card + 1).mul_right _).mul_left _
    · exact ((t4 ▸ h.mul_right _ : r ∣ q.card ^ 2 + q.card + 1).mul_left _).mul_left _
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
      refine (w4 ▸ h.mul_right _ : r ∣ q.card ^ 2 + 1).trans (dvd_pow_self _ ?_)
      rcases hM with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> norm_num
  exact (hr.dvd_mul.1 h2).resolve_right (g_not_dvd hM hr hr2)

theorem ord_seven {r j : ℕ} {Q : ℕ} (hr : r.Prime) (h : orderOf (Q : ZMod r) = j)
    (hj : j = 6 ∨ j = 3) : 7 ≤ r := by
  have h5 := five_le hr (x := (Q : ZMod r)) (by omega)
  have h6 := primitive_prime_dvd hr (by omega : 0 < j) h
  by_contra h7
  have : r = 5 ∨ r = 6 := by omega
  rcases this with rfl | rfl
  · rcases hj with rfl | rfl <;> omega
  · exact absurd hr (by norm_num)

end TrackE

open TrackE

theorem d_0 : D_0 := by
  intro d hd
  obtain ⟨q, a1, a2, a3, a4, hst, ht, h3, ho, hM⟩ := InD.data hd
  obtain ⟨q', g, M, m, n, -, b2, -, -, -, -, -, -, -, hM', hS⟩ := InD.form hd
  obtain rfl : q' = q := pp_eq (b2.symm.trans a2)
  obtain ⟨e6, e4⟩ := fact_six h3
  obtain ⟨s1, s2, s3, s4⟩ := dS_facts h3 ho
  obtain ⟨t1, t2, t3, t4⟩ := dT_facts h3 ho
  obtain ⟨w1, w2, w3, w4⟩ := dW_facts h3 ho
  have cop : ∀ c : ℕ, (∀ r : ℕ, r.Prime → r ∣ c → 3 ≤ orderOf (q'.card : ZMod r)) →
      c.Coprime (q'.p * (q'.card ^ 2 - 1)) := fun c hc ↦ Nat.coprime_of_dvd fun r hr h1 h2 ↦ by
    obtain ⟨k1, k2, -⟩ := ord_facts hr h3 rfl (hc r hr h1)
    rcases hr.dvd_mul.1 h2 with h | h
    · exact k1 ((Nat.prime_dvd_prime_iff_eq hr q'.prime_p).1 h)
    · exact k2 h
  have cop2 : ∀ (c c' j j' : ℕ), j ≠ j' → (∀ r : ℕ, r.Prime → r ∣ c → orderOf (q'.card : ZMod r) = j) →
      (∀ r : ℕ, r.Prime → r ∣ c' → orderOf (q'.card : ZMod r) = j') → c.Coprime c' :=
    fun c c' j j' hj h1 h2 ↦ Nat.coprime_of_dvd fun r hr h4 h5 ↦ hj ((h1 r hr h4).symm.trans (h2 r hr h5))
  have iS := fun (r : ℕ) (hr : r.Prime) ↦ dS_iff h3 ho hr
  have iT := fun (r : ℕ) (hr : r.Prime) ↦ dT_iff h3 ho hr
  have iW := fun (r : ℕ) (hr : r.Prime) ↦ dW_iff h3 ho hr
  rw [a2, a3, a4]
  refine ⟨fun q₁ h ↦ ?_, fun q₁ h ↦ ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ⟨iS r hr, iT r hr, iW r hr, ?_⟩, ?_⟩
  · obtain rfl : q₁ = q' := pp_eq (by rw [← a2]; rcases h with rfl | rfl <;> rfl)
    rcases hM with ⟨h1, -, h2⟩ | ⟨-, h1, -⟩
    · exact ⟨h1, by rw [h2, e6, e4]; ring⟩
    · rw [h1] at h; simp at h
  · obtain rfl : q₁ = q' := pp_eq (by rw [← a2, h]; rfl)
    rcases hM with ⟨-, h1, -⟩ | ⟨h1, -, h2⟩
    · rw [h] at h1; simp at h1
    · exact ⟨h1, by rw [h2, e6, e4]; ring⟩
  · intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by omega, by rw [Nat.odd_iff]; omega, s3, cop _ fun r hr h ↦ by rw [(iS r hr).1 h]; norm_num⟩
    · exact ⟨by omega, by rw [Nat.odd_iff]; omega, t3, cop _ fun r hr h ↦ by rw [(iT r hr).1 h]⟩
    · exact ⟨by omega, by rw [Nat.odd_iff]; omega, w3, cop _ fun r hr h ↦ by rw [(iW r hr).1 h]; norm_num⟩
  · exact cop2 _ _ 6 3 (by norm_num) (fun r hr ↦ (iS r hr).1) fun r hr ↦ (iT r hr).1
  · exact cop2 _ _ 6 4 (by norm_num) (fun r hr ↦ (iS r hr).1) fun r hr ↦ (iW r hr).1
  · exact cop2 _ _ 3 4 (by norm_num) (fun r hr ↦ (iT r hr).1) fun r hr ↦ (iW r hr).1
  · -- the `r`-parts
    have key : ∀ j, orderOf (q'.card : ZMod r) = j → 3 ≤ j → r ≠ 2 ∧
        rPart r (lieOrder d) = rPart r (q'.card ^ 2 + 1) ^ n *
          (rPart r (q'.card ^ 2 - q'.card + 1) * rPart r (q'.card ^ 2 + q'.card + 1)) ∧
        (r ∣ dW q'.card ∧ rPart r (q'.card ^ 2 + 1) = rPart r (dW q'.card) ∧
            rPart r (q'.card ^ 2 - q'.card + 1) = 1 ∧ rPart r (q'.card ^ 2 + q'.card + 1) = 1 ∨
          r ∣ dS q'.card ∧ rPart r (q'.card ^ 2 + 1) = 1 ∧
            rPart r (q'.card ^ 2 - q'.card + 1) = rPart r (dS q'.card) ∧
            rPart r (q'.card ^ 2 + q'.card + 1) = 1 ∨
          r ∣ dT q'.card ∧ rPart r (q'.card ^ 2 + 1) = 1 ∧ rPart r (q'.card ^ 2 - q'.card + 1) = 1 ∧
            rPart r (q'.card ^ 2 + q'.card + 1) = rPart r (dT q'.card) ∨
          ¬ r ∣ dW q'.card * dS q'.card * dT q'.card ∧ rPart r (q'.card ^ 2 + 1) = 1 ∧
            rPart r (q'.card ^ 2 - q'.card + 1) = 1 ∧ rPart r (q'.card ^ 2 + q'.card + 1) = 1) := by
      intro j hj h3j
      obtain ⟨k1, k2, k3, -⟩ := ord_facts hr h3 hj h3j
      have hQ := not_dvd_Q hr k1
      obtain ⟨v1, v2⟩ := val_three h3 ho hr k3 k2 hQ
      exact ⟨k3, by rw [val_prod h3 ho hr k3 (g_not_dvd hM' hr k3) hQ hS, v1, one_pow, one_mul], v2⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hj := (iS r hr).1 h
      refine ⟨ord_seven hr hj (.inl rfl), ?_⟩
      obtain ⟨-, k1, k2⟩ := key 6 hj (by norm_num)
      rw [k1]
      rcases k2 with ⟨k, -⟩ | ⟨-, k3, k4, k5⟩ | ⟨k, -⟩ | ⟨k, -⟩
      · have := (iW r hr).1 k; omega
      · rw [k3, k4, k5, one_pow, one_mul, mul_one]
      · have := (iT r hr).1 k; omega
      · exact absurd ((h.mul_left _).mul_right _) k
    · have hj := (iT r hr).1 h
      refine ⟨ord_seven hr hj (.inr rfl), ?_⟩
      obtain ⟨-, k1, k2⟩ := key 3 hj le_rfl
      rw [k1]
      rcases k2 with ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, k3, k4, k5⟩ | ⟨k, -⟩
      · have := (iW r hr).1 k; omega
      · have := (iS r hr).1 k; omega
      · rw [k3, k4, k5, one_pow, one_mul, one_mul]
      · exact absurd (h.mul_left _) k
    · have hj := (iW r hr).1 h
      obtain ⟨-, k1, k2⟩ := key 4 hj (by norm_num)
      rw [k1]
      have hn : n = if topM d = 9 then 1 else 2 := by
        rcases hM' with ⟨-, -, -, rfl, h1⟩ | ⟨-, -, -, rfl, h1⟩
        · rw [if_pos (by rcases h1 with rfl | rfl <;> rfl)]
        · rw [if_neg (by rw [h1]; change ¬ 4 * (4 - 1) = 9; norm_num)]
      rcases k2 with ⟨-, k3, k4, k5⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
      · rw [k3, k4, k5, one_mul, mul_one, hn]
      · have := (iS r hr).1 k; omega
      · have := (iT r hr).1 k; omega
      · exact absurd ((h.mul_right _).mul_right _) k
    · by_cases h2 : r = 2
      · subst h2
        have := sq_mod_four ho
        exact .inr (.inl (by omega))
      by_cases hp : r = q'.p
      · exact .inl hp
      by_cases ha : r ∣ q'.card ^ 2 - 1
      · exact .inr (.inl ha)
      have hQ := not_dvd_Q hr hp
      obtain ⟨n1, n2, n3⟩ := val_na h3 ho hr h2 ha hQ
      refine .inr (.inr ?_)
      have h1 := h.mul_right g
      rw [hS] at h1
      rcases hr.dvd_mul.1 h1 with h1 | h1
      · exact absurd (hr.dvd_of_dvd_pow h1) hQ
      rcases hr.dvd_mul.1 h1 with h1 | h1
      · rcases hr.dvd_mul.1 h1 with h1 | h1
        · exact absurd (hr.dvd_of_dvd_pow h1) ha
        · exact (n1 (hr.dvd_of_dvd_pow h1)).mul_left _
      · rcases hr.dvd_mul.1 h1 with h1 | h1
        · exact ((n2 h1).mul_right _).mul_right _
        · exact ((n3 h1).mul_left _).mul_right _
  · intro j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    obtain ⟨v, hv, h1, h2⟩ := exists_v q' a1 (j := j) (by omega)
    refine ⟨v, hv, h1, h2, InD.dvd hd hv ?_⟩
    rw [a2]
    rcases hj with rfl | rfl | rfl
    · exact .inl ((iS v hv).2 h2)
    · exact .inr (.inl ((iT v hv).2 h2))
    · exact .inr (.inr ((iW v hv).2 h2))

namespace TrackE

theorem y_le {Q : ℕ} (h3 : 3 ≤ Q) (ho : Q % 2 = 1) : rPart 2 (Q ^ 2 - 1) ≤ 2 * (Q + 1) := by
  have e : Q ^ 2 - 1 = (Q + 1) * (Q - 1) := by simpa using Nat.sq_sub_sq Q 1
  rw [e, TD.rPart_mul (by omega) (by omega)]
  have h1 := rPart_le (r := 2) (show Q + 1 ≠ 0 by omega)
  have h2 := rPart_le (r := 2) (show Q - 1 ≠ 0 by omega)
  have : Q % 4 = 1 ∨ Q % 4 = 3 := by omega
  rcases this with h | h
  · rw [rPart_two_mod (show (Q + 1) % 4 = 2 by omega)]; omega
  · rw [rPart_two_mod (show (Q - 1) % 4 = 2 by omega)]; omega

theorem y_field {p f : ℕ} (h3 : 3 ≤ p) (ho : p % 2 = 1) (hf : f ≠ 0) :
    rPart 2 ((p ^ f) ^ 2 - 1) = rPart 2 (p ^ 2 - 1) * rPart 2 f := by
  have h8 := sq_mod_four ho
  have h9 : 9 ≤ p ^ 2 := by nlinarith
  have hb : 1 < (p ^ 2) ^ f := Nat.one_lt_pow hf (by omega)
  have h1 := Int.two_pow_sub_pow' (x := ((p ^ 2 : ℕ) : ℤ)) (y := 1) f (by omega) (by omega)
  have h2 : ((p ^ 2 : ℕ) : ℤ) ^ f - 1 ^ f = (((p ^ 2) ^ f - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hb.le]; push_cast; ring
  have h4 : ((p ^ 2 : ℕ) : ℤ) - 1 = ((p ^ 2 - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2, h4, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.natCast_emultiplicity, Int.natCast_emultiplicity,
    Int.natCast_emultiplicity, emult_eq Nat.prime_two (by omega), emult_eq Nat.prime_two (by omega),
    emult_eq Nat.prime_two hf] at h1
  have h5 : ((p ^ 2) ^ f - 1).factorization 2 = (p ^ 2 - 1).factorization 2 + f.factorization 2 := by
    exact_mod_cast h1
  rw [← pow_mul, mul_comm f 2, pow_mul, rPart, h5, pow_add]; rfl

/-- (B2): `|S|_2 = y^m`. -/
theorem two_S {Q N g M m n : ℕ} (h3 : 3 ≤ Q) (ho : Q % 2 = 1) (hg : rPart 2 g = 2 ^ n) (hg0 : g ≠ 0)
    (h : N * g = Q ^ M * ((Q ^ 2 - 1) ^ m * (Q ^ 2 + 1) ^ n * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)))) :
    rPart 2 N = rPart 2 (Q ^ 2 - 1) ^ m := by
  have h9 : 9 ≤ Q ^ 2 := by nlinarith
  have h4 := sq_mod_four ho
  have a0 : (Q ^ 2 - 1) ^ m ≠ 0 := pow_ne_zero _ (by omega)
  have b0 : (Q ^ 2 + 1) ^ n ≠ 0 := pow_ne_zero _ (Nat.succ_ne_zero _)
  have hst : (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
  have hR := mul_ne_zero (mul_ne_zero a0 b0) hst
  have hN : N ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ (by omega)) hR h.symm
  have hQ : ¬ 2 ∣ Q ^ M := fun h ↦ by have := Nat.prime_two.dvd_of_dvd_pow h; omega
  have s0 : ¬ 2 ∣ (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
    refine ndm Nat.prime_two ?_ (by omega)
    have : Q ≤ Q ^ 2 := by nlinarith
    omega
  have h1 := congrArg (rPart 2) h
  rw [TD.rPart_mul hN hg0, rPart_mul_left hQ hR, TD.rPart_mul (mul_ne_zero a0 b0) hst, rPart_one_of s0,
    mul_one, TD.rPart_mul a0 b0, rPart_pow, rPart_pow, rPart_two_mod (show (Q ^ 2 + 1) % 4 = 2 by omega),
    hg] at h1
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h1

/-- (B3), for the numbers. -/
theorem odd_S {Q N g M m n r : ℕ} (h3 : 3 ≤ Q) (ho : Q % 2 = 1) (hr : r.Prime) (hr2 : r ≠ 2)
    (hQ : ¬ r ∣ Q) (hg : ¬ r ∣ g)
    (h : N * g = Q ^ M * ((Q ^ 2 - 1) ^ m * (Q ^ 2 + 1) ^ n * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)))) :
    (m = 3 → n = 1 → 1000 * rPart r N < 889 * Q ^ 3) ∧
      (m = 4 → n = 2 → 1000 * rPart r N < 593 * Q ^ 4) := by
  have h9 : 9 ≤ Q ^ 2 := by nlinarith
  have hQ3 : Q ^ 3 = Q ^ 2 * Q := by ring
  have hQ4 : Q ^ 4 = Q ^ 2 * Q ^ 2 := by ring
  have l3 : 3 * Q ^ 2 ≤ Q ^ 3 := by rw [hQ3, mul_comm]; exact Nat.mul_le_mul_left _ h3
  have l4 : 9 * Q ^ 2 ≤ Q ^ 4 := by rw [hQ4]; exact Nat.mul_le_mul_right _ h9
  have l1 : 3 * Q ≤ Q ^ 2 := by nlinarith
  have h1 := val_prod h3 ho hr hr2 hg hQ h
  by_cases ha : r ∣ Q ^ 2 - 1
  · obtain ⟨v1, v2, v3⟩ := val_a h3 ho hr hr2 ha
    rw [rPart_one_of v1, one_pow, mul_one] at h1
    set A := rPart r (Q ^ 2 - 1)
    have h4 : 6 * A ≤ 4 * Q := by omega
    constructor
    · rintro rfl -
      have h5 := Nat.pow_le_pow_left h4 3
      have h6 : rPart r N ≤ A ^ 3 * 3 := h1 ▸ Nat.mul_le_mul_left _ v2
      rw [mul_pow, mul_pow] at h5
      have : 0 < Q ^ 3 := by positivity
      omega
    · rintro rfl -
      have h5 := Nat.pow_le_pow_left h4 4
      have h6 : rPart r N ≤ A ^ 4 * 3 := h1 ▸ Nat.mul_le_mul_left _ v2
      rw [mul_pow, mul_pow] at h5
      have : 0 < Q ^ 4 := by positivity
      omega
  · obtain ⟨v1, v2⟩ := val_three h3 ho hr hr2 ha hQ
    obtain ⟨s1, -, -, s4⟩ := dS_facts h3 ho
    obtain ⟨t1, -, -, t4⟩ := dT_facts h3 ho
    obtain ⟨w1, -, -, w4⟩ := dW_facts h3 ho
    have gs : 1 ≤ Nat.gcd 3 (Q + 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
    have gt : 1 ≤ Nat.gcd 3 (Q - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
    have ls : rPart r (dS Q) ≤ Q ^ 2 - Q + 1 :=
      (rPart_le (by omega)).trans (s4 ▸ Nat.le_mul_of_pos_right _ gs)
    have lt : rPart r (dT Q) ≤ Q ^ 2 + Q + 1 :=
      (rPart_le (by omega)).trans (t4 ▸ Nat.le_mul_of_pos_right _ gt)
    have lw : rPart r (dW Q) * 2 ≤ Q ^ 2 + 1 := w4 ▸ Nat.mul_le_mul_right 2 (rPart_le (by omega))
    rw [v1, one_pow, one_mul] at h1
    rcases v2 with ⟨-, k3, k4, k5⟩ | ⟨-, k3, k4, k5⟩ | ⟨-, k3, k4, k5⟩ | ⟨-, k3, k4, k5⟩ <;>
      rw [k3, k4, k5] at h1
    · rw [mul_one, mul_one] at h1
      constructor
      · rintro - rfl; rw [pow_one] at h1; omega
      · rintro - rfl
        have h5 : (9 * (rPart r (dW Q) * 2)) ^ 2 ≤ (10 * Q ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h6 : (9 * (rPart r (dW Q) * 2)) ^ 2 = 324 * rPart r (dW Q) ^ 2 := by ring
        have h7 : (10 * Q ^ 2) ^ 2 = 100 * Q ^ 4 := by ring
        have : 0 < Q ^ 4 := by positivity
        omega
    all_goals
      rw [one_pow, one_mul] at h1
      have h1 := h1
      try rw [mul_one] at h1
      try rw [one_mul] at h1
      constructor
      · intro _ _; omega
      · intro _ _; omega

end TrackE

theorem d_B : D_B := by
  intro d hd
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, ht, h3, ho, hM, hM', hS⟩ := InD.form hd
  obtain ⟨e6, e4⟩ := fact_six h3
  rw [a2, a3, a4]
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  have hpo : q.p % 2 = 1 := Nat.odd_iff.1 (q.prime_p.odd_of_ne_two hq)
  have hy := y_le h3 ho
  have h9 : 9 ≤ q.card ^ 2 := by nlinarith
  have u4 : q.card ^ 4 = q.card ^ 2 * q.card ^ 2 := by ring
  have u6 : q.card ^ 6 = q.card ^ 4 * q.card ^ 2 := by ring
  have g4 : 81 ≤ q.card ^ 4 := by rw [u4]; exact Nat.mul_le_mul h9 h9
  have g6 : 729 ≤ q.card ^ 6 := by rw [u6]; exact Nat.mul_le_mul g4 h9
  have k2 : 8 * q.card ^ 2 ≤ 9 * (q.card ^ 2 - 1) := by omega
  have k4 : 80 * q.card ^ 4 ≤ 81 * (q.card ^ 4 - 1) := by omega
  have k6 : 728 * q.card ^ 6 ≤ 729 * (q.card ^ 6 - 1) := by omega
  have h34 : 3 * (q.card + 1) ≤ 4 * q.card := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, -⟩ : M = 9 ∧ g = 2 ∧ m = 3 ∧ n = 1 ∧ (d = .C 3 q ∨ d = .B 3 q) :=
      hM'.resolve_right fun h1 ↦ by omega
    have h2 := two_S h3 ho (rPart_two_mod (by norm_num)) (by norm_num) hS
    refine ⟨?_, h2, ?_, fun r hr hr2 hrp ↦ ?_⟩
    · have h5 : lieOrder d * 2 = q.card ^ 9 * ((q.card ^ 2 - 1) * ((q.card ^ 4 - 1) *
          (q.card ^ 6 - 1))) := by rw [hS, e6, e4]; ring
      have h6 := Nat.mul_le_mul_left (q.card ^ 9) (Nat.mul_le_mul k2 (Nat.mul_le_mul k4 k6))
      have h7 : 438 * q.card ^ 21 ≤ 1000 * lieOrder d := by
        have e1 : q.card ^ 9 * (8 * q.card ^ 2 * (80 * q.card ^ 4 * (728 * q.card ^ 6))) =
          465920 * q.card ^ 21 := by ring
        have e2 : q.card ^ 9 * (9 * (q.card ^ 2 - 1) * (81 * (q.card ^ 4 - 1) * (729 * (q.card ^ 6 - 1))))
          = 531441 * (lieOrder d * 2) := by rw [h5]; ring
        rw [e1, e2] at h6; omega
      have h8 : (438 : ℝ) * (q.card : ℝ) ^ 21 ≤ 1000 * lieOrder d := by exact_mod_cast h7
      linarith
    · rw [h2]
      have h5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hy) 3
      have h6 := Nat.pow_le_pow_left (show 3 * (2 * (q.card + 1)) ≤ 8 * q.card by omega) 3
      have h7 : 27 * rPart 2 (q.card ^ 2 - 1) ^ 3 ≤ 512 * q.card ^ 3 := by
        have := h5.trans h6; rw [mul_pow, mul_pow] at this; exact this
      have h8 : (27 : ℝ) * ((rPart 2 (q.card ^ 2 - 1) ^ 3 : ℕ) : ℝ) ≤ 512 * (q.card : ℝ) ^ 3 := by
        exact_mod_cast h7
      have h10 : (0 : ℝ) ≤ (q.card : ℝ) ^ 3 := by positivity
      linarith
    · have h5 := (odd_S h3 ho hr hr2 (not_dvd_Q hr hrp) (g_not_dvd hM' hr hr2) hS).1 rfl rfl
      have h8 : (1000 : ℝ) * (rPart r (lieOrder d) : ℝ) < 889 * (q.card : ℝ) ^ 3 := by exact_mod_cast h5
      linarith
  · obtain ⟨rfl, rfl, rfl, rfl, -⟩ : M = 12 ∧ g = 4 ∧ m = 4 ∧ n = 2 ∧ d = .D 4 q :=
      hM'.resolve_left fun h1 ↦ by omega
    have hg4 : rPart 2 4 = 2 ^ 2 := rPart_of_form Nat.prime_two (m := 1) (by norm_num) (by norm_num)
    have h2 := two_S h3 ho hg4 (by norm_num) hS
    refine ⟨?_, h2, ?_, fun r hr hr2 hrp ↦ ?_⟩
    · have h5 : lieOrder d * 4 = q.card ^ 12 * ((q.card ^ 2 - 1) * ((q.card ^ 4 - 1) * (q.card ^ 4 - 1) *
          (q.card ^ 6 - 1))) := by rw [hS, e6, e4]; ring
      have h6 := Nat.mul_le_mul_left (q.card ^ 12) (Nat.mul_le_mul k2
        (Nat.mul_le_mul (Nat.mul_le_mul k4 k4) k6))
      have h7 : 2164 * q.card ^ 28 ≤ 10000 * lieOrder d := by
        have e1 : q.card ^ 12 * (8 * q.card ^ 2 * (80 * q.card ^ 4 * (80 * q.card ^ 4) *
          (728 * q.card ^ 6))) = 37273600 * q.card ^ 28 := by ring
        have e2 : q.card ^ 12 * (9 * (q.card ^ 2 - 1) * (81 * (q.card ^ 4 - 1) * (81 * (q.card ^ 4 - 1)) *
          (729 * (q.card ^ 6 - 1)))) = 43046721 * (lieOrder d * 4) := by rw [h5]; ring
        rw [e1, e2] at h6; omega
      have h8 : (2164 : ℝ) * (q.card : ℝ) ^ 28 ≤ 10000 * lieOrder d := by exact_mod_cast h7
      linarith
    · rw [h2]
      have h5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hy) 4
      have h6 := Nat.pow_le_pow_left (show 3 * (2 * (q.card + 1)) ≤ 8 * q.card by omega) 4
      have h7 : 81 * rPart 2 (q.card ^ 2 - 1) ^ 4 ≤ 4096 * q.card ^ 4 := by
        have := h5.trans h6; rw [mul_pow, mul_pow] at this; exact this
      have h8 : (81 : ℝ) * ((rPart 2 (q.card ^ 2 - 1) ^ 4 : ℕ) : ℝ) ≤ 4096 * (q.card : ℝ) ^ 4 := by
        exact_mod_cast h7
      have h10 : (0 : ℝ) ≤ (q.card : ℝ) ^ 4 := by positivity
      linarith
    · have h5 := (odd_S h3 ho hr hr2 (not_dvd_Q hr hrp) (g_not_dvd hM' hr hr2) hS).2 rfl rfl
      have h8 : (1000 : ℝ) * (rPart r (lieOrder d) : ℝ) < 593 * (q.card : ℝ) ^ 4 := by exact_mod_cast h5
      linarith
  · rw [q.card_def]; exact y_field hp3 hpo q.exponent_pos.ne'
  · have h5 := y_field hp3 hpo q.exponent_pos.ne'
    rw [← q.card_def] at h5
    rw [h5]
    exact Nat.mul_le_mul (y_le hp3 hpo) (rPart_le q.exponent_pos.ne')

end Kourovka.Blueprint
