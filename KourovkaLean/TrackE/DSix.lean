import KourovkaLean.TrackE.DAlt

/-!
# TEXT D, section 6: `D_6`

The inequalities are those of the source, in `ℕ`; the source's 6.2 uses `4 ∣ |T|`, which is not needed here.
The cases of 6.4 are one kernel check over the types of characteristic 2 with `|T|_2 ≤ 2^12`.
-/

namespace Kourovka.Blueprint

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

theorem big_a : ∀ L : ℕ, 14 ≤ L → 1897 ^ 5 * L < 438000 * 10 ^ 4 * 4 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ 4 L]; omega

theorem big_b : ∀ L : ℕ, 15 ≤ L → 5058 ^ 11 * L ^ 2 < 100 ^ 5 * 216400 ^ 2 * 32 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    calc 5058 ^ 11 * (L + 1) ^ 2 ≤ 5058 ^ 11 * (2 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (5058 ^ 11 * L ^ 2) := by ring
      _ < 32 * (100 ^ 5 * 216400 ^ 2 * 32 ^ L) := by omega
      _ = _ := by rw [pow_succ 32 L]; ring

theorem big_c : ∀ L : ℕ, 5 ≤ L → 889 ^ 3 * 1897 * L < 438 * 10 ^ 8 * 3 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ 3 L]; omega

theorem big_d : ∀ L : ℕ, 6 ≤ L → 593 ^ 3 * 5058 * L < 2164 * 10 ^ 7 * 3 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ 3 L]; omega

theorem nine_two {Q X L S : ℕ} (hQ : 0 < Q) (h1 : 438 * Q ^ 21 ≤ 1000 * S) (h2 : 100 * X ≤ 1897 * Q ^ 3)
    (h3 : 2 ^ L ≤ X) (h4 : S ≤ X ^ 3 * L * Q ^ 6) : Q ≤ 7 := by
  have k1 : 438000 * Q ^ 6 ≤ 1897 ^ 3 * L := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 1000 * Q ^ 15 by positivity)
    calc 1000 * Q ^ 15 * (438000 * Q ^ 6) = 10 ^ 6 * (438 * Q ^ 21) := by ring
      _ ≤ 10 ^ 6 * (1000 * S) := Nat.mul_le_mul_left _ h1
      _ ≤ 10 ^ 6 * (1000 * (X ^ 3 * L * Q ^ 6)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = 1000 * ((100 * X) ^ 3 * (L * Q ^ 6)) := by ring
      _ ≤ 1000 * ((1897 * Q ^ 3) ^ 3 * (L * Q ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 3))
      _ = _ := by ring
  have k2 : 10 ^ 4 * 4 ^ L ≤ 1897 ^ 2 * Q ^ 6 := by
    calc 10 ^ 4 * 4 ^ L = (100 * 2 ^ L) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num
      _ ≤ (1897 * Q ^ 3) ^ 2 := Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ h3).trans h2) 2
      _ = _ := by ring
  have hL : L ≤ 13 := by
    by_contra h
    have h5 := big_a L (by omega)
    have h6 : 438000 * 10 ^ 4 * 4 ^ L ≤ 1897 ^ 5 * L := by
      calc 438000 * 10 ^ 4 * 4 ^ L = 438000 * (10 ^ 4 * 4 ^ L) := by ring
        _ ≤ 438000 * (1897 ^ 2 * Q ^ 6) := Nat.mul_le_mul_left _ k2
        _ = 1897 ^ 2 * (438000 * Q ^ 6) := by ring
        _ ≤ 1897 ^ 2 * (1897 ^ 3 * L) := Nat.mul_le_mul_left _ k1
        _ = _ := by ring
    omega
  by_contra h
  have h5 : 8 ^ 6 ≤ Q ^ 6 := Nat.pow_le_pow_left (by omega) 6
  omega

theorem twelve_two {Q X L S : ℕ} (hQ : 0 < Q) (h1 : 2164 * Q ^ 28 ≤ 10000 * S)
    (h2 : 100 * X ≤ 5058 * Q ^ 4) (h3 : 2 ^ L ≤ X) (h4 : S ≤ X ^ 3 * L * Q ^ 6) : Q ≤ 4 := by
  have k1 : 216400 * Q ^ 10 ≤ 5058 ^ 3 * L := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 10 ^ 4 * Q ^ 18 by positivity)
    calc 10 ^ 4 * Q ^ 18 * (216400 * Q ^ 10) = 10 ^ 6 * (2164 * Q ^ 28) := by ring
      _ ≤ 10 ^ 6 * (10000 * S) := Nat.mul_le_mul_left _ h1
      _ ≤ 10 ^ 6 * (10000 * (X ^ 3 * L * Q ^ 6)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = 10 ^ 4 * ((100 * X) ^ 3 * (L * Q ^ 6)) := by ring
      _ ≤ 10 ^ 4 * ((5058 * Q ^ 4) ^ 3 * (L * Q ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 3))
      _ = _ := by ring
  have k2 : 100 ^ 5 * 32 ^ L ≤ 5058 ^ 5 * Q ^ 20 := by
    calc 100 ^ 5 * 32 ^ L = (100 * 2 ^ L) ^ 5 := by
          rw [mul_pow, ← pow_mul, mul_comm L 5, pow_mul]; norm_num
      _ ≤ (5058 * Q ^ 4) ^ 5 := Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ h3).trans h2) 5
      _ = _ := by ring
  have hL : L ≤ 14 := by
    by_contra h
    have h5 := big_b L (by omega)
    have h6 : 100 ^ 5 * 216400 ^ 2 * 32 ^ L ≤ 5058 ^ 11 * L ^ 2 := by
      calc 100 ^ 5 * 216400 ^ 2 * 32 ^ L = 216400 ^ 2 * (100 ^ 5 * 32 ^ L) := by ring
        _ ≤ 216400 ^ 2 * (5058 ^ 5 * Q ^ 20) := Nat.mul_le_mul_left _ k2
        _ = 5058 ^ 5 * (216400 * Q ^ 10) ^ 2 := by ring
        _ ≤ 5058 ^ 5 * (5058 ^ 3 * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k1 2)
        _ = _ := by ring
    omega
  by_contra h
  have h5 : 5 ^ 10 ≤ Q ^ 10 := Nat.pow_le_pow_left (by omega) 10
  omega

theorem nine_odd {Q X Y L S : ℕ} (hQ : 0 < Q) (h1 : 438 * Q ^ 21 ≤ 1000 * S)
    (h2 : 100 * X ≤ 1897 * Q ^ 3) (h5 : 1000 * Y < 889 * Q ^ 3) (h3 : 3 ^ L ≤ Y)
    (h4 : S ≤ Y ^ 3 * L * (Q ^ 6 * X)) : Q ≤ 4 := by
  have k1 : 438 * 10 ^ 8 * Q ^ 3 ≤ 889 ^ 3 * 1897 * L := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 1000 * Q ^ 18 by positivity)
    calc 1000 * Q ^ 18 * (438 * 10 ^ 8 * Q ^ 3) = 10 ^ 11 * (438 * Q ^ 21) := by ring
      _ ≤ 10 ^ 11 * (1000 * S) := Nat.mul_le_mul_left _ h1
      _ ≤ 10 ^ 11 * (1000 * (Y ^ 3 * L * (Q ^ 6 * X))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = 1000 * ((1000 * Y) ^ 3 * (100 * X) * (L * Q ^ 6)) := by ring
      _ ≤ 1000 * ((889 * Q ^ 3) ^ 3 * (1897 * Q ^ 3) * (L * Q ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.pow_le_pow_left h5.le 3) h2))
      _ = _ := by ring
  have hL : L ≤ 4 := by
    by_contra h
    have h6 := big_c L (by omega)
    have h7 : 3 ^ L ≤ Q ^ 3 := by omega
    have h8 := Nat.mul_le_mul_left (438 * 10 ^ 8) h7
    omega
  by_contra h
  have h6 : 5 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

theorem twelve_odd {Q X Y L S : ℕ} (hQ : 3 ≤ Q) (h1 : 2164 * Q ^ 28 ≤ 10000 * S)
    (h2 : 100 * X ≤ 5058 * Q ^ 4) (h5 : 1000 * Y < 593 * Q ^ 4) (h3 : 3 ^ L ≤ Y)
    (h4 : S ≤ Y ^ 3 * L * (Q ^ 6 * X)) : False := by
  have hQ0 : 0 < Q := by omega
  have k1 : 2164 * 10 ^ 7 * Q ^ 6 ≤ 593 ^ 3 * 5058 * L := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 10 ^ 4 * Q ^ 22 by positivity)
    calc 10 ^ 4 * Q ^ 22 * (2164 * 10 ^ 7 * Q ^ 6) = 10 ^ 11 * (2164 * Q ^ 28) := by ring
      _ ≤ 10 ^ 11 * (10000 * S) := Nat.mul_le_mul_left _ h1
      _ ≤ 10 ^ 11 * (10000 * (Y ^ 3 * L * (Q ^ 6 * X))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = 10 ^ 4 * ((1000 * Y) ^ 3 * (100 * X) * (L * Q ^ 6)) := by ring
      _ ≤ 10 ^ 4 * ((593 * Q ^ 4) ^ 3 * (5058 * Q ^ 4) * (L * Q ^ 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.pow_le_pow_left h5.le 3) h2))
      _ = _ := by ring
  have h9 : Q ^ 4 ≤ Q ^ 6 := Nat.pow_le_pow_right hQ0 (by norm_num)
  have hL : L ≤ 5 := by
    by_contra h
    have h6 := big_d L (by omega)
    have h7 : 3 ^ L ≤ Q ^ 6 := by omega
    have h8 := Nat.mul_le_mul_left (2164 * 10 ^ 7) h7
    omega
  have h6 : 3 ^ 6 ≤ Q ^ 6 := Nat.pow_le_pow_left hQ 6
  omega

/-! ### 6.4 -/

set_option maxRecDepth 100000

/-- `|S|/3⁶` for `q = 3`. -/
def list6 : List ℕ := [6289920, 6793113600]

def Bad6 (x : ℕ) (t o : ℕ) : Prop := t ∣ x ∧ x ∣ t * o

instance (x : ℕ) (t o : ℕ) : Decidable (Bad6 x t o) := by unfold Bad6; infer_instance

theorem s6A : ∀ x ∈ list6, ∀ n < 5, ∀ a < 13, 1 ≤ n → 1 ≤ a → a * (n * (n + 1) / 2) ≤ 12 →
    ¬ Bad6 x ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((2 ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (2 ^ a - 1)) (Nat.gcd (n + 1) (2 ^ a - 1) * a * (if n = 1 then 1 else 2)) ∧
    ¬ Bad6 x ((2 ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (2 ^ a) i) /
        Nat.gcd (n + 1) (2 ^ a + 1)) (Nat.gcd (n + 1) (2 ^ a + 1) * (2 * a) * 1) := by
  decide +kernel

theorem s6B : ∀ x ∈ list6, ∀ n < 4, ∀ a < 13, 2 ≤ n → 1 ≤ a → a * n ^ 2 ≤ 12 → ∀ g ∈ [1, 2],
    ¬ Bad6 x ((2 ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((2 ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (2 ^ a - 1)) (Nat.gcd 2 (2 ^ a - 1) * a * g) := by
  decide +kernel

theorem s6D : ∀ x ∈ list6,
    ¬ Bad6 x ((2 ^ 1) ^ (4 * (4 - 1)) * ((2 ^ 1) ^ 4 - 1) * (∏ i ∈ Icc 1 (4 - 1), ((2 ^ 1) ^ (2 * i) - 1)) /
        Nat.gcd 4 ((2 ^ 1) ^ 4 - 1)) (Nat.gcd 4 ((2 ^ 1) ^ 4 - 1) * 1 * 6) ∧
    ¬ Bad6 x ((2 ^ 1) ^ (4 * (4 - 1)) * ((2 ^ 1) ^ 4 + 1) * (∏ i ∈ Icc 1 (4 - 1), ((2 ^ 1) ^ (2 * i) - 1)) /
        Nat.gcd 4 ((2 ^ 1) ^ 4 + 1)) (Nat.gcd 4 ((2 ^ 1) ^ 4 + 1) * (2 * 1) * 1) := by
  decide +kernel

theorem s6G : ∀ x ∈ list6, (∀ a < 3, 1 ≤ a → ¬ Bad6 x ((2 ^ a) ^ 6 * (((2 ^ a) ^ 2 - 1) *
      ((2 ^ a) ^ 6 - 1)) / 1) (1 * a * 1)) ∧
    ¬ Bad6 x ((2 ^ 1) ^ 12 * (((2 ^ 1) ^ 8 + (2 ^ 1) ^ 4 + 1) * ((2 ^ 1) ^ 6 - 1) *
      ((2 ^ 1) ^ 2 - 1)) / 1) (1 * (3 * 1) * 1) ∧
    ¬ Bad6 x (17971200 / 1) (1 * 1 * 2) ∧
    ∀ m < 3, 1 ≤ m → ¬ Bad6 x ((2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) *
      (2 ^ (2 * m + 1) - 1)) / 1) (1 * (2 * m + 1) * 1) := by
  decide +kernel

theorem small6 {d : LieTypeIndex} (hd : d.InStandardRange) (hc : d.characteristic = 2)
    (hL : d.fieldExponent * lieN d ≤ 12) {x : ℕ} (hx : x ∈ list6) :
    ¬ Bad6 x (lieOrder d) (lieOut d) := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  have hcard : ∀ q : PrimePower, q.p = 2 → q.card = 2 ^ q.exponent := fun q h ↦ by rw [q.card_def, h]
  cases d with
  | A n q | twistedA n q =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.characteristic_twistedA] at hc
    simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA, lieN] at hL
    have h0 := q.exponent_pos
    have hn1 : 1 ≤ n := by omega
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    have h7 : q.exponent < 13 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    have h8 : n < 5 := by
      by_contra hn
      have := Nat.mul_le_mul (show 5 ≤ n by omega) (show 6 ≤ n + 1 by omega)
      nlinarith [show 15 ≤ n * (n + 1) / 2 by omega]
    have h := s6A x hx n h8 q.exponent h7 hn1 h0 hL
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc]
    first | exact h.1 | exact h.2
  | B n q | C n q =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.characteristic_C] at hc
    simp only [LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, lieN] at hL
    have h0 := q.exponent_pos
    have hn2 : 2 ≤ n := by omega
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have h7 : q.exponent < 13 := by nlinarith
    have h8 : n < 4 := by
      by_contra hn
      have := Nat.pow_le_pow_left (show 4 ≤ n by omega) 2
      nlinarith
    have h := s6B x hx n h8 q.exponent h7 hn2 h0 hL
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc]
    refine h _ ?_
    (try split_ifs) <;> simp
  | D n q | twistedD n q =>
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.characteristic_twistedD] at hc
    simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedD, lieN] at hL
    have hn : 4 ≤ n := hd
    have h0 := q.exponent_pos
    have hn4 : n = 4 := by
      by_contra h
      have h2 : 5 * 4 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : 1 * 20 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul h0 h2
      omega
    subst hn4
    have h6 : q.exponent = 1 := by omega
    have h := s6D x hx
    simp only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc, h6,
      if_true]
    first | exact h.1 | exact h.2
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q =>
    exfalso
    have h0 := q.exponent_pos
    simp only [LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      lieN] at hL
    omega
  | trialityD4 q =>
    simp only [LieTypeIndex.characteristic_trialityD4] at hc
    simp only [LieTypeIndex.fieldExponent_trialityD4, lieN] at hL
    have h0 := q.exponent_pos
    have h6 : q.exponent = 1 := by omega
    have h := (s6G x hx).2.1
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc, h6]
      using h
  | G2 q =>
    simp only [LieTypeIndex.characteristic_G2] at hc
    simp only [LieTypeIndex.fieldExponent_G2, lieN] at hL
    have h := (s6G x hx).1 q.exponent (by omega) q.exponent_pos
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber, hcard q hc,
      hc, show ¬ (2 = 3) by norm_num, if_false] using h
  | suzuki m =>
    simp only [LieTypeIndex.fieldExponent_suzuki, lieN] at hL
    have h := (s6G x hx).2.2.2 m (by omega) hd
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber] using h
  | reeG2 m => simp at hc
  | reeF4 m =>
    exfalso
    simp only [LieTypeIndex.fieldExponent_reeF4, lieN] at hL
    have h1 : 1 ≤ m := hd
    omega
  | tits =>
    have h := (s6G x hx).2.2.1
    simpa only [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber] using h

theorem ord13' : orderOf (2 : ZMod 13) = 12 := by
  have h1 : orderOf (2 : ZMod 13) ∣ 12 := orderOf_dvd_of_pow_eq_one (by decide)
  have h4 : ¬ orderOf (2 : ZMod 13) ∣ 4 := fun h ↦ by
    rw [orderOf_dvd_iff_pow_eq_one] at h; exact absurd h (by decide)
  have h6 : ¬ orderOf (2 : ZMod 13) ∣ 6 := fun h ↦ by
    rw [orderOf_dvd_iff_pow_eq_one] at h; exact absurd h (by decide)
  have h2 := Nat.le_of_dvd (by norm_num) h1
  interval_cases orderOf (2 : ZMod 13) <;> omega

end TrackE

open TrackE

theorem d_6 : D_6 := by
  intro d d' k e i ⟨hd, hd', hk, hei, h⟩ hch hcon
  obtain ⟨b9, b12, -⟩ := d_B d hd
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, htt, h3, ho, hM, hM', hSS⟩ := InD.form hd
  have h61 := d_61 d' hd'
  have hr := d'.characteristic_prime
  have hfac : (lieOrder d').factorization d'.characteristic = d'.fieldExponent * lieN d' :=
    Nat.pow_right_injective hr.two_le (TD.rPart_char d' hd')
  rw [hfac, TD.rPart_char d' hd'] at h61
  have hrT : d'.characteristic ^ (d'.fieldExponent * lieN d') ∣ lieOrder d' := by
    rw [← TD.rPart_char d' hd']; exact rPart_dvd _ _
  set r := d'.characteristic with hrd
  set L := d'.fieldExponent * lieN d' with hLd
  have hS0 := (order_pos d hst).ne'
  have hTS : lieOrder d' ∣ lieOrder d := h ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hT0 := order_pos d' hd'
  have hO0 := lieOut_pos d'
  have hL1 : 1 ≤ L := by
    by_contra h1
    have h2 : L = 0 := by omega
    rw [h2, mul_zero] at h61
    have := Nat.mul_pos hT0 hO0; omega
  rw [a2] at b9 b12 h
  have hQ1 : 1 ≤ q.card := by omega
  have hQe : q.card ^ e ≤ q.card ^ 6 := Nat.pow_le_pow_right hQ1 (by rcases hei with ⟨rfl, -⟩ | rfl <;> norm_num)
  have hSle : lieOrder d ≤ (r ^ L) ^ 3 * L * (q.card ^ e * 2 ^ i) := by
    rw [← h]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hO0 hk)).trans h61)
  have hi2 : 2 ^ i ≤ rPart 2 (lieOrder d) := by
    refine Nat.pow_le_pow_right two_pos ((Nat.prime_two.pow_dvd_iff_le_factorization hS0).1 ?_)
    rw [← h]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  -- the bounds of (B1), (B2), (B3) in `ℕ`
  have B9 : M = 9 → 438 * q.card ^ 21 ≤ 1000 * lieOrder d ∧
      100 * rPart 2 (lieOrder d) ≤ 1897 * q.card ^ 3 := fun h9 ↦ by
    obtain ⟨c1, -, c3, -⟩ := b9 (hM.trans h9)
    constructor
    · have : (438 : ℝ) * (q.card : ℝ) ^ 21 ≤ 1000 * lieOrder d := by linarith
      exact_mod_cast this
    · have : (100 : ℝ) * (rPart 2 (lieOrder d) : ℕ) ≤ 1897 * (q.card : ℝ) ^ 3 := by linarith
      exact_mod_cast this
  have B12 : M = 12 → 2164 * q.card ^ 28 ≤ 10000 * lieOrder d ∧
      100 * rPart 2 (lieOrder d) ≤ 5058 * q.card ^ 4 := fun h9 ↦ by
    obtain ⟨c1, -, c3, -⟩ := b12 (hM.trans h9)
    constructor
    · have : (2164 : ℝ) * (q.card : ℝ) ^ 28 ≤ 10000 * lieOrder d := by linarith
      exact_mod_cast this
    · have : (100 : ℝ) * (rPart 2 (lieOrder d) : ℕ) ≤ 5058 * (q.card : ℝ) ^ 4 := by linarith
      exact_mod_cast this
  have y3 : q.card = 3 → rPart 2 (q.card ^ 2 - 1) = 2 ^ 3 := fun h ↦ by
    rw [h]; exact rPart_of_form Nat.prime_two (m := 1) (by norm_num) (by norm_num)
  by_cases hr2 : r = 2
  · -- 6.3, 6.4
    rw [hr2] at hrT hSle
    set X := rPart 2 (lieOrder d) with hX
    have hLi : 2 ^ L * 2 ^ i ≤ X := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right two_pos ((Nat.prime_two.pow_dvd_iff_le_factorization hS0).1 ?_)
      rw [← h, pow_add]
      exact Nat.mul_dvd_mul (hrT.trans (dvd_mul_right _ _)) (dvd_mul_left _ _)
    have hLX : 2 ^ L ≤ X := (Nat.le_mul_of_pos_right _ (by positivity)).trans hLi
    have hS1 : lieOrder d ≤ X ^ 3 * L * q.card ^ e := by
      refine hSle.trans ?_
      have h1 : (2 ^ L) ^ 3 * 2 ^ i ≤ X ^ 3 := by
        refine le_trans ?_ (Nat.pow_le_pow_left hLi 3)
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
      calc (2 ^ L) ^ 3 * L * (q.card ^ e * 2 ^ i) = (2 ^ L) ^ 3 * 2 ^ i * (L * q.card ^ e) := by ring
        _ ≤ X ^ 3 * (L * q.card ^ e) := Nat.mul_le_mul_right _ h1
        _ = _ := by ring
    have hS2 : lieOrder d ≤ X ^ 3 * L * q.card ^ 6 := hS1.trans (Nat.mul_le_mul_left _ hQe)
    -- `e = 6`, `q = 3`
    have small : q.card = 3 → e = 6 → X ≤ 2 ^ 12 → lieOrder d ∈ [6289920 * 729, 6793113600 * 729] →
        False := by
      intro h3' he hX12 hSl
      have hL12 : L ≤ 12 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hLX.trans hX12)
      have hu : (13 : ℕ) ∣ dU d.fieldOrder := by rw [a2, h3']; decide
      obtain ⟨-, h13⟩ := hcon 13 (by norm_num) hu
      have hi0 : i = 0 := by
        rcases h13 with h0 | h0
        · exact h0
        · exfalso
          have h1 : orderOf ((2 : ℕ) : ZMod 13) = 12 := ord13'
          have h2 : 12 ≤ i := by rw [← h1]; exact h0
          have h4 := (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1
            ((pow_add 2 L i ▸ hLi).trans hX12)
          omega
      rw [h3', he, hi0, pow_zero, mul_one] at h
      have fin : ∀ x ∈ list6, lieOrder d = x * 729 → False := by
        intro x hx hSx
        have h1 : lieOrder d' * k = x := by
          refine Nat.eq_of_mul_eq_mul_right (show 0 < 729 by norm_num) ?_
          rw [← hSx, ← h]; norm_num
        exact small6 hd' (hrd ▸ hr2) hL12 hx ⟨h1 ▸ dvd_mul_right _ _, h1 ▸ Nat.mul_dvd_mul_left _ hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSl
      rcases hSl with hSl | hSl
      · exact fin 6289920 (by simp [list6]) hSl
      · exact fin 6793113600 (by simp [list6]) hSl
    rcases hM' with ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · obtain ⟨c1, c2⟩ := B9 rfl
      have hXy : X = rPart 2 (q.card ^ 2 - 1) ^ 3 := (b9 hM).2.1
      have h7 := nine_two hQ1 c1 c2 hLX hS2
      have h8 : q.card = 3 ∨ q.card = 5 ∨ q.card = 7 := by omega
      rcases h8 with h8 | h8 | h8
      · rw [y3 h8] at hXy
        have hX9 : X = 2 ^ 9 := by rw [hXy]; norm_num
        have hL9 : L ≤ 9 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hX9 ▸ hLX)
        rcases hei with ⟨rfl, -⟩ | he
        · rw [hX9, pow_zero, mul_one] at hS1
          rw [h8] at c1
          norm_num at c1 hS1; omega
        · refine small h8 he (by rw [hX9]; norm_num) ?_
          rw [h8] at hSS; norm_num at hSS
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; omega
      · have hy : rPart 2 (q.card ^ 2 - 1) = 2 ^ 3 := by
          rw [h8]; exact rPart_of_form Nat.prime_two (m := 3) (by norm_num) (by norm_num)
        rw [hy] at hXy
        have hX9 : X = 2 ^ 9 := by rw [hXy]; norm_num
        have hL9 : L ≤ 9 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hX9 ▸ hLX)
        rw [hX9, h8] at hS2
        rw [h8] at c1
        norm_num at c1 hS2; omega
      · have hy : rPart 2 (q.card ^ 2 - 1) = 2 ^ 4 := by
          rw [h8]; exact rPart_of_form Nat.prime_two (m := 3) (by norm_num) (by norm_num)
        rw [hy] at hXy
        have hX9 : X = 2 ^ 12 := by rw [hXy]; norm_num
        have hL9 : L ≤ 12 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hX9 ▸ hLX)
        rw [hX9, h8] at hS2
        rw [h8] at c1
        norm_num at c1 hS2; omega
    · obtain ⟨c1, c2⟩ := B12 rfl
      have hXy : X = rPart 2 (q.card ^ 2 - 1) ^ 4 := (b12 hM).2.1
      have h7 := twelve_two hQ1 c1 c2 hLX hS2
      have h8 : q.card = 3 := by omega
      rw [y3 h8] at hXy
      have hX9 : X = 2 ^ 12 := by rw [hXy]; norm_num
      have hL9 : L ≤ 12 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hX9 ▸ hLX)
      rcases hei with ⟨rfl, -⟩ | he
      · rw [hX9, pow_zero, mul_one] at hS1
        rw [h8] at c1
        norm_num at c1 hS1; omega
      · refine small h8 he (by rw [hX9]) ?_
        rw [h8] at hSS; norm_num at hSS
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; omega
  · -- 6.2
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    set X := rPart 2 (lieOrder d) with hX
    set Y := rPart r (lieOrder d) with hY
    have hRY : r ^ L ≤ Y :=
      Nat.pow_le_pow_right hr.pos ((hr.pow_dvd_iff_le_factorization hS0).1 (hrT.trans hTS))
    have h3Y : 3 ^ L ≤ Y := (Nat.pow_le_pow_left hr3 L).trans hRY
    have hS2 : lieOrder d ≤ Y ^ 3 * L * (q.card ^ 6 * X) :=
      hSle.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hRY 3))
        (Nat.mul_le_mul hQe hi2))
    rcases hM' with ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · obtain ⟨c1, c2⟩ := B9 rfl
      have c3 : 1000 * Y < 889 * q.card ^ 3 := by
        have h1 := (b9 hM).2.2.2 r hr hr2 hch
        have : (1000 : ℝ) * (Y : ℕ) < 889 * (q.card : ℝ) ^ 3 := by linarith
        exact_mod_cast this
      have h7 := nine_odd hQ1 c1 c2 c3 h3Y hS2
      have h8 : q.card = 3 := by omega
      have hrp : r ≠ 3 := by
        intro h9
        have h10 : 3 = q.p := by
          have h11 : 3 ∣ q.p ^ q.exponent := by rw [← q.card_def, h8]
          exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three q.prime_p).1
            (Nat.prime_three.dvd_of_dvd_pow h11)
        exact hch (by rw [h9, a3, ← h10])
      have hr5 : 5 ≤ r := by
        by_contra h9
        obtain h10 : r = 4 := by omega
        rw [h10] at hr; exact absurd hr (by norm_num)
      have hXy : X = 2 ^ 9 := by
        refine (b9 hM).2.1.trans ?_
        rw [y3 h8]; norm_num
      rw [h8] at c3 c1
      have hY24 : Y ≤ 24 := by omega
      have hL2 : L < 2 := by
        by_contra h9
        have h10 : 5 ^ 2 ≤ r ^ L :=
          (Nat.pow_le_pow_left hr5 2).trans (Nat.pow_le_pow_right hr.pos (by omega))
        omega
      have hL1' : L = 1 := by omega
      have hr23 : r ≤ 23 := by
        rw [hL1', pow_one] at hRY
        by_contra h9
        have h10 : r = 24 := by omega
        rw [h10] at hr; exact absurd hr (by norm_num)
      have h9 : lieOrder d ≤ 23 ^ 3 * 1 * (3 ^ 6 * 2 ^ 9) := by
        refine hSle.trans ?_
        rw [hL1', pow_one]
        refine Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr23 3)) (Nat.mul_le_mul ?_ ?_)
        · rw [h8] at hQe; rw [h8]; exact hQe
        · rw [← hXy]; exact hi2
      norm_num at h9 c1; omega
    · obtain ⟨c1, c2⟩ := B12 rfl
      have c3 : 1000 * Y < 593 * q.card ^ 4 := by
        have h1 := (b12 hM).2.2.2 r hr hr2 hch
        have : (1000 : ℝ) * (Y : ℕ) < 593 * (q.card : ℝ) ^ 4 := by linarith
        exact_mod_cast this
      exact twelve_odd h3 c1 c2 c3 h3Y hS2

end Kourovka.Blueprint
