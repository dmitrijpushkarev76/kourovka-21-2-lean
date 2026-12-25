import KourovkaLean.TrackG.EPart
import KourovkaLean.TrackE.OddNum
import KourovkaLean.TrackD.CSix

/-!
# TEXT E, 5.4: `E_54`

`same_top` gives `aE_T = fE_S`, `2N_T = c E_T` with `c = 2` (`G2`, `3D4`), `c = 1` (`2G2`). In every case
left `|S| d_T < 2 |T| d_T`, so `k = 1`; `2A4` is excluded by a prime with `ord(p) = 4a`.
-/

namespace Kourovka.Blueprint.TG

open Allowed TD Finset
open TauCeti (LieTypeIndex PrimePower)

section
variable {x : ℕ} (hx : 3 ≤ x)
include hx

theorem cs3 (i : ℕ) : ((x ^ i - 1 : ℕ) : ℤ) = (x : ℤ) ^ i - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring

theorem ltE_GA : 3 * ((x ^ 2 - 1) * (x ^ 6 - 1)) <
    2 * ((x ^ 4 - 1) * (x ^ 6 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 10 + 60 * t ^ 9 + 807 * t ^ 8 + 6408 * t ^ 7 + 33265 * t ^ 6 + 117954 * t ^ 5 +
      289303 * t ^ 4 + 484572 * t ^ 3 + 530364 * t ^ 2 + 342432 * t ^ 1 + 99008) (by ring)
  positivity

theorem ltE_GU : 4 * ((x ^ 2 - 1) * (x ^ 6 - 1)) <
    2 * ((x ^ 2 - 1) * (x ^ 3 + 1) * (x ^ 4 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 9 + 50 * t ^ 8 + 550 * t ^ 7 + 3492 * t ^ 6 + 14092 * t ^ 5 + 37444 * t ^ 4 +
      65408 * t ^ 3 + 72272 * t ^ 2 + 45696 * t ^ 1 + 12544) (by ring)
  positivity

theorem ltE_GB : 2 * ((x ^ 4 - 1) * (x ^ 12 - 1)) <
    2 * ((x ^ 6 - 1) * (x ^ 12 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 18 + 108 * t ^ 17 + 2752 * t ^ 16 + 43968 * t ^ 15 + 493560 * t ^ 14 + 4133808 * t
      ^ 13 + 26771472 * t ^ 12 + 137075328 * t ^ 11 + 562516812 * t ^ 10 + 1863936360 * t ^ 9 +
      4998852144 * t ^ 8 + 10824705216 * t ^ 7 + 18785612662 * t ^ 6 + 25772762700 * t ^ 5 +
      27337324772 * t ^ 4 + 21631773408 * t ^ 3 + 12024381744 * t ^ 2 + 4189878144 * t ^ 1 +
      688746240) (by ring)
  positivity

theorem ltE_GD : 1 * ((x ^ 4 - 1) * (x ^ 12 - 1)) <
    2 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 16 + 48 * t ^ 15 + 1078 * t ^ 14 + 15036 * t ^ 13 + 145785 * t ^ 12 + 1041876 * t
      ^ 11 + 5677448 * t ^ 10 + 24064008 * t ^ 9 + 80180365 * t ^ 8 + 210726456 * t ^ 7 +
      435412778 * t ^ 6 + 699924708 * t ^ 5 + 858159390 * t ^ 4 + 775851192 * t ^ 3 + 487821688
      * t ^ 2 + 190595904 * t ^ 1 + 34862464) (by ring)
  positivity

theorem ltE_DA : 3 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1)) <
    2 * ((x ^ 8 - 1) * (x ^ 12 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 20 + 120 * t ^ 19 + 3420 * t ^ 18 + 61560 * t ^ 17 + 784887 * t ^ 16 + 7534800 * t
      ^ 15 + 56508843 * t ^ 14 + 339027246 * t ^ 13 + 1652538532 * t ^ 12 + 6608758392 * t ^ 11
      + 21802040871 * t ^ 10 + 59433592338 * t ^ 9 + 133644294838 * t ^ 8 + 246529891680 * t ^ 7
      + 369413003823 * t ^ 6 + 442719484974 * t ^ 5 + 414383018289 * t ^ 4 + 291934371204 * t ^
      3 + 145625129508 * t ^ 2 + 45859093344 * t ^ 1 + 6856426304) (by ring)
  positivity

theorem ltE_DU : 4 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1)) <
    2 * ((x ^ 4 - 1) * (x ^ 6 + 1) * (x ^ 8 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 18 + 108 * t ^ 17 + 2750 * t ^ 16 + 43872 * t ^ 15 + 491402 * t ^ 14 + 4103652 * t
      ^ 13 + 26478268 * t ^ 12 + 134972064 * t ^ 11 + 551002128 * t ^ 10 + 1814859072 * t ^ 9 +
      4834272608 * t ^ 8 + 10389004032 * t ^ 7 + 17878041604 * t ^ 6 + 24300905544 * t ^ 5 +
      25515463692 * t ^ 4 + 19967879088 * t ^ 3 + 10966978480 * t ^ 2 + 3772125312 * t ^ 1 +
      611452672) (by ring)
  positivity

theorem ltE_DB : 2 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1)) <
    2 * ((x ^ 6 - 1) * (x ^ 12 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 18 + 108 * t ^ 17 + 2752 * t ^ 16 + 43968 * t ^ 15 + 493562 * t ^ 14 + 4133892 * t
      ^ 13 + 26773106 * t ^ 12 + 137094840 * t ^ 11 + 562676602 * t ^ 10 + 1864885692 * t ^ 9 +
      5003071754 * t ^ 8 + 10838959824 * t ^ 7 + 18822390680 * t ^ 6 + 25844883984 * t ^ 5 +
      27443140306 * t ^ 4 + 21744412824 * t ^ 3 + 12106619048 * t ^ 2 + 4226738880 * t ^ 1 +
      696398976) (by ring)
  positivity

theorem ltE_DG : 1 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1)) <
    2 * ((x ^ 4 - 1) * (x ^ 12 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 16 + 48 * t ^ 15 + 1081 * t ^ 14 + 15162 * t ^ 13 + 148236 * t ^ 12 + 1071144 * t
      ^ 11 + 5917133 * t ^ 10 + 25488006 * t ^ 9 + 86509780 * t ^ 8 + 232108368 * t ^ 7 +
      490579805 * t ^ 6 + 808106634 * t ^ 5 + 1016882691 * t ^ 4 + 944810316 * t ^ 3 + 611177644
      * t ^ 2 + 245887008 * t ^ 1 + 46341568) (by ring)
  positivity

theorem ltE_RA : 2 * ((x ^ 3 + 1) * (x ^ 1 - 1)) <
    2 * (x ^ 6 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 6 + 36 * t ^ 5 + 268 * t ^ 4 + 1058 * t ^ 3 + 2340 * t ^ 2 + 2752 * t ^ 1 + 1344) (by ring)
  positivity

theorem ltE_RU : 3 * ((x ^ 3 + 1) * (x ^ 1 - 1)) <
    2 * ((x ^ 2 - 1) * (x ^ 3 + 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cs3 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 3 := ⟨x - 3, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 5 + 27 * t ^ 4 + 145 * t ^ 3 + 389 * t ^ 2 + 522 * t ^ 1 + 280) (by ring)
  positivity

end

theorem fin_two {n T k D I D0 : ℕ} (hk : n = T * k) (hT : T * D = I) (hD : D ≤ D0) (hn : n ≠ 0)
    (h : D0 * n < 2 * I) : k = 1 := by
  have h1 : k ≠ 0 := by rintro rfl; exact hn (by rw [hk, mul_zero])
  by_contra h2
  have h3 : 2 * I ≤ D0 * n := by
    calc 2 * I = T * 2 * D := by rw [← hT]; ring
      _ ≤ T * k * D0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hD
      _ = _ := by rw [← hk]; ring
  omega

/-- The types with `2N = cE`, `c ≤ 2`. -/
theorem e_types {d' : LieTypeIndex} (hd' : d'.InStandardRange) (hc2 : d'.characteristic ≠ 2) {c : ℕ}
    (hc : 2 * lieN d' = c * J1 d') :
    (c = 1 → ∃ q, d' = .A 1 q ∨ d' = .twistedA 2 q ∨ ∃ m, d' = .reeG2 m) ∧
    (c = 2 → ∃ q, d' = .A 2 q ∨ d' = .twistedA 4 q ∨ d' = .twistedA 3 q ∨ d' = .B 2 q ∨ d' = .G2 q ∨
      d' = .trialityD4 q) := by
  rw [LieTypeIndex.inStandardRange_iff] at hd'
  have hnn : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  cases d' <;> simp only [lieN, J1] at hc
  case A n q =>
    rw [hnn] at hc
    have h : n = c := Nat.eq_of_mul_eq_mul_right (by omega) hc
    subst h
    exact ⟨fun h ↦ ⟨q, .inl (by rw [h])⟩, fun h ↦ ⟨q, .inl (by rw [h])⟩⟩
  case twistedA n q =>
    rw [hnn] at hc
    split_ifs at hc with he
    · have h : n = 2 * c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by rw [hc]; ring)
      subst h
      exact ⟨fun h ↦ ⟨q, .inr (.inl (by rw [h]))⟩, fun h ↦ ⟨q, .inr (.inl (by rw [h]))⟩⟩
    · have h2 : 2 ≤ n := hd'.1
      have h : n + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [hc]; ring)
      exact ⟨fun h1 ↦ by omega, fun h1 ↦ ⟨q, .inr (.inr (.inl (by rw [show n = 3 by omega])))⟩⟩
  case B n q =>
    have h2 : 2 ≤ n := hd'.1
    have h : n = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by rw [← hc]; ring)
    subst h
    exact ⟨fun h1 ↦ by omega, fun h1 ↦ ⟨q, .inr (.inr (.inr (.inl (by rw [h1]))))⟩⟩
  case C n q =>
    have h2 : 3 ≤ n := hd'.1
    have h : n = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by rw [← hc]; ring)
    exact ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩
  case D n q =>
    have h2 : 4 ≤ n := hd'
    have h : n = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n - 2) (by
      rw [← hc, show 2 * n - 2 = 2 * (n - 1) by omega]; ring)
    exact ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩
  case twistedD n q =>
    have h2 : 4 ≤ n := hd'
    have h : n - 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) (by linarith)
    exact ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩
  case G2 q => exact ⟨fun h ↦ by omega, fun h ↦ ⟨q, by simp⟩⟩
  case trialityD4 q => exact ⟨fun h ↦ by omega, fun h ↦ ⟨q, by simp⟩⟩
  case reeG2 m => exact ⟨fun h ↦ ⟨⟨3, 1, Nat.prime_three, one_pos⟩, .inr (.inr ⟨m, rfl⟩)⟩,
    fun h ↦ by omega⟩
  case suzuki m => simp at hc2
  case reeF4 m => simp at hc2
  case tits => simp at hc2
  all_goals exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The orders of the candidates. -/
theorem e_cand {q : PrimePower} (hq : q.p ≠ 2) {b : ℕ} (hb : q.card = b) :
    (∃ D ≤ 2, lieOrder (.A 1 q) * D = b * (b ^ 2 - 1)) ∧
    (∃ D ≤ 3, lieOrder (.twistedA 2 q) * D = b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 + 1))) ∧
    (∃ D ≤ 3, lieOrder (.A 2 q) * D = b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 - 1))) ∧
    (∃ D ≤ 4, lieOrder (.twistedA 3 q) * D = b ^ 6 * ((b ^ 2 - 1) * (b ^ 3 + 1) * (b ^ 4 - 1))) ∧
    (∃ D ≤ 2, lieOrder (.B 2 q) * D = b ^ 4 * ((b ^ 2 - 1) * (b ^ 4 - 1))) ∧
    lieOrder (.G2 q) * 1 = b ^ 6 * ((b ^ 2 - 1) * (b ^ 6 - 1)) ∧
    lieOrder (.trialityD4 q) * 1 = b ^ 12 * ((b ^ 8 + b ^ 4 + 1) * (b ^ 6 - 1) * (b ^ 2 - 1)) := by
  subst hb
  have h3 := three_le_card hq
  have st : ∀ {d : LieTypeIndex}, d.InStandardRange → lieOrder d * diagNumber d = inndiagOrder d :=
    fun h ↦ order_mul_diag _ h
  refine ⟨?_, ⟨Nat.gcd 3 (q.card + 1), Nat.gcd_le_left _ (by norm_num), ?_⟩,
    ⟨Nat.gcd 3 (q.card - 1), Nat.gcd_le_left _ (by norm_num), ?_⟩,
    ⟨Nat.gcd 4 (q.card + 1), Nat.gcd_le_left _ (by norm_num), ?_⟩,
    ⟨Nat.gcd 2 (q.card - 1), Nat.gcd_le_left _ (by norm_num), ?_⟩, ?_, ?_⟩
  · refine ⟨Nat.gcd 2 (q.card - 1), Nat.gcd_le_left _ (by norm_num), ?_⟩
    have h1 : Nat.gcd 2 (q.card - 1) ∣ inndiagOrder (.A 1 q) := by
      simp only [inndiagOrder]
      refine Dvd.dvd.mul_left ?_ _
      rw [show Icc 2 (1 + 1) = {2} by decide, prod_singleton]
      exact (Nat.gcd_dvd_right _ _).trans (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 2)
    have h2 := Nat.div_mul_cancel h1
    refine Eq.trans h2 ?_
    simp only [inndiagOrder]
    rw [show Icc 2 (1 + 1) = {2} by decide, prod_singleton]; norm_num
  · have := st (d := .twistedA 2 q) (by rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega)
    refine this.trans ?_
    simp only [inndiagOrder]
    rw [show Icc 2 (2 + 1) = {2, 3} by decide, prod_pair (by norm_num), twistedFactor, twistedFactor,
      if_pos (by decide), if_neg (by decide)]
  · have := st (d := .A 2 q) (by rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega)
    refine this.trans ?_
    simp only [inndiagOrder]
    rw [TB4.prodA]
  · have := st (d := .twistedA 3 q) (by rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega)
    refine this.trans ?_
    simp only [inndiagOrder]
    rw [TB4.prodU3]
  · have := st (d := .B 2 q) (by rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega)
    refine this.trans ?_
    simp only [inndiagOrder]
    rw [TB4.prodB]; norm_num
  · rw [TB4.order_eq rfl, mul_one, inndiagOrder]
  · rw [TB4.order_eq rfl, mul_one, inndiagOrder]

theorem e_top {d : LieTypeIndex} (hd : InE d) : J1 d = (if topM d = 12 then 12 else 6) ∧
    eAut d ≤ J1 d := by
  cases d <;> simp only [InE] at hd <;> simp [J1, topM, eAut]

/-- A prime with `ord(p) = E f` divides `|S|`; with `k ≤ e` it divides `|T|`. -/
theorem e_prime {d : LieTypeIndex} (hd : InE d) : ∃ u, u.Prime ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d ∧
    orderOf (d.characteristic : ZMod u) = d.fieldExponent * J1 d ∧ eAut d < u := by
  obtain ⟨hst, ht, hc⟩ := e_standard hd
  obtain ⟨h1, h2⟩ := e_top hd
  have f0 := d.fieldExponent_pos
  have h3 : 6 ≤ J1 d := by rw [h1]; split_ifs <;> norm_num
  have h4 : J1 d ≤ d.fieldExponent * J1 d := Nat.le_mul_of_pos_left _ f0
  obtain ⟨u, hu, hup, hud, ho⟩ := ex_prime d hst hc (by omega) (TrackE.top_cond d hst hc)
    fun r hr h ↦ tab_top d hst hc hr h
  refine ⟨u, hu, hup, hud, ho, ?_⟩
  haveI := Fact.mk hu
  have h5 : (d.characteristic : ZMod u) ≠ 0 := by
    intro h; rw [h, orderOf_zero] at ho; omega
  have := Nat.le_of_dvd (by have := hu.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h5)
  omega

/-- `|S|` has only primes with `ord(p) ∣ E f`, for `G2`, `3D4`. -/
theorem e_ord {q : PrimePower} {r : ℕ} (hr : r.Prime) (hrp : r ≠ q.p) :
    (r ∣ lieOrder (.G2 q) → orderOf (q.p : ZMod r) ∣ q.exponent * 6) ∧
    (r ∣ lieOrder (.trialityD4 q) → orderOf (q.p : ZMod r) ∣ q.exponent * 12) := by
  have hq := ndvd_card hr hrp
  have hm : ∀ i, r ∣ q.card ^ i - 1 → orderOf (q.p : ZMod r) ∣ q.exponent * i := fun i h ↦
    em q.prime_p.pos (pp_card q ▸ h)
  constructor
  · intro h
    rw [TB4.order_eq rfl, inndiagOrder] at h
    rcases hr.dvd_mul.1 ((hr.dvd_mul.1 h).resolve_left fun h ↦ hq (hr.dvd_of_dvd_pow h)) with h | h
    · exact (hm _ h).trans (Nat.mul_dvd_mul_left _ (by norm_num))
    · exact hm _ h
  · intro h
    rw [TB4.order_eq rfl, inndiagOrder] at h
    rcases hr.dvd_mul.1 ((hr.dvd_mul.1 h).resolve_left fun h ↦ hq (hr.dvd_of_dvd_pow h)) with h | h
    · rcases hr.dvd_mul.1 h with h | h
      · refine hm 12 ?_
        rw [TB4.twelve_fac]; exact h.mul_left _
      · exact (hm _ h).trans (Nat.mul_dvd_mul_left _ (by norm_num))
    · exact (hm _ h).trans (Nat.mul_dvd_mul_left _ (by norm_num))

theorem no_2A4 {q' : PrimePower} (hq : q'.p ≠ 2) {E n : ℕ} (h1 : q'.exponent * 10 = E)
    (hord : ∀ r : ℕ, r.Prime → r ≠ q'.p → r ∣ n → orderOf (q'.p : ZMod r) ∣ E)
    (hT : lieOrder (.twistedA 4 q') ∣ n) : False := by
  have h3 := three_le_card hq
  have a0 := q'.exponent_pos
  have hst : (LieTypeIndex.twistedA 4 q').InStandardRange := by
    rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega
  obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime (.twistedA 4 q') hst hq (m := q'.exponent * 4) (by omega)
    (.inl fun h ↦ by have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h); omega)
    fun r hr h ↦ by
      simp only [inndiagOrder]
      refine (mem_prod (g := twistedFactor q'.card) (i := 4) (mem_Icc.2 ⟨by norm_num, by norm_num⟩)
        ?_).mul_left _
      rw [twistedFactor, if_pos (by decide)]
      exact TrackE.hmi q' 4 r rfl h
  have h4 := hord r hr hrp (hrT.trans hT)
  rw [show orderOf ((q'.p : ℕ) : ZMod r) = q'.exponent * 4 from hro, ← h1] at h4
  have := Nat.dvd_of_mul_dvd_mul_left a0 h4
  omega

theorem pe {p a b c e x : ℕ} (h1 : x = p ^ c) (h2 : a * b = c * e) : (p ^ a) ^ b = x ^ e := by
  rw [h1, ← pow_mul, ← pow_mul, h2]

theorem ml {p a b A B : ℕ} (hp : 0 < p) (h : A * a < B * b) : A * (p * a) < B * (p * b) := by
  calc A * (p * a) = p * (A * a) := by ring
    _ < p * (B * b) := Nat.mul_lt_mul_of_pos_left h hp
    _ = _ := by ring

theorem e_54 : E_54 := by
  intro d d' hd hd' hch k hk hke h
  obtain ⟨hst, ht, hc⟩ := e_standard hd
  have hS0 := (order_pos d hst).ne'
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hS0 (by rw [h, h0, mul_zero])
  obtain ⟨c, h2N, hcc⟩ : ∃ c, 2 * lieN d = c * J1 d ∧
      ((∃ m, d = .reeG2 m) → c = 1) ∧ ((∃ q, d = .G2 q ∨ d = .trialityD4 q) → c = 2) := by
    cases d <;> simp only [InE] at hd
    case G2 q => exact ⟨2, rfl, by simp, by simp⟩
    case trialityD4 q => exact ⟨2, rfl, by simp, by simp⟩
    case reeG2 m => exact ⟨1, rfl, by simp, by simp⟩
  obtain ⟨u, hu, hup, hud, huo, hue⟩ := e_prime hd
  obtain ⟨hE, hN, -, -⟩ := TrackE.same_top (k := k) (c := c) hst ht hc h2N
    (by have := e_top hd; rw [this.1]; split_ifs <;> norm_num) hd' hch hk h.symm.dvd (by
      rw [← h, topM_eq d ht, LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul]
      obtain ⟨m, hm, -⟩ := order_form d hst
      exact hm ▸ dvd_mul_right _ _)
    ⟨u, hu, hup, (hu.dvd_mul.1 (h ▸ hud)).resolve_right fun h1 ↦ by
      have := Nat.le_of_dvd hk0 h1; omega, huo⟩
  obtain ⟨t1, t2⟩ := e_types hd' hc2 hN
  cases d <;> simp only [InE] at hd
  case G2 q =>
    obtain ⟨q', hT⟩ := t2 (hcc.2 ⟨q, .inl rfl⟩)
    have hS := (e_cand hd rfl).2.2.2.2.2.1
    rw [mul_one] at hS
    have hqp : q'.p = q.p := by rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hch
    have hq' : q'.p ≠ 2 := by rw [hqp]; exact hd
    have hp3 := p_ge hd
    have f0 := q.exponent_pos
    obtain ⟨-, -, ⟨D2, D2', cA⟩, ⟨D3, D3', cU⟩, ⟨D4, D4', cB⟩, cG, cD⟩ := e_cand hq' (q'.card_def)
    rw [q.card_def] at hS
    rw [hqp] at cA cU cB cG cD
    have fp : ∀ {j}, 1 ≤ j → 3 ≤ q.p ^ j := fun hj ↦ hp3.trans (Nat.le_self_pow (by omega) _)
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [J1, LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
        LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4] at hE
    · have ea : q'.exponent = q.exponent * 2 := by omega
      rw [pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 3) (e := 6) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 2) (e := 4) rfl (by rw [ea]; ring)] at cA
      refine fin_two h cA D2' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_GA (fp f0))
    · exfalso
      rw [if_pos (by decide)] at hE
      refine no_2A4 hq' (E := q.exponent * 6) (by omega) (fun r hr h1 h2 ↦ ?_) (h ▸ dvd_mul_right _ _)
      rw [hqp] at h1 ⊢
      exact (e_ord hr h1).1 h2
    · rw [if_neg (by decide)] at hE
      have ea : q'.exponent = q.exponent := by omega
      rw [ea] at cU
      refine fin_two h cU D3' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_GU (fp f0))
    · obtain ⟨j, hj⟩ : ∃ j, q.exponent = j * 2 := ⟨q.exponent / 2, by omega⟩
      have ea : q'.exponent = j * 3 := by omega
      rw [pe (x := q.p ^ j) (a := q'.exponent) (b := 4) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ j) (a := q'.exponent) (b := 2) (e := 6) rfl (by rw [ea]; ring)] at cB
      rw [pe (x := q.p ^ j) (a := q.exponent) (b := 6) (e := 12) rfl (by rw [hj]; ring),
        pe (x := q.p ^ j) (a := q.exponent) (b := 2) (e := 4) rfl (by rw [hj]; ring)] at hS
      refine fin_two h cB D4' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_GB (fp (by omega)))
    · have ea : q'.exponent = q.exponent := by omega
      rw [ea] at cG
      refine fin_two h cG le_rfl hS0 ?_
      rw [← hS]; omega
    · have ea : q.exponent = q'.exponent * 2 := by omega
      rw [pe (x := q.p ^ q'.exponent) (a := q.exponent) (b := 6) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q'.exponent) (a := q.exponent) (b := 2) (e := 4) rfl (by rw [ea]; ring)] at hS
      refine fin_two h cD le_rfl hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_GD (fp q'.exponent_pos))
  case trialityD4 q =>
    obtain ⟨q', hT⟩ := t2 (hcc.2 ⟨q, .inr rfl⟩)
    have hS := (e_cand hd rfl).2.2.2.2.2.2
    rw [mul_one] at hS
    have hqp : q'.p = q.p := by rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hch
    have hq' : q'.p ≠ 2 := by rw [hqp]; exact hd
    have hp3 := p_ge hd
    have f0 := q.exponent_pos
    obtain ⟨-, -, ⟨D2, D2', cA⟩, ⟨D3, D3', cU⟩, ⟨D4, D4', cB⟩, cG, cD⟩ := e_cand hq' (q'.card_def)
    rw [q.card_def] at hS
    rw [hqp] at cA cU cB cG cD
    have fp : ∀ {j}, 1 ≤ j → 3 ≤ q.p ^ j := fun hj ↦ hp3.trans (Nat.le_self_pow (by omega) _)
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [J1, LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
        LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_G2,
        LieTypeIndex.fieldExponent_trialityD4] at hE
    · have ea : q'.exponent = q.exponent * 4 := by omega
      rw [pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 3) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 2) (e := 8) rfl (by rw [ea]; ring)] at cA
      refine fin_two h cA D2' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_DA (fp f0))
    · exfalso
      rw [if_pos (by decide)] at hE
      refine no_2A4 hq' (E := q.exponent * 12) (by omega) (fun r hr h1 h2 ↦ ?_) (h ▸ dvd_mul_right _ _)
      rw [hqp] at h1 ⊢
      exact (e_ord hr h1).2 h2
    · rw [if_neg (by decide)] at hE
      have ea : q'.exponent = q.exponent * 2 := by omega
      rw [pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 6) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 2) (e := 4) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 3) (e := 6) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 4) (e := 8) rfl (by rw [ea]; ring)] at cU
      refine fin_two h cU D3' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_DU (fp f0))
    · have ea : q'.exponent = q.exponent * 3 := by omega
      rw [pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 4) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 2) (e := 6) rfl (by rw [ea]; ring)] at cB
      refine fin_two h cB D4' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_DB (fp f0))
    · have ea : q'.exponent = q.exponent * 2 := by omega
      rw [pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 6) (e := 12) rfl (by rw [ea]; ring),
        pe (x := q.p ^ q.exponent) (a := q'.exponent) (b := 2) (e := 4) rfl (by rw [ea]; ring)] at cG
      refine fin_two h cG le_rfl hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_DG (fp f0))
    · have ea : q'.exponent = q.exponent := by omega
      rw [ea] at cD
      refine fin_two h cD le_rfl hS0 ?_
      rw [← hS]; omega
  case reeG2 m =>
    obtain ⟨q', hT⟩ := t1 (hcc.1 ⟨m, rfl⟩)
    have hS : lieOrder (.reeG2 m) = (3 ^ (2 * m + 1)) ^ 3 * (((3 ^ (2 * m + 1)) ^ 3 + 1) *
        ((3 ^ (2 * m + 1)) ^ 1 - 1)) := by
      rw [TB4.order_eq rfl, inndiagOrder, pow_one]
    have h3 : 3 ≤ 3 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 3
    rcases hT with rfl | rfl | ⟨m', rfl⟩ <;>
      simp only [J1, LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
        LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.characteristic_A,
        LieTypeIndex.characteristic_twistedA, LieTypeIndex.characteristic_reeG2] at hE hch
    · obtain ⟨⟨D, D', cA⟩, -⟩ := e_cand (q := q') (by omega) q'.card_def
      have ea : q'.exponent = (2 * m + 1) * 3 := by omega
      rw [hch, show 3 ^ q'.exponent = (3 ^ (2 * m + 1)) ^ 3 by rw [ea, pow_mul],
        show ((3 ^ (2 * m + 1)) ^ 3) ^ 2 = (3 ^ (2 * m + 1)) ^ 6 by ring] at cA
      refine fin_two h cA D' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_RA h3)
    · obtain ⟨-, ⟨D, D', cU⟩, -⟩ := e_cand (q := q') (by omega) q'.card_def
      rw [if_pos (by decide)] at hE
      have ea : q'.exponent = 2 * m + 1 := by omega
      rw [hch, ea] at cU
      refine fin_two h cU D' hS0 ?_
      rw [hS]; exact ml (by positivity) (ltE_RU h3)
    · obtain rfl : m' = m := by omega
      have h5 : lieOrder (.reeG2 m') * 1 = lieOrder (.reeG2 m') := mul_one _
      exact fin_two h h5 le_rfl hS0 (by omega)

end Kourovka.Blueprint.TG
