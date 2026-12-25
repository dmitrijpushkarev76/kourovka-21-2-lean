import KourovkaLean.TrackB.IV.Zsig
import KourovkaLean.TrackB.IV.Numbers
import KourovkaLean.TrackB.Table
import KourovkaLean.TrackC.Upper

/-!
# Part IV, 6.1: `T` of Lie type in characteristic 2 (for `IV_61_even`, proved in `Ident.lean`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower)

/-! ### Comparison of the orders. The powers of `q` are cancelled. -/

section
variable {x : ℕ} (hx : 2 ≤ x)
include hx

theorem cs (i : ℕ) : ((x ^ i - 1 : ℕ) : ℤ) = (x : ℤ) ^ i - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring

theorem cs1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem lt_G_A2 : (x ^ 2 - 1) * (x ^ 6 - 1) <
    (x ^ 4 - 1) * (x ^ 6 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 10 + 20 * t ^ 9 + 179 * t ^ 8 + 944 * t ^ 7 + 3248 * t ^ 6 + 7616 * t ^ 5 +
      12319 * t ^ 4 + 13560 * t ^ 3 + 9705 * t ^ 2 + 4068 * t ^ 1 + 756) (by ring)
  positivity

theorem lt_G_2A3 : (x ^ 2 - 1) * (x ^ 6 - 1) <
    (((x ^ 2 - 1) * (x ^ 3 + 1)) * (x ^ 4 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 9 + 17 * t ^ 8 + 127 * t ^ 7 + 548 * t ^ 6 + 1507 * t ^ 5 + 2741 * t ^ 4 +
      3297 * t ^ 3 + 2526 * t ^ 2 + 1116 * t ^ 1 + 216) (by ring)
  positivity

theorem lt_G_C2 : (x ^ 2 - 1) * (x ^ 6 - 1) <
    (x ^ 3 - 1) * (x ^ 6 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 9 + 17 * t ^ 8 + 128 * t ^ 7 + 560 * t ^ 6 + 1568 * t ^ 5 + 2912 * t ^ 4 +
      3583 * t ^ 3 + 2811 * t ^ 2 + 1272 * t ^ 1 + 252) (by ring)
  positivity

theorem lt_D_A2 : (x ^ 8 + x ^ 4 + 1) * ((x ^ 6 - 1) * (x ^ 2 - 1)) <
    (x ^ 8 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 20 + 40 * t ^ 19 + 760 * t ^ 18 + 9120 * t ^ 17 + 77519 * t ^ 16 + 496096 * t ^ 15 +
      2480161 * t ^ 14 + 9918108 * t ^ 13 + 32219562 * t ^ 12 + 85858608 * t ^ 11 +
      188693122 * t ^ 10 + 342578344 * t ^ 9 + 512855109 * t ^ 8 + 629577040 * t ^ 7 +
      627500530 * t ^ 6 + 499926488 * t ^ 5 + 310862423 * t ^ 4 + 145380408 * t ^ 3 +
      48096969 * t ^ 2 + 10034532 * t ^ 1 + 992628) (by ring)
  positivity

theorem lt_D_2A3 : (x ^ 8 + x ^ 4 + 1) * ((x ^ 6 - 1) * (x ^ 2 - 1)) <
    (((x ^ 4 - 1) * (x ^ 6 + 1)) * (x ^ 8 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 611 * t ^ 16 + 6496 * t ^ 15 + 48480 * t ^ 14 + 269696 * t ^ 13 +
      1158976 * t ^ 12 + 3933696 * t ^ 11 + 10689537 * t ^ 10 + 23429140 * t ^ 9 +
      41513649 * t ^ 8 + 59319184 * t ^ 7 + 67840979 * t ^ 6 + 61250148 * t ^ 5 +
      42690578 * t ^ 4 + 22161616 * t ^ 3 + 8067745 * t ^ 2 + 1837572 * t ^ 1 + 197028) (by ring)
  positivity

theorem lt_D_C2 : (x ^ 8 + x ^ 4 + 1) * ((x ^ 6 - 1) * (x ^ 2 - 1)) <
    (x ^ 6 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 611 * t ^ 16 + 6496 * t ^ 15 + 48481 * t ^ 14 + 269724 * t ^ 13 +
      1159338 * t ^ 12 + 3936560 * t ^ 11 + 10705026 * t ^ 10 + 23489704 * t ^ 9 +
      41690182 * t ^ 8 + 59708768 * t ^ 7 + 68494945 * t ^ 6 + 62080908 * t ^ 5 +
      43476603 * t ^ 4 + 22698648 * t ^ 3 + 8318169 * t ^ 2 + 1908900 * t ^ 1 + 206388) (by ring)
  positivity

theorem lt_D_G2 : (x ^ 8 + x ^ 4 + 1) * ((x ^ 6 - 1) * (x ^ 2 - 1)) <
    (x ^ 4 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 14 + 28 * t ^ 13 + 362 * t ^ 12 + 2864 * t ^ 11 + 15490 * t ^ 10 + 60584 * t ^ 9 +
      176710 * t ^ 8 + 390496 * t ^ 7 + 656994 * t ^ 6 + 837528 * t ^ 5 + 796342 * t ^ 4 +
      547632 * t ^ 3 + 257457 * t ^ 2 + 74052 * t ^ 1 + 9828) (by ring)
  positivity

theorem lt_F_A2 : (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) <
    (x ^ 8 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 20 + 40 * t ^ 19 + 760 * t ^ 18 + 9120 * t ^ 17 + 77520 * t ^ 16 + 496128 * t ^ 15 +
      2480639 * t ^ 14 + 9922533 * t ^ 13 + 32247981 * t ^ 12 + 85992895 * t ^ 11 +
      189176132 * t ^ 10 + 343927515 * t ^ 9 + 515813212 * t ^ 8 + 634685490 * t ^ 7 +
      634426651 * t ^ 6 + 507221947 * t ^ 5 + 316715116 * t ^ 4 + 148837287 * t ^ 3 +
      49514538 * t ^ 2 + 10395045 * t ^ 1 + 1035450) (by ring)
  positivity

theorem lt_F_2A3 : (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) <
    (((x ^ 4 - 1) * (x ^ 6 + 1)) * (x ^ 8 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 612 * t ^ 16 + 6528 * t ^ 15 + 48958 * t ^ 14 + 274121 * t ^ 13 +
      1187395 * t ^ 12 + 4067983 * t ^ 11 + 11172547 * t ^ 10 + 24778311 * t ^ 9 +
      44471752 * t ^ 8 + 64427634 * t ^ 7 + 74767100 * t ^ 6 + 68545607 * t ^ 5 +
      48543271 * t ^ 4 + 25618495 * t ^ 3 + 9485314 * t ^ 2 + 2198085 * t ^ 1 + 239850) (by ring)
  positivity

theorem lt_F_C2 : (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) <
    (x ^ 6 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 612 * t ^ 16 + 6528 * t ^ 15 + 48959 * t ^ 14 + 274149 * t ^ 13 +
      1187757 * t ^ 12 + 4070847 * t ^ 11 + 11188036 * t ^ 10 + 24838875 * t ^ 9 +
      44648285 * t ^ 8 + 64817218 * t ^ 7 + 75421066 * t ^ 6 + 69376367 * t ^ 5 +
      49329296 * t ^ 4 + 26155527 * t ^ 3 + 9735738 * t ^ 2 + 2269413 * t ^ 1 + 249210) (by ring)
  positivity

theorem lt_F_G2 : (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) <
    (x ^ 4 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 16 + 32 * t ^ 15 + 479 * t ^ 14 + 4453 * t ^ 13 + 28781 * t ^ 12 + 137151 * t ^ 11 +
      498500 * t ^ 10 + 1409755 * t ^ 9 + 3134813 * t ^ 8 + 5498946 * t ^ 7 + 7583115 * t ^ 6 +
      8132987 * t ^ 5 + 6649035 * t ^ 4 + 4004511 * t ^ 3 + 1675026 * t ^ 2 + 434565 * t ^ 1 +
      52650) (by ring)
  positivity

theorem lt_F_D4 : (x ^ 6 + 1) * ((x ^ 4 - 1) * ((x ^ 3 + 1) * (x - 1))) <
    (x ^ 8 + x ^ 4 + 1) * ((x ^ 6 - 1) * (x ^ 2 - 1)) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 16 + 32 * t ^ 15 + 478 * t ^ 14 + 4425 * t ^ 13 + 28419 * t ^ 12 + 134287 * t ^ 11 +
      483010 * t ^ 10 + 1349171 * t ^ 9 + 2958103 * t ^ 8 + 5108450 * t ^ 7 + 6926121 * t ^ 6 +
      7295459 * t ^ 5 + 5852693 * t ^ 4 + 3456879 * t ^ 3 + 1417569 * t ^ 2 + 360513 * t ^ 1 +
      42822) (by ring)
  positivity

theorem lt_G_D4 : (x ^ 4 - 1) * (x ^ 12 - 1) <
    (x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1) * 3 := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 16 + 64 * t ^ 15 + 957 * t ^ 14 + 8876 * t ^ 13 + 57152 * t ^ 12 + 270912 * t ^ 11 +
      978026 * t ^ 10 + 2743368 * t ^ 9 + 6043470 * t ^ 8 + 10492384 * t ^ 7 +
      14311130 * t ^ 6 + 15175992 * t ^ 5 + 12266972 * t ^ 4 + 7306848 * t ^ 3 +
      3024573 * t ^ 2 + 777204 * t ^ 1 + 93366) (by ring)
  positivity

end

theorem fin_lt {n T k D I : ℕ} (hk : n = T * k) (hT : T * D = I) (hD : D ≤ 3) (h3 : 3 ≤ k)
    (h : n < I) : False := by
  have := Nat.mul_le_mul_left T (hD.trans h3)
  omega


/-! ### `a h₁ = E` -/

theorem lieN_pos' (d : LieTypeIndex) (hd : d.InStandardRange) : 0 < lieN d := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d <;> simp only [lieN] <;> simp only at hd
  case A n q =>
    have : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hd.1 (by omega)
    omega
  case twistedA n q =>
    have : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  case B n q => have := hd.1; positivity
  case C n q => have := hd.1; positivity
  case D n q => exact Nat.mul_pos (by omega) (by omega)
  case twistedD n q => exact Nat.mul_pos (by omega) (by omega)
  all_goals norm_num

theorem exp_pos (d : LieTypeIndex) : 0 < d.fieldExponent := fieldExponent_pos d

/-- A prime with `ord_u(2) = E ≥ 12` divides `|T|`, not only `|T| k`. -/
theorem dvd_T {n k E : ℕ} {d' : LieTypeIndex} (hv : d'.InStandardRange) (hE : 8 ≤ E)
    (hk : n = lieOrder d' * k) (hkd : k ∣ lieOut d') (haN : d'.fieldExponent * lieN d' ≤ E)
    {u : ℕ} (hu : u.Prime) (ho : orderOf (2 : ZMod u) = E) (hun : u ∣ n) : u ∣ lieOrder d' := by
  have hu2 : u ≠ 2 := by
    rintro rfl
    have : (2 : ZMod 2) = 0 := by decide
    rw [this] at ho
    have h1 : (0 : ZMod 2) ^ E = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
    rw [zero_pow (by omega)] at h1
    exact absurd h1 (by decide)
  have hbig : E + 1 ≤ u := by
    haveI := Fact.mk hu
    have h1 : orderOf (2 : ZMod u) ∣ u - 1 := by
      apply ZMod.orderOf_dvd_card_sub_one
      intro h
      have h2 : ((2 : ℕ) : ZMod u) = 0 := by exact_mod_cast h
      exact hu2 ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h2))
    have := Nat.le_of_dvd (by have := hu.two_le; omega) h1
    omega
  rw [hk] at hun
  rcases hu.dvd_mul.1 hun with h | h
  · exact h
  have h' := h.trans hkd
  rw [lieOut] at h'
  have hN := lieN_pos' d' hv
  have ha : d'.fieldExponent ≤ E := (Nat.le_mul_of_pos_right _ hN).trans haN
  rcases hu.dvd_mul.1 h' with h1 | h1
  · rcases hu.dvd_mul.1 h1 with h2 | h2
    · exact (dvd_of_dvd_diagNumber hu (by omega) d' h2).2
    · have := Nat.le_of_dvd (exp_pos d') (dvd_fieldExponent hu (by omega) d' h2)
      omega
  · have h3 : graphNumber d' ∣ 6 := by
      cases d' <;> simp only [graphNumber] <;> (try split_ifs) <;> norm_num
    have := Nat.le_of_dvd (by norm_num) (h1.trans h3)
    omega

theorem top_eq {n k E : ℕ} (hE : 12 ≤ E) (h2 : rPart 2 n = 2 ^ E) (hn0 : n ≠ 0)
    (hord : ∀ u : ℕ, u.Prime → u ≠ 2 → u ∣ n → orderOf (2 : ZMod u) ∣ E)
    (hppd : ∀ u : ℕ, u.Prime → orderOf (2 : ZMod u) = E → u ∣ n) {d' : LieTypeIndex}
    (hv : d'.Valid) (hc : d'.characteristic = 2) (ht : d' ≠ .tits) (hk : n = lieOrder d' * k)
    (hkd : k ∣ lieOut d') : d'.fieldExponent * (topIndex d').1 = E ∧
      d'.fieldExponent * lieN d' + k.factorization 2 = E := by
  have hT0 : lieOrder d' ≠ 0 := by rintro h; exact hn0 (by rw [hk, h, zero_mul])
  have hk0 : k ≠ 0 := by rintro rfl; exact hn0 (by rw [hk, mul_zero])
  have e1 : d'.fieldExponent * lieN d' + k.factorization 2 = E := by
    have h3 := rPart_char d' hv
    rw [hc] at h3
    have h4 : (lieOrder d').factorization 2 = d'.fieldExponent * lieN d' :=
      Nat.pow_right_injective le_rfl h3
    have h5 : n.factorization 2 = E := Nat.pow_right_injective le_rfl h2
    rw [← h5, hk, Nat.factorization_mul hT0 hk0, Finsupp.add_apply, h4]
  refine ⟨?_, e1⟩
  obtain ⟨u, hu, ho⟩ := zsig_two hE
  have huT := dvd_T hv.1 (by omega) hk hkd (by omega) hu ho (hppd u hu ho)
  have ne2 : ∀ {u : ℕ} {m : ℕ}, 1 ≤ m → orderOf (2 : ZMod u) = m → u ≠ 2 := by
    rintro _ m hm h rfl
    have h1 : (2 : ZMod 2) ^ m = 1 := by rw [← h]; exact pow_orderOf_eq_one _
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)] at h1
    exact absurd h1 (by decide)
  have hinn : u ∣ inndiagOrder d' := by rw [← diag_mul d' hv]; exact huT.mul_right _
  have h3 := table_ord d' hv hc ht hu (ne2 (by omega) ho) hinn
  obtain ⟨t1, t2, t3⟩ := top_ge_two d' hv hc
  rw [ho] at h3
  have h4 : E ≤ topOne d' := h3.elim (Nat.le_of_dvd (by omega)) (by omega)
  obtain ⟨w, hw, hwo⟩ := zsig_two (hE.trans h4)
  have h5 := table_dvd' d' hv hc ht hw (.inl rfl) hwo
  have h6 := hord w hw (ne2 (by omega) hwo) (hk ▸ h5.mul_right k)
  rw [hwo] at h6
  exact le_antisymm (Nat.le_of_dvd (by omega) h6) h4

theorem lt_two_pow_mul (a : ℕ) : a < 2 ^ a := Nat.lt_two_pow_self

/-- `a (h₁ - N) = v₂(k)`: the table of 6.1. -/
theorem table_61 {k E : ℕ} {d' : LieTypeIndex} (hv : d'.InStandardRange)
    (hc : d'.characteristic = 2) (ht : d' ≠ .tits) (hk0 : k ≠ 0) (hkd : k ∣ lieOut d')
    (h1 : d'.fieldExponent * (topIndex d').1 = E)
    (h2 : d'.fieldExponent * lieN d' + k.factorization 2 = E) :
    k.factorization 2 = 0 ∧ ((∃ q, q.p = 2 ∧ (d' = .A 2 q ∨ d' = .twistedA 3 q ∨ d' = .twistedA 4 q ∨
      d' = .B 2 q ∨ d' = .G2 q ∨ d' = .trialityD4 q)) ∨ ∃ m, 1 ≤ m ∧ d' = .reeF4 m) := by
  have hle : 2 ^ k.factorization 2 ≤ lieOut d' :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.ordProj_dvd _ 2)).trans
      (Nat.le_of_dvd (lieOut_pos _) hkd)
  obtain ⟨v, hv0⟩ : ∃ v, v = k.factorization 2 := ⟨_, rfl⟩
  rw [← hv0] at h2 hle ⊢
  rw [LieTypeIndex.inStandardRange_iff] at hv
  cases d' <;> simp only [topIndex, lieN, lieOut, diagNumber, fieldNumber, graphNumber,
    LieTypeIndex.fieldExponent, LieTypeIndex.characteristic] at hc hv h1 h2 hle
  case A n q =>
    have hf := q.exponent_pos
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · omega
      · exfalso
        rw [if_pos rfl] at hle
        have h3 : Nat.gcd (1 + 1) (q.card - 1) = 1 := by
          have := Nat.mod_eq_zero_of_dvd (two_dvd_card hc)
          have := TD.two_le_card q
          exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
        rw [h3] at hle
        have h4 : v = q.exponent := by omega
        rw [h4] at hle
        have := lt_two_pow_mul q.exponent
        omega
      · exact ⟨by omega, .inl ⟨q, hc, .inl rfl⟩⟩
    · exfalso
      have h3 : n + 1 < n * (n + 1) / 2 := by
        have : 3 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ h
        omega
      have := Nat.mul_lt_mul_of_pos_left h3 hf
      omega
  case twistedA n q =>
    have hf := q.exponent_pos
    rcases Nat.lt_or_ge n 5 with h | h
    · have hn2 := hv.1
      interval_cases n
      · exfalso
        norm_num at h1 h2
        have h3 : Nat.gcd (2 + 1) (q.card + 1) ≤ 3 := Nat.gcd_le_left _ (by norm_num)
        have h4 : v = 3 * q.exponent := by omega
        rw [mul_one] at hle
        replace hle := hle.trans (Nat.mul_le_mul_right _ h3)
        rw [h4, pow_mul] at hle
        have h6 : ∀ a, 1 ≤ a → 6 * a < 8 ^ a := by
          intro a ha
          induction a, ha using Nat.le_induction with
          | base => norm_num
          | succ a ha ih => rw [pow_succ]; omega
        have := h6 _ hf
        norm_num at hle
        omega
      · norm_num at h1 h2
        exact ⟨by omega, .inl ⟨q, hc, .inr (.inl rfl)⟩⟩
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)] at h1
        norm_num at h1 h2
        exact ⟨by omega, .inl ⟨q, hc, .inr (.inr (.inl rfl))⟩⟩
    · exfalso
      rw [if_neg (by omega), if_neg (by omega)] at h1
      have h3 : 5 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ h
      split_ifs at h1
      · have h4 : 2 * n + 2 < n * (n + 1) / 2 := by omega
        have := Nat.mul_lt_mul_of_pos_left h4 hf
        simp only at h1
        omega
      · have h4 : 2 * n < n * (n + 1) / 2 := by omega
        have := Nat.mul_lt_mul_of_pos_left h4 hf
        simp only at h1
        omega
  case B n q =>
    have hf := q.exponent_pos
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      norm_num at h1 h2
      exact ⟨by omega, .inl ⟨q, hc, .inr (.inr (.inr (.inl rfl)))⟩⟩
    · exfalso
      have h4 : 2 * n < n ^ 2 := by nlinarith
      have := Nat.mul_lt_mul_of_pos_left h4 hf
      omega
  case C n q => exact absurd hc hv.2
  case D n q =>
    exfalso
    have hf := q.exponent_pos
    have h4 : 2 * n - 2 < n * (n - 1) := by
      have : 4 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hv
      omega
    have := Nat.mul_lt_mul_of_pos_left h4 hf
    omega
  case twistedD n q =>
    exfalso
    have hf := q.exponent_pos
    have h4 : 2 * n < n * (n - 1) := by
      have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have := Nat.mul_lt_mul_of_pos_left h4 hf
    omega
  case G2 q => exact ⟨by omega, .inl ⟨q, hc, .inr (.inr (.inr (.inr (.inl rfl))))⟩⟩
  case trialityD4 q => exact ⟨by omega, .inl ⟨q, hc, .inr (.inr (.inr (.inr (.inr rfl))))⟩⟩
  case suzuki m =>
    exfalso
    have h4 : v = (2 * m + 1) * 2 := by omega
    rw [h4, pow_mul] at hle
    have := lt_two_pow_mul (2 * m + 1)
    have : 2 ^ (2 * m + 1) ≤ (2 ^ (2 * m + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  case reeG2 m => exact absurd hc (by norm_num)
  case reeF4 m => exact ⟨by omega, .inr ⟨m, hv, rfl⟩⟩
  case tits => exact absurd rfl ht
  all_goals
    exfalso
    rename_i q
    have hf := q.exponent_pos
    omega

theorem prodA (b : ℕ) : ∏ i ∈ Icc 2 (2 + 1), (b ^ i - 1) = (b ^ 2 - 1) * (b ^ 3 - 1) := by
  rw [show Icc 2 (2 + 1) = {2, 3} by decide, prod_pair (by norm_num)]

theorem prodU3 (b : ℕ) : ∏ i ∈ Icc 2 (3 + 1), twistedFactor b i =
    (b ^ 2 - 1) * (b ^ 3 + 1) * (b ^ 4 - 1) := by
  rw [prod_Icc_succ_top (by norm_num), show Icc 2 3 = {2, 3} by decide, prod_pair (by norm_num)]
  simp [twistedFactor, show Even 4 by decide, show ¬ Even 3 by decide]

theorem prodB (b : ℕ) : ∏ i ∈ Icc 1 2, (b ^ (2 * i) - 1) = (b ^ 2 - 1) * (b ^ 4 - 1) := by
  rw [show Icc 1 2 = {1, 2} by decide, prod_pair (by norm_num)]

/-- The orders of the candidates, `b = 2^a`. `|T| D`, `D ≤ 3`. -/
theorem cand {q : PrimePower} (hp : q.p = 2) {b : ℕ} (hb : q.card = b) :
    (∃ D ≤ 3, lieOrder (.A 2 q) * D = b ^ 3 * ((b ^ 2 - 1) * (b ^ 3 - 1))) ∧
    lieOrder (.twistedA 3 q) * 1 = b ^ 6 * ((b ^ 2 - 1) * (b ^ 3 + 1) * (b ^ 4 - 1)) ∧
    lieOrder (.B 2 q) * 1 = b ^ 4 * ((b ^ 2 - 1) * (b ^ 4 - 1)) ∧
    lieOrder (.G2 q) * 1 = b ^ 6 * ((b ^ 2 - 1) * (b ^ 6 - 1)) ∧
    lieOrder (.trialityD4 q) * 1 = b ^ 12 * ((b ^ 8 + b ^ 4 + 1) * (b ^ 6 - 1) * (b ^ 2 - 1)) := by
  subst hb
  have h2 := Nat.mod_eq_zero_of_dvd (two_dvd_card hp)
  have h1 := TD.two_le_card q
  refine ⟨⟨Nat.gcd 3 (q.card - 1), Nat.gcd_le_left _ (by norm_num), ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hs : (LieTypeIndex.A 2 q).InStandardRange := by
      rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega
    have := TD.order_mul_diag _ hs
    rw [inndiagOrder, prodA] at this
    exact this
  · have h3 : diagNumber (.twistedA 3 q) = 1 := by
      change Nat.gcd 4 (q.card + 1) = 1
      exact Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    rw [order_eq h3, mul_one, inndiagOrder, prodU3]
  · have h3 : diagNumber (.B 2 q) = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    rw [order_eq h3, mul_one, inndiagOrder, prodB, show 2 ^ 2 = 4 from rfl]
  · rw [order_eq rfl, mul_one, inndiagOrder]
  · rw [order_eq rfl, mul_one, inndiagOrder]

/-- `2A_4` has a prime with `ord(2) = 4a`. -/
theorem no_2A4 {n k E : ℕ} (hE : 8 ≤ E) {q : PrimePower} (hp : q.p = 2)
    (hord : ∀ u : ℕ, u.Prime → u ≠ 2 → u ∣ n → orderOf (2 : ZMod u) ∣ E)
    (hk : n = lieOrder (.twistedA 4 q) * k) (h1 : q.exponent * 10 = E) (h3 : 2 ≤ q.exponent) :
    False := by
  obtain ⟨u, hu, ho⟩ := zsig_eight (m := 4 * q.exponent) (by omega)
  have h5 : 5 < u := by
    by_contra h
    have : u ∣ 2 ^ (4 * q.exponent) - 1 := ho ▸ dvd_of_ord u
    haveI := Fact.mk hu
    by_cases h2 : (2 : ZMod u) = 0
    · rw [h2] at ho
      have h4 : (0 : ZMod u) ^ (4 * q.exponent) = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
      rw [zero_pow (by omega)] at h4
      exact zero_ne_one h4
    · have := Nat.le_of_dvd (by have := hu.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h2)
      omega
  have hs : (LieTypeIndex.twistedA 4 q).InStandardRange := by
    rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega
  have h6 : u ∣ inndiagOrder (.twistedA 4 q) := by
    refine Dvd.dvd.mul_left (Dvd.dvd.trans ?_ (dvd_prod_of_mem (twistedFactor q.card)
      (show 4 ∈ Icc 2 (4 + 1) by decide))) _
    rw [twistedFactor, if_pos (by decide), card_eq_two_pow hp, ← pow_mul, mul_comm]
    exact ho ▸ dvd_of_ord u
  rw [← TD.order_mul_diag _ hs] at h6
  have h7 : u ∣ lieOrder (.twistedA 4 q) := by
    refine (hu.dvd_mul.1 h6).resolve_right fun h ↦ ?_
    have := Nat.le_of_dvd (by norm_num) (h.trans (Nat.gcd_dvd_left (4 + 1) _))
    omega
  have h8 := hord u hu (by omega) (hk ▸ h7.mul_right k)
  rw [ho, ← h1] at h8
  obtain ⟨c, hc⟩ := h8
  have : q.exponent * 10 = q.exponent * (4 * c) := by rw [hc]; ring
  have := Nat.eq_of_mul_eq_mul_left q.exponent_pos this
  omega

end Kourovka.Blueprint.TB4
