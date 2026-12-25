import KourovkaLean.TrackB.IV.Four
import KourovkaLean.TrackB.IV.LGen
import KourovkaLean.Blueprint.LinksOdd

/-!
# Part IV, sections 3 to 5: `IV_345`

`IV_345_count` is not used. By 1.4 (b) the index `k` of the simple normal subgroup `T` is at most 3
(4 for `Sp(4,q)`), and for `PSL(3,q)`, `PSU(3,q)` the 2-elements (Steinberg) and the `π`-elements
exclude 3. No simple group has order `|S|/k` for the other `k > 1`.
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ### The orders, `q = x = 2^f` -/

def oA (x : ℕ) : ℕ := x ^ 3 * ((x ^ 2 - 1) * (x ^ 3 - 1)) / Nat.gcd 3 (x - 1)
def oU (x : ℕ) : ℕ := x ^ 3 * ((x ^ 2 - 1) * (x ^ 3 + 1)) / Nat.gcd 3 (x + 1)
def oB (x : ℕ) : ℕ := x ^ 4 * ((x ^ 2 - 1) * (x ^ 4 - 1))

theorem n345 {d : LieTypeIndex} (hd : InIVcl d) (h4 : ∀ q, d = .A 2 q → q.card ≠ 4) :
    ∃ f, (∃ q, q.p = 2 ∧ q.exponent = f ∧ d = .A 2 q ∧ 3 ≤ f ∧ lieOrder d = oA (2 ^ f)) ∨
      (∃ q, q.p = 2 ∧ q.exponent = f ∧ d = .twistedA 2 q ∧ 2 ≤ f ∧ lieOrder d = oU (2 ^ f)) ∨
      ∃ q, q.p = 2 ∧ q.exponent = f ∧ d = .B 2 q ∧ 2 ≤ f ∧ lieOrder d = oB (2 ^ f) := by
  cases d <;> simp only [InIVcl] at hd
  case A n q =>
    obtain ⟨rfl, hp, h⟩ := hd
    have hc := card_eq_two_pow hp
    rw [hc] at h
    have h2 : 2 ≤ q.exponent := (Nat.pow_le_pow_iff_right (a := 2) (n := 2) (by norm_num)).1 h
    have h3 : q.exponent ≠ 2 := by
      intro h'; apply h4 q rfl; rw [hc, h']; rfl
    refine ⟨q.exponent, .inl ⟨q, hp, rfl, rfl, by omega, ?_⟩⟩
    rw [lieOrder, inndiagOrder, prodA, diagNumber, hc]; rfl
  case twistedA n q =>
    obtain ⟨rfl, hp, h⟩ := hd
    have hc := card_eq_two_pow hp
    rw [hc] at h
    have h2 : 2 ≤ q.exponent := (Nat.pow_le_pow_iff_right (a := 2) (n := 2) (by norm_num)).1 h
    refine ⟨q.exponent, .inr (.inl ⟨q, hp, rfl, rfl, h2, ?_⟩)⟩
    rw [lieOrder, inndiagOrder, show Icc 2 (2 + 1) = {2, 3} by decide, prod_pair (by norm_num),
      diagNumber, hc]
    simp [twistedFactor, oU, show ¬ Even 3 by decide]
  case B n q =>
    obtain ⟨rfl, hp, h⟩ := hd
    have hc := card_eq_two_pow hp
    rw [hc] at h
    have h2 : 2 ≤ q.exponent := (Nat.pow_le_pow_iff_right (a := 2) (n := 2) (by norm_num)).1 h
    refine ⟨q.exponent, .inr (.inr ⟨q, hp, rfl, rfl, h2, ?_⟩)⟩
    have h1 : diagNumber (.B 2 q) = 1 := by
      have h2 := Nat.mod_eq_zero_of_dvd (two_dvd_card hp)
      have h3 := TD.two_le_card q
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    rw [order_eq h1, inndiagOrder, prodB, hc]; rfl

/-! ### Alternating and sporadic groups -/

theorem fact_cube {M : ℕ} (hM : 12 ≤ M) : 2 ^ (8 * M) ≤ (M + 1).factorial ^ 3 := by
  induction M, hM using Nat.le_induction with
  | base => decide +kernel
  | succ M hM ih =>
    rw [Nat.factorial_succ, mul_pow, show 8 * (M + 1) = 8 + 8 * M by ring, pow_add]
    exact Nat.mul_le_mul ((by norm_num : 2 ^ 8 ≤ 7 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)) ih

theorem small_alt : ∀ m < 16, ∀ n ∈ [oA (2 ^ 3), oU (2 ^ 2), oU (2 ^ 3), oB (2 ^ 2)],
    n ≠ m.factorial ∧ n ≠ 360 * 4 := by decide +kernel

/-- `n ≠ m!`, for `n³ < 2^{8M}`, `|n|_2 = 2^M`. -/
theorem alt_345 {n M m : ℕ} (h2 : rPart 2 n = 2 ^ M) (hM : 12 ≤ M) (hn : n ^ 3 < 2 ^ (8 * M))
    (h : n = m.factorial) : False := by
  have hv := legendre Nat.prime_two m
  have h1 : n.factorization 2 = M := Nat.pow_right_injective le_rfl h2
  rw [← h, h1] at hv
  have h3 : (M + 1).factorial ≤ n := by rw [h]; exact Nat.factorial_le (by omega)
  have := (fact_cube hM).trans (Nat.pow_le_pow_left h3 3)
  omega

theorem spor_345 : ∀ s : SporadicName, ¬ 2 ^ 48 ∣ sporadicOrder s * 2 ∧ ∀ f < 17, 2 ≤ f →
    sporadicOrder s * 2 ≠ oA (2 ^ f) ∧ sporadicOrder s * 2 ≠ oU (2 ^ f) ∧
      sporadicOrder s * 2 ≠ oB (2 ^ f) := by
  intro s
  cases s <;> decide +kernel

theorem tits_345 : ¬ 2 ^ 48 ∣ 17971200 * 2 ∧ ∀ f < 17, 2 ≤ f →
    17971200 * 2 ≠ oA (2 ^ f) ∧ 17971200 * 2 ≠ oU (2 ^ f) ∧ 17971200 * 2 ≠ oB (2 ^ f) := by
  decide +kernel

/-! ### `Sp(4,q)`, `k = 3`, `T` of characteristic 2 -/

section
variable {x : ℕ} (hx : 2 ≤ x)
include hx

theorem sp_I2 : (x ^ 6 - 1) * (x ^ 12 - 1) <
    (x ^ 4 - 1) * (x ^ 6 + 1) * (x ^ 8 - 1) * 3 := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    2 * t ^ 18 + 72 * t ^ 17 + 1224 * t ^ 16 + 13056 * t ^ 15 + 97917 * t ^ 14 +
      548268 * t ^ 13 + 2375104 * t ^ 12 + 8138304 * t ^ 11 + 22357101 * t ^ 10 +
      49601668 * t ^ 9 + 89070945 * t ^ 8 + 129131664 * t ^ 7 + 149996116 * t ^ 6 +
      137683056 * t ^ 5 + 97658445 * t ^ 4 + 51640680 * t ^ 3 + 19167096 * t ^ 2 +
      4455072 * t ^ 1 + 487890) (by ring)
  positivity

theorem sp_I3 : (x ^ 4 - 1) * (x ^ 12 - 1) * 3 <
    (x ^ 6 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 609 * t ^ 16 + 6432 * t ^ 15 + 47520 * t ^ 14 + 260736 * t ^ 13 +
      1100738 * t ^ 12 + 3654192 * t ^ 11 + 9665040 * t ^ 10 + 20504000 * t ^ 9 +
      34939872 * t ^ 8 + 47654400 * t ^ 7 + 51555839 * t ^ 6 + 43554804 * t ^ 5 +
      28024263 * t ^ 4 + 13201272 * t ^ 3 + 4263768 * t ^ 2 + 835488 * t ^ 1 + 73710) (by ring)
  positivity

theorem sp_I4 : (x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1) * 3 <
    (x ^ 6 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 609 * t ^ 16 + 6432 * t ^ 15 + 47523 * t ^ 14 + 260820 * t ^ 13 +
      1101824 * t ^ 12 + 3662784 * t ^ 11 + 9711510 * t ^ 10 + 20685752 * t ^ 9 +
      35470002 * t ^ 8 + 48825888 * t ^ 7 + 53526821 * t ^ 6 + 46067388 * t ^ 5 +
      30413289 * t ^ 4 + 14844168 * t ^ 3 + 5036139 * t ^ 2 + 1057644 * t ^ 1 + 103194) (by ring)
  positivity

theorem sp_I5 : (x ^ 6 + 1) * (x ^ 4 - 1) * (x ^ 3 + 1) * (x - 1) * 3 <
    (x ^ 6 - 1) * (x ^ 12 - 1) := by
  rw [← Nat.cast_lt (α := ℤ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, cs hx, cs1 hx]
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
  push_cast
  rw [← sub_pos]
  refine lt_of_lt_of_eq (?_ : (0 : ℤ) <
    1 * t ^ 18 + 36 * t ^ 17 + 612 * t ^ 16 + 6528 * t ^ 15 + 48957 * t ^ 14 + 274095 * t ^ 13 +
      1187081 * t ^ 12 + 4065645 * t ^ 11 + 11160540 * t ^ 10 + 24733265 * t ^ 9 +
      44344311 * t ^ 8 + 64151238 * t ^ 7 + 74305184 * t ^ 6 + 67953765 * t ^ 5 +
      47971368 * t ^ 4 + 25214805 * t ^ 3 + 9288846 * t ^ 2 + 2139183 * t ^ 1 + 231660) (by ring)
  positivity
end

theorem top_le (d : LieTypeIndex) (hd : d.InStandardRange) : (topIndex d).1 ≤ 2 * lieN d := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d <;> simp only [topIndex, lieN] <;> simp only at hd
  case A n q =>
    have h1 : 1 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hd.1
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    omega
  case twistedA n q =>
    have h1 : 2 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hd.1
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    split_ifs <;> simp only <;> omega
  case B n q => have := hd.1; nlinarith
  case C n q => have := hd.1; nlinarith
  case D n q =>
    have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  case twistedD n q =>
    have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  all_goals norm_num

/-- `T` of characteristic 2. -/
theorem char2_345 {d d' : LieTypeIndex} (hd : InIVcl d) (h4 : ∀ q, d = .A 2 q → q.card ≠ 4)
    (hv : d.Valid) (hv' : d'.Valid) (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits) {k : ℕ}
    (hk : lieOrder d = lieOrder d' * k) (hkd : k ∣ lieOut d')
    (hk2 : k = 2 ∨ ((∃ q, d = .B 2 q) ∧ (k = 3 ∨ k = 4))) : False := by
  have hc : d.characteristic = 2 := by
    cases d <;> simp only [InIVcl] at hd <;> exact hd.2.1
  have ht : d ≠ .tits := by rintro rfl; exact hd
  have hk0 : k ≠ 0 := by omega
  have hE : 8 ≤ topOne d ∧ d.fieldExponent * lieN d ≤ topOne d ∧
      (topOne d = d.fieldExponent * lieN d ∨ topOne d = 2 * (d.fieldExponent * lieN d)) ∧
      ((∃ q, d = .B 2 q) → topOne d = d.fieldExponent * lieN d) := by
    obtain ⟨f, ⟨q, -, hf, rfl, h, -⟩ | ⟨q, -, hf, rfl, h, -⟩ | ⟨q, -, hf, rfl, h, -⟩⟩ := n345 hd h4 <;>
      simp only [topOne, topIndex, lieN, LieTypeIndex.fieldExponent, hf] <;> norm_num <;> omega
  obtain ⟨e1, e2, e3, e4⟩ := hE
  have ne2 : ∀ {u : ℕ} {m : ℕ}, 1 ≤ m → orderOf (2 : ZMod u) = m → u ≠ 2 := by
    rintro _ m hm h rfl
    have h1 : (2 : ZMod 2) ^ m = 1 := by rw [← h]; exact pow_orderOf_eq_one _
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)] at h1
    exact absurd h1 (by decide)
  obtain ⟨u, hu, ho⟩ := zsig_eight e1
  have hu2 := ne2 (by omega) ho
  haveI := Fact.mk hu
  have hbig : 9 ≤ u := by
    have h1 : orderOf (2 : ZMod u) ∣ u - 1 := by
      apply ZMod.orderOf_dvd_card_sub_one
      intro h
      exact hu2 (two_of h)
    have := Nat.le_of_dvd (by have := hu.two_le; omega) h1
    omega
  have hun : u ∣ lieOrder d := table_dvd' d hv hc ht hu (.inl rfl) ho
  have huT : u ∣ lieOrder d' := by
    rw [hk] at hun
    refine (hu.dvd_mul.1 hun).resolve_right fun h ↦ ?_
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
    omega
  obtain ⟨t1, t2, t3⟩ := top_ge_two d' hv' hc'
  obtain ⟨s1, s2, s3⟩ := top_ge_two d hv hc
  have h3 := table_ord d' hv' hc' ht' hu hu2 (by rw [← diag_mul d' hv']; exact huT.mul_right _)
  rw [ho] at h3
  have h5 : topOne d ≤ topOne d' := h3.elim (Nat.le_of_dvd (by omega)) (by omega)
  obtain ⟨w, hw, hwo⟩ := zsig_eight (e1.trans h5)
  have hwT := table_dvd' d' hv' hc' ht' hw (.inl rfl) hwo
  have h6 := table_ord d hv hc ht hw (ne2 (by omega) hwo)
    (by rw [← diag_mul d hv, hk]; exact (hwT.mul_right k).mul_right _)
  rw [hwo] at h6
  have h7 : topOne d' ≤ topOne d := h6.elim (Nat.le_of_dvd (by omega)) (by omega)
  have htop : d'.fieldExponent * (topIndex d').1 = topOne d := le_antisymm h7 h5
  -- the 2-parts
  have hn0 : lieOrder d ≠ 0 := (lieOrder_pos' d hv).ne'
  have hT0 : lieOrder d' ≠ 0 := (lieOrder_pos' d' hv').ne'
  have h2 : d'.fieldExponent * lieN d' + k.factorization 2 = d.fieldExponent * lieN d := by
    have g1 := rPart_char d' hv'
    have g2 := rPart_char d hv
    rw [hc'] at g1
    rw [hc] at g2
    have g3 : (lieOrder d').factorization 2 = d'.fieldExponent * lieN d' :=
      Nat.pow_right_injective le_rfl g1
    have g4 : (lieOrder d).factorization 2 = d.fieldExponent * lieN d :=
      Nat.pow_right_injective le_rfl g2
    rw [← g4, hk, Nat.factorization_mul hT0 hk0, Finsupp.add_apply, g3]
  have hv2 : k = 2 ∨ k = 4 → k.factorization 2 ≠ 0 := by
    rintro h h0
    have := Nat.prime_two.factorization_pos_of_dvd hk0 (show 2 ∣ k by omega)
    omega
  rcases e3 with e3 | e3
  · rw [e3] at htop
    obtain ⟨j1, j2⟩ := table_61 hv'.1 hc' ht' hk0 hkd htop h2
    have hk3 : (∃ q, d = .B 2 q) ∧ k = 3 := by
      rcases hk2 with h | ⟨hb, h | h⟩
      · exact (hv2 (.inl h) j1).elim
      · exact ⟨hb, h⟩
      · exact (hv2 (.inr h) j1).elim
    obtain ⟨⟨q, rfl⟩, rfl⟩ := hk3
    obtain ⟨f, ⟨q', -, hf, h, -⟩ | ⟨q', -, hf, h, -⟩ | ⟨q', hp', hf, h, hf2, hord⟩⟩ := n345 hd h4
    · cases h
    · cases h
    cases h
    have hN : LieTypeIndex.fieldExponent (.B 2 q) * lieN (.B 2 q) = f * 4 := by
      simp only [lieN, LieTypeIndex.fieldExponent, hf]; norm_num
    rw [hN] at htop
    rw [hord, oB] at hk
    have pe : ∀ {a b c e y : ℕ}, y = 2 ^ c → a * b = c * e → (2 ^ a) ^ b = y ^ e := by
      intro a b c e y h1 h2; rw [h1, ← pow_mul, ← pow_mul, h2]
    have y2 : ∀ {t}, 1 ≤ t → 2 ≤ 2 ^ t := fun h ↦ Nat.le_self_pow (by omega) 2
    rcases j2 with ⟨q1, hq1, hT⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨⟨D, hD, cA⟩, cU, cB, cG, cD⟩ := cand hq1 (card_eq_two_pow hq1)
      have hf1 := q1.exponent_pos
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [topIndex, LieTypeIndex.fieldExponent] at htop
      · norm_num at htop
        obtain ⟨t, ht⟩ : ∃ t, f = 3 * t := ⟨f / 3, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ t := ⟨_, rfl⟩
        have hy2 : 2 ≤ y := hy ▸ y2 (by omega)
        have ea : q1.exponent = 4 * t := by omega
        rw [pe (b := 3) (e := 12) hy (by rw [ea]; ring), pe (b := 2) (e := 8) hy (by rw [ea]; ring)] at cA
        rw [pe (b := 4) (e := 12) hy (by rw [ht]; ring), pe (b := 2) (e := 6) hy (by rw [ht]; ring)] at hk
        refine fin_lt hk.symm.symm cA hD le_rfl ?_
        refine mul_lt' (by positivity) (Nat.mul_lt_mul_of_pos_right ?_ ?_)
        · have := Nat.pow_lt_pow_right (show 1 < y by omega) (show 6 < 8 by norm_num)
          have := Nat.one_le_pow 6 y (by omega)
          omega
        · have := Nat.one_lt_pow (show 12 ≠ 0 by norm_num) (show 1 < y by omega)
          omega
      · norm_num at htop
        obtain ⟨t, ht⟩ : ∃ t, f = 3 * t := ⟨f / 3, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ t := ⟨_, rfl⟩
        have hy2 : 2 ≤ y := hy ▸ y2 (by omega)
        have ea : q1.exponent = 2 * t := by omega
        rw [pe (b := 6) (e := 12) hy (by rw [ea]; ring), pe (b := 2) (e := 4) hy (by rw [ea]; ring),
          pe (b := 3) (e := 6) hy (by rw [ea]; ring), pe (b := 4) (e := 8) hy (by rw [ea]; ring),
          mul_one] at cU
        rw [pe (b := 4) (e := 12) hy (by rw [ht]; ring), pe (b := 2) (e := 6) hy (by rw [ht]; ring),
          cU, mul_assoc] at hk
        exact absurd (Nat.eq_of_mul_eq_mul_left (by positivity) hk) (sp_I2 hy2).ne
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)] at htop
        norm_num at htop
        refine no_2A4 (E := q1.exponent * 10) (by omega) hq1 (fun u hu hu2 h ↦ ?_)
          (n := lieOrder (.twistedA 4 q1) * 3) rfl rfl (by omega)
        rw [← hk] at h
        have hn2 : ¬ u ∣ (2 ^ f) ^ 4 := fun h ↦ hu2 ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1
          (hu.dvd_of_dvd_pow (hu.dvd_of_dvd_pow h)))
        rw [htop]
        rcases hu.dvd_mul.1 ((hu.dvd_mul.1 h).resolve_left hn2) with h1 | h1
        · exact (tab_minus h1).trans (Nat.mul_dvd_mul_left _ (by norm_num))
        · exact tab_minus h1
      · have ea : q1.exponent = f := by omega
        rw [ea, mul_one] at cB
        rw [cB] at hk
        have : 0 < (2 ^ f) ^ 4 * (((2 ^ f) ^ 2 - 1) * ((2 ^ f) ^ 4 - 1)) := by
          rw [← cB]; exact Nat.pos_of_ne_zero hT0
        omega
      · obtain ⟨t, ht⟩ : ∃ t, f = 3 * t := ⟨f / 3, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ t := ⟨_, rfl⟩
        have hy2 : 2 ≤ y := hy ▸ y2 (by omega)
        have ea : q1.exponent = 2 * t := by omega
        rw [pe (b := 6) (e := 12) hy (by rw [ea]; ring), pe (b := 2) (e := 4) hy (by rw [ea]; ring),
          mul_one] at cG
        rw [pe (b := 4) (e := 12) hy (by rw [ht]; ring), pe (b := 2) (e := 6) hy (by rw [ht]; ring),
          cG, mul_assoc] at hk
        exact absurd (Nat.eq_of_mul_eq_mul_left (by positivity) hk) (sp_I3 hy2).ne'
      · obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ q1.exponent := ⟨_, rfl⟩
        have hy2 : 2 ≤ y := hy ▸ y2 (by omega)
        have ea : f = 3 * q1.exponent := by omega
        rw [← hy, mul_one] at cD
        rw [pe (b := 4) (e := 12) hy (by rw [ea]; ring), pe (b := 2) (e := 6) hy (by rw [ea]; ring),
          cD, mul_assoc] at hk
        exact absurd (Nat.eq_of_mul_eq_mul_left (by positivity) hk) (sp_I4 hy2).ne'
    · simp only [topIndex, LieTypeIndex.fieldExponent] at htop
      obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (2 * m + 1) := ⟨_, rfl⟩
      have hy2 : 2 ≤ y := hy ▸ y2 (by omega)
      have ea : f = 3 * (2 * m + 1) := by omega
      have cF : lieOrder (.reeF4 m) = y ^ 12 * ((y ^ 6 + 1) * (y ^ 4 - 1) * (y ^ 3 + 1) * (y - 1)) := by
        rw [order_eq rfl, inndiagOrder, ← hy]
      rw [pe (b := 4) (e := 12) hy (by rw [ea]; ring), pe (b := 2) (e := 6) hy (by rw [ea]; ring),
        cF, mul_assoc] at hk
      exact absurd (Nat.eq_of_mul_eq_mul_left (by positivity) hk) (sp_I5 hy2).ne'
  · -- `PSU(3,q)`
    have hB : ¬ ∃ q, d = .B 2 q := fun h ↦ by have := e4 h; omega
    have hk2' : k = 2 := hk2.resolve_right fun h ↦ hB h.1
    have h8 := Nat.mul_le_mul_left d'.fieldExponent (top_le d' hv'.1)
    rw [htop, e3] at h8
    have h9 := hv2 (.inl hk2')
    have h10 : d'.fieldExponent * (2 * lieN d') = 2 * (d'.fieldExponent * lieN d') := by ring
    omega

/-! ### Odd characteristic -/

theorem small_primes {s n : ℕ} (hs : s.Prime) (h2 : s ≠ 2)
    (hn : n ∈ [8241408, 31200, 2757888]) (h : s ∣ n) : s ∈ [3, 5, 7, 13, 19, 73] := by
  have h1 : s ∣ 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 * 13 * 19 * 73 := by
    refine h.trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have pp : ∀ {p}, p.Prime → s ∣ p → s = p := fun hp h ↦ (Nat.prime_dvd_prime_iff_eq hs hp).1 h
  rcases hs.dvd_mul.1 h1 with h1 | h1
  · rcases hs.dvd_mul.1 h1 with h1 | h1
    · rcases hs.dvd_mul.1 h1 with h1 | h1
      · rcases hs.dvd_mul.1 h1 with h1 | h1
        · rcases hs.dvd_mul.1 h1 with h1 | h1
          · rcases hs.dvd_mul.1 h1 with h1 | h1
            · exact absurd (pp Nat.prime_two (hs.dvd_of_dvd_pow h1)) h2
            · simp [pp Nat.prime_three (hs.dvd_of_dvd_pow h1)]
          · simp [pp (by norm_num) (hs.dvd_of_dvd_pow h1)]
        · simp [pp (by norm_num) (hs.dvd_of_dvd_pow h1)]
      · simp [pp (by norm_num) h1]
    · simp [pp (by norm_num) h1]
  · simp [pp (by norm_num) h1]

/-- The check for one power `s^e` that is the exact `s`-part of `n`. -/
def SChk (s n e : ℕ) : Prop :=
  (1 ≤ e ∧ s ^ e ∣ n ∧ ¬ s ^ (e + 1) ∣ n) → e ≠ 3 ∧
    (s ^ e) ^ (1 * (1 + 1) / 2) * (∏ i ∈ Icc 2 (1 + 1), ((s ^ e) ^ i - 1)) /
        Nat.gcd (1 + 1) (s ^ e - 1) ≠ n ∧
      (e = 4 → (s ^ 1) ^ 2 ^ 2 * (∏ i ∈ Icc 1 2, ((s ^ 1) ^ (2 * i) - 1)) / Nat.gcd 2 (s ^ 1 - 1) ≠ n)

instance (s n e : ℕ) : Decidable (SChk s n e) := by unfold SChk; infer_instance

theorem small_val : ∀ s ∈ [3, 5, 7, 13, 19, 73], ∀ n ∈ [8241408, 31200, 2757888],
    ∀ e < 5, SChk s n e := by decide +kernel

theorem small_five : ∀ s ∈ [3, 5, 7, 13, 19, 73], ∀ n ∈ [8241408, 31200, 2757888],
    ¬ s ^ 5 ∣ n := by decide +kernel

theorem small_odd {d' : LieTypeIndex} (hv : d'.Valid) (hc : d'.characteristic ≠ 2) {n : ℕ}
    (hn : n ∈ [8241408, 31200, 2757888]) (h : lieOrder d' = n) : False := by
  have hs := d'.characteristic_prime
  have h1 := rPart_char d' hv
  have hN := lieN_pos' d' hv.1
  have ha := exp_pos d'
  rw [h] at h1
  obtain ⟨e, he⟩ : ∃ e, e = d'.fieldExponent * lieN d' := ⟨_, rfl⟩
  have he1 : 1 ≤ e := he ▸ Nat.mul_pos ha hN
  rw [← he] at h1
  have hn0 : n ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have hf : n.factorization d'.characteristic = e := Nat.pow_right_injective hs.two_le h1
  have d1 : d'.characteristic ^ e ∣ n := by rw [← hf]; exact Nat.ordProj_dvd _ _
  have d2 : ¬ d'.characteristic ^ (e + 1) ∣ n := by
    intro h2
    have := (hs.pow_dvd_iff_le_factorization hn0).1 h2
    omega
  have hsm := small_primes hs hc hn ((dvd_pow_self _ (by omega)).trans d1)
  have g2 := small_five _ hsm n hn
  have he5 : e < 5 := by
    by_contra h2
    exact g2 ((pow_dvd_pow _ (not_lt.1 h2)).trans d1)
  obtain ⟨b1, b2, b3⟩ := small_val _ hsm n hn e he5 ⟨he1, d1, d2⟩
  have hin := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hin
  have crd : ∀ q : PrimePower, q.card = q.p ^ q.exponent := fun q ↦ q.card_def
  cases d' <;> simp only [lieN, LieTypeIndex.fieldExponent, LieTypeIndex.characteristic] at he hin hc b1 b2 b3
  case A n q =>
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hn2 : n < 3 := by
      by_contra h3
      have h4 : 3 * 4 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h5 : 1 * 6 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul ha (by omega)
      omega
    have hn1 := hin.1
    interval_cases n
    · norm_num at he
      rw [he] at b2
      apply b2
      rw [← h, lieOrder, inndiagOrder, diagNumber, crd]
    · norm_num at he; omega
  case twistedA n q =>
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hn2 : n < 3 := by
      by_contra h3
      have h4 : 3 * 4 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h5 : 1 * 6 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul ha (by omega)
      omega
    have hn1 := hin.1
    interval_cases n
    norm_num at he; omega
  case B n q =>
    have hn2 : n < 3 := by
      by_contra h3
      have h4 : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h5 : 1 * 9 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul ha (by omega)
      omega
    have hn1 := hin.1
    interval_cases n
    norm_num at he
    have he4 : q.exponent = 1 := by omega
    refine b3 (by omega) ?_
    rw [← h, lieOrder, inndiagOrder, diagNumber, crd, he4]
  case C n q =>
    have h4 : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hin.1 2
    have h5 : 1 * 9 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul ha (by omega)
    omega
  case D n q =>
    have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hin (by omega)
    have h5 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul ha h4
    omega
  case twistedD n q =>
    have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hin (by omega)
    have h5 : 1 * 12 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul ha h4
    omega
  all_goals first | exact hc rfl | (simp only [LieTypeIndex.fieldExponent] at ha; omega)

/-- `|S|_r ≤ (q + 1)²`. -/
theorem odd_345 {d : LieTypeIndex} (hd : InIVcl d) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    rPart r (lieOrder d) ≤ (2 ^ d.fieldExponent + 1) ^ 2 := by
  haveI := Fact.mk hr
  have hiv := iv_m d (.inl hd)
  cases d <;> simp only [InIVcl] at hd
  case A n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, e4, e5⟩ := data_A ha ho
    rw [e1] at hiv
    have hm0 : m ≠ 0 := by have := hiv.1; omega
    have ha0 : 0 < a := by omega
    change _ ≤ (2 ^ q.exponent + 1) ^ 2
    have hle : m ≤ a ^ 2 + 3 * a + 3 := Nat.le_of_dvd (by positivity) ⟨D, e2.symm⟩
    have b1 : (a + 1 + 1) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    rw [← haf, b1, e5, mul_assoc, rp_odd' hr hr2 haf (by positivity)]
    refine (rp_max hr (by positivity) hm0 fun h ↦ ?_).trans (max_le ?_ ((rPart_le hm0).trans (by omega)))
    · have hc : r ∣ a ^ 2 + 3 * a + 3 := e2 ▸ h.2.mul_right _
      rcases hr.dvd_mul.1 h.1 with h1 | h1
      · exact e3 (ac (dvd_pow' hr h1) hc ▸ h.2)
      · exact bc h1 hc
    · refine (rp_max hr (by positivity) (by positivity) fun h ↦ hr2 (ab (dvd_pow' hr h.1) h.2)).trans
        (max_le ((rPart_le (by positivity)).trans (by omega)) ((rPart_le (by positivity)).trans ?_))
      nlinarith
  case twistedA n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, e5⟩ := data_2A ha (by omega)
    rw [e1] at hiv
    have hm0 : m ≠ 0 := by have := hiv.1; omega
    have ha0 : 0 < a := by omega
    change _ ≤ (2 ^ q.exponent + 1) ^ 2
    have hle : m ≤ a ^ 2 + a + 1 := Nat.le_of_dvd (by positivity) ⟨D, e2.symm⟩
    have b1 : (a + 1 + 1) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    have b2 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    rw [← haf, b1, e5, mul_assoc, rp_odd' hr hr2 haf (by positivity)]
    refine (rp_max hr (by positivity) hm0 fun h ↦ ?_).trans (max_le ?_ ((rPart_le hm0).trans (by omega)))
    · have hc : r ∣ a ^ 2 + a + 1 := e2 ▸ h.2.mul_right _
      rcases hr.dvd_mul.1 h.1 with h1 | h1
      · exact e3 (be (dvd_pow' hr h1) hc ▸ h.2)
      · exact ae h1 hc
    · refine (rp_max hr (by positivity) (by positivity) fun h ↦ hr2 (ab h.2 (dvd_pow' hr h.1))).trans
        (max_le ((rPart_le (by positivity)).trans b2.le) ((rPart_le (by positivity)).trans ?_))
      nlinarith
  case B n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨e1, e5⟩ := data_B ha ho
    have ha0 : 0 < a := by omega
    change _ ≤ (2 ^ q.exponent + 1) ^ 2
    have b1 : (a + 1 + 1) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    have b2 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    rw [← haf, b1, e5, mul_assoc, rp_odd' hr hr2 haf (by positivity)]
    refine (rp_max hr (by positivity) (by positivity) fun h ↦ ?_).trans
      (max_le ((rp_ab hr hr2 ha0).trans b2.le) ((rPart_le (by positivity)).trans (by omega)))
    rcases hr.dvd_mul.1 h.1 with h1 | h1
    · exact hr2 (ag (dvd_pow' hr h1) h.2)
    · exact hr2 (bg (dvd_pow' hr h1) h.2)

theorem rpow_of_pow {n r a b M : ℕ} (hr : r.Prime) (ha : 0 < a) (h : rPart r n ^ a ≤ 2 ^ b)
    (hj : 145 * b < 100 * (a * M)) : (rPart r n : ℝ) ^ (1.45 : ℝ) < 2 ^ M := by
  have h0 : (0 : ℝ) < rPart r n := by exact_mod_cast (rPart_pos hr n)
  have h1 : (rPart r n : ℝ) ^ a ≤ (2 : ℝ) ^ b := by exact_mod_cast h
  have h2 : Real.logb 2 (rPart r n) ≤ b / a := by
    rw [le_div_iff₀ (by exact_mod_cast ha), mul_comm, ← Real.logb_pow]
    calc Real.logb 2 ((rPart r n : ℝ) ^ a) ≤ Real.logb 2 ((2 : ℝ) ^ b) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = b := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have h3 : (rPart r n : ℝ) = (2 : ℝ) ^ Real.logb 2 (rPart r n) :=
    (Real.rpow_logb (by norm_num) (by norm_num) h0).symm
  rw [h3, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h4 : (145 : ℝ) * b < 100 * (a * M) := by exact_mod_cast hj
  calc Real.logb 2 (rPart r n) * 1.45 ≤ b / a * 1.45 := by nlinarith
    _ < M := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ ha']; nlinarith

theorem q58 {x : ℕ} (hx : 16 ≤ x) : ((x + 1) ^ 2) ^ 29 * 2 ≤ x ^ 60 := by
  have h1 : 16 * (x + 1) ≤ 17 * x := by omega
  have h2 := Nat.pow_le_pow_left h1 58
  rw [mul_pow, mul_pow] at h2
  have h3 : 17 ^ 58 * 2 ≤ 16 ^ 58 * 16 ^ 2 := by norm_num
  have h4 : 16 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
  have h5 : 16 ^ 58 * (((x + 1) ^ 2) ^ 29 * 2) ≤ 16 ^ 58 * x ^ 60 := by
    calc 16 ^ 58 * (((x + 1) ^ 2) ^ 29 * 2) = 16 ^ 58 * (x + 1) ^ 58 * 2 := by rw [← pow_mul]; ring
      _ ≤ 17 ^ 58 * x ^ 58 * 2 := Nat.mul_le_mul_right _ h2
      _ = 17 ^ 58 * 2 * x ^ 58 := by ring
      _ ≤ 16 ^ 58 * 16 ^ 2 * x ^ 58 := Nat.mul_le_mul_right _ h3
      _ ≤ 16 ^ 58 * x ^ 2 * x ^ 58 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

/-- `T` of odd characteristic. -/
theorem oddchar_345 {d d' : LieTypeIndex} (hd : InIVcl d) (h4 : ∀ q, d = .A 2 q → q.card ≠ 4)
    (hv : d.Valid) (hv' : d'.Valid) (hc' : d'.characteristic ≠ 2) {k : ℕ}
    (hk : lieOrder d = lieOrder d' * k) (hkd : k ∣ lieOut d')
    (hk2 : k = 2 ∨ ((∃ q, d = .B 2 q) ∧ (k = 3 ∨ k = 4))) : False := by
  have hc : d.characteristic = 2 := by
    cases d <;> simp only [InIVcl] at hd <;> exact hd.2.1
  have hn0 : lieOrder d ≠ 0 := (lieOrder_pos' d hv).ne'
  have hT0 : lieOrder d' ≠ 0 := (lieOrder_pos' d' hv').ne'
  have h2p := rPart_char d hv
  rw [hc] at h2p
  have hcase : (∃ M, d.fieldExponent * lieN d = M ∧ ∀ r : ℕ, r.Prime → r ≠ 2 →
      (rPart r (lieOrder d) : ℝ) ^ (1.45 : ℝ) < 2 ^ M) ∨
      (k = 2 ∧ lieOrder d' ∈ [8241408, 31200, 2757888]) := by
    obtain ⟨f, ⟨q, -, hf, rfl, h, ho⟩ | ⟨q, -, hf, rfl, h, ho⟩ | ⟨q, -, hf, rfl, h, ho⟩⟩ := n345 hd h4
    · have hkk : k = 2 := hk2.resolve_right (by rintro ⟨⟨q, h⟩, -⟩; cases h)
      rcases Nat.lt_or_ge f 4 with h5 | h5
      · obtain rfl : f = 3 := by omega
        right
        refine ⟨hkk, ?_⟩
        have : oA (2 ^ 3) = 8241408 * 2 := by decide +kernel
        rw [hkk, ho, this] at hk
        rw [← Nat.eq_of_mul_eq_mul_right two_pos hk]; simp
      · left
        refine ⟨f * 3, by simp only [lieN, LieTypeIndex.fieldExponent, hf], fun r hr hr2 ↦ ?_⟩
        have h6 := odd_345 hd hr hr2
        simp only [LieTypeIndex.fieldExponent, hf] at h6
        have h16 : 16 ≤ 2 ^ f := by
          calc 16 = 2 ^ 4 := rfl
            _ ≤ _ := Nat.pow_le_pow_right two_pos h5
        refine rpow_of_pow (a := 29) (b := f * 60 - 1) hr (by norm_num) ?_ (by omega)
        have h7 := (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h6 29)).trans (q58 h16)
        rw [← pow_mul] at h7
        have h8 : 2 ^ (f * 60) = 2 ^ (f * 60 - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [h8] at h7
        exact Nat.le_of_mul_le_mul_right h7 two_pos
    · have hkk : k = 2 := hk2.resolve_right (by rintro ⟨⟨q, h⟩, -⟩; cases h)
      rcases Nat.lt_or_ge f 4 with h5 | h5
      · right
        refine ⟨hkk, ?_⟩
        have h6 : f = 2 ∨ f = 3 := by omega
        rcases h6 with rfl | rfl
        · have : oU (2 ^ 2) = 31200 * 2 := by decide +kernel
          rw [hkk, ho, this] at hk
          rw [← Nat.eq_of_mul_eq_mul_right two_pos hk]; simp
        · have : oU (2 ^ 3) = 2757888 * 2 := by decide +kernel
          rw [hkk, ho, this] at hk
          rw [← Nat.eq_of_mul_eq_mul_right two_pos hk]; simp
      · left
        refine ⟨f * 3, by simp only [lieN, LieTypeIndex.fieldExponent, hf], fun r hr hr2 ↦ ?_⟩
        have h6 := odd_345 hd hr hr2
        simp only [LieTypeIndex.fieldExponent, hf] at h6
        have h16 : 16 ≤ 2 ^ f := by
          calc 16 = 2 ^ 4 := rfl
            _ ≤ _ := Nat.pow_le_pow_right two_pos h5
        refine rpow_of_pow (a := 29) (b := f * 60 - 1) hr (by norm_num) ?_ (by omega)
        have h7 := (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h6 29)).trans (q58 h16)
        rw [← pow_mul] at h7
        have h8 : 2 ^ (f * 60) = 2 ^ (f * 60 - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [h8] at h7
        exact Nat.le_of_mul_le_mul_right h7 two_pos
    · left
      refine ⟨f * 4, by simp only [lieN, LieTypeIndex.fieldExponent, hf]; norm_num, fun r hr hr2 ↦ ?_⟩
      have h6 := odd_345 hd hr hr2
      simp only [LieTypeIndex.fieldExponent, hf] at h6
      have h16 : 4 ≤ 2 ^ f := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ _ := Nat.pow_le_pow_right two_pos h
      refine rpow_of_pow (a := 2) (b := f * 5) hr (by norm_num) ?_ (by omega)
      rw [pow_mul]
      refine (Nat.pow_le_pow_left h6 2).trans ?_
      obtain ⟨z, hz⟩ : ∃ z, 2 ^ f = z + 4 := ⟨2 ^ f - 4, by omega⟩
      rw [hz]
      have : (z + 4) ^ 5 = ((z + 4 + 1) ^ 2) ^ 2 + (z ^ 5 + 19 * z ^ 4 + 140 * z ^ 3 + 490 * z ^ 2 + 780 * z + 399) := by ring
      omega
  rcases hcase with ⟨M, hM, hodd⟩ | ⟨-, h5⟩
  swap
  · exact small_odd hv' hc' h5 rfl
  rw [hM] at h2p
  have hNE : 2 ^ M ≤ rPart 2 (lieOrder d' * lieOut d') := by
    rw [← h2p]
    refine Nat.le_of_dvd (rPart_pos Nat.prime_two _) (pow_dvd_rPart Nat.prime_two
      (mul_ne_zero hT0 (lieOut_pos _).ne') ?_)
    refine (Nat.ordProj_dvd _ 2).trans ?_
    rw [hk]; exact Nat.mul_dvd_mul_left _ hkd
  have hL7 := (iii_L7 d' hv'.1 hc').1 (by
    intro q hq h9
    have := hv'.2
    rw [hq, LieTypeIndex.isDuplicateRepresentative_iff] at this
    exact this (.inl ⟨rfl, .inr (.inr h9)⟩))
  have hr := d'.characteristic_prime
  have hrp : rPart d'.characteristic (lieOrder d') ≤ rPart d'.characteristic (lieOrder d) :=
    rPart_mono hr hn0 (hk ▸ dvd_mul_right _ _)
  have hcomb : ((2 ^ M : ℕ) : ℝ) ≤ (rPart d'.characteristic (lieOrder d) : ℝ) ^ (1.45 : ℝ) := by
    refine le_trans (by exact_mod_cast hNE) (hL7.trans ?_)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrp) (by norm_num)
  have := hodd _ hr hc'
  push_cast at hcomb
  linarith

/-! ### The numbers `n = |S|` -/

theorem size_345 {x : ℕ} (hx : 2 ≤ x) : oA x < x ^ 8 ∧ oU x < x ^ 8 ∧ oB x < x ^ 10 := by
  have p : ∀ i, 1 ≤ x ^ i := fun i ↦ Nat.one_le_pow _ _ (by omega)
  have h3 : 0 < x ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.div_le_self _ _).trans_lt ?_
    rw [show x ^ 8 = x ^ 3 * (x ^ 2 * x ^ 3) by ring]
    refine Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' ?_ ?_) h3
    · have := p 2; omega
    · have := p 3; omega
  · refine (Nat.div_le_self _ _).trans_lt ?_
    rw [show x ^ 8 = x ^ 3 * (x ^ 5) by ring]
    refine Nat.mul_lt_mul_of_pos_left ?_ h3
    have e : ((x ^ 2 - 1) * (x ^ 3 + 1)) + x ^ 3 + 1 = x ^ 5 + x ^ 2 := by
      obtain ⟨y, hy⟩ : ∃ y, x ^ 2 = y + 1 := ⟨x ^ 2 - 1, by have := p 2; omega⟩
      have e5 : x ^ 5 = (y + 1) * x ^ 3 := by rw [← hy]; ring
      rw [e5, hy, Nat.add_sub_cancel]; ring
    have : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · rw [oB, show x ^ 10 = x ^ 4 * (x ^ 2 * x ^ 4) by ring]
    refine Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' ?_ ?_) (by positivity)
    · have := p 2; omega
    · have := p 4; omega

/-- No simple group of order `|S|/k`. -/
theorem ident_345 (hC : Ext_CFSG) (hO : Ext_Orders) (hOut : Ext_Out) {d : LieTypeIndex}
    (hd : InIVcl d) (h4 : ∀ q, d = .A 2 q → q.card ≠ 4) (hv : d.Valid) (X : Type) [Group X] [Finite X]
    (hX : TauCeti.IsAlmostSimple X) (hc : Nat.card X = lieOrder d) {k : ℕ}
    (hk : Nat.card X = Nat.card (Subgroup.socle X) * k)
    (hk2 : k = 2 ∨ ((∃ q, d = .B 2 q) ∧ (k = 3 ∨ k = 4))) : False := by
  obtain ⟨hT, k', hk', hkd⟩ := index_gen hX
  have hkk : k' = k := Nat.eq_of_mul_eq_mul_left Nat.card_pos (hk'.symm.trans hk)
  subst hkk
  rw [hc] at hk
  haveI := hT.1
  haveI := hT.2.1
  have hc2 : d.characteristic = 2 := by
    cases d <;> simp only [InIVcl] at hd <;> exact hd.2.1
  have hn0 : lieOrder d ≠ 0 := (lieOrder_pos' d hv).ne'
  have h2p := rPart_char d hv
  rw [hc2] at h2p
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M, d.fieldExponent * lieN d = M := ⟨_, rfl⟩
  rw [hM] at h2p
  have num : ∃ f, 2 ≤ f ∧ 3 * f ≤ M ∧ lieOrder d ^ 3 < 2 ^ (8 * M) ∧
      (lieOrder d = oA (2 ^ f) ∨ lieOrder d = oU (2 ^ f) ∨ lieOrder d = oB (2 ^ f)) ∧
      (M < 12 → lieOrder d ∈ [oA (2 ^ 3), oU (2 ^ 2), oU (2 ^ 3), oB (2 ^ 2)]) := by
    obtain ⟨f, ⟨q, -, hf, rfl, h, ho⟩ | ⟨q, -, hf, rfl, h, ho⟩ | ⟨q, -, hf, rfl, h, ho⟩⟩ := n345 hd h4 <;>
      simp only [lieN, LieTypeIndex.fieldExponent, hf] at hM <;> norm_num at hM <;>
      have hx : 2 ≤ 2 ^ f := Nat.le_self_pow (by omega) 2
    · refine ⟨f, by omega, by omega, ?_, .inl ho, fun hlt ↦ ?_⟩
      · rw [ho, ← hM, show 8 * (f * 3) = f * 8 * 3 by ring, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left (size_345 hx).1 (by norm_num)
      · rw [ho, show f = 3 by omega]; simp
    · refine ⟨f, by omega, by omega, ?_, .inr (.inl ho), fun hlt ↦ ?_⟩
      · rw [ho, ← hM, show 8 * (f * 3) = f * 8 * 3 by ring, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left (size_345 hx).2.1 (by norm_num)
      · have : f = 2 ∨ f = 3 := by omega
        rcases this with rfl | rfl <;> rw [ho] <;> simp
    · refine ⟨f, by omega, by omega, ?_, .inr (.inr ho), fun hlt ↦ ?_⟩
      · rw [ho, ← hM]
        calc oB (2 ^ f) ^ 3 < ((2 ^ f) ^ 10) ^ 3 := Nat.pow_lt_pow_left (size_345 hx).2.2 (by norm_num)
          _ = 2 ^ (f * 30) := by rw [← pow_mul, ← pow_mul]
          _ ≤ 2 ^ (8 * (f * 4)) := Nat.pow_le_pow_right two_pos (by omega)
      · rw [ho, show f = 2 by omega]; simp
  obtain ⟨f, hf2, hfM, hcube, hform, hsmall⟩ := num
  have h2M : 2 ^ M ∣ lieOrder d := h2p ▸ rPart_dvd 2 _
  -- a number twice a given one
  have twice : ∀ s : ℕ, (¬ 2 ^ 48 ∣ s * 2 ∧ ∀ f < 17, 2 ≤ f → s * 2 ≠ oA (2 ^ f) ∧ s * 2 ≠ oU (2 ^ f) ∧
      s * 2 ≠ oB (2 ^ f)) → lieOrder d = s * 2 → False := by
    rintro s ⟨a1, a2⟩ h
    have hf17 : f < 17 := by
      by_contra h17
      exact a1 ((pow_dvd_pow 2 (by omega)).trans (h ▸ h2M))
    obtain ⟨b1, b2, b3⟩ := a2 f hf17 hf2
    rcases hform with h' | h' | h' <;> rw [h] at h'
    exacts [b1 h', b2 h', b3 h']
  rcases hC (Subgroup.socle X) with ⟨h', -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := Subgroup.socle X)).mul_comm a b) hab
  · -- alternating
    rw [index_Inn_congr e, hOut.2 m hm] at hkd
    rw [Nat.card_congr e.toEquiv, card_Alt m (by omega)] at hk
    by_cases hm6 : m = 6
    · subst hm6
      rw [if_pos rfl] at hkd
      have h1 : 2 ^ 6 ∣ 360 * 4 := by
        have h3 : lieOrder d ∣ 360 * 4 := by rw [hk]; exact Nat.mul_dvd_mul_left 360 hkd
        exact (pow_dvd_pow 2 (by omega)).trans (h2M.trans h3)
      revert h1; decide
    · rw [if_neg hm6] at hkd
      have hk' : k' = 2 := by
        have := Nat.le_of_dvd two_pos hkd; omega
      rw [hk', Nat.div_mul_cancel (Nat.dvd_factorial two_pos (by omega))] at hk
      rcases Nat.lt_or_ge M 12 with h12 | h12
      · have h1 := hsmall h12
        have hm16 : m < 16 := by
          by_contra h16
          have h3 : (16 : ℕ).factorial ≤ lieOrder d := by rw [hk]; exact Nat.factorial_le (not_lt.1 h16)
          have h5 : ∀ n ∈ [oA (2 ^ 3), oU (2 ^ 2), oU (2 ^ 3), oB (2 ^ 2)], n < (16 : ℕ).factorial := by
            decide +kernel
          exact absurd (h5 _ h1) (not_lt.2 h3)
        exact (small_alt m hm16 _ h1).1 hk
      · exact alt_345 h2p h12 hcube hk
  · rw [index_Inn_congr e, out_index hOut d'] at hkd
    rw [Nat.card_congr e.toEquiv, hO d'] at hk
    by_cases ht : d'.val = .tits
    · rw [ht] at hk hkd
      have h3 : lieOrder .tits = 17971200 := by decide +kernel
      have h5 : lieOut .tits = 2 := by decide
      rw [h5] at hkd
      have hk' : k' = 2 := by have := Nat.le_of_dvd two_pos hkd; omega
      rw [h3, hk'] at hk
      exact twice _ tits_345 hk
    · by_cases hc' : d'.val.characteristic = 2
      · exact char2_345 hd h4 hv d'.2 hc' ht hk hkd hk2
      · exact oddchar_345 hd h4 hv d'.2 hc' hk hkd hk2
  · rw [hs.2.1] at hkd
    rw [hs.1] at hk
    have hk' : k' = 2 := by
      have h3 : sporadicOut s = 1 ∨ sporadicOut s = 2 := by cases s <;> simp [sporadicOut]
      rcases h3 with h3 | h3 <;> rw [h3] at hkd
      · have := Nat.dvd_one.1 hkd; omega
      · have := Nat.le_of_dvd two_pos hkd; omega
    rw [hk'] at hk
    exact twice _ (spor_345 s) hk

/-! ### The theorem -/


theorem ivc_lt {d : LieTypeIndex} (hd : InIVcl d) : ivC d < ivM d := by
  have h1 := (iv_m d (.inl hd)).1
  have h2 := (iv_m d (.inl hd)).2.1
  cases d <;> simp only [InIVcl] at hd
  case A n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, -⟩ := data_A ha ho
    rw [e1] at *
    change 3 < m
    have : 3 ≤ a := by omega
    have : 9 ≤ a ^ 2 := by nlinarith
    rcases hD with rfl | rfl <;> omega
  case twistedA n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, -⟩ := data_2A ha (by omega)
    rw [e1] at *
    change 3 < m
    have : 3 ≤ a := by omega
    have : 9 ≤ a ^ 2 := by nlinarith
    rcases hD with rfl | rfl <;> omega
  case B n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    change 4 < q.card ^ 2 + 1
    nlinarith

theorem cl_three {d : LieTypeIndex} (hd : InIVcl d) (hB : ¬ ∃ q, d = .B 2 q) : ¬ 3 ∣ ivM d := by
  cases d <;> simp only [InIVcl] at hd
  case A n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, -⟩ := data_A ha ho
    rw [e1]; exact e3
  case twistedA n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, -⟩ := data_2A ha (by omega)
    rw [e1]; exact e3
  case B n q => exact absurd ⟨q, by rw [hd.1]⟩ hB

/-- `|S| = R m` with `R < 3 (|S|_2)²`. -/
theorem cl_size {d : LieTypeIndex} (hd : InIVcl d) (hB : ¬ ∃ q, d = .B 2 q) :
    ∃ R, lieOrder d = R * ivM d ∧ R < 3 * rPart 2 (R * ivM d) ^ 2 := by
  have hmo := (iv_m d (.inl hd)).2.1
  have hm2 : ¬ 2 ∣ ivM d := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmo
  cases d <;> simp only [InIVcl] at hd
  case A n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, haf, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, -, e5⟩ := data_A ha ho
    obtain ⟨o2, -, -⟩ := odd_quad ho
    rw [e1] at hm2 ⊢
    refine ⟨_, e5, ?_⟩
    rw [rp_two haf (odd_dvd (by rw [Nat.mul_mod, o2]; omega)) hm2, pow_mul, ← haf]
    have h1 : a ^ 2 * (a + 2) ≤ (a + 1) ^ 3 := by nlinarith
    have h2 : 0 < (a + 1) ^ 3 := by positivity
    nlinarith [Nat.mul_le_mul_left ((a + 1) ^ 3) h1]
  case twistedA n q =>
    obtain ⟨rfl, hp, h4⟩ := hd
    obtain ⟨a, ha, haf, -, -, ho⟩ := card_form (k := 2) hp h4
    obtain ⟨m, D, e1, -, hD, e2, e3, e5⟩ := data_2A ha (by omega)
    rw [e1] at hm2 ⊢
    refine ⟨_, e5, ?_⟩
    rw [rp_two haf (odd_dvd (by rw [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, ho])) hm2, pow_mul, ← haf]
    have h1 : (a + 2) ^ 2 * a ≤ 2 * (a + 1) ^ 3 := by nlinarith
    have h2 : 0 < (a + 1) ^ 3 := by positivity
    nlinarith [Nat.mul_le_mul_left ((a + 1) ^ 3) h1]
  case B n q => exact absurd ⟨q, by rw [hd.1]⟩ hB

/-- `L` is trivial, and `G` is almost simple. -/
theorem iv_345_of (hU : Lie_unipotent) : IV_345 := by
  intro hC hO hS hOut hT hGK hQ hUC hCC d hd G _ hG
  by_cases h4 : ∀ q, d.val = .A 2 q → q.card ≠ 4
  swap
  · push Not at h4
    obtain ⟨q, hq, h⟩ := h4
    exact iv_3_four_good hO hS hT hGK d q hq h G hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨m1, mo, md, mc, me, ml⟩ := iv_m d.val (.inl hd)
  obtain ⟨hcent, hiso, hcount⟩ := iv_345_centralizer hO hS d hd
  have hL := fun L h1 h2 h3 ↦ L_gen hO hS d (.inl hd) hiso (fun q hq h ↦ absurd h (h4 q hq))
    (fun q hq ↦ by rw [hq] at hd; exact hd.elim) G hG L h1 h2 h3
  have hH := hall_of hO (.inl hd) hiso
  have hL' : ∀ L : Subgroup G, L.Normal → Group.IsNilpotent L → (Nat.card L).Coprime (ivM d.val) →
      L = ⊥ := by
    intro L h1 h2 h3
    refine (hL L h1 h2 h3).resolve_right ?_
    rintro ⟨⟨q, hq, -⟩, -⟩
    rw [hq] at hd; exact hd.elim
  obtain ⟨N, M, hK⟩ := iv_13 hT hGK d.Group G hNS (by rw [hO d]; exact me) hG _ hH
    (fun L h1 h2 h3 ↦ by
      rw [hO d, hL' L h1 h2 h3, Subgroup.card_bot]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)).trans ml
      norm_num)
  have hN : N = ⊥ := by
    obtain ⟨n1, n2, n3, n4, n5, -⟩ := id hK
    exact hL' N n1 n4 n5
  subst hN
  obtain ⟨hAS, hsoc⟩ := kegel_almost hK
  have hMn : M.Normal := by obtain ⟨-, h, -⟩ := hK; exact h
  haveI := hMn
  set n := Nat.card d.Group with hn
  set m := ivM d.val with hm
  set k := M.index with hkd
  have hcG : Nat.card G = Nat.card M * k := (M.card_mul_index).symm
  have hn0 : 0 < n := Nat.card_pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  -- `k (m - 1) < c m`
  have hpi := ((iv_14 d.Group G hG m ⊥ M hK).2)
  have hpc : piCount d.Group (piOf m) + 1 ≤ Nat.card {y : d.Group // IsPiElt (piOf m) y} := by
    have h1 : Nat.card (Option {x : d.Group // x ≠ 1 ∧ IsPiElt (piOf m) x}) ≤
        Nat.card {y : d.Group // IsPiElt (piOf m) y} := by
      have hone : IsPiElt (piOf m) (1 : d.Group) := fun r hr h ↦ by
        rw [orderOf_one] at h
        exact absurd (Nat.le_of_dvd one_pos h) (not_le.2 hr.one_lt)
      refine Nat.card_le_card_of_injective (fun o ↦ o.elim ⟨1, hone⟩ fun x ↦ ⟨x.1, x.2.2⟩) ?_
      rintro (_ | a) (_ | b) hab
      · rfl
      · exact absurd (congrArg Subtype.val hab).symm b.2.1
      · exact absurd (congrArg Subtype.val hab) a.2.1
      · exact congrArg some (Subtype.ext (congrArg
          (fun z : {y : d.Group // IsPiElt (piOf m) y} ↦ (z : d.Group)) hab))
    rwa [Finite.card_option] at h1
  have hc0 : 0 < ivC d.val := by cases d.val <;> simp [ivC]
  have hbound : k * (m - 1) < ivC d.val * m := by
    have h1 : k * (piCount d.Group (piOf m) + 1) ≤ n := (Nat.mul_le_mul_left _ hpc).trans hpi
    have h2 : k * (n * (m - 1)) + k * (ivC d.val * m) ≤ n * (ivC d.val * m) := by
      calc k * (n * (m - 1)) + k * (ivC d.val * m)
          = k * (piCount d.Group (piOf m) + 1) * (ivC d.val * m) := by rw [← hcount]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    have h3 : 0 < k * (ivC d.val * m) := by positivity
    have h5 : n * (k * (m - 1)) < n * (ivC d.val * m) := by
      calc n * (k * (m - 1)) = k * (n * (m - 1)) := by ring
        _ < _ := by omega
    exact Nat.lt_of_mul_lt_mul_left h5
  have hk4 : k ≤ ivC d.val := by
    by_contra h
    have h1 : (ivC d.val + 1) * (m - 1) ≤ k * (m - 1) := Nat.mul_le_mul_right _ (by omega)
    have h5 : ivC d.val < m := by
      obtain ⟨f, ⟨q, -, hf, hq, h, -⟩ | ⟨q, hp, hf, hq, h, -⟩ | ⟨q, -, hf, hq, h, -⟩⟩ := n345 hd h4
      · have := ivc_lt hd; exact this
      · have := ivc_lt hd; exact this
      · have := ivc_lt hd; exact this
    obtain ⟨z, hz⟩ : ∃ z, m = z + 1 := ⟨m - 1, by omega⟩
    rw [hz, Nat.add_sub_cancel] at h1 hbound
    rw [hz] at h5
    nlinarith
  by_cases hk1 : k = 1
  · have hMt := Subgroup.index_eq_one.1 hk1
    refine simple_of_card hAS ?_
    rw [hsoc, hMt, Subgroup.card_top]
  exfalso
  have hkc : Nat.card G = Nat.card (Subgroup.socle G) * k := by rw [hsoc]; exact hcG
  -- `PSL(3,q)`, `PSU(3,q)`: `k ≠ 3`
  have h3 : ¬ (∃ q, d.val = .B 2 q) → k ≠ 3 := by
    intro hB hk3
    have h1 := (TD.t1_4_index d.Group G hG M hMn).2
    rw [← hkd, hk3] at h1
    have ht : d.val ≠ .tits := by intro h; rw [h] at hd; exact hd
    have hch : d.val.characteristic = 2 := by
      revert hd; cases d.val <;> simp only [InIVcl] <;> intro hd <;>
        first | exact hd.elim | exact hd.2.1
    have h2 := hU hUC hCC hQ d ht
    rw [hch] at h2
    have h3m : ¬ 3 ∣ m := cl_three hd hB
    have h2m : ¬ 2 ∣ m := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact mo
    -- disjoint sets of elements of order prime to 3
    have h5 : piCount d.Group (piOf m) + Nat.card {x : d.Group // IsPiElt {2} x} ≤
        Nat.card {y : d.Group // (orderOf y).Coprime 3} := by
      rw [piCount, ← Nat.card_sum]
      refine Nat.card_le_card_of_injective (Sum.elim
        (fun y ↦ ⟨y.1, ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h ↦
          h3m (y.2.2 3 Nat.prime_three h)).symm⟩)
        (fun y ↦ ⟨y.1, ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h ↦ by
          have : 3 = 2 := y.2 3 Nat.prime_three h
          omega).symm⟩)) ?_
      have hdis : ∀ a : d.Group, a ≠ 1 → IsPiElt (piOf m) a → IsPiElt {2} a → False := by
        intro a a1 a2 a3
        obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 a1)
        have e1 : r = 2 := a3 r hr hra
        exact h2m (e1 ▸ a2 r hr hra)
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
        have h1 : a = b := congrArg Subtype.val h
      · subst h1; rfl
      · subst h1; exact (hdis a ha.1 ha.2 hb).elim
      · subst h1; exact (hdis a hb.1 hb.2 ha).elim
      · subst h1; rfl
    rw [h2] at h5
    -- `3 q⁶ > |S|/m`
    obtain ⟨R, hR1, hR2⟩ := cl_size hd hB
    have hc3 : ivC d.val = 3 := by
      revert hd hB; cases d.val <;> simp only [InIVcl] <;> intro hd hB <;>
        first | exact hd.elim | rfl | exact absurd ⟨_, by rw [hd.1]⟩ hB
    rw [hc3] at hcount
    have h6 := (Nat.mul_le_mul_right 3 h5).trans h1
    have hN : Nat.card d.Group = R * m := by rw [hO d, hR1]
    rw [← hm] at hR2
    rw [hN] at h6
    have hc2 : piCount d.Group (piOf m) * (3 * m) = R * m * (m - 1) := by
      have h10 := hcount
      rw [show n = R * m from hN] at h10
      exact h10
    set P := piCount d.Group (piOf m)
    obtain ⟨z, hz⟩ : ∃ z, m = z + 1 := ⟨m - 1, by omega⟩
    rw [hz, Nat.add_sub_cancel] at hc2
    rw [hz] at h6 hR2
    have h7 : P * 3 = R * z := by
      have : (z + 1) * (P * 3) = (z + 1) * (R * z) := by
        calc (z + 1) * (P * 3) = P * (3 * (z + 1)) := by ring
          _ = R * (z + 1) * z := hc2
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have h8 : R * (z + 1) = R * z + R := by ring
    nlinarith
  have hk2 : k = 2 ∨ ((∃ q, d.val = .B 2 q) ∧ (k = 3 ∨ k = 4)) := by
    by_cases hB : ∃ q, d.val = .B 2 q
    · have hc4 : ivC d.val = 4 := by obtain ⟨q, hq⟩ := hB; rw [hq]; rfl
      rw [hc4] at hk4
      have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with h | h | h
      exacts [.inl h, .inr ⟨hB, .inl h⟩, .inr ⟨hB, .inr h⟩]
    · have hc3 : ivC d.val ≤ 3 ∨ ∃ q, d.val = .B 2 q := by
        revert hd; cases d.val <;> simp only [InIVcl] <;> intro hd <;>
          first | exact hd.elim | exact .inl le_rfl | exact .inr ⟨_, by rw [hd.1]⟩
      have := hc3.resolve_right hB
      have := h3 hB
      omega
  exact ident_345 hC hO hOut hd h4 d.2 G hAS (hG.1.trans (hO d)) hkc hk2

end Kourovka.Blueprint.TB4
