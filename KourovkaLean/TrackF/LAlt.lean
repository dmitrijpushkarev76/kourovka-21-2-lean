import KourovkaLean.TrackF.TextI
import KourovkaLean.TrackF.LCyc
import KourovkaLean.TrackF.LTot
import KourovkaLean.Item3.Rest

/-!
# TEXT L, section 4: `T` is not alternating
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex)

namespace TF

/-! ### The numbers -/

theorem log_half (m : ℕ) : Nat.log 2 m ≤ m / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  refine Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow h.ne' ?_)
  have h1 := Nat.lt_two_pow_self (n := m / 2)
  rw [Nat.succ_eq_add_one, pow_succ]; omega

/-- `v₂(m!) ≥ m - 1 - log₂ m`. -/
theorem fact_two (m : ℕ) : m ≤ m.factorial.factorization 2 + Nat.log 2 m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) (n := m) Nat.prime_two
  rw [show 2 - 1 = 1 by norm_num, one_mul,
    Nat.multiplicity_eq_factorization Nat.prime_two] at h1
  have h2 : (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
    rw [← Nat.length_digits 2 m one_lt_two h.ne']
    have := List.sum_le_card_nsmul (Nat.digits 2 m) 1 fun x hx ↦ by
      have := Nat.digits_lt_base one_lt_two hx; omega
    simpa using this
  omega

theorem phi_five_three : Phi 5 3 = 121 := by
  have h := prod_Phi (k := 5) (b := 3) (by norm_num) (by norm_num)
  have h1 := prod_Phi (k := 1) (b := 3) (by norm_num) (by norm_num)
  rw [show Nat.divisors 5 = insert 5 (Nat.divisors 1) by decide, prod_insert (by decide), h1] at h
  norm_num at h; omega

theorem phi_eight_three : Phi 8 3 = 82 := by
  have h := prod_Phi (k := 8) (b := 3) (by norm_num) (by norm_num)
  have h1 := prod_Phi (k := 4) (b := 3) (by norm_num) (by norm_num)
  rw [show Nat.divisors 8 = insert 8 (Nat.divisors 4) by decide, prod_insert (by decide), h1] at h
  norm_num at h; omega

theorem phi_four_three : Phi 4 3 = 10 := by
  have h := prod_Phi (k := 4) (b := 3) (by norm_num) (by norm_num)
  have h1 := prod_Phi (k := 2) (b := 3) (by norm_num) (by norm_num)
  rw [show Nat.divisors 4 = insert 4 (Nat.divisors 2) by decide, prod_insert (by decide), h1] at h
  norm_num at h; omega

theorem phi_twelve_three : Phi 12 3 = 73 := by
  have h := prod_Phi (k := 12) (b := 3) (by norm_num) (by norm_num)
  have h1 := prod_Phi (k := 6) (b := 3) (by norm_num) (by norm_num)
  rw [show Nat.divisors 12 = insert 12 (insert 4 (Nat.divisors 6)) by decide, prod_insert (by decide),
    prod_insert (by decide), h1, phi_four_three] at h
  have e1 : (3 : ℕ) ^ 6 - 1 = 728 := by norm_num
  have e2 : (3 : ℕ) ^ 12 - 1 = 531440 := by norm_num
  rw [e1, e2] at h
  exact Nat.eq_of_mul_eq_mul_right (show 0 < 10 * 728 by norm_num) (h.trans (by norm_num))

theorem tot_list : ∀ k < 339, 5 ≤ k → k.totient ≤ 13 →
    k ∈ ({6, 5, 8, 10, 12, 7, 9, 14, 18, 15, 16, 20, 24, 30, 11, 22, 13, 21, 26, 28, 36, 42} :
      Finset ℕ) := by
  decide +kernel

theorem tot_big (t : ℕ) (ht : 14 ≤ t) : 100 * ((2 * t ^ 2) * (2 * t ^ 2 + 1)) < 21 * 3 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 14 := ⟨t - 14, by omega⟩
    rw [show s + 14 + 1 - 1 = (s + 14 - 1) + 1 by omega, pow_succ 3]
    have : 100 * ((2 * (s + 14 + 1) ^ 2) * (2 * (s + 14 + 1) ^ 2 + 1)) ≤
        3 * (100 * ((2 * (s + 14) ^ 2) * (2 * (s + 14) ^ 2 + 1))) := by
      ring_nf; nlinarith [Nat.zero_le s]
    omega

/-- Steps 4 and 5. `B = n(γ+1)`. -/
theorem alt_core {k n q γ m u g : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (hrel : (4 ≤ n ∧ (n % 2 = 0 ∨ q % 4 = 1) ∧ k = 2 * n) ∨
      (4 ≤ n ∧ n % 2 = 1 ∧ q % 4 = 3 ∧ k = n) ∨ (6 ≤ n ∧ n % 2 = 0 ∧ q % 4 = 1 ∧ k = 2 * n - 2) ∨
      (6 ≤ n ∧ n % 2 = 0 ∧ q % 4 = 3 ∧ k = n - 1))
    (hγ : 2 ^ γ ≤ 2 * (q + 1)) (hm : m ≤ n * (γ + 1) + Nat.log 2 m) (hum : u ≤ m) (hu : u.Prime)
    (hg : g ∣ k) (hPhi : Phi k q = u * g) (hlow : 56 * q ^ k.totient ≤ 100 * Phi k q) : False := by
  have hk5 : 5 ≤ k := by omega
  have hk6 : k ≠ 6 := by omega
  have hnk : n ≤ k + 1 := by omega
  have hgk := Nat.le_of_dvd (by omega) hg
  have hm2 : m ≤ 2 * (n * (γ + 1)) := by have := log_half m; omega
  have hγ1 : 3 * (γ + 1) ≤ 4 * q := by
    have h1 : 4 * (γ + 1) ≤ 2 ^ (γ + 1) + 4 := by
      clear hγ hm hm2
      induction γ with
      | zero => norm_num
      | succ j ih =>
        rw [pow_succ]
        rcases Nat.lt_or_ge j 1 with h | h
        · obtain rfl : j = 0 := by omega
          norm_num
        · have : 2 ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (by omega)
          omega
    rw [pow_succ] at h1
    rcases Nat.lt_or_ge q 7 with h | h
    · have h3 : γ ≤ 3 := by
        by_contra h4
        have := Nat.pow_le_pow_right two_pos (show 4 ≤ γ by omega)
        omega
      omega
    · omega
  have hul : 100 * Phi k q ≤ 100 * (m * k) := by
    rw [hPhi]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hum hgk)
  have hmain : 21 * q ^ (k.totient - 1) ≤ 100 * (k * (k + 1)) := by
    have h1 : 56 * q ^ k.totient ≤ 100 * (2 * ((k + 1) * (γ + 1)) * k) :=
      (hlow.trans hul).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (hm2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnk)))))
    have h2 : k.totient = k.totient - 1 + 1 := by
      have := Nat.totient_pos.2 (show 0 < k by omega); omega
    rw [h2, pow_succ] at h1
    refine Nat.le_of_mul_le_mul_left (c := 8 * q) ?_ (by omega)
    calc 8 * q * (21 * q ^ (k.totient - 1)) = 3 * (56 * (q ^ (k.totient - 1) * q)) := by ring
      _ ≤ 3 * (100 * (2 * ((k + 1) * (γ + 1)) * k)) := Nat.mul_le_mul_left _ h1
      _ = 200 * (k * (k + 1)) * (3 * (γ + 1)) := by ring
      _ ≤ 200 * (k * (k + 1)) * (4 * q) := Nat.mul_le_mul_left _ hγ1
      _ = _ := by ring
  have hk339 : k.totient ≤ 13 := by
    by_contra h
    have h1 := tot_big k.totient (by omega)
    have h2 := Nat.pow_le_pow_left hq (k.totient - 1)
    have h3 := le_two_totient_sq k
    have h4 := Nat.mul_le_mul h3 (Nat.add_le_add_right h3 1)
    omega
  have hkl : k < 339 := by
    have h1 := le_two_totient_sq k
    have h2 := Nat.pow_le_pow_left hk339 2
    omega
  have hmem := tot_list k hkl hk5 hk339
  -- `m ≤ B + t` if `m < 2^(t+1)`
  have hlog : ∀ t, m < 2 ^ (t + 1) → m ≤ n * (γ + 1) + t := fun t ht ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · omega
    have := Nat.log_lt_of_lt_pow h0.ne' ht
    omega
  have g3 : q < 7 → γ ≤ 3 := fun h ↦ by
    by_contra h4
    have := Nat.pow_le_pow_right two_pos (show 4 ≤ γ by omega)
    omega
  have g4 : q < 15 → γ ≤ 4 := fun h ↦ by
    by_contra h4
    have := Nat.pow_le_pow_right two_pos (show 5 ≤ γ by omega)
    omega
  have hB3 : q < 7 → n * (γ + 1) ≤ n * 4 := fun h ↦ Nat.mul_le_mul_left _ (by have := g3 h; omega)
  have hB4 : q < 15 → n * (γ + 1) ≤ n * 5 := fun h ↦ Nat.mul_le_mul_left _ (by have := g4 h; omega)
  -- the bound for `q`
  have hqb : ∀ Q t, k.totient - 1 = t → 100 * (k * (k + 1)) < 21 * Q ^ t → q < Q := fun Q t ht h ↦ by
    by_contra h1
    have := Nat.pow_le_pow_left (not_lt.1 h1) t
    rw [ht] at hmain; omega
  have hlow' := hlow.trans hul
  have h6 := hlog 6
  have h5 := hlog 5
  have h4 := hlog 4
  norm_num at h4 h5 h6
  simp only [mem_insert, mem_singleton] at hmem
  generalize n * (γ + 1) = B at *
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hk6 rfl
  · -- 5
    have h1 := hqb 6 3 (by decide) (by norm_num)
    obtain rfl : q = 3 := by omega
    rw [phi_five_three] at hPhi
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hg with rfl | rfl
    · rw [mul_one] at hPhi; rw [← hPhi] at hu; norm_num at hu
    · omega
  · -- 8
    have h1 := hqb 7 3 (by decide) (by norm_num)
    have h2 := hB3 h1
    rw [show Nat.totient 8 = 4 by decide] at hlow'
    have h3 : q = 3 ∨ q = 5 := by omega
    rcases h3 with rfl | rfl
    · rw [phi_eight_three] at hPhi
      obtain rfl : n = 4 := by omega
      have h7 : u ≤ 22 := by omega
      have h8 : 4 ≤ g := by nlinarith
      interval_cases g <;> omega
    · norm_num at hlow'; omega
  · -- 10
    have h1 := hqb 9 3 (by decide) (by norm_num)
    rw [show Nat.totient 10 = 4 by decide] at hlow'
    obtain rfl : q = 5 := by omega
    have h2 := hB3 (by norm_num)
    norm_num at hlow'; omega
  · -- 12
    have h1 := hqb 10 3 (by decide) (by norm_num)
    rw [show Nat.totient 12 = 4 by decide] at hlow'
    obtain rfl : n = 6 := by omega
    have h3 : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 := by omega
    rcases h3 with rfl | rfl | rfl | rfl
    · rw [phi_twelve_three] at hPhi
      have h2 := hB3 (by norm_num)
      have h7 : u ≤ 30 := by omega
      have h8 : 3 ≤ g := by nlinarith
      interval_cases g <;> omega
    · have h2 := hB3 (by norm_num)
      norm_num at hlow'; omega
    · have h2 := hB4 (by norm_num)
      norm_num at hlow'; omega
    · have h2 := hB4 (by norm_num)
      norm_num at hlow'; omega
  · -- 7
    have h1 := hqb 4 5 (by decide) (by norm_num)
    rw [show Nat.totient 7 = 6 by decide] at hlow'
    obtain rfl : q = 3 := by omega
    have h2 := hB3 (by norm_num)
    norm_num at hlow'; omega
  · -- 9
    have h1 := hqb 4 5 (by decide) (by norm_num)
    rw [show Nat.totient 9 = 6 by decide] at hlow'
    obtain rfl : q = 3 := by omega
    have h2 := hB3 (by norm_num)
    norm_num at hlow'; omega
  · have h1 := hqb 4 5 (by decide) (by norm_num); omega
  · have h1 := hqb 5 5 (by decide) (by norm_num); omega
  · have h1 := hqb 3 7 (by decide) (by norm_num); omega
  · have h1 := hqb 3 7 (by decide) (by norm_num); omega
  · have h1 := hqb 3 7 (by decide) (by norm_num); omega
  · -- 24
    have h1 := hqb 4 7 (by decide) (by norm_num)
    rw [show Nat.totient 24 = 8 by decide] at hlow'
    obtain rfl : q = 3 := by omega
    have h2 := hB3 (by norm_num)
    norm_num at hlow'; omega
  · have h1 := hqb 4 7 (by decide) (by norm_num); omega
  · have h1 := hqb 3 9 (by decide) (by norm_num); omega
  · have h1 := hqb 3 9 (by decide) (by norm_num); omega
  all_goals (have h1 := hqb 3 11 (by decide) (by norm_num); omega)

/-- The four cases of `u*`. -/
theorem star_rel {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    let k := starOf F d n
    let q := d.fieldOrder
    (4 ≤ n ∧ (n % 2 = 0 ∨ q % 4 = 1) ∧ k = 2 * n) ∨ (4 ≤ n ∧ n % 2 = 1 ∧ q % 4 = 3 ∧ k = n) ∨
      (6 ≤ n ∧ n % 2 = 0 ∧ q % 4 = 1 ∧ k = 2 * n - 2) ∨
      (6 ≤ n ∧ n % 2 = 0 ∧ q % 4 = 3 ∧ k = n - 1) := by
  obtain ⟨hR, hq, hodd⟩ := TrackE.fam_facts h
  have hq4 : d.fieldOrder % 4 = 1 ∨ d.fieldOrder % 4 = 3 := by
    obtain ⟨m, hm⟩ := hodd; omega
  dsimp only
  unfold starOf
  cases F with
  | BC =>
    rw [Item4.uStar]
    have hn : 4 ≤ n := hR.n_range
    simp only [← hq, Nat.even_iff]
    split_ifs with h1
    · exact .inl ⟨hn, h1, rfl⟩
    · exact .inr (.inl ⟨hn, by omega, by omega, rfl⟩)
  | Dplus =>
    rw [Item4.uStar]
    obtain ⟨hn, he⟩ := hR.n_range
    rw [Nat.even_iff] at he
    simp only [← hq]
    split_ifs with h1
    · exact .inr (.inr (.inl ⟨hn, he, h1, rfl⟩))
    · exact .inr (.inr (.inr ⟨hn, he, by omega, rfl⟩))

theorem low_nat {b k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) : 56 * b ^ k.totient ≤ 100 * Phi k b := by
  have h := (l_32 b k hb hk).2
  have h1 : (56 : ℝ) * (b : ℝ) ^ k.totient ≤ 100 * (Phi k b : ℝ) := by
    change _ ≤ (Phi k b : ℝ) at h; linarith
  exact_mod_cast h1

end TF

open TF

theorem l_41_num : L_41_num := by
  intro F d n m u g h hu hum _ hg _ hPhi hdiv
  obtain ⟨hq, hodd⟩ := fam_q h
  have hrel := star_rel h
  have h34 := (l_34 F d n h).2.1
  dsimp only at hrel h34
  have hk0 : 1 ≤ starOf F d n := by omega
  refine alt_core hq (Nat.odd_iff.1 hodd) hrel (two_pow_gamma hodd (by omega)) ?_ hum hu.1 hg hPhi
    (low_nat hq hk0)
  have h1 : (m.factorial / 2).factorization 2 ≤ (lieOrder d).factorization 2 :=
    (Nat.factorization_le_iff_dvd (fun h0 ↦ fam_order_ne h (by
      rw [h0] at hdiv; exact zero_dvd_iff.1 hdiv)) (fam_order_ne h)).2 hdiv 2
  have h2 := fact_two m
  have h3 : (m.factorial / 2).factorization 2 = m.factorial.factorization 2 - 1 := by
    have hu2 := hu.1.two_le
    rw [Nat.factorization_div (Nat.dvd_factorial two_pos (by omega))]
    simp [Nat.prime_two.factorization_self]
  have h4 : n * ((d.fieldOrder ^ 2 - 1).factorization 2 + 1) =
      n * (d.fieldOrder ^ 2 - 1).factorization 2 + n := by ring
  omega

end Kourovka.Blueprint
