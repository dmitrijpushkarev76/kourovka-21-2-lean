import KourovkaLean.TrackA.AltFourOne

/-!
# Vol. II, Part II, 4.2: `|P| ≤ f(T)`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

/-- If every member of `P` divides one of the numbers `c`, and no two members divide the same `c`,
then `|P|` is at most the number of the `c`. -/
theorem card_le_of_cover {P C : Finset ℕ} (h1 : ∀ p ∈ P, ∃ c ∈ C, p ∣ c)
    (h2 : ∀ c ∈ C, ∀ p ∈ P, ∀ p' ∈ P, p ∣ c → p' ∣ c → p = p') : P.card ≤ C.card := by
  classical
  choose! f hf using h1
  refine card_le_card_of_injOn f (fun p hp ↦ (hf p hp).1) fun a ha b hb hab ↦ ?_
  exact h2 (f a) (hf a ha).1 a ha b hb (hf a ha).2 (hab ▸ (hf b hb).2)

/-- An element of order `c` has a power of order `p p'` if `p ≠ p'` divide `c`. -/
theorem exists_order_of_cyclic {X : Type*} [Group X] {c p p' : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hp' : p'.Prime) (hne : p ≠ p') (h1 : p ∣ c) (h2 : p' ∣ c) (h : ∃ x : X, orderOf x = c) :
    ∃ x : X, orderOf x = p * p' := by
  obtain ⟨x, hx⟩ := h
  have hd : p * p' ∣ orderOf x := by
    rw [hx]; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hp').2 hne) h1 h2
  exact ⟨x ^ (orderOf x / (p * p')), orderOf_pow_orderOf_div (by rw [hx]; exact hc) hd⟩

/-- `q² + 1 = (q + s + 1)(q - s + 1)`, `s² = 2q`. -/
theorem suzuki_factor (m : ℕ) : (2 ^ (2 * m + 1)) ^ 2 + 1 =
    (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) * (2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)) := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ m := ⟨_, rfl⟩
  have h2 : 2 ^ (m + 1) = 2 * t := by rw [pow_succ, ht]; ring
  have h3 : 2 ^ (2 * m + 1) = 2 * t ^ 2 := by rw [pow_succ, mul_comm 2 m, pow_mul, ht]; ring
  rw [h2, h3] at h1 ⊢
  zify [show 2 * t ≤ 2 * t ^ 2 + 1 by omega]
  ring

/-- `q³ + 1 = (q + 1)(q + s + 1)(q - s + 1)`, `s² = 3q`. -/
theorem reeG2_factor (m : ℕ) : (3 ^ (2 * m + 1)) ^ 3 + 1 = (3 ^ (2 * m + 1) + 1) *
    ((3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1) * (3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1))) := by
  have h1 : 3 ^ (m + 1) ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = 3 ^ m := ⟨_, rfl⟩
  have h2 : 3 ^ (m + 1) = 3 * t := by rw [pow_succ, ht]; ring
  have h3 : 3 ^ (2 * m + 1) = 3 * t ^ 2 := by rw [pow_succ, mul_comm 2 m, pow_mul, ht]; ring
  rw [h2, h3] at h1 ⊢
  zify [show 3 * t ≤ 3 * t ^ 2 + 1 by omega]
  ring

/-- The order of `²F₄(q)` in the form of the source. -/
theorem reeF4_factor (m : ℕ) : ∃ u a b c : ℕ, u = 2 ^ (2 * m + 1) ∧
    a = u ^ 2 - u + 1 ∧ b = u ^ 2 + u + 1 + 2 ^ (m + 1) * (u + 1) ∧
    c = u ^ 2 + u + 1 - 2 ^ (m + 1) * (u + 1) ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
    lieOrder (.reeF4 m) = u ^ 12 * ((u ^ 2 + 1) * (u ^ 2 - 1)) ^ 2 * (a * (b * c)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ m := ⟨_, rfl⟩
  have ht0 : 1 ≤ t := ht ▸ Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) = 2 * t := by rw [pow_succ, ht]; ring
  have h3 : 2 ^ (2 * m + 1) = 2 * t ^ 2 := by rw [pow_succ, mul_comm 2 m, pow_mul, ht]; ring
  have h4 : 2 * t * (2 * t ^ 2 + 1) < (2 * t ^ 2) ^ 2 + 2 * t ^ 2 + 1 := by
    zify; nlinarith [sq_nonneg ((t : ℤ) - 1), sq_nonneg ((t : ℤ) ^ 2 - t), ht0,
      sq_nonneg ((2 * t ^ 2 : ℤ) - t)]
  have h5 : 2 * t ^ 2 ≤ (2 * t ^ 2) ^ 2 := by nlinarith [pow_pos (show 0 < t by omega) 2]
  have h6 : 1 ≤ 2 * t ^ 2 := by nlinarith [pow_pos (show 0 < t by omega) 2]
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, by omega, by omega, ?_, ?_⟩
  · rw [h2, h3]; omega
  · simp only [lieOrder, inndiagOrder, diagNumber, Nat.div_one]
    rw [h2, h3]
    have e1 : 1 ≤ (2 * t ^ 2) ^ 4 := Nat.one_le_pow _ _ h6
    have e2 : 1 ≤ (2 * t ^ 2) ^ 2 := Nat.one_le_pow _ _ h6
    zify [e1, e2, h5, h6, h4.le]
    ring

theorem card_le_fBound_half (hO : Ext_Orders) (hT : Ext_CyclicTori) (hD : Ext_Dickson) {n : ℕ}
    (hn : 19 ≤ n) (d : ValidLieTypeIndex) (hh : d.val.UsesHalfFrobenius) (ht : d.val ≠ .tits)
    (hc : IsCandidate n d.Group) (hrP : d.val.characteristic ∉ PSet n) :
    (PSet n).card ≤ fBound d.val := by
  have hord := hO d
  have hdv : ∀ p ∈ PSet n, p ∣ lieOrder d.val := fun p hp ↦ hord ▸ hc.2.1 p hp
  have hsq : ∀ p ∈ PSet n, ¬ p ^ 2 ∣ lieOrder d.val := fun p hp h ↦
    PSet.sq_not_dvd (by omega) hp (((hord ▸ h).trans hc.1).trans
      (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
  have big : ∀ p ∈ PSet n, p.Prime ∧ 10 ≤ p := fun p hp ↦ by
    have := mem_PSet.1 hp; exact ⟨this.1, by omega⟩
  have nr : ∀ p ∈ PSet n, ∀ k : ℕ, ¬ p ∣ d.val.characteristic ^ k := by
    intro p hp k h
    have := (Nat.prime_dvd_prime_iff_eq (big p hp).1 d.val.characteristic_prime).1
      ((big p hp).1.dvd_of_dvd_pow h)
    exact hrP (this ▸ hp)
  -- two members of `P` do not divide the order of one element
  have cyc : ∀ c : ℕ, c ≠ 0 → (∃ x : d.Group, orderOf x = c) → ∀ p ∈ PSet n, ∀ p' ∈ PSet n,
      p ∣ c → p' ∣ c → p = p' := by
    intro c hc0 hx p hp p' hp' h1 h2
    by_contra hne
    exact hc.2.2 p hp p' hp' hne (exists_order_of_cyclic hc0 (big p hp).1 (big p' hp').1 hne h1 h2 hx)
  obtain ⟨d, hv⟩ := d
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  cases d with
  | suzuki m =>
    simp only [LieTypeIndex.characteristic_suzuki] at nr
    have hT := (hT ⟨.suzuki m, hv⟩ m).1 rfl
    have h2 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    have h3 : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 1 < 2 ^ (2 * m + 1) := Nat.one_lt_two_pow (by omega)
    refine (card_le_of_cover (C := {2 ^ (2 * m + 1) - 1, 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1,
      2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)}) ?_ ?_).trans card_le_three
    · intro p hp
      have h1 := hdv p hp
      simp only [lieOrder, inndiagOrder, diagNumber, Nat.div_one] at h1
      rw [suzuki_factor, ← pow_mul] at h1
      have hpp := (big p hp).1
      have h1 := (hpp.dvd_mul.1 h1).resolve_left (nr p hp _)
      rcases hpp.dvd_mul.1 h1 with h1 | h1
      · rcases hpp.dvd_mul.1 h1 with h1 | h1
        · exact ⟨_, by simp, h1⟩
        · exact ⟨_, by simp, h1⟩
      · exact ⟨_, by simp, h1⟩
    · intro c hcC p hp p' hp' h1 h5
      refine cyc c ?_ (hT c (by simpa using hcC)) p hp p' hp' h1 h5
      simp only [mem_insert, mem_singleton] at hcC
      rcases hcC with rfl | rfl | rfl <;> omega
  | reeG2 m =>
    simp only [LieTypeIndex.characteristic_reeG2] at nr
    have hT := (hT ⟨.reeG2 m, hv⟩ m).2.1 rfl
    have h3 : 3 ^ (m + 1) ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 27 ≤ 3 ^ (2 * m + 1) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let F := GaloisField 3 (2 * m + 1)
    have hF : Nat.card F = 3 ^ (2 * m + 1) := GaloisField.card 3 _ (by omega)
    haveI : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; omega)
    obtain ⟨j, hj⟩ := hT.2 F hF
    obtain ⟨A, B, hA, hB, hA1, hB1, -⟩ := hD F 3 (by omega)
    have cyclic : ∀ (E : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) (c : ℕ),
        IsCyclic E → Nat.card E * Nat.gcd 2 (Nat.card F - 1) = c → c ≠ 0 → ∀ p ∈ PSet n,
        ∀ p' ∈ PSet n, p ∣ c → p' ∣ c → p = p' := by
      intro E c hE hEc hc0 p hp p' hp' h1 h2
      have hg : Nat.gcd 2 (Nat.card F - 1) ∣ 2 := Nat.gcd_dvd_left _ _
      have hr : ∀ r ∈ PSet n, r ∣ c → r ∣ Nat.card E := by
        intro r hr h
        rw [← hEc] at h
        refine ((big r hr).1.dvd_mul.1 h).resolve_right fun h ↦ ?_
        have := Nat.le_of_dvd two_pos (h.trans hg)
        have := (big r hr).2; omega
      obtain ⟨g, hg⟩ := hE.exists_generator
      have hE0 : Nat.card E ≠ 0 := by rintro h; rw [h, zero_mul] at hEc; exact hc0 hEc.symm
      refine cyc (Nat.card E) hE0 ⟨j (1, (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)), ?_⟩
        p hp p' hp' (hr p hp h1) (hr p' hp' h2)
      rw [orderOf_injective j hj, Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left,
        Subgroup.orderOf_coe]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    refine (card_le_of_cover (C := {3 ^ (2 * m + 1) - 1, 3 ^ (2 * m + 1) + 1,
      3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1, 3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1)}) ?_ ?_).trans card_le_four
    · intro p hp
      have h1 := hdv p hp
      simp only [lieOrder, inndiagOrder, diagNumber, Nat.div_one] at h1
      rw [reeG2_factor, ← pow_mul] at h1
      have hpp := (big p hp).1
      have h1 := (hpp.dvd_mul.1 h1).resolve_left (nr p hp _)
      rcases hpp.dvd_mul.1 h1 with h1 | h1
      · rcases hpp.dvd_mul.1 h1 with h1 | h1
        · exact ⟨_, by simp, h1⟩
        · rcases hpp.dvd_mul.1 h1 with h1 | h1
          · exact ⟨_, by simp, h1⟩
          · exact ⟨_, by simp, h1⟩
      · exact ⟨_, by simp, h1⟩
    · intro c hcC p hp p' hp' h1 h5
      simp only [mem_insert, mem_singleton] at hcC
      rcases hcC with rfl | rfl | rfl | rfl
      · exact cyclic A _ hA (by rw [hA1, hF]) (by omega) p hp p' hp' h1 h5
      · exact cyclic B _ hB (by rw [hB1, hF]) (by omega) p hp p' hp' h1 h5
      · exact cyc _ (by omega) (hT.1 _ (by simp)) p hp p' hp' h1 h5
      · exact cyc _ (by omega) (hT.1 _ (by simp)) p hp p' hp' h1 h5
  | reeF4 m =>
    simp only [LieTypeIndex.characteristic_reeF4] at nr
    have hT := (hT ⟨.reeF4 m, hv⟩ m).2.2 rfl
    obtain ⟨u, a, b, c, hu, ha, hb, hc', ha0, hb0, hc0, hord'⟩ := reeF4_factor m
    refine (card_le_of_cover (C := {a, b, c}) ?_ ?_).trans card_le_three
    · intro p hp
      have hpp := (big p hp).1
      have h1 := hdv p hp
      have h2 := hsq p hp
      simp only [hord'] at h1 h2
      rcases hpp.dvd_mul.1 h1 with h1 | h1
      · exfalso
        rcases hpp.dvd_mul.1 h1 with h1 | h1
        · rw [hu, ← pow_mul] at h1; exact nr p hp _ h1
        · exact h2 (((pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h1) 2).mul_left _).mul_right _)
      · rcases hpp.dvd_mul.1 h1 with h1 | h1
        · exact ⟨_, by simp, h1⟩
        · rcases hpp.dvd_mul.1 h1 with h1 | h1
          · exact ⟨_, by simp, h1⟩
          · exact ⟨_, by simp, h1⟩
    · intro x hx p hp p' hp' h1 h5
      simp only [mem_insert, mem_singleton] at hx
      refine cyc x ?_ (hT x ?_) p hp p' hp' h1 h5
      · rcases hx with rfl | rfl | rfl <;> assumption
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hu, ← ha, ← hb, ← hc']
        exact hx
  | tits => exact absurd rfl ht
  | _ => exact absurd hh (by simp)

/-- **4.2**, `|P| ≤ f(T)`. -/
theorem alt_4_2_P : Alt_4_2_P := by
  intro hO hQ hB hT hD n hn h3 d ht hc
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  have hrP : d.val.characteristic ∉ PSet n := by
    intro h
    have := (alt_4_1_char n (by omega) d.val d.2 hdv
      (fun p hp ↦ by rw [← hO d]; exact hc.2.1 p hp) h).2.2
    omega
  by_cases hh : d.val.UsesHalfFrobenius
  · exact card_le_fBound_half hO hT hD hn d hh ht hc hrP
  · have ne : ∀ p ∈ PSet n, p ≠ d.val.characteristic := fun p hp h ↦ hrP (h ▸ hp)
    have h1 := alt_4_1 hO hQ hB n hn d hh hc
    have h2 : (PSet n).card ≤ (expOneTable d.val).card := by
      refine card_le_card_of_injOn (fun p ↦ orderOf (d.val.fieldOrder : ZMod p)) (fun p hp ↦ ?_) ?_
      · exact (alt_4_2 d.val d.2 hh).1 _ (h1 p hp (ne p hp)).2.1
      · intro p hp p' hp' h
        by_contra hne
        exact (h1 p hp (ne p hp)).2.2.2 p' hp' (ne p' hp') (Ne.symm hne) h.symm
    refine h2.trans (le_of_eq ?_)
    obtain ⟨d, hv⟩ := d
    cases d <;> first | rfl | exact absurd trivial hh

end Kourovka.Blueprint
