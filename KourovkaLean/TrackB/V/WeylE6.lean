import KourovkaLean.TrackB.V.WeylMat

/-!
# `weyl_E6`
-/

namespace Kourovka.Blueprint.TB5

open Polynomial Matrix TauCeti.DynkinType

/-! ### `E6` -/

local notation "W6" => e6MinusculeWeight

theorem e6_bd (i : Fin 27) (c : Fin 6) : -1 ≤ W6 i c ∧ W6 i c ≤ 1 := by
  rcases e6MinusculeWeight_apply_eq_neg_one_or_eq_zero_or_eq_one i c with h | h | h <;> omega

theorem e6_ne (i : Fin 27) (h : ∀ c, W6 i c = 0) : False := by
  revert i; decide +kernel

/-- The end of the argument for `E6`: a fixed weight. -/
theorem e6_fixed {D : Matrix (Fin 6) (Fin 6) ℚ} {τ : Equiv.Perm (Fin 27)} (h : Act W6 D τ)
    (h12 : ∀ i, (⇑τ)^[12] i = i) (h4 : ∀ i, (⇑τ)^[4] i = i → (⇑τ)^[2] i = i)
    (h6 : ∀ i, (⇑τ)^[6] i = i → (⇑τ)^[2] i = i) {i : Fin 27} (hi : τ i = i) : D ^ 2 = 1 := by
  classical
  have hS : ∀ j, e6Adj i j = true → e6Adj i (τ j) = true := by
    intro j hj
    obtain ⟨k, hk⟩ := (e6Adj_iff i j).1 hj
    refine (e6Adj_iff i _).2 ⟨τ k, fun c ↦ ?_⟩
    have e : (fun c ↦ (W6 i c : ℚ)) + (fun c ↦ (W6 j c : ℚ)) + (fun c ↦ (W6 k c : ℚ)) = 0 :=
      funext fun c ↦ by simp only [Pi.add_apply, Pi.zero_apply]; exact_mod_cast hk c
    have h2 := congrFun (congrArg (D *ᵥ ·) e) c
    simp only [Matrix.mulVec_add, h i, h j, h k, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, hi] at h2
    exact_mod_cast h2
  have hSk : ∀ a j, e6Adj i j = true → e6Adj i ((⇑τ)^[a] j) = true := by
    intro a
    induction a with
    | zero => exact fun j hj ↦ hj
    | succ a ih => intro j hj; rw [Function.iterate_succ_apply']; exact hS _ (ih j hj)
  have h2 : ∀ j, e6Adj i j = true → (⇑τ)^[2] j = j := by
    intro j hj
    by_contra hne
    have hp : Function.minimalPeriod τ j ∣ 12 := Function.IsPeriodicPt.minimalPeriod_dvd (h12 j)
    have hdv : ∀ a, Function.minimalPeriod τ j ∣ a → (⇑τ)^[a] j = j := fun a ha ↦
      (Function.isPeriodicPt_minimalPeriod τ j).trans_dvd ha
    have hm : Function.minimalPeriod τ j = 12 := by
      have h7 : ∀ m, m ∣ 12 → m = 12 ∨ m ∣ 4 ∨ m ∣ 6 := by
        intro m hm
        have := Nat.le_of_dvd (by norm_num) hm
        interval_cases m <;> revert hm <;> decide
      rcases h7 _ hp with h8 | h8 | h8
      · exact h8
      · exact (hne (h4 j (hdv _ h8))).elim
      · exact (hne (h6 j (hdv _ h8))).elim
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := τ) (x := j)
    rw [hm] at hinj
    have hc : ((Finset.range 12).image fun a ↦ (⇑τ)^[a] j).card = 12 := by
      rw [Finset.card_image_of_injOn (by simpa [Set.InjOn] using hinj), Finset.card_range]
    have hle : ((Finset.range 12).image fun a ↦ (⇑τ)^[a] j) ⊆
        Finset.univ.filter fun j ↦ e6Adj i j = true := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSk a j hj⟩
    have := Finset.card_le_card hle
    rw [hc, e6Adj_card] at this
    omega
  have hi2 : (⇑τ)^[2] i = i := by simp [hi]
  refine eq_one_of_fix span_range_e6MinusculeWeight_eq_top fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; rw [h.pow, hi2]
  by_cases hj : e6Adj i j = true
  · rw [h.pow, h2 j hj]
  · have e : (2 : ℚ) • (fun c ↦ (W6 j c : ℚ)) = (3 : ℚ) • (fun c ↦ (W6 i c : ℚ)) +
        ∑ k, if e6Adj i k = true ∧ ¬ e6Adj j k = true then (fun c ↦ (W6 k c : ℚ)) else 0 := by
      funext c
      have h3 := congrArg (Int.cast : ℤ → ℚ) (e6_span i j hji hj c)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      push_cast at h3
      rw [h3]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have h5 : (2 : ℚ) • (D ^ 2 *ᵥ fun c ↦ (W6 j c : ℚ)) = (2 : ℚ) • fun c ↦ (W6 j c : ℚ) := by
      rw [← Matrix.mulVec_smul, e, Matrix.mulVec_add, Matrix.mulVec_smul, h.pow, hi2,
        Matrix.mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [h.pow, h2 k hk.1]
      · exact Matrix.mulVec_zero _
    exact smul_right_injective _ (two_ne_zero) h5

theorem e6_twelve {D : Matrix (Fin 6) (Fin 6) ℚ} {τ : Equiv.Perm (Fin 27)} (h : Act W6 D τ)
    {p : ℚ[X]} (hp : aeval D p = 0) (hd : p ∣ X ^ 24 - X ^ 12 - X ^ 12 + 1) (i : Fin 27) :
    (⇑τ)^[12] i = i := by
  obtain ⟨r, hr⟩ := hd
  have h0 : aeval D (X ^ 24 - X ^ 12 - X ^ 12 + 1 : ℚ[X]) = 0 := by rw [hr, map_mul, hp, zero_mul]
  have key : ∀ j c, W6 ((⇑τ)^[24] j) c - W6 ((⇑τ)^[12] j) c - W6 ((⇑τ)^[12] j) c + W6 j c = 0 := by
    intro j c
    have := ev_zero h0 (fun c ↦ (W6 j c : ℚ)) c
    simp only [map_add, map_sub, ev_X h, ev_1 h] at this
    exact_mod_cast this
  refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
  have k0 := key i c
  have k1 := key ((⇑τ)^[12] i) c
  simp only [it_add, Nat.reduceAdd] at k1
  have b0 := e6_bd i c
  have b3 := e6_bd ((⇑τ)^[36] i) c
  omega

theorem weyl_E6 {D : Matrix (Fin 6) (Fin 6) ℚ} {τ : Equiv.Perm (Fin 27)} (h : Act W6 D τ)
    {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) (hs : (l.map Nat.totient).sum = 6)
    (hc : D.charpoly = (l.map fun i ↦ cyclotomic i ℚ).prod) (h12 : 12 ∈ l) : l = {12, 3} := by
  classical
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h12
  rw [Multiset.map_cons, Multiset.sum_cons, show Nat.totient 12 = 4 by decide +kernel] at hs
  rw [Multiset.map_cons, Multiset.prod_cons] at hc
  have hch := D.aeval_self_charpoly
  -- a fixed point of `τ³`
  have fix3 : (∀ i, (⇑τ)^[12] i = i) → ∃ i, (⇑τ)^[3] i = i := by
    intro h1
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 := Equiv.Perm.card_fixedPoints_modEq (f := (⇑τ)^[3]) (p := 2) (n := 2) (by
      rw [← Function.iterate_mul]; exact funext h1)
    by_contra h3
    push Not at h3
    have h4 : IsEmpty ((⇑τ)^[3]).fixedPoints := ⟨fun x ↦ h3 x.1 x.2⟩
    rw [Fintype.card_eq_zero_iff.2 h4, Fintype.card_fin] at h2
    exact absurd h2 (by decide)
  have nd : D ^ 2 ≠ 1 := by
    intro h2
    have h3 : cyclotomic 12 ℚ ∣ X ^ 2 - 1 := TB4.eig_dvd (B := D) (by simp [h2])
      (cyclotomic.irreducible_rat (by norm_num)) (cyclotomic.monic _ _) (hc ▸ dvd_mul_right _ _)
    have h4 := natDegree_le_of_dvd h3 (by
      intro h5
      have := congrArg (eval 0) h5
      simp at this)
    rw [natDegree_cyclotomic, show Nat.totient 12 = 4 by decide +kernel,
      show (X ^ 2 - 1 : ℚ[X]) = X ^ 2 - Polynomial.C 1 by simp, natDegree_X_pow_sub_C] at h4
    omega
  rcases two_list (fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)) (by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · -- `Φ12 Φ4`
    exfalso
    rw [Multiset.map_singleton, Multiset.prod_singleton, q12, q4] at hc
    have e : (X ^ 4 - X ^ 2 + 1) * (X ^ 2 + 1) = (X ^ 6 + 1 : ℚ[X]) := by ring
    rw [hc, e] at hch
    have key : ∀ j c, W6 ((⇑τ)^[6] j) c + W6 j c = 0 := by
      intro j c
      have := ev_zero hch (fun c ↦ (W6 j c : ℚ)) c
      simp only [map_add, ev_X h, ev_1 h] at this
      exact_mod_cast this
    obtain ⟨i, hi⟩ := fix3 (e6_twelve h hch ⟨X ^ 18 - X ^ 12 - X ^ 6 + 1, by ring⟩)
    refine e6_ne i fun c ↦ ?_
    have h1 := key i c
    rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, hi, hi] at h1
    omega
  · -- `Φ12 Φ6`
    exfalso
    rw [Multiset.map_singleton, Multiset.prod_singleton, q12, q6] at hc
    have e : (X ^ 4 - X ^ 2 + 1) * (X ^ 2 - X + 1) = (X ^ 6 - X ^ 5 + X ^ 3 - X + 1 : ℚ[X]) := by ring
    rw [hc, e] at hch
    have key : ∀ j c, W6 ((⇑τ)^[6] j) c - W6 ((⇑τ)^[5] j) c + W6 ((⇑τ)^[3] j) c -
        W6 ((⇑τ)^[1] j) c + W6 j c = 0 := by
      intro j c
      have := ev_zero hch (fun c ↦ (W6 j c : ℚ)) c
      simp only [map_add, map_sub, ev_X h, ev_X1 h, ev_1 h] at this
      exact_mod_cast this
    obtain ⟨i, hi⟩ := fix3 (e6_twelve h hch
      ⟨(X ^ 3 - 1) * (X + 1) * (X ^ 2 + 1) * (X ^ 12 - 1), by ring⟩)
    have p : ∀ a, (⇑τ)^[a + 3] i = (⇑τ)^[a] i := fun a ↦ by
      rw [Function.iterate_add_apply, hi]
    refine e6_ne i fun c ↦ ?_
    have h1 := key i c
    have h2 := key ((⇑τ)^[1] i) c
    have h3 := key ((⇑τ)^[2] i) c
    simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3
    omega
  · -- `Φ12 Φ1²`
    exfalso
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, q12, cyclotomic_one] at hc
    have e : (X ^ 4 - X ^ 2 + 1) * ((X - 1) * (X - 1)) =
        (X ^ 6 - X ^ 5 - X ^ 5 + X ^ 3 + X ^ 3 - X - X + 1 : ℚ[X]) := by ring
    rw [hc, e] at hch
    have key : ∀ j c, W6 ((⇑τ)^[6] j) c - W6 ((⇑τ)^[5] j) c - W6 ((⇑τ)^[5] j) c + W6 ((⇑τ)^[3] j) c +
        W6 ((⇑τ)^[3] j) c - W6 ((⇑τ)^[1] j) c - W6 ((⇑τ)^[1] j) c + W6 j c = 0 := by
      intro j c
      have := ev_zero hch (fun c ↦ (W6 j c : ℚ)) c
      simp only [map_add, map_sub, ev_X h, ev_X1 h, ev_1 h] at this
      exact_mod_cast this
    have t12 := e6_twelve h hch ⟨(X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 1) * (X ^ 2 + 1) *
      (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1), by ring⟩
    obtain ⟨i, hi⟩ := fix3 t12
    refine nd (e6_fixed h t12 (fun j hj ↦ ?_) (fun j hj ↦ ?_) (i := i) ?_)
    · have p : ∀ a, (⇑τ)^[a + 4] j = (⇑τ)^[a] j := fun a ↦ by rw [Function.iterate_add_apply, hj]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key j c
      have h2 := key ((⇑τ)^[1] j) c
      have h3 := key ((⇑τ)^[2] j) c
      have h4 := key ((⇑τ)^[3] j) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3 h4
      omega
    · have p : ∀ a, (⇑τ)^[a + 6] j = (⇑τ)^[a] j := fun a ↦ by rw [Function.iterate_add_apply, hj]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key j c
      have h2 := key ((⇑τ)^[1] j) c
      have h3 := key ((⇑τ)^[2] j) c
      have h4 := key ((⇑τ)^[3] j) c
      have h5 := key ((⇑τ)^[4] j) c
      have h6 := key ((⇑τ)^[5] j) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3 h4 h5 h6
      omega
    · have p : ∀ a, (⇑τ)^[a + 3] i = (⇑τ)^[a] i := fun a ↦ by rw [Function.iterate_add_apply, hi]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key i c
      have h2 := key ((⇑τ)^[1] i) c
      have h3 := key ((⇑τ)^[2] i) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3
      change W6 ((⇑τ)^[1] i) c = _
      omega
  · -- `Φ12 Φ1 Φ2`
    exfalso
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, q12, cyclotomic_one, cyclotomic_two] at hc
    have e : (X ^ 4 - X ^ 2 + 1) * ((X - 1) * (X + 1)) =
        (X ^ 6 - X ^ 4 - X ^ 4 + X ^ 2 + X ^ 2 - 1 : ℚ[X]) := by ring
    rw [hc, e] at hch
    have key : ∀ j c, W6 ((⇑τ)^[6] j) c - W6 ((⇑τ)^[4] j) c - W6 ((⇑τ)^[4] j) c + W6 ((⇑τ)^[2] j) c +
        W6 ((⇑τ)^[2] j) c - W6 j c = 0 := by
      intro j c
      have := ev_zero hch (fun c ↦ (W6 j c : ℚ)) c
      simp only [map_add, map_sub, ev_X h, ev_X1 h, ev_1 h] at this
      exact_mod_cast this
    have t12 := e6_twelve h hch ⟨(X ^ 4 + X ^ 2 + 1) * (X ^ 2 + 1) * (X ^ 12 - 1), by ring⟩
    obtain ⟨i, hi⟩ := fix3 t12
    refine nd (e6_fixed h t12 (fun j hj ↦ ?_) (fun j hj ↦ ?_) (i := i) ?_)
    · have p : ∀ a, (⇑τ)^[a + 4] j = (⇑τ)^[a] j := fun a ↦ by rw [Function.iterate_add_apply, hj]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key j c
      have h3 := key ((⇑τ)^[2] j) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h3
      omega
    · have p : ∀ a, (⇑τ)^[a + 6] j = (⇑τ)^[a] j := fun a ↦ by rw [Function.iterate_add_apply, hj]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key j c
      have h3 := key ((⇑τ)^[2] j) c
      have h5 := key ((⇑τ)^[4] j) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h3 h5
      omega
    · have p : ∀ a, (⇑τ)^[a + 3] i = (⇑τ)^[a] i := fun a ↦ by rw [Function.iterate_add_apply, hi]
      refine e6MinusculeWeight_injective (funext fun c ↦ ?_)
      have h1 := key i c
      have h2 := key ((⇑τ)^[1] i) c
      have h3 := key ((⇑τ)^[2] i) c
      simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3
      change W6 ((⇑τ)^[1] i) c = _
      omega
  · -- `Φ12 Φ2²`
    exfalso
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, q12, cyclotomic_two] at hc
    have e : (X ^ 4 - X ^ 2 + 1) * ((X + 1) * (X + 1)) =
        (X ^ 6 + X ^ 5 + X ^ 5 - X ^ 3 - X ^ 3 + X + X + 1 : ℚ[X]) := by ring
    rw [hc, e] at hch
    have key : ∀ j c, W6 ((⇑τ)^[6] j) c + W6 ((⇑τ)^[5] j) c + W6 ((⇑τ)^[5] j) c - W6 ((⇑τ)^[3] j) c -
        W6 ((⇑τ)^[3] j) c + W6 ((⇑τ)^[1] j) c + W6 ((⇑τ)^[1] j) c + W6 j c = 0 := by
      intro j c
      have := ev_zero hch (fun c ↦ (W6 j c : ℚ)) c
      simp only [map_add, map_sub, ev_X h, ev_X1 h, ev_1 h] at this
      exact_mod_cast this
    obtain ⟨i, hi⟩ := fix3 (e6_twelve h hch ⟨(X - 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 1) * (X ^ 2 + 1) *
      (X ^ 11 - X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + X - 1), by ring⟩)
    have p : ∀ a, (⇑τ)^[a + 3] i = (⇑τ)^[a] i := fun a ↦ by rw [Function.iterate_add_apply, hi]
    refine e6_ne i fun c ↦ ?_
    have h1 := key i c
    have h2 := key ((⇑τ)^[1] i) c
    have h3 := key ((⇑τ)^[2] i) c
    simp only [it_add, Nat.reduceAdd, p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at h1 h2 h3
    omega

end Kourovka.Blueprint.TB5
