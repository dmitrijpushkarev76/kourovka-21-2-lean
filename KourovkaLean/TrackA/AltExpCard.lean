import KourovkaLean.TrackA.AltExpOne

/-!
# Vol. II, Part II, 4.2 (the numbers `f(T)`) and the case `r ∈ P` of 4.1
-/

namespace Kourovka.Blueprint

open Allowed TauCeti Finset

set_option maxRecDepth 100000

/-- `#{e : a < 2 η(e), η(e) ≤ l}`: each `k` in the interval gives `e = 2k`, and `e = k` if `k` is odd. -/
theorem card_eta_le (a l : ℕ) :
    ((Icc 1 (2 * l)).filter fun e ↦ a < 2 * Item4.eta e ∧ Item4.eta e ≤ l).card ≤
      (l - a / 2) + ((l + 1) / 2 - (a / 2 + 1) / 2) := by
  have h : ((Icc 1 (2 * l)).filter fun e ↦ a < 2 * Item4.eta e ∧ Item4.eta e ≤ l) ⊆
      (Ioc (a / 2) l).image (fun k ↦ 2 * k) ∪
        (Ico ((a / 2 + 1) / 2) ((l + 1) / 2)).image (fun t ↦ 2 * t + 1) := by
    intro e he
    rw [mem_filter, mem_Icc, Item4.eta] at he
    simp only [mem_union, mem_image, mem_Ioc, mem_Ico]
    split_ifs at he with ho
    · obtain ⟨t, rfl⟩ := ho
      exact .inr ⟨t, by omega, rfl⟩
    · rw [Nat.not_odd_iff_even] at ho
      obtain ⟨c, rfl⟩ := ho
      exact .inl ⟨c, by omega, by omega⟩
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)
  · rw [Nat.card_Ioc]
  · rw [Nat.card_Ico]

theorem card_half (m : ℕ) : ((Icc 1 m).filter fun e ↦ m < 2 * e).card = (m + 1) / 2 := by
  have : ((Icc 1 m).filter fun e ↦ m < 2 * e) = Ioc (m / 2) m := by
    ext e; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [this, Nat.card_Ioc]; omega

theorem fBound_A (n : ℕ) (hn : 2 ≤ n) (q : PrimePower) :
    fBound (.A n q) = (n + 2) / 2 ∧ fBound (.twistedA n q) = (n + 2) / 2 := by
  constructor
  · simp only [fBound, expOneTable]
    rw [if_neg (by omega), card_half]
  · simp only [fBound, expOneTable]
    rw [card_image_of_injOn, card_half]
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at ha hb
    rw [← twistClass_twistClass ha.1.1, ← twistClass_twistClass hb.1.1]
    exact congrArg twistClass hab

theorem fBound_B (l : ℕ) (q : PrimePower) :
    4 * fBound (.B l q) ≤ 3 * l + 5 ∧ 4 * fBound (.C l q) ≤ 3 * l + 5 := by
  have h := card_eta_le l l
  simp only [fBound, expOneTable]
  omega

theorem fBound_D (l : ℕ) (q : PrimePower) :
    4 * fBound (.D l q) ≤ 3 * l + 8 ∧ 4 * fBound (.twistedD l q) ≤ 3 * l + 8 := by
  have h := card_eta_le (l - 1) l
  simp only [fBound, expOneTable]
  omega

/-- **4.2**, the numbers. -/
theorem alt_4_2_card : Alt_4_2_card := by
  intro q
  refine ⟨rfl, fun m hm ↦ ?_, fun j hj ↦ ?_, ?_, ?_, fun l _ ↦ fBound_B l q,
    fun l _ ↦ fBound_D l q, rfl⟩
  · have h := fBound_A (m - 1) (by omega) q
    rwa [show m - 1 + 2 = m + 1 by omega] at h
  · unfold twistClass at hj
    split_ifs at hj <;> omega
  · exact (by decide +kernel : (List.range' 2 16).map (fun l ↦ ((Icc 1 (2 * l)).filter
      fun e ↦ l < 2 * Item4.eta e ∧ Item4.eta e ≤ l).card) =
        [1, 3, 3, 5, 4, 6, 6, 8, 7, 9, 9, 11, 10, 12, 12, 14])
  · exact (by decide +kernel : (List.range' 4 14).map (fun l ↦ ((Icc 1 (2 * l)).filter
      fun e ↦ l - 1 < 2 * Item4.eta e ∧ Item4.eta e ≤ l).card) =
        [4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 12, 12, 13, 14])

/-- The characteristic `r ∈ P`: then `T = PSL(2,r)`. -/
theorem alt_4_1_char : Alt_4_1_char := by
  intro n hn d hd hdv hP hr
  obtain ⟨r1, r2, r3⟩ := mem_PSet.1 hr
  have hsq := PSet.sq_not_dvd hn hr
  obtain ⟨m, hm, -⟩ := lieOrder_form d hd
  have hN := lieN_pos d hd
  have ha := fieldExponent_pos d
  have hf : n.factorial / 2 ∣ n.factorial :=
    Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))
  have h1 : d.fieldExponent * lieN d < 2 := by
    by_contra h
    exact hsq (((pow_dvd_pow _ (not_lt.1 h)).trans (Dvd.intro _ hm.symm)).trans (hdv.trans hf))
  have hN1 : lieN d = 1 := by nlinarith
  have ha1 : d.fieldExponent = 1 := by nlinarith
  obtain ⟨q, rfl⟩ := (lieN_eq_one_iff d hd).1 hN1
  rw [LieTypeIndex.fieldExponent_A] at ha1
  rw [LieTypeIndex.characteristic_A] at *
  have hodd := r1.odd_of_ne_two (by omega)
  have key : ∀ p ∈ PSet n, p ≠ q.p → 2 * p = q.p + 1 := by
    intro p hp hne
    obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
    have hpo := p1.odd_of_ne_two (by omega)
    obtain ⟨R, i1, i2, i3, -⟩ := inndiagOrder_form (.A 1 q) hd
    have h2 : p ∣ inndiagOrder (.A 1 q) :=
      (hP p hp).trans (Nat.div_dvd_of_dvd (i1 ▸ i3.mul_left _))
    simp only [inndiagOrder, q.card_def, ha1, pow_one, show 1 + 1 = 2 from rfl, Icc_self,
      prod_singleton, show 1 * 2 / 2 = 1 from rfl] at h2
    have h3 : p ∣ (q.p + 1) * (q.p - 1) := by
      have h4 := (p1.dvd_mul.1 h2).resolve_left fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq p1 r1).1 h)
      rwa [show q.p ^ 2 - 1 = (q.p + 1) * (q.p - 1) by simpa using Nat.sq_sub_sq q.p 1] at h4
    have hr2 := r1.two_le
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨v, hv⟩ := hpo
    rcases p1.dvd_mul.1 h3 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : k < 3 := by
        by_contra h
        have := Nat.mul_le_mul_left p (not_lt.1 h)
        omega
      interval_cases k <;> omega
    · have : k < 3 := by
        by_contra h
        have := Nat.mul_le_mul_left p (not_lt.1 h)
        omega
      interval_cases k <;> omega
  refine ⟨⟨q, rfl, ha1⟩, key, ?_⟩
  have h2 : PSet n ⊆ {q.p, (q.p + 1) / 2} := by
    intro p hp
    rw [mem_insert, mem_singleton]
    by_cases h : p = q.p
    · exact .inl h
    · have := key p hp h; right; omega
  exact (card_le_card h2).trans card_le_two

end Kourovka.Blueprint
