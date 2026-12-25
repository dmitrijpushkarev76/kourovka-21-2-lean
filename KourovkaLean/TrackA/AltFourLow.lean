import KourovkaLean.TrackA.AltFourFour

/-!
# Vol. II, Part II, 4.5 and 4.6: `T` of Lie type, `19 ≤ n ≤ 70`

One kernel computation replaces the case lists of the source: for every type with `N ≤ 68` and
`f(T) ≥ |P|`, and every `r^a` with `r^(aN) ∣ n!/2`, no class `e` has `r^(ae) ≡ 1` modulo 37 (resp. 19).
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

set_option maxRecDepth 100000

/-- The largest `n ≤ 70` with `|P| ≤ f`, `n ≥ 37`. -/
def T45 (f : ℕ) : ℕ := if f ≤ 4 then 40 else if f = 5 then 46 else if f = 6 then 58 else
  if f = 7 then 66 else 70

/-- The largest `n ≤ 36` with `|P| ≤ f`, `n ≥ 19`. -/
def T46 (f : ℕ) : ℕ := if f ≤ 3 then 28 else 36

theorem T45_spec : ∀ n ≤ 70, 37 ≤ n → 4 ≤ (PSet n).card ∧ (PSet n).card ≤ 8 ∧
    ∀ f ≤ 8, (PSet n).card ≤ f → n ≤ T45 f := by decide +kernel

theorem T46_spec : ∀ n ≤ 36, 19 ≤ n → 3 ≤ (PSet n).card ∧ (PSet n).card ≤ 8 ∧
    ∀ f ≤ 8, (PSet n).card ≤ f → n ≤ T46 f := by decide +kernel

/-- The computation for one type with the exponent `N` and the set of classes `E`. -/
def chkLow (p₀ cm : ℕ) (T : ℕ → ℕ) (N : ℕ) (E : Finset ℕ) : Bool :=
  decide (E.card < cm) || (List.range 69).all fun a ↦ decide (a = 0) || decide (68 < a * N) ||
    (List.range 71).all fun r ↦ !decide r.Prime || decide (r = p₀) ||
      !decide (r ^ (a * N) ∣ (T E.card).factorial / 2) || decide (∀ e ∈ E, r ^ (a * e) % p₀ ≠ 1)

theorem chkLow_spec {p₀ cm N : ℕ} {T : ℕ → ℕ} {E : Finset ℕ} (h : chkLow p₀ cm T N E = true)
    (hE : cm ≤ E.card) {a r : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) (haN : a * N ≤ 68) (hr : r.Prime)
    (hr70 : r ≤ 70) (hrp : r ≠ p₀) (hd : r ^ (a * N) ∣ (T E.card).factorial / 2) {e : ℕ}
    (he : e ∈ E) : r ^ (a * e) % p₀ ≠ 1 := by
  have ha2 : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  rw [chkLow, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h1 := h.resolve_left (by omega) a (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true] at h1
  have h2 := h1.resolve_left (by omega) r (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact absurd hr h2
  · exact absurd h2 hrp
  · exact absurd hd h2
  · exact h2 e he

def EA (n : ℕ) : Finset ℕ :=
  if n = 1 then {1, 2} else (Icc 1 (n + 1)).filter fun e ↦ n + 1 < 2 * e
def E2A (n : ℕ) : Finset ℕ := ((Icc 1 (n + 1)).filter fun j ↦ n + 1 < 2 * j).image twistClass
def EB (l : ℕ) : Finset ℕ :=
  (Icc 1 (2 * l)).filter fun e ↦ l < 2 * Item4.eta e ∧ Item4.eta e ≤ l
def ED (l : ℕ) : Finset ℕ :=
  (Icc 1 (2 * l)).filter fun e ↦ l - 1 < 2 * Item4.eta e ∧ Item4.eta e ≤ l

/-- Both computations for one type. -/
def chkBoth (N : ℕ) (E : Finset ℕ) : Bool := chkLow 37 4 T45 N E && chkLow 19 3 T46 N E

theorem chkA : ∀ n < 12, 1 ≤ n → chkBoth (n * (n + 1) / 2) (EA n) = true ∧
    chkBoth (n * (n + 1) / 2) (E2A n) = true := by decide +kernel
theorem chkB : ∀ l < 9, 1 ≤ l → chkBoth (l ^ 2) (EB l) = true := by decide +kernel
theorem chkD : ∀ l < 9, 4 ≤ l → chkBoth (l * (l - 1)) (ED l) = true := by decide +kernel
theorem chkE : chkBoth 36 {5, 8, 9, 12} = true ∧ chkBoth 36 {8, 10, 12, 18} = true ∧
    chkBoth 63 {5, 7, 8, 9, 10, 12, 14, 18} = true ∧ chkBoth 6 {3, 6} = true ∧
    chkBoth 12 {12} = true ∧ chkBoth 24 {8, 12} = true := by decide +kernel

theorem chk_lie (d : LieTypeIndex) (hd : d.Valid) (hh : ¬ d.UsesHalfFrobenius) (hN : lieN d ≤ 68) :
    chkBoth (lieN d) (expOneTable d) = true := by
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hA : ∀ n : ℕ, n * (n + 1) / 2 ≤ 68 → n < 12 := fun n h ↦ by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    exact mul_succ_lt (K := 136) (by omega) (by norm_num)
  cases d with
  | A n q => exact (chkA n (hA n hN) hs.1).1
  | twistedA n q => exact (chkA n (hA n hN) (by omega)).2
  | B l q => exact chkB l (sq_lt_of (K := 68) hN (by norm_num)) (by omega)
  | C l q => exact chkB l (sq_lt_of (K := 68) hN (by norm_num)) (by omega)
  | D l q | twistedD l q =>
    refine chkD l ?_ (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp only [lieN, Nat.add_sub_cancel] at hN
    have := mul_succ_lt (m := k) (M := 8) (K := 68) (by rw [mul_comm]; exact hN) (by norm_num)
    omega
  | E6 q => exact chkE.1
  | twistedE6 q => exact chkE.2.1
  | E7 q => exact chkE.2.2.1
  | G2 q => exact chkE.2.2.2.1
  | trialityD4 q => exact chkE.2.2.2.2.1
  | F4 q => exact chkE.2.2.2.2.2
  | E8 q => exact absurd hN (by simp [lieN])
  | suzuki m | reeG2 m | reeF4 m | tits => exact absurd trivial hh

theorem fBound_eq (d : LieTypeIndex) (hh : ¬ d.UsesHalfFrobenius) :
    fBound d = (expOneTable d).card := by
  cases d <;> first | rfl | exact absurd trivial hh

/-- The case of the ordinary and graph-twisted types. -/
theorem low_ordinary (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hB : Ext_BroueMalle)
    (hCT : Ext_CyclicTori) (hD : Ext_Dickson) {n p₀ cm : ℕ} {T : ℕ → ℕ} (hn : 19 ≤ n) (hn70 : n ≤ 70)
    (h₀ : p₀ ∈ PSet n) (hcm : cm ≤ (PSet n).card) (h3 : 3 ≤ (PSet n).card)
    (h8 : (PSet n).card ≤ 8) (hT : ∀ f, (PSet n).card ≤ f → n ≤ T f)
    (d : ValidLieTypeIndex) (hh : ¬ d.val.UsesHalfFrobenius) (hc : IsCandidate n d.Group)
    (hk : lieN d.val ≤ 68 → chkLow p₀ cm T (lieN d.val) (expOneTable d.val) = true) : False := by
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  have ht : d.val ≠ .tits := by intro h; rw [h] at hh; exact hh trivial
  have hf := alt_4_2_P hO hQ hB hCT hD n hn h3 d ht hc
  rw [fBound_eq _ hh] at hf
  have hrP : d.val.characteristic ∉ PSet n := by
    intro h
    have := (alt_4_1_char n (by omega) d.val d.2 hdv
      (fun p hp ↦ by rw [← hO d]; exact hc.2.1 p hp) h).2.2
    omega
  have hrp : d.val.characteristic ≠ p₀ := fun h ↦ hrP (h ▸ h₀)
  have hr := d.val.characteristic_prime
  have ha := fieldExponent_pos d.val
  have hN := lieN_pos d.val d.2
  obtain ⟨-, -, h21⟩ := alt_2_1 d.val d.2
  obtain ⟨a1, a2⟩ := h21 n (by omega) hdv
  have haN : d.val.fieldExponent * lieN d.val ≤ 68 := by
    by_cases h2 : d.val.characteristic = 2
    · have := a2 h2; omega
    · have h4 : 2 * (d.val.fieldExponent * lieN d.val) ≤
          (d.val.characteristic - 1) * (d.val.fieldExponent * lieN d.val) :=
        Nat.mul_le_mul_right _ (by have := hr.two_le; omega)
      omega
  have hN68 : lieN d.val ≤ 68 := (Nat.le_mul_of_pos_left _ ha).trans haN
  obtain ⟨m, hm, -⟩ := lieOrder_form d.val d.2
  have hpw : d.val.characteristic ^ (d.val.fieldExponent * lieN d.val) ∣ n.factorial / 2 :=
    (Dvd.intro _ hm.symm).trans hdv
  have hr70 : d.val.characteristic ≤ 70 := by
    refine (hr.dvd_factorial.1 ?_).trans hn70
    exact ((dvd_pow_self _ (Nat.mul_pos ha hN).ne').trans hpw).trans
      (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
  obtain ⟨-, he, hord, -⟩ := alt_4_1 hO hQ hB n hn d hh hc p₀ h₀ (Ne.symm hrp)
  have he' := (alt_4_2 d.val d.2 hh).1 _ he
  refine chkLow_spec (hk hN68) (hcm.trans hf) ha hN haN hr hr70 hrp
    (hpw.trans (half_factorial_dvd (by omega) (hT _ hf))) he' ?_
  rw [orderOf_dvd_iff_pow_eq_one] at hord
  have h5 : ((d.val.characteristic ^ (d.val.fieldExponent *
      orderOf (d.val.fieldOrder : ZMod p₀)) : ℕ) : ZMod p₀) = ((1 : ℕ) : ZMod p₀) := by
    push_cast; exact hord
  rw [ZMod.natCast_eq_natCast_iff'] at h5
  rw [h5, Nat.mod_eq_of_lt (mem_PSet.1 h₀).1.one_lt]

theorem reeG2_low : ∀ m < 3, 1 ≤ m →
    ¬ (lieOrder (.reeG2 m) ∣ Nat.factorial 40 / 2 ∧ 31 ∣ lieOrder (.reeG2 m)) ∧
    ¬ lieOrder (.reeG2 m) ∣ Nat.factorial 36 / 2 := by decide +kernel

theorem suzuki_low : ∀ m < 7, 1 ≤ m →
    ¬ (lieOrder (.suzuki m) ∣ Nat.factorial 28 / 2 ∧ 19 ∣ lieOrder (.suzuki m)) := by decide +kernel

/-- **4.5.** -/
theorem alt_4_5 : Alt_4_5 := by
  intro hO hQ hB hCT hD n hn hn70 d ht hc
  obtain ⟨h4, h8, hT⟩ := T45_spec n hn70 hn
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  by_cases hh : d.val.UsesHalfFrobenius
  · have hf := alt_4_2_P hO hQ hB hCT hD n (by omega) (by omega) d ht hc
    obtain ⟨-, -, h21⟩ := alt_2_1 d.val d.2
    obtain ⟨a1, -⟩ := h21 n (by omega) hdv
    have h31 : n ≤ 40 → 31 ∣ lieOrder d.val := fun h ↦ by
      rw [← hO d]; exact hc.2.1 31 (mem_PSet.2 ⟨by norm_num, by omega, by omega⟩)
    obtain ⟨d, hv⟩ := d
    have hs := hv.1
    rw [LieTypeIndex.inStandardRange_iff] at hs
    cases d with
    | suzuki m => simp only [fBound] at hf; omega
    | reeF4 m => simp only [fBound] at hf; omega
    | reeG2 m =>
      simp only [fBound] at hf
      have hn40 : n ≤ 40 := (hT 4 (by norm_num) hf).trans (by decide)
      simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2, lieN] at a1
      exact (reeG2_low m (by omega) hs).1 ⟨hdv.trans (half_factorial_dvd (by omega) hn40), h31 hn40⟩
    | tits => exact ht rfl
    | _ => exact absurd hh (by simp)
  · refine low_ordinary hO hQ hB hCT hD (p₀ := 37) (cm := 4) (T := T45) (by omega) hn70
      (mem_PSet.2 ⟨by norm_num, hn, by omega⟩) h4 (by omega) h8 (fun f hf ↦ ?_) d hh hc fun hN ↦
      (Bool.and_eq_true _ _ ▸ chk_lie d.val d.2 hh hN : _ ∧ _).1
    by_cases h : f ≤ 8
    · exact hT f h hf
    · exact hn70.trans (by simp only [T45]; split_ifs <;> omega)

/-- **4.6.** -/
theorem alt_4_6 : Alt_4_6 := by
  intro hO hQ hB hCT hD n hn hn36 d ht hc
  obtain ⟨h3, h8, hT⟩ := T46_spec n hn36 hn
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  by_cases hh : d.val.UsesHalfFrobenius
  · have hf := alt_4_2_P hO hQ hB hCT hD n (by omega) (by omega) d ht hc
    obtain ⟨-, -, h21⟩ := alt_2_1 d.val d.2
    obtain ⟨a1, a2⟩ := h21 n (by omega) hdv
    have h19 : 19 ∣ lieOrder d.val := by
      rw [← hO d]; exact hc.2.1 19 (mem_PSet.2 ⟨by norm_num, by omega, by omega⟩)
    obtain ⟨d, hv⟩ := d
    have hs := hv.1
    rw [LieTypeIndex.inStandardRange_iff] at hs
    cases d with
    | suzuki m =>
      simp only [fBound] at hf
      have hn28 : n ≤ 28 := (hT 3 (by norm_num) hf).trans (by decide)
      simp only [LieTypeIndex.characteristic_suzuki, LieTypeIndex.fieldExponent_suzuki, lieN] at a2
      have := a2 trivial
      exact suzuki_low m (by omega) hs ⟨hdv.trans (half_factorial_dvd (by omega) hn28), h19⟩
    | reeF4 m =>
      simp only [LieTypeIndex.characteristic_reeF4, LieTypeIndex.fieldExponent_reeF4, lieN] at a2
      have := a2 trivial
      omega
    | reeG2 m =>
      simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2, lieN] at a1
      exact (reeG2_low m (by omega) hs).2 (hdv.trans (half_factorial_dvd (by omega) hn36))
    | tits => exact ht rfl
    | _ => exact absurd hh (by simp)
  · refine low_ordinary hO hQ hB hCT hD (p₀ := 19) (cm := 3) (T := T46) hn (by omega)
      (mem_PSet.2 ⟨by norm_num, hn, by omega⟩) h3 h3 h8 (fun f hf ↦ ?_) d hh hc fun hN ↦
      (Bool.and_eq_true _ _ ▸ chk_lie d.val d.2 hh hN : _ ∧ _).2
    by_cases h : f ≤ 8
    · exact hT f h hf
    · exact hn36.trans (by simp only [T46]; split_ifs <;> omega)

end Kourovka.Blueprint
