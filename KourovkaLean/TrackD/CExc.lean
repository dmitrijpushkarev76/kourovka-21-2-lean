import KourovkaLean.TrackD.CFifty

/-!
# TEXT C, 5.3: the exceptional types, and `C_53`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open Item3 (pPart StarFails ExcType excTypes exceptional)
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem natAbs_list (l : List ℕ) (f : ℕ → ℤ) :
    (l.map f).prod.natAbs = (l.map fun i ↦ (f i).natAbs).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, ih]

theorem c53_exc {d : LieTypeIndex} (hd : d.InStandardRange) {q : PrimePower} {T : ExcType}
    {N h dn : ℕ} {W : ℤ} (hT : T ∈ excTypes)
    (hW : W = q.card ∨ (W = -q.card ∧ T = Item3.typeE6))
    (hin : inndiagOrder d = q.card ^ N * (T.degrees.map fun i ↦ (W ^ i - 1).natAbs).prod)
    (hs : N + T.degrees.sum = T.rank * (h + 1))
    (hx : (T.rank, h, dn) ∈ (2, 6, 1) :: exceptional)
    (hx2 : q.card = 2 → (T.rank, h, dn) ∈ exceptional)
    (hdn : diagNumber d ≤ dn) (hdn3 : dn ≤ 3)
    (hfg : fieldNumber d * graphNumber d ∣ 2 ^ 1 * (q.exponent * 1)) {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q.p) (hdv : p ^ e ∣ lieOrder d * lieOut d) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder d : ℝ) := by
  obtain ⟨-, -, -, rows, -, -, -, -, -, -, -, -, -, -, -, -, -, bE, -, -, -, -⟩ := Item3.textC_5
  obtain ⟨-, -, -, rE2, rE, -, -, -, -, -, -, -⟩ := rows
  have hw := two_le_card q
  have hpw := p_not_dvd_card hp hpq
  have hin' : inndiagOrder d = q.card ^ N * (T.degrees.map fun i ↦ W ^ i - 1).prod.natAbs := by
    rw [hin, natAbs_list]
  obtain ⟨hnd, hge⟩ := (by decide : ∀ T ∈ excTypes, T.degrees.Nodup ∧ ∀ i ∈ T.degrees, 2 ≤ i) T hT
  have hlow : 0.577 * (q.card : ℝ) ^ (T.rank * (h + 1)) ≤ (inndiagOrder d : ℕ) := by
    have h1 := c53_low (N := N) hw T.degrees.toFinset (fun i ↦ (W ^ i - 1).natAbs)
      (fun i hi ↦ hge i (List.mem_toFinset.1 hi)) (fun i _ ↦ by
        rcases hW with b | ⟨b, -⟩ <;> rw [b]
        · exact .inl (natAbs_pow_sub (by omega) i)
        · rw [natAbs_neg_pow_sub (by omega) i, twistedFactor]; split_ifs <;> simp)
    rw [List.prod_toFinset _ hnd, List.sum_toFinset _ hnd, List.map_id'', hs, ← hin] at h1
    · exact h1
    · intro; rfl
  have hB := bE.2 p q.card W hp hp2 hw hpw T hT hW
  have hDn : (T.rank : ℝ) * ((h : ℝ) + 1) = ((T.rank * (h + 1) : ℕ) : ℝ) := by push_cast; ring
  rcases card_cases q with h3 | ⟨h2, -⟩
  · refine c53_core hd (rE q.card h3 _ hx) hDn hw hin' hp hp2 hpw ?_ q.exponent_pos
      (two_pow_exp q) hfg le_rfl (by norm_num) (by exact_mod_cast hdn) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]; exact hB
  · have h7 := rE2 _ (hx2 h2)
    refine c53_core hd (w := q.card) (D := T.rank * (h + 1))
      (B := 3 ^ (T.rank : ℝ) * 3 ^ (2 * T.rank / 3 : ℝ)) (g := 1) (dT := 3) (c := 0.577)
      (by rw [h2]; exact_mod_cast h7) hDn hw hin' hp hp2 hpw ?_ q.exponent_pos (two_pow_exp q) hfg
      le_rfl (by norm_num) (by exact_mod_cast hdn.trans hdn3) (by norm_num) hlow hdv
    rw [Real.rpow_natCast]
    refine hB.trans (le_of_eq ?_)
    rw [h2]; norm_num

theorem ndvd_char {d : LieTypeIndex} {q : PrimePower} {p : ℕ} (hpc : p ≠ d.characteristic)
    (h : d.characteristic = q.p) : p ≠ q.p := h ▸ hpc

theorem c53_trialityD4 {q : PrimePower} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q.p)
    (hdv : p ^ e ∣ lieOrder (.trialityD4 q) * lieOut (.trialityD4 q)) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder (.trialityD4 q) : ℝ) := by
  obtain ⟨-, -, -, rows, tw, -, -, -, -, -, -, -, -, -, -, -, -, -, bT, -, -, -⟩ := Item3.textC_5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, r, -⟩ := rows
  have hw := two_le_card q
  have hpw := p_not_dvd_card hp hpq
  have h6 : 1 ≤ q.card ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hin : inndiagOrder (.trialityD4 q) = q.card ^ 12 *
      (((q.card : ℤ) ^ 8 + (q.card : ℤ) ^ 4 + 1) * ((q.card : ℤ) ^ 6 - 1) *
        ((q.card : ℤ) ^ 2 - 1)).natAbs := by
    have e8 : ((q.card : ℤ) ^ 8 + (q.card : ℤ) ^ 4 + 1).natAbs = q.card ^ 8 + q.card ^ 4 + 1 := by
      exact_mod_cast Int.natAbs_natCast (q.card ^ 8 + q.card ^ 4 + 1)
    rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_pow_sub (by omega), natAbs_pow_sub (by omega), e8]
    rfl
  have hB := (bT p q.card hp hp2 hw hpw).1
  refine c53_core (Dn := 28) (a := q.exponent) (g' := 3) (j := 0) (d := .trialityD4 q)
    (by simp) (r q.card hw) (by norm_num) hw hin hp hp2
    hpw (by exact_mod_cast hB) q.exponent_pos (two_pow_exp q) ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) ?_ hdv
  · simp only [fieldNumber, graphNumber]; exact dvd_of_eq (by ring)
  · simp only [diagNumber]; norm_num
  · have h1 := tw.1 q.card hw
    refine h1.trans (le_of_eq ?_)
    simp only [inndiagOrder]
    push_cast [Nat.cast_sub h6, Nat.cast_sub h2]; ring

theorem c53_reeF4 {m : ℕ} (hm : 1 ≤ m) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdv : p ^ e ∣ lieOrder (.reeF4 m) * lieOut (.reeF4 m)) :
    ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (lieOrder (.reeF4 m) : ℝ) := by
  obtain ⟨-, -, -, rows, tw, -, -, -, -, -, -, -, -, -, -, -, -, -, bT, -, -, -⟩ := Item3.textC_5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, r⟩ := rows
  have hdiag : diagNumber (.reeF4 m) = 1 := rfl
  have hf : fieldNumber (.reeF4 m) * graphNumber (.reeF4 m) = 2 ^ 0 * ((2 * m + 1) * 1) := by
    simp [fieldNumber, graphNumber]
  have hin0 : inndiagOrder (.reeF4 m) = (2 ^ (2 * m + 1)) ^ 12 * (((2 ^ (2 * m + 1)) ^ 6 + 1) *
      ((2 ^ (2 * m + 1)) ^ 4 - 1) * ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1)) := rfl
  have hw8 : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpw : ¬ p ∣ 2 ^ (2 * m + 1) := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  obtain ⟨w, hwd⟩ : ∃ w, w = 2 ^ (2 * m + 1) := ⟨_, rfl⟩
  have haw : 2 ^ (2 * m + 1) ≤ w := hwd.ge
  rw [← hwd] at hin0 hw8 hpw
  have hw : 2 ≤ w := by omega
  have h4 : 1 ≤ w ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hin : inndiagOrder (.reeF4 m) = w ^ 12 * (((w : ℤ) ^ 6 + 1) * ((w : ℤ) ^ 4 - 1) *
      ((w : ℤ) ^ 3 + 1) * ((w : ℤ) - 1)).natAbs := by
    have e6 : ((w : ℤ) ^ 6 + 1).natAbs = w ^ 6 + 1 := by exact_mod_cast Int.natAbs_natCast (w ^ 6 + 1)
    have e3 : ((w : ℤ) ^ 3 + 1).natAbs = w ^ 3 + 1 := by exact_mod_cast Int.natAbs_natCast (w ^ 3 + 1)
    have e1 : ((w : ℤ) - 1).natAbs = w - 1 := by simpa using natAbs_pow_sub (q := w) (by omega) 1
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, natAbs_pow_sub (by omega), e6, e3, e1, hin0]
  have hB := (bT p w hp hp2 hw hpw).2
  refine c53_core (Dn := 26) (a := 2 * m + 1) (g' := 1) (j := 0) (d := .reeF4 m)
    (by simpa using hm) (r w hw) (by norm_num) hw hin hp hp2 hpw (by exact_mod_cast hB) (by omega) haw
    hf.dvd le_rfl (by norm_num) (by rw [hdiag]; norm_num) (by norm_num) ?_ hdv
  have h1 := tw.2 w hw
  rw [if_neg (by omega), div_one] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hin0]
  push_cast [Nat.cast_sub h4, Nat.cast_sub (show 1 ≤ w by omega)]; ring

theorem c53_tits {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 10 ≤ e)
    (hdv : p ^ e ∣ lieOrder .tits * lieOut .tits) : False := by
  have h1 : lieOrder .tits * lieOut .tits = 35942400 := by
    simp [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber]
  rw [h1] at hdv
  have h2 := (pow_dvd_pow p he).trans hdv
  have h3 : p < 6 := by
    by_contra h4
    have h5 := (Nat.pow_le_pow_left (Nat.not_lt.1 h4) 10).trans (Nat.le_of_dvd (by norm_num) h2)
    norm_num at h5
  have := hp.two_le
  interval_cases p
  · exact hp2 rfl
  · norm_num at h2
  · exact absurd hp (by norm_num)
  · norm_num at h2

theorem c_53 : C_53 := by
  intro d hd hc hr p e hp hp2 hpc he hdv
  have hd' := hd
  rw [LieTypeIndex.inStandardRange_iff] at hd'
  have g2 : ∀ x y : ℕ, 0 < x → Nat.gcd x y ≤ x := fun x y h ↦ Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)
  cases d with
  | A n q =>
    refine c53_A ?_ (.inl rfl) hp hp2 hpc he hdv
    have h1 : n ≠ 1 := hc
    have h2 : n ≠ 2 := hr
    have h3 : 1 ≤ n := hd'.1
    omega
  | twistedA n q =>
    refine c53_A ?_ (.inr rfl) hp hp2 hpc he hdv
    have h2 : n ≠ 2 := hr
    have h3 : 2 ≤ n := hd'.1
    omega
  | B n q => exact c53_BC hd (.inl rfl) hp hp2 hpc hdv
  | C n q => exact c53_BC hd (.inr rfl) hp hp2 hpc hdv
  | D n q => exact c53_D hd (.inl rfl) hp hp2 hpc hdv
  | twistedD n q => exact c53_D hd (.inr rfl) hp hp2 hpc hdv
  | E6 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    refine c53_exc hd (T := Item3.typeE6) (N := 36) (h := 12) (dn := 3) (W := q.card) (q := q)
      (by simp [excTypes]) (.inl rfl) ?_ (by decide) (by decide) (fun _ ↦ by decide)
      (g2 _ _ (by norm_num)) le_rfl ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeE6, List.map, List.prod_cons, List.prod_nil, natAbs_pow_sub hq,
        inndiagOrder]; ring
    · simp only [fieldNumber, graphNumber]; exact dvd_of_eq (by ring)
  | twistedE6 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    refine c53_exc hd (T := Item3.typeE6) (N := 36) (h := 12) (dn := 3) (W := -q.card) (q := q)
      (by simp [excTypes]) (.inr ⟨rfl, rfl⟩) ?_ (by decide) (by decide) (fun _ ↦ by decide)
      (g2 _ _ (by norm_num)) le_rfl ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeE6, List.map, List.prod_cons, List.prod_nil, natAbs_neg_pow_sub hq,
        inndiagOrder, twistedFactor]
      rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide),
        if_neg (by decide), if_pos (by decide)]; ring
    · simp only [fieldNumber, graphNumber]; exact dvd_of_eq (by ring)
  | E7 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    refine c53_exc hd (T := Item3.typeE7) (N := 63) (h := 18) (dn := 2) (W := q.card) (q := q)
      (by simp [excTypes]) (.inl rfl) ?_ (by decide) (by decide) (fun _ ↦ by decide)
      (g2 _ _ (by norm_num)) (by norm_num) ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeE7, List.map, List.prod_cons, List.prod_nil, natAbs_pow_sub hq,
        inndiagOrder]; ring
    · simp only [fieldNumber, graphNumber]; exact ⟨2, by ring⟩
  | E8 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    refine c53_exc hd (T := Item3.typeE8) (N := 120) (h := 30) (dn := 1) (W := q.card) (q := q)
      (by simp [excTypes]) (.inl rfl) ?_ (by decide) (by decide) (fun _ ↦ by decide)
      le_rfl (by norm_num) ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeE8, List.map, List.prod_cons, List.prod_nil, natAbs_pow_sub hq,
        inndiagOrder]; ring
    · simp only [fieldNumber, graphNumber]; exact ⟨2, by ring⟩
  | F4 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    refine c53_exc hd (T := Item3.typeF4) (N := 24) (h := 12) (dn := 1) (W := q.card) (q := q)
      (by simp [excTypes]) (.inl rfl) ?_ (by decide) (by decide) (fun _ ↦ by decide)
      le_rfl (by norm_num) ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeF4, List.map, List.prod_cons, List.prod_nil, natAbs_pow_sub hq,
        inndiagOrder]; ring
    · simp only [fieldNumber, graphNumber]; split_ifs
      · exact dvd_of_eq (by ring)
      · exact ⟨2, by ring⟩
  | G2 q =>
    have hq : 1 ≤ q.card := by have := two_le_card q; omega
    have hq3 : 3 ≤ q.card := hd'
    refine c53_exc hd (T := Item3.typeG2) (N := 6) (h := 6) (dn := 1) (W := q.card) (q := q)
      (by simp [excTypes]) (.inl rfl) ?_ (by decide) (by decide) (fun h ↦ by omega)
      le_rfl (by norm_num) ?_ hp hp2 (by simpa using hpc) hdv
    · simp only [Item3.typeG2, List.map, List.prod_cons, List.prod_nil, natAbs_pow_sub hq,
        inndiagOrder]; ring
    · simp only [fieldNumber, graphNumber]; split_ifs
      · exact dvd_of_eq (by ring)
      · exact ⟨2, by ring⟩
  | trialityD4 q => exact c53_trialityD4 hp hp2 (by simpa using hpc) hdv
  | reeF4 m => exact c53_reeF4 hd' hp hp2 hdv
  | tits => exact (c53_tits hp hp2 he hdv).elim
  | suzuki m => exact absurd trivial hc
  | reeG2 m => exact absurd trivial hc

end Kourovka.Blueprint.TD
