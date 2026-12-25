import KourovkaLean.TrackF.JTable

/-!
# TEXT J, section 5: Steps 1 to 4, for the numbers
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TF

open TrackE TD

theorem fam_range {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    d.InStandardRange ∧ d.characteristic ≠ 2 ∧ J1 d = 2 * Item4.L F n := by
  rw [LieTypeIndex.inStandardRange_iff]
  cases F with
  | BC =>
    obtain ⟨hn, q, hq, rfl | rfl⟩ := h
    all_goals first | exact ⟨⟨by omega, by omega⟩, hq, rfl⟩ | exact ⟨⟨by omega, hq⟩, hq, rfl⟩
  | Dplus =>
    obtain ⟨hn, he, q, hq, rfl⟩ := h
    refine ⟨?_, hq, ?_⟩
    · change 4 ≤ n; omega
    · change 2 * n - 2 = 2 * (n - 1); omega

theorem J1_ge (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    2 ≤ J1 d ∧ 1 ≤ lieN d := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d with
  | suzuki m => simp at hc
  | reeF4 m => simp at hc
  | tits => simp at hc
  | A n q =>
    refine ⟨by simp only [J1]; omega, ?_⟩
    simp only [lieN]
    exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith [hd.1])
  | twistedA n q =>
    refine ⟨by simp only [J1]; split_ifs <;> omega, ?_⟩
    simp only [lieN]
    exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith [hd.1])
  | B n q | C n q => exact ⟨by simp only [J1]; omega, by simp only [lieN]; exact Nat.pos_of_ne_zero (by
      have : 0 < n := by omega
      positivity)⟩
  | D n q | twistedD n q => exact ⟨by simp only [J1]; omega, by
      simp only [lieN]; exact Nat.mul_pos (by omega) (by omega)⟩
  | _ => exact ⟨by simp only [J1]; norm_num, by simp only [lieN]; norm_num⟩

theorem j_51' {F : Item4.Family} {d d' : LieTypeIndex} {n k m : ℕ} (h : JHyp F d d' n k m) :
    d'.fieldExponent * J1 d' = 2 * Item4.L F n * d.fieldExponent ∧
      d'.fieldExponent ≤ Item4.L F n * d.fieldExponent := by
  obtain ⟨hF, hd', hch, hk, hdiv, -, -, hcl⟩ := h
  obtain ⟨hst, hc2, hJ⟩ := fam_range hF
  obtain ⟨hR, -, -⟩ := fam_facts hF
  have hL := hR.L_ge
  have f0 := hR.f_pos
  have a0 := d'.fieldExponent_pos
  have hc2' : d'.characteristic ≠ 2 := by rw [hch]; exact hc2
  have hE2 := (J1_ge d' hd' hc2').1
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  set L := Item4.L F n
  have hLf : 4 ≤ L * d.fieldExponent := le_trans hL.2.2 (Nat.le_mul_of_pos_right _ f0)
  have h2 : d'.fieldExponent * J1 d' ≤ 2 * L * d.fieldExponent := by
    rcases Nat.lt_or_ge (d'.fieldExponent * J1 d') 3 with h3 | h3
    · rw [mul_assoc]; omega
    obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2' h3 (top_cond d' hd' hc2')
      fun r hr h ↦ tab_top d' hd' hc2' hr h
    rw [hch] at hrp hro
    obtain ⟨i, h3, h4, h5⟩ := tab_le d hst hc2 hr hrp
      (by rw [← order_mul_diag d hst]; exact (hrT.trans hTS).mul_right _)
    rw [hro] at h5
    calc _ ≤ d.fieldExponent * i := Nat.le_of_dvd (Nat.mul_pos f0 h3) h5
      _ ≤ d.fieldExponent * (2 * L) := Nat.mul_le_mul_left _ (hJ ▸ h4)
      _ = _ := mul_comm _ _
  have ha : d'.fieldExponent ≤ L * d.fieldExponent := by
    have h3 := Nat.mul_le_mul_left d'.fieldExponent hE2
    rw [mul_assoc] at h2; omega
  refine ⟨le_antisymm h2 ?_, ha⟩
  obtain ⟨s, hs, his, ho, hle⟩ := Item4.exists_class hR (k := 2 * L) (by omega)
  have h5 : 2 * L * d.fieldExponent = 2 * (L * d.fieldExponent) := mul_assoc _ _ _
  have hsT := j_43 d' k s hd' hk hs (by omega) (by omega) (hcl s (.inl ⟨hs, his⟩))
  obtain ⟨i, h3, h4, h5⟩ := tab_le d' hd' hc2' hs (fun h ↦ by
      rw [h, hch] at ho
      rw [ZMod.natCast_self, orderOf_zero] at ho; omega)
    (by rw [← order_mul_diag d' hd']; exact hsT.mul_right _)
  rw [hch, ho] at h5
  exact (Nat.le_of_dvd (Nat.mul_pos a0 h3) h5).trans (Nat.mul_le_mul_left _ h4)

theorem j_52' {F : Item4.Family} {d d' : LieTypeIndex} {n k m : ℕ} (h : JHyp F d d' n k m) :
    ¬ d.characteristic ∣ k ∧ 2 * lieN d' = m * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * (Item4.L F n * m) := by
  obtain ⟨hE, -⟩ := j_51' h
  obtain ⟨hF, hd', hch, hk, hdiv, -, hpp, -⟩ := h
  obtain ⟨-, hc2, -⟩ := fam_range hF
  have hp := d.characteristic_prime
  have hc2' : d'.characteristic ≠ 2 := by rw [hch]; exact hc2
  have hT0 := (order_pos d' hd').ne'
  have hk0 : k ≠ 0 := by rintro rfl; exact (lieOut_pos d').ne' (zero_dvd_iff.1 hk)
  have v1 : (lieOrder d').factorization d.characteristic = d'.fieldExponent * lieN d' := by
    have := TD.rPart_char d' hd'
    rw [hch] at this; exact Nat.pow_right_injective hp.two_le this
  have hb : d'.fieldExponent * lieN d' + k.factorization d.characteristic =
      d.fieldExponent * (Item4.L F n * m) := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul] at hpp
    rw [← v1, ← add_apply, ← Nat.factorization_mul hT0 hk0]
    exact Nat.pow_right_injective hp.two_le hpp
  have hN := index_prime_to_p d' hd' hc2' (b := k.factorization d.characteristic) (c := m)
    (by rw [hch]; exact (Nat.ordProj_dvd k _).trans hk) (by rw [hE, ← mul_add, hb]; ring)
  have h1 : 2 * (d'.fieldExponent * lieN d') = 2 * (d.fieldExponent * (Item4.L F n * m)) := by
    calc _ = d'.fieldExponent * (2 * lieN d') := by ring
      _ = m * (d'.fieldExponent * J1 d') := by rw [hN]; ring
      _ = _ := by rw [hE]; ring
  refine ⟨fun h ↦ ?_, hN, by omega⟩
  have := (hp.dvd_iff_one_le_factorization hk0).1 h
  omega

theorem jhyp_top {F : Item4.Family} {d d' : LieTypeIndex} {n k m : ℕ} (h : JHyp F d d' n k m) :
    d'.characteristic ≠ 2 ∧ (topIndex d').1 = J1 d' ∧ topM d' = lieN d' := by
  have hc2 : d'.characteristic ≠ 2 := by rw [h.2.2.1]; exact (fam_range h.1).2.1
  exact ⟨hc2, Nat.eq_of_mul_eq_mul_left d'.fieldExponent_pos (topOne_top d' hc2),
    topM_eq d' (by rintro rfl; simp at hc2)⟩

/-- A prime of class `k ≥ 3` with `a < k f` gives `k f ∣ a e` for some `e ∈ 𝓔`. -/
theorem class_e {F : Item4.Family} {d d' : LieTypeIndex} {n k m c x : ℕ} (h : JHyp F d d' n k m)
    (hx : x.Prime) (ho : orderOf (d.characteristic : ZMod x) = c * d.fieldExponent)
    (h5 : 5 ≤ x) (hle : c * d.fieldExponent < x) (ha : d'.fieldExponent ≤ c * d.fieldExponent)
    (hxT : x ∣ lieOrder d' * k) :
    x ∣ lieOrder d' ∧ ∃ e, InCycE d' e ∧ c * d.fieldExponent ∣ d'.fieldExponent * e := by
  have hc2 := (jhyp_top h).1
  obtain ⟨-, hd', hch, hk, -, -, -, -⟩ := h
  have h1 := j_43 d' k x hd' hk hx h5 (by omega) hxT
  obtain ⟨e, he, -, h2⟩ := j_42 d' hd' hc2 x hx (fun h ↦ by
    rw [h, hch] at ho
    have := d'.fieldExponent_pos
    rw [ZMod.natCast_self, orderOf_zero] at ho; omega) h1
  rw [hch, ho] at h2
  exact ⟨h1, e, he, h2⟩

/-- The table: `e = (L-1)E/L ∈ 𝓔` leaves `A_{L-1}` and `²D_L`. -/
theorem j54_core (d' : LieTypeIndex) (hd' : d'.InStandardRange) (hc : d'.characteristic ≠ 2)
    {L e m : ℕ} (hL4 : 4 ≤ L) (hN : 2 * lieN d' = m * J1 d') (he : InCycE d' e)
    (hLe : L * e = (L - 1) * J1 d') (hm : m + 1 ≤ L) :
    m + 1 = L ∧ ((∃ q', d' = .A (L - 1) q') ∨ ∃ q', d' = .twistedD L q') := by
  obtain ⟨hE2, hN1⟩ := J1_ge d' hd' hc
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨c, hc1, hcE, hce⟩ : ∃ c, 1 ≤ c ∧ J1 d' = L * c ∧ e + c = J1 d' := by
    obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hLe
    have h1 : e ≤ J1 d' := by
      by_contra h
      have := Nat.mul_le_mul_left (M + 1) (Nat.le_of_lt (not_le.1 h)); nlinarith
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
    have h2 : J1 d' = (M + 1) * c := by nlinarith
    exact ⟨c, Nat.pos_of_ne_zero (by rintro rfl; omega), h2, hc.symm⟩
  have hcb : ∀ b, J1 d' < L * b → c < b := fun b h ↦
    lt_of_mul_lt_mul_left (by rw [← hcE]; exact h) (Nat.zero_le L)
  rw [LieTypeIndex.inStandardRange_iff] at hd'
  cases d' with
  | A l q =>
    simp only [J1, lieN] at *
    obtain rfl : l = m := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
      exact Nat.eq_of_mul_eq_mul_right (by omega) hN
    have h1 := hcb 2 (by omega)
    obtain rfl : c = 1 := by omega
    exact ⟨by omega, .inl ⟨q, by congr 1; omega⟩⟩
  | twistedA l q =>
    exfalso
    simp only [J1, lieN, InCycE, Nat.odd_iff] at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
    by_cases hl : Even l
    · rw [if_pos hl] at *
      obtain rfl : l = 2 * m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hN]; ring)
      have h1 := hcb 4 (by omega)
      interval_cases c <;> omega
    · rw [if_neg hl] at *
      have hl2 : l + 1 = 2 * m := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hN]; ring)
      have h1 := hcb 4 (by omega)
      interval_cases c <;> omega
  | B l q | C l q =>
    exfalso
    simp only [J1, lieN, InCycE, Nat.odd_iff, Nat.even_iff] at *
    obtain rfl : l = m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    have h1 := hcb 2 (by omega)
    interval_cases c; omega
  | D l q =>
    exfalso
    simp only [J1, lieN, InCycE, Nat.odd_iff, Nat.even_iff] at *
    obtain rfl : l = m := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hN, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    have h1 := hcb 2 (by omega)
    interval_cases c
    obtain ⟨_, ⟨_, h | h⟩ | h⟩ := he
    · omega
    · have := Nat.le_of_dvd (by omega) h; omega
    · omega
  | twistedD l q =>
    simp only [J1, lieN, InCycE, Nat.odd_iff, Nat.even_iff] at *
    have hl : l - 1 = m := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    have h1 := hcb 3 (by omega)
    interval_cases c
    · omega
    · obtain rfl : l = L := by omega
      exact ⟨by omega, .inr ⟨q, rfl⟩⟩
  | suzuki m => simp at hc
  | reeF4 m => simp at hc
  | tits => simp at hc
  | G2 q | F4 q | E6 q | E7 q | E8 q | twistedE6 q | trialityD4 q | reeG2 m =>
    exfalso
    simp only [J1, lieN, InCycE, mem_insert, mem_singleton] at *
    have h1 := Nat.le_of_dvd (by norm_num) (Dvd.intro _ hcE.symm)
    clear hcb hLe
    interval_cases L <;> omega

end TF

open TF TrackE TD

theorem j_51 : J_51 := by
  intro F d d' n k m h
  rw [topOne_top d' (jhyp_top h).1]
  exact j_51' h

theorem j_52 : J_52 := by
  intro F d d' n k m h
  obtain ⟨-, h1, h2⟩ := jhyp_top h
  obtain ⟨h3, h4, h5⟩ := j_52' h
  rw [h1, h2]
  exact ⟨h3, by rw [h4, mul_comm], h5⟩

theorem j_53 : J_53 := by
  intro d d' n k hn h hy
  obtain ⟨hE, ha⟩ := j_51' h
  obtain ⟨-, hN, -⟩ := j_52' h
  obtain ⟨hc2, -, -⟩ := jhyp_top h
  obtain ⟨hR, -, -⟩ := fam_facts h.1
  have f0 := hR.f_pos
  change _ = 2 * n * d.fieldExponent at hE
  change _ ≤ n * d.fieldExponent at ha
  obtain ⟨y, hyp, hyi, ho, hle⟩ := Item4.exists_class hR (k := 2 * n - 4) (by omega)
  have h1 : n * d.fieldExponent ≤ (2 * n - 4) * d.fieldExponent := Nat.mul_le_mul_right _ (by omega)
  have h2 : 6 ≤ (2 * n - 4) * d.fieldExponent := le_trans (by omega) (Nat.le_mul_of_pos_right _ f0)
  obtain ⟨-, e, he, h3⟩ := class_e h hyp ho (by omega) (by omega) (by omega) (hy y ⟨hyp, hyi⟩)
  have key : e ∣ J1 d' := by
    have hd' := h.2.1
    rw [LieTypeIndex.inStandardRange_iff] at hd'
    rw [one_mul] at hN
    clear h hE ha hy h3
    cases d' with
    | A l q =>
      simp only [J1, lieN, InCycE] at *
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
      obtain rfl : l = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hN, one_mul])
      obtain ⟨h1, h2⟩ := he
      interval_cases e <;> decide
    | twistedA l q =>
      simp only [J1, lieN, InCycE] at *
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hN
      by_cases hl : Even l
      · rw [if_pos hl] at *
        obtain rfl : l = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hN]; ring)
        obtain ⟨h1, h2⟩ := he
        have h3 : e ≤ 6 := by omega
        interval_cases e <;> revert h2 <;> decide
      · rw [if_neg hl] at hN
        have : l + 1 = 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hN]; ring)
        omega
    | B l q | C l q =>
      simp only [J1, lieN] at *
      have : l = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
      omega
    | D l q =>
      simp only [J1, lieN] at *
      have : l = 1 := by
        refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
        have e1 : l * (2 * l - 2) = 2 * (l * (l - 1)) := by
          rw [show 2 * l - 2 = 2 * (l - 1) by omega]; ring
        rw [one_mul, e1, hN]
      omega
    | twistedD l q =>
      simp only [J1, lieN] at *
      have : l - 1 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
      omega
    | suzuki m => simp at hc2
    | reeF4 m => simp at hc2
    | tits => simp at hc2
    | reeG2 m =>
      simp only [J1, InCycE, mem_insert, mem_singleton] at *
      rcases he with rfl | rfl | rfl <;> decide
    | _ => simp only [J1, lieN] at hN; omega
  have h4 : (2 * n - 4) * d.fieldExponent ∣ 2 * n * d.fieldExponent := by
    rw [← hE]; exact h3.trans (mul_dvd_mul_left _ key)
  have h5 := Nat.dvd_of_mul_dvd_mul_right f0 h4
  have h6 : 2 * n - 4 ∣ 4 := by
    have := Nat.dvd_sub h5 (dvd_refl (2 * n - 4))
    rwa [show 2 * n - (2 * n - 4) = 4 by omega] at this
  have := Nat.le_of_dvd (by norm_num) h6
  omega

theorem j_54 : J_54 := by
  intro F d d' n k m h hx
  obtain ⟨hE, ha⟩ := j_51' h
  obtain ⟨-, hN, -⟩ := j_52' h
  obtain ⟨hc2, -, -⟩ := jhyp_top h
  obtain ⟨hR, hq, -⟩ := fam_facts h.1
  have f0 := hR.f_pos
  have a0 := d'.fieldExponent_pos
  have hL := hR.L_ge
  obtain ⟨hF, hd', hch, hk, hdiv, ⟨j, hj1, hj2, hm⟩, -, hcl⟩ := id h
  set L := Item4.L F n with hLd
  obtain ⟨x, hxp, hxi, ho, hle⟩ := Item4.exists_class hR (k := 2 * L - 2) (by omega)
  have h1 : L * d.fieldExponent ≤ (2 * L - 2) * d.fieldExponent := Nat.mul_le_mul_right _ (by omega)
  have h2 : 6 ≤ (2 * L - 2) * d.fieldExponent := le_trans (by omega) (Nat.le_mul_of_pos_right _ f0)
  obtain ⟨-, e, he, c, h3⟩ := class_e h hxp ho (by omega) (by omega) (by omega) (hx x ⟨hxp, hxi⟩)
  have heE : e ≤ J1 d' := by
    have := (j_41 d' hd' hc2).2 e he
    rwa [(jhyp_top h).2.1] at this
  have he1 : 0 < e := by
    cases d' <;> simp only [InCycE] at he <;>
      first | exact he.1 | (simp only [mem_insert, mem_singleton] at he; omega)
  have hae : d'.fieldExponent * e = (2 * L - 2) * d.fieldExponent := by
    have h4 := Nat.mul_le_mul_left d'.fieldExponent heE
    rw [hE, h3] at h4
    have h5 : 0 < d'.fieldExponent * e := Nat.mul_pos a0 he1
    have hc0 : c ≠ 0 := by rintro rfl; rw [h3, mul_zero] at h5; omega
    have h6 : c < 2 := by
      by_contra h7
      have h8 := Nat.mul_le_mul_left ((2 * L - 2) * d.fieldExponent) (not_lt.1 h7)
      have h9 : 2 * L * d.fieldExponent < (2 * L - 2) * d.fieldExponent * 2 := by
        rw [show (2 * L - 2) * d.fieldExponent * 2 = (2 * L - 2) * 2 * d.fieldExponent by ring]
        exact Nat.mul_lt_mul_of_pos_right (by omega) f0
      omega
    obtain rfl : c = 1 := by omega
    rw [h3, mul_one]
  have hLe : L * e = (L - 1) * J1 d' := by
    refine Nat.eq_of_mul_eq_mul_left a0 ?_
    calc d'.fieldExponent * (L * e) = L * (d'.fieldExponent * e) := by ring
      _ = (L - 1) * (d'.fieldExponent * J1 d') := by
        rw [hae, hE, show 2 * L - 2 = 2 * (L - 1) by omega]; ring
      _ = _ := by ring
  have hcase : (F = .BC ∧ L = n) ∨ (F = .Dplus ∧ L = n - 1 ∧ 6 ≤ n ∧ Even n) := by
    cases F with
    | BC => exact .inl ⟨rfl, rfl⟩
    | Dplus => exact .inr ⟨rfl, rfl, hR.n_range⟩
  obtain ⟨hmL, hT⟩ := j54_core d' hd' hc2 hL.2.2 hN he hLe (by
    rcases hcase with ⟨-, h⟩ | ⟨-, h, -, -⟩ <;> omega)
  obtain ⟨rfl, hLn, hn6, hne⟩ := hcase.resolve_left fun h ↦ by omega
  refine ⟨rfl, ?_⟩
  rcases hT with ⟨q', rfl⟩ | ⟨q', rfl⟩
  · refine ⟨q', by rw [show L - 1 = n - 2 by omega], ?_⟩
    simp only [J1, LieTypeIndex.fieldExponent_A, LieTypeIndex.characteristic_A] at hE hch
    rw [show L - 1 + 1 = L by omega] at hE
    have h5 : q'.exponent = d.fieldExponent * 2 :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (by rw [hE]; ring)
    rw [q'.card_def, hch, h5, hq, pow_mul]
  · exfalso
    simp only [J1, LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.characteristic_twistedD]
      at hE hch ha
    have h5 : q'.exponent = d.fieldExponent :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * L) (by rw [hE]; ring)
    have hcard : q'.card = d.fieldOrder := by rw [q'.card_def, hch, h5, hq]
    have hLo : Odd L := by obtain ⟨i, hi⟩ := hne; exact ⟨i - 1, by omega⟩
    obtain ⟨t, ht, hti, hto, htl⟩ := Item4.exists_class hR (k := L) (by omega)
    have h6 : 4 ≤ L * d.fieldExponent := le_trans hL.2.2 (Nat.le_mul_of_pos_right _ f0)
    have htT := (class_e h ht hto (by omega) (by omega) ha (hcl t (.inr ⟨hLo, ht, hti⟩))).1
    have hdv : ∀ i, t ∣ q'.card ^ i - 1 ↔ L ∣ i := fun i ↦ by
      rw [hcard, hq, Item4.dvd_pow_sub_one (pow_pos hR.prime.pos _)]
      change Item4.index _ _ _ ∣ _ ↔ _
      rw [hti]
    have h7 : t ∣ inndiagOrder (.twistedD L q') := by
      rw [← order_mul_diag _ hd']; exact htT.mul_right _
    have hq1 := q'.isPrimePow_card.one_lt
    rcases ht.dvd_mul.1 h7 with h8 | h8
    · rcases ht.dvd_mul.1 h8 with h8 | h8
      · have h9 := (Nat.prime_dvd_prime_iff_eq ht q'.prime_p).1
          (ht.dvd_of_dvd_pow (q'.card_def ▸ ht.dvd_of_dvd_pow h8))
        rw [h9, hch, ZMod.natCast_self, orderOf_zero] at hto
        omega
      · have h9 := Nat.dvd_sub h8 ((hdv L).2 dvd_rfl)
        have h10 : 1 ≤ q'.card ^ L := Nat.one_le_pow _ _ (by omega)
        rw [show q'.card ^ L + 1 - (q'.card ^ L - 1) = 2 by omega] at h9
        have := Nat.le_of_dvd two_pos h9
        omega
    · obtain ⟨i, hi, h9⟩ := (ht.prime.dvd_finsetProd_iff _).1 h8
      rw [mem_Icc] at hi
      have h10 := (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 hLo)).1 ((hdv (2 * i)).1 h9)
      have := Nat.le_of_dvd (by omega) h10
      omega

end Kourovka.Blueprint
