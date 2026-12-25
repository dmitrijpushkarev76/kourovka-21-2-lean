import KourovkaLean.TrackB.IV.Ident

/-!
# Part IV, Lemma 6.1 (`IV_61_alt`, `IV_61_sporadic`, `IV_61_odd`, `IV_61`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Finset TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-- `x = 2^f` as `a + 1`. -/
theorem pow_form {f : ℕ} (hf : 1 ≤ f) : ∃ a, a + 1 = 2 ^ f ∧ a % 2 = 1 ∧ 1 ≤ a ∧ ¬ 3 ∣ a + 1 := by
  have h1 : 2 ^ f % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h2 := Nat.two_pow_pos f
  refine ⟨2 ^ f - 1, by omega, by omega, by omega, fun h ↦ ?_⟩
  rw [show 2 ^ f - 1 + 1 = 2 ^ f by omega] at h
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

theorem rp_odd' {r f a N R : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : a + 1 = 2 ^ f)
    (hR : R ≠ 0) : rPart r ((a + 1) ^ N * R) = rPart r R := by
  have h := rp_odd (N := N) (m := 1) hr hr2 ha hr.not_dvd_one hR one_ne_zero
  rwa [mul_one] at h

theorem rp_ab {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : 0 < a) :
    rPart r (a ^ 2 * (a + 2) ^ 2) ≤ (a + 2) ^ 2 := by
  haveI := Fact.mk hr
  refine (rp_max hr (by positivity) (by positivity)
    (fun h ↦ hr2 (ab (dvd_pow' hr h.1) (dvd_pow' hr h.2)))).trans (max_le ?_ (rPart_le (by positivity)))
  exact (rPart_le (by positivity)).trans (Nat.pow_le_pow_left (by omega) 2)

theorem fact_part : rPart 2 (17971200 * 2) = 2 ^ 12 :=
  rPart_two_of_form (m := 8775) (by norm_num) (by norm_num)

theorem numOK {d : LieTypeIndex} (hd : InIVex d) : ∃ M, NumOK (lieOrder d) M := by
  obtain ⟨E, hE, h2, hn0, -, -, eG, eD, eF⟩ := ex_primes hd
  refine ⟨E, hn0, h2, hE, ?_, fun r hr hr2 ↦ ?_, fun h ↦ ?_⟩
  · rcases ex_data hd with ⟨q, f, rfl, hf, hqf, -, -, h⟩ | ⟨q, f, rfl, hf, hqf, -, -, h⟩ |
      ⟨n, f, rfl, hn, hnf, h⟩
    · obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      rw [← hx] at h
      have h1 : lieOrder (.G2 q) ≤ x ^ 14 := by
        rw [h, show x ^ 14 = x ^ 6 * (x ^ 2 * x ^ 6) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      rw [eG q rfl, hqf, show 5 * (f * 6) = f * 30 by ring, pow_mul, ← hx]
      calc _ ≤ (x ^ 14) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = x ^ 28 := by ring
        _ < x ^ 30 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    · obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      rw [← hx] at h
      have h0 : x ^ 8 + x ^ 4 + 1 ≤ 2 * x ^ 8 := by
        have h3 : 16 ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
        have h4 : x ^ 8 = x ^ 4 * x ^ 4 := by ring
        nlinarith
      have h1 : lieOrder (.trialityD4 q) ≤ 2 * x ^ 28 := by
        rw [h, show 2 * x ^ 28 = x ^ 12 * (2 * x ^ 8 * x ^ 6 * x ^ 2) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h0 (Nat.sub_le _ _)) (Nat.sub_le _ _))
      rw [eD q rfl, hqf, show 5 * (f * 12) = f * 60 by ring, pow_mul, ← hx]
      calc _ ≤ (2 * x ^ 28) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ 2 * x ^ 56 := by ring
        _ < x ^ 4 * x ^ 56 := Nat.mul_lt_mul_of_pos_right (by
            have : 16 ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
            omega) (by positivity)
        _ = x ^ 60 := by ring
    · obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ f := ⟨_, rfl⟩
      have hx2 : 2 ≤ x := by rw [hx]; exact Nat.le_self_pow (by omega) 2
      rw [← hx] at h
      have p1 : ∀ i, 1 ≤ x ^ i := fun i ↦ Nat.one_le_pow _ _ (by omega)
      have h1 : lieOrder (.reeF4 n) ≤ 4 * x ^ 26 := by
        rw [h, show 4 * x ^ 26 = x ^ 12 * (2 * x ^ 6 * x ^ 4 * (2 * x ^ 3) * x) by ring]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_
          (Nat.sub_le _ _)) ?_) (Nat.sub_le _ _))
        · have := p1 6; omega
        · have := p1 3; omega
      rw [eF n rfl, ← hnf, show 5 * (f * 12) = f * 60 by ring, pow_mul, ← hx]
      calc _ ≤ (4 * x ^ 26) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ 4 * x ^ 52 := by ring
        _ < x ^ 8 * x ^ 52 := Nat.mul_lt_mul_of_pos_right (by
            have : 256 ≤ x ^ 8 := Nat.pow_le_pow_left hx2 8
            omega) (by positivity)
        _ = x ^ 60 := by ring
  · haveI := Fact.mk hr
    cases d <;> simp only [InIVex] at hd
    case G2 q =>
      obtain ⟨a, ha, haf, hf2, -, ho⟩ := card_form (k := 2) hd.1 hd.2
      have h3a : 3 ≤ a := by omega
      have ha0 : 0 < a := by omega
      rw [eG q rfl]
      refine odd_of_le (j := 4) (by omega) hr ?_ (by norm_num)
      rw [(data_G ha).2, mul_assoc, rp_odd' hr hr2 haf (by positivity), ← haf]
      have h1 := rp_ab hr hr2 ha0
      have h2 := rp_max hr (show a ^ 2 + 3 * a + 3 ≠ 0 by positivity)
        (show a ^ 2 + a + 1 ≠ 0 by positivity) (fun h ↦ hr2 (ce h.1 h.2))
      have b0 : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
      have b1 : 9 * a ^ 2 ≤ a ^ 4 := by
        have := Nat.mul_le_mul_right (a ^ 2) (Nat.pow_le_pow_left h3a 2)
        calc 9 * a ^ 2 = 3 ^ 2 * a ^ 2 := by norm_num
          _ ≤ a ^ 2 * a ^ 2 := this
          _ = a ^ 4 := by ring
      have b2 : (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
      have b3 : 3 * a ≤ a ^ 2 := by nlinarith
      by_cases hr3 : r = 3
      · subst hr3
        have h3 := h2.trans (max_le (three_part (by positivity) (nine_c a))
          (three_part (by positivity) (nine_e a)))
        refine (rp_mul_le (by positivity) (by positivity) h1 h3).trans ?_
        rw [b0, b2]; omega
      · refine (rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans
          (max_le (h1.trans ?_) (h2.trans (max_le ((rPart_le (by positivity)).trans ?_)
            ((rPart_le (by positivity)).trans ?_))))
        · rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
          · exact hr3 (ac (dvd_pow' hr h') h'')
          · exact ae (dvd_pow' hr h') h''
          · exact bc (dvd_pow' hr h') h''
          · exact hr3 (be (dvd_pow' hr h') h'')
        all_goals rw [b0]; omega
    case trialityD4 q =>
      obtain ⟨a, ha, haf, hf1, -, ho⟩ := card_form (k := 1) hd (two_le_card q)
      have ha0 : 0 < a := by omega
      rw [eD q rfl]
      refine odd_of_le (j := 8) (by omega) hr ?_ (by norm_num)
      rw [(data_D ha).2, mul_assoc, rp_odd' hr hr2 haf (by positivity), ← haf]
      have h1 := rp_ab hr hr2 ha0
      have h2 := rp_max hr (show (a ^ 2 + 3 * a + 3) ^ 2 ≠ 0 by positivity)
        (show (a ^ 2 + a + 1) ^ 2 ≠ 0 by positivity)
        (fun h ↦ hr2 (ce (dvd_pow' hr h.1) (dvd_pow' hr h.2)))
      have c1 : (a + 2) ^ 2 * 9 ≤ (a + 1) ^ 8 := by
        have h3 : (a + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
        have h4 : 2 ^ 6 ≤ (a + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        calc (a + 2) ^ 2 * 9 ≤ 4 * (a + 1) ^ 2 * 9 := Nat.mul_le_mul_right _ h3
          _ = 36 * (a + 1) ^ 2 := by ring
          _ ≤ (a + 1) ^ 6 * (a + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have c2 : a ^ 2 + 3 * a + 3 ≤ (a + 1) ^ 4 := by
        have : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
        have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha0
        omega
      have c3 : (a ^ 2 + 3 * a + 3) ^ 2 ≤ (a + 1) ^ 8 := by
        rw [show (a + 1) ^ 8 = ((a + 1) ^ 4) ^ 2 by ring]; exact Nat.pow_le_pow_left c2 2
      have c4 : (a ^ 2 + a + 1) ^ 2 ≤ (a + 1) ^ 8 := (Nat.pow_le_pow_left (by omega) 2).trans c3
      have c5 : a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ≤ (a + 1) ^ 8 := by
        refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 4 ≤ 8 by norm_num))
        have : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
        omega
      have c6 : (a + 2) ^ 2 ≤ (a + 2) ^ 2 * 9 := Nat.le_mul_of_pos_right _ (by norm_num)
      have hH := rPart_le (r := r) (show a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ≠ 0 by positivity)
      by_cases hh : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1
      · -- only the last factor
        have h3 : ¬ r ∣ a ^ 2 * (a + 2) ^ 2 * ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2) := by
          intro h
          rcases hr.dvd_mul.1 h with h | h <;> rcases hr.dvd_mul.1 h with h | h
          · exact ah (dvd_pow' hr h) hh
          · exact bh (dvd_pow' hr h) hh
          · exact hr2 (ch (dvd_pow' hr h) hh)
          · exact hr2 (eh (dvd_pow' hr h) hh)
        rw [rPart_mul (by positivity) (by positivity), rPart_one_of h3, one_mul]
        exact hH.trans c5
      rw [rPart_mul (by positivity) (by positivity), rPart_one_of hh, mul_one]
      by_cases hr3 : r = 3
      · subst hr3
        have h3 : rPart 3 ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2) ≤ 9 := by
          refine h2.trans (max_le ?_ ?_)
          · rw [rPart_pow]
            exact (Nat.pow_le_pow_left (three_part (by positivity) (nine_c a)) 2).trans (by norm_num)
          · rw [rPart_pow]
            exact (Nat.pow_le_pow_left (three_part (by positivity) (nine_e a)) 2).trans (by norm_num)
        exact (rp_mul_le (by positivity) (by positivity) h1 h3).trans c1
      · refine (rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans
          (max_le (h1.trans (c6.trans c1)) (h2.trans (max_le ((rPart_le (by positivity)).trans c3)
            ((rPart_le (by positivity)).trans c4))))
        rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
        · exact hr3 (ac (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact ae (dvd_pow' hr h') (dvd_pow' hr h'')
        · exact bc (dvd_pow' hr h') (dvd_pow' hr h'')
        · exact hr3 (be (dvd_pow' hr h') (dvd_pow' hr h''))
    case reeF4 n =>
      obtain ⟨a, haf, ho, ha0, h3⟩ := pow_form (f := 2 * n + 1) (by omega)
      replace ha0 : 0 < a := ha0
      rw [eF n rfl]
      refine odd_of_le (j := 8) (by omega) hr ?_ (by norm_num)
      rw [(data_F haf.symm).2, mul_assoc, rp_odd' hr hr2 haf (by positivity), ← haf]
      have h1 := rp_ab hr hr2 ha0
      have h2 := rp_max hr (show (a ^ 2 + 2 * a + 2) ^ 2 ≠ 0 by positivity)
        (show a ^ 2 + a + 1 ≠ 0 by positivity) (fun h ↦ eg h.2 (dvd_pow' hr h.1))
      have e4 : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
      have hq2 : 2 ≤ a + 1 := by omega
      have c1 : (a + 2) ^ 2 * 9 ≤ (a + 1) ^ 8 := by
        have h3 : (a + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
        have h4 : 2 ^ 6 ≤ (a + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        calc (a + 2) ^ 2 * 9 ≤ 4 * (a + 1) ^ 2 * 9 := Nat.mul_le_mul_right _ h3
          _ = 36 * (a + 1) ^ 2 := by ring
          _ ≤ (a + 1) ^ 6 * (a + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have c2 : a ^ 2 + 2 * a + 2 ≤ (a + 1) ^ 4 := by
        have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha0
        omega
      have c3 : (a ^ 2 + 2 * a + 2) ^ 2 ≤ (a + 1) ^ 8 := by
        rw [show (a + 1) ^ 8 = ((a + 1) ^ 4) ^ 2 by ring]; exact Nat.pow_le_pow_left c2 2
      have c7 : (a + 1) ^ 4 ≤ (a + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have c4 : a ^ 2 + a + 1 ≤ (a + 1) ^ 8 := le_trans (by omega) c7
      have c5 : a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ≤ (a + 1) ^ 8 := le_trans (by omega) c7
      have c6 : (a + 2) ^ 2 ≤ (a + 2) ^ 2 * 9 := Nat.le_mul_of_pos_right _ (by norm_num)
      have hH := rPart_le (r := r) (show a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 ≠ 0 by positivity)
      have ha3 : a % 3 = 1 := by
        have h6 : (2 ^ (2 * n + 1)) % 3 = 2 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
        omega
      by_cases hr3 : r = 3
      · subst hr3
        have hg : rPart 3 ((a ^ 2 + 2 * a + 2) ^ 2) = 1 := rPart_one_of fun h ↦ by
          have h6 := Nat.mod_eq_zero_of_dvd (dvd_pow' hr h)
          rw [Nat.add_mod, Nat.add_mod (a ^ 2), Nat.pow_mod, Nat.mul_mod, ha3] at h6
          norm_num at h6
        have hh : ¬ 3 ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 := by
          intro h7
          have h7 := Nat.mod_eq_zero_of_dvd h7
          rw [Nat.add_mod, Nat.add_mod (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2), Nat.add_mod (a ^ 4 + 4 * a ^ 3),
            Nat.add_mod (a ^ 4), Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod 2, Nat.pow_mod a 4,
            Nat.pow_mod a 3, Nat.pow_mod a 2, ha3] at h7
          norm_num at h7
          omega
        have hxe := three_part (show a ^ 2 + a + 1 ≠ 0 by positivity) (nine_e a)
        rw [rPart_mul (by positivity) (by positivity), rPart_one_of hh, mul_one]
        refine le_trans (rp_mul_le (by positivity) (by positivity) h1
          (rp_mul_le (by positivity) (by positivity) hg.le hxe)) (le_trans ?_ c1)
        exact Nat.mul_le_mul_left _ (by norm_num)
      · by_cases hh : r ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1
        · have h3 : ¬ r ∣ a ^ 2 * (a + 2) ^ 2 * ((a ^ 2 + 2 * a + 2) ^ 2 * (a ^ 2 + a + 1)) := by
            intro h
            rcases hr.dvd_mul.1 h with h | h <;> rcases hr.dvd_mul.1 h with h | h
            · exact ah (dvd_pow' hr h) hh
            · exact bh (dvd_pow' hr h) hh
            · exact hr3 (gh (dvd_pow' hr h) hh)
            · exact hr2 (eh h hh)
          rw [rPart_mul (by positivity) (by positivity), rPart_one_of h3, one_mul]
          exact hH.trans c5
        rw [rPart_mul (by positivity) (by positivity), rPart_one_of hh, mul_one]
        refine (rp_max hr (by positivity) (by positivity) (fun h ↦ ?_)).trans
          (max_le (h1.trans (c6.trans c1)) (h2.trans (max_le ((rPart_le (by positivity)).trans c3)
            ((rPart_le (by positivity)).trans c4))))
        rcases hr.dvd_mul.1 h.1 with h' | h' <;> rcases hr.dvd_mul.1 h.2 with h'' | h''
        · exact hr2 (ag (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact ae (dvd_pow' hr h') h''
        · exact hr2 (bg (dvd_pow' hr h') (dvd_pow' hr h''))
        · exact hr3 (be (dvd_pow' hr h') h'')
  · -- not twice the order of the Tits group: 13 divides, and `ord_5(2) = 4`, 5 divides
    rw [h, fact_part] at h2
    have hE12 : E = 12 := (Nat.pow_right_injective le_rfl h2).symm
    rcases ex_data hd with ⟨q, f, rfl, hf, hqf, -, -, h'⟩ | ⟨q, f, rfl, hf, hqf, -, -, h'⟩ |
      ⟨n, f, rfl, hn, hnf, h'⟩
    · have : f = 2 := by have := eG q rfl; omega
      rw [this, h] at h'; norm_num at h'
    · have : f = 1 := by have := eD q rfl; omega
      rw [this, h] at h'; norm_num at h'
    · have := eF n rfl; omega

theorem iv_61_alt : IV_61_alt := by
  intro d hd n k hn hkd hk
  obtain ⟨M, h⟩ := numOK hd
  exact (kind_alt h hn hkd hk).elim

theorem iv_61_sporadic : IV_61_sporadic := by
  intro d hd
  obtain ⟨M, h⟩ := numOK hd
  exact ⟨fun s k hkd hk ↦ (kind_spor h hkd hk).elim, fun k hkd hk ↦ (kind_tits h hkd hk).elim⟩

theorem iv_61_odd : IV_61_odd := by
  intro d d' hd hv hc k hkd hk
  obtain ⟨M, h⟩ := numOK hd
  exact (kind_odd h hv hc hkd hk).elim

/-- An almost simple group which is as large as its socle is simple. -/
theorem simple_of_card {X : Type} [Group X] [Finite X] (hX : TauCeti.IsAlmostSimple X)
    (h : Nat.card (Subgroup.socle X) = Nat.card X) : IsSimpleGroup X := by
  have hT := (index_gen hX).1
  have h6 : Subgroup.socle X = ⊤ := Subgroup.eq_top_of_card_eq _ h
  exact isSimpleGroup_congr (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h6.symm)) hT.2.1

theorem iv_61 : IV_61 := by
  intro hC hO hS hOut d hd X _ _ hX hc
  obtain ⟨M, h⟩ := numOK hd
  obtain ⟨d', k, hc', ht, ⟨e⟩, hk, hkd⟩ := kind_group hC hO hOut h X hX hc
  have hk1 := iv_61_even d d'.val hd d'.2.1 hc' ht k hkd hk
  refine simple_of_card hX ?_
  rw [Nat.card_congr e.toEquiv, hO d', hc, hk, hk1, mul_one]

end Kourovka.Blueprint.TB4
