import KourovkaLean.TrackE.DZero
import KourovkaLean.TrackE.FMain
import KourovkaLean.TrackE.Semiregular
import KourovkaLean.TrackE.Unipotent

/-!
# TEXT D, 1.3 and section 3: `D_13`, `D_32`, `D_35`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

/-- The centralizers of 1.2: `C_V(x)` is `0` (or a line) for `M = 9`, a plane for `M = 12`. -/
theorem InD.cent {d : LieTypeIndex} (h : InD d) : ∃ (q : PrimePower) (n iS iT : ℕ), q.p ≠ 2 ∧
    d.fieldOrder = q.card ∧ d.characteristic = q.p ∧ 3 ≤ q.card ∧ q.card % 2 = 1 ∧
    IsCl d n ∧ n < 6 ∧ SmallU d n 6 ∧ SmallU d n 3 ∧
    cycOrder q.card 6 = q.card ^ 3 + 1 ∧ cycOrder q.card 3 = q.card ^ 3 - 1 ∧
    isoOrder d 6 = iS ∧ isoOrder d 3 = iT ∧ (iS = 1 ∧ iT = 1 ∨ iS = q.card + 1 ∧ iT = q.card - 1) := by
  obtain ⟨q, hq, a2, a3, -, -, -, h3, ho, hM⟩ := InD.data h
  have c6 : cycOrder q.card 6 = q.card ^ 3 + 1 := cyc_even q.card 3
  have c3 : cycOrder q.card 3 = q.card ^ 3 - 1 := cyc_odd q.card (by decide)
  have l6 : Nat.lcm 2 6 = 6 := by decide
  have l3 : Nat.lcm 2 3 = 6 := by decide
  rcases hM with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · refine ⟨q, 3, 1, 1, hq, a2, a3, h3, ho, ⟨le_rfl, q, hq, by tauto⟩, by norm_num,
      .inl (by rw [l6]), .inl (by rw [l3]), c6, c3, ?_, ?_, .inl ⟨rfl, rfl⟩⟩
    · have : isoOrder d 6 = spOrder q.card (3 - Nat.lcm 2 6 / 2) := by rcases h with rfl | rfl <;> rfl
      rw [this, l6]; exact sp_zero _
    · have : isoOrder d 3 = spOrder q.card (3 - Nat.lcm 2 3 / 2) := by rcases h with rfl | rfl <;> rfl
      rw [this, l3]; exact sp_zero _
  · refine ⟨q, 4, q.card + 1, q.card - 1, hq, a2, a3, h3, ho, ⟨by norm_num, q, hq, by tauto⟩,
      by norm_num, .inr ⟨by rw [l6], q, .inl h⟩, .inr ⟨by rw [l3], q, .inl h⟩, c6, c3, ?_, ?_,
      .inr ⟨rfl, rfl⟩⟩
    · have : isoOrder d 6 = omegaOrder (Odd 6) q.card (4 - Nat.lcm 2 6 / 2) := by rw [h]; rfl
      rw [this, l6, show 4 - 6 / 2 = 1 by rfl, omega_one, if_neg (by decide)]
    · have : isoOrder d 3 = omegaOrder (Odd 3) q.card (4 - Nat.lcm 2 3 / 2) := by rw [h]; rfl
      rw [this, l3, show 4 - 6 / 2 = 1 by rfl, omega_one, if_pos (by decide)]

/-- What adjacency to a prime of `π_s`, `π_t` means for `q` modulo `r`. -/
theorem InD.adj (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} (h : InD d.val) {r u : ℕ}
    (hr : r.Prime) (hu : u.Prime) (hn : ¬ Nonadjacent d.Group r u) :
    (orderOf (d.val.fieldOrder : ZMod u) = 6 → (d.val.fieldOrder : ZMod r) ^ 3 = -1) ∧
      (orderOf (d.val.fieldOrder : ZMod u) = 3 → (d.val.fieldOrder : ZMod r) ^ 3 = 1) := by
  obtain ⟨q, n, iS, iT, hq, a2, a3, h3, ho, hcl, hn6, s6, s3, c6, c3, i6, i3, hi⟩ := InD.cent h
  have l6 : Nat.lcm 2 6 = 6 := by decide
  have l3 : Nat.lcm 2 3 = 6 := by decide
  constructor
  · intro hk
    have h1 := adj_dvd hO hS d n hcl hu hr (by rw [hk, l6]; exact hn6) (by rw [hk]; exact s6) hn
    rw [hk, centOdd, a2, c6, i6] at h1
    rw [a2]
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · exact z_add h1
    · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd (Nat.dvd_one.1 h1) hr.ne_one
      · have := z_add (r := r) (Q := q.card) (k := 1) (by rwa [pow_one])
        rw [pow_one] at this; rw [this]; ring
  · intro hk
    have h1 := adj_dvd hO hS d n hcl hu hr (by rw [hk, l3]; exact hn6) (by rw [hk]; exact s3) hn
    rw [hk, centOdd, a2, c3, i3] at h1
    rw [a2]
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · exact z_sub (by omega) h1
    · rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd (Nat.dvd_one.1 h1) hr.ne_one
      · have := z_sub (r := r) (Q := q.card) (k := 1) (by omega) (by rwa [pow_one])
        rw [pow_one] at this; rw [this]; ring

end TrackE

open TrackE

theorem d_13 : D_13 := by
  intro hO hS d hd
  obtain ⟨q, n, iS, iT, hq, a2, a3, h3, ho, hcl, hn6, s6, s3, c6, c3, i6, i3, hi⟩ := InD.cent hd
  have l6 : Nat.lcm 2 6 = 6 := by decide
  have l3 : Nat.lcm 2 3 = 6 := by decide
  have iS' := fun (r : ℕ) (hr : r.Prime) ↦ dS_iff h3 ho hr
  have iT' := fun (r : ℕ) (hr : r.Prime) ↦ dT_iff h3 ho hr
  have iW' := fun (r : ℕ) (hr : r.Prime) ↦ dW_iff h3 ho hr
  rw [a2]
  have hst : ∀ s t : ℕ, s.Prime → t.Prime → s ∣ dS q.card → t ∣ dT q.card →
      Nonadjacent d.Group s t := fun s t hs ht hsd htd ↦ by
    have o1 := (iS' s hs).1 hsd
    have o2 := (iT' t ht).1 htd
    exact cl_J hO hS d n hcl s t hs ht (by rw [a2, o1, l6]; exact hn6) (by rw [a2, o2, l3]; exact hn6)
      (by rw [a2, o1, o2]; norm_num)
  have h2 : (q.card % 4 = 1 → ∀ s : ℕ, s.Prime → s ∣ dS q.card → Nonadjacent d.Group 2 s) ∧
      (q.card % 4 = 3 → ∀ t : ℕ, t.Prime → t ∣ dT q.card → Nonadjacent d.Group 2 t) := by
    constructor
    · intro h4 s hs hsd
      have o1 := (iS' s hs).1 hsd
      refine cl_two hO hS d n hcl s hs (by rw [a2, o1, l6]; exact hn6) (by rw [a2, o1]; exact s6) ?_ ?_
      · rw [a2, o1, c6]; have := pow_mod_four h4 3; omega
      · rw [a2, o1, i6]; rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · intro h4 t ht htd
      have o1 := (iT' t ht).1 htd
      refine cl_two hO hS d n hcl t ht (by rw [a2, o1, l3]; exact hn6) (by rw [a2, o1]; exact s3) ?_ ?_
      · rw [a2, o1, c3]; have := pow_mod_four_odd h4 (j := 3) (by decide); omega
      · rw [a2, o1, i3]; rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have h4 : q.card % 4 = 1 ∨ q.card % 4 = 3 := by omega
  refine ⟨fun s t w hs ht hw hsd htd hwd ↦ ?_, fun r hr _ ↦ ?_, fun u hu hud ↦ ?_⟩
  · have o1 := (iS' s hs).1 hsd
    have o2 := (iT' t ht).1 htd
    have o3 := (iW' w hw).1 hwd
    haveI := Fact.mk hw
    refine ⟨?_, ?_, hst s t hs ht hsd htd, ?_, ?_⟩
    · exact p_not_adj hO hS d n hcl hs (by rw [a2, o1, l6]; exact hn6) (by rw [a2, o1]; exact s6)
    · exact p_not_adj hO hS d n hcl ht (by rw [a2, o2, l3]; exact hn6) (by rw [a2, o2]; exact s3)
    · by_contra hcon
      have h5 := (InD.adj hO hS hd hw hs hcon).1 (by rw [a2]; exact o1)
      rw [a2] at h5
      have h6 : orderOf (q.card : ZMod w) ∣ 3 * 2 := by
        rw [orderOf_dvd_iff_pow_eq_one, pow_mul, h5]; ring
      rw [o3] at h6; omega
    · by_contra hcon
      have h5 := (InD.adj hO hS hd hw ht hcon).2 (by rw [a2]; exact o2)
      rw [a2, ← orderOf_dvd_iff_pow_eq_one, o3] at h5; omega
  · by_cases hr2 : r = 2
    · subst hr2
      rcases h4 with h4 | h4
      · exact .inl ⟨(dS_facts h3 ho).2.1, h2.1 h4⟩
      · exact .inr ⟨(dT_facts h3 ho).2.1, h2.2 h4⟩
    by_cases hrs : r ∣ dS q.card
    · refine .inr ⟨fun h ↦ ?_, fun t ht htd ↦ hst r t hr ht hrs htd⟩
      have := (iS' r hr).1 hrs; have := (iT' r hr).1 h; omega
    by_cases hrt : r ∣ dT q.card
    · exact .inl ⟨hrs, fun s hs hsd ↦ (hst s r hs hr hsd hrt).symm⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hsd, h5⟩ := hcon.1 hrs
    obtain ⟨t, ht, htd, h6⟩ := hcon.2 hrt
    have h7 := (InD.adj hO hS hd hr hs h5).1 (by rw [a2]; exact (iS' s hs).1 hsd)
    have h8 := (InD.adj hO hS hd hr ht h6).2 (by rw [a2]; exact (iT' t ht).1 htd)
    exact no_common hr hr2 (h8.symm.trans h7)
  · rcases h4 with h4 | h4
    · rw [dU, if_pos h4] at hud; exact h2.1 h4 u hu hud
    · rw [dU, if_neg (by omega)] at hud; exact h2.2 h4 u hu hud

namespace TrackE

/-- `c_s c_t c_w^n` divides `|S|`, and `3 c_s c_t ≥ q⁴+q²+1`. -/
theorem InD.prod_dvd {d : LieTypeIndex} (h : InD d) :
    dS d.fieldOrder * dT d.fieldOrder * dW d.fieldOrder ^ (if topM d = 9 then 1 else 2) ∣ lieOrder d ∧
      d.fieldOrder ^ 4 + d.fieldOrder ^ 2 + 1 ≤ 3 * (dS d.fieldOrder * dT d.fieldOrder) := by
  obtain ⟨q, g, M, m, n, hq, a2, -, -, -, -, h3, ho, hM, hM', hS⟩ := InD.form h
  rw [a2]
  obtain ⟨-, s2, -, s4⟩ := dS_facts h3 ho
  obtain ⟨-, t2, -, t4⟩ := dT_facts h3 ho
  obtain ⟨-, w2, -, w4⟩ := dW_facts h3 ho
  constructor
  · have hn : (if topM d = 9 then 1 else 2) = n := by
      rcases hM' with ⟨rfl, -, -, rfl, -⟩ | ⟨rfl, -, -, rfl, -⟩
      · rw [if_pos hM]
      · rw [if_neg (by omega)]
    rw [hn]
    have hco : Nat.Coprime (dS q.card * dT q.card * dW q.card ^ n) g := by
      have h2 : ∀ {x}, ¬ 2 ∣ x → Nat.Coprime x 2 := fun h ↦
        ((Nat.prime_two.coprime_iff_not_dvd).2 h).symm
      have h5 : Nat.Coprime (dS q.card * dT q.card * dW q.card ^ n) 2 :=
        Nat.Coprime.mul_left (Nat.Coprime.mul_left (h2 s2) (h2 t2)) ((h2 w2).pow_left n)
      rcases hM' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact h5
      · exact h5.pow_right 2
    refine hco.dvd_of_dvd_mul_right ?_
    rw [hS, ← s4, ← t4, ← w4, mul_pow]
    exact ⟨q.card ^ M * ((q.card ^ 2 - 1) ^ m * 2 ^ n * (Nat.gcd 3 (q.card + 1) * Nat.gcd 3 (q.card - 1))),
      by ring⟩
  · have h1 : (q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1) = q.card ^ 4 + q.card ^ 2 + 1 := by
      have : q.card ≤ q.card ^ 2 := by nlinarith
      zify [this]; ring
    have h2 : Nat.gcd 3 (q.card + 1) * Nat.gcd 3 (q.card - 1) ≤ 3 := by
      rcases gcd3 (q.card + 1) with ⟨h1, h2⟩ | ⟨h1, -⟩ <;>
        rcases gcd3 (q.card - 1) with ⟨h4, h5⟩ | ⟨h4, -⟩ <;> rw [h1, h4]
      · omega
      all_goals norm_num
    rw [← h1, ← s4, ← t4]
    calc _ = dS q.card * dT q.card * (Nat.gcd 3 (q.card + 1) * Nat.gcd 3 (q.card - 1)) := by ring
      _ ≤ dS q.card * dT q.card * 3 := Nat.mul_le_mul_left _ h2
      _ = _ := mul_comm _ _

end TrackE

theorem d_32 : D_32 := by
  intro hO hS d hd G _ hG u hu hud huK
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have hd0 := d_0 d.val hd
  obtain ⟨-, -, -, cST, -, -, hpr, hv⟩ := hd0
  obtain ⟨b1, -, -⟩ := d_13 hO hS d hd
  obtain ⟨q, n, -, -, hq, a2, a3, h3, ho, hcl, -⟩ := InD.cent hd
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hp := d.val.characteristic_prime
  obtain ⟨s, hs, -, os, hsS⟩ := hv 6 (by simp)
  obtain ⟨t, ht, -, ot, htS⟩ := hv 3 (by simp)
  have hsd := (hpr s hs).1.2 os
  have htd := (hpr t ht).2.1.2 ot
  have ne_p : ∀ r j, r.Prime → orderOf (d.val.fieldOrder : ZMod r) = j → 3 ≤ j →
      r ≠ d.val.characteristic := fun r j hr h hj ↦ by
    rw [a2] at h; rw [a3]; exact (ord_facts hr h3 h hj).1
  have hpS : d.val.characteristic ∣ Nat.card G := by
    obtain ⟨m, hm, -⟩ := IsCl.form hcl
    rw [hcG, hm]
    refine (dvd_pow_self _ ?_).mul_right _
    have := IsCl.e_ge hcl
    have : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hcl.1 (by have := hcl.1; omega)
    omega
  -- 3.2
  have h32 : ∀ r, r.Prime → r ∣ dS d.val.fieldOrder ∨ r ∣ dT d.val.fieldOrder →
      ¬ r ∣ Nat.card (solvableRadical G) := by
    intro r hr hrd hrK
    have hrG : r ∣ Nat.card G := hcG ▸ InD.dvd hd hr (hrd.imp_right .inl)
    have hnp : Nonadjacent d.Group d.val.characteristic r ∧ ¬ d.val.characteristic ∣
        Nat.card (solvableRadical G) := by
      obtain ⟨w, hw, -, ow, -⟩ := hv 4 (by simp)
      have hwd := (hpr w hw).2.2.1.2 ow
      rcases hrd with h | h
      · have o := (hpr r hr).1.1 h
        obtain ⟨c1, c2, c3, -⟩ := b1 r t w hr ht hw h htd hwd
        have := (volI_textI_lemma2 G _ r t hp hr ht (ne_p r 6 hr o (by norm_num)).symm
          (ne_p t 3 ht ot le_rfl).symm (by rintro rfl; omega) hpS hrG (hcG ▸ htS) (hGo.nonadjacent c1)
          (hGo.nonadjacent c2) (hGo.nonadjacent c3)).1
        exact ⟨c1, fun h ↦ this ⟨h, hrK⟩⟩
      · have o := (hpr r hr).2.1.1 h
        obtain ⟨c1, c2, c3, -⟩ := b1 s r w hs hr hw hsd h hwd
        have := (volI_textI_lemma2 G _ s r hp hs hr (ne_p s 6 hs os (by norm_num)).symm
          (ne_p r 3 hr o le_rfl).symm (by rintro rfl; omega) hpS (hcG ▸ hsS) hrG (hGo.nonadjacent c1)
          (hGo.nonadjacent c2) (hGo.nonadjacent c3)).2.1
        exact ⟨c2, fun h ↦ this ⟨h, hrK⟩⟩
    have hrp : r ≠ d.val.characteristic := by
      rcases hrd with h | h
      · exact ne_p r 6 hr ((hpr r hr).1.1 h) (by norm_num)
      · exact ne_p r 3 hr ((hpr r hr).2.1.1 h) le_rfl
    exact ndvd_K hO hS hcl hGo hnp.2 hr hrp hnp.1 hrK
  rcases hu.dvd_mul.1 hud with h | huw
  · exact h32 u hu (hu.dvd_mul.1 h) huK
  -- 3.3
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  obtain ⟨p1, p2⟩ := InD.prod_dvd hd
  set N := dS d.val.fieldOrder * dT d.val.fieldOrder with hN
  have hNS : N ∣ Nat.card G := hcG ▸ (dvd_mul_right _ _).trans p1
  have ou := (hpr u hu).2.2.1.1 huw
  have hvu : orderOf (u : ZMod N) ∣ (Nat.card (solvableRadical G)).factorization u := by
    refine dvd_factorization_card _ G _ hKn hKs rfl u _ hu fun A B hA hB hBA hAK m hm ↦ ?_
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : u ^ m ≡ 1 [MOD N] := by
      refine ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hu.pos)).2 ?_).symm
      refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun r k hr hrk ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [pow_zero]; exact one_dvd _
      have hrN : r ∣ N := (dvd_pow_self r hk.ne').trans hrk
      have hrd := hr.dvd_mul.1 hrN
      have hru : Nonadjacent G u r := by
        rcases hrd with h | h
        · exact hGo.nonadjacent (b1 r t u hr ht hu h htd huw).2.2.2.1
        · exact hGo.nonadjacent (b1 s r u hs hr hu hsd h huw).2.2.2.2
      have hne : u ≠ r := by
        rintro rfl
        rcases hrd with h | h
        · have := (hpr u hu).1.1 h; omega
        · have := (hpr u hu).2.1.1 h; omega
      have h2 := (semiregular G u r hu hr hne hru A B hA hB hBA
        (fun h ↦ h32 r hr hrd (h.trans (card_dvd_of_le (hBA.trans hAK)))) m hm).2
      have h3 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hu.pos)).1 h2.symm
      refine Dvd.dvd.trans ?_ h3
      exact pow_dvd_pow _ ((hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 (hrk.trans hNS))
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2; exact h2
  set v := (Nat.card (solvableRadical G)).factorization u with hvd
  have hv1 : 1 ≤ v := (hu.dvd_iff_one_le_factorization Nat.card_pos.ne').1 huK
  have h5 : N ∣ u ^ v - 1 := by
    have h6 := orderOf_dvd_iff_pow_eq_one.1 hvu
    refine (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hu.pos)).1 (Nat.ModEq.symm ?_)
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    push_cast; exact h6
  have h6 : N ≤ u ^ v - 1 := Nat.le_of_dvd
    (by have := Nat.one_lt_pow (n := v) (by omega) hu.one_lt; omega) h5
  have h7 : u ^ v ≤ dW d.val.fieldOrder ^ 2 := by
    have h8 : u ^ v ≤ rPart u (lieOrder d.val) := by
      rw [← hcG]
      exact rPart_mono hu Nat.card_pos.ne' (card_subgroup_dvd_card _)
    refine h8.trans ?_
    rw [(hpr u hu).2.2.2.2.2.1 huw]
    have hW1 : 1 ≤ dW d.val.fieldOrder := by rw [a2]; have := (dW_facts h3 ho).1; omega
    exact (Nat.pow_le_pow_left (rPart_le (by omega)) _).trans
      (Nat.pow_le_pow_right hW1 (by split_ifs <;> norm_num))
  rw [a2] at p2 h7
  have w4 := (dW_facts h3 ho).2.2.2
  have h9 : 4 * dW q.card ^ 2 = q.card ^ 4 + 2 * q.card ^ 2 + 1 := by
    calc 4 * dW q.card ^ 2 = (dW q.card * 2) ^ 2 := by ring
      _ = _ := by rw [w4]; ring
  have h10 : 9 ≤ q.card ^ 2 := by nlinarith
  have h11 : q.card ^ 4 = q.card ^ 2 * q.card ^ 2 := by ring
  have h12 : 1 ≤ u ^ v := Nat.one_le_pow _ _ hu.pos
  have h13 : 9 * q.card ^ 2 ≤ q.card ^ 4 := by rw [h11]; exact Nat.mul_le_mul_right _ h10
  omega

theorem d_35 : D_35 := by
  intro hO hS hU hC hQ d hd G _ hG
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨-, -, -, -, -, -, hpr, hv⟩ := d_0 d.val hd
  obtain ⟨b1, -, -⟩ := d_13 hO hS d hd
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, htt, h3, ho, hM, hM', hSS⟩ := InD.form hd
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hp := d.val.characteristic_prime
  have hf := d.val.fieldExponent_pos
  obtain ⟨s, hs, ops, os, hsS⟩ := hv 6 (by simp)
  obtain ⟨t, ht, -, ot, htS⟩ := hv 3 (by simp)
  obtain ⟨w, hw, -, ow, -⟩ := hv 4 (by simp)
  have hsd := (hpr s hs).1.2 os
  have hns := (b1 s t w hs ht hw hsd ((hpr t ht).2.1.2 ot) ((hpr w hw).2.2.1.2 ow)).1
  have hps : d.val.characteristic ≠ s := by
    rw [a3]; exact (ord_facts hs h3 (a2 ▸ os) (by norm_num)).1.symm
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  have hdv := ord_dvd' hp hs hps (hGo.nonadjacent hns) (hcG ▸ hsS) _ hKn hKs
    (h32 s hs ((hsd.mul_right _).mul_right _))
  rw [ops] at hdv
  obtain ⟨c, hc⟩ := hdv
  have hK0 : Nat.card (solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  have hvS : (lieOrder d.val).factorization d.val.characteristic = d.val.fieldExponent * M := by
    have h1 := TD.rPart_char d.val hst
    rw [← topM_eq _ htt, hM] at h1
    exact Nat.pow_right_injective hp.two_le h1
  have hle : (Nat.card (solvableRadical G)).factorization d.val.characteristic ≤
      d.val.fieldExponent * M := by
    rw [← hvS, ← hcG]
    exact (Nat.factorization_le_iff_dvd hK0 Nat.card_pos.ne').2 (card_subgroup_dvd_card _) _
  have hq6 : d.val.fieldOrder ^ 6 = d.val.characteristic ^ (6 * d.val.fieldExponent) := by
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul, mul_comm]
  have hc2 : c < 3 := by
    by_contra h
    have h1 : 6 * d.val.fieldExponent * 3 ≤ 6 * d.val.fieldExponent * c := Nat.mul_le_mul_left _ (by omega)
    have h2 : d.val.fieldExponent * M ≤ d.val.fieldExponent * 12 :=
      Nat.mul_le_mul_left _ (by rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)
    omega
  rw [rPart, hc, hq6]
  interval_cases c
  · left; rw [mul_zero, pow_zero]
  · right; rw [mul_one]
  · exfalso
    -- 3.5
    rcases hM' with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩
    · omega
    have hpR : ¬ d.val.characteristic ∣ Nat.card (Rbar G) := by
      intro h1
      have h2 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h1
      have h4 := congrArg (fun x ↦ x.factorization d.val.characteristic) (card_Rbar G)
      simp only [Nat.factorization_mul Nat.card_pos.ne' hK0, Finsupp.add_apply, hcG, hvS, hc] at h4
      omega
    have h1 : (d.val.fieldOrder ^ 12) ^ 2 ≤ Nat.card (solvableRadical G) := by
      have h2 := lie_unipotent hU hC hQ d htt
      have h4 := lie_charPart d.val hst htt
      rw [hM] at h4
      rw [hO d, h4] at h2
      rw [← h2]
      refine ((iii_L1 d.Group G hG).2.2 {d.val.characteristic}).trans ?_
      refine Nat.card_le_card_of_injective
        (fun x : {x : G // IsPiElt {d.val.characteristic} x} ↦ (⟨x.1, ?_⟩ : solvableRadical G)) ?_
      · rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
        by_contra h5
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd h5
        have h6 : r = d.val.characteristic :=
          x.2 r hr (hrd.trans (orderOf_map_dvd (QuotientGroup.mk' (solvableRadical G)) x.1))
        exact hpR (h6 ▸ hrd.trans (orderOf_dvd_natCard _))
      · intro x y h; exact Subtype.ext (congrArg (fun z : solvableRadical G ↦ (z : G)) h)
    obtain ⟨p1, p2⟩ := InD.prod_dvd hd
    rw [if_neg (by omega)] at p1
    have h4 : dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder ^ 2 ∣ Nat.card (Rbar G) := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (n := Nat.card (solvableRadical G)) ?_
        (by rw [card_Rbar, hcG]; exact p1)
      refine Nat.coprime_of_dvd fun r hr h5 h6 ↦ h32 r hr ?_ h6
      rcases hr.dvd_mul.1 h5 with h5 | h5
      · exact h5.mul_right _
      · exact (hr.dvd_of_dvd_pow h5).mul_left _
    have h5 := Nat.le_of_dvd Nat.card_pos h4
    have h6 := card_Rbar G
    rw [hcG] at h6
    rw [a2] at h1 h5 p2
    have w4 := (dW_facts h3 ho).2.2.2
    have e1 : (q.card ^ 2 - q.card + 1) * (q.card ^ 2 + q.card + 1) = q.card ^ 4 + q.card ^ 2 + 1 := by
      have : q.card ≤ q.card ^ 2 := by nlinarith
      zify [this]; ring
    rw [e1] at hSS
    set X := (q.card ^ 2 + 1) ^ 2 * (q.card ^ 4 + q.card ^ 2 + 1) with hX
    have hX0 : 0 < X := by positivity
    have h7 : X ≤ 12 * (dS q.card * dT q.card * dW q.card ^ 2) := by
      calc X ≤ (q.card ^ 2 + 1) ^ 2 * (3 * (dS q.card * dT q.card)) := Nat.mul_le_mul_left _ p2
        _ = _ := by rw [← w4]; ring
    have h8 : 4 * lieOrder d.val ≤ q.card ^ 20 * X := by
      rw [mul_comm, hSS, hX]
      have h9 : (q.card ^ 2 - 1) ^ 4 ≤ (q.card ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.sub_le _ _) 4
      calc _ ≤ q.card ^ 12 * ((q.card ^ 2) ^ 4 * (q.card ^ 2 + 1) ^ 2 * (q.card ^ 4 + q.card ^ 2 + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h9))
        _ = _ := by ring
    have h10 : q.card ^ 24 * X ≤ 3 * q.card ^ 20 * X := by
      calc q.card ^ 24 * X = (q.card ^ 12) ^ 2 * X := by ring
        _ ≤ Nat.card (solvableRadical G) * (12 * Nat.card (Rbar G)) :=
            Nat.mul_le_mul h1 (h7.trans (Nat.mul_le_mul_left _ h5))
        _ = 3 * (4 * lieOrder d.val) := by rw [← h6]; ring
        _ ≤ 3 * (q.card ^ 20 * X) := Nat.mul_le_mul_left _ h8
        _ = _ := by ring
    have h11 := Nat.le_of_mul_le_mul_right h10 hX0
    have h12 : q.card ^ 24 = q.card ^ 20 * q.card ^ 4 := by ring
    have h13 : 3 ^ 4 ≤ q.card ^ 4 := Nat.pow_le_pow_left h3 4
    have h14 : 0 < q.card ^ 20 := by positivity
    nlinarith

end Kourovka.Blueprint
