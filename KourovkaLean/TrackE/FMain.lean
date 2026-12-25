import KourovkaLean.TrackE.FFive
import KourovkaLean.TrackE.ClGen

/-!
# TEXT F: Steps 1, 3, 4, 5 and the Theorem

`C_51`, `C_52`, `C_53`, `C_53_low`, `C_40` of TEXT C are arguments.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TD TrackE
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

/-- If `r` is adjacent to `u`, it divides `|C_S(x)|`, `|x| = u`. -/
theorem adj_dvd (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (hd : IsCl d.val n) {u r : ℕ} (hu : u.Prime) (hr : r.Prime)
    (hlt : n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)))
    (hSm : SmallU d.val n (orderOf (d.val.fieldOrder : ZMod u))) (h : ¬ Nonadjacent d.Group r u) :
    r ∣ centOdd d.val (orderOf (d.val.fieldOrder : ZMod u)) := by
  rw [Nonadjacent, not_not] at h
  obtain ⟨s, hs⟩ := h
  haveI : Finite d.Group := d.finite
  have h1 : orderOf (s ^ r) = u := by
    rw [orderOf_pow_of_dvd hr.ne_zero (by rw [hs]; exact dvd_mul_right _ _), hs]
    exact Nat.mul_div_cancel_left _ hr.pos
  have h2 : orderOf (s ^ u) = r := by
    rw [orderOf_pow_of_dvd hu.ne_zero (by rw [hs]; exact dvd_mul_left _ _), hs]
    exact Nat.mul_div_cancel _ hu.pos
  refine dvd_trans ?_ (cl_centralizer hO hS d n hd u _ hu h1 hlt hSm)
  have h6 := Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_centralizer_singleton_iff.2
    ((Commute.refl s).pow_pow _ _).eq : s ^ u ∈ Subgroup.centralizer {s ^ r})
  rwa [h2] at h6

end TrackE

theorem f_13 : F_13 := by
  intro hO hS d h
  obtain ⟨n, c₁, i₁, c₂, i₂, -, h2⟩ := InF.two h
  have a5 := h2.h5
  have e1 : centOdd d.val (ordOne d.val) = c₁ * i₁ := by rw [centOdd, h2.t₁.cyc, h2.t₁.iso]
  have e2 : centOdd d.val (ordTwo d.val) = c₂ * i₂ := by rw [centOdd, h2.t₂.cyc, h2.t₂.iso]
  constructor
  · intro s t hs ht
    obtain ⟨s1, s2⟩ := (isU1_iff h).1 hs
    obtain ⟨t1, t2⟩ := (isU2_iff h).1 ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; omega
    · exact p_not_adj hO hS d n h2.cl s1 (by rw [s2]; exact h2.s₁.1) (by rw [s2]; exact h2.s₁.2)
    · exact p_not_adj hO hS d n h2.cl t1 (by rw [t2]; exact h2.s₂.1) (by rw [t2]; exact h2.s₂.2)
    · exact cl_J hO hS d n h2.cl s t s1 t1 (by rw [s2]; exact h2.s₁.1) (by rw [t2]; exact h2.s₂.1)
        (by rw [s2, t2]; exact a5.2.2)
  · intro r hr _ _
    by_cases hr2 : r = 2
    · subst hr2
      rcases h2.two with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
      · left; intro s hs
        obtain ⟨s1, s2⟩ := (isU1_iff h).1 hs
        exact cl_two hO hS d n h2.cl s s1 (by rw [s2]; exact h2.s₁.1) (by rw [s2]; exact h2.s₁.2)
          (by rw [s2, h2.t₁.cyc]; exact h3) (by rw [s2, h2.t₁.iso]; exact h4)
      · right; intro s hs
        obtain ⟨s1, s2⟩ := (isU2_iff h).1 hs
        exact cl_two hO hS d n h2.cl s s1 (by rw [s2]; exact h2.s₂.1) (by rw [s2]; exact h2.s₂.2)
          (by rw [s2, h2.t₂.cyc]; exact h3) (by rw [s2, h2.t₂.iso]; exact h4)
    · by_contra hcon
      push Not at hcon
      obtain ⟨⟨s, hs, h3⟩, t, ht, h4⟩ := hcon
      obtain ⟨s1, s2⟩ := (isU1_iff h).1 hs
      obtain ⟨t1, t2⟩ := (isU2_iff h).1 ht
      have h5 := adj_dvd hO hS d n h2.cl s1 hr (by rw [s2]; exact h2.s₁.1) (by rw [s2]; exact h2.s₁.2) h3
      have h6 := adj_dvd hO hS d n h2.cl t1 hr (by rw [t2]; exact h2.s₂.1) (by rw [t2]; exact h2.s₂.2) h4
      rw [s2, e1] at h5
      rw [t2, e2] at h6
      exact h2.odd r hr hr2 h5 h6

namespace TrackE

/-- "lcm(2n, 2n-2) = 2n(n-1)", "lcm(n, 2n-2) = 2n(n-1)" for `n` odd. -/
theorem lcm_AB {d : LieTypeIndex} (h : InFAB d) {w : ℕ} (h1 : ordOne d ∣ w) (h2 : ordTwo d ∣ w)
    (hw : 0 < w) : topM d < w := by
  obtain ⟨n, q, hq, ⟨rfl, hn⟩ | ⟨rfl, hn, ho⟩⟩ := h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [ordOne, ordTwo, topM, Nat.add_sub_cancel] at *
    obtain ⟨v, rfl⟩ := (dvd_mul_right 2 _).trans h1
    have h3 := Nat.dvd_of_mul_dvd_mul_left two_pos h1
    have h4 : m ∣ v := Nat.dvd_of_mul_dvd_mul_left two_pos
      (by rwa [show 2 * (m + 1) - 2 = 2 * m by omega] at h2)
    have h5 := Nat.le_of_dvd (by omega)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_self_add_left).2 (Nat.coprime_one_left _)
        : Nat.Coprime (m + 1) m) h3 h4)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [ordOne, ordTwo, topM, Nat.add_sub_cancel, if_pos ho] at *
    rw [show 2 * (m + 1) - 2 = 2 * m by omega] at h1
    have h3 : Nat.Coprime (m + 1) (2 * m) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.2 ho)
        ((Nat.coprime_self_add_left).2 (Nat.coprime_one_left _))
    have h5 := Nat.le_of_dvd hw (Nat.Coprime.mul_dvd_of_dvd_of_dvd h3 h2 h1)
    have h6 : 0 < (m + 1) * m := Nat.mul_pos (by omega) (by omega)
    have h7 : (m + 1) * (2 * m) = 2 * ((m + 1) * m) := by ring
    omega

theorem InF.isCl {d : LieTypeIndex} (h : InF d) : ∃ n, 4 ≤ n ∧ IsCl d n := by
  obtain ⟨n, _, _, _, _, hn, h2⟩ := InF.two h
  exact ⟨n, hn, h2.cl⟩

end TrackE

theorem f_3 : F_3 := by
  intro hO hS d hAB G _ hG hpK
  have h : InF d.val := .inl hAB
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, hn4, hcl⟩ := InF.isCl h
  obtain ⟨-, -, ⟨s, hs, hos⟩, ⟨t, ht, hot⟩, h4⟩ := f_primes d.val h
  obtain ⟨n1, n2, n3, n4⟩ := (f_13 hO hS d h).1 s t hs ht
  obtain ⟨-, s2, s3⟩ := h4 s (.inl hs)
  obtain ⟨-, t2, t3⟩ := h4 t (.inr ht)
  obtain ⟨m, hm, hpm⟩ := IsCl.form hcl
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hp := d.val.characteristic_prime
  have hpG := hpK.trans (solvableRadical G).card_subgroup_dvd_card
  obtain ⟨k1, k2, -⟩ := volI_textI_lemma2 G _ s t hp hs.1 ht.1 s2.symm t2.symm n1 hpG (hcG ▸ s3)
    (hcG ▸ t3) (hG.nonadjacent n2) (hG.nonadjacent n3) (hG.nonadjacent n4)
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  have o1 := ord_dvd' hp hs.1 s2.symm (hG.nonadjacent n2) (hcG ▸ s3) _ hKn hKs
    (fun h ↦ k1 ⟨hpK, h⟩)
  have o2 := ord_dvd' hp ht.1 t2.symm (hG.nonadjacent n3) (hcG ▸ t3) _ hKn hKs
    (fun h ↦ k2 ⟨hpK, h⟩)
  rw [hos] at o1
  rw [hot] at o2
  have hK0 : Nat.card (solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  have hv1 := (hp.dvd_iff_one_le_factorization hK0).1 hpK
  have hv2 : (Nat.card (solvableRadical G)).factorization d.val.characteristic ≤
      d.val.fieldExponent * topM d.val := by
    refine (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 ?_
    refine ((hp.coprime_iff_not_dvd.2 hpm).pow_left _).dvd_of_dvd_mul_right ?_
    rw [← hm, ← hcG]
    exact (Nat.ordProj_dvd _ _).trans (solvableRadical G).card_subgroup_dvd_card
  obtain ⟨w, hw⟩ := (dvd_mul_left _ _).trans o1
  rw [hw] at o1 o2 hv1 hv2
  have f0 := d.val.fieldExponent_pos
  rw [mul_comm d.val.fieldExponent w] at o1 o2
  have h5 := lcm_AB hAB (Nat.dvd_of_mul_dvd_mul_right f0 o1) (Nat.dvd_of_mul_dvd_mul_right f0 o2)
    (Nat.pos_of_ne_zero fun h ↦ by rw [h] at hv1; omega)
  have h7 := Nat.le_of_mul_le_mul_left hv2 f0
  omega

theorem TrackE.InF.nonadj (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} (h : InF d.val)
    {u : ℕ} (hu : IsU1 d.val u ∨ IsU2 d.val u) : Nonadjacent d.Group d.val.characteristic u := by
  obtain ⟨-, -, ⟨s, hs, -⟩, ⟨t, ht, -⟩, -⟩ := f_primes d.val h
  rcases hu with hu | hu
  · exact ((f_13 hO hS d h).1 u t hu ht).2.1
  · exact ((f_13 hO hS d h).1 s u hs hu).2.2.1

theorem f_41 : F_41 := by
  intro hO hS d h G _ hG hpK u hu
  obtain ⟨n, -, hcl⟩ := InF.isCl h
  exact ndvd_K hO hS hcl hG hpK (hu.elim (·.1) (·.1)) ((f_primes d.val h).2.2.2.2 u hu).2.1
    (InF.nonadj hO hS h hu)

theorem f_42 : F_42 := by
  intro hO hS hFT hCA d h G _ hG hpK
  obtain ⟨n, -, hcl⟩ := InF.isCl h
  obtain ⟨-, -, ⟨s, hs, -⟩, ⟨t, ht, -⟩, h4⟩ := f_primes d.val h
  have main : ∀ u, IsU1 d.val u ∨ IsU2 d.val u → Nonadjacent d.Group 2 u →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := fun u hu hn2 ↦ by
    obtain ⟨u1, u2, u3⟩ := h4 u hu
    exact almost hO hS hFT hCA hcl hG hpK (hu.elim (·.1) (·.1)) (by omega) u2 u3
      (InF.nonadj hO hS h hu) hn2
  refine ⟨?_, fun u hu hn2 ↦ (main u hu hn2).2⟩
  have h2 : ∀ u, IsU1 d.val u ∨ IsU2 d.val u → u ≠ 2 := fun u hu ↦ by have := (h4 u hu).1; omega
  rcases (f_13 hO hS d h).2 2 Nat.prime_two (fun h ↦ h2 2 (.inl h) rfl)
    (fun h ↦ h2 2 (.inr h) rfl) with h3 | h3
  · exact (main s (.inl hs) (h3 s hs)).1
  · exact (main t (.inr ht) (h3 t ht)).1

theorem f_43 (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) : F_43 := by
  intro hC hO hS hOut hFT hCA hDi hCT d h G _ hG hpK
  obtain ⟨n, hn, hcl⟩ := InF.isCl h
  refine lie_char_p c51 c52 c53 c53l hC hO hS hOut hDi hCT hcl hn ?_ hG hpK
    (f_42 hO hS hFT hCA d h G hG hpK).1
  refine (f_order d.val h).1.trans_le (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))
  exact_mod_cast Nat.one_le_pow _ _ (by have := d.val.one_lt_fieldOrder; omega)

theorem f_61 (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) : F_61 := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ d h G _ hG hpK u hu
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨a1, a2, a3⟩ := (f_primes d.val h).2.2.2.2 u hu
  have hup : u.Prime := hu.elim (·.1) (·.1)
  refine socle_dvd c40 hCA hS hQ G (f_42 hO hS hFT hCA d h G hG hpK).1 d.val.characteristic
    (f_43 c51 c52 c53 c53l hC hO hS hOut hFT hCA hDi hCT d h G hG hpK).2 u hup (by omega) ?_
    (hG.nonadjacent (InF.nonadj hO hS h hu))
  refine (hup.dvd_mul.1 ?_).resolve_right (f_41 hO hS d h G hG hpK u hu)
  rw [card_Rbar, hG.1, hO d]; exact a3

/-- "(5.4) End", in all cases, from `p ∤ |K|`. -/
theorem TrackE.f_all (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40)
    (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) (hFT : Ext_FeitThompson)
    (hCA : Ext_CA) (hDi : Ext_Dickson) (hCT : Ext_CyclicTori) (hQ : Ext_Quasisimple)
    (d : ValidLieTypeIndex) (h : InF d.val) (G : Type) [Group G] (hG : InOmega G d.Group)
    (hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)) : Nonempty (G ≃* d.Group) := by
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, hn, hcl⟩ := InF.isCl h
  obtain ⟨⟨d', ⟨e⟩⟩, hch⟩ := f_43 c51 c52 c53 c53l hC hO hS hOut hFT hCA hDi hCT d h G hG hpK
  obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
  have h6 : d'.val = d.val := by
    refine f_5 _ _ k ⟨h, d'.2.1, hch d' ⟨e⟩, h2, h1 ▸ card_Rbar_dvd hO hG, ?_, fun u hu ↦ ?_⟩
    · have h3 := pdvd hO hcl hG hpK
      rwa [h1, pow_mul, ← LieTypeIndex.fieldOrder_eq_characteristic_pow] at h3
    · have := f_61 c51 c52 c53 c53l c40 hC hO hS hOut hFT hCA hDi hCT hQ d h G hG hpK u hu
      rwa [Nat.card_congr e.toEquiv, hO d'] at this
  obtain rfl : d' = d := Subtype.ext h6
  exact iso_of_soc hG.1 e

theorem theorem_F_AB (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) :
    Theorem_F_AB := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 d hd G _ hG ↦
  f_all c51 c52 c53 c53l c40 h1 h2 h3 h4 h5 h6 h7 h8 h9 d (.inl hd) G hG (f_3 h2 h3 d hd G hG)

theorem theorem_F_C (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) :
    Theorem_F_C := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 d hd G _ hG hpK ↦
  f_all c51 c52 c53 c53l c40 h1 h2 h3 h4 h5 h6 h7 h8 h9 d (.inr hd) G hG hpK

theorem f_Fam (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (c40 : C_40) : F_Fam := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 d hd
  haveI := finite_lie h2 d
  refine good_of h3 fun G _ hG ↦ theorem_F_AB c51 c52 c53 c53l c40 h1 h2 h3 h4 h5 h6 h7 h8 h9 d ?_ G
    (inOmega_of_inCl hG)
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).1 hv.1
  cases d with
  | D n q =>
    simp only [part] at hd
    split_ifs at hd with a b c e f
    have h4 : 4 ≤ n := hr
    exact ⟨n, q, a, .inr ⟨rfl, by omega, e⟩⟩
  | twistedD n q =>
    simp only [part] at hd
    split_ifs at hd with a
    exact ⟨n, q, a, .inl ⟨rfl, hr⟩⟩
  | _ => simp only [part] at hd <;> (try split_ifs at hd) <;> exact absurd hd (by decide)

end Kourovka.Blueprint
