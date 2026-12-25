import KourovkaLean.TrackF.TheoremJ
import KourovkaLean.TrackF.LAltGrp
import KourovkaLean.TrackF.LSpor
import KourovkaLean.TrackF.LSize
import KourovkaLean.TrackF.MNum
import KourovkaLean.TrackF.LSGen
import KourovkaLean.TrackE.Final

/-!
# Section 3.2: steps (d) to (g), Statement M and the family, from Lemma LS

Every theorem here has `Lemma_LS` as an argument.
-/

namespace Kourovka.Blueprint.TF

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex)

theorem m_d_of (hLS : Lemma_LS) : M_d := by
  intro hO hS hF hA hQ hM hCo hL hZ F d n G _ h0 d' h' hne
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  haveI := d'.finite
  obtain ⟨D, hD1, hD, h⟩ := l_24 hO hS hF hA F d n G h0 _ rfl
  have hR := (i_SFacts hO hS F d n h0.1).1
  have hY : 2 * D + 3 ≤ X0 F d.val.fieldExponent n := by
    have h1 : X0 F d.val.fieldExponent n = 2 * (d.val.fieldExponent * (n * Item4.L F n)) + 3 := by
      unfold X0; ring
    omega
  refine lS_mono _ (2 * D + 3) _ (by omega) hY ?_
  obtain ⟨e⟩ := h'
  have hc : Nat.card (Soc G) = Nat.card d'.Group := Nat.card_congr e.toEquiv
  rcases h with ⟨⟨m, hmD, θ, ⟨t, ht⟩, h0m, hirr⟩, -⟩ |
    ⟨r, m, pr, -, hm1, hrD, -, hp, -, c1, c2, c3, c4⟩
  · rw [hc]
    refine lS_mono _ (2 * m + 3) _ (by omega) (by omega)
      (hLS hO hS hQ hM hCo hL hZ d.val.characteristic d' m hR.odd (Ne.symm hne)
        ⟨θ.comp e.symm.toMonoidHom, ⟨e t, by simpa using ht⟩, h0m, fun U hU ↦ hirr U ?_⟩)
    intro t g hg w hw
    exact hU (e t) g (by simpa using hg) w hw
  · refine ⟨fun x hx hxT ↦ by have := hp x hx hxT; omega, ?_⟩
    have h1 : (Nat.card (Soc G) : ℝ) ≤ (D : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast c1.trans (c2.le.trans c3)
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have hYD : (D : ℝ) ≤ ((2 * D + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hY1 : (1 : ℝ) ≤ ((2 * D + 3 : ℕ) : ℝ) := hD'.trans hYD
    have h2 : (m : ℝ) ≤ Real.logb 2 ((2 * D + 3 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_natCast]
      refine le_trans ?_ hYD
      exact_mod_cast c4
    calc (Nat.card (Soc G) : ℝ) ≤ (D : ℝ) ^ (2 * m + 1) := h1
      _ ≤ ((2 * D + 3 : ℕ) : ℝ) ^ (2 * m + 1) := pow_le_pow_left₀ (by linarith) hYD _
      _ = ((2 * D + 3 : ℕ) : ℝ) ^ ((2 * m + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast at h2 ⊢; linarith)

theorem m_e_of (hLS : Lemma_LS) : M_e := by
  intro hO hS hOu hF hA hQ hM hCo hL hZ F d n G _ h0 d' h' hne
  have hR := (i_SFacts hO hS F d n h0.1).1
  have h1 := m_d_of hLS hO hS hF hA hQ hM hCo hL hZ F d n G h0 d' h' hne
  have h2 := l_62 hO hS hOu hF hA F d n G h0 ⟨d', h'⟩ h1.2
  rw [(TrackE.fam_facts h0.1).2.1] at h2
  have h3 : n < 220 := by
    by_contra hc
    exact absurd h2 (not_le.2 (l_63a F _ _ n hR (by omega)))
  have h4 := (l_63b F _ _ n hR).2 h2
  exact ⟨hR, h3, m_43 F _ _ n hR h3 h4, h4⟩

theorem m_filters_of (hLS : Lemma_LS) : M_filters := by
  intro hO hS hOu hF hA hQ hM hCo hL hZ F d n G _ h0 d' h' hne
  haveI := d.finite
  haveI := InCl.finite h0.2.1
  have h1 := m_d_of hLS hO hS hF hA hQ hM hCo hL hZ F d n G h0 d' h' hne
  obtain ⟨hT, hu⟩ := i_34 hO hS hF hA F d n G h0
  obtain ⟨k, hk, hko⟩ := iii_index hO hS hOu (Rbar G) hT d' h'
  have hcT : Nat.card (Soc G) = lieOrder d'.val := by
    rw [← hO d']; exact Nat.card_congr h'.some.toEquiv
  have hGS := p0_card hO h0
  have hX1 : (1 : ℝ) < X0 F d.val.fieldExponent n := by
    exact_mod_cast (show 1 < X0 F d.val.fieldExponent n by rw [X0]; omega)
  have key : ∀ x : ℕ, x.Prime → x ∣ Nat.card (Rbar G) → (x : ℝ) ≤ Xs F d.val.fieldExponent n := by
    intro x px hx
    rw [hk] at hx
    rcases px.dvd_mul.1 hx with h | h
    · exact le_max_of_le_left (by exact_mod_cast h1.1 x px (hcT ▸ h))
    · refine le_max_of_le_right (((lS_iii d'.val d'.property.1).2 x px (h.trans hko)).trans ?_)
      rw [← hcT]
      refine (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.card_pos) h1.2).trans
        (le_of_eq ?_)
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
  have big : ∀ c, BigClass F d.val.characteristic d.val.fieldExponent n c →
      ∃ x, HasClass d.val c x ∧ x ∣ Nat.card (Kourovka.solvableRadical G) := by
    rintro c ⟨hc, x, px, hx, hX⟩
    refine ⟨x, ⟨px, hx⟩, ?_⟩
    have h2 := class_dvd h0.1 hc ⟨px, hx⟩
    rw [← hGS] at h2
    exact (px.dvd_mul.1 h2).resolve_left fun h ↦ absurd (key x px h) (not_le.2 hX)
  refine ⟨fun x px hx ↦ h1.1 x px (hu x ⟨px, hx⟩), ?_, ?_, ?_⟩
  · intro hb
    obtain ⟨x, hx, h⟩ := big _ hb
    exact textI_31_real hO hS F d n h0.1 G h0.2.1 h0.2.2 x hx.1 (.inl hx.2) h
  · intro ho hb
    obtain ⟨x, hx, h⟩ := big _ hb
    exact textI_31_real hO hS F d n h0.1 G h0.2.1 h0.2.2 x hx.1 (.inr (.inl ⟨ho, hx.2⟩)) h
  · intro c c' hb hb'
    obtain ⟨x, hx, h⟩ := big _ hb
    obtain ⟨y, hy, h'⟩ := big _ hb'
    exact i_38 hO hS F d n h0.1 G h0.2.1 c hb.1 c' hb'.1 x y hx hy h h'

theorem m_g_of (hLS : Lemma_LS) : M_g := by
  intro hO hS hOu hF hA hQ hM hCo hL hZ c1 c2 F d n G _ h0 d' h'
  by_contra hne
  haveI := d.finite
  haveI := InCl.finite h0.2.1
  have hreg := m_e_of hLS hO hS hOu hF hA hQ hM hCo hL hZ F d n G h0 d' h' hne
  obtain ⟨f1, f2⟩ := m_filters_of hLS hO hS hOu hF hA hQ hM hCo hL hZ F d n G h0 d' h' hne
  have hcs := c1 F _ _ n hreg f1 f2
  obtain ⟨hT, hu⟩ := i_34 hO hS hF hA F d n G h0
  have hp3 : d.val.characteristic = 3 ∧ d.val.fieldExponent = 1 := by
    rcases hcs with ⟨_, _, h, h'⟩ | ⟨_, _, h, h'⟩ | ⟨_, _, h, h'⟩ <;> exact ⟨h, h'⟩
  obtain ⟨u, s, hus⟩ : ∃ u s, IsSurvivor F n u s := by
    rcases hcs with ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩
    · exact ⟨11, 61, .inl ⟨h, h', rfl, rfl⟩⟩
    · exact ⟨73, 73, .inr (.inl ⟨h, h', rfl, rfl⟩)⟩
    · exact ⟨11, 61, .inr (.inr ⟨h, h', rfl, rfl⟩)⟩
  obtain ⟨pu, ps, iu, is, ho, ha⟩ := m_g_num F n u s hus
  have hS' := ho d.val h0.1 hp3.1 hp3.2
  have hcT : Nat.card (Soc G) = lieOrder d'.val := by
    rw [← hO d']; exact Nat.card_congr h'.some.toEquiv
  have huT : u ∣ lieOrder d'.val := by
    rw [← hcT]; refine hu u ⟨pu, ?_⟩; rw [starOf, hp3.1, hp3.2, iu]
  obtain ⟨k, hk, hko⟩ := iii_index hO hS hOu (Rbar G) hT d' h'
  have hGK := p0_card hO h0
  rw [hS'] at hGK
  have hTS : lieOrder d'.val ∣ surviveOrder F n :=
    ⟨k * Nat.card (Kourovka.solvableRadical G), by rw [← hGK, hk, mul_assoc]⟩
  have ha' := ha d'.val d'.property.1 hTS
  have h61 : 61 ≤ s := by
    rcases hus with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  have hsK : ¬ s ∣ Nat.card (Kourovka.solvableRadical G) :=
    textI_31_real hO hS F d n h0.1 G h0.2.1 h0.2.2 s ps (.inl (by rw [hp3.1, hp3.2, is]))
  have hsS : s ∣ surviveOrder F n := by
    rcases hus with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ <;> decide +kernel
  have hsT : s ∣ lieOrder d'.val := by
    refine j_43 d'.val k s d'.property.1 hko ps (by omega) (by omega) ?_
    rw [← hk]
    exact (ps.dvd_mul.1 (hGK ▸ hsS)).resolve_right hsK
  obtain ⟨j, hj1, hj2, -, hj⟩ := textI_32_real hO hS F d n h0.1 G h0.2.1 h0.2.2
  have pv : ∀ m, m ≠ 0 → padicValNat 3 m = m.factorization 3 := fun m _ ↦ by
    rw [Nat.factorization_def m Nat.prime_three]; exact Nat.padicValNat_def
  rcases c2 F n u s hus (.lie d') (by simp) (by
    rintro d'' h; cases h; rw [← hp3.1]; exact hne) hTS huT with h | h
  · exact h hsT
  · have hv : (Nat.card (Rbar G)).factorization 3 = Item4.L F n * (n - 2 * j) := by
      rw [hp3.1, hp3.2, pow_one] at hj
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hj
    have hT0 : lieOrder d'.val ≠ 0 := by rw [← hcT]; exact Nat.card_pos.ne'
    have hk0 : k ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hk.trans (mul_zero _))
    refine h (k.factorization 3) j ?_ hj1 hj2 ?_
    · change _ ≤ padicValNat 3 (lieOut d'.val)
      rw [pv _ (lieOut_pos _).ne']
      exact (Nat.factorization_le_iff_dvd hk0 (lieOut_pos _).ne').2 hko 3
    · change padicValNat 3 (lieOrder d'.val) + _ = _
      rw [← hv, hk, Nat.factorization_mul hT0 hk0, Finsupp.add_apply, pv _ hT0]

theorem statement_M_of (hLS : Lemma_LS) : Statement_M := by
  intro c o s out ft ca qs bf mu co ls su cr cs F d n hF G _ hG hp
  have hP : IsP0 F d n G := ⟨hF, hG, hp⟩
  haveI := p0_finite hP
  have hA := (i_34 o s ft ca F d n G hP).1
  have hT := TD.nonabSimple_soc hA
  haveI := hT.2.1
  rcases c (Soc G) with h | ⟨m, hm, h⟩ | ⟨d', h⟩ | ⟨t, h⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    haveI := h.1
    exact hab (IsCyclic.commGroup.mul_comm a b)
  · exact l_41 o s out ft ca F d n G hP m hm h
  · exact theorem_J_done o s out ft ca bf F d n G hP d' h
      (m_g_of hLS o s out ft ca qs mu co ls su cr cs F d n G hP d' h)
  · exact l_51 o s ft ca F d n G hP t h

theorem theorem_M_of (hLS : Lemma_LS) : Theorem_M := by
  intro c o s out ft ca qs bf mu co ls su dk ct cr cs F d n h G _ hG
  have hK := statement_M_of hLS c o s out ft ca qs bf mu co ls su cr cs F d n h G hG
  haveI := d.finite
  have hO : InOmega G d.Group := ⟨hG.1, fun x ↦ III_L1_a hG x⟩
  cases F with
  | BC =>
    obtain ⟨d', h1, h2⟩ := theorem_H_done c o s out ft ca dk ct qs d n h G hO hK
    exact ⟨d', h1, fun h ↦ (by cases h), h2⟩
  | Dplus =>
    obtain ⟨h6, he, q, hq, hd⟩ := h
    exact ⟨d, .inl rfl, fun _ ↦ rfl,
      theorem_F_C_done c o s out ft ca dk ct qs d ⟨n, q, hq, hd, h6, he⟩ G hO hK⟩

theorem m_Fam_of (hLS : Lemma_LS) : M_Fam := by
  intro c o s out ft ca qs bf mu co ls su dk ct cr cs d hd G _ hG
  obtain ⟨F, n, hF⟩ := i_coverage d hd
  obtain ⟨d', -, -, ⟨e⟩⟩ := theorem_M_of hLS c o s out ft ca qs bf mu co ls su dk ct cr cs F d n hF G hG
  exact isSimpleGroup_congr e (s d')

/-- Lemma LS from the bounds of the degree and the numbers. -/
theorem lemma_LS_of (a : LS_degree) (b : LS_num) : Lemma_LS := by
  intro hO hS hQ hM hC hL hz l _ d n h2 hl hr
  haveI := d.finite
  have h1 := a hO hS hQ hM hC hL hz l d n h2 hl
    ((lS_1 l d.Group n (nonabSimple_lie hO hS d)).1 hr)
  rw [hO d]
  exact lS_mono _ _ _ (by omega) (by omega) (b d.val d.property)

end Kourovka.Blueprint.TF
