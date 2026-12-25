import KourovkaLean.TrackF.TextI
import KourovkaLean.TrackF.Central

/-!
# TEXT I, (3.7)
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex)

namespace TF

/-- The classes `k ∈ J` with `η(k) = L` are `2L` and `L` for `L` odd. -/
theorem eta_eq_L {F : Item4.Family} {n k : ℕ} (h : Item4.eta k = Item4.L F n) :
    k = 2 * Item4.L F n ∨ Odd (Item4.L F n) ∧ k = Item4.L F n := by
  rw [Item4.eta] at h
  split_ifs at h with hk
  · exact .inr ⟨h ▸ hk, h⟩
  · left; have := (Nat.not_odd_iff_even.1 hk).two_dvd; omega

end TF

open TF

theorem i_37 : I_37 := by
  intro o s ft ca bf F d n G _ hP k hk r hr hrK
  haveI := p0_finite hP
  have h34 := i_34 o s ft ca F d n G hP
  have hcG := p0_card o hP
  obtain ⟨hF, hG, hp⟩ := hP
  obtain ⟨hR, hS⟩ := i_SFacts o s F d n hF
  have hq := (TrackE.fam_facts hF).2.1
  haveI := d.finite
  have h31 := fun hc ↦ textI_31_real o s F d n hF G hG hp r hr.1 hc hrK
  have hL := hR.L_ge
  have hk3 := ((i_15 F _ _ n hR).2.2 k hk).1
  have hkJ := TrackE.J_iff.1 hk
  have hr3 : 3 ≤ Item4.index d.val.characteristic d.val.fieldExponent r := by rw [hr.2]; exact hk3
  have hrp := (Item4.index_facts hR hr.1 hr3).1
  -- a prime of class `u*`
  have hu0 := (i_18.1 F _ _ n hR).1
  obtain ⟨u, hu, -, hu2⟩ := ((i_15 F _ _ n hR).2.2 _ hu0).2
  have huK := textI_31_real o s F d n hF G hG hp u hu (.inr (.inr hu2))
  have hku : k ≠ Item4.uStar F d.val.characteristic d.val.fieldExponent n := fun h ↦
    h31 (.inr (.inr (hr.2.trans h)))
  have hru : Nonadjacent G r u := InCl.nonadjacent hG (hS.classes r u hr.1 hu (by rw [hr.2]; exact hk)
    (by rw [hu2]; exact hu0) (by rw [hr.2, hu2]; exact hku))
  have hur : u ≠ r := by rintro rfl; exact huK hrK
  rcases i_36 bf G h34.1 d.val.characteristic r d.val.characteristic_prime hr.1 hR.odd hrp hrK with
    h | h
  · exact absurd hru (h u hu (h34.2 u ⟨hu, hu2⟩) huK hur)
  have heta : Item4.eta k ≤ Item4.L F n - 1 := by
    by_contra hc
    rcases eta_eq_L (F := F) (n := n) (k := k) (by omega) with h5 | ⟨h5, h6⟩
    · exact h31 (.inl (hr.2.trans h5))
    · exact h31 (.inr (.inl ⟨h5, hr.2.trans h6⟩))
  have h16 := (i_16 F d.val n hF r hr.1 (by rw [hr.2]; exact hk)).2
  rw [hr.2] at h16
  have hq3 : 3 ≤ d.val.fieldOrder := by
    rw [hq]
    exact hR.three_le.trans (Nat.le_self_pow (by have := hR.f_pos; omega) _)
  have hKS : rPart r (Nat.card (solvableRadical G)) ≤ 2 * d.val.fieldOrder ^ (Item4.L F n - 1) := by
    have h5 : rPart r (Nat.card (solvableRadical G)) ≤ rPart r (lieOrder d.val) := by
      refine Nat.le_of_dvd (pow_pos hr.1.pos _) (pow_dvd_rPart hr.1 ?_ ((rPart_dvd _ _).trans ?_))
      · rw [← hcG]; exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
      · rw [← hcG]; exact dvd_mul_left _ _
    have h6 := Nat.pow_le_pow_right (by omega : 0 < d.val.fieldOrder) heta
    have h7 : 1 ≤ d.val.fieldOrder ^ (Item4.L F n - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨j, hj1, hj2, -, hj⟩ := textI_32_real o s F d n hF G hG hp
  rw [← hq] at hj
  have hj' : rPart d.val.characteristic (Nat.card (Rbar G)) =
      d.val.fieldOrder ^ (Item4.L F n * (n - 2 * j)) := hj
  rcases Nat.lt_or_ge (n - 2 * j) 2 with hm | hm
  · rcases Nat.lt_or_ge (n - 2 * j) 1 with hm0 | hm1
    · left; rw [hj', show n - 2 * j = 0 by omega, mul_zero, pow_zero]
    · right
      have hodd : Odd n := ⟨j, by omega⟩
      refine ⟨by rw [hj', show n - 2 * j = 1 by omega, mul_one], ?_, hodd⟩
      cases F with
      | BC => rfl
      | Dplus => exact absurd hR.n_range.2 (Nat.not_even_iff_odd.2 hodd)
  · exfalso
    set L := Item4.L F n
    set Q := d.val.fieldOrder
    have h8 : ((Q ^ (L * 2) : ℕ) : ℝ) < ((2 * Q ^ (L - 1) : ℕ) : ℝ) ^ (1.4 : ℝ) := by
      refine lt_of_le_of_lt ?_ (h.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKS)
        (by norm_num)))
      rw [hj']
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < Q) (Nat.mul_le_mul_left L hm)
    have h9 := pow_lt_pow_left₀ h8 (by positivity) (n := 10) (by norm_num)
    rw [← Real.rpow_natCast (((2 * Q ^ (L - 1) : ℕ) : ℝ) ^ (1.4 : ℝ)), ← Real.rpow_mul (by positivity),
      show (1.4 : ℝ) * ((10 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h9
    have h10 : (Q ^ (L * 2)) ^ 10 < (2 * Q ^ (L - 1)) ^ 14 := by exact_mod_cast h9
    have h11 : (2 * Q ^ (L - 1)) ^ 14 ≤ (Q * Q ^ (L - 1)) ^ 14 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 14
    rw [← pow_succ', show L - 1 + 1 = L by omega, ← pow_mul] at h11
    rw [← pow_mul] at h10
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < Q)).1 (h10.trans_le h11)
    omega

end Kourovka.Blueprint
