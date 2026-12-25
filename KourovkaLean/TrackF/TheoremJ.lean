import KourovkaLean.TrackF.TextI37
import KourovkaLean.TrackF.JNum
import KourovkaLean.TrackF.Singer
import KourovkaLean.TrackB.Aut

/-!
# TEXT J: Claim I
-/

namespace Kourovka.Blueprint

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex)
open TF

theorem theorem_J_done : Theorem_J := by
  intro hO hS hOu hF hA hB F d n G _ h0 d' h' hch
  haveI := d.finite
  haveI := InCl.finite h0.2.1
  obtain ⟨hT, hu⟩ := i_34 hO hS hF hA F d n G h0
  obtain ⟨hR, hSF⟩ := i_SFacts hO hS F d n h0.1
  have hL := hR.L_ge
  obtain ⟨k, hk, hko⟩ := iii_index hO hS hOu (Rbar G) hT d' h'
  have hq := (TrackE.fam_facts h0.1).2.1
  have hGS := p0_card hO h0
  obtain ⟨j, hj1, hj2, -, hj⟩ := textI_32_real hO hS F d n h0.1 G h0.2.1 h0.2.2
  have hdiv : ∀ c ∈ Item4.J F n, ∀ x, HasClass d.val c x →
      ¬ x ∣ Nat.card (Kourovka.solvableRadical G) → x ∣ lieOrder d'.val * k := by
    intro c hc x hx hxK
    rw [← hk]
    exact (hx.1.dvd_mul.1 (hGS ▸ class_dvd h0.1 hc hx)).resolve_right hxK
  have hJ2L : 2 * Item4.L F n ∈ Item4.J F n := Item4.two_L_mem hR
  have hJL : Odd (Item4.L F n) → Item4.L F n ∈ Item4.J F n := Item4.L_mem hR
  have hJ2 : 2 * Item4.L F n - 2 ∈ Item4.J F n := by
    have h1 := (i_15 F _ _ n hR).1
    cases F with
    | BC => exact h1 (.inr (.inl rfl))
    | Dplus =>
      refine h1 (.inr (.inl ?_))
      change 2 * (n - 1) - 2 = 2 * n - 4; omega
  have H : JHyp F d.val d'.val n k (n - 2 * j) := by
    refine ⟨h0.1, d'.property.1, hch, hko, ?_, ⟨j, hj1, hj2, rfl⟩, ?_, ?_⟩
    · rw [← hk, ← hGS]; exact dvd_mul_right _ _
    · rw [← hk, hq]; exact hj
    · rintro s (hs | ⟨ho, hs⟩)
      · exact hdiv _ hJ2L s hs (textI_31_real hO hS F d n h0.1 G h0.2.1 h0.2.2 s hs.1 (.inl hs.2))
      · exact hdiv _ (hJL ho) s hs
          (textI_31_real hO hS F d n h0.1 G h0.2.1 h0.2.2 s hs.1 (.inr (.inl ⟨ho, hs.2⟩)))
  have hq1 : 1 < d.val.fieldOrder := d.val.one_lt_fieldOrder
  by_cases hx : ∃ x, HasClass d.val (2 * Item4.L F n - 2) x ∧
      x ∣ Nat.card (Kourovka.solvableRadical G)
  · -- Case B
    obtain ⟨x, hx, hxK⟩ := hx
    have hpp := H.2.2.2.2.2.2.1
    rcases i_37 hO hS hF hA hB F d n G h0 _ hJ2 x hx hxK with h | ⟨h, rfl, hodd⟩
    · -- `p` divides `|T|`
      rw [hk, hpp] at h
      have h1 := (Nat.pow_eq_one.1 h).resolve_left (by omega)
      have h2 := (j_52' H).2.2
      rw [h1, mul_zero] at h2
      have h3 := (J1_ge d'.val d'.property.1 (jhyp_top H).1).2
      have h4 := Nat.mul_pos d'.val.fieldExponent_pos h3
      omega
    · have hm : n - 2 * j = 1 := by
        rw [hk, hpp] at h
        have h1 := Nat.pow_right_injective hq1 h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Item4.L .BC n) (by rw [h1, mul_one])
      rw [hm] at H
      have hn5 : 5 ≤ n := by
        have : 4 ≤ n := hR.n_range
        obtain ⟨r, rfl⟩ := hodd; omega
      have hJ4 : 2 * n - 4 ∈ Item4.J .BC n := by
        have h1 := (i_15 .BC _ _ n hR).1
        refine h1 (.inr (.inr ?_))
        rw [Set.mem_singleton_iff, if_neg (by omega)]
      refine j_53 d.val d'.val n k hn5 H fun y hy ↦ hdiv _ hJ4 y hy fun hyK ↦ ?_
      have h1 := i_38 hO hS .BC d n h0.1 G h0.2.1 _ hJ2 _ hJ4 x y hx hy hxK hyK
      change 2 * n - 2 = 2 * n - 4 at h1
      omega
  · obtain ⟨rfl, q', hd', hq'⟩ := j_54 F d.val d'.val n k _ H fun x hc ↦
      hdiv _ hJ2 x hc fun h ↦ hx ⟨x, hc, h⟩
    have hn : 6 ≤ n ∧ Even n := hR.n_range
    have hLo : Odd (n - 1) := by obtain ⟨i, hi⟩ := hn.2; exact ⟨i - 1, by omega⟩
    obtain ⟨-, -, hne⟩ := i_15 .Dplus _ _ _ hR
    obtain ⟨-, x, px, -, ix⟩ := hne _ hJ2L
    obtain ⟨-, y, py, -, iy⟩ := hne _ (hJL hLo)
    obtain ⟨z, hz⟩ := j_54_Singer d' (n - 1) d.val.fieldOrder q' (by omega) hLo
      (by rw [hd']; congr 1) hq' x y px py (by rw [hq]; exact ix) (by rw [hq]; exact iy)
    obtain ⟨e⟩ := h'
    have hna : Nonadjacent G x y := InCl.nonadjacent h0.2.1 (hSF.classes x y px py
      (by rw [ix]; exact hJ2L) (by rw [iy]; exact hJL hLo) (by
        rw [ix, iy]; change 2 * (n - 1) ≠ n - 1; omega))
    refine hna.quotient (Kourovka.solvableRadical G) ⟨((e.symm z : Soc G) : Rbar G), ?_⟩
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hz]

end Kourovka.Blueprint
