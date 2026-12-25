import KourovkaLean.TrackB.V.Cent
import KourovkaLean.TrackB.V.Exponent
import KourovkaLean.TrackB.Red

/-!
# Steps B, C, D (`V_stepB`, `V_stepC`, `V_stepD`)
-/

namespace Kourovka.Blueprint.TB5

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

theorem v_stepB : V_stepB := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  obtain ⟨a1, a2⟩ := v_adjacency hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨⟨u₁, u₂, h1, h2, -⟩, p2, -⟩ := v_primes hZ d.val hd
  have dv : ∀ u, IsV1 d.val u ∨ IsV2 d.val u → 13 ≤ u ∧ u ∣ Nat.card d.Group := fun u h ↦ by
    rw [hO d]; exact p2 u h
  obtain ⟨k1, l1⟩ := dv u₁ (.inl h1)
  obtain ⟨k2, l2⟩ := dv u₂ (.inr h2)
  obtain ⟨m1, m2, -⟩ := a2 u₁ u₂ h1 h2
  have hns := not_solvable_three hG Nat.prime_two h1.1 h2.1 (by omega) (by omega) m1
    (two_dvd_S hO hc) l1 l2 (a1 _ (.inl h1)) (a1 _ (.inr h2)) m2
  haveI := Fact.mk Nat.prime_two
  obtain ⟨P⟩ : Nonempty (Sylow 2 d.Group) := inferInstance
  have key : ∀ u, IsV1 d.val u ∨ IsV2 d.val u → TauCeti.IsAlmostSimple (Rbar G) ∧
      ¬ u ∣ Nat.card (solvableRadical G) ∧ u ∣ Nat.card (Soc G) := by
    intro u hu
    have hup : u.Prime := hu.elim (·.1) (·.1)
    obtain ⟨k3, l3⟩ := dv u hu
    have b1 := iii_L3 hFT hF d.Group G hG u P hup (by omega) l3 (a1 u hu)
      (v_twoExponent hO d hd P) hns
    obtain ⟨b2, b3⟩ := iii_L4 hFT hCA d.Group G hG u hup (by omega) l3 (a1 u hu) b1 hns
    exact ⟨b2, b1, b3⟩
  exact ⟨hns, (key u₁ (.inl h1)).1, fun u hu ↦ (key u hu).2⟩

theorem v_stepC : V_stepC := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G _ hG h2K
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  have hf : 1 ≤ d.val.fieldExponent := TB4.exp_pos d.val
  obtain ⟨a1, -⟩ := v_adjacency hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨⟨u₁, u₂, h1, h2, w1, w2⟩, p2, -, -, hlcm⟩ := v_primes hZ d.val hd
  obtain ⟨-, b0, b⟩ := v_stepB hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G hG
  have dvd : ∀ u, IsV1 d.val u ∨ IsV2 d.val u →
      orderOf (2 : ZMod u) ∣ (Nat.card (solvableRadical G)).factorization 2 := by
    intro u hu
    obtain ⟨c1, c2⟩ := b u hu
    have h13 := (p2 u hu).1
    have hu2 : 2 ≠ u := by omega
    exact ord_dvd_val Nat.prime_two (hu.elim (·.1) (·.1)) hu2
      (c2.trans dvd_G_of_soc) c1 (InCl.nonadjacent hG (a1 u hu))
  have k1 := dvd u₁ (.inl h1)
  have k2 := dvd u₂ (.inr h2)
  rw [w1] at k1
  rw [w2] at k2
  have k3 := Nat.lcm_dvd k1 k2
  rw [Nat.lcm_mul_right] at k3
  have h4 : 1 ≤ (Nat.card (solvableRadical G)).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h2K
  have h5 := Nat.le_of_dvd h4 k3
  -- `|G/K|` is even
  haveI := (solvableRadicalSpec G).1
  have hT := (index_gen b0).1
  have h6 : 2 ∣ Nat.card (Soc G) := by
    by_contra h6
    haveI := hT.1
    haveI := hT.2.1
    have h7 := hFT (Soc G) (Nat.not_even_iff_odd.1 fun h ↦ h6 h.two_dvd)
    obtain ⟨a, b, hab⟩ := hT.2.2
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 h7 a b)
  have h7 : 2 ∣ Nat.card (Rbar G) := h6.trans (Subgroup.card_subgroup_dvd_card _)
  have h8 : Nat.card G = Nat.card (Rbar G) * Nat.card (solvableRadical G) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have h9 : (Nat.card G).factorization 2 = d.val.fieldExponent * topM d.val := by
    have := v_two hd
    rw [← hO d, ← hG.1] at this
    exact Nat.pow_right_injective le_rfl this
  rw [h8, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply] at h9
  have h10 : 1 ≤ (Nat.card (Rbar G)).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h7
  have h11 := Nat.mul_le_mul_right d.val.fieldExponent hlcm
  rw [mul_comm] at h9
  omega

theorem v_stepD : V_stepD := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨-, b0, b⟩ := v_stepB hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G hG
  have hodd := v_stepC hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G hG
  obtain ⟨-, a2⟩ := v_adjacency hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨⟨u₁, u₂, h1, h2, -⟩, -⟩ := v_primes hZ d.val hd
  obtain ⟨c1, c2⟩ := b u₁ (.inl h1)
  obtain ⟨e1, e2⟩ := b u₂ (.inr h2)
  have hK : solvableRadical G = ⊥ := by
    refine iii_L8 d.Group G hG hodd b0 u₁ u₂ h1.1 h2.1 c2 e2 c1 e1 (a2 u₁ u₂ h1 h2).2.2 ?_
    intro r k hr hr2 hk hrk
    rw [hO d] at hrk ⊢
    exact v_4_GL d.val hd r k hr hr2 hk hrk
  haveI := (solvableRadicalSpec G).1
  refine ⟨hK, isAlmostSimple_congr (rbarEquiv hK) b0, fun u hu ↦ ?_⟩
  rw [← card_soc_eq hK]
  exact (b u hu).2

end Kourovka.Blueprint.TB5
