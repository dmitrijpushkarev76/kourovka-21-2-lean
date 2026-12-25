import KourovkaLean.TrackE.DFive
import KourovkaLean.TrackE.DSix
import KourovkaLean.TrackE.HMain

/-!
# TEXT D: `Theorem_D`, `D_Fam`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TD TrackE
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem theorem_D : Theorem_D := by
  intro hC hO hS hOut hFT hCA hU hCC hQ d hd G _ hG
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨hAS, h41⟩ := d_41 hO hS hFT hCA d hd G hG
  obtain ⟨-, -, h42⟩ := d_42 hC hO hS hOut hFT hCA d hd G hG
  have h43 := d_43 hC hO hS hOut hFT hCA d hd G hG
  have h44 := d_44 hC hO hS hOut hFT hCA hU hCC hQ d hd G hG
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  haveI := hT.2.1
  obtain ⟨-, -, hc1, -, -, -, hpr, -⟩ := d_0 d.val hd
  obtain ⟨p1, -⟩ := InD.prod_dvd hd
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, htt, h3, ho, hM, hM', hSS⟩ := InD.form hd
  have hp := d.val.characteristic_prime
  have hp2 : d.val.characteristic ≠ 2 := by rw [a3]; exact hq
  have hS0 := (order_pos d.val hst).ne'
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hcR := card_Rbar_dvd hO hGo
  have hK0 : Nat.card (solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  have hR0 : Nat.card (Rbar G) ≠ 0 := Nat.card_pos.ne'
  -- `|K| = q^e 2^i`
  obtain ⟨e, i, hei, hK⟩ : ∃ e i, (e = 0 ∧ i = 0 ∨ e = 6) ∧
      Nat.card (solvableRadical G) = d.val.fieldOrder ^ e * 2 ^ i := by
    rcases h44 with h | ⟨i, h⟩
    · exact ⟨0, 0, .inl ⟨rfl, rfl⟩, by rw [h, Subgroup.card_bot]; norm_num⟩
    · exact ⟨6, i, .inr rfl, h⟩
  have he6 : e ≤ 6 := by rcases hei with ⟨h, -⟩ | h <;> omega
  have hM9 : M = 9 ∨ M = 12 := by rcases hM' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hQ0 : 0 < d.val.fieldOrder := by rw [a2]; omega
  -- `|G/K|_p = q^(M-e)`
  have hpR : rPart d.val.characteristic (Nat.card (Rbar G)) = d.val.fieldOrder ^ (M - e) := by
    have h1 : rPart d.val.characteristic (Nat.card (Rbar G)) *
        rPart d.val.characteristic (Nat.card (solvableRadical G)) = d.val.fieldOrder ^ M := by
      rw [← TD.rPart_mul hR0 hK0, card_Rbar, hcG, lie_charPart d.val hst htt, hM]
    have h2 : rPart d.val.characteristic (Nat.card (solvableRadical G)) = d.val.fieldOrder ^ e := by
      rw [hK]
      have h4 : d.val.fieldOrder ^ e = d.val.characteristic ^ (d.val.fieldExponent * e) := by
        rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul]
      rw [h4]
      refine rPart_of_form hp (m := 2 ^ i) rfl fun h1 ↦ hp2 ?_
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1)
    rw [h2] at h1
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hQ0 e) ?_
    rw [h1, ← pow_add]; congr 1; omega
  -- `c_s c_t c_w ∣ |G/K|`
  have hcc : dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder ∣ Nat.card (Rbar G) := by
    refine Nat.Coprime.dvd_of_dvd_mul_right (n := Nat.card (solvableRadical G)) ?_ ?_
    · exact Nat.coprime_of_dvd fun r hr h5 h6 ↦ h32 r hr h5 h6
    · rw [card_Rbar, hcG]
      refine Dvd.dvd.trans (Nat.mul_dvd_mul_left _ (dvd_pow_self _ ?_)) p1
      split_ifs <;> norm_num
  have hcco : (dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder).Coprime 2 := by
    have h2 : ∀ x ∈ ({dS d.val.fieldOrder, dT d.val.fieldOrder, dW d.val.fieldOrder} : Set ℕ),
        x.Coprime 2 := fun x hx ↦ Nat.coprime_two_right.2 (hc1 x hx).2.1
    exact ((h2 _ (by simp)).mul_left (h2 _ (by simp))).mul_left (h2 _ (by simp))
  -- alternating and sporadic groups: `|Out T|` is a power of 2
  have two : ∀ k j : ℕ, Nat.card (Rbar G) = Nat.card (Soc G) * k → k ∣ 2 ^ j →
      dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder ∣ Nat.card (Soc G) ∧
        rPart d.val.characteristic (Nat.card (Soc G)) = d.val.fieldOrder ^ (M - e) := by
    intro k j h1 h2
    refine ⟨((hcco.pow_right j).coprime_dvd_right h2).dvd_of_dvd_mul_right (h1 ▸ hcc), ?_⟩
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at h1; exact hR0 h1
    rw [← hpR, h1, TD.rPart_mul Nat.card_pos.ne' hk0, rPart_one_of (a := k) fun h ↦ hp2 ?_, mul_one]
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (h.trans h2))
  have hTS : Nat.card (Soc G) ∣ lieOrder d.val := (card_subgroup_dvd_card _).trans hcR
  rcases hC (Soc G) with ⟨hcy, -⟩ | ⟨m', hm5, ⟨i'⟩⟩ | ⟨d', ⟨f⟩⟩ | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exfalso
    have hN : NonabSimple (alternatingGroup (Fin m')) := by
      refine ⟨inferInstance, isSimpleGroup_congr i'.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨i' x, i' y, fun h ↦ hxy (i'.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h4⟩ := index_gen hN i'
    rw [hOut.2 m' hm5] at h4
    have hcA : Nat.card (Soc G) = m'.factorial / 2 :=
      (Nat.card_congr i'.toEquiv).trans (card_Alt m' (by omega))
    have h5 : k ∣ 2 ^ 2 := by split_ifs at h4 <;> [exact h4; exact h4.trans (by norm_num)]
    rw [← Nat.card_congr i'.toEquiv] at h2
    obtain ⟨h6, h7⟩ := two k 2 h2 h5
    rw [hcA] at h6 h7 hTS
    refine d_7 d.val hd m' hm5 hTS ?_ ((dvd_mul_right _ _).trans h6)
    refine Dvd.dvd.trans ?_ (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega : 2 ≤ m')))
    refine Dvd.dvd.trans (pow_dvd_pow _ ?_) (h7 ▸ rPart_dvd _ _)
    rw [hM]; omega
  · -- Lie type
    obtain ⟨k, k1, k2⟩ := index_lie hO hS hOut d' f
    have hcT : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr f.toEquiv, hO d']
    have hD : DHyp d.val d'.val k e i :=
      ⟨hd, d'.2.1, k2, hei, by rw [← k1, ← hK, card_Rbar, hcG]⟩
    by_cases hch : d'.val.characteristic = d.val.characteristic
    · obtain ⟨hL, hk1, he0⟩ := d_5 _ _ _ _ _ hD hch fun v j hv hj hvo ↦ by
        rw [← hcT]; exact h42 d' ⟨f⟩ hch v j hv hj hvo
      haveI := finite_lie hO d'
      exact ⟨d', hL, iso_of_soc (by rw [hG.1, hO d, hO d', LikeS.order hL]) f⟩
    · exfalso
      refine d_6 _ _ _ _ _ hD hch fun u hu hud ↦ ⟨hcT ▸ h41 u hu hud, ?_⟩
      -- a 2-chief factor of `K`
      by_cases hi0 : i = 0
      · exact .inl hi0
      right
      have h2K : 2 ∣ Nat.card (solvableRadical G) := by
        rw [hK]; exact (dvd_pow_self 2 hi0).mul_left _
      obtain ⟨A, B, j, hAB, hAK, hj, hj1⟩ := exists_chief Nat.prime_two h2K
      have huc : u ∣ dS d.val.fieldOrder * dT d.val.fieldOrder * dW d.val.fieldOrder ∧ 7 ≤ u := by
        unfold dU at hud
        split_ifs at hud
        · exact ⟨(hud.mul_right _).mul_right _, ((hpr u hu).2.2.2.1 hud).1⟩
        · exact ⟨(hud.mul_left _).mul_right _, ((hpr u hu).2.2.2.2.1 hud).1⟩
      have h7 := iii_L5 G 2 u Nat.prime_two hu (by omega) (by
          rw [hcG]; exact ((huc.1.trans hcc).trans hcR))
        (hGo.nonadjacent ((d_13 hO hS d hd).2.2 u hu hud)) A B hAB.normal_top hAB.normal_bot
        hAB.lt.le (fun h ↦ h32 u hu huc.1 (h.trans (card_dvd_of_le (hAB.lt.le.trans hAK)))) j hj
      have h8 : 2 ^ j ∣ 2 ^ i := by
        have h9 : 2 ^ j ∣ d.val.fieldOrder ^ e * 2 ^ i := by
          rw [← hK, ← hj]
          exact (B.relIndex_dvd_card A).trans (card_dvd_of_le hAK)
        refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h9
        refine Nat.Coprime.pow _ _ (Nat.coprime_two_left.2 ?_)
        rw [a2, Nat.odd_iff]; exact ho
      have h9 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h8
      exact (Nat.le_of_dvd hj1 h7).trans h9
  · exfalso
    obtain ⟨k, h2, h4⟩ := index_gen hT (MulEquiv.refl _)
    rw [hs.2.1] at h4
    have h5 : k ∣ 2 ^ 1 := h4.trans (by cases s <;> decide)
    obtain ⟨h6, h7⟩ := two k 1 h2 h5
    rw [hs.1] at h6 h7 hTS
    refine d_8 d.val hd s (M - e) hTS ?_ ?_ h7 h6
    · rcases hM9 with rfl | rfl <;> rcases hei with ⟨rfl, -⟩ | rfl <;> norm_num
    · omega

theorem d_Fam : D_Fam := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 d hd G _ hG
  have hin : InD d.val := by
    obtain ⟨d, hv⟩ := d
    have hr := (LieTypeIndex.inStandardRange_iff _).1 hv.1
    cases d with
    | B n q =>
      simp only [part] at hd
      split_ifs at hd with a b c e f
      subst f
      exact ⟨q, a, .inr (.inl rfl)⟩
    | C n q =>
      simp only [part] at hd
      split_ifs at hd with a
      subst a
      exact ⟨q, hr.2, .inl rfl⟩
    | D n q =>
      simp only [part] at hd
      split_ifs at hd with a b c
      subst c
      exact ⟨q, a, .inr (.inr rfl)⟩
    | _ => simp only [part] at hd <;> (try split_ifs at hd) <;> exact absurd hd (by decide)
  obtain ⟨d', -, ⟨e⟩⟩ := theorem_D h1 h2 h3 h4 h5 h6 h7 h8 h9 d hin G hG
  exact isSimpleGroup_congr e (h3 d')

end Kourovka.Blueprint
