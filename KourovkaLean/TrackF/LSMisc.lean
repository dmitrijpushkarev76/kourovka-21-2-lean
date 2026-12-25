import KourovkaLean.TrackF.AbelL
import KourovkaLean.TrackF.LSNum

/-!
# TEXT M, 4.7, section 5: the Suzuki groups; the small groups with `d ≥ 2`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Item4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem lS_small : LS_small := by
  intro l _ T _ e hT hp hc he
  have h2 := lS_21 l T e hT he
  refine lS_mono _ 7 _ (by norm_num) (by omega) ⟨hp, TF.good_small 8 (by norm_num) (by norm_num) ?_⟩
  exact (Nat.pow_le_pow_left hc 3).trans (by norm_num)

namespace TF

theorem suzuki_coprime (m : ℕ) : Nat.Coprime (2 ^ (2 * m + 1) - 1) (1 + 2 ^ (m + 1)) := by
  refine Nat.dvd_one.1 ?_
  set g := Nat.gcd (2 ^ (2 * m + 1) - 1) (1 + 2 ^ (m + 1))
  have h1 : g ∣ 2 ^ (2 * m + 1) - 1 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 1 + 2 ^ (m + 1) := Nat.gcd_dvd_right _ _
  have h3 : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
    rw [← pow_add, ← pow_succ']; congr 1; ring
  have h4 : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have h5 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  generalize 2 ^ (2 * m + 1) = q at *
  generalize 2 ^ (m + 1) = r at *
  have h6 : 2 * (q - 1) + 1 = (r - 1) * (1 + r) := by
    zify [h5, (by omega : 1 ≤ r)] at h3 ⊢; linarith
  have h7 : g ∣ 2 * (q - 1) + 1 := by rw [h6]; exact h2.mul_left _
  exact (Nat.dvd_add_right (h1.mul_left 2)).1 h7

end TF

theorem lS_suzuki : LS_suzuki := by
  intro hE l _ d m hl hd
  obtain ⟨U, ι, h, hinj, hn, hact⟩ := hE d m hd
  haveI := d.finite
  let F := GaloisField 2 (2 * m + 1)
  haveI : Finite F := inferInstance
  haveI := Fintype.ofFinite F
  have hF : Nat.card F = 2 ^ (2 * m + 1) := GaloisField.card 2 _ (by omega)
  let z : Multiplicative F →* d.Group := (U : Subgroup d.Group).subtype.comp
    ((center (U : Subgroup d.Group)).subtype.comp ι.toMonoidHom)
  have hz : Function.Injective z := fun a b hab ↦
    ι.injective (Subtype.ext (Subtype.ext hab))
  let B : F →+ F →+ F := AddMonoidHom.mul
  have hB : ∀ a b, B a b = a * b := fun _ _ ↦ rfl
  refine TF.abelian_orbitBound (ι := Fˣ) Nat.prime_two hl.symm B (fun y hy c ↦ ⟨c / y, ?_⟩) le_rfl
    (isPGroup_multiplicative F) z hz (fun c ↦ (h c)⁻¹) (fun c v ↦ (c : F) ^ (1 + 2 ^ (m + 1)) * v)
    (fun c v ↦ (c : F) ^ (1 + 2 ^ (m + 1)) * v) (fun c v ↦ ?_) (fun c v y ↦ ?_) _ (fun y hy ↦ ?_)
    inferInstance
  · change B (c / y) y = c
    rw [hB, div_mul_cancel₀ _ hy]
  · rw [inv_inv]; exact hact c v
  · rw [hB, hB]; ring
  · have hU : Nat.card Fˣ = 2 ^ (2 * m + 1) - 1 := by rw [Nat.card_units, hF]
    have hi : Function.Injective fun c : Fˣ ↦ (c : F) ^ (1 + 2 ^ (m + 1)) * y := by
      intro a b hab
      have h1 : a ^ (1 + 2 ^ (m + 1)) = b ^ (1 + 2 ^ (m + 1)) := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact mul_right_cancel₀ hy hab)
      exact (Nat.Coprime.pow_left_bijective (by rw [hU]; exact TF.suzuki_coprime m)).1 h1
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hi, hU]

end Kourovka.Blueprint
