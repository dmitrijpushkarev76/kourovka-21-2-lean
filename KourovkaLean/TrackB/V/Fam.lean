import KourovkaLean.TrackB.V.Steps
import KourovkaLean.TrackB.V.Table

/-!
# Step E and the theorem of Part V (`V_stepE`, `V_Fam`)
-/

namespace Kourovka.Blueprint.TB5

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem v_stepE : V_stepE := by
  intro hC hO hS hOut hZ d hd X _ _ hX hc hu
  by_contra hs
  obtain ⟨d', c2, nt, ⟨e⟩⟩ := v_5_kind hC hO hS hOut d hd X hX hc hs
  obtain ⟨k, hk, hk'⟩ := iii_index hO hS hOut X hX d' ⟨e⟩
  have hT : Nat.card (Subgroup.socle X) = lieOrder d'.val := (Nat.card_congr e.toEquiv).trans (hO d')
  have t := v_5_top hZ d d'.val hd d'.2 c2 nt k (hc ▸ hk) hk' (fun u h ↦ hT ▸ hu u h)
  have h1 := v_5_table hZ d d'.val hd d'.2 c2 nt t.1 t.2 k (hc ▸ hk) hk'
  apply hs
  have h5 : Nat.card (Subgroup.socle X) = Nat.card X := by rw [hT, hc, h1]
  have h6 : Subgroup.socle X = ⊤ := Subgroup.eq_top_of_card_eq _ h5
  haveI := hS d'
  haveI : IsSimpleGroup (Subgroup.socle X) := e.isSimpleGroup
  exact ((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h6.symm)) :
    X ≃* Subgroup.socle X).isSimpleGroup

theorem coverV (d : LieTypeIndex) (hd : part d = .V) : InV d := by
  cases d <;> simp only [part, InV] at hd ⊢ <;> (try split_ifs at hd) <;> grind

/-- **The theorem of Part V.** -/
theorem v_Fam : V_Fam := by
  intro hC hO hS hOut hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd G _ hG
  have hd' := coverV d.1 hd
  obtain ⟨-, h2, h3⟩ := v_stepD hO hS hQ hL hU hTC hTP hTO hCC hZ hFT hF hCA d hd' G hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  exact v_stepE hC hO hS hOut hZ d.1 hd' G h2 (hG.1.trans (hO d)) h3

end Kourovka.Blueprint.TB5
