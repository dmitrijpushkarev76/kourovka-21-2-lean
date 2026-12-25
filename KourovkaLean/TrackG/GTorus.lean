import KourovkaLean.TrackG.GNum
import KourovkaLean.TrackD.PSLNum
import KourovkaLean.TrackB.V.TorusOrder

/-!
# TEXT G, section 1: `G_torus_order`, `G_A`, `G_B`

`E6`, `2E6`, `E7` use the Weyl step of `TrackB/V/TorusOrder.lean`, `F4`, `E8` only `φ(e) = rank`.
`cent_mod_center`, `cent_embed` repeat lemmas of `TrackB/V/Cent.lean`.
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup TB4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

theorem g_torus_order : G_torus_order := by
  intro hO hQ hL hU hTC hTP hTO hCC d hd T hT e u hu hud
  obtain ⟨c1, c2, -, -⟩ := class_facts hd hu
  obtain ⟨he, hup, ho⟩ := hu
  have h8 : u ≠ 8 := by rintro rfl; exact absurd hup (by norm_num)
  have gen := fun (h1 : TorusCase d.val) (h2 : ¬ d.val.UsesHalfFrobenius) ↦
    iv_torus_order hO hQ hL hU hTC hTP hTO hCC d h1 h2 T hT
  obtain ⟨dv, hv⟩ := d
  cases dv <;> simp only [InG] at hd <;> rename_i q <;>
    simp only [gClass, Finset.mem_insert, Finset.mem_singleton] at he <;>
    replace ho : orderOf (q.card : ZMod u) = e := ho <;>
    have hq2 : 2 ≤ q.card := TD.two_le_card q
  case E6 =>
    obtain ⟨l, l1, l2, l3, l4⟩ := TB5.weyl_step_E6 q hv T hT
    rw [l3] at hud ⊢
    rcases he with rfl | rfl
    · rw [l4 (TB5.mem_of_ord l1 l2 hup (by omega) hud ho)]
      change _ = cycVal 12 q.card * cycVal 3 q.card; simp
    · exact cyc_only hq2 (by norm_num) l1 (l2.trans (by decide +kernel)) hup hud ho
  case E7 =>
    obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := TB5.weyl_step_E7 q hv T hT
    rw [l3] at hud ⊢
    have hm := TB5.mem_of_ord l1 l2 hup (by omega) hud ho
    rcases he with rfl | rfl | rfl | rfl 
    · rw [l4 hm]; change _ = cycVal 18 q.card * cycVal 2 q.card; simp
    · rw [l5 hm]; change _ = cycVal 14 q.card * cycVal 2 q.card; simp
    · rw [l6 hm]; change _ = cycVal 9 q.card * cycVal 1 q.card; simp
    · rw [l7 hm]; change _ = cycVal 7 q.card * cycVal 1 q.card; simp
  case E8 =>
    obtain ⟨l, l1, l2, l3⟩ := gen trivial (not_half (by simp))
    rw [l3] at hud ⊢
    refine cyc_only hq2 (by omega) l1 (l2.trans ?_) hup hud ho
    change 8 = _
    rcases he with rfl | rfl | rfl | rfl <;> decide +kernel
  case F4 =>
    obtain ⟨l, l1, l2, l3⟩ := gen trivial (not_half (by simp))
    rw [l3] at hud ⊢
    refine cyc_only hq2 (by omega) l1 (l2.trans ?_) hup hud ho
    change 4 = _
    rcases he with rfl | rfl <;> decide +kernel
  case twistedE6 =>
    obtain ⟨l, l1, l2, l3, l4⟩ := TB5.weyl_step_2E6 q hv T hT
    rw [l3] at hud ⊢
    rcases he with rfl | rfl
    · exact cyc_only hq2 (by norm_num) l1 (l2.trans (by decide +kernel)) hup hud ho
    · rw [l4 (TB5.mem_of_ord l1 l2 hup (by omega) hud ho)]
      change _ = cycVal 12 q.card * cycVal 6 q.card; simp

/-- Centralizers in `H/Z(H)` of elements of prime order `u ∤ |Z(H)|`. -/
theorem cent_mod_center {H : Type} [Group H] [Finite H] {u : ℕ} (hu : u.Prime)
    (hZ : ¬ u ∣ Nat.card (center H)) (x : H ⧸ center H) (hx : orderOf x = u) :
    ∃ y : H, orderOf y = u ∧
      Nat.card (centralizer {x}) * Nat.card (center H) = Nat.card (centralizer {y}) ∧
      ((∀ a ∈ centralizer {y}, ∀ b ∈ centralizer {y}, a * b = b * a) →
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hcop : (Nat.card (center H)).Coprime u := ((Nat.Prime.coprime_iff_not_dvd hu).2 hZ).symm
  have hgu : g ^ u ∈ center H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one]
  obtain ⟨w, hw⟩ := (powCoprime hcop).surjective (⟨g ^ u, hgu⟩⁻¹ : center H)
  have hw' : (w : H) ^ u = (g ^ u)⁻¹ := congrArg Subtype.val hw
  have hwc : Commute g (w : H) := mem_center_iff.1 w.2 g
  have hmk : (QuotientGroup.mk (g * w) : H ⧸ center H) = QuotientGroup.mk g :=
    QuotientGroup.mk_mul_of_mem g w.2
  have hyu : (g * w) ^ u = 1 := by rw [hwc.mul_pow, hw', mul_inv_cancel]
  have hy1 : g * w ≠ 1 := by
    intro h
    rw [← hmk, h, QuotientGroup.mk_one, orderOf_one] at hx
    exact hu.one_lt.ne hx
  haveI := Fact.mk hu
  have hyo : orderOf (g * w) = u := orderOf_eq_prime hyu hy1
  have hcom : (centralizer {(QuotientGroup.mk g : H ⧸ center H)}).comap (QuotientGroup.mk' (center H)) =
      centralizer {g * (w : H)} := by
    ext a
    rw [mem_comap, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, ← hmk]
    constructor
    · intro h
      change ((a : H) : H ⧸ center H) * ((g * w : H) : H ⧸ center H) =
        ((g * w : H) : H ⧸ center H) * ((a : H) : H ⧸ center H) at h
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h
      set y := g * (w : H) with hyd
      obtain ⟨z, hz⟩ : ∃ z, z = (a * y)⁻¹ * (y * a) := ⟨_, rfl⟩
      rw [← hz] at h
      have h1 : y * a = a * y * z := by rw [hz]; group
      have hzc : ∀ b, b * z = z * b := mem_center_iff.1 h
      have h2 : a⁻¹ * y * a = y * z := by rw [mul_assoc, h1]; group
      have h3 : (a⁻¹ * y * a) ^ u = 1 := by
        have := conj_pow (a := a⁻¹) (b := y) (i := u)
        rw [inv_inv] at this
        rw [this, hyu]; group
      have h4 : z ^ u = 1 := by
        rw [h2, (show Commute y z from hzc y).mul_pow, hyu, one_mul] at h3; exact h3
      have h5 : z = 1 := by
        have h6 : orderOf (⟨z, h⟩ : center H) ∣ u := orderOf_dvd_of_pow_eq_one (Subtype.ext h4)
        have h7 := orderOf_dvd_natCard (⟨z, h⟩ : center H)
        have h8 := Nat.eq_one_of_dvd_coprimes hcop h7 h6
        exact congrArg Subtype.val (orderOf_eq_one_iff.1 h8)
      change a * y = y * a
      rw [h1, h5, mul_one]
    · intro h
      change ((a : H) : H ⧸ center H) * ((g * w : H) : H ⧸ center H) =
        ((g * w : H) : H ⧸ center H) * ((a : H) : H ⧸ center H)
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h]
  refine ⟨g * w, hyo, ?_, fun hab ↦ ?_⟩
  · have h1 := index_comap_of_surjective (centralizer {(QuotientGroup.mk g : H ⧸ center H)})
      (QuotientGroup.mk'_surjective (center H))
    rw [hcom] at h1
    have h2 := Subgroup.card_mul_index (centralizer {g * (w : H)})
    have h3 := Subgroup.card_mul_index (centralizer {(QuotientGroup.mk g : H ⧸ center H)})
    have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center H)
    have h5 : 0 < (centralizer {(QuotientGroup.mk g : H ⧸ center H)}).index :=
      Nat.pos_of_ne_zero index_ne_zero_of_finite
    refine Nat.eq_of_mul_eq_mul_right h5 ?_
    rw [← h1, h2, h4, ← h3, h1]; ring
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have ha' : a ∈ centralizer {g * (w : H)} := by rw [← hcom]; exact ha
    have hb' : b ∈ centralizer {g * (w : H)} := by rw [← hcom]; exact hb
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hab a ha' b hb']

/-- Centralizers under an embedding with image `F`. -/
theorem cent_embed {H A : Type} [Group H] [Group A] (ι : H →* A) (hι : Function.Injective ι)
    {F : Subgroup A} (hF : ι.range = F) (y : H) :
    Nat.card (centralizer {y}) = Nat.card ↥(F ⊓ centralizer {ι y}) ∧
      ((∀ a ∈ F ⊓ centralizer {ι y}, ∀ b ∈ F ⊓ centralizer {ι y}, a * b = b * a) →
        ∀ a ∈ centralizer {y}, ∀ b ∈ centralizer {y}, a * b = b * a) := by
  have key : ∀ a, a ∈ centralizer {y} ↔ ι a ∈ F ⊓ centralizer {ι y} := by
    intro a
    rw [mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    change a * y = y * a ↔ ι a ∈ F ∧ ι a * ι y = ι y * ι a
    rw [← map_mul, ← map_mul, hι.eq_iff]
    exact ⟨fun h ↦ ⟨hF ▸ ⟨a, rfl⟩, h⟩, fun h ↦ h.2⟩
  refine ⟨Nat.card_congr (Equiv.ofBijective (fun a : centralizer {y} ↦
    (⟨ι a, (key a).1 a.2⟩ : ↥(F ⊓ centralizer {ι y}))) ⟨fun a b hab ↦ ?_, ?_⟩), fun h a ha b hb ↦ ?_⟩
  · exact Subtype.ext (hι (congrArg Subtype.val hab))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ : b ∈ ι.range := hF ▸ hb.1
    exact ⟨⟨a, (key a).2 hb⟩, rfl⟩
  · refine hι ?_
    rw [map_mul, map_mul]
    exact h _ ((key a).1 ha) _ ((key b).1 hb)

theorem g_torusCase {d : LieTypeIndex} (hd : InG d) : TorusCase d := by
  cases d <;> simp only [InG] at hd <;> trivial

theorem g_A : G_A := by
  intro hO _ hQ hL hU hTC hTP hTO hCC d hd e u x hu hx
  haveI := TD.finite_lie hO d
  have ht := (g_std hd).2.1
  obtain ⟨c1, c2, c3, -⟩ := class_facts hd hu
  obtain ⟨-, -, hM, -⟩ := (g_B_num d.val hd).2.2 e hu.1
  obtain ⟨p1, p2⟩ := hQ d ht
  let H := ↥(commutator d.FixedPoints)
  haveI : Finite H := by
    have : Finite d.FixedPoints := inferInstance
    infer_instance
  let ι : H →* d.AmbientGroup :=
    (fixedSubgroup d.steinberg).subtype.comp (commutator d.FixedPoints).subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hF : ι.range = fixedSubgroup d.steinberg := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩; exact b.1.2
    · intro ha
      exact ⟨⟨⟨a, ha⟩, by rw [p1]; trivial⟩, rfl⟩
  have hcz : Nat.card (center H) = diagNumber d.val := by
    let e : H ≃* d.FixedPoints := (MulEquiv.subgroupCongr p1).trans topEquiv
    rw [← p2]; exact Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have hZ : ¬ u ∣ Nat.card (center H) := by
    rw [hcz]; intro h
    have := Nat.le_of_dvd (by norm_num) (h.trans (g_diag hd).1); omega
  obtain ⟨y, hy, h1, h2⟩ := cent_mod_center (H := H) hu.2.1 hZ x hx
  obtain ⟨h3, h4⟩ := cent_embed ι hι hF y
  have hyo : orderOf (ι y) = u := by rw [orderOf_injective ι hι, hy]
  have hyF : ι y ∈ fixedSubgroup d.steinberg := y.1.2
  obtain ⟨h5, h6⟩ := cent_of_orders (M := gTorus d.val e)
    (iv_torus_sum hO hQ hL hU hTC hTP hTO hCC d (g_torusCase hd) (ι y) hyF (by
      rw [hyo]; exact (Nat.coprime_primes hu.2.1 d.val.characteristic_prime).2 c3)) hM
    fun T hT1 hT2 ↦ g_torus_order hO hQ hL hU hTC hTP hTO hCC d hd T hT1 e u hu (by
      have h7 : ι y ∈ ambientFixed d T := ⟨hT2, hyF⟩
      rw [← hyo, ← Subgroup.orderOf_mk _ h7]
      exact _root_.orderOf_dvd_natCard _)
  exact ⟨by rw [← hcz, ← h5, ← h3]; exact h1, h2 (h4 h6)⟩

theorem g_B : G_B := by
  intro hO hS hQ hL hU hTC hTP hTO hCC d hd
  haveI := TD.finite_lie hO d
  have hA := g_A hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨-, b2, b3⟩ := g_B_num d.val hd
  refine ⟨fun e r h ↦ ?_, fun e e' r r' h h' hne ↦ ⟨?_, ?_⟩, fun r h ↦ ?_⟩
  · refine TD.nonadj_of_cent d.val.characteristic_prime h.2.1 fun x hx h1 ↦ ?_
    exact (b3 e h.1).2.2.1 (by rw [← (hA e r x h hx).1]; exact h1.mul_right _)
  · rintro rfl; exact hne (h.2.2.symm.trans h'.2.2)
  · refine TD.nonadj_of_cent h.2.1 h'.2.1 fun x hx h1 ↦ ?_
    exact (b3 e' h'.1).2.2.2 e r h hne (by rw [← (hA e' r' x h' hx).1]; exact h1.mul_right _)
  · refine TD.nonadj_of_cent Nat.prime_two h.2.1 fun x hx h1 ↦ ?_
    have h2 := (hA _ r x h hx).1
    rw [← h2, Nat.mul_div_cancel _ (g_diag hd).2] at b2
    exact (Nat.not_even_iff_odd.2 b2) (even_iff_two_dvd.2 h1)

end Kourovka.Blueprint.TG
