import KourovkaLean.TrackB.V.TorusOrder
import KourovkaLean.TrackB.V.Nums

/-!
# Lemma A′ and the corollaries (`V_LemmaA'`, `V_adjacency`)
-/

namespace Kourovka.Blueprint.TB5

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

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
      have h2 : a⁻¹ * y * a = y * z := by
        rw [mul_assoc, h1]; group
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
    exact ⟨fun h ↦ ⟨hF ▸ ⟨a, rfl⟩, h.map ι⟩, fun h ↦ hι (by
      rw [map_mul, map_mul]; exact h.2)⟩
  refine ⟨Nat.card_congr (Equiv.ofBijective (fun a : centralizer {y} ↦
    (⟨ι a, (key a).1 a.2⟩ : ↥(F ⊓ centralizer {ι y}))) ⟨fun a b hab ↦ ?_, ?_⟩), fun h a ha b hb ↦ ?_⟩
  · exact Subtype.ext (hι (congrArg Subtype.val hab))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ : b ∈ ι.range := hF ▸ hb.1
    exact ⟨⟨a, (key a).2 hb⟩, rfl⟩
  · refine hι ?_
    rw [map_mul, map_mul]
    exact h _ ((key a).1 ha) _ ((key b).1 hb)

theorem v_torusCase {d : LieTypeIndex} (hd : InV d) : TorusCase d := by
  cases d <;> simp only [InV] at hd <;> trivial

theorem v_diag {d : LieTypeIndex} (hd : InV d) : diagNumber d ∣ 6 := by
  cases d <;> simp only [InV] at hd <;> simp only [diagNumber] <;>
    first | exact one_dvd _ | exact (Nat.gcd_dvd_left _ _).trans (by norm_num)

theorem v_LemmaA' : V_LemmaA' := by
  intro hO _ hQ hL hU hTC hTP hTO hCC d hd u x hx
  haveI := finite_lie hO d
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  obtain ⟨o1, o2, -⟩ := v_cor_num d.val hd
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
  -- one prime and one number
  have main : ∀ M : ℕ, Odd M → u.Prime → 13 ≤ u →
      (∀ T, StableTorus d T → u ∣ Nat.card (ambientFixed d T) → Nat.card (ambientFixed d T) = M) →
      Nat.card (centralizer {x}) * diagNumber d.val = M ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a := by
    intro M hM hu h13 hT
    have hZ : ¬ u ∣ Nat.card (center H) := by
      rw [hcz]; intro h
      have := Nat.le_of_dvd (by norm_num) (h.trans (v_diag hd)); omega
    obtain ⟨y, hy, h1, h2⟩ := cent_mod_center (H := H) hu hZ x hx
    obtain ⟨h3, h4⟩ := cent_embed ι hι hF y
    have hyo : orderOf (ι y) = u := by rw [orderOf_injective ι hι, hy]
    have hyF : ι y ∈ fixedSubgroup d.steinberg := y.1.2
    obtain ⟨h5, h6⟩ := TB4.cent_of_orders (M := M)
      (TB4.iv_torus_sum hO hQ hL hU hTC hTP hTO hCC d (v_torusCase hd) (ι y) hyF (by
        rw [hyo, hc]; exact (Nat.coprime_primes hu Nat.prime_two).2 (by omega)))
      (by rw [hc]; exact fun h ↦ (Nat.not_even_iff_odd.2 hM) (even_iff_two_dvd.2 h))
      fun T hT1 hT2 ↦ hT T hT1 (by
        have h7 : ι y ∈ ambientFixed d T := ⟨hT2, hyF⟩
        rw [← hyo, ← Subgroup.orderOf_mk _ h7]
        exact _root_.orderOf_dvd_natCard _)
    exact ⟨by rw [← hcz, ← h5, ← h3]; exact h1, h2 (h4 h6)⟩
  have tor := v_torus_order hO hQ hL hU hTC hTP hTO hCC d
  have m1 := fun h : IsV1 d.val u ↦ main _ o1 h.1 (v_dvd hd (.inl h)).1 fun T hT hud ↦ (tor T hT u hud).1 h
  have m2 := fun h : IsV2 d.val u ↦ main _ o2 h.1 (v_dvd hd (.inr h)).1 fun T hT hud ↦ (tor T hT u hud).2 h
  exact ⟨fun h ↦ (m1 h).1, fun h ↦ (m2 h).1, fun h ↦ h.elim (fun h ↦ (m1 h).2) fun h ↦ (m2 h).2⟩

theorem v_adjacency : V_adjacency := by
  intro hO hS hQ hL hU hTC hTP hTO hCC d hd
  haveI := finite_lie hO d
  have hA := v_LemmaA' hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨o1, o2, d1, d2, hcop⟩ := v_cor_num d.val hd
  have hd0 : 0 < diagNumber d.val := Nat.pos_of_dvd_of_pos (v_diag hd) (by norm_num)
  refine ⟨fun u hu ↦ ?_, fun u₁ u₂ h1 h2 ↦ ?_⟩
  · have hup : u.Prime := hu.elim (·.1) (·.1)
    refine nonadj_of_cent Nat.prime_two hup fun x hx h ↦ ?_
    obtain ⟨a1, a2, -⟩ := hA u x hx
    rcases hu with hu | hu
    · have := a1 hu
      exact (Nat.not_even_iff_odd.2 o1) (even_iff_two_dvd.2 (this ▸ h.mul_right _))
    · have := a2 hu
      exact (Nat.not_even_iff_odd.2 o2) (even_iff_two_dvd.2 (this ▸ h.mul_right _))
  · obtain ⟨b1, b2⟩ := no_common h1.1 h2.1 (S := d.Group) fun x y hx hy r hr hrx hry ↦ by
      have e1 := (hA u₁ x hx).1 h1
      have e2 := (hA u₂ y hy).2.1 h2
      have e1' : (vTorus d.val).1 / diagNumber d.val = Nat.card (centralizer {x}) := by
        rw [← e1, Nat.mul_div_cancel _ hd0]
      have e2' : (vTorus d.val).2 / diagNumber d.val = Nat.card (centralizer {y}) := by
        rw [← e2, Nat.mul_div_cancel _ hd0]
      rw [e1', e2'] at hcop
      exact hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hcop ▸ Nat.dvd_gcd hrx hry))
    refine ⟨?_, b1, b2⟩
    rintro rfl
    have h3 := h1.2.2.symm.trans h2.2.2
    rcases v_index hd with h | h | h | h | h <;> rw [h] at h3 <;> simp at h3

end Kourovka.Blueprint.TB5
