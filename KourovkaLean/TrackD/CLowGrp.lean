import KourovkaLean.Blueprint.TextC
import KourovkaLean.TrackD.QNum
import KourovkaLean.TrackD.PSLGrp
import KourovkaLean.TrackA.AltFourP
import KourovkaLean.Item3.Main

/-!
# TEXT C, 5.3 (i), (ii): the field part, and the cyclic cases of `C_53_low`

`X` embeds in `Aut T`. With `D ≤ E` of `Ext_Out` the group `(X ∩ E)/(X ∩ D)` is cyclic, so its
`p`-part is the order of a `p`-element of `X`; the index `|X : X ∩ E|` divides the graph number.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- "all `p`-elements have order at most `p^k`" -/
def PBound (X : Type) [Group X] (p k : ℕ) : Prop := ∀ x : X, IsPiElt {p} x → orderOf x ∣ p ^ k

theorem isPiElt_of_pow {X : Type} [Group X] {p j : ℕ} (hp : p.Prime) {x : X} (h : x ^ p ^ j = 1) :
    IsPiElt {p} x := fun _ hr h1 ↦
  (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow (h1.trans (orderOf_dvd_of_pow_eq_one h)))

theorem PBound.of_injective {X Y : Type} [Group X] [Group Y] {p k : ℕ} (h : PBound X p k)
    (f : Y →* X) (hf : Function.Injective f) : PBound Y p k := fun y hy ↦ by
  rw [← orderOf_injective f hf y]
  exact h (f y) (fun r hr h1 ↦ hy r hr (by rwa [orderOf_injective f hf y] at h1))

theorem PBound.rPart_le {X : Type} [Group X] [Finite X] {p k m : ℕ} (h : PBound X p k)
    (hp : p.Prime) {x : X} (hm : m ∣ orderOf x) : rPart p m ≤ p ^ k := by
  have h0 := (orderOf_pos x).ne'
  refine (rPart_mono hp h0 hm).trans ?_
  have h1 : rPart p (orderOf x) ∣ orderOf x := Nat.ordProj_dvd _ _
  obtain ⟨c, hc⟩ := h1
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hc, mul_zero])
  have h2 : orderOf (x ^ c) = rPart p (orderOf x) := by
    rw [orderOf_pow_of_dvd hc0 ⟨_, by rw [hc]; ring⟩]
    conv_lhs => rw [hc]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)
  have h3 : (x ^ c) ^ p ^ (orderOf x).factorization p = 1 := by
    have : (x ^ c) ^ orderOf (x ^ c) = 1 := pow_orderOf_eq_one _
    rwa [h2] at this
  exact Nat.le_of_dvd (pow_pos hp.pos _) (h2 ▸ h (x ^ c) (isPiElt_of_pow hp h3))

/-- The image of a `p`-bounded group in a cyclic group. -/
theorem cyc_part {V W : Type} [Group V] [Finite V] [Group W] (ψ : V →* W) (hc : IsCyclic ψ.range)
    {p k : ℕ} (hp : p.Prime) (hV : PBound V p k) : rPart p (Nat.card ψ.range) ≤ p ^ k := by
  haveI : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ψ.range)
  rw [← hg]
  obtain ⟨c, hc'⟩ : rPart p (orderOf g) ∣ orderOf g := Nat.ordProj_dvd _ _
  have h0 := (orderOf_pos g).ne'
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hc', mul_zero])
  have h2 : orderOf (g ^ c) = rPart p (orderOf g) := by
    rw [orderOf_pow_of_dvd hc0 ⟨_, by rw [hc']; ring⟩]
    conv_lhs => rw [hc']
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)
  have h3 : (g ^ c) ^ p ^ (orderOf g).factorization p = 1 := by
    have : (g ^ c) ^ orderOf (g ^ c) = 1 := pow_orderOf_eq_one _
    rwa [h2] at this
  obtain ⟨y, i, hy, hyi⟩ := lift_pow ψ.rangeRestrict hp ψ.rangeRestrict_surjective h3
  refine Nat.le_of_dvd (pow_pos hp.pos _) ?_
  rw [← h2, ← hy]
  exact (orderOf_map_dvd _ y).trans (hV y (isPiElt_of_pow hp hyi))

theorem card_three {U : Type} [Group U] (H D E : Subgroup U) (hDE : D ≤ E) :
    Nat.card H = Nat.card ↥(D ⊓ H) * (D.relIndex (E ⊓ H) * E.relIndex H) := by
  have e1 := (D ⊓ H).relIndex_mul_relIndex (E ⊓ H) H (inf_le_inf_right _ hDE) inf_le_right
  have e2 := (D ⊓ H).relIndex_mul_card H
  have e4 : (D ⊓ H) ⊓ H = D ⊓ H := inf_eq_left.2 inf_le_right
  have e3 : (D ⊓ H).relIndex (E ⊓ H) = D.relIndex (E ⊓ H) := by
    have e5 : (D ⊓ H) ⊓ (E ⊓ H) = D ⊓ (E ⊓ H) := by
      ext x; simp only [mem_inf]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
    rw [← inf_relIndex_right D, ← e5, inf_relIndex_right]
  rw [e3, inf_relIndex_right E] at e1
  rw [e4, ← e1] at e2
  rw [← e2]; ring

/-- The order of a subgroup `H` of `U`, with `D ≤ E` normal in `U` and `E/D` cyclic. -/
theorem low_field {U : Type} [Group U] [Finite U] (H D E : Subgroup U) (hD : D.Normal)
    (hE : E.Normal) (hDE : D ≤ E) {φ : U} (hφ : E = D ⊔ zpowers φ) {p k : ℕ} (hp : p.Prime)
    (hH : PBound H p k) :
    rPart p (Nat.card H) ≤ rPart p (Nat.card D) * p ^ k * rPart p E.index := by
  have n0 : ∀ K L : Subgroup U, K.relIndex L ≠ 0 := fun K L h ↦
    (Nat.card_pos (α := L)).ne' (zero_dvd_iff.1 (h ▸ relIndex_dvd_card K L))
  have c0 : ∀ K : Subgroup U, Nat.card K ≠ 0 := fun K ↦ Nat.card_pos.ne'
  have key : rPart p (D.relIndex (E ⊓ H)) ≤ p ^ k := by
    let ψ : ↥(E ⊓ H) →* U ⧸ D := (QuotientGroup.mk' D).comp (E ⊓ H).subtype
    have hk : ψ.ker = D.subgroupOf (E ⊓ H) := by
      ext x
      rw [mem_subgroupOf, MonoidHom.mem_ker]
      exact QuotientGroup.eq_one_iff _
    have hc : D.relIndex (E ⊓ H) = Nat.card ψ.range := by rw [← index_ker, hk]; rfl
    have hle : ψ.range ≤ zpowers (QuotientGroup.mk' D φ) := by
      rintro _ ⟨x, rfl⟩
      have h2 : (x : U) ∈ D ⊔ zpowers φ := hφ ▸ (x.2.1 : (x : U) ∈ E)
      have h3 := mem_map_of_mem (QuotientGroup.mk' D) h2
      rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk']), bot_sup_eq,
        MonoidHom.map_zpowers] at h3
      exact h3
    rw [hc]
    exact cyc_part ψ (isCyclic_of_injective (inclusion hle) (inclusion_injective hle)) hp
      (hH.of_injective (inclusion inf_le_right) (inclusion_injective _))
  rw [card_three H D E hDE, rPart_mul (c0 _) (Nat.mul_ne_zero (n0 _ _) (n0 _ _)),
    rPart_mul (n0 _ _) (n0 _ _), ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (rPart_mono hp (c0 _) (card_dvd_of_le inf_le_left)) key)
    (rPart_mono hp index_ne_zero_of_finite (relIndex_dvd_index_of_normal _ _))

/-- **The field part** for an almost simple group with socle of Lie type. -/
theorem low_almost (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) {X : Type} [Group X]
    [Finite X] (d : ValidLieTypeIndex) (e : Subgroup.socle X ≃* d.Group) {p k : ℕ} (hp : p.Prime)
    (hX : PBound X p k) :
    rPart p (Nat.card X) ≤ rPart p (inndiagOrder d.val) * p ^ k * rPart p (graphNumber d.val) := by
  have hT := nonabSimple_lie hO hS d
  haveI := hT.1
  haveI := finite_mulAut (U := d.Group)
  have e' : Kourovka.Blueprint.socle X ≃* d.Group := (MulEquiv.subgroupCongr (socle_eq X)).trans e
  obtain ⟨φ, h1, -⟩ := embeds_aut hT e'
  obtain ⟨D, E, hD, hE, hID, hDE, -, hr, ⟨ψ, -, hψ⟩, -, hg⟩ := hOut.1 d
  have h3 : Nat.card φ.range = Nat.card X := (Nat.card_congr (Equiv.ofInjective _ h1)).symm
  have hB : PBound φ.range p k :=
    hX.of_injective (MonoidHom.ofInjective h1).symm.toMonoidHom (MulEquiv.injective _)
  have h4 := low_field φ.range D E hD hE hDE hψ hp hB
  have h5 := (Inn d.Group).relIndex_mul_card D
  rw [inf_eq_left.2 hID, card_Inn hT, hO d, hr, mul_comm, order_mul_diag _ d.2.1] at h5
  rwa [h3, hg, ← h5] at h4

theorem rPart_two_coprime {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ (p ∣ a ∧ p ∣ b)) {k : ℕ} (h1 : rPart p a ≤ p ^ k) (h2 : rPart p b ≤ p ^ k) :
    rPart p (a * b) ≤ p ^ k := by
  rw [rPart_mul ha hb]
  by_cases h : p ∣ a
  · rw [rPart_one_of fun h3 ↦ hab ⟨h, h3⟩, mul_one]; exact h1
  · rw [rPart_one_of h, one_mul]; exact h2

theorem not_both {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) {x y : ℤ} (hx : (a : ℤ) = x)
    (hy : (b : ℤ) = y) (h : Int.gcd x y ≤ 2) : ¬ (p ∣ a ∧ p ∣ b) := by
  rintro ⟨h1, h2⟩
  rw [← hx, ← hy, Int.gcd_natCast_natCast] at h
  have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)) (Nat.dvd_gcd h1 h2)
  have := hp.two_le; omega

end Kourovka.Blueprint.TD
