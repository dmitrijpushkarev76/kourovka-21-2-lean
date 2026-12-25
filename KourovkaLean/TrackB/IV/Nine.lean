import KourovkaLean.TrackB.IV.Reduction

/-!
# Part IV, section 9, `q = 2`: `|N| ≠ 27` (`IV_9_two`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup

/-- A 7-element centralizes a normal subgroup of order 27. -/
theorem seven_centralizes {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 27) {y : G} (hy : orderOf y = 7) : ∀ v ∈ N, y * v = v * y := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let a : zpowers y →* MulAut N := (MulAut.conjNormal (H := N)).comp (zpowers y).subtype
  letI : MulAction (zpowers y) N := MulAction.compHom N a
  have hs : ∀ (u : zpowers y) (r : N), ((u • r : N) : G) = u * r * (u : G)⁻¹ := fun u r ↦
    MulAut.conjNormal_apply (u : G) r
  have hp : IsPGroup 7 (zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have h1 := hp.card_modEq_card_fixedPoints N
  -- the fixed points are a subgroup
  let F : Subgroup N := {
    carrier := MulAction.fixedPoints (zpowers y) N
    one_mem' := fun u ↦ Subtype.ext (by rw [hs]; simp)
    mul_mem' := fun {v w} hv hw u ↦ Subtype.ext (by
      have h2 := (hs u v).symm.trans (congrArg Subtype.val (hv u))
      have h3 := (hs u w).symm.trans (congrArg Subtype.val (hw u))
      rw [hs, coe_mul]
      calc (u : G) * (v * w) * (u : G)⁻¹ = (u * v * (u : G)⁻¹) * (u * w * (u : G)⁻¹) := by group
        _ = _ := by rw [h2, h3])
    inv_mem' := fun {v} hv u ↦ Subtype.ext (by
      have h2 := (hs u v).symm.trans (congrArg Subtype.val (hv u))
      rw [hs, coe_inv]
      calc (u : G) * (v : G)⁻¹ * (u : G)⁻¹ = ((u : G) * (v : G) * (u : G)⁻¹)⁻¹ := by group
        _ = _ := by rw [h2]) }
  have hF : Nat.card F ∣ 27 := hN ▸ card_subgroup_dvd_card F
  have h2 : 27 % 7 = Nat.card F % 7 := by rw [← hN]; exact h1
  have h3 : Nat.card F = 27 := by
    have : Nat.card F ≤ 27 := Nat.le_of_dvd (by norm_num) hF
    interval_cases Nat.card F <;> omega
  have h4 : F = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h3, hN])
  intro v hv
  have h5 : (⟨v, hv⟩ : N) ∈ F := h4 ▸ mem_top _
  have h6 := h5 ⟨y, mem_zpowers y⟩
  exact mul_inv_eq_iff_eq_mul.1 ((hs ⟨y, mem_zpowers y⟩ ⟨v, hv⟩).symm.trans (congrArg Subtype.val h6))

theorem iv_9_two : IV_9_two := by
  intro G _ _ N M h7 hiso hK hN
  obtain ⟨hNn, hM, hNM, -, -, hT, h13, -, hcen, -⟩ := hK
  haveI := hM
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set C := centralizer (N : Set G) with hC
  haveI : C.Normal := inferInstance
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 7 ((dvd_pow_self 7 two_ne_zero).trans h7)
  have hyC : y ∈ C := mem_centralizer_iff.2 fun v hv ↦ (seven_centralizes N hN hy v hv).symm
  have hyN : y ∉ N := fun h ↦ by
    have h1 : orderOf y ∣ Nat.card N := Subgroup.orderOf_mk y h ▸ orderOf_dvd_natCard _
    rw [hy, hN] at h1; revert h1; decide
  -- `C ∩ M` is not contained in `N`
  have h1 : ¬ C ⊓ M ≤ N := by
    intro h
    refine hyN (hcen y fun a ha ↦ h ⟨?_, ?_⟩)
    · have : y * a * y⁻¹ * a⁻¹ = y * (a * y⁻¹ * a⁻¹) := by group
      rw [this]
      exact C.mul_mem hyC (‹C.Normal›.conj_mem _ (C.inv_mem hyC) a)
    · exact M.mul_mem (hM.conj_mem _ ha y) (M.inv_mem ha)
  let M' := M.map (QuotientGroup.mk' N)
  have hT' : NonabSimple M' := NonabSimple.congr (secEquiv N M) hT
  haveI := hT'.2.1
  let φ : ↥(C ⊓ M) →* M' :=
    ((QuotientGroup.mk' N).comp (C ⊓ M).subtype).codRestrict M' fun x ↦ ⟨x, x.2.2, rfl⟩
  have hφ : ∀ x, ((φ x : M') : G ⧸ N) = QuotientGroup.mk' N x := fun _ ↦ rfl
  have hrn : φ.range.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨x, rfl⟩ ⟨_, u, hu, rfl⟩
    refine ⟨⟨u * x * u⁻¹, (inferInstance : (C ⊓ M).Normal).conj_mem _ x.2 u⟩, Subtype.ext ?_⟩
    rw [hφ]; simp [hφ]
  have hr : φ.range = ⊤ := by
    refine (hrn.eq_bot_or_eq_top).resolve_left fun h ↦ h1 fun x hx ↦ ?_
    have h2 : φ ⟨x, hx⟩ = 1 := (mem_bot (x := φ ⟨x, hx⟩)).1 (h ▸ ⟨⟨x, hx⟩, rfl⟩)
    exact (QuotientGroup.eq_one_iff x).1 (congrArg Subtype.val h2)
  have h2 : 13 ∣ Nat.card ↥(C ⊓ M) := by
    rw [Nat.card_congr (secEquiv N M).toEquiv] at h13
    refine h13.trans ?_
    have := Subgroup.card_range_dvd φ
    rwa [hr, Subgroup.card_top] at this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 13 h2
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card N by rw [hN]; norm_num)
  have hz' : orderOf (z : G) = 13 := by rw [Subgroup.orderOf_coe, hz]
  have hv' : orderOf (v : G) = 3 := by rw [Subgroup.orderOf_coe, hv]
  have h3 : Commute (z : G) v := (mem_centralizer_iff.1 z.2.1 v v.2).symm
  have h4 := TD.piIsolated_commute hiso (y := (z : G)) (z := (v : G))
    (fun h ↦ by rw [h, orderOf_one] at hz'; omega)
    (hiso _ ⟨13, dvd_rfl, by norm_num, hz'.symm.dvd⟩) h3 3 (by norm_num) hv'.symm.dvd
  have h5 : 3 ∣ 13 := h4
  omega

end Kourovka.Blueprint.TB4
