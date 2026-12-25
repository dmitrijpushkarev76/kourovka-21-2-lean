import KourovkaLean.External.Allowed

/-!
# Counting `F`-stable tori: `∑_T |T^F| = |H^F|`

An abstract group `G` with an endomorphism `F`, a subgroup `T₀` with `F(T₀) = T₀`, the two facts of
`Ext_TorusParametrization` on the conjugates of `T₀`, and Lang's theorem for `G`.
-/

namespace Kourovka.Blueprint

open Subgroup

/-- A type synonym, so that the twisted action does not clash with multiplication. -/
def Tw (W : Type*) := W

/-- Orbits and stabilizers for the action `x • w = x w φ(x)⁻¹`. -/
theorem twisted_card {W : Type*} [Group W] [Finite W] (φ : W →* W) (w : W) :
    Set.ncard {y : W | ∃ x, y = x * w * (φ x)⁻¹} * Nat.card {x : W // x * w * (φ x)⁻¹ = w} =
      Nat.card W := by
  let f : W → W → W := fun x w ↦ x * w * (φ x)⁻¹
  letI : MulAction W (Tw W) :=
    { smul := fun x w ↦ f x w
      one_smul := fun (w : W) ↦ show 1 * w * (φ 1)⁻¹ = w by simp
      mul_smul := fun x y (w : W) ↦
        show x * y * w * (φ (x * y))⁻¹ = x * (y * w * (φ y)⁻¹) * (φ x)⁻¹ by rw [map_mul]; group }
  let v : Tw W := w
  have h1 := MulAction.index_stabilizer W v
  have h2 := (MulAction.stabilizer W v).card_mul_index
  rw [h1, mul_comm] at h2
  have h3 : {y : W | ∃ x, y = x * w * (φ x)⁻¹} = MulAction.orbit W v := by
    ext y
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, hx.symm⟩
    · rintro ⟨x, hx⟩; exact ⟨x, hx.symm⟩
  rw [h3]
  exact h2

section

variable {G : Type*} [Group G]

/-- The conjugate `g S g⁻¹`. -/
def cj (g : G) (S : Subgroup G) : Subgroup G := S.map (MulAut.conj g).toMonoidHom

theorem mem_cj {g x : G} {S : Subgroup G} : x ∈ cj g S ↔ g⁻¹ * x * g ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    simpa [this] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem cj_cj (a b : G) (S : Subgroup G) : cj a (cj b S) = cj (a * b) S := by
  ext x; simp only [mem_cj, mul_inv_rev]
  rw [show b⁻¹ * (a⁻¹ * x * a) * b = b⁻¹ * a⁻¹ * x * (a * b) by group]

theorem cj_one (S : Subgroup G) : cj 1 S = S := by ext x; simp [mem_cj]

theorem cj_eq_iff {g : G} {S : Subgroup G} : cj g S = S ↔ g ∈ normalizer (S : Set G) := by
  rw [mem_normalizer_iff'']
  constructor
  · intro h x
    conv_lhs => rw [← h]
    exact mem_cj
  · intro h
    ext x
    rw [mem_cj]; exact (h x).symm

/-- The orbit of `S` under conjugation by a finite subgroup `Γ`. -/
theorem orbit_card (Γ : Subgroup G) [Finite Γ] (S : Subgroup G) :
    Set.ncard {S' | ∃ h ∈ Γ, S' = cj h S} * Nat.card ↥(Γ ⊓ normalizer (S : Set G)) =
      Nat.card Γ := by
  letI : MulAction Γ (Tw (Subgroup G)) :=
    { smul := fun h S ↦ cj (h : G) (S : Subgroup G)
      one_smul := fun S ↦ cj_one _
      mul_smul := fun a b S ↦ (cj_cj _ _ _).symm }
  have h1 := MulAction.index_stabilizer Γ (show Tw (Subgroup G) from S)
  have h2 := (MulAction.stabilizer Γ (show Tw (Subgroup G) from S)).card_mul_index
  have h3 : Nat.card (MulAction.stabilizer Γ (show Tw (Subgroup G) from S)) =
      Nat.card ↥(Γ ⊓ normalizer (S : Set G)) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, cj_eq_iff.1 x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, cj_eq_iff.2 x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, h3, mul_comm] at h2
  rw [← h2]
  congr 2
  ext y
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩

/-- `∑_T |T^F| = |G^F|`, the sum over the `F`-stable conjugates `T` of `T₀`. -/
theorem sum_card_fixed (F : G →* G) (T₀ : Subgroup G) (hF : T₀.map F = T₀)
    (Γ : Subgroup G) (hΓ : ∀ x, x ∈ Γ ↔ F x = x) [Finite Γ]
    [hW : Finite (↥(normalizer (T₀ : Set G)) ⧸ T₀.subgroupOf (normalizer (T₀ : Set G)))]
    (hL : ∀ y : G, ∃ x : G, x⁻¹ * F x = y)
    (h2 : ∀ g₁ g₂ : G, g₁⁻¹ * F g₁ ∈ normalizer (T₀ : Set G) → g₂⁻¹ * F g₂ ∈ normalizer (T₀ : Set G) →
      ((∃ h ∈ Γ, cj g₂ T₀ = cj h (cj g₁ T₀)) ↔ ∃ x ∈ normalizer (T₀ : Set G),
        x⁻¹ * (g₁⁻¹ * F g₁) * F x * (g₂⁻¹ * F g₂)⁻¹ ∈ T₀))
    (h3 : ∀ g : G, g⁻¹ * F g ∈ normalizer (T₀ : Set G) →
      Nat.card ↥(Γ ⊓ normalizer (cj g T₀ : Set G)) = Nat.card ↥(Γ ⊓ cj g T₀) *
        Set.ncard {v : G ⧸ T₀ | ∃ x ∈ normalizer (T₀ : Set G),
          v = QuotientGroup.mk x ∧ x⁻¹ * (g⁻¹ * F g) * F x * (g⁻¹ * F g)⁻¹ ∈ T₀}) :
    ∃ hfin : {S : Subgroup G | (∃ g, S = cj g T₀) ∧ S.map F = S}.Finite,
      ∑ S ∈ hfin.toFinset, Nat.card ↥(Γ ⊓ S) = Nat.card Γ := by
  classical
  set N := normalizer (T₀ : Set G) with hN
  have hFt : ∀ t ∈ T₀, F t ∈ T₀ := fun t ht ↦ hF ▸ mem_map_of_mem F ht
  have hFs : ∀ t ∈ T₀, ∃ s ∈ T₀, F s = t := fun t ht ↦ by
    rw [← hF] at ht; exact ht
  have hFN : ∀ n ∈ N, F n ∈ N := by
    intro n hn
    rw [hN, mem_normalizer_iff] at hn ⊢
    intro h
    constructor
    · intro hh
      obtain ⟨t, ht, rfl⟩ := hFs h hh
      rw [← map_mul, ← map_inv, ← map_mul]
      exact hFt _ ((hn t).1 ht)
    · intro hh
      obtain ⟨t, ht, h1⟩ := hFs _ hh
      have h2 : h = F (n⁻¹ * t * n) := by
        rw [map_mul, map_mul, h1, map_inv]; group
      rw [h2]
      refine hFt _ ((hn _).2 ?_)
      rwa [show n * (n⁻¹ * t * n) * n⁻¹ = t by group]
  let T' := T₀.subgroupOf N
  let W := ↥N ⧸ T'
  let FN : N →* N := (F.comp N.subtype).codRestrict N fun n ↦ hFN n n.2
  let φ : W →* W := QuotientGroup.map T' T' FN fun t ht ↦ hFt _ ht
  have hmk : ∀ a b : N, ((a : W) = b) ↔ (a : G)⁻¹ * b ∈ T₀ := fun a b ↦ by
    rw [QuotientGroup.eq]; exact Iff.rfl
  -- `F`-stability of a conjugate
  have stab : ∀ g : G, (cj g T₀).map F = cj g T₀ ↔ g⁻¹ * F g ∈ N := by
    intro g
    have h1 : (cj g T₀).map F = cj (F g) T₀ := by
      conv_rhs => rw [← hF]
      ext x
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨F t, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨g * t * g⁻¹, ⟨t, ht, by simp⟩, by simp⟩
    rw [h1, hN, ← cj_eq_iff, ← cj_cj]
    constructor
    · intro h; rw [h, cj_cj, inv_mul_cancel, cj_one]
    · intro h
      have := congrArg (cj g) h
      rwa [cj_cj, mul_inv_cancel, cj_one] at this
  -- the twisted relation in `W`
  have rel : ∀ (n₁ n₂ x : N), (x : G)⁻¹ * n₁ * F x * (n₂ : G)⁻¹ ∈ T₀ ↔
      (n₁ : W) = (x : W) * n₂ * (φ x)⁻¹ := by
    intro n₁ n₂ x
    have e1 : (x : W) * n₂ * (φ x)⁻¹ = ((x * n₂ * (FN x)⁻¹ : N) : W) := rfl
    have e2 : ((x⁻¹ * n₁ * FN x * n₂⁻¹ : N) : W) = (x : W)⁻¹ * n₁ * φ x * (n₂ : W)⁻¹ := rfl
    have e3 : (x : G)⁻¹ * n₁ * F x * (n₂ : G)⁻¹ ∈ T₀ ↔
        ((x⁻¹ * n₁ * FN x * n₂⁻¹ : N) : W) = 1 := by
      rw [QuotientGroup.eq_one_iff]; exact Iff.rfl
    rw [e3, e2]
    constructor
    · intro h
      have h4 := mul_inv_eq_one.1 h
      rw [← h4]; group
    · intro h
      rw [h]; group
  -- representatives for `w ∈ W`
  have hrep : ∀ w : W, ∃ (n : N) (g : G), (n : W) = w ∧ g⁻¹ * F g = n := by
    intro w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨g, hg⟩ := hL n
    exact ⟨n, g, rfl, hg⟩
  choose nw gw hnw hgw using hrep
  let R : W → Subgroup G → Prop := fun w S ↦ ∃ h ∈ Γ, S = cj h (cj (gw w) T₀)
  -- `Φ(w) = [S]` is a twisted class
  have cls : ∀ (g : G) (n : N), g⁻¹ * F g = n → ∀ w, R w (cj g T₀) ↔
      ∃ x : W, w = x * (n : W) * (φ x)⁻¹ := by
    intro g n hg w
    have h4 := h2 (gw w) g (by rw [hgw]; exact (nw w).2) (by rw [hg]; exact n.2)
    rw [hgw, hg] at h4
    refine h4.trans ?_
    constructor
    · rintro ⟨x, hx, h5⟩
      refine ⟨((⟨x, hx⟩ : N) : W), ?_⟩
      rw [← (rel (nw w) n ⟨x, hx⟩).1 h5, hnw]
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨x, x.2, (rel (nw w) n x).2 (by rw [hnw]; exact hx)⟩
  -- the stabilizer count
  have cS : ∀ (g : G) (n : N), g⁻¹ * F g = n →
      Set.ncard {v : G ⧸ T₀ | ∃ x ∈ N, v = QuotientGroup.mk x ∧
        x⁻¹ * (g⁻¹ * F g) * F x * (g⁻¹ * F g)⁻¹ ∈ T₀} =
      Nat.card {x : W // x * (n : W) * (φ x)⁻¹ = n} := by
    intro g n hg
    rw [hg]
    let i : W → G ⧸ T₀ := Quotient.map' (fun a : N ↦ (a : G)) fun a b h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢; exact h
    have hi : Function.Injective i := by
      intro a b hab
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact (hmk a b).2 (QuotientGroup.eq.1 (show ((a : G) : G ⧸ T₀) = (b : G) from hab))
    have himg : {v : G ⧸ T₀ | ∃ x ∈ N, v = QuotientGroup.mk x ∧ x⁻¹ * n * F x * (n : G)⁻¹ ∈ T₀} =
        i '' {x : W | x * (n : W) * (φ x)⁻¹ = n} := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl, h5⟩
        exact ⟨((⟨x, hx⟩ : N) : W), ((rel n n ⟨x, hx⟩).1 h5).symm, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨x, x.2, rfl, (rel n n x).2 (Eq.symm hx)⟩
    rw [himg, Set.ncard_image_of_injective _ hi]
    rfl
  -- each orbit is finite
  have orbfin : ∀ w, {S | R w S}.Finite := by
    intro w
    have : {S | R w S} = Set.range fun h : Γ ↦ cj (h : G) (cj (gw w) T₀) := by
      ext S
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨h, h.2, rfl⟩
    rw [this]; exact Set.finite_range _
  have Rmem : ∀ w S, R w S → (∃ g, S = cj g T₀) ∧ S.map F = S := by
    rintro w _ ⟨h, hh, rfl⟩
    rw [cj_cj]
    refine ⟨⟨_, rfl⟩, (stab _).2 ?_⟩
    have : (h * gw w)⁻¹ * F (h * gw w) = (gw w)⁻¹ * F (gw w) := by
      rw [map_mul, (hΓ h).1 hh]; group
    rw [this, hgw]; exact (nw w).2
  have memR : ∀ S, ((∃ g, S = cj g T₀) ∧ S.map F = S) → ∃ w, R w S := by
    rintro _ ⟨⟨g, rfl⟩, hS⟩
    have hg := (stab g).1 hS
    exact ⟨((⟨_, hg⟩ : N) : W), (cls g ⟨_, hg⟩ rfl _).2 ⟨1, by simp⟩⟩
  have hfin : {S : Subgroup G | (∃ g, S = cj g T₀) ∧ S.map F = S}.Finite := by
    refine (Set.finite_iUnion orbfin).subset fun S hS ↦ ?_
    obtain ⟨w, hw⟩ := memR S hS
    exact Set.mem_iUnion.2 ⟨w, hw⟩
  refine ⟨hfin, ?_⟩
  haveI := Fintype.ofFinite W
  let a : Subgroup G → ℕ := fun S ↦ Nat.card ↥(Γ ⊓ normalizer (S : Set G))
  -- the sum over one orbit
  have byw : ∀ w : W, ∑ S ∈ hfin.toFinset.filter (R w), a S = Nat.card Γ := by
    intro w
    have h4 : ∀ S ∈ hfin.toFinset.filter (R w), Set.ncard {S | R w S} * a S = Nat.card Γ := by
      intro S hS
      obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.1 hS).2
      rw [← orbit_card Γ (cj h (cj (gw w) T₀))]
      congr 2
      ext S'
      constructor
      · rintro ⟨h', hh', rfl⟩
        refine ⟨h' * h⁻¹, Γ.mul_mem hh' (Γ.inv_mem hh), ?_⟩
        rw [cj_cj, cj_cj, cj_cj]; congr 1; group
      · rintro ⟨h', hh', rfl⟩
        exact ⟨h' * h, Γ.mul_mem hh' hh, by rw [cj_cj]⟩
    have h5 : (hfin.toFinset.filter (R w)).card = Set.ncard {S | R w S} := by
      rw [Set.ncard_eq_toFinset_card _ (orbfin w)]
      congr 1
      ext S
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Rmem w S h, h⟩⟩
    have hne : 0 < Set.ncard {S | R w S} := by
      rw [Set.ncard_pos (orbfin w)]
      exact ⟨_, 1, Γ.one_mem, rfl⟩
    refine Nat.eq_of_mul_eq_mul_left hne ?_
    rw [Finset.mul_sum, Finset.sum_congr rfl h4, Finset.sum_const, h5, smul_eq_mul]
  -- the sum over the classes of one torus
  have byS : ∀ S ∈ hfin.toFinset, (Finset.univ.filter fun w ↦ R w S).card * a S =
      Nat.card W * Nat.card ↥(Γ ⊓ S) := by
    intro S hS
    obtain ⟨⟨g, rfl⟩, hSt⟩ := (Set.Finite.mem_toFinset hfin).1 hS
    have hg := (stab g).1 hSt
    have h4 := h3 g hg
    rw [cS g ⟨_, hg⟩ rfl] at h4
    have h5 := twisted_card φ ((⟨_, hg⟩ : N) : W)
    have h6 : (Finset.univ.filter fun w ↦ R w (cj g T₀)).card =
        Set.ncard {y : W | ∃ x, y = x * ((⟨_, hg⟩ : N) : W) * (φ x)⁻¹} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_setOf_eq]
      exact cls g ⟨_, hg⟩ rfl w
    change _ * Nat.card ↥(Γ ⊓ normalizer (cj g T₀ : Set G)) = _
    rw [h6, h4, ← h5]; ring
  have hWpos : 0 < Nat.card W := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_left hWpos ?_
  rw [Finset.mul_sum, ← Finset.sum_congr rfl byS]
  calc ∑ S ∈ hfin.toFinset, (Finset.univ.filter fun w ↦ R w S).card * a S
      = ∑ S ∈ hfin.toFinset, ∑ w : W, if R w S then a S else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = ∑ w : W, ∑ S ∈ hfin.toFinset, if R w S then a S else 0 := Finset.sum_comm
    _ = ∑ w : W, Nat.card Γ := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_filter, byw]
    _ = Nat.card W * Nat.card Γ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card (α := W)]

end

end Kourovka.Blueprint
