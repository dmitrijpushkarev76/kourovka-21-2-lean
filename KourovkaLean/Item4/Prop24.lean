import KourovkaLean.Item4.TextL
import KourovkaLean.Item4.TextI

/-!
# TEXT L, Proposition 2.4: from the chief factor to a cover (Lemma 2.3), and the conclusion
-/

universe u

namespace Kourovka.Item4

open Module
open scoped commutatorElement IsMulCommutative

/-- A `p`-chief factor, as a representation of `G` over `F̄_p` of degree `D` whose kernel is
`C_G(V)`. -/
theorem exists_chief_rep {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : IsChiefFactor A B) {D : ℕ} (hD : B.relIndex A = p ^ D) :
    ∃ ρ : G →* Module.End (Fbar p) (Fin D → Fbar p), ∀ g, ρ g = 1 →
      ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := by
  classical
  have := hAB.normal_top
  have := hAB.normal_bot
  let π := QuotientGroup.mk' B
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective B
  let V := A.map π
  have hVn : V.Normal := Subgroup.Normal.map inferInstance _ hπ
  have hVc : Nat.card V = p ^ D := by
    have h1 := card_map_mk hAB.lt.le
    rw [← relIndex_mul_card' hAB.lt.le, hD] at h1
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm
  have hVp : IsPGroup p V := IsPGroup.of_card hVc
  -- `V` is minimal normal
  have hmin : ∀ R : Subgroup (G ⧸ B), R.Normal → R ≤ V → R ≠ ⊥ → R = V := by
    intro R hR hRV hR0
    have h1 : B ≤ R.comap π := by
      intro b hb
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff b).2 hb]
      exact R.one_mem
    have h2 : R.comap π ≤ A := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hRV hx
      have h3 : y⁻¹ * x ∈ B := QuotientGroup.eq.1 hyx
      simpa using A.mul_mem hy (hAB.lt.le h3)
    have h4 := Subgroup.map_comap_eq_self_of_surjective hπ R
    rcases hAB.min _ inferInstance h1 h2 with h3 | h3
    · exact absurd (by rw [← h4, h3, QuotientGroup.map_mk'_self]) hR0
    · rw [← h4, h3]
  have hVnt : Nontrivial V := by
    refine (Subgroup.nontrivial_iff_ne_bot V).2 fun h0 ↦ ?_
    have h1 : A ≤ B := by
      have := (Subgroup.map_eq_bot_iff A).1 h0
      rwa [QuotientGroup.ker_mk'] at this
    exact absurd hAB.lt (not_lt_of_ge h1)
  -- `V` is abelian of exponent `p`
  have hVab : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := by
    have h1 : (Subgroup.center V).map V.subtype = V := by
      refine hmin _ inferInstance (Subgroup.map_subtype_le _) ?_
      rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ V.subtype_injective]
      exact (Subgroup.nontrivial_iff_ne_bot _).1 hVp.center_nontrivial
    intro a ha b hb
    rw [← h1] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hb ⟨a, ha⟩)
  have hVexp : ∀ v ∈ V, v ^ p = 1 := by
    let R : Subgroup (G ⧸ B) :=
      { carrier := {v | v ∈ V ∧ v ^ p = 1}
        one_mem' := ⟨V.one_mem, one_pow p⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨V.mul_mem ha.1 hb.1, by
          rw [(show Commute a b from hVab a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
        inv_mem' := fun {a} ha ↦ ⟨V.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have h1 : R = V := by
      refine hmin R ⟨fun v hv g ↦ ⟨hVn.conj_mem v hv.1 g, by
        rw [conj_pow, hv.2, mul_one, mul_inv_cancel]⟩⟩ (fun v hv ↦ hv.1) fun h0 ↦ ?_
      have h2 : p ∣ Nat.card V := by
        have h3 : 1 < Nat.card V := Finite.one_lt_card
        rw [hVc] at h3 ⊢
        refine dvd_pow_self p ?_
        rintro rfl
        simp at h3
      obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' p h2
      have h3 : (v : G ⧸ B) ∈ R := ⟨v.property, by
        rw [← hv, ← Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]⟩
      rw [h0, Subgroup.mem_bot] at h3
      rw [show v = 1 from Subtype.ext h3, orderOf_one] at hv
      exact hp.out.one_lt.ne hv
    intro v hv
    rw [← h1] at hv
    exact hv.2
  have hVcomm : IsMulCommutative V := IsMulCommutative.of_setLike_mul_comm hVab
  obtain ⟨M, _, _, _, ρ, e, -, he⟩ := exists_zmod_rep (V := V)
    (fun v ↦ Subtype.ext (hVexp v v.property))
    ((MulAut.conjNormal : G ⧸ B →* MulAut V).comp π)
  have hM : finrank (ZMod p) M = D := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := M)
    rw [Nat.card_zmod, ← Nat.card_congr e, hVc] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  -- extension of scalars, through matrices
  let b : Basis (Fin D) (ZMod p) M := finBasisOfFinrankEq (ZMod p) M hM
  let f₁ : Module.End (ZMod p) M →* Matrix (Fin D) (Fin D) (ZMod p) :=
    (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom
  let f₂ : Matrix (Fin D) (Fin D) (ZMod p) →* Matrix (Fin D) (Fin D) (Fbar p) :=
    (algebraMap (ZMod p) (Fbar p)).mapMatrix.toMonoidHom
  let f₃ : Matrix (Fin D) (Fin D) (Fbar p) →* Module.End (Fbar p) (Fin D → Fbar p) :=
    (Matrix.toLinAlgEquiv' (R := Fbar p) (n := Fin D)).toMulEquiv.toMonoidHom
  have hf₁ : Function.Injective f₁ := (LinearMap.toMatrixAlgEquiv b).injective
  have hf₂ : Function.Injective f₂ := fun P Q hPQ ↦ by
    ext i j
    exact (algebraMap (ZMod p) (Fbar p)).injective (congrFun (congrFun hPQ i) j)
  have hf₃ : Function.Injective f₃ := (Matrix.toLinAlgEquiv' (R := Fbar p) (n := Fin D)).injective
  refine ⟨((f₃.comp f₂).comp f₁).comp ρ, fun g hg a ha ↦ ?_⟩
  have h1 : ρ g = 1 := hf₁ (hf₂ (hf₃ (hg.trans (by simp only [map_one]))))
  let v : V := ⟨π a, a, ha, rfl⟩
  have h2 := he g v
  rw [h1, one_apply_eq_self] at h2
  have h3 : π g * π a * (π g)⁻¹ = π a :=
    (congrArg (fun v : V ↦ (v : G ⧸ B)) (e.injective h2)).symm
  rw [← QuotientGroup.eq_one_iff]
  change π (g * a * g⁻¹ * a⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h3, mul_inv_cancel]

/-- Lemma 2.3: a cover of `T` with a faithful irreducible representation of degree `≤ D`. -/
theorem exists_cover {p : ℕ} [Fact p.Prime] {T : Type u} [Group T] [IsSimpleGroup T]
    (hT : ∃ x y : T, x * y ≠ y * x) {Y : Type u} [Group Y] [Finite Y] (ψ : Y →* T)
    (hψ : Function.Surjective ψ) {D : ℕ} (ρ : Y →* Module.End (Fbar p) (Fin D → Fbar p))
    (hρ : ∀ y, ρ y = 1 → ψ y = 1) :
    ∃ (d : ℕ) (X : Subgroup (Module.End (Fbar p) (Fin d → Fbar p))ˣ) (φ : X →* T), d ≤ D ∧
      Finite X ∧ Cover φ ((Units.coeHom _).comp X.subtype) := by
  classical
  -- "choose X <= Y minimal"
  have hex : ∃ n, ∃ X : Subgroup Y, Nat.card X = n ∧ X.map ψ = ⊤ :=
    ⟨_, ⊤, rfl, Subgroup.map_top_of_surjective ψ hψ⟩
  obtain ⟨X, hXn, hX⟩ := Nat.find_spec hex
  let φ : X →* T := ψ.comp X.subtype
  have hφ : Function.Surjective φ := by
    intro t
    obtain ⟨x, hx, rfl⟩ : t ∈ X.map ψ := hX ▸ Subgroup.mem_top t
    exact ⟨⟨x, hx⟩, rfl⟩
  have hmin : ∀ Z : Subgroup X, Z.map φ = ⊤ → Z = ⊤ := by
    intro Z hZ
    have h1 := Nat.find_min' hex ⟨Z.map X.subtype, rfl, by rw [Subgroup.map_map]; exact hZ⟩
    rw [Subgroup.card_map_of_injective X.subtype_injective] at h1
    exact Subgroup.eq_top_of_le_card Z (hXn ▸ h1)
  have hperf : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
    refine hmin _ ?_
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective φ hφ,
      commutator_eq_top_of_simple hT]
  have hne : ∃ x, (ρ.comp X.subtype) x ≠ 1 := by
    by_contra h1
    push Not at h1
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨x, rfl⟩ := hφ t
    exact ht (hρ x (h1 x))
  obtain ⟨d, σ, hd, hirr, hσ⟩ := exists_irred hperf D _ (ρ.comp X.subtype) (by simp) hne
  let g : X →* (Module.End (Fbar p) (Fin d → Fbar p))ˣ := σ.toHomUnits
  have hg : ∀ x, ((g x : (Module.End (Fbar p) (Fin d → Fbar p))ˣ) :
      Module.End (Fbar p) (Fin d → Fbar p)) = σ x := fun _ ↦ rfl
  have hker : g.ker ≤ φ.ker := by
    have hn : (g.ker.map φ).Normal := Subgroup.Normal.map inferInstance φ hφ
    rcases hn.eq_bot_or_eq_top with h1 | h1
    · exact (Subgroup.map_eq_bot_iff _).1 h1
    · exfalso
      obtain ⟨x, hx⟩ := hσ
      refine hx ?_
      rw [← hg, MonoidHom.mem_ker.1 (hmin _ h1 ▸ Subgroup.mem_top x : x ∈ g.ker), Units.val_one]
  let e := QuotientGroup.quotientKerEquivRange g
  let φ' : g.range →* T := (QuotientGroup.lift g.ker φ hker).comp e.symm.toMonoidHom
  have hφ' : ∀ x, φ' (g.rangeRestrict x) = φ x := by
    intro x
    have h1 : e.symm (g.rangeRestrict x) = QuotientGroup.mk x := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change QuotientGroup.lift g.ker φ hker (e.symm (g.rangeRestrict x)) = _
    rw [h1]; rfl
  refine ⟨d, g.range, φ', hd, Finite.of_surjective _ g.rangeRestrict_surjective,
    { surj := fun t ↦ ?_, faithful := ?_, irred := ⟨hirr.1, fun U hU ↦ ?_⟩, min := fun Z hZ ↦ ?_ }⟩
  · obtain ⟨x, rfl⟩ := hφ t
    exact ⟨_, hφ' x⟩
  · intro a b hab
    exact Subtype.ext (Units.ext hab)
  · exact hirr.2 U fun x w hw ↦ hU (g.rangeRestrict x) w hw
  · have h1 : Z.comap g.rangeRestrict = ⊤ := by
      refine hmin _ ?_
      rw [eq_top_iff, ← hZ]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective z
      exact ⟨x, hz, (hφ' x).symm⟩
    rw [Subgroup.eq_top_iff']
    intro z
    obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective z
    exact (h1 ▸ Subgroup.mem_top x : x ∈ Z.comap g.rangeRestrict)

/-- **TEXT L, Proposition 2.4.** -/
theorem textL_24 : TextL_24.{u} := by
  intro p _ _ G _ _ T A B D _ hTs hT hAB _ hD hC
  obtain ⟨ρ, hρ⟩ := exists_chief_rep hAB hD
  let π := QuotientGroup.mk' (solvableRadical G)
  let Y := T.comap π
  let ψ : Y →* T := π.subgroupComap T
  have hψ : Function.Surjective ψ := by
    rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ t
    exact ⟨⟨g, ht⟩, rfl⟩
  obtain ⟨d, X, φ, hd, hX, hcov⟩ := exists_cover hT ψ hψ (ρ.comp Y.subtype) fun y hy ↦
    Subtype.ext ((QuotientGroup.eq_one_iff (y : G)).2 (hC y (hρ y hy)))
  exact hcov.dichotomy hT hd

end Kourovka.Item4
