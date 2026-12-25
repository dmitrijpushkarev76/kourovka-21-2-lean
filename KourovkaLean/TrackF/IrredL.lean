import KourovkaLean.Blueprint.TextM
import KourovkaLean.TrackC.IrredRep

/-!
# An irreducible projective representation of small degree over `F̄_ℓ`

The proofs are those of `TrackC/IrredRep.lean`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- An irreducible representation in which the kernel of `q` acts by scalars, but not the whole
group. -/
theorem hasIrredProjRep_of_module {T G : Type} [Group T] [Group G] (q : G →* T)
    (hq : Function.Surjective q) {V : Type} [AddCommGroup V] [Module (Fbar ℓ) V]
    [FiniteDimensional (Fbar ℓ) V] [Nontrivial V] (ρ : G →* End (Fbar ℓ) V)
    (hker : ∀ g, q g = 1 → ∃ c : (Fbar ℓ), ρ g = c • 1)
    (hirr : ∀ U : Submodule (Fbar ℓ) V, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤)
    (hne : ∃ g, ∀ c : (Fbar ℓ), ρ g ≠ c • 1) : Item4.HasIrredProjRep ℓ T (finrank (Fbar ℓ) V) := by
  let b := finBasis (Fbar ℓ) V
  let M : G →* Matrix (Fin (finrank (Fbar ℓ) V)) (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ) :=
    (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp ρ
  let g : G →* GL (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ) := M.toHomUnits
  have hg : ∀ x v, (g x : Matrix (Fin (finrank (Fbar ℓ) V)) (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ)).mulVec (b.equivFun v) = b.equivFun (ρ x v) := by
    intro x v
    exact LinearMap.toMatrix_mulVec_repr b b (ρ x) v
  have hsc : ∀ x (c : (Fbar ℓ)), ρ x = c • 1 → g x ∈ center (GL (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ)) := by
    intro x c h
    rw [mem_center_iff]
    intro y
    apply Units.ext
    have h1 : (g x : Matrix (Fin (finrank (Fbar ℓ) V)) (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ)) = c • 1 := by
      change LinearMap.toMatrixAlgEquiv b (ρ x) = _
      rw [h, map_smul, map_one]
    rw [Units.val_mul, Units.val_mul, h1, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  let θ' : G →* Matrix.ProjGenLinGroup (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ) :=
    Matrix.ProjGenLinGroup.mk.comp g
  have hθ' : q.ker ≤ θ'.ker := fun x hx ↦ by
    obtain ⟨c, hc⟩ := hker x hx
    exact Matrix.ProjGenLinGroup.mk_eq_one.2 (hsc x c hc)
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let θ : T →* Matrix.ProjGenLinGroup (Fin (finrank (Fbar ℓ) V)) (Fbar ℓ) :=
    (QuotientGroup.lift q.ker θ' hθ').comp e.symm.toMonoidHom
  have hθ : ∀ x, θ (q x) = Matrix.ProjGenLinGroup.mk (g x) := by
    intro x
    have h1 : e.symm (q x) = QuotientGroup.mk x := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change QuotientGroup.lift q.ker θ' hθ' (e.symm (q x)) = _
    rw [h1]; rfl
  refine ⟨θ, ?_, finrank_pos, fun U hU ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hne
    refine ⟨q x, fun h ↦ ?_⟩
    rw [hθ, Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨c, hc⟩ := h
    refine hx c (LinearMap.ext fun v ↦ b.equivFun.injective ?_)
    rw [← hg, ← hc, LinearMap.smul_apply, Module.End.one_apply, map_smul]
    simp [Matrix.GeneralLinearGroup.scalar]
  · have h1 := hirr (U.comap b.equivFun.toLinearMap) fun x w hw ↦ by
      change b.equivFun (ρ x w) ∈ U
      rw [← hg]
      exact hU (q x) (g x) (hθ x).symm _ hw
    have h2 : U = (U.comap b.equivFun.toLinearMap).map b.equivFun.toLinearMap :=
      (Submodule.map_comap_eq_of_surjective b.equivFun.surjective U).symm
    rcases h1 with h1 | h1
    · left; rw [h2, h1, Submodule.map_bot]
    · right; rw [h2, h1, Submodule.map_top, LinearMap.range_eq_top]; exact b.equivFun.surjective

/-- Induction along a composition series. -/
theorem exists_irred_or_solvable {T : Type} [Group T] (n : ℕ) : ∀ {G : Type} [Group G] (q : G →* T),
    Function.Surjective q → ∀ (V : Type) [AddCommGroup V] [Module (Fbar ℓ) V]
    [FiniteDimensional (Fbar ℓ) V] (ρ : G →* End (Fbar ℓ) V), finrank (Fbar ℓ) V = n →
    (∀ g, q g = 1 → ∃ c : (Fbar ℓ), ρ g = c • 1) →
    (∃ d ≤ n, Item4.HasIrredProjRep ℓ T d) ∨ ∃ m, Subgroup.derivedSeries G m ≤ ρ.ker := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ q hq V _ _ _ ρ hn hker
  rcases subsingleton_or_nontrivial V with hV | hV
  · right
    exact ⟨0, fun g _ ↦ MonoidHom.mem_ker.2 (LinearMap.ext fun v ↦ Subsingleton.elim _ _)⟩
  by_cases hirr : ∀ U : Submodule (Fbar ℓ) V, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤
  · by_cases hsc : ∀ g, ∃ c : (Fbar ℓ), ρ g = c • 1
    · right
      refine ⟨1, ?_⟩
      rw [Subgroup.derivedSeries_one, commutator_def, commutator_le]
      intro x _ y _
      obtain ⟨c, hc⟩ := hsc x
      have h1 : ρ (x * y) = ρ (y * x) := by rw [map_mul, map_mul, hc]; simp
      rw [MonoidHom.mem_ker, commutatorElement_def]
      have h2 : x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ := by group
      rw [h2, map_mul, h1, ← map_mul, mul_inv_cancel, map_one]
    · left
      push Not at hsc
      exact ⟨n, le_rfl, hn ▸ hasIrredProjRep_of_module q hq ρ hker hirr hsc⟩
  · push Not at hirr
    obtain ⟨W, hW, h0, h1⟩ := hirr
    have d1 : finrank (Fbar ℓ) W < n := hn ▸ Submodule.finrank_lt h1
    have d2 : finrank (Fbar ℓ) (V ⧸ W) < n := by
      have h2 := Submodule.finrank_quotient_add_finrank W
      have h3 : 0 < finrank (Fbar ℓ) W := by
        haveI := Submodule.nontrivial_iff_ne_bot.2 h0
        exact finrank_pos
      omega
    rcases ih _ d1 q hq W (subRep ρ W hW) rfl (fun g hg ↦ by
        obtain ⟨c, hc⟩ := hker g hg
        refine ⟨c, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
        change ρ g w = _
        rw [hc]; rfl) with ⟨d, hd, h⟩ | ⟨m₁, hm₁⟩
    · exact .inl ⟨d, by omega, h⟩
    rcases ih _ d2 q hq (V ⧸ W) (quotRep ρ W hW) rfl (fun g hg ↦ by
        obtain ⟨c, hc⟩ := hker g hg
        refine ⟨c, LinearMap.ext fun w ↦ ?_⟩
        obtain ⟨v, rfl⟩ := W.mkQ_surjective w
        change W.mkQ (ρ g v) = _
        rw [hc]; rfl) with ⟨d, hd, h⟩ | ⟨m₂, hm₂⟩
    · exact .inl ⟨d, by omega, h⟩
    right
    refine ⟨max m₁ m₂ + 1, ?_⟩
    rw [Subgroup.derivedSeries_succ, commutator_le]
    intro x hx y hy
    have a1 := Subgroup.derivedSeries_antitone (G := G) (le_max_left m₁ m₂)
    have a2 := Subgroup.derivedSeries_antitone (G := G) (le_max_right m₁ m₂)
    have h2 := commute_of_mem_ker ρ W hW (hm₁ (a1 hx)) (hm₂ (a2 hx)) (hm₁ (a1 hy)) (hm₂ (a2 hy))
    rw [← map_mul, ← map_mul] at h2
    rw [MonoidHom.mem_ker, commutatorElement_def]
    have h3 : x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ := by group
    rw [h3, map_mul, h2, ← map_mul, mul_inv_cancel, map_one]

/-- A group in `PGL_e(F)` with a nontrivial perfect subgroup has an irreducible nontrivial projective
representation of degree at most `e`. -/
theorem exists_irredProjRep {T : Type} [Group T] {e : ℕ} (hT : EmbedsPGLp ℓ T e) (L : Subgroup T)
    (hL : ⁅L, L⁆ = L) (hL1 : L ≠ ⊥) : ∃ d ≤ e, Item4.HasIrredProjRep ℓ T d := by
  obtain ⟨ψ, hψ⟩ := hT
  let G : Subgroup (GL (Fin e) (Fbar ℓ) × T) := MonoidHom.eqLocus
    (Matrix.ProjGenLinGroup.mk.comp (MonoidHom.fst _ _)) (ψ.comp (MonoidHom.snd _ _))
  let q : G →* T := (MonoidHom.snd _ _).comp G.subtype
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (ψ t)
    exact ⟨⟨(g, t), hg⟩, rfl⟩
  let ρ : G →* End (Fbar ℓ) (Fin e → (Fbar ℓ)) :=
    ((Matrix.toLinAlgEquiv' (R := (Fbar ℓ)) (n := Fin e)).toMulEquiv.toMonoidHom.comp
      (Units.coeHom _)).comp ((MonoidHom.fst _ _).comp G.subtype)
  have hG : ∀ g : G, Matrix.ProjGenLinGroup.mk (g : GL (Fin e) (Fbar ℓ) × T).1 = ψ (q g) := fun g ↦ g.2
  rcases exists_irred_or_solvable e q hq (Fin e → (Fbar ℓ)) ρ (by simp) (fun g hg ↦ by
      have h1 := hG g
      rw [hg, map_one, Matrix.ProjGenLinGroup.mk_eq_one,
        Matrix.GeneralLinearGroup.center_eq_range_scalar] at h1
      obtain ⟨c, hc⟩ := h1
      refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
      change ((g : GL (Fin e) (Fbar ℓ) × T).1 : Matrix (Fin e) (Fin e) (Fbar ℓ)).mulVec v = _
      rw [← hc]
      simp [Matrix.GeneralLinearGroup.scalar]) with h | ⟨m, hm⟩
  · exact h
  · exfalso
    apply hL1
    have h1 : ∀ k, L ≤ (Subgroup.derivedSeries G k).map q := by
      intro k
      induction k with
      | zero => rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hq]
                exact le_top
      | succ k ih =>
        rw [Subgroup.derivedSeries_succ, map_commutator, ← hL]
        exact commutator_mono ih ih
    rw [eq_bot_iff]
    intro t ht
    obtain ⟨g, hg, rfl⟩ := h1 m ht
    have h2 : ρ g = 1 := hm hg
    have h3 : (g : GL (Fin e) (Fbar ℓ) × T).1 = 1 :=
      Units.ext (Matrix.toLinAlgEquiv'.injective (h2.trans (map_one _).symm))
    have h4 := hG g
    rw [h3, map_one] at h4
    rw [mem_bot]
    exact hψ (h4.symm.trans (map_one ψ).symm)

end Kourovka.Blueprint.TF
