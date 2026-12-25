import KourovkaLean.TrackC.TwistedDatum
import KourovkaLean.TrackC.Exceptional
import KourovkaLean.TrackC.ClassicalRoots
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Weyl
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism

/-!
# Vol. II, Part VII, VII.3: graph-field endomorphisms on all root subgroups
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

section

variable {t : DynkinType} {ht : t.Valid}

/-- A homomorphism that permutes the simple root subgroups by a diagram symmetry permutes all root
subgroups, up to signs. -/
theorem graph_root (D : t.ChevalleyDatum ht) {K : Type} [Field K] (φ : K →+* K)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (Ψ : D.points K →* D.points K)
    (hpos : ∀ i u, Ψ (D.rootSubgroupPoints (t.simpleIndex ht i) K (.ofAdd u)) =
      D.rootSubgroupPoints (t.simpleIndex ht (σ i)) K (.ofAdd (φ u)))
    (hneg : ∀ i u, Ψ (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) K (.ofAdd u)) =
      D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht (σ i)) (t.simpleIndex ht (σ i))) K (.ofAdd (φ u)))
    (γ : Fin t.numRoots) : ∃ ε : ℤˣ, ∀ u, Ψ (D.rootSubgroupPoints γ K (.ofAdd u)) =
      D.rootSubgroupPoints (diagramRootPerm ht hσ γ) K (.ofAdd (((ε : ℤ) : K) * φ u)) := by
  have hw : ∀ i, Ψ (D.weylElement (t.simpleIndex ht i) K 1) =
      D.weylElement (t.simpleIndex ht (σ i)) K 1 := by
    intro i
    simp only [ChevalleyDatum.weylElement_def, map_mul, hpos, hneg, inv_one, Units.val_one,
      map_one, map_neg]
  have step : ∀ (i : Fin t.rank) (k : Fin t.numRoots),
      (∃ ε : ℤˣ, ∀ u, Ψ (D.rootSubgroupPoints k K (.ofAdd u)) =
        D.rootSubgroupPoints (diagramRootPerm ht hσ k) K (.ofAdd (((ε : ℤ) : K) * φ u))) →
      ∃ ε : ℤˣ, ∀ u, Ψ (D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) k) K (.ofAdd u)) =
        D.rootSubgroupPoints (diagramRootPerm ht hσ
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) k)) K
          (.ofAdd (((ε : ℤ) : K) * φ u)) := by
    rintro i k ⟨ε, hε⟩
    have hp := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm (t.simpleIndex ht i) k
    simp only [diagramAut_indexEquiv, diagramRootPerm_simpleIndex] at hp
    set ε₀ : ℤˣ := t.chevalleyWeylSign ht (t.simpleIndex ht i) k with hs
    refine ⟨t.chevalleyWeylSign ht (t.simpleIndex ht (σ i)) (diagramRootPerm ht hσ k) * ε * ε₀,
      fun u ↦ ?_⟩
    have h0 : ((ε₀ : ℤ) : K) * ((ε₀ : ℤ) : K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have h1 := congrArg Ψ (D.weylElement_conj_rootSubgroupPoints i k K (((ε₀ : ℤ) : K) * u))
    rw [map_mul, map_mul, map_inv, hw, hε, D.weylElement_conj_rootSubgroupPoints, ← hs,
      show ((ε₀ : ℤ) : K) * (((ε₀ : ℤ) : K) * u) = u by rw [← mul_assoc, h0, one_mul]] at h1
    rw [← h1, hp]
    congr 2
    simp only [map_mul, map_intCast, Units.val_mul, Int.cast_mul]
    ring
  refine (t.rationalBase ht).induction_simple_reflect γ
    (p := fun k ↦ ∃ ε : ℤˣ, ∀ u, Ψ (D.rootSubgroupPoints k K (.ofAdd u)) =
      D.rootSubgroupPoints (diagramRootPerm ht hσ k) K (.ofAdd (((ε : ℤ) : K) * φ u)))
    (fun k hk ↦ ?_) (fun k j hk hj ↦ ?_)
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hk
    refine ⟨1, fun u ↦ ?_⟩
    rw [hpos, diagramRootPerm_simpleIndex, Units.val_one, Int.cast_one, one_mul]
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hj
    simpa only [reflectionPerm_rationalRootSystem] using step i k hk

theorem HighRoot.comp {S S' : Type} {θ : Fin t.numRoots} {α β : S → Fin t.numRoots}
    {f : (Fin t.rank → ℤ) →+ ℤ} (h : HighRoot t ht S θ α β f) (g : S' → S)
    (hg : Function.Injective g) : HighRoot t ht S' θ (α ∘ g) (β ∘ g) f where
  top := h.top
  hα s := h.hα _
  hβ s := h.hβ _
  add s := h.add _
  inj := by
    have : Sum.elim (α ∘ g) (β ∘ g) = Sum.elim α β ∘ Sum.map g g := by
      funext s; rcases s <;> rfl
    rw [this]
    exact h.inj.comp (hg.sumMap hg)

/-- From the points of a Chevalley datum to the twisted group of the list. -/
theorem degreeInput_of_twisted {S₁ S₂ : Type} {θ : Fin t.numRoots}
    {α₁ β₁ : S₁ → Fin t.numRoots} {α₂ α₂' β₂ β₂' : S₂ → Fin t.numRoots}
    {f : (Fin t.rank → ℤ) →+ ℤ} [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    [(t.rationalRootSystem ht).IsNotG2]
    (h : HighRoot t ht (S₁ ⊕ (S₂ ⊕ S₂)) θ (Sum.elim α₁ (Sum.elim α₂ α₂'))
      (Sum.elim β₁ (Sum.elim β₂ β₂')) f)
    (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (hd : d.val ≠ .tits)
    (hc : d.val.characteristic ≠ 2) (D : t.ChevalleyDatum ht)
    (e : D.points d.Closure ≃* d.AmbientGroup)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
    (hpos : ∀ i (u : d.Closure), d.steinberg (e (D.rootSubgroupPoints (t.simpleIndex ht i) _
      (.ofAdd u))) = e (D.rootSubgroupPoints (t.simpleIndex ht (σ i)) _
        (.ofAdd (u ^ d.characteristic ^ d.fieldExponent))))
    (hneg : ∀ i (u : d.Closure), d.steinberg (e (D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) _
        (.ofAdd u))) = e (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht (σ i)) (t.simpleIndex ht (σ i))) _
        (.ofAdd (u ^ d.characteristic ^ d.fieldExponent))))
    (h2 : ∀ g, d.steinberg (d.steinberg (e g)) =
      e (D.frobenius d.characteristic (d.fieldExponent * 2) d.Closure g))
    (hθ : diagramRootPerm ht hσ θ = θ)
    (hα₁ : ∀ s, diagramRootPerm ht hσ (α₁ s) = α₁ s)
    (hβ₁ : ∀ s, diagramRootPerm ht hσ (β₁ s) = β₁ s)
    (hα₂ : ∀ s, diagramRootPerm ht hσ (α₂ s) = α₂' s)
    (hα₂' : ∀ s, diagramRootPerm ht hσ (α₂' s) = α₂ s)
    (hβ₂ : ∀ s, diagramRootPerm ht hσ (β₂ s) = β₂' s)
    (hβ₂' : ∀ s, diagramRootPerm ht hσ (β₂' s) = β₂ s)
    (hS : gapH d.val ≤ Fintype.card S₁ + 2 * Fintype.card S₂) : DegreeInput d := by
  haveI : Fact d.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  let Φ : D.points d.Closure →* D.points d.Closure :=
    (e.symm : d.AmbientGroup →* D.points d.Closure).comp
      (d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup))
  have hΦ : ∀ g, e (Φ g) = d.steinberg (e g) := fun g ↦ e.apply_symm_apply _
  have hcomp : (e : D.points d.Closure →* d.AmbientGroup).comp Φ =
      d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup) := MonoidHom.ext hΦ
  let i := fixedSubgroupCongr e hcomp
  haveI : Finite (fixedSubgroup Φ) := Finite.of_equiv d.FixedPoints i.symm.toEquiv
  have hperf : commutator (fixedSubgroup Φ) = ⊤ := by
    have h1 := (hq d hd).1
    have h2 := map_commutator_eq i.symm.toMonoidHom
    rw [h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 i.symm.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  have hroot := graph_root D (iterateFrobenius d.Closure d.characteristic d.fieldExponent) hσ Φ
    (fun j u ↦ e.injective (by rw [hΦ, hpos, iterateFrobenius_def]))
    (fun j u ↦ e.injective (by rw [hΦ, hneg, iterateFrobenius_def]))
  have hθ' : diagramRootPerm ht hσ ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) =
      (t.simplyConnectedRootDatum ht).reflectionPerm θ θ := by
    have h3 := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm θ θ
    simp only [diagramAut_indexEquiv, hθ] at h3
    exact h3
  have h1 := twisted_orbitBound (K := d.Closure) D (p := d.characteristic) hc
    (k := d.fieldExponent) d.fieldExponent_pos.ne' Φ hperf (diagramRootPerm ht hσ)
    (fun γ ↦ by
      obtain ⟨ε, hε⟩ := hroot γ
      refine ⟨((ε : ℤ) : d.Closure), ?_, fun u ↦ ?_⟩
      · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      · rw [hε, iterateFrobenius_def])
    (fun γ u ↦ e.injective (by rw [hΦ, hΦ, h2, D.frobenius_rootSubgroupPoints]))
    h hθ hθ' hα₁ hβ₁ hα₂ hα₂' hβ₂ hβ₂'
  haveI := d.finite
  refine OrbitBound.mono_bound (orbitBound_mono _ _ (FixedPointCandidate.congr e hcomp).toMonoidHom
    _ _ (FixedPointCandidate.congr e hcomp).injective h1) ?_
  rw [pow_mul, ← pow_mul (d.characteristic ^ d.fieldExponent) 2, ← pow_add,
    ← d.fieldOrder_eq_characteristic_pow]
  calc (d.val.fieldOrder ^ gapH d.val - 1) / 2 ≤ d.val.fieldOrder ^ gapH d.val :=
        (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    _ ≤ _ := Nat.pow_le_pow_right d.val.fieldOrder_pos hS

end

end Kourovka.Blueprint
