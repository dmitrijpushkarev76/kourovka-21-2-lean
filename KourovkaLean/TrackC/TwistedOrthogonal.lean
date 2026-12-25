import KourovkaLean.TrackC.TwistedInput
import KourovkaLean.TrackC.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.GraphAutomorphism

/-!
# Vol. II, Part VII, VII.3: `PΩ⁻_{2l}(Q)`, by the highest root
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

theorem root_typeDGraphIndexEquiv (n : ℕ) (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) (j : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).root (typeDGraphIndexEquiv n hn k) j =
      (typeDSimplyConnectedRootDatum n hn).root k ((graphPermD n (by omega)).symm j) := by
  have h2 := RootPairing.Hom.root_weightMap_apply (typeDSimplyConnectedRootDatum n hn)
    (typeDSimplyConnectedRootDatum n hn) k (typeDGraphAut n hn).toHom
  rw [graphPermD_symm, ← weightMap_typeDGraphAut_apply hn
    ((typeDSimplyConnectedRootDatum n hn).root k) j, ← indexEquiv_typeDGraphAut]
  exact congrFun h2.symm j

theorem typeDGraphIndexEquiv_eq (n : ℕ) (hn : 4 ≤ n) (k k' : Fin (2 * n * (n - 1)))
    (h : ∀ j : Fin n, (typeDRootEquiv n hn k').val j =
      if (j : ℕ) = n - 1 then -(typeDRootEquiv n hn k).val j else (typeDRootEquiv n hn k).val j) :
    typeDGraphIndexEquiv n hn k = k' := by
  apply (typeDRootEquiv n hn).injective
  apply Subtype.ext
  funext j
  rw [typeDRootEquiv_typeDGraphIndexEquiv_apply, h j]

/-- The graph symmetry changes the sign of the last coordinate of the roots of type `D`. -/
theorem diagramRootPerm_D (n : ℕ) (hn : 4 ≤ n) (k k' : Fin (D n).numRoots)
    (h : ∀ j : Fin n, (typeDRootEquiv n hn k').val j =
      if (j : ℕ) = n - 1 then -(typeDRootEquiv n hn k).val j else (typeDRootEquiv n hn k).val j) :
    diagramRootPerm (valid_D.mpr hn) (graphPermD_mem_diagramSymmetry hn) k = k' := by
  have hdat : (D n).simplyConnectedRootDatum (valid_D.mpr hn) =
    typeDSimplyConnectedRootDatum n hn := simplyConnectedRootDatum_D n _
  apply ((D n).simplyConnectedRootDatum (valid_D.mpr hn)).root.injective
  refine (root_diagramRootPerm (valid_D.mpr hn) (graphPermD_mem_diagramSymmetry hn) k).trans ?_
  rw [hdat]
  have h1 := typeDGraphIndexEquiv_eq n hn k k' h
  refine Eq.trans ?_ (congrArg (typeDSimplyConnectedRootDatum n hn).root h1)
  funext j
  exact (root_typeDGraphIndexEquiv n hn k j).symm

theorem twistedD_sq (l : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD l q).Valid) (hl : 4 ≤ l)
    (x : (TypeDSpinCarrier.chevalleyDatum l hl).points
      (ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩)) :
    ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩ (ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl _ x)) =
    TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl _ ((TypeDSpinCarrier.chevalleyDatum l hl).frobenius
      (ValidLieTypeIndex.characteristic ⟨.twistedD l q, hv⟩)
      (ValidLieTypeIndex.fieldExponent ⟨.twistedD l q, hv⟩ * 2) _ x) := by
  let d' : TypeTwistedDLieIndex := ⟨⟨.twistedD l q, hv⟩, by simp⟩
  have hs : ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩ = d'.steinberg :=
    (ValidLieTypeIndex.steinberg_twistedD hv).trans (GraphTwistedIndex.steinberg_twistedD hv)
  rw [hs]
  have h1 := DFunLike.congr_fun d'.steinberg_comp_self
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl _ x)
  have h2 := TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius l hl
    (ValidLieTypeIndex.characteristic ⟨.twistedD l q, hv⟩)
    (ValidLieTypeIndex.fieldExponent ⟨.twistedD l q, hv⟩ * 2)
    (ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩) x
  exact h1.trans h2.symm

set_option maxHeartbeats 1000000 in
-- many dependent equations between points of the spin carrier
theorem degreeInput_twistedD (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .twistedD l q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  let d' : TypeTwistedDLieIndex := ⟨⟨.twistedD l q, hv⟩, by simp⟩
  have hl : 4 ≤ l := d'.toTypeDDiagramLieIndex.four_le_rank
  obtain ⟨θ, α, β, f, h, eθ, eα, eβ⟩ := highRoot_D l hl
  let g : (Bool × Fin (l - 3)) ⊕ (Unit ⊕ Unit) → Bool × Fin (l - 2) :=
    Sum.elim (fun s ↦ (s.1, ⟨s.2, by have := s.2.isLt; omega⟩))
      (Sum.elim (fun _ ↦ (true, ⟨l - 3, by omega⟩)) (fun _ ↦ (false, ⟨l - 3, by omega⟩)))
  have hg : Function.Injective g := by
    rintro (⟨b, i⟩ | (_ | _)) (⟨b', i'⟩ | (_ | _)) h
    · simp only [g, Sum.elim_inl, Prod.mk.injEq, Fin.mk.injEq] at h
      rw [h.1, Fin.ext h.2]
    · have := i.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · have := i.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · have := i'.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · rfl
    · simp [g] at h
    · have := i'.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · simp [g] at h
    · rfl
  have hh := h.comp g hg
  have e1 : α ∘ g = Sum.elim (fun s ↦ α (g (.inl s))) (Sum.elim (fun s ↦ α (g (.inr (.inl s))))
      (fun s ↦ α (g (.inr (.inr s))))) := by funext s; rcases s with s | s | s <;> rfl
  have e2 : β ∘ g = Sum.elim (fun s ↦ β (g (.inl s))) (Sum.elim (fun s ↦ β (g (.inr (.inl s))))
      (fun s ↦ β (g (.inr (.inr s))))) := by funext s; rcases s with s | s | s <;> rfl
  rw [e1, e2] at hh
  -- the last coordinate
  have vlast : ∀ (i j : Fin l), (Pi.single i 1 : Fin l → ℤ) j = if j = i then 1 else 0 :=
    fun i j ↦ by rw [Pi.single_apply]
  have hinl : ∀ s : Bool × Fin (l - 3), ∀ j : Fin l, (j : ℕ) = l - 1 → dVec l (g (.inl s)) j = 0 := by
    intro s j hj
    have := s.2.isLt
    have h1 : j ≠ ⟨(s.2 : ℕ) + 2, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
    simp [dVec, g, vlast, h1]
  have hinr : ∀ j : Fin l, dVec l (g (.inr (.inr ()))) j =
      if (j : ℕ) = l - 1 then -dVec l (g (.inr (.inl ()))) j else dVec l (g (.inr (.inl ()))) j := by
    intro j
    have h1 : (j = ⟨l - 3 + 2, by omega⟩) ↔ (j : ℕ) = l - 1 := by rw [Fin.ext_iff]; simp; omega
    by_cases hj : (j : ℕ) = l - 1 <;> simp [dVec, g, vlast, h1, hj]
  have hinr' : ∀ j : Fin l, dVec l (g (.inr (.inl ()))) j =
      if (j : ℕ) = l - 1 then -dVec l (g (.inr (.inr ()))) j else dVec l (g (.inr (.inr ()))) j := by
    intro j
    rw [hinr j]; split_ifs <;> simp
  have h0 : ∀ j : Fin l, (j : ℕ) = l - 1 → (Pi.single (⟨0, by omega⟩ : Fin l) 1 : Fin l → ℤ) j = 0 :=
    fun j hj ↦ by
      have : j ≠ ⟨0, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
      simp [vlast, this]
  have h1 : ∀ j : Fin l, (j : ℕ) = l - 1 → (Pi.single (⟨1, by omega⟩ : Fin l) 1 : Fin l → ℤ) j = 0 :=
    fun j hj ↦ by
      have : j ≠ ⟨1, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
      simp [vlast, this]
  haveI : ((D l).rationalRootSystem (valid_D.mpr hl)).IsNotG2 := inferInstance
  have hs : ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩ =
      d'.graphAut.toMonoidHom.comp d'.toTypeDDiagramLieIndex.frobenius :=
    ((ValidLieTypeIndex.steinberg_twistedD hv).trans
      (GraphTwistedIndex.steinberg_twistedD hv)).trans d'.steinberg_def
  have key : ∀ (k : Fin l ⊕ Fin l) (u : ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩),
      ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩
        (TypeDSpinCarrier.rootSubgroupPoints l hl k _ (.ofAdd u)) =
      TypeDSpinCarrier.rootSubgroupPoints l hl (TypeDSpinCarrier.graphRootPerm l (by omega) k) _
        (.ofAdd (u ^ ValidLieTypeIndex.characteristic ⟨.twistedD l q, hv⟩ ^
          ValidLieTypeIndex.fieldExponent ⟨.twistedD l q, hv⟩)) := by
    intro k u
    refine (DFunLike.congr_fun hs _).trans ?_
    refine (congrArg (TypeDSpinCarrier.graphAutPoints l hl _)
      (TypeDSpinCarrier.frobenius_rootSubgroupPoints l hl _ _ _ k (.ofAdd u))).trans ?_
    exact TypeDSpinCarrier.graphAutPoints_rootSubgroupPoints l hl _ k _
  refine degreeInput_of_twisted hh hq ⟨.twistedD l q, hv⟩ (by simp) (by simpa using hp)
    (TypeDSpinCarrier.chevalleyDatum l hl)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl (ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩))
    (graphPermD_mem_diagramSymmetry hl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i u
    refine (congrArg _ (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
      l hl i _ _)).trans ?_
    refine (key (.inl i) u).trans ?_
    refine Eq.trans ?_ (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
      l hl _ _ _).symm
    rfl
  · intro i u
    refine (congrArg _
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
        l hl i _ _)).trans ?_
    refine (key (.inr i) u).trans ?_
    refine Eq.trans ?_
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
        l hl _ _ _).symm
    rfl
  · intro x
    exact twistedD_sq l q hv hl x
  · refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eθ]
    split_ifs with hj
    · rw [Pi.add_apply, h0 j hj, h1 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα]
    split_ifs with hj
    · rw [Pi.add_apply, h0 j hj, hinl s j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ]
    split_ifs with hj
    · rw [Pi.sub_apply, h1 j hj, hinl s j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα, eα, Pi.add_apply, Pi.add_apply, hinr j]
    split_ifs with hj
    · rw [h0 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα, eα, Pi.add_apply, Pi.add_apply, hinr' j]
    split_ifs with hj
    · rw [h0 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ, eβ, Pi.sub_apply, Pi.sub_apply, hinr j]
    split_ifs with hj
    · rw [h1 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ, eβ, Pi.sub_apply, Pi.sub_apply, hinr' j]
    split_ifs with hj
    · rw [h1 j hj]; simp
    · rfl
  · simp [gapH]; omega

theorem vii3_D : VII3_D := by
  rintro hq d l q (h | h) hp
  · exact degreeInput_D hq d l q h hp
  · exact degreeInput_twistedD hq d l q h hp

end Kourovka.Blueprint
