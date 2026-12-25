import KourovkaLean.TrackC.TwistedInput
import TauCeti.Algebra.Lie.E6.DoubledMinuscule.Realization

/-!
# Vol. II, Part VII, VII.3: `²E₆(Q)`, and the exceptional groups together
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

theorem highRoot_twistedE6 : HighRoot E6 valid_E6 (Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) (35 : Fin 72)
    (Sum.elim (![1, 9, 18, 22] : Fin 4 → Fin 72)
      (Sum.elim (![13, 17, 21] : Fin 3 → Fin 72) (![14, 20, 24] : Fin 3 → Fin 72)))
    (Sum.elim (![34, 33, 29, 26] : Fin 4 → Fin 72)
      (Sum.elim (![32, 30, 27] : Fin 3 → Fin 72) (![31, 28, 25] : Fin 3 → Fin 72)))
    (dotHom (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ)) := by
  have hr : (E6.simplyConnectedRootDatum valid_E6).root = e6Root := by
    rw [simplyConnectedRootDatum_E6, e6SimplyConnectedRootDatum_root]
  refine ⟨highRoot_E6.top, ?_, ?_, ?_, ?_⟩
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · decide +kernel

theorem diagramRootPerm_E6 (k k' : Fin 72)
    (h : ∀ j : Fin 6, e6Root k' j = e6Root k (graphPermE6 j)) :
    diagramRootPerm valid_E6 graphPermE6_mem_diagramSymmetry k = k' := by
  apply (E6.simplyConnectedRootDatum valid_E6).root.injective
  have hr : (E6.simplyConnectedRootDatum valid_E6).root = e6Root := by
    rw [simplyConnectedRootDatum_E6, e6SimplyConnectedRootDatum_root]
  refine (root_diagramRootPerm valid_E6 graphPermE6_mem_diagramSymmetry k).trans ?_
  rw [hr]
  funext j
  refine Eq.trans ?_ (h j).symm
  have : ∀ j : Fin 6, graphPermE6.symm j = graphPermE6 j := by decide
  exact congrArg (e6Root k) (this j)

theorem degreeInput_twistedE6 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .twistedE6 q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  let d' : TypeTwistedE6LieIndex := ⟨⟨.twistedE6 q, hv⟩, by simp⟩
  have hs : ValidLieTypeIndex.steinberg ⟨.twistedE6 q, hv⟩ =
      d'.graphAut.toMonoidHom.comp d'.frobenius :=
    ((ValidLieTypeIndex.steinberg_twistedE6 hv).trans
      (GraphTwistedIndex.steinberg_twistedE6 hv)).trans d'.steinberg_def
  have key : ∀ (k : Fin 6 ⊕ Fin 6) (u : ValidLieTypeIndex.Closure ⟨.twistedE6 q, hv⟩),
      ValidLieTypeIndex.steinberg ⟨.twistedE6 q, hv⟩
        (E6DoubledMinuscule.rootSubgroupPoints k _ (.ofAdd u)) =
      E6DoubledMinuscule.rootSubgroupPoints (E6DoubledMinuscule.graphRootPerm k) _
        (.ofAdd (u ^ ValidLieTypeIndex.characteristic ⟨.twistedE6 q, hv⟩ ^
          ValidLieTypeIndex.fieldExponent ⟨.twistedE6 q, hv⟩)) := by
    intro k u
    refine (DFunLike.congr_fun hs _).trans ?_
    refine (congrArg (E6DoubledMinuscule.graphAutomorphismPoints _)
      (E6DoubledMinuscule.frobenius_rootSubgroupPoints _ _ _ k (.ofAdd u))).trans ?_
    exact E6DoubledMinuscule.graphAutomorphismPoints_rootSubgroupPoints _ k _
  refine degreeInput_of_twisted highRoot_twistedE6 hq ⟨.twistedE6 q, hv⟩ (by simp)
    (by simpa using hp) E6DoubledMinuscule.chevalleyDatum
    (E6DoubledMinuscule.chevalleyDatumPointsEquiv (ValidLieTypeIndex.Closure ⟨.twistedE6 q, hv⟩))
    graphPermE6_mem_diagramSymmetry ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i u
    refine (congrArg _
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex i _ _)).trans ?_
    refine (key (.inl i) u).trans ?_
    refine Eq.trans ?_
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ _ _).symm
    rfl
  · intro i u
    refine (congrArg _
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex i _ _)).trans
        ?_
    refine (key (.inr i) u).trans ?_
    refine Eq.trans ?_
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex _ _ _).symm
    rfl
  · intro x
    have hg : ∀ y, d'.graphAut (d'.graphAut y) = y := fun y ↦ by
      have := DFunLike.congr_fun d'.graphAut_sq y
      rwa [pow_two, MulAut.mul_apply, MulAut.one_apply] at this
    have hc : ∀ y, d'.graphAut (d'.frobenius y) = d'.frobenius (d'.graphAut y) :=
      DFunLike.congr_fun d'.graphAut_comp_frobenius
    have h1 : ∀ y, ValidLieTypeIndex.steinberg ⟨.twistedE6 q, hv⟩
        (ValidLieTypeIndex.steinberg ⟨.twistedE6 q, hv⟩ y) = d'.frobenius (d'.frobenius y) := by
      intro y
      rw [hs]
      change d'.graphAut (d'.frobenius (d'.graphAut (d'.frobenius y))) = _
      rw [← hc, hg]
    refine (h1 _).trans ?_
    rw [mul_two, ChevalleyDatum.frobenius_add, MonoidHom.comp_apply]
    refine Eq.trans ?_ (E6DoubledMinuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ _).symm
    refine Eq.trans ?_ (congrArg _
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ _).symm)
    rw [TypeTwistedE6LieIndex.frobenius_def]
    rfl
  · exact diagramRootPerm_E6 _ _ (by decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · intro s; exact diagramRootPerm_E6 _ _ (by revert s; decide +kernel)
  · simp [gapH]

theorem vii3_exceptional : VII3_exceptional := by
  rintro hq d q (h | h | h | h | h) hp
  · exact degreeInput_F4 hq d q h hp
  · exact degreeInput_E6 hq d q h hp
  · exact degreeInput_twistedE6 hq d q h hp
  · exact degreeInput_E7 hq d q h hp
  · exact degreeInput_E8 hq d q h hp

end Kourovka.Blueprint
