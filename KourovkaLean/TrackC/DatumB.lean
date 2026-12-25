import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Pinned
import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Frobenius
import TauCeti.RepresentationTheory.Spin.Polarization.Faithful
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.OperatorCongr

/-!
# The full spin Chevalley datum of type `B`

TauCeti has the spin carrier of type `B` and the pinned action on its lattice, but not the Chevalley
datum. It is assembled here, in the same way as `TauCeti.TypeDSpinCarrier.chevalleyDatum`.
-/

namespace Kourovka.Blueprint

open TauCeti TauCeti.UniversalEnvelopingAlgebra TauCeti.TypeBSpinCarrier

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] Algebra.toModule

variable (n : ℕ) (ht : (DynkinType.B (n + 1)).Valid)

theorem pinnedRepB_ι_injective :
    Function.Injective fun x : (DynkinType.B (n + 1)).lieAlgebra ht =>
      pinnedRep n ht (_root_.UniversalEnvelopingAlgebra.ι ℚ x) := by
  intro x y hxy
  apply (typeBPinnedLieEquiv n ht).injective
  apply (polarization n).typeBSpinLieRep_injective (polarizationBasis n) (remainderOne n)
    (TauCeti.splitOddForm_remainderOne ℚ (n + 1))
  change (polarization n).typeBSpinLieRep (polarizationBasis n) (remainderOne n)
      (TauCeti.splitOddForm_remainderOne ℚ (n + 1)) (typeBPinnedLieEquiv n ht x) =
    (polarization n).typeBSpinLieRep (polarizationBasis n) (remainderOne n)
      (TauCeti.splitOddForm_remainderOne ℚ (n + 1)) (typeBPinnedLieEquiv n ht y)
  have h : ∀ z, pinnedRep n ht (_root_.UniversalEnvelopingAlgebra.ι ℚ z) =
      (polarization n).typeBSpinLieRep (polarizationBasis n) (remainderOne n)
        (TauCeti.splitOddForm_remainderOne ℚ (n + 1)) (typeBPinnedLieEquiv n ht z) := by
    intro z
    rw [pinnedRep_ι]
    unfold rep SpinPolarizationData.typeBSpinRep
    rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply]
  rw [← h, ← h]
  exact hxy

/-- The full spin Chevalley datum of type `B (n + 1)`. -/
noncomputable def datumB : (DynkinType.B (n + 1)).ChevalleyDatum ht where
  carrier := ExteriorAlgebra ℚ (polarization n).W
  representation := pinnedRep n ht
  injective_representation_ι := pinnedRepB_ι_injective n ht
  lattice := (lattice n).toAddSubgroup
  representation_mem_lattice := pinnedRep_kostantForm_mem_lattice n ht
  span_lattice_eq_top := by
    simpa only [Submodule.coe_toAddSubgroup] using
      TauCeti.ExteriorAlgebra.span_integralLattice_eq_top (polarizationBasis n)
  dim := dimension n
  basis := latticeBasis n
  weight := basisWeight n
  isCartanWeightVector_basis := isCartanWeightVector_pinnedRep_latticeBasis n ht
  weightLatticeBasis := (Pi.basisFun ℤ (Fin (n + 1))).map
    (LinearEquiv.ofTop _ (span_range_basisWeight_eq_top n)).symm

theorem coe_basisB (i : Fin (n + 1)) :
    (((Pi.basisFun ℤ (Fin (n + 1))).map
      (LinearEquiv.ofTop _ (span_range_basisWeight_eq_top n)).symm i :
        Submodule.span ℤ (Set.range (basisWeight n))) : Fin (n + 1) → ℤ) = Pi.single i 1 := by
  rw [Module.Basis.map_apply]
  exact Pi.basisFun_apply ℤ (Fin (n + 1)) i

theorem datumB_coordinateWeight : (datumB n ht).coordinateWeight = basisWeight n :=
  (datumB n ht).coordinateWeight_eq_of_coe_weightLatticeBasis (coe_basisB n)

theorem datumB_definingIdeal :
    kostantToralDefiningIdeal
        ((DynkinType.B (n + 1)).lieBasis ht).rootGenerator
        ((DynkinType.B (n + 1)).lieBasis ht).h
        (datumB n ht).representation (datumB n ht).lattice
        (datumB n ht).representation_mem_lattice
        (datumB n ht).isNilpotent_representation_rootGenerator
        (datumB n ht).basis (datumB n ht).coordinateWeight =
      definingIdeal n := by
  rw [datumB_coordinateWeight, definingIdeal_def]
  exact kostantToralDefiningIdeal_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ (pinnedRep_ι_rootGenerator n ht)

theorem datumB_points (A : Type) [CommRing A] : (datumB n ht).points A = points n A := by
  rw [DynkinType.ChevalleyDatum.points_def, datumB_definingIdeal, points_def]
  rfl

/-- The points of the datum are the points of the spin carrier. -/
noncomputable def datumBEquiv (A : Type) [CommRing A] : (datumB n ht).points A ≃* points n A :=
  MulEquiv.subgroupCongr (datumB_points n ht A)

theorem coe_datumBEquiv (A : Type) [CommRing A] (g : (datumB n ht).points A) :
    (datumBEquiv n ht A g : Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      (g : Matrix.GeneralLinearGroup (Fin (datumB n ht).dim) A) :=
  MulEquiv.subgroupCongr_apply (datumB_points n ht A) g

theorem datumBEquiv_frobenius (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (g : (datumB n ht).points A) :
    datumBEquiv n ht A ((datumB n ht).frobenius p k A g) =
      frobenius n p k A (datumBEquiv n ht A g) := by
  apply Subtype.ext
  rw [coe_datumBEquiv, DynkinType.ChevalleyDatum.coe_frobenius, coe_frobenius, coe_datumBEquiv]
  rfl

end Kourovka.Blueprint
