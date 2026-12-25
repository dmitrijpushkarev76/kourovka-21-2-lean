import KourovkaLean.TrackB.Spin.FockMatrix
import KourovkaLean.TrackB.Spin.TypeB
import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Generation
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.IntegralMatrix
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.GraphAutomorphism

/-!
# The spin carrier of type `D_n` keeps the span of the creation and annihilation operators
-/

namespace Kourovka.Spin.TypeD

open Matrix TauCeti TauCeti.UniversalEnvelopingAlgebra TauCeti.TypeDSpinCarrier

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (hn : 4 ≤ n)

/-- The enumeration of the basis of the spin module. -/
noncomputable def enum : Fin (dimension n) ≃ Finset (Fin n) := (Fintype.equivFin (Finset (Fin n))).symm

theorem enum_apply (s : Fin (dimension n)) : enum n s = signSet n s := rfl

/-- The vectors of type `D`. -/
noncomputable def vecD (k : Fin n ⊕ Fin n) : Matrix (Fin (dimension n)) (Fin (dimension n)) ℤ :=
  vec (enum n) (some k)

theorem vecD_vectors : Vectors (vecD n) (fun k l ↦ vecB (some k) (some l)) fun _ ↦ 0 where
  rel k l := vec_rel (enum n) (some k) (some l)
  sq k := (vec_vectors (enum n)).sq (some k)

theorem vecD_dual : Dual (vecD n) fun k ↦ vecP (enum n) (some k) := fun i j ↦ by
  have := vec_dual (enum n) (some i) (some j)
  simpa [vecD] using this

/-- The two factors of a simple root element. -/
def fac : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)
  | .inl i => if h : (i.rev : ℕ) + 1 < n then (.inl i.rev, .inr ⟨i.rev + 1, h⟩)
      else (.inl ⟨n - 2, by omega⟩, .inl ⟨n - 1, by omega⟩)
  | .inr i => if h : (i.rev : ℕ) + 1 < n then (.inl ⟨i.rev + 1, h⟩, .inr i.rev)
      else (.inr ⟨n - 1, by omega⟩, .inr ⟨n - 2, by omega⟩)

theorem root_eq (k : Fin n ⊕ Fin n) :
    rootIntMatrix n hn k = vecD n (fac n hn k).1 * vecD n (fac n hn k).2 := by
  have key : ∀ k a c, (∀ x, rep n hn (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (TauCeti.serreRootGenerator (CartanMatrix.D n) k)) x =
        op (polarizationBasis n) (some a) (op (polarizationBasis n) (some c) x)) →
      rootIntMatrix n hn k = vecD n a * vecD n c := by
    intro k a c h
    refine eq_vec_mul (enum n) (polarizationBasis n) (some a) (some c) _ _ (fun s ↦ ?_) h
    have := rep_rootGenerator_latticeBasis_eq_sum n hn k s
    simp only [coe_latticeBasis] at this
    exact this
  rcases k with i | i
  · refine key _ _ _ fun x ↦ ?_
    rw [TauCeti.serreRootGenerator_inl, (polarization n).typeDSpinRep_serreE_eq_spinAction
      (polarizationBasis n) hn, (polarization n).typeDSimpleRootBivector_eq (polarizationBasis n),
      (polarization n).typeDBourbakiRootBivector_def (polarizationBasis n)]
    rw [fac]
    split_ifs with h
    · rw [map_mul, Module.End.mul_apply, TauCeti.spinAction_ι_wedge, TauCeti.spinAction_ι_contract,
        (polarization n).pairingEquiv_dualVector]
      rfl
    · rw [map_mul, Module.End.mul_apply, TauCeti.spinAction_ι_wedge, TauCeti.spinAction_ι_wedge]
      rfl
  · refine key _ _ _ fun x ↦ ?_
    rw [TauCeti.serreRootGenerator_inr, (polarization n).typeDSpinRep_serreF_eq_spinAction
      (polarizationBasis n) hn,
      (polarization n).typeDSimpleNegativeRootBivector_eq (polarizationBasis n),
      (polarization n).typeDBourbakiNegativeRootBivector_def (polarizationBasis n)]
    rw [fac]
    split_ifs with h
    · rw [map_mul, Module.End.mul_apply, TauCeti.spinAction_ι_wedge, TauCeti.spinAction_ι_contract,
        (polarization n).pairingEquiv_dualVector]
      rfl
    · rw [map_mul, Module.End.mul_apply, TauCeti.spinAction_ι_contract,
        TauCeti.spinAction_ι_contract, (polarization n).pairingEquiv_dualVector,
        (polarization n).pairingEquiv_dualVector]
      rfl

theorem fac_spec (k : Fin n ⊕ Fin n) :
    vecB (some (fac n hn k).1) (some (fac n hn k).2) = 0 := by
  rcases k with i | i <;> rw [fac] <;> split_ifs with h <;> simp [vecB, Fin.ext_iff]

/-- The points of the spin carrier keep the span of the vectors. -/
theorem points_keep (A : Type*) [CommRing A] {g : GL (Fin (dimension n)) A}
    (hg : g ∈ points n hn A) : g ∈ keeps (vecD n) A := by
  rw [points_def, definingIdeal_eq_kostantGeneratedDefiningIdeal] at hg
  refine mem_keeps_of_stab_le (vecD_dual n) ?_ hg
  rw [le_kostantGeneratedDefiningIdeal_iff]
  intro k
  set f := (kostantRootSubgroupCoordinateMap (TauCeti.serreRootGenerator (CartanMatrix.D n))
    (TauCeti.serreH ℚ (CartanMatrix.D n)) (rep n hn) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n hn) k (isNilpotent_rep_rootGenerator n hn k)
    (latticeBasis n)).hom.toAlgHom with hf
  have h1 := map_genericMatrix_kostantRootSubgroupCoordinateMap_eq_one_add_smul
    (TauCeti.serreRootGenerator (CartanMatrix.D n))
    (TauCeti.serreH ℚ (CartanMatrix.D n)) (rep n hn) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n hn) k (isNilpotent_rep_rootGenerator n hn k) (latticeBasis n)
    (rootIntMatrix n hn k) (nilpotencyClass_rep_rootGenerator_le_two n hn k)
    (rep_rootGenerator_latticeBasis_eq_sum n hn k)
  have h2 : (GeneralLinear.genericMatrix ℤ (dimension n)).map f =
      (GeneralLinear.pointsMulEquiv (dimension n) (WithConv.toConv f)).val := by
    rw [GeneralLinear.pointsMulEquiv_apply]
    exact GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear (R := ℤ) _ f
  refine stab_le_ker (vecD_dual n) f _ h2 ?_
  refine root_mem_keeps (vecD_vectors n) rfl (fac_spec n hn k) (SymmetricAlgebra.ι ℤ ℤ 1) ?_
  rw [← h2, hf, h1, root_eq]

/-! ## Over a field of characteristic 2 -/

section Two

variable (K : Type) [Field K] [CharP K 2]

/-- The operators. -/
noncomputable def wD (k : Fin n ⊕ Fin n) : Matrix (Fin (dimension n)) (Fin (dimension n)) K := cst K (vecD n k)

theorem fockD : Fock (wD n K) := fock (enum n)

theorem points_keep_span {g : GL (Fin (dimension n)) K} (hg : g ∈ points n hn K) (k : Fin n ⊕ Fin n) :
    cj g (wD n K k) ∈ Submodule.span K (Set.range (wD n K)) :=
  ((mem_keeps.1 (points_keep n hn K hg)) k).1

/-- The graph matrix is `c_o + a_o`, `o` the last index. -/
theorem graph_val : (graphAutMatrix n hn K).val =
    wD n K (.inl ⟨n - 1, by omega⟩) + wD n K (.inr ⟨n - 1, by omega⟩) := by
  ext i j
  rw [coe_graphAutMatrix_apply, Matrix.add_apply]
  change _ = ((crea (enum n) ⟨n - 1, by omega⟩ i j : ℤ) : K) +
    ((anni (enum n) ⟨n - 1, by omega⟩ i j : ℤ) : K)
  have h1 : i = graphBasisPerm n (by omega) j ↔
      enum n i = DynkinType.typeDSpinGraphPerm n (by omega) (enum n j) := by
    rw [← (enum n).apply_eq_iff_eq, enum_apply, enum_apply, enum_apply, signSet_graphBasisPerm]
  simp only [crea, anni, Matrix.of_apply, graphBasisScale, h1]
  simp only [← enum_apply]
  by_cases hs : (⟨n - 1, by omega⟩ : Fin n) ∈ enum n j
  · rw [DynkinType.typeDSpinGraphPerm_of_mem n (by omega) hs]
    simp only [hs, not_true_eq_false, false_and, if_false, true_and, if_true, Int.cast_zero, zero_add]
    split_ifs
    · rw [eq_intCast, Int.cast_neg, CharTwo.neg_eq]
    · rw [Int.cast_zero]
  · rw [DynkinType.typeDSpinGraphPerm_of_notMem n (by omega) hs]
    simp only [hs, not_false_eq_true, false_and, if_false, true_and, Int.cast_zero, add_zero]
    split_ifs
    · rw [eq_intCast]
    · rw [Int.cast_zero]

theorem graph_inv_val : ((graphAutMatrix n hn K)⁻¹).val = (graphAutMatrix n hn K).val := by
  have h : (graphAutMatrix n hn K).val * (graphAutMatrix n hn K).val = 1 := by
    rw [← Units.val_mul, graphAutMatrix_mul_self, Units.val_neg, Units.val_one, neg_mat]
  exact Units.inv_eq_of_mul_eq_one_right h

/-- The graph matrix exchanges `c_o` and `a_o` and fixes the other vectors. -/
theorem graph_conj {o : Fin n} (ho : o = ⟨n - 1, by omega⟩) (k : Fin n ⊕ Fin n) :
    cj (graphAutMatrix n hn K) (wD n K k) = wD n K (Equiv.swap (.inl o) (.inr o) k) := by
  have hw := fockD n K
  have hP : (graphAutMatrix n hn K).val = wD n K (.inl o) + wD n K (.inr o) := by
    rw [graph_val, ho]
  have hP2 : (graphAutMatrix n hn K).val * (graphAutMatrix n hn K).val = 1 := by
    rw [← Units.val_mul, graphAutMatrix_mul_self, Units.val_neg, Units.val_one, neg_mat]
  rw [cj, graph_inv_val]
  have hca := hw.rel (.inl o) (.inr o)
  rw [if_pos (by simp)] at hca
  have h1 := hw.sq (.inl o)
  have h2 := hw.sq (.inr o)
  by_cases hk1 : k = .inl o
  · subst hk1
    rw [Equiv.swap_apply_left, hP]
    calc _ = wD n K (.inl o) * wD n K (.inl o) * (wD n K (.inl o) + wD n K (.inr o)) +
          wD n K (.inr o) * (wD n K (.inl o) * wD n K (.inl o)) +
          (wD n K (.inl o) * wD n K (.inr o) + wD n K (.inr o) * wD n K (.inl o)) * wD n K (.inr o)
            - wD n K (.inl o) * (wD n K (.inr o) * wD n K (.inr o)) := by noncomm_ring
      _ = _ := by rw [hca, h1, h2]; simp
  by_cases hk2 : k = .inr o
  · subst hk2
    rw [Equiv.swap_apply_right, hP]
    calc _ = wD n K (.inr o) * wD n K (.inr o) * (wD n K (.inl o) + wD n K (.inr o)) +
          wD n K (.inl o) * (wD n K (.inr o) * wD n K (.inr o)) +
          (wD n K (.inl o) * wD n K (.inr o) + wD n K (.inr o) * wD n K (.inl o)) * wD n K (.inl o)
            - wD n K (.inr o) * (wD n K (.inl o) * wD n K (.inl o)) := by noncomm_ring
      _ = _ := by rw [hca, h1, h2]; simp
  rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have h3 : wD n K (.inl o) * wD n K k + wD n K k * wD n K (.inl o) = 0 := hw.rel' (by simpa using hk2)
  have h4 : wD n K (.inr o) * wD n K k + wD n K k * wD n K (.inr o) = 0 := hw.rel' (by simpa using hk1)
  have h5 : (graphAutMatrix n hn K).val * wD n K k = wD n K k * (graphAutMatrix n hn K).val := by
    have : (graphAutMatrix n hn K).val * wD n K k + wD n K k * (graphAutMatrix n hn K).val = 0 := by
      rw [hP]
      calc _ = (wD n K (.inl o) * wD n K k + wD n K k * wD n K (.inl o)) +
            (wD n K (.inr o) * wD n K k + wD n K k * wD n K (.inr o)) := by noncomm_ring
        _ = 0 := by rw [h3, h4, add_zero]
    rw [eq_neg_of_add_eq_zero_left this, neg_mat]
  rw [h5, mul_assoc, hP2, mul_one]

end Two

end Kourovka.Spin.TypeD
