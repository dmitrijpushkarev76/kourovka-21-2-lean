import KourovkaLean.TrackB.Spin.FockMatrix
import KourovkaLean.TrackB.Spin.Center
import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Basic
import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Generation
import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.IntegralMatrix

/-!
# The groups of type `B_n` in characteristic 2 act on the natural module of dimension `2n`
-/

namespace Kourovka.Spin

open Matrix TauCeti TauCeti.UniversalEnvelopingAlgebra

/-! ## Entries in a subfield -/

section Entries

variable {K : Type*} [Field K] {m N : ℕ} (F : Subfield K)

/-- All entries lie in `F`. -/
def InF (X : Matrix (Fin m) (Fin m) K) : Prop := ∀ r s, X r s ∈ F

variable {F}

theorem InF.mul {X Y : Matrix (Fin m) (Fin m) K} (hX : InF F X) (hY : InF F Y) : InF F (X * Y) :=
  fun r s ↦ by
    rw [Matrix.mul_apply]
    exact sum_mem fun i _ ↦ mul_mem (hX r i) (hY i s)

theorem InF.add {X Y : Matrix (Fin m) (Fin m) K} (hX : InF F X) (hY : InF F Y) : InF F (X + Y) :=
  fun r s ↦ add_mem (hX r s) (hY r s)

theorem InF.cst (X : Matrix (Fin m) (Fin m) ℤ) : InF F (cst K X) := fun r s ↦ by
  change ((X r s : ℤ) : K) ∈ F
  exact intCast_mem F _

theorem cst_zsmul (A : Type*) [CommRing A] (z : ℤ) (X : Matrix (Fin m) (Fin m) ℤ) :
    Spin.cst A (z • X) = (z : A) • Spin.cst A X := by
  ext r s
  change (((z • X) r s : ℤ) : A) = (z : A) * ((X r s : ℤ) : A)
  rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem InF.mat {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} (hw : ∀ k, InF F (w k)) (e : Fin m)
    {g : GL (Fin m) K} (hg : InF F g.val) (hg' : InF F (g⁻¹).val) (k l : Fin N ⊕ Fin N) :
    mat w e g k l ∈ F := by
  have h : InF F (cj g (w l)) := (hg.mul (hw l)).mul hg'
  exact (((hw k.swap).mul h).add (h.mul (hw k.swap))) e e

end Entries

/-- The embedding in the symplectic group, from the facts about the group. -/
theorem embed_Sp {K : Type*} [Field K] [CharP K 2] {N m : ℕ} {F : Subfield K} {G : Type*} [Group G]
    {ι : G →* GL (Fin m) K} (hι : Function.Injective ι)
    {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} (hw : Fock w) (e : Fin m)
    (hwF : ∀ k, InF F (w k)) (hF : ∀ g, InF F (ι g).val) (hU : ∀ g, Keeps2 w (ι g))
    (hc : ∀ z ∈ commutator G, (∀ g ∈ commutator G, z * g = g * z) → ∀ k, cj (ι z) (w k) = w k) :
    ∃ j : DerivedCentralQuotient G →* Matrix.symplecticGroup (Fin N) F, Function.Injective j := by
  have hF' : ∀ g, InF F ((ι g)⁻¹).val := fun g ↦ by rw [← map_inv]; exact hF _
  let M : G → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) F := fun g ↦
    Matrix.of fun k l ↦ ⟨mat w e (ι g) k l, InF.mat hwF e (hF g) (hF' g) k l⟩
  have hM : ∀ g, (M g).map F.subtype = mat w e (ι g) := fun g ↦ rfl
  have hinj : Function.Injective fun X : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) F ↦ X.map F.subtype :=
    Matrix.map_injective F.subtype.injective
  have hsymp : ∀ g, M g ∈ Matrix.symplecticGroup (Fin N) F := by
    intro g
    rw [SymplecticGroup.mem_iff]
    apply hinj
    have h1 := SymplecticGroup.mem_iff.1 (mat_symplectic hw e (hU g))
    have hJ : (Matrix.J (Fin N) F).map F.subtype = Matrix.J (Fin N) K := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp
    simp only [Matrix.map_mul, hJ, Matrix.transpose_map, hM]
    exact h1
  let Φ : G →* Matrix.symplecticGroup (Fin N) F :=
    { toFun := fun g ↦ ⟨M g, hsymp g⟩
      map_one' := by
        refine Subtype.ext (hinj ?_)
        change mat w e (ι 1) = (1 : Matrix _ _ F).map F.subtype
        rw [map_one, mat_one hw]
        simp
      map_mul' := fun g h ↦ by
        refine Subtype.ext (hinj ?_)
        change mat w e (ι (g * h)) = (M g * M h).map F.subtype
        rw [map_mul, mat_mul hw e (hU h), Matrix.map_mul]
        rfl }
  have hΦ : ∀ g, Φ g = 1 ↔ mat w e (ι g) = 1 := by
    intro g
    constructor
    · intro h
      have := congrArg (fun X : Matrix.symplecticGroup (Fin N) F ↦
        (X : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) F).map F.subtype) h
      change mat w e (ι g) = (1 : Matrix _ _ F).map F.subtype at this
      rw [this]; simp
    · intro h
      refine Subtype.ext (hinj ?_)
      change mat w e (ι g) = (1 : Matrix _ _ F).map F.subtype
      rw [h]; simp
  suffices H : ∃ j : DerivedCentralQuotient G →* Matrix.symplecticGroup (Fin N) F,
      Function.Injective j ∧ ∀ x, ∃ g, j x = Φ g from H.imp fun _ hj ↦ hj.1
  refine exists_embedding Φ (fun g hg h ↦ ?_) (fun z hz hzc ↦ ?_)
  · obtain ⟨s, hs⟩ := scalar_of_mat_eq_one hw e (hU g) ((hΦ g).1 hg)
    refine hι (Units.ext ?_)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hs]
    simp
  · rw [hΦ]
    ext k l
    rw [mat, Matrix.of_apply, hc z hz hzc l, co_w hw, Matrix.one_apply]

namespace TypeB

open TauCeti.TypeBSpinCarrier

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

/-- The two factors of a simple root element, and a sign. -/
noncomputable def fac : Fin (n + 1) ⊕ Fin (n + 1) →
    Option (Fin (n + 1) ⊕ Fin (n + 1)) × Option (Fin (n + 1) ⊕ Fin (n + 1)) × ℤ
  | .inl i => if h : (i : ℕ) + 1 < n + 1 then (some (.inl i), some (.inr ⟨i + 1, h⟩), 1)
      else (some (.inl i), none, 1)
  | .inr i => if h : (i : ℕ) + 1 < n + 1 then (some (.inl ⟨i + 1, h⟩), some (.inr i), 1)
      else (some (.inr i), none, -1)

theorem root_eq (k : Fin (n + 1) ⊕ Fin (n + 1)) :
    rootIntMatrix n k = (fac n k).2.2 • (vec (signSet n) (fac n k).1 * vec (signSet n) (fac n k).2.1) := by
  have key : ∀ k a c, (∀ x, rep n (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (TauCeti.typeBSimpleRootGeneratorFamily k)) x =
        op (polarizationBasis n) a (op (polarizationBasis n) c x)) →
      rootIntMatrix n k = vec (signSet n) a * vec (signSet n) c := by
    intro k a c h
    refine eq_vec_mul (signSet n) (polarizationBasis n) a c _ _ (fun s ↦ ?_) h
    have := rep_rootGenerator_latticeBasis_eq_sum n k s
    simpa only [coe_latticeBasis] using this
  rcases k with i | i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [fac, dif_neg (by simp)]
      simp only [one_smul]
      refine key _ _ _ fun x ↦ ?_
      exact rep_rootGenerator_inl_last_apply n x
    · rw [fac, dif_pos (by simp)]
      simp only [one_smul]
      refine key _ _ _ fun x ↦ ?_
      exact rep_rootGenerator_inl_castSucc_apply n j x
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [fac, dif_neg (by simp)]
      have h1 := key (.inr (Fin.last n)) none (some (.inr (Fin.last n))) fun x ↦
        rep_rootGenerator_inr_last_apply n x
      have h2 := vec_rel (signSet n) none (some (.inr (Fin.last n)))
      simp only [vecB, zero_smul] at h2
      rw [h1, neg_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left h2
    · rw [fac, dif_pos (by simp)]
      simp only [one_smul]
      refine key _ _ _ fun x ↦ ?_
      exact rep_rootGenerator_inr_castSucc_apply n j x

theorem fac_spec (k : Fin (n + 1) ⊕ Fin (n + 1)) :
    vecQ (fac n k).1 = 0 ∧ vecB (fac n k).1 (fac n k).2.1 = 0 := by
  rcases k with i | i <;> rw [fac] <;> split_ifs with h <;> simp [vecQ, vecB, Fin.ext_iff]

/-- The points of the spin carrier keep the span of the vectors. -/
theorem points_keep (A : Type*) [CommRing A] {g : GL (Fin (dimension n)) A} (hg : g ∈ points n A) :
    g ∈ keeps (vec (signSet n)) A := by
  rw [points_def, definingIdeal_eq_kostantGeneratedDefiningIdeal] at hg
  refine mem_keeps_of_stab_le (vec_dual (signSet n)) ?_ hg
  rw [le_kostantGeneratedDefiningIdeal_iff]
  intro k
  set f := (kostantRootSubgroupCoordinateMap (TauCeti.typeBSimpleRootGeneratorFamily (K := ℚ))
    (TauCeti.typeBSimpleCorootGenerator (K := ℚ)) (rep n) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n) k (isNilpotent_rep_rootGenerator n k) (latticeBasis n)).hom.toAlgHom
    with hf
  have h1 := map_genericMatrix_kostantRootSubgroupCoordinateMap_eq_one_add_smul
    (TauCeti.typeBSimpleRootGeneratorFamily (K := ℚ))
    (TauCeti.typeBSimpleCorootGenerator (K := ℚ)) (rep n) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n) k (isNilpotent_rep_rootGenerator n k) (latticeBasis n)
    (rootIntMatrix n k) (nilpotencyClass_rep_rootGenerator_le_two n k)
    (rep_rootGenerator_latticeBasis_eq_sum n k)
  have h2 : (GeneralLinear.genericMatrix ℤ (dimension n)).map f =
      (GeneralLinear.pointsMulEquiv (dimension n) (WithConv.toConv f)).val := by
    rw [GeneralLinear.pointsMulEquiv_apply]
    exact GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear (R := ℤ) _ f
  refine stab_le_ker (vec_dual (signSet n)) f _ h2 ?_
  refine root_mem_keeps (vec_vectors (signSet n)) (fac_spec n k).1 (fac_spec n k).2
    (SymmetricAlgebra.ι ℤ ℤ 1 * ((fac n k).2.2 : _)) ?_
  rw [← h2, hf, h1, root_eq, mul_smul]
  congr 2
  exact cst_zsmul _ _ _

end TypeB

end Kourovka.Spin
