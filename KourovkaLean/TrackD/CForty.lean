import KourovkaLean.Blueprint.TextC
import KourovkaLean.TrackD.Common
import KourovkaLean.TrackC.LandazuriSeitz
import KourovkaLean.TrackC.TwistedESix
import KourovkaLean.TrackC.DatumB
import KourovkaLean.TrackC.TwistedOrthogonal
import KourovkaLean.TrackB.LinkA
import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Realization
import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Realization
import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.AllRootSubgroups.Basic
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import Mathlib.GroupTheory.FixedPointFree

/-!
# TEXT C, (4.0): `C_40`

Source: "φ centralizes a group of the same type over the field with w^{1/u} elements, which …
contains nontrivial unipotent elements". Here one unipotent element is exhibited that is fixed by the
Steinberg endomorphism and by the `p`-power map, for odd `p`: a simple root element `x_i(1)`, if the
diagram symmetry fixes the node `i`; for `²A_n`, `n` even, a fixed point of the involution that
exchanges `x_0(1)` and `x_{n-1}(1)`; for `²G₂` an explicit element. For `p = 2` the even order in
`Ext_CA` is enough.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup TauCeti

/-- A unipotent element over the prime field, fixed by the Steinberg endomorphism. -/
def FixedUni (d : ValidLieTypeIndex) : Prop :=
  ∃ z : d.AmbientGroup, z ≠ 1 ∧ d.steinberg z = z ∧ d.primeFrobenius z = z ∧
    ∃ k, z ^ d.val.characteristic ^ k = 1

theorem fixedUni_simple (d : ValidLieTypeIndex) (h : ¬ d.val.UsesHalfFrobenius) (i : Fin d.rank)
    (hi : GraphTwistedIndex.diagramPerm ⟨d, h⟩ i = i)
    (hne : d.simpleRootSubgroup i (.ofAdd 1) ≠ 1) : FixedUni d := by
  refine ⟨_, hne, ?_, ?_, 1, ?_⟩
  · rw [ValidLieTypeIndex.steinberg_simpleRootSubgroup_of_not_usesHalfFrobenius d h, hi, toAdd_ofAdd,
      one_pow]
  · rw [ValidLieTypeIndex.primeFrobenius_simpleRootSubgroup, toAdd_ofAdd, one_pow]
  · rw [pow_one, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    haveI : CharP d.Closure d.val.characteristic := inferInstanceAs (CharP d.Closure d.characteristic)
    rw [CharP.cast_eq_zero, ofAdd_zero, map_one]

theorem ofAdd_one_ne {K : Type} [Field K] : (Multiplicative.ofAdd (1 : K)) ≠ 1 := fun h ↦
  one_ne_zero (α := K) (Multiplicative.ofAdd.injective h)

theorem ne_one_of_datum {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) {K G : Type}
    [Field K] [Group G] (e : D.points K ≃* G) (γ : Fin t.numRoots) {x : G}
    (h : e (D.rootSubgroupPoints γ K (.ofAdd 1)) = x) : x ≠ 1 := by
  rintro rfl
  exact ofAdd_one_ne (D.rootSubgroupPoints_injective γ K
    ((e.injective (h.trans (map_one e).symm)).trans (map_one _).symm))

theorem fixedUni_A {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.A n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  have hn : 1 ≤ n := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  have ht : (DynkinType.A n).Valid := ValidLieTypeIndex.dynkinType_valid ⟨.A n q, hv⟩
  refine fixedUni_simple _ (by simp) (⟨0, hn⟩ : Fin n) (by simp; rfl) ?_
  exact ne_one_of_datum (SlStd.chevalleyDatum n ht) (SlStd.chevalleyDatumPointsEquiv n ht _) _
    (SlStd.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n ht ⟨0, hn⟩ _ _)

theorem fixedUni_C {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.C n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  let d' : TypeCLieIndex := ⟨⟨.C n q, hv⟩, trivial⟩
  have hn : 3 ≤ n := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  have hr : d'.carrierRank + 1 = n := d'.carrierRank_add_one
  have ht : (DynkinType.C (d'.carrierRank + 1)).Valid := by
    rw [hr]; exact ValidLieTypeIndex.dynkinType_valid ⟨.C n q, hv⟩
  refine fixedUni_simple _ (by simp) (⟨0, by omega⟩ : Fin n) (by simp; rfl) ?_
  exact ne_one_of_datum (SpStd.chevalleyDatum _ ht) (SpStd.chevalleyDatumPointsEquiv _ ht _) _
    (SpStd.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ ht
      (d'.carrierNode ⟨0, by change 0 < n; omega⟩) _ _)

theorem fixedUni_D {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.D n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  have hn : 4 ≤ n := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine fixedUni_simple _ (by simp) (⟨0, by omega⟩ : Fin n) (by simp; rfl) ?_
  exact ne_one_of_datum (TypeDSpinCarrier.chevalleyDatum n hn)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv n hn _) _
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n hn (⟨0, by omega⟩ : Fin n) _ _)

theorem fixedUni_twistedD {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.twistedD n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  have hn : 4 ≤ n := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine fixedUni_simple _ (by simp) (⟨2, by omega⟩ : Fin n) ?_ ?_
  · rw [GraphTwistedIndex.diagramPerm_twistedD hv]
    exact graphPermD_apply_of_ne_of_ne n _ _ (by simp) (by simp)
  · exact ne_one_of_datum (TypeDSpinCarrier.chevalleyDatum n hn)
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv n hn _) _
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n hn
        (⟨2, by omega⟩ : Fin n) _ _)

theorem fixedUni_E6 {q : PrimePower} (hv : (LieTypeIndex.E6 q).Valid) : FixedUni ⟨_, hv⟩ := by
  refine fixedUni_simple _ (by simp) (0 : Fin 6)
    (by rw [GraphTwistedIndex.diagramPerm_E6 hv]; rfl) ?_
  exact ne_one_of_datum E6Minuscule.chevalleyDatum (E6Minuscule.chevalleyDatumPointsEquiv _) _
    (E6Minuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex (0 : Fin 6) _ _)

theorem fixedUni_twistedE6 {q : PrimePower} (hv : (LieTypeIndex.twistedE6 q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  refine fixedUni_simple _ (by simp) (1 : Fin 6) ?_ ?_
  · rw [GraphTwistedIndex.diagramPerm_twistedE6 hv]
    exact (by decide : graphPermE6 1 = 1)
  · exact ne_one_of_datum E6DoubledMinuscule.chevalleyDatum
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv _) _
      (E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex (1 : Fin 6) _ _)

theorem fixedUni_E7 {q : PrimePower} (hv : (LieTypeIndex.E7 q).Valid) : FixedUni ⟨_, hv⟩ := by
  refine fixedUni_simple _ (by simp) (0 : Fin 7)
    (by rw [GraphTwistedIndex.diagramPerm_E7 hv]; rfl) ?_
  exact ne_one_of_datum E7Minuscule.chevalleyDatum (E7Minuscule.chevalleyDatumPointsEquiv _) _
    (E7Minuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex (0 : Fin 7) _ _)

theorem fixedUni_trialityD4 {q : PrimePower} (hv : (LieTypeIndex.trialityD4 q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  refine fixedUni_simple _ (by simp) (2 : Fin 4) ?_ ?_
  · rw [GraphTwistedIndex.diagramPerm_trialityD4 hv]
    exact (by decide : trialityPermD4 2 = 2)
  · exact ne_one_of_datum D4Tripled.chevalleyDatum (D4Tripled.chevalleyDatumPointsEquiv _) _
      (D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex (2 : Fin 4) _ _)

theorem geck_ne_one {t : DynkinType} (ht : t.Valid) (i : Fin t.rank) {K : Type} [Field K] :
    t.geckRootSubgroupPoints ht (.inl i) K (.ofAdd 1) ≠ 1 := fun h ↦
  ofAdd_one_ne (t.geckRootSubgroupPoints_injective ht (.inl i) K (h.trans (map_one _).symm))

theorem fixedUni_E8 {q : PrimePower} (hv : (LieTypeIndex.E8 q).Valid) : FixedUni ⟨_, hv⟩ :=
  fixedUni_simple _ (by simp) (0 : Fin 8)
    (by rw [GraphTwistedIndex.diagramPerm_E8 hv]; rfl)
    (geck_ne_one (t := .E8) DynkinType.valid_E8 (0 : Fin 8))

theorem fixedUni_F4 {q : PrimePower} (hv : (LieTypeIndex.F4 q).Valid) : FixedUni ⟨_, hv⟩ :=
  fixedUni_simple _ (by simp) (0 : Fin 4)
    (by rw [GraphTwistedIndex.diagramPerm_F4 hv]; rfl)
    (geck_ne_one (t := .F4) DynkinType.valid_F4 (0 : Fin 4))

theorem fixedUni_G2 {q : PrimePower} (hv : (LieTypeIndex.G2 q).Valid) : FixedUni ⟨_, hv⟩ :=
  fixedUni_simple _ (by simp) (0 : Fin 2)
    (by rw [GraphTwistedIndex.diagramPerm_G2 hv]; rfl)
    (geck_ne_one (t := .G2) DynkinType.valid_G2 (0 : Fin 2))

theorem datumB_simple (n : ℕ) (ht : (DynkinType.B (n + 1)).Valid) (i : Fin (n + 1)) (K : Type)
    [Field K] (u : Multiplicative K) :
    datumBEquiv n ht K ((datumB n ht).rootSubgroupPoints ((DynkinType.B (n + 1)).simpleIndex ht i) K u) =
      TypeBSpinCarrier.rootSubgroupPoints n (.inl i) K u := by
  apply Subtype.ext
  rw [coe_datumBEquiv]
  refine (DynkinType.ChevalleyDatum.coe_rootSubgroupPoints_simpleIndex (datumB n ht) i K u).trans ?_
  refine Eq.trans ?_ (TypeBSpinCarrier.coe_rootSubgroupPoints n (.inl i) K u).symm
  exact UniversalEnvelopingAlgebra.kostantRootSubgroupMatrix_eq_of_operator_eq
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TypeBSpinCarrier.pinnedRep_ι_rootGenerator n ht (.inl i)) _

theorem fixedUni_B {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.B n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  let d' : TypeBLieIndex := ⟨⟨.B n q, hv⟩, trivial⟩
  have hn : 2 ≤ n := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  have hr : d'.carrierRank + 1 = n := d'.carrierRank_add_one
  have ht : (DynkinType.B (d'.carrierRank + 1)).Valid := by
    rw [hr]; exact ValidLieTypeIndex.dynkinType_valid ⟨.B n q, hv⟩
  refine fixedUni_simple _ (by simp) (⟨0, by omega⟩ : Fin n) (by simp; rfl) ?_
  exact ne_one_of_datum (datumB _ ht) (datumBEquiv _ ht _) _
    (datumB_simple _ ht (d'.carrierNode ⟨0, by change 0 < n; omega⟩) _ _)

/-- An involution exchanging `x` and `y` has a fixed point in `⟨x, y⟩`, unless `xy = 1`. -/
theorem pair_fixed {A : Type} [Group A] (σ ρ : A →* A) (hfin : Finite (fixedSubgroup ρ))
    (U : Subgroup A) {x y : A} (hx : x ∈ U) (hy : y ∈ U) (h1 : σ x = y) (h2 : σ y = x)
    (h3 : ρ x = x) (h4 : ρ y = y) (hxy : x * y ≠ 1) :
    ∃ z ∈ U, z ≠ 1 ∧ σ z = z ∧ ρ z = z := by
  by_contra hc
  push Not at hc
  set H := closure {x, y} with hH
  have hxH : x ∈ H := subset_closure (by simp)
  have hyH : y ∈ H := subset_closure (by simp)
  have hHU : H ≤ U := (closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption)
  have hHF : H ≤ fixedSubgroup ρ := (closure_le _).2 (by
    rintro _ (rfl | rfl)
    · exact mem_fixedSubgroup.2 h3
    · exact mem_fixedSubgroup.2 h4)
  have hσ : ∀ z ∈ H, σ z ∈ H := fun z hz ↦ by
    have : H ≤ H.comap σ := (closure_le _).2 (by
      rintro _ (rfl | rfl)
      · exact mem_comap.2 (h1 ▸ hyH)
      · exact mem_comap.2 (h2 ▸ hxH))
    exact this hz
  have hσ2 : ∀ z ∈ H, σ (σ z) = z := fun z hz ↦ by
    have : H ≤ (σ.comp σ).eqLocus (MonoidHom.id A) := (closure_le _).2 (by
      rintro _ (rfl | rfl)
      · exact (congrArg σ h1).trans h2
      · exact (congrArg σ h2).trans h1)
    exact this hz
  haveI : Finite H := Finite.of_injective _ (inclusion_injective hHF)
  let τ : H →* H := (σ.comp H.subtype).codRestrict H fun z ↦ hσ z z.2
  have hfpf : MonoidHom.FixedPointFree τ := fun z hz ↦ by
    by_contra hne
    exact hc z (hHU z.2) (fun h ↦ hne (Subtype.ext h)) (congrArg Subtype.val hz)
      (mem_fixedSubgroup.1 (hHF z.2))
  have h5 := congrFun (hfpf.coe_eq_inv_of_involutive fun z ↦ Subtype.ext (hσ2 z z.2)) ⟨x, hxH⟩
  have h6 : σ x = x⁻¹ := congrArg Subtype.val h5
  exact hxy (by rw [← h1, h6, mul_inv_cancel])

theorem finite_primeFixed (d : ValidLieTypeIndex) : Finite (fixedSubgroup d.primeFrobenius) := by
  refine d.finite_fixedSubgroup_of_iterate_eq_iterate_frobenius (r := d.fieldExponent) one_ne_zero
    fun g ↦ ?_
  rw [d.frobenius_eq_primeFrobenius_pow, Function.iterate_one]
  exact (congrFun (Monoid.End.coe_pow (M := d.AmbientGroup) d.primeFrobenius _) g).symm

/-- The upper unitriangular subgroup of the ambient group of type `A`. -/
noncomputable def uniA (r : ℕ) (K : Type) [Field K] : Subgroup (SlStd.points r K) :=
  (upperUnitriangularGroup (Fin (r + 1)) K).comap (SlStd.points r K).subtype

theorem simple_mem_uniA (r : ℕ) (K : Type) [Field K] (i : Fin r) (u : Multiplicative K) :
    SlStd.rootSubgroupPoints r (.inl i) K u ∈ uniA r K := by
  refine mem_comap.2 ?_
  rw [UpperUnitriangularGroup.mem_iff, Subgroup.subtype_apply,
    SlStd.coe_rootSubgroupPoints_eq_transvectionUnit, coe_transvectionUnit_eq_one_add_single,
    Matrix.isUpperUnitriangular_iff]
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne hab.ne', Matrix.single_apply_of_ne, zero_add]
    rintro ⟨rfl, rfl⟩
    exact absurd hab (not_lt.2 hlt.le)
  · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) hlt.ne

theorem simple_mul_ne_one (r : ℕ) (K : Type) [Field K] {i j : Fin r} (hij : i ≠ j) :
    SlStd.rootSubgroupPoints r (.inl i) K (.ofAdd 1) *
      SlStd.rootSubgroupPoints r (.inl j) K (.ofAdd 1) ≠ 1 := by
  intro h
  have h1 := eq_inv_of_mul_eq_one_left h
  rw [← map_inv, ← ofAdd_neg] at h1
  have h2 := congrArg (fun g : SlStd.points r K ↦
    ((g : Matrix.GeneralLinearGroup (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
      i.castSucc i.succ) h1
  simp only [SlStd.coe_rootSubgroupPoints_eq_transvectionUnit, coe_transvectionUnit_eq_one_add_single,
    SlStd.rootTarget_inl, SlStd.rootSource_inl, Matrix.add_apply, toAdd_ofAdd,
    Matrix.single_apply_same] at h2
  rw [Matrix.one_apply_ne Fin.castSucc_lt_succ.ne, zero_add, zero_add,
    Matrix.single_apply_of_ne] at h2
  · exact one_ne_zero h2
  · rintro ⟨h3, -⟩
    exact hij (Fin.castSucc_injective _ h3).symm

theorem uniA_pow (r : ℕ) (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {z : SlStd.points r K} (hz : z ∈ uniA r K) : ∃ k, z ^ p ^ k = 1 := by
  obtain ⟨k, hk⟩ := isPGroup_upperUnitriangularGroup (m := Fin (r + 1)) (R := K) (p := p)
    ⟨_, mem_comap.1 hz⟩
  have h1 : ((z : Matrix.GeneralLinearGroup (Fin (r + 1)) K)) ^ p ^ k = 1 := congrArg Subtype.val hk
  exact ⟨k, Subtype.ext h1⟩

theorem fixedUni_twistedA {n : ℕ} {q : PrimePower} (hv : (LieTypeIndex.twistedA n q).Valid) :
    FixedUni ⟨_, hv⟩ := by
  have hn : 2 ≤ n := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  have ht : (DynkinType.A n).Valid := ValidLieTypeIndex.dynkinType_valid ⟨.twistedA n q, hv⟩
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · let d : ValidLieTypeIndex := ⟨.twistedA n q, hv⟩
    have hh : ¬ d.val.UsesHalfFrobenius := by simp [d]
    have hperm : ∀ i : Fin n, d.steinberg (d.simpleRootSubgroup i (.ofAdd 1)) =
        d.simpleRootSubgroup i.rev (.ofAdd 1) := by
      intro i
      refine (ValidLieTypeIndex.steinberg_simpleRootSubgroup_of_not_usesHalfFrobenius d hh i
        (.ofAdd 1)).trans ?_
      have h1 : GraphTwistedIndex.diagramPerm ⟨d, hh⟩ i = i.rev :=
        (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) (GraphTwistedIndex.diagramPerm_twistedA hv)).trans
          (graphPermA_apply n i)
      rw [h1, toAdd_ofAdd, one_pow]
    have hpr : ∀ i : Fin n, d.primeFrobenius (d.simpleRootSubgroup i (.ofAdd 1)) =
        d.simpleRootSubgroup i (.ofAdd 1) := by
      intro i
      refine (ValidLieTypeIndex.primeFrobenius_simpleRootSubgroup d i (.ofAdd 1)).trans ?_
      rw [toAdd_ofAdd, one_pow]
    let i₀ : Fin n := ⟨0, by omega⟩
    have hi : i₀ ≠ i₀.rev := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_rev, i₀] at this; omega
    obtain ⟨z, hz, h1, h2, h3⟩ := pair_fixed d.steinberg d.primeFrobenius (finite_primeFixed d)
      (uniA n d.Closure) (simple_mem_uniA n d.Closure i₀ (.ofAdd 1))
      (simple_mem_uniA n d.Closure i₀.rev (.ofAdd 1)) (hperm i₀)
      ((hperm i₀.rev).trans (by rw [Fin.rev_rev]; rfl)) (hpr i₀) (hpr i₀.rev)
      (simple_mul_ne_one n d.Closure hi)
    haveI : Fact d.characteristic.Prime := ⟨d.val.characteristic_prime⟩
    exact ⟨z, h1, h2, h3, uniA_pow n d.Closure hz⟩
  · refine fixedUni_simple _ (by simp) (⟨m, by omega⟩ : Fin n) ?_ ?_
    · rw [GraphTwistedIndex.diagramPerm_twistedA hv]
      refine (graphPermA_apply n _).trans (Fin.ext ?_)
      simp only [Fin.val_rev]; omega
    · exact ne_one_of_datum (SlStd.chevalleyDatum n ht) (SlStd.chevalleyDatumPointsEquiv n ht _) _
        (SlStd.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex n ht (⟨m, by omega⟩ : Fin n) _ _)

theorem fixedUni_reeG2 {m : ℕ} (hv : (LieTypeIndex.reeG2 m).Valid) : FixedUni ⟨_, hv⟩ := by
  let d := ReeG2LieIndex.of m hv
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : CharP d.val.Closure 3 := inferInstanceAs (CharP d.val.Closure d.val.characteristic)
  have h1 : d.fixedUnipotent 0 0 1 ≠ 1 := by simp
  obtain ⟨k, hk⟩ := d.isPGroup_fixedUnipotentSubgroup
    ⟨_, d.fixedUnipotent_mem_fixedUnipotentSubgroup 0 0 1⟩
  refine ⟨(d.fixedUnipotent 0 0 1 : d.AmbientGroup), fun h ↦ h1 (Subtype.ext h), ?_, ?_, k, ?_⟩
  · rw [ValidLieTypeIndex.steinberg_reeG2]
    exact mem_fixedSubgroup.1 (d.fixedUnipotent 0 0 1).2
  · rw [ValidLieTypeIndex.primeFrobenius_reeG2]
    apply Subtype.ext; apply Units.ext; ext r c
    refine (d.coe_primeFrobenius_apply _ r c).trans ?_
    have h2 := d.coe_fixedUnipotent 0 0 1
    have h3 : (Matrix.map (((d.fixedUnipotent 0 0 1 : d.AmbientGroup) :
        Matrix.GeneralLinearGroup (Fin 7) d.val.Closure) : Matrix (Fin 7) (Fin 7) d.val.Closure)
          (frobenius d.val.Closure 3)) = (((d.fixedUnipotent 0 0 1 : d.AmbientGroup) :
        Matrix.GeneralLinearGroup (Fin 7) d.val.Closure) : Matrix (Fin 7) (Fin 7) d.val.Closure) := by
      rw [h2, G2ShortRoot.reeUnipotentMatrix_def, G2ShortRoot.crossUnipotentMatrix_map]
      simp
    exact congrFun (congrFun h3 r) c
  · exact congrArg (fun x : d.fixedUnipotentSubgroup ↦ ((x : d.FixedPoints) : d.AmbientGroup)) hk

theorem fixedUni_odd (d : ValidLieTypeIndex) (hc : d.val.characteristic ≠ 2) : FixedUni d := by
  obtain ⟨d, hv⟩ := d
  cases d with
  | A n q => exact fixedUni_A hv
  | twistedA n q => exact fixedUni_twistedA hv
  | B n q => exact fixedUni_B hv
  | C n q => exact fixedUni_C hv
  | D n q => exact fixedUni_D hv
  | twistedD n q => exact fixedUni_twistedD hv
  | E6 q => exact fixedUni_E6 hv
  | E7 q => exact fixedUni_E7 hv
  | E8 q => exact fixedUni_E8 hv
  | F4 q => exact fixedUni_F4 hv
  | G2 q => exact fixedUni_G2 hv
  | twistedE6 q => exact fixedUni_twistedE6 hv
  | trialityD4 q => exact fixedUni_trialityD4 hv
  | reeG2 m => exact fixedUni_reeG2 hv
  | suzuki m => exact absurd (by simp) hc
  | reeF4 m => exact absurd (by simp) hc
  | tits => exact absurd (by simp) hc

/-- A field automorphism fixes an element of order a power of `p`, not `1`, for odd `p`. -/
theorem fieldAut_fixed (hQ : Ext_Quasisimple) (d : ValidLieTypeIndex)
    (hc : d.val.characteristic ≠ 2) {m : ℕ} {φ : MulAut d.Group} (hφ : IsFieldAut d m φ) :
    ∃ w : d.Group, w ≠ 1 ∧ φ w = w ∧ ∃ k, w ^ d.val.characteristic ^ k = 1 := by
  obtain ⟨z, h1, h2, h3, k, hk⟩ := fixedUni_odd d hc
  have ht : d.val ≠ .tits := fun h ↦ hc (by rw [h]; simp)
  obtain ⟨hp, hz⟩ := hQ d ht
  let f : d.FixedPoints := ⟨z, mem_fixedSubgroup.2 h2⟩
  have hf : f ∈ commutator d.FixedPoints := by rw [hp]; trivial
  let g : commutator d.FixedPoints := ⟨f, hf⟩
  have hfk : f ^ d.val.characteristic ^ k = 1 := Subtype.ext hk
  have hgk : g ^ d.val.characteristic ^ k = 1 := Subtype.ext hfk
  refine ⟨QuotientGroup.mk g, fun h ↦ h1 ?_, ?_, k, ?_⟩
  · have h4 := mem_center_iff.1 ((QuotientGroup.eq_one_iff g).1 h)
    have h5 : f ∈ center d.FixedPoints := mem_center_iff.2 fun y ↦
      congrArg Subtype.val (h4 ⟨y, by rw [hp]; trivial⟩)
    have h6 : orderOf f ∣ diagNumber d.val := by
      rw [← hz, ← Subgroup.orderOf_mk f h5]; exact orderOf_dvd_natCard _
    obtain ⟨-, -, -, -, h7⟩ := form d.val d.2.1
    have h8 : orderOf f = 1 := Nat.Coprime.eq_one_of_dvd
      (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hfk)
        (Nat.Coprime.pow_left _ (d.val.characteristic_prime.coprime_iff_not_dvd.2 h7))) h6
    exact congrArg Subtype.val (orderOf_eq_one_iff.1 h8)
  · refine hφ g g ?_
    exact (Function.IsFixedPt.iterate (f := ⇑d.primeFrobenius) (x := z) h3 m).symm
  · rw [← QuotientGroup.mk_pow, hgk]; rfl

theorem c_40 : C_40 := by
  intro hCA _ hQ T _ hT u x hu h5 hd hx
  haveI := hT.1
  haveI := hT.2.1
  obtain ⟨⟨d, e, φ, m, hφ, hconj⟩, heven⟩ := hCA T hT.2.2 x (hx ▸ hu) (hx ▸ h5) (hx ▸ hd)
  refine ⟨d, ⟨e⟩, heven, ?_⟩
  by_cases hc : d.val.characteristic = 2
  · rw [hc]; exact heven.two_dvd
  obtain ⟨w, hw, hw1, k, hk⟩ := fieldAut_fixed hQ d hc hφ
  obtain ⟨c, hc'⟩ := isConj_iff.1 hconj
  let C : Subgroup T := MonoidHom.eqLocus x.toMonoidHom (MonoidHom.id T)
  have hCc : Nat.card {t : T // x t = t} = Nat.card C := Nat.card_congr (Equiv.refl _)
  have h1 : x (e.symm (c w)) = e.symm (c w) := by
    have h2 := DFunLike.congr_fun hc' (c w)
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self, hw1] at h2
    have h3 : c w = e (x (e.symm (c w))) := h2
    rw [eq_comm, MulEquiv.symm_apply_eq]; exact h3
  let y : C := ⟨e.symm (c w), h1⟩
  have hy1 : y ≠ 1 := fun h ↦ hw (by
    have h2 : e.symm (c w) = 1 := congrArg Subtype.val h
    simpa using h2)
  have hyk : y ^ d.val.characteristic ^ k = 1 := Subtype.ext (by
    change (e.symm (c w)) ^ _ = 1
    rw [← map_pow, ← map_pow, hk, map_one, map_one])
  rw [hCc]
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow d.val.characteristic_prime).1 (orderOf_dvd_of_pow_eq_one hyk)
  have hj0 : j ≠ 0 := by rintro rfl; exact hy1 (orderOf_eq_one_iff.1 (by simpa using hj))
  exact ((dvd_pow_self _ hj0).trans hj.symm.dvd).trans (orderOf_dvd_natCard y)

end Kourovka.Blueprint.TD
