import KourovkaLean.TrackC.DatumBound
import KourovkaLean.TrackC.Index
import TauCeti.Algebra.Lie.E6.Minuscule.Realization
import TauCeti.Algebra.Lie.E7.Minuscule.Realization
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Realization
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite

/-!
# Vol. II, Part VII, VII.3: `E₈`, `E₇`, `E₆`, `F₄`
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

/-- The pairing with the vector `c`, as an additive function. -/
def dotHom {n : ℕ} (c : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun x := ∑ i, x i * c i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

/-- From the points of a Chevalley datum to the group of the list: the Steinberg endomorphism is a
Frobenius endomorphism. -/
theorem degreeInput_of_datum {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
    {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ} [Fintype S] [DecidableEq S] [Nonempty S]
    [(t.rationalRootSystem ht).IsNotG2] (h : HighRoot t ht S θ α β f) (hq : Ext_Quasisimple)
    (d : ValidLieTypeIndex) (hd : d.val ≠ .tits) (hc : d.val.characteristic ≠ 2)
    (D : t.ChevalleyDatum ht)
    (e : D.points d.Closure ≃* d.AmbientGroup)
    (he : ∀ g, e (D.frobenius d.characteristic d.fieldExponent d.Closure g) = d.steinberg (e g))
    (hS : gapH d.val ≤ Fintype.card S) : DegreeInput d := by
  have hp : d.val.characteristic.Prime := d.val.characteristic_prime
  have hcomp : (e : D.points d.Closure →* d.AmbientGroup).comp
      (D.frobenius d.characteristic d.fieldExponent d.Closure) =
      d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup) := MonoidHom.ext he
  let i := fixedSubgroupCongr e hcomp
  haveI : Finite (fixedSubgroup (D.frobenius d.characteristic d.fieldExponent d.Closure)) :=
    Finite.of_equiv d.FixedPoints i.symm.toEquiv
  have hperf : commutator (fixedSubgroup (D.frobenius d.characteristic d.fieldExponent d.Closure)) =
      ⊤ := by
    have h1 := (hq d hd).1
    have h2 := map_commutator_eq i.symm.toMonoidHom
    rw [h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 i.symm.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  haveI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [d.card_fixedField]; exact (d.val.fieldOrder_pos).ne')
  have h1 := datum_orbitBound D hp hc (D.frobenius d.characteristic d.fieldExponent d.Closure)
    hperf d.fixedField (fun γ u ↦ by
      rw [D.frobenius_rootSubgroupPoints, ← d.fieldOrder_eq_characteristic_pow,
        (d.mem_fixedField).1 u.2]) h
  haveI := d.finite
  refine OrbitBound.mono_bound (orbitBound_mono _ _ (FixedPointCandidate.congr e hcomp).toMonoidHom
    _ _ (FixedPointCandidate.congr e hcomp).injective h1) ?_
  rw [d.card_fixedField]
  calc (d.val.fieldOrder ^ gapH d.val - 1) / 2 ≤ d.val.fieldOrder ^ gapH d.val :=
        (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    _ ≤ _ := Nat.pow_le_pow_right d.val.fieldOrder_pos hS

theorem highRoot_E8 : HighRoot E8 valid_E8 (Fin 28) (119 : Fin 240)
    (![7, 8, 15, 22, 29, 36, 37, 43, 46, 50, 52, 56, 58, 62, 63, 65, 68, 69, 70, 74, 75, 76, 79, 80,
      82, 84, 85, 86] : Fin 28 → Fin 240)
    (![118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101,
      100, 98, 97, 96, 94, 93, 92, 90, 89, 88] : Fin 28 → Fin 240)
    (dotHom (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ)) := by
  have hr : (E8.simplyConnectedRootDatum valid_E8).root = e8Root := by
    rw [simplyConnectedRootDatum_E8, e8SimplyConnectedRootDatum_root]
  constructor
  · rw [hr]
    have : ∀ γ : Fin 240, 2 ≤ ∑ i, e8Root γ i * (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) i →
      γ = 119 := by decide +kernel
    exact this
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · decide +kernel

theorem highRoot_E7 : HighRoot E7 valid_E7 (Fin 16) (62 : Fin 126)
    (![0, 12, 18, 23, 24, 29, 30, 33, 34, 35, 38, 39, 40, 42, 43, 44] : Fin 16 → Fin 126)
    (![61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46] : Fin 16 → Fin 126)
    (dotHom (![2, 2, 3, 4, 3, 2, 1] : Fin 7 → ℤ)) := by
  have hr : (E7.simplyConnectedRootDatum valid_E7).root = e7Root := by
    rw [simplyConnectedRootDatum_E7, e7SimplyConnectedRootDatum_root]
  constructor
  · rw [hr]
    have : ∀ γ : Fin 126, 2 ≤ ∑ i, e7Root γ i * (![2, 2, 3, 4, 3, 2, 1] : Fin 7 → ℤ) i →
      γ = 62 := by decide +kernel
    exact this
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · decide +kernel

theorem highRoot_E6 : HighRoot E6 valid_E6 (Fin 10) (35 : Fin 72)
    (![1, 9, 13, 14, 17, 18, 20, 21, 22, 24] : Fin 10 → Fin 72)
    (![34, 33, 32, 31, 30, 29, 28, 27, 26, 25] : Fin 10 → Fin 72)
    (dotHom (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ)) := by
  have hr : (E6.simplyConnectedRootDatum valid_E6).root = e6Root := by
    rw [simplyConnectedRootDatum_E6, e6SimplyConnectedRootDatum_root]
  constructor
  · rw [hr]
    have : ∀ γ : Fin 72, 2 ≤ ∑ i, e6Root γ i * (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ) i →
      γ = 35 := by decide +kernel
    exact this
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · decide +kernel

theorem highRoot_F4 : HighRoot F4 valid_F4 (Fin 7) (23 : Fin 48)
    (![0, 10, 11, 12, 13, 14, 15] : Fin 7 → Fin 48)
    (![22, 21, 20, 19, 18, 17, 16] : Fin 7 → Fin 48)
    (dotHom (![2, 3, 2, 1] : Fin 4 → ℤ)) := by
  have hr : (F4.simplyConnectedRootDatum valid_F4).root = f4Root := by
    rw [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_root]
  constructor
  · rw [hr]
    have : ∀ γ : Fin 48, 2 ≤ ∑ i, f4Root γ i * (![2, 3, 2, 1] : Fin 4 → ℤ) i →
      γ = 23 := by decide +kernel
    exact this
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · rw [hr]; decide +kernel
  · decide +kernel

theorem degreeInput_E8 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E8 q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  refine degreeInput_of_datum highRoot_E8 hq ⟨.E8 q, hv⟩ (by simp) (by simpa using hp)
    (E8.geckChevalleyDatum valid_E8)
    (E8.geckChevalleyDatumPointsEquiv valid_E8 (ValidLieTypeIndex.Closure ⟨.E8 q, hv⟩)) (fun g ↦ ?_)
    (by simp [gapH])
  refine (E8.geckChevalleyDatumPointsEquiv_frobenius valid_E8 _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_E8, GraphTwistedIndex.steinberg_E8,
    UnimodularExceptionalIndex.steinberg_eq_geckFrobenius, ValidLieTypeIndex.geckFrobenius_def]
  rfl

theorem degreeInput_F4 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .F4 q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  refine degreeInput_of_datum highRoot_F4 hq ⟨.F4 q, hv⟩ (by simp) (by simpa using hp)
    (F4.geckChevalleyDatum valid_F4)
    (F4.geckChevalleyDatumPointsEquiv valid_F4 (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩)) (fun g ↦ ?_)
    (by simp [gapH])
  refine (F4.geckChevalleyDatumPointsEquiv_frobenius valid_F4 _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_F4, GraphTwistedIndex.steinberg_F4,
    UnimodularExceptionalIndex.steinberg_eq_geckFrobenius, ValidLieTypeIndex.geckFrobenius_def]
  rfl

theorem degreeInput_E7 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E7 q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  refine degreeInput_of_datum highRoot_E7 hq ⟨.E7 q, hv⟩ (by simp) (by simpa using hp)
    E7Minuscule.chevalleyDatum
    (E7Minuscule.chevalleyDatumPointsEquiv (ValidLieTypeIndex.Closure ⟨.E7 q, hv⟩)) (fun g ↦ ?_)
    (by simp [gapH])
  refine (E7Minuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_E7, GraphTwistedIndex.steinberg_E7, TypeE7LieIndex.steinberg_def]
  rfl

theorem degreeInput_E6 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E6 q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  refine degreeInput_of_datum highRoot_E6 hq ⟨.E6 q, hv⟩ (by simp) (by simpa using hp)
    E6Minuscule.chevalleyDatum
    (E6Minuscule.chevalleyDatumPointsEquiv (ValidLieTypeIndex.Closure ⟨.E6 q, hv⟩)) (fun g ↦ ?_)
    (by simp [gapH])
  refine (E6Minuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_E6, GraphTwistedIndex.steinberg_E6, TypeE6LieIndex.steinberg_def]
  rfl

end Kourovka.Blueprint
