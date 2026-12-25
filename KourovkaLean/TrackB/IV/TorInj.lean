import KourovkaLean.Blueprint.PartIV
import KourovkaLean.TrackA.TitsI7
import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.Torus

/-!
# The split torus of TauCeti is parametrized injectively by `(k^*)^n`
-/

namespace Kourovka.Blueprint.TB4

open TauCeti
open TauCeti (LieTypeIndex ValidLieTypeIndex)

/-- The matrix of a Kostant torus point determines the parameters, if the weights span. -/
theorem ktm_inj {A : Type} [CommRing A] {n : ℕ} {κ : Type} [Fintype κ] {M : Type*} [AddCommGroup M]
    {L : AddSubgroup M} {b : Module.Basis (Fin n) ℤ L} {wt : Fin n → κ → ℤ}
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) {s t : κ → Aˣ}
    (h : UniversalEnvelopingAlgebra.kostantTorusMatrix L b wt s =
      UniversalEnvelopingAlgebra.kostantTorusMatrix L b wt t) : s = t := by
  apply eq_of_span_eq_top_of_torusCharacter_eq hwt
  intro i
  apply Units.ext
  have hi := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) A ↦
    (g : Matrix (Fin n) (Fin n) A) i i) h
  simpa only [UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_eq] using hi

theorem inj_E6 (A : Type) [CommRing A] : Function.Injective (E6Minuscule.weightTorusPoints A) := by
  intro s t h
  have h1 := congrArg (Subtype.val) h
  rw [E6Minuscule.coe_weightTorusPoints, E6Minuscule.coe_weightTorusPoints] at h1
  exact ktm_inj (by rw [E6Minuscule.weightTable_weight]; exact DynkinType.span_range_e6MinusculeWeight_eq_top) h1

theorem inj_E7 (A : Type) [CommRing A] : Function.Injective (E7Minuscule.weightTorusPoints A) := by
  intro s t h
  have h1 := congrArg (Subtype.val) h
  rw [E7Minuscule.coe_weightTorusPoints, E7Minuscule.coe_weightTorusPoints] at h1
  exact ktm_inj DynkinType.span_range_e7MinusculeWeight_eq_top h1

theorem inj_2E6 (A : Type) [CommRing A] :
    Function.Injective (E6DoubledMinuscule.weightTorusPoints A) := by
  intro s t h
  have h1 := congrArg (Subtype.val) h
  rw [E6DoubledMinuscule.coe_weightTorusPoints, E6DoubledMinuscule.coe_weightTorusPoints] at h1
  exact ktm_inj E6DoubledMinuscule.span_range_matrixWeight_eq_top h1

theorem inj_D4 (A : Type) [CommRing A] : Function.Injective (D4Tripled.weightTorusPoints A) := by
  intro s t h
  have h1 := congrArg (Subtype.val) h
  rw [D4Tripled.coe_weightTorusPoints, D4Tripled.coe_weightTorusPoints] at h1
  exact ktm_inj DynkinType.span_range_d4TripledWeight_eq_top h1

theorem inj_geck (t : DynkinType) (ht : t.Valid) (h0 : t = .E8 ∨ t = .F4 ∨ t = .G2) (A : Type)
    [CommRing A] : Function.Injective (t.geckWeightTorusPoints ht A) := by
  intro s u h
  have h1 := congrArg (Subtype.val) h
  rw [DynkinType.coe_geckWeightTorusPoints, DynkinType.coe_geckWeightTorusPoints] at h1
  exact ktm_inj ((t.span_range_geckWeightFin_eq_top_iff ht).2
    ((t.span_range_geckWeight_eq_top_iff ht).2 h0)) h1

theorem wt_inj_E6 (d : TypeE6LieIndex) : Function.Injective d.weightTorus := by
  intro s t h
  rw [d.weightTorus_apply, d.weightTorus_apply] at h
  have h1 := inj_E6 _ h
  funext i
  simpa using congrFun h1 (finCongr d.rank_eq_six i)

theorem wt_inj_E7 (d : TypeE7LieIndex) : Function.Injective d.weightTorus := by
  intro s t h
  rw [d.weightTorus_apply, d.weightTorus_apply] at h
  have h1 := inj_E7 _ h
  funext i
  simpa using congrFun h1 (finCongr d.rank_eq_seven i)

theorem wt_inj_2E6 (d : TypeTwistedE6LieIndex) : Function.Injective d.weightTorus := by
  intro s t h
  rw [d.weightTorus_apply, d.weightTorus_apply] at h
  have h1 := inj_2E6 _ h
  funext i
  simpa using congrFun h1 (finCongr d.rank_eq_six i)

theorem wt_inj_D4 (d : TypeTrialityD4LieIndex) : Function.Injective d.weightTorus := by
  intro s t h
  rw [d.weightTorus_apply, d.weightTorus_apply] at h
  have h1 := inj_D4 _ h
  funext i
  simpa using congrFun h1 (finCongr d.rank_eq_four i)

/-- `(k^*)^n → X` is injective. -/
theorem weightTorus_inj (d : ValidLieTypeIndex) (hd : TorusCase d.val) :
    Function.Injective d.weightTorus := by
  obtain ⟨dv, hv⟩ := d
  cases dv <;> first | exact False.elim hd | skip
  case E6 q =>
    rw [ValidLieTypeIndex.weightTorus_E6]
    exact wt_inj_E6 _
  case E7 q =>
    rw [ValidLieTypeIndex.weightTorus_E7]
    exact wt_inj_E7 _
  case E8 q => exact inj_geck .E8 _ (.inl rfl) _
  case F4 q => exact inj_geck .F4 _ (.inr (.inl rfl)) _
  case G2 q => exact inj_geck .G2 _ (.inr (.inr rfl)) _
  case twistedE6 q =>
    rw [ValidLieTypeIndex.weightTorus_twistedE6]
    exact wt_inj_2E6 _
  case trialityD4 q =>
    rw [ValidLieTypeIndex.weightTorus_trialityD4]
    exact wt_inj_D4 _
  case reeF4 m =>
    rw [ValidLieTypeIndex.weightTorus_reeF4]
    exact ReeF4LieIndex.weightTorus_injective _

end Kourovka.Blueprint.TB4
