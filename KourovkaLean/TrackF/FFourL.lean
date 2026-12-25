import KourovkaLean.TrackF.ExcL
import KourovkaLean.TrackC.TwistedInput

/-!
# TEXT M, 4.2: `F₄(w)`; `w` even with the 4 pairs of long roots
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open DynkinType

/-- The pairs of roots of `F₄` whose difference is no root: the long ones. -/
def LongF4 : Type := {s : Fin 7 // ∀ γ : Fin 48, f4Root γ ≠
  f4Root ((![22, 21, 20, 19, 18, 17, 16] : Fin 7 → Fin 48) s) -
    f4Root ((![0, 10, 11, 12, 13, 14, 15] : Fin 7 → Fin 48) s)}

instance : DecidableEq LongF4 := inferInstanceAs (DecidableEq {s : Fin 7 // _})

instance : Fintype LongF4 := inferInstanceAs (Fintype {s : Fin 7 // ∀ γ : Fin 48, f4Root γ ≠
  f4Root ((![22, 21, 20, 19, 18, 17, 16] : Fin 7 → Fin 48) s) -
    f4Root ((![0, 10, 11, 12, 13, 14, 15] : Fin 7 → Fin 48) s)})

/-- The inclusion. -/
def longIncl (s : LongF4) : Fin 7 := s.1

theorem card_LongF4 : Fintype.card LongF4 = 4 := by decide +kernel

theorem root_F4 : (F4.simplyConnectedRootDatum valid_F4).root = f4Root := by
  rw [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_root]

theorem orbit_F4 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .F4 q) :
    OrbitBoundL ℓ d.Group q.p (q.card ^ (if q.p = 2 then 4 else 7)) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have fr : ∀ g, F4.geckChevalleyDatumPointsEquiv valid_F4 (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩)
      ((F4.geckChevalleyDatum valid_F4).frobenius (ValidLieTypeIndex.characteristic ⟨.F4 q, hv⟩)
        (ValidLieTypeIndex.fieldExponent ⟨.F4 q, hv⟩) (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩) g) =
      ValidLieTypeIndex.steinberg ⟨.F4 q, hv⟩ (F4.geckChevalleyDatumPointsEquiv valid_F4
        (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩) g) := fun g ↦ by
    refine (F4.geckChevalleyDatumPointsEquiv_frobenius valid_F4 _ _ _ g).trans ?_
    rw [ValidLieTypeIndex.steinberg_F4, GraphTwistedIndex.steinberg_F4,
      UnimodularExceptionalIndex.steinberg_eq_geckFrobenius, ValidLieTypeIndex.geckFrobenius_def]
    rfl
  by_cases hp : q.p = 2
  · rw [if_pos hp]
    haveI : Nonempty LongF4 := Fintype.card_pos_iff.1 (by rw [card_LongF4]; norm_num)
    have hh := highRoot_F4.comp longIncl fun _ _ h ↦ Subtype.ext h
    have key := orbit_of_datum (ℓ := ℓ) hh hq ⟨.F4 q, hv⟩ (by simp)
      (F4.geckChevalleyDatum valid_F4)
      (F4.geckChevalleyDatumPointsEquiv valid_F4 (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩)) fr
      (fun s ↦ cst_one hh s (by
        rw [root_F4]
        rintro ⟨γ, hγ⟩
        exact s.2 γ hγ) _)
    rw [card_LongF4] at key
    simpa using key
  · rw [if_neg hp]
    have key := orbit_of_datum (ℓ := ℓ) highRoot_F4 hq ⟨.F4 q, hv⟩ (by simp)
      (F4.geckChevalleyDatum valid_F4)
      (F4.geckChevalleyDatumPointsEquiv valid_F4 (ValidLieTypeIndex.Closure ⟨.F4 q, hv⟩)) fr
      (fun s ↦ cst_odd (p := q.p) highRoot_F4 q.prime_p hp _ s)
    simpa using key

theorem _root_.Kourovka.Blueprint.lS_exc : LS_exc := by
  intro hq ℓ _ d q _
  exact ⟨orbit_F4 hq d q, orbit_E6 hq d q, orbit_E7 hq d q, orbit_E8 hq d q⟩

end Kourovka.Blueprint.TF
