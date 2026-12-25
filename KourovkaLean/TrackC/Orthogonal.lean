import KourovkaLean.TrackC.Exceptional
import KourovkaLean.TrackC.ClassicalRoots
import KourovkaLean.TrackC.DatumB
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Realization

/-!
# Vol. II, Part VII, VII.3: `Ω_{2l+1}(Q)`, `l ≥ 3`, and `PΩ⁺_{2l}(Q)`, by the highest root
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

theorem degreeInput_D (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .D l q) (hp : q.p ≠ 2) : DegreeInput d := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have hl : 4 ≤ l := (TypeDLieIndex.toTypeDDiagramLieIndex ⟨⟨.D l q, hv⟩, by simp⟩).four_le_rank
  obtain ⟨θ, α, β, f, h, -⟩ := highRoot_D l hl
  haveI : Nonempty (Bool × Fin (l - 2)) := ⟨(true, ⟨0, by omega⟩)⟩
  refine degreeInput_of_datum h hq ⟨.D l q, hv⟩ (by simp) (by simpa using hp)
    (TypeDSpinCarrier.chevalleyDatum l hl)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl (ValidLieTypeIndex.Closure ⟨.D l q, hv⟩))
    (fun g ↦ ?_) (by simp [gapH]; omega)
  refine (TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius l hl _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_D, GraphTwistedIndex.steinberg_D, TypeDLieIndex.steinberg_def,
    TypeDDiagramLieIndex.frobenius_def]
  rfl

theorem vii3_B : VII3_B := by
  intro hq d l q h hl hp
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have ht : (B (n + 1)).Valid := ValidLieTypeIndex.dynkinType_valid ⟨.B (n + 1) q, hv⟩
  obtain ⟨θ, α, β, f, h⟩ := highRoot_B (n + 1) hl ht
  haveI : Nonempty (Option (Bool × Fin (n + 1 - 2))) := ⟨none⟩
  refine degreeInput_of_datum h hq ⟨.B (n + 1) q, hv⟩ (by simp) (by simpa using hp)
    (datumB n ht) (datumBEquiv n ht (ValidLieTypeIndex.Closure ⟨.B (n + 1) q, hv⟩))
    (fun g ↦ ?_) (by simp [gapH]; omega)
  refine (datumBEquiv_frobenius n ht _ _ _ g).trans ?_
  rw [ValidLieTypeIndex.steinberg_B, GraphTwistedIndex.steinberg_B, TypeBLieIndex.steinberg_def,
    TypeBLieIndex.frobenius_def]
  rfl

end Kourovka.Blueprint
