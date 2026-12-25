import KourovkaLean.TrackB.V.Nums
import KourovkaLean.TrackB.Unipotent
import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType

/-!
# Part V: `|S|_2 > 4 E²` (`V_twoExponent`)

`S` is a section of a matrix group of degree 27, 52, 54, 56 or 248 over the closure of `F_2`.
-/

namespace Kourovka.Blueprint.TB5

open Allowed Finset Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-- 2-elements of `S`, if `X` is a matrix group of degree `N`. -/
theorem two_elt {d : ValidLieTypeIndex} (hc : d.val.characteristic = 2) [Finite d.Group] {N : ℕ}
    (hN : 1 ≤ N) (ρ : d.AmbientGroup →* GL (Fin N) d.Closure) (hρ : Function.Injective ρ)
    [Finite ↥(commutator ↥(fixedSubgroup d.steinberg))] (g : d.Group) (k : ℕ) (hg : g ^ 2 ^ k = 1) :
    g ^ 2 ^ Nat.clog 2 N = 1 := by
  haveI : CharP d.Closure 2 := by
    have : CharP d.Closure d.val.characteristic := inferInstance
    rwa [hc] at this
  let H := ↥(commutator ↥(fixedSubgroup d.steinberg))
  obtain ⟨y, i, h1, h2⟩ := lift_two (QuotientGroup.mk' (center H)) (QuotientGroup.mk'_surjective _)
    (x := g) (k := k) hg
  let j : H →* GL (Fin N) d.Closure :=
    ρ.comp ((fixedSubgroup d.steinberg).subtype.comp (commutator ↥(fixedSubgroup d.steinberg)).subtype)
  have hj : Function.Injective j := hρ.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hval : ∀ m, y ^ m = 1 ↔ (j y : Matrix (Fin N) (Fin N) d.Closure) ^ m = 1 := by
    intro m
    rw [← hj.eq_iff, map_pow, map_one, ← Units.val_pow_eq_pow_val, ← Units.val_one]
    exact Units.val_inj.symm
  have h3 := (hval _).2 (pow_clog_matrix hN ((hval _).1 h2))
  rw [← h1, ← map_pow, h3, map_one]

theorem v_twoExponent : V_twoExponent := by
  intro hO d hd P
  haveI := finite_lie hO d
  obtain ⟨hv, hc, ht, -⟩ := v_valid hd
  have hf : 1 ≤ d.val.fieldExponent := TB4.exp_pos d.val
  have hr := v_two hd
  rw [← hO d] at hr
  haveI : Finite ↥(commutator ↥(fixedSubgroup d.steinberg)) := by
    have : Finite ↥(fixedSubgroup d.steinberg) := inferInstance
    infer_instance
  have key : ∀ N, 2 ≤ N → 16 * (N - 1) ^ 2 < 2 ^ (topM d.val) →
      ∀ ρ : d.AmbientGroup →* GL (Fin N) d.Closure, Function.Injective ρ →
        4 * Monoid.exponent P ^ 2 < Nat.card P := fun N hN hM ρ hρ ↦
    four_exponent hN (two_elt hc (by omega) ρ hρ) hr
      (hM.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hf))) P
  obtain ⟨dv, hv'⟩ := d
  cases dv with
  | E6 q => exact key 27 (by omega) (by simp only [topM]; omega) (Subgroup.subtype _) Subtype.val_injective
  | E7 q => exact key 56 (by omega) (by simp only [topM]; omega) (Subgroup.subtype _) Subtype.val_injective
  | twistedE6 q => exact key 54 (by omega) (by simp only [topM]; omega) (Subgroup.subtype _) Subtype.val_injective
  | E8 q =>
    have hN : TauCeti.DynkinType.E8.geckDim (ValidLieTypeIndex.dynkinType_valid ⟨.E8 q, hv'⟩) = 248 :=
      (TauCeti.DynkinType.geckDim_eq_rank_add_numRoots _ _).trans rfl
    exact key (TauCeti.DynkinType.E8.geckDim (ValidLieTypeIndex.dynkinType_valid ⟨.E8 q, hv'⟩))
      (by rw [hN]; omega) (by rw [hN]; simp only [topM]; omega)
      (Subgroup.subtype (ValidLieTypeIndex.geckPoints ⟨.E8 q, hv'⟩)) Subtype.val_injective
  | F4 q => exact key 52 (by omega) (by simp only [topM]; omega) (Subgroup.subtype _) Subtype.val_injective
  | _ => exact hd.elim

end Kourovka.Blueprint.TB5
