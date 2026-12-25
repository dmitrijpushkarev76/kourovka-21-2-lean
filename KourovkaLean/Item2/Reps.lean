import KourovkaLean.Item2.Statements
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Quotients of finite linear groups, in terms of representations
-/

universe u v

namespace Kourovka

open Module

/-- If a finite group `G` maps onto `T` and has a representation of degree `e` whose kernel dies
in `T`, then `T` is a quotient of a finite subgroup of `GL_e(F)`. -/
theorem isQuotientOfFiniteLinear_of_rep {T : Type u} [Group T] {G : Type v} [Group G] [Finite G]
    (φ : G →* T) (hφ : Function.Surjective φ) {U : Type*} [AddCommGroup U] [Module F2bar U]
    [FiniteDimensional F2bar U] (ρ : G →* Module.End F2bar U) (hker : ρ.ker ≤ φ.ker) :
    IsQuotientOfFiniteLinear T (finrank F2bar U) := by
  let b := finBasis F2bar U
  let M : G →* Matrix (Fin (finrank F2bar U)) (Fin (finrank F2bar U)) F2bar :=
    (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp ρ
  let θ : G →* GL (Fin (finrank F2bar U)) F2bar := M.toHomUnits
  have hθ : θ.ker ≤ φ.ker := fun g hg ↦ hker <| by
    rw [MonoidHom.mem_ker] at hg ⊢
    have h1 : M g = 1 := congrArg Units.val hg
    exact (LinearMap.toMatrixAlgEquiv b).injective (h1.trans (map_one _).symm)
  let e := QuotientGroup.quotientKerEquivRange θ
  refine ⟨θ.range, Finite.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective,
    (QuotientGroup.lift θ.ker φ hθ).comp e.symm.toMonoidHom, fun t ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hφ t
  exact ⟨e (QuotientGroup.mk g), by simp⟩

/-- The regular representation of a finite group. -/
theorem leastDegreeExists : LeastDegreeExists.{u} := by
  intro T _ _
  suffices {d | IsQuotientOfFiniteLinear T d}.Nonempty by
    classical exact ⟨_, Nat.isLeast_find this⟩
  let ρ : T →* Module.End F2bar (T → F2bar) :=
    { toFun := fun g ↦ LinearMap.funLeft F2bar F2bar (fun x ↦ x * g)
      map_one' := by ext; simp
      map_mul' := fun g h ↦ by ext; simp [mul_assoc] }
  refine ⟨_, isQuotientOfFiniteLinear_of_rep (MonoidHom.id T) Function.surjective_id ρ
    fun g hg ↦ ?_⟩
  classical
  have h1 := congrFun (LinearMap.congr_fun (MonoidHom.mem_ker.1 hg) (Pi.single 1 1)) 1
  rw [MonoidHom.mem_ker]
  simpa [ρ, LinearMap.funLeft_apply, Pi.single_apply] using h1

/-- Minimality of `d`: a representation of degree `< d` of a finite group `G` mapping onto the
simple group `T` has a kernel that still maps onto `T`. -/
theorem map_ker_eq_top_of_finrank_lt {T : Type u} [Group T] [IsSimpleGroup T] {d : ℕ}
    (hd : IsLeast {d | IsQuotientOfFiniteLinear T d} d) {G : Type v} [Group G] [Finite G]
    (φ : G →* T) (hφ : Function.Surjective φ) {U : Type*} [AddCommGroup U] [Module F2bar U]
    [FiniteDimensional F2bar U] (ρ : G →* Module.End F2bar U) (hU : finrank F2bar U < d) :
    ρ.ker.map φ = ⊤ := by
  have hn : (ρ.ker.map φ).Normal := Subgroup.Normal.map inferInstance φ hφ
  refine hn.eq_bot_or_eq_top.resolve_left fun h ↦ ?_
  exact absurd (hd.2 (isQuotientOfFiniteLinear_of_rep φ hφ ρ ((Subgroup.map_eq_bot_iff _).1 h)))
    (by simpa using hU)

/-- Restriction of a representation to an invariant subspace. -/
def subRep {K G U : Type*} [Field K] [Group G] [AddCommGroup U] [Module K U]
    (ρ : G →* Module.End K U) (W : Submodule K U) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    G →* Module.End K W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The representation on the quotient by an invariant subspace. -/
def quotRep {K G U : Type*} [Field K] [Group G] [AddCommGroup U] [Module K U]
    (ρ : G →* Module.End K U) (W : Submodule K U) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    G →* Module.End K (U ⧸ W) where
  toFun g := W.mapQ W (ρ g) (hW g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- Two elements trivial on `W` and on `U ⧸ W` commute. -/
theorem commute_of_mem_ker {K G U : Type*} [Field K] [Group G] [AddCommGroup U] [Module K U]
    (ρ : G →* Module.End K U) (W : Submodule K U) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) {g h : G}
    (hg : g ∈ (subRep ρ W hW).ker) (hg' : g ∈ (quotRep ρ W hW).ker)
    (hh : h ∈ (subRep ρ W hW).ker) (hh' : h ∈ (quotRep ρ W hW).ker) :
    ρ g * ρ h = ρ h * ρ g := by
  have key : ∀ g, g ∈ (subRep ρ W hW).ker → ∀ x ∈ W, ρ g x = x := fun g hg x hx ↦
    congrArg Subtype.val (LinearMap.congr_fun (MonoidHom.mem_ker.1 hg) ⟨x, hx⟩)
  have key' : ∀ g, g ∈ (quotRep ρ W hW).ker → ∀ x, ρ g x - x ∈ W := fun g hg x ↦
    (Submodule.Quotient.eq W).1 (LinearMap.congr_fun (MonoidHom.mem_ker.1 hg) (W.mkQ x))
  ext x
  have h1 := key g hg _ (key' h hh' x)
  have h2 := key h hh _ (key' g hg' x)
  rw [map_sub] at h1 h2
  simp only [mul_apply_eq_comp]
  rw [sub_eq_iff_eq_add.1 h1, sub_eq_iff_eq_add.1 h2]
  abel

/-- Simultaneous eigenvectors with distinct eigenvalue systems are linearly independent. -/
theorem linearIndependent_of_eigen {K M ι κ : Type*} [Field K] [AddCommGroup M] [Module K M]
    (C : κ → Module.End K M) (χ : ι → κ → K) (x : ι → M) (hx : ∀ i, x i ≠ 0)
    (hC : ∀ i k, C k (x i) = χ i k • x i) (hχ : Function.Injective χ) :
    LinearIndependent K x := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    have h1 : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hne : χ i ≠ χ a := fun h ↦ ha (hχ h ▸ hi)
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
      have h2 : ∑ i ∈ s, (g i * (χ i k - χ a k)) • x i = 0 := by
        have h3 := congrArg (fun y ↦ C k y - χ a k • y) hg
        simp only [map_sum, map_smul, hC, map_zero, smul_zero, sub_zero, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at h3
        rw [Finset.sum_insert ha, smul_comm, sub_self, zero_add] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_sub, sub_smul, mul_smul, mul_comm (g j) (χ a k), mul_smul]
      exact (mul_eq_zero.1 (ih _ h2 i hi)).resolve_right (sub_ne_zero.2 hk)
    rw [Finset.sum_insert ha, Finset.sum_eq_zero fun i hi ↦ by rw [h1 i hi, zero_smul],
      add_zero] at hg
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (smul_eq_zero.1 hg).resolve_right (hx i)
    · exact h1 i hi

end Kourovka
