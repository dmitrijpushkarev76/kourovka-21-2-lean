import KourovkaLean.Item4.Cover
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# TEXT L, Proposition 2.4: the two cases for `Q`
-/

universe u v w

namespace Kourovka.Item4

open Module
open scoped commutatorElement IsMulCommutative

namespace Cover

section abelian

variable {T : Type u} [Group T] [IsSimpleGroup T] {p : ℕ} [Fact p.Prime]
  {X : Type} {W : Type*} [Group X] [Finite X] [AddCommGroup W] [Module (Fbar p) W]
  [FiniteDimensional (Fbar p) W] {φ : X →* T} {σ : X →* Module.End (Fbar p) W}

/-- "Case Q abelian": the second alternative of (A). -/
theorem permRep_of_abelian (h : Cover φ σ) (hT : ∃ x y : T, x * y ≠ y * x) (Q : Subgroup X)
    [Q.Normal] (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) (hQc : ¬ Q ≤ Subgroup.center X) {D : ℕ}
    (hD : finrank (Fbar p) W ≤ D) : PermRep p T D := by
  classical
  have := h.irred.1
  -- a weight `χ` of `Q` and its stabilizer `A`
  obtain ⟨χ, v, hv, hχ⟩ := exists_common_eigenvector (fun a : Q ↦ σ a) fun a b ↦ by
    rw [← map_mul, ← map_mul, hQ a a.property b b.property]
  let A : Subgroup X :=
    { carrier := {x | ∀ a : Q, χ (MulAut.conjNormal x⁻¹ a) = χ a}
      one_mem' := fun a ↦ by simp
      mul_mem' := fun {x y} hx hy a ↦ by
        rw [mul_inv_rev, map_mul, MulAut.mul_apply, hy, hx]
      inv_mem' := fun {x} hx a ↦ by
        have h1 := hx (MulAut.conjNormal x a)
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at h1
        rw [inv_inv, h1] }
  have hconj : ∀ (g : X) (a : Q) (x : W), σ a (σ g x) = σ g (σ (MulAut.conjNormal g⁻¹ a : Q) x) := by
    intro g a x
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    simp [mul_assoc]
  have hA : A ≠ ⊤ := by
    intro hA
    let U : Submodule (Fbar p) W := ⨅ a : Q, Module.End.eigenspace (σ a) (χ a)
    have hUm : ∀ x, x ∈ U ↔ ∀ a : Q, σ a x = χ a • x := fun x ↦ by
      simp [U, Submodule.mem_iInf]
    have hU : U = ⊤ := by
      refine (h.irred.2 U fun g x hx ↦ ?_).resolve_left fun h0 ↦ hv ?_
      · rw [hUm] at hx ⊢
        intro a
        have h1 : g ∈ A := hA ▸ Subgroup.mem_top g
        rw [hconj, hx, map_smul, h1 a]
      · have h1 := (hUm v).2 hχ
        rwa [h0, Submodule.mem_bot] at h1
    refine hQc fun a ha ↦ h.mem_center_of_scalar (c := χ ⟨a, ha⟩) (LinearMap.ext fun x ↦ ?_)
    exact (hUm x).1 (hU ▸ Submodule.mem_top) ⟨a, ha⟩
  -- `|X : A| ≤ dim W`: conjugate weights are distinct
  have hinj : ∀ g x, σ g x = 0 → x = 0 := by
    intro g x hx
    have : σ g⁻¹ (σ g x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← this, hx, map_zero]
  have hAi : A.index ≤ finrank (Fbar p) W := by
    have hli := linearIndependent_of_eigen (ι := X ⧸ A) (fun a : Q ↦ σ a)
      (fun q a ↦ χ (MulAut.conjNormal (Quotient.out q)⁻¹ a)) (fun q ↦ σ (Quotient.out q) v)
      (fun q h0 ↦ hv (hinj _ _ h0)) (fun q a ↦ by rw [hconj, hχ, map_smul]) (fun q q' hqq ↦ by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        refine QuotientGroup.eq.2 fun a ↦ ?_
        have h1 := congrFun hqq (MulAut.conjNormal (Quotient.out q) a)
        simp only at h1
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at h1
        rw [h1, ← MulAut.mul_apply, ← map_mul, mul_inv_rev, inv_inv])
    have := Fintype.ofFinite (X ⧸ A)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact hli.fintype_card_le_finrank
  -- `T` acts on the cosets of `M = φ(A)`
  let M := A.map φ
  have hM : M ≠ ⊤ := fun h1 ↦ hA (h.min A h1)
  have hTfin : Finite T := Finite.of_surjective φ h.surj
  have hMi : M.index ≤ D :=
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero A.index_ne_zero_of_finite)
      (Subgroup.index_map_dvd A h.surj)).trans hAi).trans hD
  have hM2 : 2 ≤ M.index := by
    have h1 : M.index ≠ 0 := M.index_ne_zero_of_finite
    have h2 : M.index ≠ 1 := fun h2 ↦ hM (Subgroup.index_eq_one.1 h2)
    omega
  have := Fintype.ofFinite (T ⧸ M)
  have hcard : Fintype.card (T ⧸ M) = M.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  let e : T ⧸ M ≃ Fin M.index := Fintype.equivFinOfCardEq hcard
  let π : T →* Equiv.Perm (T ⧸ M) := MulAction.toPermHom T (T ⧸ M)
  have hπ : Function.Injective π := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine ((inferInstance : π.ker.Normal).eq_bot_or_eq_top).resolve_right fun h1 ↦ hM ?_
    rw [Subgroup.eq_top_iff']
    intro t
    have h2 : π t = 1 := MonoidHom.mem_ker.1 (h1 ▸ Subgroup.mem_top t)
    have h3 : t • ((1 : T) : T ⧸ M) = ((1 : T) : T ⧸ M) :=
      congrArg (fun f : Equiv.Perm (T ⧸ M) ↦ f ((1 : T) : T ⧸ M)) h2
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one, mul_one] at h3
    simpa using M.inv_mem h3
  have hTperf := commutator_eq_top_of_simple hT
  refine ⟨M.index, hM2, hMi, ⟨(e.permCongrHom.toMonoidHom).comp π,
    e.permCongrHom.injective.comp hπ, fun i j ↦ ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := MulAction.exists_smul_eq T (e.symm i) (e.symm j)
    refine ⟨t, ?_⟩
    change e (t • e.symm i) = j
    rw [ht, Equiv.apply_symm_apply]
  -- the permutation module modulo constants
  let P : T →* Module.End (Fbar p) (T ⧸ M → Fbar p) :=
    { toFun := fun g ↦ LinearMap.funLeft (Fbar p) (Fbar p) (fun q ↦ g⁻¹ • q)
      map_one' := by ext; simp
      map_mul' := fun g g' ↦ by ext; simp [mul_smul] }
  have hP : ∀ g f q, P g f q = f (g⁻¹ • q) := fun _ _ _ ↦ rfl
  let C : Submodule (Fbar p) (T ⧸ M → Fbar p) := Submodule.span (Fbar p) {fun _ ↦ 1}
  have hC1 : ∀ g, ∀ f ∈ C, P g f = f := by
    intro g f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    funext q
    rw [hP]; rfl
  have hCinv : ∀ g, ∀ f ∈ C, P g f ∈ C := fun g f hf ↦ by rw [hC1 g f hf]; exact hf
  have hCdim : finrank (Fbar p) C = 1 := by
    refine finrank_span_singleton fun h0 ↦ ?_
    exact one_ne_zero (congrFun h0 ((1 : T) : T ⧸ M))
  have hUdim : finrank (Fbar p) ((T ⧸ M → Fbar p) ⧸ C) = M.index - 1 := by
    have h1 := C.finrank_quotient_add_finrank
    rw [hCdim, finrank_fintype_fun_eq_card, hcard] at h1
    omega
  have hne : ∃ t, quotRep P C hCinv t ≠ 1 := by
    by_contra h1
    push Not at h1
    have h2 : ∀ t, subRep P C hCinv t = 1 := fun t ↦
      LinearMap.ext fun f ↦ Subtype.ext (hC1 t f f.property)
    have h3 : ∀ t, P t = 1 := perfect_trivial hTperf P fun x y ↦
      commute_of_mem_ker P C hCinv (h2 x) (h1 x) (h2 y) (h1 y)
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    refine ht (hπ (Equiv.ext fun q ↦ ?_))
    rw [map_one]
    change t • q = q
    by_contra h4
    have h5 := congrFun (LinearMap.congr_fun (h3 t) (Pi.single q 1)) (t • q)
    rw [hP, inv_smul_smul, Pi.single_eq_same, one_apply_eq_self, Pi.single_eq_of_ne h4] at h5
    exact one_ne_zero h5
  obtain ⟨d, ρ, hd, hirr, hρ⟩ := exists_irred hTperf _ _ (quotRep P C hCinv) hUdim hne
  exact ⟨d, ρ, hd, hirr, hρ⟩

end abelian

end Cover

/-! ### The symplectic representation -/

/-- A group acting on a nondegenerate alternating space over a finite field, preserving the form,
maps to the group of symplectic matrices. -/
theorem exists_symplectic_hom {K V X : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group X] (ω : V →ₗ[K] V →ₗ[K] K) (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) (ρ : X →* Module.End K V)
    (hρ : ∀ x u v, ω (ρ x u) (ρ x v) = ω u v) :
    ∃ (m : ℕ) (Θ : X →* Matrix.symplecticGroup (Fin m) K), finrank K V = 2 * m ∧
      ∀ x, Θ x = 1 → ρ x = 1 := by
  classical
  obtain ⟨m, hm, hc⟩ := card_sys _ V ω halt hnd rfl
  have h0 := sysCount_pos (Finite.one_lt_card (α := K)) m
  rw [← hc] at h0
  obtain ⟨⟨⟨e, f⟩, hs⟩⟩ := (Nat.card_pos_iff.1 h0).1
  let b : Fin m ⊕ Fin m → V := Sum.elim e f
  have hb : ∀ x y, ω (b x) (b y) = Matrix.J (Fin m) K x y := by
    intro x y
    rcases x with i | i <;> rcases y with j | j <;>
      obtain ⟨j1, j2, j3, j4⟩ := J_entries (K := K) i j
    · rw [j1]; exact (hs i j).1
    · rw [j4, alt_symm halt]
      have := (hs j i).2.2
      simp only [eq_comm (a := i)]
      exact congrArg Neg.neg this
    · rw [j3]; exact (hs i j).2.2
    · rw [j2]; exact (hs i j).2.1
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ y, ∑ x, g x * Matrix.J (Fin m) K x y = 0 := by
      intro y
      have h2 := congrArg (fun v ↦ ω v (b y)) hg
      simpa [hb] using h2
    have h2 : Matrix.vecMul g (Matrix.J (Fin m) K) = 0 := funext h1
    have h3 := congrArg (fun v ↦ Matrix.vecMul v (Matrix.J (Fin m) K)) h2
    simp only [Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one,
      Matrix.zero_vecMul, neg_eq_zero] at h3
    exact fun i ↦ congrFun h3 i
  have hcard : Fintype.card (Fin m ⊕ Fin m) = finrank K V := by
    rw [hm]; simp; ring
  let B : Basis (Fin m ⊕ Fin m) K V := basisOfLinearIndependentOfCardEqFinrank' b hli hcard
  have hB : ∀ x, B x = b x := fun x ↦ by simp [B]
  -- the matrix of `ρ x` is symplectic
  have hmem : ∀ x, LinearMap.toMatrix B B (ρ x) ∈ Matrix.symplecticGroup (Fin m) K := by
    intro x
    rw [← SymplecticGroup.transpose_mem_iff, SymplecticGroup.mem_iff, Matrix.transpose_transpose]
    ext i j
    have h1 : ∀ i, ρ x (b i) = ∑ k, LinearMap.toMatrix B B (ρ x) k i • b k := by
      intro i
      have := B.sum_repr (ρ x (B i))
      simp only [hB] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.toMatrix_apply, hB]
    have h2 := hρ x (b i) (b j)
    rw [h1 i, h1 j, hb] at h2
    rw [← h2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hb, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  let Θ : X →* Matrix.symplecticGroup (Fin m) K :=
    { toFun := fun x ↦ ⟨LinearMap.toMatrix B B (ρ x), hmem x⟩
      map_one' := Subtype.ext (by
        change LinearMap.toMatrix B B (ρ 1) = 1
        rw [map_one]; exact LinearMap.toMatrix_one B)
      map_mul' := fun x y ↦ Subtype.ext (by
        change LinearMap.toMatrix B B (ρ (x * y)) = _
        rw [map_mul]; exact LinearMap.toMatrix_mul B _ _) }
  refine ⟨m, Θ, hm, fun x hx ↦ (LinearMap.toMatrix B B).injective ?_⟩
  have h1 : LinearMap.toMatrix B B (ρ x) = 1 := congrArg Subtype.val hx
  rw [h1]; exact (LinearMap.toMatrix_one B).symm

end Kourovka.Item4
