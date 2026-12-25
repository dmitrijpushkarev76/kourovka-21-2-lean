import KourovkaLean.TrackE.Spin.QuadSpace
import KourovkaLean.TrackE.Spin.CenterTypes
import KourovkaLean.TrackB.Spin.Quadratic2
import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

/-!
# The forms of type `D` and `²D`: fixed vectors and totally singular subspaces
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin

variable {K : Type} [Field K] {m N : ℕ} {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K}
  {F : Subfield K} {q : ℕ} {τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K} {ε : K}

/-- The relations of type `D`. -/
abbrev CliffD (w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K) : Prop :=
  Cliff w Sum.swap (fun _ ↦ 1)

theorem idxD : Idx (κ := Fin N ⊕ Fin N) Sum.swap (fun _ ↦ (1 : K)) Sum.inl Sum.inr where
  hx := Sum.inl_injective
  hy := Sum.inr_injective
  hxy := fun _ _ ↦ by simp
  hs := fun _ ↦ rfl
  c1 := fun _ ↦ rfl

theorem casesD (k : Fin N ⊕ Fin N) : (∃ i, k = .inl i) ∨ ∃ i, k = .inr i := by
  rcases k with i | i
  exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]

variable (h : Frm F q τ ε) (hw : CliffD w) (e : Fin m)

/-- Type `D`: the `c_i` span a totally singular subspace of dimension `N`. -/
theorem split_singularL (hσ : ∀ k, w k ∈ VF w h) :
    ∃ U : Submodule F (VF w h), Module.finrank F U = N ∧ ∀ u ∈ U, qF h hw e u = 0 := by
  obtain ⟨b, hb⟩ := exists_basis h hw e (fun k ↦ ⟨w k, hσ k⟩)
    fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  let d : Fin N → VF w h := fun i ↦ ⟨w (.inl i), hσ _⟩
  have hli : LinearIndependent F d := by
    have := b.linearIndependent.comp Sum.inl Sum.inl_injective
    convert this using 1
    funext i; exact (hb (.inl i)).symm
  refine ⟨Submodule.span F (Set.range d), by rw [finrank_span_eq_card hli, Fintype.card_fin], ?_⟩
  refine QuadraticMap.isTotallyIsotropic_span_iff.2 ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine Subtype.ext ?_
    rw [qF_apply]
    change (w (.inl i) * w (.inl i)) e e = 0
    rw [sq_zero hw (by simp)]; rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine Subtype.ext ?_
    rw [polF]
    change (w (.inl i) * w (.inl j) + w (.inl j) * w (.inl i)) e e = 0
    rw [rel0 hw (by simp)]; rfl

/-! ## Type `²D` -/

variable (o : Fin N) (hσ : ∀ k, τ (w k) = ε • w (swp o k))

include h hw hσ in
theorem cf_tau {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ VF w h) (k : Fin N ⊕ Fin N) :
    cf w Sum.swap (fun _ ↦ 1) e (swp o k) X = cf w Sum.swap (fun _ ↦ 1) e k X ^ q := by
  have hε : ε ≠ 0 := left_ne_zero_of_mul_eq_one h.eps
  have h1 := expandL hw e hX.1
  have h2 : X = ∑ j, cf w Sum.swap (fun _ ↦ 1) e (swp o j) X ^ q • w j := by
    refine smul_right_injective _ hε ?_
    dsimp only
    rw [← hX.2]
    conv_lhs => rw [h1]
    rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp (swp o)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h.smul, hσ, smul_comm]
    congr 3
    simp [swp]
  conv_lhs => rw [h2, cf_sum hw e]
  simp [swp]

include h hσ in
theorem fix_mem {k : Fin N ⊕ Fin N} (hk : swp o k = k) : w k ∈ VF w h :=
  ⟨wL k, by rw [hσ, hk]⟩

include h hσ in
theorem plane_memL {t : K} (ht : (t ^ q) ^ q = t) :
    t • w (.inr o) + t ^ q • w (.inl o) ∈ VF w h := by
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (wL _)) (Submodule.smul_mem _ _ (wL _)), ?_⟩
  rw [map_add, h.smul, h.smul, hσ, hσ, ht, swp, Equiv.swap_apply_left, Equiv.swap_apply_right,
    smul_comm _ ε, smul_comm _ ε, ← smul_add, add_comm]

include h hσ in
/-- A family of fixed vectors that spans. -/
theorem tw_family {t : K} (ht : (t ^ q) ^ q = t) (ht' : t ^ q ≠ t) :
    ∃ u : Fin N ⊕ Fin N → VF w h, ∀ k, w k ∈ Submodule.span K (Set.range fun k ↦ (u k).1) := by
  classical
  have p1 : (1 : K) • w (.inr o) + (1 : K) • w (.inl o) ∈ VF w h := by
    have := plane_memL h o hσ (t := 1) (by simp)
    rwa [one_pow] at this
  let u : Fin N ⊕ Fin N → VF w h := fun k ↦
    if hk : swp o k = k then ⟨w k, fix_mem h o hσ hk⟩
    else if k = .inl o then ⟨_, p1⟩ else ⟨_, plane_memL h o hσ ht⟩
  refine ⟨u, fun k ↦ ?_⟩
  set S := Submodule.span K (Set.range fun k ↦ (u k).1)
  have m1 : (1 : K) • w (.inr o) + (1 : K) • w (.inl o) ∈ S := by
    refine Submodule.subset_span ⟨.inl o, ?_⟩
    have : swp o (.inl o) ≠ .inl o := by simp [swp]
    simp only [u, dif_neg this, if_true]
  have m2 : t • w (.inr o) + t ^ q • w (.inl o) ∈ S := by
    refine Submodule.subset_span ⟨.inr o, ?_⟩
    have : swp o (.inr o) ≠ .inr o := by simp [swp]
    simp only [u, dif_neg this]
    rw [if_neg (by simp)]
  have hd : t - t ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm ht')
  rcases idx_cases o k with ⟨x, rfl⟩ | rfl | rfl
  · refine Submodule.subset_span ⟨fixIdx o x, ?_⟩
    simp only [u, dif_pos (swp_fixIdx o x)]
  · have e1 : (t - t ^ q) • w (.inl o) = t • ((1 : K) • w (.inr o) + (1 : K) • w (.inl o)) -
        (t • w (.inr o) + t ^ q • w (.inl o)) := by
      simp only [one_smul, smul_add, sub_smul]; abel
    rw [← Submodule.smul_mem_iff _ hd, e1]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ m1) m2
  · have e1 : (t - t ^ q) • w (.inr o) = (t • w (.inr o) + t ^ q • w (.inl o)) -
        t ^ q • ((1 : K) • w (.inr o) + (1 : K) • w (.inl o)) := by
      simp only [one_smul, smul_add, sub_smul]; abel
    rw [← Submodule.smul_mem_iff _ hd, e1]
    exact Submodule.sub_mem _ m2 (Submodule.smul_mem _ _ m1)

/-- The value of the form. -/
theorem qF_formula (X : VF w h) : ((qF h hw e X : F) : K) = ∑ i,
    cf w Sum.swap (fun _ ↦ 1) e (.inl i) X.1 * cf w Sum.swap (fun _ ↦ 1) e (.inr i) X.1 := by
  have h2 := congrFun (congrFun (antiL hw e X.2.1 X.2.1) e) e
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Fintype.sum_sum_type] at h2
  simp only [Sum.swap_inl, Sum.swap_inr, one_mul] at h2
  rw [qF_apply]
  refine mul_left_cancel₀ hw.two ?_
  rw [two_mul, h2, two_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The coefficients at fixed indices. -/
def cF {ι : Type} (r : ι → Fin N ⊕ Fin N) (hr : ∀ i, swp o (r i) = r i) : VF w h →ₗ[F] (ι → F) where
  toFun X i := ⟨cf w Sum.swap (fun _ ↦ 1) e (r i) X.1, by
    have := cf_tau h hw e o hσ X.2 (r i)
    rw [hr] at this
    exact (h.memF _).2 this.symm⟩
  map_add' X Y := by ext i; exact map_add (cf w Sum.swap (fun _ ↦ 1) e (r i)) _ _
  map_smul' a X := by ext i; exact map_smul (cf w Sum.swap (fun _ ↦ 1) e (r i)) (a : K) _

include hσ in
/-- Type `²D`: there is no totally singular subspace of dimension `N`. -/
theorem tw_no_singularL (hq0 : q ≠ 0) [Module.Finite F (VF w h)] (U : Submodule F (VF w h))
    (hU : Module.finrank F U = N) (hs : ∀ u ∈ U, qF h hw e u = 0) : False := by
  classical
  have h0q : (0 : K) ^ q = 0 := zero_pow hq0
  let co := cf w Sum.swap (fun _ ↦ (1 : K)) e
  have last : ∀ X : VF w h, co (.inl o) X.1 = co (.inr o) X.1 ^ q := fun X ↦ by
    have := cf_tau h hw e o hσ X.2 (.inr o)
    rwa [swp, Equiv.swap_apply_right] at this
  let β0 := cF h hw e o hσ (fun i : {i : Fin N // i ≠ o} ↦ .inr i.1) fun i ↦ (swp_of_ne o i.2).2
  let α0 := cF h hw e o hσ (fun i : {i : Fin N // i ≠ o} ↦ .inl i.1) fun i ↦ (swp_of_ne o i.2).1
  let β : U →ₗ[F] _ := β0.comp U.subtype
  let α : LinearMap.ker β →ₗ[F] _ := (α0.comp U.subtype).comp (LinearMap.ker β).subtype
  have hker : ∀ Y : U, β Y = 0 → (∀ i, co (.inr i) Y.1.1 = 0) ∧ co (.inl o) Y.1.1 = 0 := by
    intro Y hY
    have h1 : ∀ i, i ≠ o → co (.inr i) Y.1.1 = 0 := fun i hi ↦
      congrArg (Subtype.val : F → K) (congrFun hY ⟨i, hi⟩)
    have h2 : (0 : K) = ∑ i, co (.inl i) Y.1.1 * co (.inr i) Y.1.1 := by
      rw [← qF_formula h hw e (Y : VF w h), hs Y Y.2]; rfl
    rw [Finset.sum_eq_single o (fun i _ hi ↦ by rw [h1 i hi, mul_zero])
      (fun hh ↦ absurd (Finset.mem_univ _) hh), last] at h2
    have h3 : co (.inr o) Y.1.1 = 0 := by
      rcases mul_eq_zero.1 h2.symm with h4 | h4
      · exact pow_eq_zero_iff hq0 |>.1 h4
      · exact h4
    refine ⟨fun i ↦ ?_, by rw [last, h3, h0q]⟩
    by_cases hi : i = o
    · rw [hi, h3]
    · exact h1 i hi
  have hα : Function.Injective α := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    obtain ⟨h1, h2⟩ := hker Y.1 Y.2
    refine Subtype.ext (Subtype.ext (Subtype.ext
      (cf_ext hw e Y.1.1.2.1 (Submodule.zero_mem _) fun k ↦ ?_)))
    change co k _ = co k 0
    rw [map_zero]
    rcases k with i | i
    · by_cases hi : i = o
      · rw [hi]; exact h2
      · exact congrArg (Subtype.val : F → K) (congrFun hY ⟨i, hi⟩)
    · exact h1 i
  have hdot := dot_le (LinearMap.range β) (LinearMap.range α) (by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ := hker Y.1 Y.2
    have h3 : QuadraticMap.polar (qF h hw e) (X : VF w h) (Y.1 : VF w h) = 0 := by
      rw [QuadraticMap.polar, hs _ (U.add_mem X.2 Y.1.2), hs _ X.2, hs _ Y.1.2]; simp
    have h4 := polF h hw e (X : VF w h) (Y.1 : VF w h)
    rw [h3, antiL hw e (X : VF w h).2.1 (Y.1 : VF w h).2.1,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.sum_sum_type] at h4
    have h4' : (0 : K) = ∑ i, co (.inl i) X.1.1 * (1 * co (.inr i) Y.1.1.1) +
        ∑ i, co (.inr i) X.1.1 * (1 * co (.inl i) Y.1.1.1) := h4
    simp only [h1, one_mul, mul_zero, Finset.sum_const_zero, zero_add] at h4'
    have h5 : ((∑ i, β X i * α Y i : F) : K) = ∑ i : {i : Fin N // i ≠ o},
        co (.inr i.1) X.1.1 * co (.inl i.1) Y.1.1.1 := by
      exact map_sum F.subtype (fun i ↦ β X i * α Y i) Finset.univ
    rw [h5]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ o)) (by simp)
      (fun i ↦ co (.inr i) X.1.1 * co (.inl i) Y.1.1.1)]
    rw [Finset.sum_filter_of_ne]
    · exact h4'.symm
    · rintro i - hi rfl
      exact hi (by rw [h2, mul_zero]))
  have h6 := LinearMap.finrank_range_add_finrank_ker β
  rw [LinearMap.finrank_range_of_inj hα, h6, hU, card_ne] at hdot
  have := o.2
  omega

end Kourovka.Blueprint.TrackE
