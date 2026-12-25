import KourovkaLean.TrackE.Spin.Cliff
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The quadratic space of the vectors `X` with `τ X = ε X`, and the group of isometries

`τ` is a ring endomorphism of the matrix algebra, semilinear for `x ↦ x^q`, `ε = ±1`. The
quadratic form is `X ↦ X²`.
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin

variable {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}
  {w : κ → Matrix (Fin m) (Fin m) K} {s : κ → κ} {c : κ → K}

/-- The data. -/
structure Frm (F : Subfield K) (q : ℕ) (τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K)
    (ε : K) : Prop where
  memF : ∀ x : K, x ∈ F ↔ x ^ q = x
  smul : ∀ (a : K) X, τ (a • X) = a ^ q • τ X
  eps : ε * ε = 1

variable {F : Subfield K} {q : ℕ} {τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K} {ε : K}

/-- The space over `F`. -/
def VF (w : κ → Matrix (Fin m) (Fin m) K) (h : Frm F q τ ε) :
    Submodule F (Matrix (Fin m) (Fin m) K) where
  carrier := {X | X ∈ Lsp w ∧ τ X = ε • X}
  zero_mem' := ⟨Submodule.zero_mem _, by rw [map_zero, smul_zero]⟩
  add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨Submodule.add_mem _ a1 b1, by rw [map_add, a2, b2, smul_add]⟩
  smul_mem' := fun a X ⟨h1, h2⟩ ↦ ⟨Submodule.smul_mem _ (a : K) h1, by
    change τ ((a : K) • X) = ε • ((a : K) • X)
    rw [h.smul, h2, (h.memF _).1 a.2, smul_comm]⟩

theorem sq_memF (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m) {X : Matrix (Fin m) (Fin m) K}
    (hX : X ∈ VF w h) : (X * X) e e ∈ F := by
  rw [h.memF]
  have h1 := sqL hw e hX.1
  have h2 := congrArg τ h1
  rw [map_mul, hX.2, h.smul, map_one, smul_mul_assoc, mul_smul_comm, smul_smul, h.eps, one_smul] at h2
  have h3 := congrFun (congrFun h2 e) e
  simpa using h3.symm

theorem anti_ap (e : Fin m) (X Y : Matrix (Fin m) (Fin m) K) :
    ((X + Y) * (X + Y)) e e - (X * X) e e - (Y * Y) e e = (X * Y + Y * X) e e := by
  have : (X + Y) * (X + Y) = X * X + Y * Y + (X * Y + Y * X) := by noncomm_ring
  rw [this]
  simp only [Matrix.add_apply]; ring

/-- The quadratic form `X ↦ X²`. -/
def qF (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m) : QuadraticForm F (VF w h) :=
  QuadraticMap.ofPolar (fun X ↦ ⟨(X.1 * X.1) e e, sq_memF h hw e X.2⟩)
    (fun a X ↦ by
      refine Subtype.ext ?_
      change (((a : K) • X.1) * ((a : K) • X.1)) e e = (a : K) * a * (X.1 * X.1) e e
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]; rfl)
    (fun X Y Z ↦ by
      refine Subtype.ext ?_
      have h1 := anti_ap e (X.1 + Y.1) Z.1
      have h2 := anti_ap e X.1 Z.1
      have h3 := anti_ap e Y.1 Z.1
      calc _ = ((X.1 + Y.1) * Z.1 + Z.1 * (X.1 + Y.1)) e e := h1
        _ = (X.1 * Z.1 + Z.1 * X.1) e e + (Y.1 * Z.1 + Z.1 * Y.1) e e := by
          rw [← Matrix.add_apply]
          refine congrFun (congrFun ?_ e) e
          noncomm_ring
        _ = _ := by rw [← h2, ← h3]; rfl)
    (fun a X Y ↦ by
      refine Subtype.ext ?_
      have h1 := anti_ap e ((a : K) • X.1) Y.1
      have h2 := anti_ap e X.1 Y.1
      calc _ = (((a : K) • X.1) * Y.1 + Y.1 * ((a : K) • X.1)) e e := h1
        _ = (a : K) * (X.1 * Y.1 + Y.1 * X.1) e e := by
          rw [smul_mul_assoc, mul_smul_comm, ← smul_add]; rfl
        _ = _ := by rw [← h2]; rfl)

theorem qF_apply (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m) (X : VF w h) :
    ((qF h hw e X : F) : K) = (X.1 * X.1) e e := rfl

theorem polF (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m) (X Y : VF w h) :
    ((QuadraticMap.polar (qF h hw e) X Y : F) : K) = (X.1 * Y.1 + Y.1 * X.1) e e := anti_ap e X.1 Y.1

/-- Fixed vectors that span `L` over `K` are a basis of the space over `F`. -/
theorem exists_basis (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m) (u : κ → VF w h)
    (hu : ∀ k, w k ∈ Submodule.span K (Set.range fun k ↦ (u k).1)) :
    ∃ b : Module.Basis κ F (VF w h), ∀ k, b k = u k := by
  have hli0 : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := cf_sum hw e g k
    rw [hg, map_zero] at this
    exact this.symm
  have hspan : Lsp w = Submodule.span K (Set.range fun k ↦ (u k).1) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩; exact hu k
    · rintro _ ⟨k, rfl⟩; exact (u k).2.1
  have hli : LinearIndependent K fun k ↦ (u k).1 := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan, Lsp]
    exact (finrank_span_eq_card hli0).symm
  have hliF : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 : ∑ k, ((g k : K)) • (u k).1 = 0 := by
      have := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at this
      exact this
    exact Subtype.ext (Fintype.linearIndependent_iff.1 hli (fun k ↦ (g k : K)) h1 k)
  have hε : ε ≠ 0 := left_ne_zero_of_mul_eq_one h.eps
  refine ⟨Module.Basis.mk hliF ?_, fun k ↦ Module.Basis.mk_apply _ _ k⟩
  rintro X -
  have hX := X.2.1
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hX
  obtain ⟨a, ha⟩ := hX
  have h2 : ∑ k, a k ^ q • (u k).1 = ∑ k, a k • (u k).1 := by
    have h3 := congrArg τ ha
    rw [X.2.2, map_sum, ← ha, Finset.smul_sum] at h3
    have h4 : ∑ k, ε • a k ^ q • (u k).1 = ∑ k, ε • a k • (u k).1 := by
      rw [← h3]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [h.smul, (u k).2.2, smul_comm]
    rw [← Finset.smul_sum, ← Finset.smul_sum] at h4
    exact smul_right_injective _ hε h4
  have h5 : ∀ k, a k ∈ F := by
    intro k
    rw [h.memF]
    have h6 : ∑ k, (a k ^ q - a k) • (u k).1 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [h2, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h6 k)
  have h7 : X = ∑ k, (⟨a k, h5 k⟩ : F) • u k := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact ha.symm
  rw [h7]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem qF_nondeg (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m)
    (hspan : ∀ k, w k ∈ Submodule.span K (VF w h : Set (Matrix (Fin m) (Fin m) K))) (X : VF w h)
    (hX : ∀ Y, QuadraticMap.polar (qF h hw e) X Y = 0) : X = 0 := by
  let ℓ : Matrix (Fin m) (Fin m) K →ₗ[K] K :=
    { toFun := fun Y ↦ (X.1 * Y + Y * X.1) e e
      map_add' := fun Y Z ↦ by simp only [mul_add, add_mul, Matrix.add_apply]; ring
      map_smul' := fun a Y ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have h2 : Submodule.span K (VF w h : Set (Matrix (Fin m) (Fin m) K)) ≤ LinearMap.ker ℓ := by
    rw [Submodule.span_le]
    intro Y hY
    have h4 := polF h hw e X ⟨Y, hY⟩
    rw [hX] at h4
    exact h4.symm
  refine Subtype.ext (cf_ext hw e X.2.1 (Submodule.zero_mem _) fun k ↦ ?_)
  have : ℓ (w (s k)) = 0 := h2 (hspan _)
  change _ = cf w s c e k 0
  rw [map_zero, cf_apply, add_comm]
  exact mul_eq_zero_of_right _ this

/-- What has to be proved for `d.Group`, without the type of the form. -/
def Res (Γ : Type) [Group Γ] {F : Type} [Field F] [Invertible (2 : F)] {D : ℕ}
    (Q : QuadraticForm F (Fin D → F)) (hQ : Q.Nondegenerate) : Prop :=
  ∃ (X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)) (π : X →* Γ),
    X ≤ (CliffordAlgebra.spinorNorm Q hQ).ker ∧ Function.Surjective π ∧
    ∀ g : X, π g = 1 →
      (∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) v = v) ∨
      ∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) v = -v

/-- From a group of isometries to the group `X`: the derived group has determinant 1 and trivial
spinor norm. -/
theorem res_of_hom {F : Type} [Field F] [Invertible (2 : F)] {D : ℕ}
    {Q : QuadraticForm F (Fin D → F)} (hQ : Q.Nondegenerate) {G : Type} [Group G]
    (Φ : G →* TauCeti.QuadraticMap.orthogonalGroup Q) (h1 : ∀ g, Φ g = 1 → ∀ h, g * h = h * g)
    (h2 : ∀ g ∈ commutator G, (∀ h ∈ commutator G, g * h = h * g) →
      (∀ v, (Φ g : (Fin D → F) ≃ₗ[F] (Fin D → F)) v = v) ∨
        ∀ v, (Φ g : (Fin D → F) ≃ₗ[F] (Fin D → F)) v = -v) :
    Res (TauCeti.DerivedCentralQuotient G) Q hQ := by
  have habel : ∀ {A : Type} [CommGroup A] (f : TauCeti.QuadraticMap.orthogonalGroup Q →* A),
      ∀ g ∈ commutator G, f (Φ g) = 1 := by
    intro A _ f g hg
    exact MonoidHom.mem_ker.1 ((Abelianization.commutator_subset_ker (f.comp Φ)) hg)
  have hdet : ∀ g ∈ commutator G, LinearEquiv.det (Φ g : (Fin D → F) ≃ₗ[F] (Fin D → F)) = 1 :=
    habel (LinearEquiv.det.comp (TauCeti.QuadraticMap.orthogonalGroup Q).subtype)
  let Ψ : commutator G →* TauCeti.QuadraticMap.specialOrthogonalGroup Q :=
    { toFun := fun g ↦ ⟨Φ g, TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.2
        ⟨(Φ g).2, hdet g g.2⟩⟩
      map_one' := Subtype.ext (by
        change ((Φ ((1 : commutator G) : G)) : (Fin D → F) ≃ₗ[F] (Fin D → F)) = 1
        rw [OneMemClass.coe_one, map_one]; rfl)
      map_mul' := fun a b ↦ Subtype.ext (by
        change ((Φ ((a * b : commutator G) : G)) : (Fin D → F) ≃ₗ[F] (Fin D → F)) = _
        rw [Subgroup.coe_mul, map_mul]; rfl) }
  have hΨ : ∀ g, ((Ψ g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
      (Fin D → F) ≃ₗ[F] (Fin D → F)) = Φ g := fun g ↦ rfl
  have hker : Ψ.rangeRestrict.ker ≤ (QuotientGroup.mk' (Subgroup.center (commutator G))).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    rw [QuotientGroup.ker_mk', Subgroup.mem_center_iff]
    intro k
    have h3 : Φ (g : G) = 1 := by
      refine Subtype.ext ?_
      have := congrArg (fun x : Ψ.range ↦ (x.1.1 : (Fin D → F) ≃ₗ[F] (Fin D → F))) hg
      exact this
    exact Subtype.ext (h1 g h3 k).symm
  let π : Ψ.range →* TauCeti.DerivedCentralQuotient G :=
    MonoidHom.liftOfSurjective Ψ.rangeRestrict Ψ.rangeRestrict_surjective
      ⟨QuotientGroup.mk' (Subgroup.center (commutator G)), hker⟩
  have hπ : ∀ g, π (Ψ.rangeRestrict g) = QuotientGroup.mk g := fun g ↦
    MonoidHom.liftOfRightInverse_comp_apply Ψ.rangeRestrict
      (Function.surjInv Ψ.rangeRestrict_surjective)
      (Function.rightInverse_surjInv Ψ.rangeRestrict_surjective)
      ⟨QuotientGroup.mk' (Subgroup.center (commutator G)), hker⟩ g
  refine ⟨Ψ.range, π, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, CliffordAlgebra.spinorNorm_apply]
    have : QuadraticMap.specialOrthogonalToOrthogonal Q (Ψ g) = Φ g := Subtype.ext rfl
    rw [this]
    exact habel (CliffordAlgebra.orthogonalSpinorNorm Q hQ) g g.2
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨_, hπ g⟩
  · rintro x hx
    obtain ⟨g, rfl⟩ := Ψ.rangeRestrict_surjective x
    rw [hπ, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff] at hx
    exact h2 g g.2 fun k hk ↦ (congrArg Subtype.val (hx ⟨k, hk⟩)).symm

/-- The main construction. -/
theorem link_main [Invertible (2 : F)] {G : Type} [Group G] {ι : G →* GL (Fin m) K}
    (hι : Function.Injective ι) (h : Frm F q τ ε) (hw : Cliff w s c) (e : Fin m)
    (hU : ∀ g, KeepsL w (ι g)) (hτ : ∀ g X, τ (cj (ι g) X) = cj (ι g) (τ X))
    (hc : ∀ z ∈ commutator G, (∀ g ∈ commutator G, z * g = g * z) →
      (∀ k, cj (ι z) (w k) = w k) ∨ ∀ k, cj (ι z) (w k) = -w k)
    (u : κ → VF w h) (hu : ∀ k, w k ∈ Submodule.span K (Set.range fun k ↦ (u k).1)) {D : ℕ}
    (hD : Fintype.card κ = D) :
    ∃ (Q : QuadraticForm F (Fin D → F)) (E : (Fin D → F) ≃ₗ[F] VF w h) (hQ : Q.Nondegenerate),
      (∀ x, Q x = qF h hw e (E x)) ∧ Res (TauCeti.DerivedCentralQuotient G) Q hQ := by
  obtain ⟨b, hb⟩ := exists_basis h hw e u hu
  have hspan : ∀ k, w k ∈ Submodule.span K (VF w h : Set (Matrix (Fin m) (Fin m) K)) := fun k ↦
    Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact (u k).2) (hu k)
  let act : G →* Module.End F (VF w h) :=
    { toFun := fun g ↦
        { toFun := fun X ↦ ⟨cj (ι g) X, (hU g).mem X.2.1, by
            rw [hτ, X.2.2, cj_smul]⟩
          map_add' := fun X Y ↦ Subtype.ext ((cjL (ι g)).map_add _ _)
          map_smul' := fun a X ↦ Subtype.ext ((cjL (ι g)).map_smul (a : K) _) }
      map_one' := LinearMap.ext fun X ↦ Subtype.ext (by
        change cj (ι 1) X.1 = X
        rw [map_one, cj_one])
      map_mul' := fun g k ↦ LinearMap.ext fun X ↦ Subtype.ext (by
        change cj (ι (g * k)) X.1 = cj (ι g) (cj (ι k) X)
        rw [map_mul, cj_mul]) }
  let act' : G →* (VF w h ≃ₗ[F] VF w h) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (VF w h)).toMonoidHom.comp act.toHomUnits
  have hact : ∀ g (X : VF w h), (act' g X).1 = cj (ι g) X := fun g X ↦ rfl
  let E : (Fin D → F) ≃ₗ[F] VF w h := (b.reindex (Fintype.equivFinOfCardEq hD)).equivFun.symm
  let Q : QuadraticForm F (Fin D → F) := (qF h hw e).comp (E : (Fin D → F) →ₗ[F] VF w h)
  have hQE : ∀ x, Q x = qF h hw e (E x) := fun x ↦ rfl
  have hQ : Q.Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      LinearMap.ker_eq_bot']
    intro x hx
    refine E.injective ?_
    rw [map_zero]
    refine qF_nondeg h hw e hspan _ fun Y ↦ ?_
    have h2 : QuadraticMap.polar Q x (E.symm Y) = 0 := congrArg (fun f ↦ f (E.symm Y)) hx
    rw [← h2]
    simp only [QuadraticMap.polar, hQE, map_add, LinearEquiv.apply_symm_apply]
  let Φ0 : G →* ((Fin D → F) ≃ₗ[F] (Fin D → F)) :=
    { toFun := fun g ↦ (E.trans (act' g)).trans E.symm
      map_one' := by ext x : 1; rw [map_one]; simp
      map_mul' := fun g k ↦ by
        refine LinearEquiv.ext fun x ↦ ?_
        rw [map_mul]
        change E.symm (act' g (act' k (E x))) = E.symm (act' g (E (E.symm (act' k (E x)))))
        rw [LinearEquiv.apply_symm_apply] }
  have hΦ : ∀ g x, E (Φ0 g x) = act' g (E x) := fun g x ↦ by
    change E (E.symm (act' g (E x))) = _
    rw [LinearEquiv.apply_symm_apply]
  let Φ : G →* TauCeti.QuadraticMap.orthogonalGroup Q := Φ0.codRestrict _ fun g ↦ by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro x
    rw [hQE, hQE, hΦ]
    refine Subtype.ext ?_
    rw [qF_apply, qF_apply, hact, ← cj_mul_mul, sqL hw e (E x).2.1, cj_smul, cj1]
  refine ⟨Q, E, hQ, hQE, res_of_hom hQ Φ (fun g hg k ↦ ?_) fun z hz hzc ↦ ?_⟩
  · have h1 : ∀ k, cj (ι g) (w k) = w k := by
      have h4 : Submodule.span K (VF w h : Set (Matrix (Fin m) (Fin m) K)) ≤
          LinearMap.eqLocus (cjL (ι g)) LinearMap.id := by
        rw [Submodule.span_le]
        intro X hX
        have h3 := hΦ g (E.symm ⟨X, hX⟩)
        have h5 : Φ0 g = 1 := congrArg Subtype.val hg
        rw [h5] at h3
        change E (E.symm ⟨X, hX⟩) = _ at h3
        rw [LinearEquiv.apply_symm_apply] at h3
        exact (hact g ⟨X, hX⟩).symm.trans (congrArg Subtype.val h3).symm
      exact fun k ↦ h4 (hspan k)
    obtain ⟨a, ha⟩ := scalar_of_fix hw h1
    refine hι (Units.ext ?_)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha]
    simp
  · rcases hc z hz hzc with h1 | h1
    · left
      have h4 : Lsp w ≤ LinearMap.eqLocus (cjL (ι z)) LinearMap.id := by
        rw [Lsp, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h1 k
      intro x
      refine E.injective ?_
      change E (Φ0 z x) = _
      rw [hΦ]
      exact Subtype.ext (h4 (E x).2.1)
    · right
      have h4 : Lsp w ≤ LinearMap.eqLocus (cjL (ι z)) (-LinearMap.id) := by
        rw [Lsp, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h1 k
      intro x
      refine E.injective ?_
      change E (Φ0 z x) = _
      rw [hΦ, map_neg]
      exact Subtype.ext (h4 (E x).2.1)

end Kourovka.Blueprint.TrackE
