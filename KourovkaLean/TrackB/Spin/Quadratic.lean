import KourovkaLean.TrackB.Spin.Center
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The quadratic space of the fixed vectors, characteristic 2

`τ` is a ring endomorphism of the matrix algebra, semilinear for `x ↦ x^q`, that permutes the vectors
`w k`. The vectors fixed by `τ` form a space over `F = {x | x^q = x}`, with the quadratic form
`X ↦ X²`.
-/

namespace Kourovka.Spin

open Matrix

variable {K : Type*} [Field K] [CharP K 2] {N m : ℕ}

theorem expand_L {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} (hw : Fock w) (e : Fin m)
    {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ Submodule.span K (Set.range w)) :
    X = ∑ k, co w e k X • w k := by
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [co_w hw]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum]
    rw [← hx]

theorem mem_vsp_of_L {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} {X : Matrix (Fin m) (Fin m) K}
    (hX : X ∈ Submodule.span K (Set.range w)) : X ∈ vsp w := Submodule.mem_sup_left hX

/-- The square of a vector is a scalar. -/
theorem sq_scalar {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} (hw : Fock w) (e : Fin m)
    {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ Submodule.span K (Set.range w)) :
    X * X = (X * X) e e • 1 := by
  obtain ⟨c, hc⟩ : ∃ c : K, X * X = c • 1 := by
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨0, by rw [hw.sq, zero_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y hx' hy' hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b + ∑ k, co w e k x * co w e k.swap y, ?_⟩
      calc (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by noncomm_ring
        _ = _ := by rw [ha, hb, anti hw e (mem_vsp_of_L hx') (mem_vsp_of_L hy'), add_smul, add_smul]
    | smul a x _ hx =>
      obtain ⟨b, hb⟩ := hx
      exact ⟨a * a * b, by rw [smul_mul_assoc, mul_smul_comm, hb, smul_smul, smul_smul]⟩
  rw [hc]; simp

/-- The data. -/
structure Form (w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K) (F : Subfield K) (q : ℕ)
    (τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K) : Prop where
  memF : ∀ x : K, x ∈ F ↔ x ^ q = x
  smul : ∀ (a : K) X, τ (a • X) = a ^ q • τ X

variable {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} {F : Subfield K} {q : ℕ}
  {τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K}

/-- The fixed vectors. -/
def V0 (w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K) (h : Form w F q τ) :
    Submodule F (Matrix (Fin m) (Fin m) K) where
  carrier := {X | X ∈ Submodule.span K (Set.range w) ∧ τ X = X}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero τ⟩
  add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨Submodule.add_mem _ a1 b1, by rw [map_add, a2, b2]⟩
  smul_mem' := fun a X ⟨h1, h2⟩ ↦ ⟨Submodule.smul_mem _ (a : K) h1, by
    change τ ((a : K) • X) = (a : K) • X
    rw [h.smul, h2, (h.memF _).1 a.2]⟩

theorem mem_V0 {h : Form w F q τ} {X : Matrix (Fin m) (Fin m) K} :
    X ∈ V0 w h ↔ X ∈ Submodule.span K (Set.range w) ∧ τ X = X := Iff.rfl

theorem sq_mem_F (h : Form w F q τ) (hw : Fock w) (e : Fin m) {X : Matrix (Fin m) (Fin m) K}
    (hX : X ∈ V0 w h) : (X * X) e e ∈ F := by
  rw [h.memF]
  have h1 := sq_scalar hw e hX.1
  have h2 := congrArg τ h1
  rw [map_mul, hX.2, h.smul, map_one] at h2
  have h3 := congrFun (congrFun h2 e) e
  simpa using h3.symm

theorem anti_apply (e : Fin m) (X Y : Matrix (Fin m) (Fin m) K) :
    ((X + Y) * (X + Y)) e e - (X * X) e e - (Y * Y) e e = (X * Y + Y * X) e e := by
  have : (X + Y) * (X + Y) = X * X + Y * Y + (X * Y + Y * X) := by noncomm_ring
  rw [this]
  simp only [Matrix.add_apply]; ring

/-- The quadratic form `X ↦ X²`. -/
def qf (h : Form w F q τ) (hw : Fock w) (e : Fin m) : QuadraticForm F (V0 w h) :=
  QuadraticMap.ofPolar (fun X ↦ ⟨(X.1 * X.1) e e, sq_mem_F h hw e X.2⟩)
    (fun a X ↦ by
      refine Subtype.ext ?_
      change (((a : K) • X.1) * ((a : K) • X.1)) e e =
        (a : K) * a * (X.1 * X.1) e e
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]; rfl)
    (fun X Y Z ↦ by
      refine Subtype.ext ?_
      have h1 := anti_apply e (X.1 + Y.1) Z.1
      have h2 := anti_apply e X.1 Z.1
      have h3 := anti_apply e Y.1 Z.1
      calc _ = ((X.1 + Y.1) * Z.1 + Z.1 * (X.1 + Y.1)) e e := h1
        _ = (X.1 * Z.1 + Z.1 * X.1) e e + (Y.1 * Z.1 + Z.1 * Y.1) e e := by
          rw [← Matrix.add_apply]
          refine congrFun (congrFun ?_ e) e
          noncomm_ring
        _ = _ := by rw [← h2, ← h3]; rfl)
    (fun a X Y ↦ by
      refine Subtype.ext ?_
      have h1 := anti_apply e ((a : K) • X.1) Y.1
      have h2 := anti_apply e X.1 Y.1
      calc _ = (((a : K) • X.1) * Y.1 + Y.1 * ((a : K) • X.1)) e e := h1
        _ = (a : K) * (X.1 * Y.1 + Y.1 * X.1) e e := by
          rw [smul_mul_assoc, mul_smul_comm, ← smul_add]; rfl
        _ = _ := by rw [← h2]; rfl)

theorem qf_apply (h : Form w F q τ) (hw : Fock w) (e : Fin m) (X : V0 w h) :
    ((qf h hw e X : F) : K) = (X.1 * X.1) e e := rfl

theorem polar_apply (h : Form w F q τ) (hw : Fock w) (e : Fin m) (X Y : V0 w h) :
    ((QuadraticMap.polar (qf h hw e) X Y : F) : K) =
      (X.1 * Y.1 + Y.1 * X.1) e e := anti_apply e X.1 Y.1

/-- The main construction. -/
theorem embed_O {G : Type*} [Group G] {ι : G →* GL (Fin m) K} (hι : Function.Injective ι)
    (h : Form w F q τ) (hw : Fock w) (e : Fin m)
    (hU : ∀ g k, cj (ι g) (w k) ∈ Submodule.span K (Set.range w))
    (hτ : ∀ g X, τ (cj (ι g) X) = cj (ι g) (τ X))
    (hc : ∀ z ∈ commutator G, (∀ g ∈ commutator G, z * g = g * z) → ∀ k, cj (ι z) (w k) = w k)
    (hspan : Submodule.span K (V0 w h : Set (Matrix (Fin m) (Fin m) K)) =
      Submodule.span K (Set.range w))
    [Module.Finite F (V0 w h)] (hdim : Module.finrank F (V0 w h) = 2 * N) :
    ∃ (f : QuadraticForm F (Fin (2 * N) → F)) (E : (Fin (2 * N) → F) ≃ₗ[F] V0 w h),
      (∀ x, f x = qf h hw e (E x)) ∧ (∀ x, (∀ y, QuadraticMap.polar f x y = 0) → x = 0) ∧
      ∃ j : TauCeti.DerivedCentralQuotient G →*
        ((Fin (2 * N) → F) ≃ₗ[F] (Fin (2 * N) → F)), Function.Injective j ∧
        ∀ g v, f (j g v) = f v := by
  -- the action
  have hL : ∀ g X, X ∈ Submodule.span K (Set.range w) → cj (ι g) X ∈ Submodule.span K (Set.range w) := by
    intro g X hX
    have : Submodule.span K (Set.range w) ≤ (Submodule.span K (Set.range w)).comap (cjL (ι g)) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hU g k
    exact this hX
  have hU2 : ∀ g, Keeps2 w (ι g) := fun g k ↦ mem_vsp_of_L (hU g k)
  let act : G →* Module.End F (V0 w h) :=
    { toFun := fun g ↦
        { toFun := fun X ↦ ⟨cj (ι g) X, hL g X X.2.1, by rw [hτ, X.2.2]⟩
          map_add' := fun X Y ↦ Subtype.ext ((cjL (ι g)).map_add _ _)
          map_smul' := fun a X ↦ Subtype.ext ((cjL (ι g)).map_smul (a : K) _) }
      map_one' := LinearMap.ext fun X ↦ Subtype.ext (by
        change cj (ι 1) X.1 = X
        rw [map_one, cj_one])
      map_mul' := fun g k ↦ LinearMap.ext fun X ↦ Subtype.ext (by
        change cj (ι (g * k)) X.1 = cj (ι g) (cj (ι k) X)
        rw [map_mul, cj_mul]) }
  let act' : G →* (V0 w h ≃ₗ[F] V0 w h) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (V0 w h)).toMonoidHom.comp act.toHomUnits
  have hact : ∀ g (X : V0 w h), (act' g X).1 = cj (ι g) X := fun g X ↦ rfl
  let E : (Fin (2 * N) → F) ≃ₗ[F] V0 w h :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim, Module.finrank_fin_fun])
  let Φ : G →* ((Fin (2 * N) → F) ≃ₗ[F] (Fin (2 * N) → F)) :=
    { toFun := fun g ↦ (E.trans (act' g)).trans E.symm
      map_one' := by ext x : 1; rw [map_one]; simp
      map_mul' := fun g k ↦ by
        refine LinearEquiv.ext fun x ↦ ?_
        rw [map_mul]
        change E.symm (act' g (act' k (E x))) = E.symm (act' g (E (E.symm (act' k (E x)))))
        rw [LinearEquiv.apply_symm_apply] }
  have hΦ : ∀ g x, E (Φ g x) = act' g (E x) := fun g x ↦ by
    change E (E.symm (act' g (E x))) = _
    rw [LinearEquiv.apply_symm_apply]
  -- the kernel
  have hker : ∀ g, Φ g = 1 ↔ ∀ k, cj (ι g) (w k) = w k := by
    intro g
    constructor
    · intro h1
      have h2 : ∀ X ∈ V0 w h, cj (ι g) X = X := by
        intro X hX
        have h3 := hΦ g (E.symm ⟨X, hX⟩)
        rw [h1] at h3
        change E (E.symm ⟨X, hX⟩) = _ at h3
        rw [LinearEquiv.apply_symm_apply] at h3
        exact (hact g ⟨X, hX⟩).symm.trans (congrArg Subtype.val h3).symm
      have h4 : Submodule.span K (V0 w h : Set (Matrix (Fin m) (Fin m) K)) ≤
          LinearMap.eqLocus (cjL (ι g)) LinearMap.id := by
        rw [Submodule.span_le]; exact fun X hX ↦ h2 X hX
      intro k
      rw [hspan] at h4
      exact h4 (Submodule.subset_span ⟨k, rfl⟩)
    · intro h1
      have h4 : Submodule.span K (Set.range w) ≤ LinearMap.eqLocus (cjL (ι g)) LinearMap.id := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h1 k
      refine LinearEquiv.ext fun x ↦ E.injective ?_
      rw [hΦ]
      exact Subtype.ext (h4 (E x).2.1)
  obtain ⟨j, hj, hjΦ⟩ := exists_embedding Φ (fun g hg k ↦ by
      have h1 := (hker g).1 hg
      have h2 : mat w e (ι g) = 1 := by
        ext k l
        rw [mat, Matrix.of_apply, h1 l, co_w hw, Matrix.one_apply]
      obtain ⟨s, hs⟩ := scalar_of_mat_eq_one hw e (hU2 g) h2
      refine hι (Units.ext ?_)
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hs]
      simp) (fun z hz hzc ↦ (hker z).2 (hc z hz hzc))
  refine ⟨(qf h hw e).comp (E : (Fin (2 * N) → F) →ₗ[F] V0 w h), E, fun x ↦ rfl, fun x hx ↦ ?_, j, hj,
    fun g v ↦ ?_⟩
  · -- nondegenerate
    refine E.injective (Subtype.ext ?_)
    rw [map_zero]
    have h1 : ∀ Y ∈ V0 w h, ((E x).1 * Y + Y * (E x).1) e e = 0 := by
      intro Y hY
      have h2 := hx (E.symm ⟨Y, hY⟩)
      have h3 : QuadraticMap.polar (qf h hw e) (E x) (E (E.symm ⟨Y, hY⟩)) = 0 := by
        rw [← h2]
        simp only [QuadraticMap.polar, QuadraticMap.comp_apply, map_add, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply] at h3
      have h4 := polar_apply h hw e (E x) ⟨Y, hY⟩
      rw [h3] at h4
      exact h4.symm
    let ℓ : Matrix (Fin m) (Fin m) K →ₗ[K] K :=
      { toFun := fun Y ↦ ((E x).1 * Y + Y * (E x).1) e e
        map_add' := fun Y Z ↦ by
          simp only [mul_add, add_mul, Matrix.add_apply]; ring
        map_smul' := fun a Y ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    have h2 : Submodule.span K (V0 w h : Set (Matrix (Fin m) (Fin m) K)) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]; exact fun Y hY ↦ h1 Y hY
    rw [hspan] at h2
    have h3 : ∀ k, co w e k (E x).1 = 0 := by
      intro k
      have : ℓ (w k.swap) = 0 := h2 (Submodule.subset_span ⟨_, rfl⟩)
      rw [co_apply, add_comm]; exact this
    have h4 := expand_L hw e (E x).2.1
    simp only [h3, zero_smul, Finset.sum_const_zero] at h4
    exact h4
  · obtain ⟨g', hg'⟩ := hjΦ g
    rw [hg']
    change qf h hw e (E (Φ g' v)) = qf h hw e (E v)
    rw [hΦ]
    refine Subtype.ext ?_
    rw [qf_apply, qf_apply, hact, ← cj_mul_mul, sq_scalar hw e (E v).2.1]
    rw [← cjL_apply, map_smul, cjL_apply, cj_one_mat]

end Kourovka.Spin
