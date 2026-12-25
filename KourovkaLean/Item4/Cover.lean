import KourovkaLean.Item4.Statements
import KourovkaLean.Item2.LemmaVII2
import KourovkaLean.Item4.Local
import KourovkaLean.Lib.Symplectic
import Mathlib.GroupTheory.Frattini

/-!
# TEXT L, 2.3 and 2.4: a minimal cover of `T` with a faithful irreducible representation
-/

universe u v w

namespace Kourovka.Item4

open Module
open scoped commutatorElement IsMulCommutative

section general

variable {E : Type*} [Field E]

/-- A homomorphism with commuting values from a perfect group to a monoid is trivial. -/
theorem perfect_trivial {X : Type*} [Group X] (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤)
    {M : Type*} [Monoid M] (f : X →* M) (hf : ∀ x y, f x * f y = f y * f x) (x : X) : f x = 1 := by
  have h1 : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ ≤ f.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, mul_assoc, map_mul, map_mul, hf,
      ← map_mul, ← map_mul, show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one]
  rw [hX] at h1
  exact h1 trivial

/-- Transport of a representation to coordinates. -/
theorem exists_coord {X U : Type*} [Group X] [AddCommGroup U] [Module E U] [FiniteDimensional E U]
    (ρ : X →* Module.End E U) (hirr : Irred ρ) (hne : ∃ x, ρ x ≠ 1) :
    ∃ σ : X →* Module.End E (Fin (finrank E U) → E), Irred σ ∧ (∃ x, σ x ≠ 1) ∧
      ∀ x, σ x = 1 → ρ x = 1 := by
  let e : U ≃ₗ[E] (Fin (finrank E U) → E) := (finBasis E U).equivFun
  let σ : X →* Module.End E (Fin (finrank E U) → E) :=
    (e.conjAlgEquiv E).toMulEquiv.toMonoidHom.comp ρ
  have hσ : ∀ x v, σ x (e v) = e (ρ x v) := fun x v ↦ by
    change (e.conjAlgEquiv E (ρ x)) (e v) = _
    rw [LinearEquiv.conjAlgEquiv_apply]; simp
  have h1 : ∀ x, σ x = 1 → ρ x = 1 := fun x h ↦ by
    refine LinearMap.ext fun v ↦ e.injective ?_
    rw [← hσ, h, one_apply_eq_self, one_apply_eq_self]
  obtain ⟨hnt, hsub⟩ := hirr
  refine ⟨σ, ⟨e.symm.toEquiv.nontrivial, fun W hW ↦ ?_⟩, ?_, h1⟩
  · have h2 := hsub (W.comap e.toLinearMap) fun x v hv ↦ by
      rw [Submodule.mem_comap] at hv ⊢
      have := hW x _ hv
      change σ x (e v) ∈ W at this
      rwa [hσ] at this
    rcases h2 with h2 | h2
    · left
      rw [Submodule.eq_bot_iff] at h2 ⊢
      intro y hy
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [h2 v hy, map_zero]
    · right
      rw [Submodule.eq_top_iff'] at h2 ⊢
      intro y
      obtain ⟨v, rfl⟩ := e.surjective y
      exact h2 v
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, fun h ↦ hx (h1 x h)⟩

/-- A nontrivial representation of a perfect group has a nontrivial irreducible constituent. -/
theorem exists_irred {X : Type*} [Group X] (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) (n : ℕ) :
    ∀ (U : Type w) [AddCommGroup U] [Module E U] [FiniteDimensional E U]
      (ρ : X →* Module.End E U), finrank E U = n → (∃ x, ρ x ≠ 1) →
      ∃ (d : ℕ) (σ : X →* Module.End E (Fin d → E)), d ≤ n ∧ Irred σ ∧ ∃ x, σ x ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U _ _ _ ρ hn hne
  by_cases hirr : Irred ρ
  · obtain ⟨σ, h1, h2, -⟩ := exists_coord ρ hirr hne
    exact ⟨_, σ, hn.le, h1, h2⟩
  have hnt : Nontrivial U := by
    obtain ⟨x, hx⟩ := hne
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hx (LinearMap.ext fun v ↦ Subsingleton.elim _ _)
  simp only [Irred, hnt, true_and, not_forall, not_or] at hirr
  obtain ⟨W, hW, hW0, hW1⟩ := hirr
  have hlt : finrank E W < n := hn ▸ Submodule.finrank_lt hW1
  have hlt' : finrank E (U ⧸ W) < n := by
    have h2 := W.finrank_quotient_add_finrank
    have h3 : 0 < finrank E W := Submodule.one_le_finrank_iff.2 hW0
    omega
  by_cases h1 : ∃ x, subRep ρ W hW x ≠ 1
  · obtain ⟨d, σ, hd, h⟩ := ih _ hlt W (subRep ρ W hW) rfl h1
    exact ⟨d, σ, hd.trans hlt.le, h⟩
  by_cases h2 : ∃ x, quotRep ρ W hW x ≠ 1
  · obtain ⟨d, σ, hd, h⟩ := ih _ hlt' (U ⧸ W) (quotRep ρ W hW) rfl h2
    exact ⟨d, σ, hd.trans hlt'.le, h⟩
  push Not at h1 h2
  obtain ⟨x, hx⟩ := hne
  exact absurd (perfect_trivial hX ρ (fun x y ↦
    commute_of_mem_ker ρ W hW (h1 x) (h2 x) (h1 y) (h2 y)) x) hx

theorem finite_closure_aux {r : ℕ} [NeZero r] {V : Type*} [AddCommGroup V] [Module (ZMod r) V]
    {s : Set V} (hs : s.Finite) : Finite (AddSubgroup.closure s) := by
  let S' : Submodule (ZMod r) V := Submodule.span (ZMod r) s
  have hle : AddSubgroup.closure s ≤ S'.toAddSubgroup :=
    (AddSubgroup.closure_le _).2 Submodule.subset_span
  have h1 : Module.Finite (ZMod r) S' := Module.Finite.span_of_finite (ZMod r) hs
  have h2 : Finite S' := Module.finite_of_finite (ZMod r)
  exact Finite.of_injective (fun x : AddSubgroup.closure s ↦ (⟨x, hle x.property⟩ : S'))
    fun a b h ↦ Subtype.ext (congrArg (fun y : S' ↦ (y : V)) h)

/-- An `r`-group acting on a nonzero space in characteristic `r` fixes a nonzero vector. -/
theorem exists_fixed {r : ℕ} [hr : Fact r.Prime] {E P V : Type*} [Field E] [CharP E r] [Group P]
    [Finite P] (hP : IsPGroup r P) [AddCommGroup V] [Module E V] [Nontrivial V]
    (σ : P →* Module.End E V) : ∃ v : V, v ≠ 0 ∧ ∀ g, σ g v = v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : AddSubgroup V := AddSubgroup.closure (Set.range fun g ↦ σ g v)
  have hrv : ∀ x : V, r • x = 0 := fun x ↦ by
    rw [← Nat.cast_smul_eq_nsmul E, CharP.cast_eq_zero, zero_smul]
  have hS : Finite S := by
    exact @finite_closure_aux r _ V _ (AddCommGroup.zmodModule hrv) _ (Set.finite_range _)
  have hvS : v ∈ S := AddSubgroup.subset_closure ⟨1, by simp⟩
  have hσ : ∀ g, ∀ x ∈ S, σ g x ∈ S := by
    intro g x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨g * q, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact S.neg_mem ha
  let act : MulAction P S :=
    { smul := fun g x ↦ ⟨σ g x, hσ g x x.property⟩
      one_smul := fun x ↦ Subtype.ext (by change σ 1 (x : V) = x; simp)
      mul_smul := fun g q x ↦ Subtype.ext (by
        change σ (g * q) (x : V) = σ g (σ q x); simp) }
  have h2 : r ∣ Nat.card S := by
    have h3 : addOrderOf (⟨v, hvS⟩ : S) = r :=
      addOrderOf_eq_prime (Subtype.ext (hrv v)) fun h0 ↦ hv (congrArg Subtype.val h0)
    have h6 := addOrderOf_dvd_natCard (⟨v, hvS⟩ : S)
    rwa [h3] at h6
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point S h2
    (a := 0) (fun g ↦ Subtype.ext (map_zero (σ g)))
  exact ⟨b, fun h0 ↦ hb0 (Subtype.ext h0.symm), fun g ↦ congrArg Subtype.val (hb g)⟩

end general

/-- `X` is a finite group with a surjection `φ` onto `T` that is not onto on proper subgroups, and
a faithful irreducible representation on `W`. This is the pair `(X̄, W)` of TEXT L, Lemma 2.3. -/
structure Cover {T : Type u} [Group T] {E : Type*} [Field E] {X W : Type*} [Group X]
    [AddCommGroup W] [Module E W] (φ : X →* T) (σ : X →* Module.End E W) : Prop where
  surj : Function.Surjective φ
  faithful : Function.Injective σ
  irred : Irred σ
  min : ∀ Y : Subgroup X, Y.map φ = ⊤ → Y = ⊤

namespace Cover

variable {T : Type u} [Group T] [IsSimpleGroup T] {E : Type*} [Field E] [IsAlgClosed E]
  {X W : Type*} [Group X] [Finite X] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {φ : X →* T} {σ : X →* Module.End E W}

omit [Finite X] [IsAlgClosed E] [FiniteDimensional E W] in
theorem le_ker (h : Cover φ σ) (Y : Subgroup X) [Y.Normal] (hY : Y ≠ ⊤) : Y ≤ φ.ker := by
  have hn : (Y.map φ).Normal := Subgroup.Normal.map inferInstance φ h.surj
  rcases hn.eq_bot_or_eq_top with h1 | h1
  · exact (Subgroup.map_eq_bot_iff _).1 h1
  · exact absurd (h.min Y h1) hY

omit [Finite X] [IsAlgClosed E] [FiniteDimensional E W] in
theorem perfect (h : Cover φ σ) (hT : ∃ x y : T, x * y ≠ y * x) :
    ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
  refine h.min _ ?_
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective φ h.surj,
    commutator_eq_top_of_simple hT]

omit [IsSimpleGroup T] [Finite X] in
theorem schur (h : Cover φ σ) (m : Module.End E W) (hm : ∀ g, σ g * m = m * σ g) :
    ∃ c : E, m = c • 1 := by
  have := h.irred.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue m
  refine ⟨c, ?_⟩
  have h1 : Module.End.eigenspace m c = ⊤ := by
    refine (h.irred.2 _ (fun g x hx ↦ ?_)).resolve_left hc
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h2 := LinearMap.congr_fun (hm g) x
    simp only [mul_apply_eq_comp, hx, map_smul] at h2
    exact h2.symm
  ext x
  exact Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top (x := x))

omit [IsSimpleGroup T] [Finite X] [IsAlgClosed E] [FiniteDimensional E W] in
theorem mem_center_of_scalar (h : Cover φ σ) {g : X} {c : E} (hg : σ g = c • 1) :
    g ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply h.faithful
  rw [map_mul, map_mul, hg]
  simp

omit [IsSimpleGroup T] [IsAlgClosed E] [FiniteDimensional E W] in
theorem nilpotent_ker (h : Cover φ σ) : Group.IsNilpotent φ.ker := by
  have h1 : φ.ker ≤ frattini X := by
    refine le_iInf₂ fun M hM ↦ ?_
    by_contra h2
    have h3 : M ⊔ φ.ker = ⊤ := hM.2 _ (left_lt_sup.2 h2)
    refine hM.1 (h.min M ?_)
    have h4 := congrArg (Subgroup.map φ) h3
    rwa [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).2 le_rfl, sup_bot_eq,
      Subgroup.map_top_of_surjective φ h.surj] at h4
  have := frattini_nilpotent (G := X)
  exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h1)

omit [IsSimpleGroup T] [IsAlgClosed E] [FiniteDimensional E W] in
/-- `O_p(X) = 1` in characteristic `p`. -/
theorem no_normal_pGroup (h : Cover φ σ) {p : ℕ} [Fact p.Prime] [CharP E p] (Q : Subgroup X)
    [Q.Normal] (hQ : IsPGroup p Q) : Q = ⊥ := by
  have := h.irred.1
  obtain ⟨v, hv, hfix⟩ := exists_fixed (E := E) hQ (σ.comp Q.subtype)
  let U : Submodule E W :=
    { carrier := {x | ∀ q : Q, σ q x = x}
      add_mem' := fun {a b} ha hb q ↦ by rw [map_add, ha q, hb q]
      zero_mem' := fun q ↦ map_zero _
      smul_mem' := fun c a ha q ↦ by rw [map_smul, ha q] }
  have hU : U = ⊤ := by
    refine (h.irred.2 U fun g x hx q ↦ ?_).resolve_left fun h0 ↦ hv ?_
    · have h1 := hx ⟨g⁻¹ * q * g⁻¹⁻¹, ‹Q.Normal›.conj_mem q q.property g⁻¹⟩
      calc σ q (σ g x) = σ g (σ (g⁻¹ * q * g⁻¹⁻¹) x) := by
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
            congr 2; group
        _ = σ g x := by rw [h1]
    · have h1 : v ∈ U := hfix
      rwa [h0, Submodule.mem_bot] at h1
  refine (Subgroup.eq_bot_iff_forall _).2 fun q hq ↦ h.faithful ?_
  rw [map_one]
  refine LinearMap.ext fun x ↦ ?_
  have h1 : x ∈ U := hU ▸ Submodule.mem_top
  rw [one_apply_eq_self]
  exact h1 ⟨q, hq⟩

omit [IsSimpleGroup T] [IsAlgClosed E] [FiniteDimensional E W] in
/-- The subgroup `Q` of the proof of 2.4: "minimal among normal subgroups of X̄ contained in
O_r(N̄) and not contained in Z(X̄)". -/
theorem exists_minimal_noncentral (h : Cover φ σ) (hN : ¬ φ.ker ≤ Subgroup.center X) :
    ∃ (r : ℕ) (Q : Subgroup X), r.Prime ∧ Q.Normal ∧ IsPGroup r Q ∧ ¬ Q ≤ Subgroup.center X ∧
      ∀ R : Subgroup X, R.Normal → R < Q → R ≤ Subgroup.center X := by
  classical
  have hex : ∃ n, ∃ Q : Subgroup X, Nat.card Q = n ∧ Q.Normal ∧ Q ≤ φ.ker ∧
      ¬ Q ≤ Subgroup.center X := ⟨_, φ.ker, rfl, inferInstance, le_rfl, hN⟩
  obtain ⟨Q, hQn, hQ, hQk, hQc⟩ := Nat.find_spec hex
  have hmin : ∀ R : Subgroup X, R.Normal → R < Q → R ≤ Subgroup.center X := by
    intro R hR hRQ
    by_contra hRc
    have h1 := Nat.find_min' hex ⟨R, rfl, hR, hRQ.le.trans hQk, hRc⟩
    have h2 : Nat.card R < Nat.card Q := Set.Finite.card_lt_card (Set.toFinite _) hRQ
    omega
  have := h.nilpotent_ker
  have hQnil : Group.IsNilpotent Q :=
    Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hQk)
  by_contra hno
  push Not at hno
  -- then every Sylow subgroup of `Q` is central, so `Q` is central
  have hsyl : ∀ r : ℕ, r.Prime → ∀ k, r ^ k ∣ Nat.card Q →
      r ^ k ∣ Nat.card ((Subgroup.center X).subgroupOf Q) := by
    intro r hr k hk
    have := Fact.mk hr
    obtain ⟨P⟩ : Nonempty (Sylow r Q) := inferInstance
    have hPn : (P : Subgroup Q).Normal := inferInstance
    have hPc : (P : Subgroup Q).Characteristic := P.characteristic_of_normal hPn
    have h1 : (P : Subgroup Q).map Q.subtype ≤ Subgroup.center X := by
      rcases eq_or_lt_of_le (Subgroup.map_subtype_le (P : Subgroup Q)) with h2 | h2
      · obtain ⟨R, hR, hRQ, hRc⟩ := hno r Q hr hQ (h2 ▸ P.isPGroup.map _) hQc
        exact absurd (hmin R hR hRQ) hRc
      · exact hmin _ inferInstance h2
    refine (P.pow_dvd_card_of_pow_dvd_card hk).trans (Subgroup.card_dvd_of_le fun x hx ↦ ?_)
    exact Subgroup.mem_subgroupOf.2 (h1 ⟨x, hx, rfl⟩)
  have h1 : Nat.card Q ∣ Nat.card ((Subgroup.center X).subgroupOf Q) :=
    (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun r k hr hk ↦ hsyl r hr k hk
  have h2 : (Subgroup.center X).subgroupOf Q = ⊤ :=
    Subgroup.eq_top_of_le_card _ (Nat.le_of_dvd Nat.card_pos h1)
  exact hQc (Subgroup.subgroupOf_eq_top.1 h2)

/-- `T` gets an irreducible projective representation from a linear representation of a group
over `T` in which the kernel acts by scalars. -/
theorem _root_.Kourovka.Item4.hasIrredProjRep_of {p : ℕ} [Fact p.Prime] {T : Type u} [Group T]
    [IsSimpleGroup T] (hT : ∃ x y : T, x * y ≠ y * x) {X : Type*} [Group X] (φ : X →* T)
    (hφ : Function.Surjective φ) {d : ℕ} (σ : X →* Module.End (Fbar p) (Fin d → Fbar p))
    (hirr : Irred σ) (hker : ∀ x, φ x = 1 → ∃ c : Fbar p, σ x = c • 1)
    (hσ : ∀ x, σ x = 1 → φ x = 1) : HasIrredProjRep p T d := by
  let g : X →* GL (Fin d) (Fbar p) :=
    ((LinearMap.toMatrixAlgEquiv' (R := Fbar p) (n := Fin d)).toMulEquiv.toMonoidHom.comp
      σ).toHomUnits
  have hg : ∀ x v, (g x : Matrix (Fin d) (Fin d) (Fbar p)).mulVec v = σ x v := fun x v ↦ by
    change (LinearMap.toMatrixAlgEquiv' (σ x)).mulVec v = _
    exact LinearMap.toMatrix'_mulVec (σ x) v
  have hgs : ∀ x, g x ∈ Subgroup.center (GL (Fin d) (Fbar p)) ↔ ∃ c : Fbar p, σ x = c • 1 := by
    intro x
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
      rw [← hg, ← hc]
      simp [Matrix.GeneralLinearGroup.scalar]
    · rintro ⟨c, hc⟩
      have hd := hirr.1
      have hc0 : c ≠ 0 := by
        rintro rfl
        obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → Fbar p)
        have h1 : σ x⁻¹ (σ x v) = v := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rw [hc] at h1
        exact hv (by simpa using h1.symm)
      refine ⟨Units.mk0 c hc0, Units.ext (Matrix.mulVec_injective ?_)⟩
      funext v
      rw [hg, hc]
      simp [Matrix.GeneralLinearGroup.scalar]
  let θ' : X →* Matrix.ProjGenLinGroup (Fin d) (Fbar p) := Matrix.ProjGenLinGroup.mk.comp g
  have hθ' : φ.ker ≤ θ'.ker := fun x hx ↦
    Matrix.ProjGenLinGroup.mk_eq_one.2 ((hgs x).2 (hker x hx))
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let θ : T →* Matrix.ProjGenLinGroup (Fin d) (Fbar p) :=
    (QuotientGroup.lift φ.ker θ' hθ').comp e.symm.toMonoidHom
  have hθ : ∀ x, θ (φ x) = Matrix.ProjGenLinGroup.mk (g x) := by
    intro x
    have h1 : e.symm (φ x) = QuotientGroup.mk x := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change QuotientGroup.lift φ.ker θ' hθ' (e.symm (φ x)) = _
    rw [h1]; rfl
  have hd : 0 < d := by
    have := hirr.1
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd this (not_nontrivial_iff_subsingleton.2 inferInstance)
    · exact h
  refine ⟨θ, ?_, hd, fun U hU ↦ hirr.2 U fun x v hv ↦ ?_⟩
  · -- otherwise all of `X` acts by scalars and `T` is abelian
    by_contra h1
    push Not at h1
    obtain ⟨a, b, hab⟩ := hT
    obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    refine hab ?_
    have hs : ∀ x, ∃ c : Fbar p, σ x = c • 1 := fun x ↦
      (hgs x).1 (Matrix.ProjGenLinGroup.mk_eq_one.1 ((hθ x).symm.trans (h1 _)))
    obtain ⟨c, hc⟩ := hs x
    have h2 : σ (x * y * (y * x)⁻¹) = 1 := by
      have h3 : σ (x * y) = σ (y * x) := by
        rw [map_mul, map_mul, hc]; simp
      rw [map_mul, h3, ← map_mul, mul_inv_cancel, map_one]
    have h3 := hσ _ h2
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h3
    exact h3
  · have h1 := hU (φ x) (g x) (hθ x).symm v hv
    rwa [hg] at h1

end Cover

end Kourovka.Item4
