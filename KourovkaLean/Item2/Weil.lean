import KourovkaLean.Item2.Reps
import Mathlib.Algebra.Central.End
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A projective representation of small degree attached to an alternating form

`A` is a finite abelian group of odd order with a nondegenerate alternating pairing `γ` into `Fˣ`,
`F` algebraically closed of characteristic 2. A group `H` acting on `A` and preserving `γ` acts
projectively on a space `X` with `(dim X)² = |A|`, and preserves a subspace `0 ≠ X₀ ≠ X`, namely
the fixed space of an operator `J` with `J W(u) J⁻¹ = W(u⁻¹)`.

This replaces the explicit Weil representation in step 6 of the source.
-/

namespace Kourovka

open Module

/-- A minimal nonzero subspace invariant under a family of operators. -/
theorem exists_min_invariant {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] (S : ι → End F V) :
    ∃ X : Submodule F V, X ≠ ⊥ ∧ (∀ i, ∀ x ∈ X, S i x ∈ X) ∧
      ∀ Y ≤ X, Y ≠ ⊥ → (∀ i, ∀ x ∈ Y, S i x ∈ Y) → Y = X := by
  obtain ⟨X, ⟨h1, h2⟩, h3⟩ := wellFounded_lt.has_min
    {X : Submodule F V | X ≠ ⊥ ∧ ∀ i, ∀ x ∈ X, S i x ∈ X} ⟨⊤, top_ne_bot, by simp⟩
  exact ⟨X, h1, h2, fun Y hY h4 h5 ↦ eq_of_le_of_not_lt hY (h3 Y ⟨h4, h5⟩)⟩

section

variable {F : Type} [Field F] {A : Type} [CommGroup A] (γ : A →* A →* Fˣ)

/-- `(W(u) f)(x) = γ(x, u) f(xu)`. -/
def bigW (u : A) : End F (A → F) where
  toFun f x := (γ x u : F) * f (x * u)
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

theorem bigW_mul (u v : A) : bigW γ u * bigW γ v = (γ u v : F) • bigW γ (u * v) := by
  ext f x
  simp only [bigW, mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, map_mul, mul_apply, Units.val_mul, mul_assoc]
  ring

theorem bigW_one : bigW γ 1 = 1 := by
  ext f x
  simp [bigW]

/-- Operators `w u`, `u ∈ A`, that multiply like `W` and form a basis of `End X`. -/
structure WeilModule (X : Type) [AddCommGroup X] [Module F X] (w : A → End F X) : Prop where
  one : w 1 = 1
  mul : ∀ u v, w u * w v = (γ u v : F) • w (u * v)
  li : LinearIndependent F w
  span : Submodule.span F (Set.range w) = ⊤

variable {γ} (halt : ∀ u, γ u u = 1) (hodd : Odd (Nat.card A))
  (hnd : ∀ v, (∀ u, γ u v = 1) → v = 1)

include halt in
theorem gamma_symm (u v : A) : γ u v * γ v u = 1 := by
  have := halt (u * v)
  simpa [halt, mul_comm] using this

include hodd hnd in
theorem gamma_sq_injective [Finite A] {v v' : A} (h : ∀ u, γ u v ^ 2 = γ u v' ^ 2) : v = v' := by
  rw [← mul_inv_eq_one]
  refine hnd _ fun u ↦ ?_
  have h1 : γ u (v * v'⁻¹) ^ 2 = 1 := by
    rw [map_mul, map_inv, mul_pow, h u, inv_pow, mul_inv_cancel]
  have h2 : γ u (v * v'⁻¹) ^ Nat.card A = 1 := by
    rw [← map_pow, pow_card_eq_one', map_one]
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hodd)] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

include halt hodd hnd in
theorem exists_weilModule [Finite A] [IsAlgClosed F] :
    ∃ (X : Submodule F (A → F)) (w : A → End F X), Nontrivial X ∧ WeilModule γ X w := by
  obtain ⟨X, hX, hinv, hmin⟩ := exists_min_invariant (bigW γ)
  let w : A → End F X := fun u ↦ (bigW γ u).restrict (hinv u)
  have hXn : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX
  have w1 : w 1 = 1 := by
    ext x : 2
    simp [w, bigW_one]
  have wm : ∀ u v, w u * w v = (γ u v : F) • w (u * v) := by
    intro u v
    ext x : 2
    exact LinearMap.congr_fun (bigW_mul γ u v) x
  have winv : ∀ u, w u * w u⁻¹ = 1 := by
    intro u
    rw [wm, mul_inv_cancel, w1, map_inv, halt, inv_one, Units.val_one, one_smul]
  refine ⟨X, w, hXn, w1, wm, ?_, ?_⟩
  · -- conjugation by `w k` multiplies `w v` by `γ(k, v)²`
    refine linearIndependent_of_eigen (κ := A)
      (fun k ↦ (LinearMap.mulLeft F (w k)) ∘ₗ (LinearMap.mulRight F (w k⁻¹)))
      (fun v k ↦ ((γ k v ^ 2 : Fˣ) : F)) w (fun u h ↦ ?_) (fun v k ↦ ?_) (fun v v' h ↦ ?_)
    · have := winv u
      rw [h, zero_mul] at this
      exact zero_ne_one this
    · have h1 : γ v k = (γ k v)⁻¹ := eq_inv_of_mul_eq_one_right (gamma_symm halt k v)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [wm, mul_smul_comm, wm, smul_smul, ← Units.val_mul]
      congr 2
      · simp [halt, h1, sq]
      · rw [mul_left_comm, mul_inv_cancel, mul_one]
    · exact gamma_sq_injective hodd hnd fun u ↦ Units.ext (congrFun h u)
  · let B := Algebra.adjoin F (Set.range w)
    have hs : IsSimpleModule B X := by
      refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun Y ↦ ?_ } }
      by_cases hY : Y = ⊥
      · exact .inl hY
      right
      let Y' : Submodule F (A → F) := (Y.restrictScalars F).map X.subtype
      have h1 : Y' = X := by
        refine hmin Y' (Submodule.map_subtype_le _ _) (fun h ↦ hY ?_) ?_
        · refine (Submodule.eq_bot_iff _).2 fun y hy ↦ X.subtype_injective ?_
          have : X.subtype y ∈ Y' := ⟨y, hy, rfl⟩
          rw [h, Submodule.mem_bot] at this
          rw [this, map_zero]
        · rintro u _ ⟨y, hy, rfl⟩
          exact ⟨w u y, Y.smul_mem (⟨w u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ : B) hy, rfl⟩
      rw [eq_top_iff]
      intro x _
      have h2 : (x : A → F) ∈ Y' := by rw [h1]; exact x.property
      obtain ⟨y, hy, hyx⟩ := h2
      rwa [← X.subtype_injective hyx]
    have hB := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := B) (V := X) F
    have hle : ∀ m ∈ B, m ∈ Submodule.span F (Set.range w) := by
      intro m hm
      induction hm using Algebra.adjoin_induction with
      | mem x hx => exact Submodule.subset_span hx
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, ← w1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | mul x y hx' hy' hx hy =>
        clear hx' hy'
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u, rfl⟩ := hx
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨v, rfl⟩ := hy
            rw [wm]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
          | zero => simp
          | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
          | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
        | zero => simp
        | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
    rw [eq_top_iff]
    intro m _
    obtain ⟨b, rfl⟩ := hB m
    exact hle _ b.property

namespace WeilModule

variable {X : Type} [AddCommGroup X] [Module F X] {w : A → End F X}

theorem finrank_sq [Finite A] [FiniteDimensional F X] (hw : WeilModule γ X w) :
    finrank F X * finrank F X = Nat.card A := by
  have := Fintype.ofFinite A
  rw [← finrank_linearMap F F X X, finrank_eq_card_basis (Basis.mk hw.li hw.span.ge),
    Nat.card_eq_fintype_card]

/-- An operator commuting with all `w u` is a scalar. -/
theorem scalar_of_commute (hw : WeilModule γ X w) {m : End F X} (h : ∀ u, m * w u = w u * m) :
    ∃ c : F, m = c • 1 := by
  have h1 : ∀ x : End F X, m * x = x * m := by
    intro x
    have hx : x ∈ Submodule.span F (Set.range w) := hw.span ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨u, rfl⟩ := hx; exact h u
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]
  have h2 : m ∈ Subalgebra.center F (End F X) :=
    Subalgebra.mem_center_iff.2 fun x ↦ (h1 x).symm
  obtain ⟨c, _, hc⟩ := Module.End.mem_subalgebraCenter_iff.1 h2
  exact ⟨c, by rw [hc]; rfl⟩

/-- Every automorphism of `A` preserving `γ` is induced by an operator on `X`. -/
theorem exists_conj (hw : WeilModule γ X w) (τ : A ≃* A) (hτ : ∀ u v, γ (τ u) (τ v) = γ u v) :
    ∃ m : X ≃ₗ[F] X, ∀ u, (m : End F X) * w u = w (τ u) * m := by
  let b := Basis.mk hw.li hw.span.ge
  have hb : ∀ u, b u = w u := fun u ↦ by simp [b]
  let L : End F X ≃ₗ[F] End F X := b.equiv b τ.toEquiv
  have hL : ∀ u, L (w u) = w (τ u) := fun u ↦ by
    rw [← hb, ← hb]; exact b.equiv_apply u b τ.toEquiv
  have hmul : ∀ x y, L (x * y) = L x * L y := by
    have : (LinearMap.mul F (End F X)).compr₂ L.toLinearMap =
        (LinearMap.mul F (End F X)).compl₁₂ L.toLinearMap L.toLinearMap := by
      refine b.ext fun u ↦ b.ext fun v ↦ ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearEquiv.coe_toLinearMap, hb, hL, hw.mul, map_smul, hτ, map_mul]
    exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun this x) y
  obtain ⟨m, hm⟩ := (AlgEquiv.ofLinearEquiv L hmul).eq_linearEquivConjAlgEquiv
  refine ⟨m, fun u ↦ ?_⟩
  have h2 : w (τ u) = (m : End F X) ∘ₗ w u ∘ₗ m.symm := by
    rw [← hL, ← LinearEquiv.conjAlgEquiv_apply (R := F), ← hm]; rfl
  rw [h2]
  ext x
  simp

/-- The operator `J`: `J² = 1`, `J ≠ 1`, `J w(u) = w(u⁻¹) J`. -/
theorem exists_J [Finite A] [Nontrivial A] [IsAlgClosed F] [Nontrivial X]
    (hw : WeilModule γ X w) (hodd : Odd (Nat.card A)) :
    ∃ j : End F X, j * j = 1 ∧ j ≠ 1 ∧ ∀ u, j * w u = w u⁻¹ * j := by
  obtain ⟨m, hm⟩ := hw.exists_conj (MulEquiv.inv A) (by simp)
  replace hm : ∀ u, (m : End F X) * w u = w u⁻¹ * m := hm
  obtain ⟨c, hc⟩ := hw.scalar_of_commute (m := (m : End F X) * m) fun u ↦ by
    rw [mul_assoc, hm, ← mul_assoc, hm, inv_inv, mul_assoc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h1 := LinearMap.congr_fun hc x
    simp only [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, zero_smul, LinearMap.zero_apply] at h1
    exact hx (by simpa using h1)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hs0 : s ≠ 0 := by rintro rfl; exact hc0 (by simpa using hs.symm)
  have hj : ∀ u, (s⁻¹ • (m : End F X)) * w u = w u⁻¹ * (s⁻¹ • (m : End F X)) := fun u ↦ by
    rw [smul_mul_assoc, hm, mul_smul_comm]
  refine ⟨s⁻¹ • (m : End F X), ?_, fun h ↦ ?_, hj⟩
  · rw [smul_mul_smul_comm, hc, smul_smul, ← hs]
    rw [show s⁻¹ * s⁻¹ * s ^ 2 = 1 by field_simp, one_smul]
  · obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have h1 := hj a
    rw [h, one_mul, mul_one] at h1
    have h2 : a = a⁻¹ := hw.li.injective h1
    have h3 : a ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [h2]; exact mul_inv_cancel a
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_natCard a)
    rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hodd)] at h4
    exact ha (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h4))

/-- An operator inducing an automorphism of `A` commutes with `J`; here `c² = 1` forces `c = 1`
in characteristic 2. -/
theorem commute_J [CharP F 2] [Nontrivial X] (hw : WeilModule γ X w) {j : End F X}
    (hj : j * j = 1) (hjw : ∀ u, j * w u = w u⁻¹ * j) (m : X ≃ₗ[F] X) (τ : A ≃* A)
    (hm : ∀ u, (m : End F X) * w u = w (τ u) * m) : (m : End F X) * j = j * m := by
  have mm : (m.symm : End F X) * m = 1 := by ext; simp
  have mm' : (m : End F X) * m.symm = 1 := by ext; simp
  have hm' : ∀ u, (m.symm : End F X) * w (τ u) = w u * m.symm := fun u ↦ by
    calc (m.symm : End F X) * w (τ u) = m.symm * (w (τ u) * m) * m.symm := by
          rw [mul_assoc, mul_assoc, mm', mul_one]
      _ = w u * m.symm := by rw [← hm, ← mul_assoc, mm, one_mul]
  -- `m⁻¹ j m j` is a scalar
  obtain ⟨c, hc⟩ := hw.scalar_of_commute (m := (m.symm : End F X) * j * m * j) fun u ↦ by
    calc (m.symm : End F X) * j * m * j * w u
        = m.symm * j * (m * w u⁻¹) * j := by simp only [mul_assoc, hjw]
      _ = m.symm * (j * w (τ u)⁻¹) * m * j := by simp only [mul_assoc, hm, map_inv]
      _ = (m.symm * w (τ u)) * j * m * j := by rw [hjw, inv_inv]; simp only [mul_assoc]
      _ = w u * (m.symm * j * m * j) := by rw [hm']; simp only [mul_assoc]
  have h1 : (m.symm : End F X) * j * m = c • j := by
    have := congrArg (· * j) hc
    simpa only [mul_assoc, hj, mul_one, smul_mul_assoc, one_mul] using this
  have h2 : (c ^ 2) • (1 : End F X) = 1 := by
    calc (c ^ 2) • (1 : End F X) = (c • j) * (c • j) := by
          rw [smul_mul_smul_comm, hj, sq]
      _ = m.symm * j * (m * m.symm) * j * m := by rw [← h1]; simp only [mul_assoc]
      _ = 1 := by
        rw [mm', mul_one, mul_assoc (m.symm : End F X) j j, hj, mul_one, mm]
  have h3 : c ^ 2 = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h4 := LinearMap.congr_fun h2 x
    rw [LinearMap.smul_apply, one_apply_eq_self] at h4
    exact smul_left_injective F hx (h4.trans (one_smul F x).symm)
  have h4 : c = 1 := by
    have : (c - 1) ^ 2 = 0 := by
      have : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination h3 - (c - 1) * this
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rw [h4, one_smul] at h1
  calc (m : End F X) * j = m * (m.symm * j * m) := by rw [h1]
    _ = j * m := by rw [← mul_assoc, ← mul_assoc, mm', one_mul]

end WeilModule

/-- The finite group `𝒢 ≤ H × GL(X)` of pairs `(h, m)` such that `m` induces the action of `h`
on `A` and `det m = 1`. It maps onto `H`, preserves the proper nonzero subspace `X₀`, and only
elements acting trivially on `A` can act trivially on `X`. -/
theorem exists_weil_group [Finite A] [Nontrivial A] [IsAlgClosed F] [CharP F 2]
    {γ : A →* A →* Fˣ} (halt : ∀ u, γ u u = 1) (hodd : Odd (Nat.card A))
    (hnd : ∀ v, (∀ u, γ u v = 1) → v = 1) {H : Type} [Group H] [Finite H] (α : H →* MulAut A)
    (hα : ∀ h u v, γ (α h u) (α h v) = γ u v) :
    ∃ (X : Submodule F (A → F)) (X₀ : Submodule F X) (𝒢 : Subgroup (H × (X ≃ₗ[F] X))),
      Finite 𝒢 ∧ finrank F X * finrank F X = Nat.card A ∧ X₀ ≠ ⊥ ∧ X₀ ≠ ⊤ ∧
      (∀ h, ∃ g ∈ 𝒢, g.1 = h) ∧ (∀ g ∈ 𝒢, ∀ x ∈ X₀, g.2 x ∈ X₀) ∧
      ∀ g ∈ 𝒢, g.2 = 1 → α g.1 = 1 := by
  obtain ⟨X, w, hX, hw⟩ := exists_weilModule halt hodd hnd
  obtain ⟨j, hj, hj1, hjw⟩ := hw.exists_J hodd
  have hn : finrank F X ≠ 0 := finrank_pos.ne'
  let 𝒢 : Subgroup (H × (X ≃ₗ[F] X)) :=
    { carrier := {p | (∀ u, (p.2 : End F X) * w u = w (α p.1 u) * p.2) ∧
        LinearMap.det (p.2 : End F X) = 1}
      one_mem' := ⟨fun u ↦ by ext; simp, by
        change LinearMap.det (LinearMap.id : End F X) = 1; exact LinearMap.det_id⟩
      mul_mem' := by
        rintro ⟨g, a⟩ ⟨h, b⟩ ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨fun u ↦ ?_, ?_⟩
        · change (a : End F X) * (b : End F X) * w u = w (α (g * h) u) * ((a : End F X) * (b : End F X))
          rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc, map_mul]
          rfl
        · change LinearMap.det ((a : End F X) * (b : End F X)) = 1
          rw [map_mul, ha', hb', mul_one]
      inv_mem' := by
        rintro ⟨g, a⟩ ⟨ha, ha'⟩
        have h1 : (a.symm : End F X) * a = 1 := by ext; simp
        have h2 : (a : End F X) * a.symm = 1 := by ext; simp
        refine ⟨fun u ↦ ?_, ?_⟩
        · change (a.symm : End F X) * w u = w (α g⁻¹ u) * a.symm
          have h3 := ha (α g⁻¹ u)
          rw [show α g (α g⁻¹ u) = u by
            rw [map_inv]; exact (α g).apply_symm_apply u] at h3
          calc (a.symm : End F X) * w u = a.symm * (w u * a) * a.symm := by
                rw [mul_assoc, mul_assoc, h2, mul_one]
            _ = _ := by rw [← h3, ← mul_assoc, h1, one_mul]
        · change LinearMap.det (a.symm : End F X) = 1
          have h3 := congrArg LinearMap.det h1
          rwa [map_mul, ha', mul_one, map_one] at h3 }
  have hroots : {c : F | c ^ finrank F X = 1}.Finite := by
    classical
    refine (Polynomial.nthRoots (finrank F X) (1 : F)).toFinset.finite_toSet.subset fun c hc ↦ ?_
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hc
  refine ⟨X, LinearMap.ker (j - 1), 𝒢, ?_, hw.finrank_sq, ?_, ?_, ?_, ?_, ?_⟩
  · -- finiteness: over each `h` the operators differ by roots of unity
    have hfib : ∀ h : H, {m : X ≃ₗ[F] X | (h, m) ∈ 𝒢}.Finite := by
      intro h
      by_cases hne : ∃ m₀, (h, m₀) ∈ 𝒢
      swap
      · exact Set.Finite.subset Set.finite_empty fun m hm ↦ hne ⟨m, hm⟩
      obtain ⟨m₀, h₀⟩ := hne
      refine Set.Finite.of_finite_image (f := fun m : X ≃ₗ[F] X ↦ (m : End F X))
        ((hroots.image fun c ↦ c • (m₀ : End F X)).subset ?_)
        (LinearEquiv.toLinearMap_injective.injOn)
      rintro _ ⟨m, hm, rfl⟩
      have h1 := 𝒢.mul_mem (𝒢.inv_mem h₀) hm
      rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at h1
      obtain ⟨c, hc⟩ := hw.scalar_of_commute (m := ((m₀⁻¹ * m : X ≃ₗ[F] X) : End F X))
        fun u ↦ by simpa using h1.1 u
      refine ⟨c, ?_, ?_⟩
      · have h2 : LinearMap.det ((m₀⁻¹ * m : X ≃ₗ[F] X) : End F X) = 1 := h1.2
        rw [hc, LinearMap.det_smul, map_one, mul_one] at h2
        exact h2
      · ext x : 1
        have h2 := congrArg m₀ (LinearMap.congr_fun hc x)
        have h3 : m₀ ((m₀⁻¹ * m : X ≃ₗ[F] X) x) = m x := m₀.apply_symm_apply _
        simp only [LinearEquiv.coe_toLinearMap, h3] at h2
        simpa using h2.symm
    refine Set.Finite.to_subtype (Set.Finite.subset
      (Set.finite_iUnion fun h : H ↦ (hfib h).image fun m ↦ (h, m)) ?_)
    rintro ⟨h, m⟩ hm
    exact Set.mem_iUnion.2 ⟨h, m, hm, rfl⟩
  · -- `(J - 1)² = 0`, so the kernel is nonzero
    intro h
    refine hj1 (sub_eq_zero.1 (LinearMap.ext fun x ↦ ?_))
    have h2 : (j - 1) * (j - 1) = 0 := by
      have h3 : (2 : F) • j = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
      rw [two_smul] at h3
      have h4 : (2 : F) • (1 : End F X) = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
      rw [two_smul] at h4
      calc (j - 1) * (j - 1) = j * j + 1 - (j + j) := by noncomm_ring
        _ = 0 := by rw [hj, h3, h4, sub_zero]
    have h3 : (j - 1) x ∈ LinearMap.ker (j - 1) := LinearMap.congr_fun h2 x
    rwa [h, Submodule.mem_bot] at h3
  · intro h
    exact hj1 (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h))
  · intro h
    obtain ⟨m, hm⟩ := hw.exists_conj (α h) (hα h)
    have hdet : LinearMap.det (m : End F X) ≠ 0 := (LinearEquiv.isUnit_det' m).ne_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det (m : End F X))⁻¹
      (Nat.pos_of_ne_zero hn)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hc
      exact inv_ne_zero hdet hc.symm
    refine ⟨(h, m.trans (LinearEquiv.smulOfNeZero F X c hc0)), ?_, rfl⟩
    have h1 : ((m.trans (LinearEquiv.smulOfNeZero F X c hc0) : X ≃ₗ[F] X) : End F X) =
        c • (m : End F X) := by ext; simp
    refine ⟨fun u ↦ ?_, ?_⟩
    · change _ * w u = w (α h u) * _
      rw [h1, smul_mul_assoc, hm, mul_smul_comm]
    · change LinearMap.det _ = 1
      rw [h1, LinearMap.det_smul, hc, inv_mul_cancel₀ hdet]
  · rintro ⟨h, m⟩ hm x hx
    have h1 := LinearMap.congr_fun (hw.commute_J hj hjw m (α h) hm.1) x
    have h2 : j x = x := sub_eq_zero.1 hx
    simp only [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, h2] at h1
    exact sub_eq_zero.2 h1.symm
  · rintro ⟨h, m⟩ hm (rfl : m = 1)
    ext u
    have h1 := hm.1 u
    have h2 : (((1 : X ≃ₗ[F] X)) : End F X) = 1 := rfl
    simp only [h2, one_mul, mul_one] at h1
    exact (hw.li.injective h1).symm

end

end Kourovka
