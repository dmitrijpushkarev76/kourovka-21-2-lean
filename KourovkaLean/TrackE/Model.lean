import KourovkaLean.TrackE.Torus
import KourovkaLean.TrackE.LinkC
import KourovkaLean.TrackE.LinkOddD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The groups `S` of types `C`, `B`, `D`, `²D` as quotients of matrix groups
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `S` is the quotient of a finite group `X` of isometries (of an alternating or symmetric form with
the matrix `J`) by a subgroup of `{1, -1}`. -/
structure Mod (S : Type) [Group S] (F : Type) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] where
  X : Type
  [grp : Group X]
  [fin : Finite X]
  ρ : X →* Matrix ι ι F
  inj : Function.Injective ρ
  J : Matrix ι ι F
  hJ : IsUnit J.det
  iso : ∀ x, Iso J (ρ x)
  π : X →* S
  surj : Function.Surjective π
  ker : ∀ x, π x = 1 → ρ x = 1 ∨ ρ x = -1

attribute [instance] Mod.grp Mod.fin

section

variable {S : Type} [Group S] {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : Mod S F ι)

theorem Mod.sq {z : M.X} (hz : M.π z = 1) : z ^ 2 = 1 := by
  apply M.inj
  rw [map_pow, map_one]
  rcases M.ker z hz with h | h <;> rw [h] <;> simp

/-- An element of odd order lifts to an element of the same order. -/
theorem Mod.lift {x : S} {m : ℕ} (hm : Odd m) (hx : x ^ m = 1) : ∃ g : M.X, M.π g = x ∧ g ^ m = 1 := by
  obtain ⟨g0, rfl⟩ := M.surj x
  obtain ⟨k, hk⟩ := hm
  have h1 : (g0 ^ m) ^ 2 = 1 := M.sq (by rw [map_pow, hx])
  refine ⟨g0 ^ (m + 1), by rw [pow_succ, map_mul, map_pow, hx, one_mul], ?_⟩
  rw [← pow_mul, show (m + 1) * m = m * 2 * (k + 1) by rw [hk]; ring, pow_mul, pow_mul, h1, one_pow]

/-- Commuting elements of `S`, one of odd order, lift to commuting elements. -/
theorem Mod.lift_comm {g h : M.X} {m : ℕ} (hm : Odd m) (hg : g ^ m = 1)
    (hc : M.π h * M.π g = M.π g * M.π h) : h * g = g * h := by
  obtain ⟨z, hzd⟩ : ∃ z, z = h * g * h⁻¹ * g⁻¹ := ⟨_, rfl⟩
  have hz : M.π z = 1 := by
    simp only [hzd, map_mul, map_inv]
    rw [hc, mul_assoc (M.π g), mul_inv_cancel, mul_one, mul_inv_cancel]
  have h1 : z * g = h * g * h⁻¹ := by simp [hzd]
  have hzc : Commute z g := by
    apply M.inj
    rw [map_mul, map_mul]
    rcases M.ker z hz with h | h <;> rw [h] <;> simp
  have h2 : z ^ m = 1 := by
    have h3 : (z * g) ^ m = 1 := by rw [h1, conj_pow, hg]; simp
    rwa [hzc.mul_pow, hg, mul_one] at h3
  have h3 : z = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_succ, pow_mul, M.sq hz, one_pow, one_mul] at h2
    exact h2
  rw [h3, one_mul] at h1
  rw [eq_mul_inv_iff_mul_eq] at h1
  exact h1.symm

theorem Mod.cen {g h : M.X} (hc : h * g = g * h) : Cen M.J (M.ρ g) (M.ρ h) :=
  ⟨by rw [← map_mul, hc, map_mul], M.iso h⟩

end

theorem lcm_pos_order {q u n : ℕ} (h : n < Nat.lcm 2 (orderOf (q : ZMod u))) :
    0 < orderOf (q : ZMod u) := by
  rcases Nat.eq_zero_or_pos (orderOf (q : ZMod u)) with h0 | h0
  · rw [h0, Nat.lcm_zero_right] at h; omega
  · exact h0

theorem q_ne {q u : ℕ} [Fact u.Prime] (h : 0 < orderOf (q : ZMod u)) : (q : ZMod u) ≠ 0 := by
  intro h0
  rw [h0, orderOf_zero] at h
  exact lt_irrefl _ h

theorem u_ne {F : Type} [Field F] [Finite F] {u : ℕ} [hu : Fact u.Prime]
    (h : ((Nat.card F : ℕ) : ZMod u) ≠ 0) : (u : F) ≠ 0 := by
  intro h0
  haveI := Fintype.ofFinite F
  haveI : CharP F u := by
    obtain ⟨p, hp⟩ := CharP.exists F
    haveI := hp
    have h1 := (CharP.cast_eq_zero_iff F p u).1 h0
    rcases (Nat.dvd_prime hu.out).1 h1 with h2 | h2
    · subst h2
      exact (CharP.char_ne_one F 1 rfl).elim
    · rwa [h2] at hp
  obtain ⟨n, -, hn⟩ := FiniteField.card F u
  apply h
  rw [Nat.card_eq_fintype_card, hn, Nat.cast_pow, ZMod.natCast_self, zero_pow n.ne_zero]

theorem ne_two {q u n : ℕ} (hn : 2 ≤ n) (h : n < Nat.lcm 2 (orderOf (q : ZMod u))) : u ≠ 2 := by
  rintro rfl
  have h1 : (q : ZMod 2) = 0 ∨ (q : ZMod 2) = 1 := by
    generalize (q : ZMod 2) = x; revert x; decide
  rcases h1 with h1 | h1 <;> rw [h1] at h
  · rw [orderOf_zero, Nat.lcm_zero_right] at h; omega
  · rw [orderOf_one] at h; norm_num at h; omega

/-- A nilpotent matrix of size `D` has `X^D = 0`. -/
theorem nilp_pow {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι F}
    (h : IsNilpotent X) : X ^ Fintype.card ι = 0 := by
  have h1 : IsNilpotent (toLin' X) := h.map (toLinAlgEquiv' : Matrix ι ι F ≃ₐ[F] _)
  have h2 := (LinearMap.isNilpotent_iff_charpoly _).1 h1
  have h3 := LinearMap.aeval_self_charpoly (toLin' X)
  rw [h2, map_pow, Polynomial.aeval_X, finrank_fintype_fun_eq_card, ← Matrix.toLin'_pow] at h3
  exact toLin'.injective (h3.trans (map_zero _).symm)

/-- `p`-elements of `GL_D(F)`. -/
theorem p_elt_pow {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] {ι : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {b : Matrix ι ι F} {a : ℕ} (hb : b ^ p ^ a = 1) {k : ℕ}
    (hk : (b - 1) ^ p ^ k = 0) : b ^ p ^ k = 1 := by
  rw [sub_pow_char_pow_of_commute p k (Commute.one_right _), one_pow] at hk
  exact sub_eq_zero.1 hk

theorem p_elt_nilp {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] {ι : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {b : Matrix ι ι F} {a : ℕ} (hb : b ^ p ^ a = 1) :
    IsNilpotent (b - 1) :=
  ⟨p ^ a, by rw [sub_pow_char_pow_of_commute p a (Commute.one_right _), one_pow, hb, sub_self]⟩

/-! ## The models -/

/-- What is known for all four types. -/
def HasMod (S : Type) [Group S] (q D : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    Nat.card F = q ∧ Fintype.card ι = D ∧ Nonempty (Mod S F ι)

theorem hasMod_C (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower) (h : d.val = .C n q) :
    HasMod d.Group d.val.fieldOrder (2 * n) := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := link_C d n q h
  refine ⟨F, inferInstance, inferInstance, Fin n ⊕ Fin n, inferInstance, inferInstance, ?_, ?_, ⟨?_⟩⟩
  · rw [hF, h]; rfl
  · simp; ring
  haveI : Finite (Matrix.symplecticGroup (Fin n) F) := Subtype.finite
  refine
    { X := Matrix.symplecticGroup (Fin n) F
      ρ := (Matrix.symplecticGroup (Fin n) F).subtype
      inj := Subtype.val_injective
      J := Matrix.J (Fin n) F
      hJ := Matrix.isUnit_det_J _ _
      iso := fun x ↦ SymplecticGroup.mem_iff'.1 x.2
      π := e.symm.toMonoidHom.comp (QuotientGroup.mk' _)
      surj := e.symm.surjective.comp (QuotientGroup.mk'_surjective _)
      ker := fun x hx ↦ ?_ }
  have h1 : (QuotientGroup.mk x : _ ⧸ center (Matrix.symplecticGroup (Fin n) F)) = 1 :=
    e.symm.injective (hx.trans (map_one e.symm).symm)
  rw [QuotientGroup.eq_one_iff] at h1
  let E := glSympEquiv n F
  have h2 : E.symm x ∈ center (TauCeti.GLSymplecticFin n F) := by
    rw [mem_center_iff] at h1 ⊢
    intro g
    apply E.injective
    rw [map_mul, map_mul, E.apply_symm_apply]; exact h1 (E g)
  obtain ⟨c, hc, hc2⟩ := (TauCeti.GLSymplecticFin.mem_center_iff _).1 h2
  have h3 : (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = c • 1 := by
    have h4 : (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        ((E.symm x).val.val).submatrix finSumFinEquiv finSumFinEquiv := by
      conv_lhs => rw [← E.apply_symm_apply x]
      rfl
    rw [h4, hc]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [pow_two] at hc2
  rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
  · left; exact h3.trans (one_smul _ _)
  · right; exact h3.trans (by rw [neg_smul, one_smul])

/-- The matrix of the polar form. -/
noncomputable def polM {F : Type} [Field F] {D : ℕ} (Q : QuadraticForm F (Fin D → F)) :
    Matrix (Fin D) (Fin D) F := LinearMap.toMatrix₂' F Q.polarBilin

theorem polM_apply {F : Type} [Field F] {D : ℕ} (Q : QuadraticForm F (Fin D → F)) (v w : Fin D → F) :
    v ⬝ᵥ (polM Q *ᵥ w) = QuadraticMap.polar Q v w := by
  have h := Matrix.toLinearMap₂'_toMatrix' (R := F) Q.polarBilin
  have h1 := congrArg (fun B ↦ B v w) h
  rw [Matrix.toLinearMap₂'_apply'] at h1
  exact h1

/-- The model of an orthogonal group. -/
noncomputable def modO {S F : Type} [Group S] [Field F] [Finite F] [Invertible (2 : F)] {D : ℕ}
    {Q : QuadraticForm F (Fin D → F)} (hQ : Q.Nondegenerate)
    (X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)) (π : X →* S)
    (hπ : Function.Surjective π)
    (hk : ∀ g : X, π g = 1 →
      (∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) v = v) ∨
      ∀ v, ((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) v = -v) : Mod S F (Fin D) where
  X := X
  fin := by
    haveI : Finite (Module.End F (Fin D → F)) := Finite.of_equiv _ (LinearMap.toMatrix').symm.toEquiv
    exact Finite.of_injective
      (fun g : X ↦ (((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) : Module.End F (Fin D → F)))
      fun a b h ↦ Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective h))
  ρ :=
    { toFun := fun g ↦ LinearMap.toMatrix' (((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) : (Fin D → F) →ₗ[F] (Fin D → F))
      map_one' := LinearMap.toMatrix'_id
      map_mul' := fun a b ↦ LinearMap.toMatrix'_mul _ _ }
  inj := fun a b h ↦ Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective
    (LinearMap.toMatrix'.injective h)))
  J := polM Q
  hJ := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := (QuadraticMap.nondegenerate_polar_iff.2 hQ).2 v fun w ↦ by
      have := polM_apply Q w v
      rw [hv0, dotProduct_zero] at this
      exact this.symm
    exact hv h1
  iso := fun g ↦ by
    have h1 : ∀ x, Q (((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) x) = Q x :=
      (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.1 g.1.2).1
    refine (LinearMap.toMatrix₂'_compl₁₂ Q.polarBilin
      ((((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) : (Fin D → F) ≃ₗ[F] (Fin D → F)) :
        (Fin D → F) →ₗ[F] (Fin D → F))) _).symm.trans ?_
    refine congrArg (LinearMap.toMatrix₂' F) (LinearMap.ext₂ fun v w ↦ ?_)
    change QuadraticMap.polar Q _ _ = QuadraticMap.polar Q v w
    simp only [LinearEquiv.coe_coe, QuadraticMap.polar, ← map_add, h1]
  π := π
  surj := hπ
  ker := fun g hg ↦ by
    rcases hk g hg with h | h
    · left
      refine (LinearMap.toMatrix'.injective.eq_iff.2 ?_).trans LinearMap.toMatrix'_id
      exact LinearMap.ext h
    · right
      have : (((g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Fin D → F) ≃ₗ[F] (Fin D → F)) : (Fin D → F) →ₗ[F] (Fin D → F)) = -LinearMap.id :=
        LinearMap.ext h
      change LinearMap.toMatrix' _ = _
      rw [this, map_neg, LinearMap.toMatrix'_id]

theorem hasMod (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (h : IsCl d.val n) : HasMod d.Group d.val.fieldOrder (natDim d.val n) := by
  by_cases hC : ∃ q, d.val = .C n q
  · obtain ⟨q, hq⟩ := hC
    have := hasMod_C d n q hq
    rw [hq] at this ⊢
    exact this
  · obtain ⟨F, i1, i2, i3, Q, hQ, h1, -, X, π, -, h4, h5⟩ :=
      link_BD hO hS d n h fun q hq ↦ hC ⟨q, hq⟩
    exact ⟨F, i1, i2, Fin (natDim d.val n), inferInstance, inferInstance, h1, Fintype.card_fin _,
      ⟨modO hQ X π h4 h5⟩⟩

end Kourovka.Blueprint.TrackE
