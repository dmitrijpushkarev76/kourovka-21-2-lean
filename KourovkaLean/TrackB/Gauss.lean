import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.CharP.Two

/-!
# Quadratic forms over finite fields of characteristic 2: the sign of the Gauss sum

`gs ψ Q = ∑ v, ψ (Q v)`, `ψ` a nontrivial character of the field with the values `±1`. Its sign is
the type of the form.
-/

namespace Kourovka.Blueprint.Quad

open Finset

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
theorem exists_psi : ∃ ψ : AddChar F ℤ, ∃ c, ψ c ≠ 1 := by
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  have h : ∃ φ : Module.Dual (ZMod 2) F, φ 1 ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1 h)
  obtain ⟨φ, hφ⟩ := h
  have hz : (-1 : ℤ) ^ 2 = 1 := by norm_num
  refine ⟨(AddChar.zmodChar 2 hz).compAddMonoidHom φ.toAddMonoidHom, 1, ?_⟩
  have h1 : φ 1 = 1 := by
    revert hφ; generalize φ 1 = x; revert x; decide
  change AddChar.zmodChar 2 hz (φ 1) ≠ 1
  rw [h1, AddChar.zmodChar_apply]
  decide

/-- The Gauss sum. -/
noncomputable def gs {X : Type*} (ψ : AddChar F ℤ) (f : X → F) : ℤ := ∑ᶠ x, ψ (f x)

omit [Finite F] [CharP F 2] in
theorem gs_eq {X : Type*} [Fintype X] (ψ : AddChar F ℤ) (f : X → F) : gs ψ f = ∑ x, ψ (f x) :=
  finsum_eq_sum_of_fintype _

omit [Finite F] in
theorem psi_sq (ψ : AddChar F ℤ) (a : F) : ψ a = 1 ∨ ψ a = -1 := by
  have h : ψ a * ψ a = 1 := by
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  exact mul_self_eq_one_iff.1 h

omit [Finite F] [CharP F 2] in
theorem gs_congr {X Y : Type*} (ψ : AddChar F ℤ) (e : X ≃ Y) {f : X → F} {g : Y → F}
    (h : ∀ x, g (e x) = f x) : gs ψ g = gs ψ f := by
  unfold gs
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun x ↦ by rw [h]

omit [Finite F] [CharP F 2] in
theorem gs_prod {X Y Z : Type*} [Finite X] [Finite Y] (ψ : AddChar F ℤ) (e : X × Y ≃ Z) {f : X → F}
    {g : Y → F} {h : Z → F} (hh : ∀ x y, h (e (x, y)) = f x + g y) :
    gs ψ h = gs ψ f * gs ψ g := by
  haveI := Fintype.ofFinite X
  haveI := Fintype.ofFinite Y
  rw [gs_congr ψ e (f := fun p ↦ f p.1 + g p.2) (fun p ↦ hh p.1 p.2), gs_eq, gs_eq, gs_eq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp_rw [AddChar.map_add_eq_mul]

variable {V : Type*} [AddCommGroup V] [Module F V] [Finite V] (Q : QuadraticForm F V)

omit [Finite F] [CharP F 2] in
/-- A nonzero linear functional composed with `ψ` has sum zero. -/
theorem sum_linear {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1) [Fintype V] {φ : V →ₗ[F] F} (hφ : φ ≠ 0) :
    ∑ v, ψ (φ v) = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ψ := ψ.compAddMonoidHom φ.toAddMonoidHom) (by
    intro h
    obtain ⟨v, hv⟩ := LinearMap.surjective hφ c
    have := DFunLike.congr_fun h v
    exact hc (by rw [← hv]; exact this))
  exact h

omit [Finite F] in
theorem gs_sq {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1)
    (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0) :
    gs ψ Q ^ 2 = Nat.card V := by
  classical
  haveI := Fintype.ofFinite V
  rw [gs_eq, sq, Finset.sum_mul_sum]
  have h1 : ∀ w : V, ∑ v, ψ (Q w) * ψ (Q v) = ∑ z, ψ (Q z) * ψ (QuadraticMap.polar Q w z) := by
    intro w
    rw [← Equiv.sum_comp (Equiv.addLeft w)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Equiv.coe_addLeft]
    congr 1
    rw [QuadraticMap.polar]
    linear_combination Q w * (CharTwo.two_eq_zero (R := F))
  rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_comm]
  have h2 : ∀ z : V, ∑ w, ψ (Q z) * ψ (QuadraticMap.polar Q w z) =
      if z = 0 then (Nat.card V : ℤ) else 0 := by
    intro z
    rw [← Finset.mul_sum]
    split_ifs with hz
    · subst hz
      simp [QuadraticMap.polar, Nat.card_eq_fintype_card]
    · have := sum_linear hc (φ := (QuadraticMap.polarBilin Q).flip z) (fun h ↦ hz (hnd z fun y ↦ by
        have := LinearMap.congr_fun h y
        rw [QuadraticMap.polar_comm]
        exact this))
      have h3 : ∑ w, ψ (QuadraticMap.polar Q w z) = 0 := this
      rw [h3, mul_zero]
  rw [Finset.sum_congr rfl fun z _ ↦ h2 z]
  simp

/-- The number of vectors with a given nonzero value. -/
theorem card_value {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1) {a : F} (ha : a ≠ 0) :
    (Nat.card F : ℤ) * Nat.card {v // Q v = a} = Nat.card V - gs ψ Q := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite F
  have h0 : ∀ x : F, ∑ b : F, ψ (b * x) = if x = 0 then (Nat.card F : ℤ) else 0 := by
    intro x
    split_ifs with hx
    · subst hx; simp [Nat.card_eq_fintype_card]
    · exact sum_linear (V := F) hc (φ := LinearMap.mulRight F x) (fun h ↦ hx (by
        simpa using LinearMap.congr_fun h 1))
  have h1 : ∑ v : V, ∑ b : F, ψ (b * (Q v + a)) = (Nat.card F : ℤ) * Nat.card {v // Q v = a} := by
    rw [Finset.sum_congr rfl fun v _ ↦ h0 _, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm, Nat.card_eq_fintype_card (α := {v // Q v = a}), Fintype.card_subtype]
    congr 3
    ext v
    simp [CharTwo.add_eq_zero]
  rw [← h1, Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h2 : ∀ b ∈ Finset.univ.erase (0 : F), ∑ v : V, ψ (b * (Q v + a)) = ψ (b * a) * gs ψ Q := by
    intro b hb
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    obtain ⟨t, ht⟩ := FiniteField.isSquare_of_char_two (CharP.ringChar_of_prime_eq_zero Nat.prime_two
      (by exact_mod_cast CharTwo.two_eq_zero (R := F))) b
    have ht0 : t ≠ 0 := by rintro rfl; exact hb0 (by simpa using ht)
    rw [gs_eq, Finset.mul_sum, ← Equiv.sum_comp (LinearEquiv.smulOfNeZero F V t ht0).toEquiv
      (fun v ↦ ψ (b * a) * ψ (Q v))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    have : Q (t • v) = t * t * Q v := by rw [QuadraticMap.map_smul, smul_eq_mul]
    change _ = _ + Q (t • v)
    rw [this, ht]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  have h3 := h0 a
  rw [if_neg ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h3
  have h4 : ∑ b ∈ Finset.univ.erase (0 : F), ψ (b * a) = -1 := by
    simp only [zero_mul, AddChar.map_zero_eq_one] at h3
    linarith
  rw [h4]
  simp [Nat.card_eq_fintype_card]
  ring

omit [Finite F] in
/-- An automorphism of prime order `u` without fixed points: `gs = 1 mod u`. -/
theorem gs_modEq (ψ : AddChar F ℤ) {u : ℕ} (hu : u.Prime) (T : V ≃ₗ[F] V) (hT : T ^ u = 1)
    (h1 : ∀ v, T v = v → v = 0) (hQ : ∀ v, Q (T v) = Q v) : (u : ℤ) ∣ gs ψ Q - 1 := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fact.mk hu
  have key : ∀ e : ℤ, (Fintype.card {v : V // ψ (Q v) = e} : ℤ) ≡ (if e = 1 then 1 else 0) [ZMOD u] := by
    intro e
    let f : Function.End {v : V // ψ (Q v) = e} := fun v ↦ ⟨T v, by rw [hQ]; exact v.2⟩
    have hf : ∀ (n : ℕ) v, ((f ^ n) v : V) = (T ^ n) v := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        rw [pow_succ, pow_succ]
        change ((f ^ n) (f v) : V) = (T ^ n) (T v)
        rw [ih]
    have h2 : f ^ u ^ 1 = 1 := by
      funext v
      refine Subtype.ext ?_
      rw [hf, pow_one, hT]; rfl
    have h3 := Equiv.Perm.card_fixedPoints_modEq h2
    have h4 : Fintype.card (Function.fixedPoints f) = if e = 1 then 1 else 0 := by
      have h5 : ∀ v : Function.fixedPoints f, ((v : {v : V // ψ (Q v) = e}) : V) = 0 := fun v ↦
        h1 _ (congrArg Subtype.val v.2)
      split_ifs with he
      · rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨0, by simp [he]⟩, Subtype.ext (map_zero T)⟩, fun v ↦ ?_⟩
        exact Subtype.ext (Subtype.ext (h5 v))
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun v ↦ he ?_⟩
        have := v.1.2
        rw [h5 v] at this
        simpa using this.symm
    rw [h4] at h3
    have := (Int.natCast_modEq_iff.2 h3)
    split_ifs at this ⊢ <;> simpa using this
  have h2 : gs ψ Q = (Fintype.card {v : V // ψ (Q v) = 1} : ℤ) - Fintype.card {v : V // ψ (Q v) = -1} := by
    rw [gs_eq, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases psi_sq ψ (Q v) with h | h <;> rw [h] <;> norm_num
  have h3 := (key 1).sub (key (-1))
  rw [← h2] at h3
  norm_num at h3
  exact h3.symm.dvd

end Kourovka.Blueprint.Quad
