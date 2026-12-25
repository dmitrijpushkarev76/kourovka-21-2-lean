import KourovkaLean.Item2.Weil
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Flat.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement

/-!
# Weights of an abelian `s`-group on an `F_p`-module

Replaces "the Brauer-character fixed point formula" in TEXT I (3.1), part (a). Let `A` be a
nontrivial abelian `s`-group and `w` an element of prime order `x` acting fixed-point-freely on `A`;
let `A⟨w⟩` act on an `F_p`-space `M ≠ 0` such that nontrivial elements of `A` fix only `0`. Then the
set of weights of `A` on `M ⊗ F̄_p` has cardinality divisible by `x` and by `ord_s(p)`. So
`dim M ≥ x · ord_s(p)` if these are coprime.
-/

namespace Kourovka.Item4

open Module TensorProduct

/-- If every period of the permutation `σ` is divisible by `d`, then `d` divides the number of
points. -/
theorem dvd_card_of_periods {Ω : Type*} [Finite Ω] (σ : Equiv.Perm Ω) (d : ℕ)
    (h : ∀ (k : ℕ) (χ : Ω), (σ ^ k) χ = χ → d ∣ k) : d ∣ Nat.card Ω := by
  classical
  have := Fintype.ofFinite Ω
  let H := Subgroup.zpowers σ
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H Ω), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ ↦ ?_
  have h1 := MulAction.minimalPeriod_eq_card (a := σ) (b := Quotient.out ω)
  rw [← Nat.card_eq_fintype_card] at h1
  refine dvd_trans ?_ h1.dvd
  refine h _ (Quotient.out ω) ?_
  have h2 := Function.iterate_minimalPeriod (f := (σ • · : Ω → Ω)) (x := Quotient.out ω)
  rw [smul_iterate] at h2
  exact h2

/-- Commuting operators have a common eigenvector. -/
theorem exists_common_eigenvector {E V ι : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] [Nontrivial V] (S : ι → Module.End E V)
    (hS : ∀ i j, S i * S j = S j * S i) :
    ∃ (χ : ι → E) (v : V), v ≠ 0 ∧ ∀ i, S i v = χ i • v := by
  obtain ⟨X, hX, hinv, hmin⟩ := exists_min_invariant S
  have hXn : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX
  have key : ∀ i, ∃ c : E, ∀ x ∈ X, S i x = c • x := by
    intro i
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((S i).restrict (hinv i))
    obtain ⟨x, hx, hx0⟩ := hc.exists_hasEigenvector
    refine ⟨c, ?_⟩
    have h1 : X ⊓ Module.End.eigenspace (S i) c = X := by
      refine hmin _ inf_le_left (fun h0 ↦ hx0 ?_) (fun j y hy ↦ ⟨hinv j y hy.1, ?_⟩)
      · have h2 : (x : V) ∈ X ⊓ Module.End.eigenspace (S i) c :=
          ⟨x.property, Module.End.mem_eigenspace_iff.2
            (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx))⟩
        rw [h0, Submodule.mem_bot] at h2
        exact Subtype.ext h2
      · have h2 := Module.End.mem_eigenspace_iff.1 hy.2
        have h3 : S i (S j y) = S j (S i y) := LinearMap.congr_fun (hS i j) y
        exact Module.End.mem_eigenspace_iff.2 (by rw [h3, h2, map_smul])
    intro x hx
    rw [← h1] at hx
    exact Module.End.mem_eigenspace_iff.1 hx.2
  choose c hc using key
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff X).1 hX
  exact ⟨c, x, hx0, fun i ↦ hc i x hx⟩

theorem conj_aux {G : Type*} [Group G] {a b z : G}
    (h : a⁻¹ * (z⁻¹ * a * z) = b⁻¹ * (z⁻¹ * b * z)) : a * b⁻¹ * z = z * (a * b⁻¹) := by
  have h4 : z⁻¹ * a * z = a * (b⁻¹ * (z⁻¹ * b * z)) := by rw [← h]; group
  calc a * b⁻¹ * z = z * (z⁻¹ * a * z * (z⁻¹ * b⁻¹ * z)) := by group
    _ = z * (a * (b⁻¹ * (z⁻¹ * b * z)) * (z⁻¹ * b⁻¹ * z)) := by rw [h4]
    _ = z * (a * b⁻¹) := by group

theorem weights_bound {p s x : ℕ} [hp : Fact p.Prime] [hs : Fact s.Prime] (hsp : s ≠ p)
    {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M]
    [Nontrivial M] (ρ : Γ →* Module.End (ZMod p) M) (A : Subgroup Γ) [Finite A] (hA : IsPGroup s A)
    (hA1 : A ≠ ⊥) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (w : Γ) (hx : 0 < x) (hw : w ^ x = 1)
    (hwA : ∀ a ∈ A, w⁻¹ * a * w ∈ A)
    (hfree : ∀ j, 0 < j → j < x → ∀ a ∈ A, a * w ^ j = w ^ j * a → a = 1)
    (hfix : ∀ a ∈ A, a ≠ 1 → ∀ v, ρ a v = v → v = 0)
    (hco : Nat.Coprime x (orderOf (p : ZMod s))) :
    x * orderOf (p : ZMod s) ≤ finrank (ZMod p) M := by
  classical
  let E := AlgebraicClosure (ZMod p)
  let ρE : Γ →* Module.End E (E ⊗[ZMod p] M) :=
    (Module.End.baseChangeHom (ZMod p) E M : _ →* _).comp ρ
  have hρE : ∀ g (e : E) (m : M), ρE g (e ⊗ₜ m) = e ⊗ₜ ρ g m := fun _ _ _ ↦ rfl
  have hinj : ∀ g v, ρE g v = 0 → v = 0 := by
    intro g v h
    have h1 : ρE g⁻¹ (ρE g v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← h1, h, map_zero]
  have hcardA : ((Nat.card A : ℕ) : E) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff E p] at h
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hA
    exact hsp ((Nat.prime_dvd_prime_iff_eq hp.out hs.out).1
      (hp.out.dvd_of_dvd_pow (hk ▸ h))).symm
  -- `A` has no nonzero fixed vector on `E ⊗ M`
  have hAfix : ∀ v, (∀ a ∈ A, ρE a v = v) → v = 0 := by
    intro v hv
    have := Fintype.ofFinite A
    have h1 : ∑ a : A, ρ a = 0 := by
      ext m
      obtain ⟨b, hb⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hA1
      refine hfix b b.property (fun h ↦ hb (Subtype.ext h)) _ ?_
      rw [LinearMap.sum_apply]
      calc ρ b (∑ a : A, ρ a m) = ∑ a : A, ρ ((Equiv.mulLeft b a : A) : Γ) m := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by simp
        _ = ∑ a : A, ρ a m := Equiv.sum_comp (Equiv.mulLeft b) fun a : A ↦ ρ a m
    have h2 : ∑ a : A, ρE a = 0 := by
      have h3 := congrArg (Module.End.baseChangeHom (ZMod p) E M) h1
      rw [map_sum, map_zero] at h3
      exact h3
    have h3 := LinearMap.congr_fun h2 v
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun (a : A) _ ↦ hv a a.property, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul E,
      LinearMap.zero_apply] at h3
    exact (smul_eq_zero.1 h3).resolve_left hcardA
  -- the weights
  let Ω := {χ : A → E // ∃ v : E ⊗[ZMod p] M, v ≠ 0 ∧ ∀ a : A, ρE a v = χ a • v}
  have hnt : Nontrivial (E ⊗[ZMod p] M) := by
    refine Module.nontrivial_of_finrank_pos (R := E) ?_
    rw [Module.finrank_baseChange]; exact finrank_pos
  obtain ⟨χ₀⟩ : Nonempty Ω := by
    obtain ⟨χ, v, hv, h⟩ := exists_common_eigenvector (fun a : A ↦ ρE a) fun a b ↦ by
      rw [← map_mul, ← map_mul, hAc a a.property b b.property]
    exact ⟨⟨χ, v, hv, h⟩⟩
  choose v hv0 hv using fun χ : Ω ↦ χ.property
  have hli : LinearIndependent E v := linearIndependent_of_eigen (fun a : A ↦ ρE a)
    (fun χ : Ω ↦ χ.val) v hv0 hv Subtype.val_injective
  have hΩ : Finite Ω := hli.finite
  have hcard : Nat.card Ω ≤ finrank (ZMod p) M := by
    have := Fintype.ofFinite Ω
    rw [Nat.card_eq_fintype_card, ← Module.finrank_baseChange (R := E) (M' := M)]
    exact hli.fintype_card_le_finrank
  -- weights are nontrivial characters
  have hsmul : ∀ (χ : Ω) (a b : E), a • v χ = b • v χ → a = b := fun χ a b h ↦
    smul_left_injective E (hv0 χ) h
  have hmul : ∀ (χ : Ω) (a b : A), χ.val (a * b) = χ.val a * χ.val b := by
    intro χ a b
    refine hsmul χ _ _ ?_
    rw [← hv, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hv, map_smul, hv, smul_smul, mul_comm]
  have hone : ∀ χ : Ω, χ.val 1 = 1 := by
    intro χ
    refine hsmul χ _ _ ?_
    rw [← hv, Subgroup.coe_one, map_one, one_smul, one_apply_eq_self]
  have hne : ∀ χ : Ω, ∃ a, χ.val a ≠ 1 := by
    intro χ
    by_contra h
    push Not at h
    exact hv0 χ (hAfix _ fun a ha ↦ by rw [show a = (⟨a, ha⟩ : A) from rfl, hv, h, one_smul])
  have hpow : ∀ (χ : Ω) (a : A) (k : ℕ), χ.val (a ^ k) = χ.val a ^ k := by
    intro χ a k
    induction k with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
  -- the permutation induced by `w`
  let c : A → A := fun a ↦ ⟨w⁻¹ * a * w, hwA a a.property⟩
  have hcinj : Function.Injective c := by
    intro a b h
    have h1 : w⁻¹ * (a : Γ) * w = w⁻¹ * b * w := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  have hcsurj : Function.Surjective c := Finite.injective_iff_surjective.1 hcinj
  have hciter : ∀ (k : ℕ) (a : A), ((c^[k] a : A) : Γ) = (w ^ k)⁻¹ * a * w ^ k := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply, ih, pow_succ']
      change (w ^ k)⁻¹ * (w⁻¹ * a * w) * w ^ k = _
      group
  let W : Ω → Ω := fun χ ↦ ⟨χ.val ∘ c, ρE w (v χ), fun h ↦ hv0 χ (hinj w _ h), fun a ↦ by
    rw [Function.comp_apply, ← map_smul, ← hv, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul]
    congr 2
    change (a : Γ) * w = w * (w⁻¹ * a * w)
    group⟩
  have hWinj : Function.Injective W := by
    intro χ χ' h
    refine Subtype.ext (funext fun a ↦ ?_)
    obtain ⟨b, rfl⟩ := hcsurj a
    exact congrFun (congrArg Subtype.val h) b
  have hWiter : ∀ (k : ℕ) (χ : Ω), (W^[k] χ).val = χ.val ∘ c^[k] := by
    intro k
    induction k with
    | zero => intro χ; rfl
    | succ k ih =>
      intro χ
      rw [Function.iterate_succ_apply', Function.iterate_succ]
      change (W^[k] χ).val ∘ c = _
      rw [ih]; rfl
  have hx1 : x ∣ Nat.card Ω := by
    refine dvd_card_of_periods (Equiv.ofBijective W (Finite.injective_iff_bijective.1 hWinj)) x
      fun k χ h ↦ ?_
    have h1 : W^[k] χ = χ := by
      rw [← Equiv.Perm.iterate_eq_pow] at h; exact h
    by_contra hk
    have hj0 : 0 < k % x := Nat.pos_of_ne_zero fun h ↦ hk (Nat.dvd_of_mod_eq_zero h)
    have hjx : k % x < x := Nat.mod_lt _ hx
    have hwk : w ^ k = w ^ (k % x) := by
      conv_lhs => rw [← Nat.div_add_mod k x, pow_add, pow_mul, hw, one_pow, one_mul]
    -- `a ↦ a⁻¹ (w^{-k} a w^k)` is a bijection of `A`, on which `χ` is trivial
    let g : A → A := fun a ↦ a⁻¹ * c^[k] a
    have hginj : Function.Injective g := by
      intro a b hab
      have h2 : (a : Γ)⁻¹ * ((w ^ k)⁻¹ * a * w ^ k) = (b : Γ)⁻¹ * ((w ^ k)⁻¹ * b * w ^ k) := by
        have := congrArg Subtype.val hab
        simpa only [g, Subgroup.coe_mul, Subgroup.coe_inv, hciter] using this
      have h3 : (a * b⁻¹ : Γ) * w ^ k = w ^ k * (a * b⁻¹ : Γ) := by
        exact conj_aux h2
      rw [hwk] at h3
      have h4 := hfree _ hj0 hjx _ (A.mul_mem a.property (A.inv_mem b.property)) h3
      exact Subtype.ext (mul_inv_eq_one.1 h4)
    obtain ⟨a, ha⟩ := hne χ
    obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.1 hginj a
    refine ha ?_
    have h2 : χ.val (c^[k] b) = χ.val b := by
      have := congrFun (hWiter k χ) b
      rw [h1] at this
      exact this.symm
    simp only [g]
    rw [hmul, h2, ← hmul, inv_mul_cancel, hone]
  -- Frobenius
  let fr : E →ₗ[ZMod p] E := (FiniteField.frobeniusAlgHom (ZMod p) E).toLinearMap
  have hfr : ∀ e, fr e = e ^ p := fun e ↦ by
    change e ^ Fintype.card (ZMod p) = e ^ p
    rw [ZMod.card]
  let Φ : E ⊗[ZMod p] M →ₗ[ZMod p] E ⊗[ZMod p] M := fr.rTensor M
  have hΦinj : Function.Injective Φ := Module.Flat.rTensor_preserves_injective_linearMap fr
    (FiniteField.frobeniusAlgHom (ZMod p) E).injective
  have hΦs : ∀ (e : E) u, Φ (e • u) = e ^ p • Φ u := by
    intro e u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul e' m =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', hfr, hfr,
        smul_eq_mul, smul_eq_mul, mul_pow]
    | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  have hΦρ : ∀ g u, Φ (ρE g u) = ρE g (Φ u) := by
    intro g u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul e' m => rw [hρE, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hρE]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  let F : Ω → Ω := fun χ ↦ ⟨fun a ↦ χ.val a ^ p, Φ (v χ),
    fun h ↦ hv0 χ (hΦinj (h.trans (map_zero Φ).symm)), fun a ↦ by rw [← hΦρ, hv, hΦs]⟩
  have hFinj : Function.Injective F := by
    intro χ χ' h
    refine Subtype.ext (funext fun a ↦ ?_)
    have h1 : χ.val a ^ p = χ'.val a ^ p := congrFun (congrArg Subtype.val h) a
    exact frobenius_inj E p h1
  have hFiter : ∀ (k : ℕ) (χ : Ω) (a : A), (F^[k] χ).val a = χ.val a ^ p ^ k := by
    intro k
    induction k with
    | zero => intro χ a; simp
    | succ k ih =>
      intro χ a
      rw [Function.iterate_succ_apply']
      change (F^[k] χ).val a ^ p = _
      rw [ih, ← pow_mul, pow_succ]
  have hs1 : orderOf (p : ZMod s) ∣ Nat.card Ω := by
    refine dvd_card_of_periods (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hFinj)) _
      fun k χ h ↦ ?_
    have h1 : F^[k] χ = χ := by
      rw [← Equiv.Perm.iterate_eq_pow] at h; exact h
    obtain ⟨a, ha⟩ := hne χ
    have h2 : χ.val a ^ p ^ k = χ.val a := by rw [← hFiter, h1]
    obtain ⟨j, hj⟩ := hA a
    have h3 : χ.val a ^ s ^ j = 1 := by rw [← hpow, hj, hone]
    have h0 : χ.val a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero _ hs.out.ne_zero)] at h3
      exact zero_ne_one h3
    have h4 : χ.val a ^ (p ^ k - 1) = 1 := by
      have h5 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
      refine mul_right_cancel₀ h0 ?_
      rw [← pow_succ, Nat.sub_add_cancel h5, h2, one_mul]
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hs.out).1 (orderOf_dvd_of_pow_eq_one h3)
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hi
      exact ha hi
    have h5 : s ∣ p ^ k - 1 :=
      (dvd_pow_self s hi0).trans (hi ▸ orderOf_dvd_of_pow_eq_one h4)
    rw [orderOf_dvd_iff_pow_eq_one]
    have h6 := (ZMod.natCast_eq_zero_iff _ _).2 h5
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)] at h6
    push_cast at h6
    exact sub_eq_zero.1 h6
  have : Nonempty Ω := ⟨χ₀⟩
  exact (Nat.le_of_dvd Nat.card_pos (hco.mul_dvd_of_dvd_of_dvd hx1 hs1)).trans hcard

end Kourovka.Item4
