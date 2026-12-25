import KourovkaLean.Blueprint.T1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A matrix in `GL_3(F)` with irreducible characteristic polynomial (for Part T1, Lemma 2)

`E = F[X]/(χ)` is the field of the source; `Phi : E → M_3(F)` is its action on the natural module.
-/

namespace Kourovka.Blueprint.TD

open Polynomial Matrix Module

section
variable {F : Type} [Field F] [Finite F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

theorem card_adjoinRoot {g : F[X]} [Fact (Irreducible g)] :
    finrank F (AdjoinRoot g) = g.natDegree ∧ Module.Finite F (AdjoinRoot g) ∧
      Nat.card (AdjoinRoot g) = Nat.card F ^ g.natDegree := by
  have hg : g ≠ 0 := (Fact.out : Irreducible g).ne_zero
  let B := AdjoinRoot.powerBasis hg
  have h1 : finrank F (AdjoinRoot g) = g.natDegree := B.finrank
  haveI : Module.Finite F (AdjoinRoot g) := B.finite
  exact ⟨h1, inferInstance, by rw [Module.natCard_eq_pow_finrank (K := F), h1]⟩

/-- A root `a` of the characteristic polynomial of `M` in an extension satisfies `a^n = 1` if
`M^n = 1`; more generally `a^n` is a root of the characteristic polynomial of `M^n`. -/
theorem root_pow {L : Type} [Field L] [Algebra F L] {M : M3} {a : L}
    (h : eval₂ (algebraMap F L) a M.charpoly = 0) (n : ℕ) :
    ∃ v : Fin 3 → L, v ≠ 0 ∧ ((M ^ n).map (algebraMap F L)) *ᵥ v = a ^ n • v := by
  have h1 : (M.map (algebraMap F L)).charpoly.eval a = 0 := by
    rw [Matrix.charpoly_map, eval_map]; exact h
  rw [Matrix.eval_charpoly] at h1
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  rw [Matrix.sub_mulVec, sub_eq_zero] at h2
  have h3 : (M.map (algebraMap F L)) *ᵥ v = a • v := by
    rw [← h2, Matrix.scalar_apply]
    ext i; simp [Matrix.mulVec_diagonal]
  refine ⟨v, hv, ?_⟩
  have h4 : (M ^ n).map (algebraMap F L) = (M.map (algebraMap F L)) ^ n :=
    map_pow (algebraMap F L).mapMatrix M n
  rw [h4]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have : (M.map (algebraMap F L)) ^ n *ᵥ v = a ^ n • v := by
      refine ih ?_
      exact map_pow (algebraMap F L).mapMatrix M n
    rw [this, Matrix.mulVec_smul, h3, smul_smul, pow_succ]

theorem root_pow_eq_one {L : Type} [Field L] [Algebra F L] {M : M3} {a : L}
    (h : eval₂ (algebraMap F L) a M.charpoly = 0) {n : ℕ} (hn : M ^ n = 1) : a ^ n = 1 := by
  obtain ⟨v, hv, h1⟩ := root_pow h n
  rw [hn, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at h1
  by_contra h2
  have h3 : (a ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  exact hv ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2))

/-- The field `E`: the characteristic polynomial of an element of order `t^i`, `ord_t |F| = 3`, is
irreducible. -/
theorem irr_of_order {M : M3} {t i : ℕ} (ht : t.Prime)
    (hF : orderOf ((Nat.card F : ℕ) : ZMod t) = 3) (hpow : M ^ t ^ i = 1) (h1 : M ≠ 1) :
    Irreducible M.charpoly := by
  haveI := Fact.mk ht
  have hmon := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = 3 := by simp
  obtain ⟨g', hχ, hg'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly hmon.ne_zero 1
  set k := M.charpoly.rootMultiplicity 1
  have hg0 : g' ≠ 0 := by rintro rfl; exact hmon.ne_zero (by rw [hχ, mul_zero])
  by_cases hu : IsUnit g'
  · exfalso
    obtain ⟨p, hp⟩ := CharP.exists F
    haveI := hp
    have hpp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)
    haveI := Fact.mk hpp
    have hk : k ≤ 3 := by
      have h2 := congrArg natDegree hχ
      rw [hdeg, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hg0, natDegree_pow,
        natDegree_X_sub_C] at h2
      omega
    have h2 : (M - 1) ^ k = 0 := by
      have h3 := M.aeval_self_charpoly
      rw [hχ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one] at h3
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h4 := congrArg (aeval M) hw
      rw [map_mul, map_one] at h4
      calc (M - 1) ^ k = (M - 1) ^ k * (aeval M g' * aeval M w) := by rw [h4, mul_one]
        _ = 0 := by rw [← mul_assoc, h3, zero_mul]
    have h3 : (M - 1) ^ p ^ 2 = 0 := by
      refine pow_eq_zero_of_le ?_ h2
      have := Nat.pow_le_pow_left hpp.two_le 2
      omega
    rw [sub_pow_char_pow_of_commute (p := p) (h := Commute.one_right M), one_pow, sub_eq_zero] at h3
    have hpt : Nat.Coprime (p ^ 2) (t ^ i) := by
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp ht).2 ?_)
      rintro rfl
      have h5 : ((Nat.card F : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        haveI := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact (CharP.cast_eq_zero_iff F p _).1 (FiniteField.cast_card_eq_zero F)
      rw [h5, orderOf_zero] at hF; omega
    have h6 := orderOf_dvd_of_pow_eq_one h3
    have h7 := orderOf_dvd_of_pow_eq_one hpow
    have h8 := Nat.dvd_gcd h6 h7
    rw [hpt, Nat.dvd_one, orderOf_eq_one_iff] at h8
    exact h1 h8
  · obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
    haveI := Fact.mk hg
    have hgχ : g ∣ M.charpoly := hχ ▸ hgd.mul_left _
    obtain ⟨-, hfin, hcard⟩ := card_adjoinRoot (g := g)
    set a := AdjoinRoot.root g
    have ha0 : eval₂ (algebraMap F (AdjoinRoot g)) a M.charpoly = 0 := by
      obtain ⟨w, hw⟩ := hgχ
      rw [hw, eval₂_mul]
      have : eval₂ (algebraMap F (AdjoinRoot g)) a g = 0 := AdjoinRoot.eval₂_root g
      rw [this, zero_mul]
    have hapow := root_pow_eq_one ha0 hpow
    have ha1 : a ≠ 1 := by
      intro h2
      have h3 : g ∣ X - C 1 := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one, sub_eq_zero]
        exact h2
      exact hg' ((hg.dvd_symm (irreducible_X_sub_C (1 : F)) h3).trans hgd)
    haveI : Finite (AdjoinRoot g) := Module.finite_of_finite F
    haveI := Fintype.ofFinite (AdjoinRoot g)
    have ha : a ≠ 0 := by
      rintro h2; rw [h2, zero_pow (pow_ne_zero _ ht.ne_zero)] at hapow; exact zero_ne_one hapow
    have h3 := FiniteField.pow_card_sub_one_eq_one a ha
    rw [← Nat.card_eq_fintype_card, hcard] at h3
    have h4 : t ∣ Nat.card F ^ g.natDegree - 1 := by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow ht).1 (orderOf_dvd_of_pow_eq_one hapow)
      have hj0 : j ≠ 0 := by
        rintro rfl; exact ha1 (orderOf_eq_one_iff.1 (by simpa using hj))
      exact (hj ▸ dvd_pow_self t hj0).trans (orderOf_dvd_of_pow_eq_one h3)
    have h5 : 3 ∣ g.natDegree := by
      rw [← hF, orderOf_dvd_iff_pow_eq_one]
      have h6 := (ZMod.natCast_eq_zero_iff _ _).2 h4
      rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)] at h6
      push_cast at h6; exact sub_eq_zero.1 h6
    have h6 : 3 ≤ g.natDegree := Nat.le_of_dvd hg.natDegree_pos h5
    exact (associated_of_dvd_of_natDegree_le hgχ hmon.ne_zero (by omega)).irreducible hg

/-! ### The map `Phi` -/

variable (M : Matrix (Fin 3) (Fin 3) F)

/-- `E = F[X]/(χ_M)`. -/
abbrev EE : Type := AdjoinRoot M.charpoly

noncomputable def Phi : EE M →ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  Ideal.Quotient.liftₐ (Ideal.span {M.charpoly}) (aeval M) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, M.aeval_self_charpoly, zero_mul])

theorem Phi_mk (p : F[X]) : Phi M (AdjoinRoot.mk _ p) = aeval M p := rfl

theorem Phi_root : Phi M (AdjoinRoot.root _) = M := (Phi_mk M X).trans (aeval_X M)

theorem Phi_commute {N : M3} (h : Commute N M) (e : EE M) : Commute N (Phi M e) := by
  induction e using AdjoinRoot.induction_on with
  | ih p =>
    rw [Phi_mk]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n a =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right a N).mul_right (h.pow_right n)

variable [hirr : Fact (Irreducible M.charpoly)]

theorem Phi_injective : Function.Injective (Phi M) := (Phi M).toRingHom.injective

theorem finrank_EE : finrank F (EE M) = 3 := by
  rw [(card_adjoinRoot (g := M.charpoly)).1]; simp

instance : Module.Finite F (EE M) := (card_adjoinRoot (g := M.charpoly)).2.1

instance : Finite (EE M) := Module.finite_of_finite F

theorem card_EE : Nat.card (EE M) = Nat.card F ^ 3 := by
  rw [(card_adjoinRoot (g := M.charpoly)).2.2]; simp

/-- The centralizer of `M` is `Phi E`. -/
theorem Phi_surj {N : M3} (h : Commute N M) : ∃ e, Phi M e = N := by
  let v0 : Fin 3 → F := Pi.single 0 1
  have hv0 : v0 ≠ 0 := by simp [v0]
  let L : EE M →ₗ[F] (Fin 3 → F) :=
    { toFun := fun e ↦ Phi M e *ᵥ v0
      map_add' := fun a b ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun a b ↦ by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    by_contra h0
    refine hv0 ?_
    have h1 : Phi M e⁻¹ *ᵥ (Phi M e *ᵥ v0) = v0 := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel₀ h0, map_one, Matrix.one_mulVec]
    rw [← h1, show Phi M e *ᵥ v0 = 0 from he, Matrix.mulVec_zero]
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_EE]; simp)).1 hL
  obtain ⟨e, he⟩ := hs (N *ᵥ v0)
  replace he : Phi M e *ᵥ v0 = N *ᵥ v0 := he
  refine ⟨e, ?_⟩
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  obtain ⟨f, hf⟩ := hs (Pi.single i 1)
  rw [← show Phi M f *ᵥ v0 = Pi.single i 1 from hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← map_mul, mul_comm e f, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec,
    (Phi_commute M h f).eq]

/-- Elements commuting with a nonscalar `Phi e` commute with `M`. -/
theorem commute_of_nonscalar {N : M3} {e : EE M} (he : ∀ a : F, e ≠ algebraMap F _ a)
    (h : Commute N (Phi M e)) : Commute N M := by
  have hsimple := Subalgebra.isSimpleOrder_of_finrank_prime F (EE M)
    (by rw [finrank_EE]; exact Nat.prime_three)
  have htop : Algebra.adjoin F {e} = ⊤ := by
    refine (hsimple.eq_bot_or_eq_top _).resolve_left fun h1 ↦ ?_
    have h2 : e ∈ Algebra.adjoin F {e} := Algebra.subset_adjoin rfl
    rw [h1, Algebra.mem_bot] at h2
    obtain ⟨a, ha⟩ := h2
    exact he a ha.symm
  have h3 : ∀ x ∈ Algebra.adjoin F {e}, Commute N (Phi M x) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h
    | algebraMap a => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right a N
    | add x y _ _ h1 h2 => rw [map_add]; exact h1.add_right h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact h1.mul_right h2
  have h4 := h3 (AdjoinRoot.root _) (htop ▸ Algebra.mem_top)
  rwa [Phi_root] at h4

/-! ### Elements of determinant 1, and unitary elements -/

/-- The determinant on `Eˣ`. -/
noncomputable def detE : (EE M)ˣ →* Fˣ :=
  Units.map ((Matrix.detMonoidHom : M3 →* F).comp (Phi M : EE M →* M3))

theorem detE_val (u : (EE M)ˣ) : ((detE M u : Fˣ) : F) = (Phi M u).det := rfl

theorem card_units_EE : Nat.card (EE M)ˣ = Nat.card F ^ 3 - 1 := by
  rw [Nat.card_units, card_EE]

/-- `ε = 1`: at least `q² + q + 1` elements of `Eˣ` have determinant 1. -/
theorem card_det_one : Nat.card F ^ 3 - 1 ≤ Nat.card (detE M).ker * (Nat.card F - 1) := by
  rw [← card_units_EE M, ← Subgroup.card_mul_index (detE M).ker, Subgroup.index_ker, ← Nat.card_units]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)

variable {p f : ℕ} [hpf : Fact p.Prime] [CharP F p]

/-- The adjoint of `Phi e` for the form `J`, twisted by the `q`-power map, is `Phi (e^{q³})`. -/
theorem adjoint_Phi (hF : Nat.card F = (p ^ f) ^ 2) {J : M3} (hJ : IsUnit J.det)
    (hM : ((M.map (· ^ p ^ f)).transpose * J * M) = J) (hM1 : M ^ ((p ^ f) ^ 3 + 1) = 1) (e : EE M) :
    ((Phi M e).map (· ^ p ^ f)).transpose * J = J * Phi M (e ^ (p ^ f) ^ 3) := by
  haveI : CharP (EE M) p := charP_of_injective_algebraMap (algebraMap F (EE M)).injective p
  have hJ1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
  have hJ2 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  let σ : F →+* F := iterateFrobenius F p f
  have hσ : ∀ N : M3, N.map (· ^ p ^ f) = N.map σ := fun N ↦ by
    ext i j; simp [σ, iterateFrobenius_def]
  let Ψ : EE M →+* M3 :=
    { toFun := fun e ↦ J⁻¹ * ((Phi M e).map σ).transpose * J
      map_one' := by
        rw [map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, mul_one, hJ1]
      map_zero' := by
        rw [map_zero, Matrix.map_zero _ (map_zero _), Matrix.transpose_zero, mul_zero, zero_mul]
      map_mul' := fun a b ↦ by
        rw [mul_comm a b, map_mul, Matrix.map_mul, Matrix.transpose_mul]
        calc _ = J⁻¹ * ((Phi M a).map σ).transpose * 1 * ((Phi M b).map σ).transpose * J := by
              rw [mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hJ2]; simp only [Matrix.mul_assoc]
      map_add' := fun a b ↦ by
        rw [map_add, Matrix.map_add _ (map_add σ), Matrix.transpose_add, mul_add, add_mul] }
  let Θ : EE M →+* M3 := (Phi M).toRingHom.comp (iterateFrobenius (EE M) p (f * 3))
  have hΘ : ∀ e, Θ e = Phi M (e ^ (p ^ f) ^ 3) := fun e ↦ by
    simp only [Θ, RingHom.comp_apply, iterateFrobenius_def, pow_mul]; rfl
  have key : Ψ = Θ := by
    refine RingHom.ext fun e ↦ ?_
    induction e using AdjoinRoot.induction_on with
    | ih P =>
      have h1 : ∀ a : F, Ψ (algebraMap F _ a) = Θ (algebraMap F _ a) := by
        intro a
        rw [hΘ, ← map_pow, AlgHom.commutes]
        change J⁻¹ * ((Phi M (algebraMap F _ a)).map σ).transpose * J = _
        rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal,
          Matrix.diagonal_map (map_zero σ), Matrix.diagonal_transpose]
        have h2 : a ^ (p ^ f) ^ 3 = σ a := by
          haveI := Fintype.ofFinite F
          have h3 : a ^ (p ^ f) ^ 2 = a := by
            rw [← hF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card a
          rw [pow_succ, pow_mul, h3, iterateFrobenius_def]
        have h3 : (diagonal fun m ↦ σ ((algebraMap F (Fin 3 → F)) a m)) =
            Matrix.scalar (Fin 3) (σ a) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.scalar_apply]
        have h4 : (diagonal ((algebraMap F (Fin 3 → F)) (a ^ (p ^ f) ^ 3)) : M3) =
            Matrix.scalar (Fin 3) (σ a) := by
          rw [h2]; ext i j; simp [Matrix.diagonal_apply, Matrix.scalar_apply]
        have h5 : (diagonal fun m ↦ σ ((algebraMap F (Fin 3 → F)) a m)) * J =
            J * Matrix.scalar (Fin 3) (σ a) := by
          rw [h3]; exact (Matrix.scalar_commute (σ a) (fun r ↦ mul_comm _ _) J).eq
        rw [h4, mul_assoc]
        erw [h5]
        rw [← mul_assoc, hJ1, one_mul]
      have h2 : Ψ (AdjoinRoot.root _) = Θ (AdjoinRoot.root _) := by
        have h3 : Ψ (AdjoinRoot.root _) * M = 1 := by
          change J⁻¹ * ((Phi M (AdjoinRoot.root _)).map σ).transpose * J * M = 1
          rw [Phi_root, mul_assoc, mul_assoc, ← mul_assoc _ J M, ← hσ, hM, hJ1]
        have h4 : Θ (AdjoinRoot.root _) * M = 1 := by
          rw [hΘ, map_pow, Phi_root, ← pow_succ, hM1]
        have h5 : M * (M ^ ((p ^ f) ^ 3)) = 1 := by rw [← pow_succ', hM1]
        calc Ψ (AdjoinRoot.root _) = Ψ (AdjoinRoot.root _) * M * M ^ ((p ^ f) ^ 3) := by
              rw [mul_assoc, h5, mul_one]
          _ = Θ (AdjoinRoot.root _) * M * M ^ ((p ^ f) ^ 3) := by rw [h3, h4]
          _ = _ := by rw [mul_assoc, h5, mul_one]
      induction P using Polynomial.induction_on' with
      | add P R hP hR => rw [map_add, map_add, map_add, hP, hR]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
          map_mul, map_pow, map_pow, h2]
        congr 1
        exact h1 a
  have h1 := RingHom.congr_fun key e
  rw [hΘ] at h1
  rw [← h1, hσ]
  change _ = J * (J⁻¹ * ((Phi M e).map σ).transpose * J)
  rw [← mul_assoc, ← mul_assoc, hJ2, one_mul]

/-- `ε = -1`: at least `q² - q + 1` elements `e` with `e^{q³+1} = 1` have determinant 1. -/
theorem card_unitary (hf : f ≠ 0) (hF : Nat.card F = (p ^ f) ^ 2) {J : M3} (hJ : IsUnit J.det)
    (hM : ((M.map (· ^ p ^ f)).transpose * J * M) = J) (hM1 : M ^ ((p ^ f) ^ 3 + 1) = 1) :
    (p ^ f) ^ 3 + 1 ≤ Nat.card ↥((detE M).ker ⊓ (powMonoidHom ((p ^ f) ^ 3 + 1) :
      (EE M)ˣ →* (EE M)ˣ).ker) * (p ^ f + 1) := by
  set q := p ^ f with hq
  have hq1 : 1 < q := Nat.one_lt_pow hf hpf.out.one_lt
  set V := (powMonoidHom (q ^ 3 + 1) : (EE M)ˣ →* (EE M)ˣ).ker with hV
  have hVc : Nat.card V = q ^ 3 + 1 := by
    rw [hV, IsCyclic.card_powMonoidHom_ker, card_units_EE, hF]
    refine Nat.gcd_eq_right ?_
    refine ⟨q ^ 3 - 1, ?_⟩
    rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul]
    simpa using Nat.sq_sub_sq (q ^ 3) 1
  -- the determinant of a unitary element
  have hdet : ∀ u ∈ V, detE M u ∈ (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker := by
    intro u hu
    have h1 : ((u : EE M)) ^ (q ^ 3 + 1) = 1 := by
      have := congrArg (Units.val) (MonoidHom.mem_ker.1 hu); simpa using this
    have h2 := adjoint_Phi M hF hJ hM hM1 (u : EE M)
    have h3 : ((Phi M u).map (· ^ q)).transpose * J * Phi M u = J := by
      rw [h2, mul_assoc, ← map_mul, ← pow_succ, h1, map_one, mul_one]
    have h4 := congrArg Matrix.det h3
    have h5 : ((Phi M (u : EE M)).map (· ^ q)).det = (Phi M u).det ^ q := by
      have h6 : (Phi M (u : EE M)).map (· ^ q) = (iterateFrobenius F p f).mapMatrix (Phi M u) := by
        ext i j; simp [iterateFrobenius_def, hq]
      rw [h6, ← RingHom.map_det, iterateFrobenius_def]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h5] at h4
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, detE_val, Units.val_one, pow_succ]
    refine mul_right_cancel₀ hJ.ne_zero ?_
    calc (Phi M (u : EE M)).det ^ q * (Phi M (u : EE M)).det * J.det =
          (Phi M (u : EE M)).det ^ q * J.det * (Phi M (u : EE M)).det := by ring
      _ = 1 * J.det := by rw [h4, one_mul]
  let δ : V →* Fˣ := (detE M).comp V.subtype
  have h1 : Nat.card δ.ker * δ.ker.index = q ^ 3 + 1 := by rw [Subgroup.card_mul_index, hVc]
  have h2 : δ.ker.index ≤ q + 1 := by
    rw [Subgroup.index_ker]
    have h3 : δ.range ≤ (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker := by
      rintro _ ⟨u, rfl⟩; exact hdet u u.2
    refine (Subgroup.card_le_of_le h3).trans ?_
    rw [IsCyclic.card_powMonoidHom_ker]
    exact Nat.gcd_le_right _ (by omega)
  have h3 : Nat.card δ.ker = Nat.card ↥((detE M).ker ⊓ V) := by
    refine Nat.card_congr ⟨fun u ↦ ⟨u.1.1, MonoidHom.mem_ker.1 u.2, u.1.2⟩,
      fun u ↦ ⟨⟨u.1, u.2.2⟩, u.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← h3, ← h1]
  exact Nat.mul_le_mul_left _ h2

end

end Kourovka.Blueprint.TD
