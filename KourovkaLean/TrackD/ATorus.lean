import KourovkaLean.TrackD.Torus3
import KourovkaLean.TrackD.PSLNum
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.IntegralDomain

/-!
# TEXT A, 1.5: the torus of order `q² + 1` in `Sp(4,q)`, matrices

`M` has order `t`, a prime with `ord_t(q) = 4`. `E = F[X]/(χ_M)` is a field with `q^4` elements;
`Ph` is its action on the natural module. The adjoint of `Ph e` is `Ph (e^{q²})`.
-/

namespace Kourovka.Blueprint.TD

open Polynomial Matrix Module

section
variable {F : Type} [Field F] [Finite F]

local notation "ι4" => Fin 2 ⊕ Fin 2
local notation "MM" => Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F

theorem root4_pow_eq_one {L : Type} [Field L] [Algebra F L] {M : MM} {a : L}
    (h : eval₂ (algebraMap F L) a M.charpoly = 0) {n : ℕ} (hn : M ^ n = 1) : a ^ n = 1 := by
  have h1 : (M.map (algebraMap F L)).charpoly.eval a = 0 := by
    rw [Matrix.charpoly_map, eval_map]; exact h
  rw [Matrix.eval_charpoly] at h1
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  rw [Matrix.sub_mulVec, sub_eq_zero] at h2
  have h3 : (M.map (algebraMap F L)) *ᵥ v = a • v := by
    rw [← h2, Matrix.scalar_apply]
    ext i; simp [Matrix.mulVec_diagonal]
  have h4 : ∀ n : ℕ, (M.map (algebraMap F L)) ^ n *ᵥ v = a ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h3, smul_smul, pow_succ]
  have h5 := h4 n
  have h6 : (M ^ n).map (algebraMap F L) = (M.map (algebraMap F L)) ^ n :=
    map_pow (algebraMap F L).mapMatrix M n
  rw [← h6, hn, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at h5
  by_contra h7
  have h8 : (a ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h5, sub_self]
  exact hv ((smul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 h7))

/-- The characteristic polynomial of an element of order `t^i`, `ord_t |F| = 4`, is irreducible. -/
theorem irr4_of_order {M : MM} {t i : ℕ} (ht : t.Prime)
    (hF : orderOf ((Nat.card F : ℕ) : ZMod t) = 4) (hpow : M ^ t ^ i = 1) (h1 : M ≠ 1) :
    Irreducible M.charpoly := by
  haveI := Fact.mk ht
  have hmon := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = 4 := by simp
  obtain ⟨g', hχ, hg'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly hmon.ne_zero 1
  set k := M.charpoly.rootMultiplicity 1
  have hg0 : g' ≠ 0 := by rintro rfl; exact hmon.ne_zero (by rw [hχ, mul_zero])
  by_cases hu : IsUnit g'
  · exfalso
    obtain ⟨p, hp⟩ := CharP.exists F
    haveI := hp
    have hpp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)
    haveI := Fact.mk hpp
    have hk : k ≤ 4 := by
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
    have h8 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one hpow)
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
    have hapow := root4_pow_eq_one ha0 hpow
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
    have h5 : 4 ∣ g.natDegree := by
      rw [← hF, orderOf_dvd_iff_pow_eq_one]
      have h6 := (ZMod.natCast_eq_zero_iff _ _).2 h4
      rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)] at h6
      push_cast at h6; exact sub_eq_zero.1 h6
    have h6 : 4 ≤ g.natDegree := Nat.le_of_dvd hg.natDegree_pos h5
    exact (associated_of_dvd_of_natDegree_le hgχ hmon.ne_zero (by omega)).irreducible hg

/-! ### The map `Ph` -/

variable (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)

/-- `E = F[X]/(χ_M)`. -/
abbrev E4 : Type := AdjoinRoot M.charpoly

noncomputable def Ph : E4 M →ₐ[F] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  Ideal.Quotient.liftₐ (Ideal.span {M.charpoly}) (aeval M) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, M.aeval_self_charpoly, zero_mul])

theorem Ph_mk (p : F[X]) : Ph M (AdjoinRoot.mk _ p) = aeval M p := rfl

theorem Ph_root : Ph M (AdjoinRoot.root _) = M := (Ph_mk M X).trans (aeval_X M)

theorem Ph_commute {N : MM} (h : Commute N M) (e : E4 M) : Commute N (Ph M e) := by
  induction e using AdjoinRoot.induction_on with
  | ih p =>
    rw [Ph_mk]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n a =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right a N).mul_right (h.pow_right n)

variable [hirr : Fact (Irreducible M.charpoly)]

theorem Ph_injective : Function.Injective (Ph M) := (Ph M).toRingHom.injective

theorem finrank_E4 : finrank F (E4 M) = 4 := by
  rw [(card_adjoinRoot (g := M.charpoly)).1]; simp

instance finite_E4 : Module.Finite F (E4 M) := (card_adjoinRoot (g := M.charpoly)).2.1

instance finite_E4' : Finite (E4 M) := Module.finite_of_finite F

theorem card_E4 : Nat.card (E4 M) = Nat.card F ^ 4 := by
  rw [(card_adjoinRoot (g := M.charpoly)).2.2]; simp

/-- The centralizer of `M` is `Ph E`. -/
theorem Ph_surj {N : MM} (h : Commute N M) : ∃ e, Ph M e = N := by
  let v0 : ι4 → F := Pi.single (.inl 0) 1
  have hv0 : v0 ≠ 0 := by simp [v0]
  let L : E4 M →ₗ[F] (ι4 → F) :=
    { toFun := fun e ↦ Ph M e *ᵥ v0
      map_add' := fun a b ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun a b ↦ by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    by_contra h0
    refine hv0 ?_
    have h1 : Ph M e⁻¹ *ᵥ (Ph M e *ᵥ v0) = v0 := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel₀ h0, map_one, Matrix.one_mulVec]
    rw [← h1, show Ph M e *ᵥ v0 = 0 from he, Matrix.mulVec_zero]
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_E4]; simp)).1 hL
  obtain ⟨e, he⟩ := hs (N *ᵥ v0)
  replace he : Ph M e *ᵥ v0 = N *ᵥ v0 := he
  refine ⟨e, ?_⟩
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  obtain ⟨f, hf⟩ := hs (Pi.single i 1)
  rw [← show Ph M f *ᵥ v0 = Pi.single i 1 from hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← map_mul, mul_comm e f, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec,
    (Ph_commute M h f).eq]

/-- The adjoint of `Ph e` for the symplectic form is `Ph (e^{q²})`. -/
theorem adjoint_Ph (hM : M.transpose * Matrix.J (Fin 2) F * M = Matrix.J (Fin 2) F)
    (hM1 : M ^ (Nat.card F ^ 2 + 1) = 1) (e : E4 M) :
    (Ph M e).transpose * Matrix.J (Fin 2) F = Matrix.J (Fin 2) F * Ph M (e ^ Nat.card F ^ 2) := by
  set J := Matrix.J (Fin 2) F with hJd
  obtain ⟨p, hc⟩ := CharP.exists F
  haveI := hc
  haveI hpf : Fact p.Prime :=
    ⟨(CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)⟩
  haveI := Fintype.ofFinite F
  obtain ⟨⟨f, hf0⟩, -, hf⟩ := FiniteField.card F p
  rw [PNat.mk_coe, ← Nat.card_eq_fintype_card] at hf
  haveI : CharP (E4 M) p := charP_of_injective_algebraMap (algebraMap F (E4 M)).injective p
  have hJu : IsUnit J.det := Matrix.isUnit_det_J (Fin 2) F
  have hJ1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJu
  have hJ2 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
  let Ψ : E4 M →+* MM :=
    { toFun := fun e ↦ J⁻¹ * (Ph M e).transpose * J
      map_one' := by rw [map_one, Matrix.transpose_one, mul_one, hJ1]
      map_zero' := by rw [map_zero, Matrix.transpose_zero, mul_zero, zero_mul]
      map_mul' := fun a b ↦ by
        rw [mul_comm a b, map_mul, Matrix.transpose_mul]
        calc _ = J⁻¹ * (Ph M a).transpose * 1 * (Ph M b).transpose * J := by
              rw [mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hJ2]; simp only [Matrix.mul_assoc]
      map_add' := fun a b ↦ by rw [map_add, Matrix.transpose_add, mul_add, add_mul] }
  let Θ : E4 M →+* MM := (Ph M).toRingHom.comp (iterateFrobenius (E4 M) p (f * 2))
  have hΘ : ∀ e, Θ e = Ph M (e ^ Nat.card F ^ 2) := fun e ↦ by
    simp only [Θ, RingHom.comp_apply, iterateFrobenius_def, pow_mul, hf]; rfl
  have key : Ψ = Θ := by
    refine RingHom.ext fun e ↦ ?_
    induction e using AdjoinRoot.induction_on with
    | ih P =>
      have h1 : ∀ a : F, Ψ (algebraMap F _ a) = Θ (algebraMap F _ a) := by
        intro a
        have h3 : a ^ Nat.card F ^ 2 = a := by
          rw [pow_two, pow_mul, Nat.card_eq_fintype_card, FiniteField.pow_card, FiniteField.pow_card]
        rw [hΘ, ← map_pow, AlgHom.commutes, h3]
        change J⁻¹ * (Ph M (algebraMap F _ a)).transpose * J = _
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
          Matrix.transpose_one, mul_smul_comm, mul_one, smul_mul_assoc, hJ1]
      have h2 : Ψ (AdjoinRoot.root _) = Θ (AdjoinRoot.root _) := by
        have h3 : Ψ (AdjoinRoot.root _) * M = 1 := by
          change J⁻¹ * (Ph M (AdjoinRoot.root _)).transpose * J * M = 1
          rw [Ph_root, mul_assoc, mul_assoc, ← mul_assoc _ J M, hM, hJ1]
        have h4 : Θ (AdjoinRoot.root _) * M = 1 := by
          rw [hΘ, map_pow, Ph_root, ← pow_succ, hM1]
        have h5 : M * M ^ (Nat.card F ^ 2) = 1 := by rw [← pow_succ', hM1]
        calc Ψ (AdjoinRoot.root _) = Ψ (AdjoinRoot.root _) * M * M ^ (Nat.card F ^ 2) := by
              rw [mul_assoc, h5, mul_one]
          _ = Θ (AdjoinRoot.root _) * M * M ^ (Nat.card F ^ 2) := by rw [h3, h4]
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
  rw [← h1]
  change _ = J * (J⁻¹ * (Ph M e).transpose * J)
  rw [← mul_assoc, ← mul_assoc, hJ2, one_mul]

/-- `Ph e` is symplectic iff `e^{q²+1} = 1`. -/
theorem Ph_mem_iff (hM : M.transpose * Matrix.J (Fin 2) F * M = Matrix.J (Fin 2) F)
    (hM1 : M ^ (Nat.card F ^ 2 + 1) = 1) (e : E4 M) :
    Ph M e ∈ Matrix.symplecticGroup (Fin 2) F ↔ e ^ (Nat.card F ^ 2 + 1) = 1 := by
  have hJu : IsUnit (Matrix.J (Fin 2) F).det := Matrix.isUnit_det_J (Fin 2) F
  rw [SymplecticGroup.mem_iff', adjoint_Ph M hM hM1, mul_assoc, ← map_mul, ← pow_succ]
  constructor
  · intro h
    have h1 : Matrix.J (Fin 2) F * Ph M (e ^ (Nat.card F ^ 2 + 1)) = Matrix.J (Fin 2) F * 1 := by
      rw [h, mul_one]
    have h2 := congrArg ((Matrix.J (Fin 2) F)⁻¹ * ·) h1
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hJu, one_mul] at h2
    exact Ph_injective M (h2.trans (map_one _).symm)
  · intro h; rw [h, map_one, mul_one]

/-- The number of the elements commuting with `M` and conjugate to it is at most 4. -/
theorem roots_four : Nat.card {e : E4 M // eval₂ (algebraMap F (E4 M)) e M.charpoly = 0} ≤ 4 := by
  classical
  have hm := M.charpoly_monic
  set P := M.charpoly.map (algebraMap F (E4 M)) with hP
  have hP0 : P ≠ 0 := (hm.map _).ne_zero
  have hPd : P.natDegree = 4 := by rw [hP, natDegree_map]; simp
  have h1 : ∀ e : {e : E4 M // eval₂ (algebraMap F (E4 M)) e M.charpoly = 0},
      e.1 ∈ P.roots.toFinset := by
    rintro ⟨e, he⟩
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP, eval_map]; exact he
  have h2 := Nat.card_le_card_of_injective
    (fun e : {e : E4 M // eval₂ (algebraMap F (E4 M)) e M.charpoly = 0} ↦
      (⟨e.1, h1 e⟩ : P.roots.toFinset)) fun a b h ↦ by
      have h3 : a.1 = b.1 := by simpa using h
      exact Subtype.ext h3
  refine h2.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← hPd]
  exact (Multiset.toFinset_card_le _).trans (card_roots' P)

/-- If `Ph e` is conjugate to `M` then `e` is a root of `χ_M`. -/
theorem root_of_conj {e : E4 M} {A B : MM} (hAB : B * A = 1) (h : Ph M e = A * M * B) :
    eval₂ (algebraMap F (E4 M)) e M.charpoly = 0 := by
  refine Ph_injective M ?_
  rw [map_zero, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, h]
  have h1 : ∀ P : F[X], aeval (A * M * B) P = A * aeval M P * B := by
    intro P
    have h2 : ∀ n : ℕ, (A * M * B) ^ n = A * M ^ n * B := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, mul_one]
        exact (mul_eq_one_comm.1 hAB).symm
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc A * M ^ n * B * (A * M * B) = A * M ^ n * (B * A) * M * B := by simp only [mul_assoc]
          _ = _ := by rw [hAB, mul_one]; simp only [mul_assoc]
    induction P using Polynomial.induction_on' with
    | add P R hP hR => rw [map_add, map_add, hP, hR, mul_add, add_mul]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, h2, Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, one_mul, mul_smul_comm]
  rw [h1, M.aeval_self_charpoly, mul_zero, zero_mul]

end

end Kourovka.Blueprint.TD
