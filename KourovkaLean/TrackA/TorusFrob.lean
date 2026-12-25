import KourovkaLean.TrackA.TorusAlg
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.FieldTheory.Finite.Basic

/-!
# The entrywise Frobenius map of `GL_N(F̄_p)`, and Steinberg endomorphisms of subgroups
-/

namespace Kourovka.Blueprint

open Subgroup Allowed

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

instance charP_closure : CharP (AlgebraicClosure (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p

/-! ### Entries in finite fields -/

theorem pow_iter {x : k} {m : ℕ} (h : x ^ p ^ m = x) (n : ℕ) : x ^ p ^ (m * n) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem exists_frob_fix_one (x : k) : ∃ m : ℕ, 1 ≤ m ∧ x ^ p ^ m = x := by
  have hx : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.adjoin (ZMod p) {x}
  haveI : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hx
  haveI : Finite L := Module.finite_of_finite (ZMod p)
  haveI := Fintype.ofFinite L
  refine ⟨Module.finrank (ZMod p) L, Module.finrank_pos, ?_⟩
  have h1 : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h2 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : L)
  rw [h1] at h2
  exact congrArg (Subtype.val : L → k) h2

theorem exists_frob_fix (s : Finset k) : ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ s, x ^ p ^ m = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, h1⟩ := ih
    obtain ⟨n, hn, h2⟩ := exists_frob_fix_one a
    refine ⟨m * n, Nat.mul_pos hm hn, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact pow_iter h2 m
    · exact pow_iter (h1 x hx) n

/-! ### The Frobenius map -/

/-- The entrywise map `x ↦ x^(p^m)`. -/
noncomputable def frobGL (m : ℕ) : GL (Fin N) k →* GL (Fin N) k :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius k p m)

theorem frobGL_apply (m : ℕ) (g : GL (Fin N) k) (i j : Fin N) :
    ((frobGL m g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      (g : Matrix (Fin N) (Fin N) k) i j ^ p ^ m := rfl

theorem frobGL_add (m n : ℕ) (g : GL (Fin N) k) : frobGL (m + n) g = frobGL m (frobGL n g) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [frobGL_apply, frobGL_apply, frobGL_apply, ← pow_mul, ← pow_add, add_comm]

theorem frobGL_zero (g : GL (Fin N) k) : frobGL 0 g = g := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [frobGL_apply, pow_zero, pow_one]

theorem exists_frobGL_fix (s : Finset (GL (Fin N) k)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g ∈ s, frobGL m g = g := by
  classical
  obtain ⟨m, hm, h⟩ := exists_frob_fix (p := p) (s.biUnion fun g ↦
    Finset.univ.image fun ij : Fin N × Fin N ↦ (g : Matrix (Fin N) (Fin N) k) ij.1 ij.2)
  refine ⟨m, hm, fun g hg ↦ Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [frobGL_apply]
  exact h _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)

theorem finite_frobGL_fixed {m : ℕ} (hm : 1 ≤ m) : {g : GL (Fin N) k | frobGL m g = g}.Finite := by
  have h1 : {x : k | x ^ p ^ m = x}.Finite := by
    have h2 : (Polynomial.X ^ p ^ m - Polynomial.X : Polynomial k) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) hp.out.one_lt
    refine (Polynomial.finite_setOf_isRoot h2).subset fun x hx ↦ ?_
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X] at hx ⊢
    rw [hx, sub_self]
  haveI : Finite {x : k | x ^ p ^ m = x} := h1
  let f : {g : GL (Fin N) k | frobGL m g = g} → Fin N → Fin N → {x : k | x ^ p ^ m = x} :=
    fun g i j ↦ ⟨(g.1 : Matrix (Fin N) (Fin N) k) i j, by
      have := congrArg (fun g : GL (Fin N) k ↦ (g : Matrix (Fin N) (Fin N) k) i j) g.2
      simp only [frobGL_apply] at this
      exact this⟩
  have : Finite {g : GL (Fin N) k | frobGL m g = g} := by
    refine Finite.of_injective f fun a b hab ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    exact congrArg (fun g ↦ (g i j : k)) hab
  exact this

theorem isOfFinOrder_GL (g : GL (Fin N) k) : IsOfFinOrder g := by
  obtain ⟨m, hm, h⟩ := exists_frobGL_fix (p := p) {g}
  haveI : Finite ((frobGL (p := p) (N := N) m).eqLocus (MonoidHom.id _)) :=
    (finite_frobGL_fixed (p := p) (N := N) hm).to_subtype
  have h1 := isOfFinOrder_of_finite
    (⟨g, h g (Finset.mem_singleton_self g)⟩ : (frobGL (p := p) (N := N) m).eqLocus (MonoidHom.id _))
  obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val h2⟩

/-! ### Semisimple and unipotent elements -/

/-- A matrix with `u^n = 1`, `p ∤ n`, is diagonalizable. -/
theorem exists_diag {n : ℕ} (hn : ¬ p ∣ n) (u : GL (Fin N) k) (hu : u ^ n = 1) :
    ∃ P : GL (Fin N) k,
      Matrix.IsDiag ((P * u * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) := by
  classical
  let f : Module.End k (Fin N → k) := Matrix.toLin' (u : Matrix (Fin N) (Fin N) k)
  have hf : f ^ n = 1 := by
    have h1 := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
    change (Matrix.toLin' _) ^ n = 1
    rw [← Matrix.toLin'_pow, h1, Matrix.toLin'_one]; rfl
  have hss : f.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ n - Polynomial.C 1) ?_ (by simp [hf])
    exact (Polynomial.separable_X_pow_sub_C' p n 1 hn one_ne_zero).squarefree
  have htop := hss.iSup_eigenspace_eq_top
  let E : Set (Fin N → k) := {v | ∃ μ : k, f v = μ • v}
  have hE : Submodule.span k E = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ v hv ↦ Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 hv⟩
  obtain ⟨b, hbE, hbs, hbl⟩ := exists_linearIndependent k E
  let B : Module.Basis b k (Fin N → k) := Module.Basis.mk hbl (by rw [Subtype.range_coe, hbs, hE])
  haveI : Finite b := Module.Finite.finite_basis B
  haveI := Fintype.ofFinite b
  have hcard : Fintype.card b = Fintype.card (Fin N) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
  let B' : Module.Basis (Fin N) k (Fin N → k) := B.reindex (Fintype.equivOfCardEq hcard)
  have hB' : ∀ i, ∃ μ : k, f (B' i) = μ • B' i := fun i ↦ by
    have : B' i ∈ E := by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact hbE (Subtype.property _)
    exact this
  choose μ hμ using hB'
  let std := Pi.basisFun k (Fin N)
  let P : GL (Fin N) k := ⟨B'.toMatrix std, std.toMatrix B',
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨P, ?_⟩
  have h1 : ((P * u * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) =
      LinearMap.toMatrix B' B' f := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b' := std) (c' := std)]
    have h2 : LinearMap.toMatrix std std f = (u : Matrix (Fin N) (Fin N) k) :=
      LinearMap.toMatrix'_toLin' _
    rw [h2]; rfl
  rw [h1]
  intro i j hij
  rw [LinearMap.toMatrix_apply, hμ, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hij, smul_zero]

theorem diag_pow {P u : GL (Fin N) k}
    (h : Matrix.IsDiag ((P * u * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k)) (n : ℕ) :
    Matrix.IsDiag ((P * u ^ n * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) := by
  rw [← conj_pow, Units.val_pow_eq_pow_val, ← h.diagonal_diag, Matrix.diagonal_pow]
  exact Matrix.isDiag_diagonal _

theorem semisimple_of_pow {n : ℕ} (hn : ¬ p ∣ n) (u : GL (Fin N) k) (hu : u ^ n = 1) :
    IsSemisimpleElt u := by
  obtain ⟨P, hP⟩ := exists_diag hn u hu
  refine ⟨P, fun t ht ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (isOfFinOrder_GL u).mem_powers_iff_mem_zpowers.2 ht
  exact diag_pow hP j

theorem unip_of_pow {a : ℕ} (u : GL (Fin N) k) (hu : u ^ p ^ a = 1) : IsUnip u := by
  refine ⟨p ^ a, ?_⟩
  rcases isEmpty_or_nonempty (Fin N) with h | h
  · exact Matrix.ext fun i ↦ isEmptyElim i
  have h1 := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
  rw [sub_pow_char_pow_of_commute p a (Commute.one_right _), one_pow, h1, sub_self]

/-- In characteristic `p`, a diagonalizable group has no elements of order `p`. -/
theorem no_p_element {T : Subgroup (GL (Fin N) k)} (hT : IsDiagonalizable T) {t : GL (Fin N) k}
    (ht : t ∈ T) (h : t ^ p = 1) : t = 1 := by
  obtain ⟨P, hP⟩ := hT
  refine ext_dg hP ht T.one_mem fun i ↦ ?_
  have h1 : ∀ n : ℕ, dg P (t ^ n) i = dg P t i ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, dg_one]
    | succ n ih => rw [pow_succ, dg_mul hP (T.pow_mem ht n) ht, ih, pow_succ]
  have h2 := h1 p
  rw [h, dg_one] at h2
  rw [dg_one]
  have h3 : (dg P t i - 1) ^ p = 0 := by rw [sub_pow_char, ← h2, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h3)

/-! ### Steinberg endomorphisms -/

/-- The restriction of `F` to an `F`-stable subgroup. -/
noncomputable def restr {C H : Subgroup (GL (Fin N) k)} (F : H →* H) (hCH : C ≤ H)
    (h : ∀ x (hx : x ∈ C), (F ⟨x, hCH hx⟩ : GL (Fin N) k) ∈ C) : C →* C :=
  (H.subtype.comp (F.comp (inclusion hCH))).codRestrict C fun x ↦ h x x.2

theorem restr_iterate {C H : Subgroup (GL (Fin N) k)} (F : H →* H) (hCH : C ≤ H)
    (h : ∀ x (hx : x ∈ C), (F ⟨x, hCH hx⟩ : GL (Fin N) k) ∈ C) (n : ℕ) (x : C) :
    ((⇑(restr F hCH h))^[n] x : GL (Fin N) k) = ((⇑F)^[n] ⟨x, hCH x.2⟩ : H) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((F ⟨_, _⟩ : H) : GL (Fin N) k) = _
    exact congrArg (fun y ↦ ((F y : H) : GL (Fin N) k)) (Subtype.ext ih)

theorem steinberg_restr {C H : Subgroup (GL (Fin N) k)} {F : H →* H} (hF : IsSteinberg p F)
    (hCH : C ≤ H) (h : ∀ x (hx : x ∈ C), (F ⟨x, hCH hx⟩ : GL (Fin N) k) ∈ C) :
    IsSteinberg p (restr F hCH h) := by
  obtain ⟨⟨f, hf⟩, r, m, hr, hm, h1⟩ := hF
  refine ⟨⟨f, fun g i j ↦ hf ⟨g, hCH g.2⟩ i j⟩, r, m, hr, hm, fun g i j ↦ ?_⟩
  rw [restr_iterate]; exact h1 ⟨g, hCH g.2⟩ i j

theorem morphism_comp {H : Subgroup (GL (Fin N) k)} {F G : H →* H} (hF : IsMorphism F)
    (hG : IsMorphism G) : IsMorphism (F.comp G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  refine ⟨fun i j ↦ MvPolynomial.bind₁ (Sum.elim (fun ij ↦ g ij.1 ij.2)
    fun ij ↦ MvPolynomial.rename Sum.swap (g ij.1 ij.2)) (f i j), fun x i j ↦ ?_⟩
  rw [MonoidHom.comp_apply, hf, eval_bind]
  congr 1
  congr 1
  funext z
  rcases z with ij | ij
  · exact hg x ij.1 ij.2
  · change (((G x : GL (Fin N) k)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2 =
      MvPolynomial.eval _ (MvPolynomial.rename Sum.swap (g ij.1 ij.2))
    rw [MvPolynomial.eval_rename]
    have h1 := hg x⁻¹ ij.1 ij.2
    rw [map_inv] at h1
    refine h1.trans ?_
    congr 1
    congr 1
    funext z
    rcases z with z | z
    · rfl
    · simp

/-- The iterate `F^n` as an endomorphism. -/
def iter {H : Type*} [Group H] (F : H →* H) : ℕ → (H →* H)
  | 0 => MonoidHom.id H
  | n + 1 => F.comp (iter F n)

theorem iter_apply {H : Type*} [Group H] (F : H →* H) (n : ℕ) (x : H) : iter F n x = (⇑F)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem steinberg_iter {H : Subgroup (GL (Fin N) k)} {F : H →* H} (hF : IsSteinberg p F) {n : ℕ}
    (hn : 1 ≤ n) : IsSteinberg p (iter F n) := by
  refine ⟨?_, ?_⟩
  · induction n, hn using Nat.le_induction with
    | base => exact hF.1
    | succ n _ ih => exact morphism_comp hF.1 ih
  · obtain ⟨-, r, m, hr, hm, h1⟩ := hF
    refine ⟨r, m * n, hr, Nat.mul_pos hm hn, fun g i j ↦ ?_⟩
    have h2 : ∀ a : ℕ, ((⇑F)^[r * a] g : H).1 = frobGL (m * a) (g : GL (Fin N) k) := by
      intro a
      induction a with
      | zero => rw [mul_zero, mul_zero, frobGL_zero]; rfl
      | succ a ih =>
        rw [Nat.mul_succ, Nat.mul_succ, add_comm (r * a), Function.iterate_add_apply,
          add_comm (m * a), frobGL_add, ← ih]
        refine Units.ext (Matrix.ext fun i j ↦ ?_)
        rw [frobGL_apply]; exact h1 _ i j
    have h3 : (⇑(iter F n))^[r] g = (⇑F)^[r * n] g := by
      rw [show ⇑(iter F n) = (⇑F)^[n] from funext (iter_apply F n), ← Function.iterate_mul, mul_comm]
    rw [h3, h2, frobGL_apply]

/-- The entrywise Frobenius map on a stable subgroup. -/
noncomputable def frobSub (C : Subgroup (GL (Fin N) k)) (m : ℕ) (h : ∀ x ∈ C, frobGL m x ∈ C) :
    C →* C :=
  ((frobGL m).comp C.subtype).codRestrict C fun x ↦ h x x.2

theorem steinberg_frobSub (C : Subgroup (GL (Fin N) k)) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ x ∈ C, frobGL m x ∈ C) : IsSteinberg p (frobSub C m h) := by
  refine ⟨⟨fun i j ↦ MvPolynomial.X (.inl (i, j)) ^ p ^ m, fun g i j ↦ ?_⟩, 1, m, le_rfl, hm,
    fun g i j ↦ rfl⟩
  rw [map_pow, MvPolynomial.eval_X]; rfl

/-- The fixed points of a Steinberg endomorphism are finite. -/
theorem finite_fixedPts {H : Subgroup (GL (Fin N) k)} {F : H →* H} (hF : IsSteinberg p F) :
    Finite (fixedPts F) := by
  obtain ⟨-, r, m, hr, hm, h1⟩ := hF
  haveI : Finite {g : GL (Fin N) k | frobGL m g = g} := finite_frobGL_fixed hm
  let f : fixedPts F → {g : GL (Fin N) k | frobGL m g = g} := fun g ↦ ⟨(g : H), by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [frobGL_apply, ← h1 g i j]
    have h2 : (⇑F)^[r] (g : H) = g := Function.iterate_fixed g.2 r
    rw [h2]⟩
  exact Finite.of_injective f fun a b hab ↦ Subtype.ext (Subtype.ext
    (congrArg (Subtype.val : {g : GL (Fin N) k | frobGL m g = g} → GL (Fin N) k) hab))

end Kourovka.Blueprint
