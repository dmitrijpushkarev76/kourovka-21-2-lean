import KourovkaLean.Lib.Symplectic
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.LinearCombination

/-!
# Simple groups of isometries in characteristic 2 contain no transvections

The Dickson invariant is given by a formula in a symplectic basis: with `Q(x) = xᵀ β x` and
`N_A = Aᵀ β A + β` it is `D(A) = ∑ i, N_A (e_i, f_i)`.
-/

namespace Kourovka.Blueprint.Quad

open Matrix Module

section Mat

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

local notation "ι" => Fin n ⊕ Fin n
local notation "𝕁" => Matrix.J (Fin n) F

/-- `∑ i, N (e_i, f_i)`. -/
def half (N : Matrix ι ι F) : F := ∑ i : Fin n, N (.inl i) (.inr i)

omit [CharP F 2] in
theorem half_add (N N' : Matrix ι ι F) : half (N + N') = half N + half N' := by
  simp [half, Finset.sum_add_distrib]

theorem half_symm (U : Matrix ι ι F) : half (U + Uᵀ) = (𝕁 * U).trace := by
  have : ∀ i : Fin n, (𝕁 * U) (.inl i) (.inl i) = -U (.inr i) (.inl i) ∧
      (𝕁 * U) (.inr i) (.inr i) = U (.inl i) (.inr i) := by
    intro i
    constructor <;> simp [Matrix.J, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rw [half, Matrix.trace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, (this i).1, (this i).2, CharTwo.neg_eq]
  simp [add_comm]

theorem exists_half (N : Matrix ι ι F) (h1 : Nᵀ = N) (h2 : ∀ i, N i i = 0) :
    ∃ U : Matrix ι ι F, N = U + Uᵀ := by
  let e : ι ≃ Fin (n + n) := finSumFinEquiv
  refine ⟨Matrix.of fun p q ↦ if e p < e q then N p q else 0, ?_⟩
  ext p q
  have h3 : N q p = N p q := congrFun (congrFun h1 p) q
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy (e p) (e q) with h | h | h
  · simp [h, h.not_gt]
  · obtain rfl := e.injective h
    simp [h2]
  · simp [h, h.not_gt, h3]

theorem J_conj {A : Matrix ι ι F} (h : Aᵀ * 𝕁 * A = 𝕁) : A * 𝕁 * Aᵀ = 𝕁 :=
  SymplecticGroup.mem_iff.1 (SymplecticGroup.mem_iff'.2 h)

theorem half_conj {A N : Matrix ι ι F} (hA : Aᵀ * 𝕁 * A = 𝕁) (h1 : Nᵀ = N) (h2 : ∀ i, N i i = 0) :
    half (Aᵀ * N * A) = half N := by
  obtain ⟨U, rfl⟩ := exists_half N h1 h2
  have : Aᵀ * (U + Uᵀ) * A = Aᵀ * U * A + (Aᵀ * U * A)ᵀ := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, half_symm, half_symm]
  calc (𝕁 * (Aᵀ * U * A)).trace = (𝕁 * Aᵀ * U * A).trace := by simp only [Matrix.mul_assoc]
    _ = (A * (𝕁 * Aᵀ * U)).trace := Matrix.trace_mul_comm _ _
    _ = (A * 𝕁 * Aᵀ * U).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [J_conj hA]


/-- The defect of invariance of `β`. -/
def dfct {n : ℕ} (β A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := (Aᵀ * β) * A + β

omit [CharP F 2] in
theorem dot_eq (M : Matrix ι ι F) (p q : ι) : Pi.single p 1 ⬝ᵥ M *ᵥ Pi.single q 1 = M p q := by
  simp

theorem dfct_spec (β : Matrix ι ι F) (hβ : β + βᵀ = 𝕁) {A : Matrix ι ι F} (hA : Aᵀ * 𝕁 * A = 𝕁)
    (hQ : ∀ x : ι → F, (A *ᵥ x) ⬝ᵥ β *ᵥ (A *ᵥ x) = x ⬝ᵥ β *ᵥ x) :
    (dfct β A)ᵀ = dfct β A ∧ ∀ i, dfct β A i i = 0 := by
  constructor
  · have h1 : Aᵀ * (β + βᵀ) * A = β + βᵀ := by rw [hβ, hA]
    have h2 : βᵀ = β + 𝕁 := by
      rw [← hβ]; ext i j; simp [CharTwo.add_self_eq_zero, ← add_assoc]
    rw [dfct, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, h2, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hA]
    ext i j
    simp only [Matrix.add_apply]
    linear_combination 𝕁 i j * CharTwo.two_eq_zero (R := F)
  · intro i
    have h := hQ (Pi.single i 1)
    rw [dot_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec] at h
    have h2 : (Pi.single i 1 : ι → F) ᵥ* (Aᵀ * (β * A)) ⬝ᵥ Pi.single i 1 = β i i := h
    rw [← Matrix.dotProduct_mulVec, dot_eq] at h2
    rw [dfct, Matrix.add_apply, Matrix.mul_assoc, h2, CharTwo.add_self_eq_zero]

/-- A nonabelian simple group of isometries contains no transvection. -/
theorem no_transvection_mat (β : Matrix ι ι F) (hβ : β + βᵀ = 𝕁) {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) (ρ : S →* Matrix ι ι F)
    (hA : ∀ s, (ρ s)ᵀ * 𝕁 * ρ s = 𝕁)
    (hQ : ∀ s, ∀ x : ι → F, (ρ s *ᵥ x) ⬝ᵥ β *ᵥ (ρ s *ᵥ x) = x ⬝ᵥ β *ᵥ x) (s : S) (v : ι → F)
    (hv : v ⬝ᵥ β *ᵥ v = 1) : ρ s ≠ 1 + vecMulVec v (𝕁 *ᵥ v) := by
  let D : S →* Multiplicative F :=
    { toFun := fun s ↦ .ofAdd (half (dfct β (ρ s)))
      map_one' := by
        have : dfct β (1 : Matrix ι ι F) = 0 := by
          ext i j; simp [dfct, CharTwo.add_self_eq_zero]
        rw [map_one, this]
        simp [half]
      map_mul' := fun s t ↦ by
        rw [← ofAdd_add]
        congr 1
        obtain ⟨h1, h2⟩ := dfct_spec β hβ (hA s) (hQ s)
        have h3 : dfct β (ρ (s * t)) = (ρ t)ᵀ * dfct β (ρ s) * ρ t + dfct β (ρ t) := by
          rw [map_mul, dfct, dfct, dfct, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
          ext i j
          simp only [Matrix.add_apply]
          linear_combination (-((ρ t)ᵀ * (β * ρ t)) i j) * CharTwo.two_eq_zero (R := F)
        rw [h3, half_add, half_conj (hA t) h1 h2] }
  have hD : ∀ s, D s = 1 := by
    rcases (inferInstance : D.ker.Normal).eq_bot_or_eq_top with h | h
    · obtain ⟨a, b, hab⟩ := hS
      exact absurd ((MonoidHom.ker_eq_bot_iff D).1 h (by rw [map_mul, map_mul, mul_comm])) hab
    · exact fun s ↦ MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top s)
  intro hs
  have h0 : half (dfct β (ρ s)) = 0 := Multiplicative.ofAdd.injective (hD s)
  set w := 𝕁 *ᵥ v with hw
  have hb : βᵀ *ᵥ v = β *ᵥ v + w := by
    rw [hw, ← hβ, Matrix.add_mulVec, ← add_assoc]
    ext i; simp [CharTwo.add_self_eq_zero]
  have hv' : v ᵥ* β = βᵀ *ᵥ v := (Matrix.mulVec_transpose β v).symm
  have h1 : dfct β (ρ s) = vecMulVec (β *ᵥ v) w + (vecMulVec (β *ᵥ v) w)ᵀ := by
    rw [hs, dfct, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hv', hb]
    have h2 : (β *ᵥ v + w) ⬝ᵥ v = 1 := by
      rw [← hb, ← hv', ← Matrix.dotProduct_mulVec, hv]
    ext i j
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, h2,
      MulOpposite.op_one, one_smul]
    linear_combination (β i j + w i * w j) * CharTwo.two_eq_zero (R := F)
  rw [h1, half_symm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, hw,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.J_transpose, Matrix.neg_mul,
    Matrix.J_squared, neg_neg, Matrix.vecMul_one, hv] at h0
  exact one_ne_zero h0

end Mat

section Space

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A symplectic system as a family. -/
def fam {ω : V →ₗ[F] V →ₗ[F] F} {m : ℕ} (s : Sys ω m) : Fin m ⊕ Fin m → V := Sum.elim s.1.1 s.1.2

theorem fam_form {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0) {m : ℕ} (s : Sys ω m)
    (p q : Fin m ⊕ Fin m) : ω (fam s p) (fam s q) = Matrix.J (Fin m) F p q := by
  rcases p with i | i <;> rcases q with j | j <;> obtain ⟨j1, j2, j3, j4⟩ := J_entries (K := F) i j
  · rw [j1]; exact (s.2 i j).1
  · rw [j4, alt_symm halt]
    have := (s.2 j i).2.2
    simp only [eq_comm (a := i)]
    exact congrArg Neg.neg this
  · rw [j3]; exact (s.2 i j).2.2
  · rw [j2]; exact (s.2 i j).2.1

theorem fam_coord {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0) {m : ℕ} (s : Sys ω m)
    (c : Fin m ⊕ Fin m → F) :
    (∀ i, ω (fam s (.inr i)) (∑ q, c q • fam s q) = c (.inl i)) ∧
      ∀ i, ω (fam s (.inl i)) (∑ q, c q • fam s q) = -c (.inr i) := by
  constructor <;> intro i <;> rw [map_sum, Fintype.sum_sum_type] <;>
    simp [fam_form halt, Matrix.J, Matrix.one_apply]

theorem fam_li {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0) {m : ℕ} (s : Sys ω m) :
    LinearIndependent F (fam s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  obtain ⟨h1, h2⟩ := fam_coord halt s c
  rcases q with i | i
  · rw [← h1 i, hc, map_zero]
  · rw [← neg_eq_zero, ← h2 i, hc, map_zero]

theorem fam_span [FiniteDimensional F V] {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0) {m : ℕ}
    (s : Sys ω m) (hm : finrank F V = 2 * m) : Submodule.span F (Set.range (fam s)) = ⊤ := by
  refine (fam_li halt s).span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_sum, Fintype.card_fin, hm, two_mul]

/-- A nonabelian simple group of isometries of a nondegenerate quadratic form in characteristic 2
contains no transvection. -/
theorem no_transvection [CharP F 2] [Finite F] [FiniteDimensional F V] (Q : QuadraticForm F V)
    (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0) {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) (ρ : S →* (V ≃ₗ[F] V)) (hρ : ∀ s v, Q (ρ s v) = Q v) (s : S)
    (v : V) (hv : Q v = 1) : ¬ ∀ x, ρ s x = x + QuadraticMap.polar Q x v • v := by
  classical
  intro hs
  let ω : V →ₗ[F] V →ₗ[F] F := QuadraticMap.polarBilin Q
  have hω : ∀ x y, ω x y = QuadraticMap.polar Q x y := fun x y ↦ rfl
  have halt : ∀ x, ω x x = 0 := fun x ↦ by
    rw [hω, QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero]
  have hsymm : ∀ x y, ω x y = ω y x := fun x y ↦ QuadraticMap.polar_comm Q x y
  obtain ⟨m, hm, hc⟩ := card_sys _ V ω halt (fun x h ↦ hnd x fun y ↦ by
    rw [← hω, hsymm]; exact h y) rfl
  have hpos : 0 < Nat.card (Sys ω m) := hc ▸ sysCount_pos Finite.one_lt_card m
  obtain ⟨b₀⟩ := (Nat.card_pos_iff.1 hpos).1
  let b : Basis (Fin m ⊕ Fin m) F V :=
    Basis.mk (fam_li halt b₀) (fam_span halt b₀ hm).ge
  have hb : ∀ p, b p = fam b₀ p := fun p ↦ by simp [b]
  -- the matrix of a bilinear form giving `Q`
  let B := QuadraticMap.toBilin Q (b.reindex finSumFinEquiv)
  have hB : ∀ x, B x x = Q x := fun x ↦ DFunLike.congr_fun (QuadraticMap.toQuadraticMap_toBilin Q _) x
  have hB2 : ∀ x y, B x y + B y x = ω x y := fun x y ↦ by
    rw [hω, QuadraticMap.polar, ← hB, ← hB, ← hB]
    simp; ring
  let β : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := LinearMap.toMatrix₂ b b B
  have hβx : ∀ x : V, b.repr x ⬝ᵥ β *ᵥ b.repr x = Q x := fun x ↦ by
    rw [← hB x]
    exact (_root_.apply_eq_dotProduct_toMatrix₂_mulVec b b B x x).symm
  have hβ : β + βᵀ = Matrix.J (Fin m) F := by
    ext p q
    have h1 : ∀ p q, β p q = B (b p) (b q) := fun p q ↦ LinearMap.toMatrix₂_apply b b B p q
    rw [Matrix.add_apply, Matrix.transpose_apply, h1, h1, hB2, hb, hb, fam_form halt]
  let R : S →* Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
    { toFun := fun s ↦ LinearMap.toMatrix b b (ρ s).toLinearMap
      map_one' := by rw [map_one]; exact LinearMap.toMatrix_one b
      map_mul' := fun s t ↦ by
        rw [map_mul]; exact LinearMap.toMatrix_mul b _ _ }
  have hR : ∀ s x, R s *ᵥ b.repr x = b.repr (ρ s x) := fun s x ↦
    LinearMap.toMatrix_mulVec_repr b b _ x
  have hsur : ∀ y : Fin m ⊕ Fin m → F, ∃ x : V, (b.repr x : Fin m ⊕ Fin m → F) = y := fun y ↦
    ⟨b.equivFun.symm y, by
      have := b.equivFun.apply_symm_apply y
      simpa using this⟩
  have hinv : ∀ s x y, ω (ρ s x) (ρ s y) = ω x y := fun s x y ↦ by
    simp only [hω, QuadraticMap.polar, ← map_add, hρ]
  have hJ : ∀ x y : V, b.repr x ⬝ᵥ Matrix.J (Fin m) F *ᵥ b.repr y = ω x y := by
    intro x y
    have h1 : LinearMap.toMatrix₂ b b ω = Matrix.J (Fin m) F := by
      ext p q; rw [LinearMap.toMatrix₂_apply, hb, hb, fam_form halt]
    rw [← h1]
    exact (_root_.apply_eq_dotProduct_toMatrix₂_mulVec b b ω x y).symm
  refine no_transvection_mat β hβ hS R (fun s ↦ ?_) (fun s y ↦ ?_) s (b.repr v) ?_ ?_
  · ext p q
    have h1 := hJ (ρ s (b p)) (ρ s (b q))
    rw [← hR, ← hR, hinv, hb p, hb q, fam_form halt, ← hb, ← hb, b.repr_self, b.repr_self,
      Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Finsupp.single_eq_pi_single, Finsupp.single_eq_pi_single, dot_eq] at h1
    exact h1
  · obtain ⟨x, rfl⟩ := hsur y
    rw [hR, hβx, hβx, hρ]
  · rw [hβx, hv]
  · refine Matrix.toLin'.injective (LinearMap.ext fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := hsur y
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hR, hs, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_comm, hJ, hω, map_add, map_smul]
    ext p; simp [mul_comm]

end Space

end Kourovka.Blueprint.Quad
