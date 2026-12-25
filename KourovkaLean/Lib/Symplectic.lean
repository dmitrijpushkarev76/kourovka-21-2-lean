import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Symplectic bases and the order of `Sp(2m, K)`

One induction counts the symplectic bases of a nondegenerate alternating space over a finite field.
It gives the existence of such a basis and the order of the symplectic group.
-/

universe u

namespace Kourovka

open Module

section

variable {K : Type*} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

/-- Symplectic systems `(e, f)` of length `m`. -/
def Sys (ω : V →ₗ[K] V →ₗ[K] K) (m : ℕ) : Type u :=
  {s : (Fin m → V) × (Fin m → V) // ∀ i j, ω (s.1 i) (s.1 j) = 0 ∧ ω (s.2 i) (s.2 j) = 0 ∧
    ω (s.2 i) (s.1 j) = if i = j then 1 else 0}

/-- The number of symplectic bases of a space of dimension `2m` over a field with `q` elements. -/
def sysCount (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) * sysCount q m

variable {ω : V →ₗ[K] V →ₗ[K] K}

theorem alt_symm (halt : ∀ v, ω v v = 0) (u v : V) : ω u v = -ω v u := by
  have h := halt (u + v)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- The orthogonal complement of a hyperbolic pair. -/
def perp (ω : V →ₗ[K] V →ₗ[K] K) (e f : V) : Submodule K V :=
  LinearMap.ker (ω e) ⊓ LinearMap.ker (ω f)

theorem mem_perp {e f v : V} : v ∈ perp ω e f ↔ ω e v = 0 ∧ ω f v = 0 := Iff.rfl

variable (halt : ∀ v, ω v v = 0)
include halt

theorem finrank_perp [FiniteDimensional K V] {e f : V} (hfe : ω f e = 1) :
    finrank K (perp ω e f) + 2 = finrank K V := by
  let g : V →ₗ[K] K × K := (ω e).prod (ω f)
  have hker : LinearMap.ker g = perp ω e f := by
    ext v; simp [g, mem_perp, LinearMap.mem_ker]
  have hsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨b • e - a • f, ?_⟩
    have h1 : ω e f = -1 := by rw [alt_symm halt, hfe]
    simp [g, halt, hfe, h1]
  have h := g.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, hker, finrank_prod, finrank_self] at h
  omega

omit halt in
/-- The restricted form. -/
def restr (ω : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V) : W →ₗ[K] W →ₗ[K] K :=
  ω.domRestrict₁₂ W W

omit halt in
theorem restr_apply (W : Submodule K V) (u v : W) : restr ω W u v = ω u v := rfl

theorem nondeg_perp (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {e f : V} (hfe : ω f e = 1)
    (w : perp ω e f) (hw : ∀ u, restr ω (perp ω e f) u w = 0) : w = 0 := by
  refine Subtype.ext (hnd _ fun v ↦ ?_)
  have h1 : ω e f = -1 := by rw [alt_symm halt, hfe]
  have hw' := mem_perp.1 w.property
  have hmem : v - ω f v • e + ω e v • f ∈ perp ω e f := by
    rw [mem_perp]
    constructor <;> simp [halt, hfe, h1]
  have h2 := hw ⟨_, hmem⟩
  rw [restr_apply] at h2
  simpa [hw'.1, hw'.2] using h2

/-- Splitting off the first hyperbolic pair. -/
def sysEquiv (m : ℕ) : Sys ω (m + 1) ≃
    Σ p : {p : V × V // ω p.2 p.1 = 1}, Sys (restr ω (perp ω p.val.1 p.val.2)) m where
  toFun s := ⟨⟨(s.val.1 0, s.val.2 0), by simpa using (s.property 0 0).2.2⟩,
    ⟨(fun i ↦ ⟨s.val.1 i.succ, mem_perp.2 ⟨(s.property 0 i.succ).1, by
        have := (s.property 0 i.succ).2.2
        rwa [if_neg (Fin.succ_ne_zero i).symm] at this⟩⟩,
      fun i ↦ ⟨s.val.2 i.succ, mem_perp.2 ⟨by
        have := (s.property i.succ 0).2.2
        rw [if_neg (Fin.succ_ne_zero i)] at this
        rw [alt_symm halt, this, neg_zero], (s.property 0 i.succ).2.1⟩⟩), fun i j ↦
      ⟨(s.property i.succ j.succ).1, (s.property i.succ j.succ).2.1, by
        have := (s.property i.succ j.succ).2.2
        simpa [restr_apply] using this⟩⟩⟩
  invFun t := ⟨(Fin.cons t.1.val.1 fun i ↦ (t.2.val.1 i : V),
      Fin.cons t.1.val.2 fun i ↦ (t.2.val.2 i : V)), by
    obtain ⟨⟨⟨e, f⟩, hef⟩, ⟨⟨a, b⟩, hab⟩⟩ := t
    have hef' : ω f e = 1 := hef
    have ha : ∀ i, ω e (a i : V) = 0 ∧ ω f (a i : V) = 0 := fun i ↦ mem_perp.1 (a i).property
    have hb : ∀ i, ω e (b i : V) = 0 ∧ ω f (b i : V) = 0 := fun i ↦ mem_perp.1 (b i).property
    have ha' : ∀ i, ω (a i : V) e = 0 := fun i ↦ by rw [alt_symm halt, (ha i).1, neg_zero]
    have hb' : ∀ i, ω (b i : V) e = 0 ∧ ω (b i : V) f = 0 := fun i ↦
      ⟨by rw [alt_symm halt, (hb i).1, neg_zero], by rw [alt_symm halt, (hb i).2, neg_zero]⟩
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [halt, hef']
    · simp [(ha j).1, (hb j).2, (ha j).2, (Fin.succ_ne_zero j).symm]
    · simp [ha' i, (hb' i).2, (hb' i).1, Fin.succ_ne_zero i]
    · have h := hab i j
      simpa [restr_apply] using h⟩
  left_inv s := by
    refine Subtype.ext (Prod.ext ?_ ?_) <;> funext i <;> refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
  right_inv t := rfl

/-- The number of hyperbolic pairs. -/
theorem card_pairs [Finite K] [FiniteDimensional K V] (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) :
    Nat.card {p : V × V // ω p.2 p.1 = 1} =
      (Nat.card K ^ finrank K V - 1) * Nat.card K ^ (finrank K V - 1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have := Fintype.ofFinite V
  let g : {p : V × V // ω p.2 p.1 = 1} ≃ Σ e : {e : V // e ≠ 0}, {f : V // ω f e = 1} :=
    { toFun := fun p ↦ ⟨⟨p.val.1, fun h ↦ by
        have := p.property
        rw [h, map_zero] at this
        exact zero_ne_one this⟩, ⟨p.val.2, p.property⟩⟩
      invFun := fun t ↦ ⟨(t.1, t.2), t.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib : ∀ e : {e : V // e ≠ 0},
      Nat.card {f : V // ω f e = 1} = Nat.card K ^ (finrank K V - 1) := by
    intro e
    let L : V →ₗ[K] K := ω.flip e
    have hL : L ≠ 0 := by
      intro h
      exact e.property (hnd _ fun u ↦ LinearMap.congr_fun h u)
    have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective hL)
    obtain ⟨f₁, hf₁⟩ := LinearMap.surjective hL 1
    have h1 : Nat.card {f : V // ω f e = 1} = Nat.card (LinearMap.ker L) :=
      Nat.card_congr
        { toFun := fun f ↦ ⟨f.val - f₁, by
            rw [LinearMap.mem_ker, map_sub, hf₁, sub_eq_zero]; exact f.property⟩
          invFun := fun v ↦ ⟨v.val + f₁, by
            have h2 : L (v.val + f₁) = 1 := by
              rw [map_add, hf₁, LinearMap.mem_ker.1 v.property, zero_add]
            exact h2⟩
          left_inv := fun f ↦ Subtype.ext (by simp)
          right_inv := fun v ↦ Subtype.ext (by simp) }
    have h2 := L.finrank_range_add_finrank_ker
    rw [hr, finrank_top, finrank_self] at h2
    rw [h1, Module.natCard_eq_pow_finrank (K := K)]
    congr 1; omega
  have hne : Nat.card {e : V // e ≠ 0} = Nat.card K ^ finrank K V - 1 := by
    rw [← Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_congr g, Nat.card_sigma, Finset.sum_congr rfl fun e _ ↦ hfib e, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, hne, smul_eq_mul]

end

theorem sysCount_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : 0 < sysCount q m := by
  induction m with
  | zero => exact one_pos
  | succ m ih =>
    have h1 : 1 < q ^ (2 * m + 2) := Nat.one_lt_pow (by omega) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _)) ih

/-- A nondegenerate alternating space over a finite field has even dimension `2m` and `sysCount`
symplectic bases. -/
theorem card_sys {K : Type*} [Field K] [Finite K] (n : ℕ) : ∀ (V : Type u) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ω : V →ₗ[K] V →ₗ[K] K), (∀ v, ω v v = 0) →
    (∀ v, (∀ u, ω u v = 0) → v = 0) → finrank K V = n →
    ∃ m, n = 2 * m ∧ Nat.card (Sys ω m) = sysCount (Nat.card K) m := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ω halt hnd hn
  have hVfin : Finite V := Module.finite_of_finite K
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨0, rfl, ?_⟩
    rw [sysCount, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨(Fin.elim0, Fin.elim0), fun i ↦ Fin.elim0 i⟩⟩⟩
  -- a hyperbolic pair exists
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hpairs := card_pairs halt hnd
  have hP : 0 < Nat.card {p : V × V // ω p.2 p.1 = 1} := by
    rw [hpairs, hn]
    have h1 : 1 < Nat.card K ^ n := Nat.one_lt_pow (by omega) (by omega)
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hfin : Finite {p : V × V // ω p.2 p.1 = 1} := inferInstance
  have := Fintype.ofFinite {p : V × V // ω p.2 p.1 = 1}
  obtain ⟨p₀⟩ := (Nat.card_pos_iff.1 hP).1
  have hdim : ∀ p : {p : V × V // ω p.2 p.1 = 1},
      finrank K (perp ω p.val.1 p.val.2) = n - 2 := fun p ↦ by
    have := finrank_perp halt p.property; omega
  have hn2 : 2 ≤ n := by have := finrank_perp halt p₀.property; omega
  have key : ∀ p : {p : V × V // ω p.2 p.1 = 1}, ∃ m, n - 2 = 2 * m ∧
      Nat.card (Sys (restr ω (perp ω p.val.1 p.val.2)) m) = sysCount (Nat.card K) m := fun p ↦
    ih (n - 2) (by omega) _ (restr ω (perp ω p.val.1 p.val.2)) (fun v ↦ halt v)
      (nondeg_perp halt hnd p.property) (hdim p)
  obtain ⟨m, hm, -⟩ := key p₀
  refine ⟨m + 1, by omega, ?_⟩
  have hc : ∀ p : {p : V × V // ω p.2 p.1 = 1},
      Nat.card (Sys (restr ω (perp ω p.val.1 p.val.2)) m) = sysCount (Nat.card K) m := by
    intro p
    obtain ⟨m', hm', h⟩ := key p
    have : m' = m := by omega
    rwa [this] at h
  have hSfin : ∀ (W : Submodule K V) (k : ℕ), Finite (Sys (restr ω W) k) := fun W k ↦
    Subtype.finite
  rw [Nat.card_congr (sysEquiv halt m), Nat.card_sigma, Finset.sum_congr rfl fun p _ ↦ hc p,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hpairs, hn,
    show n = 2 * m + 2 by omega, sysCount, smul_eq_mul, show 2 * m + 2 - 1 = 2 * m + 1 by omega]

/-! ### The symplectic group -/

open Matrix

/-- The standard form `ω(u, v) = u J vᵀ`. -/
noncomputable def stdForm (K : Type*) [Field K] (m : ℕ) :
    (Fin m ⊕ Fin m → K) →ₗ[K] (Fin m ⊕ Fin m → K) →ₗ[K] K :=
  Matrix.toLinearMap₂' K (Matrix.J (Fin m) K)

theorem stdForm_apply {K : Type*} [Field K] {m : ℕ} (u v : Fin m ⊕ Fin m → K) :
    stdForm K m u v = u ⬝ᵥ (Matrix.J (Fin m) K) *ᵥ v := Matrix.toLinearMap₂'_apply' _ _ _

theorem stdForm_eq {K : Type*} [Field K] {m : ℕ} (u v : Fin m ⊕ Fin m → K) :
    stdForm K m u v = ∑ i, (u (.inr i) * v (.inl i) - u (.inl i) * v (.inr i)) := by
  rw [stdForm_apply, Matrix.J, ← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec,
    ← Sum.elim_comp_inl_inr u, sumElim_dotProduct_sumElim]
  simp only [zero_mulVec, neg_mulVec, one_mulVec, zero_add, add_zero, Sum.elim_comp_inl,
    Sum.elim_comp_inr, dotProduct, Pi.neg_apply, Function.comp_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp; ring

theorem J_entries {K : Type*} [Field K] {m : ℕ} (i j : Fin m) :
    Matrix.J (Fin m) K (.inl i) (.inl j) = 0 ∧ Matrix.J (Fin m) K (.inr i) (.inr j) = 0 ∧
    Matrix.J (Fin m) K (.inr i) (.inl j) = (if i = j then 1 else 0) ∧
    Matrix.J (Fin m) K (.inl i) (.inr j) = -(if i = j then 1 else 0) := by
  simp [Matrix.J, Matrix.one_apply]

theorem std_alt {K : Type*} [Field K] {m : ℕ} (v : Fin m ⊕ Fin m → K) : stdForm K m v v = 0 := by
  rw [stdForm_eq]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

theorem std_nondeg {K : Type*} [Field K] {m : ℕ} (v : Fin m ⊕ Fin m → K)
    (h : ∀ u, stdForm K m u v = 0) : v = 0 := by
  classical
  funext x
  rcases x with i | i
  · have h1 := h (Pi.single (.inr i) 1)
    rw [stdForm_eq] at h1
    simpa [Pi.single_apply] using h1
  · have h1 := h (Pi.single (.inl i) 1)
    rw [stdForm_eq] at h1
    simpa [Pi.single_apply] using h1

theorem mul_J_mul {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)
    (x y : Fin m ⊕ Fin m) : (A * Matrix.J (Fin m) K * Aᵀ) x y = stdForm K m (A x) (A y) := by
  rw [stdForm_apply, Matrix.mul_assoc, Matrix.mul_apply']
  congr 1

/-- Symplectic matrices are symplectic systems of rows. -/
noncomputable def symplecticEquiv (K : Type*) [Field K] (m : ℕ) :
    Matrix.symplecticGroup (Fin m) K ≃ Sys (stdForm K m) m where
  toFun A := ⟨(fun i ↦ A.val (.inl i), fun i ↦ A.val (.inr i)), fun i j ↦ by
    have h := SymplecticGroup.mem_iff.1 A.property
    obtain ⟨j1, j2, j3, -⟩ := J_entries (K := K) i j
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_J_mul, h, j1]
    · rw [← mul_J_mul, h, j2]
    · rw [← mul_J_mul, h, j3]⟩
  invFun s := ⟨Matrix.of (Sum.elim s.val.1 s.val.2), SymplecticGroup.mem_iff.2 <| by
    ext x y
    rw [mul_J_mul]
    rcases x with i | i <;> rcases y with j | j <;>
      obtain ⟨j1, j2, j3, j4⟩ := J_entries (K := K) i j
    · rw [j1]; exact (s.property i j).1
    · rw [j4, alt_symm std_alt]
      have := (s.property j i).2.2
      simp only [eq_comm (a := i)]
      exact congrArg Neg.neg this
    · rw [j3]; exact (s.property i j).2.2
    · rw [j2]; exact (s.property i j).2.1⟩
  left_inv A := by
    refine Subtype.ext (Matrix.ext fun x y ↦ ?_)
    rcases x with i | i <;> rfl
  right_inv s := rfl

theorem card_symplectic (K : Type) [Field K] [Finite K] (m : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin m) K) = sysCount (Nat.card K) m := by
  obtain ⟨m', h1, h2⟩ := card_sys (K := K) _ _ (stdForm K m) std_alt std_nondeg rfl
  have h3 : finrank K (Fin m ⊕ Fin m → K) = 2 * m := by simp; ring
  have h4 : m' = m := by omega
  rw [Nat.card_congr (symplecticEquiv K m)]
  rwa [h4] at h2

theorem sysCount_lt {q : ℕ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    sysCount q m < q ^ (m * (2 * m + 1)) := by
  have key : ∀ m, sysCount q m ≤ q ^ (m * (2 * m + 1)) ∧
      sysCount q (m + 1) < q ^ ((m + 1) * (2 * (m + 1) + 1)) := by
    intro m
    have step : ∀ k, sysCount q k ≤ q ^ (k * (2 * k + 1)) →
        sysCount q (k + 1) < q ^ ((k + 1) * (2 * (k + 1) + 1)) := by
      intro k hk
      have e : (k + 1) * (2 * (k + 1) + 1) = (2 * k + 2) + (2 * k + 1) + k * (2 * k + 1) := by ring
      rw [e, pow_add, pow_add, sysCount]
      have h1 : 0 < q ^ (2 * k + 2) := pow_pos (by omega) _
      have h2 : 0 < q ^ (2 * k + 1) := pow_pos (by omega) _
      have h3 : 0 < q ^ (k * (2 * k + 1)) := pow_pos (by omega) _
      calc _ ≤ (q ^ (2 * k + 2) - 1) * q ^ (2 * k + 1) * q ^ (k * (2 * k + 1)) :=
            Nat.mul_le_mul_left _ hk
        _ < _ := by
            refine Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) h2) h3
    have base : sysCount q m ≤ q ^ (m * (2 * m + 1)) := by
      induction m with
      | zero => simp [sysCount]
      | succ m ih => exact (step m ih).le
    exact ⟨base, step m base⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact (key k).2

theorem prime_dvd_sysCount {q l : ℕ} (hq : 2 ≤ q) (hqr : ∀ p : ℕ, p.Prime → p ∣ q → p ≤ q)
    (hl : l.Prime) {m : ℕ} (h : l ∣ sysCount q m) : l ≤ q ^ m + 1 := by
  induction m with
  | zero =>
    rw [sysCount] at h
    exact absurd (Nat.dvd_one.1 h) hl.ne_one
  | succ m ih =>
    have hle : q ^ m ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq1 : q ≤ q ^ (m + 1) := Nat.le_self_pow (by omega) q
    rw [sysCount] at h
    rcases hl.dvd_mul.1 h with h | h
    · rcases hl.dvd_mul.1 h with h | h
      · have e : q ^ (2 * m + 2) - 1 = (q ^ (m + 1) + 1) * (q ^ (m + 1) - 1) := by
          rw [show 2 * m + 2 = (m + 1) * 2 by ring, pow_mul]
          exact Nat.sq_sub_sq (q ^ (m + 1)) 1
        rw [e] at h
        rcases hl.dvd_mul.1 h with h | h
        · exact Nat.le_of_dvd (by omega) h
        · have := Nat.le_of_dvd (by omega) h; omega
      · have := hqr l hl (hl.dvd_of_dvd_pow h); omega
    · have := ih h; omega

end Kourovka
