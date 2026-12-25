import KourovkaLean.TrackA.TorusCount
import Mathlib.GroupTheory.CosetCover

/-!
# Diagonalizable and connected subgroups of `GL_N(k)`

Conjugates of maximal tori; a generic element of a torus; the normalizer of a torus modulo its
centralizer is finite.
-/

namespace Kourovka.Blueprint

open Subgroup Allowed
open scoped Pointwise

variable {k : Type} [Field k] {N : ℕ}

/-! ### Conjugation -/

/-- The entries of `c⁻¹ g c` as polynomials in the entries of `g`. -/
noncomputable def conjPoly (c : GL (Fin N) k) (ij : Fin N × Fin N) :
    MvPolynomial (Fin N × Fin N) k :=
  ∑ a, ∑ b, MvPolynomial.C (((c⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 a *
    (c : Matrix (Fin N) (Fin N) k) b ij.2) * MvPolynomial.X (a, b)

theorem eval_conjPoly (c g : GL (Fin N) k) (ij : Fin N × Fin N) :
    evalAt (conjPoly c ij) g =
      ((c⁻¹ * g * c : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2 := by
  simp only [evalAt, conjPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

theorem eval_bind {σ τ : Type*} (x : τ → k) (f : σ → MvPolynomial τ k) (q : MvPolynomial σ k) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f q) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) q :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) x f q

theorem closed_cj {T : Subgroup (GL (Fin N) k)} (h : IsClosedSub T) (c : GL (Fin N) k) :
    IsClosedSub (cj c T) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨(MvPolynomial.bind₁ (conjPoly c)) '' I, fun g ↦ ?_⟩
  rw [mem_cj, hI, Set.forall_mem_image]
  refine forall₂_congr fun f _ ↦ ?_
  have h1 : evalAt (MvPolynomial.bind₁ (conjPoly c) f) g = evalAt f (c⁻¹ * g * c) := by
    rw [evalAt, eval_bind]
    exact congrArg (fun x ↦ MvPolynomial.eval x f) (funext fun ij ↦ eval_conjPoly c g ij)
  rw [h1]

theorem cj_le_iff {G : Type*} [Group G] {c : G} {S T : Subgroup G} : S ≤ cj c T ↔ cj c⁻¹ S ≤ T := by
  constructor
  · intro h x hx
    have := mem_cj.1 (h (mem_cj.1 hx))
    simpa [mul_assoc] using this
  · intro h x hx
    exact mem_cj.2 (h (mem_cj.2 (by simpa [mul_assoc] using hx)))

theorem cj_mono {G : Type*} [Group G] {c : G} {S T : Subgroup G} (h : S ≤ T) : cj c S ≤ cj c T :=
  Subgroup.map_mono h

theorem cj_inv_cj {G : Type*} [Group G] (c : G) (S : Subgroup G) : cj c⁻¹ (cj c S) = S := by
  rw [cj_cj, inv_mul_cancel, cj_one]

theorem cj_cj_inv {G : Type*} [Group G] (c : G) (S : Subgroup G) : cj c (cj c⁻¹ S) = S := by
  rw [cj_cj, mul_inv_cancel, cj_one]

theorem connected_cj {T : Subgroup (GL (Fin N) k)} (h : IsConnectedSub T) (c : GL (Fin N) k) :
    IsConnectedSub (cj c T) := by
  refine ⟨closed_cj h.1 c, fun H' hH' hc hi ↦ ?_⟩
  have h1 := h.2 (cj c⁻¹ H') (cj_le_iff.1 hH') (closed_cj hc _) (by
    have h2 : (cj c⁻¹ H').relIndex (cj c⁻¹ (cj c T)) = H'.relIndex (cj c T) :=
      relIndex_map_map_of_injective _ _ (MulAut.conj c⁻¹).injective
    rw [cj_inv_cj] at h2
    rwa [h2])
  rw [← h1, cj_cj_inv]

theorem diag_cj {T : Subgroup (GL (Fin N) k)} (h : IsDiagonalizable T) (c : GL (Fin N) k) :
    IsDiagonalizable (cj c T) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P * c⁻¹, fun t ht ↦ ?_⟩
  have := hP _ (mem_cj.1 ht)
  rwa [show P * c⁻¹ * t * (P * c⁻¹)⁻¹ = P * (c⁻¹ * t * c) * P⁻¹ by group]

theorem torus_cj {T : Subgroup (GL (Fin N) k)} (h : IsTorusSub T) (c : GL (Fin N) k) :
    IsTorusSub (cj c T) := ⟨connected_cj h.1 c, diag_cj h.2 c⟩

theorem maxTorus_cj {T H : Subgroup (GL (Fin N) k)} (h : IsMaxTorus T H) {c : GL (Fin N) k}
    (hc : c ∈ H) : IsMaxTorus (cj c T) H := by
  have hH : ∀ d ∈ H, cj d H = H := fun d hd ↦ cj_eq_iff.2 (H.le_normalizer hd)
  refine ⟨torus_cj h.1 c, ?_, fun T' h1 h2 h3 ↦ ?_⟩
  · have := cj_mono (c := c) h.2.1
    rwa [hH c hc] at this
  · have h4 : cj c⁻¹ T' ≤ H := by
      have := cj_mono (c := c⁻¹) h2
      rwa [hH _ (H.inv_mem hc)] at this
    have h5 : T ≤ cj c⁻¹ T' := by
      have := cj_mono (c := c⁻¹) h3
      rwa [cj_inv_cj] at this
    have h6 := h.2.2 _ (torus_cj h1 _) h4 h5
    rw [← h6, cj_cj_inv]

/-- A maximal torus of `H` inside `H' ≤ H` is a maximal torus of `H'`. -/
theorem IsMaxTorus.mono {T H H' : Subgroup (GL (Fin N) k)} (h : IsMaxTorus T H) (h1 : T ≤ H')
    (h2 : H' ≤ H) : IsMaxTorus T H' :=
  ⟨h.1, h1, fun T' a b c ↦ h.2.2 T' a (b.trans h2) c⟩

/-! ### Diagonal entries -/

section Diag

variable {T : Subgroup (GL (Fin N) k)} {P : GL (Fin N) k}
  (hP : ∀ t ∈ T, Matrix.IsDiag ((P * t * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k))

/-- The `i`-th diagonal entry of `P t P⁻¹`. -/
def dg (P t : GL (Fin N) k) (i : Fin N) : k :=
  ((P * t * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i i

include hP

theorem eq_diagonal {t : GL (Fin N) k} (ht : t ∈ T) :
    ((P * t * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) = Matrix.diagonal (dg P t) :=
  ((hP t ht).diagonal_diag).symm

theorem dg_mul {t s : GL (Fin N) k} (ht : t ∈ T) (hs : s ∈ T) (i : Fin N) :
    dg P (t * s) i = dg P t i * dg P s i := by
  have h1 : P * (t * s) * P⁻¹ = (P * t * P⁻¹) * (P * s * P⁻¹) := by group
  rw [dg, h1, Units.val_mul, eq_diagonal hP ht, eq_diagonal hP hs, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq]

omit hP in
theorem dg_one (i : Fin N) : dg P 1 i = 1 := by simp [dg]

theorem ext_dg {t s : GL (Fin N) k} (ht : t ∈ T) (hs : s ∈ T) (h : ∀ i, dg P t i = dg P s i) :
    t = s := by
  have h1 : P * t * P⁻¹ = P * s * P⁻¹ := Units.ext (by
    rw [eq_diagonal hP ht, eq_diagonal hP hs, funext h])
  simpa using h1

/-- `m = P n P⁻¹` intertwines the diagonal matrices of `t` and `n t n⁻¹`. -/
theorem dg_intertwine {t s n : GL (Fin N) k} (ht : t ∈ T) (hs : s ∈ T) (h : s * n = n * t)
    (i j : Fin N) : dg P s i * ((P * n * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      ((P * n * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j * dg P t j := by
  have h1 : (P * s * P⁻¹) * (P * n * P⁻¹) = (P * n * P⁻¹) * (P * t * P⁻¹) := by
    calc _ = P * (s * n) * P⁻¹ := by group
      _ = _ := by rw [h]; group
  have h2 := congrArg (fun g : GL (Fin N) k ↦ (g : Matrix (Fin N) (Fin N) k) i j) h1
  simp only [Units.val_mul (α := Matrix (Fin N) (Fin N) k) (P * s * P⁻¹),
    Units.val_mul (α := Matrix (Fin N) (Fin N) k) (P * n * P⁻¹)] at h2
  rwa [eq_diagonal hP hs, eq_diagonal hP ht, Matrix.diagonal_mul, Matrix.mul_diagonal] at h2

/-- Diagonalizable subgroups are abelian. -/
theorem diag_comm {t s : GL (Fin N) k} (ht : t ∈ T) (hs : s ∈ T) : t * s = s * t :=
  ext_dg hP (T.mul_mem ht hs) (T.mul_mem hs ht) fun i ↦ by
    rw [dg_mul hP ht hs, dg_mul hP hs ht, mul_comm]

/-- If `g` commutes with `s`, and equal diagonal entries of `s` are equal on `T`, then `g`
commutes with `T`. -/
theorem comm_of_generic {s g : GL (Fin N) k} (hs : s ∈ T)
    (hgen : ∀ i j, dg P s i = dg P s j → ∀ t ∈ T, dg P t i = dg P t j) (hg : g * s = s * g) :
    ∀ t ∈ T, g * t = t * g := by
  intro t ht
  have h1 := dg_intertwine hP hs hs hg.symm
  have h2 : (P * t * P⁻¹) * (P * g * P⁻¹) = (P * g * P⁻¹) * (P * t * P⁻¹) := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    simp only [Units.val_mul (α := Matrix (Fin N) (Fin N) k) (P * t * P⁻¹),
      Units.val_mul (α := Matrix (Fin N) (Fin N) k) (P * g * P⁻¹)]
    rw [eq_diagonal hP ht, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : ((P * g * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j = 0
    · rw [h0, mul_zero, zero_mul]
    · have h3 : dg P s i = dg P s j := mul_right_cancel₀ h0 (by rw [h1 i j, mul_comm])
      rw [hgen i j h3 t ht, mul_comm]
  have h3 : P * (t * g) * P⁻¹ = P * (g * t) * P⁻¹ := by
    calc _ = (P * t * P⁻¹) * (P * g * P⁻¹) := by group
      _ = _ := by rw [h2]; group
  have h4 : t * g = g * t := by simpa using h3
  exact h4.symm

/-- The subgroup of `T` on which two diagonal entries agree. -/
def eqEntries (i j : Fin N) : Subgroup (GL (Fin N) k) where
  carrier := {t | t ∈ T ∧ dg P t i = dg P t j}
  mul_mem' := fun {a b} ha hb ↦ ⟨T.mul_mem ha.1 hb.1, by
    rw [dg_mul hP ha.1 hb.1, dg_mul hP ha.1 hb.1, ha.2, hb.2]⟩
  one_mem' := ⟨T.one_mem, by rw [dg_one, dg_one]⟩
  inv_mem' := fun {a} ha ↦ ⟨T.inv_mem ha.1, by
    have h : ∀ l, dg P a l * dg P a⁻¹ l = 1 := fun l ↦ by
      rw [← dg_mul hP ha.1 (T.inv_mem ha.1), mul_inv_cancel, dg_one]
    have h1 : dg P a i ≠ 0 := left_ne_zero_of_mul_eq_one (h i)
    refine mul_left_cancel₀ h1 ?_
    rw [h i]; nth_rw 1 [ha.2]; rw [h j]⟩

end Diag

/-- A torus contains an element whose centralizer centralizes the torus. -/
theorem exists_generic {T : Subgroup (GL (Fin N) k)} (hT : IsTorusSub T) :
    ∃ s ∈ T, ∀ g, g * s = s * g → ∀ t ∈ T, g * t = t * g := by
  classical
  obtain ⟨⟨⟨I, hI⟩, hconn⟩, P, hP⟩ := hT
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun ij ↦ eqEntries hP ij.1 ij.2 ≠ T
  have hle : ∀ i j, eqEntries hP i j ≤ T := fun i j t ht ↦ ht.1
  have hclosed : ∀ i j, IsClosedSub (eqEntries hP i j) := by
    intro i j
    refine ⟨insert (conjPoly P⁻¹ (i, i) - conjPoly P⁻¹ (j, j)) I, fun g ↦ ?_⟩
    have h1 : ∀ l, evalAt (conjPoly P⁻¹ (l, l)) g = dg P g l := fun l ↦ by
      rw [eval_conjPoly, inv_inv]; rfl
    have h2 : evalAt (conjPoly P⁻¹ (i, i) - conjPoly P⁻¹ (j, j)) g = dg P g i - dg P g j := by
      rw [← h1, ← h1, evalAt, map_sub]; rfl
    rw [Set.forall_mem_insert, h2, sub_eq_zero, ← hI g]
    exact and_comm
  obtain ⟨s, hs, hsS⟩ : ∃ s ∈ T, ∀ ij ∈ S, s ∉ eqEntries hP ij.1 ij.2 := by
    by_contra hne
    push_neg at hne
    have hcov : ⋃ ij ∈ S, (fun _ ↦ (1 : T)) ij •
        (((eqEntries hP ij.1 ij.2).subgroupOf T : Subgroup T) : Set T) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro t
      obtain ⟨ij, hij, h1⟩ := hne t t.2
      rw [Set.mem_iUnion₂]
      exact ⟨ij, hij, by rw [one_smul]; exact mem_subgroupOf.2 h1⟩
    obtain ⟨ij, hij, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
    exact (Finset.mem_filter.1 hij).2 (hconn _ (hle _ _) (hclosed _ _) hfi.index_ne_zero)
  refine ⟨s, hs, fun g hg ↦ comm_of_generic hP hs (fun i j hij t ht ↦ ?_) hg⟩
  by_contra h
  refine hsS (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 ↦ h ?_⟩) ⟨hs, hij⟩
  have : t ∈ eqEntries hP i j := by rw [h1]; exact ht
  exact this.2

/-- `N_H(T)/T` is finite, if `T` is diagonalizable and `C_H(T) ≤ T`. -/
theorem finite_weyl {T H : Subgroup (GL (Fin N) k)} (hT : IsDiagonalizable T) (hTH : T ≤ H)
    (hC : ∀ u ∈ H, (∀ t ∈ T, u * t = t * u) → u ∈ T) :
    Finite (↥(normalizer (T.subgroupOf H : Set H)) ⧸
      (T.subgroupOf H).subgroupOf (normalizer (T.subgroupOf H : Set H))) := by
  classical
  obtain ⟨P, hP⟩ := hT
  set W := normalizer (T.subgroupOf H : Set H) with hW
  have hn : ∀ n : W, ∀ t ∈ T, ((n : H) : GL (Fin N) k) * t * ((n : H) : GL (Fin N) k)⁻¹ ∈ T := by
    intro n t ht
    exact (mem_normalizer_iff.1 n.2 ⟨t, hTH ht⟩).1 (mem_subgroupOf.2 ht)
  have key : ∀ n : W, ∀ i : Fin N, ∃ j : Fin N, ∀ t ∈ T,
      dg P (((n : H) : GL (Fin N) k) * t * ((n : H) : GL (Fin N) k)⁻¹) i = dg P t j := by
    intro n i
    set m := P * ((n : H) : GL (Fin N) k) * P⁻¹ with hm
    obtain ⟨j, hj⟩ : ∃ j, (m : Matrix (Fin N) (Fin N) k) i j ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 := congrArg (fun g : GL (Fin N) k ↦ (g : Matrix (Fin N) (Fin N) k) i i)
        (mul_inv_cancel m)
      simp only [Units.val_mul, Matrix.mul_apply, h, zero_mul, Finset.sum_const_zero, Units.val_one,
        Matrix.one_apply_eq] at h1
      exact zero_ne_one h1
    refine ⟨j, fun t ht ↦ ?_⟩
    have h1 := dg_intertwine hP (n := ((n : H) : GL (Fin N) k)) ht (hn n t ht) (by group) i j
    exact mul_right_cancel₀ hj (by rw [h1, mul_comm])
  choose σ hσ using key
  let f : ↥W ⧸ (T.subgroupOf H).subgroupOf W → Fin N → Fin N := fun w ↦ σ w.out
  refine Finite.of_injective f fun a b hab ↦ ?_
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  set x := a.out
  set y := b.out
  refine mem_subgroupOf.2 (mem_subgroupOf.2 (hC _ (x⁻¹ * y : W).1.2 fun t ht ↦ ?_))
  have h1 : ((x : H) : GL (Fin N) k) * t * ((x : H) : GL (Fin N) k)⁻¹ =
      ((y : H) : GL (Fin N) k) * t * ((y : H) : GL (Fin N) k)⁻¹ :=
    ext_dg hP (hn x t ht) (hn y t ht) fun i ↦ by
      rw [hσ x i t ht, hσ y i t ht]; exact congrArg (fun g ↦ dg P t (g i)) hab
  have h2 : ((x⁻¹ * y : W) : GL (Fin N) k) =
      ((x : H) : GL (Fin N) k)⁻¹ * ((y : H) : GL (Fin N) k) := rfl
  change ((x : H) : GL (Fin N) k)⁻¹ * ((y : H) : GL (Fin N) k) * t =
    t * (((x : H) : GL (Fin N) k)⁻¹ * ((y : H) : GL (Fin N) k))
  calc _ = ((x : H) : GL (Fin N) k)⁻¹ *
        (((y : H) : GL (Fin N) k) * t * ((y : H) : GL (Fin N) k)⁻¹) * ((y : H) : GL (Fin N) k) := by
          group
    _ = _ := by rw [← h1]; group

end Kourovka.Blueprint
