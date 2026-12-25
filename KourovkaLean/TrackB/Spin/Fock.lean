import KourovkaLean.TrackB.Spin.Stabilizer
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Creation and annihilation operators: products of two vectors, and the case of characteristic 2

`x`, `y`, `v` are "vectors": their anticommutators are scalars.
-/

namespace Kourovka.Spin

open Matrix

section General

variable {A : Type*} [CommRing A] {R : Type*} [Ring R] [Algebra A R]

theorem prod_sq {x y : R} (hx : x * x = 0) (hxy : x * y + y * x = 0) : x * y * (x * y) = 0 := by
  have h : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hxy
  calc x * y * (x * y) = x * (y * x) * y := by noncomm_ring
    _ = -(x * x * y * y) := by rw [h]; noncomm_ring
    _ = 0 := by rw [hx]; simp

/-- Conjugation of the vector `v` by `1 + u x y`. -/
theorem conj_vector {x y v : R} {b c s : A} (u : A) (hx : x * x = 0) (hxy : x * y + y * x = 0)
    (hy : y * y = s • 1) (hxv : x * v + v * x = b • 1) (hyv : y * v + v * y = c • 1) :
    (1 + u • (x * y)) * v * (1 - u • (x * y)) = v + u • (c • x - b • y) - (u ^ 2 * b * s) • x := by
  have e1 : v * x = b • 1 - x * v := by rw [← hxv]; abel
  have e2 : y * v = c • 1 - v * y := by rw [← hyv]; abel
  have e3 : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hxy
  have h1 : x * y * v = v * (x * y) + c • x - b • y := by
    calc x * y * v = x * (y * v) := by noncomm_ring
      _ = c • x - x * v * y := by rw [e2, mul_sub, mul_smul_comm, mul_one, mul_assoc]
      _ = c • x - (b • 1 - v * x) * y := by rw [← hxv]; noncomm_ring
      _ = _ := by rw [sub_mul, smul_mul_assoc, one_mul]; noncomm_ring
  have h2 : x * y * v * (x * y) = (b * s) • x := by
    calc x * y * v * (x * y) = x * (y * (v * x) * y) := by noncomm_ring
      _ = x * (b • (y * y) - y * x * v * y) := by
          rw [e1, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]; noncomm_ring
      _ = b • (x * (y * y)) + x * x * y * v * y := by
          rw [e3, mul_sub, mul_smul_comm]; noncomm_ring
      _ = _ := by rw [hx, hy, mul_smul_comm, mul_one, smul_smul]; simp
  calc (1 + u • (x * y)) * v * (1 - u • (x * y))
      = v + u • (x * y * v - v * (x * y)) - (u * u) • (x * y * v * (x * y)) := by
        simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_add, smul_smul]
        abel
    _ = _ := by
        rw [h2, h1, smul_smul]
        congr 2
        · congr 1; abel
        · ring

end General

/-! ## Integral families of vectors and root elements -/

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The `v i` are vectors with the products `b`. -/
structure Vectors (v : κ → Matrix (Fin n) (Fin n) ℤ) (b : κ → κ → ℤ) (q : κ → ℤ) : Prop where
  rel : ∀ i j, v i * v j + v j * v i = b i j • 1
  sq : ∀ i, v i * v i = q i • 1

variable {v : κ → Matrix (Fin n) (Fin n) ℤ} {b : κ → κ → ℤ} {q : κ → ℤ}

theorem cst_smul_one (A : Type*) [CommRing A] (z : ℤ) :
    cst A (z • (1 : Matrix (Fin n) (Fin n) ℤ)) = (z : A) • 1 := by
  ext i j
  change (((z • (1 : Matrix (Fin n) (Fin n) ℤ)) i j : ℤ) : A) = ((z : A) • (1 : Matrix _ _ A)) i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem cst_add (A : Type*) [CommRing A] (M N : Matrix (Fin n) (Fin n) ℤ) :
    cst A (M + N) = cst A M + cst A N := by ext; simp

theorem Vectors.rel_cst (hv : Vectors v b q) (A : Type*) [CommRing A] (i j : κ) :
    cst A (v i) * cst A (v j) + cst A (v j) * cst A (v i) = (b i j : A) • 1 := by
  rw [← cst_mul, ← cst_mul, ← cst_add, hv.rel, cst_smul_one]

theorem Vectors.sq_cst (hv : Vectors v b q) (A : Type*) [CommRing A] (i : κ) :
    cst A (v i) * cst A (v i) = (q i : A) • 1 := by
  rw [← cst_mul, hv.sq, cst_smul_one]

theorem inv_val_of_sq {A : Type*} [CommRing A] {g : GL (Fin n) A} {X : Matrix (Fin n) (Fin n) A}
    (hX : X * X = 0) (hg : g.val = 1 + X) : (g⁻¹).val = 1 - X := by
  have h : g.val * (1 - X) = 1 := by
    rw [hg, mul_sub, mul_one, add_mul, one_mul, hX]; abel
  exact Units.inv_eq_of_mul_eq_one_right h

/-- A root element `1 + u v_a v_b` keeps the span of the vectors. -/
theorem root_mem_keeps (hv : Vectors v b q) {a c : κ} (ha : q a = 0) (hac : b a c = 0)
    {A : Type*} [CommRing A] {g : GL (Fin n) A} (u : A)
    (hg : g.val = 1 + u • cst A (v a * v c)) : g ∈ keeps v A := by
  have h1 : cst A (v a) * cst A (v a) = 0 := by rw [hv.sq_cst, ha]; simp
  have h2 : cst A (v a) * cst A (v c) + cst A (v c) * cst A (v a) = 0 := by
    rw [hv.rel_cst, hac]; simp
  rw [cst_mul] at hg
  have hX := prod_sq h1 h2
  have hXu : (u • (cst A (v a) * cst A (v c))) * (u • (cst A (v a) * cst A (v c))) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, hX, smul_zero, smul_zero]
  have hinv := inv_val_of_sq hXu hg
  have hmem : ∀ j, cst A (v j) ∈ spn v A := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have key : ∀ (w : A) (i : κ), (1 + w • (cst A (v a) * cst A (v c))) * cst A (v i) *
      (1 - w • (cst A (v a) * cst A (v c))) ∈ spn v A := by
    intro w i
    rw [conj_vector w h1 h2 (hv.sq_cst A c) (hv.rel_cst A a i) (hv.rel_cst A c i)]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (hmem i) (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem a)) (Submodule.smul_mem _ _ (hmem c)))))
      (Submodule.smul_mem _ _ (hmem a))
  intro i
  refine ⟨?_, ?_⟩
  · rw [cj, hg, hinv]; exact key u i
  · rw [cj, inv_inv, hg, hinv]
    have := key (-u) i
    rwa [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at this

/-! ## Characteristic 2 -/

section Two

variable {K : Type*} [Field K] {N m : ℕ}

/-- The operators `c_i = w (inl i)`, `a_i = w (inr i)` on the spin module, characteristic 2. -/
structure Fock (w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K) : Prop where
  rel : ∀ k l, w k * w l + w l * w k = if l = k.swap then 1 else 0
  sq : ∀ k, w k * w k = 0
  comm : ∀ M, (∀ k, M * w k = w k * M) → ∃ s : K, M = s • 1

variable {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K}

variable (w) in
/-- The vectors and the scalars. -/
def vsp : Submodule K (Matrix (Fin m) (Fin m) K) :=
  Submodule.span K (Set.range w) ⊔ Submodule.span K {1}

variable (w) in
/-- The coefficient of `w k`. -/
def co (e : Fin m) (k : Fin N ⊕ Fin N) : Matrix (Fin m) (Fin m) K →ₗ[K] K where
  toFun X := (w k.swap * X + X * w k.swap) e e
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' r X := by simp [mul_add]

theorem co_apply (e : Fin m) (k : Fin N ⊕ Fin N) (X : Matrix (Fin m) (Fin m) K) :
    co w e k X = (w k.swap * X + X * w k.swap) e e := rfl

variable [CharP K 2]

theorem two_mat (X : Matrix (Fin m) (Fin m) K) : X + X = 0 := by
  ext i j; simp [CharTwo.add_self_eq_zero]

theorem neg_mat (X : Matrix (Fin m) (Fin m) K) : -X = X := by
  rw [neg_eq_iff_add_eq_zero]; exact two_mat X

theorem co_w (hw : Fock w) (e : Fin m) (k l : Fin N ⊕ Fin N) :
    co w e k (w l) = if k = l then 1 else 0 := by
  rw [co_apply, hw.rel, Sum.swap_swap]
  by_cases h : l = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem co_one (e : Fin m) (k : Fin N ⊕ Fin N) : co w e k 1 = 0 := by
  rw [co_apply, mul_one, one_mul, two_mat]; rfl

theorem expand (hw : Fock w) (e : Fin m) {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ vsp w) :
    ∃ s : K, X = ∑ k, co w e k X • w k + s • 1 := by
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.1 hX
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hZ
  refine ⟨s, ?_⟩
  have h : ∀ k, co w e k (Y + s • 1) = co w e k Y := fun k ↦ by
    rw [map_add, map_smul, co_one, smul_zero, add_zero]
  simp only [h]
  congr 1
  clear h hX
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [co_w hw]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum]
    rw [← hx]

/-- The product of two vectors. -/
theorem anti (hw : Fock w) (e : Fin m) {X Y : Matrix (Fin m) (Fin m) K} (hX : X ∈ vsp w)
    (hY : Y ∈ vsp w) : X * Y + Y * X = (∑ k, co w e k X * co w e k.swap Y) • 1 := by
  obtain ⟨s, hs⟩ := expand hw e hX
  obtain ⟨t, ht⟩ := expand hw e hY
  have h1 : ∀ k, w k * Y + Y * w k = co w e k.swap Y • 1 := by
    intro k
    conv_lhs => rw [ht]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
    have : ∑ i, co w e i Y • (w k * w i) + t • w k + (∑ i, co w e i Y • (w i * w k) + t • w k) =
        ∑ i, co w e i Y • (w k * w i + w i * w k) + (t • w k + t • w k) := by
      simp only [smul_add, Finset.sum_add_distrib]; abel
    rw [this, two_mat, add_zero]
    simp [hw.rel]
  conv_lhs => rw [hs]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]
  have : ∑ i, co w e i X • (w i * Y) + s • Y + (∑ i, co w e i X • (Y * w i) + s • Y) =
      ∑ i, co w e i X • (w i * Y + Y * w i) + (s • Y + s • Y) := by
    simp only [smul_add, Finset.sum_add_distrib]; abel
  rw [this, two_mat, add_zero, Finset.sum_smul]
  simp only [h1, smul_smul]

/-- `g` maps vectors to vectors and scalars. -/
def Keeps2 (w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K) (g : GL (Fin m) K) : Prop :=
  ∀ k, cj g (w k) ∈ vsp w

theorem Keeps2.mem {g : GL (Fin m) K} (hg : Keeps2 w g) {X : Matrix (Fin m) (Fin m) K}
    (hX : X ∈ vsp w) : cj g X ∈ vsp w := by
  have : vsp w ≤ (vsp w).comap (cjL g) := by
    rw [vsp, sup_le_iff, Submodule.span_le, Submodule.span_le]
    constructor
    · rintro _ ⟨k, rfl⟩; exact hg k
    · rintro _ rfl
      have : cj g (1 : Matrix (Fin m) (Fin m) K) = 1 := by
        rw [cj, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      change cj g 1 ∈ vsp w
      rw [this]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact this hX

theorem w_mem (k : Fin N ⊕ Fin N) : w k ∈ vsp w :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)

theorem cj_one_mat (g : GL (Fin m) K) : cj g (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  rw [cj, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

variable (w) in
/-- The matrix of `cj g` on the vectors modulo the scalars. -/
def mat (e : Fin m) (g : GL (Fin m) K) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) K :=
  Matrix.of fun k l ↦ co w e k (cj g (w l))

theorem mat_mul (hw : Fock w) (e : Fin m) {g h : GL (Fin m) K} (hh : Keeps2 w h) :
    mat w e (g * h) = mat w e g * mat w e h := by
  ext k l
  obtain ⟨s, hs⟩ := expand hw e (hh l)
  rw [Matrix.mul_apply]
  simp only [mat, Matrix.of_apply]
  rw [cj_mul]
  conv_lhs => rw [hs, ← cjL_apply, map_add, map_sum, map_smul, cjL_apply, cj_one_mat, map_add,
    map_smul, co_one, smul_zero, add_zero, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

theorem mat_one (hw : Fock w) (e : Fin m) : mat w e 1 = 1 := by
  ext k l
  simp [mat, co_w hw, Matrix.one_apply]

theorem mat_symplectic (hw : Fock w) (e : Fin m) {g : GL (Fin m) K} (hg : Keeps2 w g) :
    mat w e g ∈ Matrix.symplecticGroup (Fin N) K := by
  rw [← SymplecticGroup.transpose_mem_iff, SymplecticGroup.mem_iff, transpose_transpose]
  have hJ : Matrix.J (Fin N) K = Matrix.of fun k l ↦ if l = k.swap then 1 else 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, CharTwo.neg_eq, eq_comm]
  rw [hJ]
  ext k l
  rw [Matrix.mul_apply]
  have h1 := anti hw e (hg k) (hg l)
  rw [← cj_mul_mul, ← cj_mul_mul, ← cjL_apply, ← cjL_apply, ← map_add, hw.rel, cjL_apply] at h1
  have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M e e) h1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  have h3 : (cj g (if l = k.swap then 1 else 0)) e e = if l = k.swap then (1 : K) else 0 := by
    split_ifs
    · rw [cj_one_mat, Matrix.one_apply_eq]
    · simp [cj]
  rw [Matrix.of_apply, ← h3, h2, ← Equiv.sum_comp (Equiv.sumComm (Fin N) (Fin N))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mat, Matrix.of_apply, Equiv.sumComm_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro h
    exact hb (by simpa using (congrArg Sum.swap h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cj g` is trivial on the vectors modulo scalars only for scalar `g`. -/
theorem scalar_of_mat_eq_one (hw : Fock w) (e : Fin m) {g : GL (Fin m) K} (hg : Keeps2 w g)
    (h : mat w e g = 1) : ∃ s : K, g.val = s • 1 := by
  refine hw.comm _ fun k ↦ ?_
  obtain ⟨s, hs⟩ := expand hw e (hg k)
  have h1 : ∀ j, co w e j (cj g (w k)) = if j = k then 1 else 0 := fun j ↦ by
    have := congrFun (congrFun h j) k
    rwa [Matrix.one_apply] at this
  simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  have h2 : cj g (w k) * cj g (w k) = 0 := by
    rw [← cj_mul_mul, hw.sq]; simp [cj]
  rw [hs] at h2
  have h3 : (w k + s • 1) * (w k + s • 1) = (s * s) • 1 := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hw.sq, smul_smul,
      smul_add]
    have := two_mat (s • w k)
    calc _ = (s • w k + s • w k) + (s * s) • 1 := by abel
      _ = _ := by rw [this, zero_add]
  rw [h3] at h2
  have h4 := congrFun (congrFun h2 e) e
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
    mul_self_eq_zero] at h4
  rw [h4, zero_smul, add_zero] at hs
  calc g.val * w k = g.val * w k * ((g⁻¹).val * g.val) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    _ = cj g (w k) * g.val := by simp only [cj, mul_assoc]
    _ = _ := by rw [hs]

/-- An element that commutes with the `c_i a_j`, `i ≠ j` in a set of at least three indices, acts on
these `c_i` as a scalar. -/
theorem scalar_on (hw : Fock w) (e : Fin m) {z : GL (Fin m) K} (hz : Keeps2 w z)
    (J : Finset (Fin N)) (hJ : 3 ≤ J.card)
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      cj z (w (.inl i) * w (.inr j)) = w (.inl i) * w (.inr j)) :
    ∃ s t : K, s * t = 1 ∧ (∀ i ∈ J, cj z (w (.inl i)) = s • w (.inl i)) ∧
      ∀ i ∈ J, cj z (w (.inr i)) = t • w (.inr i) := by
  -- the bracket with `c_i a_j`
  have br : ∀ (i j : Fin N), i ≠ j → ∀ X ∈ vsp w,
      w (.inl i) * w (.inr j) * X + X * (w (.inl i) * w (.inr j)) =
        co w e (.inl j) X • w (.inl i) + co w e (.inr i) X • w (.inr j) := by
    intro i j hij X hX
    have h1 := anti hw e (w_mem (w := w) (.inr j)) hX
    have h2 := anti hw e (w_mem (w := w) (.inl i)) hX
    simp only [co_w hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Sum.swap_inl, Sum.swap_inr] at h1 h2
    calc w (.inl i) * w (.inr j) * X + X * (w (.inl i) * w (.inr j))
        = w (.inl i) * (w (.inr j) * X + X * w (.inr j)) + (w (.inl i) * X + X * w (.inl i)) * w (.inr j)
            - (w (.inl i) * X * w (.inr j) + w (.inl i) * X * w (.inr j)) := by noncomm_ring
      _ = _ := by rw [h1, h2, two_mat, sub_zero, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  have brz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ X ∈ vsp w,
      cj z (co w e (.inl j) X • w (.inl i) + co w e (.inr i) X • w (.inr j)) =
        co w e (.inl j) (cj z X) • w (.inl i) + co w e (.inr i) (cj z X) • w (.inr j) := by
    intro i hi j hj hij X hX
    rw [← br i j hij X hX, ← br i j hij _ (hz.mem hX), ← cjL_apply, map_add, cjL_apply, cjL_apply,
      cj_mul_mul z (w (.inl i) * w (.inr j)) X, cj_mul_mul z X (w (.inl i) * w (.inr j)),
      hc i hi j hj hij]
  have hC : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (.inl i)) =
      co w e (.inl j) (cj z (w (.inl j))) • w (.inl i) +
        co w e (.inr i) (cj z (w (.inl j))) • w (.inr j) := by
    intro i hi j hj hij
    have := brz i hi j hj hij _ (w_mem (.inl j))
    simpa [co_w hw] using this
  have hA : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (.inr j)) =
      co w e (.inl j) (cj z (w (.inr i))) • w (.inl i) +
        co w e (.inr i) (cj z (w (.inr i))) • w (.inr j) := by
    intro i hi j hj hij
    have := brz i hi j hj hij _ (w_mem (.inr i))
    simpa [co_w hw] using this
  have third : ∀ i j : Fin N, ∃ k ∈ J, k ≠ i ∧ k ≠ j := by
    intro i j
    by_contra hcon
    push_neg at hcon
    have : J ⊆ {i, j} := fun k hk ↦ by
      by_cases h : k = i
      · simp [h]
      · simp [hcon k hk h]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have hC' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (.inl i)) =
      co w e (.inl j) (cj z (w (.inl j))) • w (.inl i) := by
    intro i hi j hj hij
    obtain ⟨k, hk, hki, hkj⟩ := third i j
    have h1 := hC i hi j hj hij
    have h2 := hC i hi k hk hki.symm
    have h3 := congrArg (co w e (.inr j)) (h1.symm.trans h2)
    simp [co_w hw, hkj.symm] at h3
    rw [h3, zero_smul, add_zero] at h1
    exact h1
  have hA' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (.inr j)) =
      co w e (.inr i) (cj z (w (.inr i))) • w (.inr j) := by
    intro i hi j hj hij
    obtain ⟨k, hk, hki, hkj⟩ := third i j
    have h1 := hA i hi j hj hij
    have h2 := hA k hk j hj hkj
    have h3 := congrArg (co w e (.inl i)) (h1.symm.trans h2)
    simp [co_w hw, hki.symm] at h3
    rw [h3, zero_smul, zero_add] at h1
    exact h1
  obtain ⟨o, ho⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have eC : ∀ i ∈ J, co w e (.inl i) (cj z (w (.inl i))) = co w e (.inl o) (cj z (w (.inl o))) := by
    intro i hi
    by_cases h : i = o
    · rw [h]
    · rw [hC' i hi o ho h]
      simp [co_w hw]
  have eA : ∀ i ∈ J, co w e (.inr i) (cj z (w (.inr i))) = co w e (.inr o) (cj z (w (.inr o))) := by
    intro i hi
    by_cases h : i = o
    · rw [h]
    · rw [hA' o ho i hi (Ne.symm h)]
      simp [co_w hw]
  refine ⟨co w e (.inl o) (cj z (w (.inl o))), co w e (.inr o) (cj z (w (.inr o))), ?_, ?_, ?_⟩
  · obtain ⟨k, hk, hko, -⟩ := third o o
    have h1 := hw.rel (.inl k) (.inr k)
    rw [if_pos (by simp)] at h1
    have h2 := congrArg (cj z) h1
    rw [cj_one_mat, ← cjL_apply, map_add, cjL_apply, cjL_apply, cj_mul_mul, cj_mul_mul,
      hC' k hk o ho hko, hA' o ho k hk hko.symm] at h2
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h2
    rw [mul_comm (co w e (.inr o) _), ← smul_add, h1] at h2
    have h3 := congrFun (congrFun h2 e) e
    simpa using h3
  · intro i hi
    obtain ⟨k, hk, hki, -⟩ := third i i
    rw [hC' i hi k hk hki.symm, eC k hk]
  · intro i hi
    obtain ⟨k, hk, hki, -⟩ := third i i
    rw [hA' k hk i hi hki, eA k hk]

end Two

end Kourovka.Spin
