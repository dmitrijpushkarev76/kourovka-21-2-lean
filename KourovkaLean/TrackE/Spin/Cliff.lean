import KourovkaLean.TrackB.Spin.Center

/-!
# Vectors in a matrix algebra, any characteristic except 2

`w k` are matrices whose anticommutators are scalars; `s` is an involution of the index set, and the
product of `w k` and `w l` is `c k ≠ 0` for `l = s k` and `0` for all other `l`. `L` is their span.
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin

variable {K : Type*} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- The vectors. -/
structure Cliff (w : κ → Matrix (Fin m) (Fin m) K) (s : κ → κ) (c : κ → K) : Prop where
  two : (2 : K) ≠ 0
  ss : ∀ k, s (s k) = k
  c0 : ∀ k, c k ≠ 0
  cs : ∀ k, c (s k) = c k
  rel : ∀ k l, w k * w l + w l * w k = (if l = s k then c k else 0) • 1
  comm : ∀ M, (∀ k, M * w k = w k * M) → ∃ a : K, M = a • 1

/-- The span. -/
def Lsp (w : κ → Matrix (Fin m) (Fin m) K) : Submodule K (Matrix (Fin m) (Fin m) K) :=
  Submodule.span K (Set.range w)

variable {w : κ → Matrix (Fin m) (Fin m) K} {s : κ → κ} {c : κ → K}

theorem wL (k : κ) : w k ∈ Lsp w := Submodule.subset_span ⟨k, rfl⟩

/-- The coefficient of `w k`. -/
def cf (w : κ → Matrix (Fin m) (Fin m) K) (s : κ → κ) (c : κ → K) (e : Fin m) (k : κ) :
    Matrix (Fin m) (Fin m) K →ₗ[K] K where
  toFun X := (c k)⁻¹ * (w (s k) * X + X * w (s k)) e e
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]; ring
  map_smul' r X := by simp; ring

theorem cf_apply (e : Fin m) (k : κ) (X : Matrix (Fin m) (Fin m) K) :
    cf w s c e k X = (c k)⁻¹ * (w (s k) * X + X * w (s k)) e e := rfl

section

variable (hw : Cliff w s c) (e : Fin m)
include hw

theorem cf_w (k l : κ) : cf w s c e k (w l) = if k = l then 1 else 0 := by
  rw [cf_apply, hw.rel, hw.ss, hw.cs]
  by_cases h : l = k
  · subst h; simp [hw.c0]
  · simp [h, Ne.symm h]

theorem cf_sum (y : κ → K) (k : κ) : cf w s c e k (∑ j, y j • w j) = y k := by
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_smul, cf_w hw, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, cf_w hw, if_neg (Ne.symm hj), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem expandL {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ Lsp w) :
    X = ∑ k, cf w s c e k X • w k := by
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [cf_w hw]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum]
    rw [← hx]

theorem cf_ext {X Y : Matrix (Fin m) (Fin m) K} (hX : X ∈ Lsp w) (hY : Y ∈ Lsp w)
    (h : ∀ k, cf w s c e k X = cf w s c e k Y) : X = Y := by
  rw [expandL hw e hX, expandL hw e hY]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h]

/-- The product of `w k` and a vector. -/
theorem w_anti (k : κ) {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ Lsp w) :
    w k * X + X * w k = (c k * cf w s c e (s k) X) • 1 := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hw.rel, cf_w hw]
    by_cases h : i = s k
    · simp [h]
    · simp [h, Ne.symm h]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add (c k), add_smul, ← hx, ← hy]; noncomm_ring
  | smul a x _ hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, hx, smul_smul, smul_eq_mul]
    congr 1; ring

/-- The product of two vectors. -/
theorem antiL {X Y : Matrix (Fin m) (Fin m) K} (hX : X ∈ Lsp w) (hY : Y ∈ Lsp w) :
    X * Y + Y * X = (∑ k, cf w s c e k X * (c k * cf w s c e (s k) Y)) • 1 := by
  conv_lhs => rw [expandL hw e hX]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, w_anti hw e k hY, smul_smul]

theorem sqL {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ Lsp w) :
    X * X = (X * X) e e • 1 := by
  obtain ⟨a, ha⟩ : ∃ a : K, X * X = a • 1 := by
    refine ⟨2⁻¹ * ∑ k, cf w s c e k X * (c k * cf w s c e (s k) X), ?_⟩
    rw [← smul_smul, ← antiL hw e hX hX, ← two_smul K, smul_smul, inv_mul_cancel₀ hw.two, one_smul]
  rw [ha]; simp

theorem sq_zero {k : κ} (hk : s k ≠ k) : w k * w k = 0 := by
  have h1 := hw.rel k k
  rw [if_neg (Ne.symm hk), zero_smul, ← two_smul K] at h1
  exact (smul_eq_zero.1 h1).resolve_left hw.two

theorem rel0 {k l : κ} (h : l ≠ s k) : w k * w l + w l * w k = 0 := by
  rw [hw.rel, if_neg h, zero_smul]

theorem rel1 (k : κ) : w (s k) * w k + w k * w (s k) = c k • 1 := by
  rw [hw.rel, if_pos (hw.ss k).symm, hw.cs]

end

/-- `cj g` keeps `L`. -/
def KeepsL (w : κ → Matrix (Fin m) (Fin m) K) (g : GL (Fin m) K) : Prop :=
  ∀ k, cj g (w k) ∈ Lsp w

theorem KeepsL.mem {g : GL (Fin m) K} (hg : KeepsL w g) {X : Matrix (Fin m) (Fin m) K}
    (hX : X ∈ Lsp w) : cj g X ∈ Lsp w := by
  have : Lsp w ≤ (Lsp w).comap (cjL g) := by
    rw [Lsp, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hg k
  exact this hX

theorem cj1 (g : GL (Fin m) K) : cj g (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  rw [cj, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem cj0 (g : GL (Fin m) K) : cj g (0 : Matrix (Fin m) (Fin m) K) = 0 := by simp [cj]

theorem cj_add (g : GL (Fin m) K) (X Y : Matrix (Fin m) (Fin m) K) : cj g (X + Y) = cj g X + cj g Y :=
  (cjL g).map_add X Y

theorem cj_smul (g : GL (Fin m) K) (a : K) (X : Matrix (Fin m) (Fin m) K) :
    cj g (a • X) = a • cj g X := (cjL g).map_smul a X

theorem mul_eq_cj (g : GL (Fin m) K) (X : Matrix (Fin m) (Fin m) K) :
    g.val * X = cj g X * g.val := by
  rw [cj, mul_assoc _ _ g.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Only the scalars act trivially. -/
theorem scalar_of_fix (hw : Cliff w s c) {g : GL (Fin m) K} (h : ∀ k, cj g (w k) = w k) :
    ∃ a : K, g.val = a • 1 := hw.comm _ fun k ↦ by rw [mul_eq_cj, h]

end Kourovka.Blueprint.TrackE
