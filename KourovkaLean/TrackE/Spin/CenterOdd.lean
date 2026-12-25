import KourovkaLean.TrackE.Spin.Cliff

/-!
# The centre of the derived group acts as `1` or `-1` on the vectors, `q` odd
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin

variable {K : Type*} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}
  {w : κ → Matrix (Fin m) (Fin m) K} {s : κ → κ} {c : κ → K}

/-- An element that commutes with the `c_i a_j`, `i ≠ j` in a set of at least three indices, acts on
these `c_i`, `a_i` as scalars. `x i`, `y i` are the indices of `c_i`, `a_i`. -/
theorem scalar_onL (hw : Cliff w s c) (e : Fin m) {z : GL (Fin m) K} (hz : KeepsL w z) {ι : Type}
    [DecidableEq ι] (x y : ι → κ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hs : ∀ i, s (x i) = y i) (hc1 : ∀ i, c (x i) = 1)
    (J : Finset ι) (hJ : 3 ≤ J.card)
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (x i) * w (y j)) = w (x i) * w (y j)) :
    ∃ a b : K, a * b = 1 ∧ (∀ i ∈ J, cj z (w (x i)) = a • w (x i)) ∧
      ∀ i ∈ J, cj z (w (y i)) = b • w (y i) := by
  have hs' : ∀ i, s (y i) = x i := fun i ↦ by rw [← hs, hw.ss]
  have hc2 : ∀ i, c (y i) = 1 := fun i ↦ by rw [← hs, hw.cs, hc1]
  -- the bracket with `c_i a_j`
  have br : ∀ i j, ∀ X ∈ Lsp w, w (x i) * w (y j) * X - X * (w (x i) * w (y j)) =
      cf w s c e (x j) X • w (x i) - cf w s c e (y i) X • w (y j) := by
    intro i j X hX
    have h1 := w_anti hw e (y j) hX
    have h2 := w_anti hw e (x i) hX
    rw [hs', hc2, one_mul] at h1
    rw [hs, hc1, one_mul] at h2
    calc _ = w (x i) * (w (y j) * X + X * w (y j)) - (w (x i) * X + X * w (x i)) * w (y j) := by
          noncomm_ring
      _ = _ := by rw [h1, h2, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  have brz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ X ∈ Lsp w,
      cj z (cf w s c e (x j) X • w (x i) - cf w s c e (y i) X • w (y j)) =
        cf w s c e (x j) (cj z X) • w (x i) - cf w s c e (y i) (cj z X) • w (y j) := by
    intro i hi j hj hij X hX
    rw [← br i j X hX, ← br i j _ (hz.mem hX), ← cjL_apply, map_sub, cjL_apply, cjL_apply,
      cj_mul_mul z (w (x i) * w (y j)) X, cj_mul_mul z X (w (x i) * w (y j)), hc i hi j hj hij]
  have hC : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (x i)) =
      cf w s c e (x j) (cj z (w (x j))) • w (x i) -
        cf w s c e (y i) (cj z (w (x j))) • w (y j) := by
    intro i hi j hj hij
    have := brz i hi j hj hij _ (wL (x j))
    simpa [cf_w hw, (hxy _ _).symm] using this
  have hA : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → -cj z (w (y j)) =
      cf w s c e (x j) (cj z (w (y i))) • w (x i) -
        cf w s c e (y i) (cj z (w (y i))) • w (y j) := by
    intro i hi j hj hij
    have := brz i hi j hj hij _ (wL (y i))
    rw [cf_w hw, cf_w hw, if_neg (hxy _ _), if_pos rfl, zero_smul, one_smul, zero_sub, ← cjL_apply,
      map_neg, cjL_apply] at this
    exact this
  have third : ∀ i j : ι, ∃ k ∈ J, k ≠ i ∧ k ≠ j := by
    intro i j
    by_contra hcon
    push Not at hcon
    have : J ⊆ {i, j} := fun k hk ↦ by
      by_cases h : k = i
      · simp [h]
      · simp [hcon k hk h]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have hC' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (x i)) =
      cf w s c e (x j) (cj z (w (x j))) • w (x i) := by
    intro i hi j hj hij
    obtain ⟨k, hk, hki, hkj⟩ := third i j
    have h1 := hC i hi j hj hij
    have h2 := hC i hi k hk hki.symm
    have h3 := congrArg (cf w s c e (y j)) (h1.symm.trans h2)
    simp [cf_w hw, (hxy _ _).symm, hy.eq_iff, hkj.symm] at h3
    rw [h3, zero_smul, sub_zero] at h1
    exact h1
  have hA' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → cj z (w (y j)) =
      cf w s c e (y i) (cj z (w (y i))) • w (y j) := by
    intro i hi j hj hij
    obtain ⟨k, hk, hki, hkj⟩ := third i j
    have h1 := hA i hi j hj hij
    have h2 := hA k hk j hj hkj
    have h3 := congrArg (cf w s c e (x i)) (h1.symm.trans h2)
    simp [cf_w hw, hxy, hx.eq_iff, hki.symm] at h3
    rw [h3, zero_smul, zero_sub, neg_inj] at h1
    exact h1
  obtain ⟨o, ho⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have eC : ∀ i ∈ J, cf w s c e (x i) (cj z (w (x i))) = cf w s c e (x o) (cj z (w (x o))) := by
    intro i hi
    by_cases h : i = o
    · rw [h]
    · rw [hC' i hi o ho h]
      simp [cf_w hw]
  have eA : ∀ i ∈ J, cf w s c e (y i) (cj z (w (y i))) = cf w s c e (y o) (cj z (w (y o))) := by
    intro i hi
    by_cases h : i = o
    · rw [h]
    · rw [hA' o ho i hi (Ne.symm h)]
      simp [cf_w hw]
  refine ⟨cf w s c e (x o) (cj z (w (x o))), cf w s c e (y o) (cj z (w (y o))), ?_, ?_, ?_⟩
  · obtain ⟨k, hk, hko, -⟩ := third o o
    have h1 := rel1 hw (x k)
    rw [hc1, one_smul, hs] at h1
    have h2 := congrArg (cj z) h1
    rw [cj1, cj_add, cj_mul_mul, cj_mul_mul, hC' k hk o ho hko, hA' o ho k hk hko.symm] at h2
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h2
    rw [mul_comm (cf w s c e (x o) _) (cf w s c e (y o) _), ← smul_add, h1] at h2
    have h3 := congrFun (congrFun h2 e) e
    rw [mul_comm]
    simpa using h3
  · intro i hi
    obtain ⟨k, hk, hki, -⟩ := third i i
    rw [hC' i hi k hk hki.symm, eC k hk]
  · intro i hi
    obtain ⟨k, hk, hki, -⟩ := third i i
    rw [hA' k hk i hi hki, eA k hk]

/-- `Y = a_i c_i Y - c_i Y a_i` when `Y` anticommutes with `a_i`. -/
theorem peelL {A C Y : Matrix (Fin m) (Fin m) K} (h1 : A * C + C * A = 1) (hY : A * Y + Y * A = 0) :
    A * (C * Y) - C * Y * A = Y := by
  calc _ = (A * C + C * A) * Y - C * (A * Y + Y * A) := by noncomm_ring
    _ = Y := by rw [h1, hY]; simp

/-- The step with a vector `W` orthogonal to `c_i`, `a_i`, `c_j`, `a_j`: if `z` fixes
`c_i W + r c_i c_j`, then `z W = a⁻¹ W` and `r a² = r`. -/
theorem stepL (hw : Cliff w s c) (e : Fin m) {z : GL (Fin m) K} (hz : KeepsL w z) {a b r : K}
    (hab : a * b = 1) {i j : κ} (hi : c i = 1) (hij : i ≠ j) (hij' : s i ≠ j) (hjj : s j ≠ j)
    (hii : s i ≠ i) (zi : cj z (w i) = a • w i) (zj : cj z (w j) = a • w j)
    (zi' : cj z (w (s i)) = b • w (s i)) (zj' : cj z (w (s j)) = b • w (s j))
    {W : Matrix (Fin m) (Fin m) K} (hW : W ∈ Lsp w)
    (hWi : cf w s c e i W = 0) (hWj : cf w s c e j W = 0)
    (hf : cj z (w i * W + r • (w i * w j)) = w i * W + r • (w i * w j)) :
    a • cj z W = W ∧ r * (a * a) = r := by
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have hzero : ∀ k, cf w s c e k W = 0 → cj z (w (s k)) = b • w (s k) → cf w s c e k (cj z W) = 0 := by
    intro k hk hzk
    have h1 := w_anti hw e (s k) hW
    rw [hw.ss, hk, mul_zero, zero_smul] at h1
    have h2 := congrArg (cj z) h1
    rw [cj0, cj_add, cj_mul_mul, cj_mul_mul, hzk, smul_mul_assoc, mul_smul_comm, ← smul_add] at h2
    have h3 := (smul_eq_zero.1 h2).resolve_left hb
    rw [cf_apply, h3]; simp
  have hzW := hz.mem hW
  have z1 := hzero i hWi zi'
  have z2 := hzero j hWj zj'
  have h1 : w (s i) * w i + w i * w (s i) = 1 := by rw [rel1 hw, hi, one_smul]
  have hL1 : a • cj z W + (r * (a * a)) • w j ∈ Lsp w :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hzW) (Submodule.smul_mem _ _ (wL j))
  have hL2 : W + r • w j ∈ Lsp w := Submodule.add_mem _ hW (Submodule.smul_mem _ _ (wL j))
  have q1 := peelL h1 (by
    rw [w_anti hw e _ hL1, hw.ss, map_add, map_smul, map_smul, z1, cf_w hw, if_neg hij]; simp)
  have q2 := peelL h1 (by
    rw [w_anti hw e _ hL2, hw.ss, map_add, map_smul, hWi, cf_w hw, if_neg hij]; simp)
  have h2 : w i * (a • cj z W + (r * (a * a)) • w j) = w i * (W + r • w j) := by
    rw [cj_add, cj_smul, cj_mul_mul, cj_mul_mul, zi, zj] at hf
    rw [mul_add, mul_add, mul_smul_comm r, ← hf]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [h2, q2] at q1
  have h3 := congrArg (cf w s c e j) q1
  rw [map_add, map_add, map_smul, map_smul, map_smul, z2, hWj, cf_w hw, if_pos rfl] at h3
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h3
  refine ⟨?_, h3.symm⟩
  rw [← h3] at q1
  exact (add_right_cancel q1).symm

variable {G : Type*} [Group G] {ι : G →* GL (Fin m) K}

/-- `c_i a_j`, `c_j W ∈ G` give `c_i W + r c_i c_j ∈ G'`, `r = W²`. -/
theorem comm_W (hw : Cliff w s c) (e : Fin m) {i j : κ} (hj : c j = 1) (hij : i ≠ j) (hij' : s i ≠ j)
    (hjj : s j ≠ j) (hii : s i ≠ i) (h1 : InG ι (w i * w (s j)))
    {W : Matrix (Fin m) (Fin m) K} (hW : W ∈ Lsp w) (h2 : InG ι (w j * W)) {r : K}
    (hWi : cf w s c e (s i) W = 0) (hWj : cf w s c e j W = 0) (hWj' : cf w s c e (s j) W = 0)
    (hr : W * W = r • 1) : InC ι (w i * W + r • (w i * w j)) := by
  have a1 := rel0 hw (k := i) (l := s j) (fun h ↦ hij (by rw [← hw.ss i, ← h, hw.ss]))
  have a2 : w j * W + W * w j = 0 := by rw [w_anti hw e _ hW, hWj']; simp
  have a3 : w (s j) * W + W * w (s j) = 0 := by rw [w_anti hw e _ hW, hw.ss, hWj]; simp
  have a4 : w i * W + W * w i = 0 := by rw [w_anti hw e _ hW, hWi]; simp
  refine h1.comm h2 (prod_sq (sq_zero hw hii) a1) (prod_sq (sq_zero hw hjj) a2) ?_
  exact comm_elt (A := K) (sq_zero hw hii) (sq_zero hw (by rw [hw.ss]; exact hjj.symm)) a1
    (rel0 hw hij'.symm) (by rw [rel1 hw, hj, one_smul]) a4 a3 (sq_zero hw hjj) a2 hr

end Kourovka.Blueprint.TrackE
