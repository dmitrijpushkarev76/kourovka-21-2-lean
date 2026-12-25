import KourovkaLean.TrackE.Spin.CenterOdd

/-!
# The centre of the derived group in the types `B`, `D`, `²D`, `q` odd
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin

variable {K : Type*} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] {m N : ℕ}
  {w : κ → Matrix (Fin m) (Fin m) K} {s : κ → κ} {c : κ → K}

/-- `x i`, `y i` are the indices of `c_i`, `a_i`. -/
structure Idx (s : κ → κ) (c : κ → K) (x y : Fin N → κ) : Prop where
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i j, x i ≠ y j
  hs : ∀ i, s (x i) = y i
  c1 : ∀ i, c (x i) = 1

variable {x y : Fin N → κ}

theorem Idx.hs' (I : Idx s c x y) (hw : Cliff w s c) (i : Fin N) : s (y i) = x i := by
  rw [← I.hs, hw.ss]

variable {G : Type*} [Group G] {ι : G →* GL (Fin m) K}

theorem comm_EL (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) {i j k : Fin N} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (h1 : InG ι (w (x i) * w (y j))) (h2 : InG ι (w (x j) * w (y k))) :
    InC ι (w (x i) * w (y k)) := by
  have := comm_W hw e (i := x i) (j := x j) (I.c1 j) (fun h ↦ hij (I.hx h))
    (by rw [I.hs]; exact (I.hxy _ _).symm) (by rw [I.hs]; exact (I.hxy _ _).symm)
    (by rw [I.hs]; exact (I.hxy _ _).symm) (by rw [I.hs]; exact h1) (wL (y k)) h2 (r := 0)
    (by rw [cf_w hw, I.hs, if_neg fun h ↦ hik (I.hy h)])
    (by rw [cf_w hw, if_neg (I.hxy _ _)])
    (by rw [cf_w hw, I.hs, if_neg fun h ↦ hjk (I.hy h)])
    (by rw [sq_zero hw (by rw [I.hs' hw]; exact I.hxy _ _), zero_smul])
  simpa using this

/-- From the simple root elements of the part `A_{M-1}` to all its root elements. -/
theorem chainL (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (M : ℕ) (hM : M ≤ N)
    (h1 : ∀ i (hi : i + 1 < M), InG ι (w (x ⟨i, by omega⟩) * w (y ⟨i + 1, by omega⟩)))
    (h2 : ∀ i (hi : i + 1 < M), InG ι (w (x ⟨i + 1, by omega⟩) * w (y ⟨i, by omega⟩)))
    (i j : Fin N) (hi : (i : ℕ) < M) (hj : (j : ℕ) < M) (hij : i ≠ j) :
    InG ι (w (x i) * w (y j)) := by
  have key : ∀ d i (hi : i + d + 1 < M),
      InG ι (w (x ⟨i, by omega⟩) * w (y ⟨i + d + 1, by omega⟩)) ∧
        InG ι (w (x ⟨i + d + 1, by omega⟩) * w (y ⟨i, by omega⟩)) := by
    intro d
    induction d with
    | zero => exact fun i hi ↦ ⟨h1 i hi, h2 i hi⟩
    | succ d ih =>
      intro i hi
      obtain ⟨a1, a2⟩ := ih i (by omega)
      have b1 := h1 (i + d + 1) (by omega)
      have b2 := h2 (i + d + 1) (by omega)
      constructor
      · exact (comm_EL hw e I (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]; omega) a1 b1).inG
      · exact (comm_EL hw e I (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) b2 a2).inG
  have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + d + 1 := ⟨j - i - 1, by omega⟩
    have := (key d i (by omega)).1
    have e : (⟨i + d + 1, by omega⟩ : Fin N) = j := Fin.ext hd.symm
    rwa [e] at this
  · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = j + d + 1 := ⟨i - j - 1, by omega⟩
    have := (key d j (by omega)).2
    have e : (⟨j + d + 1, by omega⟩ : Fin N) = i := Fin.ext hd.symm
    rwa [e] at this

/-- The centre of the derived group acts by scalars on the `c_i`, `a_i`, `i < M`. -/
theorem center_scalarL (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (M : ℕ) (hM : M ≤ N)
    (hM3 : 3 ≤ M)
    (hE : ∀ i j : Fin N, (i : ℕ) < M → (j : ℕ) < M → i ≠ j → InG ι (w (x i) * w (y j)))
    {z : G} (hzU : KeepsL w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    ∃ a b : K, a * b = 1 ∧ (∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (x i)) = a • w (x i)) ∧
      ∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (y i)) = b • w (y i) := by
  obtain ⟨a, b, h1, h2, h3⟩ := scalar_onL hw e hzU x y I.hx I.hy I.hxy I.hs I.c1 (below N M)
    (by rw [card_below hM]; exact hM3) (fun i hi j hj hij ↦ by
      rw [mem_below] at hi hj
      obtain ⟨k, hk, hki, hkj⟩ : ∃ k : Fin N, (k : ℕ) < M ∧ k ≠ i ∧ k ≠ j := by
        by_contra hcon
        push Not at hcon
        have : below N M ⊆ {i, j} := fun k hk ↦ by
          by_cases h : k = i
          · simp [h]
          · simp [hcon k (mem_below.1 hk) h]
        have := (Finset.card_le_card this).trans Finset.card_le_two
        rw [card_below hM] at this
        omega
      exact (comm_EL hw e I hki.symm hkj hij (hE i k hi hk hki.symm) (hE k j hk hj hkj)).fix hz)
  exact ⟨a, b, h1, fun i hi ↦ h2 i (mem_below.2 hi), fun i hi ↦ h3 i (mem_below.2 hi)⟩

/-- `z` acts as `a` on `c_i`, `a_i`, `i < M`, and as `a⁻¹` on every vector `W` in the group that is
orthogonal to the first and the `M`-th plane. -/
theorem center_step (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (M : ℕ) (hM : M ≤ N)
    (hM2 : 2 ≤ M)
    (hE : ∀ i j : Fin N, (i : ℕ) < M → (j : ℕ) < M → i ≠ j → InG ι (w (x i) * w (y j)))
    {z : G} (hzU : KeepsL w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) {a b : K} (hab : a * b = 1)
    (z1 : ∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (x i)) = a • w (x i))
    (z2 : ∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (y i)) = b • w (y i)) {i j : Fin N}
    (hi : (i : ℕ) < M) (hj : (j : ℕ) < M) (hij : i ≠ j) {W : Matrix (Fin m) (Fin m) K}
    (hW : W ∈ Lsp w) (h2 : InG ι (w (x j) * W)) {r : K} (hr : W * W = r • 1)
    (w1 : cf w s c e (x i) W = 0) (w2 : cf w s c e (y i) W = 0)
    (w3 : cf w s c e (x j) W = 0) (w4 : cf w s c e (y j) W = 0) :
    a • cj (ι z) W = W ∧ r * (a * a) = r := by
  have q1 : x i ≠ x j := fun h ↦ hij (I.hx h)
  have q2 : s (x i) ≠ x j := by rw [I.hs]; exact (I.hxy _ _).symm
  have q3 : s (x j) ≠ x j := by rw [I.hs]; exact (I.hxy _ _).symm
  have q4 : s (x i) ≠ x i := by rw [I.hs]; exact (I.hxy _ _).symm
  have hc := comm_W hw e (I.c1 j) q1 q2 q3 q4 (by rw [I.hs]; exact hE i j hi hj hij) hW h2
    (by rw [I.hs]; exact w2) w3 (by rw [I.hs]; exact w4) hr
  exact stepL hw e hzU hab (I.c1 i) q1 q2 q3 q4 (z1 i hi) (z1 j hj) (by rw [I.hs]; exact z2 i hi)
    (by rw [I.hs]; exact z2 j hj) hW w1 w3 (hc.fix hz)

/-- From the scalar to the sign. -/
theorem sign_of {a b : K} (hab : a * b = 1) (haa : a * a = 1) : b = a ∧ (a = 1 ∨ a = -1) := by
  refine ⟨?_, mul_self_eq_one_iff.1 haa⟩
  calc b = a * a * b := by rw [haa, one_mul]
    _ = a := by rw [mul_assoc, hab, mul_one]

theorem inv_step {a : K} (haa : a * a = 1) {Z W : Matrix (Fin m) (Fin m) K} (h : a • Z = W) :
    Z = a • W := by rw [← h, smul_smul, haa, one_smul]

theorem pm_of {g : GL (Fin m) K} {a : K} (ha : a = 1 ∨ a = -1) (h : ∀ k, cj g (w k) = a • w k) :
    (∀ k, cj g (w k) = w k) ∨ ∀ k, cj g (w k) = -w k := by
  rcases ha with rfl | rfl
  · left; intro k; rw [h, one_smul]
  · right; intro k; rw [h, neg_smul, one_smul]

/-- Type `B`: `o` is the index of the vector of square 1 orthogonal to all `c_i`, `a_i`. -/
theorem center_B_odd (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (hN : 3 ≤ N) {o : κ}
    (ho1 : ∀ i, x i ≠ o) (ho2 : ∀ i, y i ≠ o) (ho : ∀ k, k = o ∨ (∃ i, k = x i) ∨ ∃ i, k = y i)
    (hoo : w o * w o = 1)
    (hE : ∀ i j : Fin N, i ≠ j → InG ι (w (x i) * w (y j)))
    (hl : InG ι (w (x ⟨N - 1, by omega⟩) * w o))
    {z : G} (hzU : KeepsL w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    (∀ k, cj (ι z) (w k) = w k) ∨ ∀ k, cj (ι z) (w k) = -w k := by
  obtain ⟨a, b, h1, h2, h3⟩ := center_scalarL hw e I N le_rfl hN (fun i j _ _ ↦ hE i j) hzU hz
  obtain ⟨h4, h5⟩ := center_step hw e I N le_rfl (by omega) (fun i j _ _ ↦ hE i j) hzU hz h1 h2 h3
    (i := ⟨0, by omega⟩) (j := ⟨N - 1, by omega⟩) (Fin.is_lt _) (Fin.is_lt _)
    (by simp [Fin.ext_iff]; omega) (wL o) hl (r := 1) (by rw [hoo, one_smul])
    (by rw [cf_w hw, if_neg (ho1 _)]) (by rw [cf_w hw, if_neg (ho2 _)])
    (by rw [cf_w hw, if_neg (ho1 _)]) (by rw [cf_w hw, if_neg (ho2 _)])
  rw [one_mul] at h5
  obtain ⟨rfl, ha⟩ := sign_of h1 h5
  refine pm_of ha fun k ↦ ?_
  rcases ho k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [inv_step h5 h4, h2 i i.2, h3 i i.2]

/-- Type `D`. -/
theorem center_D_odd (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (hN : 3 ≤ N)
    (ho : ∀ k, (∃ i, k = x i) ∨ ∃ i, k = y i)
    (hE : ∀ i j : Fin N, i ≠ j → InG ι (w (x i) * w (y j)))
    (hl : InG ι (w (x ⟨N - 2, by omega⟩) * w (x ⟨N - 1, by omega⟩)))
    {z : G} (hzU : KeepsL w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    (∀ k, cj (ι z) (w k) = w k) ∨ ∀ k, cj (ι z) (w k) = -w k := by
  obtain ⟨a, b, h1, h2, h3⟩ := center_scalarL hw e I N le_rfl hN (fun i j _ _ ↦ hE i j) hzU hz
  obtain ⟨h4, -⟩ := center_step hw e I N le_rfl (by omega) (fun i j _ _ ↦ hE i j) hzU hz h1 h2 h3
    (i := ⟨0, by omega⟩) (j := ⟨N - 2, by omega⟩) (Fin.is_lt _) (Fin.is_lt _)
    (by simp [Fin.ext_iff]; omega) (wL (x ⟨N - 1, by omega⟩)) hl (r := 0)
    (by rw [sq_zero hw (by rw [I.hs]; exact (I.hxy _ _).symm), zero_smul])
    (by rw [cf_w hw, if_neg fun h ↦ by have := I.hx h; simp [Fin.ext_iff] at this; omega])
    (by rw [cf_w hw, if_neg (I.hxy _ _).symm])
    (by rw [cf_w hw, if_neg fun h ↦ by have := I.hx h; simp [Fin.ext_iff] at this; omega])
    (by rw [cf_w hw, if_neg (I.hxy _ _).symm])
  rw [h2 _ (Fin.is_lt _), smul_smul] at h4
  have h5 : a * a = 1 := by
    have := congrArg (cf w s c e (x ⟨N - 1, by omega⟩)) h4
    rw [map_smul, cf_w hw, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  obtain ⟨rfl, ha⟩ := sign_of h1 h5
  refine pm_of ha fun k ↦ ?_
  rcases ho k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h2 i i.2, h3 i i.2]

/-- Type `²D`. -/
theorem center_twistedD_odd (hw : Cliff w s c) (e : Fin m) (I : Idx s c x y) (hN : 4 ≤ N)
    (ho : ∀ k, (∃ i, k = x i) ∨ ∃ i, k = y i)
    (hE : ∀ i j : Fin N, (i : ℕ) < N - 1 → (j : ℕ) < N - 1 → i ≠ j → InG ι (w (x i) * w (y j)))
    {u v : K} (huv : u ≠ v)
    (hl1 : InG ι (w (x ⟨N - 2, by omega⟩) *
      ((1 : K) • w (y ⟨N - 1, by omega⟩) + (1 : K) • w (x ⟨N - 1, by omega⟩))))
    (hl2 : InG ι (w (x ⟨N - 2, by omega⟩) *
      (u • w (y ⟨N - 1, by omega⟩) + v • w (x ⟨N - 1, by omega⟩))))
    {z : G} (hzU : KeepsL w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    (∀ k, cj (ι z) (w k) = w k) ∨ ∀ k, cj (ι z) (w k) = -w k := by
  obtain ⟨a, b, h1, h2, h3⟩ := center_scalarL hw e I (N - 1) (by omega) (by omega) hE hzU hz
  set o : Fin N := ⟨N - 1, by omega⟩ with ho'
  have hW2 : ∀ p q : K, (p • w (y o) + q • w (x o)) * (p • w (y o) + q • w (x o)) = (p * q) • 1 := by
    intro p q
    have q1 := rel1 hw (x o)
    rw [I.hs, I.c1, one_smul] at q1
    have q2 := sq_zero hw (k := x o) (by rw [I.hs]; exact (I.hxy _ _).symm)
    have q3 := sq_zero hw (k := y o) (by rw [I.hs' hw]; exact I.hxy _ _)
    calc _ = (p * p) • (w (y o) * w (y o)) + (q * q) • (w (x o) * w (x o)) +
          (p * q) • (w (y o) * w (x o) + w (x o) * w (y o)) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
            rw [mul_comm q p]; abel
      _ = _ := by rw [q1, q2, q3]; simp
  have main : ∀ p q : K, InG ι (w (x ⟨N - 2, by omega⟩) * (p • w (y o) + q • w (x o))) →
      a • cj (ι z) (p • w (y o) + q • w (x o)) = p • w (y o) + q • w (x o) ∧
        p * q * (a * a) = p * q := by
    intro p q hpq
    have n1 : ∀ i : Fin N, (i : ℕ) < N - 1 → i ≠ o := fun i hi h ↦ by
      rw [h] at hi; exact lt_irrefl _ hi
    have n2 : ∀ i : Fin N, (i : ℕ) < N - 1 → cf w s c e (x i) (p • w (y o) + q • w (x o)) = 0 := by
      intro i hi
      rw [map_add, map_smul, map_smul, cf_w hw, cf_w hw, if_neg (I.hxy _ _),
        if_neg fun h ↦ n1 i hi (I.hx h)]; simp
    have n3 : ∀ i : Fin N, (i : ℕ) < N - 1 → cf w s c e (y i) (p • w (y o) + q • w (x o)) = 0 := by
      intro i hi
      rw [map_add, map_smul, map_smul, cf_w hw, cf_w hw, if_neg (I.hxy _ _).symm,
        if_neg fun h ↦ n1 i hi (I.hy h)]; simp
    have i1 : ((⟨0, by omega⟩ : Fin N) : ℕ) < N - 1 := by simp; omega
    have i2 : ((⟨N - 2, by omega⟩ : Fin N) : ℕ) < N - 1 := by simp; omega
    exact center_step hw e I (N - 1) (by omega) (by omega) hE hzU hz h1 h2 h3 i1 i2
      (by simp [Fin.ext_iff]; omega)
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (wL _)) (Submodule.smul_mem _ _ (wL _))) hpq
      (hW2 p q) (n2 _ i1) (n3 _ i1) (n2 _ i2) (n3 _ i2)
  obtain ⟨m1, h5⟩ := main 1 1 hl1
  obtain ⟨m2, -⟩ := main u v hl2
  rw [one_mul, one_mul] at h5
  have m1' := inv_step h5 m1
  have m2' := inv_step h5 m2
  obtain ⟨rfl, ha⟩ := sign_of h1 h5
  have hd : u - v ≠ 0 := sub_ne_zero.2 huv
  have f1 : cj (ι z) (w (y o)) = b • w (y o) := by
    have e1 : (u - v) • w (y o) = (u • w (y o) + v • w (x o)) + (-v) • ((1 : K) • w (y o) + (1 : K) • w (x o)) := by
      simp only [one_smul, smul_add, neg_smul, sub_smul]; abel
    have := congrArg (cj (ι z)) e1
    rw [cj_add, cj_smul, cj_smul, m1', m2', smul_comm (-v), ← smul_add, ← e1, smul_comm b] at this
    exact smul_right_injective _ hd this
  have f2 : cj (ι z) (w (x o)) = b • w (x o) := by
    have e1 : (u - v) • w (x o) = u • ((1 : K) • w (y o) + (1 : K) • w (x o)) + (-1 : K) • (u • w (y o) + v • w (x o)) := by
      simp only [one_smul, smul_add, neg_smul, sub_smul]; abel
    have := congrArg (cj (ι z)) e1
    rw [cj_add, cj_smul, cj_smul, cj_smul, m1', m2', smul_comm u, smul_comm (-1 : K), ← smul_add, ← e1,
      smul_comm b] at this
    exact smul_right_injective _ hd this
  have hlt : ∀ i : Fin N, i ≠ o → (i : ℕ) < N - 1 := fun i hi ↦ by
    have := i.2
    have h : (i : ℕ) ≠ N - 1 := fun h ↦ hi (Fin.ext h)
    omega
  refine pm_of ha fun k ↦ ?_
  rcases ho k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_cases hi : i = o
    · rw [hi, f2]
    · exact h2 i (hlt i hi)
  · by_cases hi : i = o
    · rw [hi, f1]
    · exact h3 i (hlt i hi)

end Kourovka.Blueprint.TrackE
