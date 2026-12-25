import KourovkaLean.TrackB.V.WeylTorus
import KourovkaLean.TrackB.V.Primes

/-!
# `V_torus_order`

`weyl_step_E6`, `weyl_step_2E6`, `weyl_step_E7` hold for every `q`, odd or even, and `weyl_step_E7`
covers all four classes 18, 14, 9, 7 (TEXT G).
-/

namespace Kourovka.Blueprint.TB5

open Allowed Matrix Polynomial TauCeti.DynkinType
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-- From an integral matrix `M` that permutes the `W_i` up to the sign `ε` to `|det(q M - 1)|`. -/
theorem cyc_of_perm {n m : ℕ} {W : Fin m → Fin n → ℤ} (hW : Submodule.span ℤ (Set.range W) = ⊤)
    {M : Matrix (Fin n) (Fin n) ℤ} {σ : Equiv.Perm (Fin m)} {ε : ℤ} (hε : ε * ε = 1)
    (hM : ∀ i, W i ᵥ* M = ε • W (σ i)) {q : ℕ} (hq : 0 < q) :
    ∃ (l : Multiset ℕ) (D : Matrix (Fin n) (Fin n) ℚ) (τ : Equiv.Perm (Fin m)),
      (∀ i ∈ l, 0 < i) ∧ (l.map Nat.totient).sum = n ∧
      ((q : ℤ) • M - 1).det.natAbs = (l.map fun i ↦ cycVal i q).prod ∧
      D.charpoly = (l.map fun i ↦ cyclotomic i ℚ).prod ∧ Act W ((ε : ℚ) • D) τ := by
  classical
  have hεq : (ε : ℚ) * ε = 1 := by exact_mod_cast hε
  let N : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hN : Act W ((ε : ℚ) • Nᵀ) σ := by
    intro i
    have h1 : Nᵀ *ᵥ (fun c ↦ (W i c : ℚ)) = (ε : ℚ) • fun c ↦ (W (σ i) c : ℚ) := by
      rw [Matrix.mulVec_transpose]
      funext c
      have h2 := congrArg (Int.cast : ℤ → ℚ) (congrFun (hM i) c)
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
      push_cast at h2
      exact h2
    rw [Matrix.smul_mulVec, h1, smul_smul, hεq, one_smul]
  let K := orderOf σ
  have hK : 0 < K := orderOf_pos σ
  have hpow : ((ε : ℚ) • Nᵀ) ^ K = 1 := by
    refine eq_one_of_fix hW fun i ↦ ?_
    rw [hN.pow, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hN2 : N ^ (2 * K) = 1 := by
    have h1 : ((ε : ℚ) • Nᵀ) ^ (2 * K) = 1 := by rw [mul_comm, pow_mul, hpow, one_pow]
    rw [_root_.smul_pow, pow_mul, pow_two, hεq, one_pow, one_smul, ← Matrix.transpose_pow] at h1
    rw [← Matrix.transpose_transpose (N ^ (2 * K)), h1, Matrix.transpose_one]
  have hM2 : M ^ (2 * K) = 1 := by
    have h1 : (Int.castRingHom ℚ).mapMatrix (M ^ (2 * K)) = (Int.castRingHom ℚ).mapMatrix 1 := by
      rw [map_pow, map_one]; exact hN2
    exact Matrix.map_injective (Int.cast_injective (α := ℚ)) h1
  have hA : ((q : ℤ) • M) ^ (2 * K) = ((q ^ (2 * K) : ℕ) : ℤ) • 1 := by
    rw [_root_.smul_pow, hM2]; push_cast; rfl
  obtain ⟨l, B, B', b1, b2, b3, b4, l1, l2, l3⟩ := TB4.det_cyc (by omega) hq _ hA
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hB : B = N := by
    refine smul_right_injective _ hq0 ?_
    change (q : ℚ) • B = (q : ℚ) • N
    rw [← b1]
    ext i j
    change (((q : ℤ) * M i j : ℤ) : ℚ) = (q : ℚ) * ((M i j : ℤ) : ℚ)
    push_cast; rfl
  subst hB
  refine ⟨l, B'ᵀ, σ⁻¹, fun i hi ↦ Nat.pos_of_dvd_of_pos (l1 i hi) (by omega), l2, l3, ?_, fun i ↦ ?_⟩
  · rw [Matrix.charpoly_transpose, b4]
  · have h1 := hN (σ⁻¹ i)
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h1
    rw [← h1, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hεq, one_smul,
      ← Matrix.transpose_mul, b2, Matrix.transpose_one, Matrix.one_mulVec]

/-- **`E6`:** `Φ12` occurs only with `Φ3`. -/
theorem weyl_step_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ l : Multiset ℕ, (∀ i ∈ l, 0 < i) ∧ (l.map Nat.totient).sum = 6 ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = (l.map fun i ↦ cycVal i q.card).prod ∧
      (12 ∈ l → l = {12, 3}) := by
  obtain ⟨M, σ, h1, h2⟩ := tor_E6 q hv T hT
  obtain ⟨l, D, τ, l1, l2, l3, l4, l5⟩ := cyc_of_perm span_range_e6MinusculeWeight_eq_top (ε := 1)
    (by norm_num) (fun i ↦ by rw [h1, one_smul]) (fo_pos ⟨_, hv⟩)
  refine ⟨l, l1, l2, h2.trans l3, weyl_E6 (D := D) (τ := τ) ?_ l1 l2 l4⟩
  simpa using l5

/-- The characteristic polynomial of `-D`, in even degree. -/
theorem charpoly_neg_even {n : ℕ} (hn : Even n) (D : Matrix (Fin n) (Fin n) ℚ) :
    (-D).charpoly = D.charpoly.comp (-X) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_comp, eval_neg, eval_X, Matrix.eval_charpoly, Matrix.eval_charpoly]
  have h1 : Matrix.scalar (Fin n) x - -D = -(Matrix.scalar (Fin n) (-x) - D) := by
    rw [map_neg]; abel
  rw [h1, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, one_mul]

theorem weyl_2E6 {D : Matrix (Fin 6) (Fin 6) ℚ} {τ : Equiv.Perm (Fin 27)}
    (h : Act e6MinusculeWeight (-D) τ) {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i)
    (hs : (l.map Nat.totient).sum = 6)
    (hc : D.charpoly = (l.map fun i ↦ cyclotomic i ℚ).prod) (h12 : 12 ∈ l) : l = {12, 6} := by
  classical
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h12
  rw [Multiset.map_cons, Multiset.sum_cons, show Nat.totient 12 = 4 by decide +kernel] at hs
  have hn := charpoly_neg_even (by decide) D
  rw [hc] at hn
  -- the list `l'` for `-D`
  have key : ∀ t' : Multiset ℕ, t' ≠ {3} → (∀ i ∈ t', 0 < i) → (t'.map Nat.totient).sum = 2 →
      ((12 ::ₘ t).map fun i ↦ cyclotomic i ℚ).prod.comp (-X) =
        ((12 ::ₘ t').map fun i ↦ cyclotomic i ℚ).prod → False := by
    intro t' h1 h2 h3 h4
    have h5 := weyl_E6 h (l := 12 ::ₘ t') (by
      intro i hi
      rcases Multiset.mem_cons.1 hi with rfl | hi
      · norm_num
      · exact h2 i hi) (by
      rw [Multiset.map_cons, Multiset.sum_cons, h3, show Nat.totient 12 = 4 by decide +kernel])
      (hn.trans h4) (Multiset.mem_cons_self _ _)
    exact h1 ((Multiset.cons_inj_right 12).1 h5)
  have t1 : Nat.totient 1 = 1 := by decide +kernel
  have t2 : Nat.totient 2 = 1 := by decide +kernel
  have t4 : Nat.totient 4 = 2 := by decide +kernel
  have t6 : Nat.totient 6 = 2 := by decide +kernel
  rcases two_list (fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)) (by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · refine (key {6} (by decide) (by simp) (by simp [t6]) ?_).elim
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      q12, q3, q6, mul_comp, add_comp, sub_comp, X_pow_comp, X_comp, one_comp]
    ring
  · refine (key {4} (by decide) (by simp) (by simp [t4]) ?_).elim
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      q12, q4, mul_comp, add_comp, sub_comp, X_pow_comp, X_comp, one_comp]
    ring
  · rfl
  · refine (key {2, 2} (by decide) (by simp) (by simp [t2]) ?_).elim
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, q12, cyclotomic_one, cyclotomic_two, mul_comp, add_comp, sub_comp,
      X_pow_comp, X_comp, one_comp]
    ring
  · refine (key {1, 2} (by decide) (by simp) (by simp [t1, t2]) ?_).elim
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, q12, cyclotomic_one, cyclotomic_two, mul_comp, add_comp, sub_comp,
      X_pow_comp, X_comp, one_comp]
    ring
  · refine (key {1, 1} (by decide) (by simp) (by simp [t1]) ?_).elim
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, q12, cyclotomic_one, cyclotomic_two, mul_comp, add_comp, sub_comp,
      X_pow_comp, X_comp, one_comp]
    ring

/-- **`2E6`:** `Φ12` occurs only with `Φ6`. -/
theorem weyl_step_2E6 (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ l : Multiset ℕ, (∀ i ∈ l, 0 < i) ∧ (l.map Nat.totient).sum = 6 ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = (l.map fun i ↦ cycVal i q.card).prod ∧
      (12 ∈ l → l = {12, 6}) := by
  obtain ⟨M, σ, h1, h2⟩ := tor_2E6 q hv T hT
  obtain ⟨l, D, τ, l1, l2, l3, l4, l5⟩ := cyc_of_perm span_range_e6MinusculeWeight_eq_top (ε := -1)
    (by norm_num) (fun i ↦ by rw [h1, neg_one_smul]) (fo_pos ⟨_, hv⟩)
  refine ⟨l, l1, l2, h2.trans l3, weyl_2E6 (D := D) (τ := τ) ?_ l1 l2 l4⟩
  simpa using l5

/-- **`E7`:** `Φ18`, `Φ14` occur only with `Φ2`, and `Φ9`, `Φ7` only with `Φ1`. -/
theorem weyl_step_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ l : Multiset ℕ, (∀ i ∈ l, 0 < i) ∧ (l.map Nat.totient).sum = 7 ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = (l.map fun i ↦ cycVal i q.card).prod ∧
      (18 ∈ l → l = {18, 2}) ∧ (14 ∈ l → l = {14, 2}) ∧ (9 ∈ l → l = {9, 1}) ∧
        (7 ∈ l → l = {7, 1}) := by
  obtain ⟨M, σ, h1, h2⟩ := tor_E7 q hv T hT
  obtain ⟨l, D, τ, l1, l2, l3, l4, l5⟩ := cyc_of_perm span_range_e7MinusculeWeight_eq_top (ε := 1)
    (by norm_num) (fun i ↦ by rw [h1, one_smul]) (fo_pos ⟨_, hv⟩)
  refine ⟨l, l1, l2, h2.trans l3, weyl_E7 (D := D) (τ := τ) ?_ l1 l2 l4⟩
  simpa using l5

/-- A prime `u` with `ord_u(q) = e` that divides `∏ Φ_i(q)` divides `Φ_e(q)`, and `e` is in the list. -/
theorem mem_of_ord {l : Multiset ℕ} {e u q r : ℕ} (hl : ∀ i ∈ l, 0 < i)
    (hs : (l.map Nat.totient).sum = r) (hu : u.Prime) (hr : r + 1 < u)
    (hd : u ∣ (l.map fun i ↦ cycVal i q).prod) (ho : orderOf (q : ZMod u) = e) : e ∈ l := by
  obtain ⟨v, hv, hdv⟩ := hu.prime.exists_mem_multiset_dvd hd
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hv
  have hle : i.totient ≤ r := by
    rw [← hs]; exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hi)
  have hui : ¬ u ∣ i := by
    intro h
    have h1 : u - 1 ∣ i.totient := by
      rw [← Nat.totient_prime hu]; exact Nat.totient_dvd_of_dvd h
    have h2 := Nat.le_of_dvd (Nat.totient_pos.2 (hl i hi)) h1
    omega
  rw [← ho, orderOf_of_dvd_Phi hu hdv hui]; exact hi

theorem v_torus_order : V_torus_order := by
  intro hO hQ hL hU hTC hTP hTO hCC d T hT u hud
  have gen := fun (h1 : TorusCase d.val) (h2 : ¬ d.val.UsesHalfFrobenius) ↦
    TB4.iv_torus_order hO hQ hL hU hTC hTP hTO hCC d h1 h2 T hT
  have t12 : Nat.totient 12 = 4 := by decide +kernel
  have t8 : Nat.totient 8 = 4 := by decide +kernel
  have t9 : Nat.totient 9 = 6 := by decide +kernel
  have t18 : Nat.totient 18 = 6 := by decide +kernel
  have t30 : Nat.totient 30 = 8 := by decide +kernel
  have t24 : Nat.totient 24 = 8 := by decide +kernel
  obtain ⟨dv, hv⟩ := d
  cases dv with
  | F4 q =>
    obtain ⟨l, l1, l2, l3⟩ := gen trivial (TB4.not_half (by simp))
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    rw [l3] at hud ⊢
    exact ⟨fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t12.symm) h.1 hud h.2.2,
      fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t8.symm) h.1 hud h.2.2⟩
  | E8 q =>
    obtain ⟨l, l1, l2, l3⟩ := gen trivial (TB4.not_half (by simp))
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    rw [l3] at hud ⊢
    exact ⟨fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t30.symm) h.1 hud h.2.2,
      fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t24.symm) h.1 hud h.2.2⟩
  | E6 q =>
    obtain ⟨l, l1, l2, l3, l4⟩ := weyl_step_E6 q hv T hT
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    rw [l3] at hud ⊢
    refine ⟨fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t9.symm) h.1 hud h.2.2, fun h ↦ ?_⟩
    have h13 := (ge_thirteen h.1 h.2.2 (by simp [vIndex])).1
    rw [l4 (mem_of_ord l1 l2 h.1 (by omega) hud h.2.2)]
    simp [vTorus]
  | twistedE6 q =>
    obtain ⟨l, l1, l2, l3, l4⟩ := weyl_step_2E6 q hv T hT
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    rw [l3] at hud ⊢
    refine ⟨fun h ↦ TB4.cyc_only hq2 (by norm_num) l1 (l2.trans t18.symm) h.1 hud h.2.2, fun h ↦ ?_⟩
    have h13 := (ge_thirteen h.1 h.2.2 (by simp [vIndex])).1
    rw [l4 (mem_of_ord l1 l2 h.1 (by omega) hud h.2.2)]
    simp [vTorus]
  | E7 q =>
    obtain ⟨l, l1, l2, l3, l4, -, -, l5⟩ := weyl_step_E7 q hv T hT
    rw [l3] at hud ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h13 := (ge_thirteen h.1 h.2.2 (by simp [vIndex])).1
      rw [l4 (mem_of_ord l1 l2 h.1 (by omega) hud h.2.2)]
      simp [vTorus]
    · have h13 := (ge_thirteen h.1 h.2.2 (by simp [vIndex])).1
      rw [l5 (mem_of_ord l1 l2 h.1 (by omega) hud h.2.2)]
      simp [vTorus]
  | _ => exact ⟨fun h ↦ (h.2.1 rfl).elim, fun h ↦ (h.2.1 rfl).elim⟩

end Kourovka.Blueprint.TB5
