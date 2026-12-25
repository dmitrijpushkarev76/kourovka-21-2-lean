import KourovkaLean.TrackB.V.WeylMat

/-!
# `weyl_E7`

If `D` permutes the 56 weights of `E7` and `Φ18`, `Φ14`, `Φ9`, `Φ7` divides its characteristic
polynomial, then the other factor is `Φ2`, `Φ2`, `Φ1`, `Φ1`. For TEXT G as well: `q` does not occur.
-/

namespace Kourovka.Blueprint.TB5

open Polynomial Matrix TauCeti.DynkinType

local notation "W7" => e7MinusculeWeight

/-- The weights as the rows of a matrix. -/
def wm : Matrix (Fin 56) (Fin 7) ℚ := fun i a ↦ (W7 i a : ℚ)

theorem wm_act {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ) :
    wm * Dᵀ = wm.submatrix τ id := by
  ext i a
  have h1 := congrFun (h i) a
  rw [Matrix.submatrix_apply]
  change _ = (W7 (τ i) a : ℚ)
  rw [← h1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.transpose_apply, mul_comm]; rfl

/-- The invariant form. -/
theorem form_inv {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ)
    (i j : Fin 56) : e7B (τ i) (τ j) = e7B i j := by
  let Q : Matrix (Fin 7) (Fin 7) ℚ := e7TwiceInverse.map (Int.cast : ℤ → ℚ)
  have hG : (wmᵀ * wm) * Q = (24 : ℚ) • 1 := by
    ext a c
    have h1 := congrArg (Int.cast : ℤ → ℚ) (e7_gram a c)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    push_cast at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · split_ifs <;> simp
  have hD : D * (wmᵀ * wm) * Dᵀ = wmᵀ * wm := by
    have h1 : D * (wmᵀ * wm) * Dᵀ = (wm * Dᵀ)ᵀ * (wm * Dᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [h1, wm_act h]
    ext a c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    exact Equiv.sum_comp τ fun i ↦ wm i a * wm i c
  set G := wmᵀ * wm with hGd
  have c24 : ∀ {A B : Matrix (Fin 7) (Fin 7) ℚ}, A * B = (24 : ℚ) • 1 → B * A = (24 : ℚ) • 1 := by
    intro A B hAB
    have h1 : ((24 : ℚ)⁻¹ • A) * B = 1 := by
      rw [Matrix.smul_mul, hAB, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.mul_smul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have h1 : D * (G * Dᵀ * Q) = (24 : ℚ) • 1 := by
    rw [← hG]
    conv_rhs => rw [← hD]
    simp only [Matrix.mul_assoc]
  have h2 := c24 h1
  have h3 := c24 hG
  have key : Dᵀ * Q * D = Q := by
    have h4 : Q * (G * (Dᵀ * Q * D)) = Q * (G * Q) := by
      rw [hG, ← h2]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q G Q, ← Matrix.mul_assoc Q G (Dᵀ * Q * D), h3, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, one_mul] at h4
    exact smul_right_injective _ (by norm_num : (24 : ℚ) ≠ 0) h4
  have hb : ∀ i j, (e7B i j : ℚ) = (wm * Q * wmᵀ) i j := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, e7B]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [e7Dual_eq, Matrix.mul_apply]
    push_cast
    rfl
  have h5 : (wm.submatrix τ id) * Q * (wm.submatrix τ id)ᵀ = wm * Q * wmᵀ := by
    rw [← wm_act h, Matrix.transpose_mul, Matrix.transpose_transpose]
    conv_rhs => rw [← key]
    simp only [Matrix.mul_assoc]
  have h6 := congrFun (congrFun h5 i) j
  rw [← hb] at h6
  have h7 : ((wm.submatrix τ id) * Q * (wm.submatrix τ id)ᵀ) i j = (e7B (τ i) (τ j) : ℚ) := by
    rw [hb]; rfl
  rw [h7] at h6
  exact_mod_cast h6

theorem form_iter {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ)
    (a : ℕ) (i j : Fin 56) : e7B ((⇑τ)^[a] i) ((⇑τ)^[a] j) = e7B i j := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', form_inv h, ih]

theorem e7_odd (i : Fin 56) : ∃ m : ℤ, W7 i 1 + W7 i 4 + W7 i 6 = 2 * m + 1 :=
  odd_e7MinusculeWeight_add_add i

/-- A vector parallel to a weight, with entries at most 1 and odd, is that weight up to sign. -/
theorem par_weight {i j : Fin 56} (h : ∀ a b, W7 i a * W7 j b = W7 i b * W7 j a) :
    j = i ∨ ∀ c, W7 j c = - W7 i c := by
  obtain ⟨a, ha⟩ : ∃ a, W7 i a ≠ 0 := by
    by_contra h1
    push Not at h1
    obtain ⟨m, hm⟩ := e7_odd i
    rw [h1, h1, h1] at hm; omega
  have hja : W7 j a ≠ 0 := by
    intro h1
    have h2 : ∀ b, W7 j b = 0 := fun b ↦ by
      have := h a b
      rw [h1, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left ha
    obtain ⟨m, hm⟩ := e7_odd j
    rw [h2, h2, h2] at hm; omega
  have b1 := e7_bd i a
  have b2 := e7_bd j a
  rcases (show W7 i a = 1 ∨ W7 i a = -1 by omega) with h1 | h1 <;>
    rcases (show W7 j a = 1 ∨ W7 j a = -1 by omega) with h2 | h2
  · exact .inl (e7MinusculeWeight_injective (funext fun b ↦ by have := h a b; rw [h1, h2] at this; omega))
  · exact .inr fun b ↦ by have := h a b; rw [h1, h2] at this; omega
  · exact .inr fun b ↦ by have := h a b; rw [h1, h2] at this; omega
  · exact .inl (e7MinusculeWeight_injective (funext fun b ↦ by have := h a b; rw [h1, h2] at this; omega))

/-- `Φ7 Φ2` does not occur. -/
theorem e7_no72 {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ)
    (hp : aeval D (X ^ 7 + X ^ 6 + X ^ 6 + X ^ 5 + X ^ 5 + X ^ 4 + X ^ 4 + X ^ 3 + X ^ 3 + X ^ 2 +
      X ^ 2 + X + X + 1 : ℚ[X]) = 0)
    (hpar : ∀ x y : Fin 7 → ℚ, D *ᵥ x = (-1 : ℚ) • x → D *ᵥ y = (-1 : ℚ) • y →
      ∀ a b, x a * y b = x b * y a) (h7 : D ^ 7 ≠ 1) : False := by
  classical
  have key : ∀ j c, W7 ((⇑τ)^[7] j) c + 2 * W7 ((⇑τ)^[6] j) c + 2 * W7 ((⇑τ)^[5] j) c +
      2 * W7 ((⇑τ)^[4] j) c + 2 * W7 ((⇑τ)^[3] j) c + 2 * W7 ((⇑τ)^[2] j) c +
      2 * W7 ((⇑τ)^[1] j) c + W7 j c = 0 := by
    intro j c
    have := ev_zero hp (fun c ↦ (W7 j c : ℚ)) c
    simp only [map_add, ev_X h, ev_X1 h, ev_1 h, Function.iterate_zero_apply] at this
    have h1 : ((W7 ((⇑τ)^[7] j) c + 2 * W7 ((⇑τ)^[6] j) c + 2 * W7 ((⇑τ)^[5] j) c +
      2 * W7 ((⇑τ)^[4] j) c + 2 * W7 ((⇑τ)^[3] j) c + 2 * W7 ((⇑τ)^[2] j) c +
      2 * W7 ((⇑τ)^[1] j) c + W7 j c : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact_mod_cast h1
  have t14 : ∀ j, (⇑τ)^[14] j = j := by
    intro j
    refine e7MinusculeWeight_injective (funext fun c ↦ ?_)
    have k0 := key j c
    have k1 := key ((⇑τ)^[1] j) c
    have k2 := key ((⇑τ)^[2] j) c
    have k3 := key ((⇑τ)^[3] j) c
    have k4 := key ((⇑τ)^[4] j) c
    have k5 := key ((⇑τ)^[5] j) c
    have k6 := key ((⇑τ)^[6] j) c
    have k7 := key ((⇑τ)^[7] j) c
    simp only [it_add, Nat.reduceAdd] at k0 k1 k2 k3 k4 k5 k6 k7
    omega
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have f7 : ((⇑τ)^[2])^[7 ^ 1] = id := by rw [← Function.iterate_mul]; exact funext t14
  -- no fixed point of `τ²`
  have nofix : ∀ i, (⇑τ)^[2] i ≠ i := by
    intro i hi
    have neg : ∀ j, (⇑τ)^[2] j = j → D *ᵥ (fun c ↦ (W7 j c : ℚ)) = (-1 : ℚ) • fun c ↦ (W7 j c : ℚ) := by
      intro j hj
      rw [h j]
      funext c
      have p : ∀ a, (⇑τ)^[a + 2] j = (⇑τ)^[a] j := fun a ↦ by rw [Function.iterate_add_apply, hj]
      have k0 := key j c
      simp only [p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at k0
      have k1 : W7 (τ j) c = - W7 j c := by
        change W7 ((⇑τ)^[1] j) c = _
        omega
      rw [k1, Pi.smul_apply]; push_cast; simp
    have h1 := Equiv.Perm.card_fixedPoints_modEq f7
    have h2 : Fintype.card ((⇑τ)^[2]).fixedPoints ≤ 2 := by
      obtain ⟨n, hn⟩ := exists_e7MinusculeWeight_eq_neg i
      have h3 : ∀ x : ((⇑τ)^[2]).fixedPoints, x.1 ∈ ({i, n} : Finset (Fin 56)) := by
        intro x
        rcases par_weight (i := i) (j := x.1) (fun a b ↦ by
          exact_mod_cast hpar _ _ (neg i hi) (neg x.1 x.2) a b) with h4 | h4
        · simp [h4]
        · have : x.1 = n := e7MinusculeWeight_injective (by rw [hn]; exact funext h4)
          simp [this]
      calc Fintype.card ((⇑τ)^[2]).fixedPoints
          ≤ Fintype.card ({i, n} : Finset (Fin 56)) :=
            Fintype.card_le_of_injective (fun x ↦ ⟨x.1, h3 x⟩) fun x y hxy ↦
              Subtype.ext (congrArg (fun z ↦ z.1) hxy)
        _ ≤ 2 := by rw [Fintype.card_coe]; exact Finset.card_le_two
    have h3 : 0 < Fintype.card ((⇑τ)^[2]).fixedPoints := Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
    rw [Fintype.card_fin, Nat.ModEq] at h1
    omega
  -- a weight moved by `τ⁷`
  obtain ⟨i, hi⟩ : ∃ i, (⇑τ)^[7] i ≠ i := by
    by_contra h1
    push Not at h1
    exact h7 (eq_one_of_fix span_range_e7MinusculeWeight_eq_top fun j ↦ by rw [h.pow, h1])
  obtain ⟨j, hj⟩ : ∃ j, j = (⇑τ)^[7] i := ⟨_, rfl⟩
  have hd : ∀ c, W7 ((⇑τ)^[2] i) c - W7 ((⇑τ)^[2] j) c = W7 i c - W7 j c := by
    intro c
    have k0 := key i c
    have k1 := key ((⇑τ)^[1] i) c
    have k2 := key ((⇑τ)^[2] i) c
    simp only [it_add, Nat.reduceAdd] at k0 k1 k2
    rw [hj, it_add, show 2 + 7 = 9 from rfl]
    omega
  let S : Finset (Fin 56) := Finset.univ.filter fun k ↦ e7B k i - e7B k j = 2
  have hS : ∀ k ∈ S, (⇑τ)^[2] k ∈ S := by
    intro k hk
    have h1 := (Finset.mem_filter.1 hk).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← form_iter h 2 k i, ← form_iter h 2 k j] at h1
    rw [← h1]
    have sym : ∀ x y, e7B x y = ∑ a, (∑ c, W7 x c * e7TwiceInverse c a) * W7 y a := by
      intro x y
      simp only [e7B, e7Dual_eq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [sym, sym, sym, sym, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, ← mul_sub, hd]
  let g : S → S := fun k ↦ ⟨(⇑τ)^[2] k.1, hS k.1 k.2⟩
  have hg : ∀ n (k : S), (g^[n] k).1 = ((⇑τ)^[2])^[n] k.1 := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih => intro k; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := 7) (n := 1)
    (funext fun k ↦ Subtype.ext (by rw [hg, f7]; rfl))
  have h2 : IsEmpty g.fixedPoints := ⟨fun x ↦ nofix x.1.1 (congrArg Subtype.val x.2)⟩
  rw [Fintype.card_eq_zero_iff.2 h2, Fintype.card_coe] at h1
  exact e7_card i j (by rw [hj]; exact hi.symm) h1

/-- `Φ18 Φ1` does not occur. -/
theorem e7_no181 {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ)
    (hp : aeval D (X ^ 7 - X ^ 6 - X ^ 4 + X ^ 3 + X - 1 : ℚ[X]) = 0)
    (hpar : ∀ x y : Fin 7 → ℚ, D *ᵥ x = (1 : ℚ) • x → D *ᵥ y = (1 : ℚ) • y →
      ∀ a b, x a * y b = x b * y a) : False := by
  classical
  have key : ∀ j c, W7 ((⇑τ)^[7] j) c - W7 ((⇑τ)^[6] j) c - W7 ((⇑τ)^[4] j) c +
      W7 ((⇑τ)^[3] j) c + W7 ((⇑τ)^[1] j) c - W7 j c = 0 := by
    intro j c
    have := ev_zero hp (fun c ↦ (W7 j c : ℚ)) c
    simp only [map_add, map_sub, ev_X h, ev_X1 h, ev_1 h, Function.iterate_zero_apply] at this
    exact_mod_cast this
  have t18 : ∀ j, (⇑τ)^[18] j = j := by
    intro j
    refine e7MinusculeWeight_injective (funext fun c ↦ ?_)
    have k0 := key j c
    have k1 := key ((⇑τ)^[1] j) c
    have k2 := key ((⇑τ)^[2] j) c
    have k3 := key ((⇑τ)^[3] j) c
    have k4 := key ((⇑τ)^[4] j) c
    have k5 := key ((⇑τ)^[5] j) c
    have k6 := key ((⇑τ)^[6] j) c
    have k7 := key ((⇑τ)^[7] j) c
    have k8 := key ((⇑τ)^[8] j) c
    have k9 := key ((⇑τ)^[9] j) c
    have k10 := key ((⇑τ)^[10] j) c
    have k11 := key ((⇑τ)^[11] j) c
    simp only [it_add, Nat.reduceAdd] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- a fixed weight
  obtain ⟨f, hf2⟩ : ∃ f, (⇑τ)^[2] f = f := by
    have h1 := Equiv.Perm.card_fixedPoints_modEq (f := (⇑τ)^[2]) (p := 3) (n := 2) (by
      rw [← Function.iterate_mul]; exact funext t18)
    by_contra h3
    push Not at h3
    have h4 : IsEmpty ((⇑τ)^[2]).fixedPoints := ⟨fun x ↦ h3 x.1 x.2⟩
    rw [Fintype.card_eq_zero_iff.2 h4, Fintype.card_fin] at h1
    exact absurd h1 (by decide)
  have hf : ∀ c, W7 (τ f) c = W7 f c := by
    intro c
    have p : ∀ a, (⇑τ)^[a + 2] f = (⇑τ)^[a] f := fun a ↦ by rw [Function.iterate_add_apply, hf2]
    have k0 := key f c
    simp only [p 0, p 1, p 2, p 3, p 4, p 5, Function.iterate_zero_apply] at k0
    change W7 ((⇑τ)^[1] f) c = _
    omega
  have hfix : τ f = f := e7MinusculeWeight_injective (funext hf)
  have hf9 : ∀ a, (⇑τ)^[a] f = f := fun a ↦ Function.iterate_fixed hfix a
  -- every other weight is negated by `τ⁹`
  have main : ∀ j, j ≠ f → (∃ c, W7 j c ≠ - W7 f c) → ∀ c, W7 ((⇑τ)^[9] j) c = - W7 j c := by
    intro j hj1 hj2
    have h1 : ∀ a b, (W7 f a) * (W7 j b + W7 ((⇑τ)^[9] j) b) = (W7 f b) * (W7 j a + W7 ((⇑τ)^[9] j) a) := by
      intro a b
      have h2 := hpar (fun c ↦ (W7 f c : ℚ))
        ((fun c ↦ (W7 j c : ℚ)) + fun c ↦ (W7 ((⇑τ)^[9] j) c : ℚ)) (by rw [h f, hfix, one_smul]) (by
          rw [Matrix.mulVec_add, h j, h, one_smul]
          funext c
          have k0 := key j c
          have k1 := key ((⇑τ)^[1] j) c
          have k2 := key ((⇑τ)^[2] j) c
          have k3 := key ((⇑τ)^[3] j) c
          simp only [it_add, Nat.reduceAdd] at k0 k1 k2 k3
          have k4 : W7 (τ j) c + W7 (τ ((⇑τ)^[9] j)) c = W7 j c + W7 ((⇑τ)^[9] j) c := by
            rw [← Function.iterate_succ_apply' (⇑τ) 9 j]
            change W7 ((⇑τ)^[1] j) c + W7 ((⇑τ)^[10] j) c = _
            omega
          simp only [Pi.add_apply]
          exact_mod_cast k4) a b
      simp only [Pi.add_apply] at h2
      exact_mod_cast h2
    obtain ⟨a, ha⟩ : ∃ a, W7 f a ≠ 0 := by
      by_contra h2
      push Not at h2
      obtain ⟨m, hm⟩ := e7_odd f
      rw [h2, h2, h2] at hm; omega
    -- `W_j + W_j' = e W_f`
    obtain ⟨e, he, he2⟩ : ∃ e : ℤ, (∀ b, W7 j b + W7 ((⇑τ)^[9] j) b = e * W7 f b) ∧ -2 ≤ e ∧ e ≤ 2 := by
      have b1 := e7_bd f a
      have b2 := e7_bd j a
      have b3 := e7_bd ((⇑τ)^[9] j) a
      rcases (show W7 f a = 1 ∨ W7 f a = -1 by omega) with h2 | h2
      · refine ⟨W7 j a + W7 ((⇑τ)^[9] j) a, fun b ↦ ?_, by omega⟩
        have := h1 a b
        rw [h2] at this; linarith
      · refine ⟨-(W7 j a + W7 ((⇑τ)^[9] j) a), fun b ↦ ?_, by omega⟩
        have := h1 a b
        rw [h2] at this; linarith
    have he3 : e = -2 ∨ e = 0 ∨ e = 2 := by
      obtain ⟨m1, o1⟩ := e7_odd j
      obtain ⟨m2, o2⟩ := e7_odd ((⇑τ)^[9] j)
      obtain ⟨m3, o3⟩ := e7_odd f
      have h2 : 2 * (m1 + m2 + 1) = e * (2 * m3 + 1) := by
        rw [← o3]
        linarith [he 1, he 4, he 6]
      rcases (show e = -2 ∨ e = -1 ∨ e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        omega
    rcases he3 with rfl | rfl | rfl
    · exfalso
      obtain ⟨n1, hn1⟩ := exists_e7MinusculeWeight_eq_neg j
      obtain ⟨n2, hn2⟩ := exists_e7MinusculeWeight_eq_neg ((⇑τ)^[9] j)
      have h2 := e7_mid n1 n2 f fun c ↦ by
        rw [hn1, hn2, Pi.neg_apply, Pi.neg_apply]; linarith [he c]
      obtain ⟨c, hc⟩ := hj2
      apply hc
      rw [← h2, hn1, Pi.neg_apply, neg_neg]
    · intro c; linarith [he c]
    · exact (hj1 (e7_mid _ _ f he)).elim
  obtain ⟨⟨j, k, l⟩, h1, h2⟩ := e7_comb f
  have g1 := h2 j (by simp)
  have g2 := h2 k (by simp)
  have g3 := h2 l (by simp)
  obtain ⟨m, hm⟩ := e7_odd f
  have e : ∀ c, W7 f c = 0 := by
    intro c
    have h3 := h.lin_iter h1 9 c
    have h4 := h1 c
    rw [main j g1.1 g1.2, main k g2.1 g2.2, main l g3.1 g3.2, hf9] at h3
    simp only at h4
    omega
  rw [e, e, e] at hm
  omega

/-! ### The theorem -/

/-- `-D` permutes the weights too. -/
theorem Act.neg {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ) :
    ∃ τ', Act W7 (-D) τ' := by
  choose ν hν using exists_e7MinusculeWeight_eq_neg
  have hinj : Function.Injective ν := fun a b hab ↦ e7MinusculeWeight_injective (by
    have h1 := hν a
    rw [hab, hν b] at h1
    exact (neg_injective h1).symm)
  refine ⟨τ.trans (Equiv.ofBijective ν (Finite.injective_iff_bijective.1 hinj)), fun i ↦ ?_⟩
  rw [Matrix.neg_mulVec, h i]
  funext c
  change -(W7 (τ i) c : ℚ) = (W7 (ν (τ i)) c : ℚ)
  rw [hν]; simp

theorem aeval_neg_mat {n : ℕ} (D : Matrix (Fin n) (Fin n) ℚ) (p : ℚ[X]) :
    aeval (-D) p = aeval D (p.comp (-X)) := by rw [aeval_comp]; simp

/-- Two eigenvectors, if the characteristic polynomial is `g (X - s)` with `g(s) ≠ 0`. -/
theorem parallel' {n : ℕ} {D : Matrix (Fin n) (Fin n) ℚ} {g : ℚ[X]} {s : ℚ}
    (hc : D.charpoly = g * (X - Polynomial.C s)) (hg : g.eval s ≠ 0) (x y : Fin n → ℚ) (hx : D *ᵥ x = s • x)
    (hy : D *ᵥ y = s • y) (a b : Fin n) : x a * y b = x b * y a := by
  refine parallel (s := s) (fun h ↦ hg ?_) hx hy a b
  rw [hc, sq] at h
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (mul_dvd_mul_iff_right (X_sub_C_ne_zero s) |>.1 h) (by simp)

theorem neg_eig {n : ℕ} {D : Matrix (Fin n) (Fin n) ℚ} {x : Fin n → ℚ} {s : ℚ}
    (h : -D *ᵥ x = s • x) : D *ᵥ x = (-s) • x := by
  rw [Matrix.neg_mulVec] at h
  rw [neg_smul, ← h, neg_neg]

/-- **The Weyl step for `E7`.** `D` permutes the 56 weights. -/
theorem weyl_E7 {D : Matrix (Fin 7) (Fin 7) ℚ} {τ : Equiv.Perm (Fin 56)} (h : Act W7 D τ)
    {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) (hs : (l.map Nat.totient).sum = 7)
    (hc : D.charpoly = (l.map fun i ↦ cyclotomic i ℚ).prod) :
    (18 ∈ l → l = {18, 2}) ∧ (14 ∈ l → l = {14, 2}) ∧ (9 ∈ l → l = {9, 1}) ∧
      (7 ∈ l → l = {7, 1}) := by
  classical
  have hch := D.aeval_self_charpoly
  have red : ∀ e : ℕ, e.totient = 6 → e ∈ l → (l = {e, 1} ∧ D.charpoly = cyclotomic e ℚ * (X - Polynomial.C 1)) ∨
      (l = {e, 2} ∧ D.charpoly = cyclotomic e ℚ * (X - Polynomial.C (-1))) := by
    intro e he hel
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hel
    rw [Multiset.map_cons, Multiset.sum_cons, he] at hs
    rw [Multiset.map_cons, Multiset.prod_cons] at hc
    rcases one_list (fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)) (by omega) with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      rw [hc, Multiset.map_singleton, Multiset.prod_singleton, cyclotomic_one, map_one]
    · refine .inr ⟨rfl, ?_⟩
      rw [hc, Multiset.map_singleton, Multiset.prod_singleton, cyclotomic_two, map_neg, map_one,
        sub_neg_eq_add]
  obtain ⟨τ', h'⟩ := h.neg
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rcases red 18 (by decide +kernel) hm with ⟨-, h1⟩ | ⟨h1, -⟩
    · exfalso
      refine e7_no181 h ?_ (parallel' h1 ?_)
      · rw [h1, q18] at hch
        rw [← hch]; congr 1; rw [map_one]; ring
      · rw [q18]; simp
    · exact h1
  · rcases red 14 (by decide +kernel) hm with ⟨-, h1⟩ | ⟨h1, -⟩
    · exfalso
      have hg : (cyclotomic 14 ℚ).eval 1 ≠ 0 := by rw [q14]; simp
      refine e7_no72 h' ?_ (fun x y hx hy ↦ parallel' h1 hg x y (by simpa using neg_eig hx)
        (by simpa using neg_eig hy)) fun h7 ↦ ?_
      · rw [h1, q14] at hch
        rw [aeval_neg_mat, ← neg_eq_zero, ← map_neg, ← hch]; congr 1
        simp only [add_comp, X_pow_comp, X_comp, one_comp, map_one]; ring
      · have h8 : D ^ 7 = -1 := by
          rw [(show Odd 7 by decide).neg_pow] at h7; rw [← h7, neg_neg]
        have h9 : X - Polynomial.C (1 : ℚ) ∣ X ^ 7 + 1 := TB4.eig_dvd (B := D) (by simp [h8])
          (irreducible_X_sub_C _) (monic_X_sub_C _) (h1 ▸ dvd_mul_left _ _)
        rw [dvd_iff_isRoot] at h9
        norm_num [IsRoot] at h9
    · exact h1
  · rcases red 9 (by decide +kernel) hm with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exfalso
      have hg : (cyclotomic 9 ℚ).eval (-1) ≠ 0 := by rw [q9]; norm_num
      refine e7_no181 h' ?_ (fun x y hx hy ↦ parallel' h1 hg x y (neg_eig hx) (neg_eig hy))
      rw [h1, q9] at hch
      rw [aeval_neg_mat, ← neg_eq_zero, ← map_neg, ← hch]; congr 1
      simp only [add_comp, sub_comp, X_pow_comp, X_comp, one_comp, map_one, map_neg]; ring
  · rcases red 7 (by decide +kernel) hm with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exfalso
      refine e7_no72 h ?_ (parallel' h1 ?_) fun h7 ↦ ?_
      · rw [h1, q7] at hch
        rw [← hch]; congr 1; rw [map_neg, map_one]; ring
      · rw [q7]; norm_num
      · have h9 : X - Polynomial.C (-1 : ℚ) ∣ X ^ 7 - 1 := TB4.eig_dvd (B := D) (by simp [h7])
          (irreducible_X_sub_C _) (monic_X_sub_C _) (h1 ▸ dvd_mul_left _ _)
        rw [dvd_iff_isRoot] at h9
        norm_num [IsRoot] at h9

end Kourovka.Blueprint.TB5
