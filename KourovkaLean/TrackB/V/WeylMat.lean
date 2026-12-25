import KourovkaLean.TrackB.V.WeightNum
import KourovkaLean.TrackB.IV.CycChar
import KourovkaLean.TrackB.IV.Zsig
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Matrices that permute the 27 weights of `E6` or the 56 weights of `E7`

Preparations for `weyl_E6` in `WeylE6.lean` (if `Φ12` divides the characteristic polynomial, it is
`Φ12 Φ3`) and for `weyl_E7` in `WeylE7.lean` (`Φ18` occurs only with `Φ2`, `Φ14` with `Φ2`, `Φ9` with
`Φ1`, `Φ7` with `Φ1`).
No tori and no group of Lie type here; no enumeration of the Weyl group.
-/

namespace Kourovka.Blueprint.TB5

open Polynomial Matrix TauCeti.DynkinType

/-! ### General -/

section
variable {n m : ℕ}

/-- `D` permutes the vectors `W_i` as `τ`. -/
def Act (W : Fin m → Fin n → ℤ) (D : Matrix (Fin n) (Fin n) ℚ) (τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i, D *ᵥ (fun c ↦ (W i c : ℚ)) = fun c ↦ (W (τ i) c : ℚ)

variable {W : Fin m → Fin n → ℤ} {D : Matrix (Fin n) (Fin n) ℚ} {τ : Equiv.Perm (Fin m)}

theorem Act.pow (h : Act W D τ) (k : ℕ) (i : Fin m) :
    (D ^ k) *ᵥ (fun c ↦ (W i c : ℚ)) = fun c ↦ (W ((⇑τ)^[k] i) c : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h, Function.iterate_succ_apply']

/-- The coordinate `c` of `p(D) v`. -/
noncomputable def ev (D : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) (c : Fin n) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := (aeval D p *ᵥ v) c
  map_add' p q := by rw [map_add, Matrix.add_mulVec]; rfl
  map_smul' a p := by rw [map_smul, Matrix.smul_mulVec]; rfl

theorem ev_X (h : Act W D τ) (k : ℕ) (i : Fin m) (c : Fin n) :
    ev D (fun c ↦ (W i c : ℚ)) c (X ^ k) = W ((⇑τ)^[k] i) c := by
  change (aeval D (X ^ k) *ᵥ _) c = _
  rw [map_pow, aeval_X, h.pow]

theorem ev_X1 (h : Act W D τ) (i : Fin m) (c : Fin n) :
    ev D (fun c ↦ (W i c : ℚ)) c X = W ((⇑τ)^[1] i) c := by
  rw [← ev_X h, pow_one]

theorem ev_1 (h : Act W D τ) (i : Fin m) (c : Fin n) :
    ev D (fun c ↦ (W i c : ℚ)) c 1 = W ((⇑τ)^[0] i) c := by
  rw [← ev_X h, pow_zero]

theorem ev_zero {p : ℚ[X]} (hp : aeval D p = 0) (v : Fin n → ℚ) (c : Fin n) : ev D v c p = 0 := by
  change (aeval D p *ᵥ v) c = 0
  rw [hp, Matrix.zero_mulVec]; rfl

/-- `D` is linear. -/
theorem Act.lin (h : Act W D τ) {i j k l : Fin m} (e : ∀ c, W k c + W j c = W i c + W l c) :
    ∀ c, W (τ k) c + W (τ j) c = W (τ i) c + W (τ l) c := by
  intro c
  have h1 : (fun c ↦ (W k c : ℚ)) + (fun c ↦ (W j c : ℚ)) = (fun c ↦ (W i c : ℚ)) + fun c ↦ (W l c : ℚ) :=
    funext fun c ↦ by simp only [Pi.add_apply]; exact_mod_cast e c
  have h2 := congrFun (congrArg (D *ᵥ ·) h1) c
  simp only [Matrix.mulVec_add, h k, h j, h i, h l, Pi.add_apply] at h2
  exact_mod_cast h2

theorem Act.lin_iter (h : Act W D τ) {i j k l : Fin m} (e : ∀ c, W k c + W j c = W i c + W l c)
    (a : ℕ) : ∀ c, W ((⇑τ)^[a] k) c + W ((⇑τ)^[a] j) c = W ((⇑τ)^[a] i) c + W ((⇑τ)^[a] l) c := by
  induction a with
  | zero => exact e
  | succ a ih => simp only [Function.iterate_succ_apply']; exact h.lin ih

/-- A matrix that fixes all `W_i` is 1, if the `W_i` span. -/
theorem eq_one_of_fix (hW : Submodule.span ℤ (Set.range W) = ⊤)
    (h : ∀ i, D *ᵥ (fun c ↦ (W i c : ℚ)) = fun c ↦ (W i c : ℚ)) : D = 1 := by
  have h1 : ∀ v : Fin n → ℤ, D *ᵥ (fun c ↦ (v c : ℚ)) = fun c ↦ (v c : ℚ) := by
    intro v
    have hv : v ∈ Submodule.span ℤ (Set.range W) := hW ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero =>
      have e : (fun c ↦ ((0 : Fin n → ℤ) c : ℚ)) = 0 := by ext c; simp
      rw [e, Matrix.mulVec_zero]
    | add x y _ _ hx hy =>
      have e : (fun c ↦ ((x + y) c : ℚ)) = (fun c ↦ (x c : ℚ)) + fun c ↦ (y c : ℚ) := by
        ext c; simp
      rw [e, Matrix.mulVec_add, hx, hy]
    | smul a x _ hx =>
      have e : (fun c ↦ ((a • x) c : ℚ)) = (a : ℚ) • fun c ↦ (x c : ℚ) := by
        ext c; simp
      rw [e, Matrix.mulVec_smul, hx]
  ext i j
  have h2 := congrFun (h1 (Pi.single j 1)) i
  have e : (fun c ↦ ((Pi.single j 1 : Fin n → ℤ) c : ℚ)) = Pi.single j 1 := by
    ext c; by_cases hc : c = j
    · subst hc; simp
    · simp [Pi.single_eq_of_ne hc]
  have h2 : (D *ᵥ Pi.single j 1) i = ((Pi.single j 1 : Fin n → ℤ) i : ℚ) := by rw [← h2, e]
  rw [Matrix.mulVec_single_one] at h2
  rw [Matrix.one_apply, ← Pi.single_apply, ← congrFun e i]
  simpa only [Matrix.col_apply] using h2

/-- Two eigenvectors for a simple root of the characteristic polynomial are parallel. -/
theorem parallel {s : ℚ} (hs : ¬ (X - C s) ^ 2 ∣ D.charpoly) {x y : Fin n → ℚ} (hx : D *ᵥ x = s • x)
    (hy : D *ᵥ y = s • y) (a b : Fin n) : x a * y b = x b * y a := by
  have h1 : Module.finrank ℚ (Module.End.eigenspace (Matrix.toLin' D) s) ≤ 1 := by
    refine (LinearMap.finrank_eigenspace_le (Matrix.toLin' D) s).trans ?_
    rw [Matrix.charpoly_toLin', Polynomial.rootMultiplicity_le_iff D.charpoly_monic.ne_zero]
    exact hs
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
  obtain ⟨r, hr⟩ := hv ⟨x, Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hx])⟩
  obtain ⟨t, ht⟩ := hv ⟨y, Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hy])⟩
  have hr' : r • (v : Fin n → ℚ) = x := congrArg Subtype.val hr
  have ht' : t • (v : Fin n → ℚ) = y := congrArg Subtype.val ht
  rw [← hr', ← ht']
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem one_list {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) (hs : (l.map Nat.totient).sum = 1) :
    l = {1} ∨ l = {2} := by
  have h0 : l ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons] at hs
  have h1 := Nat.totient_pos.2 (hl a ha)
  have h2 : t = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun i hi ↦ ?_
    have h6 := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem Nat.totient hi)
    have h7 := Nat.totient_pos.2 (hl i (Multiset.mem_cons_of_mem hi))
    omega
  subst h2
  have h3 : a.totient = 1 := by simpa using hs
  rcases Nat.totient_eq_one_iff.1 h3 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem two_list {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) (hs : (l.map Nat.totient).sum = 2) :
    l = {3} ∨ l = {4} ∨ l = {6} ∨ l = {1, 1} ∨ l = {1, 2} ∨ l = {2, 2} := by
  have h0 : l ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons] at hs
  have h1 := Nat.totient_pos.2 (hl a ha)
  have ht : ∀ i ∈ t, 0 < i := fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)
  rcases (show a.totient = 1 ∨ a.totient = 2 by omega) with h | h
  · have h3 := one_list ht (by omega)
    rcases Nat.totient_eq_one_iff.1 h with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inl (Multiset.cons_swap 2 1 0)))))
    · exact .inr (.inr (.inr (.inr (.inr rfl))))
  · have h2 : t = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun i hi ↦ ?_
      have h6 := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem Nat.totient hi)
      have h7 := Nat.totient_pos.2 (ht i hi)
      omega
    subst h2
    have h8 : a < 13 := by
      by_contra h8
      have := TB4.totient_ge (not_lt.1 h8); omega
    interval_cases a <;> first
      | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
      | exact absurd h (by decide +kernel)
end

theorem it_add {α : Type*} (f : α → α) (a b : ℕ) (x : α) : f^[a] (f^[b] x) = f^[a + b] x :=
  (Function.iterate_add_apply f a b x).symm

/-! ### The polynomials -/

theorem q3 : cyclotomic 3 ℚ = X ^ 2 + X + 1 := cyclotomic_three ℚ
theorem q6 : cyclotomic 6 ℚ = X ^ 2 - X + 1 := cyclotomic_six ℚ
theorem q4 : cyclotomic 4 ℚ = X ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, ← expand_cyclotomic_of_dvd (show 2 ∣ 2 by norm_num) ℚ,
    cyclotomic_two]; simp
theorem q12 : cyclotomic 12 ℚ = X ^ 4 - X ^ 2 + 1 := by
  rw [show (12 : ℕ) = 6 * 2 from rfl, ← expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℚ, q6]
  simp [← pow_mul]
theorem q9 : cyclotomic 9 ℚ = X ^ 6 + X ^ 3 + 1 := by
  rw [show (9 : ℕ) = 3 * 3 from rfl, ← expand_cyclotomic_of_dvd (show 3 ∣ 3 by norm_num) ℚ, q3]
  simp [← pow_mul]
theorem q18 : cyclotomic 18 ℚ = X ^ 6 - X ^ 3 + 1 := by
  rw [show (18 : ℕ) = 6 * 3 from rfl, ← expand_cyclotomic_of_dvd (show 3 ∣ 6 by norm_num) ℚ, q6]
  simp [← pow_mul]
theorem q7 : cyclotomic 7 ℚ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [cyclotomic_prime]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
theorem q14 : cyclotomic 14 ℚ = X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  have h1 := cyclotomic_expand_eq_cyclotomic_mul (p := 2) (n := 7) Nat.prime_two (by norm_num) ℚ
  rw [show 7 * 2 = 14 from rfl, q7] at h1
  have h2 : (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
    rw [← q7]; exact cyclotomic_ne_zero 7 ℚ
  refine mul_right_cancel₀ h2 (h1.symm.trans ?_)
  simp only [map_add, map_pow, expand_X, map_one]
  ring

end Kourovka.Blueprint.TB5
