import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Ring.Nat

/-!
# TEXT C, section 6: the divisibility conditions, for the numbers

`n6a_…` for `S = PSL(n+1,q)`, `n6u_…` for `S = PSU(n+1,q)`; in the second case `c = m/2`, `j = j₀`.
-/

namespace Kourovka.Blueprint.TD

theorem n6_near {D j : ℕ} (h : D ∣ j) (h1 : D < j) (h2 : j < 2 * D) : False := by
  obtain ⟨t, rfl⟩ := h
  have h3 : t ≠ 0 := by rintro rfl; simp at h1
  have h4 : t ≠ 1 := by rintro rfl; simp at h1
  have : D * 2 ≤ D * t := Nat.mul_le_mul_left _ (by omega)
  omega

theorem n6_k_pos {x y k i : ℕ} (h : x * k = y * i) (hy : 0 < y) (hi : 0 < i) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h1
  · have := Nat.mul_pos hy hi; omega
  · exact h1

/-- From `j x k = y i`, `i ≤ j`, `y < 2x`: `k = 1`. -/
theorem n6_one {j x y k i : ℕ} (h : j * x * k = y * i) (hy : 0 < y) (hi : 0 < i) (hij : i ≤ j)
    (hxy : y < 2 * x) : j * x = y * i := by
  have hk := n6_k_pos h hy hi
  have h1 : k = 1 := by
    by_contra h2
    have h3 : j * x * 2 ≤ j * x * k := Nat.mul_le_mul_left _ (by omega)
    have h4 : y * i ≤ y * j := Nat.mul_le_mul_left _ hij
    have h5 : j * y < j * (2 * x) := Nat.mul_lt_mul_of_pos_left hxy (by omega)
    nlinarith
  rw [h1, mul_one] at h; exact h

theorem n6a_B {n i k : ℕ} (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n + 1)
    (h : (n + 1) * (2 * (n - 1)) * k = 2 * n * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have h0 : (m + 2) * m * k = (m + 1) * i := by nlinarith
  have hk := n6_k_pos h0 (by omega) hi
  have h1 : (m + 2) * m * k ≤ (m + 2) * (m + 1) := by nlinarith
  have h2 : m * k ≤ m + 1 := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < m + 2)
  have h3 : k = 1 := by
    by_contra h3
    have : m * 2 ≤ m * k := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [h3, mul_one] at h0
  have h4 : (m + 1) ∣ 1 := by
    refine (Nat.dvd_add_right (Dvd.intro i h0.symm)).1 ?_
    exact ⟨m + 1, by ring⟩
  have := Nat.le_of_dvd one_pos h4; omega

theorem n6a_D {n i k : ℕ} (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n + 1)
    (h : (n + 1) * (2 * (n - 2)) * k = (2 * n - 2) * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 2) - 2 = 2 * (m + 1) by omega] at h
  have h0 : (m + 3) * m * k = (m + 1) * i := by nlinarith
  have h1 := n6_one h0 (by omega) hi (by omega) (by omega)
  have h4 : (m + 1) ∣ 2 := by
    refine (Nat.dvd_add_right (Dvd.intro i h1.symm)).1 ?_
    exact ⟨m + 2, by ring⟩
  have := Nat.le_of_dvd two_pos h4; omega

theorem n6a_Ue {n i k : ℕ} (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n + 1)
    (h : (n + 1) * (2 * (2 * n - 1)) * k = (2 * (2 * n) + 2) * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
  have h0 : (m + 2) * (2 * m + 1) * k = (2 * m + 3) * i := by nlinarith
  have h1 := n6_one h0 (by omega) hi (by omega) (by omega)
  have h4 : (2 * m + 3) ∣ 2 * m + 1 := by
    refine (Nat.dvd_add_right (a := 2 * m + 3) (b := (2 * m + 3) * (2 * m + 1)) (dvd_mul_right _ _)).1 ?_
    exact ⟨2 * i, by nlinarith⟩
  have := Nat.le_of_dvd (by omega) h4; omega

theorem n6a_Uo {n i k : ℕ} (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n + 1)
    (h : (n + 1) * (2 * (2 * n - 1 - 2)) * k = 2 * (2 * n - 1) * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show 2 * (m + 4) - 1 - 2 = 2 * m + 5 by omega, show 2 * (m + 4) - 1 = 2 * m + 7 by omega] at h
  have h0 : (m + 5) * (2 * m + 5) * k = (2 * m + 7) * i := by nlinarith
  have h1 := n6_one h0 (by omega) hi (by omega) (by omega)
  have h4 : (2 * m + 7) ∣ 6 := by
    refine (Nat.dvd_add_right (a := 2 * m + 7) (b := 2 * ((m + 5) * (2 * m + 5)))
      (h1 ▸ (dvd_mul_right _ _).mul_left _)).1 ?_
    exact ⟨2 * m + 8, by ring⟩
  have := Nat.le_of_dvd (by omega) h4; omega

/-- The two cases for `S = PSU(n+1,q)`. -/
def UCase (n c j : ℕ) : Prop := (n = 2 * c ∧ j = 2 * c + 1 ∧ 2 ≤ c) ∨ (n = 2 * c - 1 ∧ j = 2 * c - 1 ∧ 3 ≤ c)

theorem n6u_A_even {n c j i k : ℕ} (hU : UCase n c j) (hi : 1 ≤ i) (hi' : i ≤ 2 * c)
    (h : 2 * j * c * k = (c + 1) * i) : False := by
  have hk := n6_k_pos h (by omega) hi
  have hj : c + 2 ≤ j := by unfold UCase at hU; omega
  have hc : 0 < c := by unfold UCase at hU; omega
  have h1 : 2 * (c + 2) * c * 1 ≤ 2 * j * c * k := by gcongr
  have h2 : (c + 1) * i ≤ (c + 1) * (2 * c) := Nat.mul_le_mul_left _ hi'
  nlinarith

theorem n6u_A_odd {n c j i k : ℕ} (hU : UCase n c j) (hi : 1 ≤ i) (hi' : i ≤ j)
    (h : 2 * j * c * k = (c + 1) * (2 * i)) : False := by
  have h0 : j * c * k = (c + 1) * i := by nlinarith
  have h1 := n6_one h0 (by omega) hi hi' (by unfold UCase at hU; omega)
  have h2 : (c + 1) ∣ j := by
    refine (Nat.dvd_add_right (b := j * c) (Dvd.intro i h1.symm)).1 ?_
    exact ⟨j, by ring⟩
  exact n6_near h2 (by unfold UCase at hU; omega) (by unfold UCase at hU; omega)

theorem n6u_B_even {n c j i k : ℕ} (hU : UCase n c j) (hc : 3 ≤ c) (hi : 1 ≤ i) (hi' : i ≤ 2 * c)
    (h : 2 * j * (2 * (c - 1)) * k = 2 * c * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have h0 : j * (2 * m) * k = (m + 1) * i := by nlinarith
  have hk := n6_k_pos h0 (by omega) hi
  have hj : 2 * m + 1 ≤ j := by unfold UCase at hU; omega
  have h1 : (2 * m + 1) * (2 * m) * 1 ≤ j * (2 * m) * k := by gcongr
  have h2 : (m + 1) * i ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul_left _ hi'
  nlinarith

theorem n6u_B_odd {n c j i k : ℕ} (hU : UCase n c j) (hc : 3 ≤ c) (hi : 1 ≤ i) (hi' : i ≤ j)
    (h : 2 * j * (2 * (c - 1)) * k = 2 * c * (2 * i)) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have h0 : j * m * k = (m + 1) * i := by nlinarith
  have h1 := n6_one h0 (by omega) hi hi' (by omega)
  have h2 : (m + 1) ∣ j := by
    refine (Nat.dvd_add_right (b := j * m) (Dvd.intro i h1.symm)).1 ?_
    exact ⟨j, by ring⟩
  rcases hU with ⟨-, h3, -⟩ | ⟨-, h3, -⟩
  · rw [h3] at h2
    have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_mul_left _ _)).1 h2)
    omega
  · exact n6_near h2 (by omega) (by omega)

theorem n6u_D_even {n c j i k : ℕ} (hU : UCase n c j) (hc : 4 ≤ c) (hi : 1 ≤ i) (hi' : i ≤ 2 * c)
    (h : 2 * j * (2 * (c - 2)) * k = (2 * c - 2) * i) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 2) - 2 = 2 * (m + 1) by omega] at h
  have h0 : j * (2 * m) * k = (m + 1) * i := by nlinarith
  have hk := n6_k_pos h0 (by omega) hi
  have hj : 2 * m + 3 ≤ j := by unfold UCase at hU; omega
  have h1 : (2 * m + 3) * (2 * m) * 1 ≤ j * (2 * m) * k := by gcongr
  have h2 : (m + 1) * i ≤ (m + 1) * (2 * (m + 2)) := Nat.mul_le_mul_left _ hi'
  nlinarith

theorem n6u_D_odd {n c j i k : ℕ} (hU : UCase n c j) (hc : 4 ≤ c) (hi : i % 2 = 1) (hi' : i ≤ j)
    (h : 2 * j * (2 * (c - 2)) * k = (2 * c - 2) * (2 * i)) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 2) - 2 = 2 * (m + 1) by omega] at h
  have h0 : j * m * k = (m + 1) * i := by nlinarith
  have h1 := n6_one h0 (by omega) (by omega) hi' (by omega)
  have h2 : (m + 1) ∣ j := by
    refine (Nat.dvd_add_right (b := j * m) (Dvd.intro i h1.symm)).1 ?_
    exact ⟨j, by ring⟩
  rcases hU with ⟨-, h3, -⟩ | ⟨-, h3, -⟩
  · rw [h3, show 2 * (m + 2) + 1 = 2 * (m + 1) + 3 by ring] at h2
    have h4 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right (dvd_mul_left _ _)).1 h2)
    obtain rfl : m = 2 := by omega
    omega
  · rw [h3, show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega] at h2
    have h4 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right (dvd_mul_left _ _)).1 h2)
    omega

/-- `²A_ℓ`, `ℓ = 2c`, `j = 2c - 1`. -/
theorem n6u_Ue {c i k : ℕ} (hc : 3 ≤ c) (hi : 1 ≤ i) :
    (i ≤ 2 * c → 2 * (2 * c - 1) * (2 * (2 * c - 1)) * k = (2 * (2 * c) + 2) * i → False) ∧
    (i ≤ 2 * c - 1 →
      2 * (2 * c - 1) * (2 * (2 * c - 1)) * k = (2 * (2 * c) + 2) * (2 * i) → False) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
  rw [show 2 * (m + 3) - 1 = 2 * m + 5 by omega]
  constructor
  · intro hi' h
    have h0 : 2 * ((2 * m + 5) * (2 * m + 5)) * k = (2 * m + 7) * i := by nlinarith
    have hk := n6_k_pos h0 (by omega) hi
    have h1 : 2 * ((2 * m + 5) * (2 * m + 5)) * 1 ≤ 2 * ((2 * m + 5) * (2 * m + 5)) * k := by gcongr
    have h2 : (2 * m + 7) * i ≤ (2 * m + 7) * (2 * (m + 3)) := Nat.mul_le_mul_left _ hi'
    nlinarith
  · intro hi' h
    have h0 : (2 * m + 5) * (2 * m + 5) * k = (2 * m + 7) * i := by nlinarith
    have h1 := n6_one h0 (by omega) hi hi' (by omega)
    have h4 : (2 * m + 7) ∣ 4 := by
      refine (Nat.dvd_add_right (a := 2 * m + 7) (b := (2 * m + 7) * (2 * m + 3)) (dvd_mul_right _ _)).1 ?_
      exact ⟨i, by rw [← h1]; ring⟩
    have := Nat.le_of_dvd (by omega) h4; omega

/-- `²A_ℓ`, `ℓ = 2c - 1`, `j = 2c + 1`. -/
theorem n6u_Uo {c i k : ℕ} (hc : 3 ≤ c) (hi : 1 ≤ i) :
    (i ≤ 2 * c → 2 * (2 * c + 1) * (2 * (2 * c - 1 - 2)) * k = 2 * (2 * c - 1) * i → False) ∧
    (i ≤ 2 * c + 1 →
      2 * (2 * c + 1) * (2 * (2 * c - 1 - 2)) * k = 2 * (2 * c - 1) * (2 * i) → False) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
  rw [show 2 * (m + 3) - 1 - 2 = 2 * m + 3 by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega]
  constructor
  · intro hi' h
    have h0 : 2 * ((2 * m + 7) * (2 * m + 3)) * k = (2 * m + 5) * i := by nlinarith
    have hk := n6_k_pos h0 (by omega) hi
    have h1 : 2 * ((2 * m + 7) * (2 * m + 3)) * 1 ≤ 2 * ((2 * m + 7) * (2 * m + 3)) * k := by gcongr
    have h2 : (2 * m + 5) * i ≤ (2 * m + 5) * (2 * (m + 3)) := Nat.mul_le_mul_left _ hi'
    nlinarith
  · intro hi' h
    have h0 : (2 * m + 7) * (2 * m + 3) * k = (2 * m + 5) * i := by nlinarith
    have h1 := n6_one h0 (by omega) hi (by omega) (by omega)
    have h4 : (2 * m + 5) ∣ 4 := by
      refine (Nat.dvd_add_right (a := 2 * m + 5) (b := (2 * m + 7) * (2 * m + 3))
        (Dvd.intro i h1.symm)).1 ?_
      exact ⟨2 * m + 5, by ring⟩
    have := Nat.le_of_dvd (by omega) h4; omega

end Kourovka.Blueprint.TD
