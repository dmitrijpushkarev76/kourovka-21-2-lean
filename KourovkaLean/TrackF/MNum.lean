import KourovkaLean.Blueprint.StatementM
import KourovkaLean.TrackF.LAlt
import KourovkaLean.TrackF.LSiii

/-!
# Section 3.2, step (g): the numbers for the three survivors
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower)

namespace TF

theorem ord_eleven : orderOf (((3 ^ 1 : ℕ)) : ZMod 11) = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem ord_sixty_one : orderOf (((3 ^ 1 : ℕ)) : ZMod 61) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

theorem ord_seventy_three : orderOf (((3 ^ 1 : ℕ)) : ZMod 73) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

theorem survive_eq {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n)
    (hp : d.characteristic = 3) (hf : d.fieldExponent = 1) : lieOrder d = surviveOrder F n := by
  have hq : d.fieldOrder = 3 := by rw [(TrackE.fam_facts h).2.1, hp, hf, pow_one]
  have ho := TrackE.fam_order h
  cases F with
  | BC =>
    rw [hq] at ho
    change _ = _ / 2
    rw [← ho, Nat.mul_div_cancel _ two_pos]
  | Dplus =>
    rw [hq] at ho
    change _ = _ / 4
    rw [← ho, Nat.mul_div_cancel _ (by norm_num)]

/-- `|T| ≥ 2^181` for `a ≥ 61`. -/
theorem order_big (d : LieTypeIndex) (hd : d.InStandardRange) (ha : 61 ≤ d.fieldExponent) :
    2 ^ 181 ≤ lieOrder d := by
  by_cases hN : 3 ≤ lieN d
  · refine le_trans (Nat.pow_le_pow_right two_pos ?_) (order_ge d hd)
    have := Nat.mul_le_mul ha hN; omega
  · have hd' := (LieTypeIndex.inStandardRange_iff _).1 hd
    cases d with
    | A n q =>
      have hn : n = 1 := by
        by_contra h
        have h2 : 2 ≤ n := by have := hd'.1; omega
        refine hN ?_
        simp only [lieN]
        exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)
      subst hn
      have h1 := TD.order_mul_diag _ hd
      have h2 : diagNumber (.A 1 q) ≤ 2 := Nat.gcd_le_left _ two_pos
      have h3 : inndiagOrder (.A 1 q) = q.card * (q.card ^ 2 - 1) := by simp [inndiagOrder]
      have hq : 2 ^ 61 ≤ q.card := by
        rw [q.card_def]
        exact (Nat.pow_le_pow_right two_pos ha).trans (Nat.pow_le_pow_left q.prime_p.two_le _)
      have h4 : 2 ^ 61 * 2 ^ 121 ≤ q.card * (q.card ^ 2 - 1) := by
        refine Nat.mul_le_mul hq ?_
        have := Nat.pow_le_pow_left hq 2
        have h5 : (2 : ℕ) ^ 121 + 1 ≤ (2 ^ 61) ^ 2 := by norm_num
        omega
      rw [← h3, ← h1] at h4
      have h5 := Nat.mul_le_mul_left (lieOrder (.A 1 q)) h2
      have h6 : (2 : ℕ) ^ 61 * 2 ^ 121 = 2 ^ 181 * 2 := by norm_num
      omega
    | suzuki m =>
      have h1 := TD.order_mul_diag _ hd
      simp only [diagNumber, mul_one, inndiagOrder] at h1
      rw [h1]
      have hm : 61 ≤ 2 * m + 1 := ha
      have hq : 2 ^ 61 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right two_pos hm
      generalize 2 ^ (2 * m + 1) = Q at hq
      calc 2 ^ 181 ≤ (2 ^ 61) ^ 2 * ((2 ^ 61) ^ 2 * 1) := by norm_num
        _ ≤ Q ^ 2 * ((Q ^ 2 + 1) * (Q - 1)) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) (Nat.mul_le_mul
            ((Nat.pow_le_pow_left hq 2).trans (Nat.le_succ _)) ?_)
          have : (2 : ℕ) ≤ 2 ^ 61 := by norm_num
          omega
    | tits => simp only [LieTypeIndex.fieldExponent] at ha; omega
    | twistedA n q =>
      refine absurd ?_ hN
      have h2 : 2 ≤ n := hd'.1
      simp only [lieN]
      exact (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)
    | B n q | C n q =>
      refine absurd ?_ hN
      have h2 : 2 ≤ n := by omega
      simp only [lieN]; nlinarith
    | D n q | twistedD n q =>
      refine absurd ?_ hN
      have h2 : 4 ≤ n := hd'
      have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul h2 (by omega)
      simp only [lieN]; omega
    | _ => refine absurd ?_ hN; simp only [lieN]; norm_num

end TF

open TF

theorem m_g_num : M_g_num := by
  intro F n u s h
  have key : ∀ N, 0 < N → N < 2 ^ 181 → ∀ d' : LieTypeIndex, d'.InStandardRange → lieOrder d' ∣ N →
      d'.fieldExponent < 61 := fun N h0 hN d' hd' h ↦ by
    by_contra ha
    have h1 := order_big d' hd' (not_lt.1 ha)
    have h2 := Nat.le_of_dvd h0 h
    omega
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨by norm_num, by norm_num, ord_eleven, ord_sixty_one, fun d h ↦ survive_eq h,
      key _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by norm_num, by norm_num, ord_seventy_three, ord_seventy_three, fun d h ↦ survive_eq h,
      key _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by norm_num, by norm_num, ord_eleven, ord_sixty_one, fun d h ↦ survive_eq h,
      key _ (by decide +kernel) (by decide +kernel)⟩

end Kourovka.Blueprint
