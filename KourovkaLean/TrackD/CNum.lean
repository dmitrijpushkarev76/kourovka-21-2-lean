import KourovkaLean.Blueprint.TextC
import KourovkaLean.TrackD.BSmall
import KourovkaLean.Item3.Main

/-!
# TEXT C, section 5, numbers: `C_51`, `C_52`
-/

namespace Kourovka.Blueprint.TD

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

theorem cn_rpow {a b : ℕ} (h : a ^ 12 ≤ b ^ 5) : (a : ℝ) ^ (2.4 : ℝ) ≤ b := by
  have h1 : ((a : ℝ) ^ (2.4 : ℝ)) ^ 5 ≤ (b : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (2.4 : ℝ) * ((5 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

theorem c_51 : C_51 := by
  intro p e m hp hp2 he hm h
  obtain ⟨-, -, -, -, -, -, -, -, -, hF, -, -, -, -, -, -, -, -, -, -, hA, -⟩ := Item3.textC_5
  obtain ⟨-, h21, h374, hfac, -⟩ := hA
  haveI := Fact.mk hp
  have hv : e ≤ padicValNat p m.factorial := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    exact (hp.pow_dvd_iff_le_factorization m.factorial_ne_zero).1 h
  have hm21 := (h21 p m hp hp2 (by omega)).1 (he.trans hv)
  obtain ⟨f1, f2⟩ := hF p m hp hp2 (by omega)
  have h1 : ((p ^ e : ℕ) : ℝ) ≤ 3 ^ (((m : ℝ) - 1) / 2) := by
    refine le_trans ?_ (f1.trans f2)
    have : p ^ e ≤ Item3.pPart p (m.factorial : ℤ) := by
      rw [Item3.pPart, padicValInt.of_nat]; exact pow_le_pow_right₀ hp.one_le (Nat.padicValNat_def ▸ hv)
    exact_mod_cast this
  have h2 : ((m.factorial / 2 : ℕ) : ℝ) = (m.factorial : ℝ) / 2 := by
    rw [Nat.cast_div (Nat.dvd_factorial two_pos (by omega)) (by norm_num)]; norm_num
  rw [h2]
  calc ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) ≤ (3 ^ (((m : ℝ) - 1) / 2)) ^ (2.4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 3 ^ (1.2 * ((m : ℝ) - 1)) := by
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ _ := (h374 m (by omega)).2.le.trans (hfac m hm21)

set_option maxRecDepth 100000 in
theorem cn_spor (s : SporadicName) : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 59, 67, 71], ∀ e < 21, 10 ≤ e → p ≠ 2 → p ^ e ∣ sporadicOrder s →
      (p ^ e) ^ 12 ≤ sporadicOrder s ^ 5 := by
  cases s <;> decide +kernel

set_option maxRecDepth 100000 in
theorem c_52 : C_52 := by
  intro p e s hp hp2 he h
  have h3 : p ∣ sporM := (dvd_pow_self p (by omega)).trans (h.trans (spor_dvd s))
  have h4 := spor_prime hp h3
  have h5 : e < 21 := by
    by_contra h6
    have h7 : p ^ 21 ∣ sporM := (pow_dvd_pow p (by omega)).trans (h.trans (spor_dvd s))
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 21 ∣ sporM) _ h4 hp2 h7
  exact cn_rpow (cn_spor s p h4 e h5 he hp2 h)

end Kourovka.Blueprint.TD
