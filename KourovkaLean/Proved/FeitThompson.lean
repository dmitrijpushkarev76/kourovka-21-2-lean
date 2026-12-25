import KourovkaLean.External.Allowed
import TauCeti.GroupTheory.OddOrder.MinimalOddSimple

/-!
# Feit-Thompson from the classification and the orders

Every nonabelian group on the list has even order, so `Ext_FeitThompson` is not an independent
hypothesis.
-/

namespace Kourovka.Proved

open Allowed Finset TauCeti

theorem two_dvd_sub {q : ℕ} (hq : Odd q) (k : ℕ) : 2 ∣ q ^ k - 1 :=
  (Nat.Odd.sub_odd (hq.pow) odd_one).two_dvd

theorem four_dvd_sq {q : ℕ} (hq : Odd q) : 4 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨k ^ 2 + k, by rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring⟩

theorem sub_dvd (q k : ℕ) : q - 1 ∣ q ^ k - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow q 1 k

theorem add_dvd (q : ℕ) {k : ℕ} (hk : Odd k) : q + 1 ∣ q ^ k + 1 := by
  simpa using hk.nat_add_dvd_pow_add_pow q 1

theorem pair_dvd {s : Finset ℕ} (g : ℕ → ℕ) {i j a b : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (ha : a ∣ g i) (hb : b ∣ g j) : a * b ∣ ∏ k ∈ s, g k := by
  classical
  refine (mul_dvd_mul ha hb).trans ?_
  rw [← Finset.prod_pair hij]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hi
    · rwa [Finset.mem_singleton.1 hx])

theorem pow_two_dvd {q N k : ℕ} (hq : 2 ∣ q) (h : k ≤ N) : 2 ^ k ∣ q ^ N :=
  (pow_dvd_pow 2 h).trans (pow_dvd_pow_of_dvd hq N)

/-- In characteristic 2, `2 * diagNumber` divides the order of the inner-diagonal group. -/
theorem two_diag_dvd_even (d : LieTypeIndex) (hd : d.InStandardRange)
    (hc : d.characteristic = 2) : diagNumber d * 2 ∣ inndiagOrder d := by
  have ev (q : PrimePower) (h : q.p = 2) : 2 ∣ q.card := by
    rw [PrimePower.card_def, h]
    exact dvd_pow_self 2 q.exponent_pos.ne'
  have g2 (x : ℕ) : Nat.gcd 2 x * 2 ∣ 2 ^ 2 := mul_dvd_mul_right (Nat.gcd_dvd_left 2 x) 2
  have g4 (x : ℕ) : Nat.gcd 4 x * 2 ∣ 2 ^ 3 := mul_dvd_mul_right (Nat.gcd_dvd_left 4 x) 2
  have tri {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n * (n + 1) / 2 :=
    (Nat.one_le_div_iff two_pos).2 (by nlinarith)
  cases d with
  | A n q =>
    have hn : 1 ≤ n := hd.1
    rw [mul_comm]
    refine mul_dvd_mul (by simpa using pow_two_dvd (k := 1) (ev q hc) (tri hn))
      ((Nat.gcd_dvd_right _ _).trans ((sub_dvd q.card 2).trans ?_))
    exact Finset.dvd_prod_of_mem (fun i ↦ q.card ^ i - 1) (a := 2) (by simp; omega)
  | twistedA n q =>
    have hn : 2 ≤ n := hd.1
    rw [mul_comm]
    refine mul_dvd_mul (by simpa using pow_two_dvd (k := 1) (ev q hc) (tri (by omega : 1 ≤ n)))
      ((Nat.gcd_dvd_right _ _).trans ((add_dvd q.card (k := 3) (by decide)).trans ?_))
    exact Finset.dvd_prod_of_mem (fun i ↦ twistedFactor q.card i) (a := 3) (by simp; omega)
  | B n q =>
    have hn : 2 ≤ n := hd.1
    exact ((g2 _).trans (pow_two_dvd (ev q hc) (by nlinarith))).mul_right _
  | C n q =>
    have hn : 3 ≤ n := hd.1
    exact ((g2 _).trans (pow_two_dvd (ev q hc) (by nlinarith))).mul_right _
  | D n q =>
    have hn : 4 ≤ n := hd
    have h3 : 3 ≤ n * (n - 1) := le_trans (by omega) (Nat.mul_le_mul hn (by omega : 1 ≤ n - 1))
    exact (((g4 _).trans (pow_two_dvd (ev q hc) h3)).mul_right _).mul_right _
  | twistedD n q =>
    have hn : 4 ≤ n := hd
    have h3 : 3 ≤ n * (n - 1) := le_trans (by omega) (Nat.mul_le_mul hn (by omega : 1 ≤ n - 1))
    exact (((g4 _).trans (pow_two_dvd (ev q hc) h3)).mul_right _).mul_right _
  | E6 q =>
    have h := mul_dvd_mul (pow_two_dvd (k := 1) (ev q hc) (by omega : 1 ≤ 36)) (sub_dvd q.card 5)
    rw [mul_comm]
    refine (mul_dvd_mul (dvd_refl 2) (Nat.gcd_dvd_right _ _)).trans (h.trans ?_)
    exact ⟨(q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 9 - 1) *
      (q.card ^ 12 - 1), by simp only [inndiagOrder]; ring⟩
  | twistedE6 q =>
    have h := mul_dvd_mul (pow_two_dvd (k := 1) (ev q hc) (by omega : 1 ≤ 36))
      (add_dvd q.card (k := 5) (by decide))
    rw [mul_comm]
    refine (mul_dvd_mul (dvd_refl 2) (Nat.gcd_dvd_right _ _)).trans (h.trans ?_)
    exact ⟨(q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 9 + 1) *
      (q.card ^ 12 - 1), by simp only [inndiagOrder]; ring⟩
  | E7 q => exact ((g2 _).trans (pow_two_dvd (ev q hc) (by omega))).mul_right _
  | E8 q | F4 q | G2 q | trialityD4 q =>
    simp only [diagNumber, one_mul]
    exact (pow_two_dvd (k := 1) (ev q hc) (by omega)).mul_right _
  | suzuki m | reeF4 m =>
    simp only [diagNumber, one_mul]
    exact (pow_two_dvd (k := 1) (dvd_pow_self 2 (by omega)) (by omega)).mul_right _
  | reeG2 m => exact absurd (show (3 : ℕ) = 2 from hc) (by decide)
  | tits => simp only [diagNumber, inndiagOrder]; norm_num

/-- In odd characteristic `2 * diagNumber` divides the order of the inner-diagonal group. -/
theorem two_diag_dvd (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) :
    diagNumber d * 2 ∣ inndiagOrder d := by
  have odd (q : PrimePower) (h : q.p ≠ 2) : Odd q.card := (q.prime_p.odd_of_ne_two h).pow
  have g2 (x : ℕ) : Nat.gcd 2 x * 2 ∣ 4 := mul_dvd_mul_right (Nat.gcd_dvd_left 2 x) 2
  have g4 (x : ℕ) : Nat.gcd 4 x * 2 ∣ 4 * 2 := mul_dvd_mul_right (Nat.gcd_dvd_left 4 x) 2
  cases d with
  | A n q =>
    have ho := odd q hc
    have hn : 1 ≤ n := hd.1
    refine Dvd.dvd.mul_left ?_ _
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simpa [diagNumber] using (g2 _).trans (four_dvd_sq ho)
    · exact (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 2).trans
        (pair_dvd (fun i ↦ q.card ^ i - 1) (i := 3) (j := 2) (by simp; omega) (by simp; omega)
          (by decide) (sub_dvd _ _) (two_dvd_sub ho 2))
  | twistedA n q =>
    have ho := odd q hc
    have hn : 2 ≤ n := hd.1
    refine Dvd.dvd.mul_left ?_ _
    exact (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 2).trans
      (pair_dvd (fun i ↦ twistedFactor q.card i) (i := 3) (j := 2) (by simp; omega)
        (by simp; omega) (by decide) (add_dvd _ (by decide)) (two_dvd_sub ho 2))
  | B n q =>
    have hn : 2 ≤ n := hd.1
    exact ((g2 _).trans ((four_dvd_sq (odd q hc)).trans
      (Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1) (a := 1) (by simp; omega)))).mul_left _
  | C n q =>
    have hn : 3 ≤ n := hd.1
    exact ((g2 _).trans ((four_dvd_sq (odd q hc)).trans
      (Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1) (a := 1) (by simp; omega)))).mul_left _
  | D n q =>
    have hn : 4 ≤ n := hd
    exact ((g4 _).trans (pair_dvd (fun i ↦ q.card ^ (2 * i) - 1) (i := 1) (j := 2) (by simp; omega)
      (by simp; omega) (by decide) (four_dvd_sq (odd q hc)) (two_dvd_sub (odd q hc) _))).mul_left _
  | twistedD n q =>
    have hn : 4 ≤ n := hd
    exact ((g4 _).trans (pair_dvd (fun i ↦ q.card ^ (2 * i) - 1) (i := 1) (j := 2) (by simp; omega)
      (by simp; omega) (by decide) (four_dvd_sq (odd q hc)) (two_dvd_sub (odd q hc) _))).mul_left _
  | E6 q =>
    have h := mul_dvd_mul (sub_dvd q.card 5) (two_dvd_sub (odd q hc) 2)
    refine (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 2).trans (h.trans ?_)
    exact ⟨q.card ^ 36 * ((q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 9 - 1) *
      (q.card ^ 12 - 1)), by simp only [inndiagOrder]; ring⟩
  | twistedE6 q =>
    have h := mul_dvd_mul (add_dvd q.card (k := 5) (by decide)) (two_dvd_sub (odd q hc) 2)
    refine (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 2).trans (h.trans ?_)
    exact ⟨q.card ^ 36 * ((q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 9 + 1) *
      (q.card ^ 12 - 1)), by simp only [inndiagOrder]; ring⟩
  | E7 q =>
    refine (g2 _).trans ((four_dvd_sq (odd q hc)).trans ?_)
    exact ⟨q.card ^ 63 * ((q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 10 - 1) *
      (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1)), by
        simp only [inndiagOrder]; ring⟩
  | E8 q =>
    simp only [diagNumber, one_mul]
    refine (two_dvd_sub (odd q hc) 2).trans ?_
    exact ⟨q.card ^ 120 * ((q.card ^ 8 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) *
      (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) * (q.card ^ 30 - 1)), by
        simp only [inndiagOrder]; ring⟩
  | F4 q =>
    simp only [diagNumber, one_mul]
    refine (two_dvd_sub (odd q hc) 2).trans ?_
    exact ⟨q.card ^ 24 * ((q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1)), by
        simp only [inndiagOrder]; ring⟩
  | G2 q =>
    simp only [diagNumber, one_mul]
    refine (two_dvd_sub (odd q hc) 2).trans ?_
    exact ⟨q.card ^ 6 * (q.card ^ 6 - 1), by simp only [inndiagOrder]; ring⟩
  | trialityD4 q =>
    simp only [diagNumber, one_mul]
    exact ((two_dvd_sub (odd q hc) 2).mul_left _).mul_left _
  | reeG2 m =>
    simp only [diagNumber, one_mul]
    exact ((two_dvd_sub (by decide : Odd 3) (2 * m + 1)).mul_left _).mul_left _
  | suzuki m => exact absurd rfl hc
  | reeF4 m => exact absurd rfl hc
  | tits => exact absurd rfl hc

theorem two_dvd_lie (hO : Ext_Orders) (d : ValidLieTypeIndex) : 2 ∣ Nat.card d.Group := by
  rw [hO d]
  refine Nat.dvd_div_of_mul_dvd ?_
  by_cases hc : d.val.characteristic = 2
  · exact two_diag_dvd_even d.val d.property.left hc
  · exact two_diag_dvd d.val d.property.left hc

/-- **Feit-Thompson is a consequence of the classification and the order formulas.** -/
theorem ext_FeitThompson (hCFSG : Ext_CFSG) (hO : Ext_Orders) : Ext_FeitThompson := by
  intro X _ _ hodd
  have key := not_isMinimalOddSimple_tfae.{0}.out 3 2
  refine key.1 ?_ X hodd
  intro T _ _ hT
  by_cases hf : Finite T
  swap
  · rw [not_finite_iff_infinite] at hf
    rw [Nat.card_eq_zero_of_infinite]; exact Even.zero
  rw [even_iff_two_dvd]
  rcases hCFSG T with ⟨hc, -⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs, -⟩
  · exact absurd (isMulCommutative_iff.2 fun a b ↦ (hc.commGroup.mul_comm a b)) hT
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    exact Nat.dvd_div_of_mul_dvd ((by decide : 2 * 2 ∣ Nat.factorial 4).trans
      (Nat.factorial_dvd_factorial (by omega)))
  · rw [Nat.card_congr e.toEquiv]
    exact two_dvd_lie hO d
  · rw [hs]
    cases s <;> simp only [sporadicOrder] <;> norm_num

end Kourovka.Proved
