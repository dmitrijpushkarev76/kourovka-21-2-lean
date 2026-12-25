import KourovkaLean.External.Tables
import KourovkaLean.Proved.StatementC1Sound2

/-!
# Statement C1: connection to `Tables.lean`, generic part

* the families `EvenFamily` and `Bool`, `|S|`, `m`, `N`;
* `x ∣ P` from the certificate (`dvd_P_of_cert`);
* `x ∣ |T| d b g` and `x` prime to `d b g` give `x ∣ F(Q)` (`dvd_inndiag`).
-/

namespace Kourovka.Proved.C1

open Finset Kourovka.Allowed

/-! ## Products over intervals -/

theorem prodR_eq_prod (g : ℕ → ℕ) (k : ℕ) : prodR g k = ∏ i ∈ Icc 1 k, g i := by
  induction k with
  | zero => simp [prodR]
  | succ k ih => rw [prodR, ih, Finset.prod_Icc_succ_top (by omega)]

theorem prodR_shift_eq (g : ℕ → ℕ) (k : ℕ) :
    prodR (fun j => g (j + 1)) k = ∏ i ∈ Icc 2 (k + 1), g i := by
  induction k with
  | zero => simp [prodR]
  | succ k ih => rw [prodR, ih, Finset.prod_Icc_succ_top (a := 2) (b := k + 1) (by omega)]

/-! ## The families -/

/-- `true` for `Sp`, `false` for `Ω⁺`. -/
def toB : EvenFamily → Bool
  | .Sp => true
  | .OmegaPlus => false

theorem m_eq (E : EvenFamily) (n : ℕ) : E.m n = mm (toB E) n := by
  cases E <;> rfl

theorem N_eq (E : EvenFamily) (n f : ℕ) : E.N n f = NN (toB E) n f := by
  cases E <;> rfl

theorem order_eq (E : EvenFamily) (n f : ℕ) : E.order n f = ord (toB E) n f := by
  cases E <;> simp [EvenFamily.order, ord, toB, prodR_eq_prod]

theorem ord_pos {sp : Bool} {n f : ℕ} (hf : 1 ≤ f) (hn : 1 ≤ n) : 0 < ord sp n f := by
  have hq : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  unfold ord
  split_ifs
  · exact Nat.mul_pos (pow_pos (by omega) _) (prodR_pos (fun i hi => psub_pos hq (by omega)) _)
  · exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (psub_pos hq hn))
      (prodR_pos (fun i hi => psub_pos hq (by omega)) _)

theorem pow_m_dvd_ord {sp : Bool} {n f : ℕ} (hn : 2 ≤ n) :
    (2 ^ f) ^ mm sp n - 1 ∣ ord sp n f := by
  unfold ord mm
  split_ifs
  · exact (dvd_prodR (fun i => (2 ^ f) ^ (2 * i) - 1) (i := n) (by omega) le_rfl).trans
      (dvd_mul_left _ _)
  · have h : 2 * n - 2 = 2 * (n - 1) := by omega
    rw [h]
    exact (dvd_prodR (fun i => (2 ^ f) ^ (2 * i) - 1) (i := n - 1) (by omega) le_rfl).trans
      (dvd_mul_left _ _)

/-! ## The primitive part divides `P` -/

theorem zmod_pow_eq_one_iff {u q d : ℕ} (hq : 1 ≤ q) :
    ((q : ZMod u) ^ d = 1 ↔ u ∣ q ^ d - 1) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero]
  push_cast
  rfl

theorem orderOf_eq_of_cert {u q m x : ℕ} (hu : u.Prime) (hux : u ∣ x) (hm : 0 < m) (hq : 1 ≤ q)
    (hxq : x ∣ q ^ m - 1) (hcop : ∀ d, d ∣ m → d < m → Nat.Coprime x (q ^ d - 1)) :
    orderOf ((q : ℕ) : ZMod u) = m := by
  have h1 : (q : ZMod u) ^ m = 1 := (zmod_pow_eq_one_iff hq).2 (hux.trans hxq)
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  have hpos : 0 < orderOf (q : ZMod u) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h1⟩)
  by_contra hne
  have hlt : orderOf (q : ZMod u) < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd) hne
  have h2 := (zmod_pow_eq_one_iff (u := u) hq).1 (pow_orderOf_eq_one _)
  have h3 := hcop _ hdvd hlt
  exact hu.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h3 hux h2)

theorem dvd_P {E : EvenFamily} {n f x : ℕ} (hS : E.order n f ≠ 0) (hxS : x ∣ E.order n f)
    (hord : ∀ u, u.Prime → u ∣ x → orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : x ∣ E.P n f := by
  have hx : x ≠ 0 := fun h => hS (Nat.eq_zero_of_zero_dvd (h ▸ hxS))
  unfold EvenFamily.P
  rw [Nat.prod_primeFactors_pow_factorization hx]
  have hle := (Nat.factorization_le_iff_dvd hx hS).2 hxS
  refine (Finset.prod_dvd_prod_of_dvd (fun u => u ^ x.factorization u)
    (fun u => u ^ (E.order n f).factorization u) fun u _ => pow_dvd_pow u (hle u)).trans ?_
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  have hu' := Nat.mem_primeFactors.1 hu
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨⟨hu'.1, hu'.2.1.trans hxS, hS⟩, hord u hu'.1 hu'.2.1⟩

/-- The certified primitive part divides `P`. -/
theorem dvd_P_of_cert {E : EvenFamily} {n f x : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f)
    (hc : certCheck (mm (toB E) n) (2 ^ f) x = true) : x ∣ E.P n f := by
  have hm : 1 ≤ mm (toB E) n := by unfold mm; split_ifs <;> omega
  obtain ⟨hxq, hcop⟩ := certCheck_sound hm hc
  have hS : E.order n f ≠ 0 := by rw [order_eq]; exact (ord_pos hf (by omega)).ne'
  have hxS : x ∣ E.order n f := by rw [order_eq]; exact hxq.trans (pow_m_dvd_ord hn)
  refine dvd_P hS hxS fun u hu hux => ?_
  rw [m_eq]
  exact orderOf_eq_of_cert hu hux (by omega) (Nat.one_le_two_pow) hxq hcop

/-! ## From `x ∣ |T| d b g` to `x ∣ F(Q)` -/

theorem coprime_of_le {x B k : ℕ} (hx : Nat.Coprime x (max 6 B).factorial) (hk : 1 ≤ k)
    (hkB : k ≤ max 6 B) : Nat.Coprime x k :=
  Nat.Coprime.coprime_dvd_right (Nat.dvd_factorial (by omega) hkB) hx

theorem dvd_inndiag {x I D b g B : ℕ} (hx : Nat.Coprime x (max 6 B).factorial)
    (hD1 : 1 ≤ D) (hDB : D ≤ max 6 B) (hb1 : 1 ≤ b) (hbB : b ≤ max 6 B) (hg1 : 1 ≤ g)
    (hg : g ≤ 6) (hDI : D ∣ I) (h : x ∣ I / D * D * b * g) : x ∣ I := by
  have hc : Nat.Coprime x (D * b * g) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (coprime_of_le hx hD1 hDB)
      (coprime_of_le hx hb1 hbB)) (coprime_of_le hx hg1 (by omega))
  rw [mul_assoc, mul_assoc, ← mul_assoc D] at h
  exact (hc.dvd_of_dvd_mul_right h).trans (Nat.div_dvd_of_dvd hDI)

/-! ## What `tripleCheck` gives -/

theorem tripleCheck_sound {sp : Bool} {n f : ℕ} (h : tripleCheck sp n f = true) :
    ∃ x B, certCheck (mm sp n) (2 ^ f) x = true ∧ 2 * NN sp n f + 1 < 3 ^ B ∧
      Nat.Coprime x (max 6 B).factorial ∧
      classLoop x (2 * NN sp n f + 1) (Nat.log2 (2 * NN sp n f + 1)) (Nat.log2 x)
        (extraA sp n f) 64 1 = true ∧
      excCheck x (2 * NN sp n f + 1) (Nat.log2 (2 * NN sp n f + 1)) (Nat.log2 x) = true ∧
      reeLoop x (2 * NN sp n f + 1) 64 1 = true := by
  unfold tripleCheck tripleAux tripleCore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, _, h.1.1.1, h.1.1.2, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩

end Kourovka.Proved.C1
