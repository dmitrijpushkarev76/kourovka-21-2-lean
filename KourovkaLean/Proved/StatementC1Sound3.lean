import KourovkaLean.Proved.StatementC1Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Statement C1: the totient bounds and the loops over `n` and `f`

* `phiTD_le`: trial division gives a lower bound for `φ`;
* `div_seven_le_totient`: `m / 7 ≤ φ(m)` for `m < 8!` (at most six prime factors);
* `nCheck_sound`, `rangeCheck_sound`.
-/

namespace Kourovka.Proved.C1

open Finset

/-! ## Trial division -/

theorem prime_of_dvd_min {n d : ℕ} (hd : 2 ≤ d) (hp : ∀ p, p.Prime → p ∣ n → d ≤ p)
    (hdn : d ∣ n) : d.Prime := by
  have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
  have h1 := hp _ hmf ((Nat.minFac_dvd d).trans hdn)
  have h2 := Nat.minFac_le (show 0 < d by omega)
  have : d.minFac = d := le_antisymm h2 h1
  rw [← this]
  exact hmf

theorem phiTD_le : ∀ k n d, 2 ≤ d → 1 ≤ n → (∀ p, p.Prime → p ∣ n → d ≤ p) →
    phiTD k n d ≤ Nat.totient n := by
  intro k
  induction k with
  | zero => intro n d _ _ _; simp [phiTD]
  | succ k ih =>
    intro n d hd hn hp
    simp only [phiTD]
    split_ifs with h1 h2 h3 h4
    · have : n = 1 := by omega
      subst this
      simp
    · have hprime : n.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
        have h5 := hp _ hmf (Nat.minFac_dvd n)
        have h6 := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h5 h5
        omega
      rw [Nat.totient_prime hprime]
    · have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      have hih := ih (n / d) d hd hq fun p hpp hpd => hp p hpp (hpd.trans (Nat.div_dvd_of_dvd hdn))
      have heq : Nat.totient n = d * Nat.totient (n / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdn]
        exact Nat.totient_mul_of_dvd (Nat.dvd_of_mod_eq_zero h4)
      rw [heq]
      exact Nat.mul_le_mul_left _ hih
    · have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hd' := prime_of_dvd_min hd hp hdn
      have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      have hih := ih (n / d) d hd hq fun p hpp hpd => hp p hpp (hpd.trans (Nat.div_dvd_of_dvd hdn))
      have heq : Nat.totient n = (d - 1) * Nat.totient (n / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdn]
        exact Nat.totient_mul_of_prime_of_not_dvd hd' fun h => h4 (Nat.mod_eq_zero_of_dvd h)
      rw [heq]
      exact Nat.mul_le_mul_left _ hih
    · refine ih n (d + 1) (by omega) hn fun p hpp hpd => ?_
      have h5 := hp p hpp hpd
      rcases Nat.eq_or_lt_of_le h5 with h6 | h6
      · subst h6
        exact absurd (Nat.mod_eq_zero_of_dvd hpd) h3
      · exact h6

/-! ## `m / 7 ≤ φ(m)` -/

theorem card_add_two_le {s : Finset ℕ} {a : ℕ} (hs : ∀ x ∈ s, x < a) (h2 : ∀ x ∈ s, 2 ≤ x)
    (ha : 2 ≤ a) : s.card + 2 ≤ a := by
  have hsub : s ⊆ Finset.Ico 2 a := fun x hx => Finset.mem_Ico.2 ⟨h2 x hx, hs x hx⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem card_fact_le_prod (S : Finset ℕ) : (∀ p ∈ S, 2 ≤ p) →
    (S.card + 1).factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hS
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hc := card_add_two_le hlt h2 (hS a (Finset.mem_insert_self a s))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih h2)

theorem prod_le_card_mul (S : Finset ℕ) : (∀ p ∈ S, 2 ≤ p) →
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hS
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hc := card_add_two_le hlt h2 (hS a (Finset.mem_insert_self a s))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hih := ih h2
    set c := s.card
    set P1 := ∏ p ∈ s, p
    set P2 := ∏ p ∈ s, (p - 1)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have key : (b + 1) * (c + 1) ≤ (c + 1 + 1) * b := by nlinarith
    calc (b + 1) * P1 ≤ (b + 1) * ((c + 1) * P2) := Nat.mul_le_mul_left _ hih
      _ = ((b + 1) * (c + 1)) * P2 := by ring
      _ ≤ ((c + 1 + 1) * b) * P2 := Nat.mul_le_mul_right _ key
      _ = (c + 1 + 1) * ((b + 1 - 1) * P2) := by rw [Nat.add_sub_cancel]; ring

theorem div_seven_le_totient {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 40320) : m / 7 ≤ Nat.totient m := by
  set S := m.primeFactors
  have hS : ∀ p ∈ S, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod : ∏ p ∈ S, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have hfac := card_fact_le_prod S hS
  have hcard : S.card + 1 ≤ 7 := by
    by_contra h
    have h8 : (8 : ℕ).factorial ≤ (S.card + 1).factorial := Nat.factorial_le (by omega)
    have : (8 : ℕ).factorial = 40320 := by decide
    omega
  have hle := prod_le_card_mul S hS
  have heq := Nat.totient_mul_prod_primeFactors m
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => by have := hS p hp; omega
  have hmul : m * ∏ p ∈ S, p ≤ 7 * Nat.totient m * ∏ p ∈ S, p := by
    calc m * ∏ p ∈ S, p ≤ m * ((S.card + 1) * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left _ hle
      _ ≤ m * (7 * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
      _ = 7 * (m * ∏ p ∈ S, (p - 1)) := by ring
      _ = 7 * (Nat.totient m * ∏ p ∈ S, p) := by rw [heq]
      _ = 7 * Nat.totient m * ∏ p ∈ S, p := by ring
  have : m ≤ 7 * Nat.totient m := Nat.le_of_mul_le_mul_right hmul hpos
  omega

theorem phiLow_le {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 40320) : phiLow m ≤ Nat.totient m := by
  unfold phiLow
  split_ifs
  · exact phiTD_le 200 m 2 le_rfl h1 fun p hp _ => hp.two_le
  · exact div_seven_le_totient h1 h2

/-! ## The loop over `f` -/

theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.log2_zero]; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le (by omega)).trans h)

theorem NN_mono (sp : Bool) (n : ℕ) {f f' : ℕ} (h : f ≤ f') : NN sp n f ≤ NN sp n f' := by
  unfold NN
  split_ifs <;> exact Nat.mul_le_mul_left _ h

theorem bigRAux_mono {a a' : ℕ} (c : ℕ) (h : a ≤ a') : bigRAux a c ≤ bigRAux a' c := by
  unfold bigRAux
  have : max 72000 (1262 * a + 8000) ≤ max 72000 (1262 * a' + 8000) :=
    max_le_max le_rfl (by omega)
  have := Nat.mul_le_mul this h
  omega

theorem bigR_mono (sp : Bool) (n : ℕ) {f f' : ℕ} (h : f ≤ f') : bigR sp n f ≤ bigR sp n f' := by
  unfold bigR
  apply bigRAux_mono
  have := NN_mono sp n h
  have := log2_mono (Nat.pow_le_pow_left (show 2 * NN sp n f + 1 ≤ 2 * NN sp n f' + 1 by omega) 8)
  omega

theorem fLoop_sound {sp : Bool} {n φ R : ℕ} (hR : bigR sp n 400 ≤ R) :
    ∀ k f, fLoop sp n φ R k f = true → ∀ f', f ≤ f' → f' ≤ 400 →
      64000 * f' * φ < bigR sp n f' → condB sp n f' = true → tripleCheck sp n f' = true := by
  intro k
  induction k with
  | zero =>
    intro f h f' hf hf' _ _
    simp only [fLoop, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    intro f h f' hf hf' hrel hc
    simp only [fLoop] at h
    split_ifs at h with h1 h2
    · omega
    · have := bigR_mono sp n hf'
      have : 64000 * f * φ ≤ 64000 * f' * φ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at h
      rcases Nat.eq_or_lt_of_le hf with heq | hlt
      · subst heq
        rcases h.1 with (h3 | h3) | h3
        · omega
        · rw [hc] at h3; exact absurd h3 (by decide)
        · exact h3
      · exact ih (f + 1) h.2 f' (by omega) hf' hrel hc

theorem mm_pos {sp : Bool} {n : ℕ} (hn : 2 ≤ n) : 1 ≤ mm sp n := by
  unfold mm; split_ifs <;> omega

theorem mm_le {sp : Bool} {n : ℕ} (hn : n ≤ 20000) : mm sp n < 40320 := by
  unfold mm; split_ifs <;> omega

/-- What `nCheck` gives. -/
theorem nCheck_sound {sp : Bool} {n : ℕ} (h : nCheck sp n = true) (hn : 3 ≤ n) (hn2 : n ≤ 20000)
    (hnc : nCond sp n = true) {f : ℕ} (hf1 : 1 ≤ f) (hf : f ≤ 400) (hc : condB sp n f = true)
    (hrel : 64000 * f * Nat.totient (mm sp n) < bigR sp n f) : tripleCheck sp n f = true := by
  simp only [nCheck, hnc, Bool.not_true, Bool.false_or, fLoopTop] at h
  have hphi := phiLow_le (mm_pos (sp := sp) (show 2 ≤ n by omega)) (mm_le (sp := sp) hn2)
  refine fLoop_sound le_rfl 401 1 h f hf1 hf ?_ hc
  have : 64000 * f * phiLow (mm sp n) ≤ 64000 * f * Nat.totient (mm sp n) :=
    Nat.mul_le_mul_left _ hphi
  omega

theorem rangeCheck_sound {sp : Bool} {n0 : ℕ} : ∀ k, rangeCheck sp n0 k = true →
    ∀ n, n0 ≤ n → n < n0 + k → nCheck sp n = true := by
  intro k
  induction k with
  | zero => intro _ n h1 h2; omega
  | succ k ih =>
    intro h n h1 h2
    simp only [rangeCheck, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (n0 + k) with h3 | h3
    · exact ih h.2 n h1 h3
    · have : n = n0 + k := by omega
      subst this
      exact h.1

end Kourovka.Proved.C1
