import KourovkaLean.Blueprint.PartIV
import KourovkaLean.TrackB.Sec4

/-!
# Parts IV and V: a group of order `|S|` is not of alternating or sporadic type, nor of odd
characteristic. One lemma for all `S`.
-/

namespace Kourovka.Blueprint.TB4

open Allowed Finset
open TauCeti (LieTypeIndex PrimePower SporadicName)

/-- The properties of the number `n = |S|` that are used. -/
structure NumOK (n M : ℕ) : Prop where
  ne : n ≠ 0
  two : rPart 2 n = 2 ^ M
  ge : 12 ≤ M
  sq : n ^ 2 < 2 ^ (5 * M)
  odd : ∀ r : ℕ, r.Prime → r ≠ 2 → (rPart r n : ℝ) ^ (1.45 : ℝ) < 2 ^ M
  tits : n ≠ 17971200 * 2

variable {n M : ℕ}

theorem NumOK.fact (h : NumOK n M) : n.factorization 2 = M :=
  Nat.pow_right_injective le_rfl h.two

theorem kind_alt (h : NumOK n M) {m k : ℕ} (hm : 5 ≤ m) (hkd : k ∣ if m = 6 then 4 else 2)
    (hk : n = m.factorial / 2 * k) : False := by
  have hN := h.fact
  have h12 := h.ge
  obtain ⟨t, ht⟩ : ∃ t, t = m.factorial / 2 := ⟨_, rfl⟩
  have hc2 : 2 * t = m.factorial := by
    rw [ht]; exact Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (by omega))
  rw [← ht] at hk
  have hT0 : t ≠ 0 := by rintro rfl; exact h.ne (by rw [hk, zero_mul])
  have hk0 : k ≠ 0 := by rintro rfl; exact h.ne (by rw [hk, mul_zero])
  have hm6 : m ≠ 6 := by
    rintro rfl
    have h3 : t = 360 := by
      have : (6 : ℕ).factorial = 720 := rfl
      omega
    rw [if_pos rfl] at hkd
    have h4 : n ∣ 360 * 4 := by rw [hk, h3]; exact Nat.mul_dvd_mul_left _ hkd
    have h5 : 2 ^ 12 ∣ 360 * 4 := (pow_dvd_pow 2 (hN ▸ h12)).trans ((Nat.ordProj_dvd _ 2).trans h4)
    norm_num at h5
  rw [if_neg hm6] at hkd
  have hval := legendre Nat.prime_two m
  have hXm : M + 2 = m.factorial.factorization 2 + k.factorization 2 + 1 := by
    rw [← hN, hk, Nat.factorization_mul hT0 hk0, Finsupp.add_apply, ← hc2,
      Nat.factorization_mul (by norm_num) hT0, Finsupp.add_apply,
      fact_two_of (n := 2) (e := 1) (by norm_num) (by norm_num)]
    omega
  have hbig := fact_big (N := M) (by omega)
  have hfac : (M + 1).factorial ≤ n := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hkd with rfl | rfl
    · rw [Nat.factorization_one] at hXm
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at hXm
      have h3 : (M + 2).factorial ≤ m.factorial := Nat.factorial_le (by omega)
      rw [Nat.factorial_succ] at h3
      have : 2 * (M + 1).factorial ≤ (M + 1 + 1) * (M + 1).factorial :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [fact_two_of (n := 2) (e := 1) (by norm_num) (by norm_num)] at hXm
      have h3 : (M + 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
      omega
  have := Nat.pow_le_pow_left hfac 2
  have := h.sq
  omega

theorem kind_spor (h : NumOK n M) {s : SporadicName} {k : ℕ} (hkd : k ∣ sporadicOut s)
    (hk : n = sporadicOrder s * k) : False := by
  have hN := h.fact
  have h12 := h.ge
  have hk2 : k ∈ [1, 2] := by
    have h3 : sporadicOut s = 1 ∨ sporadicOut s = 2 := by cases s <;> simp [sporadicOut]
    rcases h3 with h3 | h3 <;> rw [h3] at hkd
    · simp [Nat.dvd_one.1 hkd]
    · rcases (Nat.dvd_prime Nat.prime_two).1 hkd with h | h <;> simp [h]
  have hk0 : k ≠ 0 := by rintro rfl; exact h.ne (by rw [hk, mul_zero])
  have hle : sporadicOrder s ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
  rcases spor_big s k hk2 hkd with h' | ⟨e, -, h3, h4, h5⟩
  · refine h' ?_
    rw [← hk]
    exact (pow_dvd_pow 2 (by omega : 10 ≤ n.factorization 2)).trans (Nat.ordProj_dvd _ 2)
  · rw [← hk] at h3 h4
    have h6 := fact_two_of h3 h4
    rw [hN] at h6
    have hs2 := h.sq
    rw [h6] at hs2
    have := Nat.pow_le_pow_left hle 2
    omega

theorem kind_tits (h : NumOK n M) {k : ℕ} (hkd : k ∣ lieOut .tits)
    (hk : n = lieOrder .tits * k) : False := by
  have hN := h.fact
  have h12 := h.ge
  have h3 : lieOrder .tits = 17971200 := by decide +kernel
  have h4 : lieOut .tits = 2 := by decide
  rw [h4] at hkd
  rw [h3] at hk
  rcases (Nat.dvd_prime Nat.prime_two).1 hkd with rfl | rfl
  · rw [hk, fact_two_of (n := 17971200 * 1) (e := 11) (by norm_num) (by norm_num)] at hN
    omega
  · exact h.tits hk

theorem kind_odd (h : NumOK n M) {d' : LieTypeIndex} (hv : d'.InStandardRange)
    (hc : d'.characteristic ≠ 2) {k : ℕ} (hkd : k ∣ lieOut d') (hk : n = lieOrder d' * k) :
    False := by
  have h12 := h.ge
  have hT0 : lieOrder d' ≠ 0 := by intro h'; exact h.ne (by rw [hk, h', zero_mul])
  have hNE : 2 ^ M ≤ rPart 2 (lieOrder d' * lieOut d') := by
    rw [← h.two]
    refine Nat.le_of_dvd (by unfold rPart; positivity) (pow_dvd_rPart Nat.prime_two
      (mul_ne_zero hT0 (lieOut_pos _).ne') ?_)
    refine (Nat.ordProj_dvd _ 2).trans ?_
    rw [hk]; exact Nat.mul_dvd_mul_left _ hkd
  obtain ⟨h7, h8⟩ := iii_L7 d' hv hc
  by_cases h9 : ∀ q, d' = .A 1 q → q.card ≠ 9
  · have hL7 := h7 h9
    set s := d'.characteristic with hsd
    have hr : s.Prime := d'.characteristic_prime
    have hrp : rPart s (lieOrder d') ≤ rPart s n := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero)) (pow_dvd_rPart hr h.ne ?_)
      exact (Nat.ordProj_dvd _ _).trans (hk ▸ dvd_mul_right _ _)
    have hcomb : ((2 ^ M : ℕ) : ℝ) ≤ (rPart s n : ℝ) ^ (1.45 : ℝ) := by
      refine le_trans (by exact_mod_cast hNE) (hL7.trans ?_)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrp) (by norm_num)
    have := h.odd s hr hc
    push_cast at hcomb
    linarith
  · push Not at h9
    obtain ⟨q, hq, hq9⟩ := h9
    rw [h8 q hq hq9] at hNE
    have : 2 ^ 12 ≤ 2 ^ M := Nat.pow_le_pow_right two_pos h12
    omega

/-- The bound for the odd parts from a bound by a power of 2. -/
theorem odd_of_le {r f j N : ℕ} (hf : 1 ≤ f) (hr : r.Prime) (h : rPart r n ≤ (2 ^ f) ^ j)
    (hj : 145 * j < 100 * N) : (rPart r n : ℝ) ^ (1.45 : ℝ) < 2 ^ (f * N) := by
  have h0 : (0 : ℝ) < rPart r n := by exact_mod_cast (Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero))
  have h1 : (rPart r n : ℝ) ≤ (2 : ℝ) ^ ((f * j : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]; exact_mod_cast h
  calc (rPart r n : ℝ) ^ (1.45 : ℝ) ≤ ((2 : ℝ) ^ ((f * j : ℕ) : ℝ)) ^ (1.45 : ℝ) :=
        Real.rpow_le_rpow h0.le h1 (by norm_num)
    _ = (2 : ℝ) ^ (((f * j : ℕ) : ℝ) * 1.45) := (Real.rpow_mul (by norm_num) _ _).symm
    _ < (2 : ℝ) ^ ((f * N : ℕ) : ℝ) := by
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
        push_cast
        have h2 : (145 : ℝ) * j < 100 * N := by exact_mod_cast hj
        have h3 : (1 : ℝ) ≤ f := by exact_mod_cast hf
        nlinarith
    _ = _ := Real.rpow_natCast _ _

/-- The conclusion for a group. -/
theorem kind_group (hC : Ext_CFSG) (hO : Ext_Orders) (hOut : Ext_Out) (h : NumOK n M)
    (X : Type) [Group X] [Finite X] (hX : TauCeti.IsAlmostSimple X) (hc : Nat.card X = n) :
    ∃ (d' : TauCeti.ValidLieTypeIndex) (k : ℕ), d'.val.characteristic = 2 ∧ d'.val ≠ .tits ∧
      Nonempty (Subgroup.socle X ≃* d'.Group) ∧ n = lieOrder d'.val * k ∧ k ∣ lieOut d'.val := by
  obtain ⟨hT, k, hk, hkd⟩ := index_gen hX
  rw [hc] at hk
  haveI := hT.1
  haveI := hT.2.1
  rcases hC (Subgroup.socle X) with ⟨h', -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := Subgroup.socle X)).mul_comm a b) hab
  · rw [index_Inn_congr e, hOut.2 m hm] at hkd
    rw [Nat.card_congr e.toEquiv, card_Alt m (by omega)] at hk
    exact (kind_alt h hm hkd hk).elim
  · rw [index_Inn_congr e, out_index hOut d'] at hkd
    rw [Nat.card_congr e.toEquiv, hO d'] at hk
    refine ⟨d', k, ?_, ?_, ⟨e⟩, hk, hkd⟩
    · by_contra h1; exact kind_odd h d'.2.1 h1 hkd hk
    · intro h1; rw [h1] at hk hkd; exact kind_tits h hkd hk
  · rw [hs.2.1] at hkd
    rw [hs.1] at hk
    exact (kind_spor h hkd hk).elim

end Kourovka.Blueprint.TB4
