import KourovkaLean.TrackB.L7

/-!
# Vol. II, Part III: L7, the proof for all types
-/

namespace Kourovka.Blueprint

open Allowed Finset TauCeti

set_option maxRecDepth 100000

theorem odd_card {q : PrimePower} (h : q.p ≠ 2) : ¬ 2 ∣ q.card ∧ 3 ≤ q.card := by
  constructor
  · intro h2
    rw [q.card_def] at h2
    exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two q.prime_p).1 (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  · have := q.prime_p.two_le
    have := Nat.le_self_pow q.exponent_pos.ne' q.p
    rw [q.card_def]; omega

theorem lg3' : 1.58 ≤ lg 3 := by
  have := lg_lower (a := 3) (by norm_num) (n := 79) (m := 125) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

theorem fact_odd {n : ℕ} (h : ¬ 2 ∣ n) : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h

/-- The inequality from a bound for `v₂` of the cofactor of `|Inndiag|`. -/
theorem L7_of {d : LieTypeIndex} (hv : d.Valid) (hc : d.characteristic ≠ 2) {R A B C : ℕ}
    (hR : inndiagOrder d = (d.characteristic ^ d.fieldExponent) ^ lieN d * R)
    (hA : R.factorization 2 + C ≤ A * ((d.characteristic ^ d.fieldExponent - 1).factorization 2 +
      (d.characteristic ^ d.fieldExponent + 1).factorization 2) + B)
    (hnum : ∀ L b : ℝ, 1.58 ≤ L → 1 ≤ b → b * 1.58 ≤ L → A * (L + 1.42) + B + b ≤ 1.45 * (lieN d * L) + C) :
    (rPart 2 (lieOrder d * lieOut d) : ℝ) ≤ (rPart d.characteristic (lieOrder d) : ℝ) ^ (1.45 : ℝ) := by
  have hp := d.characteristic_prime
  have hb := fieldExponent_pos d
  set s := d.characteristic with hs
  set b := d.fieldExponent with hbd
  have hodd : ¬ 2 ∣ s := fun h ↦ hc ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  have hoddQ : ¬ 2 ∣ s ^ b := fun h ↦ hodd (Nat.prime_two.dvd_of_dvd_pow h)
  have hs3 : 3 ≤ s := by have := hp.two_le; omega
  have hQ3 : 3 ≤ s ^ b := hs3.trans (Nat.le_self_pow hb.ne' s)
  have h0 := (lieOrder_pos' d hv).ne'
  have hm := diag_mul d hv
  have hi0 : inndiagOrder d ≠ 0 := by
    obtain ⟨R', r1, r2, -, -⟩ := inndiagOrder_form d hv
    rw [r1]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by rintro rfl; exact r2 (dvd_zero _))
  have hR0 : R ≠ 0 := by rintro rfl; exact hi0 (by rw [hR, mul_zero])
  obtain ⟨c, hc6⟩ := out_dvd_six d
  have hE : (lieOrder d * lieOut d).factorization 2 ≤ R.factorization 2 + (6 * b).factorization 2 := by
    have h1 : lieOrder d * lieOut d * c = inndiagOrder d * (6 * b) := by
      rw [mul_assoc, ← hc6, ← mul_assoc, hm]
    have h2 : lieOrder d * lieOut d ∣ inndiagOrder d * (6 * b) := ⟨c, h1.symm⟩
    have h3 : inndiagOrder d * (6 * b) ≠ 0 := mul_ne_zero hi0 (by omega)
    have h4 := (Nat.factorization_le_iff_dvd (fun h ↦ h3 (by rw [← h1, h, zero_mul])) h3).2 h2 2
    rw [Nat.factorization_mul hi0 (by omega), add_apply, hR, Nat.factorization_mul
      (pow_ne_zero _ (by omega)) hR0, add_apply,
      fact_odd (fun h ↦ hoddQ (Nat.prime_two.dvd_of_dvd_pow h)), zero_add] at h4
    exact h4
  have h6 : (6 * b).factorization 2 ≤ b := by
    rw [Nat.factorization_mul (by norm_num) hb.ne', add_apply,
      fact_two_of (n := 6) (e := 1) (by norm_num) (by norm_num)]
    have := val_succ_le hb; omega
  rw [rPart_char d hv, ← hs, ← hbd, rPart]
  refine rpow_ge_of_lg hp.pos ?_
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have l3 : lg 3 ≤ lg s := lg_mono (by norm_num) hsR
  have ls := lg3'
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : lg ((s ^ b : ℕ) : ℝ) = b * lg s := by push_cast; exact lg_pow _ _
  obtain ⟨g1, g2⟩ := g_le hoddQ hQ3
  rw [hL] at g2
  have hLb : (b : ℝ) * 1.58 ≤ b * lg s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hL1 : 1.58 ≤ b * lg s := by linarith
  have hE' : ((lieOrder d * lieOut d).factorization 2 : ℝ) + C ≤
      A * (((s ^ b - 1).factorization 2 + (s ^ b + 1).factorization 2 : ℕ) : ℝ) + B + b := by
    have : (lieOrder d * lieOut d).factorization 2 + C ≤
        A * ((s ^ b - 1).factorization 2 + (s ^ b + 1).factorization 2) + B + b := by omega
    exact_mod_cast this
  have h7 := mul_le_mul_of_nonneg_left (g1.trans (by linarith : _ ≤ b * lg s + 1.42))
    (show (0 : ℝ) ≤ A by positivity)
  have h8 := hnum _ b hL1 hbR hLb
  have h9 : (1.45 : ℝ) * (((b * lieN d : ℕ) : ℝ) * lg s) = 1.45 * (lieN d * (b * lg s)) := by
    push_cast; ring
  rw [h9]
  linarith

theorem num_A {n : ℕ} (h3 : 2 < n) (L b : ℝ) (hL : 1.58 ≤ L) (_ : 1 ≤ b) (hb : b * 1.58 ≤ L) :
    (n : ℝ) * (L + 1.42) + (0 : ℕ) + b ≤ 1.45 * (((n * (n + 1) / 2 : ℕ) : ℝ) * L) + (0 : ℕ) := by
  have tri : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have k2 : (n : ℝ) * 1.58 ≤ n * L := mul_le_mul_of_nonneg_left hL (by linarith)
  have k3 : 3 * L ≤ n * L := mul_le_mul_of_nonneg_right h3' (by linarith)
  have k4 : 4 * ((n : ℝ) * L) ≤ (n + 1) * (n * L) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k5 : 1.45 * (((n * (n + 1) / 2 : ℕ) : ℝ) * L) = 0.725 * ((n + 1) * (n * L)) := by
    have : ((n * (n + 1) / 2 : ℕ) : ℝ) = n * (n + 1) / 2 := by linarith
    rw [this]; ring
  rw [k5]
  push_cast
  linarith

theorem num_B {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 * (n : ℝ) ≤ N) {L b : ℝ} (hL : 1.58 ≤ L)
    (_ : 1 ≤ b) (hb : b * 1.58 ≤ L) :
    (n : ℝ) * (L + 1.42) + n + b ≤ 1.45 * (N * L) + (1 : ℕ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have k2 : (n : ℝ) * 1.58 ≤ n * L := mul_le_mul_of_nonneg_left hL (by linarith)
  have k3 : 2 * L ≤ n * L := mul_le_mul_of_nonneg_right hn' (by linarith)
  have k4 : 2 * (n : ℝ) * L ≤ N * L := mul_le_mul_of_nonneg_right hN (by linarith)
  push_cast
  linarith

theorem fmul_le (a b : ℕ) : (a * b).factorization 2 ≤ a.factorization 2 + b.factorization 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [Nat.factorization_mul ha.ne' hb.ne', add_apply]

theorem vm {Q : ℕ} (h1 : ¬ 2 ∣ Q) (h : 1 < Q) {e : ℕ} (he : e ≠ 0) : (Q ^ e - 1).factorization 2 ≤
    (Q - 1).factorization 2 + (Q + 1).factorization 2 + e.factorization 2 := by
  rcases Nat.even_or_odd e with h2 | h2
  · have := val_two_even h1 h h2 he; omega
  · have := val_two_odd h1 h h2; omega

theorem vm3 {Q : ℕ} (h1 : ¬ 2 ∣ Q) (h : 1 < Q) {e : ℕ} (he : ¬ 16 ∣ e) :
    (Q ^ e - 1).factorization 2 ≤ (Q - 1).factorization 2 + (Q + 1).factorization 2 + 3 := by
  have he0 : e ≠ 0 := by rintro rfl; exact he (dvd_zero _)
  have h2 := vm h1 h he0
  have h3 : e.factorization 2 ≤ 3 := by
    by_contra h4
    exact he ((pow_dvd_pow 2 (by omega : 4 ≤ e.factorization 2)).trans (Nat.ordProj_dvd e 2))
  omega

theorem vp {Q : ℕ} (h1 : ¬ 2 ∣ Q) (h : 1 < Q) {e : ℕ} (he : e ≠ 0) : (Q ^ e + 1).factorization 2 ≤
    (Q - 1).factorization 2 + (Q + 1).factorization 2 := by
  obtain ⟨s1, t1, -⟩ := st_one h1 h
  rcases Nat.even_or_odd e with h2 | h2
  · have := val_plus_even h1 h h2 he; omega
  · have := val_plus_odd h1 h h2; omega

theorem iii_L7 : III_L7 := by
  intro d hs hc
  have hs' := hs
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  by_cases hA1 : ∃ q, d = .A 1 q
  · -- `PSL_2`
    obtain ⟨q, rfl⟩ := hA1
    have hp : q.p ≠ 2 := by simpa using hc
    obtain ⟨o1, o2⟩ := odd_card hp
    have hq4 := hs'.2 rfl
    have e := Nat.sq_sub_sq q.card 1
    rw [one_pow] at e
    have hg : Nat.gcd 2 (q.card - 1) = 2 := Nat.gcd_eq_left (by omega)
    have h2 : 2 ∣ q.card ^ 2 - 1 := by rw [e]; exact Dvd.dvd.mul_left (by omega) _
    have hord : lieOrder (.A 1 q) = q.card * ((q.card ^ 2 - 1) / 2) := by
      simp only [lieOrder, inndiagOrder, diagNumber]
      rw [show Icc 2 (1 + 1) = {2} by decide, prod_singleton, show 1 * (1 + 1) / 2 = 1 by rfl, pow_one,
        show 1 + 1 = 2 by rfl, hg, Nat.mul_div_assoc _ h2]
    have hout : lieOut (.A 1 q) = 2 * q.exponent := by
      simp only [lieOut, diagNumber, fieldNumber, graphNumber]
      rw [show 1 + 1 = 2 by rfl, hg]; simp
    have hprod : lieOrder (.A 1 q) * lieOut (.A 1 q) = q.card * (q.card ^ 2 - 1) * q.exponent := by
      rw [hord, hout]
      calc _ = q.card * ((q.card ^ 2 - 1) / 2 * 2) * q.exponent := by ring
        _ = _ := by rw [Nat.div_mul_cancel h2]
    have hsq : 1 < q.card ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    have hval : (lieOrder (.A 1 q) * lieOut (.A 1 q)).factorization 2 =
        (q.card - 1).factorization 2 + (q.card + 1).factorization 2 + q.exponent.factorization 2 := by
      rw [hprod, Nat.factorization_mul (mul_ne_zero (by omega) (by omega)) q.exponent_pos.ne', add_apply,
        Nat.factorization_mul (by omega) (by omega), add_apply, fact_odd o1, zero_add,
        val_sq o1 (by omega)]
    have hsp : rPart q.p (lieOrder (.A 1 q)) = q.p ^ q.exponent := by
      refine rPart_of q.prime_p (by rw [hord, q.card_def]) fun h ↦ ?_
      have h3 : q.p ∣ q.card ^ 2 - 1 := h.trans (Nat.div_dvd_of_dvd h2)
      exact not_dvd_pow_sub_one q.prime_p (by rw [q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne')
        (by omega) (by norm_num) h3
    constructor
    · intro h9
      have h9 := h9 q rfl
      have hcq : ¬ (q.p = 3 ∧ q.exponent ≤ 2) := by
        rintro ⟨h1, h3⟩
        rw [q.card_def, h1] at h9 hq4
        have : q.exponent = 1 ∨ q.exponent = 2 := by have := q.exponent_pos; omega
        rcases this with h | h <;> rw [h] at h9 hq4 <;> omega
      rw [LieTypeIndex.characteristic_A, hsp, rPart, hval]
      refine rpow_ge_of_lg q.prime_p.pos ?_
      have := L7_A1 q.prime_p hp q.exponent_pos hcq
      rw [← q.card_def] at this
      exact this
    · rintro q' h h9
      injection h with _ h; subst h
      have hq' : q.p = 3 ∧ q.exponent = 2 := by
        have h1 : q.p ∣ 3 ^ 2 := by
          rw [show 3 ^ 2 = 9 by norm_num, ← h9, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
        have h2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).1 (q.prime_p.dvd_of_dvd_pow h1)
        refine ⟨h2, ?_⟩
        rw [q.card_def, h2, show 9 = 3 ^ 2 by norm_num] at h9
        exact Nat.pow_right_injective (by norm_num) h9
      rw [rPart, hval, h9, hq'.2]
      have e1 : (9 - 1).factorization 2 = 3 := fact_two_of (by norm_num) (by norm_num)
      have e2 : (9 + 1).factorization 2 = 1 := fact_two_of (by norm_num) (by norm_num)
      have e3 : (2 : ℕ).factorization 2 = 1 := fact_two_of (by norm_num) (by norm_num)
      rw [e1, e2, e3]; norm_num
  refine ⟨fun h9 ↦ ?_, fun q h ↦ absurd ⟨q, h⟩ hA1⟩
  clear h9
  by_cases hv : d.Valid
  swap
  · -- `PSp_4(3)`
    have hd : d.IsDuplicateRepresentative := by
      by_contra h; exact hv ⟨hs, h⟩
    rw [LieTypeIndex.isDuplicateRepresentative_iff] at hd
    cases d <;> simp only at hd
    case A n q =>
      exfalso
      have hp : q.p ≠ 2 := by simpa using hc
      obtain ⟨o1, o2⟩ := odd_card hp
      have h1 : n ≠ 1 := by rintro rfl; exact hA1 ⟨q, rfl⟩
      omega
    case B n q =>
      obtain ⟨rfl, hq⟩ := hd
      have hq' : q.p = 3 := by
        have h1 : q.p ∣ 3 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).1 h1
      have he : q.exponent = 1 := by
        rw [q.card_def, hq'] at hq
        exact Nat.pow_right_injective (le_refl 3 |>.trans' (by norm_num)) (hq.trans (pow_one 3).symm)
      have h1 : lieOrder (.B 2 q) = 3 ^ 4 * 320 := by
        simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
      have h2 : lieOut (.B 2 q) = 2 := by
        simp [lieOut, diagNumber, fieldNumber, graphNumber, he, hq', hq, -PrimePower.card_def]
      rw [LieTypeIndex.characteristic_B, hq', h1, h2, rPart_of Nat.prime_three rfl (by norm_num),
        rPart_of (k := 7) (m := 3 ^ 4 * 5) Nat.prime_two (by norm_num) (by norm_num)]
      refine rpow_ge_of_lg (by norm_num) ?_
      have := lg3'
      push_cast; linarith
  cases d <;> simp only [LieTypeIndex.characteristic] at hc
  case A n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 2 ≤ n := by
      by_contra h
      obtain rfl : n = 1 := by omega
      exact hA1 ⟨q, rfl⟩
    obtain ⟨⟨a1, -⟩, a2⟩ := val_An o1 (by omega) (show 1 ≤ n by omega)
    rcases Nat.lt_or_ge 2 n with h3 | h3
    · exact L7_of hv hc (R := ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1)) (A := n) (B := 0) (C := 0) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, q.card_def])
        (by simpa [q.card_def] using a1) (num_A h3)
    · obtain rfl : n = 2 := by omega
      obtain ⟨a2, -⟩ := a2 rfl
      exact L7_of hv hc (R := ∏ i ∈ Icc 2 (2 + 1), (q.card ^ i - 1)) (A := 2) (B := 0) (C := 1) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, q.card_def])
        (by simpa [q.card_def] using a2) (fun L b h1 h2 h3 ↦ by simp only [lieN]; norm_num; linarith)
  case twistedA n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 2 ≤ n := hs'.1
    obtain ⟨⟨-, a1⟩, a2⟩ := val_An o1 (by omega) (show 1 ≤ n by omega)
    rcases Nat.lt_or_ge 2 n with h3 | h3
    · exact L7_of hv hc (R := ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i) (A := n) (B := 0) (C := 0) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, q.card_def])
        (by simpa [q.card_def] using a1) (num_A h3)
    · obtain rfl : n = 2 := by omega
      obtain ⟨-, a2⟩ := a2 rfl
      exact L7_of hv hc (R := ∏ i ∈ Icc 2 (2 + 1), twistedFactor q.card i) (A := 2) (B := 0) (C := 1) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, q.card_def])
        (by simpa [q.card_def] using a2) (fun L b h1 h2 h3 ↦ by simp only [lieN]; norm_num; linarith)
  case B n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 2 ≤ n := hs'.1
    have h1 := val_B o1 (by omega) n
    have h2 := legendre Nat.prime_two n
    refine L7_of hv hc (R := ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1)) (A := n) (B := n) (C := 1) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, q.card_def])
        (by simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B, ← q.card_def]; omega)
        fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; push_cast
    exact num_B hn (N := (n : ℝ) ^ 2) (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                          nlinarith) h1 h2 h3
  case C n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 3 ≤ n := hs'.1
    have h1 := val_B o1 (by omega) n
    have h2 := legendre Nat.prime_two n
    refine L7_of hv hc (R := ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1)) (A := n) (B := n) (C := 1) (by simp only [inndiagOrder, lieN,
        LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, q.card_def])
        (by simp only [LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, ← q.card_def]; omega)
        fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; push_cast
    exact num_B (by omega) (N := (n : ℝ) ^ 2) (by have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                                                  nlinarith) h1 h2 h3
  case D n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 4 ≤ n := hs'
    have h1 := val_B o1 (by omega) (n - 1)
    have h2 := legendre Nat.prime_two n
    have h3 := vm o1 (by omega) (show n ≠ 0 by omega)
    have h4 := fmul_le (q.card ^ n - 1) (∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
    have h5 : n.factorial.factorization 2 = n.factorization 2 + (n - 1).factorial.factorization 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), add_apply,
        Nat.add_sub_cancel]
    have h6 : ∀ g : ℕ, n * g = g + (n - 1) * g := fun g ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    refine L7_of hv hc (A := n) (B := n) (C := 1)
      (R := (q.card ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
      (by simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D,
          q.card_def]; ring)
        (by simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, ← q.card_def]
            rw [h6]; omega)
        fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]
    refine num_B (by omega) (N := ((n * (n - 1) : ℕ) : ℝ)) ?_ h1 h2 h3
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega) : 2 * n ≤ n * (n - 1))
  case twistedD n q =>
    obtain ⟨o1, o2⟩ := odd_card hc
    have hn : 4 ≤ n := hs'
    have h1 := val_B o1 (by omega) (n - 1)
    have h2 := legendre Nat.prime_two (n - 1)
    have h3 := vp o1 (by omega) (show n ≠ 0 by omega)
    have h4 := fmul_le (q.card ^ n + 1) (∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
    have h6 : ∀ g : ℕ, n * g = g + (n - 1) * g := fun g ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    refine L7_of hv hc (A := n) (B := n) (C := 1)
      (R := (q.card ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1))
      (by simp only [inndiagOrder, lieN, LieTypeIndex.characteristic_twistedD,
          LieTypeIndex.fieldExponent_twistedD, q.card_def]; ring)
        (by simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD,
              ← q.card_def]
            rw [h6]; omega)
        fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]
    refine num_B (by omega) (N := ((n * (n - 1) : ℕ) : ℝ)) ?_ h1 h2 h3
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega) : 2 * n ≤ n * (n - 1))
  case suzuki m => exact absurd rfl hc
  case reeF4 m => exact absurd rfl hc
  case tits => exact absurd rfl hc
  case reeG2 m =>
    have o1 : ¬ 2 ∣ 3 ^ (2 * m + 1) := fun h ↦ by
      have := Nat.prime_two.dvd_of_dvd_pow h; omega
    have o2 : 3 ≤ 3 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 3
    have h1 := val_plus_odd o1 (by omega) (show Odd 3 by decide)
    have h2 := fmul_le ((3 ^ (2 * m + 1)) ^ 3 + 1) (3 ^ (2 * m + 1) - 1)
    refine L7_of hv hc (A := 1) (B := 0) (C := 0) rfl
      (by simp only [LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_reeG2]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  all_goals
    rename_i q
    obtain ⟨o1, o2⟩ := odd_card hc
    have m3 : ∀ e, ¬ 16 ∣ e → (q.card ^ e - 1).factorization 2 ≤ (q.card - 1).factorization 2 +
        (q.card + 1).factorization 2 + 3 := fun e h ↦ vm3 o1 (by omega) h
    have p0 : ∀ e, e ≠ 0 → (q.card ^ e + 1).factorization 2 ≤ (q.card - 1).factorization 2 +
        (q.card + 1).factorization 2 := fun e h ↦ vp o1 (by omega) h
  · -- `E6`
    have k1 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 - 1)) (q.card ^ 12 - 1)
    have k2 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1)) (q.card ^ 9 - 1)
    have k3 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1)) (q.card ^ 8 - 1)
    have k4 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 - 1)) (q.card ^ 6 - 1)
    have k5 := fmul_le (q.card ^ 2 - 1) (q.card ^ 5 - 1)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 5 (by norm_num)
    have j3 := m3 6 (by norm_num)
    have j4 := m3 8 (by norm_num)
    have j5 := m3 9 (by norm_num)
    have j6 := m3 12 (by norm_num)
    refine L7_of hv hc (A := 6) (B := 18) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `E7`
    have k0 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1)) (q.card ^ 18 - 1)
    have k1 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 10 - 1) * (q.card ^ 12 - 1)) (q.card ^ 14 - 1)
    have k2 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 10 - 1)) (q.card ^ 12 - 1)
    have k3 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1)) (q.card ^ 10 - 1)
    have k4 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1)) (q.card ^ 8 - 1)
    have k5 := fmul_le (q.card ^ 2 - 1) (q.card ^ 6 - 1)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 6 (by norm_num)
    have j3 := m3 8 (by norm_num)
    have j4 := m3 10 (by norm_num)
    have j5 := m3 12 (by norm_num)
    have j6 := m3 14 (by norm_num)
    have j7 := m3 18 (by norm_num)
    refine L7_of hv hc (A := 7) (B := 21) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `E8`
    have k0 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1)) (q.card ^ 30 - 1)
    have k1 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1)) (q.card ^ 24 - 1)
    have k2 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1) * (q.card ^ 18 - 1)) (q.card ^ 20 - 1)
    have k3 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1)) (q.card ^ 18 - 1)
    have k4 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1)) (q.card ^ 14 - 1)
    have k5 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 8 - 1)) (q.card ^ 12 - 1)
    have k6 := fmul_le (q.card ^ 2 - 1) (q.card ^ 8 - 1)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 8 (by norm_num)
    have j3 := m3 12 (by norm_num)
    have j4 := m3 14 (by norm_num)
    have j5 := m3 18 (by norm_num)
    have j6 := m3 20 (by norm_num)
    have j7 := m3 24 (by norm_num)
    have j8 := m3 30 (by norm_num)
    refine L7_of hv hc (A := 8) (B := 24) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `F4`
    have k3 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1)) (q.card ^ 12 - 1)
    have k4 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 6 - 1)) (q.card ^ 8 - 1)
    have k5 := fmul_le (q.card ^ 2 - 1) (q.card ^ 6 - 1)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 6 (by norm_num)
    have j3 := m3 8 (by norm_num)
    have j5 := m3 12 (by norm_num)
    refine L7_of hv hc (A := 4) (B := 12) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `G2`
    have k5 := fmul_le (q.card ^ 2 - 1) (q.card ^ 6 - 1)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 6 (by norm_num)
    refine L7_of hv hc (A := 2) (B := 6) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.fieldExponent_G2, ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `²E6`
    have k1 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 + 1)) (q.card ^ 12 - 1)
    have k2 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1)) (q.card ^ 9 + 1)
    have k3 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1)) (q.card ^ 8 - 1)
    have k4 := fmul_le ((q.card ^ 2 - 1) * (q.card ^ 5 + 1)) (q.card ^ 6 - 1)
    have k5 := fmul_le (q.card ^ 2 - 1) (q.card ^ 5 + 1)
    have j1 := m3 2 (by norm_num)
    have j2 := p0 5 (by norm_num)
    have j3 := m3 6 (by norm_num)
    have j4 := m3 8 (by norm_num)
    have j5 := p0 9 (by norm_num)
    have j6 := m3 12 (by norm_num)
    refine L7_of hv hc (A := 6) (B := 18) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6,
            ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith
  · -- `³D4`
    have k4 := fmul_le ((q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 6 - 1)) (q.card ^ 2 - 1)
    have k5 := fmul_le (q.card ^ 8 + q.card ^ 4 + 1) (q.card ^ 6 - 1)
    have j0 : (q.card ^ 8 + q.card ^ 4 + 1).factorization 2 = 0 := fact_odd (by
      have a1 : ¬ 2 ∣ q.card ^ 8 := fun h ↦ o1 (Nat.prime_two.dvd_of_dvd_pow h)
      have a2 : ¬ 2 ∣ q.card ^ 4 := fun h ↦ o1 (Nat.prime_two.dvd_of_dvd_pow h)
      omega)
    have j1 := m3 2 (by norm_num)
    have j2 := m3 6 (by norm_num)
    refine L7_of hv hc (A := 2) (B := 6) (C := 0) (by simp only [inndiagOrder, lieN,
      LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4, q.card_def]; rfl)
      (by simp only [LieTypeIndex.characteristic_trialityD4, LieTypeIndex.fieldExponent_trialityD4,
            ← q.card_def]; omega)
      fun L b h1 h2 h3 ↦ ?_
    simp only [lieN]; norm_num; linarith

end Kourovka.Blueprint
