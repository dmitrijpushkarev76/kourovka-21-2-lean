import KourovkaLean.TrackG.EPart
import KourovkaLean.TrackD.BSmall

/-!
# TEXT E, numbers: `E_51`, `E_52`, `E_53`
-/

namespace Kourovka.Blueprint.TG

open Allowed TD
open TauCeti (LieTypeIndex PrimePower SporadicName)

/-! ### `T = A_n` -/

theorem alt_le {n c : ℕ} (hn : 5 ≤ n) (h1 : 1 < c) (o2 : c % 2 = 1) (o3 : c % 3 ≠ 0)
    (hd : c ∣ n.factorial) (hs : ∀ s : ℕ, s.Prime → s ∣ c → n ≤ s + 2) (hsq : ∀ x, c + 1 ≠ x ^ 2) :
    c ≤ n := by
  have key : ∀ s : ℕ, s.Prime → s ∣ c → s ≤ n ∧ n ≤ s + 2 ∧ s % 2 = 1 ∧ ¬ s * s ∣ c := by
    intro s hp h
    have h2 : s ≠ 2 := by rintro rfl; omega
    have h3 : s ≠ 3 := by rintro rfl; omega
    have h4 := hs s hp h
    have h5 := hp.two_le
    refine ⟨(hp.dvd_factorial).1 (h.trans hd), h4, (hp.eq_two_or_odd).resolve_left h2, fun h6 ↦ ?_⟩
    have h7 := pow_dvd_factorial (k := 2) hp ((sq s ▸ h6).trans hd)
    omega
  obtain ⟨s, hp, h⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  obtain ⟨s1, s2, s3, s4⟩ := key s hp h
  obtain ⟨c', rfl⟩ := h
  by_cases hc' : c' = 1
  · subst hc'; omega
  obtain ⟨t, tp, ht⟩ := Nat.exists_prime_and_dvd hc'
  obtain ⟨t1, t2, t3, t4⟩ := key t tp (ht.mul_left _)
  obtain ⟨c'', rfl⟩ := ht
  have hst : s ≠ t := by rintro rfl; exact s4 ⟨c'', by ring⟩
  by_cases hc'' : c'' = 1
  · subst hc''
    exfalso
    rcases Nat.lt_or_ge s t with h | h
    · obtain rfl : t = s + 2 := by omega
      exact hsq (s + 1) (by ring)
    · obtain rfl : s = t + 2 := by omega
      exact hsq (t + 1) (by ring)
  obtain ⟨w, wp, hw⟩ := Nat.exists_prime_and_dvd hc''
  obtain ⟨w1, w2, w3, w4⟩ := key w wp ((hw.mul_left _).mul_left _)
  obtain ⟨z, rfl⟩ := hw
  have h2 : s ≠ w := by rintro rfl; exact s4 ⟨t * z, by ring⟩
  have h3 : t ≠ w := by rintro rfl; exact t4 ⟨s * z, by ring⟩
  omega

theorem not_sq {m N x : ℕ} (h1 : m ^ 2 < N) (h2 : N < (m + 1) ^ 2) : N ≠ x ^ 2 := by
  rintro rfl
  have h3 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have h4 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

/-- `n! ≥ 24 x^k` if `n ≥ k + 4`, `n ≥ k + x - 1`. -/
theorem fac_big {n x k : ℕ} (h1 : k + 4 ≤ n) (h2 : k + x ≤ n + 1) : 24 * x ^ k ≤ n.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega : x ≤ j + 1) k))
    (Nat.factorial_mul_pow_le_factorial (m := j) (n := k))
  exact (show 24 = Nat.factorial 4 from rfl) ▸ Nat.factorial_le (by omega)

theorem bd_G {a : ℕ} : (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) ≤
    (a + 1) ^ 14 := by
  have h1 : a * (a + 2) ≤ (a + 1) ^ 2 := by nlinarith
  have h2 : a * (a + 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) ≤ (a + 1) ^ 6 := by
    have : (a + 1) ^ 6 = a * (a + 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) + 1 := by ring
    omega
  calc _ = (a + 1) ^ 6 * (a * (a + 2) * (a * (a + 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)))) := by ring
    _ ≤ (a + 1) ^ 6 * ((a + 1) ^ 2 * (a + 1) ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = _ := by ring

theorem e_51 : E_51 := by
  intro d hd n hn hc
  have fd : ∀ c, IsEC d c → c ∣ n.factorial := fun c h ↦
    (hc c h).1.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
  have fin : ∀ {x k : ℕ}, lieOrder d ≤ 2 * x ^ k → 24 * x ^ k ≤ n.factorial → 1 ≤ x ^ k →
      lieOrder d < n.factorial / 2 := by
    intro x k h1 h2 h3; omega
  cases d <;> simp only [InE] at hd
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have h5 := (TB4.data_G ha).2
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hm := mod_three a
    have hsq : 2 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2a
    have b1 : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    have b2 : (a + 1 + 1) ^ 2 = a ^ 2 + 4 * a + 4 := by ring
    -- `n ≥ c`
    have k1 : a % 3 ≠ 0 → a ^ 2 + 3 * a + 3 ≤ n ∨ False := fun h ↦ by
      have hec : IsEC (.G2 q) (a ^ 2 + 3 * a + 3) := .inl ⟨by omega, by rw [ha, TB4.tri_c]⟩
      exact .inl (alt_le hn (by omega) (by omega) (by omega) (fd _ hec) (hc _ hec).2 fun x ↦
        not_sq (m := a + 1) (by omega) (by omega))
    have k2 : a % 3 ≠ 1 → a ^ 2 + a + 1 ≤ n := fun h ↦ by
      have hec : IsEC (.G2 q) (a ^ 2 + a + 1) := .inr ⟨by omega, by rw [ha, TB4.tri_e]⟩
      exact alt_le hn (by omega) (by omega) (by omega) (fd _ hec) (hc _ hec).2 fun x ↦
        not_sq (m := a) (by omega) (by omega)
    rcases Nat.lt_or_ge a 3 with h3 | h3
    · obtain rfl : a = 2 := by omega
      have h13 := (k1 (by norm_num)).resolve_right id
      have h6 : Nat.factorial 13 ≤ n.factorial := Nat.factorial_le (by omega)
      have h7 : Nat.factorial 13 = 6227020800 := by decide +kernel
      rw [h5]; norm_num; omega
    · have hge : a ^ 2 + a + 1 ≤ n := by
        by_cases h : a % 3 = 1
        · have := (k1 (by omega)).resolve_right id; omega
        · exact k2 h
      have h16 : 4 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      refine fin (x := a + 1) (k := 14) (by rw [h5]; exact bd_G.trans (Nat.le_mul_of_pos_left _ two_pos))
        (fac_big (by omega) (by omega)) (Nat.one_le_pow _ _ (by omega))
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have h5 : lieOrder (.trialityD4 q) = (a + 1) ^ 12 * (((a + 1) ^ 8 + (a + 1) ^ 4 + 1) *
        ((a + 1) ^ 6 - 1) * ((a + 1) ^ 2 - 1)) := by
      rw [TB4.order_eq rfl, inndiagOrder, ha]
    obtain ⟨m2, m3⟩ := h_mod he
    have hec : IsEC (.trialityD4 q) (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) := by
      change _ = _; rw [ha, TB4.tri_h]
    have ha2 : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h2a 2
    have ha3 : 4 * a ≤ a ^ 3 := by
      calc 4 * a ≤ a ^ 2 * a := Nat.mul_le_mul_right _ ha2
        _ = _ := by ring
    have h6 := alt_le hn (by omega) m2 m3 (fd _ hec) (hc _ hec).2 fun x ↦
      not_sq (m := a ^ 2 + 2 * a) (by
        have : (a ^ 2 + 2 * a) ^ 2 = a ^ 4 + 4 * a ^ 3 + 4 * a ^ 2 := by ring
        omega) (by
        have : (a ^ 2 + 2 * a + 1) ^ 2 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
        omega)
    refine fin (x := a + 1) (k := 28) ?_ (fac_big (by omega) (by omega)) (Nat.one_le_pow _ _ (by omega))
    have h7 : (a + 1) ^ 8 + (a + 1) ^ 4 + 1 ≤ 2 * (a + 1) ^ 8 := by
      have h8 : (a + 1) ^ 8 = (a + 1) ^ 4 * (a + 1) ^ 4 := by ring
      have h9 : 3 ^ 4 ≤ (a + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      nlinarith
    rw [h5, show 2 * (a + 1) ^ 28 = (a + 1) ^ 12 * (2 * (a + 1) ^ 8 * (a + 1) ^ 6 * (a + 1) ^ 2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h7 (Nat.sub_le _ _)) (Nat.sub_le _ _))
  case reeG2 m =>
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, d2, -⟩ := data_R e1 e2
    have h5 : lieOrder (.reeG2 m) = (3 * (s + 1) ^ 2) ^ 3 * (((3 * (s + 1) ^ 2) ^ 3 + 1) *
        (3 * (s + 1) ^ 2 - 1)) := by
      rw [TB4.order_eq rfl, inndiagOrder, e1]
    have o2 : s ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hec : IsEC (.reeG2 m) (3 * s ^ 2 + 9 * s + 7) := .inl d1.symm
    have h6 := alt_le hn (by omega) (by omega) (by omega) (fd _ hec) (hc _ hec).2 fun x h ↦ by
      have := mod_three x; omega
    have e3 : 3 * (s + 1) ^ 2 = 3 * s ^ 2 + 6 * s + 3 := by ring
    refine fin (x := 3 * (s + 1) ^ 2) (k := 7) ?_ (fac_big (by omega) (by omega))
      (Nat.one_le_pow _ _ (by omega))
    rw [h5]
    generalize 3 * (s + 1) ^ 2 = x at e3 ⊢
    have : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [show 2 * x ^ 7 = x ^ 3 * (2 * x ^ 3 * x) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.sub_le _ _))

/-! ### `T` sporadic -/

/-- the order of `S` as a function of `q` -/
def ordG (x : ℕ) : ℕ := x ^ 6 * ((x ^ 2 - 1) * (x ^ 6 - 1))
def ordD (x : ℕ) : ℕ := x ^ 12 * ((x ^ 8 + x ^ 4 + 1) * (x ^ 6 - 1) * (x ^ 2 - 1))
def ordR (x : ℕ) : ℕ := x ^ 3 * ((x ^ 3 + 1) * (x - 1))

set_option maxRecDepth 100000 in
theorem chk_G (s : SporadicName) : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
    71], ∀ f ∈ [1, 2, 3], ∀ k ∈ [1, 2], ordG (p ^ f) ≠ sporadicOrder s * k := by
  cases s <;> decide +kernel

set_option maxRecDepth 100000 in
theorem chk_D (s : SporadicName) : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
    71], ∀ k ∈ [1, 2], ordD p ≠ sporadicOrder s * k := by
  cases s <;> decide +kernel

set_option maxRecDepth 100000 in
theorem chk_R (s : SporadicName) : ∀ m ∈ [1, 2, 3], ∀ k ∈ [1, 2],
    ordR (3 ^ (2 * m + 1)) ≠ sporadicOrder s * k := by
  cases s <;> decide +kernel

theorem spor_bd {p e k : ℕ} {s : SporadicName} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hk : k ∣ 2) (h : p ^ e ∣ sporadicOrder s * k) :
    p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 71] ∧ e < 21 := by
  have h1 : p ^ e ∣ sporadicOrder s := by
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _ ?_) h
    exact Nat.Coprime.coprime_dvd_right hk ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h4 := spor_prime hp ((dvd_pow_self p (by omega)).trans (h1.trans (spor_dvd s)))
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢
    omega
  · by_contra h6
    have h7 : p ^ 21 ∣ sporM := (pow_dvd_pow p (by omega)).trans (h1.trans (spor_dvd s))
    exact (by decide +kernel : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67,
      71], p ≠ 2 → ¬ p ^ 21 ∣ sporM) _ h4 hp2 h7

/-- `|S| = q^M …`, with the numbers. -/
theorem e_data {d : LieTypeIndex} (hd : InE d) :
    (∃ q, d = .G2 q ∧ q.p ≠ 2 ∧ lieOrder d = ordG (q.p ^ q.exponent)) ∨
    (∃ q, d = .trialityD4 q ∧ q.p ≠ 2 ∧ lieOrder d = ordD (q.p ^ q.exponent)) ∨
    ∃ m, d = .reeG2 m ∧ 1 ≤ m ∧ lieOrder d = ordR (3 ^ (2 * m + 1)) := by
  cases d <;> simp only [InE] at hd
  case G2 q => exact .inl ⟨q, rfl, hd, by rw [← q.card_def]; exact TB4.order_eq rfl⟩
  case trialityD4 q => exact .inr (.inl ⟨q, rfl, hd, by rw [← q.card_def]; exact TB4.order_eq rfl⟩)
  case reeG2 m => exact .inr (.inr ⟨m, rfl, hd, TB4.order_eq rfl⟩)

theorem e_pdvd {d : LieTypeIndex} (hd : InE d) : ∃ e, 6 ≤ e ∧ d.characteristic ^ e ∣ lieOrder d := by
  obtain ⟨hst, ht, hc⟩ := e_standard hd
  obtain ⟨m, h, -⟩ := order_form d hst
  refine ⟨_, ?_, h ▸ dvd_mul_right _ _⟩
  cases d <;> simp only [InE] at hd <;> simp only [LieTypeIndex.fieldExponent_G2,
    LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_reeG2, lieN]
  case G2 q => have := q.exponent_pos; omega
  case trialityD4 q => have := q.exponent_pos; omega
  case reeG2 m => omega

theorem e_52 : E_52 := by
  intro d hd
  refine ⟨fun s k hk h ↦ ?_, fun k hk h ↦ ?_⟩
  · have hk2 : k ∣ 2 := hk.trans (by cases s <;> decide)
    have hk' : k ∈ [1, 2] := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hk2 with h | h <;> simp [h]
    rcases e_data hd with ⟨q, -, hq, h1⟩ | ⟨q, -, hq, h1⟩ | ⟨m, -, hm, h1⟩
    · have hf := q.exponent_pos
      obtain ⟨h2, h3⟩ := spor_bd (e := q.exponent * 6) q.prime_p hq (by omega) hk2 (by
        rw [← h, h1, ordG, ← pow_mul]; exact dvd_mul_right _ _)
      refine chk_G s _ h2 q.exponent ?_ k hk' (h1.symm.trans h)
      have : q.exponent < 4 := by omega
      interval_cases q.exponent <;> simp
    · have hf := q.exponent_pos
      obtain ⟨h2, h3⟩ := spor_bd (e := q.exponent * 12) q.prime_p hq (by omega) hk2 (by
        rw [← h, h1, ordD, ← pow_mul]; exact dvd_mul_right _ _)
      have h4 : q.exponent = 1 := by omega
      rw [h4, pow_one] at h1
      exact chk_D s _ h2 k hk' (h1.symm.trans h)
    · obtain ⟨-, h3⟩ := spor_bd (e := (2 * m + 1) * 3) Nat.prime_three (by norm_num) (by omega) hk2 (by
        rw [← h, h1, ordR, ← pow_mul]; exact dvd_mul_right _ _)
      refine chk_R s m ?_ k hk' (h1.symm.trans h)
      have : m < 4 := by omega
      interval_cases m <;> simp
  · obtain ⟨e, he, hdv⟩ := e_pdvd hd
    obtain ⟨-, -, hc⟩ := e_standard hd
    have hp := d.characteristic_prime
    generalize d.characteristic = p at hdv hc hp
    have h1 : lieOrder .tits * lieOut .tits = 35942400 := by
      simp [lieOrder, inndiagOrder, diagNumber, lieOut, fieldNumber, graphNumber]
    have h2 : p ^ 6 ∣ 35942400 := by
      rw [← h1]
      exact ((pow_dvd_pow p he).trans hdv).trans (h ▸ Nat.mul_dvd_mul_left _ hk)
    have h3 : p < 19 := by
      by_contra h4
      have h5 := (Nat.pow_le_pow_left (Nat.not_lt.1 h4) 6).trans (Nat.le_of_dvd (by norm_num) h2)
      norm_num at h5
    have := hp.two_le
    interval_cases p <;> first | exact hc rfl | (norm_num at h2; done) | exact absurd hp (by norm_num)

/-! ### `T` of Lie type in characteristic `r ≠ p` -/

/-- The field and graph parts of `|Out T|`. -/
theorem fg_le (d : LieTypeIndex) (hd : d.InStandardRange) (ht : d ≠ .tits) :
    fieldNumber d * graphNumber d ≤ d.fieldExponent * lieN d := by
  have h0 := d.fieldExponent_pos
  have key : ∀ {x N : ℕ}, fieldNumber d * graphNumber d = d.fieldExponent * x → x ≤ N →
      fieldNumber d * graphNumber d ≤ d.fieldExponent * N := fun h1 h2 ↦
    h1 ▸ Nat.mul_le_mul_left _ h2
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d <;> (try simp only at hd) <;> simp only [fieldNumber, graphNumber, lieN] at key ⊢ <;>
    try simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, LieTypeIndex.fieldExponent_D,
      LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_E7,
      LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
      LieTypeIndex.fieldExponent_twistedE6, LieTypeIndex.fieldExponent_trialityD4,
      LieTypeIndex.fieldExponent_suzuki, LieTypeIndex.fieldExponent_reeG2,
      LieTypeIndex.fieldExponent_reeF4] at key ⊢
  case A n q =>
    refine key rfl ?_
    split_ifs with h
    · subst h; norm_num
    · have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  case twistedA n q =>
    refine key (x := 2) (by ring) ?_
    have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  case B n q =>
    refine key rfl ?_
    have : 2 * 1 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]; split_ifs <;> omega
  case C n q =>
    refine key rfl ?_
    exact Nat.one_le_pow _ _ (by omega)
  case D n q =>
    refine key rfl ?_
    have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    split_ifs <;> omega
  case twistedD n q =>
    refine key (x := 2) (by ring) ?_
    have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  case F4 q => refine key rfl ?_; split_ifs <;> norm_num
  case G2 q => refine key rfl ?_; split_ifs <;> norm_num
  case twistedE6 q => exact key (x := 2) (by ring) (by norm_num)
  case trialityD4 q => exact key (x := 3) (by ring) (by norm_num)
  case tits => exact absurd rfl ht
  all_goals exact key rfl (by norm_num)

/-- `|Aut T| < X³ log₂ X` with `X = |T|_r`. -/
theorem aut_lt (d : LieTypeIndex) (hd : d.InStandardRange) (ht : d ≠ .tits) :
    ∃ L, rPart d.characteristic (lieOrder d) = d.characteristic ^ L ∧
      lieOrder d * lieOut d < (d.characteristic ^ L) ^ 3 * L := by
  refine ⟨d.fieldExponent * lieN d, TD.rPart_char d hd, ?_⟩
  have h1 := inndiag_lt_cube d hd ht
  rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← pow_mul,
    show d.fieldExponent * (3 * lieN d) = d.fieldExponent * lieN d * 3 by ring, pow_mul] at h1
  have h2 := fg_le d hd ht
  have h3 : 0 < fieldNumber d * graphNumber d := by
    have := lieOut_pos d
    rw [lieOut, mul_assoc] at this
    exact Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at this; omega
  calc lieOrder d * lieOut d = inndiagOrder d * (fieldNumber d * graphNumber d) := by
        rw [lieOut, ← order_mul_diag d hd]; ring
    _ < _ := Nat.mul_lt_mul_of_lt_of_le h1 h2 (by omega)

theorem two_exp (a : ℕ) (h : 2 ≤ a) : 2 * (a + 2) ≤ 2 ^ (a + 1) := by
  induction a, h using Nat.le_induction with
  | base => norm_num
  | succ a h ih => rw [pow_succ]; omega

theorem e_53 : E_53 := by
  intro d d' hd hd' hch k hk h
  obtain ⟨hst, -, hc⟩ := e_standard hd
  by_cases ht : d' = .tits
  · subst ht; exact (e_52 d hd).2 k hk h
  obtain ⟨L, h1, h2⟩ := aut_lt d' hd' ht
  have hr := d'.characteristic_prime
  have hS0 := order_pos d hst
  have h3 : lieOrder d < (d'.characteristic ^ L) ^ 3 * L := by
    refine lt_of_le_of_lt ?_ h2
    rw [h]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (lieOut_pos _) hk)
  have h4 : d'.characteristic ^ L ≤ eBeta d := by
    rw [← h1]
    exact (rPart_mono hr hS0.ne' (h ▸ dvd_mul_right _ _)).trans (e_5 d hd _ hr hch)
  have h5 : 2 ^ L ≤ d'.characteristic ^ L := Nat.pow_le_pow_left hr.two_le L
  generalize d'.characteristic ^ L = X at h3 h4 h5
  have h6 : L < X := Nat.lt_two_pow_self.trans_le h5
  -- `X³ L ≤ β⁴`
  have h7 : X ^ 3 * L ≤ eBeta d ^ 4 := by
    calc X ^ 3 * L ≤ eBeta d ^ 3 * eBeta d := Nat.mul_le_mul (Nat.pow_le_pow_left h4 3) (by omega)
      _ = _ := by ring
  cases d <;> simp only [InE] at hd <;> simp only [eBeta] at h4 h7
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    rw [(TB4.data_G ha).2] at h3
    rw [ha, show a + 1 + 1 = a + 2 by ring] at h4
    have g1 : L ≤ 2 * (a + 1) := by
      refine (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 ((h5.trans h4).trans ?_)
      calc 4 * (a + 2) ^ 2 = (2 * (a + 2)) ^ 2 := by ring
        _ ≤ (2 ^ (a + 1)) ^ 2 := Nat.pow_le_pow_left (two_exp a h2a) 2
        _ = _ := by rw [← pow_mul]; congr 1; ring
    have g2 : X ^ 3 * L ≤ (4 * (a + 2) ^ 2) ^ 3 * (2 * (a + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h4 3) g1
    have g3 : 81 * (a + 2) ^ 4 ≤ 256 * (a + 1) ^ 4 := by
      calc 81 * (a + 2) ^ 4 = (3 * (a + 2)) ^ 4 := by ring
        _ ≤ (4 * (a + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = _ := by ring
    have g4 : 3 ^ 5 * 2 ^ 2 ≤ (a + 1) ^ 5 * a ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_left h2a 2)
    have g5 : 128 * (a + 2) ^ 4 ≤ (a + 1) ^ 5 * a ^ 2 * (a + 1) ^ 4 := by
      have := Nat.mul_le_mul_right ((a + 1) ^ 4) g4
      omega
    have g6 : (a + 1) ^ 4 ≤ (a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1) := by
      have : (a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1) = (a + 1) ^ 4 + (a + 1) ^ 2 + 1 := by ring
      omega
    have g7 : (4 * (a + 2) ^ 2) ^ 3 * (2 * (a + 1)) ≤
        (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * ((a ^ 2 + 3 * a + 3) * (a ^ 2 + a + 1)) := by
      calc _ = (a + 2) ^ 2 * (a + 1) * (128 * (a + 2) ^ 4) := by ring
        _ ≤ (a + 2) ^ 2 * (a + 1) * ((a + 1) ^ 5 * a ^ 2 * (a + 1) ^ 4) := Nat.mul_le_mul_left _ g5
        _ = (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * (a + 1) ^ 4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ g6
    omega
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    rw [(TB4.data_D ha).2] at h3
    rw [ha, TB4.tri_c] at h7
    have g1 : 9 * (a ^ 2 + 3 * a + 3) ≤ 13 * (a + 1) ^ 2 := by nlinarith
    have g2 := Nat.pow_le_pow_left g1 8
    rw [mul_pow, mul_pow, ← pow_mul] at g2
    have g3 : 3 ^ 6 ≤ (a + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have g4 : (a ^ 2 + 3 * a + 3) ^ 8 ≤ (a + 1) ^ 22 := by
      have : (a + 1) ^ 22 = (a + 1) ^ 6 * (a + 1) ^ 16 := by ring
      have k3 : 729 * (a + 1) ^ 16 ≤ (a + 1) ^ 6 * (a + 1) ^ 16 := Nat.mul_le_mul_right ((a + 1) ^ 16) g3
      norm_num at g2
      omega
    have k1 : a + 1 ≤ a * (a + 2) := by nlinarith
    have k2 : (a + 1) ^ 2 ≤ a ^ 2 + 3 * a + 3 := by nlinarith
    have k3 : a + 1 ≤ a ^ 2 + a + 1 := by omega
    have k4 : (a + 1) ^ 2 ≤ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 := by nlinarith [sq_nonneg a]
    have g5 : (a + 1) ^ 22 ≤ (a + 1) ^ 12 * ((a ^ 2 * (a + 2) ^ 2) *
        ((a ^ 2 + 3 * a + 3) ^ 2 * (a ^ 2 + a + 1) ^ 2)) * (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) := by
      calc _ = (a + 1) ^ 12 * ((a + 1) ^ 2 * (((a + 1) ^ 2) ^ 2 * (a + 1) ^ 2)) * (a + 1) ^ 2 := by ring
        _ ≤ _ := by
          rw [← mul_pow a (a + 2) 2]
          gcongr
    have : ((a ^ 2 + 3 * a + 3) ^ 2) ^ 4 = (a ^ 2 + 3 * a + 3) ^ 8 := by ring
    omega
  case reeG2 m =>
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, -, -⟩ := data_R e1 e2
    have h8 : lieOrder (.reeG2 m) = (3 * (s + 1) ^ 2) ^ 3 * (((3 * (s + 1) ^ 2) ^ 3 + 1) *
        (3 * (s + 1) ^ 2 - 1)) := by
      rw [TB4.order_eq rfl, inndiagOrder, e1]
    rw [d1] at h7
    rw [h8] at h3
    have g1 : 3 * s ^ 2 + 9 * s + 7 ≤ 2 * (3 * (s + 1) ^ 2) := by nlinarith
    have g2 : 27 ≤ 3 * (s + 1) ^ 2 := by nlinarith
    generalize 3 * (s + 1) ^ 2 = x at h3 g1 g2
    have g3 := Nat.pow_le_pow_left g1 4
    have g4 : x ^ 3 * ((x ^ 3 + 1) * 1) ≤ x ^ 3 * ((x ^ 3 + 1) * (x - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have g5 : (2 * x) ^ 4 ≤ x ^ 3 * ((x ^ 3 + 1) * 1) := by
      have : 27 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left g2 2
      calc (2 * x) ^ 4 = 16 * x ^ 4 := by ring
        _ ≤ x ^ 2 * x ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ x ^ 2 * x ^ 4 + x ^ 3 := Nat.le_add_right _ _
        _ = _ := by ring
    omega

end Kourovka.Blueprint.TG
