import KourovkaLean.TrackE.ClFinal
import KourovkaLean.Item4.TextI

/-!
# TEXT I, section 1, for the groups of Statement M: `I_coverage`, `I_11`, `I_15`, `I_16`
-/

namespace Kourovka.Blueprint

open Finset Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem i_coverage : I_coverage := by
  rintro ⟨d, hv⟩ h
  have hr := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  dsimp only at h ⊢
  cases d with
  | B n q =>
    simp only [part] at h
    split_ifs at h with h1 h2 h3 h4 h5
    have hn : 2 ≤ n := by
      have := hr; simp at this; omega
    exact ⟨.BC, n, by omega, q, h1, .inr rfl⟩
  | C n q =>
    simp only [part] at h
    split_ifs at h with h1
    have hn : 3 ≤ n ∧ q.p ≠ 2 := by
      have := hr; simp at this
      refine ⟨by omega, ?_⟩
      intro h2; simp_all
    exact ⟨.BC, n, by omega, q, hn.2, .inl rfl⟩
  | D n q =>
    simp only [part] at h
    split_ifs at h with h1 h2 h3 h4
    have hn : 4 ≤ n := by have := hr; simp at this; omega
    have he := Nat.not_odd_iff_even.1 h4
    refine ⟨.Dplus, n, ?_, he, q, h1, rfl⟩
    obtain ⟨k, hk⟩ := he; omega
  | A n q => simp only [part] at h; split_ifs at h
  | twistedA n q => simp only [part] at h; split_ifs at h
  | twistedD n q => simp only [part] at h; split_ifs at h
  | E6 q => simp only [part] at h; split_ifs at h
  | twistedE6 q => simp only [part] at h; split_ifs at h
  | E7 q => simp only [part] at h; split_ifs at h
  | E8 q => simp only [part] at h; split_ifs at h
  | F4 q => simp only [part] at h; split_ifs at h
  | G2 q => simp only [part] at h; split_ifs at h
  | trialityD4 q => simp only [part] at h; split_ifs at h
  | suzuki m => simp only [part] at h; cases h
  | reeG2 m => simp only [part] at h; cases h
  | reeF4 m => simp only [part] at h; cases h
  | tits => simp only [part] at h; cases h

namespace TrackE

/-- The parameters of a group of Statement M. -/
theorem fam_facts {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    Item4.Range F d.characteristic d.fieldExponent n ∧
      d.fieldOrder = d.characteristic ^ d.fieldExponent ∧ Odd d.fieldOrder := by
  have hodd : ∀ q : PrimePower, q.p ≠ 2 → Odd q.card := fun q hq ↦ by
    rw [PrimePower.card_def]; exact (q.prime_p.odd_of_ne_two hq).pow
  cases F with
  | BC =>
    obtain ⟨hn, q, hq, rfl | rfl⟩ := h <;>
      exact ⟨⟨q.prime_p, hq, q.exponent_pos, hn⟩, PrimePower.card_def q, hodd q hq⟩
  | Dplus =>
    obtain ⟨hn, he, q, hq, rfl⟩ := h
    exact ⟨⟨q.prime_p, hq, q.exponent_pos, hn, he⟩, PrimePower.card_def q, hodd q hq⟩

theorem sq_mod_eight {q : ℕ} (h : Odd q) : 8 ∣ q ^ 2 - 1 := by
  have h1 : q ^ 2 % 8 = 1 := by
    have : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by obtain ⟨k, hk⟩ := h; omega
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  omega

/-- (1.1), the orders. -/
theorem fam_order {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) :
    match F with
    | .BC => lieOrder d * 2 = d.fieldOrder ^ n ^ 2 * ∏ i ∈ Icc 1 n, (d.fieldOrder ^ (2 * i) - 1)
    | .Dplus => lieOrder d * 4 = d.fieldOrder ^ (n * (n - 1)) * (d.fieldOrder ^ n - 1) *
        ∏ i ∈ Icc 1 (n - 1), (d.fieldOrder ^ (2 * i) - 1) := by
  obtain ⟨-, -, hodd⟩ := fam_facts h
  cases F with
  | BC =>
    have key : ∀ q : PrimePower, Odd q.card → 4 ≤ n → Nat.gcd 2 (q.card - 1) = 2 ∧
        2 ∣ q.card ^ n ^ 2 * ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1) := by
      intro q hq hn
      have h2 : 2 ∣ q.card - 1 := by obtain ⟨k, hk⟩ := hq; omega
      refine ⟨Nat.gcd_eq_left h2, ?_⟩
      have h1 : q.card ^ (2 * 1) - 1 ∣ ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1) :=
        dvd_prod_of_mem _ (mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [mul_one] at h1
      exact (((by norm_num : 2 ∣ 8).trans (sq_mod_eight hq)).trans h1).mul_left _
    obtain ⟨hn, q, hq, rfl | rfl⟩ := h
    all_goals
      obtain ⟨k1, k2⟩ := key q hodd hn
      change _ / Nat.gcd 2 (q.card - 1) * 2 = q.card ^ n ^ 2 * _
      rw [k1]; exact Nat.div_mul_cancel k2
  | Dplus =>
    obtain ⟨hn, he, q, hq, rfl⟩ := h
    have hodd' : Odd q.card := hodd
    have h4 : 4 ∣ q.card ^ n - 1 := by
      obtain ⟨k, hk⟩ := he
      have h1 : q.card ^ 2 - 1 ∣ q.card ^ n - 1 := by
        rw [hk, ← two_mul, pow_mul]
        simpa using Nat.sub_dvd_pow_sub_pow (q.card ^ 2) 1 k
      exact ((by norm_num : 4 ∣ 8).trans (sq_mod_eight hodd')).trans h1
    change _ / Nat.gcd 4 (q.card ^ n - 1) * 4 = q.card ^ (n * (n - 1)) * (q.card ^ n - 1) * _
    rw [Nat.gcd_eq_left h4]
    exact Nat.div_mul_cancel ((h4.mul_left _).mul_right _)

theorem eta_lcm (k : ℕ) : Nat.lcm 2 k = 2 * Item4.eta k := by
  rw [Item4.eta]
  split_ifs with h
  · exact Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 h)
  · have := (Nat.not_odd_iff_even.1 h).two_dvd
    rw [Nat.lcm_eq_right this]; omega

theorem J_iff {F : Item4.Family} {n k : ℕ} :
    k ∈ Item4.J F n ↔ n < 2 * Item4.eta k ∧ Item4.eta k ≤ Item4.L F n := Iff.rfl

/-- A prime of class `k` divides `q^(2i) - 1`, `i ≤ n`, only for `i = eta(k)`. -/
theorem eta_unique {n k i : ℕ} (hk : n < 2 * Item4.eta k) (hi : 1 ≤ i) (hin : i ≤ n) (h : k ∣ 2 * i) :
    i = Item4.eta k := by
  have h1 : Item4.eta k ∣ i := by
    have h2 : 2 * Item4.eta k ∣ 2 * i := by
      rw [← eta_lcm]; exact Nat.lcm_dvd (dvd_mul_right _ _) h
    exact Nat.dvd_of_mul_dvd_mul_left two_pos h2
  obtain ⟨c, hc⟩ := h1
  have h0 : c ≠ 0 := by rintro rfl; omega
  have h2 : c = 1 := by
    by_contra h2
    have : Item4.eta k * 2 ≤ Item4.eta k * c := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [hc, h2, mul_one]

theorem rPart_mul {r a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : rPart r (a * b) = rPart r a * rPart r b := by
  rw [rPart, rPart, rPart, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

theorem rPart_one {r a : ℕ} (h : ¬ r ∣ a) : rPart r a = 1 := by
  rw [rPart, Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

end TrackE

open TrackE

theorem i_11 : I_11 := by
  intro F d n h r hr hrp hrd
  obtain ⟨hR, hq, -⟩ := fam_facts h
  haveI := Fact.mk hr
  have hp0 := hR.prime.pos
  have hf := hR.f_pos
  have hL := hR.L_ge
  have hrq : ¬ r ∣ d.fieldOrder := fun h1 ↦ by
    rw [hq] at h1
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hR.prime).1 (hr.dvd_of_dvd_pow h1))
  have key : ∀ j, 1 ≤ j → j ≤ 2 * Item4.L F n → r ∣ d.fieldOrder ^ j - 1 →
      orderOf (d.characteristic : ZMod r) ≤ 2 * Item4.L F n * d.fieldExponent := by
    intro j hj hjL h1
    rw [hq, ← pow_mul, Item4.dvd_pow_sub_one hp0] at h1
    refine (Nat.le_of_dvd (Nat.mul_pos hf hj) h1).trans ?_
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hjL
  have ho := fam_order h
  cases F with
  | BC =>
    have h1 : r ∣ d.fieldOrder ^ n ^ 2 * ∏ i ∈ Icc 1 n, (d.fieldOrder ^ (2 * i) - 1) := by
      rw [← ho]; exact hrd.mul_right 2
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · exact absurd (hr.dvd_of_dvd_pow h1) hrq
    obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h1
    rw [mem_Icc] at hi
    exact key (2 * i) (by omega) (Nat.mul_le_mul_left 2 hi.2) h2
  | Dplus =>
    have h1 : r ∣ d.fieldOrder ^ (n * (n - 1)) * (d.fieldOrder ^ n - 1) *
        ∏ i ∈ Icc 1 (n - 1), (d.fieldOrder ^ (2 * i) - 1) := by
      rw [← ho]; exact hrd.mul_right 4
    have hn := hR.n_ge
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · rcases hr.dvd_mul.1 h1 with h1 | h1
      · exact absurd (hr.dvd_of_dvd_pow h1) hrq
      · exact key n (by omega) (by change n ≤ 2 * (n - 1); omega) h1
    obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h1
    rw [mem_Icc] at hi
    exact key (2 * i) (by omega) (Nat.mul_le_mul_left 2 hi.2) h2

theorem i_15 : I_15 := by
  intro F p f n hR
  have hn := hR.n_ge
  have hL := hR.L_ge
  have hev : ∀ m, Item4.eta (2 * m) = m := fun m ↦ by
    rw [Item4.eta, if_neg (by rw [Nat.not_odd_iff_even]; exact even_two_mul m)]; omega
  have hfin : (Item4.J F n).Finite := by
    refine (Set.finite_Iic (2 * Item4.L F n + 1)).subset fun k hk ↦ ?_
    have h1 := (J_iff.1 hk).2
    rw [Set.mem_Iic]
    rw [Item4.eta] at h1
    split_ifs at h1 <;> omega
  have card3 : ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Set ℕ) ⊆ Item4.J F n →
      3 ≤ (Item4.J F n).ncard := by
    intro a b c hab hac hbc hs
    have h1 := Set.ncard_le_ncard hs hfin
    rwa [Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h1
  have h3 : ∀ k ∈ Item4.J F n, 3 ≤ k ∧
      ∃ x : ℕ, x.Prime ∧ orderOf (p : ZMod x) = k * f ∧ Item4.index p f x = k := by
    intro k hk
    have h1 := (J_iff.1 hk).1
    have hk3 : 3 ≤ k := by
      rw [Item4.eta] at h1
      split_ifs at h1 <;> omega
    obtain ⟨x, hx, hx1, hx2, -⟩ := Item4.exists_class hR hk3
    exact ⟨hk3, x, hx, hx2, hx1⟩
  cases F with
  | BC =>
    have hs : ({2 * n, 2 * n - 2, if n = 4 then 3 else 2 * n - 4} : Set ℕ) ⊆ Item4.J .BC n := by
      rintro k (rfl | rfl | hk)
      · rw [J_iff, hev]; exact ⟨by omega, le_rfl⟩
      · rw [J_iff, show 2 * n - 2 = 2 * (n - 1) by omega, hev]
        exact ⟨by omega, by change n - 1 ≤ n; omega⟩
      · rw [Set.mem_singleton_iff] at hk
        rw [hk, J_iff]
        split_ifs with h4
        · subst h4
          exact ⟨by decide, by decide⟩
        · rw [show 2 * n - 4 = 2 * (n - 2) by omega, hev]
          exact ⟨by omega, by change n - 2 ≤ n; omega⟩
    refine ⟨hs, card3 _ _ _ (by omega) ?_ ?_ hs, h3⟩ <;> split_ifs <;> omega
  | Dplus =>
    obtain ⟨h6, he⟩ := hR.n_range
    have hs : ({2 * n - 2, 2 * n - 4, n - 1} : Set ℕ) ⊆ Item4.J .Dplus n := by
      rintro k (rfl | rfl | hk)
      · rw [J_iff, show 2 * n - 2 = 2 * (n - 1) by omega, hev]
        exact ⟨by omega, le_rfl⟩
      · rw [J_iff, show 2 * n - 4 = 2 * (n - 2) by omega, hev]
        exact ⟨by omega, by change n - 2 ≤ n - 1; omega⟩
      · rw [Set.mem_singleton_iff] at hk
        have ho : Odd (n - 1) := by obtain ⟨m, hm⟩ := he; exact ⟨m - 1, by omega⟩
        rw [hk, J_iff, Item4.eta, if_pos ho]
        exact ⟨by omega, le_rfl⟩
    exact ⟨hs, card3 _ _ _ (by omega) (by omega) (by omega) hs, h3⟩

theorem i_16 : I_16 := by
  intro F d n h r hr hk
  obtain ⟨hR, hq, -⟩ := fam_facts h
  haveI := Fact.mk hr
  have hn := hR.n_ge
  have hL := hR.L_ge
  rw [Item4.index, ← hq] at hk ⊢
  set k := orderOf ((d.fieldOrder : ℕ) : ZMod r) with hkd
  obtain ⟨hk1, hk2⟩ := J_iff.1 hk
  dsimp only
  set eta := Item4.eta k with heta
  have hk3 : 3 ≤ k := by
    rw [heta, Item4.eta] at hk1
    split_ifs at hk1 <;> omega
  have hr2 : r ≠ 2 := ne_two (q := d.fieldOrder) (show 2 ≤ n by omega)
    (show n < Nat.lcm 2 k by rw [eta_lcm]; exact hk1)
  have hq0 : ((d.fieldOrder : ℕ) : ZMod r) ≠ 0 := by
    intro h0; rw [hkd, h0, orderOf_zero] at hk3; omega
  have hrq : ¬ r ∣ d.fieldOrder := fun h1 ↦ hq0 ((ZMod.natCast_eq_zero_iff _ _).2 h1)
  have hqpos : 0 < d.fieldOrder := Nat.pos_of_ne_zero fun h0 ↦ hq0 (by rw [h0]; simp)
  have hq2 : 2 ≤ d.fieldOrder := by
    rw [hq]; exact hR.prime.two_le.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hR.f_pos) _)
  have hne : ∀ j, 1 ≤ j → d.fieldOrder ^ j - 1 ≠ 0 := fun j hj ↦ by
    have := Nat.one_lt_pow (n := j) (by omega) hq2; omega
  have hdvd : ∀ j, r ∣ d.fieldOrder ^ j - 1 ↔ k ∣ j := fun j ↦ Item4.dvd_pow_sub_one hqpos j
  have he1 : 1 ≤ eta := by omega
  -- the product
  have hprod : ∀ m, eta ≤ m → m ≤ n → rPart r (∏ i ∈ Icc 1 m, (d.fieldOrder ^ (2 * i) - 1)) =
      rPart r (d.fieldOrder ^ (2 * eta) - 1) := by
    intro m hm hmn
    have hmem : eta ∈ Icc 1 m := mem_Icc.2 ⟨he1, hm⟩
    have h0 : ∏ i ∈ (Icc 1 m).erase eta, (d.fieldOrder ^ (2 * i) - 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi ↦ hne _ (by
        have := mem_Icc.1 (mem_of_mem_erase hi); omega)
    have h5 : rPart r (∏ i ∈ (Icc 1 m).erase eta, (d.fieldOrder ^ (2 * i) - 1)) = 1 := by
      refine rPart_one fun h1 ↦ ?_
      obtain ⟨i, hi, h2⟩ := (hr.prime.dvd_finsetProd_iff _).1 h1
      have h3 := mem_Icc.1 (mem_of_mem_erase hi)
      exact ne_of_mem_erase hi (eta_unique hk1 h3.1 (h3.2.trans hmn) ((hdvd _).1 h2))
    rw [← mul_prod_erase _ _ hmem, rPart_mul (hne _ (by omega)) h0, h5, mul_one]
  have hP0 : ∀ m, ∏ i ∈ Icc 1 m, (d.fieldOrder ^ (2 * i) - 1) ≠ 0 := fun m ↦
    prod_ne_zero_iff.2 fun i hi ↦ hne _ (by have := mem_Icc.1 hi; omega)
  have hqp : ∀ j, rPart r (d.fieldOrder ^ j) = 1 := fun j ↦
    rPart_one fun h1 ↦ hrq (hr.dvd_of_dvd_pow h1)
  have hr2' : ¬ r ∣ 2 := fun h1 ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h1)
  have hr4' : ¬ r ∣ 4 := fun h1 ↦ hr2' (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h1))
  have h1 : rPart r (lieOrder d) = rPart r (d.fieldOrder ^ (2 * eta) - 1) := by
    have ho := fam_order h
    cases F with
    | BC =>
      have ho' : lieOrder d * 2 = d.fieldOrder ^ n ^ 2 * ∏ i ∈ Icc 1 n, (d.fieldOrder ^ (2 * i) - 1) := ho
      have hl0 : lieOrder d ≠ 0 := by
        intro h0; rw [h0, zero_mul] at ho'
        exact mul_ne_zero (pow_ne_zero _ hqpos.ne') (hP0 n) ho'.symm
      have h2 := congrArg (rPart r) ho'
      rw [rPart_mul hl0 two_ne_zero, rPart_one hr2', mul_one,
        rPart_mul (pow_ne_zero _ hqpos.ne') (hP0 n), hqp, one_mul, hprod n hk2 le_rfl] at h2
      exact h2
    | Dplus =>
      have ho' : lieOrder d * 4 = d.fieldOrder ^ (n * (n - 1)) * (d.fieldOrder ^ n - 1) *
        ∏ i ∈ Icc 1 (n - 1), (d.fieldOrder ^ (2 * i) - 1) := ho
      have hn0 : d.fieldOrder ^ n - 1 ≠ 0 := hne n (by omega)
      have hq0' := pow_ne_zero (n * (n - 1)) hqpos.ne'
      have hl0 : lieOrder d ≠ 0 := by
        intro h0; rw [h0, zero_mul] at ho'
        exact mul_ne_zero (mul_ne_zero hq0' hn0) (hP0 _) ho'.symm
      have hkn : ¬ r ∣ d.fieldOrder ^ n - 1 := by
        rw [hdvd]
        intro h2
        have h3 := eta_unique hk1 (by omega) le_rfl (h2.mul_left 2)
        have h4 : eta ≤ n - 1 := hk2
        omega
      have h2 := congrArg (rPart r) ho'
      rw [rPart_mul hl0 four_ne_zero, rPart_one hr4', mul_one,
        rPart_mul (mul_ne_zero hq0' hn0) (hP0 _), rPart_mul hq0' hn0, hqp, rPart_one hkn, one_mul,
        one_mul, hprod (n - 1) hk2 (by omega)] at h2
      exact h2
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsq : d.fieldOrder ^ (2 * eta) - 1 = (d.fieldOrder ^ eta + 1) * (d.fieldOrder ^ eta - 1) := by
    rw [mul_comm 2, pow_mul]
    simpa using Nat.sq_sub_sq (d.fieldOrder ^ eta) 1
  have hm0 := hne eta he1
  rw [hsq, rPart_mul (by omega) hm0]
  by_cases h2 : r ∣ d.fieldOrder ^ eta - 1
  · rw [rPart_one, one_mul]
    · exact (Nat.ordProj_le r hm0).trans (by omega)
    · intro h3
      apply hr2'
      have := Nat.dvd_sub h3 h2
      rwa [show d.fieldOrder ^ eta + 1 - (d.fieldOrder ^ eta - 1) = 2 by omega] at this
  · rw [rPart_one h2, mul_one]
    exact Nat.ordProj_le r (by omega)

end Kourovka.Blueprint
