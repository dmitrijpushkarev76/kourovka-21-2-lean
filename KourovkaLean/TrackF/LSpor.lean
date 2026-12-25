import KourovkaLean.TrackF.LClass
import KourovkaLean.TrackF.LSiii
import KourovkaLean.TrackD.Common

/-!
# TEXT L, section 5: `T` is not sporadic; Prop. 6.2
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex SporadicName)

namespace TF

/-- The primes up to 71. -/
def pl20 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71}

/-- `U_{2L}`, for one sporadic order. -/
def spU (s : SporadicName) (L : ℕ) : ℕ :=
  ∏ x ∈ pl20.filter (fun x ↦ x % (2 * L) = 1), Nat.gcd (sporadicOrder s) (x ^ 6)

theorem sp_primes (s : SporadicName) : sporadicOrder s ∣ (∏ x ∈ pl20, x) ^ 50 := by
  cases s <;> decide +kernel

theorem sp_exp (s : SporadicName) : ∀ x ∈ pl20, 11 ≤ x → ¬ x ^ 7 ∣ sporadicOrder s := by
  cases s <;> decide +kernel

theorem pl20_prime : ∀ x ∈ pl20, x.Prime := by
  intro x hx
  simp only [pl20, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem sp_mem {s : SporadicName} {x : ℕ} (hx : x.Prime) (h : x ∣ sporadicOrder s) : x ∈ pl20 := by
  have h1 := hx.dvd_of_dvd_pow (h.trans (sp_primes s))
  obtain ⟨y, hy, h2⟩ := (hx.prime.dvd_finsetProd_iff _).1 h1
  rwa [(Nat.prime_dvd_prime_iff_eq hx (pl20_prime y hy)).1 h2]

theorem sp_ne_zero (s : SporadicName) : sporadicOrder s ≠ 0 := by cases s <;> decide +kernel

theorem sp_big (s : SporadicName) : ∀ L ∈ Icc 8 35,
    (L % 2 = 0 → 200 * L * spU s L < 56 * 3 ^ (2 * L).totient) ∧
    (L % 2 = 1 → 20000 * L * L * spU s L < 3136 * 3 ^ (2 * L.totient)) := by
  cases s <;> decide +kernel

theorem sp_four (s : SporadicName) : (∀ q ∈ Icc 3 9, q % 2 = 1 →
    (q ^ 8 - 1) / (q ^ 4 - 1) ∣ spU s 4 * 8 → q = 3 ∧ s = .M) ∧ spU s 4 ≤ 697 := by
  cases s <;> decide +kernel

theorem sp_six (s : SporadicName) : (∀ q ∈ Icc 3 14, q % 2 = 1 →
    ¬ (q ^ 12 - 1) / (q ^ 6 - 1) / ((q ^ 4 - 1) / (q ^ 2 - 1)) ∣ spU s 6 * 12) ∧
      spU s 6 ≤ 2197 := by
  cases s <;> decide +kernel

theorem sp_seven (s : SporadicName) : ¬ (3 ^ 7 - 1) / (3 - 1) ∣ spU s 7 * 7 ∧ spU s 7 ≤ 2059 := by
  cases s <;> decide +kernel

theorem sp_five (s : SporadicName) : (∀ q ∈ Icc 3 15, q % 2 = 1 →
    (q ^ 5 - 1) / (q - 1) ∣ spU s 5 * 5 →
      ¬ (q ^ 10 - 1) / (q ^ 5 - 1) / (q + 1) ∣ spU s 5 * 10) ∧ spU s 5 ≤ 10919161 := by
  cases s <;> decide +kernel

theorem phi_prime_val {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    (q ^ p - 1) / (q - 1) = Phi p q := by
  have h := prod_Phi (k := p) hq hp.pos
  have h1 := prod_Phi (k := 1) hq one_pos
  rw [Nat.divisors_one, prod_singleton, pow_one] at h1
  rw [hp.divisors, prod_pair hp.one_lt.ne, h1] at h
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

theorem phi_eight_val {q : ℕ} (hq : 2 ≤ q) : (q ^ 8 - 1) / (q ^ 4 - 1) = Phi 8 q := by
  have h := prod_Phi (k := 8) hq (by norm_num)
  have h1 := prod_Phi (k := 4) hq (by norm_num)
  rw [show Nat.divisors 8 = insert 8 (Nat.divisors 4) by decide, prod_insert (by decide), h1] at h
  rw [← h, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_pow (by norm_num) (by omega)))]

theorem phi_ten_val {q : ℕ} (hq : 2 ≤ q) : (q ^ 10 - 1) / (q ^ 5 - 1) / (q + 1) = Phi 10 q := by
  have h := prod_Phi (k := 10) hq (by norm_num)
  have h1 := prod_Phi (k := 5) hq (by norm_num)
  have h2 := prod_Phi (k := 2) hq (by norm_num)
  have h3 := prod_Phi (k := 1) hq one_pos
  rw [Nat.divisors_one, prod_singleton, pow_one] at h3
  rw [show Nat.divisors 2 = {2, 1} by decide, prod_pair (by norm_num), h3] at h2
  have h4 : Phi 2 q = q + 1 := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (h2.trans ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [show (1 + m) ^ 2 = 1 + (m ^ 2 + 2 * m) by ring, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]; ring
  rw [show Nat.divisors 10 = insert 10 (insert 2 (Nat.divisors 5)) by decide,
    prod_insert (by decide), prod_insert (by decide), h1, h4] at h
  rw [← h, ← mul_assoc, Nat.mul_div_cancel _
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by norm_num) (by omega))), Nat.mul_div_cancel _ (by omega)]

theorem phi_twelve_val {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 12 - 1) / (q ^ 6 - 1) / ((q ^ 4 - 1) / (q ^ 2 - 1)) = Phi 12 q := by
  have h := prod_Phi (k := 12) hq (by norm_num)
  have h1 := prod_Phi (k := 6) hq (by norm_num)
  have h2 := prod_Phi (k := 4) hq (by norm_num)
  have h3 := prod_Phi (k := 2) hq (by norm_num)
  have pos : ∀ i, i ≠ 0 → 0 < q ^ i - 1 := fun i hi ↦
    Nat.sub_pos_of_lt (Nat.one_lt_pow hi (by omega))
  rw [show Nat.divisors 4 = insert 4 (Nat.divisors 2) by decide, prod_insert (by decide), h3] at h2
  rw [show Nat.divisors 12 = insert 12 (insert 4 (Nat.divisors 6)) by decide,
    prod_insert (by decide), prod_insert (by decide), h1] at h
  rw [← h2, Nat.mul_div_cancel _ (pos 2 (by norm_num)), ← h, ← mul_assoc,
    Nat.mul_div_cancel _ (pos 6 (by norm_num)), Nat.mul_div_cancel _ (Phi_pos hq (by norm_num))]

theorem phi_dvd_class {q k U : ℕ} (hq : 3 ≤ q) (ho : Odd q) (hk : 3 ≤ k) (h : classPart k q ∣ U) :
    Phi k q ∣ U * k := by
  obtain ⟨-, ⟨g, g1, -, g3⟩, -⟩ := l_31 q k hq ho hk
  change Phi k q = _ at g3
  rw [g3]; exact mul_dvd_mul h g1

theorem phi_le_class {q k : ℕ} (hq : 3 ≤ q) (ho : Odd q) (hk : 3 ≤ k) :
    Phi k q ≤ k * classPart k q := (l_31 q k hq ho hk).2.2.1

theorem three_big (t : ℕ) (ht : 6 ≤ t) : 200 * t ^ 2 < 56 * 3 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ 3]; nlinarith

theorem spU_pos (s : SporadicName) (L : ℕ) : 0 < spU s L :=
  prod_pos fun x _ ↦ Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (sp_ne_zero s))

theorem monster_big :
    (3 : ℕ) ^ 4 ^ 2 * ∏ i ∈ Icc 1 4, (3 ^ (2 * i) - 1) < sporadicOrder .M * 2 := by
  decide +kernel

/-- Section 5, the numbers. -/
theorem sp_core {s : SporadicName} {L q : ℕ} (hq : 3 ≤ q) (ho : Odd q) (hL : 4 ≤ L)
    (hA : classPart (2 * L) q ∣ spU s L)
    (hB : Odd L → classPart L q * classPart (2 * L) q ∣ spU s L) : L = 4 ∧ q = 3 ∧ s = .M := by
  have ho2 : q % 2 = 1 := Nat.odd_iff.1 ho
  have hU := spU_pos s L
  have a1 := phi_dvd_class hq ho (by omega) hA
  have a2 := low_nat hq (by omega : 1 ≤ 2 * L)
  have a3 := Nat.le_of_dvd (Nat.mul_pos hU (by omega)) a1
  have b1 : Odd L → Phi L q ∣ spU s L * L := fun h ↦
    phi_dvd_class hq ho (by omega) ((dvd_mul_right _ _).trans (hB h))
  have b2 := low_nat hq (by omega : 1 ≤ L)
  have b3 : Odd L → 3136 * q ^ (2 * L.totient) ≤ 20000 * L * L * spU s L := fun h ↦ by
    have c1 := Nat.le_of_dvd hU (hB h)
    have c2 := Nat.mul_le_mul (phi_le_class hq ho (by omega : 3 ≤ L))
      (phi_le_class hq ho (by omega : 3 ≤ 2 * L))
    have c3 := Nat.mul_le_mul b2 a2
    have c4 : (2 * L).totient = L.totient := by
      rw [Nat.totient_mul (Nat.coprime_two_left.2 h)]; simp
    rw [c4] at c3
    calc 3136 * q ^ (2 * L.totient) = 56 * q ^ L.totient * (56 * q ^ L.totient) := by
          rw [two_mul, pow_add]; ring
      _ ≤ 100 * Phi L q * (100 * Phi (2 * L) q) := c3
      _ = 10000 * (Phi L q * Phi (2 * L) q) := by ring
      _ ≤ 10000 * (L * classPart L q * (2 * L * classPart (2 * L) q)) := Nat.mul_le_mul_left _ c2
      _ = 20000 * L * L * (classPart L q * classPart (2 * L) q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ c1
  have h3 : ∀ t, 3 ^ t ≤ q ^ t := fun t ↦ Nat.pow_le_pow_left hq t
  rcases Nat.lt_or_ge L 36 with h36 | h36
  · rcases Nat.lt_or_ge L 8 with h8 | h8
    · interval_cases L
      · -- 4
        obtain ⟨c1, c2⟩ := sp_four s
        have hqb : q ≤ 9 := by
          by_contra h
          have := Nat.pow_le_pow_left (show 10 ≤ q by omega) 4
          rw [show Nat.totient (2 * 4) = 4 by decide] at a2
          omega
        obtain ⟨h1, h2⟩ := c1 q (mem_Icc.2 ⟨hq, hqb⟩) ho2 (by
          rw [phi_eight_val (by omega)]; exact a1)
        exact ⟨rfl, h1, h2⟩
      · -- 5
        exfalso
        obtain ⟨c1, c2⟩ := sp_five s
        have b4 := b3 (by decide)
        rw [show Nat.totient 5 = 4 by decide] at b4
        have hqb : q ≤ 15 := by
          by_contra h
          have := Nat.pow_le_pow_left (show 16 ≤ q by omega) (2 * 4)
          omega
        refine c1 q (mem_Icc.2 ⟨hq, hqb⟩) ho2 ?_ ?_
        · rw [phi_prime_val (by norm_num) (by omega)]; exact b1 (by decide)
        · rw [phi_ten_val (by omega)]; exact a1
      · -- 6
        exfalso
        obtain ⟨c1, c2⟩ := sp_six s
        have hqb : q ≤ 14 := by
          by_contra h
          have := Nat.pow_le_pow_left (show 15 ≤ q by omega) 4
          rw [show Nat.totient (2 * 6) = 4 by decide] at a2
          omega
        refine c1 q (mem_Icc.2 ⟨hq, hqb⟩) ho2 ?_
        rw [phi_twelve_val (by omega)]; exact a1
      · -- 7
        exfalso
        obtain ⟨c1, c2⟩ := sp_seven s
        have b4 := b3 (by decide)
        rw [show Nat.totient 7 = 6 by decide] at b4
        have hqb : q = 3 := by
          by_contra h
          have := Nat.pow_le_pow_left (show 5 ≤ q by omega) (2 * 6)
          omega
        subst hqb
        refine c1 ?_
        rw [phi_prime_val (by norm_num) (by omega)]; exact b1 (by decide)
    · exfalso
      obtain ⟨c1, c2⟩ := sp_big s L (mem_Icc.2 ⟨h8, by omega⟩)
      rcases Nat.even_or_odd L with he | he
      · have d1 := c1 (Nat.even_iff.1 he)
        have d2 := h3 (2 * L).totient
        have : 100 * (spU s L * (2 * L)) = 200 * L * spU s L := by ring
        omega
      · have d1 := c2 (Nat.odd_iff.1 he)
        have d2 := h3 (2 * L.totient)
        have := b3 he
        omega
  · exfalso
    have hU1 : spU s L = 1 := by
      rw [spU, filter_eq_empty_iff.2, prod_empty]
      intro x hx
      have h1 : ∀ x ∈ pl20, 2 ≤ x ∧ x ≤ 71 := by decide
      obtain ⟨h2, h4⟩ := h1 x hx
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hU1, one_mul] at a3
    have h1 := le_two_totient_sq (2 * L)
    have h2 : 6 ≤ (2 * L).totient := by
      by_contra h
      have := Nat.pow_le_pow_left (show (2 * L).totient ≤ 5 by omega) 2
      omega
    have h4 := three_big _ h2
    have h5 := h3 (2 * L).totient
    omega

end TF

open TF

theorem l_51_num : L_51_num := by
  intro F d n s h hcl hle
  obtain ⟨hR, -, -⟩ := TrackE.fam_facts h
  obtain ⟨hq3, hodd⟩ := fam_q h
  have hL := hR.L_ge
  set L := Item4.L F n with hLd
  set q := d.fieldOrder with hqd
  -- the part of the class `k ∈ {2L, L}`
  have key : ∀ k, k ∈ Item4.J F n → (∀ x, HasClass d k x → rPart x (sporadicOrder s) =
      rPart x (lieOrder d)) → (∀ x : ℕ, x.Prime → 5 ≤ x → k ∣ x - 1 → 2 * L ∣ x - 1) →
      ∀ x ∈ (cycAt k q).primeFactors.filter (fun x ↦ orderOf (q : ZMod x) = k),
        x ∈ pl20.filter (fun x ↦ x % (2 * L) = 1) ∧
          x ^ (cycAt k q).factorization x ∣ Nat.gcd (sporadicOrder s) (x ^ 6) := by
    intro k hk hr h2 x hx
    have hk3 := ((i_15 F _ _ n hR).2.2 k hk).1
    obtain ⟨hxp, hxo⟩ := (mem_classSet (by omega) (by omega)).1 hx
    obtain ⟨v1, v2⟩ := class_val h hk hxp hxo
    have hi := idx_eq h x
    have hx5 := (Item4.index_facts hR hxp (by rw [hi, hxo]; omega)).2.1
    have hr' := hr x ⟨hxp, by rw [hi, hxo]⟩
    have hv : (sporadicOrder s).factorization x = (cycAt k q).factorization x := by
      rw [show (cycAt k q).factorization x = (lieOrder d).factorization x from v1.symm]
      exact Nat.pow_right_injective hxp.two_le hr'
    have hxN : x ∣ sporadicOrder s := (hxp.dvd_iff_one_le_factorization (sp_ne_zero s)).2 (by
      rw [hv]; exact v2)
    have hmem := sp_mem hxp hxN
    haveI := Fact.mk hxp
    have hkx : k ∣ x - 1 := by
      rw [← hxo]
      refine ZMod.orderOf_dvd_card_sub_one fun h0 ↦ ?_
      rw [h0, orderOf_zero] at hxo; omega
    have hx5' : 5 ≤ x := by
      by_contra h
      have : x = 4 := by omega
      rw [this] at hxp; exact absurd hxp (by norm_num)
    have h2L := h2 x hxp hx5' hkx
    have hx2 := Nat.le_of_dvd (by omega) h2L
    refine ⟨mem_filter.2 ⟨hmem, ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := h2L
      rw [show x = 1 + 2 * L * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · refine Nat.dvd_gcd (by rw [← hv]; exact Nat.ordProj_dvd _ _) (pow_dvd_pow x ?_)
      rw [← hv]
      by_contra h7
      have h8 : 11 ≤ x := by
        by_contra h9
        have h10 : x = 9 ∨ x = 10 := by omega
        rcases h10 with rfl | rfl <;> exact absurd hxp (by norm_num)
      exact sp_exp s x hmem h8 ((hxp.pow_dvd_iff_le_factorization (sp_ne_zero s)).2 (by omega))
  have k1 := key (2 * L) (Item4.two_L_mem hR) (fun x hx ↦ hcl x (.inl hx)) (fun _ _ _ h ↦ h)
  have k2 := fun ho : Odd L ↦ key L (Item4.L_mem hR ho) (fun x hx ↦ hcl x (.inr ⟨ho, hx⟩))
    (fun x hx hx5 h ↦ (Nat.coprime_two_left.2 ho).mul_dvd_of_dvd_of_dvd
      ((hx.odd_of_ne_two (by omega)).tsub_odd odd_one).two_dvd h)
  have kA : classPart (2 * L) q ∣ spU s L := by
    rw [classPart, spU]
    refine (prod_dvd_prod_of_dvd _ _ fun x hx ↦ (k1 x hx).2).trans ?_
    exact prod_dvd_prod_of_subset _ _ _ fun x hx ↦ (k1 x hx).1
  have kB : Odd L → classPart L q * classPart (2 * L) q ∣ spU s L := by
    intro hLo
    have k2' := k2 hLo
    have d1 : classPart L q ∣ ∏ x ∈ (cycAt L q).primeFactors.filter
        (fun x ↦ orderOf (q : ZMod x) = L), Nat.gcd (sporadicOrder s) (x ^ 6) :=
      prod_dvd_prod_of_dvd _ _ fun x hx ↦ (k2' x hx).2
    have d2 : classPart (2 * L) q ∣ ∏ x ∈ (cycAt (2 * L) q).primeFactors.filter
        (fun x ↦ orderOf (q : ZMod x) = 2 * L), Nat.gcd (sporadicOrder s) (x ^ 6) :=
      prod_dvd_prod_of_dvd _ _ fun x hx ↦ (k1 x hx).2
    refine (mul_dvd_mul d1 d2).trans ?_
    rw [spU, ← prod_union (disjoint_left.2 fun x h1 h2 ↦ ?_)]
    · exact prod_dvd_prod_of_subset _ _ _ fun x hx ↦ (mem_union.1 hx).elim
        (fun h ↦ (k2' x h).1) fun h ↦ (k1 x h).1
    · have e1 := (mem_filter.1 h1).2
      have e2 := (mem_filter.1 h2).2
      omega
  obtain ⟨h1, h2, h3⟩ := sp_core (s := s) hq3 hodd hL.2.2 kA kB
  · -- the Monster
    subst h3
    have ho := TrackE.fam_order h
    cases F with
    | BC =>
      have hn : n = 4 := h1
      subst hn
      have ho' : lieOrder d * 2 = q ^ 4 ^ 2 * ∏ i ∈ Icc 1 4, (q ^ (2 * i) - 1) := ho
      rw [h2] at ho'
      have h6 := Nat.mul_le_mul_right 2 hle
      rw [ho'] at h6
      exact lt_irrefl _ (h6.trans_lt monster_big)
    | Dplus =>
      have h5 : n - 1 = 4 := h1
      have h6 : Even n := hR.n_range.2
      rw [Nat.even_iff] at h6; omega

theorem l_51 : L_51 := by
  intro hO hS hF hA F d n G _ hP s ⟨hsc, hsi, _⟩
  haveI := d.finite
  haveI := p0_finite hP
  have hGS := p0_card hO hP
  obtain ⟨hT, -⟩ := i_34 hO hS hF hA F d n G hP
  obtain ⟨hfam, hG, hp⟩ := hP
  obtain ⟨hR, -, -⟩ := TrackE.fam_facts hfam
  have hL := hR.L_ge
  obtain ⟨k, hk, hko⟩ := TD.index_gen (TD.nonabSimple_soc hT) (MulEquiv.refl _)
  rw [hsi] at hko
  rw [hsc] at hk
  have hk2 : k ≤ 2 := by
    have : sporadicOut s ∣ 2 := by cases s <;> decide
    exact Nat.le_of_dvd two_pos (hko.trans this)
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hk.trans (mul_zero _))
  have hdiv : sporadicOrder s ∣ lieOrder d.val := by
    rw [← hGS, hk, mul_assoc]; exact dvd_mul_right _ _
  refine l_51_num F d.val n s hfam (fun x hx ↦ ?_) (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fam_order_ne hfam)) hdiv)
  have hx1 : x.Prime := hx.elim (·.1) (·.2.1)
  have hxK : ¬ x ∣ Nat.card (Kourovka.solvableRadical G) :=
    textI_31_real hO hS F d n hfam G hG hp x hx1 (hx.elim (fun h ↦ .inl h.2)
      fun h ↦ .inr (.inl ⟨h.1, h.2.2⟩))
  have hx3 := (Item4.index_facts hR hx1 (by
    rcases hx with h | h
    · rw [h.2]; omega
    · rw [h.2.2]; omega)).2.1
  have hK0 : Nat.card (Kourovka.solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  rw [rPart, rPart, ← hGS, hk, Nat.factorization_mul (mul_ne_zero (sp_ne_zero s) hk0) hK0,
    Nat.factorization_mul (sp_ne_zero s) hk0, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hxK, Nat.factorization_eq_zero_of_not_dvd (n := k)
      (fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega), add_zero, add_zero]

theorem l_62 : L_62 := by
  intro hO hS hOu hF hA F d n G _ hP ⟨d', ⟨e⟩⟩ hle
  haveI := d.finite
  haveI := p0_finite hP
  obtain ⟨hT, -⟩ := i_34 hO hS hF hA F d n G hP
  obtain ⟨k, hk, hko⟩ := iii_index hO hS hOu (Rbar G) hT d' ⟨e⟩
  have hcT : Nat.card (Soc G) = lieOrder d'.val := by rw [← hO d']; exact Nat.card_congr e.toEquiv
  have h61 := (l_61 hO hS F d n hP.1 G hP.2.1).2
  set X := X0 F d.val.fieldExponent n with hX
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by rw [hX, X0]; omega)
  have hlX : 0 < Real.logb 2 X := Real.logb_pos one_lt_two hX1
  rw [hcT] at hle
  have hT0 : (0 : ℝ) < lieOrder d'.val := by rw [← hcT]; exact_mod_cast Nat.card_pos
  have h1 : (k : ℝ) ≤ 12 * Real.logb 2 (lieOrder d'.val) := by
    refine le_trans ?_ (lS_iii d'.val d'.property.1).1
    exact_mod_cast Nat.le_of_dvd (lieOut_pos _) hko
  have h2 : Real.logb 2 (lieOrder d'.val) ≤ (2 * Real.logb 2 X + 1) * Real.logb 2 X := by
    refine (Real.logb_le_logb_of_le one_lt_two hT0 hle).trans (le_of_eq ?_)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
  calc (classProd F n d.val.fieldOrder : ℝ) ≤ Nat.card (Rbar G) := by exact_mod_cast h61
    _ = lieOrder d'.val * k := by rw [hk]; push_cast; ring
    _ ≤ (X : ℝ) ^ (2 * Real.logb 2 X + 1) * (12 * ((2 * Real.logb 2 X + 1) * Real.logb 2 X)) := by
      refine mul_le_mul hle (h1.trans (by linarith)) (by positivity) (by positivity)
    _ = OmegaX X := by rw [OmegaX]; ring

end Kourovka.Blueprint
