import KourovkaLean.TrackA.AltIsolated
import KourovkaLean.TrackA.AltLieNumbers

/-!
# Vol. II, Part II, section II.2: Lemma 2.2, automorphisms of order `p`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

/-- `p ≥ 5` divides `d` only for `PSL_m(q)`, `PSU_m(q)`, `p ∣ m`; then `p` divides the order. -/
theorem dvd_of_dvd_diagNumber {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (d : LieTypeIndex)
    (h : p ∣ diagNumber d) :
    (∃ n q, (d = .A n q ∨ d = .twistedA n q) ∧ p ∣ n + 1) ∧ p ∣ lieOrder d := by
  have small : ∀ {a b : ℕ}, 0 < a → a < 5 → p ∣ Nat.gcd a b → False := fun h0 h1 h2 ↦ by
    have := Nat.le_of_dvd h0 (h2.trans (Nat.gcd_dvd_left _ _)); omega
  have core : ∀ {N x R g : ℕ}, x ^ 2 ∣ R → g ∣ x → p ∣ x → 0 < g → p ∣ N * R / g := by
    rintro N x R g ⟨k, rfl⟩ ⟨m, hm⟩ hpx hg
    refine hpx.trans ⟨N * m * k, ?_⟩
    refine Nat.div_eq_of_eq_mul_right hg ?_
    calc N * (x ^ 2 * k) = N * (x * x * k) := by ring
      _ = N * (g * m * x * k) := by rw [← hm]
      _ = _ := by ring
  cases d with
  | A n q =>
    have h1 : p ∣ n + 1 := h.trans (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ q.card - 1 := h.trans (Nat.gcd_dvd_right _ _)
    have hn := Nat.le_of_dvd (by omega) h1
    refine ⟨⟨n, q, .inl rfl, h1⟩, ?_⟩
    refine core (x := q.card - 1) ?_ (Nat.gcd_dvd_right _ _) h2 (Nat.gcd_pos_of_pos_left _ (by omega))
    have hs : ({2, 3} : Finset ℕ) ⊆ Icc 2 (n + 1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
    refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset _ _ (fun i ↦ q.card ^ i - 1) hs)
    rw [prod_pair (by norm_num), pow_two]
    exact mul_dvd_mul (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 2)
      (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 3)
  | twistedA n q =>
    have h1 : p ∣ n + 1 := h.trans (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ q.card + 1 := h.trans (Nat.gcd_dvd_right _ _)
    have hn := Nat.le_of_dvd (by omega) h1
    refine ⟨⟨n, q, .inr rfl, h1⟩, ?_⟩
    refine core (x := q.card + 1) ?_ (Nat.gcd_dvd_right _ _) h2 (Nat.gcd_pos_of_pos_left _ (by omega))
    have hs : ({2, 3} : Finset ℕ) ⊆ Icc 2 (n + 1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
    refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset _ _ (twistedFactor q.card) hs)
    rw [prod_pair (by norm_num), pow_two]
    have a2 : twistedFactor q.card 2 = q.card ^ 2 - 1 := by simp [twistedFactor]
    have a3 : twistedFactor q.card 3 = q.card ^ 3 + 1 := by
      simp [twistedFactor, show ¬ Even 3 by decide]
    rw [a2, a3]
    exact mul_dvd_mul ⟨q.card - 1, by simpa using Nat.sq_sub_sq q.card 1⟩
      (by simpa using Odd.nat_add_dvd_pow_add_pow q.card 1 (show Odd 3 by decide))
  | B n q | C n q | E7 q => exact (small (by norm_num) (by norm_num) h).elim
  | D n q | twistedD n q => exact (small (by norm_num) (by norm_num) h).elim
  | E6 q | twistedE6 q => exact (small (by norm_num) (by norm_num) h).elim
  | _ => exact absurd (Nat.dvd_one.1 h) hp.ne_one

theorem dvd_fieldExponent {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (d : LieTypeIndex)
    (h : p ∣ fieldNumber d) : p ∣ d.fieldExponent := by
  have small : ∀ {a b : ℕ}, 0 < a → a < 5 → p ∣ a * b → p ∣ b := fun h0 h1 h2 ↦
    (hp.dvd_mul.1 h2).resolve_left fun h3 ↦ by have := Nat.le_of_dvd h0 h3; omega
  cases d <;> simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
    LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, LieTypeIndex.fieldExponent_D,
    LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_E6,
    LieTypeIndex.fieldExponent_twistedE6, LieTypeIndex.fieldExponent_E7,
    LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
    LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
    LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
    LieTypeIndex.fieldExponent_tits, fieldNumber] at h ⊢ <;>
  first
    | exact h
    | exact small (by norm_num) (by norm_num) h

/-- A prime `p ≥ 5` that divides `|Out U|`, `U` simple: `U` is of Lie type and `p` divides `d` or
`a`. -/
theorem out_prime (hC : Ext_CFSG) (hOu : Ext_Out) {U : Type} [Group U] (hU : NonabSimple U) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (h : p ∣ (Inn U).index) :
    ∃ d : ValidLieTypeIndex, Nonempty (U ≃* d.Group) ∧
      (p ∣ diagNumber d.val ∨ p ∣ d.val.fieldExponent) := by
  haveI := hU.1
  haveI := hU.2.1
  have small : ∀ {a : ℕ}, 0 < a → a < 5 → ¬ p ∣ a := fun h0 h1 h2 ↦ by
    have := Nat.le_of_dvd h0 h2; omega
  rcases hC U with ⟨hc, -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hU.2.2
    exact absurd ((IsCyclic.commGroup (α := U)).mul_comm a b) hab
  · rw [index_Inn_congr e, hOu.2 m hm] at h
    exfalso
    split_ifs at h
    · exact small (by norm_num) (by norm_num) h
    · exact small (by norm_num) (by norm_num) h
  · refine ⟨d, ⟨e⟩, ?_⟩
    obtain ⟨D, E, -, -, hID, hDE, -, h1, -, h2, h3⟩ := hOu.1 d
    rw [index_Inn_congr e, ← relIndex_mul_index hID, ← relIndex_mul_index hDE, h1, h2, h3,
      hp.dvd_mul, hp.dvd_mul] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (dvd_fieldExponent hp h5 _ h)
    · exfalso
      have hg : graphNumber d.val ∈ ({1, 2, 6} : Finset ℕ) := by
        cases d.val <;> simp only [graphNumber] <;> (try split_ifs) <;> decide
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with hg | hg | hg <;> rw [hg] at h
      · exact small (by norm_num) (by norm_num) h
      · exact small (by norm_num) (by norm_num) h
      · rcases hp.dvd_mul.1 (show p ∣ 2 * 3 from h) with h | h
        · exact small (by norm_num) (by norm_num) h
        · exact small (by norm_num) (by norm_num) h
  · rw [hs.2.1] at h
    exfalso
    have hg : sporadicOut s = 1 ∨ sporadicOut s = 2 := by cases s <;> simp [sporadicOut]
    rcases hg with hg | hg <;> rw [hg] at h
    · exact small (by norm_num) (by norm_num) h
    · exact small (by norm_num) (by norm_num) h

theorem finite_mulAut {U : Type*} [Group U] [Finite U] : Finite (MulAut U) :=
  Finite.of_injective (fun f : MulAut U ↦ (f : U → U)) DFunLike.coe_injective

/-- An automorphism of prime order `p ∤ |U|` gives `p ∣ |Out U|`. -/
theorem dvd_index_Inn {U : Type} [Group U] [Finite U] {p : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ Nat.card U) (φ : MulAut U) (h : orderOf φ = p) : p ∣ (Inn U).index := by
  haveI := finite_mulAut (U := U)
  have h1 : p ∣ Nat.card (MulAut U) := h ▸ orderOf_dvd_natCard φ
  rw [← (Inn U).card_mul_index] at h1
  refine (hp.dvd_mul.1 h1).resolve_left fun h2 ↦ hd (h2.trans ?_)
  exact card_range_dvd (MulAut.conj : U →* MulAut U)

theorem fieldExponent_pos (d : LieTypeIndex) : 0 < d.fieldExponent := by
  rcases Nat.eq_zero_or_pos d.fieldExponent with h | h
  · exfalso
    cases d <;> simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, LieTypeIndex.fieldExponent_D,
      LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_E6,
      LieTypeIndex.fieldExponent_twistedE6, LieTypeIndex.fieldExponent_E7,
      LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4,
      LieTypeIndex.fieldExponent_G2, LieTypeIndex.fieldExponent_trialityD4,
      LieTypeIndex.fieldExponent_suzuki, LieTypeIndex.fieldExponent_reeG2,
      LieTypeIndex.fieldExponent_reeF4, LieTypeIndex.fieldExponent_tits] at h <;>
    first
      | omega
      | exact (PrimePower.exponent_pos _).ne' h
  · exact h

theorem lieN_pos (d : LieTypeIndex) (hd : d.Valid) : 0 < lieN d := by
  rcases Nat.eq_zero_or_pos (lieN d) with h | h
  · exfalso
    have hs := hd.1
    rw [LieTypeIndex.inStandardRange_iff] at hs
    cases d with
    | A m q | twistedA m q =>
      have : 1 * 2 ≤ m * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      simp only [lieN] at h; omega
    | B m q | C m q =>
      have : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [lieN] at h; omega
    | D m q | twistedD m q =>
      have : 4 * 3 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
      simp only [lieN] at h; omega
    | _ => simp [lieN] at h
  · exact h

/-- The case `p ∣ a` of 2.2. -/
theorem no_field (d : LieTypeIndex) (hd : d.Valid) {n p : ℕ} (hn : 7 ≤ n) (hp : p ∈ PSet n)
    (hdv : lieOrder d ∣ n.factorial / 2) (hpa : p ∣ d.fieldExponent) : False := by
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  obtain ⟨-, hN, hle⟩ := alt_2_1 d hd
  have h1 := (hle n (by omega) hdv).1
  have hr := d.characteristic_prime
  have ha := fieldExponent_pos d
  have hap := Nat.le_of_dvd ha hpa
  have hN0 := lieN_pos d hd
  have hr2 : d.characteristic = 2 := by
    by_contra h
    have h2 : 2 ≤ d.characteristic - 1 := by have := hr.two_le; omega
    have h3 : 2 * (p * 1) ≤ (d.characteristic - 1) * (d.fieldExponent * lieN d) :=
      Nat.mul_le_mul h2 (Nat.mul_le_mul hap hN0)
    omega
  have h2 := (hle n (by omega) hdv).2 hr2
  have hN1 : lieN d = 1 := by
    by_contra h
    have h3 : p * 2 ≤ d.fieldExponent * lieN d := Nat.mul_le_mul hap (by omega)
    omega
  obtain ⟨q, rfl⟩ := hN.1 hN1
  rw [hN1, mul_one] at h2
  simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.characteristic_A] at *
  have hqe : q.exponent = p := by
    obtain ⟨k, hk⟩ := hpa
    have : k < 2 := by
      by_contra h
      have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    interval_cases k <;> omega
  have hq : q.card = 2 ^ p := by rw [q.card_def, hr2, hqe]
  -- a prime divisor `s` of `2^p - 1` is `1 mod 2p`
  have h4 : 4 ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show 2 ^ p - 1 ≠ 1 by omega)
  haveI : Fact s.Prime := ⟨hs⟩
  haveI : Fact p.Prime := ⟨p1⟩
  have hs2 : s ≠ 2 := by
    rintro rfl
    have h5 : 2 ∣ 2 ^ p := dvd_pow_self 2 p1.ne_zero
    omega
  have hord : orderOf (2 : ZMod s) = p := by
    apply orderOf_eq_prime
    · have h5 : ((2 ^ p - 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hsd
      rw [Nat.cast_sub (by omega)] at h5
      push_cast at h5
      exact sub_eq_zero.1 h5
    · intro h5
      have h6 : ((1 : ℕ) : ZMod s) = 0 := by
        push_cast
        calc (1 : ZMod s) = 2 - 1 := by ring
          _ = 0 := by rw [h5]; ring
      exact hs.one_lt.ne' (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 h6))
  have hps : p ∣ s - 1 := by
    rw [← hord]
    refine ZMod.orderOf_dvd_card_sub_one ?_
    intro h5
    rw [h5, orderOf_zero] at hord
    exact p1.ne_zero hord.symm
  have hsn : n < s := by
    obtain ⟨k, hk⟩ := hps
    have hsodd := hs.odd_of_ne_two hs2
    have hpodd := p1.odd_of_ne_two (by omega)
    have h2s := hs.two_le
    have : 2 ≤ k := by
      by_contra h
      have : k < 2 := by omega
      interval_cases k
      · omega
      · obtain ⟨a, ha⟩ := hsodd
        obtain ⟨b, hb⟩ := hpodd
        omega
    have : p * 2 ≤ p * k := Nat.mul_le_mul_left p this
    omega
  have hsT : s ∣ lieOrder (.A 1 q) := by
    have hg : Nat.gcd 2 (2 ^ p - 1) = 1 := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
      have : 2 ∣ 2 ^ p := dvd_pow_self 2 p1.ne_zero
      omega
    simp only [lieOrder, inndiagOrder, diagNumber, hq, show 1 + 1 = 2 from rfl, hg, Nat.div_one,
      Icc_self, prod_singleton]
    refine (hsd.trans ?_).mul_left _
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ p) 1 2
  have h6 : s ∣ n.factorial :=
    (hsT.trans hdv).trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
  have := hs.dvd_factorial.1 h6
  omega

/-- 2.2 for one simple group. -/
theorem simple_no_aut (hC : Ext_CFSG) (hO : Ext_Orders) (hOu : Ext_Out) {n p : ℕ} (hn : 7 ≤ n)
    (hp : p ∈ PSet n) {U : Type} [Group U] (hU : NonabSimple U)
    (hdv : Nat.card U ∣ n.factorial / 2) (hpU : ¬ p ∣ Nat.card U) (φ : MulAut U) :
    orderOf φ ≠ p := by
  intro h
  haveI := hU.1
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  have p5 : 5 ≤ p := by
    by_contra h5
    have : p = 4 := by omega
    subst this
    norm_num at p1
  obtain ⟨d, ⟨e⟩, h1⟩ := out_prime hC hOu hU p1 p5 (dvd_index_Inn p1 hpU φ h)
  have hc : Nat.card U = lieOrder d.val := by rw [Nat.card_congr e.toEquiv, hO d]
  rw [hc] at hdv hpU
  rcases h1 with h1 | h1
  · exact hpU (dvd_of_dvd_diagNumber p1 p5 _ h1).2
  · exact no_field d.val d.2 hn hp hdv h1

end Kourovka.Blueprint
