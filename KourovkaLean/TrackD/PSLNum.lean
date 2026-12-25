import KourovkaLean.TrackD.Common
import KourovkaLean.Lib.Zsigmondy

/-!
# `PSL(n,q)`, `PSU(n,q)`, `n ≥ 4`, `q` odd: `PSL_eIdx`, `PSL_primes`, `PSL_12`, `PSL_13`

`PSL_13` is conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`). `dvd_cent_of_order`,
`nonadj_of_cent`, `five_le`, `coprime_A` repeat lemmas of `TrackB/Adj.lean`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem dvd_cent_of_order {S : Type} [Group S] [Finite S] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    {z : S} (hz : orderOf z = a * b) :
    ∃ x y : S, orderOf x = b ∧ orderOf y = a ∧ a ∣ Nat.card (centralizer {x}) ∧
      b ∣ Nat.card (centralizer {y}) := by
  have hx : orderOf (z ^ a) = b := by
    rw [orderOf_pow, hz, Nat.gcd_eq_right (Dvd.intro b rfl), Nat.mul_div_cancel_left _ ha.pos]
  have hy : orderOf (z ^ b) = a := by
    rw [orderOf_pow, hz, Nat.gcd_eq_right (Dvd.intro_left a rfl), Nat.mul_div_cancel _ hb.pos]
  have key : ∀ k, a * b ∣ Nat.card (centralizer {z ^ k}) := by
    intro k
    have hm : z ∈ centralizer {z ^ k} := by
      rw [mem_centralizer_singleton_iff]
      exact (Commute.refl z).pow_right k
    have := orderOf_dvd_natCard (⟨z, hm⟩ : centralizer {z ^ k})
    rwa [Subgroup.orderOf_mk, hz] at this
  exact ⟨z ^ a, z ^ b, hx, hy, (Dvd.intro b rfl).trans (key a), (Dvd.intro_left a rfl).trans (key b)⟩

theorem nonadj_of_cent {S : Type} [Group S] [Finite S] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h : ∀ x : S, orderOf x = b → ¬ a ∣ Nat.card (centralizer {x})) : Nonadjacent S a b := by
  rintro ⟨z, hz⟩
  obtain ⟨x, y, hx, -, h1, -⟩ := dvd_cent_of_order ha hb hz
  exact h x hx h1

theorem five_le {u : ℕ} (hu : u.Prime) {x : ZMod u} (h : 3 ≤ orderOf x) : 5 ≤ u := by
  haveI := Fact.mk hu
  have hx : x ≠ 0 := by rintro rfl; rw [orderOf_zero] at h; omega
  have h1 := Nat.le_of_dvd (by have := hu.two_le; omega) (ZMod.orderOf_dvd_card_sub_one hx)
  by_contra h2
  have h3 : u = 4 := by omega
  rw [h3] at hu
  exact absurd hu (by decide)

/-- The coprimality for `PSL^±`: `c₁ |Q-1| d ∣ Q^{n+1}-1`, `c₂ d ∣ Q^n-1`, `d = gcd(n+1, Q-1)`. -/
theorem coprime_A {Q : ℤ} {n c₁ c₂ r D : ℕ} (hr : r.Prime) (hQ : Q ≠ 1)
    (hD : ∀ m : ℕ, m ∣ n + 1 → (m : ℤ) ∣ Q - 1 → m ∣ D)
    (h1 : c₁ * ((Q - 1).natAbs * D) ∣ (Q ^ (n + 1) - 1).natAbs)
    (h2 : c₂ * D ∣ (Q ^ n - 1).natAbs) (hr1 : r ∣ c₁) : ¬ r ∣ c₂ := by
  intro hr2
  have hr' : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ m, S m * (Q - 1) = Q ^ m - 1 ∧ (Q - 1) ∣ S m - m := by
    refine ⟨fun m ↦ ∑ i ∈ Finset.range m, Q ^ i, fun m ↦ ⟨geom_sum_mul Q m, ?_⟩⟩
    have : ∑ i ∈ Finset.range m, Q ^ i - (m : ℤ) = ∑ i ∈ Finset.range m, (Q ^ i - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]
    exact Finset.dvd_sum fun i _ ↦ by simpa using sub_dvd_pow_sub_pow Q 1 i
  have hQ0 : Q - 1 ≠ 0 := sub_ne_zero.2 hQ
  have k1 : ((r : ℤ) * D) ∣ S (n + 1) := by
    have h3 : ((r * ((Q - 1).natAbs * D) : ℕ) : ℤ) ∣ Q ^ (n + 1) - 1 :=
      Int.natCast_dvd.2 ((Nat.mul_dvd_mul_right hr1 _).trans h1)
    rw [← (hS (n + 1)).1] at h3
    have h4 : (Q - 1) * ((r : ℤ) * D) ∣ (Q - 1) * S (n + 1) := by
      refine Dvd.dvd.trans ?_ (h3.trans (by rw [mul_comm]))
      push_cast
      rw [show (r : ℤ) * (|Q - 1| * D) = |Q - 1| * (r * D) by ring]
      exact mul_dvd_mul_right ((dvd_abs _ _).2 dvd_rfl) _
    exact Int.dvd_of_mul_dvd_mul_left hQ0 h4
  have k2 : ((r : ℤ) * D) ∣ (Q - 1) * S n := by
    have h3 : ((r * D : ℕ) : ℤ) ∣ Q ^ n - 1 := Int.natCast_dvd.2 ((Nat.mul_dvd_mul_right hr2 _).trans h2)
    rw [← (hS n).1, mul_comm (S n)] at h3
    exact_mod_cast h3
  have hrQ : (r : ℤ) ∣ Q - 1 := by
    have h3 : (r : ℤ) ∣ Q ^ (n + 1) - 1 := by
      rw [← (hS (n + 1)).1]; exact ((Dvd.intro _ rfl).trans k1).mul_right _
    have h4 : (r : ℤ) ∣ Q ^ n - 1 := by
      rw [← (hS n).1, mul_comm]; exact (Dvd.intro _ rfl).trans k2
    have h5 := dvd_sub h3 (h4.mul_left Q)
    have h6 : Q ^ (n + 1) - 1 - Q * (Q ^ n - 1) = Q - 1 := by ring
    rwa [h6] at h5
  have hrn : r ∣ n + 1 := by
    have h3 := dvd_sub ((Dvd.intro _ rfl).trans k1) (hrQ.trans (hS (n + 1)).2)
    rw [sub_sub_cancel] at h3
    exact_mod_cast h3
  have hrS : ¬ (r : ℤ) ∣ S n := by
    intro h3
    have h4 := dvd_sub h3 (hrQ.trans (hS n).2)
    rw [sub_sub_cancel] at h4
    have h5 : r ∣ n := by exact_mod_cast h4
    have h6 : r ∣ 1 := (Nat.dvd_add_right h5).1 hrn
    exact hr.one_lt.ne' (Nat.dvd_one.1 h6)
  have key : ∀ t, r ^ t ∣ n + 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      -- `r ^ (t+1) ∣ Q - 1`
      have h3 : ∀ s ≤ t + 1, ((r ^ s : ℕ) : ℤ) ∣ Q - 1 := by
        intro s
        induction s with
        | zero => intro; simp
        | succ s ih' =>
          intro hs
          have h4 : r ^ s ∣ D := hD _ ((pow_dvd_pow r (by omega)).trans ih) (ih' (by omega))
          have h5 : ((r ^ (s + 1) : ℕ) : ℤ) ∣ (Q - 1) * S n := by
            refine Dvd.dvd.trans ?_ k2
            rw [pow_succ']; push_cast
            exact mul_dvd_mul_left _ (by exact_mod_cast h4)
          push_cast at h5 ⊢
          exact (hr'.pow_dvd_of_dvd_mul_right (s + 1) hrS h5)
      have h4 : r ^ t ∣ D := hD _ ih (h3 t (by omega))
      have h5 : ((r ^ (t + 1) : ℕ) : ℤ) ∣ S (n + 1) := by
        refine Dvd.dvd.trans ?_ k1
        rw [pow_succ']; push_cast
        exact mul_dvd_mul_left _ (by exact_mod_cast h4)
      have h6 := dvd_sub h5 ((h3 (t + 1) le_rfl).trans (hS (n + 1)).2)
      rw [sub_sub_cancel] at h6
      exact_mod_cast h6
  have h3 := Nat.le_of_dvd (by omega) (key (n + 1))
  have h4 := Nat.lt_pow_self (n := n + 1) hr.one_lt
  omega

/-! ### `e(j)` -/

/-- The involution `e` for `eps = -1`. -/
def eN (j : ℕ) : ℕ := if Odd j then 2 * j else if 4 ∣ j then j else j / 2

theorem eN_eN {j : ℕ} : eN (eN j) = j := by
  unfold eN
  by_cases h1 : Odd j
  · have h2 : ¬ Odd (2 * j) := by simp
    have h3 : ¬ 4 ∣ 2 * j := by rw [Nat.odd_iff] at h1; omega
    rw [if_pos h1, if_neg h2, if_neg h3]; omega
  · rw [if_neg h1]
    by_cases h2 : 4 ∣ j
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · rw [Nat.not_odd_iff_even, Nat.even_iff] at h1
      have h3 : Odd (j / 2) := by rw [Nat.odd_iff]; omega
      rw [if_neg h2, if_pos h3]; omega

theorem eN_pos {j : ℕ} (h : 1 ≤ j) : 1 ≤ eN j := by
  unfold eN; split_ifs with h1 h2
  · omega
  · omega
  · rw [Nat.not_odd_iff_even, Nat.even_iff] at h1; omega

theorem orderOf_neg {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x : ZMod r} {m : ℕ} (hm : 1 ≤ m)
    (h : orderOf x = m) : orderOf (-x) = eN m := by
  haveI := Fact.mk hr
  have h2 : orderOf (-1 : ZMod r) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hr2]
  have odd : ∀ (y : ZMod r) (k : ℕ), Odd k → orderOf y = k → orderOf (-y) = 2 * k := by
    intro y k hk hy
    rw [← neg_one_mul, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h2, hy]
    rw [h2, hy]; exact Nat.coprime_two_left.2 hk
  unfold eN
  by_cases h1 : Odd m
  · rw [if_pos h1]; exact odd x m h1 h
  rw [if_neg h1]
  rw [Nat.not_odd_iff_even] at h1
  have h3 : orderOf (-x) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, h1.neg_pow, ← h, pow_orderOf_eq_one]
  by_cases h4 : 4 ∣ m
  · rw [if_pos h4]
    have h5 : ¬ Odd (orderOf (-x)) := by
      intro h5
      have h6 := odd _ _ h5 rfl
      rw [neg_neg, h] at h6
      rw [Nat.odd_iff] at h5; omega
    rw [Nat.not_odd_iff_even] at h5
    refine Nat.dvd_antisymm h3 ?_
    rw [← h, orderOf_dvd_iff_pow_eq_one, ← h5.neg_pow, pow_orderOf_eq_one]
  · rw [if_neg h4]
    obtain ⟨t, rfl⟩ := h1.two_dvd
    have ht : Odd t := by rw [Nat.odd_iff]; omega
    have h5 : x ^ t = -1 := by
      refine (sq_eq_one_iff.1 (by rw [← pow_mul, mul_comm, ← h, pow_orderOf_eq_one])).resolve_left ?_
      intro h6
      have := Nat.le_of_dvd (by omega) (h ▸ orderOf_dvd_of_pow_eq_one h6)
      omega
    have h6 : orderOf (-x) ∣ t := by
      rw [orderOf_dvd_iff_pow_eq_one, ht.neg_pow, h5, neg_neg]
    have h7 := odd _ _ (ht.of_dvd_nat h6) rfl
    rw [neg_neg, h] at h7
    omega

theorem psl_eIdx : PSL_eIdx := by
  rintro d ⟨n, q, hn, hq, rfl | rfl⟩ j hj
  · refine ⟨rfl, fun r _ _ ↦ ?_⟩
    simp only [ordBase, eIdx, LieTypeIndex.fieldOrder_A]
    rw [Int.cast_natCast]
  · refine ⟨eN_eN, fun r hr hr2 ↦ ?_⟩
    simp only [ordBase, LieTypeIndex.fieldOrder_twistedA]
    rw [Int.cast_neg, Int.cast_natCast]
    change _ ↔ _ = eN j
    constructor
    · intro h; rw [← orderOf_neg hr hr2 hj h, neg_neg]
    · intro h; rw [orderOf_neg hr hr2 (eN_pos hj) h, eN_eN]

theorem eIdx_ge {d : LieTypeIndex} (h : InPSL d) {j : ℕ} (hj : 3 ≤ j) : 3 ≤ eIdx d j := by
  obtain ⟨n, q, hn, hq, rfl | rfl⟩ := h
  · exact hj
  · change 3 ≤ eN j
    unfold eN; split_ifs with h1 h2
    · omega
    · omega
    · rw [Nat.not_odd_iff_even, Nat.even_iff] at h1; omega

/-- The product `e(j) e(j+1)`: a common multiple of both is a multiple of `j (j+1)`. -/
theorem eIdx_lcm {d : LieTypeIndex} (h : InPSL d) {j L : ℕ} (h1 : eIdx d j ∣ L)
    (h2 : eIdx d (j + 1) ∣ L) : j * (j + 1) ∣ L := by
  have hco : Nat.Coprime j (j + 1) := by simp
  obtain ⟨n, q, hn, hq, rfl | rfl⟩ := h
  · exact hco.mul_dvd_of_dvd_of_dvd h1 h2
  · replace h1 : eN j ∣ L := h1
    replace h2 : eN (j + 1) ∣ L := h2
    have hdiv : ∀ i, ¬ (Even i ∧ ¬ 4 ∣ i) → i ∣ eN i := by
      intro i hi
      unfold eN; split_ifs with a b
      · exact dvd_mul_left _ _
      · exact dvd_rfl
      · exact absurd ⟨Nat.not_odd_iff_even.1 a, b⟩ hi
    by_cases a : Even j ∧ ¬ 4 ∣ j
    · obtain ⟨t, ht⟩ := a.1.two_dvd
      have hto : Odd t := by rw [Nat.odd_iff]; omega
      have e1 : eN j = t := by
        unfold eN; rw [if_neg (Nat.not_odd_iff_even.2 a.1), if_neg a.2]; omega
      have hj1 : Odd (j + 1) := a.1.add_one
      have e2 : eN (j + 1) = 2 * (j + 1) := by unfold eN; rw [if_pos hj1]
      rw [e1] at h1; rw [e2] at h2
      have h3 : Nat.Coprime t (2 * (j + 1)) := Nat.Coprime.mul_right (Nat.coprime_two_right.2 hto)
        (Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hco)
      have h4 := h3.mul_dvd_of_dvd_of_dvd h1 h2
      rwa [show t * (2 * (j + 1)) = j * (j + 1) by rw [ht]; ring] at h4
    · by_cases b : Even (j + 1) ∧ ¬ 4 ∣ j + 1
      · obtain ⟨t, ht⟩ := b.1.two_dvd
        have hto : Odd t := by rw [Nat.odd_iff]; omega
        have e1 : eN (j + 1) = t := by
          unfold eN; rw [if_neg (Nat.not_odd_iff_even.2 b.1), if_neg b.2]; omega
        have hj1 : Odd j := by
          have := b.1; rw [Nat.even_iff] at this; rw [Nat.odd_iff]; omega
        have e2 : eN j = 2 * j := by unfold eN; rw [if_pos hj1]
        rw [e2] at h1; rw [e1] at h2
        have h3 : Nat.Coprime (2 * j) t := Nat.Coprime.mul_left (Nat.coprime_two_left.2 hto)
          (Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hco)
        have h4 := h3.mul_dvd_of_dvd_of_dvd h1 h2
        rwa [show 2 * j * t = j * (j + 1) by rw [ht]; ring] at h4
      · exact hco.mul_dvd_of_dvd_of_dvd ((hdiv _ a).trans h1) ((hdiv _ b).trans h2)

/-! ### The order in terms of `Q` -/

/-- `d = A n q` or `twistedA n q`. -/
def TypeA (d : LieTypeIndex) (n : ℕ) (q : PrimePower) : Prop := d = .A n q ∨ d = .twistedA n q

theorem ordBase_abs {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) :
    (ordBase d = q.card ∨ ordBase d = -q.card) ∧ d.fieldOrder = q.card ∧ d.characteristic = q.p ∧
      d.fieldExponent = q.exponent ∧ ordOne d = n + 1 ∧ ordTwo d = n ∧
      topM d = n * (n + 1) / 2 := by
  rcases h with rfl | rfl
  · exact ⟨.inl rfl, by simp, by simp, by simp, rfl, rfl, rfl⟩
  · exact ⟨.inr rfl, by simp, by simp, by simp, rfl, rfl, rfl⟩

theorem two_le_card (q : PrimePower) : 2 ≤ q.card := by
  rw [q.card_def]; exact q.prime_p.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' _)

theorem natAbs_pow_sub {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    (((q : ℤ)) ^ i - 1).natAbs = q ^ i - 1 := by
  have := Nat.one_le_pow i q hq
  zify [this]
  exact abs_of_nonneg (by have : (1 : ℤ) ≤ (q : ℤ) ^ i := by exact_mod_cast this
                          linarith)

theorem natAbs_neg_pow_sub {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    ((-(q : ℤ)) ^ i - 1).natAbs = twistedFactor q i := by
  unfold twistedFactor
  split_ifs with h
  · rw [h.neg_pow]; exact natAbs_pow_sub hq i
  · rw [Nat.not_even_iff_odd] at h
    rw [h.neg_pow, show -(q : ℤ) ^ i - 1 = -((q ^ i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
      Int.natAbs_natCast]

theorem inndiag_Q {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) :
    inndiagOrder d = q.card ^ (n * (n + 1) / 2) *
      ∏ i ∈ Finset.Icc 2 (n + 1), (ordBase d ^ i - 1).natAbs := by
  have hq : 1 ≤ q.card := one_le_two.trans (two_le_card q)
  rcases h with rfl | rfl
  · simp only [inndiagOrder, ordBase, LieTypeIndex.fieldOrder_A]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (natAbs_pow_sub hq i).symm
  · simp only [inndiagOrder, ordBase]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (natAbs_neg_pow_sub hq i).symm

theorem diag_Q {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) :
    diagNumber d = Nat.gcd (n + 1) (ordBase d - 1).natAbs := by
  have hq : 1 ≤ q.card := one_le_two.trans (two_le_card q)
  rcases h with rfl | rfl
  · simp only [diagNumber, ordBase, LieTypeIndex.fieldOrder_A]
    have := natAbs_pow_sub hq 1
    rw [pow_one, pow_one] at this; rw [this]
  · simp only [diagNumber, ordBase]
    have := natAbs_neg_pow_sub hq 1
    rw [pow_one] at this
    rw [this]; simp [twistedFactor]

theorem ordBase_ne {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) {i : ℕ}
    (hi : 1 ≤ i) : ordBase d ^ i ≠ 1 := by
  have hq := two_le_card q
  intro h1
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_pow] at h2
  have h3 : (ordBase d).natAbs = q.card := by
    rcases (ordBase_abs h).1 with h | h <;> rw [h] <;> simp
  rw [h3] at h2
  have := Nat.one_lt_pow (n := i) (by omega) hq
  rw [Int.natAbs_one] at h2; omega

theorem _root_.Kourovka.Blueprint.InPSL.typeA {d : LieTypeIndex} (h : InPSL d) :
    ∃ n q, 3 ≤ n ∧ q.p ≠ 2 ∧ TypeA d n q := h

theorem TypeA.standard {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) (hn : 3 ≤ n) :
    d.InStandardRange := by
  rcases h with rfl | rfl <;> rw [LieTypeIndex.inStandardRange_iff] <;> constructor <;> omega

/-- A prime dividing `Q^i - 1` for some `2 ≤ i ≤ n+1` and not `Q - 1` divides `|S|`. -/
theorem dvd_order_of_dvd {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q)
    (hd : d.InStandardRange) {u i : ℕ} (hu : u.Prime) (hi : 2 ≤ i) (hi' : i ≤ n + 1)
    (h1 : (u : ℤ) ∣ ordBase d ^ i - 1) (h2 : ¬ (u : ℤ) ∣ ordBase d - 1) : u ∣ lieOrder d := by
  have h3 : u ∣ inndiagOrder d := by
    rw [inndiag_Q h]
    exact ((Int.natCast_dvd.1 h1).trans (Finset.dvd_prod_of_mem
      (fun i ↦ (ordBase d ^ i - 1).natAbs) (Finset.mem_Icc.2 ⟨hi, hi'⟩))).mul_left _
  rw [← order_mul_diag d hd] at h3
  refine (hu.dvd_mul.1 h3).resolve_right fun h4 ↦ h2 ?_
  rw [diag_Q h] at h4
  exact Int.natCast_dvd.2 (h4.trans (Nat.gcd_dvd_right _ _))

theorem p_not_dvd {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) {i : ℕ}
    (hi : 1 ≤ i) : ¬ q.p ∣ (ordBase d ^ i - 1).natAbs := by
  intro h1
  have h2 : (q.p : ℤ) ∣ ordBase d := by
    have h3 : (q.p : ℤ) ∣ q.card := by
      rw [q.card_def]; exact_mod_cast dvd_pow_self _ q.exponent_pos.ne'
    rcases (ordBase_abs h).1 with h | h <;> rw [h]
    · exact h3
    · exact (dvd_neg).2 h3
  have h4 := dvd_sub (dvd_pow h2 (by omega : i ≠ 0)) (Int.natCast_dvd.2 h1)
  rw [sub_sub_cancel] at h4
  exact q.prime_p.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h4))

/-- What is common to the primes with `ord_u(Q) = j ≥ 3`. -/
theorem prime_facts {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q)
    (hd : d.InStandardRange) {u j : ℕ} (hu : u.Prime) (hj : 3 ≤ j) (hjn : j ≤ n + 1)
    (ho : orderOf ((ordBase d : ℤ) : ZMod u) = j) :
    5 ≤ u ∧ j + 1 ≤ u ∧ u ≠ d.characteristic ∧ u ∣ lieOrder d ∧ j ∣ u - 1 := by
  haveI := Fact.mk hu
  have h0 : ((ordBase d : ℤ) : ZMod u) ≠ 0 := by
    intro h1; rw [h1, orderOf_zero] at ho; omega
  have h1 : j ∣ u - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one h0
  have h2 : j + 1 ≤ u := by
    have := Nat.le_of_dvd (by have := hu.two_le; omega) h1
    have := hu.two_le; omega
  have h3 : ∀ i : ℕ, (u : ℤ) ∣ ordBase d ^ i - 1 ↔ j ∣ i := by
    intro i
    rw [← ho, orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  refine ⟨five_le hu (by rw [ho]; exact hj), h2, ?_, ?_, h1⟩
  · rw [(ordBase_abs h).2.2.1]
    rintro rfl
    exact p_not_dvd h (by omega : 1 ≤ j) (Int.natCast_dvd.1 ((h3 j).2 dvd_rfl))
  · refine dvd_order_of_dvd h hd hu (by omega) hjn ((h3 j).2 dvd_rfl) fun h4 ↦ ?_
    have := Nat.le_of_dvd one_pos ((h3 1).1 (by rwa [pow_one]))
    omega

theorem psl_primes : PSL_primes := by
  intro d hP
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := ordBase_abs h
  have hd := h.standard hn
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  have ex : ∀ j, 3 ≤ j → ∃ s, s.Prime ∧ orderOf ((ordBase d : ℤ) : ZMod s) = j ∧
      orderOf (q.p : ZMod s) = eIdx d j * q.exponent := by
    intro j hj
    have h1 := eIdx_ge hP hj
    obtain ⟨s, hs, ho⟩ := exists_primitive_prime (a := q.p) (m := eIdx d j * q.exponent) hp3
      (h1.trans (Nat.le_mul_of_pos_right _ q.exponent_pos))
    refine ⟨s, hs, ?_, ho⟩
    have hs5 : 5 ≤ s := five_le hs (x := (q.p : ZMod s)) (by
      rw [ho]; exact h1.trans (Nat.le_mul_of_pos_right _ q.exponent_pos))
    refine (((psl_eIdx d hP j (by omega)).2 s hs (by omega)).2 ?_)
    rw [b1, q.card_def, Nat.cast_pow, orderOf_pow' _ q.exponent_pos.ne', ho,
      Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ q.exponent_pos]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, h3⟩ := ex (n + 1) (by omega)
    exact ⟨s, ⟨h1, by rw [b4]; omega, by rw [h2, b4]⟩, by rw [b2, b3, b4, h3]⟩
  · obtain ⟨s, h1, h2, h3⟩ := ex n hn
    exact ⟨s, ⟨h1, by rw [b5]; omega, by rw [h2, b5]⟩, by rw [b2, b3, b5, h3]⟩
  · rintro u (⟨hu, -, ho⟩ | ⟨hu, -, ho⟩)
    · rw [b4] at ho
      obtain ⟨c1, c2, c3, c4, -⟩ := prime_facts h hd hu (by omega) le_rfl ho
      exact ⟨c1, by omega, c3, c4⟩
    · rw [b5] at ho
      obtain ⟨c1, c2, c3, c4, -⟩ := prime_facts h hd hu hn (by omega) ho
      exact ⟨c1, by omega, c3, c4⟩

/-! ### (1.2), (1.3) -/

theorem diag_univ {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) (m : ℕ)
    (h1 : m ∣ n + 1) (h2 : (m : ℤ) ∣ ordBase d - 1) : m ∣ diagNumber d := by
  rw [diag_Q h]; exact Nat.dvd_gcd h1 (Int.natCast_dvd.1 h2)

/-- `|Q-1| d` divides `|Q^{n+1}-1|`, `d` divides `|Q^n-1|`. -/
theorem tor_dvd {d : LieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d n q) :
    (ordBase d - 1).natAbs * diagNumber d ∣ (ordBase d ^ (n + 1) - 1).natAbs ∧
      diagNumber d ∣ (ordBase d ^ n - 1).natAbs := by
  have h1 : ∀ i : ℕ, (ordBase d - 1) ∣ ordBase d ^ i - 1 := fun i ↦ by
    simpa using sub_dvd_pow_sub_pow (ordBase d) 1 i
  have hd1 : (diagNumber d : ℤ) ∣ ordBase d - 1 := by
    rw [diag_Q h]; exact Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
  constructor
  · have h2 : (diagNumber d : ℤ) ∣ ∑ i ∈ Finset.range (n + 1), ordBase d ^ i := by
      have h3 : ∑ i ∈ Finset.range (n + 1), ordBase d ^ i - ((n + 1 : ℕ) : ℤ) =
          ∑ i ∈ Finset.range (n + 1), (ordBase d ^ i - 1) := by
        rw [Finset.sum_sub_distrib]; simp
      have h4 : (diagNumber d : ℤ) ∣ ∑ i ∈ Finset.range (n + 1), ordBase d ^ i - ((n + 1 : ℕ) : ℤ) := by
        rw [h3]; exact Finset.dvd_sum fun i _ ↦ hd1.trans (h1 i)
      have h5 : (diagNumber d : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
        rw [diag_Q h]; exact_mod_cast Nat.gcd_dvd_left _ _
      have := dvd_add h4 h5
      rwa [sub_add_cancel] at this
    rw [← geom_sum_mul, Int.natAbs_mul, mul_comm]
    exact Nat.mul_dvd_mul_right (Int.natCast_dvd.1 h2) _
  · exact Int.natCast_dvd.1 (hd1.trans (h1 n))

theorem psl_12 : PSL_12 := by
  intro d hP
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := ordBase_abs h
  obtain ⟨t1, t2⟩ := tor_dvd h
  have hQ : ordBase d ≠ 1 := by simpa using ordBase_ne h (i := 1) le_rfl
  have e1 : torA d * ((ordBase d - 1).natAbs * diagNumber d) = (ordBase d ^ (n + 1) - 1).natAbs := by
    rw [torA, b4, Nat.div_mul_cancel t1]
  have e2 : torB d * diagNumber d = (ordBase d ^ n - 1).natAbs := by
    rw [torB, b5, Nat.div_mul_cancel t2]
  constructor
  · refine Nat.Coprime.symm (Nat.Coprime.symm (Nat.coprime_of_dvd fun r hr h1 h2 ↦ ?_))
    exact coprime_A hr hQ (diag_univ h) e1.dvd e2.dvd h1 h2
  · intro h1
    rw [b2] at h1
    rcases q.prime_p.dvd_mul.1 h1 with h1 | h1
    · exact p_not_dvd h (by omega : 1 ≤ n + 1) (e1 ▸ h1.mul_right _)
    · exact p_not_dvd h (by omega : 1 ≤ n) (e2 ▸ h1.mul_right _)

/-- The centralizers divide `torA`, `torB`. -/
theorem cent_tor (hA : III_centralizers_A) {d : ValidLieTypeIndex} (hP : InPSL d.val) :
    (∀ s (x : d.Group), IsU1 d.val s → orderOf x = s → Nat.card (centralizer {x}) ∣ torA d.val) ∧
      ∀ t (x : d.Group), IsU2 d.val t → orderOf x = t → Nat.card (centralizer {x}) ∣ torB d.val := by
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := ordBase_abs h
  obtain ⟨t1, t2⟩ := tor_dvd h
  have hQ : ordBase d.val ≠ 1 := by simpa using ordBase_ne h (i := 1) le_rfl
  have hdp := diag_pos d.val
  constructor
  · rintro s x ⟨hs, -, ho⟩ hx
    rw [b4] at ho
    rw [torA, b4]
    exact (Nat.dvd_div_iff_mul_dvd t1).2 (by rw [mul_comm]; exact (hA d n q h s x hs hx).1 ho)
  · rintro s x ⟨hs, -, ho⟩ hx
    rw [b5] at ho
    rw [torB, b5]
    exact (Nat.dvd_div_iff_mul_dvd t2).2
      (by rw [mul_comm]; exact (hA d n q h s x hs hx).2 (by omega) ho)

theorem psl_13 (hA : III_centralizers_A) : PSL_13 := by
  intro d hP
  haveI : Finite d.Group := inferInstance
  obtain ⟨c1, c2⟩ := cent_tor hA hP
  obtain ⟨h12, hp⟩ := psl_12 d.val hP
  have hco : ∀ r : ℕ, r.Prime → r ∣ torA d.val → ¬ r ∣ torB d.val := fun r hr h1 h2 ↦
    hr.one_lt.ne' (Nat.dvd_one.1 (h12 ▸ Nat.dvd_gcd h1 h2))
  refine ⟨fun s t hs ht ↦ ⟨?_, ?_, ?_, ?_⟩, fun r hr _ _ ↦ ?_⟩
  · rintro rfl
    have h1 := hs.2.2.symm.trans ht.2.2
    obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
    obtain ⟨-, -, -, -, b4, b5, -⟩ := ordBase_abs h
    omega
  · exact nonadj_of_cent d.val.characteristic_prime hs.1 fun x hx h ↦
      hp ((h.trans (c1 s x hs hx)).mul_right _)
  · exact nonadj_of_cent d.val.characteristic_prime ht.1 fun x hx h ↦
      hp ((h.trans (c2 t x ht hx)).mul_left _)
  · rintro ⟨z, hz⟩
    obtain ⟨x, y, hx, hy, h1, -⟩ := dvd_cent_of_order hs.1 ht.1 hz
    refine hco s hs.1 ?_ (h1.trans (c2 t x ht hx))
    refine Dvd.dvd.trans ?_ (c1 s y hs hy)
    rw [← hy, ← Subgroup.orderOf_mk y (mem_centralizer_singleton_iff.2 rfl)]
    exact orderOf_dvd_natCard _
  · by_contra hc
    push Not at hc
    simp only [Nonadjacent, not_not] at hc
    obtain ⟨⟨s, hs, z, hz⟩, t, ht, w, hw⟩ := hc
    obtain ⟨x, -, hx, -, h1, -⟩ := dvd_cent_of_order hr hs.1 hz
    obtain ⟨y, -, hy, -, h2, -⟩ := dvd_cent_of_order hr ht.1 hw
    exact hco r hr (h1.trans (c1 s x hs hx)) (h2.trans (c2 t y ht hy))

end Kourovka.Blueprint.TD
