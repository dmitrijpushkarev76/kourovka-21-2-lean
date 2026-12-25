import KourovkaLean.TrackB.Adj

/-!
# Vol. II, Part III: `III_adjacency`, the proof
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

section Num

variable {q r n : ℕ}

theorem zp {k : ℕ} (h : r ∣ q ^ k + 1) : (q : ZMod r) ^ k = -1 := by
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at this
  exact eq_neg_of_add_eq_zero_left this

theorem zm (hq : 1 ≤ q) {k : ℕ} (h : r ∣ q ^ k - 1) : (q : ZMod r) ^ k = 1 := by
  have := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)] at this
  push_cast at this
  exact sub_eq_zero.1 this

theorem zone (h : r ∣ q + 1) : (q : ZMod r) = -1 := by simpa using zp (k := 1) (by simpa using h)

theorem zmone (hq : 1 ≤ q) (h : r ∣ q - 1) : (q : ZMod r) = 1 := by
  simpa using zm (k := 1) hq (by simpa using h)

theorem two_of (hr : r.Prime) (h : (1 : ZMod r) = -1) : r = 2 := by
  have h1 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h
  exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h1)

theorem odd_p (h2 : 2 ∣ q) {k : ℕ} (hk : 1 ≤ k) : ¬ 2 ∣ q ^ k + 1 := by
  have := h2.trans (dvd_pow_self q (show k ≠ 0 by omega)); omega

theorem odd_m (h2 : 2 ∣ q) (hq : 1 ≤ q) {k : ℕ} (hk : 1 ≤ k) : ¬ 2 ∣ q ^ k - 1 := by
  have := h2.trans (dvd_pow_self q (show k ≠ 0 by omega))
  have := Nat.one_le_pow k q hq
  omega

variable (h2 : 2 ∣ q) (hq : 1 ≤ q) (hr : r.Prime)
include h2 hr

theorem cop_twistedD (hn : 2 ≤ n) (hq : 1 ≤ q) (h : r ∣ q ^ n + 1) :
    ¬ r ∣ (q ^ (n - 1) + 1) * (q - 1) := by
  intro h'
  have a := zp h
  have : (1 : ZMod r) = -1 := by
    rcases hr.dvd_mul.1 h' with h3 | h3
    · have b := zp h3
      have e : (q : ZMod r) ^ n = q * q ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      have c : (q : ZMod r) = 1 := by rw [e, b] at a; linear_combination -a
      rw [c, one_pow] at a; exact a
    · rw [zmone hq h3, one_pow] at a; exact a
  rw [two_of hr this] at h
  exact odd_p h2 (by omega) h

theorem cop_D_odd (hn : Odd n) (hn2 : 2 ≤ n) (hq : 1 ≤ q) (h : r ∣ (q ^ (n - 1) + 1) * (q + 1)) :
    ¬ r ∣ q ^ n - 1 := by
  intro h'
  have a := zm hq h'
  have c : (q : ZMod r) = -1 := by
    rcases hr.dvd_mul.1 h with h3 | h3
    · have b := zp h3
      have e : (q : ZMod r) ^ n = q * q ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e, b] at a; linear_combination -a
    · exact zone h3
  rw [c, hn.neg_one_pow] at a
  rw [two_of hr a.symm] at h'
  exact odd_m h2 hq (by omega) h'

theorem cop_D_even (hn : Even n) (hn2 : 2 ≤ n) (hq : 1 ≤ q) (h : r ∣ (q ^ (n - 1) + 1) * (q + 1)) :
    ¬ r ∣ (q ^ (n - 1) - 1) * (q - 1) := by
  intro h'
  have ho : Odd (n - 1) := Nat.Even.sub_odd (by omega) hn odd_one
  have key : (1 : ZMod r) = -1 := by
    rcases hr.dvd_mul.1 h with h3 | h3 <;> rcases hr.dvd_mul.1 h' with h4 | h4
    · exact (zm hq h4).symm.trans (zp h3)
    · have := zp h3; rwa [zmone hq h4, one_pow] at this
    · have := zm hq h4; rw [zone h3, ho.neg_one_pow] at this; exact this.symm
    · exact (zmone hq h4).symm.trans (zone h3)
  rw [two_of hr key] at h'
  rcases Nat.prime_two.dvd_mul.1 h' with h3 | h3
  · exact odd_m h2 hq (by omega) h3
  · exact odd_m (k := 1) h2 hq le_rfl (by simpa using h3)

theorem cop_B_odd (hn : 1 ≤ n) (hq : 1 ≤ q) (h : r ∣ q ^ n + 1) : ¬ r ∣ q ^ n - 1 := by
  intro h'
  rw [two_of hr ((zm hq h').symm.trans (zp h))] at h
  exact odd_p h2 hn h

theorem cop_B_even (hn : Even n) (hn2 : 2 ≤ n) (hq : 1 ≤ q) (h : r ∣ q ^ n + 1) {s : ℕ}
    (hs : s = q ^ (n - 1) + 1 ∨ s = q ^ (n - 1) - 1) : ¬ r ∣ s * (q * (q ^ 2 - 1)) := by
  intro h'
  have a := zp h
  have e : (q : ZMod r) ^ n = q * q ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have key : (1 : ZMod r) = -1 := by
    rcases hr.dvd_mul.1 h' with h3 | h3
    · rcases hs with rfl | rfl
      · have b := zp h3
        have c : (q : ZMod r) = 1 := by rw [e, b] at a; linear_combination -a
        rwa [c, one_pow] at a
      · have b := zm hq h3
        rw [e, b, mul_one] at a
        have := hn.neg_one_pow (α := ZMod r)
        have a' := zp h
        rw [a, this] at a'; exact a'
    · rcases hr.dvd_mul.1 h3 with h4 | h4
      · have b := (ZMod.natCast_eq_zero_iff _ _).2 h4
        rw [b, zero_pow (by omega)] at a
        have : (1 : ZMod r) = 0 := by linear_combination a
        rw [this, neg_zero]
      · obtain ⟨m, hm⟩ := hn
        have b := zm hq h4
        rw [hm, ← two_mul, pow_mul, b, one_pow] at a
        exact a
  rw [two_of hr key] at h
  exact odd_p h2 (by omega) h

end Num

theorem prod_dvd {q m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    q ^ (2 * i) - 1 ∣ ∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1) :=
  Finset.dvd_prod_of_mem (fun i ↦ q ^ (2 * i) - 1) (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- What has to be shown for one group. -/
theorem adjacency_of {d : ValidLieTypeIndex} [Finite d.Group]
    (h1 : ∀ u, IsU1 d.val u → 3 ≤ ordOne d.val ∧ u ∣ Nat.card d.Group ∧
      ∀ x : d.Group, orderOf x = u → ¬ 2 ∣ Nat.card (centralizer {x}))
    (h2 : ∀ u, IsU2 d.val u → 3 ≤ ordTwo d.val ∧ u ∣ Nat.card d.Group ∧ (¬ EvenSp d.val →
      ∀ x : d.Group, orderOf x = u → ¬ 2 ∣ Nat.card (centralizer {x})))
    (h12 : ordOne d.val ≠ ordTwo d.val)
    (h3 : ∀ u₁ u₂, IsU1 d.val u₁ → IsU2 d.val u₂ → ∀ x y : d.Group, orderOf x = u₁ →
      orderOf y = u₂ → ∀ r : ℕ, r.Prime → r ∣ Nat.card (centralizer {x}) →
        ¬ r ∣ Nat.card (centralizer {y}))
    (h4 : ∀ y, IsY1 d.val y → 5 ≤ y ∧ y ∣ Nat.card d.Group ∧
      (∀ u₂, IsU2 d.val u₂ → y ≠ u₂ ∧ Nonadjacent d.Group y u₂) ∧
      ∀ u₁, IsU1 d.val u₁ → u₁ ≠ y ∧ Nonadjacent d.Group u₁ y ∧
        (EvenSp d.val → NoCommonNbr d.Group u₁ y)) :
    (∀ u, IsU1 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧ Nonadjacent d.Group 2 u) ∧
    (∀ u, IsU2 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧
      (¬ EvenSp d.val → Nonadjacent d.Group 2 u)) ∧
    (∀ u₁ u₂, IsU1 d.val u₁ → IsU2 d.val u₂ →
      u₁ ≠ u₂ ∧ Nonadjacent d.Group u₁ u₂ ∧ NoCommonNbr d.Group u₁ u₂) ∧
    ∀ y, IsY1 d.val y → 5 ≤ y ∧ y ∣ Nat.card d.Group ∧
      (∀ u₂, IsU2 d.val u₂ → y ≠ u₂ ∧ Nonadjacent d.Group y u₂) ∧
      ∀ u₁, IsU1 d.val u₁ → u₁ ≠ y ∧ Nonadjacent d.Group u₁ y ∧
        (EvenSp d.val → NoCommonNbr d.Group u₁ y) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u₁ u₂ hu1 hu2 ↦ ?_, h4⟩
  · obtain ⟨a, b, c⟩ := h1 u hu
    exact ⟨five_le hu.1 (hu.2.2 ▸ a), b, nonadj_of_cent Nat.prime_two hu.1 c⟩
  · obtain ⟨a, b, c⟩ := h2 u hu
    exact ⟨five_le hu.1 (hu.2.2 ▸ a), b, fun h ↦ nonadj_of_cent Nat.prime_two hu.1 (c h)⟩
  · refine ⟨?_, no_common hu1.1 hu2.1 (h3 u₁ u₂ hu1 hu2)⟩
    rintro rfl
    exact h12 (hu1.2.2.symm.trans hu2.2.2)

theorem natAbs_twisted {q i : ℕ} (hq : 1 ≤ q) :
    ((-(q : ℤ)) ^ i - 1).natAbs = twistedFactor q i := by
  have h1 := Nat.one_le_pow i q hq
  unfold twistedFactor
  split_ifs with h
  · rw [h.neg_pow]
    have : ((q : ℤ) ^ i - 1) = ((q ^ i - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub h1]; ring
    rw [this, Int.natAbs_natCast]
  · rw [(Nat.not_even_iff_odd.1 h).neg_pow]
    have : (-(q : ℤ) ^ i - 1) = -((q ^ i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]

/-- The conclusion of `III_adjacency` for one group. -/
def AdjConcl (d : ValidLieTypeIndex) : Prop :=
    (∀ u, IsU1 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧ Nonadjacent d.Group 2 u) ∧
    (∀ u, IsU2 d.val u → 5 ≤ u ∧ u ∣ Nat.card d.Group ∧
      (¬ EvenSp d.val → Nonadjacent d.Group 2 u)) ∧
    (∀ u₁ u₂, IsU1 d.val u₁ → IsU2 d.val u₂ →
      u₁ ≠ u₂ ∧ Nonadjacent d.Group u₁ u₂ ∧ NoCommonNbr d.Group u₁ u₂) ∧
    ∀ y, IsY1 d.val y → 5 ≤ y ∧ y ∣ Nat.card d.Group ∧
      (∀ u₂, IsU2 d.val u₂ → y ≠ u₂ ∧ Nonadjacent d.Group y u₂) ∧
      ∀ u₁, IsU1 d.val u₁ → u₁ ≠ y ∧ Nonadjacent d.Group u₁ y ∧
        (EvenSp d.val → NoCommonNbr d.Group u₁ y)

/-- `|Q^i - 1|` divides `|Inndiag|` for `PSL^±`. -/
theorem fac_dvd {d : LieTypeIndex} {n : ℕ} {q : PrimePower}
    (hd : d = .A n q ∨ d = .twistedA n q) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ n + 1) :
    (ordBase d ^ i - 1).natAbs ∣ inndiagOrder d := by
  have hq := card_two_le q
  have hm : i ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.2 ⟨h2, hi⟩
  rcases hd with rfl | rfl
  · have : (ordBase (.A n q) ^ i - 1).natAbs = q.card ^ i - 1 := by
      have h1 := Nat.one_le_pow i q.card (by omega)
      have : (ordBase (.A n q) ^ i - 1) = ((q.card ^ i - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h1]; simp [ordBase, -PrimePower.card_def]
      rw [this, Int.natAbs_natCast]
    rw [this]
    exact (Finset.dvd_prod_of_mem (fun i ↦ q.card ^ i - 1) hm).mul_left _
  · have : (ordBase (.twistedA n q) ^ i - 1).natAbs = twistedFactor q.card i :=
      natAbs_twisted (by omega)
    rw [this]
    exact (Finset.dvd_prod_of_mem (twistedFactor q.card) hm).mul_left _

theorem diag_A {d : LieTypeIndex} {n : ℕ} {q : PrimePower}
    (hd : d = .A n q ∨ d = .twistedA n q) :
    (∀ m : ℕ, m ∣ n + 1 → (m : ℤ) ∣ ordBase d - 1 → m ∣ diagNumber d) ∧
      (diagNumber d : ℤ) ∣ ordBase d - 1 ∧ ordBase d ≠ 1 ∧
      ∀ i, 1 ≤ i → q.p = 2 → ¬ 2 ∣ (ordBase d ^ i - 1).natAbs := by
  have hq := card_two_le q
  have hodd : ∀ Q : ℤ, 2 ∣ Q → ∀ i, 1 ≤ i → ¬ 2 ∣ (Q ^ i - 1).natAbs := by
    intro Q hQ i hi h
    have h1 : (2 : ℤ) ∣ Q ^ i - 1 := by exact_mod_cast Int.natCast_dvd.2 h
    have h2 : (2 : ℤ) ∣ Q ^ i := hQ.trans (dvd_pow_self _ (by omega))
    omega
  have h2 : q.p = 2 → 2 ∣ q.card := fun h ↦ by
    rw [card_eq_two_pow h]; exact dvd_pow_self 2 q.exponent_pos.ne'
  rcases hd with rfl | rfl
  · have hb : ordBase (.A n q) = q.card := by simp [ordBase]
    have e : (q.card : ℤ) - 1 = ((q.card - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [hb]
    refine ⟨fun m h1 h2 ↦ Nat.dvd_gcd h1 ?_, ?_, by omega, fun i hi hp ↦ hodd _ ?_ i hi⟩
    · rw [e] at h2; exact_mod_cast h2
    · rw [e]; exact_mod_cast Nat.gcd_dvd_right _ _
    · exact_mod_cast h2 hp
  · have hb : ordBase (.twistedA n q) = -(q.card : ℤ) := rfl
    have e : -(q.card : ℤ) - 1 = -((q.card + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hb]
    refine ⟨fun m h1 h2 ↦ Nat.dvd_gcd h1 ?_, ?_, by omega, fun i hi hp ↦ hodd _ ?_ i hi⟩
    · rw [e, dvd_neg] at h2; exact_mod_cast h2
    · rw [e, dvd_neg]; exact_mod_cast Nat.gcd_dvd_right _ _
    · rw [dvd_neg]; exact_mod_cast h2 hp

/-- Types `A`, `²A`. -/
theorem adjacency_A (hO : Ext_Orders) (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower)
    (hd : d.val = .A n q ∨ d.val = .twistedA n q) (hq : q.p = 2) (hn : 3 ≤ n) : AdjConcl d := by
  haveI := finite_lie hO d
  obtain ⟨g1, g2, g3, g4⟩ := diag_A hd
  have o1 : ordOne d.val = n + 1 := by rcases hd with h | h <;> rw [h] <;> rfl
  have o2 : ordTwo d.val = n := by rcases hd with h | h <;> rw [h] <;> rfl
  have hns : ¬ EvenSp d.val := by
    rintro ⟨m, q', h, -⟩; rcases hd with h' | h' <;> rw [h'] at h <;> cases h
  have hdvd : ∀ u i, u.Prime → 2 ≤ i → i ≤ n + 1 → orderOf ((ordBase d.val : ℤ) : ZMod u) = i →
      u ∣ Nat.card d.Group := by
    intro u i hu h2 hi ho
    have h3 : (u : ℤ) ∣ ordBase d.val ^ i - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← ho, pow_orderOf_eq_one, sub_self]
    have h4 : u ∣ inndiagOrder d.val := (Int.natCast_dvd.1 h3).trans (fac_dvd hd h2 hi)
    have h5 : ¬ u ∣ diagNumber d.val := by
      intro h
      have h6 : (u : ℤ) ∣ ordBase d.val - 1 := (by exact_mod_cast h : (u : ℤ) ∣ diagNumber d.val).trans g2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h6
      push_cast at h6
      rw [sub_eq_zero.1 h6, orderOf_one] at ho
      omega
    obtain ⟨R, r1, -, r3, -⟩ := inndiagOrder_form d.val d.2
    have h6 : diagNumber d.val ∣ inndiagOrder d.val := by rw [r1]; exact r3.mul_left _
    rw [hO d, lieOrder]
    rw [← Nat.div_mul_cancel h6] at h4
    exact (hu.dvd_mul.1 h4).resolve_right h5
  have c1 : ∀ u, IsU1 d.val u → ∀ x : d.Group, orderOf x = u → _ := fun u hu x hx ↦
    (iii_centralizers_A d n q hd u x hu.1 hx).1 (hu.2.2.trans o1)
  have c2 : ∀ u, IsU2 d.val u → ∀ x : d.Group, orderOf x = u → _ := fun u hu x hx ↦
    (iii_centralizers_A d n q hd u x hu.1 hx).2 (by omega) (hu.2.2.trans o2)
  refine adjacency_of (fun u hu ↦ ⟨by omega, hdvd u (n + 1) hu.1 (by omega) le_rfl (hu.2.2.trans o1),
      fun x hx h ↦ g4 (n + 1) (by omega) hq ((h.mul_right _).trans (c1 u hu x hx))⟩)
    (fun u hu ↦ ⟨by omega, hdvd u n hu.1 (by omega) (by omega) (hu.2.2.trans o2),
      fun _ x hx h ↦ g4 n (by omega) hq ((h.mul_right _).trans (c2 u hu x hx))⟩) (by omega)
    (fun u₁ u₂ hu1 hu2 x y hx hy r hr h ↦ coprime_A hr g3 g1 (c1 u₁ hu1 x hx) (c2 u₂ hu2 y hy) h) ?_
  rintro y ⟨m, q', h, -⟩
  exfalso
  rcases hd with h' | h' <;> rw [h'] at h <;> cases h

theorem castQ (q : PrimePower) (u : ℕ) : (((q.card : ℕ) : ℤ) : ZMod u) = (q.card : ZMod u) := by simp

/-- Types `D`, `²D`. -/
theorem adjacency_D (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (q : PrimePower) (hd : d.val = .D n q ∨ d.val = .twistedD n q) (hq : q.p = 2) (hn : 4 ≤ n) :
    AdjConcl d := by
  haveI := finite_lie hO d
  have h2 : 2 ∣ q.card := by rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne'
  have hq2 := card_two_le q
  have hns : ¬ EvenSp d.val := by
    rintro ⟨m, q', h, -⟩; rcases hd with h' | h' <;> rw [h'] at h <;> cases h
  have hb : ordBase d.val = q.card := by rcases hd with h | h <;> rw [h] <;> simp [ordBase]
  have hfo : d.val.fieldOrder = q.card := by rcases hd with h | h <;> rw [h] <;> simp
  have cent : ∀ u (x : d.Group) e, u.Prime → orderOf x = u → orderOf (q.card : ZMod u) = e →
      n < Nat.lcm 2 e → 2 * n ≤ Nat.lcm 2 e + 4 → Nat.card (centralizer {x}) ∣ centOrder d.val e := by
    intro u x e hu hx he h1 h3
    have := iii_centralizers_BD hO hS d n ⟨q, hq, .inr hd⟩ u x hu hx
    rw [hfo, he] at this
    exact this h1 h3
  have hsub : ∀ u m, orderOf (q.card : ZMod u) = m → u ∣ q.card ^ m - 1 := fun u m h ↦
    dvd_pow_sub_one_of_orderOf (by omega) h
  have l2 : Nat.lcm 2 (2 * n - 2) = 2 * n - 2 := Nat.lcm_eq_right ⟨n - 1, by omega⟩
  have l1 : Nat.lcm 2 (2 * n) = 2 * n := Nat.lcm_eq_right (Dvd.intro n rfl)
  have lo : ∀ m, Odd m → Nat.lcm 2 m = 2 * m := fun m h ↦ (Nat.coprime_two_left.2 h).lcm_eq_mul
  have e2 : 2 * n - 2 = 2 * (n - 1) := by omega
  obtain ⟨-, -, -, -, v5, v6, v7, v8, v9⟩ := centOrder_values n q (by omega)
  have ho1 : ∀ u, IsU1 d.val u → orderOf (q.card : ZMod u) = ordOne d.val := fun u hu ↦ by
    have := hu.2.2; rwa [hb, castQ] at this
  have ho2 : ∀ u, IsU2 d.val u → orderOf (q.card : ZMod u) = ordTwo d.val := fun u hu ↦ by
    have := hu.2.2; rwa [hb, castQ] at this
  have hy : ∀ y, ¬ IsY1 d.val y := by
    rintro y ⟨m, q', h, -⟩
    rcases hd with h' | h' <;> rw [h'] at h <;> cases h
  have hor := lieOrder_D (n := n) hq (by omega)
  have hprod : ∀ i, 1 ≤ i → i ≤ n - 1 → ∀ (P : Prop) [Decidable P],
      q.card ^ (2 * i) - 1 ∣ omegaOrder P q.card n := by
    intro i h1 h3 P _
    rw [omegaOrder, if_neg (by omega)]
    exact (prod_dvd h1 h3).mul_left _
  rcases hd with hd | hd
  · have hc : Nat.card d.Group = omegaOrder True q.card n := by rw [hO d, hd, hor.1]
    have o1 : ordOne d.val = 2 * n - 2 := by rw [hd]; rfl
    have c1 : ∀ u, IsU1 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
        (q.card ^ (n - 1) + 1) * (q.card + 1) := fun u hu x hx ↦ by
      have := cent u x _ hu.1 hx ((ho1 u hu).trans o1) (by omega) (by omega)
      rwa [hd, v5] at this
    have w1 : ∀ u, IsU1 d.val u → u ∣ Nat.card d.Group := fun u hu ↦ by
      rw [hc]
      exact (hsub u _ ((ho1 u hu).trans (o1.trans e2))).trans (hprod (n - 1) (by omega) le_rfl _)
    have odd1 : ¬ 2 ∣ (q.card ^ (n - 1) + 1) * (q.card + 1) := fun h ↦ by
      rcases Nat.prime_two.dvd_mul.1 h with h | h
      · exact odd_p h2 (by omega) h
      · omega
    have fst : ∀ u, IsU1 d.val u → 3 ≤ ordOne d.val ∧ u ∣ Nat.card d.Group ∧
      ∀ x : d.Group, orderOf x = u → ¬ 2 ∣ Nat.card (centralizer {x}) := fun u hu ↦
        ⟨by omega, w1 u hu, fun x hx h ↦ odd1 (h.trans (c1 u hu x hx))⟩
    rcases Nat.even_or_odd n with hev | hodd
    · have ho : Odd (n - 1) := Nat.Even.sub_odd (by omega) hev odd_one
      have o2 : ordTwo d.val = n - 1 := by
        rw [hd]; simp only [ordTwo, if_neg (Nat.not_odd_iff_even.2 hev)]
      have c2 : ∀ u, IsU2 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
          (q.card ^ (n - 1) - 1) * (q.card - 1) := fun u hu x hx ↦ by
        have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by rw [lo _ ho]; omega) (by rw [lo _ ho]; omega)
        rwa [hd, v7 hev] at this
      refine adjacency_of fst (fun u hu ↦ ⟨by omega, ?_, fun _ x hx h ↦ ?_⟩) (by omega)
        (fun u₁ u₂ hu1 hu2 x y hx hy r hr h h' ↦ cop_D_even h2 hr hev (by omega) (by omega)
          (h.trans (c1 u₁ hu1 x hx)) (h'.trans (c2 u₂ hu2 y hy))) (fun y h ↦ absurd h (hy y))
      · rw [hc]
        refine ((hsub u _ ((ho2 u hu).trans o2)).trans ?_).trans (hprod (n - 1) (by omega) le_rfl _)
        rw [mul_comm, pow_mul]
        exact Nat.sub_one_dvd_pow_sub_one _ _
      · rcases Nat.prime_two.dvd_mul.1 (h.trans (c2 u hu x hx)) with h | h
        · exact odd_m h2 (by omega) (by omega) h
        · omega
    · have o2 : ordTwo d.val = n := by
        rw [hd]; simp only [ordTwo, if_pos hodd]
      have c2 : ∀ u, IsU2 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
          q.card ^ n - 1 := fun u hu x hx ↦ by
        have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by rw [lo _ hodd]; omega) (by rw [lo _ hodd]; omega)
        rwa [hd, v6 hodd] at this
      refine adjacency_of fst (fun u hu ↦ ⟨by omega, ?_, fun _ x hx h ↦ ?_⟩) (by omega)
        (fun u₁ u₂ hu1 hu2 x y hx hy r hr h h' ↦ cop_D_odd h2 hr hodd (by omega) (by omega)
          (h.trans (c1 u₁ hu1 x hx)) (h'.trans (c2 u₂ hu2 y hy))) (fun y h ↦ absurd h (hy y))
      · rw [hc, omegaOrder, if_neg (by omega), if_pos trivial]
        exact ((hsub u _ ((ho2 u hu).trans o2)).mul_left _).mul_right _
      · exact odd_m h2 (by omega) (by omega) (h.trans (c2 u hu x hx))
  · have hc : Nat.card d.Group = omegaOrder False q.card n := by rw [hO d, hd, hor.2]
    have o1 : ordOne d.val = 2 * n := by rw [hd]; rfl
    have o2 : ordTwo d.val = 2 * n - 2 := by rw [hd]; rfl
    have c1 : ∀ u, IsU1 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
        q.card ^ n + 1 := fun u hu x hx ↦ by
      have := cent u x _ hu.1 hx ((ho1 u hu).trans o1) (by omega) (by omega)
      rwa [hd, v8] at this
    have c2 : ∀ u, IsU2 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
        (q.card ^ (n - 1) + 1) * (q.card - 1) := fun u hu x hx ↦ by
      have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by omega) (by omega)
      rwa [hd, v9] at this
    refine adjacency_of (fun u hu ↦ ⟨by omega, ?_, fun x hx h ↦ odd_p h2 (by omega) (h.trans (c1 u hu x hx))⟩)
      (fun u hu ↦ ⟨by omega, ?_, fun _ x hx h ↦ ?_⟩) (by omega)
      (fun u₁ u₂ hu1 hu2 x y hx hy r hr h h' ↦ cop_twistedD h2 hr (by omega) (by omega)
        (h.trans (c1 u₁ hu1 x hx)) (h'.trans (c2 u₂ hu2 y hy))) (fun y h ↦ absurd h (hy y))
    · have h3 : u ∣ (q.card ^ n + 1) * (q.card ^ n - 1) := by
        have := hsub u _ ((ho1 u hu).trans o1)
        rw [mul_comm 2 n, pow_mul] at this
        have e := Nat.sq_sub_sq (q.card ^ n) 1
        rw [one_pow] at e
        rwa [e] at this
      have h4 : ¬ u ∣ q.card ^ n - 1 := by
        intro h
        have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (zm (by omega) h))
        rw [ho1 u hu, o1] at this
        omega
      rw [hc, omegaOrder, if_neg (by omega), if_neg not_false]
      exact (((hu.1.dvd_mul.1 h3).resolve_right h4).mul_left _).mul_right _
    · rw [hc]
      exact (hsub u _ ((ho2 u hu).trans (o2.trans e2))).trans (hprod (n - 1) (by omega) le_rfl _)
    · rcases Nat.prime_two.dvd_mul.1 (h.trans (c2 u hu x hx)) with h | h
      · exact odd_p h2 (by omega) h
      · omega

/-- Type `B`, characteristic 2. -/
theorem adjacency_B (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (q : PrimePower) (hd : d.val = .B n q) (hq : q.p = 2) (hn : 3 ≤ n) : AdjConcl d := by
  haveI := finite_lie hO d
  have h2 : 2 ∣ q.card := by rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne'
  have hq2 := card_two_le q
  have hb : ordBase d.val = q.card := by rw [hd]; simp [ordBase]
  have hfo : d.val.fieldOrder = q.card := by rw [hd]; simp
  have hns : EvenSp d.val ↔ Even n := by
    constructor
    · rintro ⟨m, q', h, he⟩
      rw [hd] at h; injection h with h; rwa [h]
    · exact fun h ↦ ⟨n, q, hd, h⟩
  have cent : ∀ u (x : d.Group) e, u.Prime → orderOf x = u → orderOf (q.card : ZMod u) = e →
      n < Nat.lcm 2 e → 2 * n ≤ Nat.lcm 2 e + 4 → Nat.card (centralizer {x}) ∣ centOrder d.val e := by
    intro u x e hu hx he h1 h3
    have := iii_centralizers_BD hO hS d n ⟨q, hq, .inl ⟨hd, hn⟩⟩ u x hu hx
    rw [hfo, he] at this
    exact this h1 h3
  have hsub : ∀ u m, orderOf (q.card : ZMod u) = m → u ∣ q.card ^ m - 1 := fun u m h ↦
    dvd_pow_sub_one_of_orderOf (by omega) h
  have l2 : Nat.lcm 2 (2 * n - 2) = 2 * n - 2 := Nat.lcm_eq_right ⟨n - 1, by omega⟩
  have l1 : Nat.lcm 2 (2 * n) = 2 * n := Nat.lcm_eq_right (Dvd.intro n rfl)
  have lo : ∀ m, Odd m → Nat.lcm 2 m = 2 * m := fun m h ↦ (Nat.coprime_two_left.2 h).lcm_eq_mul
  have e2 : 2 * n - 2 = 2 * (n - 1) := by omega
  obtain ⟨v1, v2, v3, v4, -⟩ := centOrder_values n q (by omega)
  have ho1 : ∀ u, IsU1 d.val u → orderOf (q.card : ZMod u) = 2 * n := fun u hu ↦ by
    have := hu.2.2; rw [hb, castQ] at this; rw [this, hd]; rfl
  have ho2 : ∀ u, IsU2 d.val u → orderOf (q.card : ZMod u) = ordTwo d.val := fun u hu ↦ by
    have := hu.2.2; rwa [hb, castQ] at this
  have hoy : ∀ u, IsY1 d.val u → u.Prime ∧ orderOf (q.card : ZMod u) = 2 * n - 2 := by
    rintro y ⟨m, q', h, h1, -, h3⟩
    rw [hd] at h; injection h with h h'; subst h; subst h'
    exact ⟨h1, h3⟩
  have hprod : ∀ i, 1 ≤ i → i ≤ n → q.card ^ (2 * i) - 1 ∣ Nat.card d.Group := by
    intro i h1 h3
    rw [hO d, hd, lieOrder_B hq, spOrder]
    exact (prod_dvd h1 h3).mul_left _
  have hprod' : ∀ i, 1 ≤ i → i ≤ n → q.card ^ i - 1 ∣ Nat.card d.Group := by
    intro i h1 h3
    refine Dvd.dvd.trans ?_ (hprod i h1 h3)
    rw [mul_comm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
  have o1 : ordOne d.val = 2 * n := by rw [hd]; rfl
  have c1 : ∀ u, IsU1 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
      q.card ^ n + 1 := fun u hu x hx ↦ by
    have := cent u x _ hu.1 hx (ho1 u hu) (by omega) (by omega)
    rwa [hd, v1] at this
  have cy : ∀ u, IsY1 d.val u → ∀ x : d.Group, orderOf x = u → Nat.card (centralizer {x}) ∣
      (q.card ^ (n - 1) + 1) * (q.card * (q.card ^ 2 - 1)) := fun u hu x hx ↦ by
    have := cent u x _ (hoy u hu).1 hx (hoy u hu).2 (by omega) (by omega)
    rwa [hd, v2] at this
  -- `u ∣ q^k - 1` gives `ord ∣ k`
  have hk : ∀ (u k m : ℕ), orderOf (q.card : ZMod u) = m → 1 ≤ k → u ∣ q.card ^ k - 1 → m ≤ k :=
    fun u k m h h1 h3 ↦ Nat.le_of_dvd h1 (h ▸ orderOf_dvd_of_pow_eq_one (zm (by omega) h3))
  have hnq : ∀ (u m : ℕ), u.Prime → orderOf (q.card : ZMod u) = m → m ≠ 0 → ¬ u ∣ q.card := by
    intro u m hu h h1 h3
    haveI := Fact.mk hu
    rw [(ZMod.natCast_eq_zero_iff _ _).2 h3, orderOf_zero] at h
    exact h1 h.symm
  have hyu : ∀ y u, IsY1 d.val y → IsU2 d.val u → Nonadjacent d.Group y u := by
    intro y u hy hu
    obtain ⟨y1, y2⟩ := hoy y hy
    refine nonadj_of_cent y1 hu.1 fun x hx h ↦ ?_
    rcases Nat.even_or_odd n with hev | hodd
    · have ho : Odd (n - 1) := Nat.Even.sub_odd (by omega) hev odd_one
      have o2 : ordTwo d.val = n - 1 := by
        rw [hd]; simp only [ordTwo, if_neg (Nat.not_odd_iff_even.2 hev)]
      have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by rw [lo _ ho]; omega) (by rw [lo _ ho]; omega)
      rw [hd, v4 hev] at this
      rcases y1.dvd_mul.1 (h.trans this) with h3 | h3
      · have := hk y _ _ y2 (by omega) h3; omega
      · rcases y1.dvd_mul.1 h3 with h3 | h3
        · exact hnq y _ y1 y2 (by omega) h3
        · have := hk y _ _ y2 (by omega) h3; omega
    · have o2 : ordTwo d.val = n := by rw [hd]; simp only [ordTwo, if_pos hodd]
      have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by rw [lo _ hodd]; omega) (by rw [lo _ hodd]; omega)
      rw [hd, v3 hodd] at this
      have := hk y _ _ y2 (by omega) (h.trans this); omega
  have o2 : ordTwo d.val = if Odd n then n else n - 1 := by rw [hd]; rfl
  have o2le : ordTwo d.val ≤ n ∧ 3 ≤ ordTwo d.val := by
    rw [o2]; split_ifs with h
    · omega
    · have : n ≠ 3 := by rintro rfl; exact h (by decide)
      omega
  refine adjacency_of (fun u hu ↦ ⟨by omega, (hsub u _ (ho1 u hu)).trans (hprod n (by omega) le_rfl),
      fun x hx h ↦ odd_p h2 (by omega) (h.trans (c1 u hu x hx))⟩)
    (fun u hu ↦ ⟨o2le.2, (hsub u _ (ho2 u hu)).trans (hprod' _ (by omega) o2le.1),
      fun hne x hx h ↦ ?_⟩) (by omega)
    (fun u₁ u₂ hu1 hu2 x y hx hy r hr h h' ↦ ?_) (fun y hy ↦ ⟨?_, ?_, fun u hu ↦ ⟨?_, hyu y u hy hu⟩,
      fun u hu ↦ ⟨?_, ?_, fun he ↦ ?_⟩⟩)
  · have hodd : Odd n := Nat.not_even_iff_odd.1 fun h ↦ hne (hns.2 h)
    rw [if_pos hodd] at o2
    have := cent u x _ hu.1 hx ((ho2 u hu).trans o2) (by rw [lo _ hodd]; omega) (by rw [lo _ hodd]; omega)
    rw [hd, v3 hodd] at this
    exact odd_m h2 (by omega) (by omega) (h.trans this)
  · rcases Nat.even_or_odd n with hev | hodd
    · rw [if_neg (Nat.not_odd_iff_even.2 hev)] at o2
      have ho : Odd (n - 1) := Nat.Even.sub_odd (by omega) hev odd_one
      have := cent u₂ y _ hu2.1 hy ((ho2 u₂ hu2).trans o2) (by rw [lo _ ho]; omega) (by rw [lo _ ho]; omega)
      rw [hd, v4 hev] at this
      exact cop_B_even h2 hr hev (by omega) (by omega) (h.trans (c1 u₁ hu1 x hx)) (.inr rfl)
        (h'.trans this)
    · rw [if_pos hodd] at o2
      have := cent u₂ y _ hu2.1 hy ((ho2 u₂ hu2).trans o2) (by rw [lo _ hodd]; omega) (by rw [lo _ hodd]; omega)
      rw [hd, v3 hodd] at this
      exact cop_B_odd h2 hr (by omega) (by omega) (h.trans (c1 u₁ hu1 x hx)) (h'.trans this)
  · exact five_le (hoy y hy).1 (x := (q.card : ZMod y)) (by rw [(hoy y hy).2]; omega)
  · exact (hsub y _ ((hoy y hy).2.trans e2)).trans (hprod (n - 1) (by omega) (by omega))
  · rintro rfl
    have := (hoy y hy).2.symm.trans (ho2 y hu)
    omega
  · rintro rfl
    have := (hoy u hy).2.symm.trans (ho1 u hu)
    omega
  · refine nonadj_of_cent hu.1 (hoy y hy).1 fun x hx h ↦ ?_
    rcases hu.1.dvd_mul.1 (h.trans (cy y hy x hx)) with h3 | h3
    · have h4 : u ∣ q.card ^ (2 * (n - 1)) - 1 := by
        have e := Nat.sq_sub_sq (q.card ^ (n - 1)) 1
        rw [one_pow, ← pow_mul, mul_comm (n - 1)] at e
        rw [e]; exact h3.mul_right _
      have := hk u _ _ (ho1 u hu) (by omega) h4; omega
    · rcases hu.1.dvd_mul.1 h3 with h3 | h3
      · exact hnq u _ hu.1 (ho1 u hu) (by omega) h3
      · have := hk u _ _ (ho1 u hu) (by omega) h3; omega
  · exact (no_common hu.1 (hoy y hy).1 fun x z hx hz r hr h h' ↦
      cop_B_even h2 hr (hns.1 he) (by omega) (by omega) (h.trans (c1 u hu x hx)) (.inl rfl)
        (h'.trans (cy y hy z hz))).2

theorem iii_adjacency : III_adjacency := by
  intro hO hS d hd
  obtain ⟨hv, hc⟩ := inA_valid hd
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
  change AdjConcl d
  cases hdv : d.val with
  | A n q =>
    rw [hdv] at hd hc hv
    refine adjacency_A hO d n q (.inl hdv) (by simpa using hc) ?_
    simp only [InA, InA', InB, or_false, false_or] at hd; omega
  | twistedA n q =>
    rw [hdv] at hd hc hv
    refine adjacency_A hO d n q (.inr hdv) (by simpa using hc) ?_
    simp only [InA, InA', InB, or_false, false_or] at hd; omega
  | B n q =>
    rw [hdv] at hd hc hv
    refine adjacency_B hO hS d n q hdv (by simpa using hc) ?_
    simp only [InA, InA', InB, or_false, false_or] at hd; omega
  | D n q =>
    rw [hdv] at hd hc hv
    exact adjacency_D hO hS d n q (.inl hdv) (by simpa using hc) hv.1
  | twistedD n q =>
    rw [hdv] at hd hc hv
    exact adjacency_D hO hS d n q (.inr hdv) (by simpa using hc) hv.1
  | _ => rw [hdv] at hd; simp only [InA, InA', InB, or_self] at hd

end Kourovka.Blueprint
