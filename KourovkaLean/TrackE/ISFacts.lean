import KourovkaLean.TrackE.IFacts

/-!
# `I_18`, `I_SFacts`
-/

namespace Kourovka.Blueprint

open Finset Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TrackE

theorem fam_isCl {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) : IsCl d n := by
  cases F with
  | BC => obtain ⟨hn, q, hq, h | h⟩ := h
          · exact ⟨by omega, q, hq, .inl h⟩
          · exact ⟨by omega, q, hq, .inr (.inl h)⟩
  | Dplus => obtain ⟨hn, -, q, hq, h⟩ := h; exact ⟨by omega, q, hq, .inr (.inr (.inl h))⟩

theorem sp_zero (q : ℕ) : spOrder q 0 = 1 := by simp [spOrder]

theorem omega_zero (plus : Prop) [Decidable plus] (q : ℕ) : omegaOrder plus q 0 = 1 := by
  simp [omegaOrder]

/-- `|Isom(C_V(x))|` in the small cases. -/
theorem iso_cases {d : LieTypeIndex} {n k : ℕ} (hd : IsCl d n) (hS : SmallU d n k) :
    isoOrder d k = 1 ∨ isoOrder d k = d.fieldOrder - 1 ∨ isoOrder d k = d.fieldOrder + 1 := by
  obtain ⟨hn, q, -, h⟩ := hd
  have h1 : Nat.lcm 2 k = 2 * n → n - Nat.lcm 2 k / 2 = 0 := fun h ↦ by omega
  have h2 : Nat.lcm 2 k + 2 = 2 * n → n - Nat.lcm 2 k / 2 = 1 := fun h ↦ by omega
  rcases h with rfl | rfl | rfl | rfl
  · rcases hS with h | ⟨-, q', h | h⟩
    · left; change spOrder q.card (n - Nat.lcm 2 k / 2) = 1; rw [h1 h, sp_zero]
    · cases h
    · cases h
  · rcases hS with h | ⟨-, q', h | h⟩
    · left; change spOrder q.card (n - Nat.lcm 2 k / 2) = 1; rw [h1 h, sp_zero]
    · cases h
    · cases h
  · change omegaOrder (Odd k) q.card (n - Nat.lcm 2 k / 2) = 1 ∨
      omegaOrder (Odd k) q.card (n - Nat.lcm 2 k / 2) = q.card - 1 ∨
        omegaOrder (Odd k) q.card (n - Nat.lcm 2 k / 2) = q.card + 1
    rcases hS with h | ⟨h, -⟩
    · left; rw [h1 h, omega_zero]
    · right; rw [h2 h, omega_one]; split_ifs
      exacts [.inl rfl, .inr rfl]
  · change omegaOrder (Even k) q.card (n - Nat.lcm 2 k / 2) = 1 ∨
      omegaOrder (Even k) q.card (n - Nat.lcm 2 k / 2) = q.card - 1 ∨
        omegaOrder (Even k) q.card (n - Nat.lcm 2 k / 2) = q.card + 1
    rcases hS with h | ⟨h, -⟩
    · left; rw [h1 h, omega_zero]
    · right; rw [h2 h, omega_one]; split_ifs
      exacts [.inl rfl, .inr rfl]

/-- **(1.7)**: `p` is not adjacent to a prime with a small `C_V(x)`. -/
theorem p_not_adj (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (hd : IsCl d.val n) {u : ℕ} (hu : u.Prime)
    (hlt : n < Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)))
    (hSm : SmallU d.val n (orderOf (d.val.fieldOrder : ZMod u))) :
    Nonadjacent d.Group d.val.characteristic u := by
  rintro ⟨s, hs⟩
  haveI : Finite d.Group := d.finite
  have hp := d.val.characteristic_prime
  have hq : d.val.fieldOrder = d.val.characteristic ^ d.val.fieldExponent :=
    d.fieldOrder_eq_characteristic_pow
  have hpq : d.val.characteristic ∣ d.val.fieldOrder := by
    rw [hq]; exact dvd_pow_self _ d.val.fieldExponent_pos.ne'
  have hq0 : 0 < d.val.fieldOrder := by rw [hq]; exact pow_pos hp.pos _
  have hs0 : 0 < orderOf s := orderOf_pos s
  have h1 : orderOf (s ^ d.val.characteristic) = u := by
    rw [orderOf_pow_of_dvd hp.ne_zero (by rw [hs]; exact dvd_mul_right _ _), hs]
    exact Nat.mul_div_cancel_left _ hp.pos
  have h2 : orderOf (s ^ u) = d.val.characteristic := by
    rw [orderOf_pow_of_dvd hu.ne_zero (by rw [hs]; exact dvd_mul_left _ _), hs]
    exact Nat.mul_div_cancel _ hu.pos
  have h3 := cl_centralizer hO hS d n hd u _ hu h1 hlt hSm
  have h4 : s ^ u ∈ Subgroup.centralizer {s ^ d.val.characteristic} :=
    Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl s).pow_pow _ _).eq
  have h5 : d.val.characteristic ∣ centOdd d.val (orderOf (d.val.fieldOrder : ZMod u)) := by
    refine dvd_trans ?_ h3
    have h6 := Subgroup.orderOf_dvd_natCard _ h4
    rwa [h2] at h6
  rw [centOdd] at h5
  have hn := hd.1
  rcases hp.dvd_mul.1 h5 with h6 | h6
  · rw [cycOrder] at h6
    split_ifs at h6
    · exact not_dvd_add hp hpq (by omega) h6
    · exact not_dvd_sub hp hpq hq0 (by omega) h6
  · rcases iso_cases hd hSm with h | h | h <;> rw [h] at h6
    · exact hp.one_lt.ne' (Nat.dvd_one.1 h6)
    · exact not_dvd_sub (k := 1) hp hpq hq0 one_ne_zero (by rwa [pow_one])
    · exact not_dvd_add (k := 1) hp hpq one_ne_zero (by rwa [pow_one])

/-- The classes `2L`, and `L` for `L` odd. -/
theorem class_small {F : Item4.Family} {d : LieTypeIndex} {n k : ℕ} (h : FamIdx F d n)
    (hk : k = 2 * Item4.L F n ∨ (Odd (Item4.L F n) ∧ k = Item4.L F n)) :
    Nat.lcm 2 k = 2 * Item4.L F n ∧ n < Nat.lcm 2 k ∧ SmallU d n k := by
  obtain ⟨hR, -, -⟩ := fam_facts h
  have hL := hR.L_ge
  have hn := hR.n_ge
  have h1 : Nat.lcm 2 k = 2 * Item4.L F n := by
    rcases hk with rfl | ⟨ho, rfl⟩
    · exact Nat.lcm_eq_right (dvd_mul_right _ _)
    · exact Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho)
  refine ⟨h1, by rw [h1]; omega, ?_⟩
  cases F with
  | BC => left; exact h1
  | Dplus =>
    obtain ⟨-, -, q, -, h⟩ := h
    refine .inr ⟨?_, q, .inl h⟩
    rw [h1]; change 2 * (n - 1) + 2 = 2 * n; omega

theorem pow_mod_four {q : ℕ} (h : q % 4 = 1) (j : ℕ) : q ^ j % 4 = 1 := by
  simp [Nat.pow_mod, h]

theorem pow_mod_four_even {q : ℕ} (h : Odd q) {j : ℕ} (hj : Even j) : q ^ j % 4 = 1 := by
  obtain ⟨k, hk⟩ := hj
  have h1 : q ^ 2 % 4 = 1 := by
    have : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := h; omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  rw [hk, ← two_mul, pow_mul]; exact pow_mod_four h1 k

theorem pow_mod_four_odd {q : ℕ} (h : q % 4 = 3) {j : ℕ} (hj : Odd j) : q ^ j % 4 = 3 := by
  obtain ⟨k, hk⟩ := hj
  have h1 : (q ^ 2) ^ k % 4 = 1 := pow_mod_four (by simp [Nat.pow_mod, h]) k
  rw [hk, pow_succ, pow_mul, Nat.mul_mod, h1, h]

end TrackE

open TrackE

theorem i_18 : I_18 := by
  constructor
  · intro F p f n hR
    have h1 := Item4.uStar_cases hR
    refine ⟨?_, h1.imp id fun h ↦ ⟨h.2, h.1⟩⟩
    rcases h1 with h | ⟨ho, h⟩ <;> rw [h]
    · exact Item4.two_L_mem hR
    · exact Item4.L_mem hR ho
  · intro hO hS F d n h u hu hk
    obtain ⟨hR, hq, hodd⟩ := fam_facts h
    have hcl := fam_isCl h
    have hL := hR.L_ge
    have hc := Item4.uStar_cases hR
    rw [Item4.index, ← hq] at hk
    rw [← hk] at hc
    obtain ⟨h1, h2, h3⟩ := class_small h hc
    have hq4 : d.val.fieldOrder % 4 = 1 ∨ d.val.fieldOrder % 4 = 3 := by
      obtain ⟨k, hk⟩ := hodd; omega
    have hq0 : 0 < d.val.fieldOrder := by omega
    refine ⟨?_, p_not_adj hO hS d n hcl hu h2 h3, ?_⟩
    · -- the two conditions modulo 4
      set k := orderOf (d.val.fieldOrder : ZMod u)
      have key : ¬ 4 ∣ cycOrder d.val.fieldOrder k ∧ ¬ 4 ∣ isoOrder d.val k := by
        have hcyc : ∀ m, k = 2 * m → cycOrder d.val.fieldOrder k = d.val.fieldOrder ^ m + 1 := by
          intro m hm
          rw [cycOrder, if_pos (by rw [hm]; exact even_two_mul m),
            Nat.lcm_eq_right (by rw [hm]; exact dvd_mul_right _ _), hm,
            Nat.mul_div_cancel_left _ two_pos]
        have hcyc' : Odd k → cycOrder d.val.fieldOrder k = d.val.fieldOrder ^ k - 1 := by
          intro ho
          rw [cycOrder, if_neg (Nat.not_even_iff_odd.2 ho),
            Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho), Nat.mul_div_cancel_left _ two_pos]
        cases F with
        | BC =>
          have hiso : isoOrder d.val k = 1 := by
            have e1 : n - Nat.lcm 2 k / 2 = 0 := by
              rw [h1]; change n - 2 * n / 2 = 0; omega
            obtain ⟨-, q, -, h | h⟩ := h <;> rw [h] <;>
              · change spOrder q.card (n - Nat.lcm 2 k / 2) = 1
                rw [e1, sp_zero]
          refine ⟨?_, by rw [hiso]; norm_num⟩
          rw [Item4.uStar, ← hq] at hk
          split_ifs at hk with hc'
          · rw [hcyc n hk]
            have : d.val.fieldOrder ^ n % 4 = 1 := hc'.elim (pow_mod_four_even hodd)
              fun h ↦ pow_mod_four h n
            omega
          · push Not at hc'
            have hno : Odd n := by simpa using hc'.1
            rw [hcyc' (by rw [hk]; exact hno)]
            have := pow_mod_four_odd (q := d.val.fieldOrder) (by omega) (show Odd k by rw [hk]; exact hno)
            omega
        | Dplus =>
          have hn := hR.n_ge
          have e1 : n - Nat.lcm 2 k / 2 = 1 := by
            rw [h1]; change n - 2 * (n - 1) / 2 = 1; omega
          have hiso : isoOrder d.val k = if Odd k then d.val.fieldOrder - 1 else d.val.fieldOrder + 1 := by
            obtain ⟨-, -, q, -, h⟩ := h
            rw [h]
            change omegaOrder (Odd k) q.card (n - Nat.lcm 2 k / 2) = _
            rw [e1, omega_one]; rfl
          rw [hiso]
          rw [Item4.uStar, ← hq] at hk
          split_ifs at hk with hc'
          · have hk' : k = 2 * (n - 1) := by omega
            rw [hcyc _ hk', if_neg (by rw [hk', Nat.not_odd_iff_even]; exact even_two_mul _)]
            have := pow_mod_four hc' (n - 1)
            constructor <;> omega
          · have hno : Odd k := by
              obtain ⟨m, hm⟩ := hR.n_range.2
              exact ⟨m - 1, by omega⟩
            rw [hcyc' hno, if_pos hno]
            have := pow_mod_four_odd (q := d.val.fieldOrder) (by omega) hno
            constructor <;> omega
      exact cl_two hO hS d n hcl u hu h2 h3 key.1 key.2
    · have hpos : 0 < orderOf (d.val.fieldOrder : ZMod u) := lcm_pos_order h2
      have h4 := primitive_prime_dvd hu hpos rfl
      have hu2 := ne_two (by have := hR.n_ge; omega) h2
      have hu1 := hu.two_le
      rcases hc with hc | ⟨ho, hc⟩
      · have := Nat.le_of_dvd (by omega) h4
        omega
      · rw [hc] at h4
        have h5 : 2 ∣ u - 1 := by obtain ⟨k, hk⟩ := hu.odd_of_ne_two hu2; omega
        have h6 := Nat.le_of_dvd (by omega) (Nat.lcm_dvd h5 h4)
        rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho)] at h6
        omega

theorem i_SFacts : I_SFacts := by
  intro hO hS F d n h
  obtain ⟨hR, hq, hodd⟩ := fam_facts h
  have hcl := fam_isCl h
  have hp := hR.prime
  have hn := hR.n_ge
  refine ⟨hR, ?_⟩
  have hidx : ∀ x, Item4.index d.val.characteristic d.val.fieldExponent x =
      orderOf (d.val.fieldOrder : ZMod x) := fun x ↦ by rw [Item4.index, ← hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ho := fam_order h
    rw [hO d, ← hq]
    cases F <;> exact ho
  · intro x k hx
    obtain ⟨h1, h2⟩ := cl_p_elements hO hS d n hcl
    have h3 := h1 x fun r hr hd ↦ by
      rw [hx] at hd
      exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hd)
    rw [hx] at h3
    have h4 := Nat.le_of_dvd (pow_pos hp.pos _) h3
    have hD := natDim_le d.val n
    set c := Nat.clog d.val.characteristic (natDim d.val n)
    have hc : 1 ≤ c := Nat.clog_pos hp.one_lt (by omega)
    calc d.val.characteristic ^ k ≤ d.val.characteristic ^ c := h4
      _ = d.val.characteristic * d.val.characteristic ^ (c - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ < d.val.characteristic * natDim d.val n := Nat.mul_lt_mul_of_pos_left h2 hp.pos
      _ ≤ _ := Nat.mul_le_mul_left _ hD.2
  · rintro rfl x hx hxn
    rw [hidx] at hxn
    exact i_13_sq hO hS d n h x hx hxn
  · intro x y hx hy hxJ hyJ hne
    rw [hidx] at hxJ hyJ hne
    rw [hidx] at hne
    exact cl_J hO hS d n hcl x y hx hy (by rw [eta_lcm]; exact hxJ.1) (by rw [eta_lcm]; exact hyJ.1) hne
  · intro x hx hk
    rw [hidx] at hk
    obtain ⟨-, h2, h3⟩ := class_small h hk
    exact p_not_adj hO hS d n hcl hx h2 h3

end Kourovka.Blueprint
