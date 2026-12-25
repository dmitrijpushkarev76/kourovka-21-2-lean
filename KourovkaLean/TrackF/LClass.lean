import KourovkaLean.TrackF.LAlt

/-!
# TEXT L, Lemma 6.1: the class parts of `|S|`
-/

namespace Kourovka.Blueprint

open Allowed Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex)

namespace TF

theorem mem_Jfin {F : Item4.Family} {n k : ℕ} (hn : 1 ≤ n) (hL : Item4.L F n ≤ n) :
    k ∈ Jfin F n ↔ k ∈ Item4.J F n := by
  rw [Jfin, mem_filter, TrackE.J_iff, mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨h1, h2⟩ := h
  rw [Item4.eta] at h1 h2
  split_ifs at h1 h2 with ho
  · omega
  · rw [Nat.not_odd_iff] at ho; omega

theorem idx_eq {F : Item4.Family} {d : LieTypeIndex} {n : ℕ} (h : FamIdx F d n) (x : ℕ) :
    Item4.index d.characteristic d.fieldExponent x = orderOf (d.fieldOrder : ZMod x) := by
  rw [Item4.index, ← (TrackE.fam_facts h).2.1]

/-- For a prime `x` of class `k ∈ J`: `v_x(|S|) = v_x(Φ_k(q)) ≥ 1`. -/
theorem class_val {F : Item4.Family} {d : LieTypeIndex} {n k x : ℕ} (h : FamIdx F d n)
    (hk : k ∈ Item4.J F n) (hx : x.Prime) (ho : orderOf (d.fieldOrder : ZMod x) = k) :
    (lieOrder d).factorization x = (Phi k d.fieldOrder).factorization x ∧
      1 ≤ (Phi k d.fieldOrder).factorization x := by
  obtain ⟨hq3, hodd⟩ := fam_q h
  obtain ⟨hR, -, -⟩ := TrackE.fam_facts h
  have hq0 : 0 < d.fieldOrder := by omega
  have hk3 := ((i_15 F _ _ n hR).2.2 k hk).1
  have hi : Item4.index d.characteristic d.fieldExponent x = k := by rw [idx_eq h, ho]
  have hx3 := (Item4.index_facts hR hx (by omega)).2.1
  have h1 := (i_16 F d n h x hx (by rw [hi]; exact hk)).1
  rw [hi] at h1
  have h2 : (lieOrder d).factorization x =
      (d.fieldOrder ^ (2 * Item4.eta k) - 1).factorization x := Nat.pow_right_injective hx.two_le h1
  have hN : ∀ i, 0 < i → d.fieldOrder ^ i - 1 ≠ 0 := fun i hi ↦
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))).ne'
  have hv := Phi_val (b := d.fieldOrder) (by omega) (by omega : 0 < k) hx ho
  refine ⟨?_, ?_⟩
  · rw [h2, hv, Item4.eta]
    split_ifs with hko
    · -- `k` odd: `x ∤ q^k + 1`
      have h5 : x ∣ d.fieldOrder ^ k - 1 := (ord_dvd_iff hq0).2 (by rw [ho])
      have h6 : 1 ≤ d.fieldOrder ^ k := Nat.one_le_pow _ _ hq0
      have h7 : d.fieldOrder ^ (2 * k) - 1 = (d.fieldOrder ^ k - 1) * (d.fieldOrder ^ k + 1) := by
        rw [mul_comm 2 k, pow_mul]
        generalize d.fieldOrder ^ k = Q at h6 ⊢
        obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le h6
        rw [show (1 + Q) ^ 2 = 1 + Q * (1 + Q + 1) by ring, Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left]
      rw [h7, Nat.factorization_mul (hN k (by omega)) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (n := d.fieldOrder ^ k + 1), add_zero]
      intro h8
      have h9 := Nat.dvd_sub h8 h5
      rw [show d.fieldOrder ^ k + 1 - (d.fieldOrder ^ k - 1) = 2 by omega] at h9
      have := Nat.le_of_dvd two_pos h9
      omega
    · rw [Nat.mul_div_cancel' (Nat.not_odd_iff_even.1 hko).two_dvd]
  · rw [hv]
    exact (hx.dvd_iff_one_le_factorization (hN k (by omega))).1 ((ord_dvd_iff hq0).2 (by rw [ho]))

theorem mem_classSet {k b x : ℕ} (hb : 2 ≤ b) (hk : 0 < k) :
    x ∈ (cycAt k b).primeFactors.filter (fun x ↦ orderOf (b : ZMod x) = k) ↔
      x.Prime ∧ orderOf (b : ZMod x) = k := by
  rw [mem_filter, Nat.mem_primeFactors]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_, (Phi_pos hb hk).ne'⟩, h.2⟩⟩
  refine (h.1.dvd_iff_one_le_factorization (Phi_pos hb hk).ne').2 ?_
  rw [Phi_val hb hk h.1 h.2]
  exact (h.1.dvd_iff_one_le_factorization
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))).ne').1
      ((ord_dvd_iff (by omega)).2 (by rw [h.2]))

theorem coprime_classPart {b k k' : ℕ} (hne : k ≠ k') :
    Nat.Coprime (classPart k b) (classPart k' b) := by
  refine Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨h3, h4⟩ := mem_filter.1 hy
  refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h1)
    (Nat.prime_of_mem_primeFactors h3)).2 ?_)
  rintro rfl
  exact hne (h2.symm.trans h4)

/-- If `v_x(Φ_k(b)) ≤ v_x(N)` for the primes of the class `k`, then `Z_k(b) ∣ N`. -/
theorem classPart_dvd {b k N : ℕ} (hN : N ≠ 0)
    (h : ∀ x, x.Prime → orderOf (b : ZMod x) = k → (cycAt k b).factorization x ≤ N.factorization x) :
    classPart k b ∣ N := by
  refine prod_dvd_of_isRelPrime (fun x hx y hy hxy ↦ ?_) fun x hx ↦ ?_
  · refine Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.pow _ _ ((Nat.coprime_primes ?_ ?_).2 hxy))
    · exact Nat.prime_of_mem_primeFactors (mem_filter.1 hx).1
    · exact Nat.prime_of_mem_primeFactors (mem_filter.1 hy).1
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have hp := Nat.prime_of_mem_primeFactors h1
    exact (hp.pow_dvd_iff_le_factorization hN).2 (h x hp h2)

theorem classPart_pos {k b : ℕ} : 0 < classPart k b :=
  prod_pos fun x hx ↦ pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hx).1).pos _

end TF

open TF

theorem l_61_num : L_61_num := by
  intro F d n h k hk
  obtain ⟨hR, -, -⟩ := TrackE.fam_facts h
  have hL := hR.L_ge
  have hn := hR.n_ge
  have hkJ := (mem_Jfin (by omega) hL.2.1).1 hk
  obtain ⟨hq3, hodd⟩ := fam_q h
  have hk3 := ((i_15 F _ _ n hR).2.2 k hkJ).1
  have hs : (lieOrder d).primeFactors.filter (fun x ↦ orderOf (d.fieldOrder : ZMod x) = k) =
      (cycAt k d.fieldOrder).primeFactors.filter (fun x ↦ orderOf (d.fieldOrder : ZMod x) = k) := by
    ext x
    rw [mem_classSet (by omega) (by omega), mem_filter, Nat.mem_primeFactors]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h1 ↦ ⟨⟨h1.1, ?_, fam_order_ne h⟩, h1.2⟩⟩
    refine (h1.1.dvd_iff_one_le_factorization (fam_order_ne h)).2 ?_
    obtain ⟨h2, h3⟩ := class_val h hkJ h1.1 h1.2
    omega
  rw [hs, classPart]
  refine prod_congr rfl fun x hx ↦ ?_
  obtain ⟨h1, h2⟩ := (mem_classSet (by omega) (by omega)).1 hx
  rw [(class_val h hkJ h1 h2).1]; rfl

theorem l_61 : L_61 := by
  intro hO hS F d n h G _ hG
  haveI := d.finite
  haveI := InCl.finite hG
  obtain ⟨hR, -, -⟩ := TrackE.fam_facts h
  have hL := hR.L_ge
  have hn := hR.n_ge
  have hJ : ∀ k, k ∈ Jfin F n ↔ k ∈ Item4.J F n := fun k ↦ mem_Jfin (by omega) hL.2.1
  have hGS : Nat.card (Rbar G) * Nat.card (Kourovka.solvableRadical G) = lieOrder d.val := by
    rw [← hO d, ← hG.1]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  have hB0 : Nat.card (Rbar G) ≠ 0 := Nat.card_pos.ne'
  have hK0 : Nat.card (Kourovka.solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  -- the classes that do not meet `|K|`
  have key : ∀ k ∈ Item4.J F n, (∀ x, HasClass d.val k x → ¬ x ∣ Nat.card (Kourovka.solvableRadical G)) →
      classPart k d.val.fieldOrder ∣ Nat.card (Rbar G) := by
    intro k hk hno
    refine classPart_dvd hB0 fun x hx ho ↦ ?_
    have h1 := (class_val h hk hx ho).1
    rw [← hGS, Nat.factorization_mul hB0 hK0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hno x ⟨hx, by rw [idx_eq h, ho]⟩), add_zero] at h1
    exact h1.symm.le
  obtain ⟨k₀, hk₀, h0⟩ : ∃ k₀ ∈ Jfin F n, ∀ k ∈ Jfin F n, k ≠ k₀ →
      ∀ x, HasClass d.val k x → ¬ x ∣ Nat.card (Kourovka.solvableRadical G) := by
    by_cases hc : ∃ k ∈ Jfin F n, ∃ x, HasClass d.val k x ∧
        x ∣ Nat.card (Kourovka.solvableRadical G)
    · obtain ⟨k₀, hk₀, y, hy, hyK⟩ := hc
      exact ⟨k₀, hk₀, fun k hk hne x hx hxK ↦ hne
        (i_38 hO hS F d n h G hG k ((hJ k).1 hk) k₀ ((hJ k₀).1 hk₀) x y hx hy hxK hyK)⟩
    · push Not at hc
      exact ⟨2 * Item4.L F n, (hJ _).2 (Item4.two_L_mem hR), fun k hk _ x hx ↦ hc k hk x hx⟩
  have hdiv : ∏ k ∈ (Jfin F n).erase k₀, classPart k d.val.fieldOrder ∣ Nat.card (Rbar G) := by
    refine prod_dvd_of_isRelPrime
      (fun k _ k' _ hne ↦ Nat.coprime_iff_isRelPrime.1 (coprime_classPart hne)) fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hk
    exact key k ((hJ k).1 h2) (h0 k h2 h1)
  refine ⟨⟨k₀, hk₀, hdiv⟩, ?_⟩
  rw [classProd, ← mul_prod_erase _ _ hk₀]
  have h1 : classPart k₀ d.val.fieldOrder ≤ (Jfin F n).sup fun k ↦ classPart k d.val.fieldOrder :=
    le_sup (f := fun k ↦ classPart k d.val.fieldOrder) hk₀
  refine le_trans ?_ (Nat.le_of_dvd Nat.card_pos hdiv)
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right _ h1

end Kourovka.Blueprint
