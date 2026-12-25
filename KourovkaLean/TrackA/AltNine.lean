import KourovkaLean.TrackA.AltSmall
import KourovkaLean.TrackA.AltCount

/-!
# Vol. II, Part II, section II.3, n = 9: no normal subgroup of index 2 or 3
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

set_option maxRecDepth 100000

section Core
variable {T : Type} [Group T] [Finite T]

/-- The map `(g C(y), x) ↦ g y x g⁻¹`. -/
noncomputable def partMap (y : T) (z : (T ⧸ centralizer {y}) × centralizer {y}) : T :=
  z.1.out * (y * z.2) * z.1.out⁻¹

theorem partMap_pow {y : T} (e : ℕ) (hy : y ^ e = y)
    (z : (T ⧸ centralizer {y}) × centralizer {y}) (hz : z.2 ^ e = 1) :
    partMap y z ^ e = z.1.out * y * z.1.out⁻¹ := by
  have hc : Commute y (z.2 : T) := (mem_centralizer_singleton_iff.1 z.2.2).symm
  have hz' : (z.2 : T) ^ e = 1 := by simpa using congrArg Subtype.val hz
  rw [partMap, conj_pow, hc.mul_pow, hy, hz', mul_one]

theorem out_conj_injective {y : T} {q q' : T ⧸ centralizer {y}}
    (h : q.out * y * q.out⁻¹ = q'.out * y * q'.out⁻¹) : q = q' := by
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    mem_centralizer_singleton_iff]
  calc q.out⁻¹ * q'.out * y = q.out⁻¹ * (q'.out * y * q'.out⁻¹) * q'.out := by group
    _ = q.out⁻¹ * (q.out * y * q.out⁻¹) * q'.out := by rw [h]
    _ = y * (q.out⁻¹ * q'.out) := by group

/-- Frobenius' theorem bounds below the number of elements of order divisible by 3 in the section of
a 3-element `y`. In the extreme case there is one class of 3-elements. -/
theorem step_A (hF : Ext_FrobeniusCount) (hc : Nat.card T = 60480)
    (h1 : Nat.card {t : T // 3 ∣ orderOf t} ≤ 2240) (y : T) (hy1 : y ≠ 1) (hy : y ^ 27 = 1) :
    27 ∣ Nat.card (centralizer {y}) ∧
      ∀ z : T, z ≠ 1 → z ^ 27 = 1 → ∃ g : T, z = g * y * g⁻¹ := by
  set C := centralizer {y} with hC
  have hC0 : Nat.card C ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, k, hk3, hak⟩ := Nat.exists_eq_pow_mul_and_not_dvd hC0 3 (by norm_num)
  have hk0 : k ≠ 0 := by rintro rfl; exact hk3 (dvd_zero _)
  have hidx : C.index * (3 ^ a * k) = 60480 := by rw [← hak, ← hc, mul_comm, C.card_mul_index]
  have ha3 : a ≤ 3 := by
    by_contra h
    have : 3 ^ 4 ∣ 60480 := ((pow_dvd_pow 3 (by omega)).trans (Dvd.intro _ rfl)).trans
      (Dvd.intro_left _ hidx)
    exact absurd this (by decide +kernel)
  have hcop : Nat.Coprime 27 k := by
    have : Nat.Coprime (3 ^ 3) k := Nat.Coprime.pow_left 3
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk3)
    simpa using this
  obtain ⟨e, he1, he2⟩ := Nat.chineseRemainder hcop 1 0
  have hke : k ∣ e := (Nat.modEq_zero_iff_dvd).1 he2
  have pow3 : ∀ z : T, z ^ 27 = 1 → z ^ e = z := by
    intro z hz
    have := (pow_eq_pow_iff_modEq (x := z) (n := e) (m := 1)).2
      (he1.of_dvd (orderOf_dvd_of_pow_eq_one hz))
    simpa using this
  have hye := pow3 y hy
  have ord3 : ∀ z : T, z ≠ 1 → z ^ 27 = 1 → 3 ∣ orderOf z := by
    intro z hz1 hz
    have h2 : orderOf z ∣ 3 ^ 3 := orderOf_dvd_of_pow_eq_one hz
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h2
    rw [hj]
    refine dvd_pow_self 3 ?_
    rintro rfl
    exact hz1 (orderOf_eq_one_iff.1 (by simpa using hj))
  have pk : ∀ x : {x : C // x ^ k = 1}, x.1 ^ e = 1 := by
    intro x
    obtain ⟨m, rfl⟩ := hke
    rw [pow_mul, x.2, one_pow]
  let Φ : (T ⧸ C) × {x : C // x ^ k = 1} → {t : T // 3 ∣ orderOf t} := fun z ↦
    ⟨partMap y (z.1, z.2.1), by
      have h2 := partMap_pow e hye (z.1, z.2.1) (pk z.2)
      have h3 : 3 ∣ orderOf (z.1.out * y * z.1.out⁻¹) := by
        have h4 : orderOf (z.1.out * y * z.1.out⁻¹) = orderOf y := by
          simpa using (MulAut.conj z.1.out).orderOf_eq y
        rw [h4]; exact ord3 y hy1 hy
      rw [← h2] at h3
      exact h3.trans (orderOf_pow_dvd e)⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨q, x⟩ ⟨q', x'⟩ h
    have h0 : partMap y (q, x.1) = partMap y (q', x'.1) := congrArg Subtype.val h
    have h2 := partMap_pow e hye (q, x.1) (pk x)
    have h3 := partMap_pow e hye (q', x'.1) (pk x')
    rw [h0, h3] at h2
    have hq : q' = q := out_conj_injective h2
    subst hq
    have h4 : (x.1 : T) = x'.1 := by
      have h5 : q'.out * (y * x.1) * q'.out⁻¹ = q'.out * (y * x'.1) * q'.out⁻¹ := h0
      exact mul_left_cancel (mul_left_cancel (mul_right_cancel h5))
    exact Prod.ext rfl (Subtype.ext (Subtype.ext h4))
  have hkle : k ≤ Nat.card {x : C // x ^ k = 1} := by
    haveI : Nonempty {x : C // x ^ k = 1} := ⟨⟨1, one_pow k⟩⟩
    exact Nat.le_of_dvd Nat.card_pos (hF C k (by rw [hak]; exact dvd_mul_left k _))
  have hcΦ := Nat.card_le_card_of_injective Φ hinj
  have hprod : Nat.card ((T ⧸ C) × {x : C // x ^ k = 1}) =
      C.index * Nat.card {x : C // x ^ k = 1} := by rw [Nat.card_prod]; rfl
  have hle1 : C.index * k ≤ C.index * Nat.card {x : C // x ^ k = 1} := Nat.mul_le_mul_left _ hkle
  have ha : a = 3 := by
    by_contra h
    have h5 : 3 ^ a ≤ 9 := by
      calc 3 ^ a ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 := by norm_num
    have h6 : 60480 ≤ 9 * (C.index * k) := by
      rw [← hidx]
      calc C.index * (3 ^ a * k) = 3 ^ a * (C.index * k) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h5
    omega
  subst ha
  have h7 : C.index * k = 2240 := by
    have : 27 * (C.index * k) = 60480 := by rw [← hidx]; ring
    omega
  refine ⟨by rw [hak]; exact ⟨k, by norm_num⟩, fun z hz1 hz ↦ ?_⟩
  have hbij : Function.Bijective Φ :=
    (Nat.bijective_iff_injective_and_card Φ).2 ⟨hinj, by omega⟩
  obtain ⟨⟨q, x⟩, hqx⟩ := hbij.2 ⟨z, ord3 z hz1 hz⟩
  have h8 : partMap y (q, x.1) = z := congrArg Subtype.val hqx
  have h9 := partMap_pow e hye (q, x.1) (pk x)
  rw [h8, pow3 z hz] at h9
  exact ⟨_, h9⟩

/-- Every nontrivial 3-element has order 3 and a centralizer of order 27; there is one class. -/
theorem step_B (hF : Ext_FrobeniusCount) (hc : Nat.card T = 60480)
    (h1 : Nat.card {t : T // 3 ∣ orderOf t} ≤ 2240) (h21 : ¬ ∃ x : T, orderOf x = 7 * 3) :
    ∀ y : T, y ≠ 1 → y ^ 27 = 1 → y ^ 3 = 1 ∧ Nat.card (centralizer {y}) = 27 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  intro y hy1 hy
  obtain ⟨h27, hconj⟩ := step_A hF hc h1 y hy1 hy
  have hy3 : y ^ 3 = 1 := by
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := T) 3 (by rw [hc]; norm_num)
    have hw3 : w ^ 3 = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
    obtain ⟨g, hg⟩ := hconj w (by rintro rfl; simp at hw)
      (by rw [show 27 = 3 * 9 by norm_num, pow_mul, hw3, one_pow])
    rw [hg, conj_pow] at hw3
    exact conj_eq_one_iff.1 hw3
  refine ⟨hy3, ?_⟩
  set C := centralizer {y} with hC
  have hci := C.card_mul_index
  rw [hc] at hci
  have h7 : ¬ 7 ∣ Nat.card C := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 hd
    exact h21 ⟨x * y, orderOf_mul_primes (by norm_num) Nat.prime_three (by norm_num)
      (by rw [Subgroup.orderOf_coe, hx]) (orderOf_eq_prime hy3 hy1)
      (mem_centralizer_singleton_iff.1 x.2)⟩
  -- the elements with `x^27 = 1`
  let f : Option (T ⧸ C) → {x : T // x ^ 27 = 1} := fun o ↦
    o.elim ⟨1, one_pow _⟩ fun q ↦ ⟨q.out * y * q.out⁻¹, by rw [conj_pow, hy]; simp⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | q) (_ | q') h
      · rfl
      · have h2 : (1 : T) = q'.out * y * q'.out⁻¹ := congrArg Subtype.val h
        exact absurd (conj_eq_one_iff.1 h2.symm) hy1
      · have h2 : q.out * y * q.out⁻¹ = (1 : T) := congrArg Subtype.val h
        exact absurd (conj_eq_one_iff.1 h2) hy1
      · have h2 : q.out * y * q.out⁻¹ = q'.out * y * q'.out⁻¹ := congrArg Subtype.val h
        exact congrArg some (out_conj_injective h2)
    · rintro ⟨x, hx⟩
      by_cases hx1 : x = 1
      · exact ⟨none, Subtype.ext hx1.symm⟩
      · obtain ⟨g, hg⟩ := hconj x hx1 hx
        refine ⟨some (QuotientGroup.mk g), Subtype.ext ?_⟩
        change (QuotientGroup.mk g : T ⧸ C).out * y * (QuotientGroup.mk g : T ⧸ C).out⁻¹ = x
        obtain ⟨c, hc'⟩ := QuotientGroup.mk_out_eq_mul C g
        have h2 : (c : T) * y = y * c := mem_centralizer_singleton_iff.1 c.2
        rw [hc', hg, mul_inv_rev, mul_assoc g, h2]
        group
  have hcard : C.index + 1 = Nat.card {x : T // x ^ 27 = 1} := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Finite.card_option]; rfl
  have hfr : 27 ∣ C.index + 1 := by
    rw [hcard]; exact hF T 27 (by rw [hc]; norm_num)
  obtain ⟨m, hm⟩ := h27
  have hmi : m * C.index = 2240 := by
    have : 27 * (m * C.index) = 60480 := by rw [← hci, hm]; ring
    omega
  have h7i : 7 ∣ C.index := by
    have : 7 ∣ Nat.card C * C.index := by rw [hci]; norm_num
    exact ((Nat.Prime.dvd_mul (by norm_num)).1 this).resolve_left h7
  have hidx : C.index = 2240 :=
    (by decide +kernel : ∀ c < 2241, c ∣ 2240 → 7 ∣ c → 27 ∣ c + 1 → c = 2240) _
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ hmi)))
      (Dvd.intro_left _ hmi) h7i hfr
  rw [hidx] at hci
  omega

/-- If `H = C(x)` has order 27, `x` has order 3 and `w ∈ H` is not central in `H`, some element of
`H` maps `w` to `w x`. -/
theorem exists_transvection (x w : T) (hx : orderOf x = 3) (hH : Nat.card (centralizer {x}) = 27)
    (hw : w ∈ centralizer {x}) (hnc : ¬ centralizer {x} ≤ centralizer {w}) :
    (∃ q ∈ centralizer {x}, q * w * q⁻¹ = w * x) ∧
      ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, ∃ i : ℕ, a * b = b * a * x ^ i := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set H := centralizer {x} with hHd
  have hxH : x ∈ H := mem_centralizer_singleton_iff.2 rfl
  let x' : H := ⟨x, hxH⟩
  have hx'Z : x' ∈ center H := mem_center_iff.2 fun g ↦
    Subtype.ext (mem_centralizer_singleton_iff.1 g.2)
  have hx'o : orderOf x' = 3 := by rw [Subgroup.orderOf_mk]; exact hx
  have hnc' : ¬ ∀ a b : H, a * b = b * a := by
    intro h
    exact hnc fun q hq ↦ mem_centralizer_singleton_iff.2 (congrArg Subtype.val (h ⟨q, hq⟩ ⟨w, hw⟩))
  have hZ : Nat.card (center H) = 3 := by
    have h3 : 3 ∣ Nat.card (center H) := by
      have := orderOf_dvd_natCard (⟨x', hx'Z⟩ : center H)
      rwa [Subgroup.orderOf_mk, hx'o] at this
    have h4 : Nat.card (center H) ∣ 3 ^ 3 := by
      have := card_subgroup_dvd_card (center H); rwa [hH] at this
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h4
    have hq := (center H).card_eq_card_quotient_mul_card_subgroup
    have hcyc : ¬ IsCyclic (H ⧸ center H) := fun h ↦ hnc' fun a b ↦ by
      haveI := h
      exact (isMulCommutative_of_isCyclic_quotient_center_self H).is_comm.comm a b
    interval_cases j
    · rw [hj'] at h3; norm_num at h3
    · simpa using hj'
    · exact absurd (isCyclic_of_prime_card (p := 3) (by rw [hH, hj'] at hq; omega)) hcyc
    · refine absurd ?_ hcyc
      haveI : Subsingleton (H ⧸ center H) := by
        rw [← Finite.card_le_one_iff_subsingleton]
        rw [hH, hj'] at hq; omega
      infer_instance
  have hZx : ∀ z ∈ center H, ∃ i : ℕ, z = x' ^ i := by
    have : zpowers x' = center H := eq_of_le_of_card_ge (by rwa [zpowers_le])
      (by rw [hZ, Nat.card_zpowers, hx'o])
    intro z hz
    rw [← this] at hz
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 hz
    exact ⟨i, hi.symm⟩
  have hab : ∀ a b : H, ∃ i : ℕ, a * b = b * a * x' ^ i := by
    intro a b
    have hq9 : Nat.card (H ⧸ center H) = 3 ^ 2 := by
      have hq := (center H).card_eq_card_quotient_mul_card_subgroup
      rw [hH, hZ] at hq; omega
    have h5 := (IsPGroup.commGroupOfCardEqPrimeSq hq9).mul_comm (QuotientGroup.mk b)
      (QuotientGroup.mk a)
    have h6 : (QuotientGroup.mk (b * a) : H ⧸ center H) = QuotientGroup.mk (a * b) := h5
    obtain ⟨i, hi⟩ := hZx _ (QuotientGroup.eq.1 h6)
    exact ⟨i, by rw [← hi]; group⟩
  constructor
  · obtain ⟨q, hq, hqw⟩ : ∃ q ∈ H, q * w ≠ w * q := by
      by_contra h
      push_neg at h
      exact hnc fun q hq ↦ mem_centralizer_singleton_iff.2 (h q hq)
    obtain ⟨i, hi⟩ := hab ⟨q, hq⟩ ⟨w, hw⟩
    have hi' : q * w = w * q * x ^ i := by simpa using congrArg Subtype.val hi
    have hx3 : x ^ 3 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have hxq : x * q = q * x := (mem_centralizer_singleton_iff.1 hq).symm
    have hxw : x * w = w * x := (mem_centralizer_singleton_iff.1 hw).symm
    have hmod : x ^ i = x ^ (i % 3) := by rw [← hx, pow_mod_orderOf]
    have hlt : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [hmod] at hi'
    interval_cases h : i % 3
    · exact absurd (by simpa using hi') hqw
    · refine ⟨q, hq, ?_⟩
      rw [hi', pow_one, mul_assoc w q x, ← hxq]; group
    · refine ⟨q⁻¹, inv_mem hq, ?_⟩
      -- q w = w q x², so w q = q w x
      have h7 : w * q = q * w * x := by
        rw [hi']
        calc w * q = w * q * x ^ 3 := by rw [hx3, mul_one]
          _ = _ := by rw [pow_succ]; group
      rw [inv_inv, mul_assoc, h7]
      group
  · intro a ha b hb
    obtain ⟨i, hi⟩ := hab ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨i, by simpa using congrArg Subtype.val hi⟩

/-- An element inverting `z` and `y`, for commuting `z`, `y` with different centralizers. -/
theorem exists_inverting (hB : ∀ y : T, y ≠ 1 → y ^ 27 = 1 →
      y ^ 3 = 1 ∧ Nat.card (centralizer {y}) = 27) {z y : T} (hz : orderOf z = 3)
    (hy : orderOf y = 3) (hc : y * z = z * y) (hne : centralizer {z} ≠ centralizer {y}) :
    ∃ g : T, g * z * g⁻¹ = z⁻¹ ∧ g * y * g⁻¹ = y⁻¹ := by
  have p3 : ∀ w : T, orderOf w = 3 → w ^ 3 = 1 ∧ Nat.card (centralizer {w}) = 27 := by
    intro w hw
    have hw3 : w ^ 3 = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
    exact hB w (by rintro rfl; simp at hw)
      (by rw [show 27 = 3 * 9 by norm_num, pow_mul, hw3, one_pow])
  have hzc := (p3 z hz).2
  have hyc := (p3 y hy).2
  obtain ⟨⟨a, ha, hay⟩, -⟩ := exists_transvection z y hz hzc (mem_centralizer_singleton_iff.2 hc)
    fun h ↦ hne (eq_of_le_of_card_ge h (by rw [hzc, hyc]))
  obtain ⟨⟨b, hb, hbz⟩, -⟩ := exists_transvection y z hy hyc
    (mem_centralizer_singleton_iff.2 hc.symm)
    fun h ↦ hne (eq_of_le_of_card_ge h (by rw [hzc, hyc])).symm
  -- `a : y ↦ y z, z ↦ z`; `b : z ↦ z y, y ↦ y`; use `b⁻¹ : z ↦ z y⁻¹`
  have haz : a * z * a⁻¹ = z := by
    rw [mem_centralizer_singleton_iff.1 ha, mul_inv_cancel_right]
  have hby : b * y * b⁻¹ = y := by
    rw [mem_centralizer_singleton_iff.1 hb, mul_inv_cancel_right]
  have hby' : b⁻¹ * y * b⁻¹⁻¹ = y := by
    nth_rewrite 1 [← hby]; group
  have hbz' : b⁻¹ * z * b⁻¹⁻¹ = z * y⁻¹ := by
    have h1 : b * (z * y⁻¹) * b⁻¹ = z := by
      calc b * (z * y⁻¹) * b⁻¹ = (b * z * b⁻¹) * (b * y * b⁻¹)⁻¹ := by group
        _ = z := by rw [hbz, hby]; group
    nth_rewrite 1 [← h1]; group
  let φ : T →* MulAut T := MulAut.conj
  have act : ∀ g w : T, φ g w = g * w * g⁻¹ := fun g w ↦ rfl
  have a1 : φ a y = y * z := hay
  have a2 : φ a z = z := haz
  have b1 : φ b⁻¹ y = y := hby'
  have b2 : φ b⁻¹ z = z * y⁻¹ := hbz'
  have hci : y⁻¹ * z = z * y⁻¹ := (show Commute y z from hc).inv_left.eq
  -- `s = a b⁻¹ a : y ↦ z, z ↦ y⁻¹`
  have s1 : φ (a * b⁻¹ * a) y = z := by
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, a1, map_mul, b1, b2, map_mul, map_mul,
      map_inv, a1, a2, mul_inv_rev]
    calc y * z * (z * (z⁻¹ * y⁻¹)) = y * (z * y⁻¹) := by group
      _ = y * (y⁻¹ * z) := by rw [hci]
      _ = z := by group
  have s2 : φ (a * b⁻¹ * a) z = y⁻¹ := by
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, a2, b2, map_mul, map_inv, a1, a2,
      mul_inv_rev]
    group
  refine ⟨(a * b⁻¹ * a) * (a * b⁻¹ * a), ?_, ?_⟩
  · rw [← act, map_mul, MulAut.mul_apply, s2, map_inv, s1]
  · rw [← act, map_mul, MulAut.mul_apply, s1, s2]

theorem index3_core (hF : Ext_FrobeniusCount) (hc : Nat.card T = 60480)
    (h1 : Nat.card {t : T // 3 ∣ orderOf t} ≤ 2240) (h21 : ¬ ∃ x : T, orderOf x = 7 * 3) :
    False := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hB := step_B hF hc h1 h21
  obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' (G := T) 3 (by rw [hc]; norm_num)
  have to27 : ∀ w : T, w ^ 3 = 1 → w ^ 27 = 1 := fun w hw ↦ by
    rw [show 27 = 3 * 9 by norm_num, pow_mul, hw, one_pow]
  have e3 : ∀ w : T, orderOf w = 3 → w ≠ 1 ∧ w ^ 3 = 1 := fun w hw ↦
    ⟨by rintro rfl; simp at hw, by rw [← hw]; exact pow_orderOf_eq_one w⟩
  let Q := centralizer {z₀}
  have hQ : Nat.card Q = 27 := (hB z₀ (e3 _ hz₀).1 (to27 _ (e3 _ hz₀).2)).2
  have hzQ : z₀ ∈ Q := mem_centralizer_singleton_iff.2 rfl
  have hQ27 : ∀ w ∈ Q, w ^ 27 = 1 := by
    intro w hw
    have := pow_card_eq_one' (x := (⟨w, hw⟩ : Q))
    rw [hQ] at this
    simpa using congrArg Subtype.val this
  have hQo : ∀ w ∈ Q, w ≠ 1 → orderOf w = 3 := fun w hw hw1 ↦
    orderOf_eq_prime (hB w hw1 (hQ27 w hw)).1 hw1
  -- conjugation and centralizers
  have conjC : ∀ g w v : T, v = g * w * g⁻¹ → ∀ x, x ∈ centralizer {w} →
      g * x * g⁻¹ ∈ centralizer {v} := by
    rintro g w v rfl x hx
    have hx' := mem_centralizer_singleton_iff.1 hx
    rw [mem_centralizer_singleton_iff]
    calc g * x * g⁻¹ * (g * w * g⁻¹) = g * (x * w) * g⁻¹ := by group
      _ = g * (w * x) * g⁻¹ := by rw [hx']
      _ = g * w * g⁻¹ * (g * x * g⁻¹) := by group
  by_cases hab : ∀ y ∈ Q, y ≠ 1 → centralizer {y} = Q
  · -- `N(Q)` is transitive on `Q ∖ 1`
    let N := normalizer (Q : Set T)
    have horb : MulAction.orbit N (⟨z₀, hzQ⟩ : Q) = {q | q ≠ 1} := by
      ext ⟨w, hw⟩
      rw [MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨n, hn⟩ hw1
        have h2 : (n : T) * z₀ * (n : T)⁻¹ = w := congrArg Subtype.val hn
        have h3 : w = 1 := congrArg Subtype.val hw1
        rw [h3] at h2
        exact (e3 _ hz₀).1 (conj_eq_one_iff.1 h2)
      · intro hw1
        have hw1' : w ≠ 1 := fun h ↦ hw1 (Subtype.ext h)
        obtain ⟨g, hg⟩ := (step_A hF hc h1 z₀ (e3 _ hz₀).1 (to27 _ (e3 _ hz₀).2)).2 w hw1'
          (hQ27 w hw)
        have hgN : g ∈ N := by
          refine mem_normalizer_fintype fun x hx ↦ ?_
          have := conjC g z₀ w hg x hx
          rwa [hab w hw hw1'] at this
        exact ⟨⟨g, hgN⟩, Subtype.ext hg.symm⟩
    have h2 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer N (⟨z₀, hzQ⟩ : Q))
    have h3 : Nat.card (MulAction.orbit N (⟨z₀, hzQ⟩ : Q)) = 26 := by
      rw [horb]
      haveI := Fintype.ofFinite Q
      have : Nat.card {q : Q // q ≠ 1} = Nat.card Q - 1 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simpa using Fintype.card_subtype_compl (fun a : Q ↦ a = 1)
      rw [hQ] at this
      exact this
    have h4 : 26 ∣ 60480 := by
      rw [← hc, ← h3, h2]
      exact (card_quotient_dvd_card _).trans (card_subgroup_dvd_card N)
    norm_num at h4
  · push_neg at hab
    obtain ⟨y, hyQ, hy1, hyC⟩ := hab
    have hyo := hQo y hyQ hy1
    have hyc := (hB y hy1 (hQ27 y hyQ)).2
    have hyz := mem_centralizer_singleton_iff.1 hyQ
    obtain ⟨g, hgz, hgy⟩ := exists_inverting hB hz₀ hyo hyz (Ne.symm hyC)
    have hnc : ¬ Q ≤ centralizer {y} := fun h ↦
      hyC (eq_of_le_of_card_ge h (by rw [hyc]; exact hQ.ge)).symm
    obtain ⟨⟨u, huQ, huy⟩, hcomm⟩ := exists_transvection z₀ y hz₀ hQ hyQ hnc
    -- `u y u⁻¹ = y z₀`; `u` is not central
    have huz := mem_centralizer_singleton_iff.1 huQ
    have hz1 := (e3 _ hz₀).1
    have hu1 : u ≠ 1 := by
      rintro rfl
      apply hz1
      have : y * 1 = y * z₀ := by simpa using huy
      exact (mul_left_cancel this).symm
    have huo := hQo u huQ hu1
    have huC : centralizer {z₀} ≠ centralizer {u} := by
      intro h
      have h2 : y ∈ centralizer {u} := h ▸ hyQ
      have h3 := mem_centralizer_singleton_iff.1 h2
      rw [← h3, mul_inv_cancel_right] at huy
      exact hz1 (mul_left_cancel (a := y) (by simpa using huy.symm))
    obtain ⟨g', hg'z, hg'u⟩ := exists_inverting hB hz₀ huo huz huC
    -- `q = g g'⁻¹` centralizes `z₀`
    have hinv : ∀ {h w : T}, h * w * h⁻¹ = w⁻¹ → h⁻¹ * w * h⁻¹⁻¹ = w⁻¹ := by
      intro h w hw
      have h3 : h * w⁻¹ * h⁻¹ = w := by
        have := congrArg (·⁻¹) hw
        simpa [mul_assoc] using this
      calc h⁻¹ * w * h⁻¹⁻¹ = h⁻¹ * (h * w⁻¹ * h⁻¹) * h⁻¹⁻¹ := by rw [h3]
        _ = w⁻¹ := by group
    have hqQ : g * g'⁻¹ ∈ Q := by
      rw [mem_centralizer_singleton_iff]
      have h2 := hinv hg'z
      have h3 : g * z₀⁻¹ * g⁻¹ = z₀ := by
        have := congrArg (·⁻¹) hgz
        simpa [mul_assoc] using this
      calc g * g'⁻¹ * z₀ = g * (g'⁻¹ * z₀ * g'⁻¹⁻¹) * g⁻¹ * (g * g'⁻¹) := by group
        _ = z₀ * (g * g'⁻¹) := by rw [h2, h3]
    -- `g u g⁻¹ = u⁻¹ z₀^i`
    obtain ⟨i, hi⟩ : ∃ i : ℕ, g * u * g⁻¹ = u⁻¹ * z₀ ^ i := by
      obtain ⟨i, hi⟩ := hcomm (g * g'⁻¹) hqQ u⁻¹ (inv_mem huQ)
      refine ⟨i, ?_⟩
      have h2 : g' * u * g'⁻¹ = u⁻¹ := hg'u
      have hq : z₀ * (g * g'⁻¹) = (g * g'⁻¹) * z₀ := (mem_centralizer_singleton_iff.1 hqQ).symm
      have hq' : z₀ ^ i * (g * g'⁻¹)⁻¹ = (g * g'⁻¹)⁻¹ * z₀ ^ i :=
        (((show Commute z₀ (g * g'⁻¹) from hq).pow_left i).inv_right).eq
      calc g * u * g⁻¹ = (g * g'⁻¹) * (g' * u * g'⁻¹) * (g * g'⁻¹)⁻¹ := by group
        _ = u⁻¹ * (g * g'⁻¹) * z₀ ^ i * (g * g'⁻¹)⁻¹ := by rw [h2, hi]
        _ = u⁻¹ * (g * g'⁻¹) * (z₀ ^ i * (g * g'⁻¹)⁻¹) := by group
        _ = u⁻¹ * z₀ ^ i := by rw [hq']; group
    -- conjugate `u y u⁻¹ = y z₀` by `g`
    have e1 : (g * u * g⁻¹) * (g * y * g⁻¹) * (g * u * g⁻¹)⁻¹ = (g * y * g⁻¹) * (g * z₀ * g⁻¹) := by
      calc _ = g * (u * y * u⁻¹) * g⁻¹ := by group
        _ = _ := by rw [huy]; group
    rw [hi, hgy, hgz] at e1
    have czy : Commute z₀ y := hyz.symm
    have czu : Commute z₀ u := huz.symm
    have e2 : u⁻¹ * y⁻¹ * u = y⁻¹ * z₀⁻¹ := by
      have h3 : z₀ ^ i * y⁻¹ = y⁻¹ * z₀ ^ i := ((czy.pow_left i).inv_right).eq
      calc u⁻¹ * y⁻¹ * u = u⁻¹ * (y⁻¹ * z₀ ^ i) * (z₀ ^ i)⁻¹ * u := by group
        _ = u⁻¹ * z₀ ^ i * y⁻¹ * (u⁻¹ * z₀ ^ i)⁻¹ := by rw [← h3]; group
        _ = _ := e1
    -- so `y⁻¹ = u (y⁻¹ z₀⁻¹) u⁻¹ = (u y u⁻¹)⁻¹ z₀⁻¹ = z₀⁻¹ y⁻¹ z₀⁻¹`
    have e3' : y⁻¹ = u * (y⁻¹ * z₀⁻¹) * u⁻¹ := by rw [← e2]; group
    have e4 : u * z₀⁻¹ * u⁻¹ = z₀⁻¹ := by
      rw [← czu.inv_left.eq, mul_inv_cancel_right]
    have e5 : u * (y⁻¹ * z₀⁻¹) * u⁻¹ = (y * z₀)⁻¹ * z₀⁻¹ := by
      calc _ = (u * y * u⁻¹)⁻¹ * (u * z₀⁻¹ * u⁻¹) := by group
        _ = _ := by rw [huy, e4]
    rw [e5, mul_inv_rev, czy.inv_inv.eq, mul_assoc] at e3'
    have e6 : z₀⁻¹ * z₀⁻¹ = 1 := by
      have : y⁻¹ * 1 = y⁻¹ * (z₀⁻¹ * z₀⁻¹) := by rw [mul_one]; exact e3'
      exact (mul_left_cancel this).symm
    have e7 : z₀ ^ 2 = 1 := by
      have := congrArg (·⁻¹) e6
      simpa [pow_two] using this
    have := orderOf_dvd_of_pow_eq_one e7
    rw [hz₀] at this
    norm_num at this

end Core

theorem alt_n9_index : Alt_n9_index := by
  intro hF G _ hG T hTn
  haveI := InCl.finite hG
  haveI := hTn
  have hcG : Nat.card G = 181440 := by
    rw [hG.1, card_Alt 9 (by norm_num)]; decide +kernel
  have hmul := T.card_mul_index
  rw [hcG] at hmul
  have hin : ∀ r : ℕ, r.Prime → T.index = r → ∀ x : G, ¬ r ∣ orderOf x → x ∈ T := by
    intro r hr hi x hx
    have h2 : orderOf (QuotientGroup.mk (s := T) x) ∣ r := by
      rw [← hi, Subgroup.index]; exact orderOf_dvd_natCard _
    rcases (Nat.dvd_prime hr).1 h2 with h3 | h3
    · exact (QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h3)
    · refine absurd ?_ hx
      rw [← h3]; exact orderOf_map_dvd (QuotientGroup.mk' T) x
  have hcount := (alt_1_1 _ _ hG).2
  constructor
  · intro hi
    rw [hi] at hmul
    have h1 := hcount {k | Odd k} (fun a ha b hb ↦ Odd.of_dvd_nat ha hb)
    have h2 : Nat.card {x : G // orderOf x ∈ {k | Odd k}} ≤ Nat.card T :=
      Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, hin 2 Nat.prime_two hi x.1
        (fun h ↦ (Nat.not_even_iff_odd.2 x.2) (even_iff_two_dvd.2 h))⟩ : T))
        (fun x y h ↦ Subtype.ext (congrArg (fun a : T ↦ (a : G)) h))
    have h3 := alt_n9_counts.1
    have h4 : 99225 ≤ Nat.card T := by rw [← h3]; exact h1.trans h2
    omega
  · intro hi
    rw [hi] at hmul
    have hT : Nat.card T = 60480 := by omega
    have h1 := hcount {k | ¬ 3 ∣ k} (fun a ha b hb h ↦ ha (h.trans hb))
    have h2 : Nat.card {x : G // orderOf x ∈ {k | ¬ 3 ∣ k}} ≤ Nat.card {x : T // ¬ 3 ∣ orderOf x} :=
      Nat.card_le_card_of_injective (fun x ↦ ⟨⟨x.1, hin 3 Nat.prime_three hi x.1 x.2⟩, by
        rw [Subgroup.orderOf_mk]; exact x.2⟩)
        (fun x y h ↦ Subtype.ext
          (congrArg (fun a : {x : T // ¬ 3 ∣ orderOf x} ↦ ((a.1 : T) : G)) h))
    have h3 := alt_n9_counts.2
    have h4 : 58240 ≤ Nat.card {x : T // ¬ 3 ∣ orderOf x} := by rw [← h3]; exact h1.trans h2
    have h5 : Nat.card {x : T // 3 ∣ orderOf x} + Nat.card {x : T // ¬ 3 ∣ orderOf x} =
        Nat.card T := by
      classical
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl fun x : T ↦ 3 ∣ orderOf x)
    refine index3_core hF hT (by omega) ?_
    rintro ⟨x, hx⟩
    refine PSet.isolated (n := 9) (p := 7) (by norm_num) (by decide) (by norm_num) hG 3
      Nat.prime_three (by norm_num) ⟨(x : G), ?_⟩
    rw [Subgroup.orderOf_coe, hx]

theorem alt_n9 : Alt_n9 := by
  intro hT hFT hF G _ hG
  obtain ⟨hN, hK⟩ := alt_n9_rad hT hFT
  obtain ⟨hs, e', h1, h2, h3⟩ := index_socle hT (n := 9) (p := 7) (by norm_num) (by decide)
    (by norm_num) hN hK hG
  have h4 := alt_n9_index hF G hG (socle G) inferInstance
  have h5 : e' ≤ 6 := Nat.le_of_dvd (by norm_num) h2
  refine isSimpleGroup_of_index hs.2.1 ?_
  rw [h3] at h4 ⊢
  interval_cases e' <;> simp at h2 h4 ⊢

end Kourovka.Blueprint
