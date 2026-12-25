import KourovkaLean.Proved.ComplementTwo1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Finite 2-groups with at most one involution

`isCyclic_or_quaternion`: such a group is cyclic or generalized quaternion. The proof takes a cyclic
normal subgroup `⟨a⟩` of largest order. It contains its centralizer, every element outside `⟨a⟩`
inverts `a`, and so `⟨a⟩` has index at most 2.
-/

namespace Kourovka.Proved

open Subgroup

variable {P : Type*} [Group P]

/-- In a 2-group an odd power of `a` generates `⟨a⟩`. -/
theorem mem_zpowers_zpow_of_odd (hP : IsPGroup 2 P) (a : P) {j : ℤ} (hj : ¬ (2 : ℤ) ∣ j) :
    a ∈ zpowers (a ^ j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP a
  obtain ⟨u, v, huv⟩ : IsCoprime ((2 : ℤ) ^ k) j :=
    (Int.prime_two.coprime_iff_not_dvd.2 hj).pow_left
  have h1 : j * v = 1 + (orderOf a : ℤ) * (-u) := by
    rw [hk]; push_cast; linear_combination huv
  refine mem_zpowers_iff.2 ⟨v, ?_⟩
  rw [← zpow_mul, h1, zpow_add, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
    mul_one]

/-- In a 2-group a nontrivial cyclic subgroup contains an involution. -/
theorem exists_involution_mem (hP : IsPGroup 2 P) {a : P} (ha : a ≠ 1) :
    ∃ w ∈ zpowers a, w ^ 2 = 1 ∧ w ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP a
  cases k with
  | zero => exact absurd (orderOf_eq_one_iff.1 (by simpa using hk)) ha
  | succ k =>
    refine ⟨a ^ 2 ^ k, pow_mem (mem_zpowers a) _, ?_, ?_⟩
    · rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]
    · refine pow_ne_one_of_lt_orderOf (by positivity) ?_
      rw [hk]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)

/-- A cyclic normal subgroup of largest order contains its centralizer. -/
theorem mem_of_commute_of_maximal [Finite P] (hP : IsPGroup 2 P)
    (hu : ∀ g h : P, g ^ 2 = 1 → g ≠ 1 → h ^ 2 = 1 → h ≠ 1 → g = h)
    {a : P} (ha : (zpowers a).Normal)
    (hmax : ∀ b : P, (zpowers b).Normal → orderOf b ≤ orderOf a)
    {x : P} (hx : Commute x a) : x ∈ zpowers a := by
  by_contra hxa
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- the image of the centralizer in `P ⧸ ⟨a⟩` meets the centre in an involution `e`
  let C : Subgroup P := centralizer (zpowers a : Set P)
  let D : Subgroup (P ⧸ zpowers a) := C.map (QuotientGroup.mk' (zpowers a))
  have hDn : D.Normal := Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have hxC : x ∈ C := by
    rw [mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact (hx.zpow_right i).eq.symm
  have hD : D ≠ ⊥ := fun h ↦ by
    have h1 : QuotientGroup.mk' (zpowers a) x ∈ D := mem_map_of_mem _ hxC
    rw [h, mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact hxa h1
  have hPA : IsPGroup 2 (P ⧸ zpowers a) := hP.to_quotient _
  have : Group.IsNilpotent (P ⧸ zpowers a) := hPA.isNilpotent
  have hE := Group.IsNilpotent.inf_center_ne_bot_of_normal hD
  obtain ⟨⟨e, heD, hec⟩, he⟩ : ∃ e : (D ⊓ center (P ⧸ zpowers a) : Subgroup _), orderOf e = 2 := by
    have := (nontrivial_iff_ne_bot _).2 hE
    exact exists_prime_orderOf_dvd_card' 2
      (((hPA.to_subgroup _).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne')
  rw [← Subgroup.orderOf_coe] at he
  change orderOf e = 2 at he
  obtain ⟨y, hyC, rfl⟩ := heD
  have hya : Commute y a := (mem_centralizer_iff.1 hyC a (mem_zpowers a)).symm
  have hy1 : y ∉ zpowers a := fun h ↦ by
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 h, orderOf_one] at he
    norm_num at he
  have hy2 : y ^ 2 ∈ zpowers a := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← QuotientGroup.mk'_apply, ← he,
      pow_orderOf_eq_one]
  have hy3 : ∀ z : P, z * y * z⁻¹ * y⁻¹ ∈ zpowers a := fun z ↦ by
    have h1 := mem_center_iff.1 hec (QuotientGroup.mk z)
    rw [QuotientGroup.mk'_apply] at h1
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, h1]
    group
  by_cases hay : a ∈ zpowers y
  · -- then `⟨y⟩` is a larger cyclic normal subgroup
    have hle : zpowers a ≤ zpowers y := zpowers_le.2 hay
    have hyn : (zpowers y).Normal := by
      refine ⟨?_⟩
      rintro _ ⟨i, rfl⟩ z
      have h1 : z * y * z⁻¹ ∈ zpowers y := by
        have := mul_mem (hle (hy3 z)) (mem_zpowers y)
        rwa [inv_mul_cancel_right] at this
      change z * y ^ i * z⁻¹ ∈ zpowers y
      rw [← conj_zpow]
      exact zpow_mem h1 i
    have h2 : zpowers a = zpowers y := eq_of_le_of_card_ge hle (by
      rw [Nat.card_zpowers, Nat.card_zpowers]
      exact hmax y hyn)
    exact hy1 (h2 ▸ mem_zpowers y)
  · -- then `y a ^ (-i)` is a second involution
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hy2
    have hj2 : (2 : ℤ) ∣ j := by
      by_contra h
      have h1 := mem_zpowers_zpow_of_odd hP a h
      rw [hj] at h1
      exact hay ((zpowers_le.2 (pow_mem (mem_zpowers y) 2)) h1)
    obtain ⟨i, rfl⟩ := hj2
    have ha1 : a ≠ 1 := fun h ↦ hay (h ▸ one_mem _)
    obtain ⟨w, hwa, hw2, hw1⟩ := exists_involution_mem hP ha1
    have h1 : (y * a ^ (-i)) ^ 2 = 1 := by
      rw [(hya.zpow_right (-i)).mul_pow, ← hj, ← zpow_natCast (a ^ (-i)), ← zpow_mul, ← zpow_add]
      convert zpow_zero a using 2
      push_cast
      ring
    have h2 : y * a ^ (-i) ≠ 1 := fun h ↦ hy1 (by
      rw [eq_inv_of_mul_eq_one_left h]
      exact inv_mem (zpow_mem (mem_zpowers a) _))
    have h3 := hu w _ hw2 hw1 h1 h2
    apply hy1
    have h4 : y = w * a ^ i := by rw [h3, zpow_neg, inv_mul_cancel_right]
    rw [h4]
    exact mul_mem hwa (zpow_mem (mem_zpowers a) _)

/-- Let `⟨a⟩ ≠ 1` be normal and contain its centralizer. An element outside `⟨a⟩` whose square lies
in `⟨a⟩` inverts `a`. -/
theorem inverts_of_sq_mem (hP : IsPGroup 2 P)
    (hu : ∀ g h : P, g ^ 2 = 1 → g ≠ 1 → h ^ 2 = 1 → h ≠ 1 → g = h)
    {a : P} (ha : (zpowers a).Normal) (hcen : ∀ x, Commute x a → x ∈ zpowers a) (ha1 : a ≠ 1)
    {x : P} (hx : x ∉ zpowers a) (hx2 : x ^ 2 ∈ zpowers a) :
    4 ∣ orderOf a ∧ x * a * x⁻¹ = a⁻¹ ∧ (x ^ 2) ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP a
  have hord : ∀ i : ℤ, (2 : ℤ) ^ k ∣ i ↔ a ^ i = 1 := fun i ↦ by
    rw [← orderOf_dvd_iff_zpow_eq_one, hk]
    push_cast
    rfl
  obtain ⟨s, hs⟩ := mem_zpowers_iff.1 (ha.conj_mem a (mem_zpowers a) x)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hx2
  have hconj : ∀ i : ℤ, x * a ^ i * x⁻¹ = a ^ (s * i) := fun i ↦ by
    rw [← conj_zpow, ← hs, ← zpow_mul]
  have h1 : (2 : ℤ) ^ k ∣ (s - 1) * m := by
    rw [hord, sub_mul, one_mul, zpow_sub, ← hconj, hm]
    group
  have h2 : (2 : ℤ) ^ k ∣ (s - 1) * (s + 1) := by
    have h : a ^ (s * s) = a := by
      calc a ^ (s * s) = x * (x * a * x⁻¹) * x⁻¹ := by rw [← hconj, hs]
        _ = x ^ 2 * a * (x ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; simp only [mul_assoc]
        _ = a := by rw [← hm]; group
    rw [hord, show (s - 1) * (s + 1) = s * s - 1 by ring, zpow_sub, h, zpow_one, mul_inv_cancel]
  have h3 : ¬ (2 : ℤ) ^ k ∣ s - 1 := by
    rw [hord, zpow_sub, zpow_one, hs, mul_inv_eq_one]
    exact fun h ↦ hx (hcen x (mul_inv_eq_iff_eq_mul.1 h))
  have h4 : ∀ t : ℤ, ¬ (2 : ℤ) ^ k ∣ t * (s + 1) + m := by
    intro t
    rw [hord]
    intro h
    have h5 : (a ^ t * x) ^ 2 = 1 := by
      calc (a ^ t * x) ^ 2 = a ^ t * (x * a ^ t * x⁻¹) * x ^ 2 := by simp only [sq]; group
        _ = a ^ (t * (s + 1) + m) := by
          rw [hconj, ← hm, ← zpow_add, ← zpow_add]
          congr 1
          ring
        _ = 1 := h
    have h6 : a ^ t * x ≠ 1 := fun h ↦ hx (by
      rw [eq_inv_of_mul_eq_one_right h]
      exact inv_mem (zpow_mem (mem_zpowers a) _))
    obtain ⟨w, hwa, hw2, hw1⟩ := exists_involution_mem hP ha1
    have h7 := hu w _ hw2 hw1 h5 h6
    apply hx
    have h8 : x = (a ^ t)⁻¹ * w := by rw [h7, inv_mul_cancel_left]
    rw [h8]
    exact mul_mem (inv_mem (zpow_mem (mem_zpowers a) _)) hwa
  obtain ⟨hk2, h5, h6⟩ := arith_two_pow k s m h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [hk]
    exact pow_dvd_pow 2 hk2
  · rw [hord, zpow_add, zpow_one, hs] at h5
    exact eq_inv_of_mul_eq_one_left h5
  · rw [hord, mul_comm, zpow_mul, hm] at h6
    exact_mod_cast h6

/-- A finite 2-group with at most one involution is cyclic or generalized quaternion. -/
theorem isCyclic_or_quaternion [Finite P] (hP : IsPGroup 2 P)
    (hu : ∀ g h : P, g ^ 2 = 1 → g ≠ 1 → h ^ 2 = 1 → h ≠ 1 → g = h) :
    IsCyclic P ∨ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* QuaternionGroup n) := by
  obtain ⟨a, ha, hmax⟩ : ∃ a : P, (zpowers a).Normal ∧
      ∀ b : P, (zpowers b).Normal → orderOf b ≤ orderOf a := by
    obtain ⟨a, ha, h⟩ := Set.exists_max_image {a : P | (zpowers a).Normal} orderOf (Set.toFinite _)
      ⟨1, by change (zpowers (1 : P)).Normal; rw [zpowers_one_eq_bot]; infer_instance⟩
    exact ⟨a, ha, fun b hb ↦ h b hb⟩
  have hcen : ∀ x, Commute x a → x ∈ zpowers a := fun x hx ↦
    mem_of_commute_of_maximal hP hu ha hmax hx
  by_cases htop : ∀ x, x ∈ zpowers a
  · exact Or.inl ⟨a, htop⟩
  right
  push Not at htop
  obtain ⟨x, hx⟩ := htop
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hx (hcen x (Commute.one_right x))
  -- every square lies in `⟨a⟩`
  have hsq : ∀ j : ℕ, ∀ y : P, y ^ 2 ^ j ∈ zpowers a → y ^ 2 ∈ zpowers a := by
    intro j
    induction j with
    | zero =>
      intro y hy
      rw [pow_zero, pow_one] at hy
      exact pow_mem hy 2
    | succ j ih =>
      intro y hy
      by_contra hy2
      have h1 : (y ^ 2) ^ 2 ∈ zpowers a := ih (y ^ 2) (by rwa [← pow_mul, ← pow_succ'])
      obtain ⟨h4, h5, -⟩ := inverts_of_sq_mem hP hu ha hcen ha1 hy2 h1
      obtain ⟨r, hr⟩ := mem_zpowers_iff.1 (ha.conj_mem a (mem_zpowers a) y)
      have h6 : a ^ (r * r + 1) = 1 := by
        have h7 : a ^ (r * r) = a⁻¹ := by
          calc a ^ (r * r) = y * a ^ r * y⁻¹ := by rw [← conj_zpow, ← hr, ← zpow_mul]
            _ = y ^ 2 * a * (y ^ 2)⁻¹ := by rw [hr, sq, mul_inv_rev]; simp only [mul_assoc]
            _ = a⁻¹ := h5
        rw [zpow_add, h7, zpow_one, inv_mul_cancel]
      have h7 : (4 : ℤ) ∣ r * r + 1 :=
        (show ((4 : ℕ) : ℤ) ∣ (orderOf a : ℤ) from Int.natCast_dvd_natCast.2 h4).trans
          (orderOf_dvd_iff_zpow_eq_one.2 h6)
      obtain ⟨c, hc⟩ := h7
      rcases Int.even_or_odd' r with ⟨q, rfl | rfl⟩ <;> ring_nf at hc <;> omega
  have hinv : ∀ y ∉ zpowers a, y * a * y⁻¹ = a⁻¹ := fun y hy ↦ by
    obtain ⟨j, hj⟩ := hP y
    exact (inverts_of_sq_mem hP hu ha hcen ha1 hy (hsq j y (hj ▸ one_mem _))).2.1
  have hx2 : x ^ 2 ∈ zpowers a := by
    obtain ⟨j, hj⟩ := hP x
    exact hsq j x (hj ▸ one_mem _)
  obtain ⟨⟨c, hc⟩, h5, h6⟩ := inverts_of_sq_mem hP hu ha hcen ha1 hx hx2
  have hpos : 0 < orderOf a := orderOf_pos a
  have hn : orderOf a = 2 * (2 * c) := by omega
  refine ⟨2 * c, by omega,
    nonempty_mulEquiv_quaternion (r := a) (s := x) (by omega) hn ?_ h5 hx fun y ↦ ?_⟩
  · refine hu _ _ h6 (fun h ↦ ?_) ?_ (pow_ne_one_of_lt_orderOf (by omega) (by omega))
    · obtain ⟨w, hwa, hw2, hw1⟩ := exists_involution_mem hP ha1
      exact hx (hu w x hw2 hw1 h (fun h ↦ hx (h ▸ one_mem _)) ▸ hwa)
    · rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
  · by_cases hy : y ∈ zpowers a
    · exact Or.inl hy
    · refine Or.inr (hcen _ ?_)
      have h8 : y * a * y⁻¹ = x * a * x⁻¹ := (hinv y hy).trans h5.symm
      calc x⁻¹ * y * a = x⁻¹ * (y * a * y⁻¹) * y := by group
        _ = x⁻¹ * (x * a * x⁻¹) * y := by rw [h8]
        _ = a * (x⁻¹ * y) := by group

end Kourovka.Proved
