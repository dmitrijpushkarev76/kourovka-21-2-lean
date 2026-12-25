import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Frobenius: the number of solutions of `x ^ n = 1`

If `n` divides the order of a finite group, then `n` divides the number of its elements `x` with
`x ^ n = 1`. The proof is the elementary double induction of I. M. Isaacs and G. R. Robinson,
*On a theorem of Frobenius: solutions of x^n = 1 in finite groups*, Amer. Math. Monthly 99 (1992),
352-354, on the order of the group and on the cofactor of `n`.
-/

namespace Kourovka.Proved

open Subgroup Finset

universe u

variable {G : Type u} [Group G]

/-- The number of elements of order `d` is a multiple of `φ(d)`. -/
theorem totient_dvd_card_orderOf [Fintype G] [DecidableEq G] (d : ℕ) :
    d.totient ∣ #{x : G | orderOf x = d} := by
  classical
  rw [Finset.card_eq_sum_card_image (fun x : G ↦ zpowers x)]
  refine Finset.dvd_sum fun K hK ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
  have hg' : orderOf g = d := (Finset.mem_filter.1 hg).2
  have h1 : #{a : zpowers g | orderOf a = d} = d.totient :=
    IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg'])
  rw [← h1]
  refine (Finset.card_bij (fun (a : zpowers g) _ ↦ (a : G)) ?_ ?_ ?_).dvd
  · intro a ha
    have h2 : orderOf (a : G) = d := by
      rw [Subgroup.orderOf_coe]; exact (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, ?_⟩
    exact Subgroup.eq_of_le_of_card_ge (zpowers_le.2 a.2)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, h2, hg'])
  · intro a _ b _ h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    have h4 : x ∈ zpowers g := h3 ▸ mem_zpowers x
    refine ⟨⟨x, h4⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← Subgroup.orderOf_coe]
    exact (Finset.mem_filter.1 h2).2

theorem pow_succ_dvd_of {p a m d : ℕ} (hp : p.Prime) (h0 : 0 < p ^ (a + 1) * m)
    (h1 : d ∣ p ^ (a + 1) * m) (h2 : ¬ d ∣ p ^ a * m) : p ^ (a + 1) ∣ d := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact h0.ne' (zero_dvd_iff.1 h1)
  obtain ⟨i, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have hc : Nat.Coprime d' (p ^ (a + 1)) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hd').symm.pow_right _
  have hm : d' ∣ m := hc.dvd_of_dvd_mul_left ((Dvd.intro_left _ rfl).trans h1)
  by_cases hi : a + 1 ≤ i
  · exact (pow_dvd_pow p hi).mul_right _
  · exact absurd (mul_dvd_mul (pow_dvd_pow p (by omega)) hm) h2

theorem pow_dvd_card_new [Fintype G] [DecidableEq G] {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p ^ a ∣ #{x : G | x ^ (p ^ (a + 1) * m) = 1 ∧ ¬ x ^ (p ^ a * m) = 1} := by
  rw [Finset.card_eq_sum_card_image (fun x : G ↦ orderOf x)]
  refine Finset.dvd_sum fun d hd ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hg
  rw [← orderOf_dvd_iff_pow_eq_one] at h1 h2
  have h3 : p ^ (a + 1) ∣ orderOf g :=
    pow_succ_dvd_of hp (Nat.mul_pos (pow_pos hp.pos _) hm) h1 h2
  have h4 : p ^ a ∣ (orderOf g).totient :=
    (Dvd.intro _ (Nat.totient_prime_pow_succ hp a).symm).trans (Nat.totient_dvd_of_dvd h3)
  refine h4.trans ((totient_dvd_card_orderOf (G := G) (orderOf g)).trans (dvd_of_eq ?_))
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, h]
  exact ⟨h1, h2⟩

theorem index_centralizer_eq_card [Fintype G] [DecidableEq G] (y : G)
    [DecidablePred fun z : G ↦ ConjClasses.mk z = ConjClasses.mk y] :
    (centralizer ({y} : Set G)).index = #{z : G | ConjClasses.mk z = ConjClasses.mk y} := by
  have h1 := (centralizer ({y} : Set G)).card_mul_index
  have h2 := (MulAction.stabilizer (ConjAct G) y).card_mul_index
  rw [nat_card_centralizer_nat_card_stabilizer] at h1
  have h3 : Nat.card (ConjAct G) = Nat.card G := rfl
  have h4 : 0 < Nat.card (MulAction.stabilizer (ConjAct G) y) := by
    have : Finite (ConjAct G) := inferInstanceAs (Finite G)
    exact Nat.card_pos
  have h5 := Nat.eq_of_mul_eq_mul_left h4 (h1.trans (h3.symm.trans h2.symm))
  have h6 : (ConjClasses.mk y).carrier =
      (({z : G | ConjClasses.mk z = ConjClasses.mk y} : Finset G) : Set G) := by
    ext z
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [h5, MulAction.index_stabilizer, ConjAct.orbit_eq_carrier_conjClasses, h6,
    Set.ncard_coe_finset]

/-- A sum over `G` of a class function, class by class. -/
theorem dvd_sum_of_class [Fintype G] [DecidableEq G] {m : ℕ} (f : G → ℕ)
    (hf : ∀ g y, f (g * y * g⁻¹) = f y)
    (h : ∀ y, m ∣ (centralizer ({y} : Set G)).index * f y) : m ∣ ∑ y, f y := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ (fun y : G ↦ ConjClasses.mk y) f]
  refine Finset.dvd_sum fun c _ ↦ ?_
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep c
  have h1 : ∀ z ∈ ({z ∈ univ | ConjClasses.mk z = ConjClasses.mk y} : Finset G), f z = f y := by
    intro z hz
    obtain ⟨g, rfl⟩ := isConj_iff.1
      (ConjClasses.mk_eq_mk_iff_isConj.1 (Finset.mem_filter.1 hz).2.symm)
    exact hf g y
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, ← index_centralizer_eq_card]
  exact h y

theorem normal_zpowers_subgroupOf (y : G) :
    ((zpowers y).subgroupOf (centralizer ({y} : Set G))).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_subgroupOf] at hn ⊢
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hn
  have hc : Commute (g : G) y := (mem_centralizer_singleton_iff.1 g.2)
  have h : (g : G) * y ^ i * (g : G)⁻¹ = y ^ i := by
    rw [(hc.zpow_right i).eq, mul_inv_cancel_right]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hi, h]
  exact zpow_mem (mem_zpowers y) i

attribute [local instance] normal_zpowers_subgroupOf

/-- The elements `x` with `x ^ (P m) = 1` whose `P`-part is `y` correspond to the solutions of
`q ^ m = 1` in `C(y)/⟨y⟩`. -/
theorem card_fibre {P m t k : ℕ} (ht : m * t = 1 + P * k) (y : G) (hy : y ^ P = 1) :
    Nat.card {x : G // x ^ (P * m) = 1 ∧ x ^ (m * t) = y} =
      Nat.card {q : centralizer ({y} : Set G) ⧸
        (zpowers y).subgroupOf (centralizer ({y} : Set G)) // q ^ m = 1} := by
  have hyt : y ^ (m * t) = y := by rw [ht, pow_add, pow_one, pow_mul, hy, one_pow, mul_one]
  have hcomm : ∀ x : G, x ^ (m * t) = y → x ∈ centralizer ({y} : Set G) := by
    rintro x rfl
    exact mem_centralizer_singleton_iff.2 (Commute.pow_right (Commute.refl x) _).eq
  have hxm : ∀ x : G, x ^ (P * m) = 1 → x ^ (m * t) = y → x ^ m = y ^ m := by
    rintro x h1 rfl
    calc x ^ m = x ^ m * (x ^ (P * m)) ^ k := by rw [h1, one_pow, mul_one]
      _ = x ^ (m * (1 + P * k)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ = (x ^ (m * t)) ^ m := by rw [← ht, ← pow_mul]; congr 1; ring
  refine Nat.card_eq_of_bijective (fun x ↦ ⟨QuotientGroup.mk ⟨x.1, hcomm _ x.2.2⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf]
    change (x.1) ^ m ∈ zpowers y
    rw [hxm _ x.2.1 x.2.2]
    exact pow_mem (mem_zpowers y) m
  · rintro ⟨x, hx1, hx2⟩ ⟨z, hz1, hz2⟩ h
    have h1 := QuotientGroup.eq.1 (Subtype.ext_iff.1 h)
    rw [mem_subgroupOf] at h1
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h1
    replace hi : y ^ i = x⁻¹ * z := hi
    have hz : z = x * y ^ i := by rw [hi, mul_inv_cancel_left]
    have hc : Commute x y := mem_centralizer_singleton_iff.1 (hcomm x hx2)
    have h2 : y ^ i = 1 := by
      have h3 : z ^ (m * t) = y * y ^ i := by
        rw [hz, (hc.zpow_right i).mul_pow, hx2, ← zpow_natCast (y ^ i), zpow_comm, zpow_natCast,
          hyt]
      rw [hz2] at h3
      exact (left_eq_mul.1 h3)
    rw [h2, mul_one] at hz
    exact Subtype.ext hz.symm
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf] at hq
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hq
    replace hj : y ^ j = (g : G) ^ m := hj
    have hc : Commute (g : G) y := mem_centralizer_singleton_iff.1 g.2
    have hci : Commute (g : G) (y ^ (1 - j * t)) := hc.zpow_right _
    have e1 : ((g : G) * y ^ (1 - j * t)) ^ (P * m) = 1 := by
      rw [hci.mul_pow, mul_comm P m, pow_mul (g : G), ← hj, ← zpow_natCast (y ^ j), zpow_comm,
        zpow_natCast, hy, one_zpow, one_mul, mul_comm m P, pow_mul, ← zpow_natCast (y ^ _) P,
        zpow_comm, zpow_natCast, hy, one_zpow, one_pow]
    have e2 : ((g : G) * y ^ (1 - j * t)) ^ (m * t) = y := by
      rw [hci.mul_pow, pow_mul (g : G), ← hj, ← zpow_natCast (y ^ _) (m * t), zpow_comm,
        zpow_natCast, hyt, ← zpow_natCast (y ^ j), ← zpow_mul, ← zpow_add, add_sub_cancel, zpow_one]
    refine ⟨⟨(g : G) * y ^ (1 - j * t), e1, e2⟩, Subtype.ext (QuotientGroup.eq.2 ?_)⟩
    rw [mem_subgroupOf]
    change ((g : G) * y ^ (1 - j * t))⁻¹ * (g : G) ∈ zpowers y
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (zpow_mem (mem_zpowers y) _)

theorem dvd_index_mul_fibre [Finite G]
    (IH : ∀ (Q : Type u) [Group Q] [Finite Q], Nat.card Q < Nat.card G → ∀ n, n ∣ Nat.card Q →
      n ∣ Nat.card {q : Q // q ^ n = 1})
    {P m t k : ℕ} (hP : 1 < P) (ht : m * t = 1 + P * k) (hdiv : P * m ∣ Nat.card G) (y : G)
    (hy : orderOf y = P) :
    m ∣ (centralizer ({y} : Set G)).index *
      Nat.card {x : G // x ^ (P * m) = 1 ∧ x ^ (m * t) = y} := by
  rw [card_fibre ht y (hy ▸ pow_orderOf_eq_one y)]
  set C := centralizer ({y} : Set G) with hC
  set Z := (zpowers y).subgroupOf C with hZ
  have hyC : zpowers y ≤ C := zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl)
  have hZc : Nat.card Z = P := by
    rw [hZ, Nat.card_congr (subgroupOfEquivOfLe hyC).toEquiv, Nat.card_zpowers, hy]
  have h1 : Nat.card C = Nat.card (C ⧸ Z) * P := by
    rw [← hZc]; exact card_eq_card_quotient_mul_card_subgroup Z
  have h2 := C.card_mul_index
  have hQ : 0 < Nat.card (C ⧸ Z) := Nat.card_pos
  have hi : 0 < C.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have hlt : Nat.card (C ⧸ Z) < Nat.card G := by
    rw [← h2, h1, mul_assoc]
    exact lt_mul_of_one_lt_right hQ (lt_of_lt_of_le hP (Nat.le_mul_of_pos_right _ hi))
  have h3 := IH (C ⧸ Z) hlt (Nat.gcd m (Nat.card (C ⧸ Z))) (Nat.gcd_dvd_right _ _)
  have h4 : Nat.card {q : C ⧸ Z // q ^ Nat.gcd m (Nat.card (C ⧸ Z)) = 1} =
      Nat.card {q : C ⧸ Z // q ^ m = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
    rw [pow_gcd_eq_one]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, pow_card_eq_one'⟩⟩
  rw [h4] at h3
  refine dvd_trans ?_ (mul_dvd_mul_left C.index h3)
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd (Dvd.intro_left _ rfl) ?_
  rw [← h2, h1] at hdiv
  refine Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < P) (hdiv.trans (dvd_of_eq ?_))
  ring

theorem dvd_card_new [Fintype G] [DecidableEq G]
    (IH : ∀ (Q : Type u) [Group Q] [Finite Q], Nat.card Q < Nat.card G → ∀ n, n ∣ Nat.card Q →
      n ∣ Nat.card {q : Q // q ^ n = 1})
    {p a m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hdiv : p ^ (a + 1) * m ∣ Nat.card G) :
    m ∣ #{x : G | x ^ (p ^ (a + 1) * m) = 1 ∧ ¬ x ^ (p ^ a * m) = 1} := by
  have := Fact.mk hp
  have hP : 1 < p ^ (a + 1) := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨t, -, ht'⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm.pow_right (a + 1)) hP
  obtain ⟨k, ht⟩ : ∃ k, m * t = 1 + p ^ (a + 1) * k :=
    ⟨m * t / p ^ (a + 1), by
      have h := Nat.mod_add_div (m * t) (p ^ (a + 1))
      rw [ht'] at h
      exact h.symm⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : G ↦ x ^ (m * t)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))]
  refine dvd_sum_of_class _ (fun g y ↦ ?_) fun y ↦ ?_
  · refine (Finset.card_equiv (MulAut.conj g).toEquiv fun x ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, MulAut.conj_apply, conj_pow, conj_eq_one_iff, mul_left_inj,
      mul_right_inj]
  · by_cases hy : orderOf y = p ^ (a + 1)
    · refine (dvd_index_mul_fibre IH hP ht hdiv y hy).trans (dvd_of_eq ?_)
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨⟨h.1, fun h1 ↦ ?_⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      have h2 : y ^ p ^ a = 1 := by
        rw [← h.2, ← pow_mul, show m * t * p ^ a = p ^ a * m * t by ring, pow_mul, h1, one_pow]
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [hy] at h3
      exact absurd (Nat.le_of_dvd (pow_pos hp.pos _) h3)
        (not_le.2 (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)))
    · refine (dvd_zero m).trans (dvd_of_eq ?_)
      symm
      rw [mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      right
      intro x hx hxy
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
      refine hy (orderOf_eq_prime_pow (fun h3 ↦ h2 ?_) ?_)
      · rw [← hxy, ← pow_mul] at h3
        calc x ^ (p ^ a * m) = x ^ (p ^ a * m) * ((x ^ (p ^ (a + 1) * m)) ^ (p ^ a * k)) := by
              rw [h1, one_pow, mul_one]
          _ = x ^ (p ^ a * m * (1 + p ^ (a + 1) * k)) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
          _ = (x ^ (m * t * p ^ a)) ^ m := by rw [← ht, ← pow_mul]; congr 1; ring
          _ = 1 := by rw [h3, one_pow]
      · rw [← hxy, ← pow_mul, show m * t * p ^ (a + 1) = p ^ (a + 1) * m * t by ring, pow_mul, h1,
          one_pow]

theorem frobenius_count_aux : ∀ (N : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = N →
    ∀ r n : ℕ, n * r = N → n ∣ Nat.card {x : G // x ^ n = 1} := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro G _ _ hG r
  induction r using Nat.strong_induction_on with
  | _ r IHr =>
  intro n hn
  classical
  let _ := Fintype.ofFinite G
  have hN : 0 < N := hG ▸ Nat.card_pos
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hn0 : n ≠ 0 := by rintro rfl; omega
  by_cases hr : r = 1
  · subst hr
    rw [mul_one] at hn
    subst hn
    have h : ∀ x : G, x ^ n = 1 := fun x ↦ by rw [← hG]; exact pow_card_eq_one'
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), hG]
  have hp : r.minFac.Prime := Nat.minFac_prime hr
  obtain ⟨r', hr'⟩ := Nat.minFac_dvd r
  set p := r.minFac with hpdef
  obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
  have hr'0 : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; simp at hr'; exact hr0 hr')
  have hlt : r' < r := by
    rw [hr']; exact lt_mul_of_one_lt_left hr'0 hp.one_lt
  have hNe : p ^ (a + 1) * m * r' = N := by rw [← hn, hr']; ring
  have h1 : p ^ (a + 1) * m ∣ Nat.card {x : G // x ^ (p ^ (a + 1) * m) = 1} := IHr r' hlt _ hNe
  have hdiv : p ^ (a + 1) * m ∣ Nat.card G := ⟨r', by rw [hG, hNe]⟩
  have IH : ∀ (Q : Type u) [Group Q] [Finite Q], Nat.card Q < Nat.card G → ∀ n, n ∣ Nat.card Q →
      n ∣ Nat.card {q : Q // q ^ n = 1} := by
    intro Q _ _ hQ n hnQ
    obtain ⟨s, hs⟩ := hnQ
    exact IHN _ (hG ▸ hQ) Q rfl s n hs.symm
  have h2 : p ^ a * m ∣ #{x : G | x ^ (p ^ (a + 1) * m) = 1 ∧ ¬ x ^ (p ^ a * m) = 1} :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).pow_left a)
      (pow_dvd_card_new hp hm) (dvd_card_new IH hp hpm hdiv)
  have h3 : Nat.card {x : G // x ^ (p ^ a * m) = 1} +
      #{x : G | x ^ (p ^ (a + 1) * m) = 1 ∧ ¬ x ^ (p ^ a * m) = 1} =
      Nat.card {x : G // x ^ (p ^ (a + 1) * m) = 1} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, ← Finset.card_filter_add_card_filter_not
        (s := ({x : G | x ^ (p ^ (a + 1) * m) = 1} : Finset G)) (fun x ↦ x ^ (p ^ a * m) = 1),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    rw [pow_succ, show p ^ a * p * m = p ^ a * m * p by ring, pow_mul, h, one_pow]
  refine (Nat.dvd_add_left h2).1 (h3 ▸ dvd_trans ?_ h1)
  exact mul_dvd_mul_right (pow_dvd_pow p (Nat.le_succ a)) m

/-- **Frobenius.** If `n` divides `|G|`, then `n` divides the number of solutions of `x ^ n = 1`. -/
theorem frobenius_count (G : Type u) [Group G] [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ Nat.card {x : G // x ^ n = 1} := by
  obtain ⟨r, hr⟩ := hn
  exact frobenius_count_aux _ G rfl r n hr.symm

end Kourovka.Proved
