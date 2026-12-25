import KourovkaLean.TrackA.AltExpCard
import KourovkaLean.TrackA.AltFourSeven

/-!
# Vol. II, Part II, 4.1: members of `P` and the classes `e` with `a(e) = 1`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset Polynomial

/-- In `X/Z(X)`, `X` perfect, an element of order prime to `|Z(X)|` keeps its order. -/
theorem exists_order_group (hQ : Ext_Quasisimple) (d : ValidLieTypeIndex) (hd : d.val ≠ .tits)
    (x : d.FixedPoints) (h : (orderOf x).Coprime (diagNumber d.val)) :
    ∃ y : d.Group, orderOf y = orderOf x := by
  obtain ⟨h1, h2⟩ := hQ d hd
  let e : commutator d.FixedPoints ≃* d.FixedPoints := (MulEquiv.subgroupCongr h1).trans topEquiv
  have h3 : Nat.card (center (commutator d.FixedPoints)) = diagNumber d.val := by
    rw [← h2]; exact Nat.card_congr (Subgroup.centerCongr e).toEquiv
  set x' := e.symm x with hx'
  have hxo : orderOf x' = orderOf x := e.symm.orderOf_eq x
  let y : d.Group := QuotientGroup.mk x'
  refine ⟨y, Nat.dvd_antisymm ?_ ?_⟩
  · rw [← hxo]; exact orderOf_map_dvd (QuotientGroup.mk' (center (commutator d.FixedPoints))) x'
  · have h4 : x' ^ orderOf y ∈ center (commutator d.FixedPoints) := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_orderOf_eq_one y
    have h5 : (x' ^ orderOf y) ^ diagNumber d.val = 1 := by
      rw [← h3]
      have := pow_card_eq_one' (x := (⟨_, h4⟩ : center (commutator d.FixedPoints)))
      exact congrArg Subtype.val this
    rw [← pow_mul] at h5
    have h6 := orderOf_dvd_of_pow_eq_one h5
    rw [hxo] at h6
    exact h.dvd_of_dvd_mul_right h6

/-! ### Primes and factors -/

section Factor

variable {p Q : ℕ}

/-- If `p` divides `f(Q)`, then `Φ_e` divides `f`, for `e = ord_p(Q)`. -/
def Detects (p Q : ℕ) (f : ℤ[X]) : Prop :=
  (p : ℤ) ∣ f.eval (Q : ℤ) → cyclotomic (orderOf (Q : ZMod p)) ℤ ∣ f

theorem Detects.mul (hp : p.Prime) {f g : ℤ[X]} (hf : Detects p Q f) (hg : Detects p Q g) :
    Detects p Q (f * g) := by
  intro h
  rw [eval_mul] at h
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_mul.1 h with h | h
  · exact (hf h).mul_right _
  · exact (hg h).mul_left _

theorem Detects.prod (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℤ[X]) (h : ∀ i ∈ s, Detects p Q (f i)) :
    Detects p Q (∏ i ∈ s, f i) := by
  intro hd
  rw [eval_prod] at hd
  obtain ⟨i, hi, h1⟩ := ((Nat.prime_iff_prime_int.1 hp).dvd_finsetProd_iff _).1 hd
  exact (h i hi h1).trans (dvd_prod_of_mem f hi)

theorem int_dvd_iff (z : ℤ) : (p : ℤ) ∣ z ↔ (z : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z p).symm

theorem Detects.X_pow (hp : p.Prime) (hQ : ¬ p ∣ Q) (N : ℕ) : Detects p Q (X ^ N) := by
  intro h
  rw [eval_pow, eval_X] at h
  exact absurd (Int.natCast_dvd_natCast.1 ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h)) hQ

theorem Detects.sub (i : ℕ) (hi : 1 ≤ i) : Detects p Q (X ^ i - 1) := by
  intro h
  rw [int_dvd_iff] at h
  simp only [eval_sub, eval_pow, eval_X, eval_one] at h
  push_cast at h
  have h1 := orderOf_dvd_of_pow_eq_one (sub_eq_zero.1 h)
  refine (cyclotomic.dvd_X_pow_sub_one _ ℤ).trans ?_
  obtain ⟨k, rfl⟩ := h1
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow ((X : ℤ[X]) ^ orderOf (Q : ZMod p)) 1 k

theorem Detects.add (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) (hi : 1 ≤ i) :
    Detects p Q (X ^ i + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  intro h
  rw [int_dvd_iff] at h
  simp only [eval_add, eval_pow, eval_X, eval_one] at h
  push_cast at h
  have h1 : (Q : ZMod p) ^ i = -1 := eq_neg_of_add_eq_zero_left h
  have h2 : (Q : ZMod p) ^ (2 * i) = 1 := by rw [mul_comm, pow_mul, h1]; ring
  have h3 := orderOf_dvd_of_pow_eq_one h2
  have h4 : ¬ orderOf (Q : ZMod p) ∣ i := by
    intro h5
    rw [orderOf_dvd_iff_pow_eq_one, h1] at h5
    exact ZMod.neg_one_ne_one h5
  have he : 1 ≤ orderOf (Q : ZMod p) := Nat.pos_of_dvd_of_pos h3 (by omega)
  have h5 := em_add he hi
  rw [if_pos ⟨h3, h4⟩, emultiplicity_eq_coe, pow_one] at h5
  exact h5.1

theorem Detects.eight (hp : p.Prime) (hp3 : p ≠ 3) : Detects p Q (X ^ 8 + X ^ 4 + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  rw [int_dvd_iff] at h
  simp only [eval_add, eval_pow, eval_X, eval_one] at h
  push_cast at h
  have h2 : (Q : ZMod p) ^ 12 = 1 := by linear_combination ((Q : ZMod p) ^ 4 - 1) * h
  have h3 := orderOf_dvd_of_pow_eq_one h2
  have h4 : ¬ orderOf (Q : ZMod p) ∣ 4 := by
    intro h5
    rw [orderOf_dvd_iff_pow_eq_one] at h5
    rw [show (Q : ZMod p) ^ 8 = (Q ^ 4) ^ 2 by ring, h5] at h
    have h6 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 h6))
  have he : 1 ≤ orderOf (Q : ZMod p) := Nat.pos_of_dvd_of_pos h3 (by omega)
  have h5 := em_eight he
  rw [if_pos h3, if_neg h4, emultiplicity_eq_coe, pow_one] at h5
  exact h5.1

end Factor

theorem detects_generic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (d : LieTypeIndex) (hd : d.Valid)
    (hh : ¬ d.UsesHalfFrobenius) (hr : ¬ p ∣ d.fieldOrder) :
    Detects p d.fieldOrder (genericOrder d) := by
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hX := fun N ↦ Detects.X_pow hp hr N
  have hS := fun i hi ↦ Detects.sub (p := p) (Q := d.fieldOrder) i hi
  have hA := fun i hi ↦ Detects.add (Q := d.fieldOrder) hp (by omega) i hi
  have h8 := Detects.eight (Q := d.fieldOrder) hp (by omega)
  have m := fun {f g : ℤ[X]} ↦ Detects.mul (p := p) (Q := d.fieldOrder) (f := f) (g := g) hp
  have pr := fun s f ↦ Detects.prod (p := p) (Q := d.fieldOrder) hp s f
  cases d with
  | A n q =>
    exact m (hX _) (pr _ _ fun i hi ↦ hS i (by rw [mem_Icc] at hi; omega))
  | twistedA n q =>
    refine m (hX _) (pr _ _ fun i hi ↦ ?_)
    have hi : 1 ≤ i := by rw [mem_Icc] at hi; omega
    rcases Nat.even_or_odd i with h | h
    · rw [h.neg_one_pow]; exact hS i hi
    · rw [h.neg_one_pow, sub_neg_eq_add]; exact hA i hi
  | B n q | C n q =>
    exact m (hX _) (pr _ _ fun i hi ↦ hS (2 * i) (by rw [mem_Icc] at hi; omega))
  | D n q =>
    exact m (m (hX _) (hS n (by omega))) (pr _ _ fun i hi ↦ hS (2 * i) (by rw [mem_Icc] at hi; omega))
  | twistedD n q =>
    exact m (m (hX _) (hA n (by omega))) (pr _ _ fun i hi ↦ hS (2 * i) (by rw [mem_Icc] at hi; omega))
  | E6 q =>
    exact m (hX _) (m (m (m (m (m (hS 2 (by norm_num)) (hS 5 (by norm_num))) (hS 6 (by norm_num)))
      (hS 8 (by norm_num))) (hS 9 (by norm_num))) (hS 12 (by norm_num)))
  | twistedE6 q =>
    exact m (hX _) (m (m (m (m (m (hS 2 (by norm_num)) (hA 5 (by norm_num))) (hS 6 (by norm_num)))
      (hS 8 (by norm_num))) (hA 9 (by norm_num))) (hS 12 (by norm_num)))
  | E7 q =>
    exact m (hX _) (m (m (m (m (m (m (hS 2 (by norm_num)) (hS 6 (by norm_num))) (hS 8 (by norm_num)))
      (hS 10 (by norm_num))) (hS 12 (by norm_num))) (hS 14 (by norm_num))) (hS 18 (by norm_num)))
  | E8 q =>
    exact m (hX _) (m (m (m (m (m (m (m (hS 2 (by norm_num)) (hS 8 (by norm_num)))
      (hS 12 (by norm_num))) (hS 14 (by norm_num))) (hS 18 (by norm_num))) (hS 20 (by norm_num)))
      (hS 24 (by norm_num))) (hS 30 (by norm_num)))
  | F4 q =>
    exact m (hX _) (m (m (m (hS 2 (by norm_num)) (hS 6 (by norm_num))) (hS 8 (by norm_num)))
      (hS 12 (by norm_num)))
  | G2 q => exact m (hX _) (m (hS 2 (by norm_num)) (hS 6 (by norm_num)))
  | trialityD4 q => exact m (hX _) (m (m h8 (hS 6 (by norm_num))) (hS 2 (by norm_num)))
  | suzuki m | reeG2 m | reeF4 m | tits => exact absurd trivial hh

/-- The generic order at `q` is `|Inndiag T|`. -/
theorem eval_generic (d : LieTypeIndex) (hh : ¬ d.UsesHalfFrobenius) :
    (genericOrder d).eval (d.fieldOrder : ℤ) = (inndiagOrder d : ℤ) := by
  have hc : ∀ (q : PrimePower) (i : ℕ), ((q.card ^ i - 1 : ℕ) : ℤ) = (q.card : ℤ) ^ i - 1 := by
    intro q i
    have : 0 < q.card := by rw [q.card_def]; exact pow_pos q.prime_p.pos _
    rw [Nat.cast_sub (Nat.one_le_pow _ _ this)]; push_cast; rfl
  have ht : ∀ (q : PrimePower) (i : ℕ), ((twistedFactor q.card i : ℕ) : ℤ) =
      (q.card : ℤ) ^ i - (-1) ^ i := by
    intro q i
    unfold twistedFactor
    split_ifs with h
    · rw [hc, h.neg_one_pow]
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; push_cast; ring
  cases d with
  | suzuki m | reeG2 m | reeF4 m | tits => exact absurd trivial hh
  | _ =>
    simp only [genericOrder, inndiagOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA,
      LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D,
      LieTypeIndex.fieldOrder_twistedD, LieTypeIndex.fieldOrder_E6, LieTypeIndex.fieldOrder_twistedE6,
      LieTypeIndex.fieldOrder_E7, LieTypeIndex.fieldOrder_E8, LieTypeIndex.fieldOrder_F4,
      LieTypeIndex.fieldOrder_G2, LieTypeIndex.fieldOrder_trialityD4,
      eval_mul, eval_prod, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_neg,
      Nat.cast_mul, Nat.cast_prod, hc, ht, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- `p ∣ Φ_e(Q)` for `e = ord_p(Q)`. -/
theorem dvd_cyclotomic_eval {p Q : ℕ} (hp : p.Prime) (hQ : ¬ p ∣ Q) :
    (p : ℤ) ∣ (cyclotomic (orderOf (Q : ZMod p)) ℤ).eval (Q : ℤ) ∧
      1 ≤ orderOf (Q : ZMod p) ∧ orderOf (Q : ZMod p) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : (Q : ZMod p) ≠ 0 := fun h ↦ hQ ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h1 : orderOf (Q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h0
  have h2 : 1 ≤ orderOf (Q : ZMod p) := Nat.pos_of_dvd_of_pos h1 (by have := hp.two_le; omega)
  refine ⟨?_, h2, h1⟩
  haveI : NeZero ((orderOf (Q : ZMod p) : ℕ) : ZMod p) := ⟨fun h ↦ by
    have h3 := Nat.le_of_dvd h2 ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have h4 := Nat.le_of_dvd (by have := hp.two_le; omega) h1
    have := hp.two_le; omega⟩
  have h3 := (isRoot_cyclotomic_iff (R := ZMod p)).2 (IsPrimitiveRoot.orderOf (Q : ZMod p))
  have h4 := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic (orderOf (Q : ZMod p)) ℤ) (Q : ℤ)
  rw [map_cyclotomic_int, Int.cast_natCast, Int.cast_id] at h4
  rw [int_dvd_iff, ← Int.coe_castRingHom, ← h4]
  exact h3

/-- For `T` of Lie type, `|T| ∣ n!/2`, a member `p ≠ r` of `P` does not divide `d`. -/
theorem not_dvd_diagNumber {n p : ℕ} (hn : 13 ≤ n) (hp : p ∈ PSet n) (d : LieTypeIndex)
    (hd : d.Valid) (hdv : lieOrder d ∣ n.factorial / 2) : ¬ p ∣ diagNumber d := by
  intro h
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  obtain ⟨m, q, hm, hpm⟩ := (dvd_of_dvd_diagNumber p1 (by omega) d h).1
  have h1 := ((alt_2_1 d hd).2.2 n (by omega) hdv).1
  have h2 := Nat.le_of_dvd (by omega) hpm
  have h3 : 6 * p ≤ m * (m + 1) := Nat.mul_le_mul (by omega) h2
  have h4 : lieN d = m * (m + 1) / 2 := by rcases hm with rfl | rfl <;> rfl
  have h5 : 1 * (1 * lieN d) ≤ (d.characteristic - 1) * (d.fieldExponent * lieN d) :=
    Nat.mul_le_mul (by have := d.characteristic_prime.two_le; omega)
      (Nat.mul_le_mul_right _ (fieldExponent_pos d))
  omega

/-- `a(e) = 1` for `e = ord_p(q)`, `p ∈ P`. -/
theorem expOne_of_mem {n p : ℕ} (hn : 13 ≤ n) (hp : p ∈ PSet n) (d : LieTypeIndex) (hd : d.Valid)
    (hh : ¬ d.UsesHalfFrobenius) (hdv : lieOrder d ∣ n.factorial / 2) (hpd : p ∣ lieOrder d)
    (hr : ¬ p ∣ d.fieldOrder) : ExpOne d (orderOf (d.fieldOrder : ZMod p)) := by
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  obtain ⟨c1, c2, -⟩ := dvd_cyclotomic_eval p1 hr
  obtain ⟨R, i1, i2, i3, -⟩ := inndiagOrder_form d hd
  have hdd : diagNumber d ∣ inndiagOrder d := i1 ▸ i3.mul_left _
  have hG := eval_generic d hh
  have h1 : (p : ℤ) ∣ (genericOrder d).eval (d.fieldOrder : ℤ) := by
    rw [hG, Int.natCast_dvd_natCast]; exact hpd.trans (Nat.div_dvd_of_dvd hdd)
  refine ⟨c2, detects_generic p1 (by omega) d hd hh hr h1, fun ⟨g, hg⟩ ↦ ?_⟩
  rw [hg, eval_mul, eval_pow] at hG
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (inndiagOrder d : ℤ) := by
    rw [← hG]; push_cast; exact (pow_dvd_pow_of_dvd c1 2).mul_right _
  rw [Int.natCast_dvd_natCast, ← Nat.div_mul_cancel hdd] at h2
  have h3 : p ^ 2 ∣ lieOrder d := (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd p1).2
    (not_dvd_diagNumber hn hp d hd hdv))).dvd_of_dvd_mul_right h2
  exact PSet.sq_not_dvd (by omega) hp ((h3.trans hdv).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))

/-- **4.1.** -/
theorem alt_4_1 : Alt_4_1 := by
  intro hO hQ hB n hn d hh hc p hp hpr
  have hdv : lieOrder d.val ∣ n.factorial / 2 := by rw [← hO d]; exact hc.1
  have hpow : d.val.fieldOrder = d.val.characteristic ^ d.val.fieldExponent :=
    LieTypeIndex.fieldOrder_eq_characteristic_pow d.val
  have nr : ∀ p ∈ PSet n, p ≠ d.val.characteristic → ¬ p ∣ d.val.fieldOrder := by
    intro p hp hne h
    rw [hpow] at h
    exact hne ((Nat.prime_dvd_prime_iff_eq (mem_PSet.1 hp).1 d.val.characteristic_prime).1
      ((mem_PSet.1 hp).1.dvd_of_dvd_pow h))
  have key : ∀ p ∈ PSet n, p ≠ d.val.characteristic →
      ExpOne d.val (orderOf (d.val.fieldOrder : ZMod p)) := fun p hp hne ↦
    expOne_of_mem (by omega) hp d.val d.2 hh hdv (by rw [← hO d]; exact hc.2.1 p hp) (nr p hp hne)
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  refine ⟨?_, key p hp hpr, ?_, ?_⟩
  · by_contra h
    obtain rfl : p = 10 := by omega
    norm_num at p1
  · rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
    have h1 : ((d.val.characteristic : ZMod p)) ^ d.val.fieldExponent = (d.val.fieldOrder : ZMod p) := by
      rw [hpow]; push_cast; rfl
    rw [h1, pow_orderOf_eq_one]
  · intro p' hp' hpr' hne heq
    have q1 := (mem_PSet.1 hp').1
    obtain ⟨e1, e2, e3⟩ := key p hp hpr
    obtain ⟨c1, -⟩ := dvd_cyclotomic_eval p1 (nr p hp hpr)
    obtain ⟨c2, -⟩ := dvd_cyclotomic_eval q1 (nr p' hp' hpr')
    rw [heq] at c2
    set e := orderOf (d.val.fieldOrder : ZMod p) with he
    obtain ⟨T, A, ⟨g, hT⟩, -, hAT, hA⟩ := hB d e 1 hh e1 le_rfl (by rwa [pow_one]) e3
    rw [pow_one] at hA
    have hTc : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := by
      rw [hT]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm a b, map_mul, map_mul]
    rw [← hA, Int.natCast_dvd_natCast] at c1 c2
    have hpos : 0 < Nat.card A := by
      have : (0 : ℤ) < Nat.card A := by
        rw [hA]
        refine cyclotomic_pos' e ?_
        have := Nat.one_lt_pow (fieldExponent_pos d.val).ne' d.val.characteristic_prime.one_lt
        rw [← hpow] at this
        exact_mod_cast this
      exact_mod_cast this
    haveI : Finite A := Nat.finite_of_card_ne_zero hpos.ne'
    haveI : Fact p.Prime := ⟨p1⟩
    haveI : Fact p'.Prime := ⟨q1⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p c1
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := A) p' c2
    have hxy : orderOf ((x : d.AmbientGroup) * y) = p * p' := orderOf_mul_primes p1 q1 (Ne.symm hne)
      (by rw [Subgroup.orderOf_coe, hx]) (by rw [Subgroup.orderOf_coe, hy])
      (hTc x (hAT x.2).1 y (hAT y.2).1)
    have hF : (x : d.AmbientGroup) * y ∈ fixedSubgroup d.steinberg :=
      mul_mem (hAT x.2).2 (hAT y.2).2
    have ht : d.val ≠ .tits := by
      intro h; rw [h] at hh; exact hh trivial
    have ho : orderOf (⟨_, hF⟩ : d.FixedPoints) = p * p' := by
      rw [← hxy]; exact Subgroup.orderOf_mk _ hF
    obtain ⟨z, hz⟩ := exists_order_group hQ d ht ⟨_, hF⟩ (by
      rw [ho]
      exact Nat.Coprime.mul_left
        ((Nat.Prime.coprime_iff_not_dvd p1).2 (not_dvd_diagNumber (by omega) hp _ d.2 hdv))
        ((Nat.Prime.coprime_iff_not_dvd q1).2 (not_dvd_diagNumber (by omega) hp' _ d.2 hdv)))
    exact hc.2.2 p hp p' hp' (Ne.symm hne) ⟨z, hz.trans ho⟩

end Kourovka.Blueprint
