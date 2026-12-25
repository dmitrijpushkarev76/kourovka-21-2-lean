import KourovkaLean.TrackD.CLowTwo
import KourovkaLean.TrackD.Val

/-!
# TEXT C, 5.3 (ii): `|Inndiag T|_p ≤ p^{2k+1}`, and `C_53_low`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower TypeALieIndex GraphTwistedIndex)

/-- `PSU₃(q)` with the explicit form. -/
theorem su3_model {q : PrimePower} (hv : (LieTypeIndex.twistedA (1 + 1) q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K →+* K), Nat.card K = q.card ^ 2 ∧
      (∀ t, σ t = t ^ q.card) ∧ Function.Involutive σ ∧
      Nonempty (ValidLieTypeIndex.Group ⟨.twistedA (1 + 1) q, hv⟩ ≃*
        (qA K 1).specialIsometryGroup σ ⧸ center _) := by
  set d := (TypeALieIndex.ofTwistedA (1 + 1) q hv).val with hd
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  refine ⟨GaloisField d.characteristic (d.fieldExponent * 2), inferInstance, inferInstance,
    iterateFrobenius _ d.characteristic d.fieldExponent,
    by rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq],
    fun t ↦ by rw [iterateFrobenius_def, hq],
    ValidLieTypeIndex.involutive_iterateFrobenius_galoisField, ?_⟩
  refine fixedPointCandidate_congr
    ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
  exact quotient_center_congr
    (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (1 + 1))
    ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup (1 + 1) q hv).symm⟩

/-- Elements of order divisible by the odd part of `q ± 1`. -/
theorem rk2_elts (hDi : Ext_Dickson) (d : ValidLieTypeIndex) {q : PrimePower} (h : TypeA d.val 2 q)
    (hq3 : 3 ≤ q.card) {c : ℕ} (hc : c = q.card - 1 ∨ c = q.card + 1) {t : ℕ} {x : d.Group}
    (ht : t.Prime) (hQ : orderOf ((ordBase d.val : ℤ) : ZMod t) = 3) (hx : orderOf x = t) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : ∃ s : d.Group, rPart p c ≤ rPart p (orderOf s) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  rcases h with rfl | rfl
  · obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A ⟨.A 2 q, hv⟩ 2 q rfl
    obtain ⟨y, v, hv0, hy, h1⟩ := elts_SL hDi F (hF ▸ hq3) (hF ▸ hc)
    obtain ⟨s, hs⟩ := order_of_fix (MonoidHom.id _) Function.injective_id e ht
      (by rw [hF, ← hQ]; simp [ordBase]) hx y hv0 hy
    exact ⟨s, hs ▸ h1 p hp hp2⟩
  · obtain ⟨K, i1, i2, σ, hK, hσq, hσ, ⟨e⟩⟩ := su3_model hv
    obtain ⟨y, v, hv0, hy, h1⟩ := elts_SU (by omega) hK hσq hσ hc
    obtain ⟨s, hs⟩ := order_of_fix ((qA K 1).specialIsometryGroup σ).subtype
      (Subgroup.subtype_injective _) e ht (by
        have h2 : ((Nat.card K : ℕ) : ZMod t) =
            ((ordBase (.twistedA (1 + 1) q) : ℤ) : ZMod t) ^ 2 := by
          rw [hK]; simp [ordBase]
        have h3 : orderOf ((ordBase (.twistedA (1 + 1) q) : ℤ) : ZMod t) = 3 := hQ
        rw [h2, orderOf_pow' _ two_ne_zero, h3]; norm_num) hx y hv0 hy
    exact ⟨s, hs ▸ rPart_mono hp (orderOf_pos y).ne' h1⟩

/-- The matrix models of `PSL₃(q)`, `PSU₃(q)` in the form needed for `torus_gen`. -/
theorem a2_model (d : ValidLieTypeIndex) {q : PrimePower} (h : TypeA d.val 2 q) :
    ∃ (H F : Type) (_ : Group H) (_ : Finite H) (_ : Field F) (_ : Finite F)
      (j : H →* SpecialLinearGroup (Fin 3) F) (_ : Function.Injective j)
      (_ : d.Group ≃* H ⧸ center H),
      (ordBase d.val = (q.p ^ q.exponent : ℕ) ∧ Nat.card F = q.p ^ q.exponent ∧ ∀ g, ∃ h, j h = g) ∨
      (ordBase d.val = -((q.p ^ q.exponent : ℕ) : ℤ) ∧ Nat.card F = (q.p ^ q.exponent) ^ 2 ∧
        ∃ J : Matrix (Fin 3) (Fin 3) F,
        IsUnit J.det ∧ ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, j h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ q.p ^ q.exponent)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J) := by
  rcases h with h | h
  · obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A d 2 q h
    refine ⟨SpecialLinearGroup (Fin 3) F, F, inferInstance, inferInstance, i1, i2, MonoidHom.id _,
      Function.injective_id, e, .inl ⟨?_, by rw [hF, q.card_def], fun g ↦ ⟨g, rfl⟩⟩⟩
    rw [h, ← q.card_def]; rfl
  · obtain ⟨F, i1, i2, J, H, hF, hJ, hH, ⟨e⟩⟩ := iii_Link_twistedA d 2 q h
    refine ⟨H, F, inferInstance, inferInstance, i1, i2, H.subtype, H.subtype_injective, e,
      .inr ⟨?_, by rw [hF, q.card_def], J, hJ, fun g ↦ ?_⟩⟩
    · rw [h, ← q.card_def]; rfl
    · rw [← q.card_def, ← hH]
      exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun h ↦ ⟨⟨g, h⟩, rfl⟩⟩

theorem prime_ord3_dvd {d : LieTypeIndex} (hd : d.InStandardRange) {q : PrimePower}
    (h : TypeA d 2 q) {t : ℕ} (ht : t.Prime) (hQ : orderOf ((ordBase d : ℤ) : ZMod t) = 3) :
    t ∣ lieOrder d := by
  refine dvd_order_of_dvd h hd ht (i := 3) (by norm_num) le_rfl ?_ ?_
  · rw [dvd_iff_ord, hQ]
  · intro h1
    have h2 : (t : ℤ) ∣ ordBase d ^ 1 - 1 := by rwa [pow_one]
    rw [dvd_iff_ord, hQ] at h2
    omega

/-- `(Q² + Q + 1)_p ≤ p^k`, `p ≠ 3`. -/
theorem trin_bound (hA : III_centralizers_A) (hO : Ext_Orders) (hS : Ext_Simple)
    (d : ValidLieTypeIndex) {q : PrimePower} (h : TypeA d.val 2 q) {p k : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hB : PBound d.Group p k) :
    rPart p (ordBase d.val ^ 2 + ordBase d.val + 1).natAbs ≤ p ^ k := by
  haveI := finite_lie hO d
  haveI := Fact.mk hp
  by_cases hdv : p ∣ (ordBase d.val ^ 2 + ordBase d.val + 1).natAbs
  swap
  · rw [rPart_one_of hdv]; exact Nat.one_le_pow _ _ hp.pos
  have hδ : Nat.gcd 3 (ordBase d.val - 1).natAbs ∣ 3 := Nat.gcd_dvd_left _ _
  have hδ0 : 0 < Nat.gcd 3 (ordBase d.val - 1).natAbs := Nat.pos_of_dvd_of_pos hδ (by norm_num)
  have hpδ : ¬ p ∣ Nat.gcd 3 (ordBase d.val - 1).natAbs := fun h1 ↦
    hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (h1.trans hδ))
  have hQ : orderOf ((ordBase d.val : ℤ) : ZMod p) = 3 := by
    rw [← qc_mul] at hdv
    exact (order_three_iff hp).1 ((hp.dvd_mul.1 hdv).resolve_right hpδ)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := d.Group) p
    (by rw [hO d]; exact prime_ord3_dvd d.2.1 h hp hQ)
  obtain ⟨H, F, _, _, _, _, j, hj, e, hcase⟩ := a2_model d h
  obtain ⟨-, F₀, -, -, W, hW, hWc, hWn⟩ := torus_gen j hj e q.prime_p q.exponent_pos.ne' hcase
    (nonabSimple_lie hO hS d).2.2 hp hp3 hQ hx
  have h1 := (hA d 2 q h p x hp hx).1 hQ
  have e1 : (ordBase d.val ^ (2 + 1) - 1).natAbs = (ordBase d.val ^ 2 + ordBase d.val + 1).natAbs *
      (ordBase d.val - 1).natAbs := by rw [← Int.natAbs_mul]; congr 1; ring
  have e2 : diagNumber d.val = Nat.gcd 3 (ordBase d.val - 1).natAbs := diag_Q h
  have hQ1 : 0 < (ordBase d.val - 1).natAbs := by
    rw [Int.natAbs_pos, sub_ne_zero]
    simpa using ordBase_ne h (le_refl 1)
  rw [e1, e2, mul_comm (ordBase d.val - 1).natAbs, ← mul_assoc] at h1
  have h2 := Nat.dvd_of_mul_dvd_mul_right hQ1 h1
  have h3 := (Nat.mul_dvd_mul_right (card_dvd_of_le hWc) _).trans h2
  have hT0 : 0 < (ordBase d.val ^ 2 + ordBase d.val + 1).natAbs := by
    have := trinom_cast (ordBase d.val)
    have h4 : 0 < ordBase d.val ^ 2 + ordBase d.val + 1 := by
      nlinarith [sq_nonneg (2 * ordBase d.val + 1)]
    omega
  have h4 := le_antisymm hWn (Nat.le_of_dvd hT0 h3)
  haveI := hW
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := W)
  rw [h4, rPart_mul Nat.card_pos.ne' hδ0.ne', rPart_one_of hpδ, mul_one, ← hg, ← Subgroup.orderOf_coe]
  exact hB.rPart_le hp dvd_rfl

/-- The bound for `|Inndiag T|` in rank 2. -/
theorem low_rank2 (hA : III_centralizers_A) (hO : Ext_Orders) (hS : Ext_Simple) (hDi : Ext_Dickson)
    (d : ValidLieTypeIndex) (hd : IsRankTwoCase d.val) {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : p ≠ d.val.characteristic) (hB : PBound d.Group p k) :
    rPart p (inndiagOrder d.val) ≤ p ^ (2 * k + 1) := by
  haveI := finite_lie hO d
  obtain ⟨-, -, -, -, -, -, -, -, r2, -⟩ := Item3.textC_5
  have hv := (LieTypeIndex.valid_iff _).1 d.2
  rw [LieTypeIndex.inStandardRange_iff, LieTypeIndex.isDuplicateRepresentative_iff] at hv
  obtain ⟨q, h, hq3⟩ : ∃ q, TypeA d.val 2 q ∧ 3 ≤ q.card := by
    revert hd hv
    generalize d.val = d
    cases d with
    | A n q =>
      intro hd hv
      obtain rfl : n = 2 := hd
      have := two_le_card q
      refine ⟨q, .inl rfl, ?_⟩
      by_contra h3
      exact hv.2 (.inr (.inl ⟨rfl, by omega⟩))
    | twistedA n q =>
      intro hd hv
      obtain rfl : n = 2 := hd
      exact ⟨q, .inr rfl, hv.1.2 rfl⟩
    | _ => intro hd; exact absurd hd id
  obtain ⟨b0, b1, b2, -⟩ := ordBase_abs h
  have hpw : ¬ p ∣ q.card := by
    rw [q.card_def]; intro h1
    exact hpc (b2 ▸ (Nat.prime_dvd_prime_iff_eq hp q.prime_p).1 (hp.dvd_of_dvd_pow h1))
  -- a prime `t` of order 3
  obtain ⟨t, ht, htQ⟩ : ∃ t, t.Prime ∧ orderOf ((ordBase d.val : ℤ) : ZMod t) = 3 := by
    have h1 := (qc_bounds b0).2
    have h2 : qc (ordBase d.val) ≠ 1 := by
      intro h2; rw [h2] at h1; nlinarith
    obtain ⟨t, ht, h3⟩ := Nat.exists_prime_and_dvd h2
    exact ⟨t, ht, (order_three_iff ht).1 h3⟩
  haveI := Fact.mk ht
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := d.Group) t
    (by rw [hO d]; exact prime_ord3_dvd d.2.1 h ht htQ)
  have bd : ∀ c, c = q.card - 1 ∨ c = q.card + 1 → rPart p c ≤ p ^ k := fun c hc ↦ by
    obtain ⟨s, hs⟩ := rk2_elts hDi d h hq3 hc ht htQ hx hp hp2
    exact hs.trans (hB.rPart_le hp dvd_rfl)
  have ab := AB b0 (by omega)
  have h1 : rPart p (ordBase d.val - 1).natAbs ≤ p ^ k ∧
      rPart p (ordBase d.val + 1).natAbs ≤ p ^ k := by
    rcases ab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨bd _ (.inl rfl), bd _ (.inr rfl)⟩
    · exact ⟨bd _ (.inr rfl), bd _ (.inl rfl)⟩
  have h2 := (r2 p q.card (ordBase d.val) hp hp2 (by omega) hpw b0).2.2.2.2 k
  simp only [pPart_eq_rPart' hp] at h2
  have h3 := h2 h1.1 h1.2 fun hp3 ↦ trin_bound hA hO hS d h hp hp3 hB
  have h4 : inndiagOrder d.val = q.card ^ 3 *
      ((ordBase d.val ^ 2 - 1) * (ordBase d.val ^ 3 - 1)).natAbs := by
    rw [inndiag_Q h, Int.natAbs_mul]
    simp [Finset.prod_Icc_succ_top]
  rw [h4, rPart_mul_left (fun h5 ↦ hpw (hp.dvd_of_dvd_pow h5))]
  · exact h3
  · rw [Int.natAbs_mul]
    exact Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (sub_ne_zero.2 (ordBase_ne h (by norm_num))))
      (Int.natAbs_ne_zero.2 (sub_ne_zero.2 (ordBase_ne h (by norm_num))))

theorem c_53_low (hA : III_centralizers_A) : C_53_low := by
  intro hO hS hOut hDi hCT X _ _ hAS d hd p k hp hp2 hpc hX
  obtain ⟨e⟩ := hd
  have h1 := low_almost hO hS hOut d e hp hX
  have hB : PBound d.Group p k :=
    PBound.of_injective hX ((Subgroup.socle X).subtype.comp e.symm.toMonoidHom)
      ((Subgroup.subtype_injective _).comp e.symm.injective)
  have hg : IsCyclicCase d.val ∨ IsRankTwoCase d.val → rPart p (graphNumber d.val) = 1 := by
    intro hc
    refine rPart_one_of fun h2 ↦ ?_
    have h3 : graphNumber d.val ∣ 2 := by
      revert hc
      generalize d.val = d
      cases d with
      | A n q => intro _; simp only [graphNumber]; split_ifs <;> norm_num
      | twistedA n q | suzuki m | reeG2 m => intro _; simp [graphNumber]
      | _ => rintro (h | h) <;> exact absurd h id
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h2.trans h3))
  constructor
  · intro hc
    rw [hg (.inl hc), mul_one] at h1
    refine h1.trans ?_
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (low_cyclic hS hDi hCT d hO hc hp hp2 hpc hB)
  · intro hc
    rw [hg (.inr hc), mul_one] at h1
    refine h1.trans ?_
    rw [show 3 * k + 1 = (2 * k + 1) + k by ring, pow_add]
    exact Nat.mul_le_mul_right _ (low_rank2 hA hO hS hDi d hc hp hp2 hpc hB)

end Kourovka.Blueprint.TD
