import KourovkaLean.Blueprint.TextM
import KourovkaLean.TrackC.TwistedA

/-!
# TEXT M, section 5: the group `Herm_2(F_{w²}) = w^4` in `PSU_4(w)`
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- The fixed elements of `σ`. -/
def fixS (σ : K →+* K) : AddSubgroup K where
  carrier := {x | σ x = x}
  zero_mem' := map_zero σ
  add_mem' {a b} ha hb := by
    change σ (a + b) = _
    rw [map_add, show σ a = a from ha, show σ b = b from hb]
  neg_mem' {a} ha := by
    change σ (-a) = _
    rw [map_neg, show σ a = a from ha]

theorem card_fixS [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q)
    (hσq : ∀ t, σ t = t ^ q) (hσ : Function.Involutive σ) : Nat.card (fixS σ) = q := by
  classical
  haveI := Fintype.ofFinite K
  -- at most `q` roots
  have root : ∀ (e : K) (S : AddSubgroup K), (∀ x ∈ S, x ^ q = e * x) → Nat.card S ≤ q := by
    intro e S hS
    let P : Polynomial K := Polynomial.X ^ q - Polynomial.C e * Polynomial.X
    have hP : P.natDegree = q := by
      have h1 : (Polynomial.C e * Polynomial.X : Polynomial K).natDegree < q :=
        lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le e _).trans Polynomial.natDegree_X_le) (by omega)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp only [Polynomial.natDegree_X_pow]
      exact h1
    have hP0 : P ≠ 0 := by intro h; rw [h] at hP; simp at hP; omega
    have h1 : (S : Set K).toFinset.card ≤ P.roots.toFinset.card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Set.mem_toFinset] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [hS x hx, sub_self]
    have h2 := (h1.trans (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' P)
    rw [hP, Set.toFinset_card, ← Nat.card_eq_fintype_card] at h2
    exact h2
  let tr : K →+ K := AddMonoidHom.id K + σ.toAddMonoidHom
  have htr : ∀ x, tr x = x + σ x := fun _ ↦ rfl
  have h1 : Nat.card tr.ker ≤ q := root (-1) _ fun x hx ↦ by
    have h2 : x + σ x = 0 := hx
    rw [← hσq]; linear_combination h2
  have h2 : tr.range ≤ fixS σ := by
    rintro _ ⟨x, rfl⟩
    change σ (x + σ x) = x + σ x
    rw [map_add, hσ, add_comm]
  have h3 : Nat.card tr.ker * Nat.card tr.range = q ^ 2 := by
    rw [← hK, ← AddSubgroup.index_ker]; exact AddSubgroup.card_mul_index _
  have h4 : Nat.card (fixS σ) ≤ q := root 1 _ fun x hx ↦ by
    rw [← hσq, one_mul]; exact hx
  have h5 : Nat.card tr.range ≤ Nat.card (fixS σ) :=
    Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective h2)
  refine le_antisymm h4 ?_
  by_contra h6
  have h7 : Nat.card tr.ker * Nat.card tr.range < q * q :=
    Nat.mul_lt_mul_of_le_of_lt h1 (by omega) (by omega)
  rw [h3, pow_two] at h7
  exact lt_irrefl _ h7

/-- `(1, B; 0, 1)`, `B = (a, b; c, -σ a)`. -/
def upM (σ : K →+* K) (a b c : K) : Matrix (Fin (2 + 1 + 1)) (Fin (2 + 1 + 1)) K :=
  !![1, 0, a, b; 0, 1, c, -σ a; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The opposite element. -/
def loM (K : Type) [Field K] : Matrix (Fin (2 + 1 + 1)) (Fin (2 + 1 + 1)) K :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 1, 0, 0, 1]

theorem bf_four (x y : Fin (2 + 1 + 1) → K) : bf (qA K 2) σ x y =
    σ (x 0) * y 3 - σ (x 1) * y 2 + σ (x 2) * y 1 - σ (x 3) * y 0 := by
  rw [bf_qA]
  refine (Fin.sum_univ_four _).trans ?_
  change σ (x 0) * ((-1) ^ 0 * y 3) + σ (x 1) * ((-1) ^ 1 * y 2) + σ (x 2) * ((-1) ^ 2 * y 1) +
    σ (x 3) * ((-1) ^ 3 * y 0) = _
  ring

theorem mulVec_up (a b c : K) (x : Fin (2 + 1 + 1) → K) : upM σ a b c *ᵥ x =
    ![x 0 + a * x 2 + b * x 3, x 1 + c * x 2 - σ a * x 3, x 2, x 3] := by
  ext i
  fin_cases i <;> simp [upM, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem mulVec_lo (x : Fin (2 + 1 + 1) → K) : loM K *ᵥ x = ![x 0, x 1, x 1 + x 2, x 0 + x 3] := by
  ext i
  fin_cases i <;> simp [loM, mulVec, dotProduct, Fin.sum_univ_four]

/-- `(1, B; 0, 1)` in `SU_4`. -/
def upSU (hσ : Function.Involutive σ) (a : K) (b c : fixS σ) : (qA K 2).specialIsometryGroup σ :=
  ⟨⟨upM σ a b c, by simp [upM, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]⟩, by
    refine mem_specialIsometryGroup_iff.2 (transpose_map_mul_mul_eq_self fun x y ↦ ?_)
    change bf (qA K 2) σ (upM σ a b c *ᵥ x) (upM σ a b c *ᵥ y) = bf (qA K 2) σ x y
    have hb : σ b = b := b.2
    have hc : σ c = c := c.2
    rw [mulVec_up, mulVec_up, bf_four, bf_four]
    simp only [Matrix.cons_val, map_add, map_sub, map_mul, hσ a, hb, hc]
    ring⟩

/-- The opposite element in `SU_4`. -/
def loSU (σ : K →+* K) : (qA K 2).specialIsometryGroup σ :=
  ⟨⟨loM K, by simp [loM, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]⟩, by
    refine mem_specialIsometryGroup_iff.2 (transpose_map_mul_mul_eq_self fun x y ↦ ?_)
    change bf (qA K 2) σ (loM K *ᵥ x) (loM K *ᵥ y) = bf (qA K 2) σ x y
    rw [mulVec_lo, mulVec_lo, bf_four, bf_four]
    simp only [Matrix.cons_val, map_add]
    ring⟩

/-- The group `Herm_2`. -/
def upHom (hσ : Function.Involutive σ) :
    Multiplicative (K × (fixS σ × fixS σ)) →* (qA K 2).specialIsometryGroup σ :=
  MonoidHom.mk' (fun p ↦ upSU hσ p.toAdd.1 p.toAdd.2.1 p.toAdd.2.2) fun p p' ↦ by
    refine specialIsometryGroup_ext ?_
    change upM σ _ _ _ = upM σ _ _ _ * upM σ _ _ _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upM, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem upHom_center (hσ : Function.Involutive σ) (p : Multiplicative (K × (fixS σ × fixS σ)))
    (h : upHom hσ p ∈ center ((qA K 2).specialIsometryGroup σ)) : p = 1 := by
  have h1 := mem_center_iff.1 h (loSU σ)
  have h2 : loM K * upM σ p.toAdd.1 p.toAdd.2.1 p.toAdd.2.2 =
      upM σ p.toAdd.1 p.toAdd.2.1 p.toAdd.2.2 * loM K :=
    congrArg (fun x : (qA K 2).specialIsometryGroup σ ↦
      ((x : SpecialLinearGroup (Fin (2 + 1 + 1)) K) : Matrix (Fin (2 + 1 + 1)) (Fin (2 + 1 + 1)) K)) h1
  have e1 := congrFun (congrFun h2 0) 0
  have e2 := congrFun (congrFun h2 0) 1
  have e3 := congrFun (congrFun h2 1) 1
  simp [loM, upM, Matrix.mul_apply, Fin.sum_univ_four] at e1 e2 e3
  apply Multiplicative.toAdd.injective
  exact Prod.ext e2.symm (Prod.ext e1 e3)

theorem _root_.Kourovka.Blueprint.lS_U4 : LS_U4 := by
  rintro ⟨d, hv⟩ q h
  dsimp only at h
  subst h
  have hfin := ValidLieTypeIndex.finite ⟨.twistedA (2 + 1) q, hv⟩
  obtain ⟨e⟩ : Nonempty (ValidLieTypeIndex.Group ⟨.twistedA (2 + 1) q, hv⟩ ≃*
      (qA (GaloisField (TypeALieIndex.ofTwistedA (2 + 1) q hv).val.characteristic
        ((TypeALieIndex.ofTwistedA (2 + 1) q hv).val.fieldExponent * 2)) 2).specialIsometryGroup
        (iterateFrobenius _ (TypeALieIndex.ofTwistedA (2 + 1) q hv).val.characteristic
          (TypeALieIndex.ofTwistedA (2 + 1) q hv).val.fieldExponent) ⧸ center _) := by
    refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
    exact quotient_center_congr
      (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (2 + 1))
      ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup (2 + 1) q hv).symm⟩
  set d := (TypeALieIndex.ofTwistedA (2 + 1) q hv).val with hd
  have hc : d.characteristic = q.p := by simp [d, ValidLieTypeIndex.characteristic]
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  have hσ := ValidLieTypeIndex.involutive_iterateFrobenius_galoisField (d := d)
  have hK : Nat.card (GaloisField d.characteristic (d.fieldExponent * 2)) = q.card ^ 2 := by
    rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq]
  let θ := (e.symm.toMonoidHom.comp (QuotientGroup.mk' _)).comp (upHom hσ)
  have hθ : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro p hp
    refine upHom_center hσ p ((QuotientGroup.eq_one_iff _).1 (e.symm.injective ?_))
    exact (MonoidHom.mem_ker.1 hp).trans (map_one e.symm).symm
  refine ⟨θ.range, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [← map_pow]
    have h1 : ∀ x : GaloisField d.characteristic (d.fieldExponent * 2), q.p • x = 0 := fun x ↦ by
      rw [← hc, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    have h2 : p ^ q.p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      exact Prod.ext (h1 _) (Prod.ext (Subtype.ext (h1 _)) (Subtype.ext (h1 _)))
    rw [h2, map_one]
  · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    rw [← map_mul, ← map_mul]; exact congrArg θ (mul_comm p p')
  · rw [← Nat.card_congr (MonoidHom.ofInjective hθ).toEquiv]
    change Nat.card (_ × (fixS _ × fixS _)) = _
    rw [Nat.card_prod, Nat.card_prod, hK, card_fixS hK q.isPrimePow_card.one_lt
      (fun t ↦ by rw [iterateFrobenius_def, hq]) hσ]
    ring

end Kourovka.Blueprint.TF
