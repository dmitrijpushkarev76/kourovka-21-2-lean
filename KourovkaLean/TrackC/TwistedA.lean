import KourovkaLean.TrackC.UnitaryBound
import KourovkaLean.TrackB.LinkA
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite

/-!
# Vol. II, Part VII, VII.3: `PSU_{l+1}(Q)`, `l ≥ 2`

Source, line 1303. The form is the signed reversal matrix `x₀ y_l - x₁ y_{l-1} + …`, `u` is the
first basis vector, and `W` is spanned by the basis vectors with the numbers `1, …, l - 1`.

Difference: the torus elements are `diag(t, t⁻¹, 1, …, 1, t^Q, t^{-Q})` for `l ≥ 3` and
`diag(t, t^{Q-1}, t^{-Q})` for `l = 2`. The element of the source belongs to a basis in which the
second vector is orthogonal to the others.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module Matrix

section

variable {K : Type} [Field K] {m : ℕ}

/-- The form of `SU_{m+2}`. -/
abbrev qA (K : Type) [Field K] (m : ℕ) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K :=
  (typeAGraphConjugator (m + 1) K : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K)

theorem bf_qA (σ : K →+* K) (x y : Fin (m + 1 + 1) → K) :
    bf (qA K m) σ x y = ∑ i : Fin (m + 1 + 1), σ (x i) * ((-1) ^ (i : ℕ) * y i.rev) := by
  rw [bf, coe_typeAGraphConjugator_mulVec]; rfl

theorem bf_qA_single (σ : K →+* K) (i : Fin (m + 1 + 1)) (y : Fin (m + 1 + 1) → K) :
    bf (qA K m) σ (Pi.single i 1) y = (-1) ^ (i : ℕ) * y i.rev := by
  rw [bf_qA, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

/-- The middle coordinates. -/
def midA (K : Type) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] Fin (m + 1 + 1) → K where
  toFun w := Fin.cons 0 (Fin.snoc (α := fun _ ↦ K) w 0)
  map_add' v w := by
    ext i
    refine Fin.cases (by simp) (fun i ↦ Fin.lastCases (by simp) (fun i ↦ by simp) i) i
  map_smul' a w := by
    ext i
    refine Fin.cases (by simp) (fun i ↦ Fin.lastCases (by simp) (fun i ↦ by simp) i) i

theorem midA_zero (w : Fin m → K) : midA K m w 0 = 0 := rfl

theorem midA_last (w : Fin m → K) : midA K m w (Fin.last m).succ = 0 := by
  simp [midA]

theorem midA_mid (w : Fin m → K) (k : Fin m) : midA K m w k.castSucc.succ = w k := by
  simp [midA]

theorem midA_single (k : Fin m) : midA K m (Pi.single k 1) = Pi.single k.castSucc.succ 1 := by
  ext i
  refine Fin.cases ?_ (fun i ↦ Fin.lastCases ?_ (fun i ↦ ?_) i) i
  · rw [midA_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm]
  · rw [midA_last, Pi.single_eq_of_ne]
    intro h
    exact (Fin.castSucc_ne_last k) (Fin.succ_injective _ h).symm
  · rw [midA_mid]
    by_cases h : i = k
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      exact fun h' ↦ h (Fin.castSucc_injective _ (Fin.succ_injective _ h'))

/-- The torus element with the parameter `t`. -/
def torDiagA (σ : K →+* K) (t : K) (i : Fin (m + 1 + 1)) : K :=
  (if i = 0 then t else 1) * (if i = Fin.last (m + 1) then (σ t)⁻¹ else 1) *
    (if i = 1 then t⁻¹ else 1) * (if i = Fin.rev 1 then σ t else 1)

theorem torDiagA_prod (σ : K →+* K) {t : K} (ht : t ≠ 0) :
    ∏ i : Fin (m + 1 + 1), torDiagA σ t i = 1 := by
  have h : σ t ≠ 0 := (map_ne_zero σ).2 ht
  simp only [torDiagA, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  field_simp

theorem ite_aux {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d] {s t : K}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (if a then s else 1) * (if b then t⁻¹ else 1) * (if c then s⁻¹ else 1) * (if d then t else 1) *
      ((if b then t else 1) * (if a then s⁻¹ else 1) * (if d then t⁻¹ else 1) *
        (if c then s else 1)) = 1 := by
  split_ifs <;> field_simp

theorem torDiagA_rev {σ : K →+* K} (hσ : Function.Involutive σ) {t : K} (ht : t ≠ 0)
    (i : Fin (m + 1 + 1)) : σ (torDiagA σ t i) * torDiagA σ t i.rev = 1 := by
  have h : σ t ≠ 0 := (map_ne_zero σ).2 ht
  have h1 : i.rev = 0 ↔ i = Fin.last (m + 1) := by rw [Fin.rev_eq_iff, Fin.rev_zero]
  have h2 : i.rev = Fin.last (m + 1) ↔ i = 0 := by rw [Fin.rev_eq_iff, Fin.rev_last]
  have h3 : i.rev = 1 ↔ i = Fin.rev 1 := Fin.rev_eq_iff
  have h4 : i.rev = Fin.rev 1 ↔ i = 1 := Fin.rev_inj
  simp only [torDiagA, h1, h2, h3, h4, map_mul, apply_ite σ, map_one, map_inv₀, hσ t]
  exact ite_aux h ht

theorem torDiagA_zero (hm : 1 ≤ m) (σ : K →+* K) (t : K) : torDiagA (m := m) σ t 0 = t := by
  have h1 : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have h2 : (0 : Fin (m + 1 + 1)) ≠ 1 := by simp
  have h3 : (0 : Fin (m + 1 + 1)) ≠ Fin.rev 1 := by
    rw [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.val_one]
    simp only [Fin.val_zero]; omega
  rw [torDiagA, if_pos rfl, if_neg h1, if_neg h2, if_neg h3, mul_one, mul_one, mul_one]

/-- The torus element as an element of `SU`. -/
def torSU {σ : K →+* K} (hσ : Function.Involutive σ) (t : Kˣ) :
    (qA K m).specialIsometryGroup σ :=
  ⟨⟨diagonal (torDiagA σ (t : K)), by rw [det_diagonal, torDiagA_prod σ t.ne_zero]⟩, by
    refine mem_specialIsometryGroup_iff.2 (transpose_map_mul_mul_eq_self fun x y ↦ ?_)
    change bf (qA K m) σ (diagonal (torDiagA σ (t : K)) *ᵥ x) (diagonal (torDiagA σ (t : K)) *ᵥ y) =
      bf (qA K m) σ x y
    rw [bf_qA, bf_qA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal, mulVec_diagonal, map_mul]
    linear_combination (σ (x i) * (-1) ^ (i : ℕ) * y i.rev) * torDiagA_rev hσ t.ne_zero i⟩

theorem orbitBound_SU [Finite K] {T : Type} [Group T] [Finite T] {p q : ℕ} [CharP K p]
    (hm : 1 ≤ m) (hK : Nat.card K = q ^ 2) {σ : K →+* K} (hσq : ∀ t, σ t = t ^ q)
    (hσ : Function.Involutive σ) (hQ : ((qA K m).map σ)ᵀ = (-1 : K) ^ (m + 1) • qA K m)
    (h2 : (2 : K) ≠ 0) (hq : 3 ≤ q) (hC : ∃ a ≠ (0 : K), a + (-1) ^ (m + 1) * σ a = 0)
    (φ : (qA K m).specialIsometryGroup σ →* T)
    (hφ : ∀ h, φ h = 1 → h ∈ center ((qA K m).specialIsometryGroup σ)) :
    OrbitBound T p (q ^ m * (q - 1)) := by
  classical
  refine unitary_orbitBound (n := Fin (m + 1 + 1)) (W := Fin m → K) (u := Pi.single 0 1) hK hσq hσ
    hQ (by rw [← mul_pow]; simp) (by simp) h2 hq ?_ hC φ hφ (midA K m) (fun w ↦ ?_)
    (fun w hw ↦ ?_) ⟨Pi.single (Fin.last _) 1, ?_⟩ (fun t ↦ ⟨torSU hσ t, ?_, ?_⟩) ?_
  · rw [bf_qA_single, Fin.rev_zero, Pi.single_eq_of_ne, mul_zero]
    simp [Fin.ext_iff]
  · rw [bf_qA_single, Fin.rev_zero, ← Fin.succ_last, midA_last, mul_zero]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    refine ⟨Pi.single k.rev 1, ?_⟩
    have h1 : (k.rev.castSucc.succ).rev = k.castSucc.succ := by
      rw [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, Fin.succ_castSucc]
    rw [midA_single, bf_qA_single, h1, midA_mid]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hk
  · rw [bf_qA_single, Fin.rev_zero, Pi.single_eq_same]
    simp
  · change diagonal (torDiagA σ (t : K)) *ᵥ _ = _
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = 0
    · subst h; rw [torDiagA_zero hm]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  · refine ⟨fun w k ↦ torDiagA σ (t : K) k.castSucc.succ * w k, fun w ↦ ?_⟩
    change diagonal (torDiagA σ (t : K)) *ᵥ _ = _
    ext i
    rw [mulVec_diagonal]
    refine Fin.cases ?_ (fun i ↦ Fin.lastCases ?_ (fun i ↦ ?_) i) i
    · rw [midA_zero, midA_zero, mul_zero]
    · rw [midA_last, midA_last, mul_zero]
    · rw [midA_mid, midA_mid]
  · rw [Nat.card_fun, Nat.card_fin, hK]

end

/-- **Line 1303**: `PSU_{l+1}(Q)`, `Q` odd, `l ≥ 2`. -/
theorem vii3_twistedA : VII3_twistedA := by
  rintro - ⟨d, hv⟩ l q h hp
  dsimp only at h
  subst h
  have hl : 2 ≤ l := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hfin := ValidLieTypeIndex.finite ⟨.twistedA (m + 1) q, hv⟩
  obtain ⟨e⟩ : Nonempty (ValidLieTypeIndex.Group ⟨.twistedA (m + 1) q, hv⟩ ≃*
      (qA (GaloisField (TypeALieIndex.ofTwistedA (m + 1) q hv).val.characteristic
        ((TypeALieIndex.ofTwistedA (m + 1) q hv).val.fieldExponent * 2)) m).specialIsometryGroup
        (iterateFrobenius _ (TypeALieIndex.ofTwistedA (m + 1) q hv).val.characteristic
          (TypeALieIndex.ofTwistedA (m + 1) q hv).val.fieldExponent) ⧸ center _) := by
    refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
    exact quotient_center_congr
      (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (m + 1))
      ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup (m + 1) q hv).symm⟩
  set d := (TypeALieIndex.ofTwistedA (m + 1) q hv).val with hd
  have hc : d.characteristic = q.p := by simp [d, ValidLieTypeIndex.characteristic]
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  have hq3 : 3 ≤ q.card := by
    have h1 := q.prime_p.two_le
    rw [PrimePower.card_def]
    exact (show 3 ≤ q.p by omega).trans (Nat.le_self_pow q.exponent_pos.ne' _)
  have h2 : (2 : GaloisField d.characteristic (d.fieldExponent * 2)) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : GaloisField d.characteristic (d.fieldExponent * 2)) = 0 := by
      exact_mod_cast h
    rw [CharP.cast_eq_zero_iff _ d.characteristic, hc] at h1
    exact hp ((Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1)
  have h1 := orbitBound_SU (p := d.characteristic) (q := q.card) (m := m) (by omega)
    (by rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq])
    (fun t ↦ by rw [iterateFrobenius_def, hq])
    ValidLieTypeIndex.involutive_iterateFrobenius_galoisField
    ValidLieTypeIndex.transpose_map_typeAGraphConjugator_galoisField h2 hq3
    ValidLieTypeIndex.exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero
    (e.symm.toMonoidHom.comp (QuotientGroup.mk' _)) fun h hh ↦
      (QuotientGroup.eq_one_iff _).1 (e.symm.injective (hh.trans (map_one e.symm).symm))
  refine OrbitBound.mono_bound h1 ?_
  change (LieTypeIndex.fieldOrder (.twistedA (m + 1) q) ^ (m + 1) - 1) / 2 ≤ _
  rw [LieTypeIndex.fieldOrder_twistedA, pow_succ]
  obtain ⟨r, hr⟩ : ∃ r, q.card = r + 1 := ⟨q.card - 1, by omega⟩
  have h3 : q.card ^ m * q.card ≤ q.card ^ m * (q.card - 1) * 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

end Kourovka.Blueprint
