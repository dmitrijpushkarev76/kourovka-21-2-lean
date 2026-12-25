import KourovkaLean.TrackC.AbelianBound
import KourovkaLean.TrackA.LinkA1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite

/-!
# Vol. II, Part VII, VII.3: `PSL_{l+1}(Q)`

Source, lines 1295 and 1297: `Z = E` are the transvections with a common axis.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module Matrix

variable {F : Type} [Field F] {l : ℕ}

/-- The transvections `(1 v; 0 1)`. -/
def tvA (F : Type) [Field F] (l : ℕ) :
    Multiplicative (Fin l → F) →* SpecialLinearGroup (Fin l ⊕ Unit) F where
  toFun v := ⟨fromBlocks 1 (Matrix.of fun i _ ↦ v.toAdd i) 0 1, by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]⟩
  map_one' := Subtype.ext (by
    change fromBlocks 1 (Matrix.of fun i _ ↦ (0 : F)) 0 1 = 1
    rw [← fromBlocks_one]; rfl)
  map_mul' v w := Subtype.ext (by
    change _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    ext i j
    simp [add_comm])

/-- `diag(g, d)`. -/
def lvA (g : Matrix (Fin l) (Fin l) F) (d : F) (h : g.det * d = 1) :
    SpecialLinearGroup (Fin l ⊕ Unit) F :=
  ⟨fromBlocks g 0 0 (Matrix.of fun _ _ ↦ d), by
    rw [det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun _ _ ↦ d), of_apply, h]⟩

theorem lvA_conj (g : Matrix (Fin l) (Fin l) F) (d : F) (h : g.det * d = 1) (v w : Fin l → F)
    (hw : g *ᵥ w = d • v) :
    (lvA g d h)⁻¹ * tvA F l (.ofAdd v) * lvA g d h = tvA F l (.ofAdd w) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  ext i j
  have h1 := congrFun hw i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  simp only [Matrix.mul_apply, of_apply, Finset.univ_unique, Finset.sum_singleton, toAdd_ofAdd]
  rw [h1, mul_comm]

/-- Into `PSL`. -/
def toPSLA (F : Type) [Field F] (l : ℕ) :
    SpecialLinearGroup (Fin l ⊕ Unit) F →* ProjectiveSpecialLinearGroup (Fin (l + 1)) F :=
  (QuotientGroup.mk' _).comp (SpecialLinearGroup.reindex F
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)).toMonoidHom

theorem tvA_injective : Function.Injective ((toPSLA F l).comp (tvA F l)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro v hv
  rw [mem_bot]
  let e := SpecialLinearGroup.reindex F
    ((Equiv.sumCongr (Equiv.refl (Fin l)) finOneEquiv.symm).trans finSumFinEquiv)
  have h1 : e (tvA F l v) ∈ center (SpecialLinearGroup (Fin (l + 1)) F) :=
    (QuotientGroup.eq_one_iff _).1 hv
  have h2 : tvA F l v ∈ center (SpecialLinearGroup (Fin l ⊕ Unit) F) := by
    rw [mem_center_iff] at h1 ⊢
    intro g
    apply e.injective
    rw [map_mul, map_mul]
    exact h1 (e g)
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at h2
  obtain ⟨r, -, hr⟩ := h2
  apply Multiplicative.toAdd.injective
  funext i
  have h3 := congrFun (congrFun hr (.inl i)) (.inr ())
  rw [scalar_apply, diagonal_apply_ne _ (by simp)] at h3
  exact h3.symm

/-- The bound for an image of `SL_{l+1}(Q)` in which the transvections survive. -/
theorem orbitBound_SL [Finite F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p] (hl : 1 ≤ l)
    {T : Type} [Group T] [Finite T] (φ : SpecialLinearGroup (Fin l ⊕ Unit) F →* T)
    (hφ : Function.Injective (φ.comp (tvA F l))) : OrbitBound T p ((Nat.card F ^ l - 1) / 2) := by
  classical
  have := Fintype.ofFinite F
  haveI : Nontrivial (Fin l → F) := by
    haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    infer_instance
  let B : (Fin l → F) →+ (Fin l → F) →+ F :=
    AddMonoidHom.mk' (fun v ↦ AddMonoidHom.mk' (fun y ↦ v ⬝ᵥ y) fun a b ↦ dotProduct_add _ _ _)
      fun a b ↦ AddMonoidHom.ext fun y ↦ add_dotProduct a b y
  have hBa : ∀ v y, B v y = v ⬝ᵥ y := fun _ _ ↦ rfl
  have hB : ∀ y, y ≠ 0 → Function.Surjective fun v ↦ B v y := by
    intro y hy c
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine ⟨Pi.single i (c / y i), ?_⟩
    change Pi.single i (c / y i) ⬝ᵥ y = c
    rw [single_dotProduct, div_mul_cancel₀ _ hi]
  have hV : IsPGroup p (Multiplicative (Fin l → F)) := fun x ↦ ⟨1, by
    apply Multiplicative.toAdd.injective
    funext i
    rw [pow_one, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl⟩
  have hc : Nat.card (Fin l → F) = Nat.card F ^ l := by rw [Nat.card_fun, Nat.card_fin]
  rcases Nat.lt_or_ge l 2 with h2 | h2
  · -- the torus acts by squares
    obtain rfl : l = 1 := by omega
    have hdet : ∀ t : Fˣ, ((t : F) • (1 : Matrix (Fin 1) (Fin 1) F)).det * ((t⁻¹ : Fˣ) : F) = 1 := by
      intro t; simp
    refine abelian_orbitBound (ι := Fˣ) hp hp2 B hB le_rfl hV _ hφ
      (fun t ↦ φ (lvA _ _ (hdet t))) (fun t v ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • v)
      (fun t v ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • v) (fun t v ↦ ?_) (fun t v y ↦ ?_) _ (fun y hy ↦ ?_) ‹_›
    · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
      congr 1
      refine lvA_conj _ _ _ _ _ ?_
      rw [smul_mulVec, one_mulVec, smul_smul, pow_two, ← mul_assoc, Units.mul_inv, one_mul]
    · rw [hBa, hBa, smul_dotProduct, dotProduct_smul]
    · have h3 := card_le_two_mul_range (fun t : Fˣ ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • y) fun t ↦
        ⟨-t, fun s hs ↦ ?_⟩
      · have h4 : Nat.card Fˣ = Nat.card F - 1 := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
        rw [pow_one]
        omega
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        have h4 := congrFun hs i
        simp only [Pi.smul_apply, smul_eq_mul] at h4
        have h5 := mul_right_cancel₀ hi h4
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
        · exact .inl (inv_injective (Units.ext h6))
        · right
          have h7 : s⁻¹ = -t⁻¹ := Units.ext (by rw [h6, Units.val_neg])
          rw [← _root_.inv_inj, h7, inv_neg]
  · -- `SL_l` is transitive
    refine abelian_orbitBound (ι := SpecialLinearGroup (Fin l) F) hp hp2 B hB le_rfl hV _
      hφ (fun g ↦ φ (lvA (g : Matrix (Fin l) (Fin l) F) 1 (by simp)))
      (fun g v ↦ ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F) *ᵥ v)
      (fun g v ↦ ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F)ᵀ *ᵥ v)
      (fun g v ↦ ?_) (fun g v y ↦ ?_) _ (fun y hy ↦ ?_) ‹_›
    · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
      congr 1
      refine lvA_conj _ _ _ _ _ ?_
      rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec, one_smul]
    · rw [hBa, hBa, dotProduct_mulVec, vecMul_transpose]
    · have h3 : {w : Fin l → F | w ≠ 0} ⊆ Set.range fun g : SpecialLinearGroup (Fin l) F ↦
          ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F)ᵀ *ᵥ y := by
        intro w hw
        obtain ⟨h, hh⟩ := TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero
          (by simpa using h2) hy hw
        refine ⟨(h.transpose)⁻¹, ?_⟩
        simp only [inv_inv]
        rw [← hh]
        rfl
      have h4 : {w : Fin l → F | w ≠ 0}.ncard = Nat.card F ^ l - 1 := by
        have h5 := Set.ncard_compl ({0} : Set (Fin l → F))
        rw [Set.ncard_singleton, hc] at h5
        exact h5
      have h5 := Set.ncard_le_ncard h3 (Set.toFinite _)
      rw [h4] at h5
      omega

theorem orbitBound_PSL [Finite F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p] (hl : 1 ≤ l) :
    OrbitBound (ProjectiveSpecialLinearGroup (Fin (l + 1)) F) p ((Nat.card F ^ l - 1) / 2) := by
  have := Fintype.ofFinite F
  haveI : Finite (ProjectiveSpecialLinearGroup (Fin (l + 1)) F) := inferInstance
  exact orbitBound_SL hp hp2 hl (toPSLA F l) tvA_injective

/-- Line 1297: "G2(Q) contains SL_3(Q)". -/
theorem vii3_G2 : VII3_G2 := by
  intro hC d q h hp
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  let F := GaloisField q.p q.exponent
  have hF : Nat.card F = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]
  obtain ⟨j, hj⟩ := hC.2 d q h F hF
  haveI := d.finite
  have hinj : Function.Injective (tvA F 2) := fun a b hab ↦
    tvA_injective (congrArg (toPSLA F 2) hab)
  let e := Matrix.SpecialLinearGroup.reindex F
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finOneEquiv.symm).trans finSumFinEquiv)
  have h1 := orbitBound_SL (F := F) (l := 2) q.prime_p hp (by omega) (j.comp e.toMonoidHom)
    (hj.comp (e.injective.comp hinj))
  rw [hF] at h1
  rw [DegreeInput, h]
  simpa [gapH] using h1

theorem vii3_A : VII3_A := by
  rintro ⟨d, hv⟩ l q h hp
  dsimp only at h
  subst h
  have hl : 1 ≤ l := by
    have := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
    exact this.1
  have h1 := orbitBound_PSL (l := l)
    (F := GaloisField (TypeALieIndex.ofA l q hv).val.characteristic
      (TypeALieIndex.ofA l q hv).val.fieldExponent)
    (TypeALieIndex.ofA l q hv).val.val.characteristic_prime (by simpa using hp) hl
  rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne'] at h1
  obtain ⟨e⟩ := fixedPointCandidate_congr
    ((ValidLieTypeIndex.steinberg_A hv).trans (GraphTwistedIndex.steinberg_A hv))
    ⟨(TypeALieIndex.projectiveSpecialLinearEquivGroup l q hv).symm⟩
  haveI := ValidLieTypeIndex.finite ⟨.A l q, hv⟩
  have h2 := orbitBound_mono _ (ValidLieTypeIndex.Group ⟨.A l q, hv⟩) e.symm.toMonoidHom _ _
    e.symm.injective h1
  have h3 : LieTypeIndex.fieldOrder (.A l q) = (TypeALieIndex.ofA l q hv).val.characteristic ^
      (TypeALieIndex.ofA l q hv).val.fieldExponent :=
    ValidLieTypeIndex.fieldOrder_eq_characteristic_pow ⟨.A l q, hv⟩
  change OrbitBound _ _ ((LieTypeIndex.fieldOrder (.A l q) ^ l - 1) / 2)
  rw [h3]
  exact h2

end Kourovka.Blueprint
