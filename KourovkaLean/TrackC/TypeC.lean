import KourovkaLean.TrackC.SymForms
import KourovkaLean.TrackA.LinkA1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite

/-!
# Vol. II, Part VII, VII.3: `PSp_{2l}(Q)`, `l ≥ 2`

Source, line 1299: "Z = E = the unipotent radical of the stabilizer of a maximal isotropic subspace,
i.e. the symmetric l x l matrices B, with g in GL_l(Q) acting by B -> gBg^T".
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module Matrix

variable {F : Type} [Field F] {m : ℕ}

/-- The symmetric matrices. -/
def symMat (F : Type) [Field F] (m : ℕ) : AddSubgroup (Matrix (Fin m) (Fin m) F) where
  carrier := {B | B.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg

theorem symMat_isSymm (B : symMat F m) : (B : Matrix (Fin m) (Fin m) F).IsSymm := B.2

/-- `B ↦ (1 B; 0 1)`. -/
def upC (F : Type) [Field F] (m : ℕ) : Multiplicative (symMat F m) →* GLSymplectic (Fin m) F where
  toFun B := GLSymplectic.upperUnipotent B.toAdd (symMat_isSymm B.toAdd)
  map_one' := GLSymplectic.upperUnipotent_zero
  map_mul' B C := GLSymplectic.upperUnipotent_add (symMat_isSymm B.toAdd) (symMat_isSymm C.toAdd)

/-- `Sp → PSp`. -/
noncomputable def toPSp (F : Type) [Field F] (m : ℕ) :
    GLSymplectic (Fin m) F →* GLSymplecticFin m F ⧸ center (GLSymplecticFin m F) :=
  (QuotientGroup.mk' _).comp (GLSymplecticFin.mulEquivGLSymplectic m F).symm.toMonoidHom

theorem upC_injective : Function.Injective ((toPSp F m).comp (upC F m)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro B hB
  rw [mem_bot]
  let e := (GLSymplecticFin.mulEquivGLSymplectic m F).symm
  have h1 : e (upC F m B) ∈ center (GLSymplecticFin m F) := (QuotientGroup.eq_one_iff _).1 hB
  have h2 : GLSymplectic.symJ (Fin m) F * upC F m B = upC F m B * GLSymplectic.symJ (Fin m) F := by
    apply e.injective
    rw [map_mul, map_mul]
    exact mem_center_iff.1 h1 _
  have h3 := congrArg (fun g : GLSymplectic (Fin m) F ↦
    ((g : GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F)) h2
  simp only [Subgroup.coe_mul, Units.val_mul] at h3
  rw [GLSymplectic.coe_symJ] at h3
  change J (Fin m) F * ((GLSymplectic.upperUnipotent (B.toAdd : Matrix (Fin m) (Fin m) F)
    (symMat_isSymm B.toAdd) :
    GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) =
    ((GLSymplectic.upperUnipotent (B.toAdd : Matrix (Fin m) (Fin m) F)
    (symMat_isSymm B.toAdd) :
    GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) * J (Fin m) F at h3
  rw [GLSymplectic.coe_upperUnipotent, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h3
  have h4 := h3.1
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at h4
  apply Multiplicative.toAdd.injective
  exact Subtype.ext h4.symm

theorem levi_conj (g : GL (Fin m) F) (B C : symMat F m)
    (h : (B : Matrix (Fin m) (Fin m) F) * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ =
      (g : Matrix (Fin m) (Fin m) F) * C) :
    (GLSymplectic.leviHom g)⁻¹ * upC F m (.ofAdd B) * GLSymplectic.leviHom g =
      upC F m (.ofAdd C) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  change ((GLSymplectic.upperUnipotent (B : Matrix (Fin m) (Fin m) F) (symMat_isSymm B) :
      GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) *
      ((GLSymplectic.leviHom g : GL (Fin m ⊕ Fin m) F) : Matrix _ _ F) =
    ((GLSymplectic.leviHom g : GL (Fin m ⊕ Fin m) F) : Matrix _ _ F) *
      ((GLSymplectic.upperUnipotent (C : Matrix (Fin m) (Fin m) F) (symMat_isSymm C) :
      GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F)
  rw [GLSymplectic.coe_upperUnipotent, GLSymplectic.coe_upperUnipotent, GLSymplectic.coe_leviHom,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h]

theorem orbitBound_PSp [Finite F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p] (hm : 1 ≤ m) :
    OrbitBound (GLSymplecticFin m F ⧸ center (GLSymplecticFin m F)) p
      ((Nat.card F ^ m - 1) / 2) := by
  classical
  have := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff F p] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  haveI : Finite (GLSymplecticFin m F) := inferInstance
  haveI : Nontrivial (symMat F m) := by
    refine ⟨⟨⟨1, isSymm_one⟩, 0, fun h ↦ ?_⟩⟩
    have h1 := congrFun (congrFun (congrArg Subtype.val h) ⟨0, hm⟩) ⟨0, hm⟩
    simp at h1
  let B : symMat F m →+ symMat F m →+ F :=
    AddMonoidHom.mk' (fun X ↦ AddMonoidHom.mk'
      (fun Y ↦ trace ((X : Matrix (Fin m) (Fin m) F) * (Y : Matrix (Fin m) (Fin m) F)))
      fun a b ↦ by rw [AddSubgroup.coe_add, Matrix.mul_add, trace_add])
      fun a b ↦ AddMonoidHom.ext fun Y ↦ by
        change trace (((a + b : symMat F m) : Matrix (Fin m) (Fin m) F) * _) =
          trace ((a : Matrix (Fin m) (Fin m) F) * _) + trace ((b : Matrix (Fin m) (Fin m) F) * _)
        rw [AddSubgroup.coe_add, Matrix.add_mul, trace_add]
  have hBa : ∀ X Y, B X Y = trace ((X : Matrix (Fin m) (Fin m) F) * (Y : Matrix (Fin m) (Fin m) F)) :=
    fun _ _ ↦ rfl
  have hsm : ∀ (c : F) (X : symMat F m), c • (X : Matrix (Fin m) (Fin m) F) ∈ symMat F m :=
    fun c X ↦ IsSymm.smul X.2 c
  have hsurj : ∀ Y, Y ≠ 0 → Function.Surjective fun X ↦ B X Y := by
    intro Y hY
    obtain ⟨X, hX⟩ : ∃ X, B X Y ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hY
      ext i j
      have h3 := hc ⟨single i j 1 + single j i 1, by
        change (_ + _)ᵀ = _
        rw [transpose_add, transpose_single, transpose_single, add_comm]⟩
      rw [hBa] at h3
      change trace ((single i j 1 + single j i 1) * (Y : Matrix (Fin m) (Fin m) F)) = 0 at h3
      rw [Matrix.add_mul, trace_add, trace_single_mul, trace_single_mul] at h3
      have h4 : (Y : Matrix (Fin m) (Fin m) F) j i = (Y : Matrix (Fin m) (Fin m) F) i j :=
        congrFun (congrFun Y.2 i) j
      rw [h4] at h3
      have h5 : 2 * (Y : Matrix (Fin m) (Fin m) F) i j = 0 := by
        simp only [one_mul, one_smul, smul_eq_mul] at h3
        linear_combination h3
      exact (mul_eq_zero.1 h5).resolve_left h2
    intro c
    refine ⟨⟨(c / B X Y) • (X : Matrix (Fin m) (Fin m) F), hsm _ _⟩, ?_⟩
    change trace ((c / B X Y) • (X : Matrix (Fin m) (Fin m) F) * (Y : Matrix (Fin m) (Fin m) F)) = c
    rw [Matrix.smul_mul, trace_smul, ← hBa, smul_eq_mul, div_mul_cancel₀ _ hX]
  have hV : IsPGroup p (Multiplicative (symMat F m)) := fun x ↦ ⟨1, by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    ext i j
    rw [pow_one, toAdd_pow, AddSubgroup.coe_nsmul, Matrix.smul_apply, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul]; rfl⟩
  have hconj : ∀ (h : Matrix (Fin m) (Fin m) F) (X : symMat F m),
      h * (X : Matrix (Fin m) (Fin m) F) * hᵀ ∈ symMat F m := by
    intro h X
    change (_ * _ * _)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, show (X : Matrix (Fin m) (Fin m) F)ᵀ = X
      from X.2, Matrix.mul_assoc]
  refine abelian_orbitBound (ι := GL (Fin m) F) hp hp2 B hsurj le_rfl hV _ upC_injective
    (fun g ↦ toPSp F m (GLSymplectic.leviHom g))
    (fun g X ↦ ⟨((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * X *
      ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ, hconj _ X⟩)
    (fun g Y ↦ ⟨((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ * Y *
      ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀᵀ, hconj _ Y⟩)
    (fun g X ↦ ?_) (fun g X Y ↦ ?_) _ (fun Y hY ↦ ?_) ‹_›
  · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
    congr 1
    refine levi_conj _ _ _ ?_
    change _ = (g : Matrix (Fin m) (Fin m) F) * (((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
      (X : Matrix (Fin m) (Fin m) F) * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  · rw [hBa, hBa]
    change trace (((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
      (X : Matrix (Fin m) (Fin m) F) * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ *
        (Y : Matrix (Fin m) (Fin m) F)) =
      trace ((X : Matrix (Fin m) (Fin m) F) * (((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ *
        (Y : Matrix (Fin m) (Fin m) F) * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀᵀ))
    rw [transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc]
  · have h3 := card_formClass hm h2 (Y : Matrix (Fin m) (Fin m) F) Y.2 fun h ↦ hY (Subtype.ext h)
    refine h3.trans ?_
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ symMat F m)))]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨h, rfl⟩
    let hT : GL (Fin m) F := GeneralLinearGroup.mkOfDetNeZero (h : Matrix (Fin m) (Fin m) F)ᵀ (by
      rw [det_transpose]; exact h.det.ne_zero)
    refine ⟨_, ⟨hT⁻¹, rfl⟩, ?_⟩
    simp only [inv_inv]
    change (h : Matrix (Fin m) (Fin m) F)ᵀᵀ * (Y : Matrix (Fin m) (Fin m) F) * (h : Matrix (Fin m) (Fin m) F)ᵀᵀᵀ = _
    rw [transpose_transpose]

theorem vii3_C : VII3_C := by
  rintro ⟨d, hv⟩ l q h
  dsimp only at h
  subst h
  let d' : TypeCLieIndex := ⟨⟨.C l q, hv⟩, trivial⟩
  have hr := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
  have hl : d'.carrierRank + 1 = l := d'.carrierRank_add_one
  have h1 := orbitBound_PSp (m := d'.carrierRank + 1)
    (F := GaloisField d'.val.characteristic d'.val.fieldExponent)
    d'.val.val.characteristic_prime ?_ (by omega)
  · rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne',
      ← ValidLieTypeIndex.fieldOrder_eq_characteristic_pow] at h1
    obtain ⟨e⟩ := fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_C hv).trans (GraphTwistedIndex.steinberg_C hv))
      ⟨d'.projectiveSymplecticEquivGroup.symm⟩
    haveI := ValidLieTypeIndex.finite ⟨.C l q, hv⟩
    have h2 := orbitBound_mono _ (ValidLieTypeIndex.Group ⟨.C l q, hv⟩) e.symm.toMonoidHom _ _
      e.symm.injective h1
    rw [hl] at h2
    exact h2
  · have h3 : q.p ≠ 2 := by
      intro h
      simp_all
    change LieTypeIndex.characteristic (.C l q) ≠ 2
    simpa using h3

theorem vii3_B2 : VII3_B2 := by
  rintro ⟨d, hv⟩ q h hp
  dsimp only at h
  subst h
  let d' := TypeB2LieIndex.of q hv
  have h1 := orbitBound_PSp (m := 2)
    (F := GaloisField d'.val.val.characteristic d'.val.val.fieldExponent)
    d'.val.val.val.characteristic_prime (by
      change LieTypeIndex.characteristic (.B 2 q) ≠ 2
      simpa using hp) (by omega)
  rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne',
    ← ValidLieTypeIndex.fieldOrder_eq_characteristic_pow] at h1
  obtain ⟨e⟩ := fixedPointCandidate_congr
    ((ValidLieTypeIndex.steinberg_B hv).trans (GraphTwistedIndex.steinberg_B hv))
    ⟨d'.projectiveSymplecticEquivGroup.symm⟩
  haveI := ValidLieTypeIndex.finite ⟨.B 2 q, hv⟩
  exact orbitBound_mono _ (ValidLieTypeIndex.Group ⟨.B 2 q, hv⟩) e.symm.toMonoidHom _ _
    e.symm.injective h1

end Kourovka.Blueprint
