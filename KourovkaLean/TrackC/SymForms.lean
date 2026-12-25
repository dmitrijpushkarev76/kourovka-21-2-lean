import KourovkaLean.TrackC.AbelianBound
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import Mathlib.FieldTheory.Finite.Basic

/-!
# Vol. II, Part VII, VII.3: the number of forms equivalent to a symmetric form

Source, line 1299: the class of a nonzero symmetric bilinear form on `F_Q^m`, `Q` odd, has at least
`(Q^m - 1) / 2` members.
-/

namespace Kourovka.Blueprint

open TauCeti Matrix

variable {F : Type} [Field F] {m : ℕ}

theorem conj_apply (h Y : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    (h * Y * hᵀ) i j = h i ⬝ᵥ (Y *ᵥ h j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]

/-- A matrix with a given nonzero first row. -/
theorem exists_first_row (i₀ : Fin m) {v : Fin m → F} (hv : v ≠ 0) :
    ∃ h : GL (Fin m) F, (h : Matrix (Fin m) (Fin m) F) i₀ = v := by
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero
    (v := (Pi.single i₀ 1 : Fin m → F)) (w := v) (by simp) hv
  have hg' : (g : Matrix (Fin m) (Fin m) F) *ᵥ Pi.single i₀ 1 = v := hg
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (g : Matrix (Fin m) (Fin m) F)ᵀ ?_, ?_⟩
  · rw [det_transpose]; exact g.det.ne_zero
  · change (g : Matrix (Fin m) (Fin m) F)ᵀ i₀ = v
    rw [← hg', mulVec_single_one]; rfl

/-- The first row of an equivalent form can be any vector whose first entry is a value `Y(v,v)`. -/
theorem exists_conj_row (i₀ : Fin m) (Y : Matrix (Fin m) (Fin m) F) {v μ : Fin m → F}
    (h0 : v ⬝ᵥ (Y *ᵥ v) ≠ 0) (hμ : μ i₀ = v ⬝ᵥ (Y *ᵥ v)) :
    ∃ h : GL (Fin m) F, ((h : Matrix (Fin m) (Fin m) F) * Y * (h : Matrix (Fin m) (Fin m) F)ᵀ) i₀ =
      μ := by
  have hv : v ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨h₀, hh₀⟩ := exists_first_row i₀ hv
  set M := (h₀ : Matrix (Fin m) (Fin m) F) * Y * (h₀ : Matrix (Fin m) (Fin m) F)ᵀ with hM
  have ha : M i₀ i₀ = v ⬝ᵥ (Y *ᵥ v) := by rw [hM, conj_apply, hh₀]
  let c : Fin m → F := fun j ↦ (μ j - M i₀ j) / M i₀ i₀
  have hc : c i₀ = 0 := by simp only [c]; rw [hμ, ha, sub_self, zero_div]
  let C : Matrix (Fin m) (Fin m) F := 1 + vecMulVec c (Pi.single i₀ 1)
  let C' : Matrix (Fin m) (Fin m) F := 1 - vecMulVec c (Pi.single i₀ 1)
  have hsq : vecMulVec c (Pi.single i₀ 1) * vecMulVec c (Pi.single i₀ 1) = 0 := by
    rw [vecMulVec_mul_vecMulVec, single_dotProduct, hc, mul_zero, zero_smul, vecMulVec_zero]
  let CG : GL (Fin m) F := ⟨C, C', by
      simp only [C, C', Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]; abel, by
      simp only [C, C', Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]; abel⟩
  refine ⟨CG * h₀, ?_⟩
  have h1 : ((CG * h₀ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * Y *
      ((CG * h₀ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)ᵀ = C * M * Cᵀ := by
    rw [Units.val_mul, transpose_mul, hM]
    simp only [Matrix.mul_assoc]
    rfl
  rw [h1]
  funext j
  have hrow : ∀ k, C k = Pi.single k 1 + c k • Pi.single i₀ 1 := by
    intro k
    funext x
    simp only [C, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, eq_comm]
  rw [conj_apply, hrow i₀, hc, zero_smul, add_zero, hrow j, mulVec_add, mulVec_smul,
    single_dotProduct, one_mul, Pi.add_apply, Pi.smul_apply, mulVec_single_one, mulVec_single_one,
    smul_eq_mul]
  change M i₀ j + c j * M i₀ i₀ = μ j
  simp only [c]
  rw [div_mul_cancel₀ _ (by rw [ha]; exact h0)]
  ring

variable [Finite F]

/-- "a nondegenerate binary form over a finite field of odd order takes every nonzero value" -/
theorem exists_binary {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) (c : F) :
    ∃ s t : F, a * s ^ 2 + b * t ^ 2 = c := by
  have := Fintype.ofFinite F
  classical
  open Polynomial in
  obtain ⟨s, t, hst⟩ := FiniteField.exists_root_sum_quadratic (R := F)
    (f := C a * X ^ 2) (g := C b * X ^ 2 - C c) (degree_C_mul_X_pow 2 ha)
    (by rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hb]; norm_num), degree_C_mul_X_pow 2 hb]; rfl)
    (by
      rw [← Nat.card_eq_fintype_card]
      have h3 : ringChar F ≠ 2 := fun h ↦ h2 (by
        have := ringChar.Nat.cast_ringChar (R := F)
        rwa [h] at this)
      have := FiniteField.odd_card_of_char_ne_two h3
      rw [Nat.card_eq_fintype_card]
      exact this)
  refine ⟨s, t, ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub] at hst
  linear_combination hst

/-- The class of a nonzero symmetric form has at least `(Q^m - 1) / 2` members. -/
theorem card_formClass (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) (Y : Matrix (Fin m) (Fin m) F) (hY : Y.IsSymm)
    (hY0 : Y ≠ 0) : (Nat.card F ^ m - 1) / 2 ≤ (Set.range fun h : GL (Fin m) F ↦
      (h : Matrix (Fin m) (Fin m) F) * Y * (h : Matrix (Fin m) (Fin m) F)ᵀ).ncard := by
  classical
  have := Fintype.ofFinite F
  let i₀ : Fin m := ⟨0, hm⟩
  let q : (Fin m → F) → (Fin m → F) → F := fun x y ↦ x ⬝ᵥ (Y *ᵥ y)
  have qs : ∀ x y, q x y = q y x := by
    intro x y
    change x ⬝ᵥ (Y *ᵥ y) = y ⬝ᵥ (Y *ᵥ x)
    rw [dotProduct_mulVec, ← mulVec_transpose, hY.eq, dotProduct_comm]
  have qa : ∀ x y z, q x (y + z) = q x y + q x z := fun x y z ↦ by
    change _ ⬝ᵥ _ = _ ⬝ᵥ _ + _ ⬝ᵥ _; rw [mulVec_add, dotProduct_add]
  have qm : ∀ x y (c : F), q x (c • y) = c * q x y := fun x y c ↦ by
    change _ ⬝ᵥ _ = c * (_ ⬝ᵥ _); rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have qa' : ∀ x y z, q (y + z) x = q y x + q z x := fun x y z ↦ by rw [qs, qa, qs x, qs x]
  have qm' : ∀ x y (c : F), q (c • y) x = c * q y x := fun x y c ↦ by rw [qs, qm, qs x]
  have qij : ∀ i j, q (Pi.single i 1) (Pi.single j 1) = Y i j := fun i j ↦ by
    change _ ⬝ᵥ _ = _; rw [mulVec_single_one, single_dotProduct, one_mul]; rfl
  -- polarization: the form takes a nonzero value
  have hpol : ∀ x y, q x x = 0 → q y y = 0 → q (x + y) (x + y) = 0 → q x y = 0 := by
    intro x y hx hy hxy
    rw [qa, qa', qa', hx, hy, qs y x] at hxy
    have h3 : 2 * q x y = 0 := by linear_combination hxy
    exact (mul_eq_zero.1 h3).resolve_left h2
  obtain ⟨v, hv⟩ : ∃ v, q v v ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hY0
    ext i j
    rw [← qij, hpol _ _ (hc _) (hc _) (hc _)]; rfl
  have hcardF : Nat.card (Fin m → F) = Nat.card F ^ m := by rw [Nat.card_fun, Nat.card_fin]
  by_cases hall : ∀ t : F, t ≠ 0 → ∃ x, q x x = t
  · -- all first rows with nonzero first entry occur
    let R := Set.range fun h : GL (Fin m) F ↦
      (h : Matrix (Fin m) (Fin m) F) * Y * (h : Matrix (Fin m) (Fin m) F)ᵀ
    have h3 : {μ : Fin m → F | μ i₀ ≠ 0} ⊆ (fun M : Matrix (Fin m) (Fin m) F ↦ M i₀) '' R := by
      intro μ hμ
      obtain ⟨x, hx⟩ := hall (μ i₀) hμ
      obtain ⟨h, hh⟩ := exists_conj_row i₀ Y (v := x) (μ := μ) (by
        change q x x ≠ 0; rw [hx]; exact hμ) hx.symm
      exact ⟨_, ⟨h, rfl⟩, hh⟩
    have h4 := (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite R))
    refine le_trans ?_ h4
    -- the complement `μ i₀ = 0` is at most half as large
    have h5 : ∃ t : F, t ≠ 0 := ⟨1, one_ne_zero⟩
    have h6 : {μ : Fin m → F | μ i₀ = 0}.ncard ≤ {μ : Fin m → F | μ i₀ ≠ 0}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun μ ↦ μ + Pi.single i₀ 1) (fun μ hμ ↦ ?_)
        (fun a _ b _ h ↦ add_right_cancel h) (Set.toFinite _)
      rw [Set.mem_setOf_eq] at hμ ⊢
      rw [Pi.add_apply, hμ, Pi.single_eq_same, zero_add]
      exact one_ne_zero
    have h7 := Set.ncard_add_ncard_compl {μ : Fin m → F | μ i₀ = 0}
    rw [hcardF] at h7
    have h8 : {μ : Fin m → F | μ i₀ = 0}ᶜ = {μ : Fin m → F | μ i₀ ≠ 0} := rfl
    rw [h8] at h7
    omega
  · -- rank one
    push Not at hall
    obtain ⟨t, -, ht⟩ := hall
    have hperp : ∀ k, q v k = 0 → q k k = 0 := by
      intro k hk
      by_contra hb
      obtain ⟨s, r, hsr⟩ := exists_binary hv hb h2 t
      apply ht (s • v + r • k)
      rw [qa, qa', qa', qm, qm', qm, qm', qm, qm', qm, qm', qs k v, hk]
      linear_combination hsr
    set a := q v v with ha
    let lam : Fin m → F := fun i ↦ q v (Pi.single i 1) / a
    -- `Y(x,y) = a λ(x) λ(y)`
    have hrank : ∀ i j, Y i j = a * (lam i * lam j) := by
      intro i j
      have hk : ∀ i, q v (Pi.single i 1 - lam i • v) = 0 := by
        intro i
        rw [sub_eq_add_neg, qa, ← neg_smul, qm, ← ha]
        simp only [lam]
        field_simp
        ring
      have h3 : q (Pi.single i 1 - lam i • v) (Pi.single j 1 - lam j • v) = 0 := by
        refine hpol _ _ (hperp _ (hk i)) (hperp _ (hk j)) (hperp _ ?_)
        rw [qa, hk, hk, add_zero]
      have h4 := hk j
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, qa, qa', qa', qm, qm', qm, qm',
        qij, ← ha, qs _ v] at h3
      have e1 : q v (Pi.single i 1) = a * lam i := by simp only [lam]; field_simp
      have e2 : q v (Pi.single j 1) = a * lam j := by simp only [lam]; field_simp
      rw [e1, e2] at h3
      linear_combination h3
    have hlam : lam ≠ 0 := by
      intro h
      apply hY0
      ext i j
      rw [hrank, h]; simp
    have hY' : Y = a • vecMulVec lam lam := by
      ext i j
      rw [hrank, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have h3 : (Set.range fun w : {w : Fin m → F // w ≠ 0} ↦ a • vecMulVec (w : Fin m → F) (w : Fin m → F)) ⊆
        Set.range fun h : GL (Fin m) F ↦
          (h : Matrix (Fin m) (Fin m) F) * Y * (h : Matrix (Fin m) (Fin m) F)ᵀ := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      obtain ⟨h, hh⟩ := TauCeti.exists_smul_eq_of_ne_zero hlam hw
      have hh' : (h : Matrix (Fin m) (Fin m) F) *ᵥ lam = w := hh
      refine ⟨h, ?_⟩
      change (h : Matrix (Fin m) (Fin m) F) * Y * (h : Matrix (Fin m) (Fin m) F)ᵀ = _
      rw [hY', Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hh']
    refine le_trans ?_ (Set.ncard_le_ncard h3 (Set.toFinite _))
    have h4 := card_le_two_mul_range
      (fun w : {w : Fin m → F // w ≠ 0} ↦ a • vecMulVec (w : Fin m → F) (w : Fin m → F)) fun w ↦
        ⟨⟨-w, neg_ne_zero.2 w.2⟩, fun x hx ↦ ?_⟩
    · have h5 : Nat.card {w : Fin m → F // w ≠ 0} = Nat.card F ^ m - 1 := by
        have h6 := Set.ncard_compl ({0} : Set (Fin m → F))
        rw [Set.ncard_singleton, hcardF] at h6
        exact h6
      omega
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 w.2
      have h5 : ∀ j k, (x : Fin m → F) j * (x : Fin m → F) k = (w : Fin m → F) j * (w : Fin m → F) k := by
        intro j k
        have h6 := congrFun (congrFun hx j) k
        simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h6
        exact mul_left_cancel₀ hv h6
      have h7 := h5 i i
      rcases mul_self_eq_mul_self_iff.1 h7 with h8 | h8
      · left
        apply Subtype.ext
        funext j
        have h9 := h5 i j
        rw [h8] at h9
        exact mul_left_cancel₀ hi h9
      · right
        apply Subtype.ext
        funext j
        have h9 := h5 i j
        rw [h8] at h9
        change (x : Fin m → F) j = -(w : Fin m → F) j
        apply mul_left_cancel₀ hi
        linear_combination -h9

end Kourovka.Blueprint
