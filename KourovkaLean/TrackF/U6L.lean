import KourovkaLean.Blueprint.TextM
import KourovkaLean.TrackC.TwistedA
import KourovkaLean.TrackF.UniL

/-!
# TEXT M, section 5: `PSU_5(2) ≤ PSU_6(2)`

`SU_5` acts on the complement of the vector `n = e_2 + λ e_3`, `λ + λ² = 1`, of norm 1.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module Matrix

section

variable {K : Type} [Field K] {σ : K →+* K}

theorem bf_five (h2 : (2 : K) = 0) (x y : Fin (3 + 1 + 1) → K) : bf (qA K 3) σ x y =
    σ (x 0) * y 4 + σ (x 1) * y 3 + σ (x 2) * y 2 + σ (x 3) * y 1 + σ (x 4) * y 0 := by
  rw [bf_qA]
  have hn : (-1 : K) = 1 := by linear_combination -h2
  refine (Fin.sum_univ_five _).trans ?_
  change σ (x 0) * ((-1) ^ 0 * y 4) + σ (x 1) * ((-1) ^ 1 * y 3) + σ (x 2) * ((-1) ^ 2 * y 2) +
    σ (x 3) * ((-1) ^ 3 * y 1) + σ (x 4) * ((-1) ^ 4 * y 0) = _
  simp only [hn, one_pow, one_mul]

theorem bf_six (h2 : (2 : K) = 0) (x y : Fin (4 + 1 + 1) → K) : bf (qA K 4) σ x y =
    σ (x 0) * y 5 + σ (x 1) * y 4 + σ (x 2) * y 3 + σ (x 3) * y 2 + σ (x 4) * y 1 + σ (x 5) * y 0 := by
  rw [bf_qA]
  have hn : (-1 : K) = 1 := by linear_combination -h2
  refine (Fin.sum_univ_six _).trans ?_
  change σ (x 0) * ((-1) ^ 0 * y 5) + σ (x 1) * ((-1) ^ 1 * y 4) + σ (x 2) * ((-1) ^ 2 * y 3) +
    σ (x 3) * ((-1) ^ 3 * y 2) + σ (x 4) * ((-1) ^ 4 * y 1) + σ (x 5) * ((-1) ^ 5 * y 0) = _
  simp only [hn, one_pow, one_mul]

theorem qA3_apply (h2 : (2 : K) = 0) (i j : Fin (3 + 1 + 1)) :
    qA K 3 i j = if j = i.rev then 1 else 0 := by
  have hn : (-1 : K) = 1 := by linear_combination -h2
  have h3 := bf_qA_single (m := 3) (RingHom.id K) i (Pi.single j 1)
  have h4 : bf (qA K 3) (RingHom.id K) (Pi.single i 1) (Pi.single j 1) = qA K 3 i j := by
    rw [bf]
    have : (RingHom.id K : K → K) ∘ (Pi.single i 1 : Fin (3 + 1 + 1) → K) = Pi.single i 1 := rfl
    rw [this, single_dotProduct, one_mul, mulVec_single_one]; rfl
  rw [← h4, h3, hn, one_pow, one_mul, Pi.single_apply]
  by_cases h5 : i.rev = j
  · rw [if_pos h5, if_pos h5.symm]
  · rw [if_neg h5, if_neg fun h ↦ h5 h.symm]

/-- A central element maps an isotropic vector to a multiple. -/
theorem central_line (h2 : (2 : K) = 0) (hσ : Function.Involutive σ)
    (z : (qA K 3).specialIsometryGroup σ) (hz : z ∈ center ((qA K 3).specialIsometryGroup σ))
    (u v : Fin (3 + 1 + 1) → K) (hu : bf (qA K 3) σ u u = 0) (hv : bf (qA K 3) σ u v ≠ 0) :
    ∃ μ : K, ((z : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ u = μ • u := by
  have hQ : ((qA K 3).map σ)ᵀ = (1 : K) • qA K 3 := by
    rw [one_smul]
    ext i j
    rw [transpose_apply, map_apply, qA3_apply h2, qA3_apply h2]
    by_cases h5 : i = j.rev
    · rw [if_pos h5, if_pos (by rw [h5, Fin.rev_rev]), map_one]
    · rw [if_neg h5, if_neg (fun h ↦ h5 (by rw [h, Fin.rev_rev])), map_zero]
  let y : (qA K 3).specialIsometryGroup σ := sgl hσ hQ hu 0 (bf_zero_right u) 1 (by
    rw [bf_zero_right, map_one]; linear_combination h2)
  have act : ∀ x, ((y : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ x =
      x + (bf (qA K 3) σ u x) • u := by
    intro x
    change (qA K 3).siegelTransvection σ 1 u 0 1 *ᵥ x = _
    rw [siegelTransvection_mulVec]
    simp [bf]
  have h1 := congrArg (fun x : (qA K 3).specialIsometryGroup σ ↦
    ((x : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ v) (mem_center_iff.1 hz y)
  have h3 : ((y : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ
      (((z : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ v) =
      ((z : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ
      (((y : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec]; exact h1
  rw [act, act, mulVec_add, mulVec_smul, add_left_cancel_iff] at h3
  set Z := ((z : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K)
  refine ⟨(bf (qA K 3) σ u v)⁻¹ * bf (qA K 3) σ u (Z *ᵥ v), ?_⟩
  rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hv, one_smul]

/-- The centre of `SU_5(2)` is trivial. -/
theorem center_five (h2 : (2 : K) = 0) (hσ : Function.Involutive σ) (h3 : ∀ x : K, x ≠ 0 → x ^ 3 = 1)
    {τ : K} (hτ : τ + σ τ = 1) (z : (qA K 3).specialIsometryGroup σ)
    (hz : z ∈ center ((qA K 3).specialIsometryGroup σ)) : z = 1 := by
  set Z := ((z : SpecialLinearGroup (Fin (3 + 1 + 1)) K) : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K)
    with hZ
  have line := central_line h2 hσ z hz
  have b5 := bf_five (σ := σ) h2
  obtain ⟨μ0, m0⟩ := line ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 1] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ1, m1⟩ := line ![0, 1, 0, 0, 0] ![0, 0, 0, 1, 0] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ3, m3⟩ := line ![0, 0, 0, 1, 0] ![0, 1, 0, 0, 0] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ4, m4⟩ := line ![0, 0, 0, 0, 1] ![1, 0, 0, 0, 0] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ01, m01⟩ := line ![1, 1, 0, 0, 0] ![0, 0, 0, 0, 1] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ03, m03⟩ := line ![1, 0, 0, 1, 0] ![0, 0, 0, 0, 1] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ14, m14⟩ := line ![0, 1, 0, 0, 1] ![0, 0, 0, 1, 0] (by rw [b5]; simp) (by rw [b5]; simp)
  obtain ⟨μ2, m2⟩ := line ![1, 0, 1, 0, τ] ![0, 0, 0, 0, 1]
    (by rw [b5]; simp; linear_combination hτ + h2) (by rw [b5]; simp)
  rw [← hZ] at m0 m1 m3 m4 m01 m03 m14 m2
  have e01 : (![1, 1, 0, 0, 0] : Fin (3 + 1 + 1) → K) = ![1, 0, 0, 0, 0] + ![0, 1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp
  have e03 : (![1, 0, 0, 1, 0] : Fin (3 + 1 + 1) → K) = ![1, 0, 0, 0, 0] + ![0, 0, 0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have e14 : (![0, 1, 0, 0, 1] : Fin (3 + 1 + 1) → K) = ![0, 1, 0, 0, 0] + ![0, 0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [e01, mulVec_add, m0, m1] at m01
  rw [e03, mulVec_add, m0, m3] at m03
  rw [e14, mulVec_add, m1, m4] at m14
  have a1 : μ0 = μ1 := by
    have x0 := congrFun m01 0
    have x1 := congrFun m01 1
    simp at x0 x1; rw [x0, x1]
  have a3 : μ0 = μ3 := by
    have x0 := congrFun m03 0
    have x1 := congrFun m03 3
    simp at x0 x1; rw [x0, x1]
  have a4 : μ1 = μ4 := by
    have x0 := congrFun m14 1
    have x1 := congrFun m14 4
    simp at x0 x1; rw [x0, x1]
  subst a1; subst a3; subst a4
  have e2 : (![1, 0, 1, 0, τ] : Fin (3 + 1 + 1) → K) =
      ![1, 0, 0, 0, 0] + ![0, 0, 1, 0, 0] + τ • ![0, 0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [e2, mulVec_add, mulVec_add, mulVec_smul, m0, m4] at m2
  -- the form
  have iso : ∀ x y, bf (qA K 3) σ (Z *ᵥ x) (Z *ᵥ y) = bf (qA K 3) σ x y := fun x y ↦
    comp_mulVec_dotProduct_mulVec_mulVec (mem_specialIsometryGroup_iff.1 z.2) _ _
  have hμ0 : μ0 ≠ 0 := by
    intro h
    have h4 := iso ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 1]
    rw [m0, m4, h, zero_smul, zero_smul, b5, b5] at h4
    simp at h4
  have c0 := congrFun m2 0
  have h4 := iso ![0, 0, 1, 0, 0] ![0, 0, 0, 0, 1]
  rw [m4, b5, b5] at h4
  simp at h4 c0
  have h6 : (Z *ᵥ ![0, 0, 1, 0, 0]) 0 = 0 := h4.resolve_right hμ0
  replace c0 : μ0 + (Z *ᵥ ![0, 0, 1, 0, 0]) 0 = μ2 := c0
  rw [h6, add_zero] at c0
  subst c0
  have m2' : Z *ᵥ ![0, 0, 1, 0, 0] = μ0 • ![0, 0, 1, 0, 0] := by
    have h7 := m2
    rw [smul_add, smul_add, smul_comm μ0 τ] at h7
    exact add_left_cancel (add_right_cancel h7)
  have hall : ∀ x, Z *ᵥ x = μ0 • x := by
    intro x
    have e : x = x 0 • ![1, 0, 0, 0, 0] + x 1 • ![0, 1, 0, 0, 0] + x 2 • ![0, 0, 1, 0, 0] +
        x 3 • ![0, 0, 0, 1, 0] + x 4 • ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    simp only [mulVec_add, mulVec_smul, m0, m1, m2', m3, m4]
    conv_rhs => rw [e]
    simp only [smul_add, smul_comm μ0]
  have hZs : Z = μ0 • (1 : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) := by
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    rw [hall, smul_mulVec, one_mulVec]
  have hdet : μ0 ^ 5 = 1 := by
    have h7 : Z.det = 1 := (z : SpecialLinearGroup (Fin (3 + 1 + 1)) K).2
    rw [hZs, det_smul, det_one, mul_one] at h7
    simpa using h7
  have hμ1 : μ0 = 1 := by
    have h7 := h3 μ0 hμ0
    have h8 : μ0 ^ 2 = 1 := by
      have : μ0 ^ 5 = μ0 ^ 3 * μ0 ^ 2 := by ring
      rw [this, h7, one_mul] at hdet; exact hdet
    have : μ0 ^ 3 = μ0 ^ 2 * μ0 := by ring
    rw [this, h8, one_mul] at h7; exact h7
  refine specialIsometryGroup_ext ?_
  rw [← hZ, hZs, hμ1, one_smul]; rfl

end

section

variable {K K' : Type} [Field K] [Field K'] (r : K →+* K')

/-- The basis `e_0, e_1, e_2 + (1+λ) e_3, e_4, e_5` and `n = e_2 + λ e_3`. -/
def pM (l : K') : Matrix (Fin (4 + 1 + 1)) (Fin (3 + 1 + 1) ⊕ Unit) K' :=
  fromCols !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 1 + l, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
    (Matrix.of fun i _ ↦ (![0, 0, 1, l, 0, 0] : Fin (4 + 1 + 1) → K') i)

/-- The inverse matrix. -/
def pI (l : K') : Matrix (Fin (3 + 1 + 1) ⊕ Unit) (Fin (4 + 1 + 1)) K' :=
  fromRows !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, l, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
    (Matrix.of fun _ j ↦ (![0, 0, 1 + l, 1, 0, 0] : Fin (4 + 1 + 1) → K') j)

theorem pM_pI (h2 : (2 : K') = 0) (l : K') : pM l * pI l = 1 := by
  rw [pM, pI, fromCols_mul_fromRows]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp <;> first | ring1 | linear_combination l * h2 | linear_combination (l + l * l) * h2 |
      linear_combination h2 | linear_combination (1 + l) * h2

theorem pI_pM (h2 : (2 : K') = 0) (l : K') : pI l * pM l = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv
    ((finSumFinEquiv (m := 5) (n := 1)).symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv))).1
      (pM_pI h2 l)

/-- `diag(A, 1)` on the basis. -/
def embM (l : K') (A : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) :
    Matrix (Fin (4 + 1 + 1)) (Fin (4 + 1 + 1)) K' :=
  pM l * fromBlocks (A.map r) 0 0 1 * pI l

theorem embM_mul (h2 : (2 : K') = 0) (l : K') (A B : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) :
    embM r l (A * B) = embM r l A * embM r l B := by
  have h1 : fromBlocks ((A * B).map r) 0 0 (1 : Matrix Unit Unit K') =
      fromBlocks (A.map r) 0 0 1 * fromBlocks (B.map r) 0 0 1 := by
    rw [fromBlocks_multiply, Matrix.map_mul]; simp
  rw [embM, embM, embM, h1]
  have key : ∀ X Y : Matrix (Fin (3 + 1 + 1) ⊕ Unit) (Fin (3 + 1 + 1) ⊕ Unit) K',
      pM l * (X * Y) * pI l = pM l * X * pI l * (pM l * Y * pI l) := fun X Y ↦ by
    calc pM l * (X * Y) * pI l =
        pM l * X * (1 : Matrix (Fin (3 + 1 + 1) ⊕ Unit) (Fin (3 + 1 + 1) ⊕ Unit) K') * (Y * pI l) := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = pM l * X * (pI l * pM l) * (Y * pI l) := by rw [pI_pM h2 l]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact key _ _

theorem embM_det (h2 : (2 : K') = 0) (l : K') (A : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) :
    (embM r l A).det = r A.det := by
  rw [embM, det_conj_of_mul_eq_one (pM_pI h2 l) (pI_pM h2 l), det_fromBlocks_zero₂₁, det_one, mul_one,
    RingHom.map_det]; rfl

/-- The coordinates on the basis. -/
theorem bf_pM {σ' : K' →+* K'} (h2 : (2 : K') = 0) {l : K'} (hl : l + σ' l = 1)
    (x y : Fin (3 + 1 + 1) ⊕ Unit → K') : bf (qA K' 4) σ' (pM l *ᵥ x) (pM l *ᵥ y) =
      bf (qA K' 3) σ' (x ∘ .inl) (y ∘ .inl) + σ' (x (.inr ())) * y (.inr ()) := by
  have hv : ∀ x : Fin (3 + 1 + 1) ⊕ Unit → K', pM l *ᵥ x = ![x (.inl 0), x (.inl 1),
      x (.inl 2) + x (.inr ()), (1 + l) * x (.inl 2) + l * x (.inr ()), x (.inl 3), x (.inl 4)] := by
    intro x
    rw [← Sum.elim_comp_inl_inr x, pM, fromCols_mulVec_sumElim]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_five]
  have hs : σ' l = 1 - l := by linear_combination hl
  rw [hv, hv, bf_six h2, bf_five h2]
  simp only [Matrix.cons_val, map_add, map_mul, map_one, hs, Function.comp_apply]
  linear_combination (σ' (x (.inl 2)) * y (.inl 2) + σ' (x (.inl 2)) * y (.inr ()) +
    σ' (x (.inr ())) * y (.inl 2)) * h2

theorem emb_iso {σ : K →+* K} {σ' : K' →+* K'} (h2 : (2 : K) = 0) (h2' : (2 : K') = 0)
    (hr : ∀ x, r (σ x) = σ' (r x)) {l : K'} (hl : l + σ' l = 1)
    (g : (qA K 3).specialIsometryGroup σ) (x y : Fin (4 + 1 + 1) → K') :
    bf (qA K' 4) σ' (embM r l ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ x)
      (embM r l ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) *ᵥ y) =
      bf (qA K' 4) σ' x y := by
  set A := ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) : Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K)
  have hq : (qA K 3).map r = qA K' 3 := by
    ext i j
    rw [map_apply, qA3_apply h2, qA3_apply h2']
    split_ifs
    · exact map_one r
    · exact map_zero r
  have hA := congrArg (fun M ↦ M.map r) (mem_specialIsometryGroup_iff.1 g.2)
  simp only [Matrix.map_mul, hq] at hA
  have hA' : (((A.map r).map σ')ᵀ) * qA K' 3 * A.map r = qA K' 3 := by
    rw [← hA]
    congr 2
    ext i j
    exact (hr _).symm
  have e : ∀ x, embM r l A *ᵥ x = pM l *ᵥ (fromBlocks (A.map r) 0 0 (1 : Matrix Unit Unit K') *ᵥ (pI l *ᵥ x)) := fun x ↦ by
    rw [embM, mulVec_mulVec, mulVec_mulVec]
  have e' : ∀ x, x = pM l *ᵥ (pI l *ᵥ x) := fun x ↦ by
    rw [mulVec_mulVec, pM_pI h2', one_mulVec]
  conv_rhs => rw [e' x, e' y]
  rw [e, e, bf_pM h2' hl, bf_pM h2' hl]
  generalize pI l *ᵥ x = a
  generalize pI l *ᵥ y = b
  have c1 : ∀ a : Fin (3 + 1 + 1) ⊕ Unit → K', (fromBlocks (A.map r) 0 0 (1 : Matrix Unit Unit K') *ᵥ a) ∘ .inl =
      A.map r *ᵥ (a ∘ .inl) := fun a ↦ by
    rw [fromBlocks_mulVec]; ext i; simp
  have c2 : ∀ a : Fin (3 + 1 + 1) ⊕ Unit → K', (fromBlocks (A.map r) 0 0 (1 : Matrix Unit Unit K') *ᵥ a) (.inr ()) =
      a (.inr ()) := fun a ↦ by
    rw [fromBlocks_mulVec]; simp
  rw [c1, c1, c2, c2]
  congr 1
  exact comp_mulVec_dotProduct_mulVec_mulVec hA' _ _

theorem embM_det_one {σ : K →+* K} (h2' : (2 : K') = 0) (l : K')
    (g : (qA K 3).specialIsometryGroup σ) :
    (embM r l ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
      Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K)).det = 1 := by
  rw [embM_det r h2']
  exact (congrArg r (g : SpecialLinearGroup (Fin (3 + 1 + 1)) K).2).trans (map_one r)

/-- The image in `SL_6`. -/
def embSL {σ : K →+* K} (h2' : (2 : K') = 0) (l : K') (g : (qA K 3).specialIsometryGroup σ) :
    SpecialLinearGroup (Fin (4 + 1 + 1)) K' := ⟨_, embM_det_one r h2' l g⟩

theorem embSL_mem {σ : K →+* K} {σ' : K' →+* K'} (h2 : (2 : K) = 0) (h2' : (2 : K') = 0)
    (hr : ∀ x, r (σ x) = σ' (r x)) {l : K'} (hl : l + σ' l = 1)
    (g : (qA K 3).specialIsometryGroup σ) :
    embSL r h2' l g ∈ (qA K' 4).specialIsometryGroup σ' :=
  transpose_map_mul_mul_eq_self (σ := σ') (Q := qA K' 4)
    (g := embM r l ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
      Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K)) (emb_iso r h2 h2' hr hl g)

/-- `SU_5 → SU_6`. -/
def embHom {σ : K →+* K} {σ' : K' →+* K'} (h2 : (2 : K) = 0) (h2' : (2 : K') = 0)
    (hr : ∀ x, r (σ x) = σ' (r x)) {l : K'} (hl : l + σ' l = 1) :
    (qA K 3).specialIsometryGroup σ →* (qA K' 4).specialIsometryGroup σ' :=
  MonoidHom.mk' (fun g ↦ ⟨embSL r h2' l g, embSL_mem r h2 h2' hr hl g⟩) fun g h ↦
    Subtype.ext (Subtype.ext (embM_mul r h2' l _ _))

/-- An element whose image commutes with everything is trivial: its image is a scalar that fixes `n`,
or, here, the element itself is central. -/
theorem embHom_injective {σ : K →+* K} {σ' : K' →+* K'} (h2 : (2 : K) = 0) (h2' : (2 : K') = 0)
    (hr : ∀ x, r (σ x) = σ' (r x)) {l : K'} (hl : l + σ' l = 1) :
    Function.Injective (embHom r h2 h2' hr hl) := by
  intro g h hgh
  have h1 : embM r l ((g : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) =
      embM r l ((h : SpecialLinearGroup (Fin (3 + 1 + 1)) K) :
        Matrix (Fin (3 + 1 + 1)) (Fin (3 + 1 + 1)) K) :=
    congrArg (fun x : (qA K' 4).specialIsometryGroup σ' ↦
      ((x : SpecialLinearGroup (Fin (4 + 1 + 1)) K') :
        Matrix (Fin (4 + 1 + 1)) (Fin (4 + 1 + 1)) K')) hgh
  have h3 := congrArg (fun M ↦ pI l * M * pM l) h1
  have h4 : ∀ B : Matrix (Fin (3 + 1 + 1) ⊕ Unit) (Fin (3 + 1 + 1) ⊕ Unit) K',
      pI l * (pM l * B * pI l) * pM l = B := fun B ↦ by
    calc _ = (pI l * pM l) * B * (pI l * pM l) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [pI_pM h2', Matrix.one_mul, Matrix.mul_one]
  simp only [embM, h4] at h3
  have h5 := (fromBlocks_inj.1 h3).1
  refine specialIsometryGroup_ext (Matrix.ext fun i j ↦ r.injective ?_)
  exact congrFun (congrFun h5 i) j

end

/-- The link of `UniL`, for `PSU_{m+2}(q)`. -/
theorem link_SU (m : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA (m + 1) q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K →+* K), Nat.card K = q.card ^ 2 ∧
      (∀ t, σ t = t ^ q.card) ∧ Function.Involutive σ ∧
      Nonempty (ValidLieTypeIndex.Group ⟨.twistedA (m + 1) q, hv⟩ ≃*
        (qA K m).specialIsometryGroup σ ⧸ center ((qA K m).specialIsometryGroup σ)) := by
  set d := (TypeALieIndex.ofTwistedA (m + 1) q hv).val with hd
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
    (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (m + 1))
    ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup (m + 1) q hv).symm⟩

theorem _root_.Kourovka.Blueprint.lS_U6 : LS_U6 := by
  rintro ⟨d, hv⟩ ⟨d', hv'⟩ q hq h h'
  dsimp only at h h'
  subst h
  subst h'
  obtain ⟨K', _, _, σ', hK', hσq', hσ', ⟨e'⟩⟩ := link_SU 4 q hv
  obtain ⟨K, _, _, σ, hK, hσq, hσ, ⟨e⟩⟩ := link_SU 3 q hv'
  haveI := Fintype.ofFinite K
  haveI := Fintype.ofFinite K'
  rw [hq] at hK hK' hσq hσq'
  have two : ∀ (L : Type) [Field L] [Finite L], Nat.card L = 2 ^ 2 → (2 : L) = 0 := by
    intro L _ _ hL
    haveI := Fintype.ofFinite L
    have h1 : (Nat.card L : L) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero L
    rw [hL] at h1; push_cast at h1
    have h4 : (2 : L) * 2 = 0 := by linear_combination h1
    exact mul_self_eq_zero.1 h4
  have h2 := two K hK
  have h2' := two K' hK'
  let r : K ≃+* K' := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK, hK'])
  have hr : ∀ x, (r : K →+* K') (σ x) = σ' ((r : K →+* K') x) := fun x ↦ by
    rw [hσq, hσq', map_pow]
  obtain ⟨l, hl⟩ := exists_trace_one hK' hσq' hσ' le_rfl
  obtain ⟨τ, hτ⟩ := exists_trace_one hK hσq hσ le_rfl
  have h3 : ∀ x : K, x ≠ 0 → x ^ 3 = 1 := fun x hx ↦ by
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [← Nat.card_eq_fintype_card, hK] at this
  have hcen : ∀ z ∈ center ((qA K 3).specialIsometryGroup σ), z = 1 := center_five h2 hσ h3 hτ
  let ε := embHom (r : K →+* K') h2 h2' hr hl
  have hε : Function.Injective ε := embHom_injective _ h2 h2' hr hl
  let φ := (QuotientGroup.mk' (center ((qA K' 4).specialIsometryGroup σ'))).comp ε
  have hφ : ∀ z ∈ center ((qA K 3).specialIsometryGroup σ), φ z = 1 := fun z hz ↦ by
    rw [hcen z hz, map_one]
  let Φ := QuotientGroup.lift _ φ hφ
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h4 : ε g ∈ center ((qA K' 4).specialIsometryGroup σ') :=
      (QuotientGroup.eq_one_iff _).1 hx
    have h5 : g = 1 := hcen g (mem_center_iff.2 fun y ↦ hε (by
      rw [map_mul, map_mul]; exact mem_center_iff.1 h4 _))
    rw [h5]; rfl
  exact ⟨e'.symm.toMonoidHom.comp (Φ.comp e.toMonoidHom), fun a b hab ↦
    e.injective (hΦ (e'.symm.injective hab))⟩

end Kourovka.Blueprint.TF
