import KourovkaLean.TrackB.Spin.Fock
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# The integral matrices of the creation and annihilation operators on an exterior algebra
-/

namespace Kourovka.Spin

open Matrix TauCeti.ExteriorAlgebra

variable {N m : ℕ} (e : Fin m ≃ Finset (Fin N))

/-- `x ↦ e_i ∧ x`. -/
def crea (i : Fin N) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r s ↦
  if i ∉ e s ∧ e r = insert i (e s) then ((basisEraseSign i (insert i (e s)) : ℤˣ) : ℤ) else 0

/-- The contraction with the `i`-th coordinate. -/
def anni (i : Fin N) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r s ↦
  if i ∈ e s ∧ e r = (e s).erase i then ((basisEraseSign i (e s) : ℤˣ) : ℤ) else 0

/-- The grade involution. -/
def grad : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal fun s ↦ (-1) ^ (e s).card

/-- The vectors. -/
def vec : Option (Fin N ⊕ Fin N) → Matrix (Fin m) (Fin m) ℤ
  | none => grad e
  | some (.inl i) => crea e i
  | some (.inr i) => anni e i

/-- Their anticommutators. -/
def vecB : Option (Fin N ⊕ Fin N) → Option (Fin N ⊕ Fin N) → ℤ
  | none, none => 2
  | some k, some l => if l = k.swap then 1 else 0
  | _, _ => 0

/-- Their squares. -/
def vecQ : Option (Fin N ⊕ Fin N) → ℤ
  | none => 1
  | _ => 0

/-- Dual entries. -/
def vecP : Option (Fin N ⊕ Fin N) → Fin m × Fin m
  | none => (e.symm ∅, e.symm ∅)
  | some (.inl i) => (e.symm {i}, e.symm ∅)
  | some (.inr i) => (e.symm ∅, e.symm {i})

theorem filter_self (i : Fin N) : ({i} : Finset (Fin N)).filter (fun j ↦ j < i) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact lt_irrefl _

theorem sign_single (i : Fin N) : basisEraseSign i ({i} : Finset (Fin N)) = 1 := by
  rw [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_self]; rfl

theorem vec_dual : Dual (vec e) (vecP e) := by
  rintro (_ | i | i) (_ | j | j)
  · simp [vec, vecP, grad]
  · simp [vec, vecP, grad]
  · simp [vec, vecP, grad]
  · simp [vec, vecP, crea]
  · by_cases h : i = j
    · subst h; simp [vec, vecP, crea, sign_single, filter_self]
    · simp [vec, vecP, crea, h, Ne.symm h]
  · by_cases h : i = j
    · subst h; simp [vec, vecP, crea]
    · simp [vec, vecP, crea, h]
  · simp [vec, vecP, anni]
  · simp [vec, vecP, anni]
  · by_cases h : i = j
    · subst h; simp [vec, vecP, anni, sign_single, filter_self]
    · simp [vec, vecP, anni, h]

section Operators

variable {M : Type*} [AddCommGroup M] [Module ℚ M] (b : Module.Basis (Fin N) ℚ M)

/-- The operators. -/
noncomputable def op : Option (Fin N ⊕ Fin N) → Module.End ℚ (ExteriorAlgebra ℚ M)
  | none => (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℚ M))).toLinearMap
  | some (.inl i) => LinearMap.mulLeft ℚ (ExteriorAlgebra.ι ℚ (b i))
  | some (.inr i) => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord i)

/-- The basis of the exterior algebra, enumerated. -/
noncomputable def bas : Module.Basis (Fin m) ℚ (ExteriorAlgebra ℚ M) :=
  b.ExteriorAlgebra.reindex e.symm

theorem bas_apply (s : Fin m) : bas e b s = b.ExteriorAlgebra (e s) := by simp [bas]

theorem unit_smul_eq (c : ℤˣ) (x : ExteriorAlgebra ℚ M) : c • x = ((c : ℤ) : ℚ) • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

theorem toMatrix_op (k : Option (Fin N ⊕ Fin N)) :
    LinearMap.toMatrix (bas e b) (bas e b) (op b k) = (vec e k).map (Int.cast : ℤ → ℚ) := by
  have key : ∀ (c : ℚ) (t : Finset (Fin N)) (r : Fin m),
      (bas e b).repr (c • b.ExteriorAlgebra t) r = if e r = t then c else 0 := by
    intro c t r
    have : b.ExteriorAlgebra t = bas e b (e.symm t) := by rw [bas_apply, Equiv.apply_symm_apply]
    rw [this, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : e r = t
    · subst h; simp
    · have h' : e.symm t ≠ r := fun h2 ↦ h (by rw [← h2, Equiv.apply_symm_apply])
      simp [h, h', Ne.symm h']
  ext r s
  rw [LinearMap.toMatrix_apply, bas_apply, Matrix.map_apply]
  rcases k with _ | i | i
  · have h1 : op b none (b.ExteriorAlgebra (e s)) = ((-1 : ℚ) ^ (e s).card) • b.ExteriorAlgebra (e s) :=
      involute_basis b (e s)
    rw [h1, key]
    simp only [vec, grad, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
    split_ifs with h
    · subst h; push_cast; rfl
    · simp
  · have h1 : op b (some (.inl i)) (b.ExteriorAlgebra (e s)) = _ := ι_mul_basis b i (e s)
    rw [h1]
    simp only [vec, crea, Matrix.of_apply]
    by_cases hi : i ∈ e s
    · simp [hi]
    · rw [if_neg hi, unit_smul_eq, key]
      simp only [hi, not_false_eq_true, true_and]
      split_ifs <;> simp
  · have h1 : op b (some (.inr i)) (b.ExteriorAlgebra (e s)) = _ := contractLeft_coord_basis b i (e s)
    rw [h1]
    simp only [vec, anni, Matrix.of_apply]
    by_cases hi : i ∈ e s
    · rw [if_pos hi, unit_smul_eq, key]
      simp only [hi, true_and]
      split_ifs <;> simp
    · simp [hi]

theorem op_rel (k l : Option (Fin N ⊕ Fin N)) :
    op b k * op b l + op b l * op b k = (vecB k l : ℚ) • 1 := by
  -- the grade involution anticommutes with the others
  have inv1 : ∀ i, op b none * op b (some (.inl i)) + op b (some (.inl i)) * op b none = 0 := by
    intro i
    refine LinearMap.ext fun x ↦ ?_
    change CliffordAlgebra.involute (ExteriorAlgebra.ι ℚ (b i) * x) +
      ExteriorAlgebra.ι ℚ (b i) * CliffordAlgebra.involute x = 0
    rw [map_mul]
    have : CliffordAlgebra.involute (Q := (0 : QuadraticForm ℚ M)) (ExteriorAlgebra.ι ℚ (b i)) =
      -ExteriorAlgebra.ι ℚ (b i) := CliffordAlgebra.involute_ι _
    rw [this]; simp
  have inv2 : ∀ i, op b none * op b (some (.inr i)) + op b (some (.inr i)) * op b none = 0 := by
    intro i
    refine b.ExteriorAlgebra.ext fun s ↦ ?_
    change CliffordAlgebra.involute (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M))
      (b.coord i) (b.ExteriorAlgebra s)) + CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M))
        (b.coord i) (CliffordAlgebra.involute (b.ExteriorAlgebra s)) = 0
    rw [involute_basis, map_smul, contractLeft_coord_basis]
    split_ifs with hi
    · rw [unit_smul_eq, map_smul, involute_basis, smul_smul, smul_smul, ← add_smul]
      have : (-1 : ℚ) ^ s.card = -(-1) ^ (s.erase i).card := by
        rw [← Finset.card_erase_add_one hi, pow_succ]; ring
      rw [this]; ring_nf; simp
    · simp
  have hcc : ∀ i j, op b (some (.inl i)) * op b (some (.inl j)) +
      op b (some (.inl j)) * op b (some (.inl i)) = 0 := by
    intro i j
    refine LinearMap.ext fun x ↦ ?_
    change ExteriorAlgebra.ι ℚ (b i) * (ExteriorAlgebra.ι ℚ (b j) * x) +
      ExteriorAlgebra.ι ℚ (b j) * (ExteriorAlgebra.ι ℚ (b i) * x) = 0
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
  have haa : ∀ i j, op b (some (.inr i)) * op b (some (.inr j)) +
      op b (some (.inr j)) * op b (some (.inr i)) = 0 := by
    intro i j
    refine LinearMap.ext fun x ↦ ?_
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord i)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord j) x) +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord j)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord i) x) = 0
    rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]
  have hca : ∀ i j, op b (some (.inl i)) * op b (some (.inr j)) +
      op b (some (.inr j)) * op b (some (.inl i)) = (if i = j then (1 : ℚ) else 0) • 1 := by
    intro i j
    refine LinearMap.ext fun x ↦ ?_
    change ExteriorAlgebra.ι ℚ (b i) * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M))
      (b.coord j) x + CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ M)) (b.coord j)
        (CliffordAlgebra.ι (0 : QuadraticForm ℚ M) (b i) * x) = (if i = j then (1 : ℚ) else 0) • x
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have : (b.coord j) (b i) = if i = j then (1 : ℚ) else 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      rcases eq_or_ne i j with h | h
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this]
    exact add_sub_cancel _ _
  rcases k with _ | i | i <;> rcases l with _ | j | j
  · have : op b none * op b none = 1 := by
      refine LinearMap.ext fun x ↦ ?_
      exact CliffordAlgebra.involute_involute x
    rw [this]; simp only [vecB]; push_cast; rw [two_smul]
  · rw [inv1]; simp [vecB]
  · rw [inv2]; simp [vecB]
  · rw [add_comm, inv1]; simp [vecB]
  · rw [hcc]; simp [vecB]
  · rw [hca]
    rcases eq_or_ne i j with h | h
    · simp [vecB, h]
    · simp [vecB, h, Ne.symm h]
  · rw [add_comm, inv2]; simp [vecB]
  · rw [add_comm, hca]
    by_cases h : j = i <;> simp [vecB, h]
  · rw [haa]; simp [vecB]

end Operators

theorem cast_inj {X Y : Matrix (Fin m) (Fin m) ℤ}
    (h : X.map (Int.cast : ℤ → ℚ) = Y.map (Int.cast : ℤ → ℚ)) : X = Y := by
  ext r s
  have := congrFun (congrFun h r) s
  simpa using this

theorem vec_rel (k l : Option (Fin N ⊕ Fin N)) :
    vec e k * vec e l + vec e l * vec e k = vecB k l • 1 := by
  refine cast_inj ?_
  have h := congrArg (LinearMap.toMatrix (bas e (Pi.basisFun ℚ (Fin N)))
    (bas e (Pi.basisFun ℚ (Fin N)))) (op_rel (Pi.basisFun ℚ (Fin N)) k l)
  rw [map_add, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_op, toMatrix_op, map_smul,
    LinearMap.toMatrix_one] at h
  have h1 := cst_add ℚ (vec e k * vec e l) (vec e l * vec e k)
  rw [cst_mul, cst_mul] at h1
  exact h1.trans (h.trans (cst_smul_one ℚ _).symm)

theorem vec_vectors : Vectors (vec e) vecB vecQ where
  rel := vec_rel e
  sq := by
    intro k
    have h := vec_rel e k k
    ext r s
    have h1 := congrFun (congrFun h r) s
    rcases k with _ | i | i <;>
    · simp only [vecB, vecQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
      simp at h1 ⊢
      omega

/-- An integral matrix whose action on the basis is `op k * op l` is `vec k * vec l`. -/
theorem eq_vec_mul {M : Type*} [AddCommGroup M] [Module ℚ M] (b : Module.Basis (Fin N) ℚ M)
    (k l : Option (Fin N ⊕ Fin N)) (T : Module.End ℚ (ExteriorAlgebra ℚ M))
    (X : Matrix (Fin m) (Fin m) ℤ)
    (hX : ∀ s, T (b.ExteriorAlgebra (e s)) = ∑ r, X r s • b.ExteriorAlgebra (e r))
    (hT : ∀ x, T x = op b k (op b l x)) : X = vec e k * vec e l := by
  refine cast_inj ?_
  have h1 : T = op b k * op b l := LinearMap.ext hT
  have h2 : LinearMap.toMatrix (bas e b) (bas e b) T = X.map (Int.cast : ℤ → ℚ) := by
    ext r s
    rw [LinearMap.toMatrix_apply, bas_apply, hX, map_sum, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single r]
    · rw [← bas_apply e b, map_zsmul, Module.Basis.repr_self]; simp
    · intro r' _ hr
      rw [← bas_apply e b, map_zsmul, Module.Basis.repr_self]; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← h2, h1, LinearMap.toMatrix_mul, toMatrix_op, toMatrix_op]
  exact (cst_mul ℚ _ _).symm

/-! ## The commutant -/

theorem crea_mul_anni (i : Fin N) :
    crea e i * anni e i = Matrix.diagonal fun s ↦ if i ∈ e s then 1 else 0 := by
  symm
  refine (eq_vec_mul e (Pi.basisFun ℚ (Fin N)) (some (.inl i)) (some (.inr i))
    (op (Pi.basisFun ℚ (Fin N)) (some (.inl i)) * op (Pi.basisFun ℚ (Fin N)) (some (.inr i))) _
    (fun s ↦ ?_) fun x ↦ rfl)
  refine (ι_mul_contractLeft_coord_basis (Pi.basisFun ℚ (Fin N)) i (e s)).trans ?_
  rw [Finset.sum_eq_single s]
  · rw [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · intro r _ hr
    rw [Matrix.diagonal_apply_ne _ hr, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem commutant {K : Type*} [Field K] (X : Matrix (Fin m) (Fin m) K)
    (hc : ∀ i, X * cst K (crea e i) = cst K (crea e i) * X)
    (ha : ∀ i, X * cst K (anni e i) = cst K (anni e i) * X) : ∃ s : K, X = s • 1 := by
  have h1 : ∀ i, X * cst K (crea e i * anni e i) = cst K (crea e i * anni e i) * X := by
    intro i
    rw [cst_mul, ← mul_assoc, hc, mul_assoc, ha, mul_assoc]
  have hdiag : ∀ i, cst K (crea e i * anni e i) = Matrix.diagonal fun s ↦ if i ∈ e s then 1 else 0 := by
    intro i
    rw [crea_mul_anni]
    ext r s
    by_cases h : r = s
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have h2 : ∀ r s, r ≠ s → X r s = 0 := by
    intro r s hrs
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ e r ↔ i ∈ e s) := by
      by_contra hcon
      push_neg at hcon
      exact hrs (e.injective (Finset.ext hcon))
    have h3 := congrFun (congrFun (h1 i) r) s
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
    by_cases hr : i ∈ e r <;> by_cases hs : i ∈ e s <;> simp_all
  have h3 : ∀ t : Finset (Fin N), X (e.symm t) (e.symm t) = X (e.symm ∅) (e.symm ∅) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rfl
    | insert i t hi ih =>
      rw [← ih]
      have h4 := congrFun (congrFun (hc i) (e.symm (insert i t))) (e.symm t)
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (e.symm (insert i t)),
        Finset.sum_eq_single (e.symm t)] at h4
      · have h5 : crea e i (e.symm (insert i t)) (e.symm t) =
            ((basisEraseSign i (insert i t) : ℤˣ) : ℤ) := by
          simp [crea, hi]
        change _ * ((crea e i (e.symm (insert i t)) (e.symm t) : ℤ) : K) =
          ((crea e i (e.symm (insert i t)) (e.symm t) : ℤ) : K) * _ at h4
        rw [h5, mul_comm] at h4
        have h6 : ((((basisEraseSign i (insert i t) : ℤˣ) : ℤ)) : K) ≠ 0 := by
          rcases Int.units_eq_one_or (basisEraseSign i (insert i t)) with h | h <;> simp [h]
        exact mul_left_cancel₀ h6 h4
      · intro s _ hs; rw [h2 _ _ hs, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs; rw [h2 _ _ (Ne.symm hs), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨X (e.symm ∅) (e.symm ∅), ?_⟩
  ext r s
  by_cases h : r = s
  · subst h
    have := h3 (e r)
    rw [Equiv.symm_apply_apply] at this
    simp [this]
  · rw [h2 r s h]; simp [h]

/-- The operators in characteristic 2. -/
theorem fock {K : Type*} [Field K] [CharP K 2] : Fock fun k ↦ cst K (vec e (some k)) where
  rel k l := by
    rw [(vec_vectors e).rel_cst]
    simp only [vecB]
    split_ifs <;> simp
  sq k := by rw [(vec_vectors e).sq_cst]; simp [vecQ]
  comm X hX := commutant e X (fun i ↦ hX (.inl i)) fun i ↦ hX (.inr i)

theorem grad_two {K : Type*} [Field K] [CharP K 2] : cst K (grad e) = 1 := by
  ext r s
  by_cases h : r = s
  · subst h
    have : (-1 : K) = 1 := CharTwo.neg_eq 1
    simp [grad, this]
  · simp [grad, h]

end Kourovka.Spin
