import KourovkaLean.TrackD.TTwo

/-!
# Part T1, Lemma 3 (`T1_3`)

The source counts regular unipotent elements (`p ≠ 3`) and certain semisimple elements (`p = 3`). Here
one element `w` of order 4 is enough for all odd `q`: its eigenvalues `i, -i, 1` are different, so
`|C_S(w)| ≤ (q+1)²/d < 3c`, and its class has more than `|S|/(3c)` elements.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

section
variable {F : Type} [Field F]

/-- The matrix with eigenvalues `±√(x₀y₀)`, `1`. -/
def W4 (x₀ y₀ : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, x₀; 0, 1, 0; y₀, 0, 0]

theorem W4_sq {x₀ y₀ : F} (h : x₀ * y₀ = -1) : W4 x₀ y₀ * W4 x₀ y₀ = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W4, Matrix.mul_apply, Fin.sum_univ_three, h, mul_comm y₀ x₀]

theorem W4_det {x₀ y₀ : F} (h : x₀ * y₀ = -1) : (W4 x₀ y₀).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [W4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination -h

/-- The centralizer of `W4`. -/
theorem W4_comm (h2 : (2 : F) ≠ 0) {x₀ y₀ : F} (h : x₀ * y₀ = -1) {G : Matrix (Fin 3) (Fin 3) F}
    (hG : G * W4 x₀ y₀ = W4 x₀ y₀ * G) :
    G 0 1 = 0 ∧ G 2 1 = 0 ∧ G 1 0 = 0 ∧ G 1 2 = 0 ∧ G 2 2 = G 0 0 ∧ y₀ * G 0 2 = x₀ * G 2 0 := by
  have e : ∀ i j, (G * W4 x₀ y₀) i j = (W4 x₀ y₀ * G) i j := fun i j ↦ by rw [hG]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e12 := e 1 2
  have e21 := e 2 1
  simp [W4, Matrix.mul_apply, Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    at e00 e01 e02 e10 e12 e21
  have hx : x₀ ≠ 0 := by rintro rfl; simp at h
  have z : ∀ a : F, a = -a → a = 0 := fun a ha ↦ by
    have : 2 * a = 0 := by linear_combination ha
    exact (mul_eq_zero.1 this).resolve_left h2
  have g01 : G 0 1 = 0 := z _ (by linear_combination e01 + x₀ * e21 + G 0 1 * h)
  have g10 : G 1 0 = 0 := z _ (by linear_combination -e10 - y₀ * e12 + G 1 0 * h)
  refine ⟨g01, ?_, g10, ?_, ?_, ?_⟩
  · rw [e21, g01, mul_zero]
  · rw [← e12, g10, zero_mul]
  · have : x₀ * (G 2 2 - G 0 0) = 0 := by linear_combination -e02
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)
  · linear_combination e00

theorem W4_det_comm {G : Matrix (Fin 3) (Fin 3) F} (h1 : G 0 1 = 0) (h2 : G 2 1 = 0) (h3 : G 1 0 = 0)
    (h4 : G 1 2 = 0) (h5 : G 2 2 = G 0 0) : G.det = G 1 1 * (G 0 0 * G 0 0 - G 0 2 * G 2 0) := by
  rw [Matrix.det_fin_three, h1, h2, h3, h4, h5]; ring

/-- An element of determinant 1 commuting with `W4` is determined by two entries. -/
theorem W4_inj (h2 : (2 : F) ≠ 0) {x₀ y₀ : F} (h : x₀ * y₀ = -1) {G G' : Matrix (Fin 3) (Fin 3) F}
    (hG : G * W4 x₀ y₀ = W4 x₀ y₀ * G) (hG' : G' * W4 x₀ y₀ = W4 x₀ y₀ * G') (hd : G.det = 1)
    (hd' : G'.det = 1) (e1 : G 0 0 = G' 0 0) (e2 : G 2 0 = G' 2 0) : G = G' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := W4_comm h2 h hG
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := W4_comm h2 h hG'
  have hy : y₀ ≠ 0 := by rintro rfl; simp at h
  have e3 : G 0 2 = G' 0 2 := mul_left_cancel₀ hy (by rw [a6, b6, e2])
  rw [W4_det_comm a1 a2 a3 a4 a5] at hd
  rw [W4_det_comm b1 b2 b3 b4 b5, ← e1, ← e2, ← e3] at hd'
  have e4 : G 1 1 = G' 1 1 := by
    refine mul_right_cancel₀ (b := G 0 0 * G 0 0 - G 0 2 * G 2 0) ?_ (hd.trans hd'.symm)
    intro h0; rw [h0, mul_zero] at hd; exact zero_ne_one hd
  ext i j
  fin_cases i <;> fin_cases j
  · exact e1
  · exact a1.trans b1.symm
  · exact e3
  · exact a3.trans b3.symm
  · exact e4
  · exact a4.trans b4.symm
  · exact e2
  · exact a2.trans b2.symm
  · exact a5.trans (e1.trans b5.symm)

/-- The number of pairs `(a, b)` in the unitary case is at most `(q+1)²`. -/
theorem pairs_le [Finite F] {q : ℕ} (hq : 1 < q) (κ : F) :
    Nat.card {z : F × F // z.1 ^ q * z.2 + z.2 ^ q * z.1 = 0 ∧
      z.1 ^ (q + 1) + κ * z.2 ^ (q + 1) = 1} ≤ (q + 1) ^ 2 := by
  classical
  haveI := Fintype.ofFinite F
  let R : Finset F := insert 0 (Polynomial.nthRoots (q - 1) (-1 : F)).toFinset
  let T1 : Finset (F × F) := (Polynomial.nthRoots (q + 1) (1 : F)).toFinset.image fun a ↦ (a, 0)
  let T2 : Finset (F × F) := R.biUnion fun r ↦
    (Polynomial.nthRoots (q + 1) ((r ^ (q + 1) + κ)⁻¹)).toFinset.image fun b ↦ (r * b, b)
  have hR : R.card ≤ q := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots (q - 1) (-1 : F))
    omega
  have h1 : T1.card ≤ q + 1 := Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  have h2 : T2.card ≤ q * (q + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (q + 1) fun r _ ↦ Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hR
  have hsub : ∀ z : F × F, (z.1 ^ q * z.2 + z.2 ^ q * z.1 = 0 ∧
      z.1 ^ (q + 1) + κ * z.2 ^ (q + 1) = 1) → z ∈ T1 ∪ T2 := by
    rintro ⟨a, b⟩ ⟨h3, h4⟩
    simp only at h3 h4
    rw [Finset.mem_union]
    by_cases hb : b = 0
    · left
      subst hb
      rw [zero_pow (by omega), mul_zero, add_zero] at h4
      exact Finset.mem_image.2 ⟨a, by
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact h4, rfl⟩
    · right
      have hbq : b ^ q ≠ 0 := pow_ne_zero _ hb
      have hr : a / b * b = a := div_mul_cancel₀ a hb
      set r := a / b with hrdef
      have h5 : r ^ q = -r := by
        rw [← hr, mul_pow] at h3
        have : (r ^ q + r) * (b ^ q * b) = 0 := by linear_combination h3
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hbq hb))
      refine Finset.mem_biUnion.2 ⟨r, ?_, Finset.mem_image.2 ⟨b, ?_, by rw [hr]⟩⟩
      · rw [Finset.mem_insert]
        by_cases hr0 : r = 0
        · exact .inl hr0
        · right
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
          refine mul_right_cancel₀ hr0 ?_
          rw [← pow_succ, show q - 1 + 1 = q by omega, h5]; ring
      · rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
        rw [← hr, mul_pow] at h4
        refine eq_inv_of_mul_eq_one_left ?_
        linear_combination h4
  have hinj := Nat.card_le_card_of_injective (fun z : {z : F × F // z.1 ^ q * z.2 + z.2 ^ q * z.1 = 0 ∧
      z.1 ^ (q + 1) + κ * z.2 ^ (q + 1) = 1} ↦ (⟨z.1, hsub _ z.2⟩ : ↥(T1 ∪ T2)))
    fun a b h ↦ Subtype.ext (congrArg (fun w : ↥(T1 ∪ T2) ↦ (w : F × F)) h)
  refine hinj.trans ?_
  calc Nat.card ↥(T1 ∪ T2) = (T1 ∪ T2).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ T1.card + T2.card := Finset.card_union_le _ _
    _ ≤ (q + 1) + q * (q + 1) := Nat.add_le_add h1 h2
    _ = (q + 1) ^ 2 := by ring

/-- `y₀` with `y₀^{q-1} = -1` in a field with `q²` elements, `q` odd. -/
theorem exists_neg_one [Finite F] (h2 : (2 : F) ≠ 0) {q : ℕ} (hq : 1 < q) (ho : q % 2 = 1)
    (hF : Nat.card F = q ^ 2) : ∃ y : F, y ^ (q - 1) = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, hF] at hg
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have hm : 0 < m := by omega
  have e : (2 * m + 1) ^ 2 - 1 = 2 * ((m + 1) * (2 * m)) := by
    refine Nat.sub_eq_of_eq_add ?_; ring
  rw [e] at hg
  refine ⟨((g ^ (m + 1) : Fˣ) : F), ?_⟩
  rw [Nat.add_sub_cancel, ← Units.val_pow_eq_pow_val, ← pow_mul]
  set u := g ^ ((m + 1) * (2 * m)) with hu
  have h1 : (u : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu, ← pow_mul, mul_comm _ 2, ← hg, pow_orderOf_eq_one, Units.val_one]
  refine (sq_eq_one_iff.1 h1).resolve_left fun h3 ↦ ?_
  have h4 : u = 1 := Units.ext h3
  have h5 := Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one h4)
  rw [hg] at h5
  have : 0 < (m + 1) * (2 * m) := by positivity
  omega

end

/-- An element of order 4 with a small centralizer. -/
theorem order4_gen {S H F : Type} [Group S] [Finite S] [Group H] [Finite H] [Field F] [Finite F]
    (j : H →* SpecialLinearGroup (Fin 3) F) (hj : Function.Injective j) (e : S ≃* H ⧸ center H)
    (h2 : (2 : F) ≠ 0) {q δ : ℕ} (hq : 1 < q) (ho : q % 2 = 1) (hδ3 : δ ∣ 3)
    (hcase : (Nat.card F = q ∧ δ ∣ q - 1 ∧ ∀ g, ∃ h, j h = g) ∨
      (Nat.card F = q ^ 2 ∧ δ ∣ q + 1 ∧ ∃ J : Matrix (Fin 3) (Fin 3) F,
        (∀ i k, J i k = if k = i.rev then (-1 : F) ^ (i : ℕ) else 0) ∧
        ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, j h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ q)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J))
    (hcen3 : ∀ z ∈ center H, z ^ 3 = 1) :
    ∃ w : S, orderOf w = 4 ∧ Nat.card (centralizer {w}) * δ ≤ (q + 1) ^ 2 := by
  classical
  have hδ0 : 0 < δ := Nat.pos_of_dvd_of_pos hδ3 (by norm_num)
  let π := QuotientGroup.mk' (center H)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : ∀ z : H, π z = 1 ↔ z ∈ center H := fun z ↦ QuotientGroup.eq_one_iff z
  have coe_mul : ∀ a b : H, ((j (a * b) : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      (j a : Matrix (Fin 3) (Fin 3) F) * (j b : Matrix (Fin 3) (Fin 3) F) := fun a b ↦ by
    rw [map_mul]; rfl
  have coe_one : ((j 1 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [map_one]; rfl
  have coe_inj : ∀ a b : H, (j a : Matrix (Fin 3) (Fin 3) F) = j b → a = b := fun a b h ↦
    hj (Subtype.ext h)
  -- the unitary condition for `J`
  have hun : ∀ J G : Matrix (Fin 3) (Fin 3) F,
      (∀ i k, J i k = if k = i.rev then (-1 : F) ^ (i : ℕ) else 0) →
      ∀ i k, ((G.map (· ^ q)).transpose * J * G) i k =
        G 0 i ^ q * G 2 k - G 1 i ^ q * G 1 k + G 2 i ^ q * G 0 k := by
    intro J G hJ i k
    have r0 : (Fin.rev (0 : Fin 3)) = 2 := by decide
    have r1 : (Fin.rev (1 : Fin 3)) = 1 := by decide
    have r2 : (Fin.rev (2 : Fin 3)) = 0 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply, hJ, r0,
      r1, r2]
    simp
    ring
  -- `x₀, y₀` and the element `h₀`
  obtain ⟨x₀, y₀, hxy, h₀, hh₀, hcount⟩ : ∃ x₀ y₀ : F, x₀ * y₀ = -1 ∧ ∃ h₀ : H,
      (j h₀ : Matrix (Fin 3) (Fin 3) F) = W4 x₀ y₀ ∧
      Nat.card (centralizer {h₀}) ≤ (q + 1) ^ 2 := by
    have inj : ∀ (x₀ y₀ : F), x₀ * y₀ = -1 → ∀ h₀ : H,
        (j h₀ : Matrix (Fin 3) (Fin 3) F) = W4 x₀ y₀ →
        (∀ g : centralizer {h₀}, (j g.1 : Matrix (Fin 3) (Fin 3) F) * W4 x₀ y₀ =
          W4 x₀ y₀ * (j g.1 : Matrix (Fin 3) (Fin 3) F)) ∧
        Function.Injective fun g : centralizer {h₀} ↦
          (((j g.1 : Matrix (Fin 3) (Fin 3) F) 0 0, (j g.1 : Matrix (Fin 3) (Fin 3) F) 2 0) : F × F) := by
      intro x₀ y₀ hxy h₀ hh₀
      have hc : ∀ g : centralizer {h₀}, (j g.1 : Matrix (Fin 3) (Fin 3) F) * W4 x₀ y₀ =
          W4 x₀ y₀ * (j g.1 : Matrix (Fin 3) (Fin 3) F) := fun g ↦ by
        rw [← hh₀, ← coe_mul, ← coe_mul, mem_centralizer_singleton_iff.1 g.2]
      refine ⟨hc, fun g g' h ↦ ?_⟩
      have h3 := Prod.ext_iff.1 h
      exact Subtype.ext (coe_inj _ _ (W4_inj h2 hxy (hc g) (hc g') (j g.1).2 (j g'.1).2 h3.1 h3.2))
    rcases hcase with ⟨hF, -, hall⟩ | ⟨hF, -, J, hJ, hall⟩
    · refine ⟨1, -1, by ring, ?_⟩
      obtain ⟨h₀, hh₀⟩ := hall ⟨W4 1 (-1), W4_det (by ring)⟩
      have hh₀' : (j h₀ : Matrix (Fin 3) (Fin 3) F) = W4 1 (-1) := by rw [hh₀]
      refine ⟨h₀, hh₀', ?_⟩
      refine (Nat.card_le_card_of_injective _ (inj 1 (-1) (by ring) h₀ hh₀').2).trans ?_
      rw [Nat.card_prod, hF]; nlinarith
    · obtain ⟨y₀, hy⟩ := exists_neg_one h2 hq ho hF
      have hy0 : y₀ ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at hy
        exact one_ne_zero (neg_eq_zero.1 hy.symm)
      have hyq : y₀ ^ q = -y₀ := by
        have : y₀ ^ q = y₀ ^ (q - 1) * y₀ := by rw [← pow_succ]; congr 1; omega
        rw [this, hy]; ring
      have hxy : -y₀⁻¹ * y₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hy0]
      have hq0 : q ≠ 0 := by omega
      refine ⟨-y₀⁻¹, y₀, hxy, ?_⟩
      have hodd : Odd q := Nat.odd_iff.2 ho
      have hxq : (-y₀⁻¹) ^ q = y₀⁻¹ := by
        rw [hodd.neg_pow, inv_pow, hyq, inv_neg, neg_neg]
      obtain ⟨h₀, hh₀⟩ := (hall ⟨W4 (-y₀⁻¹) y₀, W4_det hxy⟩).2 (by
        change ((W4 (-y₀⁻¹) y₀).map (· ^ q)).transpose * J * W4 (-y₀⁻¹) y₀ = J
        ext i k
        rw [hun J _ hJ, hJ]
        fin_cases i <;> fin_cases k <;> simp [W4, hyq, hxq, hq0, hy0, Fin.ext_iff])
      have hh₀' : (j h₀ : Matrix (Fin 3) (Fin 3) F) = W4 (-y₀⁻¹) y₀ := by rw [hh₀]
      refine ⟨h₀, hh₀', ?_⟩
      obtain ⟨i1, i2⟩ := inj _ _ hxy h₀ hh₀'
      refine le_trans ?_ (pairs_le hq (-y₀⁻¹ * y₀⁻¹))
      refine Nat.card_le_card_of_injective (fun g : centralizer {h₀} ↦
        (⟨((j g.1 : Matrix (Fin 3) (Fin 3) F) 0 0, (j g.1 : Matrix (Fin 3) (Fin 3) F) 2 0), ?_⟩ :
          {z : F × F // z.1 ^ q * z.2 + z.2 ^ q * z.1 = 0 ∧
            z.1 ^ (q + 1) + -y₀⁻¹ * y₀⁻¹ * z.2 ^ (q + 1) = 1})) fun g g' h ↦ i2 (congrArg Subtype.val h)
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := W4_comm h2 hxy (i1 g)
      have hu := (hall (j g.1)).1 ⟨g.1, rfl⟩
      have u00 := congrFun (congrFun hu 0) 0
      have u02 := congrFun (congrFun hu 0) 2
      rw [hun J _ hJ, hJ] at u00 u02
      rw [a3, zero_pow hq0] at u00 u02
      rw [a5] at u02
      have a7 : (j g.1 : Matrix (Fin 3) (Fin 3) F) 0 2 =
          -y₀⁻¹ * y₀⁻¹ * (j g.1 : Matrix (Fin 3) (Fin 3) F) 2 0 := by
        refine mul_left_cancel₀ hy0 ?_
        rw [a6]; field_simp
      rw [a7] at u02
      simp [Fin.ext_iff] at u00 u02
      constructor
      · simp only; linear_combination u00
      · simp only [pow_succ]; linear_combination u02
  -- the order of `h₀`
  have hW2 : (j (h₀ * h₀) : Matrix (Fin 3) (Fin 3) F) = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
    rw [coe_mul, hh₀, W4_sq hxy]
  have h4 : h₀ ^ 4 = 1 := by
    refine coe_inj _ _ ?_
    rw [show h₀ ^ 4 = (h₀ * h₀) * (h₀ * h₀) by
      rw [show 4 = 2 + 2 from rfl, pow_add, pow_two], coe_mul, hW2, coe_one]
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hne : h₀ ^ 2 ∉ center H := by
    intro hc
    have h5 := hcen3 _ hc
    have h6 : h₀ ^ 2 = 1 := by
      calc h₀ ^ 2 = (h₀ ^ 2) ^ 3 * (h₀ ^ 4)⁻¹ := by group
        _ = 1 := by rw [h5, h4]; group
    have h7 := congrArg (fun h : H ↦ (j h : Matrix (Fin 3) (Fin 3) F) 0 0) h6
    simp only [pow_two] at h7
    rw [hW2, coe_one] at h7
    simp at h7
    exact h2 (by linear_combination -h7)
  have hzc : ∀ z ∈ center H, z ^ 4 = 1 → z = 1 := fun z hz h ↦ by
    calc z = z ^ 4 * (z ^ 3)⁻¹ := by group
      _ = 1 := by rw [h, hcen3 z hz]; group
  let φ : H →* S := (e.symm : H ⧸ center H →* S).comp π
  have hφ : ∀ z, φ z = 1 ↔ z ∈ center H := fun z ↦ by
    rw [← hker]; exact MulEquiv.map_eq_one_iff e.symm
  have hφs : Function.Surjective φ := e.symm.surjective.comp hπ
  refine ⟨φ h₀, ?_, ?_⟩
  · refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, ← map_pow, hφ]; exact hne
    · rw [← map_pow]; norm_num [h4]
  · -- `|C_S(w)| |Z(H)| ≤ |C_H(h₀)|`, `δ ≤ |Z(H)|`
    have hZ : δ ≤ Nat.card (center H) := by
      have hFδ : δ ∣ Nat.card Fˣ := by
        rw [Nat.card_units]
        rcases hcase with ⟨hF, hd, -⟩ | ⟨hF, hd, -⟩
        · rw [hF]; exact hd
        · rw [hF]
          exact hd.trans ⟨q - 1, by simpa using Nat.sq_sub_sq q 1⟩
      have h5 : Nat.card (powMonoidHom δ : Fˣ →* Fˣ).ker = δ := by
        rw [IsCyclic.card_powMonoidHom_ker]; exact Nat.gcd_eq_right hFδ
      have h6 : ∀ ζ : (powMonoidHom δ : Fˣ →* Fˣ).ker, ∃ z : H,
          (j z : Matrix (Fin 3) (Fin 3) F) = ((ζ : Fˣ) : F) • 1 := by
        intro ζ
        have hζ : (((ζ : Fˣ) : F)) ^ δ = 1 := by
          have := congrArg Units.val (MonoidHom.mem_ker.1 ζ.2); simpa using this
        have hdet : (((ζ : Fˣ) : F) • (1 : Matrix (Fin 3) (Fin 3) F)).det = 1 := by
          obtain ⟨m, hm⟩ := hδ3
          rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hm, pow_mul, hζ, one_pow]
        rcases hcase with ⟨-, -, hall⟩ | ⟨-, hd, J, hJ, hall⟩
        · obtain ⟨z, hz⟩ := hall ⟨_, hdet⟩
          exact ⟨z, by rw [hz]⟩
        · obtain ⟨z, hz⟩ := (hall ⟨_, hdet⟩).2 (by
            change (((((ζ : Fˣ) : F) • (1 : Matrix (Fin 3) (Fin 3) F))).map (· ^ q)).transpose * J *
              (((ζ : Fˣ) : F) • (1 : Matrix (Fin 3) (Fin 3) F)) = J
            have hζq : ((ζ : Fˣ) : F) ^ q * ((ζ : Fˣ) : F) = 1 := by
              obtain ⟨m, hm⟩ := hd
              rw [← pow_succ, hm, pow_mul, hζ, one_pow]
            have h8 : ((((ζ : Fˣ) : F) • (1 : Matrix (Fin 3) (Fin 3) F)).map (· ^ q)).transpose =
                ((ζ : Fˣ) : F) ^ q • (1 : Matrix (Fin 3) (Fin 3) F) := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [Matrix.smul_apply]
              · have h9 : q ≠ 0 := by omega
                simp [Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), h9]
            rw [h8, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, hζq,
              one_smul])
          exact ⟨z, by rw [hz]⟩
      choose z hz using h6
      have hzcen : ∀ ζ, z ζ ∈ center H := fun ζ ↦ by
        rw [mem_center_iff]
        intro g
        refine coe_inj _ _ ?_
        rw [coe_mul, coe_mul, hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      calc δ = Nat.card (powMonoidHom δ : Fˣ →* Fˣ).ker := h5.symm
        _ ≤ _ := Nat.card_le_card_of_injective (fun ζ ↦ (⟨z ζ, hzcen ζ⟩ : center H)) fun ζ ζ' h ↦ by
          have h7 : z ζ = z ζ' := congrArg Subtype.val h
          have h8 := congrArg (fun h : H ↦ (j h : Matrix (Fin 3) (Fin 3) F) 0 0) h7
          simp only [hz] at h8
          simp at h8
          exact Subtype.ext (Units.ext h8)
    refine le_trans ?_ hcount
    let ψ : centralizer {h₀} →* S := φ.comp (centralizer {h₀}).subtype
    have h5 : Nat.card ψ.ker * Nat.card ψ.range = Nat.card (centralizer {h₀}) := by
      rw [← Subgroup.index_ker]; exact Subgroup.card_mul_index _
    have h6 : Nat.card (center H) ≤ Nat.card ψ.ker := by
      have hc : ∀ z : center H, z.1 ∈ centralizer {h₀} := fun z ↦
        mem_centralizer_singleton_iff.2 (mem_center_iff.1 z.2 h₀).symm
      exact Nat.card_le_card_of_injective (fun z ↦ (⟨⟨z.1, hc z⟩, (hφ _).2 z.2⟩ : ψ.ker))
        fun a b h ↦ Subtype.ext (congrArg (fun y : ψ.ker ↦ ((y : centralizer {h₀}) : H)) h)
    have h7 : centralizer {φ h₀} ≤ ψ.range := by
      intro s hs
      obtain ⟨g, rfl⟩ := hφs s
      rw [mem_centralizer_singleton_iff] at hs
      replace hs : φ (g * h₀) = φ (h₀ * g) := by rw [map_mul, map_mul]; exact hs
      set z := g * h₀ * g⁻¹ * h₀⁻¹ with hz
      have hzC : z ∈ center H := by
        rw [← hφ, hz, map_mul, map_mul, hs, map_mul, map_inv, map_inv]; group
      have h8 : g * h₀ * g⁻¹ = z * h₀ := by rw [hz]; group
      have h9 : z ^ 4 = 1 := by
        have h10 : (g * h₀ * g⁻¹) ^ 4 = 1 := by rw [conj_pow, h4, mul_one, mul_inv_cancel]
        rw [h8, (show Commute z h₀ from (mem_center_iff.1 hzC h₀).symm).mul_pow, h4, mul_one] at h10
        exact h10
      rw [hzc z hzC h9, one_mul] at h8
      exact ⟨⟨g, mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 h8)⟩, rfl⟩
    calc Nat.card (centralizer {φ h₀}) * δ ≤ Nat.card ψ.range * Nat.card ψ.ker :=
          Nat.mul_le_mul (Subgroup.card_le_of_le h7) (hZ.trans h6)
      _ = _ := by rw [mul_comm]; exact h5

open TauCeti in
/-- `III_Link_twistedA` with the form `J` that TauCeti uses. -/
theorem link_tA {d : ValidLieTypeIndex} {n : ℕ} {q : PrimePower} (h : d.val = .twistedA n q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      (H : Subgroup (Matrix.SpecialLinearGroup (Fin (n + 1)) F)), Nat.card F = q.card ^ 2 ∧
      IsUnit J.det ∧ (∀ i k, J i k = if k = i.rev then (-1 : F) ^ (i : ℕ) else 0) ∧
      (∀ g, g ∈ H ↔ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).map (· ^ q.card)).transpose * J *
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = J) ∧
      Nonempty (d.Group ≃* H ⧸ center H) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  set d := (TypeALieIndex.ofTwistedA n q hv).val with hd
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  refine ⟨GaloisField d.characteristic (d.fieldExponent * 2), inferInstance, inferInstance,
    (typeAGraphConjugator n (GaloisField d.characteristic (d.fieldExponent * 2))).val,
    (typeAGraphConjugator n (GaloisField d.characteristic (d.fieldExponent * 2))).val
      |>.specialIsometryGroup (iterateFrobenius _ d.characteristic d.fieldExponent),
      ?_, ?_, ?_, ?_, ?_⟩
  · rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq]
  · exact Matrix.isUnits_det_units _
  · exact fun i k ↦ typeAGraphConjugator_apply n i k
  · intro g
    rw [Matrix.mem_specialIsometryGroup_iff, ← hq]
    rfl
  · refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
    exact quotient_center_congr
      (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup n)
      ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup n q hv).symm⟩

/-- An element of order 4 in `S` with `|C_S(w)| < 3c`. -/
theorem order4 {d : ValidLieTypeIndex} (hd : InT1 d.val) (hab : ∃ a b : d.Group, a * b ≠ b * a)
    {t : ℕ} {x : d.Group} (ht : IsU1 d.val t) (hx : orderOf x = t) :
    ∃ w : d.Group, orderOf w = 4 ∧ Nat.card (centralizer {w}) < 3 * t1C d.val := by
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨b0, -⟩ := ordBase_abs h
  have hq3 := three_le_card hq
  have ht1 := ((t1_1 d.val hd).2.2.1 t ht).1
  have hto := ((isU1_iff h t).1 ht).2
  have ht3 : t ≠ 3 := by have := ht.1.two_le; omega
  have hp := q.prime_p
  haveI := Fact.mk hp
  set δ := Nat.gcd 3 (ordBase d.val - 1).natAbs with hδ
  have hδ0 : 0 < δ := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have two : ∀ (F : Type) [Field F] [Finite F] (k : ℕ), Nat.card F = q.p ^ k → (2 : F) ≠ 0 := by
    intro F _ _ k hF h2
    haveI := charP_of_card hp hF
    have h3 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((CharP.cast_eq_zero_iff F q.p 2).1 h3))
  have main : ∃ w : d.Group, orderOf w = 4 ∧ Nat.card (centralizer {w}) * δ ≤ (q.card + 1) ^ 2 := by
    have hδ3 : δ ∣ 3 := Nat.gcd_dvd_left _ _
    have hδA : δ ∣ (ordBase d.val - 1).natAbs := Nat.gcd_dvd_right _ _
    have hq1 : 1 < q.card := by omega
    rcases h with h | h
    · have hb : ordBase d.val = q.card := by rw [h]; rfl
      obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A d 2 q h
      have hF' : Nat.card F = q.p ^ q.exponent := by rw [hF, q.card_def]
      obtain ⟨hc, -⟩ := torus_gen (MonoidHom.id (SpecialLinearGroup (Fin 3) F))
        Function.injective_id e hp q.exponent_pos.ne'
        (.inl ⟨by rw [hb, ← q.card_def], hF', fun g ↦ ⟨g, rfl⟩⟩) hab ht.1 ht3 hto hx
      refine order4_gen (MonoidHom.id (SpecialLinearGroup (Fin 3) F)) Function.injective_id e
        (two F _ hF') hq1 (odd_card hq) hδ3 (.inl ⟨hF, ?_, fun g ↦ ⟨g, rfl⟩⟩) hc
      have : (ordBase d.val - 1).natAbs = q.card - 1 := by rw [hb]; omega
      rwa [this] at hδA
    · have hb : ordBase d.val = -q.card := by rw [h]; rfl
      obtain ⟨F, i1, i2, J, H, hF, hJd, hJ, hH, ⟨e⟩⟩ := link_tA h
      have hF' : Nat.card F = (q.p ^ q.exponent) ^ 2 := by rw [hF, q.card_def]
      have hmem : ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, H.subtype h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ q.card)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J := fun g ↦ by
        rw [← hH]; exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun h ↦ ⟨⟨g, h⟩, rfl⟩⟩
      obtain ⟨hc, -⟩ := torus_gen H.subtype H.subtype_injective e hp q.exponent_pos.ne'
        (.inr ⟨by rw [hb, ← q.card_def], hF', J, hJd, by rw [← q.card_def]; exact hmem⟩) hab ht.1 ht3
        hto hx
      refine order4_gen H.subtype H.subtype_injective e (two F (q.exponent * 2) (by rw [hF', pow_mul]))
        hq1 (odd_card hq) hδ3 (.inr ⟨hF, ?_, J, hJ, hmem⟩) hc
      have : (ordBase d.val - 1).natAbs = q.card + 1 := by rw [hb]; omega
      rwa [this] at hδA
  obtain ⟨w, hw, h1⟩ := main
  refine ⟨w, hw, ?_⟩
  have h2 := qc_mul (ordBase d.val)
  have h3 := (trinom_bounds b0).2
  rw [t1C_eq h]
  refine Nat.lt_of_mul_lt_mul_right (a := δ) (h1.trans_lt ?_)
  rw [mul_assoc, h2]
  nlinarith

theorem t1_3 (hA : III_centralizers_A) : T1_3 := by
  classical
  intro hO hS d hd
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  obtain ⟨-, c2, c3, c4⟩ := t1_1 d.val hd
  obtain ⟨-, -, hcount⟩ := t1_2 hA hO hS d hd
  obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd (by omega : t1C d.val ≠ 1)
  haveI := Fact.mk ht
  have h1 : t ∣ Nat.card d.Group := by
    rw [hO d]; exact htc.trans ((t1_order d.val hd).1 ▸ dvd_mul_left _ _)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' t h1
  obtain ⟨w, hw, hwc⟩ := order4 hd hNS.2.2 ((c2 t ht).1 htc) hx
  set n := Nat.card d.Group with hn
  set c := t1C d.val with hc
  -- the class of `w`
  have hcl : Nat.card (MulAction.orbit (ConjAct d.Group) w) * Nat.card (centralizer {w}) = n := by
    have h2 : (MulAction.stabilizer (ConjAct d.Group) w).index =
        Nat.card (MulAction.orbit (ConjAct d.Group) w) := MulAction.index_stabilizer _ _
    have h3 : Nat.card (MulAction.stabilizer (ConjAct d.Group) w) = Nat.card (centralizer {w}) := by
      refine Nat.card_congr ⟨fun g ↦ ⟨ConjAct.ofConjAct g.1, ?_⟩, fun g ↦ ⟨ConjAct.toConjAct g.1, ?_⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      · have := g.2
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at this
        rw [mem_centralizer_singleton_iff]; exact mul_inv_eq_iff_eq_mul.1 this
      · rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
        exact mul_inv_eq_iff_eq_mul.2 (mem_centralizer_singleton_iff.1 g.2)
    rw [← h2, ← h3, mul_comm, Subgroup.card_mul_index]; rfl
  -- `π`-elements and the class of `w`
  have hsub : piCount d.Group {t | IsU1 d.val t} + Nat.card (MulAction.orbit (ConjAct d.Group) w) ≤
      Nat.card {y : d.Group // (orderOf y).Coprime 3} := by
    have hA3 : ∀ y : d.Group, IsPiElt {t | IsU1 d.val t} y → (orderOf y).Coprime 3 := by
      intro y hy
      rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      intro h3
      have := (c3 3 (hy 3 Nat.prime_three h3)).1
      omega
    have hB : ∀ y ∈ MulAction.orbit (ConjAct d.Group) w, orderOf y = 4 := by
      rintro _ ⟨g, rfl⟩
      change orderOf (g • w) = 4
      rw [ConjAct.smul_def, orderOf_conj', hw]
    rw [piCount, ← Nat.card_sum]
    let f : {x : d.Group // x ≠ 1 ∧ IsPiElt {t | IsU1 d.val t} x} ⊕
        (MulAction.orbit (ConjAct d.Group) w) → {y : d.Group // (orderOf y).Coprime 3} :=
      Sum.elim (fun y ↦ ⟨y.1, hA3 _ y.2.2⟩) (fun y ↦ ⟨y.1, by rw [hB _ y.2]; norm_num⟩)
    refine Nat.card_le_card_of_injective f ?_
    have hdis : ∀ (a : {x : d.Group // x ≠ 1 ∧ IsPiElt {t | IsU1 d.val t} x})
        (b : MulAction.orbit (ConjAct d.Group) w), a.1 ≠ b.1 := by
      intro a b hab
      have h3 := hB _ b.2
      rw [← hab] at h3
      have := (c3 2 (a.2.2 2 Nat.prime_two (h3 ▸ (by norm_num)))).1
      omega
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext
        (congrArg (fun y : {y : d.Group // (orderOf y).Coprime 3} ↦ (y : d.Group)) hab))
    · exact absurd (congrArg Subtype.val hab) (hdis a b)
    · exact absurd (congrArg Subtype.val hab).symm (hdis b a)
    · exact congrArg Sum.inr (Subtype.ext
        (congrArg (fun y : {y : d.Group // (orderOf y).Coprime 3} ↦ (y : d.Group)) hab))
  set A := piCount d.Group {t | IsU1 d.val t}
  set O := Nat.card (MulAction.orbit (ConjAct d.Group) w)
  have hn0 : 0 < n := Nat.card_pos
  have hO0 : 0 < O := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hcl; omega
  have h5 : n < O * (3 * c) := by
    rw [← hcl]; exact Nat.mul_lt_mul_of_pos_left hwc hO0
  have h6 : n * c < 3 * (A + O) * c := by
    calc n * c = n * (c - 1) + n := by
          obtain ⟨m, hm⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel]; ring
      _ = A * (3 * c) + n := by rw [hcount]
      _ < A * (3 * c) + O * (3 * c) := by omega
      _ = _ := by ring
  have h7 := Nat.lt_of_mul_lt_mul_right h6
  omega

end Kourovka.Blueprint.TD
