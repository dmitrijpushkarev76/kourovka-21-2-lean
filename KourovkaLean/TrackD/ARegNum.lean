import KourovkaLean.TrackD.ATor

/-!
# TEXT A, 3.2 and 3.3: elements of `Sp(4,q)` with small centralizers

`twM D = (0, -1; 1, D)`, `D` symmetric. For `D = diag(α, β)` with `α² ≠ 4 ≠ β²`, `α ≠ β`, the
centralizer in `Sp(4,q)` has at most `(q+2)²` elements; for `D = 2 + N`, `N ≠ 0 = N²` (in another
symplectic basis), it has at most `2q²`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix

section
variable {F : Type} [Field F]

local notation "M2" => Matrix (Fin 2) (Fin 2) F

/-- The companion matrix of `T² - DT + 1`. -/
def twM (D : Matrix (Fin 2) (Fin 2) F) : M4 F := fromBlocks 0 (-1) 1 D

/-- The matrices commuting with `twM D`. -/
theorem comm_twM {D A B C E : M2} (h : fromBlocks A B C E * twM D = twM D * fromBlocks A B C E) :
    C = -B ∧ A = E + D * B ∧ B * D = D * B ∧ E * D = D * E := by
  rw [twM, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  simp only [mul_zero, mul_one, zero_add, mul_neg, zero_mul, one_mul, neg_mul] at h1 h2 h3 h4
  have e1 : C = -B := by rw [h1, neg_neg]
  subst e1
  have e2 : A = E + D * B := by rw [h3]; simp
  have e3 : A = E + B * D := by
    have : -A + B * D = -E := h2
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]; abel
  have e4 : B * D = D * B := by
    have := e2.symm.trans e3
    exact (add_left_cancel this).symm
  refine ⟨rfl, e2, e4, ?_⟩
  have : - -B + E * D = B + D * E := h4
  rw [neg_neg] at this
  exact add_left_cancel this

/-- The conic `e² + δeb + b² = 1`. -/
def Conic (F : Type) [Field F] (d : F) : Type :=
  {v : F × F // v.1 ^ 2 + d * v.1 * v.2 + v.2 ^ 2 = 1}

instance [Finite F] (d : F) : Finite (Conic F d) := Subtype.finite

/-- At most `q + 2` points: the lines through `(1, 0)`. -/
theorem card_conic [Finite F] {d : F} (hd : d ^ 2 ≠ 4) : Nat.card (Conic F d) ≤ Nat.card F + 2 := by
  classical
  let f : Conic F d → Option (Option F) := fun v ↦
    if v.1.2 = 0 then (if v.1.1 = 1 then none else some none) else some (some ((v.1.1 - 1) / v.1.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨e, b⟩, h⟩ ⟨⟨e', b'⟩, h'⟩ hff
    dsimp only at h h'
    simp only [f] at hff
    by_cases hb : b = 0 <;> by_cases hb' : b' = 0
    · subst hb; subst hb'
      have h1 : (e - 1) * (e + 1) = 0 := by linear_combination h
      have h1' : (e' - 1) * (e' + 1) = 0 := by linear_combination h'
      rcases mul_eq_zero.1 h1 with h2 | h2 <;> rcases mul_eq_zero.1 h1' with h2' | h2'
      · have : e = e' := by linear_combination h2 - h2'
        subst this; rfl
      · by_cases h3 : e' = 1
        · have : e = e' := by linear_combination h2 - h3
          subst this; rfl
        · have h4 : e = 1 := by linear_combination h2
          simp [h3, h4] at hff
      · by_cases h3 : e = 1
        · have : e = e' := by linear_combination h3 - h2'
          subst this; rfl
        · have h4 : e' = 1 := by linear_combination h2'
          simp [h3, h4] at hff
      · have : e = e' := by linear_combination h2 - h2'
        subst this; rfl
    · exfalso; simp only [hb, hb', if_true, if_false] at hff
      split_ifs at hff <;> simp at hff
    · exfalso; simp only [hb, hb', if_true, if_false] at hff
      split_ifs at hff <;> simp at hff
    · simp only [hb, hb', if_false, Option.some.injEq] at hff
      set l := (e - 1) / b with hl
      have e1 : e = 1 + l * b := by rw [hl]; field_simp; ring
      have e2 : e' = 1 + l * b' := by rw [hff]; field_simp; ring
      have h1 : b * ((2 * l + d) + b * (l ^ 2 + d * l + 1)) = 0 := by rw [e1] at h; linear_combination h
      have h2 : b' * ((2 * l + d) + b' * (l ^ 2 + d * l + 1)) = 0 := by rw [e2] at h'; linear_combination h'
      have h3 := (mul_eq_zero.1 h1).resolve_left hb
      have h4 := (mul_eq_zero.1 h2).resolve_left hb'
      have h5 : (b - b') * (l ^ 2 + d * l + 1) = 0 := by linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h6 | h6
      · have h7 : b = b' := by linear_combination h6
        subst h7
        have h8 : e = e' := e1.trans e2.symm
        subst h8; rfl
      · exfalso
        have h7 : 2 * l + d = 0 := by rw [h6, mul_zero, add_zero] at h3; exact h3
        have h8 : d = -2 * l := by linear_combination h7
        rw [h8] at h6 hd
        exact hd (by linear_combination -4 * h6)
  have h1 := Nat.card_le_card_of_injective f hf
  haveI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card (α := Option (Option F)), Fintype.card_option, Fintype.card_option,
    ← Nat.card_eq_fintype_card] at h1
  exact h1

/-! ### `D` diagonal -/

/-- `diag(α, β)`. -/
def dg (a b : F) : Matrix (Fin 2) (Fin 2) F := !![a, 0; 0, b]

theorem twM_dg_mem (a b : F) : twM (dg a b) ∈ symplecticGroup (Fin 2) F := by
  rw [twM, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  have : (dg a b).transpose = dg a b := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp

def tw (a b : F) : Sp4 F := ⟨twM (dg a b), twM_dg_mem a b⟩

/-- Entries of the elements commuting with `tw α β`. -/
theorem comm_tw {a b : F} (hab : a ≠ b) {g : M4 F} (h : g * twM (dg a b) = twM (dg a b) * g) :
    ∃ e₀ e₁ b₀ b₁ : F, g = fromBlocks !![e₀ + a * b₀, 0; 0, e₁ + b * b₁] !![b₀, 0; 0, b₁]
      (-!![b₀, 0; 0, b₁]) !![e₀, 0; 0, e₁] := by
  obtain ⟨A, B, C, E, rfl⟩ : ∃ A B C E, g = fromBlocks A B C E :=
    ⟨_, _, _, _, (fromBlocks_toBlocks g).symm⟩
  obtain ⟨h1, h2, h3, h4⟩ := comm_twM h
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have diag : ∀ X : M2, X * dg a b = dg a b * X → X = !![X 0 0, 0; 0, X 1 1] := by
    intro X hX
    have x01 := congrFun (congrFun hX 0) 1
    have x10 := congrFun (congrFun hX 1) 0
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two] at x01 x10
    have y01 : X 0 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (a - b) * X 0 1 = 0)).resolve_left hab'
      linear_combination -x01
    have y10 : X 1 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (a - b) * X 1 0 = 0)).resolve_left hab'
      linear_combination x10
    ext i j; fin_cases i <;> fin_cases j <;> simp [y01, y10]
  have hB := diag B h3
  have hE := diag E h4
  refine ⟨E 0 0, E 1 1, B 0 0, B 1 1, ?_⟩
  rw [h1, h2, ← hB, ← hE]
  congr 1
  rw [hB, hE]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

theorem card_cent_tw [Finite F] {a b : F} (hab : a ≠ b) (ha : a ^ 2 ≠ 4) (hb : b ^ 2 ≠ 4) :
    Nat.card (centralizer {tw a b}) ≤ (Nat.card F + 2) ^ 2 := by
  have key : ∀ g : centralizer {tw a b}, ∃ v : Conic F a × Conic F b,
      ((g : Sp4 F) : M4 F) = fromBlocks !![v.1.1.1 + a * v.1.1.2, 0; 0, v.2.1.1 + b * v.2.1.2]
        !![v.1.1.2, 0; 0, v.2.1.2] (-!![v.1.1.2, 0; 0, v.2.1.2]) !![v.1.1.1, 0; 0, v.2.1.1] := by
    intro g
    obtain ⟨e₀, e₁, b₀, b₁, he⟩ := comm_tw hab (g := ((g : Sp4 F) : M4 F))
      (congrArg Subtype.val (mem_centralizer_singleton_iff.1 g.2))
    have h1 := (g : Sp4 F).2
    rw [he, SymplecticGroup.fromBlocks_mem_iff] at h1
    have h2 := h1.2.2
    have x0 := congrFun (congrFun h2 0) 0
    have x1 := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply] at x0 x1
    exact ⟨⟨⟨(e₀, b₀), by dsimp only; linear_combination x0⟩,
      ⟨(e₁, b₁), by dsimp only; linear_combination x1⟩⟩, he⟩
  choose v hv using key
  have hinj : Function.Injective v := fun g g' h ↦
    Subtype.ext (Subtype.ext (by rw [hv, hv, h]))
  refine (Nat.card_le_card_of_injective v hinj).trans ?_
  rw [Nat.card_prod, pow_two]
  exact Nat.mul_le_mul (card_conic ha) (card_conic hb)

theorem trace_tw (a b : F) : (twM (dg a b)).trace = a + b := by
  simp [twM, dg, Matrix.trace, Fin.sum_univ_two, fromBlocks]

theorem trace_tw_sq (a b : F) : (twM (dg a b) * twM (dg a b)).trace = a ^ 2 + b ^ 2 - 4 := by
  rw [twM, fromBlocks_multiply]
  simp [dg, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- Matrices commuting with `tw α β` are not nilpotent of square zero. -/
theorem no_nil {a b : F} (hab : a ≠ b) (ha : a ^ 2 ≠ 4) (hb : b ^ 2 ≠ 4) {n : M4 F}
    (h : n * twM (dg a b) = twM (dg a b) * n) (h2 : n * n = 0) : n = 0 := by
  obtain ⟨e₀, e₁, b₀, b₁, rfl⟩ := comm_tw hab h
  have key : ∀ d e x : F, d ^ 2 ≠ 4 → (e + d * x) * (e + d * x) - x * x = 0 →
      x * e + (e + d * x) * x = 0 → e * e - x * x = 0 → x = 0 ∧ e = 0 := by
    intro d e x hd h1 h2 h3
    have hx : x = 0 := by
      by_contra hx
      have h4 : 2 * e + d * x = 0 := (mul_eq_zero.1 (by linear_combination h2 :
        x * (2 * e + d * x) = 0)).resolve_left hx
      have h5 : x ^ 2 * (d ^ 2 - 4) = 0 := by linear_combination (d * x - 2 * e) * h4 + 4 * h3
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact hx (pow_eq_zero_iff two_ne_zero |>.1 h6)
      · exact hd (by linear_combination h6)
    subst hx
    refine ⟨rfl, ?_⟩
    have : e ^ 2 = 0 := by linear_combination h3
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rw [fromBlocks_multiply] at h2
  rw [← fromBlocks_zero] at h2
  obtain ⟨x1, x2, -, x4⟩ := fromBlocks_inj.1 h2
  have a0 := congrFun (congrFun x1 0) 0
  have a1 := congrFun (congrFun x1 1) 1
  have c0 := congrFun (congrFun x2 0) 0
  have c1 := congrFun (congrFun x2 1) 1
  have d0 := congrFun (congrFun x4 0) 0
  have d1 := congrFun (congrFun x4 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 c0 c1 d0 d1
  obtain ⟨rfl, rfl⟩ := key a e₀ b₀ ha (by linear_combination a0) (by linear_combination c0)
    (by linear_combination d0)
  obtain ⟨rfl, rfl⟩ := key b e₁ b₁ hb (by linear_combination a1) (by linear_combination c1)
    (by linear_combination d1)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

end

end Kourovka.Blueprint.TD
