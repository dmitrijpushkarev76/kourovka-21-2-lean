import KourovkaLean.TrackD.ARegNum

/-!
# TEXT A, 3.2: a regular unipotent element of `Sp(4,q)`

The source counts all `q^8` unipotent elements by Steinberg's theorem. One class is enough: the
centralizer of a regular unipotent element in `PSp(4,q)` has at most `q²` elements.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix

section
variable {F : Type} [Field F]

local notation "M2" => Matrix (Fin 2) (Fin 2) F

/-- The exchange of the two basis vectors. -/
def sw (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

/-- `2 + N`. -/
def dN (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F := !![2, 1; 0, 2]

def uniM (F : Type) [Field F] : M4 F := fromBlocks 0 (-sw F) (sw F) (dN F)

theorem sw_sq : sw F * sw F = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sw, Matrix.mul_apply, Fin.sum_univ_two]

theorem uniM_mem : uniM F ∈ symplecticGroup (Fin 2) F := by
  rw [uniM, SymplecticGroup.fromBlocks_mem_iff]
  have h1 : (sw F).transpose = sw F := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨by simp, ?_, ?_⟩
  · rw [transpose_neg, h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sw, dN, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h1]; simp [sw_sq]

def uni (F : Type) [Field F] : Sp4 F := ⟨uniM F, uniM_mem⟩

/-- `P u P = (0, -1; 1, 2 + N)`, `P = P⁻¹`. -/
def pM (F : Type) [Field F] : M4 F := fromBlocks (sw F) 0 0 1

theorem pM_sq : pM F * pM F = 1 := by
  rw [pM, fromBlocks_multiply]; simp [sw_sq]

theorem pM_conj : pM F * uniM F * pM F = twM (dN F) := by
  rw [pM, uniM, fromBlocks_multiply, fromBlocks_multiply, twM]
  simp [sw_sq]

theorem uni_nil : (uniM F - 1) ^ 4 = 0 := by
  have h1 : (twM (dN F) - 1) ^ 4 = 0 := by
    have e : twM (dN F) - 1 = fromBlocks (-1) (-1) 1 (!![1, 1; 0, 1]) := by
      rw [twM, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      congr 1
      · simp
      · simp
      · simp
      · ext i j; fin_cases i <;> fin_cases j <;> simp [dN] <;> norm_num
    have e2 : (twM (dN F) - 1) * (twM (dN F) - 1) =
        fromBlocks 0 (!![0, -1; 0, 0]) (!![0, 1; 0, 0]) (!![0, 2; 0, 0]) := by
      rw [e, fromBlocks_multiply]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (twM (dN F) - 1), e2, pow_two,
      fromBlocks_multiply, ← fromBlocks_zero]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  have h2 : ∀ n : ℕ, (uniM F - 1) ^ n = pM F * (twM (dN F) - 1) ^ n * pM F := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, pM_sq]
    | succ n ih =>
      have h3 : uniM F - 1 = pM F * (twM (dN F) - 1) * pM F := by
        rw [← pM_conj, mul_sub, sub_mul, mul_one, pM_sq]
        congr 1
        calc uniM F = (pM F * pM F) * uniM F * (pM F * pM F) := by rw [pM_sq, one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      rw [pow_succ, ih, pow_succ]
      rw [h3]
      calc _ = pM F * (twM (dN F) - 1) ^ n * (pM F * pM F) * (twM (dN F) - 1) * pM F := by
            simp only [mul_assoc]
        _ = _ := by rw [pM_sq, mul_one]; simp only [mul_assoc]
  rw [h2, h1, mul_zero, zero_mul]

theorem uni_ne : uni F ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) (.inl 0)) (.inl 0)
  change uniM F (.inl 0) (.inl 0) = (1 : M4 F) (.inl 0) (.inl 0) at h1
  rw [Matrix.one_apply_eq] at h1
  simp [uniM] at h1

/-- `|C_{Sp}(u)| ≤ 2q²`. -/
theorem card_cent_uni [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card (centralizer {uni F}) ≤ 2 * Nat.card F ^ 2 := by
  classical
  have key : ∀ g : centralizer {uni F}, ∃ e₀ e₁ b₀ b₁ : F,
      pM F * ((g : Sp4 F) : M4 F) * pM F = fromBlocks (!![e₀, e₁; 0, e₀] + dN F * !![b₀, b₁; 0, b₀])
        !![b₀, b₁; 0, b₀] (-!![b₀, b₁; 0, b₀]) !![e₀, e₁; 0, e₀] ∧
      (e₀ + b₀) ^ 2 = 1 ∧ 2 * (e₀ + b₀) * (e₁ + b₁) + b₀ * e₀ = 0 := by
    intro g
    have hc : ((g : Sp4 F) : M4 F) * uniM F = uniM F * ((g : Sp4 F) : M4 F) :=
      congrArg Subtype.val (mem_centralizer_singleton_iff.1 g.2)
    set G : M4 F := ((g : Sp4 F) : M4 F) with hG
    have hc' : (pM F * G * pM F) * twM (dN F) = twM (dN F) * (pM F * G * pM F) := by
      rw [← pM_conj]
      calc pM F * G * pM F * (pM F * uniM F * pM F) = pM F * G * (pM F * pM F) * uniM F * pM F := by
            simp only [mul_assoc]
        _ = pM F * (G * uniM F) * pM F := by rw [pM_sq, mul_one]; simp only [mul_assoc]
        _ = pM F * uniM F * (pM F * pM F) * G * pM F := by
            rw [hc, pM_sq, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    obtain ⟨A, B, C, E, hABCE⟩ : ∃ A B C E, pM F * G * pM F = fromBlocks A B C E :=
      ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
    rw [hABCE] at hc' ⊢
    obtain ⟨h1, h3, h4, h5⟩ := comm_twM hc'
    have form : ∀ X : M2, X * dN F = dN F * X → X = !![X 0 0, X 0 1; 0, X 0 0] := by
      intro X hX
      have x00 := congrFun (congrFun hX 0) 0
      have x01 := congrFun (congrFun hX 0) 1
      simp [dN, Matrix.mul_apply, Fin.sum_univ_two] at x00 x01
      have y10 : X 1 0 = 0 := by linear_combination -x00
      have y11 : X 1 1 = X 0 0 := by linear_combination -x01
      ext i j; fin_cases i <;> fin_cases j <;> simp [y10, y11]
    have hB := form B h4
    have hE := form E h5
    refine ⟨E 0 0, E 0 1, B 0 0, B 0 1, ?_⟩
    rw [← hB, ← hE]
    refine ⟨by rw [h1, h3], ?_⟩
    -- the symplectic condition
    have hGm := (g : Sp4 F).2
    have hG2 : G = fromBlocks (sw F * A * sw F) (sw F * B) (C * sw F) E := by
      have : G = pM F * (pM F * G * pM F) * pM F := by
        calc G = (pM F * pM F) * G * (pM F * pM F) := by rw [pM_sq, one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      rw [this, hABCE, pM, fromBlocks_multiply, fromBlocks_multiply]
      simp
    change G ∈ _ at hGm
    rw [hG2, SymplecticGroup.fromBlocks_mem_iff] at hGm
    have h6 := hGm.2.2
    rw [h1, h3, hB, hE] at h6
    have x0 := congrFun (congrFun h6 0) 0
    have x1 := congrFun (congrFun h6 0) 1
    simp [sw, dN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply] at x0 x1
    constructor
    · linear_combination x0
    · linear_combination x1
  choose e₀ e₁ b₀ b₁ h1 h3 h4 using key
  let f : centralizer {uni F} → Bool × F × F := fun g ↦ (decide (e₀ g + b₀ g = 1), b₀ g, b₁ g)
  have hf : Function.Injective f := by
    intro g g' h
    simp only [f, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨h5, h6, h7⟩ := h
    have hs : e₀ g + b₀ g = e₀ g' + b₀ g' := by
      rcases sq_eq_one_iff.1 (h3 g) with h8 | h8 <;> rcases sq_eq_one_iff.1 (h3 g') with h9 | h9
      · rw [h8, h9]
      · rw [h8, h5.1 h8]
      · rw [h9, h5.2 h9]
      · rw [h8, h9]
    have he : e₀ g = e₀ g' := by linear_combination hs - h6
    have hne : 2 * (e₀ g + b₀ g) ≠ 0 := by
      refine mul_ne_zero h2 fun h8 ↦ ?_
      have := h3 g; rw [h8] at this; norm_num at this
    have he1 : e₁ g = e₁ g' := by
      have h8 : 2 * (e₀ g + b₀ g) * (e₁ g - e₁ g') = 0 := by
        have h9 := h4 g
        have h10 := h4 g'
        rw [← hs, ← h6, ← h7, ← he] at h10
        linear_combination h9 - h10
      exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left hne)
    have h8 := (h1 g).trans (by rw [he, he1, h6, h7] : _ = _) |>.trans (h1 g').symm
    refine Subtype.ext (Subtype.ext ?_)
    have h9 := congrArg (fun X : M4 F ↦ pM F * X * pM F) h8
    have h10 : ∀ X : M4 F, pM F * (pM F * X * pM F) * pM F = X := fun X ↦ by
      calc _ = (pM F * pM F) * X * (pM F * pM F) := by simp only [mul_assoc]
        _ = X := by rw [pM_sq, one_mul, mul_one]
    rwa [h10, h10] at h9
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_prod]; simp; ring

end

end Kourovka.Blueprint.TD
