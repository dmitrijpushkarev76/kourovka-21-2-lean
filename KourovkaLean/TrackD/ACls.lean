import KourovkaLean.TrackD.ARegUni
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# TEXT A, 3.2 and 3.3: classes in `PSp(4,q)`

The source counts the regular elements of one torus `C_{q-1} × C_{q+1}`. Here all elements
`tw α β`, `α² ≠ 4 ≠ β²`, `α² ≠ β²`, of the three tori in `SL(2,q) × SL(2,q)` are used, with the weaker
bound `(q+2)²` for the centralizer; the proportion is at least `(q-2)(q-4)/(2(q+2)²)`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix

/-- The class of `x`. -/
def Cls {S : Type} [Group S] (x : S) : Set S := {z | ∃ g, g * x * g⁻¹ = z}

theorem cls_card {S : Type} [Group S] [Finite S] (x : S) :
    Nat.card S ≤ Nat.card (Cls x) * Nat.card (centralizer {x}) := by
  classical
  have key : ∀ g : S, ∃ v : Cls x × centralizer {x},
      (v.1 : S) = g * x * g⁻¹ ∧ g = (v.1.2.choose : S) * v.2 := by
    intro g
    set z : Cls x := ⟨g * x * g⁻¹, g, rfl⟩ with hz
    have h1 : z.2.choose * x * z.2.choose⁻¹ = g * x * g⁻¹ := z.2.choose_spec
    refine ⟨⟨z, ⟨z.2.choose⁻¹ * g, ?_⟩⟩, rfl, by simp⟩
    rw [mem_centralizer_singleton_iff]
    set h := z.2.choose
    calc h⁻¹ * g * x = h⁻¹ * (g * x * g⁻¹) * g := by group
      _ = _ := by rw [← h1]; group
  choose v hv using key
  have hinj : Function.Injective v := fun g g' h ↦ by rw [(hv g).2, (hv g').2, h]
  exact (Nat.card_le_card_of_injective v hinj).trans (le_of_eq (Nat.card_prod _ _))

section
variable {F : Type} [Field F] [Finite F]

/-- `2 |C_S(ā)| ≤ |C_{Sp}(a)|` if commuting with `ā` can be lifted. -/
theorem cent_lift (ho : Odd (Nat.card F)) {a : Sp4 F}
    (hl : ∀ g : Sp4 F, (QuotientGroup.mk g : PSp4 F) * QuotientGroup.mk a =
      QuotientGroup.mk a * QuotientGroup.mk g → Commute g a) :
    2 * Nat.card (centralizer {(QuotientGroup.mk a : PSp4 F)}) ≤ Nat.card (centralizer {a}) := by
  let f : centralizer {(QuotientGroup.mk a : PSp4 F)} × center (Sp4 F) → centralizer {a} := fun v ↦
    ⟨(v.1 : PSp4 F).out * v.2, by
      rw [mem_centralizer_singleton_iff]
      have h1 := hl (v.1 : PSp4 F).out (by
        rw [QuotientGroup.out_eq']; exact mem_centralizer_singleton_iff.1 v.1.2)
      have h2 : Commute (v.2 : Sp4 F) a := (mem_center_iff.1 v.2.2 a).symm
      exact (h1.mul_left h2).eq⟩
  have hf : Function.Injective f := by
    rintro ⟨h, z⟩ ⟨h', z'⟩ e
    have e1 : (h : PSp4 F).out * (z : Sp4 F) = (h' : PSp4 F).out * (z' : Sp4 F) := congrArg Subtype.val e
    have e2 : (h : PSp4 F) = h' := by
      have e3 := congrArg (QuotientGroup.mk : Sp4 F → PSp4 F) e1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        (QuotientGroup.eq_one_iff _).2 z.2, (QuotientGroup.eq_one_iff _).2 z'.2, mul_one, mul_one] at e3
      exact e3
    have e3 : h = h' := Subtype.ext e2
    subst e3
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e1))
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, card_center_sp (two_ne ho)] at h1
  omega

theorem trace_conj (g a : Sp4 F) : ((g * a * g⁻¹ : Sp4 F) : M4 F).trace = (a : M4 F).trace := by
  change ((g : M4 F) * (a : M4 F) * ((g⁻¹ : Sp4 F) : M4 F)).trace = _
  rw [Matrix.trace_mul_cycle]
  have : ((g⁻¹ : Sp4 F) : M4 F) * (g : M4 F) = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [this, one_mul]

/-- Elements of `Sp` with conjugate images: the traces of `a`, `a²` agree up to sign. -/
theorem conj_traces {a a' : Sp4 F} (h : ∃ g : PSp4 F, g * QuotientGroup.mk a * g⁻¹ = QuotientGroup.mk a') :
    ((a' : M4 F).trace = (a : M4 F).trace ∨ (a' : M4 F).trace = -(a : M4 F).trace) ∧
      ((a' : M4 F) * (a' : M4 F)).trace = ((a : M4 F) * (a : M4 F)).trace := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hz : (g * a * g⁻¹)⁻¹ * a' ∈ center (Sp4 F) := QuotientGroup.eq.1 hg
  set z := (g * a * g⁻¹)⁻¹ * a' with hzd
  have h1 : a' = g * a * g⁻¹ * z := by rw [hzd]; group
  have h2 : (a' : M4 F) = ((g * a * g⁻¹ : Sp4 F) : M4 F) * (z : M4 F) := congrArg Subtype.val h1
  have h3 := trace_conj g a
  have h4 : (((g * a * g⁻¹ : Sp4 F) : M4 F) * ((g * a * g⁻¹ : Sp4 F) : M4 F)).trace =
      ((a : M4 F) * (a : M4 F)).trace := by
    have h5 := trace_conj g (a * a)
    have h6 : g * (a * a) * g⁻¹ = (g * a * g⁻¹) * (g * a * g⁻¹) := by group
    rw [h6] at h5
    exact h5
  rcases (mem_center_sp z).1 hz with h5 | h5 <;> rw [h5] at h2
  · rw [mul_one] at h2
    exact ⟨.inl (by rw [h2, h3]), by rw [h2, h4]⟩
  · rw [mul_neg, mul_one] at h2
    exact ⟨.inr (by rw [h2, trace_neg, h3]), by rw [h2, neg_mul_neg, h4]⟩

variable {a b : F}

theorem lift_tw (ho : Odd (Nat.card F)) (hab : a + b ≠ 0) (g : Sp4 F)
    (h : (QuotientGroup.mk g : PSp4 F) * QuotientGroup.mk (tw a b) =
      QuotientGroup.mk (tw a b) * QuotientGroup.mk g) : Commute g (tw a b) := by
  have hz : (tw a b)⁻¹ * (g * tw a b * g⁻¹) ∈ center (Sp4 F) := by
    refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, mul_inv_cancel_right]
  set z := (tw a b)⁻¹ * (g * tw a b * g⁻¹) with hzd
  have h1 : g * tw a b * g⁻¹ = tw a b * z := by rw [hzd]; group
  rcases (mem_center_sp z).1 hz with h2 | h2
  · rw [show z = 1 from Subtype.ext h2, mul_one] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  · exfalso
    have h3 := trace_conj g (tw a b)
    have h4 : ((g * tw a b * g⁻¹ : Sp4 F) : M4 F) = (tw a b : M4 F) * (z : M4 F) := congrArg Subtype.val h1
    rw [h4, h2, mul_neg, mul_one, trace_neg] at h3
    have h5 : (tw a b : M4 F).trace = a + b := trace_tw a b
    rw [h5] at h3
    exact mul_ne_zero (two_ne ho) hab (by linear_combination -h3)

/-- The order of `tw α β` modulo the centre is prime to the characteristic. -/
theorem order_tw (ho : Odd (Nat.card F)) {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hab : a ^ 2 ≠ b ^ 2)
    (ha : a ^ 2 ≠ 4) (hb : b ^ 2 ≠ 4) : ¬ p ∣ orderOf (QuotientGroup.mk (tw a b) : PSp4 F) := by
  intro h
  have hp2 : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h1 | h1
    · subst h1
      exact absurd (by exact_mod_cast CharP.cast_eq_zero F 2) (two_ne ho)
    · exact h1
  have hne : a ≠ b := by rintro rfl; exact hab rfl
  have hne' : a + b ≠ 0 := fun h1 ↦ hab (by linear_combination (a - b) * h1)
  have h1 := orderOf_pow_orderOf_div
    (orderOf_pos (QuotientGroup.mk (tw a b) : PSp4 F)).ne' h
  set m := orderOf (QuotientGroup.mk (tw a b) : PSp4 F) / p
  obtain ⟨w, hw, hwp, hw1⟩ := lift_sp hp.out hp2 h1
  have h2 : Commute w (tw a b) := lift_tw ho hne' w (by
    rw [hw]; exact ((Commute.refl _).pow_left m).eq)
  have h3 : (w : M4 F) ^ p = 1 := by rw [← sp_coe_pow, hwp]; rfl
  haveI : CharP (M4 F) p := inferInstance
  have h4 : ((w : M4 F) - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right (w : M4 F)), h3, one_pow, sub_self]
  -- the powers of `w - 1` commute with `tw α β`
  have h5 : Commute ((w : M4 F) - 1) (twM (dg a b)) :=
    (show Commute (w : M4 F) (twM (dg a b)) from congrArg Subtype.val h2.eq).sub_left (Commute.one_left _)
  have h6 : ∀ j : ℕ, ((w : M4 F) - 1) ^ 2 ^ j = 0 → (w : M4 F) - 1 = 0 := by
    intro j
    induction j with
    | zero => intro h; simpa using h
    | succ j ih =>
      intro h
      refine ih (no_nil hne ha hb (h5.pow_left _).eq ?_)
      rw [← pow_add, ← two_mul, ← pow_succ']; exact h
  refine hw1 (Subtype.ext (sub_eq_zero.1 (h6 p ?_)))
  exact pow_eq_zero_of_le Nat.lt_two_pow_self.le h4

/-- `tw α β` is not a π-element: it commutes with an involution. -/
theorem cent_tw_even (ho : Odd (Nat.card F)) :
    2 ∣ Nat.card (centralizer {(QuotientGroup.mk (tw a b) : PSp4 F)}) := by
  let jM : M4 F := fromBlocks (!![1, 0; 0, -1]) 0 0 (!![1, 0; 0, -1])
  have hs : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F) * !![1, 0; 0, -1] = 1 := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hj : jM ∈ symplecticGroup (Fin 2) F := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    have ht : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F).transpose = !![1, 0; 0, -1] := by
      ext i k; fin_cases i <;> fin_cases k <;> rfl
    refine ⟨by simp, by simp, ?_⟩
    rw [ht, hs]; simp
  let j : Sp4 F := ⟨jM, hj⟩
  have hj2 : j ^ 2 = 1 := by
    refine Subtype.ext ?_
    change jM ^ 2 = 1
    rw [pow_two, fromBlocks_multiply]; simp [hs]
  have hjc : j ∉ center (Sp4 F) := by
    intro h
    have h1 := (mem_center_sp j).1 h
    have h2 := two_ne ho
    rcases h1 with h1 | h1
    · have h3 : jM (.inl 1) (.inl 1) = (1 : M4 F) (.inl 1) (.inl 1) := congrFun (congrFun h1 _) _
      simp [jM] at h3
      exact h2 (by linear_combination -h3)
    · have h3 : jM (.inl 0) (.inl 0) = (-1 : M4 F) (.inl 0) (.inl 0) := congrFun (congrFun h1 _) _
      simp [jM] at h3
      exact h2 (by linear_combination h3)
  have hcomm : j * tw a b = tw a b * j := by
    refine Subtype.ext ?_
    change jM * twM (dg a b) = twM (dg a b) * jM
    rw [twM, fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_add, mul_neg, mul_one, zero_mul, add_zero, neg_mul, one_mul]
    congr 1
    ext i k; fin_cases i <;> fin_cases k <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : (QuotientGroup.mk j : PSp4 F) ∈ centralizer {(QuotientGroup.mk (tw a b) : PSp4 F)} := by
    exact mem_centralizer_singleton_iff.2 (congrArg (QuotientGroup.mk' (center (Sp4 F))) hcomm)
  have ho2 : orderOf (QuotientGroup.mk j : PSp4 F) = 2 := by
    refine orderOf_eq_prime ?_ fun h ↦ hjc ((QuotientGroup.eq_one_iff j).1 h)
    rw [← QuotientGroup.mk_pow, hj2]; rfl
  have h9 := orderOf_dvd_natCard
    (⟨_, hmem⟩ : centralizer {(QuotientGroup.mk (tw a b) : PSp4 F)})
  rwa [Subgroup.orderOf_mk, ho2] at h9

end

end Kourovka.Blueprint.TD
