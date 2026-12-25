import KourovkaLean.TrackD.ANum
import KourovkaLean.TrackD.ASame
import KourovkaLean.Lib.Symplectic
import KourovkaLean.TrackA.LinkA1
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# TEXT A: `PSp(4,q)`: the centre of `Sp(4,q)`, `A_Link`, `A_order`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower GLSymplecticFin GLSymplectic TypeB2LieIndex)

/-- `Sp(4,q)`. -/
abbrev Sp4 (F : Type) [Field F] : Type := ↥(Matrix.symplecticGroup (Fin 2) F)

abbrev M4 (F : Type) : Type := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F

noncomputable def spEquiv (F : Type) [Field F] : GLSymplecticFin 2 F ≃* Sp4 F :=
  (GLSymplecticFin.mulEquivGLSymplectic 2 F).trans (GLSymplectic.mulEquivSymplecticGroup (Fin 2) F)

theorem coe_spEquiv {F : Type} [Field F] (g : GLSymplecticFin 2 F) :
    (spEquiv F g : M4 F) = (g.val : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F).submatrix finSumFinEquiv
      finSumFinEquiv := by
  rw [spEquiv, MulEquiv.trans_apply, GLSymplectic.coe_mulEquivSymplecticGroup,
    GLSymplecticFin.coe_mulEquivGLSymplectic, Equiv.coe_reindexGL]
  ext i j
  simp

theorem mem_center_map {G H : Type} [Group G] [Group H] (e : G ≃* H) (g : G) :
    e g ∈ center H ↔ g ∈ center G := by
  rw [mem_center_iff, mem_center_iff]
  constructor
  · intro h x
    exact e.injective (by rw [map_mul, map_mul]; exact h (e x))
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h x]

theorem mem_center_sp {F : Type} [Field F] (g : Sp4 F) :
    g ∈ center (Sp4 F) ↔ (g : M4 F) = 1 ∨ (g : M4 F) = -1 := by
  obtain ⟨h, rfl⟩ := (spEquiv F).surjective g
  rw [mem_center_map, GLSymplecticFin.mem_center_iff, coe_spEquiv]
  have key : ∀ c : F, (h.val : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F) = Matrix.scalar _ c ↔
      (h.val : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F).submatrix (finSumFinEquiv (m := 2) (n := 2))
        finSumFinEquiv = Matrix.scalar _ c := by
    intro c
    constructor
    · intro h1; rw [h1]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    · intro h1
      ext i j
      have := congrFun (congrFun h1 (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
      simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using this
  have s1 : Matrix.scalar (Fin 2 ⊕ Fin 2) (1 : F) = 1 := map_one _
  have s2 : Matrix.scalar (Fin 2 ⊕ Fin 2) (-1 : F) = -1 := by rw [map_neg, map_one]
  constructor
  · rintro ⟨c, h1, h2⟩
    rcases sq_eq_one_iff.1 h2 with rfl | rfl
    · exact .inl (((key 1).1 h1).trans s1)
    · exact .inr (((key (-1)).1 h1).trans s2)
  · rintro (h1 | h1)
    · exact ⟨1, (key 1).2 (h1.trans s1.symm), one_pow 2⟩
    · exact ⟨-1, (key (-1)).2 (h1.trans s2.symm), by ring⟩

noncomputable def pspEquiv (F : Type) [Field F] :
    GLSymplecticFin 2 F ⧸ center (GLSymplecticFin 2 F) ≃* PSp4 F :=
  QuotientGroup.congr _ _ (spEquiv F) (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (mem_center_map _ y).2 hy
    · intro hx
      obtain ⟨y, rfl⟩ := (spEquiv F).surjective x
      exact ⟨y, (mem_center_map _ y).1 hx, rfl⟩)

theorem a_Link : A_Link := by
  rintro ⟨d, hv⟩ q h
  dsimp only at h
  subst h
  let d' := TypeB2LieIndex.of q hv
  refine ⟨GaloisField d'.val.val.characteristic d'.val.val.fieldExponent, inferInstance, inferInstance,
    ?_, ?_⟩
  · rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne',
      ← ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]
    change LieTypeIndex.fieldOrder (.B 2 q) = q.card
    simp
  · obtain ⟨e⟩ := fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_B hv).trans (TauCeti.GraphTwistedIndex.steinberg_B hv))
      ⟨d'.projectiveSymplecticEquivGroup.symm⟩
    exact ⟨e.trans (pspEquiv _)⟩

theorem two_ne {F : Type} [Field F] [Finite F] (ho : Odd (Nat.card F)) : (2 : F) ≠ 0 := by
  intro h
  haveI := Fintype.ofFinite F
  have h1 : ringChar F = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h)
  have h2 := FiniteField.even_card_iff_char_two.1 h1
  rw [← Nat.card_eq_fintype_card] at h2
  rw [Nat.odd_iff] at ho; omega

theorem three_le {F : Type} [Field F] [Finite F] (ho : Odd (Nat.card F)) : 3 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  rw [Nat.odd_iff] at ho; omega

/-- `-1` in `Sp(4,q)`. -/
def negOne (F : Type) [Field F] : Sp4 F :=
  ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩

theorem card_center_sp {F : Type} [Field F] (h2 : (2 : F) ≠ 0) : Nat.card (center (Sp4 F)) = 2 := by
  have hne : (1 : Sp4 F) ≠ negOne F := by
    intro h
    have h1 : (1 : M4 F) = -1 := congrArg Subtype.val h
    have h3 := congrFun (congrFun h1 (.inl 0)) (.inl 0)
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at h3
    exact h2 (by linear_combination h3)
  have hs : (center (Sp4 F) : Set (Sp4 F)) = {1, negOne F} := by
    ext g
    rw [SetLike.mem_coe, mem_center_sp, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h),
      fun h ↦ h.imp (fun h ↦ congrArg Subtype.val h) (fun h ↦ congrArg Subtype.val h)⟩
  rw [← SetLike.coe_sort_coe, hs, Nat.card_coe_set_eq, Set.ncard_pair hne]

theorem card_psp {F : Type} [Field F] [Finite F] (ho : Odd (Nat.card F)) :
    Nat.card (PSp4 F) = aN (Nat.card F) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center (Sp4 F))
  rw [card_center_sp (two_ne ho), card_symplectic] at h1
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  have h4 : sysCount (Nat.card F) 2 = 2 * aN (Nat.card F) := by
    rw [aN_eq ho', show 2 * (Nat.card F ^ 4 * (Nat.card F ^ 2 - 1) ^ 2 * aC (Nat.card F)) =
      Nat.card F ^ 4 * (Nat.card F ^ 2 - 1) ^ 2 * (2 * aC (Nat.card F)) by ring, aC_two ho']
    generalize Nat.card F = q at h3 ⊢
    have h9 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    obtain ⟨y, hy⟩ : ∃ y, q ^ 2 = y + 1 := ⟨q ^ 2 - 1, by omega⟩
    have e4 : q ^ 4 = (y + 1) ^ 2 := by rw [← hy]; ring
    have e4' : q ^ 4 - 1 = y * (y + 2) := by rw [e4]; exact Nat.sub_eq_of_eq_add (by ring)
    simp only [sysCount]
    norm_num
    rw [e4', hy, Nat.add_sub_cancel]
    have e3 : q ^ 3 * q = (y + 1) ^ 2 := by rw [← e4]; ring
    calc _ = y * (y * (y + 2)) * (q ^ 3 * q) := by ring
      _ = _ := by rw [e3, e4]; ring
  rw [h4] at h1
  change _ = Nat.card (PSp4 F) * 2 at h1
  omega

theorem psp_simple {F : Type} [Field F] [Finite F] (ho : Odd (Nat.card F)) : NonabSimple (PSp4 F) := by
  have h3 := three_le ho
  have hs : IsSimpleGroup (PSp4 F) := by
    haveI := GLSymplecticFin.isSimpleGroup_quotient_center_of_two_le (m := 2) (K := F) le_rfl (.inr
      ⟨-1, by simp, fun h ↦ two_ne ho (by linear_combination -h)⟩)
    exact isSimpleGroup_congr (pspEquiv F).symm this
  refine ⟨inferInstance, hs, ?_⟩
  by_contra hc
  push Not at hc
  letI : CommGroup (PSp4 F) := { (inferInstance : Group (PSp4 F)) with mul_comm := hc }
  have h1 : (Nat.card (PSp4 F)).Prime := IsSimpleGroup.prime_card
  rw [card_psp ho, aN_eq (Nat.odd_iff.1 ho)] at h1
  have h5 := aC_ge (Nat.odd_iff.1 ho) h3
  have h6 : 9 ≤ Nat.card F ^ 2 := by nlinarith
  have h7 : 1 < Nat.card F ^ 4 * (Nat.card F ^ 2 - 1) ^ 2 :=
    Nat.lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_left (show 8 ≤ Nat.card F ^ 2 - 1 by omega) 2))
  exact Nat.not_prime_mul (by omega) (by omega) h1

theorem a_order : A_order :=
  ⟨fun F _ _ ho ↦ ⟨card_psp ho, psp_simple ho⟩, fun _ hq ↦ lieOrder_B2 hq⟩

end Kourovka.Blueprint.TD
