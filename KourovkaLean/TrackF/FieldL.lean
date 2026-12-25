import KourovkaLean.Blueprint.TextM
import KourovkaLean.Blueprint.TextA
import KourovkaLean.TrackE.LinkC
import KourovkaLean.TrackB.LinkB
import KourovkaLean.TrackB.CentBD
import KourovkaLean.TrackD.ASp
import KourovkaLean.Lib.Symplectic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Trace.Basic

/-!
# TEXT M, 3.4: `SL_2(w^n) ≤ Sp_{2n}(w)`, by the trace form
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Matrix
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TF

section

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E] {n : ℕ} (b : Module.Basis (Fin n) F E)

/-- The Gram matrix of the trace form. -/
noncomputable def trT : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ Algebra.trace F E (b i * b j)

theorem trT_transpose : (trT b)ᵀ = trT b := by
  ext i j; simp [trT, mul_comm]

theorem trT_det : IsUnit (trT b).det := by
  have h := det_traceForm_ne_zero (K := F) (L := E) b
  refine isUnit_iff_ne_zero.2 ?_
  have e : trT b = LinearMap.BilinForm.toMatrix b (Algebra.traceForm F E) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply]; rfl
  rw [e]; exact h

theorem trT_adj (a : E) : (Algebra.leftMulMatrix b a)ᵀ * trT b = trT b * Algebra.leftMulMatrix b a := by
  ext i j
  have h1 : ∀ x : E, ∑ k, Algebra.leftMulMatrix b a k i * Algebra.trace F E (b k * x) =
      Algebra.trace F E (a * b i * x) := by
    intro x
    have h2 := b.sum_repr (a * b i)
    conv_rhs => rw [← h2, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul, smul_mul_assoc, map_smul, smul_eq_mul]
  have h2 : ∀ x : E, ∑ k, Algebra.leftMulMatrix b a k j * Algebra.trace F E (b k * x) =
      Algebra.trace F E (a * b j * x) := by
    intro x
    have h2 := b.sum_repr (a * b j)
    conv_rhs => rw [← h2, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [Matrix.mul_apply, transpose_apply, trT, Matrix.of_apply]
  rw [h1]
  have h3 : ∑ k, Algebra.trace F E (b i * b k) * Algebra.leftMulMatrix b a k j =
      ∑ k, Algebra.leftMulMatrix b a k j * Algebra.trace F E (b k * b i) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, mul_comm (b i)]
  rw [h3, h2]
  congr 1; ring

/-- `(α β; γ δ) ↦ (L_α, L_β T⁻¹; T L_γ, T L_δ T⁻¹)`. -/
noncomputable def resM (g : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  fromBlocks (Algebra.leftMulMatrix b (g 0 0)) (Algebra.leftMulMatrix b (g 0 1) * (trT b)⁻¹)
    (trT b * Algebra.leftMulMatrix b (g 1 0)) (trT b * Algebra.leftMulMatrix b (g 1 1) * (trT b)⁻¹)

theorem resM_mul (g h : Matrix (Fin 2) (Fin 2) E) : resM b (g * h) = resM b g * resM b h := by
  have hT := nonsing_inv_mul _ (trT_det b)
  have c1 : ∀ X Y : Matrix (Fin n) (Fin n) F, X * (trT b)⁻¹ * (trT b * Y) = X * Y := fun X Y ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul]
  rw [resM, resM, resM, fromBlocks_multiply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [c1]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul]
  · rw [c1]; simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul]

theorem resM_one : resM b 1 = 1 := by
  rw [resM]
  simp only [Matrix.one_apply_eq, map_one, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_zero, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_one, mul_nonsing_inv _ (trT_det b), fromBlocks_one]

theorem resM_mem (g : SpecialLinearGroup (Fin 2) E) :
    resM b (g : Matrix (Fin 2) (Fin 2) E) ∈ symplecticGroup (Fin n) F := by
  have hT := nonsing_inv_mul _ (trT_det b)
  have hT' := mul_nonsing_inv _ (trT_det b)
  have hTi : ((trT b)⁻¹)ᵀ = (trT b)⁻¹ := by rw [transpose_nonsing_inv, trT_transpose]
  have hd : (g : Matrix (Fin 2) (Fin 2) E) 0 0 * (g : Matrix (Fin 2) (Fin 2) E) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) E) 0 1 * (g : Matrix (Fin 2) (Fin 2) E) 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  have hd' := congrArg (Algebra.leftMulMatrix b) hd
  rw [map_sub, map_mul, map_mul, map_one] at hd'
  have adj := trT_adj b
  -- `T⁻¹ Lᵀ = L T⁻¹`
  have adj' : ∀ a, (trT b)⁻¹ * (Algebra.leftMulMatrix b a)ᵀ =
      Algebra.leftMulMatrix b a * (trT b)⁻¹ := fun a ↦ by
    have h1 := congrArg (fun X ↦ (trT b)⁻¹ * X * (trT b)⁻¹) (adj a)
    simp only [Matrix.mul_assoc] at h1
    rw [hT', Matrix.mul_one, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul] at h1
    exact h1
  have com : ∀ a a', Algebra.leftMulMatrix b a * Algebra.leftMulMatrix b a' =
      Algebra.leftMulMatrix b a' * Algebra.leftMulMatrix b a := fun a a' ↦ by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [SymplecticGroup.mem_iff, J, resM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  generalize (g : Matrix (Fin 2) (Fin 2) E) 0 0 = α at *
  generalize (g : Matrix (Fin 2) (Fin 2) E) 0 1 = β at *
  generalize (g : Matrix (Fin 2) (Fin 2) E) 1 0 = γ at *
  generalize (g : Matrix (Fin 2) (Fin 2) E) 1 1 = δ at *
  simp only [transpose_mul, hTi, trT_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul]
  congr 1
  · -- `b aᵀ = a bᵀ`
    rw [Matrix.mul_assoc, adj', adj', ← Matrix.mul_assoc, ← Matrix.mul_assoc, com β α]
    exact add_neg_cancel _
  · -- `b cᵀ - a dᵀ = -1`
    have e1 : Algebra.leftMulMatrix b β * (trT b)⁻¹ * ((Algebra.leftMulMatrix b γ)ᵀ * trT b) =
        Algebra.leftMulMatrix b β * Algebra.leftMulMatrix b γ := by
      rw [adj, Matrix.mul_assoc, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul]
    have e2 : Algebra.leftMulMatrix b α * ((trT b)⁻¹ * ((Algebra.leftMulMatrix b δ)ᵀ * trT b)) =
        Algebra.leftMulMatrix b α * Algebra.leftMulMatrix b δ := by
      rw [adj, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul]
    rw [e1, e2, ← hd']; abel
  · have e1 : trT b * Algebra.leftMulMatrix b δ * (trT b)⁻¹ * (Algebra.leftMulMatrix b α)ᵀ =
        trT b * (Algebra.leftMulMatrix b α * Algebra.leftMulMatrix b δ) * (trT b)⁻¹ := by
      rw [Matrix.mul_assoc, adj', ← Matrix.mul_assoc, Matrix.mul_assoc (trT b), com δ α]
    have e2 : trT b * Algebra.leftMulMatrix b γ * ((trT b)⁻¹ * (Algebra.leftMulMatrix b β)ᵀ) =
        trT b * (Algebra.leftMulMatrix b β * Algebra.leftMulMatrix b γ) * (trT b)⁻¹ := by
      rw [adj', ← Matrix.mul_assoc, Matrix.mul_assoc (trT b), com γ β]
    rw [e1, e2, ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, hd', Matrix.mul_one, hT']
  · have e1 : trT b * Algebra.leftMulMatrix b δ * (trT b)⁻¹ * ((Algebra.leftMulMatrix b γ)ᵀ * trT b) =
        trT b * (Algebra.leftMulMatrix b δ * Algebra.leftMulMatrix b γ) := by
      rw [adj, Matrix.mul_assoc, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : trT b * Algebra.leftMulMatrix b γ *
        ((trT b)⁻¹ * ((Algebra.leftMulMatrix b δ)ᵀ * trT b)) =
        trT b * (Algebra.leftMulMatrix b δ * Algebra.leftMulMatrix b γ) := by
      rw [adj, ← Matrix.mul_assoc _ (trT b), hT, Matrix.one_mul, Matrix.mul_assoc, com γ δ]
    rw [e1, e2]; exact add_neg_cancel _

theorem resM_injective : Function.Injective (resM b) := by
  intro g h hgh
  rw [resM, resM, fromBlocks_inj] at hgh
  obtain ⟨h1, h2, h3, h4⟩ := hgh
  have hT := nonsing_inv_mul _ (trT_det b)
  have hL := Algebra.leftMulMatrix_injective b
  have cr : ∀ X Y : Matrix (Fin n) (Fin n) F, X * (trT b)⁻¹ = Y * (trT b)⁻¹ → X = Y := fun X Y h ↦ by
    have := congrArg (· * trT b) h
    simpa only [Matrix.mul_assoc, hT, Matrix.mul_one] using this
  have cl : ∀ X Y : Matrix (Fin n) (Fin n) F, trT b * X = trT b * Y → X = Y := fun X Y h ↦ by
    have := congrArg ((trT b)⁻¹ * ·) h
    simpa only [← Matrix.mul_assoc, hT, Matrix.one_mul] using this
  ext i j
  fin_cases i <;> fin_cases j
  exacts [hL h1, hL (cr _ _ h2), hL (cl _ _ h3), hL (cl _ _ (cr _ _ h4))]

/-- `SL_2(E) → Sp_{2n}(F)`. -/
noncomputable def resHom : SpecialLinearGroup (Fin 2) E →* symplecticGroup (Fin n) F where
  toFun g := ⟨resM b (g : Matrix (Fin 2) (Fin 2) E), resM_mem b g⟩
  map_one' := Subtype.ext (resM_one b)
  map_mul' g h := Subtype.ext (resM_mul b _ _)

theorem resHom_injective : Function.Injective (resHom b) := fun g h hgh ↦
  Subtype.ext (resM_injective b (congrArg Subtype.val hgh))

theorem resM_neg (g : Matrix (Fin 2) (Fin 2) E) : resM b (-g) = -resM b g := by
  rw [resM, resM, fromBlocks_neg]
  simp only [Matrix.neg_apply, map_neg, Matrix.neg_mul, Matrix.mul_neg]

/-- The image of the centre is `{1, -1}`. -/
theorem resHom_center (g : SpecialLinearGroup (Fin 2) E) (hg : g ∈ center (SpecialLinearGroup (Fin 2) E)) :
    resHom b g ∈ center (symplecticGroup (Fin n) F) := by
  obtain ⟨r, hr, hr2⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
  rw [Fintype.card_fin] at hr
  have h1 : (r - 1) * (r + 1) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h1 with h | h
  · have h2 : g = 1 := Subtype.ext (by
      rw [← hr2, sub_eq_zero.1 h, map_one]; rfl)
    rw [h2, map_one]; exact one_mem _
  · have h2 : (g : Matrix (Fin 2) (Fin 2) E) = -1 := by
      rw [← hr2, eq_neg_of_add_eq_zero_left h, map_neg, map_one]
    have h3 : ((resHom b g : symplecticGroup (Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        -1 := by
      change resM b (g : Matrix (Fin 2) (Fin 2) E) = -1
      rw [h2, resM_neg, resM_one]
    rw [mem_center_iff]
    intro x
    refine Subtype.ext ?_
    refine ((congrArg ((x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * ·) h3).trans ?_).trans
      (congrArg (· * (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) h3).symm
    change (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * -1 = -1 * x
    rw [ Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]

include b in
/-- `PSL_2(E) ≤ PSp_{2n}(F)`. -/
theorem psl_psp : ∃ j : ProjectiveSpecialLinearGroup (Fin 2) E →*
    symplecticGroup (Fin n) F ⧸ center (symplecticGroup (Fin n) F), Function.Injective j := by
  let φ := (QuotientGroup.mk' (center (symplecticGroup (Fin n) F))).comp (resHom b)
  refine ⟨QuotientGroup.lift _ φ fun g hg ↦ (QuotientGroup.eq_one_iff _).2 (resHom_center b g hg), ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : resHom b g ∈ center (symplecticGroup (Fin n) F) := (QuotientGroup.eq_one_iff _).1 hx
  rw [mem_bot, QuotientGroup.eq_one_iff, mem_center_iff]
  intro h
  refine resHom_injective b ?_
  rw [map_mul, map_mul]
  exact mem_center_iff.1 h1 _

include b in
/-- In characteristic 2: `PSL_2(E) ≤ Sp_{2n}(F)`. -/
theorem psl_sp (h2 : (2 : E) = 0) : ∃ j : ProjectiveSpecialLinearGroup (Fin 2) E →*
    symplecticGroup (Fin n) F, Function.Injective j := by
  refine ⟨QuotientGroup.lift _ (resHom b) fun g hg ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hr2⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
    rw [Fintype.card_fin] at hr
    have h1 : (r - 1) * (r - 1) = 0 := by linear_combination hr + (1 - r) * h2
    have h3 : r = 1 := sub_eq_zero.1 (mul_self_eq_zero.1 h1)
    have h4 : g = 1 := Subtype.ext (by rw [← hr2, h3, map_one]; rfl)
    rw [h4]; exact one_mem _
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : g = 1 := resHom_injective b (hx.trans (map_one _).symm)
    rw [h1]; exact one_mem _

end

/-- An extension of degree `n` with a basis. -/
theorem exists_ext (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 0 < n) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (_ : Algebra.IsSeparable F E), Nat.card E = Nat.card F ^ n ∧ Nonempty (Module.Basis (Fin n) F E) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  exact ⟨FiniteField.Extension F p n, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, FiniteField.natCard_extension F p n,
    ⟨Module.finBasisOfFinrankEq _ _ (FiniteField.finrank_extension F p n)⟩⟩

end TF

open TF

theorem lS_field : LS_field := by
  intro hO d n q h
  have hstd := d.property.1
  rw [LieTypeIndex.inStandardRange_iff] at hstd
  -- odd `q`: the link is `PSp`
  have key : ∀ (F : Type) [Field F] [Finite F], 0 < n → Nat.card F = q.card →
      Nonempty (d.Group ≃* symplecticGroup (Fin n) F ⧸ center (symplecticGroup (Fin n) F)) →
      ∃ (E : Type) (_ : Field E) (_ : Finite E), Nat.card E = q.card ^ n ∧
        ∃ j : ProjectiveSpecialLinearGroup (Fin 2) E →* d.Group, Function.Injective j := by
    intro F _ _ hn hF ⟨e⟩
    obtain ⟨E, _, _, _, _, _, hE, ⟨b⟩⟩ := exists_ext F n hn
    obtain ⟨j, hj⟩ := psl_psp b
    exact ⟨E, inferInstance, inferInstance, by rw [hE, hF], e.symm.toMonoidHom.comp j,
      e.symm.injective.comp hj⟩
  rcases h with h | ⟨h, h2⟩
  · rw [h] at hstd
    obtain ⟨F, _, _, hF, he⟩ := link_C d n q h
    exact key F (by have : 3 ≤ n := hstd.1; omega) hF he
  · rw [h] at hstd
    have hn : 0 < n := by have : 2 ≤ n := hstd.1; omega
    by_cases hp : q.p = 2
    · obtain ⟨F, _, _, hF, j, hj⟩ := iii_Link_B d n q h hp
      obtain ⟨E, _, _, _, _, _, hE, ⟨b⟩⟩ := exists_ext F n hn
      have hE2 : (2 : E) = 0 := by
        have h1 : (Nat.card E : E) = 0 := by
          haveI := Fintype.ofFinite E
          rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero E
        rw [hE, hF, q.card_def, hp, ← pow_mul] at h1
        push_cast at h1
        exact pow_eq_zero_iff (Nat.mul_pos q.exponent_pos hn).ne' |>.1 h1
      obtain ⟨i, hi⟩ := psl_sp b hE2
      have hc : Nat.card (symplecticGroup (Fin n) F) = Nat.card d.Group := by
        rw [hO d, h, card_symplectic, Quad.sysCount_eq, hF]
        have h2q : 2 ∣ q.card := by rw [q.card_def, hp]; exact dvd_pow_self 2 q.exponent_pos.ne'
        have hq1 := q.isPrimePow_card.one_lt
        have hg : diagNumber (.B n q) = 1 := by
          change Nat.gcd 2 (q.card - 1) = 1
          exact (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
        rw [lieOrder, hg, Nat.div_one]; rfl
      haveI : Finite (symplecticGroup (Fin n) F) := inferInstance
      have hb : Function.Bijective j := hj.bijective_of_nat_card_le hc.le
      let e := MulEquiv.ofBijective j hb
      exact ⟨E, inferInstance, inferInstance, by rw [hE, hF], e.symm.toMonoidHom.comp i,
        e.symm.injective.comp hi⟩
    · obtain rfl : n = 2 := h2.resolve_right hp
      obtain ⟨F, _, _, hF, he⟩ := TD.a_Link d q h
      exact key F hn hF he

end Kourovka.Blueprint
