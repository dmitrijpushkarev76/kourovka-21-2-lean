import KourovkaLean.TrackD.CLowOne
import KourovkaLean.TrackD.TorusS
import KourovkaLean.TrackC.TwistedA

/-!
# TEXT C, 5.3 (ii): `PSL(3,w)`, `PSU(3,w)`

Elements of `SL₃`, `SU₃` with a fixed vector keep their order modulo the centre: the centre commutes
with an element whose characteristic polynomial is irreducible, so a central element with the
eigenvalue 1 is 1. For `PSL(3,w)` the elements of order `w ± 1` come from `SL(2,w)`, for `PSU(3,w)`
they are written down.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem pPart_eq_rPart' {p : ℕ} (hp : p.Prime) (z : ℤ) : Item3.pPart p z = rPart p z.natAbs := by
  rw [Item3.pPart, rPart, padicValInt, ← Nat.factorization_def _ hp]

theorem pow_fix {F : Type} [Field F] {N : Matrix (Fin 3) (Fin 3) F} {v : Fin 3 → F}
    (h : N *ᵥ v = v) (n : ℕ) : N ^ n *ᵥ v = v := by
  induction n with
  | zero => rw [pow_zero, one_mulVec]
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, ih]

/-- An element of `H ≤ SL₃(F)` with a nonzero fixed vector keeps its order in `H/Z(H)`. -/
theorem order_of_fix {S H F : Type} [Group S] [Group H] [Finite H] [Field F] [Finite F]
    (j : H →* SpecialLinearGroup (Fin 3) F) (hj : Function.Injective j) (e : S ≃* H ⧸ center H)
    {t : ℕ} (ht : t.Prime) (hF : orderOf ((Nat.card F : ℕ) : ZMod t) = 3) {x : S}
    (hx : orderOf x = t) (y : H) {v : Fin 3 → F} (hv : v ≠ 0)
    (hy : (j y : Matrix (Fin 3) (Fin 3) F) *ᵥ v = v) : ∃ s : S, orderOf s = orderOf y := by
  let π := QuotientGroup.mk' (center H)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have coe_mul : ∀ a b : H, ((j (a * b) : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      (j a : Matrix (Fin 3) (Fin 3) F) * (j b : Matrix (Fin 3) (Fin 3) F) := fun a b ↦ by
    rw [map_mul]; rfl
  have coe_pow : ∀ (a : H) (n : ℕ), ((j (a ^ n) : SpecialLinearGroup (Fin 3) F) :
      Matrix (Fin 3) (Fin 3) F) = (j a : Matrix (Fin 3) (Fin 3) F) ^ n := fun a n ↦ by
    rw [map_pow]; exact Matrix.SpecialLinearGroup.coe_pow (j a) n
  have coe_one : ((j 1 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [map_one]; rfl
  have coe_inj : ∀ a b : H, (j a : Matrix (Fin 3) (Fin 3) F) = j b → a = b := fun a b h ↦
    hj (Subtype.ext h)
  obtain ⟨y₀, i, hy₀, hyi⟩ := lift_pow π ht hπ (x := e x) (k := 1) (by
    rw [pow_one, ← map_pow, ← hx, pow_orderOf_eq_one, map_one])
  set M : Matrix (Fin 3) (Fin 3) F := (j y₀ : Matrix (Fin 3) (Fin 3) F) with hM
  have hMi : M ^ t ^ i = 1 := by rw [hM, ← coe_pow, hyi, coe_one]
  have hM1 : M ≠ 1 := by
    intro h
    have h1 : y₀ = 1 := coe_inj _ _ (by rw [coe_one]; exact h)
    rw [h1, map_one] at hy₀
    have h2 : x = 1 := e.injective (by rw [← hy₀, map_one])
    rw [h2, orderOf_one] at hx; exact ht.ne_one hx.symm
  haveI : Fact (Irreducible M.charpoly) := ⟨irr_of_order ht hF hMi hM1⟩
  -- a central element with a fixed vector is trivial
  have key : ∀ z ∈ center H, (j z : Matrix (Fin 3) (Fin 3) F) *ᵥ v = v → z = 1 := by
    intro z hz h1
    obtain ⟨e0, he0⟩ := Phi_surj M (N := (j z : Matrix (Fin 3) (Fin 3) F)) (by
      rw [Commute, SemiconjBy, hM, ← coe_mul, ← coe_mul, mem_center_iff.1 hz y₀])
    have h2 : e0 = 1 := by
      by_contra hne
      have h3 : (Phi M (e0 - 1)) *ᵥ v = 0 := by
        rw [map_sub, map_one, he0, sub_mulVec, one_mulVec, h1, sub_self]
      have h4 : Phi M ((e0 - 1)⁻¹) * Phi M (e0 - 1) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne), map_one]
      refine hv ?_
      rw [← one_mulVec v, ← h4, ← mulVec_mulVec, h3, mulVec_zero]
    refine coe_inj _ _ ?_
    rw [← he0, h2, map_one, coe_one]
  refine ⟨e.symm (π y), ?_⟩
  refine Nat.dvd_antisymm ((orderOf_map_dvd (e.symm : _ →* S) (π y)).trans (orderOf_map_dvd π y)) ?_
  refine orderOf_dvd_of_pow_eq_one ?_
  have h1 : π (y ^ orderOf (e.symm (π y))) = 1 := by
    refine e.symm.injective ?_
    rw [map_pow, map_pow, pow_orderOf_eq_one, map_one]
  exact key _ ((QuotientGroup.eq_one_iff _).1 h1) (by rw [coe_pow]; exact pow_fix hy _)

/-- The block matrix with the blocks `M`, `1`. -/
def m23 {F : Type} [Field F] (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 3) (Fin 3) F :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, 1]

theorem m23_mul {F : Type} [Field F] (M N : Matrix (Fin 2) (Fin 2) F) : m23 (M * N) = m23 M * m23 N := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [m23, Matrix.mul_apply, Fin.sum_univ_succ]

theorem m23_one {F : Type} [Field F] : m23 (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [m23]

theorem m23_det {F : Type} [Field F] (M : Matrix (Fin 2) (Fin 2) F) : (m23 M).det = M.det := by
  rw [m23, det_fin_three, det_fin_two]; simp

/-- `SL₂ → SL₃`. -/
def sl23 (F : Type) [Field F] : SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup (Fin 3) F where
  toFun g := ⟨m23 g.1, (m23_det _).trans g.2⟩
  map_one' := Subtype.ext m23_one
  map_mul' a b := Subtype.ext (m23_mul a.1 b.1)

theorem sl23_injective (F : Type) [Field F] : Function.Injective (sl23 F) := by
  intro a b h
  have h1 : m23 a.1 = m23 b.1 := congrArg Subtype.val h
  refine Subtype.ext ?_
  ext i k
  fin_cases i <;> fin_cases k
  · exact congrFun (congrFun h1 0) 0
  · exact congrFun (congrFun h1 0) 1
  · exact congrFun (congrFun h1 1) 0
  · exact congrFun (congrFun h1 1) 1

theorem sl23_fix {F : Type} [Field F] (g : SpecialLinearGroup (Fin 2) F) :
    (sl23 F g : Matrix (Fin 3) (Fin 3) F) *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
  change m23 g.1 *ᵥ _ = _
  ext i
  fin_cases i <;> simp [m23, mulVec, dotProduct, Fin.sum_univ_succ]

theorem rPart_eq_of_odd {p m g n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : g ∣ 2) (hm : m ≠ 0)
    (h : m * g = n) : rPart p n = rPart p m := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have h2 : rPart p g = 1 := rPart_one_of fun h1 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h1.trans hg))
  rw [← h, rPart_mul hm hg0, h2, mul_one]

/-- The elements in the case of `SL₃(q)`. -/
theorem elts_SL (hDi : Ext_Dickson) (F : Type) [Field F] [Finite F] (h3 : 3 ≤ Nat.card F) {c : ℕ}
    (hc : c = Nat.card F - 1 ∨ c = Nat.card F + 1) :
    ∃ (y : SpecialLinearGroup (Fin 3) F) (v : Fin 3 → F), v ≠ 0 ∧
      (y : Matrix (Fin 3) (Fin 3) F) *ᵥ v = v ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → rPart p c ≤ rPart p (orderOf y) := by
  have hv : (![0, 0, 1] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  rcases h3.lt_or_eq with h4 | h4
  · obtain ⟨x, hx⟩ : ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
        orderOf x * Nat.gcd 2 (Nat.card F - 1) = c := by
      rcases hc with rfl | rfl
      · exact (psl2_elts hDi F h4).1
      · exact (psl2_elts hDi F h4).2
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    refine ⟨sl23 F g, _, hv, sl23_fix g, fun p hp hp2 ↦ ?_⟩
    rw [orderOf_injective _ (sl23_injective F),
      rPart_eq_of_odd hp hp2 (Nat.gcd_dvd_left _ _) (orderOf_pos _).ne' hx]
    exact rPart_mono hp (orderOf_pos g).ne' (orderOf_map_dvd _ g)
  · refine ⟨1, _, hv, one_mulVec _, fun p hp hp2 ↦ ?_⟩
    have h5 : c ∣ 2 ^ 2 := by rw [← h4] at hc; rcases hc with rfl | rfl <;> norm_num
    rw [rPart_one_of fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow (h.trans h5)))]
    exact rPart_pos hp _

section SU
variable {K : Type} [Field K] {σ : K →+* K}

/-- The matrix acting on the plane of the first and the last coordinate. -/
def suMat (A B C D : K) : Matrix (Fin 3) (Fin 3) K := !![A, 0, B; 0, 1, 0; C, 0, D]

theorem suMat_mulVec (A B C D : K) (x : Fin 3 → K) :
    suMat A B C D *ᵥ x = ![A * x 0 + B * x 2, x 1, C * x 0 + D * x 2] := by
  ext i
  fin_cases i <;> simp [suMat, mulVec, dotProduct, Fin.sum_univ_succ]

theorem suMat_mem {A B C D : K} (hA : σ A = A) (hB : σ B = -B) (hC : σ C = -C) (hD : σ D = D)
    (h1 : A * D - B * C = 1) :
    ∃ y : (qA K 1).specialIsometryGroup σ, (y.1 : Matrix (Fin 3) (Fin 3) K) = suMat A B C D := by
  have hdet : (suMat A B C D).det = 1 := by
    rw [suMat, det_fin_three]; simp; linear_combination h1
  refine ⟨⟨⟨suMat A B C D, hdet⟩, mem_specialIsometryGroup_iff.2
    (transpose_map_mul_mul_eq_self fun x y ↦ ?_)⟩, rfl⟩
  change bf (qA K 1) σ (suMat A B C D *ᵥ x) (suMat A B C D *ᵥ y) = bf (qA K 1) σ x y
  rw [bf_qA, bf_qA, suMat_mulVec, suMat_mulVec]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have r0 : Fin.rev (0 : Fin 3) = 2 := rfl
  have r1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have r2 : Fin.rev (2 : Fin 3) = 0 := rfl
  simp [r0, r1, r2, hA, hB, hC, hD]
  linear_combination (σ (x 0) * y 2 + σ (x 2) * y 0) * h1

theorem suMat_pow {A B C D s z : K} (h1 : A + B * s = z) (h2 : C + D * s = z * s) {n : ℕ}
    (h : suMat A B C D ^ n = 1) : z ^ n = 1 := by
  have h3 : ∀ n : ℕ, suMat A B C D ^ n *ᵥ ![1, 0, s] = z ^ n • ![1, 0, s] := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h4 : suMat A B C D *ᵥ ![1, 0, s] = z • ![1, 0, s] := by
        rw [suMat_mulVec]
        ext i; fin_cases i <;> simp [h1, h2]
      rw [pow_succ, ← mulVec_mulVec, h4, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h5 := congrFun (h3 n) 0
  rw [h, one_mulVec] at h5
  simpa using h5.symm

/-- The elements in the case of `SU₃(q)`. -/
theorem elts_SU [Finite K] {q : ℕ} (hq : 2 ≤ q) (hK : Nat.card K = q ^ 2) (hσq : ∀ t, σ t = t ^ q)
    (hσ : Function.Involutive σ) {c : ℕ} (hc : c = q - 1 ∨ c = q + 1) :
    ∃ (y : (qA K 1).specialIsometryGroup σ) (v : Fin 3 → K), v ≠ 0 ∧
      (y.1 : Matrix (Fin 3) (Fin 3) K) *ᵥ v = v ∧ c ∣ orderOf y := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hcard : Nat.card Kˣ = (q - 1) * (q + 1) := by
    rw [Nat.card_units, hK, mul_comm]; simpa using Nat.sq_sub_sq q 1
  rw [hcard] at hg
  have hv : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have fin : ∀ {A B C D s : K} {z : Kˣ}, σ A = A → σ B = -B → σ C = -C → σ D = D →
      A * D - B * C = 1 → A + B * s = z → C + D * s = z * s → c = orderOf z →
      ∃ (y : (qA K 1).specialIsometryGroup σ) (v : Fin 3 → K), v ≠ 0 ∧
        (y.1 : Matrix (Fin 3) (Fin 3) K) *ᵥ v = v ∧ c ∣ orderOf y := by
    intro A B C D s z a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨y, hy⟩ := suMat_mem a1 a2 a3 a4 a5
    refine ⟨y, _, hv, ?_, ?_⟩
    · rw [hy, suMat_mulVec]; ext i; fin_cases i <;> simp
    · rw [a8]
      refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
      push_cast
      refine suMat_pow a6 a7 ?_
      have h9 : ((y ^ orderOf y).1 : Matrix (Fin 3) (Fin 3) K) = 1 := by rw [pow_orderOf_eq_one]; rfl
      rw [← hy]
      exact (Matrix.SpecialLinearGroup.coe_pow y.1 (orderOf y)).symm.trans h9
  rcases hc with hc | hc
  · -- `z ∈ F_q`
    have h1 : orderOf (g ^ (q + 1)) = q - 1 := by
      rw [orderOf_pow_of_dvd (by omega) (hg ▸ dvd_mul_left _ _), hg]
      exact Nat.mul_div_cancel _ (by omega)
    set z := g ^ (q + 1)
    have h2 : σ (z : K) = z := by
      have h3 : z ^ (q - 1) = 1 := by rw [← h1, pow_orderOf_eq_one]
      have h4 : z ^ q = z := by
        rw [show q = (q - 1) + 1 by omega, pow_succ, h3, one_mul]
      rw [hσq]; exact_mod_cast congrArg Units.val h4
    refine fin (A := z) (B := 0) (C := 0) (D := (z : K)⁻¹) (s := 0) (z := z) h2 (by simp) (by simp)
      (by rw [map_inv₀, h2]) ?_ (by simp) (by simp) (hc.trans h1.symm)
    rw [mul_inv_cancel₀ z.ne_zero]; ring
  · have h1 : orderOf (g ^ (q - 1)) = q + 1 := by
      rw [orderOf_pow_of_dvd (by omega) (hg ▸ dvd_mul_right _ _), hg]
      exact Nat.mul_div_cancel_left _ (by omega)
    set z := g ^ (q - 1)
    have hz : σ (z : K) = (z : K)⁻¹ := by
      have h3 : z ^ q * z = 1 := by rw [← pow_succ, ← h1, pow_orderOf_eq_one]
      rw [hσq, ← mul_eq_one_iff_eq_inv₀ z.ne_zero, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h3,
        Units.val_one]
    have hz' : σ (z : K)⁻¹ = z := by rw [map_inv₀, hz, inv_inv]
    -- an element of nonzero trace
    obtain ⟨s, hs⟩ : ∃ s : K, s + σ s ≠ 0 := by
      by_contra hall
      push Not at hall
      have h4 : (2 : K) = 0 := by have := hall 1; rwa [map_one, one_add_one_eq_two] at this
      have h5 : σ (g : K) = g := by
        have := hall g
        linear_combination this - (g : K) * h4
      have h6 : g ^ q = g := Units.ext (by push_cast; rw [← hσq]; exact h5)
      have h7 : g ^ (q - 1) = 1 := by
        have h8 : g ^ (q - 1) * g = 1 * g := by
          rw [← pow_succ, show q - 1 + 1 = q by omega, h6, one_mul]
        exact mul_right_cancel h8
      have h9 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h7)
      rw [hg] at h9
      have h10 : (q - 1) * 3 ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    set r := σ s with hr
    have hrs : σ r = s := hσ s
    set δ := s + r with hδ
    have hδσ : σ δ = δ := by rw [hδ, map_add, hrs, ← hr, add_comm]
    have hz0 : (z : K) ≠ 0 := z.ne_zero
    refine fin (A := (z * r + (z : K)⁻¹ * s) / δ) (B := (z - (z : K)⁻¹) / δ)
      (C := (z - (z : K)⁻¹) * s * r / δ) (D := (z * s + (z : K)⁻¹ * r) / δ) (s := s) (z := z)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hc.trans h1.symm)
    · rw [map_div₀, map_add, map_mul, map_mul, hz, hz', hrs, hδσ, ← hr]; ring
    · rw [map_div₀, map_sub, hz, hz', hδσ]; ring
    · rw [map_div₀, map_mul, map_mul, map_sub, hz, hz', hδσ, hrs, ← hr]; ring
    · rw [map_div₀, map_add, map_mul, map_mul, hz, hz', hrs, hδσ, ← hr]; ring
    · field_simp
      rw [hδ]; ring
    · field_simp
      rw [hδ]; ring
    · field_simp
      rw [hδ]; ring

end SU

end Kourovka.Blueprint.TD
