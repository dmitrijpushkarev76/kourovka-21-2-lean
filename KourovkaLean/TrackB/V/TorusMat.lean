import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# The torus `(k^*)^r` and integral matrices

`card_ker`: the number of `s` in `(k^*)^r` with `N s = 1` is `|det N|`.
`torus_general`: `|T^F| = |det(q M - 1)|` for a twisted torus `T`, with an integral matrix `M` that
permutes the weights. No comparison with an abstract character group.
-/

namespace Kourovka.Blueprint.TB5

open TauCeti Matrix

section
variable {k : Type} [Field k] {r : ℕ}

theorem tc_apply (s : Fin r → kˣ) (v : Fin r → ℤ) : torusCharacter s v = ∏ j, s j ^ v j :=
  torusCharacter_def s v

/-- The endomorphism of `(k^*)^r` with the matrix `M`. -/
def act (M : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → kˣ) : Fin r → kˣ :=
  fun j ↦ torusCharacter s fun l ↦ M j l

theorem tc_act (M : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → kˣ) (v : Fin r → ℤ) :
    torusCharacter (act M s) v = torusCharacter s (v ᵥ* M) := by
  have h1 : v ᵥ* M = ∑ j, v j • fun l ↦ M j l := by
    ext c; simp [Matrix.vecMul, dotProduct]
  rw [h1, torusCharacter_sum, tc_apply]
  exact Finset.prod_congr rfl fun j _ ↦ (torusCharacter_zsmul s (fun l ↦ M j l) (v j)).symm

/-- The kernel of an integral matrix on `(k^*)^r`. -/
theorem card_ker [IsAlgClosed k] (N : Matrix (Fin r) (Fin r) ℤ) (h0 : ((N.det : ℤ) : k) ≠ 0) :
    Nat.card {s : Fin r → kˣ // act N s = 1} = N.det.natAbs := by
  classical
  have hdet : N.det ≠ 0 := by intro h; rw [h] at h0; exact h0 (by simp)
  let f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) := N.vecMulLinear
  have hfa : ∀ v, f v = v ᵥ* N := fun v ↦ rfl
  have hfm : f = Matrix.toLin' Nᵀ := by
    refine LinearMap.ext fun v ↦ ?_
    rw [hfa, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  have hfdet : LinearMap.det f = N.det := by
    rw [hfm, LinearMap.det_toLin', Matrix.det_transpose]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv ↦ Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  let L : Submodule ℤ (Fin r → ℤ) := LinearMap.range f
  let e : (Fin r → ℤ) ≃ₗ[ℤ] L := LinearEquiv.ofInjective f hinj
  have hcard : N.det.natAbs = Nat.card ((Fin r → ℤ) ⧸ L) := by
    rw [← Submodule.natAbs_det_equiv L e, ← hfdet]
    congr 2
  let G := (Fin r → ℤ) ⧸ L
  have hG0 : Nat.card G ≠ 0 := by rw [← hcard]; exact Int.natAbs_ne_zero.2 hdet
  haveI : Finite G := Nat.finite_of_card_ne_zero hG0
  haveI : NeZero ((Monoid.exponent (Multiplicative G) : ℕ) : k) := ⟨fun h ↦ h0 (by
    have h1 : Monoid.exponent (Multiplicative G) ∣ N.det.natAbs := by
      rw [hcard]; exact Group.exponent_dvd_nat_card
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 h1
    rw [hc, Int.cast_mul, Int.cast_natCast, h, zero_mul])⟩
  have h2 := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) k
  rw [hcard, ← show Nat.card (Multiplicative G) = Nat.card G from rfl, ← h2]
  -- `s ↦ (v ↦ ∏ s_j^{v_j})`
  have hker : ∀ s : Fin r → kˣ, act N s = 1 → ∀ v ∈ L, torusCharacter s v = 1 := by
    rintro s hs _ ⟨v, rfl⟩
    rw [hfa, ← tc_act, hs, torusCharacter_one]
  let φ : {s : Fin r → kˣ // act N s = 1} → (Multiplicative G →* kˣ) := fun s ↦
    AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift L.toAddSubgroup
      ({ toFun := fun v ↦ Additive.ofMul (torusCharacter s.1 v)
         map_zero' := by rw [torusCharacter_zero]; rfl
         map_add' := fun a b ↦ by rw [torusCharacter_add]; rfl } : (Fin r → ℤ) →+ Additive kˣ)
      fun v hv ↦ congrArg Additive.ofMul (hker s.1 s.2 v hv))
  have hφ : ∀ s v, φ s (Multiplicative.ofAdd (Submodule.Quotient.mk v)) = torusCharacter s.1 v :=
    fun s v ↦ rfl
  refine Nat.card_congr (Equiv.ofBijective φ ⟨fun s t hst ↦ ?_, fun ψ ↦ ?_⟩)
  · refine Subtype.ext (funext fun j ↦ ?_)
    have h3 := DFunLike.congr_fun hst (Multiplicative.ofAdd (Submodule.Quotient.mk (Pi.single j 1)))
    rw [hφ, hφ, torusCharacter_single, torusCharacter_single, zpow_one, zpow_one] at h3
    exact h3
  · let ψ' : Multiplicative (Fin r → ℤ) →* kˣ :=
      ψ.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' L.toAddSubgroup))
    have key : ∀ v : Fin r → ℤ, torusCharacter (fun j ↦ ψ' (Multiplicative.ofAdd (Pi.single j 1))) v =
        ψ' (Multiplicative.ofAdd v) := by
      intro v
      rw [tc_apply]
      have h3 : v = ∑ j, v j • (Pi.single j 1 : Fin r → ℤ) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [h3]
      rw [ofAdd_sum, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ofAdd_zsmul, map_zpow]
    refine ⟨⟨fun j ↦ ψ' (Multiplicative.ofAdd (Pi.single j 1)), funext fun j ↦ ?_⟩, ?_⟩
    · rw [act, key, Pi.one_apply]
      have h4 : (Submodule.Quotient.mk (fun l ↦ N j l) : G) = 0 :=
        (Submodule.Quotient.mk_eq_zero L).2 ⟨Pi.single j 1, by rw [hfa, Matrix.single_one_vecMul]; rfl⟩
      change ψ (Multiplicative.ofAdd (Submodule.Quotient.mk (fun l ↦ N j l) : G)) = 1
      rw [h4]; exact map_one ψ
    · refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective L (Multiplicative.toAdd x)
      have h5 : x = Multiplicative.ofAdd (Submodule.Quotient.mk v) := by rw [hv]; rfl
      rw [h5, hφ, key]; rfl

/-- A map of `(k^*)^r` that permutes the characters `w_i` comes from an integral matrix. -/
theorem matrix_of_perm [Infinite k] {m : ℕ} {w : Fin m → Fin r → ℤ}
    (hw : Submodule.span ℤ (Set.range w) = ⊤) {f : (Fin r → kˣ) → Fin r → kˣ}
    {σ : Equiv.Perm (Fin m)} (h : ∀ s i, torusCharacter (f s) (w i) = torusCharacter s (w (σ i))) :
    ∃ M : Matrix (Fin r) (Fin r) ℤ, (∀ s, f s = act M s) ∧ ∀ i, w i ᵥ* M = w (σ i) := by
  classical
  have h1 : ∀ j, ∃ c : Fin m → ℤ, ∑ i, c i • w i = Pi.single j 1 := fun j ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hw ▸ Submodule.mem_top)
  choose c hc using h1
  let M : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun j ↦ ∑ i, c j i • w (σ i)
  have h2 : ∀ s, f s = act M s := by
    intro s
    funext j
    change f s j = torusCharacter s (∑ i, c j i • w (σ i))
    have h3 : f s j = torusCharacter (f s) (∑ i, c j i • w i) := by
      rw [hc, torusCharacter_single, zpow_one]
    rw [h3, torusCharacter_sum, torusCharacter_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [torusCharacter_zsmul, torusCharacter_zsmul, h]
  refine ⟨M, h2, fun i ↦ ?_⟩
  by_contra hne
  obtain ⟨s, hs⟩ := exists_torusCharacter_ne (K := k) hne
  exact hs (by rw [← tc_act, ← h2, h])

theorem act_mul (M : Matrix (Fin r) (Fin r) ℤ) (π : Equiv.Perm (Fin r)) (q : ℕ) (s : Fin r → kˣ) :
    act M (fun i ↦ s (π i) ^ q) = act ((q : ℤ) • M.submatrix id π.symm) s := by
  funext j
  rw [act, act, tc_apply, tc_apply]
  refine Eq.trans ?_ (Equiv.prod_comp π fun l ↦ s l ^ ((q : ℤ) • M.submatrix id π.symm) j l)
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  change (s (π l) ^ q) ^ M j l = s (π l) ^ ((q : ℤ) * M j (π.symm (π l)))
  rw [Equiv.symm_apply_apply, zpow_mul, zpow_natCast]

/-- **`|T^F|` for a twisted torus.** `θ` is the split torus of `X`, `F` acts on it as `q` times the
permutation `π` of the coordinates, and elements of the normalizer permute the characters `w_i`. -/
theorem torus_general [IsAlgClosed k] {X : Type} [Group X] (F : X →* X) (θ : (Fin r → kˣ) →* X)
    (hθ : Function.Injective θ) (π : Equiv.Perm (Fin r)) {q : ℕ} (hq : 0 < q) (hqk : (q : k) = 0)
    (hF : ∀ s, F (θ s) = θ (fun i ↦ s (π i) ^ q)) {m : ℕ} {w : Fin m → Fin r → ℤ}
    (hw : Submodule.span ℤ (Set.range w) = ⊤)
    (hperm : ∀ n : X, ∃ σ : Equiv.Perm (Fin m), ∀ s s', n * θ s * n⁻¹ = θ s' →
      ∀ i, torusCharacter s' (w i) = torusCharacter s (w (σ i)))
    (g : X) (hT : (θ.range.map (MulAut.conj g).toMonoidHom).map F =
      θ.range.map (MulAut.conj g).toMonoidHom) :
    ∃ (M : Matrix (Fin r) (Fin r) ℤ) (σ : Equiv.Perm (Fin m)), (∀ i, w i ᵥ* M = w (σ i)) ∧
      Nat.card ↥(θ.range.map (MulAut.conj g).toMonoidHom ⊓ F.eqLocus (MonoidHom.id X)) =
        ((q : ℤ) • M.submatrix id π.symm - 1).det.natAbs := by
  classical
  haveI : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨n, hn⟩ : ∃ n, n = g⁻¹ * F g := ⟨_, rfl⟩
  have hsurj : ∀ u : Fin r → kˣ, ∃ s : Fin r → kˣ, (fun i ↦ s (π i) ^ q) = u := by
    intro u
    have h1 : ∀ i, ∃ t : kˣ, t ^ q = u i := by
      intro i
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((u i : kˣ) : k) hq
      have ht0 : t ≠ 0 := by
        rintro rfl; rw [zero_pow hq.ne'] at ht; exact (u i).ne_zero ht.symm
      exact ⟨Units.mk0 t ht0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht)⟩
    choose t ht using h1
    exact ⟨fun i ↦ t (π.symm i), funext fun i ↦ by
      change t (π.symm (π i)) ^ q = u i
      rw [Equiv.symm_apply_apply, ht]⟩
  have hFg : ∀ s, F (g * θ s * g⁻¹) = g * (n * θ (fun i ↦ s (π i) ^ q) * n⁻¹) * g⁻¹ := by
    intro s
    rw [map_mul, map_mul, map_inv, hF, hn]; group
  have hnorm : ∀ u, ∃ u', n * θ u * n⁻¹ = θ u' := by
    intro u
    obtain ⟨s, hs⟩ := hsurj u
    have h1 : F (g * θ s * g⁻¹) ∈ θ.range.map (MulAut.conj g).toMonoidHom := by
      rw [← hT]
      exact Subgroup.mem_map_of_mem F ⟨θ s, ⟨s, rfl⟩, rfl⟩
    rw [hFg, hs] at h1
    obtain ⟨_, ⟨u', rfl⟩, h2⟩ := h1
    refine ⟨u', ?_⟩
    have h3 : g * θ u' * g⁻¹ = g * (n * θ u * n⁻¹) * g⁻¹ := h2
    exact (mul_left_cancel (mul_right_cancel h3)).symm
  choose f hf using hnorm
  obtain ⟨σ, hσ⟩ := hperm n
  obtain ⟨M, hM1, hM2⟩ := matrix_of_perm hw (f := f) (σ := σ) fun s i ↦ hσ s (f s) (hf s) i
  refine ⟨M, σ, hM2, ?_⟩
  set A := (q : ℤ) • M.submatrix id π.symm with hA
  have hfix : ∀ s, F (g * θ s * g⁻¹) = g * θ s * g⁻¹ ↔ act (A - 1) s = 1 := by
    intro s
    rw [hFg, hf, hM1, act_mul, ← hA]
    have h1 : act (A - 1) s = act A s * s⁻¹ := by
      funext j
      change torusCharacter s ((fun l ↦ A j l) - fun l ↦ (1 : Matrix (Fin r) (Fin r) ℤ) j l) = _
      rw [torusCharacter_sub]
      have h2 : (fun l ↦ (1 : Matrix (Fin r) (Fin r) ℤ) j l) = Pi.single j 1 := by
        ext c; rw [Matrix.one_apply, Pi.single_apply]; simp [eq_comm]
      rw [h2, torusCharacter_single, zpow_one, div_eq_mul_inv]; rfl
    rw [h1, mul_inv_eq_one]
    constructor
    · intro h2; exact hθ (mul_left_cancel (mul_right_cancel h2))
    · intro h2; rw [h2]
  have hdet : (((A - 1).det : ℤ) : k) ≠ 0 := by
    have h1 : (((A - 1).det : ℤ) : k) = ((A - 1).map (Int.castRingHom k)).det :=
      RingHom.map_det (Int.castRingHom k) (A - 1)
    have h2 : (A - 1).map (Int.castRingHom k) = -1 := by
      ext i j
      rw [Matrix.map_apply, Matrix.sub_apply, hA, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
      have h3 : (Int.castRingHom k) (q : ℤ) = 0 := by simp [hqk]
      rw [h3, zero_mul, zero_sub, Matrix.neg_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [h1, h2, Matrix.det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [← card_ker (A - 1) hdet]
  refine (Nat.card_congr (Equiv.ofBijective (fun s : {s : Fin r → kˣ // act (A - 1) s = 1} ↦
    (⟨g * θ s.1 * g⁻¹, ⟨θ s.1, ⟨s.1, rfl⟩, rfl⟩, (hfix s.1).2 s.2⟩ :
      ↥(θ.range.map (MulAut.conj g).toMonoidHom ⊓ F.eqLocus (MonoidHom.id X))))
      ⟨fun a b hab ↦ ?_, ?_⟩)).symm
  · have h1 : g * θ a.1 * g⁻¹ = g * θ b.1 * g⁻¹ := congrArg Subtype.val hab
    exact Subtype.ext (hθ (mul_left_cancel (mul_right_cancel h1)))
  · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, h1⟩
    exact ⟨⟨s, (hfix s).1 h1⟩, rfl⟩

/-- An invertible matrix that normalizes a group of diagonal matrices permutes the characters. -/
theorem perm_of_diag {n : ℕ} (g : GL (Fin n) k) : ∃ σ : Equiv.Perm (Fin n),
    (∀ i, (g : Matrix (Fin n) (Fin n) k) (σ i) i ≠ 0) ∧
    ∀ (a b : Fin n → kˣ), g * Matrix.GeneralLinearGroup.diagonal a * g⁻¹ =
      Matrix.GeneralLinearGroup.diagonal b → ∀ i, b (σ i) = a i := by
  classical
  have h1 : (g : Matrix (Fin n) (Fin n) k).det ≠ 0 := by
    have h2 := (Matrix.isUnits_det_units g).ne_zero
    exact h2
  rw [Matrix.det_apply] at h1
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h2 : ∀ i, (g : Matrix (Fin n) (Fin n) k) (σ i) i ≠ 0 := fun i h3 ↦ hσ (by
    rw [show ∏ i, (g : Matrix (Fin n) (Fin n) k) (σ i) i = 0 from
      Finset.prod_eq_zero (Finset.mem_univ i) h3, smul_zero])
  refine ⟨σ, h2, fun a b hab i ↦ ?_⟩
  have h4 : g * Matrix.GeneralLinearGroup.diagonal a = Matrix.GeneralLinearGroup.diagonal b * g := by
    rw [← hab]; group
  have h3 : ((g : Matrix (Fin n) (Fin n) k) * Matrix.diagonal fun i ↦ (a i : k)) =
      (Matrix.diagonal fun i ↦ (b i : k)) * (g : Matrix (Fin n) (Fin n) k) := by
    have h5 : ∀ c : Fin n → kˣ, ((Matrix.GeneralLinearGroup.diagonal c : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k) = Matrix.diagonal fun i ↦ (c i : k) := fun c ↦ by
      ext i j
      rw [Matrix.GeneralLinearGroup.coe_diagonal_apply]
    rw [← h5, ← h5]
    exact congrArg Units.val h4
  have h6 := congrFun (congrFun h3 (σ i)) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h6
  exact Units.ext (mul_right_cancel₀ (h2 i) h6).symm
end

end Kourovka.Blueprint.TB5
