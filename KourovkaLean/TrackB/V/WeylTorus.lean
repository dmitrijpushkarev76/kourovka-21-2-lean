import KourovkaLean.TrackB.V.TorusMat
import KourovkaLean.TrackB.V.WeylE6
import KourovkaLean.TrackB.V.WeylE7
import KourovkaLean.TrackB.IV.TorInj
import TauCeti.Algebra.Lie.E6.DoubledMinuscule.StandardComodule

/-!
# The matrix of `F` on the twisted tori of `E6`, `E7`, `2E6`

`|T^F| = |det(q M - 1)|` with an integral matrix `M` that permutes the 27, resp. 56 weights; for `2E6`
`-M` permutes the 27 weights.
-/

namespace Kourovka.Blueprint.TB5

open Allowed Matrix TauCeti TauCeti.DynkinType
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

theorem hperm_of {k X : Type} [Field k] [Group X] {n r : ℕ} (ρ : X →* GL (Fin n) k)
    (θ : (Fin r → kˣ) →* X) (w : Fin n → Fin r → ℤ)
    (h : ∀ s, ρ (θ s) = Matrix.GeneralLinearGroup.diagonal fun i ↦ torusCharacter s (w i)) (x : X) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, (ρ x : Matrix (Fin n) (Fin n) k) (σ i) i ≠ 0) ∧
      ∀ s s', x * θ s * x⁻¹ = θ s' → ∀ i, torusCharacter s' (w (σ i)) = torusCharacter s (w i) := by
  obtain ⟨σ, h1, h2⟩ := perm_of_diag (ρ x)
  refine ⟨σ, h1, fun s s' hs i ↦ ?_⟩
  refine h2 (fun i ↦ torusCharacter s (w i)) (fun i ↦ torusCharacter s' (w i)) ?_ i
  rw [← h, ← h, ← hs, map_mul, map_mul, map_inv]

theorem card_zero (d : ValidLieTypeIndex) : ((d.val.fieldOrder : ℕ) : d.Closure) = 0 := by
  rw [d.val.fieldOrder_eq_characteristic_pow, Nat.cast_pow, CharP.cast_eq_zero]
  exact zero_pow d.val.fieldExponent_pos.ne'

theorem fo_pos (d : ValidLieTypeIndex) : 0 < d.val.fieldOrder := by
  rw [d.val.fieldOrder_eq_characteristic_pow]; exact pow_pos d.val.characteristic_prime.pos _

/-! ### `E6` -/

theorem tor_E6_aux (D : TypeE6LieIndex) (T : Subgroup D.AmbientGroup)
    (hT : ∃ g, T = D.weightTorus.range.map (MulAut.conj g).toMonoidHom)
    (hs : T.map D.steinberg = T) :
    ∃ (M : Matrix (Fin 6) (Fin 6) ℤ) (σ : Equiv.Perm (Fin 27)),
      (∀ i, e6MinusculeWeight i ᵥ* M = e6MinusculeWeight (σ i)) ∧
      Nat.card ↥(T ⊓ fixedSubgroup D.steinberg) = ((D.val.val.fieldOrder : ℤ) • M - 1).det.natAbs := by
  obtain ⟨g, rfl⟩ := hT
  let θ := E6Minuscule.weightTorusPoints D.val.Closure
  have h1 : ∀ s : Fin 6 → D.val.Closureˣ, D.weightTorus (fun i ↦ s (finCongr D.rank_eq_six i)) = θ s :=
    fun s ↦ by rw [D.weightTorus_apply]; congr 1
  have hr : D.weightTorus.range = θ.range := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (D.weightTorus_apply s).symm⟩
    · rintro ⟨s, rfl⟩; exact ⟨_, h1 s⟩
  rw [hr] at hs ⊢
  obtain ⟨M, σ, a, b⟩ := torus_general (k := D.val.Closure) D.steinberg θ (TB4.inj_E6 _) 1
    (fo_pos D.val) (card_zero D.val) (fun s ↦ by
      rw [← h1, D.steinberg_weightTorus, ← h1]; rfl) span_range_e6MinusculeWeight_eq_top (fun x ↦ by
      obtain ⟨σ, -, h2⟩ := hperm_of (Subgroup.subtype _) θ e6MinusculeWeight (fun s ↦ by
        rw [Subgroup.coe_subtype, E6Minuscule.coe_weightTorusPoints,
          UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, E6Minuscule.weightTable_weight]) x
      exact ⟨σ.symm, fun s s' h3 i ↦ by
        have := h2 s s' h3 (σ.symm i)
        rwa [Equiv.apply_symm_apply] at this⟩) g hs
  exact ⟨M, σ, a, b⟩

theorem tor_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ (M : Matrix (Fin 6) (Fin 6) ℤ) (σ : Equiv.Perm (Fin 27)),
      (∀ i, e6MinusculeWeight i ᵥ* M = e6MinusculeWeight (σ i)) ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = ((q.card : ℤ) • M - 1).det.natAbs := by
  obtain ⟨h1, h2⟩ := hT
  rw [IsAmbientTorus, ValidLieTypeIndex.weightTorus_E6] at h1
  rw [ambientFixed]
  rw [ValidLieTypeIndex.steinberg_E6, GraphTwistedIndex.steinberg_E6] at h2 ⊢
  exact tor_E6_aux ⟨⟨_, hv⟩, by simp⟩ T h1 h2

/-! ### `E7` -/

theorem tor_E7_aux (D : TypeE7LieIndex) (T : Subgroup D.AmbientGroup)
    (hT : ∃ g, T = D.weightTorus.range.map (MulAut.conj g).toMonoidHom)
    (hs : T.map D.steinberg = T) :
    ∃ (M : Matrix (Fin 7) (Fin 7) ℤ) (σ : Equiv.Perm (Fin 56)),
      (∀ i, e7MinusculeWeight i ᵥ* M = e7MinusculeWeight (σ i)) ∧
      Nat.card ↥(T ⊓ fixedSubgroup D.steinberg) = ((D.val.val.fieldOrder : ℤ) • M - 1).det.natAbs := by
  obtain ⟨g, rfl⟩ := hT
  let θ := E7Minuscule.weightTorusPoints D.val.Closure
  have h1 : ∀ s : Fin 7 → D.val.Closureˣ, D.weightTorus (fun i ↦ s (finCongr D.rank_eq_seven i)) = θ s :=
    fun s ↦ by rw [D.weightTorus_apply]; congr 1
  have hr : D.weightTorus.range = θ.range := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (D.weightTorus_apply s).symm⟩
    · rintro ⟨s, rfl⟩; exact ⟨_, h1 s⟩
  rw [hr] at hs ⊢
  obtain ⟨M, σ, a, b⟩ := torus_general (k := D.val.Closure) D.steinberg θ (TB4.inj_E7 _) 1
    (fo_pos D.val) (card_zero D.val) (fun s ↦ by
      rw [← h1, D.steinberg_weightTorus, ← h1]; rfl) span_range_e7MinusculeWeight_eq_top (fun x ↦ by
      obtain ⟨σ, -, h2⟩ := hperm_of (Subgroup.subtype _) θ e7MinusculeWeight (fun s ↦ by
        rw [Subgroup.coe_subtype, E7Minuscule.coe_weightTorusPoints,
          UniversalEnvelopingAlgebra.kostantTorusMatrix_apply]) x
      exact ⟨σ.symm, fun s s' h3 i ↦ by
        have := h2 s s' h3 (σ.symm i)
        rwa [Equiv.apply_symm_apply] at this⟩) g hs
  exact ⟨M, σ, a, b⟩

theorem tor_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ (M : Matrix (Fin 7) (Fin 7) ℤ) (σ : Equiv.Perm (Fin 56)),
      (∀ i, e7MinusculeWeight i ᵥ* M = e7MinusculeWeight (σ i)) ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = ((q.card : ℤ) • M - 1).det.natAbs := by
  obtain ⟨h1, h2⟩ := hT
  rw [IsAmbientTorus, ValidLieTypeIndex.weightTorus_E7] at h1
  rw [ambientFixed]
  rw [ValidLieTypeIndex.steinberg_E7, GraphTwistedIndex.steinberg_E7] at h2 ⊢
  exact tor_E7_aux ⟨⟨_, hv⟩, by simp⟩ T h1 h2

/-! ### `2E6` -/

/-- An element of the group preserves the two summands of degree 27. -/
theorem block_zero {k : Type} [Field k] (x : E6DoubledMinuscule.points k) (a b : Fin 27) :
    ((x : GL (Fin 54) k) : Matrix (Fin 54) (Fin 54) k) (E6DoubledMinuscule.matrixIndexEquiv (.inr b))
      (E6DoubledMinuscule.matrixIndexEquiv (.inl a)) = 0 := by
  have h1 := E6DoubledMinuscule.points_mulVec_mem k (E6DoubledMinuscule.summandSubcomodule k false) x
    (w := Pi.single (E6DoubledMinuscule.matrixIndexEquiv (.inl a)) 1) (by
      rw [E6DoubledMinuscule.mem_summandSubcomodule]
      intro c hc
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact hc (by simp))
  rw [E6DoubledMinuscule.mem_summandSubcomodule] at h1
  have h2 := h1 (E6DoubledMinuscule.matrixIndexEquiv (.inr b)) (by simp)
  rwa [Matrix.mulVec_single_one] at h2

theorem tor_2E6_aux (D : TypeTwistedE6LieIndex) (T : Subgroup D.AmbientGroup)
    (hT : ∃ g, T = D.weightTorus.range.map (MulAut.conj g).toMonoidHom)
    (hs : T.map D.steinberg = T) :
    ∃ (M : Matrix (Fin 6) (Fin 6) ℤ) (σ : Equiv.Perm (Fin 27)),
      (∀ i, e6MinusculeWeight i ᵥ* M = -e6MinusculeWeight (σ i)) ∧
      Nat.card ↥(T ⊓ fixedSubgroup D.steinberg) = ((D.val.val.fieldOrder : ℤ) • M - 1).det.natAbs := by
  obtain ⟨g, rfl⟩ := hT
  let θ := E6DoubledMinuscule.weightTorusPoints D.val.Closure
  have h1 : ∀ s : Fin 6 → D.val.Closureˣ, D.weightTorus (fun i ↦ s (finCongr D.rank_eq_six i)) = θ s :=
    fun s ↦ by rw [D.weightTorus_apply]; congr 1
  have hr : D.weightTorus.range = θ.range := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (D.weightTorus_apply s).symm⟩
    · rintro ⟨s, rfl⟩; exact ⟨_, h1 s⟩
  have hπ : graphPermE6.symm = graphPermE6 := graphPermE6_symm
  rw [hr] at hs ⊢
  obtain ⟨M, σ, a, b⟩ := torus_general (k := D.val.Closure) D.steinberg θ (TB4.inj_2E6 _) graphPermE6
    (fo_pos D.val) (card_zero D.val) (fun s ↦ by
      rw [← h1, D.steinberg_weightTorus, ← h1]
      congr 1
      funext i
      congr 2
      rw [(Equiv.symm_apply_eq _).2 (?_ : i = D.toGraphTwistedIndex.diagramPerm
        ((finCongr D.rank_eq_six).symm (graphPermE6 (finCongr D.rank_eq_six i))))]
      · simp
      · rw [TypeTwistedE6LieIndex.diagramPerm_toGraphTwistedIndex, Equiv.apply_symm_apply,
          ← Equiv.Perm.mul_apply, ← pow_two, graphPermE6_sq]
        simp)
      span_range_e6MinusculeWeight_eq_top (fun x ↦ by
      obtain ⟨σ, h0, h2⟩ := hperm_of (Subgroup.subtype _) θ E6DoubledMinuscule.matrixWeight (fun s ↦ by
        rw [Subgroup.coe_subtype, E6DoubledMinuscule.coe_weightTorusPoints,
          UniversalEnvelopingAlgebra.kostantTorusMatrix_apply]) x
      -- the first summand is preserved
      have h3 : ∀ a : Fin 27, ∃ b : Fin 27, σ (E6DoubledMinuscule.matrixIndexEquiv (.inl a)) =
          E6DoubledMinuscule.matrixIndexEquiv (.inl b) := by
        intro a
        obtain ⟨c, hc⟩ := E6DoubledMinuscule.matrixIndexEquiv.surjective
          (σ (E6DoubledMinuscule.matrixIndexEquiv (.inl a)))
        rcases c with c | c
        · exact ⟨c, hc.symm⟩
        · exact (h0 (E6DoubledMinuscule.matrixIndexEquiv (.inl a)) (by
            rw [← hc]; exact block_zero x a c)).elim
      choose τ hτ using h3
      have hinj : Function.Injective τ := fun a b hab ↦ by
        have h4 := (hτ a).trans ((congrArg (fun z ↦ E6DoubledMinuscule.matrixIndexEquiv (.inl z)) hab).trans
          (hτ b).symm)
        exact Sum.inl_injective (E6DoubledMinuscule.matrixIndexEquiv.injective (σ.injective h4))
      let τ' : Equiv.Perm (Fin 27) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
      refine ⟨τ'.symm, fun s s' h4 i ↦ ?_⟩
      have h5 := h2 s s' h4 (E6DoubledMinuscule.matrixIndexEquiv (.inl (τ'.symm i)))
      have h6 : τ (τ'.symm i) = i := τ'.apply_symm_apply i
      rw [hτ, h6] at h5
      simpa using h5) g hs
  refine ⟨M.submatrix id graphPermE6.symm, σ.trans e6MinusculeGraphDualPerm, fun i ↦ ?_, b⟩
  have h2 : e6MinusculeWeight i ᵥ* M.submatrix id graphPermE6.symm =
      (e6MinusculeWeight i ᵥ* M) ∘ graphPermE6.symm := rfl
  rw [h2, a, hπ, Equiv.trans_apply, e6MinusculeWeight_e6MinusculeGraphDualPerm, neg_neg]

theorem tor_2E6 (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (T : Subgroup (ValidLieTypeIndex.AmbientGroup ⟨_, hv⟩)) (hT : StableTorus ⟨_, hv⟩ T) :
    ∃ (M : Matrix (Fin 6) (Fin 6) ℤ) (σ : Equiv.Perm (Fin 27)),
      (∀ i, e6MinusculeWeight i ᵥ* M = -e6MinusculeWeight (σ i)) ∧
      Nat.card (ambientFixed ⟨_, hv⟩ T) = ((q.card : ℤ) • M - 1).det.natAbs := by
  obtain ⟨h1, h2⟩ := hT
  rw [IsAmbientTorus, ValidLieTypeIndex.weightTorus_twistedE6] at h1
  rw [ambientFixed]
  rw [ValidLieTypeIndex.steinberg_twistedE6, GraphTwistedIndex.steinberg_twistedE6] at h2 ⊢
  exact tor_2E6_aux ⟨⟨_, hv⟩, by simp⟩ T h1 h2

end Kourovka.Blueprint.TB5
