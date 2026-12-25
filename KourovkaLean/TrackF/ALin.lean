import KourovkaLean.TrackF.AbelL
import KourovkaLean.TrackC.TypeA

/-!
# TEXT M, 3.1, 3.2, 4.1: `PSL_n(w)`, `G₂(w)`

The proof is that of `TrackC/TypeA.lean`, over `F̄_ℓ`, with the exact lengths of the orbits.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open Matrix

/-- The bound for an image of `SL_{l+1}(Q)` in which the transvections survive. -/
theorem orbitBound_SLL {F : Type} [Field F] {l : ℕ} [Finite F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ ℓ) [CharP F p] (hl : 1 ≤ l)
    {T : Type} [Group T] [Finite T] (φ : SpecialLinearGroup (Fin l ⊕ Unit) F →* T)
    (hφ : Function.Injective (φ.comp (tvA F l))) : OrbitBoundL ℓ T p
      (if l = 1 then (Nat.card F - 1) / Nat.gcd 2 (Nat.card F - 1) else Nat.card F ^ l - 1) := by
  classical
  have := Fintype.ofFinite F
  haveI : Nontrivial (Fin l → F) := by
    haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    infer_instance
  let B : (Fin l → F) →+ (Fin l → F) →+ F :=
    AddMonoidHom.mk' (fun v ↦ AddMonoidHom.mk' (fun y ↦ v ⬝ᵥ y) fun a b ↦ dotProduct_add _ _ _)
      fun a b ↦ AddMonoidHom.ext fun y ↦ add_dotProduct a b y
  have hBa : ∀ v y, B v y = v ⬝ᵥ y := fun _ _ ↦ rfl
  have hB : ∀ y, y ≠ 0 → Function.Surjective fun v ↦ B v y := by
    intro y hy c
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine ⟨Pi.single i (c / y i), ?_⟩
    change Pi.single i (c / y i) ⬝ᵥ y = c
    rw [single_dotProduct, div_mul_cancel₀ _ hi]
  have hV : IsPGroup p (Multiplicative (Fin l → F)) := fun x ↦ ⟨1, by
    apply Multiplicative.toAdd.injective
    funext i
    rw [pow_one, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl⟩
  have hc : Nat.card (Fin l → F) = Nat.card F ^ l := by rw [Nat.card_fun, Nat.card_fin]
  rcases Nat.lt_or_ge l 2 with h2 | h2
  · -- the torus acts by squares
    obtain rfl : l = 1 := by omega
    have hdet : ∀ t : Fˣ, ((t : F) • (1 : Matrix (Fin 1) (Fin 1) F)).det * ((t⁻¹ : Fˣ) : F) = 1 := by
      intro t; simp
    rw [if_pos rfl]
    refine abelian_orbitBound (ι := Fˣ) hp hp2 B hB le_rfl hV _ hφ
      (fun t ↦ φ (lvA _ _ (hdet t))) (fun t v ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • v)
      (fun t v ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • v) (fun t v ↦ ?_) (fun t v y ↦ ?_) _ (fun y hy ↦ ?_) ‹_›
    · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
      congr 1
      refine lvA_conj _ _ _ _ _ ?_
      rw [smul_mulVec, one_mulVec, smul_smul, pow_two, ← mul_assoc, Units.mul_inv, one_mul]
    · rw [hBa, hBa, smul_dotProduct, dotProduct_smul]
    · have h3 := card_le_two_mul_range (fun t : Fˣ ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • y) fun t ↦
        ⟨-t, fun s hs ↦ ?_⟩
      · have h4 : Nat.card Fˣ = Nat.card F - 1 := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
        by_cases h2q : 2 ∣ Nat.card F - 1
        · rw [Nat.gcd_eq_left h2q]; omega
        · have hco : (Nat.card Fˣ).Coprime 2 := by
            rw [h4]; exact (Nat.prime_two.coprime_iff_not_dvd.2 h2q).symm
          have hinj : Function.Injective fun t : Fˣ ↦ ((t⁻¹ : Fˣ) : F) ^ 2 • y := by
            intro s t hs
            obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
            have h5 := congrFun hs i
            simp only [Pi.smul_apply, smul_eq_mul] at h5
            have h6 : (s⁻¹) ^ 2 = (t⁻¹) ^ 2 := Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact mul_right_cancel₀ hi h5)
            exact inv_injective ((Nat.Coprime.pow_left_bijective hco).1 h6)
          rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, h4]
          exact Nat.div_le_self _ _
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        have h4 := congrFun hs i
        simp only [Pi.smul_apply, smul_eq_mul] at h4
        have h5 := mul_right_cancel₀ hi h4
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
        · exact .inl (inv_injective (Units.ext h6))
        · right
          have h7 : s⁻¹ = -t⁻¹ := Units.ext (by rw [h6, Units.val_neg])
          rw [← _root_.inv_inj, h7, inv_neg]
  · -- `SL_l` is transitive
    rw [if_neg (by omega)]
    refine abelian_orbitBound (ι := SpecialLinearGroup (Fin l) F) hp hp2 B hB le_rfl hV _
      hφ (fun g ↦ φ (lvA (g : Matrix (Fin l) (Fin l) F) 1 (by simp)))
      (fun g v ↦ ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F) *ᵥ v)
      (fun g v ↦ ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F)ᵀ *ᵥ v)
      (fun g v ↦ ?_) (fun g v y ↦ ?_) _ (fun y hy ↦ ?_) ‹_›
    · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
      congr 1
      refine lvA_conj _ _ _ _ _ ?_
      rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec, one_smul]
    · rw [hBa, hBa, dotProduct_mulVec, vecMul_transpose]
    · have h3 : {w : Fin l → F | w ≠ 0} ⊆ Set.range fun g : SpecialLinearGroup (Fin l) F ↦
          ((g⁻¹ : SpecialLinearGroup (Fin l) F) : Matrix (Fin l) (Fin l) F)ᵀ *ᵥ y := by
        intro w hw
        obtain ⟨h, hh⟩ := TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero
          (by simpa using h2) hy hw
        refine ⟨(h.transpose)⁻¹, ?_⟩
        simp only [inv_inv]
        rw [← hh]
        rfl
      have h4 : {w : Fin l → F | w ≠ 0}.ncard = Nat.card F ^ l - 1 := by
        have h5 := Set.ncard_compl ({0} : Set (Fin l → F))
        rw [Set.ncard_singleton, hc] at h5
        exact h5
      have h5 := Set.ncard_le_ncard h3 (Set.toFinite _)
      rw [h4] at h5
      omega

theorem orbitBound_PSLL {F : Type} [Field F] [Finite F] {l p : ℕ} (hp : p.Prime) (hp2 : p ≠ ℓ)
    [CharP F p] (hl : 1 ≤ l) : OrbitBoundL ℓ (ProjectiveSpecialLinearGroup (Fin (l + 1)) F) p
      (if l = 1 then (Nat.card F - 1) / Nat.gcd 2 (Nat.card F - 1) else Nat.card F ^ l - 1) := by
  haveI := Fintype.ofFinite F
  haveI : Finite (ProjectiveSpecialLinearGroup (Fin (l + 1)) F) := inferInstance
  exact orbitBound_SLL hp hp2 hl (toPSLA F l) tvA_injective

/-- 4.1: `SL_3(w) ≤ G₂(w)`. -/
theorem orbitBound_G2L (hC : Ext_Containments) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .G2 q) (hp : q.p ≠ ℓ) : OrbitBoundL ℓ d.Group q.p (q.card ^ 2 - 1) := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  let F := GaloisField q.p q.exponent
  have hF : Nat.card F = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]
  obtain ⟨j, hj⟩ := hC.2 d q h F hF
  haveI := d.finite
  have hinj : Function.Injective (tvA F 2) := fun a b hab ↦
    tvA_injective (congrArg (toPSLA F 2) hab)
  let e := Matrix.SpecialLinearGroup.reindex F
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finOneEquiv.symm).trans finSumFinEquiv)
  have h1 := orbitBound_SLL (ℓ := ℓ) (F := F) (l := 2) q.prime_p hp (by omega) (j.comp e.toMonoidHom)
    (hj.comp (e.injective.comp hinj))
  rw [hF, if_neg (by norm_num)] at h1
  exact h1

theorem _root_.Kourovka.Blueprint.lS_A : LS_A := by
  intro ℓ _ F _ _ r n _ hr hrl hn
  exact orbitBound_PSLL hr hrl hn

end Kourovka.Blueprint.TF
