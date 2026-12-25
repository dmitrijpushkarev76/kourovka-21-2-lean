import KourovkaLean.TrackF.TwistL
import KourovkaLean.TrackC.Orthogonal
import KourovkaLean.TrackC.TwistedOrthogonal

/-!
# TEXT M, 3.5: `Ω_{2n+1}(w)`, `w` odd, `PΩ⁺_{2n}(w)`, `PΩ⁻_{2n}(w)`, every `w`

The proofs are those of `TrackC/Orthogonal.lean`, `TrackC/TwistedOrthogonal.lean`, over `F̄_ℓ`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open DynkinType Matrix

/-- For type `D` the structure constants are `±1`: `β s - α s` has norm 6. -/
theorem cst_D {n : ℕ} (hn : 4 ≤ n) {S : Type} {θ : Fin (D n).numRoots} {α β : S → Fin (D n).numRoots}
    {f : (Fin (D n).rank → ℤ) →+ ℤ} (h : HighRoot (D n) (valid_D.mpr hn) S θ α β f) (s : S)
    (hs : (typeDRootEquiv n hn θ : Fin n → ℤ) =
      (typeDRootEquiv n hn (α s) : Fin n → ℤ) + (typeDRootEquiv n hn (β s) : Fin n → ℤ))
    (K : Type*) [Field K] :
    (((D n).structureConstant (valid_D.mpr hn) (α s) (β s) : ℤ) : K) ≠ 0 := by
  refine cst_one h s ?_ K
  rintro ⟨γ, hγ⟩
  have hdat : (D n).simplyConnectedRootDatum (valid_D.mpr hn) =
    typeDSimplyConnectedRootDatum n hn := simplyConnectedRootDatum_D n _
  rw [hdat] at hγ
  have nrm : ∀ k : Fin (2 * n * (n - 1)), (typeDRootEquiv n hn k : Fin n → ℤ) ⬝ᵥ
      (typeDRootEquiv n hn k : Fin n → ℤ) = 2 := fun k ↦ (typeDRootEquiv n hn k).property
  have key : ∀ (k : Fin (2 * n * (n - 1))) (y : Fin n → ℤ), Even (∑ a, y a) →
      (typeDSimplyConnectedRootDatum n hn).root k ⬝ᵥ typeDSimpleRootCoordinates n (by omega) y =
        (typeDRootEquiv n hn k : Fin n → ℤ) ⬝ᵥ y :=
    fun k y hy ↦ root_dotProduct_typeDSimpleRootCoordinates hn k hy
  have na := nrm (α s)
  have nb := nrm (β s)
  have nt := nrm θ
  have ng := nrm γ
  rw [hs] at nt
  have kγ := key γ
  have kα := key (α s)
  have kβ := key (β s)
  generalize (typeDRootEquiv n hn (α s) : Fin n → ℤ) = a at *
  generalize (typeDRootEquiv n hn (β s) : Fin n → ℤ) = b at *
  generalize (typeDRootEquiv n hn γ : Fin n → ℤ) = c at *
  have hev : Even (∑ i, (b - a) i) := by
    have h1 : ∑ i, ((b i * b i - b i) - (a i * a i - a i)) = -∑ i, (b - a) i := by
      have h2 : ∑ i, b i * b i = 2 := nb
      have h3 : ∑ i, a i * a i = 2 := na
      simp only [Finset.sum_sub_distrib, Pi.sub_apply, h2, h3]; ring
    rw [← even_neg, ← h1]
    refine Finset.even_sum _ fun i _ ↦ ?_
    have e1 : ∀ x : ℤ, Even (x * x - x) := fun x ↦ by
      rw [show x * x - x = x * (x - 1) by ring]; exact Int.even_mul_pred_self x
    exact (e1 _).sub (e1 _)
  have h1 : ((typeDSimplyConnectedRootDatum n hn).root (β s) -
      (typeDSimplyConnectedRootDatum n hn).root (α s)) ⬝ᵥ
        typeDSimpleRootCoordinates n (by omega) (b - a) = c ⬝ᵥ (b - a) :=
    (congrArg (· ⬝ᵥ typeDSimpleRootCoordinates n (by omega) (b - a)) hγ).symm.trans (kγ _ hev)
  rw [sub_dotProduct] at h1
  have h2 := kα _ hev
  have h3 := kβ _ hev
  have h4 : 0 ≤ (c - (b - a)) ⬝ᵥ (c - (b - a)) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h5 : b ⬝ᵥ (b - a) - a ⬝ᵥ (b - a) = c ⬝ᵥ (b - a) := by rw [← h2, ← h3]; exact h1
  have hab := dotProduct_comm a b
  have hc1 := dotProduct_comm (b - a) c
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at nt h4 h5 hc1
  linarith

theorem orbit_D (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .D l q) : OrbitBoundL ℓ d.Group q.p (q.card ^ (2 * l - 4)) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have hl : 4 ≤ l := (TypeDLieIndex.toTypeDDiagramLieIndex ⟨⟨.D l q, hv⟩, by simp⟩).four_le_rank
  obtain ⟨θ, α, β, f, h, eθ, eα, eβ⟩ := highRoot_D l hl
  haveI : Nonempty (Bool × Fin (l - 2)) := ⟨(true, ⟨0, by omega⟩)⟩
  have key := orbit_of_datum (ℓ := ℓ) h hq ⟨.D l q, hv⟩ (by simp)
    (TypeDSpinCarrier.chevalleyDatum l hl)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl (ValidLieTypeIndex.Closure ⟨.D l q, hv⟩))
    (fun g ↦ by
      refine (TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius l hl _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_D, GraphTwistedIndex.steinberg_D, TypeDLieIndex.steinberg_def,
        TypeDDiagramLieIndex.frobenius_def]
      rfl) (fun s ↦ cst_D hl h s (by rw [eθ, eα, eβ]; abel) _)
  have hc : Fintype.card (Bool × Fin (l - 2)) = 2 * l - 4 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  rw [hc] at key
  simpa using key

theorem orbit_B (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .B l q) (hl : 3 ≤ l) (hp : q.p ≠ 2) :
    OrbitBoundL ℓ d.Group q.p (q.card ^ (2 * l - 3)) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have ht : (B (n + 1)).Valid := ValidLieTypeIndex.dynkinType_valid ⟨.B (n + 1) q, hv⟩
  obtain ⟨θ, α, β, f, h⟩ := highRoot_B (n + 1) hl ht
  haveI : Nonempty (Option (Bool × Fin (n + 1 - 2))) := ⟨none⟩
  have key := orbit_of_datum (ℓ := ℓ) h hq ⟨.B (n + 1) q, hv⟩ (by simp)
    (datumB n ht) (datumBEquiv n ht (ValidLieTypeIndex.Closure ⟨.B (n + 1) q, hv⟩))
    (fun g ↦ by
      refine (datumBEquiv_frobenius n ht _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_B, GraphTwistedIndex.steinberg_B, TypeBLieIndex.steinberg_def,
        TypeBLieIndex.frobenius_def]
      rfl) (fun s ↦ cst_odd (p := q.p) h q.prime_p hp _ s)
  have hc : Fintype.card (Option (Bool × Fin (n + 1 - 2))) = 2 * (n + 1) - 3 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  rw [hc] at key
  simpa using key

set_option maxHeartbeats 1000000 in
-- many dependent equations between points of the spin carrier
theorem orbit_twistedD (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .twistedD l q) : OrbitBoundL ℓ d.Group q.p (q.card ^ (2 * l - 4)) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  let d' : TypeTwistedDLieIndex := ⟨⟨.twistedD l q, hv⟩, by simp⟩
  have hl : 4 ≤ l := d'.toTypeDDiagramLieIndex.four_le_rank
  obtain ⟨θ, α, β, f, h, eθ, eα, eβ⟩ := highRoot_D l hl
  let g : (Bool × Fin (l - 3)) ⊕ (Unit ⊕ Unit) → Bool × Fin (l - 2) :=
    Sum.elim (fun s ↦ (s.1, ⟨s.2, by have := s.2.isLt; omega⟩))
      (Sum.elim (fun _ ↦ (true, ⟨l - 3, by omega⟩)) (fun _ ↦ (false, ⟨l - 3, by omega⟩)))
  have hg : Function.Injective g := by
    rintro (⟨b, i⟩ | (_ | _)) (⟨b', i'⟩ | (_ | _)) h
    · simp only [g, Sum.elim_inl, Prod.mk.injEq, Fin.mk.injEq] at h
      rw [h.1, Fin.ext h.2]
    · have := i.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · have := i.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · have := i'.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · rfl
    · simp [g] at h
    · have := i'.isLt
      simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · simp [g] at h
    · rfl
  have hh := h.comp g hg
  have e1 : α ∘ g = Sum.elim (fun s ↦ α (g (.inl s))) (Sum.elim (fun s ↦ α (g (.inr (.inl s))))
      (fun s ↦ α (g (.inr (.inr s))))) := by funext s; rcases s with s | s | s <;> rfl
  have e2 : β ∘ g = Sum.elim (fun s ↦ β (g (.inl s))) (Sum.elim (fun s ↦ β (g (.inr (.inl s))))
      (fun s ↦ β (g (.inr (.inr s))))) := by funext s; rcases s with s | s | s <;> rfl
  have hcst : ∀ (K : Type) [Field K] (s : (Bool × Fin (l - 3)) ⊕ (Unit ⊕ Unit)),
      (((D l).structureConstant (valid_D.mpr hl) ((α ∘ g) s) ((β ∘ g) s) : ℤ) : K) ≠ 0 :=
    fun K _ s ↦ cst_D hl h (g s) (by rw [eθ, eα, eβ]; abel) K
  rw [e1, e2] at hh hcst
  -- the last coordinate
  have vlast : ∀ (i j : Fin l), (Pi.single i 1 : Fin l → ℤ) j = if j = i then 1 else 0 :=
    fun i j ↦ by rw [Pi.single_apply]
  have hinl : ∀ s : Bool × Fin (l - 3), ∀ j : Fin l, (j : ℕ) = l - 1 → dVec l (g (.inl s)) j = 0 := by
    intro s j hj
    have := s.2.isLt
    have h1 : j ≠ ⟨(s.2 : ℕ) + 2, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
    simp [dVec, g, vlast, h1]
  have hinr : ∀ j : Fin l, dVec l (g (.inr (.inr ()))) j =
      if (j : ℕ) = l - 1 then -dVec l (g (.inr (.inl ()))) j else dVec l (g (.inr (.inl ()))) j := by
    intro j
    have h1 : (j = ⟨l - 3 + 2, by omega⟩) ↔ (j : ℕ) = l - 1 := by rw [Fin.ext_iff]; simp; omega
    by_cases hj : (j : ℕ) = l - 1 <;> simp [dVec, g, vlast, h1, hj]
  have hinr' : ∀ j : Fin l, dVec l (g (.inr (.inl ()))) j =
      if (j : ℕ) = l - 1 then -dVec l (g (.inr (.inr ()))) j else dVec l (g (.inr (.inr ()))) j := by
    intro j
    rw [hinr j]; split_ifs <;> simp
  have h0 : ∀ j : Fin l, (j : ℕ) = l - 1 → (Pi.single (⟨0, by omega⟩ : Fin l) 1 : Fin l → ℤ) j = 0 :=
    fun j hj ↦ by
      have : j ≠ ⟨0, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
      simp [vlast, this]
  have h1 : ∀ j : Fin l, (j : ℕ) = l - 1 → (Pi.single (⟨1, by omega⟩ : Fin l) 1 : Fin l → ℤ) j = 0 :=
    fun j hj ↦ by
      have : j ≠ ⟨1, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
      simp [vlast, this]
  haveI : ((D l).rationalRootSystem (valid_D.mpr hl)).IsNotG2 := inferInstance
  have hs : ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩ =
      d'.graphAut.toMonoidHom.comp d'.toTypeDDiagramLieIndex.frobenius :=
    ((ValidLieTypeIndex.steinberg_twistedD hv).trans
      (GraphTwistedIndex.steinberg_twistedD hv)).trans d'.steinberg_def
  have key : ∀ (k : Fin l ⊕ Fin l) (u : ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩),
      ValidLieTypeIndex.steinberg ⟨.twistedD l q, hv⟩
        (TypeDSpinCarrier.rootSubgroupPoints l hl k _ (.ofAdd u)) =
      TypeDSpinCarrier.rootSubgroupPoints l hl (TypeDSpinCarrier.graphRootPerm l (by omega) k) _
        (.ofAdd (u ^ ValidLieTypeIndex.characteristic ⟨.twistedD l q, hv⟩ ^
          ValidLieTypeIndex.fieldExponent ⟨.twistedD l q, hv⟩)) := by
    intro k u
    refine (DFunLike.congr_fun hs _).trans ?_
    refine (congrArg (TypeDSpinCarrier.graphAutPoints l hl _)
      (TypeDSpinCarrier.frobenius_rootSubgroupPoints l hl _ _ _ k (.ofAdd u))).trans ?_
    exact TypeDSpinCarrier.graphAutPoints_rootSubgroupPoints l hl _ k _
  have hc : Fintype.card (Bool × Fin (l - 3)) + 2 * Fintype.card Unit = 2 * l - 4 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]; omega
  suffices key : OrbitBoundL ℓ (ValidLieTypeIndex.Group ⟨.twistedD l q, hv⟩)
      (LieTypeIndex.characteristic (.twistedD l q)) (LieTypeIndex.fieldOrder (.twistedD l q) ^
        (Fintype.card (Bool × Fin (l - 3)) + 2 * Fintype.card Unit)) by
    rw [hc] at key
    simpa using key
  refine orbit_of_twisted hh hcst hq ⟨.twistedD l q, hv⟩ (by simp)
    (TypeDSpinCarrier.chevalleyDatum l hl)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv l hl (ValidLieTypeIndex.Closure ⟨.twistedD l q, hv⟩))
    (graphPermD_mem_diagramSymmetry hl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i u
    refine (congrArg _ (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
      l hl i _ _)).trans ?_
    refine (key (.inl i) u).trans ?_
    refine Eq.trans ?_ (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
      l hl _ _ _).symm
    rfl
  · intro i u
    refine (congrArg _
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
        l hl i _ _)).trans ?_
    refine (key (.inr i) u).trans ?_
    refine Eq.trans ?_
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_reflectionPerm_simpleIndex
        l hl _ _ _).symm
    rfl
  · intro x
    exact twistedD_sq l q hv hl x
  · refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eθ]
    split_ifs with hj
    · rw [Pi.add_apply, h0 j hj, h1 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα]
    split_ifs with hj
    · rw [Pi.add_apply, h0 j hj, hinl s j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ]
    split_ifs with hj
    · rw [Pi.sub_apply, h1 j hj, hinl s j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα, eα, Pi.add_apply, Pi.add_apply, hinr j]
    split_ifs with hj
    · rw [h0 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eα, eα, Pi.add_apply, Pi.add_apply, hinr' j]
    split_ifs with hj
    · rw [h0 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ, eβ, Pi.sub_apply, Pi.sub_apply, hinr j]
    split_ifs with hj
    · rw [h1 j hj]; simp
    · rfl
  · intro s
    refine diagramRootPerm_D l hl _ _ fun j ↦ ?_
    rw [eβ, eβ, Pi.sub_apply, Pi.sub_apply, hinr' j]
    split_ifs with hj
    · rw [h1 j hj]; simp
    · rfl

theorem _root_.Kourovka.Blueprint.lS_BD : LS_BD := by
  intro hq ℓ _ d n q hp
  refine ⟨fun h hp2 hn ↦ orbit_B hq d n q h hn hp2, ?_⟩
  rintro (h | h)
  · exact orbit_D hq d n q h
  · exact orbit_twistedD hq d n q h

end Kourovka.Blueprint.TF
