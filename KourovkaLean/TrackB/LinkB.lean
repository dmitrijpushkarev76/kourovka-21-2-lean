import KourovkaLean.Blueprint.PartIIIA
import KourovkaLean.TrackA.LinkA1
import KourovkaLean.TrackB.Spin.TypeB
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two

/-!
# The groups `B n q`, `q` even, embed in `Sp_{2n}(q)`
-/

namespace Kourovka.Spin.TypeB

open Matrix TauCeti TauCeti.TypeBSpinCarrier

variable (d : TypeBLieIndex)

/-- The group of the fixed points as a matrix group. -/
noncomputable def inc : d.FixedPoints →* GL (Fin (dimension d.carrierRank)) d.val.Closure :=
  (points d.carrierRank d.val.Closure).subtype.comp (fixedSubgroup d.steinberg).subtype

theorem inc_injective : Function.Injective (inc d) :=
  (Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _)

theorem inc_mem (g : d.FixedPoints) : inc d g ∈ points d.carrierRank d.val.Closure := g.1.2

/-- The simple root elements with the parameter 1 are in the group. -/
theorem root_inG (k : Fin (d.carrierRank + 1) ⊕ Fin (d.carrierRank + 1)) :
    InG (inc d) (cst d.val.Closure (rootIntMatrix d.carrierRank k)) := by
  have h : rootSubgroupPoints d.carrierRank k d.val.Closure (.ofAdd 1) ∈ fixedSubgroup d.steinberg := by
    rw [mem_fixedSubgroup, d.steinberg_def, d.frobenius_def, frobenius_rootSubgroupPoints]
    simp
  refine ⟨⟨_, h⟩, ?_⟩
  change (rootSubgroupPoints d.carrierRank k d.val.Closure (.ofAdd 1)).val.val = _
  rw [coe_rootSubgroupPoints_eq_one_add_smul, toAdd_ofAdd, one_smul]

theorem embed (h2 : d.val.characteristic = 2) (h3 : 3 ≤ d.carrierRank + 1) :
    ∃ j : d.Group →* Matrix.symplecticGroup (Fin (d.carrierRank + 1)) d.val.fixedField,
      Function.Injective j := by
  haveI : CharP d.val.Closure 2 := h2 ▸ (inferInstance : CharP d.val.Closure d.val.characteristic)
  set n := d.carrierRank with hn
  let v := vec (signSet n)
  let w : Fin (n + 1) ⊕ Fin (n + 1) → Matrix (Fin (dimension n)) (Fin (dimension n)) d.val.Closure :=
    fun k ↦ cst d.val.Closure (v (some k))
  have hw : Fock w := fock (signSet n)
  have hU : ∀ g, Keeps2 w (inc d g) := by
    intro g k
    have h4 : spn v d.val.Closure ≤ vsp w := by
      rw [Submodule.span_le]
      rintro _ ⟨(_ | k), rfl⟩
      · change cst d.val.Closure (grad (signSet n)) ∈ vsp w
        rw [grad_two]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact w_mem k
    exact h4 ((mem_keeps.1 (points_keep n d.val.Closure (inc_mem d g))) (some k)).1
  have e : Fin (dimension n) := (signSet n).symm ∅
  -- the simple root elements
  have g1 : ∀ i (hi : i + 1 < n + 1),
      InG (inc d) (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)) := by
    intro i hi
    have := root_inG d (.inl ⟨i, by omega⟩)
    rw [root_eq, fac, dif_pos hi, one_smul, cst_mul] at this
    exact this
  have g2 : ∀ i (hi : i + 1 < n + 1),
      InG (inc d) (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro i hi
    have := root_inG d (.inr ⟨i, by omega⟩)
    rw [root_eq, fac, dif_pos hi, one_smul, cst_mul] at this
    exact this
  have g3 : InG (inc d) (w (.inl ⟨n + 1 - 1, by omega⟩)) := by
    have := root_inG d (.inl ⟨n, by omega⟩)
    rw [root_eq, fac, dif_neg (lt_irrefl (n + 1)), one_smul, cst_mul] at this
    have h5 : cst d.val.Closure (vec (signSet n) none) = 1 := grad_two (signSet n)
    rw [h5, mul_one] at this
    exact this
  exact embed_Sp (inc_injective d) hw e (fun k ↦ InF.cst _)
    (fun g ↦ (d.mem_fixedSubgroup_steinberg_iff g.1).1 g.2) hU
    fun z _ hz ↦ center_B hw e h3
      (fun i j hij ↦ chain hw (n + 1) le_rfl g1 g2 i j i.2 j.2 hij) g3 (hU z) hz

/-- The case of rank 2, from TauCeti. -/
theorem embed_two (d : TypeB2LieIndex) (h2 : d.val.val.characteristic = 2) :
    ∃ j : d.toTypeBLieIndex.Group →* Matrix.symplecticGroup (Fin 2)
      (GaloisField d.val.val.characteristic d.val.val.fieldExponent), Function.Injective j := by
  set F := GaloisField d.val.val.characteristic d.val.val.fieldExponent
  haveI : CharP F 2 := CharP.congr d.val.val.characteristic h2
  have hc : Subgroup.center (GLSymplecticFin 2 F) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨c, hc1, hc2⟩ := (GLSymplecticFin.mem_center_iff g).1 hg
    have hc3 : c = 1 := one_of_sq_one (by rw [← pow_two]; exact hc2)
    rw [Subgroup.mem_bot]
    refine Subtype.ext (Units.ext ?_)
    rw [hc1, hc3]
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  let φ : GLSymplecticFin 2 F →* Matrix.symplecticGroup (Fin 2) F :=
    { toFun := fun g ↦ ⟨((GLSymplecticFin.mulEquivGLSymplectic 2 F g).val : Matrix _ _ F),
        (GLSymplecticFin.mulEquivGLSymplectic 2 F g).2⟩
      map_one' := Subtype.ext (by rw [map_one]; rfl)
      map_mul' := fun g h ↦ Subtype.ext (by rw [map_mul]; rfl) }
  have hφ : Function.Injective φ := fun g h hgh ↦
    (GLSymplecticFin.mulEquivGLSymplectic 2 F).injective
      (Subtype.ext (Units.ext (congrArg Subtype.val hgh)))
  let ψ : GLSymplecticFin 2 F ⧸ Subgroup.center (GLSymplecticFin 2 F) →*
      Matrix.symplecticGroup (Fin 2) F :=
    QuotientGroup.lift _ φ (by rw [hc]; exact bot_le)
  refine ⟨ψ.comp d.projectiveSymplecticEquivGroup.symm.toMonoidHom, ?_⟩
  refine Function.Injective.comp (g := ψ) ?_ d.projectiveSymplecticEquivGroup.symm.injective
  rw [injective_iff_map_eq_one]
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro h
    have h1 : φ g = 1 := h
    rw [← map_one φ] at h1
    rw [hφ h1]; rfl

end Kourovka.Spin.TypeB

namespace Kourovka.Blueprint

open Allowed TauCeti Kourovka.Spin

theorem sp_congr {G : Type*} [Group G] {F : Type*} [Field F] {N n : ℕ} (h : N = n)
    (hj : ∃ j : G →* Matrix.symplecticGroup (Fin N) F, Function.Injective j) :
    ∃ j : G →* Matrix.symplecticGroup (Fin n) F, Function.Injective j := by
  subst h; exact hj

theorem candidate_congr {G : Type*} [Group G] {φ ψ : G →* G} (h : φ = ψ) {X : Type*} [Group X]
    (e : ∃ j : FixedPointCandidate ψ →* X, Function.Injective j) :
    ∃ j : FixedPointCandidate φ →* X, Function.Injective j := by
  subst h; exact e

theorem iii_Link_B : III_Link_B := by
  rintro ⟨d, hv⟩ n q h hp
  dsimp only at h
  subst h
  let d : TypeBLieIndex := ⟨⟨_, hv⟩, trivial⟩
  have hchar : d.val.characteristic = 2 := hp
  have hrank : d.carrierRank + 1 = n := by rw [d.carrierRank_add_one]; rfl
  have hn2 : 2 ≤ n := by rw [← hrank, d.carrierRank_add_one]; exact d.two_le_rank
  have hq : 0 < q.card := by rw [PrimePower.card_def, hp]; positivity
  have hst := (ValidLieTypeIndex.steinberg_B hv).trans (GraphTwistedIndex.steinberg_B hv)
  rcases hn2.eq_or_lt with h | h
  · subst h
    let d2 : TypeB2LieIndex := TypeB2LieIndex.of q hv
    have hc : Nat.card (GaloisField d2.val.val.characteristic d2.val.val.fieldExponent) = q.card := by
      rw [GaloisField.card _ _ (LieTypeIndex.fieldExponent_pos _).ne', PrimePower.card_def]
      rfl
    exact ⟨_, inferInstance, inferInstance, hc,
      candidate_congr hst (TypeB.embed_two d2 hp)⟩
  · have hc : Nat.card d.val.fixedField = q.card := by
      rw [ValidLieTypeIndex.card_fixedField]
      simp [d, ValidLieTypeIndex.fieldOrder]
    exact ⟨d.val.fixedField, inferInstance, Nat.finite_of_card_ne_zero (by omega), hc,
      candidate_congr hst (sp_congr hrank (TypeB.embed d hchar (by omega)))⟩

end Kourovka.Blueprint
