import KourovkaLean.Blueprint.PartIIIA
import KourovkaLean.TrackB.LinkB
import KourovkaLean.TrackB.Spin.TypeD
import KourovkaLean.TrackB.Spin.Quadratic2

/-!
# The groups `D n q`, `twistedD n q`, `q` even, embed in the isometry group of a quadratic form of
dimension `2n`, of type `+`, resp. `-`
-/

namespace Kourovka.Spin.TypeD

open Matrix TauCeti TauCeti.TypeDSpinCarrier

/-- `cj P` as a ring homomorphism. -/
def cjHom {K : Type*} [CommRing K] {m : ℕ} (P : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K where
  toFun := cj P
  map_one' := by rw [cj, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  map_mul' := cj_mul_mul P
  map_zero' := (cjL P).map_zero
  map_add' := (cjL P).map_add

theorem tau_cj {K : Type*} [CommRing K] {m : ℕ}
    (τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K) (g : GL (Fin m) K)
    (h : τ g.val = g.val) (X : Matrix (Fin m) (Fin m) K) : τ (cj g X) = cj g (τ X) := by
  have h1 : (g⁻¹).val = τ (g⁻¹).val := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    conv_lhs => rw [← h]
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [cj, map_mul, map_mul, h, ← h1]; rfl

/-- The conclusion for the abstract space `V0`, transported to `F^{2N}`. -/
theorem transport {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {N : ℕ}
    (Q : QuadraticForm F V) (f : QuadraticForm F (Fin (2 * N) → F)) (E : (Fin (2 * N) → F) ≃ₗ[F] V)
    (hE : ∀ x, f x = Q (E x)) :
    (∃ U : Submodule F (Fin (2 * N) → F), Module.finrank F U = N ∧ ∀ u ∈ U, f u = 0) ↔
      ∃ U : Submodule F V, Module.finrank F U = N ∧ ∀ u ∈ U, Q u = 0 := by
  constructor
  · rintro ⟨U, h1, h2⟩
    refine ⟨U.map E.toLinearMap, (LinearEquiv.finrank_map_eq E U).trans h1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hE u).symm.trans (h2 u hu)
  · rintro ⟨U, h1, h2⟩
    refine ⟨U.map E.symm.toLinearMap, (LinearEquiv.finrank_map_eq E.symm U).trans h1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [hE]
    change Q (E (E.symm u)) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact h2 u hu

section Frob

variable (d : TypeDDiagramLieIndex)

/-- The entrywise `q`-th power. -/
noncomputable def frob : Matrix (Fin (dimension d.val.rank)) (Fin (dimension d.val.rank)) d.val.Closure →+*
    Matrix (Fin (dimension d.val.rank)) (Fin (dimension d.val.rank)) d.val.Closure :=
  (iterateFrobenius d.val.Closure d.val.characteristic d.val.fieldExponent).mapMatrix

theorem frob_apply (X : Matrix (Fin (dimension d.val.rank)) (Fin (dimension d.val.rank)) d.val.Closure)
    (r s) : frob d X r s = X r s ^ d.val.fieldOrder := by
  rw [d.val.fieldOrder_eq_characteristic_pow]
  exact iterateFrobenius_def _ _ _

theorem frob_smul (a : d.val.Closure)
    (X : Matrix (Fin (dimension d.val.rank)) (Fin (dimension d.val.rank)) d.val.Closure) :
    frob d (a • X) = a ^ d.val.fieldOrder • frob d X := by
  ext r s
  rw [frob_apply, Matrix.smul_apply, Matrix.smul_apply, frob_apply, smul_eq_mul, smul_eq_mul, mul_pow]

theorem frob_cst (X : Matrix (Fin (dimension d.val.rank)) (Fin (dimension d.val.rank)) ℤ) :
    frob d (cst d.val.Closure X) = cst d.val.Closure X :=
  cst_map (iterateFrobenius d.val.Closure d.val.characteristic d.val.fieldExponent) X

/-- The simple root elements. -/
noncomputable def rt (k : Fin d.val.rank ⊕ Fin d.val.rank) (t : d.val.Closure) : d.AmbientGroup :=
  rootSubgroupPoints d.val.rank d.four_le_rank k d.val.Closure (.ofAdd t)

theorem rt_val (k : Fin d.val.rank ⊕ Fin d.val.rank) (t : d.val.Closure) :
    (rt d k t).val.val = 1 + t • (wD d.val.rank d.val.Closure (fac d.val.rank d.four_le_rank k).1 *
      wD d.val.rank d.val.Closure (fac d.val.rank d.four_le_rank k).2) := by
  have h := coe_rootSubgroupPoints_eq_one_add_smul d.val.rank d.four_le_rank k d.val.Closure (.ofAdd t)
  rw [toAdd_ofAdd, root_eq] at h
  refine h.trans ?_
  congr 2
  exact cst_mul _ _ _

theorem two_le_order : 2 ≤ d.val.fieldOrder := by
  rw [d.val.fieldOrder_eq_characteristic_pow]
  haveI : Fact d.val.characteristic.Prime := inferInstance
  exact (Fact.out : d.val.characteristic.Prime).two_le.trans
    (Nat.le_self_pow d.val.fieldExponent_pos.ne' _)

theorem add_pow_order (d : ValidLieTypeIndex) (a b : d.Closure) :
    (a + b) ^ d.fieldOrder = a ^ d.fieldOrder + b ^ d.fieldOrder := by
  rw [d.fieldOrder_eq_characteristic_pow]
  exact add_pow_char_pow a b _ _

theorem card_fixed_two (d : ValidLieTypeIndex) :
    Nat.card (frobeniusFixedSubfield d.Closure d.characteristic (d.fieldExponent * 2)) =
      d.fieldOrder ^ 2 := by
  rw [card_frobeniusFixedSubfield _ _ _ (Nat.mul_ne_zero d.fieldExponent_pos.ne' two_ne_zero),
    d.fieldOrder_eq_characteristic_pow, pow_mul]

/-- The inclusion of a group of points. -/
noncomputable def incD (S : Subgroup d.AmbientGroup) :
    S →* GL (Fin (dimension d.val.rank)) d.val.Closure :=
  (points d.val.rank d.four_le_rank d.val.Closure).subtype.comp S.subtype

theorem incD_injective (S : Subgroup d.AmbientGroup) : Function.Injective (incD d S) :=
  (Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _)

end Frob

/-- What has to be proved for `d.Group`. -/
def Concl (G : Type) [Group G] (F : Type) [Field F] (N : ℕ) (plus : Prop) : Prop :=
  ∃ f : QuadraticForm F (Fin (2 * N) → F), (∀ x, (∀ y, QuadraticMap.polar f x y = 0) → x = 0) ∧
    (plus ↔ ∃ U : Submodule F (Fin (2 * N) → F), Module.finrank F U = N ∧ ∀ u ∈ U, f u = 0) ∧
    ∃ j : G →* ((Fin (2 * N) → F) ≃ₗ[F] (Fin (2 * N) → F)), Function.Injective j ∧
      ∀ g v, f (j g v) = f v

theorem embed_split (d : TypeDLieIndex) (h2 : d.val.characteristic = 2) :
    Concl d.Group d.val.fixedField d.val.rank True := by
  set dd := d.toTypeDDiagramLieIndex with hdd
  haveI : CharP d.val.Closure 2 := CharP.congr d.val.characteristic h2
  have hn : 4 ≤ d.val.rank := dd.four_le_rank
  set w := wD d.val.rank d.val.Closure with hw'
  have hw : Fock w := fockD _ _
  have e : Fin (dimension d.val.rank) := (enum d.val.rank).symm ∅
  have hF : Form w d.val.fixedField d.val.fieldOrder (frob dd) :=
    ⟨fun _ ↦ ValidLieTypeIndex.mem_fixedField, fun a X ↦ frob_smul dd a X⟩
  have hσ : ∀ k, frob dd (w k) = w k := fun k ↦ frob_cst dd _
  -- membership in the group
  have hfix : ∀ y : dd.AmbientGroup, y ∈ fixedSubgroup d.steinberg ↔ frob dd y.val.val = y.val.val := by
    intro y
    rw [mem_fixedSubgroup, d.steinberg_def]
    constructor
    · intro h
      ext r s
      rw [frob_apply]
      exact (dd.coe_frobenius_apply y r s).symm.trans (by rw [h])
    · intro h
      refine Subtype.ext (Units.ext ?_)
      ext r s
      exact (dd.coe_frobenius_apply y r s).trans ((frob_apply dd _ r s).symm.trans (by rw [h]))
  let ι := incD dd (fixedSubgroup d.steinberg)
  have root : ∀ k, InG ι (w (fac d.val.rank hn k).1 * w (fac d.val.rank hn k).2) := by
    intro k
    have h1 := rt_val dd k 1
    rw [one_smul] at h1
    refine ⟨⟨rt dd k 1, (hfix _).2 ?_⟩, h1⟩
    rw [h1, map_add, map_one, map_mul]
    exact congrArg (1 + ·) (congrArg₂ (· * ·) (hσ _) (hσ _))
  have g1 : ∀ i (hi : i + 1 < d.val.rank),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)) := by
    intro i hi
    have := root (.inl (⟨i, by omega⟩ : Fin d.val.rank).rev)
    simp only [fac, Fin.rev_rev, dif_pos hi] at this
    exact this
  have g2 : ∀ i (hi : i + 1 < d.val.rank),
      InG ι (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro i hi
    have := root (.inr (⟨i, by omega⟩ : Fin d.val.rank).rev)
    simp only [fac, Fin.rev_rev, dif_pos hi] at this
    exact this
  have g3 : InG ι (w (.inl ⟨d.val.rank - 2, by omega⟩) * w (.inl ⟨d.val.rank - 1, by omega⟩)) := by
    have := root (.inl (⟨d.val.rank - 1, by omega⟩ : Fin d.val.rank).rev)
    have h3 : ¬ (d.val.rank - 1 + 1 < d.val.rank) := by omega
    simp only [fac, Fin.rev_rev, dif_neg h3] at this
    exact this
  have hU : ∀ g k, cj (ι g) (w k) ∈ Submodule.span d.val.Closure (Set.range w) := fun g k ↦
    points_keep_span d.val.rank hn d.val.Closure g.1.2 k
  obtain ⟨hdim, hfin⟩ := split_finrank hF hw e hσ
  haveI := hfin
  obtain ⟨f, E, h1, h3, h4⟩ := embed_O (incD_injective dd _) hF hw e hU
    (fun g X ↦ tau_cj (frob dd) _ ((hfix _).1 g.2) X)
    (fun z _ hz ↦ center_D hw e (by omega)
      (fun i j hij ↦ chain hw d.val.rank le_rfl g1 g2 i j i.2 j.2 hij) g3
      (fun k ↦ mem_vsp_of_L (hU z k)) hz)
    (split_span hF hσ) hdim
  exact ⟨f, h3, ⟨fun _ ↦ (transport _ f E h1).2 (split_singular hF hw e hσ), fun _ ↦ trivial⟩, h4⟩

theorem embed_twisted (d : TypeTwistedDLieIndex) (h2 : d.val.characteristic = 2) :
    Concl d.Group d.val.fixedField d.val.rank False := by
  set dd := d.toTypeDDiagramLieIndex with hdd
  haveI : CharP d.val.Closure 2 := CharP.congr d.val.characteristic h2
  have hn : 4 ≤ d.val.rank := dd.four_le_rank
  set n := d.val.rank with hn'
  set q := d.val.fieldOrder with hq'
  set w := wD n d.val.Closure with hw'
  have hw : Fock w := fockD _ _
  have e : Fin (dimension n) := (enum n).symm ∅
  let o : Fin n := ⟨n - 1, by omega⟩
  let P := graphAutMatrix n hn d.val.Closure
  let τ := (cjHom P).comp (frob dd)
  have hF : Form w d.val.fixedField q τ :=
    ⟨fun _ ↦ ValidLieTypeIndex.mem_fixedField, fun a X ↦ by
      change cj P (frob dd (a • X)) = a ^ q • cj P (frob dd X)
      rw [frob_smul, ← cjL_apply, map_smul]; rfl⟩
  have hσ : ∀ k, τ (w k) = w (swp o k) := fun k ↦ by
    change cj P (frob dd (w k)) = _
    have : frob dd (w k) = w k := frob_cst dd _
    rw [this]
    exact graph_conj n hn d.val.Closure rfl k
  have hfix : ∀ y : dd.AmbientGroup, y ∈ fixedSubgroup d.steinberg ↔ τ y.val.val = y.val.val := by
    intro y
    have h1 : (d.steinberg y).val.val = τ y.val.val := by
      rw [d.steinberg_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, d.graphAut_def,
        coe_graphAutPoints]
      change cj P (dd.frobenius y).val.val = cj P (frob dd y.val.val)
      refine congrArg (cj P) (Matrix.ext fun r s ↦ ?_)
      exact (dd.coe_frobenius_apply y r s).trans (frob_apply dd _ r s).symm
    rw [mem_fixedSubgroup]
    constructor
    · intro h; rw [← h1, h]
    · intro h; exact Subtype.ext (Units.ext (h1.trans h))
  let ι := incD dd (fixedSubgroup d.steinberg)
  have root : ∀ k, swp o (fac n hn k).1 = (fac n hn k).1 → swp o (fac n hn k).2 = (fac n hn k).2 →
      InG ι (w (fac n hn k).1 * w (fac n hn k).2) := by
    intro k hk1 hk2
    have h1 := rt_val dd k 1
    rw [one_smul] at h1
    refine ⟨⟨rt dd k 1, (hfix _).2 ?_⟩, h1⟩
    rw [h1, map_add, map_one, map_mul]
    exact congrArg (1 + ·) (congrArg₂ (· * ·) ((hσ _).trans (by rw [hk1])) ((hσ _).trans (by rw [hk2])))
  have hne : ∀ i (hi : i < n - 1), (⟨i, by omega⟩ : Fin n) ≠ o := fun i hi h ↦ by
    have := congrArg Fin.val h
    simp only [o] at this
    omega
  have g1 : ∀ i (hi : i + 1 < n - 1),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)) := by
    intro i hi
    have := root (.inl (⟨i, by omega⟩ : Fin n).rev)
    have hi' : i + 1 < n := by omega
    simp only [fac, Fin.rev_rev, dif_pos hi'] at this
    exact this (swp_of_ne o (hne i (by omega))).1 (swp_of_ne o (hne (i + 1) hi)).2
  have g2 : ∀ i (hi : i + 1 < n - 1),
      InG ι (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro i hi
    have := root (.inr (⟨i, by omega⟩ : Fin n).rev)
    have hi' : i + 1 < n := by omega
    simp only [fac, Fin.rev_rev, dif_pos hi'] at this
    exact this (swp_of_ne o (hne (i + 1) hi)).1 (swp_of_ne o (hne i (by omega))).2
  -- the elements of the last plane
  let j : Fin n := ⟨n - 2, by omega⟩
  have hjo : j ≠ o := hne (n - 2) (by omega)
  have g3 : ∀ t : d.val.Closure, (t ^ q) ^ q = t →
      InG ι (w (.inl j) * (t • w (.inr o) + t ^ q • w (.inl o))) := by
    intro t ht
    have h1 := rt_val dd (.inl (⟨n - 2, by omega⟩ : Fin n).rev) t
    have h3 := rt_val dd (.inl (⟨n - 1, by omega⟩ : Fin n).rev) (t ^ q)
    have e1 : fac n hn (.inl (⟨n - 2, by omega⟩ : Fin n).rev) = (.inl j, .inr o) := by
      have hi' : n - 2 + 1 < n := by omega
      simp only [fac, Fin.rev_rev, dif_pos hi']
      refine Prod.ext rfl (congrArg Sum.inr (Fin.ext ?_))
      change n - 2 + 1 = n - 1
      omega
    have e2 : fac n hn (.inl (⟨n - 1, by omega⟩ : Fin n).rev) = (.inl j, .inl o) := by
      have hi' : ¬ (n - 1 + 1 < n) := by omega
      simp only [fac, Fin.rev_rev, dif_neg hi']
      rfl
    have e1' : fac dd.val.rank dd.four_le_rank (.inl (⟨n - 2, by omega⟩ : Fin n).rev) =
      (.inl j, .inr o) := e1
    have e2' : fac dd.val.rank dd.four_le_rank (.inl (⟨n - 1, by omega⟩ : Fin n).rev) =
      (.inl j, .inl o) := e2
    rw [e1'] at h1
    rw [e2'] at h3
    let y : dd.AmbientGroup := rt dd (.inl (⟨n - 2, by omega⟩ : Fin n).rev) t *
      rt dd (.inl (⟨n - 1, by omega⟩ : Fin n).rev) (t ^ q)
    have hy : y.val.val = 1 + w (.inl j) * (t • w (.inr o) + t ^ q • w (.inl o)) := by
      change (rt dd _ t).val.val * (rt dd _ (t ^ q)).val.val = _
      rw [h1, h3]
      change (1 + t • (w (.inl j) * w (.inr o))) * (1 + t ^ q • (w (.inl j) * w (.inl o))) = _
      have r1 : w (.inl j) * w (.inr o) * (w (.inl j) * w (.inl o)) = 0 := by
        have r2 := hw.rel' (k := .inr o) (l := .inl j) (by simpa using hjo)
        calc _ = w (.inl j) * (w (.inr o) * w (.inl j) + w (.inl j) * w (.inr o)) * w (.inl o) -
              w (.inl j) * w (.inl j) * w (.inr o) * w (.inl o) := by noncomm_ring
          _ = 0 := by rw [r2, hw.sq]; simp
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, r1, smul_zero,
        add_zero]
      abel
    refine ⟨⟨y, (hfix _).2 ?_⟩, hy⟩
    have hW := (plane_mem hF o hσ ht).2
    rw [hy, map_add, map_one, map_mul, hW, hσ, (swp_of_ne o hjo).1]
  have hq2 : 2 ≤ q := two_le_order dd
  have hq : ∀ a b : d.val.Closure, (a + b) ^ q = a ^ q + b ^ q := add_pow_order d.val
  have hcF : Nat.card d.val.fixedField = q := d.val.card_fixedField
  have hmL : ∀ t : d.val.Closure, (t ^ q) ^ q = t ↔
      t ∈ frobeniusFixedSubfield d.val.Closure d.val.characteristic (d.val.fieldExponent * 2) := by
    intro t
    rw [mem_frobeniusFixedSubfield, ← pow_mul, hq', d.val.fieldOrder_eq_characteristic_pow, ← pow_two,
      ← pow_mul]
  have hL : Nat.card (Lsub hF hq) = q ^ 2 := by
    have h1 : Nat.card (Lsub hF hq) =
        Nat.card (frobeniusFixedSubfield d.val.Closure d.val.characteristic (d.val.fieldExponent * 2)) :=
      Nat.card_congr (Equiv.subtypeEquivRight hmL)
    rw [h1, card_fixed_two]
  haveI hfF : Finite d.val.fixedField := Nat.finite_of_card_ne_zero (by omega)
  -- an element of the larger field
  obtain ⟨t, ht, ht'⟩ : ∃ t : d.val.Closure, (t ^ q) ^ q = t ∧ t ^ q ≠ t := by
    by_contra hcon
    push_neg at hcon
    have h1 : Nat.card (Lsub hF hq) ≤ Nat.card d.val.fixedField :=
      Nat.card_le_card_of_injective (fun t ↦ ⟨t.1, (hF.memF _).2 (hcon t.1 t.2)⟩)
        (fun a b hab ↦ Subtype.ext (congrArg (fun z : d.val.fixedField ↦ z.1) hab))
    rw [hL, hcF] at h1
    nlinarith
  have hU : ∀ g k, cj (ι g) (w k) ∈ Submodule.span d.val.Closure (Set.range w) := fun g k ↦
    points_keep_span n hn d.val.Closure g.1.2 k
  obtain ⟨hdim, hfin⟩ := tw_finrank hF hw e o hσ hq hcF hq2 hL
  haveI := hfin
  have l1 := g3 1 (by simp)
  rw [one_pow, one_smul, one_smul] at l1
  obtain ⟨f, E, h1, h3, h4⟩ := embed_O (incD_injective dd _) hF hw e hU
    (fun g X ↦ tau_cj τ _ ((hfix _).1 g.2) X)
    (fun z _ hz ↦ center_twistedD hw e hn
      (fun i j hi hj hij ↦ chain hw (n - 1) (by omega) g1 g2 i j hi hj hij) (Ne.symm ht') l1 (g3 t ht)
      (fun k ↦ mem_vsp_of_L (hU z k)) hz)
    (tw_span hF o hσ ht ht') hdim
  refine ⟨f, h3, ⟨False.elim, fun hs ↦ ?_⟩, h4⟩
  obtain ⟨U, h5, h6⟩ := (transport _ f E h1).1 hs
  exact tw_no_singular hF hw e o hσ (by omega) U h5 h6

end Kourovka.Spin.TypeD

namespace Kourovka.Blueprint

open Allowed TauCeti Kourovka.Spin

theorem concl_congr {G : Type} [Group G] {φ ψ : G →* G} (h : φ = ψ) {F : Type} [Field F] {N n : ℕ}
    (hN : N = n) {plus : Prop} (e : TypeD.Concl (FixedPointCandidate ψ) F N plus) :
    TypeD.Concl (FixedPointCandidate φ) F n plus := by
  subst h; subst hN; exact e

theorem iii_Link_D : III_Link_D := by
  rintro ⟨d, hv⟩ n q h hp
  dsimp only at h
  have hq : 0 < q.card := by rw [PrimePower.card_def, hp]; positivity
  rcases h with h | h <;> subst h
  · let d : TypeDLieIndex := ⟨⟨_, hv⟩, by simp⟩
    have hc : Nat.card d.val.fixedField = q.card := by
      rw [ValidLieTypeIndex.card_fixedField]
      simp [d, ValidLieTypeIndex.fieldOrder]
    obtain ⟨f, h1, h2, h3⟩ := concl_congr (n := n)
      ((ValidLieTypeIndex.steinberg_D hv).trans (GraphTwistedIndex.steinberg_D hv)) rfl
      (TypeD.embed_split d hp)
    exact ⟨d.val.fixedField, inferInstance, Nat.finite_of_card_ne_zero (by omega), f, hc, h1,
      ⟨fun _ ↦ h2.1 trivial, fun _ ↦ rfl⟩, h3⟩
  · let d : TypeTwistedDLieIndex := ⟨⟨_, hv⟩, by simp⟩
    have hc : Nat.card d.val.fixedField = q.card := by
      rw [ValidLieTypeIndex.card_fixedField]
      simp [d, ValidLieTypeIndex.fieldOrder]
    obtain ⟨f, h1, h2, h3⟩ := concl_congr (n := n)
      ((ValidLieTypeIndex.steinberg_twistedD hv).trans (GraphTwistedIndex.steinberg_twistedD hv)) rfl
      (TypeD.embed_twisted d hp)
    exact ⟨d.val.fixedField, inferInstance, Nat.finite_of_card_ne_zero (by omega), f, hc, h1,
      ⟨fun h ↦ (by cases h), fun h ↦ (h2.2 h).elim⟩, h3⟩

end Kourovka.Blueprint
