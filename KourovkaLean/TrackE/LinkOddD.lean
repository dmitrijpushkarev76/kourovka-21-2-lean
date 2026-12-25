import KourovkaLean.TrackE.LinkOddB
import KourovkaLean.Blueprint.LinksOdd

/-!
# The groups `D n q`, `twistedD n q`, `q` odd, on the natural module of dimension `2n`;
`Link_BD`
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin TauCeti TauCeti.TypeDSpinCarrier

/-- The operators. -/
noncomputable def wd (n : ℕ) (K : Type) [Field K] (k : Fin n ⊕ Fin n) :
    Matrix (Fin (dimension n)) (Fin (dimension n)) K := cst K (TypeD.vecD n k)

theorem cliffD (n : ℕ) {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : CliffD (wd n K) where
  two := h2
  ss := Sum.swap_swap
  c0 _ := one_ne_zero
  cs _ := rfl
  rel k l := by
    have := (TypeD.vecD_vectors n).rel_cst K k l
    refine this.trans ?_
    congr 1
    simp [vecB]
  comm X hX := commutant (TypeD.enum n) X (fun i ↦ hX (.inl i)) fun i ↦ hX (.inr i)

/-- The graph matrix is `c_o - a_o`, `o` the last index. -/
theorem graph_val (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] : (graphAutMatrix n hn K).val =
    wd n K (.inl ⟨n - 1, by omega⟩) - wd n K (.inr ⟨n - 1, by omega⟩) := by
  ext i j
  rw [coe_graphAutMatrix_apply, Matrix.sub_apply]
  change _ = ((crea (TypeD.enum n) ⟨n - 1, by omega⟩ i j : ℤ) : K) -
    ((anni (TypeD.enum n) ⟨n - 1, by omega⟩ i j : ℤ) : K)
  have h1 : i = graphBasisPerm n (by omega) j ↔
      TypeD.enum n i = DynkinType.typeDSpinGraphPerm n (by omega) (TypeD.enum n j) := by
    rw [← (TypeD.enum n).apply_eq_iff_eq, TypeD.enum_apply, TypeD.enum_apply, TypeD.enum_apply,
      signSet_graphBasisPerm]
  simp only [crea, anni, Matrix.of_apply, graphBasisScale, h1]
  simp only [← TypeD.enum_apply]
  by_cases hs : (⟨n - 1, by omega⟩ : Fin n) ∈ TypeD.enum n j
  · rw [DynkinType.typeDSpinGraphPerm_of_mem n (by omega) hs]
    simp only [hs, not_true_eq_false, false_and, if_false, true_and, if_true, Int.cast_zero, zero_sub]
    split_ifs
    · rw [eq_intCast, Int.cast_neg]
    · rw [Int.cast_zero, neg_zero]
  · rw [DynkinType.typeDSpinGraphPerm_of_notMem n (by omega) hs]
    simp only [hs, not_false_eq_true, false_and, if_false, true_and, Int.cast_zero, sub_zero]
    split_ifs
    · rw [eq_intCast]
    · rw [Int.cast_zero]

theorem graph_inv_val (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] :
    ((graphAutMatrix n hn K)⁻¹).val = -(graphAutMatrix n hn K).val := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [mul_neg, ← Units.val_mul, graphAutMatrix_mul_self, Units.val_neg, Units.val_one, neg_neg]

/-- The graph matrix maps `c_o` to `-a_o`, `a_o` to `-c_o` and the other vectors to their
negatives. -/
theorem graph_conj (n : ℕ) (hn : 4 ≤ n) {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {o : Fin n}
    (ho : o = ⟨n - 1, by omega⟩) (k : Fin n ⊕ Fin n) :
    cj (graphAutMatrix n hn K) (wd n K k) = (-1 : K) • wd n K (swp o k) := by
  have hw := cliffD n h2
  have hP : (graphAutMatrix n hn K).val = wd n K (.inl o) - wd n K (.inr o) := by
    rw [graph_val, ho]
  have hP2 : (graphAutMatrix n hn K).val * (graphAutMatrix n hn K).val = -1 := by
    rw [← Units.val_mul, graphAutMatrix_mul_self, Units.val_neg, Units.val_one]
  rw [cj, graph_inv_val, neg_smul, one_smul, mul_neg, neg_inj]
  have hca : wd n K (.inr o) * wd n K (.inl o) + wd n K (.inl o) * wd n K (.inr o) = 1 := by
    have := rel1 hw (.inl o); rwa [one_smul] at this
  have h1 := sq_zero hw (k := .inl o) (by simp)
  have h2 := sq_zero hw (k := .inr o) (by simp)
  set C := wd n K (.inl o)
  set A := wd n K (.inr o)
  by_cases hk1 : k = .inl o
  · subst hk1
    rw [swp, Equiv.swap_apply_left, hP]
    calc (C - A) * C * (C - A) = C * C * C - C * C * A - A * (C * C) + (A * C + C * A) * A - C * (A * A) := by
          noncomm_ring
      _ = A := by rw [hca, h1, h2]; simp
  by_cases hk2 : k = .inr o
  · subst hk2
    rw [swp, Equiv.swap_apply_right, hP]
    calc (C - A) * A * (C - A) = (A * C + C * A) * C - A * (C * C) - C * (A * A) - A * A * C + A * A * A := by
          noncomm_ring
      _ = C := by rw [hca, h1, h2]; simp
  rw [swp, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have h3 : C * wd n K k + wd n K k * C = 0 := rel0 hw (by simpa using hk2)
  have h4 : A * wd n K k + wd n K k * A = 0 := rel0 hw (by simpa using hk1)
  have h5 : (graphAutMatrix n hn K).val * wd n K k = -(wd n K k * (graphAutMatrix n hn K).val) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [hP]
    calc _ = (C * wd n K k + wd n K k * C) - (A * wd n K k + wd n K k * A) := by noncomm_ring
      _ = 0 := by rw [h3, h4, sub_zero]
  rw [h5, neg_mul, mul_assoc, hP2, mul_neg, mul_one, neg_neg]

variable (d : TypeDDiagramLieIndex)

theorem rt_val (k : Fin d.val.rank ⊕ Fin d.val.rank) (t : d.val.Closure) :
    (TypeD.rt d k t).val.val = 1 + t • (wd d.val.rank d.val.Closure
      (TypeD.fac d.val.rank d.four_le_rank k).1 * wd d.val.rank d.val.Closure
        (TypeD.fac d.val.rank d.four_le_rank k).2) := by
  have h := coe_rootSubgroupPoints_eq_one_add_smul d.val.rank d.four_le_rank k d.val.Closure (.ofAdd t)
  rw [toAdd_ofAdd, TypeD.root_eq] at h
  refine h.trans ?_
  congr 2
  exact cst_mul _ _ _

theorem keepsD (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] {g : GL (Fin (dimension n)) K}
    (hg : g ∈ points n hn K) : KeepsL (wd n K) g := fun k ↦
  ((mem_keeps.1 (TypeD.points_keep n hn K hg)) k).1

/-- Type `+`: a totally singular subspace of dimension `n`. -/
def HasSing (n : ℕ) (F : Type) [Field F] (Q : QuadraticForm F (Fin (2 * n) → F)) : Prop :=
  ∃ U : Submodule F (Fin (2 * n) → F), Module.finrank F U = n ∧ ∀ u ∈ U, Q u = 0

theorem out_D (d : TypeDLieIndex) (hp : d.val.characteristic ≠ 2) :
    Out d.Group d.val.fieldOrder (2 * d.val.rank) fun F _ Q ↦ HasSing d.val.rank F Q := by
  set dd := d.toTypeDDiagramLieIndex with hdd
  letI : Invertible (2 : d.val.fixedField) := invertibleOfNonzero (two_ne_fixed d.val hp)
  have h2 := two_ne d.val hp
  have hn : 4 ≤ d.val.rank := dd.four_le_rank
  set w := wd d.val.rank d.val.Closure with hw'
  have hw : CliffD w := cliffD _ h2
  have e : Fin (dimension d.val.rank) := (TypeD.enum d.val.rank).symm ∅
  have hF : Frm d.val.fixedField d.val.fieldOrder (frobM d.val (dimension d.val.rank)) (1 : d.val.Closure) :=
    ⟨fun _ ↦ ValidLieTypeIndex.mem_fixedField, fun a X ↦ frobM_smul d.val a X, one_mul 1⟩
  have hσ : ∀ k, frobM d.val _ (w k) = w k := fun k ↦ frobM_cst d.val _
  have hfix : ∀ y : dd.AmbientGroup,
      y ∈ fixedSubgroup d.steinberg ↔ frobM d.val _ y.val.val = y.val.val := by
    intro y
    rw [mem_fixedSubgroup, d.steinberg_def]
    constructor
    · intro h
      ext r s
      rw [frobM_apply]
      exact (dd.coe_frobenius_apply y r s).symm.trans (by rw [h])
    · intro h
      refine Subtype.ext (Units.ext ?_)
      ext r s
      exact (dd.coe_frobenius_apply y r s).trans ((frobM_apply d.val _ r s).symm.trans (by rw [h]))
  let ι := TypeD.incD dd (fixedSubgroup d.steinberg)
  have root : ∀ k, InG ι (w (TypeD.fac d.val.rank hn k).1 * w (TypeD.fac d.val.rank hn k).2) := by
    intro k
    have h1 := rt_val dd k 1
    rw [one_smul] at h1
    refine ⟨⟨TypeD.rt dd k 1, (hfix _).2 ?_⟩, h1⟩
    rw [h1, map_add, map_one, map_mul]
    exact congrArg (1 + ·) (congrArg₂ (· * ·) (hσ _) (hσ _))
  have g1 : ∀ i (hi : i + 1 < d.val.rank),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)) := by
    intro i hi
    have := root (.inl (⟨i, by omega⟩ : Fin d.val.rank).rev)
    simp only [TypeD.fac, Fin.rev_rev, dif_pos hi] at this
    exact this
  have g2 : ∀ i (hi : i + 1 < d.val.rank),
      InG ι (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro i hi
    have := root (.inr (⟨i, by omega⟩ : Fin d.val.rank).rev)
    simp only [TypeD.fac, Fin.rev_rev, dif_pos hi] at this
    exact this
  have g3 : InG ι (w (.inl ⟨d.val.rank - 2, by omega⟩) * w (.inl ⟨d.val.rank - 1, by omega⟩)) := by
    have := root (.inl (⟨d.val.rank - 1, by omega⟩ : Fin d.val.rank).rev)
    have h3 : ¬ (d.val.rank - 1 + 1 < d.val.rank) := by omega
    simp only [TypeD.fac, Fin.rev_rev, dif_neg h3] at this
    exact this
  have hU : ∀ g, KeepsL w (ι g) := fun g ↦ keepsD d.val.rank hn d.val.Closure g.1.2
  have hmem : ∀ k, w k ∈ VF w hF := fun k ↦ ⟨wL k, by rw [one_smul]; exact hσ k⟩
  obtain ⟨Q, E, hQ, hE, hR⟩ := link_main (TypeD.incD_injective dd _) hF hw e hU
    (fun g X ↦ TypeD.tau_cj (frobM d.val _) _ ((hfix _).1 g.2) X)
    (fun z _ hz ↦ center_D_odd hw e idxD (by omega) casesD
      (fun i j hij ↦ chainL hw e idxD d.val.rank le_rfl g1 g2 i j i.2 j.2 hij) g3 (hU z) hz)
    (fun k ↦ ⟨w k, hmem k⟩) (fun k ↦ Submodule.subset_span ⟨k, rfl⟩) (D := 2 * d.val.rank)
    (by simp; ring)
  exact ⟨d.val.fixedField, inferInstance, finite_fixed d.val, inferInstance, Q, hQ,
    d.val.card_fixedField, (TypeD.transport _ Q E hE).2 (split_singularL hF hw e hmem), hR⟩

theorem out_twistedD (d : TypeTwistedDLieIndex) (hp : d.val.characteristic ≠ 2) :
    Out d.Group d.val.fieldOrder (2 * d.val.rank) fun F _ Q ↦ ¬ HasSing d.val.rank F Q := by
  set dd := d.toTypeDDiagramLieIndex with hdd
  letI : Invertible (2 : d.val.fixedField) := invertibleOfNonzero (two_ne_fixed d.val hp)
  have h2 := two_ne d.val hp
  have hn : 4 ≤ d.val.rank := dd.four_le_rank
  set n := d.val.rank with hn'
  set q := d.val.fieldOrder with hq'
  set w := wd n d.val.Closure with hw'
  have hw : CliffD w := cliffD _ h2
  have e : Fin (dimension n) := (TypeD.enum n).symm ∅
  let o : Fin n := ⟨n - 1, by omega⟩
  let P := graphAutMatrix n hn d.val.Closure
  let τ := (TypeD.cjHom P).comp (frobM d.val _)
  have hF : Frm d.val.fixedField q τ (-1 : d.val.Closure) :=
    ⟨fun _ ↦ ValidLieTypeIndex.mem_fixedField, fun a X ↦ by
      change cj P (frobM d.val _ (a • X)) = a ^ q • cj P (frobM d.val _ X)
      rw [frobM_smul, cj_smul], by ring⟩
  have hσ : ∀ k, τ (w k) = (-1 : d.val.Closure) • w (swp o k) := fun k ↦ by
    change cj P (frobM d.val _ (w k)) = _
    have : frobM d.val _ (w k) = w k := frobM_cst d.val _
    rw [this]
    exact graph_conj n hn h2 rfl k
  have hfix : ∀ y : dd.AmbientGroup, y ∈ fixedSubgroup d.steinberg ↔ τ y.val.val = y.val.val := by
    intro y
    have h1 : (d.steinberg y).val.val = τ y.val.val := by
      rw [d.steinberg_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, d.graphAut_def,
        coe_graphAutPoints]
      change cj P (dd.frobenius y).val.val = cj P (frobM d.val _ y.val.val)
      refine congrArg (cj P) (Matrix.ext fun r s ↦ ?_)
      exact (dd.coe_frobenius_apply y r s).trans (frobM_apply d.val _ r s).symm
    rw [mem_fixedSubgroup]
    constructor
    · intro h; rw [← h1, h]
    · intro h; exact Subtype.ext (Units.ext (h1.trans h))
  let ι := TypeD.incD dd (fixedSubgroup d.steinberg)
  have hprod : ∀ X Y : Matrix (Fin (dimension n)) (Fin (dimension n)) d.val.Closure,
      τ X = (-1 : d.val.Closure) • X → τ Y = (-1 : d.val.Closure) • Y → τ (1 + X * Y) = 1 + X * Y := by
    intro X Y hX hY
    rw [map_add, map_one, map_mul, hX, hY, neg_smul, neg_smul, one_smul, one_smul, neg_mul_neg]
  have root : ∀ k, swp o (TypeD.fac n hn k).1 = (TypeD.fac n hn k).1 →
      swp o (TypeD.fac n hn k).2 = (TypeD.fac n hn k).2 →
      InG ι (w (TypeD.fac n hn k).1 * w (TypeD.fac n hn k).2) := by
    intro k hk1 hk2
    have h1 := rt_val dd k 1
    rw [one_smul] at h1
    refine ⟨⟨TypeD.rt dd k 1, (hfix _).2 ?_⟩, h1⟩
    rw [h1]
    exact hprod _ _ ((hσ _).trans (by rw [hk1])) ((hσ _).trans (by rw [hk2]))
  have hne : ∀ i (hi : i < n - 1), (⟨i, by omega⟩ : Fin n) ≠ o := fun i hi h ↦ by
    have := congrArg Fin.val h
    simp only [o] at this
    omega
  have g1 : ∀ i (hi : i + 1 < n - 1),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)) := by
    intro i hi
    have := root (.inl (⟨i, by omega⟩ : Fin n).rev)
    have hi' : i + 1 < n := by omega
    simp only [TypeD.fac, Fin.rev_rev, dif_pos hi'] at this
    exact this (swp_of_ne o (hne i (by omega))).1 (swp_of_ne o (hne (i + 1) hi)).2
  have g2 : ∀ i (hi : i + 1 < n - 1),
      InG ι (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro i hi
    have := root (.inr (⟨i, by omega⟩ : Fin n).rev)
    have hi' : i + 1 < n := by omega
    simp only [TypeD.fac, Fin.rev_rev, dif_pos hi'] at this
    exact this (swp_of_ne o (hne (i + 1) hi)).1 (swp_of_ne o (hne i (by omega))).2
  -- the elements of the last plane
  let j : Fin n := ⟨n - 2, by omega⟩
  have hjo : j ≠ o := hne (n - 2) (by omega)
  have g3 : ∀ t : d.val.Closure, (t ^ q) ^ q = t →
      InG ι (w (.inl j) * (t • w (.inr o) + t ^ q • w (.inl o))) := by
    intro t ht
    have h1 := rt_val dd (.inl (⟨n - 2, by omega⟩ : Fin n).rev) t
    have h3 := rt_val dd (.inl (⟨n - 1, by omega⟩ : Fin n).rev) (t ^ q)
    have e1 : TypeD.fac n hn (.inl (⟨n - 2, by omega⟩ : Fin n).rev) = (.inl j, .inr o) := by
      have hi' : n - 2 + 1 < n := by omega
      simp only [TypeD.fac, Fin.rev_rev, dif_pos hi']
      refine Prod.ext rfl (congrArg Sum.inr (Fin.ext ?_))
      change n - 2 + 1 = n - 1
      omega
    have e2 : TypeD.fac n hn (.inl (⟨n - 1, by omega⟩ : Fin n).rev) = (.inl j, .inl o) := by
      have hi' : ¬ (n - 1 + 1 < n) := by omega
      simp only [TypeD.fac, Fin.rev_rev, dif_neg hi']
      rfl
    have e1' : TypeD.fac dd.val.rank dd.four_le_rank (.inl (⟨n - 2, by omega⟩ : Fin n).rev) =
      (.inl j, .inr o) := e1
    have e2' : TypeD.fac dd.val.rank dd.four_le_rank (.inl (⟨n - 1, by omega⟩ : Fin n).rev) =
      (.inl j, .inl o) := e2
    rw [e1'] at h1
    rw [e2'] at h3
    let y : dd.AmbientGroup := TypeD.rt dd (.inl (⟨n - 2, by omega⟩ : Fin n).rev) t *
      TypeD.rt dd (.inl (⟨n - 1, by omega⟩ : Fin n).rev) (t ^ q)
    have hy : y.val.val = 1 + w (.inl j) * (t • w (.inr o) + t ^ q • w (.inl o)) := by
      change (TypeD.rt dd _ t).val.val * (TypeD.rt dd _ (t ^ q)).val.val = _
      rw [h1, h3]
      change (1 + t • (w (.inl j) * w (.inr o))) * (1 + t ^ q • (w (.inl j) * w (.inl o))) = _
      have r1 : w (.inl j) * w (.inr o) * (w (.inl j) * w (.inl o)) = 0 := by
        have r2 := rel0 hw (k := .inr o) (l := .inl j) (by simpa using hjo)
        calc _ = w (.inl j) * (w (.inr o) * w (.inl j) + w (.inl j) * w (.inr o)) * w (.inl o) -
              w (.inl j) * w (.inl j) * w (.inr o) * w (.inl o) := by noncomm_ring
          _ = 0 := by rw [r2, sq_zero hw (by simp)]; simp
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, r1, smul_zero,
        add_zero]
      abel
    refine ⟨⟨y, (hfix _).2 ?_⟩, hy⟩
    rw [hy]
    exact hprod _ _ ((hσ _).trans (by rw [(swp_of_ne o hjo).1])) (plane_memL hF o hσ ht).2
  have hq2 : 2 ≤ q := TypeD.two_le_order dd
  have hcF : Nat.card d.val.fixedField = q := d.val.card_fixedField
  haveI hfF : Finite d.val.fixedField := finite_fixed d.val
  -- an element of the larger field
  obtain ⟨t, ht, ht'⟩ : ∃ t : d.val.Closure, (t ^ q) ^ q = t ∧ t ^ q ≠ t := by
    by_contra hcon
    push Not at hcon
    have hmL : ∀ t : d.val.Closure, (t ^ q) ^ q = t ↔
        t ∈ frobeniusFixedSubfield d.val.Closure d.val.characteristic (d.val.fieldExponent * 2) := by
      intro t
      rw [mem_frobeniusFixedSubfield, ← pow_mul, hq', d.val.fieldOrder_eq_characteristic_pow,
        ← pow_two, ← pow_mul]
    have h1 : Nat.card (frobeniusFixedSubfield d.val.Closure d.val.characteristic
        (d.val.fieldExponent * 2)) ≤ Nat.card d.val.fixedField :=
      Nat.card_le_card_of_injective (fun t ↦ ⟨t.1, (hF.memF _).2 (hcon t.1 ((hmL _).2 t.2))⟩)
        (fun a b hab ↦ Subtype.ext (congrArg (fun z : d.val.fixedField ↦ z.1) hab))
    rw [TypeD.card_fixed_two, hcF] at h1
    nlinarith
  have hU : ∀ g, KeepsL w (ι g) := fun g ↦ keepsD n hn d.val.Closure g.1.2
  have l1 := g3 1 (by simp)
  rw [one_pow] at l1
  obtain ⟨u, hu⟩ := tw_family hF o hσ ht ht'
  obtain ⟨Q, E, hQ, hE, hR⟩ := link_main (TypeD.incD_injective dd _) hF hw e hU
    (fun g X ↦ TypeD.tau_cj τ _ ((hfix _).1 g.2) X)
    (fun z _ hz ↦ center_twistedD_odd hw e idxD hn casesD
      (fun i j hi hj hij ↦ chainL hw e idxD (n - 1) (by omega) g1 g2 i j hi hj hij) (Ne.symm ht')
      l1 (g3 t ht) (hU z) hz)
    u hu (D := 2 * n) (by simp; ring)
  refine ⟨d.val.fixedField, inferInstance, hfF, inferInstance, Q, hQ, hcF, fun hs ↦ ?_, hR⟩
  obtain ⟨U, h5, h6⟩ := (TypeD.transport _ Q E hE).1 hs
  haveI : Module.Finite d.val.fixedField (VF w hF) := Module.Finite.equiv E
  exact tw_no_singularL hF hw e o hσ (by omega) U h5 h6

end Kourovka.Blueprint.TrackE

namespace Kourovka.Blueprint

open Allowed TauCeti Module

theorem TrackE.out_congr {G : Type} [Group G] {φ ψ : G →* G} (h : φ = ψ) {q D : ℕ}
    {typ : ∀ (F : Type) [Field F], QuadraticForm F (Fin D → F) → Prop}
    (e : TrackE.Out (FixedPointCandidate ψ) q D typ) : TrackE.Out (FixedPointCandidate φ) q D typ := by
  subst h; exact e

theorem TrackE.out_dim {Γ : Type} [Group Γ] {q n n' : ℕ} (h : n = n')
    (e : TrackE.Out Γ q (2 * n + 1) fun _ _ _ ↦ True) :
    TrackE.Out Γ q (2 * n' + 1) fun _ _ _ ↦ True := by
  subst h; exact e

theorem link_BD : Link_BD := by
  rintro - - ⟨d, hv⟩ n ⟨hn3, q, hq, h⟩ hC
  dsimp only at h hC
  have hchar : ∀ d' : LieTypeIndex, d' = d → d'.characteristic ≠ 2 := by
    rintro d' rfl
    rcases h with rfl | rfl | rfl | rfl <;> exact hq
  rcases h with rfl | rfl | rfl | rfl
  · exact (hC q rfl).elim
  · let d : TypeBLieIndex := ⟨⟨_, hv⟩, trivial⟩
    have hrank : d.carrierRank + 1 = n := by rw [d.carrierRank_add_one]; rfl
    obtain ⟨F, i1, i2, i3, Q, hQ, h1, -, X, π, h3⟩ := TrackE.out_congr
      ((ValidLieTypeIndex.steinberg_B hv).trans (GraphTwistedIndex.steinberg_B hv))
      (TrackE.out_dim hrank (TrackE.out_B d hq (by omega)))
    exact ⟨F, i1, i2, i3, Q, hQ, h1, fun h ↦ (h q rfl).elim, X, π, h3⟩
  · let d : TypeDLieIndex := ⟨⟨_, hv⟩, by simp⟩
    obtain ⟨F, i1, i2, i3, Q, hQ, h1, h2, X, π, h3⟩ := TrackE.out_congr
      ((ValidLieTypeIndex.steinberg_D hv).trans (GraphTwistedIndex.steinberg_D hv))
      (TrackE.out_D d hq)
    exact ⟨F, i1, i2, i3, Q, hQ, h1, fun _ ↦ ⟨fun _ ↦ h2, fun _ ↦ ⟨q, rfl⟩⟩, X, π, h3⟩
  · let d : TypeTwistedDLieIndex := ⟨⟨_, hv⟩, by simp⟩
    obtain ⟨F, i1, i2, i3, Q, hQ, h1, h2, X, π, h3⟩ := TrackE.out_congr
      ((ValidLieTypeIndex.steinberg_twistedD hv).trans (GraphTwistedIndex.steinberg_twistedD hv))
      (TrackE.out_twistedD d hq)
    exact ⟨F, i1, i2, i3, Q, hQ, h1, fun _ ↦ ⟨fun ⟨_, h⟩ ↦ (by cases h), fun h ↦ (h2 h).elim⟩,
      X, π, h3⟩

end Kourovka.Blueprint
