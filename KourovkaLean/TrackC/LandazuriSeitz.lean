import KourovkaLean.TrackC.IrredRep
import KourovkaLean.TrackC.TwistedInput
import KourovkaLean.TrackA.LinkA1
import KourovkaLean.Item2.LemmaVII2
import KourovkaLean.TrackC.Upper
import TauCeti.GroupTheory.SpecificGroups.CFSG.TrialityD4.NegativeRoot
import TauCeti.Algebra.Lie.D4.Tripled.Realization
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.ReeG2

/-!
# Vol. II, Part VII, VII.3: `³D₄(Q)` and `²G₂(Q)`, by Landazuri-Seitz-Zalesskii

The entry of the list needs an irreducible projective representation, so one has to know that the
groups are not solvable. For `²G₂(Q)` this is in TauCeti. `³D₄(Q)` contains the root subgroups of the
`A₂` system of the long roots fixed by triality, and they generate a perfect group.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType
open scoped Matrix commutatorElement

theorem exists_perfect_DCQ {H : Type} [Group H] (L : Subgroup H) (hL : ⁅L, L⁆ = L) (hL1 : L ≠ ⊥) :
    ∃ L' : Subgroup (DerivedCentralQuotient H), ⁅L', L'⁆ = L' ∧ L' ≠ ⊥ := by
  have h1 : L ≤ commutator H := by
    rw [← hL, commutator_def]; exact commutator_mono le_top le_top
  have hc : commutator L = ⊤ := by
    apply map_injective L.subtype_injective
    rw [map_subtype_commutator, hL, ← MonoidHom.range_eq_map, L.range_subtype]
  let j : L →* DerivedCentralQuotient H := (QuotientGroup.mk' _).comp (inclusion h1)
  refine ⟨j.range, ?_, fun h ↦ hL1 ?_⟩
  · rw [MonoidHom.range_eq_map, ← map_commutator, ← commutator_def, hc]
  · -- otherwise `L` is abelian
    have h2 : ∀ x y : L, x * y = y * x := by
      intro x y
      have h3 : j x = 1 := by
        rw [← mem_bot, ← h]; exact ⟨x, rfl⟩
      have h4 : inclusion h1 x ∈ center (commutator H) := (QuotientGroup.eq_one_iff _).1 h3
      have h5 := mem_center_iff.1 h4 (inclusion h1 y)
      exact Subtype.ext (congrArg (fun z : commutator H ↦ (z : H)) h5).symm
    rw [← hL, eq_bot_iff, commutator_le]
    intro x hx y hy
    have h3 : x * y = y * x := congrArg Subtype.val (h2 ⟨x, hx⟩ ⟨y, hy⟩)
    rw [mem_bot, commutatorElement_def, h3]; group

/-- Fixed points of a graph-field endomorphism on root subgroups fixed by the graph symmetry: they
generate a perfect group if each root is the sum of two others. -/
theorem perfect_fixed {t : DynkinType} {ht : t.Valid} [(t.rationalRootSystem ht).IsNotG2]
    {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) [CharP K p]
    {k : ℕ} (hk : k ≠ 0) (D : t.ChevalleyDatum ht) (Φ : D.points K →* D.points K)
    {ι : Type} [Nonempty ι] (R : ι → Fin t.numRoots)
    (hΦ : ∀ i, ∃ e : K, e ≠ 0 ∧ ∀ u : K, Φ (D.rootSubgroupPoints (R i) K (.ofAdd u)) =
      D.rootSubgroupPoints (R i) K (.ofAdd (e * u ^ p ^ k)))
    (hR : ∀ i, ∃ j l, (t.simplyConnectedRootDatum ht).root (R i) =
        (t.simplyConnectedRootDatum ht).root (R j) + (t.simplyConnectedRootDatum ht).root (R l) ∧
      2 • (t.simplyConnectedRootDatum ht).root (R j) + (t.simplyConnectedRootDatum ht).root (R l) ∉
        Set.range (t.simplyConnectedRootDatum ht).root ∧
      (t.simplyConnectedRootDatum ht).root (R j) + 2 • (t.simplyConnectedRootDatum ht).root (R l) ∉
        Set.range (t.simplyConnectedRootDatum ht).root) :
    ∃ L : Subgroup (fixedSubgroup Φ), ⁅L, L⁆ = L ∧ L ≠ ⊥ := by
  choose e he0 he using hΦ
  have hfix : ∀ i u, u ∈ solSet K p k (e i) ↔
      Φ (D.rootSubgroupPoints (R i) K (.ofAdd u)) = D.rootSubgroupPoints (R i) K (.ofAdd u) := by
    intro i u
    rw [he, mem_solSet]
    exact ⟨fun h ↦ by rw [h], fun h ↦ Multiplicative.ofAdd.injective
      (D.rootSubgroupPoints_injective _ K h)⟩
  let X : Set (fixedSubgroup Φ) := {g | ∃ i u, u ∈ solSet K p k (e i) ∧
    (g : D.points K) = D.rootSubgroupPoints (R i) K (.ofAdd u)}
  refine ⟨closure X, le_antisymm (commutator_le_self _) ?_, fun h ↦ ?_⟩
  · rw [closure_le]
    rintro g ⟨i, c, hc, hg⟩
    obtain ⟨j, l, h1, h2, h3⟩ := hR i
    obtain ⟨u, hu, hu0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk (he0 j)
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk (he0 l)
    have hN : ((t.structureConstant ht (R j) (R l) : ℤ) : K) ≠ 0 := by
      have := t.isReduced_simplyConnectedRootDatum ht
      have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root'
        ⟨R i, h1⟩
      have h4 : (t.simplyConnectedRootDatum ht).chainBotCoeff (R j) (R l) ≤ 1 := by
        by_contra hc
        obtain ⟨m, hm⟩ := (RootPairing.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli
          (n := 2)).2 (by omega)
        refine three_nsmul_add_notMem_range_root (t := t) (ht := ht) (R j) m ⟨R i, ?_⟩
        rw [hm, h1]; module
      have h5 : ¬ (p : ℤ) ∣ t.structureConstant ht (R j) (R l) := by
        rw [Int.natCast_dvd, natAbs_structureConstant h1]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        have := hp.out.two_le
        omega
      rwa [ne_eq, CharP.intCast_eq_zero_iff K p]
    set N : K := ((t.structureConstant ht (R j) (R l) : ℤ) : K)
    have key : ∀ v', ⁅D.rootSubgroupPoints (R j) K (.ofAdd u),
        D.rootSubgroupPoints (R l) K (.ofAdd v')⁆ =
        D.rootSubgroupPoints (R i) K (.ofAdd (N * (u * v'))) := fun v' ↦
      D.commutatorElement_rootSubgroup_of_root_eq_add h1 h2 h3 K u v'
    have hc0 : N * (u * v) ∈ solSet K p k (e i) := by
      rw [hfix, ← key, map_commutatorElement, (hfix j u).1 hu, (hfix l v).1 hv]
    have hcne : N * (u * v) ≠ 0 := mul_ne_zero hN (mul_ne_zero hu0 hv0)
    have hr := div_pow_eq hc hc0 hcne
    set r := c / (N * (u * v))
    have hrv : r * v ∈ solSet K p k (e l) := by
      rw [mem_solSet, mul_pow, hr, mul_left_comm, mem_solSet.1 hv]
    have hgc : g = ⁅(⟨_, (hfix j u).1 hu⟩ : fixedSubgroup Φ),
        (⟨_, (hfix l (r * v)).1 hrv⟩ : fixedSubgroup Φ)⁆ := by
      apply Subtype.ext
      change (g : D.points K) = ⁅D.rootSubgroupPoints (R j) K (.ofAdd u),
        D.rootSubgroupPoints (R l) K (.ofAdd (r * v))⁆
      rw [hg, key]
      congr 2
      have : r * (N * (u * v)) = c := div_mul_cancel₀ _ hcne
      rw [← this]; ring
    rw [hgc]
    exact commutator_mem_commutator (subset_closure ⟨j, u, hu, rfl⟩)
      (subset_closure ⟨l, r * v, hrv, rfl⟩)
  · let i := Classical.arbitrary ι
    obtain ⟨u, hu, hu0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk (he0 i)
    have h1 : (⟨_, (hfix i u).1 hu⟩ : fixedSubgroup Φ) ∈ closure X :=
      subset_closure ⟨i, u, hu, rfl⟩
    rw [h, mem_bot] at h1
    exact hu0 (Multiplicative.ofAdd.injective (D.rootSubgroupPoints_injective (R i) K
      ((congrArg Subtype.val h1).trans (map_one _).symm)))

/-! ## The roots of `D₄` fixed by triality -/

/-- `e₁ - e₂`, `e₀ + e₂`, their sum, and the negatives. -/
def triVec : Fin 6 → Fin 4 → ℤ :=
  ![![0, 1, -1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0], ![0, -1, 1, 0], ![-1, 0, -1, 0], ![-1, -1, 0, 0]]

theorem triVec_norm (i : Fin 6) : triVec i ⬝ᵥ triVec i = 2 := by revert i; decide

/-- The root indices. -/
noncomputable def triRoot (i : Fin 6) : Fin (2 * 4 * (4 - 1)) :=
  (typeDRootEquiv 4 le_rfl).symm ⟨triVec i, triVec_norm i⟩

theorem triRoot_val (i : Fin 6) : (typeDRootEquiv 4 le_rfl (triRoot i)).val = triVec i := by
  rw [triRoot, Equiv.apply_symm_apply]

theorem triRoot_root (i : Fin 6) (j : Fin 4) :
    (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot i) j =
      triVec i ⬝ᵥ typeDSimpleRoot 4 (by omega) j := by
  rw [root_typeDSimplyConnectedRootDatum, triRoot_val]

theorem triRoot_sum (i j l : Fin 6) (h : triVec i = triVec j + triVec l) :
    (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot i) =
      (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot j) +
        (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot l) := by
  funext m
  rw [Pi.add_apply, triRoot_root, triRoot_root, triRoot_root, h, add_dotProduct]

theorem triRoot_notMem (j l : Fin 6) (h : triVec j ⬝ᵥ triVec l = -1) :
    2 • (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot j) +
      (typeDSimplyConnectedRootDatum 4 le_rfl).root (triRoot l) ∉
        Set.range (typeDSimplyConnectedRootDatum 4 le_rfl).root := by
  rintro ⟨m, hm⟩
  have hev : ∀ i, Even (∑ a, triVec i a) := by decide
  have h1 := congrArg (· ⬝ᵥ typeDSimpleRootCoordinates 4 (by omega) (triVec j)) hm
  simp only [add_dotProduct, smul_dotProduct] at h1
  rw [root_dotProduct_typeDSimpleRootCoordinates _ _ (hev j),
    root_dotProduct_typeDSimpleRootCoordinates _ _ (hev j),
    root_dotProduct_typeDSimpleRootCoordinates _ _ (hev j), triRoot_val, triRoot_val, triVec_norm,
    dotProduct_comm (triVec l), h] at h1
  have h2 : (typeDRootEquiv 4 le_rfl m).val ⬝ᵥ triVec j = 3 := by rw [h1]; norm_num
  have h3 : (typeDRootEquiv 4 le_rfl m).val ⬝ᵥ (typeDRootEquiv 4 le_rfl m).val = 2 :=
    (typeDRootEquiv 4 le_rfl m).property
  have h4 := triVec_norm j
  generalize (typeDRootEquiv 4 le_rfl m).val = x at h2 h3
  generalize triVec j = y at h2 h4
  simp only [dotProduct, Fin.sum_univ_four] at h2 h3 h4
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2),
    sq_nonneg (x 3 - y 3)]

theorem triRoot_fixed (i : Fin 6) (h : trialityPermD4 ∈ (D 4).diagramSymmetry) :
    diagramRootPerm (valid_D.mpr le_rfl) h (triRoot i) = triRoot i := by
  have hdat : (D 4).simplyConnectedRootDatum (valid_D.mpr le_rfl) =
    typeDSimplyConnectedRootDatum 4 le_rfl := simplyConnectedRootDatum_D 4 _
  apply ((D 4).simplyConnectedRootDatum (valid_D.mpr le_rfl)).root.injective
  refine (root_diagramRootPerm (valid_D.mpr le_rfl) h (triRoot i)).trans ?_
  rw [hdat]
  funext j
  refine (triRoot_root i _).trans (Eq.trans ?_ (triRoot_root i j).symm)
  revert i j
  decide

theorem exists_triSum : ∀ i : Fin 6, ∃ j l : Fin 6, triVec i = triVec j + triVec l ∧
    triVec j ⬝ᵥ triVec l = -1 := by decide

set_option maxHeartbeats 2000000 in
-- equations between points of the tripled carrier
/-- `³D₄(Q)` has a nontrivial perfect subgroup. -/
theorem perfect_triality (d : ValidLieTypeIndex) (q : PrimePower) (h : d.val = .trialityD4 q)
    (hp : q.p ≠ 2) : ∃ L : Subgroup d.Group, ⁅L, L⁆ = L ∧ L ≠ ⊥ := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  let dd : ValidLieTypeIndex := ⟨.trialityD4 q, hv⟩
  let d' : TypeTrialityD4LieIndex := ⟨dd, by simp [dd]⟩
  haveI : Fact dd.characteristic.Prime := ⟨dd.val.characteristic_prime⟩
  have hc : dd.characteristic ≠ 2 := by
    change LieTypeIndex.characteristic (.trialityD4 q) ≠ 2
    simpa using hp
  let e := D4Tripled.chevalleyDatumPointsEquiv dd.Closure
  have hs : dd.steinberg = d'.graphAut.toMonoidHom.comp d'.frobenius :=
    ((ValidLieTypeIndex.steinberg_trialityD4 hv).trans
      (GraphTwistedIndex.steinberg_trialityD4 hv)).trans d'.steinberg_def
  have key : ∀ (k : Fin 4 ⊕ Fin 4) (u : dd.Closure),
      dd.steinberg (D4Tripled.rootSubgroupPoints k _ (.ofAdd u)) =
      D4Tripled.rootSubgroupPoints (D4Tripled.trialitySymmetry.rootPerm k) _
        (.ofAdd (u ^ dd.characteristic ^ dd.fieldExponent)) := by
    intro k u
    refine (DFunLike.congr_fun hs _).trans ?_
    refine (congrArg (D4Tripled.trialityPoints _)
      (D4Tripled.frobenius_rootSubgroupPoints _ _ _ k (.ofAdd u))).trans ?_
    exact D4Tripled.trialityPoints_rootSubgroupPoints _ k _
  let Φ : D4Tripled.chevalleyDatum.points dd.Closure →* D4Tripled.chevalleyDatum.points dd.Closure :=
    e.symm.toMonoidHom.comp (d'.steinberg.comp e.toMonoidHom)
  have hΦ : ∀ g, e (Φ g) = dd.steinberg (e g) := fun g ↦
    (e.apply_symm_apply _).trans (DFunLike.congr_fun hs (e g)).symm
  have hcomp : e.toMonoidHom.comp Φ = d'.steinberg.comp e.toMonoidHom :=
    MonoidHom.ext fun g ↦ e.apply_symm_apply _
  have hroot := graph_root D4Tripled.chevalleyDatum
    (iterateFrobenius dd.Closure dd.characteristic dd.fieldExponent)
    trialityPermD4_mem_diagramSymmetry Φ
    (fun j u ↦ e.injective (by
      rw [hΦ, iterateFrobenius_def]
      refine (congrArg _ (D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
        j _ _)).trans ?_
      refine (key (.inl j) u).trans ?_
      refine Eq.trans ?_ (D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
        _ _ _).symm
      erw [MinusculeWeightTable.Symmetry.rootPerm_inl, D4Tripled.trialitySymmetry_nodePerm]; rfl))
    (fun j u ↦ e.injective (by
      rw [hΦ, iterateFrobenius_def]
      refine (congrArg _ (D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex
        j _ _)).trans ?_
      refine (key (.inr j) u).trans ?_
      refine Eq.trans ?_ (D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex
        _ _ _).symm
      erw [MinusculeWeightTable.Symmetry.rootPerm_inr, D4Tripled.trialitySymmetry_nodePerm]; rfl))
  have hdat : (D 4).simplyConnectedRootDatum (valid_D.mpr le_rfl) =
    typeDSimplyConnectedRootDatum 4 le_rfl := simplyConnectedRootDatum_D 4 _
  obtain ⟨L, hL, hL1⟩ := perfect_fixed (K := dd.Closure) (p := dd.characteristic) hc
    dd.fieldExponent_pos.ne' D4Tripled.chevalleyDatum Φ (ι := Fin 6) triRoot (fun i ↦ by
      obtain ⟨ε, hε⟩ := hroot (triRoot i)
      refine ⟨((ε : ℤ) : dd.Closure), ?_, fun u ↦ ?_⟩
      · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      · refine (hε u).trans ?_
        rw [iterateFrobenius_def]
        congr 2
        exact triRoot_fixed i _) (fun i ↦ by
      obtain ⟨j, l, h1, h2⟩ := exists_triSum i
      refine ⟨j, l, ?_⟩
      rw [hdat]
      refine ⟨triRoot_sum i j l h1, triRoot_notMem j l h2, ?_⟩
      have h3 := triRoot_notMem l j (by rw [dotProduct_comm]; exact h2)
      rwa [add_comm] at h3)
  obtain ⟨L', h1, h2⟩ := exists_perfect_DCQ L hL hL1
  obtain ⟨i⟩ := fixedPointCandidate_congr hs ⟨(FixedPointCandidate.congr e hcomp).symm⟩
  refine ⟨L'.map i.symm.toMonoidHom, ?_, ?_⟩
  · rw [← map_commutator, h1]
  · rwa [ne_eq, map_eq_bot_iff_of_injective L' i.symm.injective]

theorem vii3_LandazuriSeitz : VII3_LandazuriSeitz := by
  intro hLS d hd e he
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hd with ⟨q, h, hp⟩ | ⟨m, h⟩
  · obtain ⟨L, hL, hL1⟩ := perfect_triality d q h hp
    obtain ⟨n, hn, hir⟩ := exists_irredProjRep he L hL hL1
    have h1 := (hLS d 2 n (by rw [h]; simpa using Ne.symm hp) hir).1 q h
    rw [h]
    simp only [gapH, LieTypeIndex.fieldOrder_trialityD4]
    have h2 := three_le_card hp
    have h3 : q.card ^ 4 ≤ 2 * (q.card ^ 3 * (q.card ^ 2 - 1)) := by
      have h4 : q.card ≤ q.card ^ 2 - 1 := by
        have : q.card * 3 ≤ q.card ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ h2
        omega
      calc q.card ^ 4 = q.card ^ 3 * q.card := pow_succ _ _
        _ ≤ q.card ^ 3 * (q.card ^ 2 - 1) := Nat.mul_le_mul_left _ h4
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  · obtain ⟨d, hv⟩ := d
    dsimp only at h
    subst h
    haveI := ValidLieTypeIndex.isSimpleGroup_reeG2 hv
    have hcard := ValidLieTypeIndex.natCard_group_reeG2 hv
    have hq3 : 3 ≤ 3 ^ (2 * m + 1) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnc : ∃ a b : ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩, a * b ≠ b * a := by
      by_contra hc
      push Not at hc
      letI : CommGroup (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) := { mul_comm := hc }
      haveI := ValidLieTypeIndex.finite ⟨.reeG2 m, hv⟩
      have h1 : (Nat.card (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩)).Prime := IsSimpleGroup.prime_card
      rw [hcard] at h1
      set Q := 3 ^ (2 * m + 1)
      have h2 : Q ^ 3 * (Q ^ 3 + 1) ∣ Q ^ 3 * (Q ^ 3 + 1) * (Q - 1) := Dvd.intro _ rfl
      have h27 : 27 ≤ Q ^ 3 := Nat.pow_le_pow_left hq3 3
      rcases (Nat.dvd_prime h1).1 h2 with h3 | h3
      · nlinarith
      · have h4 : 2 ≤ Q - 1 := by omega
        nlinarith [Nat.mul_le_mul_left (Q ^ 3 * (Q ^ 3 + 1)) h4]
    obtain ⟨n, hn, hir⟩ := exists_irredProjRep he ⊤ (by
      rw [← commutator_def]; exact Kourovka.commutator_eq_top_of_simple hnc) top_ne_bot
    have h1 := (hLS ⟨.reeG2 m, hv⟩ 2 n (by simp) hir).2 m rfl
    simp only [gapH, LieTypeIndex.fieldOrder_reeG2, pow_one]
    have h4 : 3 ^ (2 * m + 1) * 2 ≤ 3 ^ (2 * m + 1) * (3 ^ (2 * m + 1) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end Kourovka.Blueprint
