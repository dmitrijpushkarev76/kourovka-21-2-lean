import KourovkaLean.TrackC.Heisenberg
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Weyl
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Injective
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NotG2
import TauCeti.GroupTheory.FixedPointCandidate

/-!
# Vol. II, Part VII, VII.3: the highest-root argument for a Chevalley datum

Source, line 1305. The commutator formulas are those of TauCeti for the root subgroups of all roots.
The coroot of the highest root enters only as an additive function `f` on the character lattice.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

/-- For a perfect group, the map onto the derived central quotient. -/
theorem exists_toDCQ {H : Type*} [Group H] (h : commutator H = ⊤) :
    ∃ π : H →* DerivedCentralQuotient H, π.ker ≤ center H := by
  let i : H →* commutator H :=
    { toFun := fun x ↦ ⟨x, h ▸ mem_top x⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine ⟨(QuotientGroup.mk' _).comp i, fun x hx ↦ ?_⟩
  have h1 : i x ∈ center (commutator H) := (QuotientGroup.eq_one_iff _).1 hx
  rw [mem_center_iff] at h1 ⊢
  exact fun y ↦ congrArg Subtype.val (h1 (i y))

theorem isPGroup_multiplicative {p : ℕ} (R : Type*) [Ring R] [CharP R p] :
    IsPGroup p (Multiplicative R) := fun x ↦ ⟨1, by
  apply Multiplicative.toAdd.injective
  rw [pow_one, toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, toAdd_one]⟩

section

variable {t : DynkinType} {ht : t.Valid}

/-- The root system data of the highest-root argument. `f` is the pairing with the coroot of `θ`. -/
structure HighRoot (t : DynkinType) (ht : t.Valid) (S : Type) (θ : Fin t.numRoots)
    (α β : S → Fin t.numRoots) (f : (Fin t.rank → ℤ) →+ ℤ) : Prop where
  top : ∀ γ, 2 ≤ f ((t.simplyConnectedRootDatum ht).root γ) → γ = θ
  hα : ∀ s, f ((t.simplyConnectedRootDatum ht).root (α s)) = 1
  hβ : ∀ s, f ((t.simplyConnectedRootDatum ht).root (β s)) = 1
  add : ∀ s, (t.simplyConnectedRootDatum ht).root θ =
    (t.simplyConnectedRootDatum ht).root (α s) + (t.simplyConnectedRootDatum ht).root (β s)
  inj : Function.Injective (Sum.elim α β)

variable {S : Type} {θ : Fin t.numRoots} {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ}

namespace HighRoot

local notation "R" => RootPairing.root (simplyConnectedRootDatum t ht)

theorem fθ (h : HighRoot t ht S θ α β f) (s : S) : f (R θ) = 2 := by
  rw [h.add s, map_add, h.hα, h.hβ]; norm_num

theorem notMem_of (h : HighRoot t ht S θ α β f) (s : S) {x : Fin t.rank → ℤ} (hx : 2 < f x) :
    x ∉ Set.range R := by
  rintro ⟨γ, rfl⟩
  have := h.top γ hx.le
  rw [this, h.fθ s] at hx
  exact lt_irrefl _ hx

theorem notMem_add (h : HighRoot t ht S θ α β f) {γ δ : Fin t.numRoots}
    (h1 : f (R γ) = 1) (h2 : f (R δ) = 1) (hne : R θ ≠ R γ + R δ) : R γ + R δ ∉ Set.range R := by
  rintro ⟨ε, he⟩
  have h3 := h.top ε (by rw [he, map_add, h1, h2]; norm_num)
  exact hne (by rw [← h3, he])

/-- The structure constant is `±1` or `±2`. -/
theorem constant (h : HighRoot t ht S θ α β f) [(t.rationalRootSystem ht).IsNotG2] (s : S)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (K : Type*) [Field K] [CharP K p] :
    ((t.structureConstant ht (α s) (β s) : ℤ) : K) ≠ 0 := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have h1 : R (α s) + R (β s) ∈ Set.range R := ⟨θ, h.add s⟩
  have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' h1
  have h2 : (t.simplyConnectedRootDatum ht).chainBotCoeff (α s) (β s) ≤ 1 := by
    by_contra hc
    have h3 := (RootPairing.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli (n := 2)).2 (by omega)
    obtain ⟨c, hc⟩ := h3
    refine three_nsmul_add_notMem_range_root (t := t) (ht := ht) (α s) c ⟨θ, ?_⟩
    rw [hc, h.add s]; module
  have h4 : ¬ (p : ℤ) ∣ t.structureConstant ht (α s) (β s) := by
    rw [Int.natCast_dvd, natAbs_structureConstant (h.add s)]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.two_le
    omega
  rwa [ne_eq, CharP.intCast_eq_zero_iff K p]

end HighRoot

/-- **The highest-root argument** (line 1305) for the points of a Chevalley datum fixed by an
endomorphism that fixes the root elements `x_γ(u)`, `u ∈ F`. -/
theorem datum_orbitBound [Fintype S] [DecidableEq S] [Nonempty S]
    [(t.rationalRootSystem ht).IsNotG2] (D : t.ChevalleyDatum ht) {K : Type} [Field K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) [CharP K p] (Φ : D.points K →* D.points K)
    [Finite (fixedSubgroup Φ)] (hperf : commutator (fixedSubgroup Φ) = ⊤) (F : Subfield K)
    [Finite F] (hΦ : ∀ γ, ∀ u : F, Φ (D.rootSubgroupPoints γ K (.ofAdd (u : K))) =
      D.rootSubgroupPoints γ K (.ofAdd (u : K))) (h : HighRoot t ht S θ α β f) :
    OrbitBound (FixedPointCandidate Φ) p (Nat.card F ^ Fintype.card S) := by
  classical
  obtain ⟨π, hπ⟩ := exists_toDCQ hperf
  haveI : CharP F p := inferInstance
  -- the root elements in the fixed points
  let y : Fin t.numRoots → Multiplicative F →* fixedSubgroup Φ := fun γ ↦
    ((D.rootSubgroupPoints γ K).comp F.subtype.toAddMonoidHom.toMultiplicative).codRestrict _
      fun u ↦ hΦ γ u.toAdd
  have hy : ∀ γ (u : F), (y γ (.ofAdd u) : D.points K) = D.rootSubgroupPoints γ K (.ofAdd (u : K)) :=
    fun _ _ ↦ rfl
  let x : Fin t.numRoots → Multiplicative F →* FixedPointCandidate Φ := fun γ ↦ π.comp (y γ)
  have hcomm : ∀ γ δ, (t.simplyConnectedRootDatum ht).root γ +
      (t.simplyConnectedRootDatum ht).root δ ∉ Set.range (t.simplyConnectedRootDatum ht).root →
      (0 < f ((t.simplyConnectedRootDatum ht).root γ + (t.simplyConnectedRootDatum ht).root δ)) →
      ∀ u v, Commute (x γ u) (x δ v) := by
    intro γ δ h1 h2 u v
    refine Commute.map (Subtype.ext ?_) π
    exact D.commute_rootSubgroup h1 (fun h0 ↦ by rw [h0, map_zero] at h2; exact lt_irrefl _ h2) K
      (u.toAdd : K) (v.toAdd : K)
  have hinj : ∀ s s', α s ≠ β s' := fun s s' e ↦
    Sum.inl_ne_inr (h.inj (a₁ := .inl s) (a₂ := .inr s') e)
  have hββ : Function.Injective β := fun a b e ↦
    Sum.inr_injective (h.inj (a₁ := .inr a) (a₂ := .inr b) e)
  have hroot := (t.simplyConnectedRootDatum ht).root.injective
  have hrel : ∀ s (u v : F), x (α s) (.ofAdd u) * x (β s) (.ofAdd v) =
      x θ (.ofAdd ((t.structureConstant ht (α s) (β s) : F) * (u * v))) * x (β s) (.ofAdd v) *
        x (α s) (.ofAdd u) := by
    intro s u v
    have h1 : 2 • (t.simplyConnectedRootDatum ht).root (α s) +
        (t.simplyConnectedRootDatum ht).root (β s) ∉
          Set.range (t.simplyConnectedRootDatum ht).root :=
      h.notMem_of s (by rw [map_add, map_nsmul, h.hα, h.hβ]; norm_num)
    have h2 : (t.simplyConnectedRootDatum ht).root (α s) +
        2 • (t.simplyConnectedRootDatum ht).root (β s) ∉
          Set.range (t.simplyConnectedRootDatum ht).root :=
      h.notMem_of s (by rw [map_add, map_nsmul, h.hα, h.hβ]; norm_num)
    have h3 := D.rootSubgroup_mul_rootSubgroup_of_root_eq_add (h.add s) h1 h2 K u v
    have h4 : y (α s) (.ofAdd u) * y (β s) (.ofAdd v) =
        y θ (.ofAdd ((t.structureConstant ht (α s) (β s) : F) * (u * v))) * (y (β s) (.ofAdd v) *
        y (α s) (.ofAdd u)) := by
      apply Subtype.ext
      rw [coe_mul, coe_mul, coe_mul, hy, hy, hy, h3]
      simp
    change π _ * π _ = π _ * π _ * π _
    rw [← π.map_mul, ← π.map_mul, ← π.map_mul, h4, mul_assoc]
  have key := heis_orbitBound (T := FixedPointCandidate Φ) (S := S) (A := fun _ ↦ F)
    (B := fun _ ↦ F) (C := F) (p := p) (isPGroup_multiplicative F)
    (fun _ ↦ isPGroup_multiplicative F) (fun _ ↦ isPGroup_multiplicative F)
    (fun s ↦ x (α s)) (fun s ↦ x (β s)) (x θ)
    (fun s v u ↦ (t.structureConstant ht (α s) (β s) : F) * (u * v))
    ?_ ?_ ?_ ?_ ?_ hrel ?_ ?_ ?_
  · simpa using key
  · intro s s'
    refine hcomm _ _ (h.notMem_add (h.hα s) (h.hα s') fun e ↦ ?_) (by
      rw [map_add, h.hα, h.hα]; norm_num)
    rw [h.add s] at e
    exact hinj s' s (hroot (add_left_cancel e)).symm
  · intro s s'
    refine hcomm _ _ (h.notMem_add (h.hβ s) (h.hβ s') fun e ↦ ?_) (by
      rw [map_add, h.hβ, h.hβ]; norm_num)
    rw [h.add s, add_comm] at e
    exact hinj s s' (hroot (add_left_cancel e))
  · intro s u c
    exact hcomm _ _ (h.notMem_of s (by rw [map_add, h.fθ s, h.hα]; norm_num))
      (by rw [map_add, h.fθ s, h.hα]; norm_num) _ _
  · intro s u c
    exact hcomm _ _ (h.notMem_of s (by rw [map_add, h.fθ s, h.hβ]; norm_num))
      (by rw [map_add, h.fθ s, h.hβ]; norm_num) _ _
  · intro s s' hss
    refine hcomm _ _ (h.notMem_add (h.hα s) (h.hβ s') fun e ↦ ?_) (by
      rw [map_add, h.hα, h.hβ]; norm_num)
    rw [h.add s] at e
    exact hss (hββ (hroot (add_left_cancel e)))
  · intro s v v' u
    ring
  · intro s v hv c
    have h1 := h.constant s hp hp2 F
    exact ⟨c / ((t.structureConstant ht (α s) (β s) : F) * v), by field_simp⟩
  · intro hz
    -- `x_θ(1)` is not central: a Weyl element carries it to the opposite root subgroup
    have h0 : x θ (.ofAdd (1 : F)) = 1 := by rw [hz, MonoidHom.one_apply]
    rw [show x θ (.ofAdd (1 : F)) = π (y θ (.ofAdd (1 : F))) from rfl] at h0
    have h1 : y θ (.ofAdd (1 : F)) ∈ center (fixedSubgroup Φ) := hπ (MonoidHom.mem_ker.2 h0)
    obtain ⟨w, hw⟩ : ∃ w : fixedSubgroup Φ, (w : D.points K) = D.weylElement θ K 1 := by
      refine ⟨y θ (.ofAdd (1 : F)) *
        y ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) (.ofAdd (-1 : F)) *
          y θ (.ofAdd (1 : F)), ?_⟩
      rw [D.weylElement_def, coe_mul, coe_mul, hy, hy]
      simp
    have h2 := congrArg Subtype.val (mem_center_iff.1 h1 w)
    rw [coe_mul, coe_mul, hw, hy] at h2
    have h3 := D.weylElement_conj_rootSubgroupPoints_self θ K 1 (1 : K)
    have h4 : D.rootSubgroupPoints θ K (.ofAdd (1 : K)) =
        D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) K
          (.ofAdd (-(((1⁻¹ : Kˣ) : K) ^ 2 * 1))) := by
      rw [← h3, eq_mul_inv_iff_mul_eq]
      simpa using h2.symm
    have h5 := D.inf_range_rootSubgroupPoints_reflectionPerm_self_eq_bot K θ
    have h6 : D.rootSubgroupPoints θ K (.ofAdd (1 : K)) = 1 := by
      rw [← mem_bot, ← h5]
      exact ⟨⟨_, rfl⟩, h4 ▸ ⟨_, rfl⟩⟩
    have h7 := D.rootSubgroupPoints_injective θ K (h6.trans (map_one _).symm)
    exact one_ne_zero (Multiplicative.ofAdd.injective h7)

end

end Kourovka.Blueprint
