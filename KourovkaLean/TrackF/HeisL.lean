import KourovkaLean.TrackF.OrbitL
import KourovkaLean.TrackC.DatumBound

/-!
# TEXT M, 2.4: groups of Heisenberg type and the highest root, over `F̄_ℓ`

The proofs are those of `TrackC/Heisenberg.lean`, `TrackC/DatumBound.lean`. The structure constants are
a hypothesis here, so the characteristic may be 2.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem mono_boundL {X : Type} [Group X] {s c c' : ℕ} (h : OrbitBoundL ℓ X s c)
    (hc : c' ≤ c) : OrbitBoundL ℓ X s c' := by
  obtain ⟨Z, E, g, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Z, E, g, h1, h2, h3, h4, h5, fun lam hl ↦ hc.trans (h6 lam hl)⟩

section

variable {T S C : Type} {A B : S → Type} [Group T] [Fintype S] [DecidableEq S]
  [∀ s, AddCommGroup (A s)] [∀ s, AddCommGroup (B s)] [∀ s, Finite (B s)] [AddCommGroup C]

/-- The degree bound: a representation in which `z` acts by a nontrivial character has degree at
least `∏ |B s|`. -/
theorem heis_degree (a : ∀ s, Multiplicative (A s) →* T) (b : ∀ s, Multiplicative (B s) →* T)
    (z : Multiplicative C →* T) (β : ∀ s, B s → A s → C)
    (haa : ∀ s s' u v, Commute (a s u) (a s' v))
    (hzb : ∀ s v c, Commute (z c) (b s v))
    (hab : ∀ s s', s ≠ s' → ∀ u v, Commute (a s u) (b s' v))
    (hrel : ∀ s u v, a s (.ofAdd u) * b s (.ofAdd v) =
      z (.ofAdd (β s v u)) * b s (.ofAdd v) * a s (.ofAdd u))
    (hsub : ∀ s v v' u, β s (v - v') u = β s v u - β s v' u)
    (hsurj : ∀ s v, v ≠ 0 → Function.Surjective (β s v))
    {V : Type} [AddCommGroup V] [Module (Fbar ℓ) V] [FiniteDimensional (Fbar ℓ) V] [Nontrivial V]
    (E : Subgroup T) (haE : ∀ s u, a s u ∈ E) (hbE : ∀ s v, b s v ∈ E) (hzE : ∀ c, z c ∈ E)
    (ρ : E →* End (Fbar ℓ) V) (lam : C → (Fbar ℓ))
    (hlam : ∀ c, ρ ⟨z (.ofAdd c), hzE _⟩ = lam c • (1 : End (Fbar ℓ) V)) (hne : ∃ c, lam c ≠ 1) :
    ∏ s, Nat.card (B s) ≤ finrank (Fbar ℓ) V := by
  classical
  have := fun s ↦ Fintype.ofFinite (B s)
  let av : (Σ s, A s) → E := fun i ↦ ⟨a i.1 (.ofAdd i.2), haE _ _⟩
  have hbP : ∀ v : ∀ s, B s, bProd b v Finset.univ.toList ∈ E := fun v ↦
    list_prod_mem fun x hx ↦ by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact hbE _ _
  let bv : (∀ s, B s) → E := fun v ↦ ⟨_, hbP v⟩
  have hinv : ∀ g : E, ∀ x : V, ρ g x = 0 → x = 0 := by
    intro g x h
    have h1 : ρ g⁻¹ (ρ g x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [← h1, h, map_zero]
  obtain ⟨χ, x, hx, hχ⟩ := Item4.exists_common_eigenvector (fun i ↦ ρ (av i)) fun i j ↦ by
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (Subtype.ext (haa _ _ _ _).eq)
  have hχ0 : ∀ i, χ i ≠ 0 := by
    intro i h
    exact hx (hinv (av i) x (by rw [hχ, h, zero_smul]))
  have hmul : ∀ c c', lam (c + c') = lam c * lam c' := by
    intro c c'
    have h1 : (⟨z (.ofAdd (c + c')), hzE _⟩ : E) = ⟨z (.ofAdd c), hzE _⟩ * ⟨z (.ofAdd c'), hzE _⟩ :=
      Subtype.ext (map_mul z _ _)
    have h2 := congrArg (fun f : End (Fbar ℓ) V ↦ f x) (congrArg ρ h1)
    simp only [map_mul, hlam, smul_mul_smul_comm, mul_one, LinearMap.smul_apply,
      Module.End.one_apply] at h2
    exact smul_left_injective (Fbar ℓ) hx h2
  have hlin := linearIndependent_of_eigen (K := (Fbar ℓ)) (M := V) (fun i ↦ ρ (av i))
    (fun (v : ∀ s, B s) i ↦ lam (β i.1 (v i.1) i.2) * χ i) (fun v ↦ ρ (bv v) x)
    (fun v h ↦ hx (hinv _ _ h)) (fun v i ↦ ?_) ?_
  · have h1 := hlin.fintype_card_le_finrank
    rwa [Fintype.card_pi, Finset.prod_congr rfl fun s _ ↦ (Nat.card_eq_fintype_card).symm] at h1
  · have h1 := mul_bProd a b z β hzb hab hrel v i.1 i.2 Finset.univ.toList (Finset.nodup_toList _)
    rw [if_pos (by simp)] at h1
    have h2 : av i * bv v = ⟨z (.ofAdd (β i.1 (v i.1) i.2)), hzE _⟩ * bv v * av i := Subtype.ext h1
    rw [← Module.End.mul_apply, ← map_mul, h2, map_mul, map_mul, Module.End.mul_apply, hχ, map_smul,
      hlam, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul, mul_comm]
  · intro v v' h
    funext s
    by_contra hvv
    obtain ⟨c, hc⟩ := hne
    obtain ⟨u, hu⟩ := hsurj s (v s - v' s) (sub_ne_zero.2 hvv) c
    have h1 : lam (β s (v s) u) = lam (β s (v' s) u) :=
      mul_right_cancel₀ (hχ0 ⟨s, u⟩) (congrFun h ⟨s, u⟩)
    rw [hsub] at hu
    have h2 := hmul c (β s (v' s) u)
    rw [← hu, sub_add_cancel, h1] at h2
    have h3 : lam (β s (v' s) u) ≠ 0 := by
      intro h0
      have h4 := hlam (β s (v' s) u)
      rw [h0, zero_smul] at h4
      exact hx (hinv ⟨z (.ofAdd (β s (v' s) u)), hzE _⟩ x (by rw [h4]; rfl))
    apply hc
    rw [← hu]
    exact mul_right_cancel₀ h3 (by rw [one_mul]; exact h2.symm)

/-- **The highest-root argument** (line 1305), in terms of elements, with orbits of length `m`. -/
theorem heis_orbitBound' [Finite T] {p : ℕ} (hC : IsPGroup p (Multiplicative C))
    (hA : ∀ s, IsPGroup p (Multiplicative (A s))) (hB : ∀ s, IsPGroup p (Multiplicative (B s)))
    (a : ∀ s, Multiplicative (A s) →* T) (b : ∀ s, Multiplicative (B s) →* T)
    (z : Multiplicative C →* T) (β : ∀ s, B s → A s → C)
    (haa : ∀ s s' u v, Commute (a s u) (a s' v)) (hbb : ∀ s s' u v, Commute (b s u) (b s' v))
    (hza : ∀ s v c, Commute (z c) (a s v)) (hzb : ∀ s v c, Commute (z c) (b s v))
    (hab : ∀ s s', s ≠ s' → ∀ u v, Commute (a s u) (b s' v))
    (hrel : ∀ s u v, a s (.ofAdd u) * b s (.ofAdd v) =
      z (.ofAdd (β s v u)) * b s (.ofAdd v) * a s (.ofAdd u))
    (hsub : ∀ s v v' u, β s (v - v') u = β s v u - β s v' u)
    (hsurj : ∀ s v, v ≠ 0 → Function.Surjective (β s v)) (hz : z ≠ 1) (m : ℕ)
    (hm : ∀ lam : z.range →* (Fbar ℓ)ˣ, lam ≠ 1 → m ≤ (charOrbitL ℓ z.range (heisE a b z) lam).ncard) :
    OrbitBoundL ℓ T p ((∏ s, Nat.card (B s)) * m) := by
  have haE : ∀ s u, a s u ∈ heisE a b z := fun s u ↦
    mem_sup_right (mem_iSup_of_mem (Sum.inl s) ⟨u, rfl⟩)
  have hbE : ∀ s u, b s u ∈ heisE a b z := fun s u ↦
    mem_sup_right (mem_iSup_of_mem (Sum.inr s) ⟨u, rfl⟩)
  have hzE : ∀ c, z c ∈ heisE a b z := fun c ↦ mem_sup_left ⟨c, rfl⟩
  have hzz : ∀ c c', Commute (z c) (z c') := fun c c' ↦ (Commute.all c c').map z
  have hcen : ∀ y ∈ z.range, ∀ x ∈ heisE a b z, y * x = x * y := by
    rintro _ ⟨c, rfl⟩ x hx
    have h1 : heisE a b z ≤ centralizer {z c} := by
      refine sup_le ?_ (iSup_le ?_)
      · rintro _ ⟨c', rfl⟩
        exact mem_centralizer_singleton_iff.2 (hzz c' c).eq
      · rintro (s | s) _ ⟨u, rfl⟩
        · exact mem_centralizer_singleton_iff.2 (hza s u c).eq.symm
        · exact mem_centralizer_singleton_iff.2 (hzb s u c).eq.symm
    exact (mem_centralizer_singleton_iff.1 (h1 hx)).symm
  have hone : ∀ {x y : T}, Commute x y → x * y * x⁻¹ * y⁻¹ ∈ z.range := fun {x y} h ↦ by
    rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]; exact one_mem _
  have hE : IsPGroup p (heisE a b z) := by
    refine isPGroup_sup_iSup _ _ ?_ ?_ ?_ ?_
    · exact hC.of_surjective z.rangeRestrict z.rangeRestrict_surjective
    · rintro (s | s)
      · exact (hA s).of_surjective (a s).rangeRestrict (a s).rangeRestrict_surjective
      · exact (hB s).of_surjective (b s).rangeRestrict (b s).rangeRestrict_surjective
    · intro i x hx y hy
      exact (hcen y hy x (mem_sup_right (mem_iSup_of_mem i hx))).symm
    · rintro (s | s) (s' | s') _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      · exact hone (haa s s' u v)
      · by_cases h : s = s'
        · subst h
          have h1 := hrel s u.toAdd v.toAdd
          rw [ofAdd_toAdd, ofAdd_toAdd] at h1
          rw [h1, mul_inv_cancel_right, mul_inv_cancel_right]
          exact ⟨_, rfl⟩
        · exact hone (hab s s' h u v)
      · by_cases h : s = s'
        · subst h
          have h1 := hrel s v.toAdd u.toAdd
          rw [ofAdd_toAdd, ofAdd_toAdd] at h1
          have h2 : b s u * a s v * (b s u)⁻¹ * (a s v)⁻¹ =
              (z (.ofAdd (β s u.toAdd v.toAdd)))⁻¹ := by
            rw [mul_assoc, ← mul_inv_rev, h1]; group
          rw [h2]
          exact inv_mem ⟨_, rfl⟩
        · exact hone (hab s' s (Ne.symm h) v u).symm
      · exact hone (hbb s s' u v)
  refine ⟨z.range, heisE a b z, ∏ s, Nat.card (B s), hE, le_sup_left, ?_, hcen, ?_, ?_⟩
  · rwa [ne_eq, MonoidHom.range_eq_bot_iff]
  · intro e ρ lam he hl hρ
    haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    let σ : heisE a b z →* End (Fbar ℓ) (Fin e → (Fbar ℓ)) :=
      (Matrix.toLinAlgEquiv' (R := (Fbar ℓ)) (n := Fin e)).toMulEquiv.toMonoidHom.comp
        ((Units.coeHom _).comp ρ)
    have h1 := heis_degree a b z β haa hzb hab hrel hsub hsurj (heisE a b z) haE hbE hzE σ
      (fun c ↦ (lam ⟨z (.ofAdd c), _, rfl⟩ : (Fbar ℓ))) (fun c ↦ ?_) ?_
    · simpa using h1
    · have h2 := hρ ⟨z (.ofAdd c), _, rfl⟩ ⟨z (.ofAdd c), hzE _⟩ rfl
      change Matrix.toLinAlgEquiv' (ρ _ : Matrix (Fin e) (Fin e) (Fbar ℓ)) = _
      rw [h2, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, map_smul, map_one]
    · by_contra hc
      push Not at hc
      apply hl
      ext ⟨_, c, rfl⟩
      exact hc c.toAdd
  · intro lam hl
    exact Nat.mul_le_mul_left _ (hm lam hl)

theorem heis_orbitBound [Finite T] {p : ℕ} (hC : IsPGroup p (Multiplicative C))
    (hA : ∀ s, IsPGroup p (Multiplicative (A s))) (hB : ∀ s, IsPGroup p (Multiplicative (B s)))
    (a : ∀ s, Multiplicative (A s) →* T) (b : ∀ s, Multiplicative (B s) →* T)
    (z : Multiplicative C →* T) (β : ∀ s, B s → A s → C)
    (haa : ∀ s s' u v, Commute (a s u) (a s' v)) (hbb : ∀ s s' u v, Commute (b s u) (b s' v))
    (hza : ∀ s v c, Commute (z c) (a s v)) (hzb : ∀ s v c, Commute (z c) (b s v))
    (hab : ∀ s s', s ≠ s' → ∀ u v, Commute (a s u) (b s' v))
    (hrel : ∀ s u v, a s (.ofAdd u) * b s (.ofAdd v) =
      z (.ofAdd (β s v u)) * b s (.ofAdd v) * a s (.ofAdd u))
    (hsub : ∀ s v v' u, β s (v - v') u = β s v u - β s v' u)
    (hsurj : ∀ s v, v ≠ 0 → Function.Surjective (β s v)) (hz : z ≠ 1) :
    OrbitBoundL ℓ T p (∏ s, Nat.card (B s)) := by
  rw [← mul_one (∏ s, Nat.card (B s))]
  refine heis_orbitBound' hC hA hB a b z β haa hbb hza hzb hab hrel hsub hsurj hz 1 fun lam _ ↦ ?_
  haveI : Finite (z.range →* (Fbar ℓ)ˣ) := inferInstance
  refine Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := lam) ⟨1, one_mem _, ?_⟩)
  intro x x' h
  rw [inv_one, one_mul, mul_one] at h
  rw [Subtype.ext h]

end

section

open DynkinType

variable {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
  {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ}

/-- **The highest-root argument** (line 1305) for the points of a Chevalley datum fixed by an
endomorphism that fixes the root elements `x_γ(u)`, `u ∈ F`. -/
theorem datum_orbitBound [Fintype S] [DecidableEq S] [Nonempty S]
    [(t.rationalRootSystem ht).IsNotG2] (D : t.ChevalleyDatum ht) {K : Type} [Field K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (Φ : D.points K →* D.points K)
    [Finite (fixedSubgroup Φ)] (hperf : commutator (fixedSubgroup Φ) = ⊤) (F : Subfield K)
    [Finite F] (hΦ : ∀ γ, ∀ u : F, Φ (D.rootSubgroupPoints γ K (.ofAdd (u : K))) =
      D.rootSubgroupPoints γ K (.ofAdd (u : K))) (h : HighRoot t ht S θ α β f)
    (hcst : ∀ s, ((t.structureConstant ht (α s) (β s) : ℤ) : F) ≠ 0) :
    OrbitBoundL ℓ (FixedPointCandidate Φ) p (Nat.card F ^ Fintype.card S) := by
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
  have key := heis_orbitBound (ℓ := ℓ) (T := FixedPointCandidate Φ) (S := S) (A := fun _ ↦ F)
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
    have h1 := hcst s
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

end Kourovka.Blueprint.TF
