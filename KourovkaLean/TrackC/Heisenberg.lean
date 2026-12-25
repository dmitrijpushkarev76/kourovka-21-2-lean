import KourovkaLean.TrackC.OrbitRep

/-!
# Vol. II, Part VII, VII.3: groups of Heisenberg type

The highest-root argument (source, line 1305), for a finite group `T` with elements `a s u`, `b s v`,
`z c` that satisfy commutator formulas. No root system occurs in this file.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module

theorem OrbitBound.mono_bound {X : Type} [Group X] {s c c' : ℕ} (h : OrbitBound X s c)
    (hc : c' ≤ c) : OrbitBound X s c' := by
  obtain ⟨Z, E, g, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Z, E, g, h1, h2, h3, h4, h5, fun lam hl ↦ hc.trans (h6 lam hl)⟩

/-- Finitely many `p`-subgroups that commute modulo a central `p`-subgroup generate a `p`-group. -/
theorem isPGroup_sup_iSup {T ι : Type*} [Group T] [Finite ι] {p : ℕ} (Z : Subgroup T)
    (R : ι → Subgroup T) (hZ : IsPGroup p Z) (hR : ∀ i, IsPGroup p (R i))
    (hZR : ∀ i, ∀ x ∈ R i, ∀ z ∈ Z, x * z = z * x)
    (hRR : ∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, x * y * x⁻¹ * y⁻¹ ∈ Z) :
    IsPGroup p ↥(Z ⊔ ⨆ i, R i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ F : Finset ι, IsPGroup p ↥(Z ⊔ ⨆ i ∈ F, R i) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have h1 : Z ⊔ ⨆ i ∈ (∅ : Finset ι), R i = Z := by simp
      rwa [h1]
    | insert j F _ ih =>
      have h1 : ∀ x ∈ R j, ∀ y ∈ Z ⊔ ⨆ i ∈ F, R i, x * y * x⁻¹ ∈ Z ⊔ ⨆ i ∈ F, R i := by
        intro x hx y hy
        have h2 : Z ⊔ ⨆ i ∈ F, R i ≤ (Z ⊔ ⨆ i ∈ F, R i).comap (MulAut.conj x).toMonoidHom := by
          refine sup_le (fun z hz ↦ ?_) (iSup₂_le fun i hi y hy ↦ ?_)
          · rw [mem_comap]
            change x * z * x⁻¹ ∈ _
            rw [hZR j x hx z hz, mul_inv_cancel_right]
            exact mem_sup_left hz
          · rw [mem_comap]
            change x * y * x⁻¹ ∈ _
            rw [← inv_mul_cancel_right (x * y * x⁻¹) y]
            exact mul_mem (mem_sup_left (hRR j i x hx y hy))
              (mem_sup_right (mem_iSup_of_mem i (mem_iSup_of_mem hi hy)))
        exact h2 hy
      have h3 : R j ≤ normalizer ((Z ⊔ ⨆ i ∈ F, R i : Subgroup T) : Set T) := by
        intro x hx
        rw [mem_normalizer_iff]
        refine fun y ↦ ⟨h1 x hx y, fun h ↦ ?_⟩
        have := h1 x⁻¹ (inv_mem hx) _ h
        simpa [mul_assoc] using this
      have h4 : Z ⊔ ⨆ i ∈ insert j F, R i = R j ⊔ (Z ⊔ ⨆ i ∈ F, R i) := by
        rw [Finset.iSup_insert, sup_left_comm]
      rw [h4]
      exact (hR j).to_sup_of_normal_right' ih h3
  have h1 : Z ⊔ ⨆ i ∈ (Finset.univ : Finset ι), R i = Z ⊔ ⨆ i, R i := by simp
  rw [← h1]
  exact key Finset.univ

section

variable {T S C : Type} {A B : S → Type} [Group T] [Fintype S] [DecidableEq S]
  [∀ s, AddCommGroup (A s)] [∀ s, AddCommGroup (B s)] [∀ s, Finite (B s)] [AddCommGroup C]

/-- The product of the elements `b s (v s)` over a list. -/
def bProd (b : ∀ s, Multiplicative (B s) →* T) (v : ∀ s, B s) (l : List S) : T :=
  (l.map fun s ↦ b s (.ofAdd (v s))).prod

omit [Fintype S] [∀ s, Finite (B s)] in
theorem mul_bProd (a : ∀ s, Multiplicative (A s) →* T) (b : ∀ s, Multiplicative (B s) →* T)
    (z : Multiplicative C →* T) (β : ∀ s, B s → A s → C)
    (hzb : ∀ s v c, Commute (z c) (b s v))
    (hab : ∀ s s', s ≠ s' → ∀ u v, Commute (a s u) (b s' v))
    (hrel : ∀ s u v, a s (.ofAdd u) * b s (.ofAdd v) =
      z (.ofAdd (β s v u)) * b s (.ofAdd v) * a s (.ofAdd u))
    (v : ∀ s, B s) (s : S) (u : A s) : ∀ l : List S, l.Nodup →
      a s (.ofAdd u) * bProd b v l =
        (if s ∈ l then z (.ofAdd (β s (v s) u)) else 1) * bProd b v l * a s (.ofAdd u) := by
  intro l hl
  induction l with
  | nil => simp [bProd]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 : bProd b v (t :: l) = b t (.ofAdd (v t)) * bProd b v l := by simp [bProd]
    rw [h3]
    by_cases hst : s = t
    · subst hst
      have h4 := ih h2
      rw [if_neg h1, one_mul] at h4
      rw [if_pos List.mem_cons_self, ← mul_assoc, hrel, mul_assoc, h4]
      simp only [mul_assoc]
    · have h4 := ih h2
      rw [← mul_assoc, (hab s t hst (.ofAdd u) (.ofAdd (v t))).eq, mul_assoc, h4]
      have h5 : (s ∈ t :: l) ↔ s ∈ l := by simp [hst]
      simp only [h5]
      split_ifs
      · rw [← mul_assoc, ← mul_assoc, ← (hzb t _ _).eq]
        simp only [mul_assoc]
      · simp only [one_mul, mul_assoc]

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
    {V : Type} [AddCommGroup V] [Module F2bar V] [FiniteDimensional F2bar V] [Nontrivial V]
    (E : Subgroup T) (haE : ∀ s u, a s u ∈ E) (hbE : ∀ s v, b s v ∈ E) (hzE : ∀ c, z c ∈ E)
    (ρ : E →* End F2bar V) (lam : C → F2bar)
    (hlam : ∀ c, ρ ⟨z (.ofAdd c), hzE _⟩ = lam c • (1 : End F2bar V)) (hne : ∃ c, lam c ≠ 1) :
    ∏ s, Nat.card (B s) ≤ finrank F2bar V := by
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
    have h2 := congrArg (fun f : End F2bar V ↦ f x) (congrArg ρ h1)
    simp only [map_mul, hlam, smul_mul_smul_comm, mul_one, LinearMap.smul_apply,
      Module.End.one_apply] at h2
    exact smul_left_injective F2bar hx h2
  have hlin := linearIndependent_of_eigen (K := F2bar) (M := V) (fun i ↦ ρ (av i))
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

/-- The subgroup generated by all the elements. -/
def heisE (a : ∀ s, Multiplicative (A s) →* T) (b : ∀ s, Multiplicative (B s) →* T)
    (z : Multiplicative C →* T) : Subgroup T :=
  z.range ⊔ ⨆ i : S ⊕ S, Sum.elim (fun s ↦ (a s).range) (fun s ↦ (b s).range) i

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
    (hm : ∀ lam : z.range →* F2barˣ, lam ≠ 1 → m ≤ (charOrbit z.range (heisE a b z) lam).ncard) :
    OrbitBound T p ((∏ s, Nat.card (B s)) * m) := by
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
    let σ : heisE a b z →* End F2bar (Fin e → F2bar) :=
      (Matrix.toLinAlgEquiv' (R := F2bar) (n := Fin e)).toMulEquiv.toMonoidHom.comp
        ((Units.coeHom _).comp ρ)
    have h1 := heis_degree a b z β haa hzb hab hrel hsub hsurj (heisE a b z) haE hbE hzE σ
      (fun c ↦ (lam ⟨z (.ofAdd c), _, rfl⟩ : F2bar)) (fun c ↦ ?_) ?_
    · simpa using h1
    · have h2 := hρ ⟨z (.ofAdd c), _, rfl⟩ ⟨z (.ofAdd c), hzE _⟩ rfl
      change Matrix.toLinAlgEquiv' (ρ _ : Matrix (Fin e) (Fin e) F2bar) = _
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
    OrbitBound T p (∏ s, Nat.card (B s)) := by
  rw [← mul_one (∏ s, Nat.card (B s))]
  refine heis_orbitBound' hC hA hB a b z β haa hbb hza hzb hab hrel hsub hsurj hz 1 fun lam _ ↦ ?_
  haveI : Finite (z.range →* F2barˣ) := inferInstance
  refine Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := lam) ⟨1, one_mem _, ?_⟩)
  intro x x' h
  rw [inv_one, one_mul, mul_one] at h
  rw [Subtype.ext h]

end

end Kourovka.Blueprint
