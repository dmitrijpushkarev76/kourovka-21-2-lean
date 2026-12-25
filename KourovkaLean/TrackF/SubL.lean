import KourovkaLean.TrackF.IrredL

/-!
# TEXT M, Lemma 2.3: subgroups
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)
open scoped commutatorElement

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- Schur: a central element acts by a scalar on an irreducible module. -/
theorem schur_central {G V : Type} [Group G] [AddCommGroup V] [Module (Fbar ℓ) V]
    [FiniteDimensional (Fbar ℓ) V] [Nontrivial V] (ρ : G →* End (Fbar ℓ) V)
    (hirr : ∀ U : Submodule (Fbar ℓ) V, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤) (g : G)
    (hg : g ∈ center G) : ∃ c : Fbar ℓ, ρ g = c • 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ g)
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  have h1 := hirr ((ρ g).eigenspace c) fun x w hw ↦ by
    rw [End.mem_eigenspace_iff] at hw ⊢
    rw [← Module.End.mul_apply, ← map_mul, ← mem_center_iff.1 hg x, map_mul, Module.End.mul_apply, hw,
      map_smul]
  have h2 := h1.resolve_left hc
  have h3 : v ∈ (ρ g).eigenspace c := by rw [h2]; trivial
  rw [End.mem_eigenspace_iff] at h3
  rw [h3]; rfl

/-- Induction along a composition series. -/
theorem exists_irred_or_solvable_cen {T : Type} [Group T] (n : ℕ) : ∀ {G : Type} [Group G] (q : G →* T),
    Function.Surjective q → ∀ (V : Type) [AddCommGroup V] [Module (Fbar ℓ) V]
    [FiniteDimensional (Fbar ℓ) V] (ρ : G →* End (Fbar ℓ) V), finrank (Fbar ℓ) V = n →
    (∀ g, q g = 1 → g ∈ center G) →
    (∃ d ≤ n, Item4.HasIrredProjRep ℓ T d) ∨ ∃ m, Subgroup.derivedSeries G m ≤ ρ.ker := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ q hq V _ _ _ ρ hn hcen
  rcases subsingleton_or_nontrivial V with hV | hV
  · right
    exact ⟨0, fun g _ ↦ MonoidHom.mem_ker.2 (LinearMap.ext fun v ↦ Subsingleton.elim _ _)⟩
  by_cases hirr : ∀ U : Submodule (Fbar ℓ) V, (∀ g, ∀ w ∈ U, ρ g w ∈ U) → U = ⊥ ∨ U = ⊤
  · by_cases hsc : ∀ g, ∃ c : (Fbar ℓ), ρ g = c • 1
    · right
      refine ⟨1, ?_⟩
      rw [Subgroup.derivedSeries_one, commutator_def, commutator_le]
      intro x _ y _
      obtain ⟨c, hc⟩ := hsc x
      have h1 : ρ (x * y) = ρ (y * x) := by rw [map_mul, map_mul, hc]; simp
      rw [MonoidHom.mem_ker, commutatorElement_def]
      have h2 : x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ := by group
      rw [h2, map_mul, h1, ← map_mul, mul_inv_cancel, map_one]
    · left
      push Not at hsc
      exact ⟨n, le_rfl, hn ▸ hasIrredProjRep_of_module q hq ρ (fun g hg ↦ schur_central ρ hirr g (hcen g hg)) hirr hsc⟩
  · push Not at hirr
    obtain ⟨W, hW, h0, h1⟩ := hirr
    have d1 : finrank (Fbar ℓ) W < n := hn ▸ Submodule.finrank_lt h1
    have d2 : finrank (Fbar ℓ) (V ⧸ W) < n := by
      have h2 := Submodule.finrank_quotient_add_finrank W
      have h3 : 0 < finrank (Fbar ℓ) W := by
        haveI := Submodule.nontrivial_iff_ne_bot.2 h0
        exact finrank_pos
      omega
    rcases ih _ d1 q hq W (subRep ρ W hW) rfl hcen with ⟨d, hd, h⟩ | ⟨m₁, hm₁⟩
    · exact .inl ⟨d, by omega, h⟩
    rcases ih _ d2 q hq (V ⧸ W) (quotRep ρ W hW) rfl hcen with ⟨d, hd, h⟩ | ⟨m₂, hm₂⟩
    · exact .inl ⟨d, by omega, h⟩
    right
    refine ⟨max m₁ m₂ + 1, ?_⟩
    rw [Subgroup.derivedSeries_succ, commutator_le]
    intro x hx y hy
    have a1 := Subgroup.derivedSeries_antitone (G := G) (le_max_left m₁ m₂)
    have a2 := Subgroup.derivedSeries_antitone (G := G) (le_max_right m₁ m₂)
    have h2 := commute_of_mem_ker ρ W hW (hm₁ (a1 hx)) (hm₂ (a2 hx)) (hm₁ (a1 hy)) (hm₂ (a2 hy))
    rw [← map_mul, ← map_mul] at h2
    rw [MonoidHom.mem_ker, commutatorElement_def]
    have h3 : x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ := by group
    rw [h3, map_mul, h2, ← map_mul, mul_inv_cancel, map_one]

theorem _root_.Kourovka.Blueprint.lS_23 : LS_23 := by
  intro ℓ _ T S _ _ _ H d hS hH ⟨e⟩ ⟨ψ, hψ⟩
  let G : Subgroup (GL (Fin d) (Fbar ℓ) × H) := MonoidHom.eqLocus
    (Matrix.ProjGenLinGroup.mk.comp (MonoidHom.fst _ _))
    ((ψ.comp H.subtype).comp (MonoidHom.snd _ _))
  have hG : ∀ g : G, Matrix.ProjGenLinGroup.mk (g : GL (Fin d) (Fbar ℓ) × H).1 =
      ψ ((g : GL (Fin d) (Fbar ℓ) × H).2 : T) := fun g ↦ g.2
  let r : H →* S := e.toMonoidHom.comp (QuotientGroup.mk' (center H))
  have hr : Function.Surjective r := e.surjective.comp (QuotientGroup.mk'_surjective _)
  let q0 : G →* S := r.comp ((MonoidHom.snd _ _).comp G.subtype)
  have hq0 : Function.Surjective q0 := by
    intro s
    obtain ⟨h, rfl⟩ := hr s
    obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (ψ h)
    exact ⟨⟨(g, h), hg⟩, rfl⟩
  have hker : ∀ x : G, q0 x = 1 → (x : GL (Fin d) (Fbar ℓ) × H).2 ∈ center H := fun x hx ↦
    (QuotientGroup.eq_one_iff _).1 (e.injective (hx.trans (map_one e).symm))
  -- the elements over the centre of `H` commute with the commutators
  have hcomm : ∀ x : G, q0 x = 1 → commutator G ≤ centralizer {x} := by
    intro x hx
    have hc : ∀ y : G, x * y * x⁻¹ * y⁻¹ ∈ center G := by
      intro y
      have h1 : ((x * y * x⁻¹ * y⁻¹ : G) : GL (Fin d) (Fbar ℓ) × H).2 = 1 := by
        change (x : GL (Fin d) (Fbar ℓ) × H).2 * (y : GL (Fin d) (Fbar ℓ) × H).2 *
          ((x : GL (Fin d) (Fbar ℓ) × H).2)⁻¹ * ((y : GL (Fin d) (Fbar ℓ) × H).2)⁻¹ = 1
        rw [← mem_center_iff.1 (hker x hx) _, mul_inv_cancel_right, mul_inv_cancel]
      have h2 := hG (x * y * x⁻¹ * y⁻¹)
      rw [h1, coe_one, map_one, Matrix.ProjGenLinGroup.mk_eq_one] at h2
      rw [mem_center_iff]
      intro z
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact mem_center_iff.1 h2 _
      · change (z : GL (Fin d) (Fbar ℓ) × H).2 * _ = _ * (z : GL (Fin d) (Fbar ℓ) × H).2
        rw [h1, mul_one, one_mul]
    rw [_root_.commutator_def, commutator_le]
    intro y _ z _
    rw [mem_centralizer_singleton_iff]
    have hy := mem_center_iff.1 (hc y)
    have hz := mem_center_iff.1 (hc z)
    set a := x * y * x⁻¹ * y⁻¹ with ha
    set b := x * z * x⁻¹ * z⁻¹ with hb
    have e1 : x * y * x⁻¹ = a * y := by rw [ha]; group
    have e2 : x * z * x⁻¹ = b * z := by rw [hb]; group
    have e3 : x * ⁅y, z⁆ * x⁻¹ = ⁅y, z⁆ := by
      calc x * ⁅y, z⁆ * x⁻¹ = (x * y * x⁻¹) * (x * z * x⁻¹) * (x * y * x⁻¹)⁻¹ * (x * z * x⁻¹)⁻¹ := by
            rw [commutatorElement_def]; group
        _ = a * y * (b * z) * (a * y)⁻¹ * (b * z)⁻¹ := by rw [e1, e2]
        _ = a * y * (b * z) * (b * z * (a * y))⁻¹ := by group
        _ = a * b * (y * z) * (a * b * (z * y))⁻¹ := by
          have f1 : a * y * (b * z) = a * b * (y * z) := by
            calc a * y * (b * z) = a * (y * b) * z := by group
              _ = _ := by rw [hz y]; group
          have f2 : b * z * (a * y) = a * b * (z * y) := by
            calc b * z * (a * y) = b * (z * a) * y := by group
              _ = b * a * (z * y) := by rw [hy z]; group
              _ = _ := by rw [hy b]
          rw [f1, f2]
        _ = a * b * ⁅y, z⁆ * (a * b)⁻¹ := by rw [commutatorElement_def]; group
        _ = ⁅y, z⁆ := by
          have f3 : ⁅y, z⁆ * (a * b) = a * b * ⁅y, z⁆ := by
            rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc]
          rw [← f3, mul_inv_cancel_right]
    exact (mul_inv_eq_iff_eq_mul.1 e3).symm
  let L : Subgroup G := commutator G
  let q : L →* S := q0.comp L.subtype
  have hSp : commutator S = ⊤ := by
    obtain ⟨-, hs, x, y, hxy⟩ := hS
    rcases (inferInstance : (commutator S).Normal).eq_bot_or_eq_top with h | h
    · exact absurd (by
        have h1 : ⁅x, y⁆ ∈ commutator S := commutator_mem_commutator (mem_top x) (mem_top y)
        rw [h, mem_bot, commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
        exact h1) hxy
    · exact h
  have hq : Function.Surjective q := by
    intro s
    have h1 : (commutator G).map q0 = ⊤ := by
      rw [_root_.commutator_def, map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hq0]
      exact hSp
    obtain ⟨x, hx, rfl⟩ : s ∈ (commutator G).map q0 := h1 ▸ mem_top s
    exact ⟨⟨x, hx⟩, rfl⟩
  let ρ : L →* End (Fbar ℓ) (Fin d → Fbar ℓ) :=
    (((Matrix.toLinAlgEquiv' (R := Fbar ℓ) (n := Fin d)).toMulEquiv.toMonoidHom.comp
      (Units.coeHom _)).comp ((MonoidHom.fst _ _).comp G.subtype)).comp L.subtype
  rcases exists_irred_or_solvable_cen d q hq (Fin d → Fbar ℓ) ρ (by simp) (fun g hg ↦ by
      rw [mem_center_iff]
      intro y
      exact Subtype.ext (mem_centralizer_singleton_iff.1 (hcomm g hg y.2))) with h | ⟨m, hm⟩
  · exact h
  · exfalso
    have h1 : ∀ k, (Subgroup.derivedSeries L k).map q = ⊤ := by
      intro k
      induction k with
      | zero => rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hq]
      | succ k ih => rw [Subgroup.derivedSeries_succ, map_commutator, ih]; exact hSp
    obtain ⟨-, -, x, y, hxy⟩ := hS
    have hS1 : ∀ s : S, s = 1 := by
      intro s
      obtain ⟨g, hg, rfl⟩ : s ∈ (Subgroup.derivedSeries L m).map q := by rw [h1]; exact mem_top s
      have h2 : ρ g = 1 := hm hg
      have h3 : ((g : G) : GL (Fin d) (Fbar ℓ) × H).1 = 1 :=
        Units.ext (Matrix.toLinAlgEquiv'.injective (h2.trans (map_one _).symm))
      have h4 := hG g
      rw [h3, map_one] at h4
      have h5 : ((g : G) : GL (Fin d) (Fbar ℓ) × H).2 = 1 :=
        Subtype.ext (hψ (h4.symm.trans (map_one ψ).symm))
      change r ((g : G) : GL (Fin d) (Fbar ℓ) × H).2 = 1
      rw [h5, map_one]
    exact hxy (by rw [hS1 x, hS1 y])

end Kourovka.Blueprint.TF
