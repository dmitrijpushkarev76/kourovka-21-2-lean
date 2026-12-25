import KourovkaLean.Blueprint.TextM
import KourovkaLean.TrackC.OrbitRep

/-!
# TEXT M, 2.2, 2.4: the orbit bound over `F̄_ℓ`

The proofs are those of `TrackC/OrbitRep.lean`, with `F̄_ℓ` in place of `F̄_2`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The core of (O): a central extension `X` of `T` with a faithful representation `ρ`. -/
theorem orbit_coreL {X T V : Type} [Group X] [Finite X] [Group T] [AddCommGroup V] [Module (Fbar ℓ) V]
    [FiniteDimensional (Fbar ℓ) V] (π : X →* T) (hπ : Function.Surjective π) (hcen : π.ker ≤ center X)
    {s c : ℕ} (hs : s.Prime) (hs2 : s ≠ ℓ) (hsk : ¬ s ∣ Nat.card π.ker) (ρ : X →* End (Fbar ℓ) V)
    (hρ : Function.Injective ρ) (hO : OrbitBoundL ℓ T s c) : c ≤ finrank (Fbar ℓ) V := by
  classical
  haveI := Finite.of_surjective π hπ
  obtain ⟨Z, E, g, hE, hZE, hZ1, hZc, hdeg, hc⟩ := hO
  haveI := Fact.mk hs
  obtain ⟨N, hN⟩ := IsPGroup.iff_card.1 hE
  have hco : Nat.Coprime (Nat.card π.ker) (s ^ N) :=
    ((Nat.Prime.coprime_iff_not_dvd hs).2 hsk).symm.pow_right N
  obtain ⟨σ, hσ⟩ := exists_section π hπ E (hN ▸ hco)
  have hpow : ∀ e : E, e ^ s ^ N = 1 := fun e ↦ hN ▸ pow_card_eq_one'
  let i : Z →* E := inclusion hZE
  let τ : Z →* End (Fbar ℓ) V := (ρ.comp σ).comp i
  have hZab : ∀ a b : Z, a * b = b * a := fun a b ↦ Subtype.ext (hZc a a.2 b (hZE b.2))
  have hcZ : ((Nat.card Z : ℕ) : (Fbar ℓ)) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (Fbar ℓ) ℓ] at h
    have h1 : ℓ ∣ s ^ N := h.trans (hN ▸ card_dvd_of_le hZE)
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hℓ.out hs).1 (hℓ.out.dvd_of_dvd_pow h1)).symm
  have hτ : τ ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := ne_bot_iff_exists_ne_one.1 hZ1
    refine hz (Subtype.ext ?_)
    have h1 : σ (i z) = 1 := hρ ((DFunLike.congr_fun h z).trans (map_one ρ).symm)
    have h2 := hσ (i z)
    rw [h1, map_one] at h2
    exact h2.symm
  obtain ⟨lam, hl, v, hv, hlv⟩ := exists_weight hZab hcZ τ hτ
  let W : (Z → (Fbar ℓ)) → Submodule (Fbar ℓ) V := fun χ ↦ ⨅ z, (τ z).eigenspace (χ z)
  have memW : ∀ χ x, x ∈ W χ ↔ ∀ z, τ z x = χ z • x := fun χ x ↦ by
    simp only [W, Submodule.mem_iInf, End.mem_eigenspace_iff]
  let co : (Z →* (Fbar ℓ)ˣ) → Z → (Fbar ℓ) := fun mu z ↦ mu z
  have hco' : Function.Injective co := fun a b h ↦ MonoidHom.ext fun z ↦ Units.ext (congrFun h z)
  haveI : Finite (Z →* (Fbar ℓ)ˣ) := inferInstance
  have key : ∀ mu ∈ charOrbitL ℓ Z E lam, g ≤ finrank (Fbar ℓ) ↥(W (co mu)) := by
    rintro mu ⟨t, ht, hmu⟩
    have htE := (mem_inf.1 ht).1
    have htZ := (mem_inf.1 ht).2
    obtain ⟨n, rfl⟩ := hπ t
    -- conjugation by `n`
    have hconj : ∀ z : Z, ∃ z' : Z, (z' : T) = (π n)⁻¹ * z * π n ∧
        n⁻¹ * σ (i z) * n = σ (i z') := by
      intro z
      have h1 : (π n)⁻¹ * z * π n ∈ Z := (mem_normalizer_iff''.1 htZ z).1 z.2
      refine ⟨⟨_, h1⟩, rfl, lift_unique π hcen hco ?_ ?_ ?_⟩
      · rw [map_mul, map_mul, map_inv, hσ, hσ]; rfl
      · have h2 : n⁻¹ * σ (i z) * n = MulAut.conj n⁻¹ (σ (i z)) := by simp [MulAut.conj_apply]
        rw [h2, ← map_pow, ← map_pow, hpow, map_one, map_one]
      · rw [← map_pow, hpow, map_one]
    have hw : ρ n v ∈ W (co mu) := by
      rw [memW]
      intro z
      obtain ⟨z', h1, h2⟩ := hconj z
      have h3 : σ (i z) * n = n * σ (i z') := by rw [← h2]; group
      change ρ (σ (i z)) (ρ n v) = (mu z : (Fbar ℓ)) • ρ n v
      rw [← Module.End.mul_apply, ← map_mul, h3, map_mul, Module.End.mul_apply, hmu z z' h1,
        ← map_smul, ← hlv]
      rfl
    have hwne : ρ n v ≠ 0 := by
      intro h
      apply hv
      have : ρ n⁻¹ (ρ n v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [← this, h, map_zero]
    have hmu1 : mu ≠ 1 := by
      intro h
      apply hl
      ext z
      have h1 : π n * z * (π n)⁻¹ ∈ Z := (mem_normalizer_iff.1 htZ z).1 z.2
      have h2 := hmu ⟨_, h1⟩ z (by simp [mul_assoc])
      rw [h, MonoidHom.one_apply] at h2
      rw [← h2]; rfl
    haveI : Nontrivial (W (co mu)) := ⟨⟨⟨_, hw⟩, 0, fun h ↦ hwne (congrArg Subtype.val h)⟩⟩
    have hinv : ∀ e : E, ∀ x ∈ W (co mu), (ρ.comp σ) e x ∈ W (co mu) := by
      intro e x hx
      rw [memW] at hx ⊢
      intro z
      have h1 : i z * e = e * i z := Subtype.ext (hZc z z.2 e e.2)
      change ρ (σ (i z)) (ρ (σ e) x) = _
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, h1, map_mul, map_mul, Module.End.mul_apply]
      change ρ (σ e) (τ z x) = _
      rw [hx, map_smul]; rfl
    let R := subRep (ρ.comp σ) (W (co mu)) hinv
    let b := finBasis (Fbar ℓ) (W (co mu))
    let M : E →* Matrix (Fin (finrank (Fbar ℓ) (W (co mu)))) (Fin (finrank (Fbar ℓ) (W (co mu)))) (Fbar ℓ) :=
      (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp R
    refine hdeg _ M.toHomUnits mu finrank_pos hmu1 fun z x hzx ↦ ?_
    obtain rfl : x = i z := Subtype.ext hzx
    have h1 : R (i z) = (mu z : (Fbar ℓ)) • LinearMap.id := by
      ext x
      exact (memW _ _).1 x.2 z
    change LinearMap.toMatrixAlgEquiv b (R (i z)) = _
    rw [h1, map_smul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    congr 1
    exact map_one (LinearMap.toMatrixAlgEquiv b)
  have h1 := card_mul_le_finrank (fun z ↦ τ z)
    (fun a b ↦ by rw [commute_iff_eq, ← map_mul, ← map_mul, hZab]) (co '' charOrbitL ℓ Z E lam)
    (Set.toFinite _) g (by rintro _ ⟨mu, hmu, rfl⟩; exact key mu hmu)
  rw [Set.ncard_image_of_injective _ hco'] at h1
  exact (hc lam hl).trans h1

theorem _root_.Kourovka.Blueprint.lS_O : LS_O := by
  classical
  intro ℓ _ T _ _ s c d hs hs2 hT hM hO hψ
  obtain ⟨ψ, hψ⟩ := hψ
  have hTn : Nontrivial T := by
    obtain ⟨Z, -, -, -, -, h, -⟩ := hO
    obtain ⟨z, hz⟩ := ne_bot_iff_exists_ne_one.1 h
    exact ⟨⟨z, 1, fun h ↦ hz (Subtype.ext h)⟩⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · obtain ⟨a, b, hab⟩ := hTn
      haveI : Subsingleton (Matrix.ProjGenLinGroup (Fin 0) (Fbar ℓ)) :=
        Matrix.ProjGenLinGroup.mk_surjective.subsingleton
      exact absurd (hψ (Subsingleton.elim _ _)) hab
    · exact h
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let SL := Matrix.SpecialLinearGroup (Fin d) (Fbar ℓ)
  let Y : Subgroup (SL × T) := MonoidHom.eqLocus
    (Matrix.SpecialLinearGroup.toPGL.comp (MonoidHom.fst SL T)) (ψ.comp (MonoidHom.snd SL T))
  have hY : ∀ y : Y, Matrix.SpecialLinearGroup.toPGL (y : SL × T).1 = ψ (y : SL × T).2 :=
    fun y ↦ y.2
  let π₀ : Y →* T := (MonoidHom.snd SL T).comp Y.subtype
  let ρ₀ : Y →* SL := (MonoidHom.fst SL T).comp Y.subtype
  have hρ₀ : Function.Injective ρ₀ := by
    intro a b hab
    have h1 : (a : SL × T).1 = (b : SL × T).1 := hab
    refine Subtype.ext (Prod.ext h1 (hψ ?_))
    rw [← hY a, ← hY b, h1]
  have hker : ∀ y ∈ π₀.ker, ρ₀ y ∈ center SL := by
    intro y hy
    rw [← Matrix.SpecialLinearGroup.toPGL_ker, MonoidHom.mem_ker]
    have h1 : (y : SL × T).2 = 1 := hy
    have h2 := hY y
    rw [h1, map_one] at h2
    exact h2
  have hπ₀ : Function.Surjective π₀ := by
    intro t
    obtain ⟨g, hg⟩ := Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
      (n := Fin d) (R := (Fbar ℓ)) (fun r ↦ by
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (r : (Fbar ℓ)) (Fintype.card_pos (α := Fin d))
        have hx0 : x ≠ 0 := by
          rintro rfl
          rw [zero_pow Fintype.card_ne_zero] at hx
          exact r.ne_zero hx.symm
        exact ⟨Units.mk0 x hx0, Units.ext hx⟩) (ψ t)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨⟨(g, t), hg⟩, rfl⟩
  haveI : Finite (center SL) :=
    Finite.of_equiv _ (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' ⟨0, hd⟩).symm.toEquiv
  haveI : Finite π₀.ker := Finite.of_injective
    (fun y : π₀.ker ↦ (⟨ρ₀ y, hker y y.2⟩ : center SL)) fun a b h ↦
      Subtype.ext (hρ₀ (congrArg Subtype.val h))
  haveI : Finite Y := π₀.finite_iff_finite_ker_range.2 ⟨inferInstance, inferInstance⟩
  -- a least subgroup that maps onto `T`
  have hex : ∃ n, ∃ X : Subgroup Y, X.map π₀ = ⊤ ∧ Nat.card X = n :=
    ⟨_, ⊤, by rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hπ₀], rfl⟩
  obtain ⟨X, hX, hn⟩ := Nat.find_spec hex
  have hmin : ⁅X, X⁆ = X := by
    refine eq_of_le_of_card_ge (commutator_le_self X) ?_
    rw [hn]
    refine Nat.find_min' hex ⟨⁅X, X⁆, ?_, rfl⟩
    rw [map_commutator, hX]; exact hT
  have hXp : commutator X = ⊤ := by
    apply map_injective X.subtype_injective
    rw [map_subtype_commutator, hmin, ← MonoidHom.range_eq_map, X.range_subtype]
  let π : X →* T := π₀.comp X.subtype
  have hπ : Function.Surjective π := by
    intro t
    obtain ⟨x, hx, rfl⟩ : t ∈ X.map π₀ := hX ▸ mem_top t
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcen : π.ker ≤ center X := by
    intro x hx
    rw [mem_center_iff]
    intro y
    refine Subtype.ext (hρ₀ ?_)
    have h1 := mem_center_iff.1 (hker (x : Y) hx) (ρ₀ y)
    rw [coe_mul, coe_mul, map_mul, map_mul]
    exact h1
  let ρ : X →* End (Fbar ℓ) (Fin d → (Fbar ℓ)) :=
    (((Matrix.toLinAlgEquiv' (R := (Fbar ℓ)) (n := Fin d)).toMulEquiv.toMonoidHom.comp
      ((Units.coeHom _).comp Matrix.SpecialLinearGroup.toGL)).comp ρ₀).comp X.subtype
  have hρ : Function.Injective ρ := by
    intro a b hab
    refine Subtype.ext (hρ₀ (Subtype.ext ?_))
    exact Matrix.toLinAlgEquiv'.injective hab
  have h1 := orbit_coreL π hπ hcen hs hs2 (hM X π hXp hπ hcen) ρ hρ hO
  simpa using h1

theorem _root_.Kourovka.Blueprint.lS_O_mono : LS_O_mono := by
  classical
  intro ℓ _ X Y _ _ _ j s c hj hO
  obtain ⟨Z, E, g, hE, hZE, hZ1, hZc, hdeg, hc⟩ := hO
  let eZ : Z ≃* Z.map j := Z.equivMapOfInjective j hj
  let eE : E ≃* E.map j := E.equivMapOfInjective j hj
  haveI : Finite X := Finite.of_injective j hj
  refine ⟨Z.map j, E.map j, g, hE.of_equiv eE, map_mono hZE, ?_, ?_, ?_, ?_⟩
  · rwa [ne_eq, map_eq_bot_iff_of_injective Z hj]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [← map_mul, ← map_mul, hZc z hz x hx]
  · intro e ρ lam he hl h
    refine hdeg e (ρ.comp eE.toMonoidHom) (lam.comp eZ.toMonoidHom) he (fun h1 ↦ hl ?_)
      fun z x hzx ↦ h (eZ z) (eE x) (congrArg j hzx)
    ext z
    have := DFunLike.congr_fun h1 (eZ.symm z)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this
    rw [this]; rfl
  · intro lam hl
    refine (hc (lam.comp eZ.toMonoidHom) fun h1 ↦ hl ?_).trans (Nat.mul_le_mul_left g ?_)
    · ext z
      have := DFunLike.congr_fun h1 (eZ.symm z)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this
      rw [this]; rfl
    · haveI : Finite (Z.map j →* (Fbar ℓ)ˣ) := inferInstance
      refine Set.ncard_le_ncard_of_injOn (fun mu ↦ mu.comp eZ.symm.toMonoidHom) ?_ ?_
        (Set.toFinite _)
      · rintro mu ⟨t, ht, hmu⟩
        refine ⟨j t, ?_, ?_⟩
        · refine mem_inf.2 ⟨?_, ?_⟩
          · exact le_normalizer_map j ⟨t, (mem_inf.1 ht).1, rfl⟩
          · exact le_normalizer_map j ⟨t, (mem_inf.1 ht).2, rfl⟩
        · intro z z' hz
          have h2 : ∀ w : Z.map j, j (eZ.symm w) = (w : Y) := fun w ↦
            congrArg Subtype.val (eZ.apply_symm_apply w)
          have h1 : ((eZ.symm z' : Z) : X) = t⁻¹ * (eZ.symm z : Z) * t := hj (by
            rw [map_mul, map_mul, map_inv, h2, h2, hz])
          have := hmu _ _ h1
          simpa using this
      · intro a _ b _ hab
        ext z
        have := DFunLike.congr_fun hab (eZ z)
        simpa using congrArg Units.val this

end Kourovka.Blueprint.TF
