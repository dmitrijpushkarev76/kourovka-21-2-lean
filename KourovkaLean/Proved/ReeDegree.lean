import KourovkaLean.TrackF.OrbitL
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.ReeG2

/-!
# The degree bound for `²G₂(q)`

The `²G₂` half of `Ext_LandazuriSeitz`: for `w = 3^(2m+1) ≥ 27` and every prime `l ≠ 3`, a nontrivial
irreducible projective representation in characteristic `l` has degree at least `w(w-1)`. It follows
from `Ext_Multiplier`, the orbit lemma `lS_O`, and TauCeti's group law and torus action. Only the bound
for `³D₄` remains assumed: `Ext_DegreeTrialityD4` in `External/Allowed.lean`.
-/

namespace Kourovka.Proved

open TauCeti Subgroup Kourovka.Allowed Kourovka.Blueprint Module
open Item4 (Fbar)
open scoped commutatorElement

namespace ReeDeg

theorem orbitBound_of_relations {l : ℕ} [hl : Fact l.Prime] (hl3 : l ≠ 3) {F G : Type} [Field F]
    [Finite F] [CharP F 3] [Group G] [Finite G] (u : F → F → F → G) (t : Fˣ →* G) (s : ℕ) (hs : s ≠ 0)
    (E : Subgroup G)
    (hinj : ∀ x y z x' y' z', u x y z = u x' y' z' → x = x' ∧ y = y' ∧ z = z')
    (hmul : ∀ x y z x' y' z', u x y z * u x' y' z' =
      u (x + x') (y + y' + x * x' ^ s) (z + z' + x * x' * x' ^ s - x * y' + y * x'))
    (hE : ∀ g, g ∈ E ↔ ∃ x y z, u x y z = g) (hP : IsPGroup 3 E)
    (hact : ∀ κ x y z, ∃ x' y' z', t κ * u x y z * (t κ)⁻¹ = u x' y' z')
    (hact0 : ∀ (κ : Fˣ) z, t κ * u 0 0 z * (t κ)⁻¹ = u 0 0 (κ * z)) :
    OrbitBoundL l G 3 (Nat.card F * (Nat.card F - 1)) := by
  classical
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
    have : (1 : F) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  let fA : Multiplicative (F × F) →* G :=
    MonoidHom.mk' (fun a ↦ u 0 (Multiplicative.toAdd a).1 (Multiplicative.toAdd a).2) (by
      intro a b; rw [hmul]; simp [hs])
  let fZ : Multiplicative F →* G := MonoidHom.mk' (fun a ↦ u 0 0 (Multiplicative.toAdd a)) (by
      intro a b; rw [hmul]; simp [hs])
  have hfZ : Function.Injective fZ := fun a b h ↦
    Multiplicative.toAdd.injective (hinj _ _ _ _ _ _ h).2.2
  let Z : Subgroup G := fZ.range
  let eZ : Multiplicative F ≃* Z := MonoidHom.ofInjective hfZ
  have heZ : ∀ c : F, ((eZ (.ofAdd c) : Z) : G) = u 0 0 c := fun c ↦ rfl
  have heZs : ∀ z : Z, ∃ c : F, eZ (.ofAdd c) = z := fun z ↦
    ⟨Multiplicative.toAdd (eZ.symm z), eZ.apply_symm_apply z⟩
  have hZE : Z ≤ E := by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 ⟨_, _, _, rfl⟩
  have hZu : ∀ g, g ∈ Z ↔ ∃ c, u 0 0 c = g := fun g ↦
    ⟨fun ⟨a, h⟩ ↦ ⟨Multiplicative.toAdd a, h⟩, fun ⟨c, h⟩ ↦ ⟨.ofAdd c, h⟩⟩
  have hcF : ((Nat.card (Multiplicative (F × F)) : ℕ) : Fbar l) ≠ 0 := by
    have := Fintype.ofFinite F
    obtain ⟨n, -, hn⟩ := FiniteField.card F 3
    intro h
    rw [CharP.cast_eq_zero_iff (Fbar l) l, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_eq_fintype_card, hn, ← pow_add] at h
    exact hl3 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_three).1 (hl.out.dvd_of_dvd_pow h))
  refine ⟨Z, E, Nat.card F, hP, hZE, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : u 0 0 1 ∈ Z := (hZu _).2 ⟨1, rfl⟩
    rw [h, mem_bot, ← map_one fZ] at h1
    exact one_ne_zero (hinj _ _ _ _ _ _ h1).2.2
  · intro z hz x hx
    obtain ⟨c, rfl⟩ := (hZu z).1 hz
    obtain ⟨a, b, d, rfl⟩ := (hE x).1 hx
    rw [hmul, hmul]
    congr 1
    · ring
    · rw [zero_pow hs]; ring
    · rw [zero_pow hs]; ring
  · -- a representation of `E` on which `Z` acts by `lam ≠ 1` has degree `≥ q`
    intro e ρ lam he hlam hz
    let R : E →* End (Fbar l) (Fin e → Fbar l) :=
      ((Matrix.toLinAlgEquiv' (R := Fbar l) (n := Fin e)).toMulEquiv.toMonoidHom.comp
        (Units.coeHom _)).comp ρ
    let iA : Multiplicative (F × F) →* E := fA.codRestrict E fun a ↦ (hE _).2 ⟨_, _, _, rfl⟩
    let τ : Multiplicative (F × F) →* End (Fbar l) (Fin e → Fbar l) := R.comp iA
    have hτz : ∀ c : F, τ (.ofAdd (0, c)) = (lam (eZ (.ofAdd c)) : Fbar l) • 1 := by
      intro c
      change Matrix.toLinAlgEquiv' ((ρ (iA (.ofAdd (0, c))) : GL (Fin e) (Fbar l)) :
        Matrix (Fin e) (Fin e) (Fbar l)) = _
      rw [hz (eZ (.ofAdd c)) _ rfl, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, map_smul,
        map_one]
    have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    obtain ⟨c₀, hc₀⟩ : ∃ c : F, lam (eZ (.ofAdd c)) ≠ 1 := by
      by_contra! h
      apply hlam
      ext z
      obtain ⟨c, rfl⟩ := heZs z
      rw [h c]; rfl
    have hτ : τ ≠ 1 := by
      intro h
      have h1 := hτz c₀
      rw [h, one_apply] at h1
      have h3 := LinearMap.congr_fun h1 (fun _ ↦ 1)
      have h4 := congrFun h3 ⟨0, he⟩
      simp only [one_apply_eq_self, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h4
      exact hc₀ (Units.ext h4.symm)
    obtain ⟨χ, -, v, hv, hχ⟩ := exists_weight (fun a b ↦ mul_comm a b) hcF τ hτ
    have hχ0 : ∀ c, χ (.ofAdd (0, c)) = lam (eZ (.ofAdd c)) := by
      intro c
      have h1 := hχ (.ofAdd (0, c))
      rw [hτz, LinearMap.smul_apply, one_apply_eq_self] at h1
      exact Units.ext (smul_left_injective _ hv h1.symm)
    let X : F → E := fun x ↦ ⟨u x 0 0, (hE _).2 ⟨_, _, _, rfl⟩⟩
    have hcomm : ∀ x y z, iA (.ofAdd (y, z)) * X x = X x * iA (.ofAdd (y, z + 2 * x * y)) := by
      intro x y z
      apply Subtype.ext
      change u 0 y z * u x 0 0 = u x 0 0 * u 0 y (z + 2 * x * y)
      rw [hmul, hmul]
      congr 1
      · ring
      · rw [zero_pow hs]; ring
      · rw [zero_pow hs]; ring
    let ψ : F → Multiplicative (F × F) → Fbar l := fun x a ↦
      (χ (.ofAdd ((Multiplicative.toAdd a).1,
        (Multiplicative.toAdd a).2 + 2 * x * (Multiplicative.toAdd a).1)) : Fbar l)
    have hψ : Function.Injective ψ := by
      intro x x' h
      by_contra hne
      apply hc₀
      have hd : 2 * (x - x') ≠ 0 := mul_ne_zero h2 (sub_ne_zero.2 hne)
      have h1 := congrFun h (.ofAdd (c₀ / (2 * (x - x')), 0))
      have h3 : (Multiplicative.ofAdd (c₀ / (2 * (x - x')), 0 + 2 * x * (c₀ / (2 * (x - x')))) :
          Multiplicative (F × F)) =
          .ofAdd (c₀ / (2 * (x - x')), 0 + 2 * x' * (c₀ / (2 * (x - x')))) * .ofAdd (0, c₀) := by
        rw [← ofAdd_add]
        congr 1
        refine Prod.ext (by simp) ?_
        simp only [Prod.snd_add]
        field_simp
        ring
      have h4 : χ (.ofAdd (c₀ / (2 * (x - x')), 0 + 2 * x * (c₀ / (2 * (x - x'))))) =
          χ (.ofAdd (c₀ / (2 * (x - x')), 0 + 2 * x' * (c₀ / (2 * (x - x'))))) := Units.ext h1
      rw [h3, map_mul, mul_eq_left] at h4
      rw [← hχ0, h4]
    have hcount := card_mul_le_finrank (fun a ↦ τ a)
      (fun a b ↦ by rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]) (Set.range ψ)
      (Set.finite_range ψ) 1 (by
        rintro _ ⟨x, rfl⟩
        have hw : R (X x) v ∈ (⨅ a, (τ a).eigenspace (ψ x a) : Submodule (Fbar l) (Fin e → Fbar l)) := by
          rw [Submodule.mem_iInf]
          intro a
          rw [End.mem_eigenspace_iff]
          have h1 := hcomm x (Multiplicative.toAdd a).1 (Multiplicative.toAdd a).2
          change R (iA a) (R (X x) v) = _
          rw [← mul_apply_eq_comp, ← map_mul]
          have h3 : iA a * X x = X x * iA (.ofAdd ((Multiplicative.toAdd a).1,
              (Multiplicative.toAdd a).2 + 2 * x * (Multiplicative.toAdd a).1)) := h1
          rw [h3, map_mul, mul_apply_eq_comp]
          have h4 := hχ (.ofAdd ((Multiplicative.toAdd a).1,
              (Multiplicative.toAdd a).2 + 2 * x * (Multiplicative.toAdd a).1))
          change R (iA _) v = _ at h4
          rw [h4, map_smul]
        have hwne : R (X x) v ≠ 0 := by
          intro h
          apply hv
          have h3 : R (X x)⁻¹ (R (X x) v) = v := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
          rw [← h3, h, map_zero]
        have : Nontrivial ↥(⨅ a, (τ a).eigenspace (ψ x a) : Submodule (Fbar l) (Fin e → Fbar l)) :=
          ⟨⟨⟨_, hw⟩, 0, fun h ↦ hwne (congrArg Subtype.val h)⟩⟩
        exact finrank_pos)
    rwa [one_mul, ← Set.image_univ, Set.ncard_image_of_injective _ hψ, Set.ncard_univ,
      finrank_fin_fun] at hcount
  · -- the orbit of a nontrivial character of `Z` has at least `q - 1` elements
    intro lam hlam
    refine Nat.mul_le_mul_left _ ?_
    let mu : Fˣ → Z →* (Fbar l)ˣ := fun κ ↦
      (lam.comp eZ.toMonoidHom).comp
        ((AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft ((κ⁻¹ : Fˣ) : F))).comp
          eZ.symm.toMonoidHom)
    have hmu : ∀ κ c, mu κ (eZ (.ofAdd c)) = lam (eZ (.ofAdd (((κ⁻¹ : Fˣ) : F) * c))) := by
      intro κ c
      change lam (eZ (Multiplicative.ofAdd (((κ⁻¹ : Fˣ) : F) *
        Multiplicative.toAdd (eZ.symm (eZ (.ofAdd c)))))) = _
      rw [eZ.symm_apply_apply]; rfl
    have hmem : ∀ κ, mu κ ∈ charOrbitL l Z E lam := by
      intro κ
      have hsubE : ∀ κ, ∀ g ∈ E, t κ * g * (t κ)⁻¹ ∈ E := by
        intro κ g hg
        obtain ⟨x, y, z, rfl⟩ := (hE g).1 hg
        obtain ⟨x', y', z', h⟩ := hact κ x y z
        exact (hE _).2 ⟨x', y', z', h.symm⟩
      have hsubZ : ∀ κ, ∀ g ∈ Z, t κ * g * (t κ)⁻¹ ∈ Z := by
        intro κ g hg
        obtain ⟨z, rfl⟩ := (hZu g).1 hg
        exact (hZu _).2 ⟨_, (hact0 κ z).symm⟩
      refine ⟨t κ, mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · refine mem_normalizer_iff.2 fun g ↦ ⟨hsubE κ g, fun hg ↦ ?_⟩
        have := hsubE κ⁻¹ _ hg
        simpa [mul_assoc] using this
      · refine mem_normalizer_iff.2 fun g ↦ ⟨hsubZ κ g, fun hg ↦ ?_⟩
        have := hsubZ κ⁻¹ _ hg
        simpa [mul_assoc] using this
      · intro z z' h
        obtain ⟨c, rfl⟩ := heZs z
        obtain ⟨c', rfl⟩ := heZs z'
        rw [hmu]
        rw [heZ, heZ] at h
        have h1 := hact0 κ⁻¹ c
        rw [map_inv, inv_inv, ← h] at h1
        rw [(hinj _ _ _ _ _ _ h1).2.2]
    have hinjmu : Function.Injective mu := by
      intro κ κ' h
      by_contra hne
      apply hlam
      ext z
      obtain ⟨c, rfl⟩ := heZs z
      have hd : ((κ⁻¹ : Fˣ) : F) - ((κ'⁻¹ : Fˣ) : F) ≠ 0 := by
        intro h1
        exact hne (inv_injective (Units.ext (sub_eq_zero.1 h1)))
      have h1 := DFunLike.congr_fun h (eZ (.ofAdd (c / (((κ⁻¹ : Fˣ) : F) - ((κ'⁻¹ : Fˣ) : F)))))
      rw [hmu, hmu] at h1
      have h3 : (Multiplicative.ofAdd (((κ⁻¹ : Fˣ) : F) * (c / (((κ⁻¹ : Fˣ) : F) - ((κ'⁻¹ : Fˣ) : F)))) :
          Multiplicative F) = .ofAdd (((κ'⁻¹ : Fˣ) : F) *
            (c / (((κ⁻¹ : Fˣ) : F) - ((κ'⁻¹ : Fˣ) : F)))) * .ofAdd c := by
        rw [← ofAdd_add]
        congr 1
        generalize ((κ⁻¹ : Fˣ) : F) = a at hd ⊢
        generalize ((κ'⁻¹ : Fˣ) : F) = b at hd ⊢
        field_simp
        ring
      rw [h3, map_mul, map_mul, mul_eq_left] at h1
      rw [h1]; rfl
    have : Finite (Z →* (Fbar l)ˣ) := inferInstance
    calc Nat.card F - 1 = Nat.card Fˣ := (Nat.card_units F).symm
      _ = (Set.range mu).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinjmu, Set.ncard_univ]
      _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨κ, rfl⟩; exact hmem κ) (Set.toFinite _)

/-- The bound for any group isomorphic to the fixed points of a Ree index. -/
theorem degree_of_equiv (D : ReeG2LieIndex) {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    (e : T ≃* D.FixedPoints) (l : ℕ) [Fact l.Prime] (hl3 : l ≠ 3) (n : ℕ)
    (hM : ∀ (X : Type) [Group X] [Finite X] (π : X →* T), commutator X = ⊤ → Function.Surjective π →
      π.ker ≤ center X → ¬ 3 ∣ Nat.card π.ker)
    (hR : Item4.HasIrredProjRep l T n) :
    Nat.card D.val.fixedField * (Nat.card D.val.fixedField - 1) ≤ n := by
  have hcard : Nat.card D.val.fixedField = D.val.fieldOrder := D.val.card_fixedField
  have : Finite D.val.fixedField :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact D.val.fieldOrder_pos.ne')
  have : CharP D.val.fixedField 3 := by infer_instance
  let s := 3 ^ (D.toSuzukiReeIndex.halfExponent + 1)
  have hO : OrbitBoundL l T 3 (Nat.card D.val.fixedField * (Nat.card D.val.fixedField - 1)) := by
    refine orbitBound_of_relations hl3 (fun x y z ↦ e.symm (D.fixedUnipotent x y z))
      (e.symm.toMonoidHom.comp D.fixedTorus) s (by positivity)
      (D.fixedUnipotentSubgroup.comap e.toMonoidHom) ?_ ?_ ?_
      (D.isPGroup_fixedUnipotentSubgroup.comap_of_injective _ e.injective) ?_ ?_
    · intro x y z x' y' z' h
      exact D.fixedUnipotent_inj.1 (e.symm.injective h)
    · intro x y z x' y' z'
      change e.symm _ * e.symm _ = e.symm _
      rw [← map_mul, D.fixedUnipotent_mul_fixedUnipotent]
    · intro g
      change e g ∈ D.fixedUnipotentSubgroup ↔ _
      rw [D.mem_fixedUnipotentSubgroup_iff_exists]
      refine exists_congr fun x ↦ exists_congr fun y ↦ exists_congr fun z ↦ ?_
      change _ ↔ e.symm _ = g
      rw [MulEquiv.symm_apply_eq]
    · intro κ x y z
      obtain ⟨x', y', z', h⟩ : ∃ x' y' z', D.fixedTorus κ * D.fixedUnipotent x y z *
          (D.fixedTorus κ)⁻¹ = D.fixedUnipotent x' y' z' :=
        ⟨_, _, _, D.fixedTorus_conj_fixedUnipotent κ x y z⟩
      have h' := congrArg e.symm h
      rw [map_mul, map_mul, map_inv] at h'
      exact ⟨x', y', z', h'⟩
    · intro κ z
      have h' := congrArg e.symm (D.fixedTorus_conj_fixedUnipotent κ 0 0 z)
      rw [map_mul, map_mul, map_inv, mul_zero, mul_zero] at h'
      exact h'
  -- the embedding in `PGL_n`
  obtain ⟨θ, ⟨g, hg⟩, -, -⟩ := hR
  have hθ : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal θ.ker).resolve_right fun h ↦ hg ?_
    exact MonoidHom.mem_ker.1 (h ▸ mem_top g)
  have hperf : commutator T = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T)).resolve_left fun h ↦ ?_
    have hab : ∀ a b : D.FixedPoints, a * b = b * a := by
      intro a b
      have h1 : ⁅e.symm a, e.symm b⁆ ∈ commutator T :=
        commutator_mem_commutator (mem_top _) (mem_top _)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm, ← map_mul, ← map_mul] at h1
      exact e.symm.injective h1
    have h1 := hab (D.fixedUnipotent 1 0 0) (D.fixedUnipotent 0 1 0)
    rw [D.fixedUnipotent_mul_fixedUnipotent, D.fixedUnipotent_mul_fixedUnipotent,
      D.fixedUnipotent_inj] at h1
    have h3 := h1.2.2
    have h4 : (3 : D.val.fixedField) = 0 := by exact_mod_cast CharP.cast_eq_zero D.val.fixedField 3
    simp at h3
    have : (1 : D.val.fixedField) = 0 := by linear_combination h4 + h3
    exact one_ne_zero this
  exact lS_O l T 3 _ n Nat.prime_three (Ne.symm hl3) hperf hM hO ⟨θ, hθ⟩

end ReeDeg

open ReeDeg in
/-- **The `²G₂` half of `Ext_LandazuriSeitz` follows from `Ext_Multiplier`.** -/
theorem reeG2_degree (hM : Ext_Multiplier) :
    ∀ (d : ValidLieTypeIndex) (l : ℕ) [Fact l.Prime] (n : ℕ), l ≠ d.val.characteristic →
      Item4.HasIrredProjRep l d.Group n →
        ∀ m, d.val = .reeG2 m → 3 ^ (2 * m + 1) * (3 ^ (2 * m + 1) - 1) ≤ n := by
  rintro ⟨d, hv⟩ l _ n hl hR m hd
  obtain rfl : d = .reeG2 m := hd
  have hl3 : l ≠ 3 := by simpa using hl
  let D : ReeG2LieIndex := ⟨⟨_, hv⟩, by simp⟩
  have e : Nonempty (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩ ≃* D.FixedPoints) := by
    unfold ValidLieTypeIndex.Group
    rw [ValidLieTypeIndex.steinberg_reeG2]
    exact ⟨D.groupEquivFixedPoints⟩
  obtain ⟨e⟩ := e
  have hcard : Nat.card D.val.fixedField = 3 ^ (2 * m + 1) := by
    rw [D.val.card_fixedField]
    simp only [D, ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_reeG2]
  have : IsSimpleGroup (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) := ValidLieTypeIndex.isSimpleGroup_reeG2 hv
  have : Finite (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) := Nat.finite_of_card_ne_zero (by
    rw [ValidLieTypeIndex.natCard_group_reeG2 hv]
    have : 1 < 3 ^ (2 * m + 1) := Nat.one_lt_pow (by omega) (by norm_num)
    have h1 : 0 < 3 ^ (2 * m + 1) - 1 := by omega
    positivity)
  rw [← hcard]
  refine degree_of_equiv D e l hl3 n (fun X _ _ π h1 h2 h3 ↦ ?_) hR
  have := hM ⟨.reeG2 m, hv⟩ (by simp [IsExceptionalMultiplier]) X π h1 h2 h3
  simpa using this

/-- `Ext_LandazuriSeitz` follows from its `³D₄` half and `Ext_Multiplier`. -/
theorem ext_LandazuriSeitz (hM : Ext_Multiplier) (h : Ext_DegreeTrialityD4) : Ext_LandazuriSeitz :=
  fun d l _ n hl hR ↦ ⟨h d l n hl hR, reeG2_degree hM d l n hl hR⟩

end Kourovka.Proved
