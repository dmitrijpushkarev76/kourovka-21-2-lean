import KourovkaLean.TrackF.OrbitL
import KourovkaLean.TrackC.AbelianBound
import KourovkaLean.TrackC.CentralBound

/-!
# TEXT M, 2.2, 2.4: the cases `Z = E` and `Z` central, over `F̄_ℓ`

The proofs are those of `TrackC/AbelianBound.lean`, `TrackC/CentralBound.lean`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem card_monoidHom_Fbar {V : Type} [AddCommGroup V] [Finite V] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ ℓ) (hV : IsPGroup p (Multiplicative V)) :
    Nat.card (Multiplicative V →* (Fbar ℓ)ˣ) = Nat.card V := by
  haveI := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hV
  haveI : NeZero ((Monoid.exponent (Multiplicative V) : ℕ) : (Fbar ℓ)) := ⟨fun h ↦ by
    rw [CharP.cast_eq_zero_iff (Fbar ℓ) ℓ] at h
    have h1 : ℓ ∣ p ^ n := h.trans (hn ▸ Group.exponent_dvd_nat_card)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hℓ.out hp).1
      (hℓ.out.dvd_of_dvd_pow h1)).symm⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative V) (Fbar ℓ)

/-- **The case `Z = E`** of (O): `V` is a normal abelian subgroup, dual to `V'` through `B`, and
`act' i` are the operators induced on `V'` by elements `n i` of the normalizer. -/
theorem abelian_orbitBound {T F V V' ι : Type} [Group T] [Finite T] [Field F] [Finite F]
    [AddCommGroup V] [Finite V] [AddCommGroup V'] [Finite V'] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ ℓ)
    [CharP F p] (B : V →+ V' →+ F) (hsurj : ∀ y, y ≠ 0 → Function.Surjective fun v ↦ B v y)
    (hcard : Nat.card V ≤ Nat.card V') (hV : IsPGroup p (Multiplicative V))
    (z : Multiplicative V →* T) (hz : Function.Injective z) (n : ι → T) (act : ι → V → V)
    (act' : ι → V' → V') (hact : ∀ i v, (n i)⁻¹ * z (.ofAdd v) * n i = z (.ofAdd (act i v)))
    (hadj : ∀ i v y, B (act i v) y = B v (act' i y)) (c : ℕ)
    (horb : ∀ y, y ≠ 0 → c ≤ (Set.range fun i ↦ act' i y).ncard) (hne : Nontrivial V) :
    OrbitBoundL ℓ T p c := by
  classical
  -- a nontrivial character of `F`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Multiplicative F →* (Fbar ℓ)ˣ, ψ ≠ 1 := by
    have h1 := card_monoidHom_Fbar (ℓ := ℓ) hp hp2 (isPGroup_multiplicative F)
    by_contra hc
    push Not at hc
    have h2 : Nat.card (Multiplicative F →* (Fbar ℓ)ˣ) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b ↦ (hc a).trans (hc b).symm⟩, ⟨1⟩⟩
    rw [h1] at h2
    haveI := (Nat.card_eq_one_iff_unique.1 h2).1
    exact zero_ne_one (α := F) (Subsingleton.elim _ _)
  let χ : V' → (Multiplicative V →* (Fbar ℓ)ˣ) := fun y ↦
    ψ.comp (AddMonoidHom.toMultiplicative (B.flip y))
  have hχ : ∀ y v, χ y (.ofAdd v) = ψ (.ofAdd (B v y)) := fun _ _ ↦ rfl
  have hinj : Function.Injective χ := by
    intro y y' h
    by_contra hyy
    apply hψ
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨v, hv⟩ := hsurj (y - y') (sub_ne_zero.2 hyy) x.toAdd
    have h1 := DFunLike.congr_fun h (.ofAdd v)
    rw [hχ, hχ] at h1
    have h2 : x = .ofAdd (B v y) * (Multiplicative.ofAdd (B v y'))⁻¹ := by
      change B v (y - y') = _ at hv
      rw [map_sub] at hv
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hv]; rfl
    rw [h2, map_mul, map_inv, h1, mul_inv_cancel]; rfl
  haveI : Finite (Multiplicative V →* (Fbar ℓ)ˣ) := inferInstance
  have hsur : Function.Surjective χ := by
    have h1 : Nat.card V' = Nat.card (Multiplicative V →* (Fbar ℓ)ˣ) :=
      le_antisymm (Nat.card_le_card_of_injective χ hinj)
        (by rw [card_monoidHom_Fbar (ℓ := ℓ) hp hp2 hV]; exact hcard)
    exact (hinj.bijective_of_nat_card_le h1.ge).2
  -- `n i` normalizes the image of `V`
  have hnorm : ∀ i, n i ∈ normalizer (z.range : Set T) := by
    intro i
    have h1 : ∀ x ∈ z.range, (n i)⁻¹ * x * n i ∈ z.range := by
      rintro _ ⟨v, rfl⟩
      exact ⟨.ofAdd (act i v.toAdd), (hact i v.toAdd).symm⟩
    have h2 : z.range.map (MulAut.conj (n i)⁻¹).toMonoidHom ≤ z.range := by
      rintro _ ⟨x, hx, rfl⟩
      change (n i)⁻¹ * x * (n i)⁻¹⁻¹ ∈ _
      rw [inv_inv]; exact h1 x hx
    have h3 : z.range.map (MulAut.conj (n i)⁻¹).toMonoidHom = z.range :=
      eq_of_le_of_card_ge h2 (Subgroup.card_map_of_injective
        (MulAut.conj (n i)⁻¹).injective).ge
    rw [mem_normalizer_iff'']
    refine fun x ↦ ⟨h1 x, fun hx ↦ ?_⟩
    have hx' : (n i)⁻¹ * x * n i ∈ (z.range : Set T) := hx
    rw [← h3] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have h4 : (n i)⁻¹ * y * (n i)⁻¹⁻¹ = (n i)⁻¹ * x * n i := hxy
    rw [inv_inv] at h4
    have h5 : y = x := mul_left_cancel (mul_right_cancel h4)
    exact h5 ▸ hy
  let e : Multiplicative V ≃* z.range := MonoidHom.ofInjective hz
  refine ⟨z.range, z.range, 1, hV.of_equiv e, le_rfl, ?_, ?_, fun e _ _ he _ _ ↦ he, ?_⟩
  · rw [ne_eq, MonoidHom.range_eq_bot_iff]
    rintro rfl
    obtain ⟨a, b, hab⟩ := hne
    exact hab (Multiplicative.ofAdd.injective (hz (rfl : (1 : Multiplicative V →* T) (.ofAdd a) =
      (1 : Multiplicative V →* T) (.ofAdd b))))
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · intro lam hl
    rw [one_mul]
    obtain ⟨y, hy⟩ := hsur (lam.comp e.toMonoidHom)
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply hl
      ext x
      obtain ⟨v, rfl⟩ := e.surjective x
      have h1 := DFunLike.congr_fun hy v
      have h2 : χ 0 v = 1 := by
        change ψ (.ofAdd (B v.toAdd 0)) = 1
        rw [map_zero, ofAdd_zero, map_one]
      rw [h2] at h1
      exact congrArg Units.val h1.symm
    refine (horb y hy0).trans ?_
    refine Set.ncard_le_ncard_of_injOn (fun y' ↦ (χ y').comp e.symm.toMonoidHom) ?_ ?_
      (Set.toFinite _)
    · rintro _ ⟨i, rfl⟩
      refine ⟨n i, mem_inf.2 ⟨hnorm i, hnorm i⟩, fun x x' hx ↦ ?_⟩
      obtain ⟨v, rfl⟩ := e.surjective x
      have h1 : x' = e (.ofAdd (act i v.toAdd)) := by
        apply Subtype.ext
        rw [hx]
        exact hact i v.toAdd
      rw [h1]
      have h2 := DFunLike.congr_fun hy (.ofAdd (act i v.toAdd))
      change _ = lam (e _) at h2
      rw [← h2]
      change χ (act' i y) (e.symm (e v)) = _
      rw [e.symm_apply_apply]
      change ψ (.ofAdd (B v.toAdd (act' i y))) = ψ (.ofAdd (B (act i v.toAdd) y))
      rw [hadj]
    · intro a _ b _ hab
      apply hinj
      refine MonoidHom.ext fun v ↦ ?_
      have h1 := DFunLike.congr_fun hab (e v)
      change χ a (e.symm (e v)) = χ b (e.symm (e v)) at h1
      rwa [e.symm_apply_apply] at h1

section

variable {T W C ι : Type} [Group T] [AddCommGroup W] [AddCommGroup C]

/-- **The case `Z = Z(E)`** of (O) with a nondegenerate commutator form on `E/Z`. -/
theorem central_orbitBound [Finite T] [Finite W] {p : ℕ}
    (s : W → T) (z : Multiplicative C →* T) (κ : W → W → C)
    (hmul : ∀ w w', s w * s w' = z (.ofAdd (κ w w')) * s (w + w')) (hs0 : s 0 = 1)
    (hzs : ∀ c w, Commute (z c) (s w))
    (hsp : ∀ w, s w ^ p = 1) (hzp : ∀ c, z c ^ p = 1)
    (hsub : ∀ y w w', κ y (w - w') - κ (w - w') y = (κ y w - κ w y) - (κ y w' - κ w' y))
    (hsurj : ∀ w, w ≠ 0 → Function.Surjective fun y ↦ κ y w - κ w y)
    (n : ι → T) (act : ι → C → C) (actW : ι → W → W)
    (hz : ∀ i c, (n i)⁻¹ * z (.ofAdd c) * n i = z (.ofAdd (act i c)))
    (hs : ∀ i w, (n i)⁻¹ * s w * n i = s (actW i w))
    (hne : z ≠ 1) (g m : ℕ) (hg : g ^ 2 ≤ Nat.card W)
    (hm : ∀ χ : Multiplicative C →* (Fbar ℓ)ˣ, χ ≠ 1 →
      m ≤ (Set.range fun i ↦ fun c ↦ χ (.ofAdd (act i c))).ncard) :
    OrbitBoundL ℓ T p (g * m) := by
  classical
  have := Fintype.ofFinite W
  let E := extE s z κ hmul hs0 hzs
  have hzE : ∀ c, z c ∈ E := fun c ↦ ⟨c, 0, by rw [hs0, mul_one]⟩
  have hsE : ∀ w, s w ∈ E := fun w ↦ ⟨1, w, by rw [map_one, one_mul]⟩
  have hcomm : ∀ y w, s y * s w = z (.ofAdd (κ y w - κ w y)) * s w * s y := by
    intro y w
    rw [mul_assoc, hmul w y, hmul y w, ← mul_assoc, ← map_mul, ← ofAdd_add, sub_add_cancel,
      add_comm]
  refine ⟨z.range, E, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, c, w, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (z c * s w) ^ p ^ 1 = 1
    rw [pow_one, (hzs c w).mul_pow, hsp, hzp, one_mul]
  · rintro _ ⟨c, rfl⟩; exact hzE c
  · rwa [ne_eq, MonoidHom.range_eq_bot_iff]
  · rintro _ ⟨c, rfl⟩ _ ⟨c', w, rfl⟩
    exact (((Commute.all c c').map z).mul_right (hzs c w)).eq
  · intro e ρ lam he hl hρ
    let R : E → Matrix (Fin e) (Fin e) (Fbar ℓ) := fun x ↦ (ρ x : Matrix (Fin e) (Fin e) (Fbar ℓ))
    have hRm : ∀ x y, R (x * y) = R x * R y := fun x y ↦ by simp [R]
    have hRi : ∀ x, R x * R x⁻¹ = 1 := fun x ↦ by rw [← hRm, mul_inv_cancel]; simp [R]
    haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    let c1 : C → (Fbar ℓ) := fun c ↦ (lam ⟨z (.ofAdd c), _, rfl⟩ : (Fbar ℓ))
    have hc1 : ∀ c, R ⟨z (.ofAdd c), hzE _⟩ = c1 c • (1 : Matrix (Fin e) (Fin e) (Fbar ℓ)) := by
      intro c
      change (ρ _ : Matrix (Fin e) (Fin e) (Fbar ℓ)) = _
      rw [hρ ⟨z (.ofAdd c), _, rfl⟩ ⟨z (.ofAdd c), hzE _⟩ rfl, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal]
    have hc1m : ∀ c c', c1 (c + c') = c1 c * c1 c' := by
      intro c c'
      change ((lam _ : (Fbar ℓ)ˣ) : (Fbar ℓ)) = (lam _ : (Fbar ℓ)ˣ) * (lam _ : (Fbar ℓ)ˣ)
      rw [← Units.val_mul, ← map_mul]
      congr 2
      exact Subtype.ext (map_mul z _ _)
    have hc10 : ∀ c, c1 c ≠ 0 := fun c ↦ Units.ne_zero _
    let conj : W → End (Fbar ℓ) (Matrix (Fin e) (Fin e) (Fbar ℓ)) := fun y ↦
      (LinearMap.mulLeft (Fbar ℓ) (R ⟨s y, hsE y⟩)).comp
        (LinearMap.mulRight (Fbar ℓ) (R ⟨s y, hsE y⟩⁻¹))
    have hlin := linearIndependent_of_eigen (K := (Fbar ℓ)) (M := Matrix (Fin e) (Fin e) (Fbar ℓ))
      conj (fun w y ↦ c1 (κ y w - κ w y)) (fun w ↦ R ⟨s w, hsE w⟩) (fun w h ↦ ?_) (fun w y ↦ ?_) ?_
    · have h1 := hlin.fintype_card_le_finrank
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, ← pow_two] at h1
      exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (hg.trans h1)
    · have h1 := hRi ⟨s w, hsE w⟩
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    · change R _ * (R _ * R _) = _
      have h1 : (⟨s y, hsE y⟩ : E) * ⟨s w, hsE w⟩ =
          ⟨z (.ofAdd (κ y w - κ w y)), hzE _⟩ * ⟨s w, hsE w⟩ * ⟨s y, hsE y⟩ :=
        Subtype.ext (hcomm y w)
      rw [← mul_assoc, ← hRm, h1, hRm, mul_assoc, hRi, mul_one, hRm, hc1, smul_mul_assoc, one_mul]
    · intro w w' h
      by_contra hw
      apply hl
      ext ⟨_, c, rfl⟩
      obtain ⟨y, hy⟩ := hsurj (w - w') (sub_ne_zero.2 hw) c.toAdd
      have h1 : c1 (κ y w - κ w y) = c1 (κ y w' - κ w' y) := congrFun h y
      have hy' : κ y (w - w') - κ (w - w') y = c.toAdd := hy
      have h2 := hc1m c.toAdd (κ y w' - κ w' y)
      rw [← hy', hsub, sub_add_cancel, h1, ← hsub, hy'] at h2
      exact mul_right_cancel₀ (hc10 _) (h2.symm.trans (one_mul _).symm)
  · intro lam hl
    refine Nat.mul_le_mul_left _ ?_
    have hχ : lam.comp z.rangeRestrict ≠ 1 := by
      intro h
      apply hl
      ext ⟨_, c, rfl⟩
      exact congrArg Units.val (DFunLike.congr_fun h c)
    refine (hm _ hχ).trans ?_
    haveI : Finite (z.range →* (Fbar ℓ)ˣ) := inferInstance
    have hZn : ∀ i, n i ∈ normalizer (z.range : Set T) := by
      intro i
      refine mem_normalizer_of_conj _ _ ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨.ofAdd (act i c.toAdd), (hz i c.toAdd).symm⟩
    have hEn : ∀ i, n i ∈ normalizer (E : Set T) := by
      intro i
      refine mem_normalizer_of_conj _ _ ?_
      rintro _ ⟨c, w, rfl⟩
      refine ⟨.ofAdd (act i c.toAdd), actW i w, ?_⟩
      rw [← hz, ← hs]
      change _ = (n i)⁻¹ * z c * n i * _
      group
    have hsubs : (Set.range fun i ↦ fun c ↦ lam.comp z.rangeRestrict (.ofAdd (act i c))) ⊆
        (fun mu : z.range →* (Fbar ℓ)ˣ ↦ fun c : C ↦ mu ⟨z (.ofAdd c), _, rfl⟩) ''
          charOrbitL ℓ z.range E lam := by
      rintro _ ⟨i, rfl⟩
      let mu : z.range →* (Fbar ℓ)ˣ := lam.comp
        { toFun := fun x ↦ ⟨(n i)⁻¹ * x * n i, by
            obtain ⟨_, c, rfl⟩ := x
            exact ⟨.ofAdd (act i c.toAdd), (hz i c.toAdd).symm⟩⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y ↦ Subtype.ext (by
            change (n i)⁻¹ * ((x : T) * y) * n i = ((n i)⁻¹ * x * n i) * ((n i)⁻¹ * y * n i)
            group) }
      refine ⟨mu, ⟨n i, mem_inf.2 ⟨hEn i, hZn i⟩, fun x x' hx ↦ ?_⟩, ?_⟩
      · exact congrArg lam (Subtype.ext hx.symm)
      · funext c
        exact congrArg lam (Subtype.ext (hz i c))
    exact (Set.ncard_le_ncard hsubs (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

end

end Kourovka.Blueprint.TF
