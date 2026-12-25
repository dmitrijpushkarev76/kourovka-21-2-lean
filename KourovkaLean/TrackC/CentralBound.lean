import KourovkaLean.TrackC.Heisenberg

/-!
# Vol. II, Part VII, VII.3: extensions of a central group by a nondegenerate commutator form

Source, line 1303: "the commutator induces a nondegenerate alternating F_Q-form E/Z x E/Z -> Z.
Every irreducible representation over a nontrivial character of Z has degree Q^{l-1}". Here only the
lower bound, by `|E/Z| ≤ degree ^ 2`: the images of representatives of `E/Z` are eigenvectors of the
conjugations by `E` with different characters. No polarization of the form is needed.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module

theorem mem_normalizer_of_conj {T : Type*} [Group T] [Finite T] (H : Subgroup T) (n : T)
    (h1 : ∀ x ∈ H, n⁻¹ * x * n ∈ H) : n ∈ normalizer (H : Set T) := by
  have h2 : H.map (MulAut.conj n⁻¹).toMonoidHom ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    change n⁻¹ * x * n⁻¹⁻¹ ∈ _
    rw [inv_inv]; exact h1 x hx
  have h3 : H.map (MulAut.conj n⁻¹).toMonoidHom = H :=
    eq_of_le_of_card_ge h2 (Subgroup.card_map_of_injective (MulAut.conj n⁻¹).injective).ge
  rw [mem_normalizer_iff'']
  refine fun x ↦ ⟨h1 x, fun hx ↦ ?_⟩
  have hx' : n⁻¹ * x * n ∈ (H : Set T) := hx
  rw [← h3] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  have h4 : n⁻¹ * y * n⁻¹⁻¹ = n⁻¹ * x * n := hxy
  rw [inv_inv] at h4
  have h5 : y = x := mul_left_cancel (mul_right_cancel h4)
  exact h5 ▸ hy

variable {T W C ι : Type} [Group T] [AddCommGroup W] [AddCommGroup C]

/-- The group of the elements `z c * s w`. -/
def extE (s : W → T) (z : Multiplicative C →* T) (κ : W → W → C)
    (hmul : ∀ w w', s w * s w' = z (.ofAdd (κ w w')) * s (w + w')) (hs0 : s 0 = 1)
    (hzs : ∀ c w, Commute (z c) (s w)) : Subgroup T where
  carrier := {g | ∃ c w, g = z c * s w}
  one_mem' := ⟨1, 0, by rw [hs0, map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨c, w, rfl⟩ ⟨c', w', rfl⟩
    refine ⟨c * c' * .ofAdd (κ w w'), w + w', ?_⟩
    rw [map_mul, map_mul, mul_assoc (z c * z c'), ← hmul, mul_assoc, ← mul_assoc (s w),
      ← (hzs c' w).eq, mul_assoc, mul_assoc]
  inv_mem' := by
    rintro _ ⟨c, w, rfl⟩
    refine ⟨c⁻¹ * (.ofAdd (κ w (-w)))⁻¹, -w, ?_⟩
    have h1 := hmul w (-w)
    rw [add_neg_cancel, hs0, mul_one] at h1
    rw [inv_eq_iff_mul_eq_one, map_mul, map_inv, map_inv, ← h1, (hzs c w).eq]
    have h2 : Commute (z c)⁻¹ (s w * s (-w)) := by
      rw [h1]; exact ((Commute.all c _).map z).inv_left
    have h3 : Commute (s w * s (-w)) (s w) := by rw [h1]; exact hzs _ _
    have h4 : s (-w) = (s w)⁻¹ * (s w * s (-w)) := by group
    have h5 : (z c)⁻¹ * (s w * s (-w))⁻¹ = (s w * s (-w))⁻¹ * (z c)⁻¹ := h2.inv_right.eq
    rw [h5]
    calc s w * z c * ((s w * s (-w))⁻¹ * (z c)⁻¹ * s (-w))
        = s w * (z c * ((z c)⁻¹ * (s w * s (-w))⁻¹)) * s (-w) := by rw [h5]; group
      _ = s w * (s w * s (-w))⁻¹ * s (-w) := by rw [mul_inv_cancel_left]
      _ = (s w * s (-w))⁻¹ * s w * s (-w) := by rw [h3.inv_left.eq]
      _ = 1 := by group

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
    (hm : ∀ χ : Multiplicative C →* F2barˣ, χ ≠ 1 →
      m ≤ (Set.range fun i ↦ fun c ↦ χ (.ofAdd (act i c))).ncard) :
    OrbitBound T p (g * m) := by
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
    let R : E → Matrix (Fin e) (Fin e) F2bar := fun x ↦ (ρ x : Matrix (Fin e) (Fin e) F2bar)
    have hRm : ∀ x y, R (x * y) = R x * R y := fun x y ↦ by simp [R]
    have hRi : ∀ x, R x * R x⁻¹ = 1 := fun x ↦ by rw [← hRm, mul_inv_cancel]; simp [R]
    haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    let c1 : C → F2bar := fun c ↦ (lam ⟨z (.ofAdd c), _, rfl⟩ : F2bar)
    have hc1 : ∀ c, R ⟨z (.ofAdd c), hzE _⟩ = c1 c • (1 : Matrix (Fin e) (Fin e) F2bar) := by
      intro c
      change (ρ _ : Matrix (Fin e) (Fin e) F2bar) = _
      rw [hρ ⟨z (.ofAdd c), _, rfl⟩ ⟨z (.ofAdd c), hzE _⟩ rfl, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal]
    have hc1m : ∀ c c', c1 (c + c') = c1 c * c1 c' := by
      intro c c'
      change ((lam _ : F2barˣ) : F2bar) = (lam _ : F2barˣ) * (lam _ : F2barˣ)
      rw [← Units.val_mul, ← map_mul]
      congr 2
      exact Subtype.ext (map_mul z _ _)
    have hc10 : ∀ c, c1 c ≠ 0 := fun c ↦ Units.ne_zero _
    let conj : W → End F2bar (Matrix (Fin e) (Fin e) F2bar) := fun y ↦
      (LinearMap.mulLeft F2bar (R ⟨s y, hsE y⟩)).comp
        (LinearMap.mulRight F2bar (R ⟨s y, hsE y⟩⁻¹))
    have hlin := linearIndependent_of_eigen (K := F2bar) (M := Matrix (Fin e) (Fin e) F2bar)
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
    haveI : Finite (z.range →* F2barˣ) := inferInstance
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
        (fun mu : z.range →* F2barˣ ↦ fun c : C ↦ mu ⟨z (.ofAdd c), _, rfl⟩) ''
          charOrbit z.range E lam := by
      rintro _ ⟨i, rfl⟩
      let mu : z.range →* F2barˣ := lam.comp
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

end Kourovka.Blueprint
