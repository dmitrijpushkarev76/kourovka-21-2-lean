import KourovkaLean.TrackC.Unitary

/-!
# Vol. II, Part VII, VII.3: the degree bound for a unitary group

Source, line 1303, for a form with an isotropic vector `u` and a complement `W` of `u` in `u^⊥`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module Matrix

set_option maxHeartbeats 1000000 in
/-- `|E/Z| = Q^{2m}` and the torus acts on `Z` by norms: the bound `Q^m (Q - 1)`. -/
theorem unitary_orbitBound {K n W T : Type} [Field K] [Finite K] [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module K W] [Finite W] [Group T] [Finite T] {p q m : ℕ} [CharP K p]
    (hK : Nat.card K = q ^ 2) {Q : Matrix n n K} {σ : K →+* K} {ε : K} {u : n → K}
    (hσq : ∀ t, σ t = t ^ q) (hσ : Function.Involutive σ) (hQ : (Q.map σ)ᵀ = ε • Q)
    (hε : ε * ε = 1) (hσε : σ ε = ε) (h2 : (2 : K) ≠ 0) (hq : 3 ≤ q) (hu : bf Q σ u u = 0)
    (hC : ∃ a ≠ (0 : K), a + ε * σ a = 0)
    (φ : Q.specialIsometryGroup σ →* T) (hφ : ∀ h, φ h = 1 → h ∈ center (Q.specialIsometryGroup σ))
    (j : W →ₗ[K] n → K) (huj : ∀ w, bf Q σ u (j w) = 0)
    (hnd : ∀ w, w ≠ 0 → ∃ y, bf Q σ (j y) (j w) ≠ 0) (hv : ∃ v, bf Q σ u v ≠ 0)
    (htor : ∀ t : Kˣ, ∃ g : Q.specialIsometryGroup σ,
      ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u = (t : K) • u ∧
      ∃ f : W → W, ∀ w, ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ (j w) = j (f w))
    (hW : Nat.card W = (q ^ 2) ^ m) : OrbitBound T p (q ^ m * (q - 1)) := by
  classical
  have hsw : ∀ x y, bf Q σ y x = ε * σ (bf Q σ x y) := bf_swap hσ hQ hε
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hv
    exact hv (by simp [bf])
  -- the elements of the group
  have hcw : ∀ w, -(ε * bf Q σ (j w) (j w)) / 2 + ε * σ (-(ε * bf Q σ (j w) (j w)) / 2) +
      ε * bf Q σ (j w) (j w) = 0 := by
    intro w
    have h1 := hsw (j w) (j w)
    rw [map_div₀, map_neg, map_mul, hσε, map_ofNat]
    have h3 : ε * σ (bf Q σ (j w) (j w)) = bf Q σ (j w) (j w) := h1.symm
    rw [h3]
    field_simp
    ring
  let S : W → Q.specialIsometryGroup σ := fun w ↦ sgl hσ hQ hu (j w) (huj w) _ (hcw w)
  have hzc : ∀ c : cenC σ ε, (c : K) + ε * σ c + ε * bf Q σ (0 : n → K) 0 = 0 := by
    intro c; rw [bf_zero_right, mul_zero, add_zero]; exact c.2
  let Z : cenC σ ε → Q.specialIsometryGroup σ := fun c ↦
    sgl hσ hQ hu 0 (bf_zero_right u) c (hzc c)
  have hZadd : ∀ c c', Z (c + c') = Z c * Z c' := by
    intro c c'
    have h1 := sgl_mul hσ hQ hu 0 0 (bf_zero_right u) (bf_zero_right u) c c' (hzc c) (hzc c')
      ((c + c' : cenC σ ε) : K) (by rw [add_zero]; exact bf_zero_right u)
      (by rw [add_zero]; exact hzc _) (by rw [bf_zero_right]; push_cast; ring)
    rw [h1]
    exact sgl_congr hσ hQ hu (add_zero 0).symm rfl
  have hZ0 : Z 0 = 1 := by
    have h1 := hZadd 0 0
    rw [add_zero] at h1
    exact (mul_eq_left.1 h1.symm)
  let zz : Multiplicative (cenC σ ε) →* Q.specialIsometryGroup σ :=
    { toFun := fun c ↦ Z c.toAdd
      map_one' := hZ0
      map_mul' := fun c c' ↦ hZadd _ _ }
  have hκ : ∀ w w', ε * (bf Q σ (j w') (j w) - bf Q σ (j w) (j w')) / 2 ∈ cenC σ ε := by
    intro w w'
    change _ + ε * σ _ = 0
    rw [map_div₀, map_mul, map_sub, hσε, map_ofNat, hsw (j w) (j w'), map_mul, hσε, hσ]
    have h3 := hsw (j w') (j w)
    have h4 : ε * bf Q σ (j w) (j w') = σ (bf Q σ (j w') (j w)) := by
      rw [h3, ← mul_assoc, hε, one_mul]
    field_simp
    linear_combination (ε * bf Q σ (j w) (j w')) * hε
  let κ : W → W → cenC σ ε := fun w w' ↦ ⟨_, hκ w w'⟩
  have hSmul : ∀ w w', S w * S w' = Z (κ w w') * S (w + w') := by
    intro w w'
    have h5 : bf Q σ u (j w + j w') = 0 := by rw [bf_add_right, huj, huj, add_zero]
    have h6 : -(ε * bf Q σ (j w) (j w)) / 2 + -(ε * bf Q σ (j w') (j w')) / 2
        - ε * bf Q σ (j w) (j w') = (κ w w' : K) + -(ε * bf Q σ (j (w + w')) (j (w + w'))) / 2
        - ε * bf Q σ 0 (j (w + w')) := by
      have h7 : bf Q σ 0 (j (w + w')) = 0 := by simp [bf]
      rw [h7, map_add, bf_add_left, bf_add_right, bf_add_right]
      change _ = ε * (bf Q σ (j w') (j w) - bf Q σ (j w) (j w')) / 2 + _ - _
      field_simp
      ring
    have h8 := siegelTransvection_mul_siegelTransvection (Q := Q) (σ := σ) (ε := ε) hu
      (w₁ := j w) (w₂ := j w') (huj w') ((comp_dotProduct_mulVec_eq_zero_comm hσ hQ).1 (huj w))
      (-(ε * bf Q σ (j w) (j w)) / 2) (-(ε * bf Q σ (j w') (j w')) / 2)
    have h9 := siegelTransvection_mul_siegelTransvection (Q := Q) (σ := σ) (ε := ε) hu
      (w₁ := 0) (w₂ := j (w + w')) (huj (w + w')) (by simp) (κ w w' : K)
      (-(ε * bf Q σ (j (w + w')) (j (w + w'))) / 2)
    refine specialIsometryGroup_ext ?_
    refine h8.trans (Eq.trans ?_ h9.symm)
    rw [zero_add, map_add]
    rw [map_add] at h6
    congr 1
  have hS0 : S 0 = 1 := by
    rw [← hZ0]
    exact sgl_congr hσ hQ hu (map_zero j) (by rw [map_zero, bf_zero_right]; simp)
  have hZS : ∀ c w, Commute (Z c) (S w) := by
    intro c w
    have h8 := siegelTransvection_mul_siegelTransvection (Q := Q) (σ := σ) (ε := ε) hu
      (w₁ := 0) (w₂ := j w) (huj w) (by simp) (c : K) (-(ε * bf Q σ (j w) (j w)) / 2)
    have h9 := siegelTransvection_mul_siegelTransvection (Q := Q) (σ := σ) (ε := ε) hu
      (w₁ := j w) (w₂ := 0) (by simp) ((comp_dotProduct_mulVec_eq_zero_comm hσ hQ).1 (huj w))
      (-(ε * bf Q σ (j w) (j w)) / 2) (c : K)
    refine specialIsometryGroup_ext (h8.trans (Eq.trans ?_ h9.symm))
    rw [add_zero, zero_add]
    congr 1
    simp [add_comm]
  -- the torus
  choose g hg f hf using htor
  have hact : ∀ (t : Kˣ) (c : cenC σ ε), (t : K) * σ t * c ∈ cenC σ ε := fun t c ↦
    cenC_mul _ (by rw [map_mul, hσ, mul_comm]) c
  have hgZ : ∀ t c, g t * Z c * (g t)⁻¹ = Z ⟨_, hact t c⟩ := fun t c ↦
    sgl_conj hσ hQ hu (g t) t (hg t) 0 0 _ _ (by simp) _ _ _ _ (by
      change (t : K) * σ t * c = _; ring)
  have hgS : ∀ t w, g t * S w * (g t)⁻¹ = S (σ t • f t w) := by
    intro t w
    refine sgl_conj hσ hQ hu (g t) t (hg t) _ _ _ _ (by rw [hf, map_smul]) _ _ _ _ ?_
    have h1 : bf Q σ (j (f t w)) (j (f t w)) = bf Q σ (j w) (j w) := by
      rw [← hf]
      exact comp_mulVec_dotProduct_mulVec_mulVec (mem_specialIsometryGroup_iff.1 (g t).2) _ _
    rw [map_smul, bf_smul_left, bf_smul_right, h1, hσ]
    ring
  -- `t σ(t)` separates
  have hsep : ∀ t t' : Kˣ, (t : K) * σ t ≠ t' * σ t' → ∀ c : cenC σ ε, ∃ c' : cenC σ ε,
      (⟨_, hact t c'⟩ : cenC σ ε) = c + ⟨_, hact t' c'⟩ := by
    intro t t' h c
    have hr : (t : K) * σ t - t' * σ t' ≠ 0 := sub_ne_zero.2 h
    refine ⟨⟨_, cenC_mul (ε := ε) ((t : K) * σ t - t' * σ t')⁻¹ ?_ c⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, map_sub, map_mul, map_mul, hσ, hσ, mul_comm (σ _), mul_comm (σ _)]
    · change (t : K) * σ t * (_⁻¹ * (c : K)) = c + t' * σ t' * (_⁻¹ * (c : K))
      have h3 := mul_inv_cancel₀ hr
      linear_combination (c : K) * h3
  have hnorm := le_ncard_norm hK
  simp only [← hσq] at hnorm
  have hinjZ : ∀ c, φ (Z c) = 1 → c = 0 := by
    intro c hc
    by_contra hc0
    have h1 := mem_center_iff.1 (hφ _ hc)
    have h3 : ∀ t : Kˣ, (t : K) * σ t = 1 := by
      intro t
      have h4 := hgZ t c
      rw [h1 (g t), mul_inv_cancel_right] at h4
      obtain ⟨v, hv⟩ := hv
      have h5 : Q.siegelTransvection σ ε u 0 (c : K) *ᵥ v =
          Q.siegelTransvection σ ε u 0 ((t : K) * σ t * c) *ᵥ v :=
        congrArg (fun x : Q.specialIsometryGroup σ ↦
          ((x : SpecialLinearGroup n K) : Matrix n n K) *ᵥ v) h4
      rw [siegelTransvection_mulVec, siegelTransvection_mulVec] at h5
      have h6 : bf Q σ u v • (c : K) • u = bf Q σ u v • ((t : K) * σ t * c) • u := by
        simpa [bf] using h5
      have h7 := smul_right_injective _ hv h6
      have h8 := smul_left_injective K hu0 h7
      have h9 : (c : K) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
      exact mul_right_cancel₀ h9 (by rw [one_mul]; exact h8.symm)
    simp only [h3, Set.range_const, Set.ncard_singleton] at hnorm
    omega
  have hchar : ∀ {V : Type} [AddCommGroup V] [Module K V] (v : V), p • v = 0 := by
    intro V _ _ v
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  refine central_orbitBound (ι := Kˣ) (fun w ↦ φ (S w)) (φ.comp zz) κ
    (fun w w' ↦ ?_) (by simp only [hS0, map_one]) (fun c w ↦ (hZS _ _).map φ) (fun w ↦ ?_)
    (fun c ↦ ?_) (fun y w w' ↦ ?_) (fun w hw c ↦ ?_) (fun t ↦ φ (g t)⁻¹)
    (fun t c ↦ ⟨_, hact t c⟩) (fun t w ↦ σ t • f t w) (fun t c ↦ ?_) (fun t w ↦ ?_) ?_ (q ^ m)
    (q - 1) ?_ (fun χ hχ ↦ ?_)
  · rw [← map_mul, hSmul, map_mul]; rfl
  · rw [← map_pow]
    have h1 : ∀ k : ℕ, S w ^ k = S (k • w) := by
      intro k
      induction k with
      | zero => rw [pow_zero, zero_smul, hS0]
      | succ k ih =>
        have h3 : κ (k • w) w = 0 := by
          apply Subtype.ext
          change ε * (bf Q σ (j w) (j (k • w)) - bf Q σ (j (k • w)) (j w)) / 2 = 0
          rw [← Nat.cast_smul_eq_nsmul K, map_smul, bf_smul_left, bf_smul_right, map_natCast,
            sub_self, mul_zero, zero_div]
        rw [pow_succ, ih, hSmul, h3, hZ0, one_mul, succ_nsmul]
    rw [h1, hchar, hS0, map_one]
  · rw [← map_pow]
    have h1 : c ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      rw [toAdd_pow, AddSubgroup.coe_nsmul]
      exact hchar _
    rw [h1, map_one]
  · apply Subtype.ext
    change ε * _ / 2 - ε * _ / 2 = (ε * _ / 2 - ε * _ / 2) - (ε * _ / 2 - ε * _ / 2)
    have h1 : j (w - w') = j w + (-1 : K) • j w' := by rw [map_sub, neg_one_smul, sub_eq_add_neg]
    rw [h1, bf_add_left, bf_add_right, bf_smul_left, bf_smul_right, map_neg, map_one]
    ring
  · obtain ⟨y, hy⟩ := hnd w hw
    have hy' : σ (bf Q σ (j y) (j w)) ≠ 0 := (map_ne_zero σ).2 hy
    have hc : (c : K) + ε * σ c = 0 := c.2
    refine ⟨((c : K) / (2 * σ (bf Q σ (j y) (j w)))) • y, Subtype.ext ?_⟩
    change ε * _ / 2 - ε * _ / 2 = (c : K)
    rw [map_smul, bf_smul_left, bf_smul_right, hsw (j y) (j w), map_div₀, map_mul, map_ofNat, hσ]
    field_simp
    linear_combination (2 * (c : K)) * hε - 2 * hc
  · rw [map_inv, inv_inv]
    change φ (g t) * φ (Z c) * _ = φ (Z _)
    rw [← map_inv, ← map_mul, ← map_mul, hgZ]
    rfl
  · rw [map_inv, inv_inv, ← map_inv, ← map_mul, ← map_mul, hgS]
  · intro h
    obtain ⟨a, ha, ha'⟩ := hC
    have h0 : φ (Z ⟨a, ha'⟩) = 1 := by
      change (φ.comp zz) (.ofAdd ⟨a, ha'⟩) = 1
      rw [h]; rfl
    have h1 := hinjZ ⟨a, ha'⟩ h0
    exact ha (congrArg Subtype.val h1)
  · rw [hW, ← pow_mul, ← pow_mul, mul_comm]
  · refine hnorm.trans ?_
    have hF : ∀ t t' : Kˣ, (fun c : cenC σ ε ↦ χ (.ofAdd ⟨_, hact t c⟩)) =
        (fun c : cenC σ ε ↦ χ (.ofAdd ⟨_, hact t' c⟩)) → (t : K) * σ t = t' * σ t' := by
      intro t t' h
      by_contra hne
      apply hχ
      refine MonoidHom.ext fun c ↦ ?_
      obtain ⟨c', hc'⟩ := hsep t t' hne c.toAdd
      have h1 := congrFun h c'
      rw [hc', ofAdd_add, map_mul] at h1
      exact mul_eq_right.1 h1
    have hfac : ∃ e : (cenC σ ε → F2barˣ) → K, (fun t : Kˣ ↦ (t : K) * σ t) =
        e ∘ fun t : Kˣ ↦ fun c : cenC σ ε ↦ χ (.ofAdd ⟨_, hact t c⟩) :=
      (Function.factorsThrough_iff _).1 fun t t' h ↦ hF t t' h
    obtain ⟨e, he⟩ := hfac
    rw [he, Set.range_comp]
    exact Set.ncard_image_le (Set.toFinite _)

end Kourovka.Blueprint
