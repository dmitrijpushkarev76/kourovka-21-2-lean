import KourovkaLean.TrackF.LSGen
import KourovkaLean.TrackF.OrbitL
import KourovkaLean.TrackF.HeisL
import KourovkaLean.TrackC.TwistedA

/-!
# TEXT M, 3.3: `PSU_n(w)`, every `w`

The unipotent radical `E` of the stabilizer of an isotropic point; its elements may have order `p²`
for `p = 2`, so `LS_24` is used, not `central_orbitBound`. An element `t` with `t + σ t = 1` takes the
place of `1/2`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module Matrix
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem exists_trace_one {K : Type} [Field K] [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2)
    {σ : K →+* K} (hσq : ∀ t, σ t = t ^ q) (hσ : Function.Involutive σ) (hq : 2 ≤ q) :
    ∃ t : K, t + σ t = 1 := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨t, ht⟩ : ∃ t : K, t + σ t ≠ 0 := by
    by_contra hc
    push Not at hc
    let P : Polynomial K := Polynomial.X ^ q + Polynomial.X
    have hP : P.natDegree = q := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp <;> omega
    have hP0 : P ≠ 0 := by rintro h; rw [h] at hP; simp at hP; omega
    have h1 : (Finset.univ : Finset K).card ≤ P.roots.toFinset.card := by
      refine Finset.card_le_card fun x _ ↦ ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have := hc x
      rw [hσq] at this
      simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      rw [add_comm]; exact this
    have h2 := (h1.trans (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' P)
    rw [hP, Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at h2
    nlinarith
  have hs : σ (t + σ t) = t + σ t := by rw [map_add, hσ, add_comm]
  refine ⟨t / (t + σ t), ?_⟩
  rw [map_div₀, hs, ← add_div, div_self ht]

set_option maxHeartbeats 1000000 in
-- one long construction inside a unitary group
theorem unitary_orbitBound {K n W T : Type} [Field K] [Finite K] [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module K W] [Finite W] [Group T] [Finite T] {p q m : ℕ} [CharP K p]
    (hp : p.Prime) (hpl : p ≠ ℓ) (hK : Nat.card K = q ^ 2) {Q : Matrix n n K} {σ : K →+* K} {ε : K}
    {u : n → K} (hσq : ∀ t, σ t = t ^ q) (hσ : Function.Involutive σ) (hQ : (Q.map σ)ᵀ = ε • Q)
    (hε : ε * ε = 1) (hσε : σ ε = ε) (hq : 2 ≤ q) (hu : bf Q σ u u = 0)
    (hC : ∃ a ≠ (0 : K), a + ε * σ a = 0)
    (φ : Q.specialIsometryGroup σ →* T) (hφ : ∀ h, φ h = 1 → h ∈ center (Q.specialIsometryGroup σ))
    (j : W →ₗ[K] n → K) (huj : ∀ w, bf Q σ u (j w) = 0)
    (hnd : ∀ w, w ≠ 0 → ∃ y, bf Q σ (j y) (j w) ≠ 0)
    (hv : ∃ v, bf Q σ v v = 0 ∧ bf Q σ u v ≠ 0)
    (htor : ∀ t : Kˣ, ∃ g : Q.specialIsometryGroup σ,
      ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u = (t : K) • u ∧
      ∃ f : W → W, ∀ w, ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ (j w) = j (f w))
    (hW : Nat.card W = (q ^ 2) ^ m) : OrbitBoundL ℓ T p ((q - 1) * q ^ m) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_trace_one hK hσq hσ hq
  have hsw : ∀ x y, bf Q σ y x = ε * σ (bf Q σ x y) := bf_swap hσ hQ hε
  have hj0 : ∀ w, bf Q σ 0 (j w) = 0 := fun w ↦ by simp [bf]
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨v, -, hv⟩ := hv
    exact hv (by simp [bf])
  -- every `w` has a parameter `c`
  have hex : ∀ w, ∃ c, c + ε * σ c + ε * bf Q σ (j w) (j w) = 0 := by
    intro w
    have h1 := hsw (j w) (j w)
    set b := bf Q σ (j w) (j w)
    have h2 : σ (ε * b) = b := by rw [map_mul, hσε]; exact h1.symm
    refine ⟨-(τ * (ε * b)), ?_⟩
    rw [map_neg, map_mul, h2]
    have h3 : σ τ = 1 - τ := by rw [← hτ]; ring
    rw [h3]; ring
  -- the elements of `E`
  let P : W → K → Prop := fun w c ↦ c + ε * σ c + ε * bf Q σ (j w) (j w) = 0
  let S : ∀ w c, P w c → Q.specialIsometryGroup σ := fun w c hc ↦ sgl hσ hQ hu (j w) (huj w) c hc
  have hScongr : ∀ {w w' c c'} (hc : P w c) (hc' : P w' c'), w = w' → c = c' → S w c hc = S w' c' hc' := by
    intro w w' c c' hc hc' h1 h2; subst h1; subst h2; rfl
  have hSmul : ∀ {w w' c c'} (hc : P w c) (hc' : P w' c'), ∃ h,
      S w c hc * S w' c' hc' = S (w + w') (c + c' - ε * bf Q σ (j w) (j w')) h := by
    intro w w' c c' hc hc'
    have h0 : P (w + w') (c + c' - ε * bf Q σ (j w) (j w')) := by
      change _ + ε * σ _ + ε * bf Q σ (j (w + w')) (j (w + w')) = 0
      have hc1 : c + ε * σ c + ε * bf Q σ (j w) (j w) = 0 := hc
      have hc2 : c' + ε * σ c' + ε * bf Q σ (j w') (j w') = 0 := hc'
      rw [map_add j, bf_add_left, bf_add_right, bf_add_right, map_sub, map_add, map_mul, hσε,
        hsw (j w) (j w')]
      linear_combination hc1 + hc2
    refine ⟨h0, ?_⟩
    have h5 : bf Q σ u (j w + j w') = 0 := by rw [bf_add_right, huj, huj, add_zero]
    refine (sgl_mul hσ hQ hu (j w) (j w') (huj w) (huj w') c c' hc hc' _ h5
      (by rw [← map_add]; exact h0) rfl).trans ?_
    exact sgl_congr hσ hQ hu (map_add j w w').symm rfl
  have hP0 : P 0 0 := by
    change (0 : K) + ε * σ 0 + ε * bf Q σ (j 0) (j 0) = 0
    rw [map_zero j, bf_zero_right, map_zero]; ring
  have hS0 : S 0 0 hP0 = 1 := by
    obtain ⟨h, h1⟩ := hSmul hP0 hP0
    have h2 : S (0 + 0) (0 + 0 - ε * bf Q σ (j 0) (j 0)) h = S 0 0 hP0 :=
      hScongr _ _ (add_zero _) (by rw [map_zero, bf_zero_right]; simp)
    rw [h2] at h1
    exact mul_eq_left.1 h1
  have hSinv : ∀ {w c} (hc : P w c), ∃ c' hc', (S w c hc)⁻¹ = S (-w) c' hc' := by
    intro w c hc
    have hc1 : c + ε * σ c + ε * bf Q σ (j w) (j w) = 0 := hc
    have h1 : P (-w) (ε * σ c) := by
      change _ + ε * σ _ + ε * bf Q σ (j (-w)) (j (-w)) = 0
      have h2 : j (-w) = (-1 : K) • j w := by rw [map_neg, neg_one_smul]
      rw [h2, bf_smul_left, bf_smul_right, map_neg, map_one, map_mul, hσε, hσ]
      linear_combination hc1 + (c : K) * hε
    refine ⟨_, h1, ?_⟩
    obtain ⟨h, h2⟩ := hSmul hc h1
    rw [inv_eq_iff_mul_eq_one, h2, ← hS0]
    refine hScongr _ _ (add_neg_cancel w) ?_
    have h3 : j (-w) = (-1 : K) • j w := by rw [map_neg, neg_one_smul]
    rw [h3, bf_smul_right]; linear_combination hc1
  let E : Subgroup (Q.specialIsometryGroup σ) :=
    { carrier := {h | ∃ w c hc, h = S w c hc}
      one_mem' := ⟨0, 0, hP0, hS0.symm⟩
      mul_mem' := by
        rintro _ _ ⟨w, c, hc, rfl⟩ ⟨w', c', hc', rfl⟩
        obtain ⟨h, h1⟩ := hSmul hc hc'
        exact ⟨_, _, h, h1⟩
      inv_mem' := by
        rintro _ ⟨w, c, hc, rfl⟩
        obtain ⟨c', hc', h1⟩ := hSinv hc
        exact ⟨_, _, hc', h1⟩ }
  have hPz : ∀ c, c ∈ cenC σ ε ↔ P 0 c := by
    intro c
    change c + ε * σ c = 0 ↔ c + ε * σ c + ε * bf Q σ (j 0) (j 0) = 0
    rw [map_zero, bf_zero_right, mul_zero, add_zero]
  let Z : Multiplicative (cenC σ ε) →* Q.specialIsometryGroup σ :=
    { toFun := fun c ↦ S 0 (c.toAdd : cenC σ ε) ((hPz _).1 c.toAdd.2)
      map_one' := hS0
      map_mul' := fun c c' ↦ by
        obtain ⟨h, h1⟩ := hSmul ((hPz _).1 c.toAdd.2) ((hPz _).1 c'.toAdd.2)
        rw [h1]
        refine hScongr _ _ (add_zero 0).symm ?_
        rw [map_zero, bf_zero_right, mul_zero, sub_zero]; rfl }
  have hZE : Z.range ≤ E := by rintro _ ⟨c, rfl⟩; exact ⟨0, _, (hPz _).1 c.toAdd.2, rfl⟩
  -- commutators
  have hcom : ∀ {w w' c c'} (hc : P w c) (hc' : P w' c'),
      ∃ h : ε * (bf Q σ (j w') (j w) - bf Q σ (j w) (j w')) ∈ cenC σ ε,
        S w c hc * S w' c' hc' * (S w c hc)⁻¹ * (S w' c' hc')⁻¹ = Z (.ofAdd ⟨_, h⟩) := by
    intro w w' c c' hc hc'
    have h1 : ε * (bf Q σ (j w') (j w) - bf Q σ (j w) (j w')) ∈ cenC σ ε := by
      change _ + ε * σ _ = 0
      have h3 := hsw (j w') (j w)
      have h4 := hsw (j w) (j w')
      rw [map_mul, map_sub, hσε]
      linear_combination (ε : K) * h4 - ε * h3
    refine ⟨h1, ?_⟩
    obtain ⟨h2, e1⟩ := hSmul hc hc'
    obtain ⟨h3, e2⟩ := hSmul hc' hc
    obtain ⟨h4, e3⟩ := hSmul ((hPz _).1 h1) h3
    rw [mul_assoc, ← _root_.mul_inv_rev, mul_inv_eq_iff_eq_mul, e1, e2]
    refine Eq.trans ?_ e3.symm
    refine hScongr _ _ (by rw [zero_add, add_comm]) ?_
    rw [map_zero, hj0]; ring
  -- solving for a commutator
  have hsolve : ∀ w, w ≠ 0 → ∀ c0 : cenC σ ε, ∃ w', ε * (bf Q σ (j w') (j w) - bf Q σ (j w) (j w')) =
      c0 := by
    intro w hw c0
    obtain ⟨y, hy⟩ := hnd w hw
    have hc0 : (c0 : K) + ε * σ c0 = 0 := c0.2
    set b := bf Q σ (j y) (j w)
    -- `σ r * b = ε τ c0`
    refine ⟨σ (ε * τ * c0 / b) • y, ?_⟩
    rw [map_smul, hsw (σ _ • j y) (j w), bf_smul_left, hσ, div_mul_cancel₀ _ hy, map_mul, map_mul, hσε]
    have h3 : σ τ = 1 - τ := by rw [← hτ]; ring
    rw [h3]
    linear_combination (τ * c0 + (1 - τ) * (-ε * σ c0)) * hε - (1 - τ) * hc0
  -- the torus
  choose g hg f hf using htor
  have hact : ∀ (t : Kˣ) (c : cenC σ ε), (t : K) * σ t * c ∈ cenC σ ε := fun t c ↦
    cenC_mul _ (by rw [map_mul, hσ, mul_comm]) c
  have hgS : ∀ t {w c} (hc : P w c), ∃ h, g t * S w c hc * (g t)⁻¹ =
      S (σ t • f t w) ((t : K) * σ t * c) h := by
    intro t w c hc
    have h1 : bf Q σ (j (f t w)) (j (f t w)) = bf Q σ (j w) (j w) := by
      rw [← hf]
      exact comp_mulVec_dotProduct_mulVec_mulVec (mem_specialIsometryGroup_iff.1 (g t).2) _ _
    have hc1 : c + ε * σ c + ε * bf Q σ (j w) (j w) = 0 := hc
    have h2 : P (σ t • f t w) ((t : K) * σ t * c) := by
      change _ + ε * σ _ + ε * bf Q σ (j _) (j _) = 0
      rw [map_smul, bf_smul_left, bf_smul_right, h1, map_mul, map_mul, hσ]
      linear_combination ((t : K) * σ t) * hc1
    exact ⟨h2, sgl_conj hσ hQ hu (g t) t (hg t) _ _ _ _ (by rw [hf, map_smul]) _ _ _ _ (by ring)⟩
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
  -- `Z c` is central only for `c = 0`: compare with the opposite root element
  obtain ⟨a, ha0, ha⟩ := hC
  have hinjZ : ∀ c : cenC σ ε, φ (Z (.ofAdd c)) = 1 → c = 0 := by
    intro c hc
    by_contra hc0
    have h9 : (c : K) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
    obtain ⟨v, hvv, huv⟩ := hv
    let y : Q.specialIsometryGroup σ := sgl hσ hQ hvv 0 (bf_zero_right v) a
      (by rw [bf_zero_right, mul_zero, add_zero]; exact ha)
    have h1 := mem_center_iff.1 (hφ _ hc) y
    have hvu : bf Q σ v u ≠ 0 := by
      rw [hsw u v]
      exact mul_ne_zero (fun h ↦ by rw [h, zero_mul] at hε; exact zero_ne_one hε)
        ((map_ne_zero σ).2 huv)
    have h0l : ∀ x, bf Q σ 0 x = 0 := fun x ↦ by
      rw [← zero_smul K (0 : n → K), bf_smul_left, map_zero, zero_mul]
    have act1 : ∀ x, ((y : SpecialLinearGroup n K) : Matrix n n K) *ᵥ x = x + (a * bf Q σ v x) • v := by
      intro x
      change Q.siegelTransvection σ ε v 0 a *ᵥ x = _
      rw [siegelTransvection_mulVec]
      change x + bf Q σ v x • (0 + a • v) - (ε * bf Q σ 0 x) • v = _
      rw [h0l, mul_zero, zero_smul, sub_zero, zero_add, smul_smul, mul_comm]
    have act2 : ∀ x, ((Z (.ofAdd c) : SpecialLinearGroup n K) : Matrix n n K) *ᵥ x =
        x + ((c : K) * bf Q σ u x) • u := by
      intro x
      change Q.siegelTransvection σ ε u (j 0) (c : K) *ᵥ x = _
      rw [map_zero, siegelTransvection_mulVec]
      change x + bf Q σ u x • (0 + (c : K) • u) - (ε * bf Q σ 0 x) • u = _
      rw [h0l, mul_zero, zero_smul, sub_zero, zero_add, smul_smul, mul_comm]
    have h2 := congrArg (fun x : Q.specialIsometryGroup σ ↦
      ((x : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u) h1
    have h3 : ((y : SpecialLinearGroup n K) : Matrix n n K) *ᵥ
        (((Z (.ofAdd c) : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u) =
        ((Z (.ofAdd c) : SpecialLinearGroup n K) : Matrix n n K) *ᵥ
          (((y : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u) := by
      rw [mulVec_mulVec, mulVec_mulVec]; exact h2
    rw [act2 u, hu, mul_zero, zero_smul, add_zero, act1 u, act2, bf_add_right, hu, zero_add,
      bf_smul_right] at h3
    have h4 : ((c : K) * (a * bf Q σ v u * bf Q σ u v)) • u = 0 := by
      have := h3.symm; simpa using this
    exact (mul_ne_zero h9 (mul_ne_zero (mul_ne_zero ha0 hvu) huv))
      ((smul_eq_zero.1 h4).resolve_right hu0)
  -- an element of `E` in the kernel of `φ` is trivial
  have hker : ∀ {w c} (hc : P w c), φ (S w c hc) = 1 → w = 0 := by
    intro w c hc h
    by_contra hw
    obtain ⟨w', hw'⟩ := hsolve w hw ⟨a, ha⟩
    obtain ⟨c', hc'⟩ := hex w'
    obtain ⟨h1, h2⟩ := hcom hc hc'
    have h3 := mem_center_iff.1 (hφ _ h) (S w' c' hc')
    rw [← h3, mul_inv_cancel_right, mul_inv_cancel] at h2
    have h4 := hinjZ _ (by rw [← h2, map_one])
    exact ha0 (hw'.symm.trans (congrArg Subtype.val h4))
  have hcard : (q ^ m) ^ 2 ≤ ((Z.range).map φ).relIndex (E.map φ) := by
    choose cw hcw using hex
    let θ : W → E.map φ ⧸ ((Z.range).map φ).subgroupOf (E.map φ) := fun w ↦
      QuotientGroup.mk ⟨φ (S w (cw w) (hcw w)), ⟨_, ⟨w, _, hcw w, rfl⟩, rfl⟩⟩
    have hθ : Function.Injective θ := by
      intro w w' h
      have h1 := mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      obtain ⟨_, ⟨c, rfl⟩, h2⟩ := h1
      have h3 : φ (Z c) = (φ (S w (cw w) (hcw w)))⁻¹ * φ (S w' (cw w') (hcw w')) := h2
      obtain ⟨c1, hc1, e1⟩ := hSinv (hcw w)
      obtain ⟨h4, e2⟩ := hSmul hc1 (hcw w')
      have h5 : φ (Z c⁻¹ * S (-w + w') _ h4) = 1 := by
        rw [← e2, ← e1, map_mul, map_inv, map_inv, map_mul, map_inv, h3, inv_mul_cancel]
      obtain ⟨h6, e3⟩ := hSmul ((hPz _).1 (c⁻¹).toAdd.2) h4
      have h7 : 0 + (-w + w') = 0 := hker h6 (by rw [← e3]; exact h5)
      rw [zero_add, neg_add_eq_zero] at h7
      exact h7
    have h1 := Nat.card_le_card_of_injective θ hθ
    rw [hW] at h1
    calc (q ^ m) ^ 2 = (q ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := h1
  have hchar : ∀ {V : Type} [AddCommGroup V] [Module K V] (v : V), p • v = 0 := by
    intro V _ _ v
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  have hZp : ∀ c, Z c ^ p = 1 := by
    intro c
    have h1 : c ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      rw [toAdd_pow, AddSubgroup.coe_nsmul]
      exact hchar _
    rw [← map_pow, h1, map_one]
  have hEp : IsPGroup p (E.map φ) := by
    rintro ⟨_, _, ⟨w, c, hc, rfl⟩, rfl⟩
    refine ⟨2, Subtype.ext ?_⟩
    change (φ (S w c hc)) ^ p ^ 2 = 1
    have h1 : ∀ k : ℕ, ∃ c' hc', S w c hc ^ k = S (k • w) c' hc' := by
      intro k
      induction k with
      | zero => exact ⟨0, by rw [zero_smul]; exact hP0, by
          rw [pow_zero, ← hS0]; exact hScongr _ _ (zero_smul _ _).symm rfl⟩
      | succ k ih =>
        obtain ⟨c', hc', ih⟩ := ih
        obtain ⟨h, e⟩ := hSmul hc' hc
        exact ⟨_, by rw [succ_nsmul]; exact h, by
          rw [pow_succ, ih, e]; exact hScongr _ _ (succ_nsmul _ _).symm rfl⟩
    obtain ⟨c', hc', h2⟩ := h1 p
    have h3 : P 0 c' := by rw [hchar w] at hc'; exact hc'
    have h4 : S (p • w) c' hc' = Z (.ofAdd ⟨c', (hPz _).2 h3⟩) := hScongr hc' h3 (hchar w) rfl
    rw [← map_pow, pow_two, pow_mul, h2, h4, hZp, map_one]
  refine lS_24 ℓ T p (q - 1) (q ^ m) ((Z.range).map φ) (E.map φ) hp hpl hEp (map_mono hZE) ?_ ?_ ?_ ?_
    hcard ?_
  · intro h
    have h1 : φ (Z (.ofAdd ⟨a, ha⟩)) ∈ (Z.range).map φ := ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [h, mem_bot] at h1
    exact ha0 (congrArg Subtype.val (hinjZ _ h1))
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨w, c', hc', rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    obtain ⟨h1, h2⟩ := hcom ((hPz _).1 c.toAdd.2) hc'
    have h3 : (⟨_, h1⟩ : cenC σ ε) = 0 := by
      apply Subtype.ext
      change ε * (bf Q σ (j w) (j 0) - bf Q σ (j 0) (j w)) = 0
      rw [map_zero, bf_zero_right, hj0, sub_zero, mul_zero]
    rw [h3, ofAdd_zero, map_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  · rintro _ ⟨_, ⟨w, c, hc, rfl⟩, rfl⟩ _ ⟨_, ⟨w', c', hc', rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hcom hc hc'
    exact ⟨_, ⟨_, h2.symm⟩, by simp only [map_mul, map_inv]⟩
  · rintro _ ⟨_, ⟨w, c, hc, rfl⟩, rfl⟩ hx lam hl
    have hw : w ≠ 0 := by
      rintro rfl
      exact hx ⟨_, ⟨.ofAdd ⟨c, (hPz _).2 hc⟩, rfl⟩, rfl⟩
    obtain ⟨⟨_, _, ⟨c0, rfl⟩, rfl⟩, h0⟩ : ∃ r, lam r ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hl (MonoidHom.ext hc)
    obtain ⟨w', hw'⟩ := hsolve w hw c0.toAdd
    obtain ⟨c', hc'⟩ := hex w'
    obtain ⟨h1, h2⟩ := hcom hc hc'
    have h3 : φ (S w c hc) * φ (S w' c' hc') * (φ (S w c hc))⁻¹ * (φ (S w' c' hc'))⁻¹ = φ (Z c0) := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, h2]
      congr 2
      exact congrArg Multiplicative.ofAdd (Subtype.ext hw')
    refine ⟨φ (S w' c' hc'), ⟨_, ⟨w', c', hc', rfl⟩, rfl⟩, h3 ▸ ⟨_, ⟨c0, rfl⟩, rfl⟩, ?_⟩
    intro h
    apply h0
    rw [← h]
    exact congrArg lam (Subtype.ext h3.symm)
  · -- the orbits
    intro lam hl
    haveI : Finite (cenC σ ε) := inferInstance
    let ζ : cenC σ ε → (Z.range).map φ := fun c ↦ ⟨φ (Z (.ofAdd c)), ⟨_, ⟨_, rfl⟩, rfl⟩⟩
    have hζ : Function.Surjective ζ := by
      rintro ⟨_, _, ⟨c, rfl⟩, rfl⟩; exact ⟨c.toAdd, rfl⟩
    have hζadd : ∀ c c', ζ (c + c') = ζ c * ζ c' := fun c c' ↦ Subtype.ext (by
      change φ (Z (.ofAdd (c + c'))) = φ _ * φ _
      rw [ofAdd_add, map_mul, map_mul])
    have hgZ : ∀ t (c : cenC σ ε), g t * Z (.ofAdd c) * (g t)⁻¹ = Z (.ofAdd ⟨_, hact t c⟩) := by
      intro t c
      obtain ⟨h, e⟩ := hgS t ((hPz _).1 c.2)
      refine e.trans (hScongr h ((hPz _).1 (hact t c)) ?_ rfl)
      -- `f t 0 = 0`
      have h1 := hf t 0
      rw [map_zero, mulVec_zero] at h1
      by_contra h2
      obtain ⟨y, hy⟩ := hnd _ h2
      rw [map_smul, ← h1, smul_zero, bf_zero_right] at hy
      exact hy rfl
    have hZn : ∀ t, (φ (g t))⁻¹ ∈ normalizer (((Z.range).map φ : Subgroup T) : Set T) := by
      intro t
      refine mem_normalizer_of_conj _ _ ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [inv_inv, ← map_inv, ← map_mul, ← map_mul]
      exact ⟨_, ⟨_, (hgZ t c.toAdd).symm⟩, rfl⟩
    have hEn : ∀ t, (φ (g t))⁻¹ ∈ normalizer ((E.map φ : Subgroup T) : Set T) := by
      intro t
      refine mem_normalizer_of_conj _ _ ?_
      rintro _ ⟨_, ⟨w, c, hc, rfl⟩, rfl⟩
      obtain ⟨h, e⟩ := hgS t hc
      rw [inv_inv, ← map_inv, ← map_mul, ← map_mul, e]
      exact ⟨_, ⟨_, _, h, rfl⟩, rfl⟩
    haveI : Finite ((Z.range).map φ →* (Fbar ℓ)ˣ) := inferInstance
    let F : Kˣ → cenC σ ε → (Fbar ℓ)ˣ := fun t c ↦ lam (ζ ⟨_, hact t c⟩)
    have hF : ∀ t t', F t = F t' → (t : K) * σ t = t' * σ t' := by
      intro t t' h
      by_contra hne
      apply hl
      refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨c, rfl⟩ := hζ x
      obtain ⟨c', hc'⟩ := hsep t t' hne c
      have h1 : lam (ζ ⟨_, hact t c'⟩) = lam (ζ ⟨_, hact t' c'⟩) := congrFun h c'
      rw [hc', hζadd, map_mul] at h1
      exact mul_eq_right.1 h1
    obtain ⟨e, he⟩ : ∃ e : (cenC σ ε → (Fbar ℓ)ˣ) → K, (fun t : Kˣ ↦ (t : K) * σ t) = e ∘ F :=
      (Function.factorsThrough_iff _).1 fun t t' h ↦ hF t t' h
    have hsubs : Set.range F ⊆ (fun mu : (Z.range).map φ →* (Fbar ℓ)ˣ ↦ fun c ↦ mu (ζ c)) ''
        charOrbitL ℓ ((Z.range).map φ) (E.map φ) lam := by
      rintro _ ⟨t, rfl⟩
      have hcj : ∀ x : (Z.range).map φ, φ (g t) * x * (φ (g t))⁻¹ ∈ (Z.range).map φ := by
        intro x
        obtain ⟨c, rfl⟩ := hζ x
        change φ (g t) * φ (Z (.ofAdd c)) * _ ∈ _
        rw [← map_inv, ← map_mul, ← map_mul, hgZ]
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      let mu : (Z.range).map φ →* (Fbar ℓ)ˣ := lam.comp
        { toFun := fun x ↦ ⟨_, hcj x⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y ↦ Subtype.ext (by
            change φ (g t) * ((x : T) * y) * (φ (g t))⁻¹ = (φ (g t) * x * (φ (g t))⁻¹) *
              (φ (g t) * y * (φ (g t))⁻¹)
            group) }
      refine ⟨mu, ⟨(φ (g t))⁻¹, mem_inf.2 ⟨hEn t, hZn t⟩, fun x x' hx ↦ ?_⟩, ?_⟩
      · refine congrArg lam (Subtype.ext ?_)
        rw [hx, inv_inv]; rfl
      · funext c
        refine congrArg lam (Subtype.ext ?_)
        change φ (g t) * φ (Z (.ofAdd c)) * _ = φ (Z _)
        rw [← map_inv, ← map_mul, ← map_mul, hgZ]
    calc q - 1 ≤ (Set.range fun t : Kˣ ↦ (t : K) * σ t).ncard := hnorm
      _ = (e '' Set.range F).ncard := by rw [he, Set.range_comp]
      _ ≤ (Set.range F).ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ _ := (Set.ncard_le_ncard hsubs (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

theorem orbitBound_SU {K : Type} [Field K] {m : ℕ} [Finite K] {T : Type} [Group T] [Finite T] {p q : ℕ}
    [CharP K p] (hp : p.Prime) (hpl : p ≠ ℓ) (hm : 1 ≤ m) (hK : Nat.card K = q ^ 2) {σ : K →+* K}
    (hσq : ∀ t, σ t = t ^ q) (hσ : Function.Involutive σ)
    (hQ : ((qA K m).map σ)ᵀ = (-1 : K) ^ (m + 1) • qA K m) (hq : 2 ≤ q)
    (hC : ∃ a ≠ (0 : K), a + (-1) ^ (m + 1) * σ a = 0)
    (φ : (qA K m).specialIsometryGroup σ →* T)
    (hφ : ∀ h, φ h = 1 → h ∈ center ((qA K m).specialIsometryGroup σ)) :
    OrbitBoundL ℓ T p ((q - 1) * q ^ m) := by
  classical
  have hl0 : (Fin.last (m + 1)).rev = 0 := Fin.rev_last _
  refine unitary_orbitBound (n := Fin (m + 1 + 1)) (W := Fin m → K) (u := Pi.single 0 1) hp hpl hK hσq
    hσ hQ (by rw [← mul_pow]; simp) (by simp) hq ?_ hC φ hφ (midA K m) (fun w ↦ ?_)
    (fun w hw ↦ ?_) ⟨Pi.single (Fin.last _) 1, ?_, ?_⟩ (fun t ↦ ⟨torSU hσ t, ?_, ?_⟩) ?_
  · rw [bf_qA_single, Fin.rev_zero, Pi.single_eq_of_ne, mul_zero]
    simp [Fin.ext_iff]
  · rw [bf_qA_single, Fin.rev_zero, ← Fin.succ_last, midA_last, mul_zero]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    refine ⟨Pi.single k.rev 1, ?_⟩
    have h1 : (k.rev.castSucc.succ).rev = k.castSucc.succ := by
      rw [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, Fin.succ_castSucc]
    rw [midA_single, bf_qA_single, h1, midA_mid]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hk
  · rw [bf_qA_single, hl0, Pi.single_eq_of_ne, mul_zero]
    simp [Fin.ext_iff]
  · rw [bf_qA_single, Fin.rev_zero, Pi.single_eq_same]
    simp
  · change diagonal (torDiagA σ (t : K)) *ᵥ _ = _
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = 0
    · subst h; rw [torDiagA_zero hm]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  · refine ⟨fun w k ↦ torDiagA σ (t : K) k.castSucc.succ * w k, fun w ↦ ?_⟩
    change diagonal (torDiagA σ (t : K)) *ᵥ _ = _
    ext i
    rw [mulVec_diagonal]
    refine Fin.cases ?_ (fun i ↦ Fin.lastCases ?_ (fun i ↦ ?_) i) i
    · rw [midA_zero, midA_zero, mul_zero]
    · rw [midA_last, midA_last, mul_zero]
    · rw [midA_mid, midA_mid]
  · rw [Nat.card_fun, Nat.card_fin, hK]

theorem _root_.Kourovka.Blueprint.lS_twistedA : LS_twistedA := by
  rintro ℓ _ ⟨d, hv⟩ l q h hp
  dsimp only at h
  subst h
  have hl : 2 ≤ l := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hfin := ValidLieTypeIndex.finite ⟨.twistedA (m + 1) q, hv⟩
  obtain ⟨e⟩ : Nonempty (ValidLieTypeIndex.Group ⟨.twistedA (m + 1) q, hv⟩ ≃*
      (qA (GaloisField (TypeALieIndex.ofTwistedA (m + 1) q hv).val.characteristic
        ((TypeALieIndex.ofTwistedA (m + 1) q hv).val.fieldExponent * 2)) m).specialIsometryGroup
        (iterateFrobenius _ (TypeALieIndex.ofTwistedA (m + 1) q hv).val.characteristic
          (TypeALieIndex.ofTwistedA (m + 1) q hv).val.fieldExponent) ⧸ center _) := by
    refine fixedPointCandidate_congr
      ((ValidLieTypeIndex.steinberg_twistedA hv).trans (GraphTwistedIndex.steinberg_twistedA hv)) ?_
    exact quotient_center_congr
      (ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (m + 1))
      ⟨(TypeALieIndex.projectiveSpecialUnitaryEquivGroup (m + 1) q hv).symm⟩
  set d := (TypeALieIndex.ofTwistedA (m + 1) q hv).val with hd
  have hc : d.characteristic = q.p := by simp [d, ValidLieTypeIndex.characteristic]
  have hq : d.characteristic ^ d.fieldExponent = q.card := by
    simp [d, ValidLieTypeIndex.characteristic, ValidLieTypeIndex.fieldExponent, PrimePower.card_def]
  have h1 := orbitBound_SU (ℓ := ℓ) (p := d.characteristic) (q := q.card) (m := m)
    (by rw [hc]; exact q.prime_p) (by rw [hc]; exact hp) (by omega)
    (by rw [ValidLieTypeIndex.natCard_galoisField_mul_two, hq])
    (fun t ↦ by rw [iterateFrobenius_def, hq])
    ValidLieTypeIndex.involutive_iterateFrobenius_galoisField
    ValidLieTypeIndex.transpose_map_typeAGraphConjugator_galoisField q.isPrimePow_card.one_lt
    ValidLieTypeIndex.exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero
    (e.symm.toMonoidHom.comp (QuotientGroup.mk' _)) fun h hh ↦
      (QuotientGroup.eq_one_iff _).1 (e.symm.injective (hh.trans (map_one e.symm).symm))
  rw [hc] at h1
  exact h1

end Kourovka.Blueprint.TF
