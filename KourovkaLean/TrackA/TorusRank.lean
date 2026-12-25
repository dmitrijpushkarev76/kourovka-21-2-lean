import KourovkaLean.TrackA.TorusFrob
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characters of tori: the rank, and bounds for `|T^F|`
-/

namespace Kourovka.Blueprint

open Subgroup Allowed

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

/-! ### The bound for the determinant -/

theorem prod_bounds {ρ : ℝ} (hρ : 1 ≤ ρ) (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = ρ) :
    (ρ - 1) ^ Multiset.card s ≤ ‖(s.map fun z ↦ 1 - z).prod‖ ∧
      ‖(s.map fun z ↦ 1 - z).prod‖ ≤ (ρ + 1) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun z hz ↦ h z (Multiset.mem_cons_of_mem hz)
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ', pow_succ']
    have h3 : ρ - 1 ≤ ‖1 - a‖ := by
      have := norm_sub_norm_le a 1
      rw [ha, norm_one, norm_sub_rev] at this; exact this
    have h4 : ‖1 - a‖ ≤ ρ + 1 := by
      have := norm_sub_le (1 : ℂ) a
      rw [ha, norm_one] at this; linarith
    exact ⟨mul_le_mul h3 h1 (pow_nonneg (by linarith) _) (norm_nonneg _),
      mul_le_mul h4 h2 (norm_nonneg _) (by linarith)⟩

theorem det_bounds {r n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin r) (Fin r) ℤ) {q : ℕ}
    (hA : A ^ n = (q : ℤ) • 1) {ρ : ℝ} (hρ : 1 ≤ ρ) (hq : ρ ^ n = q) :
    (ρ - 1) ^ r ≤ ((A - 1).det.natAbs : ℝ) ∧ ((A - 1).det.natAbs : ℝ) ≤ (ρ + 1) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let B : Matrix (Fin r) (Fin r) ℂ := A.map (Int.castRingHom ℂ)
  have hB : B ^ n = algebraMap ℂ _ (q : ℂ) := by
    change ((Int.castRingHom ℂ).mapMatrix A) ^ n = _
    rw [← map_pow, hA]
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.algebraMap_matrix_apply, Matrix.natCast_apply]
    · simp [Matrix.algebraMap_matrix_apply, Matrix.natCast_apply, h]
  have hroot : ∀ z ∈ B.charpoly.roots, ‖z‖ = ρ := by
    intro z hz
    have h1 := spectrum.pow_mem_pow B n
      (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz))
    rw [hB, spectrum.scalar_eq] at h1
    have h2 : ‖z‖ ^ n = ρ ^ n := by
      rw [← norm_pow, Set.mem_singleton_iff.1 h1, hq]; simp
    exact (pow_left_inj₀ (norm_nonneg _) (by linarith) (by omega)).1 h2
  have hcard : Multiset.card B.charpoly.roots = r := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have h1 := (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic B)
  have h2 : B.charpoly.eval 1 = (B.charpoly.roots.map fun z ↦ 1 - z).prod := by
    conv_lhs => rw [h1]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have h3 : B.charpoly.eval 1 = (1 - B).det := by
    rw [Matrix.eval_charpoly]; simp
  have h4 : (((A - 1).det.natAbs : ℕ) : ℝ) = ‖(1 - B).det‖ := by
    have h5 : (((A - 1).det : ℤ) : ℂ) = (B - 1).det := by
      have := (Int.castRingHom ℂ).map_det (A - 1)
      rw [map_sub, map_one] at this
      exact this
    rw [← neg_sub B 1, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← h5, Nat.cast_natAbs, Complex.norm_intCast]
    push_cast; rfl
  rw [h4, ← h3, h2]
  have := prod_bounds hρ _ hroot
  rwa [hcard] at this

/-! ### Characters -/

/-- The entries of `g` and of `g⁻¹`. -/
noncomputable def ents (g : GL (Fin N) k) : (Fin N × Fin N) ⊕ (Fin N × Fin N) → k :=
  Sum.elim (fun ij ↦ (g : Matrix (Fin N) (Fin N) k) ij.1 ij.2)
    (fun ij ↦ ((g⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2)

theorem ents_inv (g : GL (Fin N) k) : ents g⁻¹ = ents g ∘ Sum.swap := by
  funext z; rcases z with z | z <;> simp [ents]

theorem isCharacter_iff {T : Subgroup (GL (Fin N) k)} {χ : T →* kˣ} :
    IsCharacter χ ↔ ∃ f, ∀ g : T, (χ g : k) = MvPolynomial.eval (ents (g : GL (Fin N) k)) f := Iff.rfl

/-- The character group `X(T)`. -/
def charSub (T : Subgroup (GL (Fin N) k)) : Subgroup (T →* kˣ) where
  carrier := {χ | IsCharacter χ}
  mul_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f * g, fun x ↦ by rw [map_mul, ← hf, ← hg]; rfl⟩
  one_mem' := ⟨1, fun x ↦ by rw [map_one]; rfl⟩
  inv_mem' := by
    rintro a ⟨f, hf⟩
    refine ⟨MvPolynomial.rename Sum.swap f, fun x ↦ ?_⟩
    have h1 : ((a⁻¹ x : kˣ) : k) = MvPolynomial.eval (ents ((x⁻¹ : T) : GL (Fin N) k)) f := by
      rw [MonoidHom.inv_apply, ← map_inv]; exact hf x⁻¹
    rw [h1, MvPolynomial.eval_rename, InvMemClass.coe_inv, ents_inv]; rfl

/-- Characters compose with conjugations. -/
theorem character_conj {T T' : Subgroup (GL (Fin N) k)} (θ : T' →* T) (c : GL (Fin N) k)
    (hθ : ∀ x, ((θ x : T) : GL (Fin N) k) = c⁻¹ * x * c) {χ : T →* kˣ} (hχ : IsCharacter χ) :
    IsCharacter (χ.comp θ) := by
  obtain ⟨f, hf⟩ := hχ
  refine ⟨MvPolynomial.bind₁ (Sum.elim (fun ij ↦ MvPolynomial.rename Sum.inl (conjPoly c ij))
    fun ij ↦ MvPolynomial.rename Sum.inr (conjPoly c ij)) f, fun x ↦ ?_⟩
  rw [eval_bind]
  refine (hf (θ x)).trans ?_
  congr 1
  congr 1
  funext z
  rcases z with ij | ij
  · change (((θ x : T) : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2 =
      MvPolynomial.eval (ents (x : GL (Fin N) k)) (MvPolynomial.rename Sum.inl (conjPoly c ij))
    rw [MvPolynomial.eval_rename, hθ]
    exact (eval_conjPoly c x ij).symm
  · change (((θ x : T) : GL (Fin N) k)⁻¹ : GL (Fin N) k).val ij.1 ij.2 =
      MvPolynomial.eval (ents (x : GL (Fin N) k)) (MvPolynomial.rename Sum.inr (conjPoly c ij))
    rw [MvPolynomial.eval_rename, hθ, show (c⁻¹ * (x : GL (Fin N) k) * c)⁻¹ =
      c⁻¹ * (x : GL (Fin N) k)⁻¹ * c by group]
    exact (eval_conjPoly c (x : GL (Fin N) k)⁻¹ ij).symm

/-- `X(T) ≅ ℤ^r`. -/
def IsRank (T : Subgroup (GL (Fin N) k)) (r : ℕ) : Prop :=
  Nonempty (Multiplicative (Fin r → ℤ) ≃* charSub T)

theorem IsRank.unique {T : Subgroup (GL (Fin N) k)} {r r' : ℕ} (h : IsRank T r) (h' : IsRank T r') :
    r = r' := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  let g := e.trans e'.symm
  let f : (Fin r → ℤ) ≃+ (Fin r' → ℤ) :=
    { toFun := fun c ↦ (g (Multiplicative.ofAdd c)).toAdd
      invFun := fun c ↦ (g.symm (Multiplicative.ofAdd c)).toAdd
      left_inv := fun c ↦ by simp
      right_inv := fun c ↦ by simp
      map_add' := fun a b ↦ by rw [ofAdd_add, map_mul, toAdd_mul] }
  have := card_eq_of_linearEquiv ℤ f.toIntLinearEquiv
  simpa using this

theorem IsRank.cj {T : Subgroup (GL (Fin N) k)} {r : ℕ} (h : IsRank T r) (c : GL (Fin N) k) :
    IsRank (cj c T) r := by
  obtain ⟨e⟩ := h
  have h1 : ∀ x : T, c * x * c⁻¹ ∈ Blueprint.cj c T := fun x ↦ mem_cj.2 (by simp [mul_assoc])
  let θ : Blueprint.cj c T ≃* T :=
    { toFun := fun x ↦ ⟨c⁻¹ * x * c, mem_cj.1 x.2⟩
      invFun := fun x ↦ ⟨c * x * c⁻¹, h1 x⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
  let g : charSub T ≃* charSub (Blueprint.cj c T) :=
    { toFun := fun χ ↦ ⟨χ.1.comp θ.toMonoidHom, character_conj θ.toMonoidHom c (fun _ ↦ rfl) χ.2⟩
      invFun := fun χ ↦ ⟨χ.1.comp θ.symm.toMonoidHom,
        character_conj θ.symm.toMonoidHom c⁻¹ (fun _ ↦ by rw [inv_inv]; rfl) χ.2⟩
      left_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ congrArg χ.1 (θ.apply_symm_apply x))
      right_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun x ↦ congrArg χ.1 (θ.symm_apply_apply x))
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨e.trans g⟩

/-- A polynomial with coefficients fixed by `x ↦ x^q` commutes with `x ↦ x^q`. -/
theorem eval_frob {σ : Type*} (f : MvPolynomial σ k) {m : ℕ}
    (hf : ∀ a ∈ f.support, f.coeff a ^ p ^ m = f.coeff a) (x : σ → k) :
    MvPolynomial.eval (fun i ↦ x i ^ p ^ m) f = MvPolynomial.eval x f ^ p ^ m := by
  rw [← iterateFrobenius_def, MvPolynomial.eval_eq, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [map_mul, map_prod, iterateFrobenius_def, hf a ha]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, iterateFrobenius_def]

/-- **The bounds** `(ρ - 1)^r ≤ |T^F| ≤ (ρ + 1)^r`, if `F^n` is the entrywise map `x ↦ x^(p^m)` and
`ρ^n = p^m`; `r` is the rank of `T`. -/
theorem torus_bounds (hTO : Ext_TorusOrder) {T : Subgroup (GL (Fin N) k)} (hT : IsTorusSub T)
    {F : T →* T} (hF : IsSteinberg p F) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hFn : ∀ t : T, ((⇑F)^[n] t : GL (Fin N) k) = frobGL m (t : GL (Fin N) k)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hρn : ρ ^ n = p ^ m) :
    ∃ r, IsRank T r ∧ (ρ - 1) ^ r ≤ (Nat.card (fixedPts F) : ℝ) ∧
      (Nat.card (fixedPts F) : ℝ) ≤ (ρ + 1) ^ r := by
  classical
  obtain ⟨r, χ, hχ, huniq, A, hA, hcard⟩ := hTO p N T F hT hF
  refine ⟨r, ?_, ?_⟩
  · -- the rank
    let g : Multiplicative (Fin r → ℤ) →* charSub T :=
      { toFun := fun c ↦ ∏ i, (⟨χ i, hχ i⟩ : charSub T) ^ (c.toAdd i)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [toAdd_mul, Pi.add_apply, zpow_add] }
    have hg : ∀ c t, ((g c : charSub T) : T →* kˣ) t = ∏ i, χ i t ^ (c.toAdd i) := by
      intro c t
      change ((charSub T).subtype (∏ i, (⟨χ i, hχ i⟩ : charSub T) ^ (c.toAdd i))) t = _
      rw [map_prod, MonoidHom.finsetProd_apply]
      rfl
    refine ⟨MulEquiv.ofBijective g ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩⟩
    · obtain ⟨c, -, hc⟩ := huniq (g a : charSub T) (g a).2
      have h1 := hc a.toAdd fun t ↦ hg a t
      have h2 := hc b.toAdd fun t ↦ by rw [hab]; exact hg b t
      exact Multiplicative.toAdd.injective (h1.trans h2.symm)
    · obtain ⟨c, hc, -⟩ := huniq ψ ψ.2
      exact ⟨Multiplicative.ofAdd c, Subtype.ext (MonoidHom.ext fun t ↦ by rw [hg, hc]; rfl)⟩
  · -- the iterates of `F` on characters
    have hit : ∀ a : ℕ, ∀ i t, χ i ((⇑F)^[a] t) = ∏ j, χ j t ^ (A ^ a) i j := by
      intro a
      induction a with
      | zero =>
        intro i t
        rw [pow_zero, Finset.prod_eq_single i (fun j _ hj ↦ by
          rw [Matrix.one_apply_ne (Ne.symm hj), zpow_zero]) (by simp), Matrix.one_apply_eq, zpow_one]
        rfl
      | succ a ih =>
        intro i t
        rw [Function.iterate_succ_apply, ih]
        simp_rw [hA, ← Finset.prod_zpow]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [← zpow_mul]
        rw [← Finset.prod_zpow_eq_zpow_sum]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm]
    choose f hf using hχ
    obtain ⟨a, ha, hfix⟩ := exists_frob_fix (p := p)
      (Finset.univ.biUnion fun i ↦ (f i).support.image fun s ↦ (f i).coeff s)
    have hco : ∀ i, ∀ s ∈ (f i).support, (f i).coeff s ^ p ^ (m * a) = (f i).coeff s := by
      intro i s hs
      rw [mul_comm]
      exact pow_iter (hfix _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨s, hs, rfl⟩⟩)) m
    have hFa : ∀ (b : ℕ) (t : T), ((⇑F)^[n * b] t : GL (Fin N) k) = frobGL (m * b) (t : GL (Fin N) k) := by
      intro b
      induction b with
      | zero => intro t; rw [mul_zero, mul_zero, frobGL_zero]; rfl
      | succ b ih =>
        intro t
        rw [Nat.mul_succ, Function.iterate_add_apply, ih, hFn, ← frobGL_add, Nat.mul_succ]
    have hpow : ∀ i t, χ i ((⇑F)^[n * a] t) = χ i t ^ p ^ (m * a) := by
      intro i t
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      refine (hf i _).trans ?_
      refine Eq.trans ?_ (congrArg (· ^ p ^ (m * a)) (hf i t).symm)
      rw [← eval_frob (f i) (hco i)]
      congr 1
      congr 1
      funext z
      rw [hFa]
      rcases z with z | z
      · rfl
      · change (((frobGL (m * a) (t : GL (Fin N) k))⁻¹ : GL (Fin N) k) :
          Matrix (Fin N) (Fin N) k) z.1 z.2 = _
        rw [← map_inv]; rfl
    have hAa : A ^ (n * a) = ((p ^ (m * a) : ℕ) : ℤ) • 1 := by
      ext i j
      have hψ : IsCharacter (χ i ^ p ^ (m * a)) := by
        exact (charSub T).pow_mem (show χ i ∈ charSub T from ⟨f i, hf i⟩) _
      obtain ⟨c, -, hc⟩ := huniq _ hψ
      have h1 := hc ((A ^ (n * a)) i) fun t ↦ by rw [← hit, hpow]; rfl
      have h2 := hc (Pi.single i ((p ^ (m * a) : ℕ) : ℤ)) fun t ↦ by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
          Pi.single_eq_same, zpow_natCast]; rfl
      rw [h1, ← h2, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hij), if_neg hij, smul_zero]
    rw [hcard]
    refine det_bounds (Nat.mul_pos hn ha) A hAa hρ ?_
    rw [pow_mul, hρn]; push_cast; rw [pow_mul]

end Kourovka.Blueprint
