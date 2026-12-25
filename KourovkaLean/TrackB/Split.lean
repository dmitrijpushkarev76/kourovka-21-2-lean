import KourovkaLean.TrackB.CentA
import KourovkaLean.TrackB.Flags

/-!
# Isometries of prime order: `V = [V,x] ⊥ C_V(x)`, and the centralizer on `[V,x]`
-/

namespace Kourovka.Blueprint.Quad

open Module Eigen Matrix

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

/-- `C_V(T)`. -/
def fixS (T : V ≃ₗ[F] V) : Submodule F V := LinearMap.ker (T.toLinearMap - LinearMap.id)

/-- `[V,T]`. -/
def comS (T : V ≃ₗ[F] V) : Submodule F V := LinearMap.range (T.toLinearMap - LinearMap.id)

theorem mem_fixS {T : V ≃ₗ[F] V} {v : V} : v ∈ fixS T ↔ T v = v := by
  simp [fixS, sub_eq_zero]

theorem mem_comS {T : V ≃ₗ[F] V} {v : V} : v ∈ comS T ↔ ∃ y, T y - y = v := by
  simp [comS]

theorem sum_pow_eq {T : V ≃ₗ[F] V} {v : V} (h : v ∈ comS T) {u : ℕ} (hT : T ^ u = 1) :
    ∑ i ∈ Finset.range u, (T ^ i) v = 0 := by
  obtain ⟨y, rfl⟩ := mem_comS.1 h
  have : ∀ i, (T ^ i) (T y - y) = (T ^ (i + 1)) y - (T ^ i) y := fun i ↦ by
    rw [map_sub, pow_succ]; rfl
  simp_rw [this]
  rw [Finset.sum_range_sub (fun i ↦ (T ^ i) y), hT]
  simp

theorem isCompl_fix_com [FiniteDimensional F V] {T : V ≃ₗ[F] V} {u : ℕ} (huF : (u : F) ≠ 0)
    (hT : T ^ u = 1) : IsCompl (comS T) (fixS T) := by
  have hd : Disjoint (comS T) (fixS T) := by
    rw [Submodule.disjoint_def]
    intro v h1 h2
    have h3 := sum_pow_eq h1 hT
    have h4 : ∀ i, (T ^ i) v = v := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, LinearEquiv.mul_apply, mem_fixS.1 h2, ih]
    simp_rw [h4] at h3
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul F] at h3
    exact (smul_eq_zero.1 h3).resolve_left huF
  refine ⟨hd, ?_⟩
  rw [codisjoint_iff]
  refine Submodule.eq_top_of_finrank_eq ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (comS T) (fixS T)
  rw [disjoint_iff.1 hd, finrank_bot, add_zero] at h1
  rw [h1]
  exact LinearMap.finrank_range_add_finrank_ker _

section Form

variable {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0) (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0)
  {T : V ≃ₗ[F] V} (hω : ∀ x y, ω (T x) (T y) = ω x y)

include hω in
theorem com_fix_orth {m w : V} (hm : m ∈ comS T) (hw : w ∈ fixS T) : ω m w = 0 := by
  obtain ⟨y, rfl⟩ := mem_comS.1 hm
  rw [map_sub, LinearMap.sub_apply]
  conv_lhs => enter [1]; rw [← mem_fixS.1 hw]
  rw [hω, sub_self]

include halt hω in
theorem fix_com_orth {m w : V} (hm : m ∈ comS T) (hw : w ∈ fixS T) : ω w m = 0 := by
  rw [alt_symm halt, com_fix_orth hω hm hw, neg_zero]

include halt hnd hω in
theorem nd_parts (hc : IsCompl (comS T) (fixS T)) :
    (∀ v : comS T, (∀ u, restr ω (comS T) u v = 0) → v = 0) ∧
      ∀ v : fixS T, (∀ u, restr ω (fixS T) u v = 0) → v = 0 := by
  constructor <;> intro v hv <;> refine Subtype.ext (hnd _ fun u ↦ ?_) <;>
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1
      (show u ∈ comS T ⊔ fixS T by rw [hc.sup_eq_top]; trivial) <;>
    rw [map_add, LinearMap.add_apply]
  · rw [fix_com_orth halt hω v.2 hw, add_zero]; exact hv ⟨m, hm⟩
  · rw [com_fix_orth hω hm v.2, zero_add]; exact hv ⟨w, hw⟩

end Form

/-- Restriction of a group action to an invariant subspace. -/
def resHom {Γ : Type*} [Group Γ] (ρ : Γ →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (h : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : Γ →* (W ≃ₗ[F] W) where
  toFun g :=
    { toFun := fun w ↦ ⟨ρ g w, h g w w.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (ρ g) _ _)
      map_smul' := fun a b ↦ Subtype.ext (map_smul (ρ g) _ _)
      invFun := fun w ↦ ⟨ρ g⁻¹ w, h _ w w.2⟩
      left_inv := fun w ↦ Subtype.ext (by
        change (ρ g⁻¹ * ρ g) (w : V) = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun w ↦ Subtype.ext (by
        change (ρ g * ρ g⁻¹) (w : V) = w
        rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
  map_one' := LinearEquiv.ext fun w ↦ Subtype.ext (by
    change ρ 1 (w : V) = w; rw [map_one]; rfl)
  map_mul' g g' := LinearEquiv.ext fun w ↦ Subtype.ext (by
    change ρ (g * g') (w : V) = ρ g (ρ g' w); rw [map_mul]; rfl)

theorem resHom_apply {Γ : Type*} [Group Γ] (ρ : Γ →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (h : ∀ g, ∀ w ∈ W, ρ g w ∈ W) (g : Γ) (w : W) : ((resHom ρ W h g w : W) : V) = ρ g w := rfl

theorem stable_parts {T g : V ≃ₗ[F] V} (h : Commute T g) :
    (∀ v ∈ comS T, g v ∈ comS T) ∧ ∀ v ∈ fixS T, g v ∈ fixS T := by
  have h1 : ∀ v, T (g v) = g (T v) := fun v ↦ LinearEquiv.congr_fun h.eq v
  constructor
  · intro v hv
    obtain ⟨y, rfl⟩ := mem_comS.1 hv
    exact mem_comS.2 ⟨g y, by rw [h1, map_sub]⟩
  · intro v hv
    rw [mem_fixS] at hv ⊢
    rw [h1, hv]

/-- `ord_u(q)` divides `dim [V,x]`. -/
theorem ord_dvd_finrank [Finite F] [FiniteDimensional F V] {T : V ≃ₗ[F] V} {u : ℕ} (hu : u.Prime)
    (huF : (u : F) ≠ 0) (hT : T ^ u = 1) (hc : IsCompl (comS T) (fixS T)) :
    orderOf (Nat.card F : ZMod u) ∣ finrank F (comS T) := by
  classical
  haveI : Finite V := Module.finite_of_finite F
  haveI := Fintype.ofFinite (comS T)
  haveI := Fact.mk hu
  let f : comS T → comS T := fun v ↦ ⟨T v, (stable_parts (Commute.refl T)).1 v v.2⟩
  have hf : ∀ (n : ℕ) v, ((f^[n] v : comS T) : V) = (T ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply, ih, pow_succ]; rfl
  have h2 : f^[u ^ 1] = id := funext fun v ↦ Subtype.ext (by rw [hf, pow_one, hT]; rfl)
  have h3 := Equiv.Perm.card_fixedPoints_modEq h2
  have h4 : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, Subtype.ext (map_zero T)⟩, fun v ↦ Subtype.ext (Subtype.ext ?_)⟩
    have h5 : T (v : comS T) = (v : comS T) := congrArg Subtype.val v.2
    exact Submodule.disjoint_def.1 hc.disjoint _ v.1.2 (mem_fixS.2 h5)
  rw [h4, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F)] at h3
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
  simpa using this

/-- `ord_u(q) = e`, `e* = lcm(2,e)`: the centralizer of `x` on `[V,x]` when this space has dimension
`e*`. -/
theorem char_on_com [Finite F] [CharP F 2] [FiniteDimensional F V] {ω : V →ₗ[F] V →ₗ[F] F}
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {Γ : Type} [Group Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (x : Γ)
    (hx : ∀ g, Commute x g) {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hxu : x ^ u = 1)
    (hfix : ∀ v, ρ x v = v → v = 0) {e : ℕ} (he : orderOf (Nat.card F : ZMod u) = e) (he0 : e ≠ 0)
    (hdim : finrank F V = Nat.lcm 2 e) :
    ∃ χ : Γ →* (AlgebraicClosure F)ˣ, (∀ g, χ g = 1 → ρ g = 1) ∧
      ∀ g, χ g ^ cycOrder (Nat.card F) e = 1 := by
  classical
  set q := Nat.card F with hq
  let K := AlgebraicClosure F
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hu2 : u ≠ 2 := by rintro rfl; exact huF (by exact_mod_cast CharTwo.two_eq_zero (R := F))
  have huK : (u : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact fun h ↦ huF ((map_eq_zero _).1 h)
  haveI := Fact.mk hu
  have hNpos : 0 < finrank F V := by
    rw [hdim]; exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero two_ne_zero he0)
  -- matrices
  set N := finrank F V with hN
  let b : Basis (Fin N) F V := finBasis F V
  let J : Matrix (Fin N) (Fin N) F := LinearMap.toMatrix₂ b b ω
  have hJv : ∀ v w : V, b.repr v ⬝ᵥ J *ᵥ b.repr w = ω v w := fun v w ↦
    (_root_.apply_eq_dotProduct_toMatrix₂_mulVec b b ω v w).symm
  have hsur : ∀ y : Fin N → F, ∃ v : V, (b.repr v : Fin N → F) = y := fun y ↦
    ⟨b.equivFun.symm y, b.equivFun.apply_symm_apply y⟩
  have hJ : IsUnit J.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨v, rfl⟩ := hsur y
    refine hy0 ?_
    rw [hnd v fun w ↦ by rw [← hJv, hy, dotProduct_zero]]
    simp
  let R : Γ → Matrix (Fin N) (Fin N) F := fun g ↦ LinearMap.toMatrix b b (ρ g).toLinearMap
  have hRv : ∀ g v, R g *ᵥ b.repr v = b.repr (ρ g v) := fun g v ↦ LinearMap.toMatrix_mulVec_repr b b _ v
  have hRJ : ∀ g, (R g)ᵀ * J * R g = J := by
    intro g
    ext p s
    have h1 := hJv (ρ g (b p)) (ρ g (b s))
    rw [← hRv, ← hRv, hω, ← hJv, b.repr_self, b.repr_self, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Finsupp.single_eq_pi_single, Finsupp.single_eq_pi_single] at h1
    simpa using h1
  have hdet : ∀ g, (R g).det = 1 := by
    intro g
    have h1 := congrArg Matrix.det (hRJ g)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    have h2 : (R g).det * (R g).det = 1 := mul_left_cancel₀ hJ.ne_zero (by linear_combination h1)
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact h
    · rw [h, CharTwo.neg_eq]
  let A : Γ →* Matrix.SpecialLinearGroup (Fin N) F :=
    { toFun := fun g ↦ ⟨R g, hdet g⟩
      map_one' := Subtype.ext (by
        change LinearMap.toMatrix b b (ρ 1).toLinearMap = 1
        rw [map_one]; exact LinearMap.toMatrix_one b)
      map_mul' := fun s t ↦ Subtype.ext (by
        change LinearMap.toMatrix b b (ρ (s * t)).toLinearMap = R s * R t
        rw [map_mul]; exact LinearMap.toMatrix_mul b _ _) }
  have hA1 : ∀ g, A g = 1 → ρ g = 1 := by
    intro g h
    have h1 : R g = 1 := congrArg Subtype.val h
    refine LinearEquiv.ext fun v ↦ b.repr.injective (DFunLike.coe_injective ?_)
    rw [← hRv, h1, Matrix.one_mulVec]; rfl
  -- the eigenvalues
  let f := toEnd F K N (A x)
  have hf : f ^ u = 1 := by
    change toEnd F K N (A x) ^ u = 1
    rw [← map_pow, ← map_pow, hxu, map_one, map_one]
  have hs := semisimple huK hf
  haveI : Nontrivial (Fin N → K) := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    infer_instance
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  have ha1 : a ≠ 1 := by
    rintro rfl
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have h1 : ((R x).map (algebraMap F K)) *ᵥ v = v := by
      have := Module.End.mem_eigenspace_iff.1 hv.1
      rwa [one_smul] at this
    have h2 : ((R x - 1).map (algebraMap F K)).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv.2, ?_⟩
      rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, h1]
      simp
    have h3 : (R x - 1).det = 0 := by
      have h4 := (algebraMap F K).map_det (R x - 1)
      rw [RingHom.mapMatrix_apply, h2] at h4
      exact (map_eq_zero _).1 h4
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h3
    obtain ⟨v', rfl⟩ := hsur y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hRv, sub_eq_zero] at hy
    refine hy0 ?_
    rw [hfix v' (b.repr.injective (DFunLike.coe_injective hy))]
    simp
  have hau : orderOf a = u := orderOf_eq_prime (Module.End.pow_eq_one_of_hasEigenvalue hf ha) ha1
  have ha0 : a ≠ 0 := by rintro rfl; rw [orderOf_zero] at hau; exact hu.ne_zero hau.symm
  -- the maps on joint eigenvalues
  obtain ⟨m, hm⟩ : ∃ m, q = 2 ^ m := by
    haveI := Fintype.ofFinite F
    obtain ⟨m, -, h⟩ := FiniteField.card F 2
    exact ⟨m, by rw [hq, Nat.card_eq_fintype_card, h]⟩
  have hσ : ∀ c : K, iterateFrobenius K 2 m c = c ^ q := fun c ↦ by rw [iterateFrobenius_def, hm]
  have hσF : ∀ c : F, iterateFrobenius K 2 m (algebraMap F K c) = algebraMap F K c := by
    intro c
    haveI := Fintype.ofFinite F
    rw [hσ, ← map_pow, hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have H1 : ∀ (i : ℕ) g c d, JE f (toEnd F K N (A g)) c d →
      JE f (toEnd F K N (A g)) (c ^ q ^ i) (d ^ q ^ i) := by
    intro i g
    induction i with
    | zero => intro c d h; simpa using h
    | succ i ih =>
      intro c d h
      have := je_SL hσF (A x) (A g) (ih c d h)
      rwa [hσ, hσ, ← pow_mul, ← pow_mul, ← pow_succ] at this
  have hpow1 : ∀ M : Matrix (Fin N) (Fin N) F, M.map (· ^ 1) = M := fun M ↦ by ext i j; simp
  have H2 : ∀ g c d, JE f (toEnd F K N (A g)) c d →
      JE f (toEnd F K N (A g)) c⁻¹ d⁻¹ := by
    intro g c d h
    have := je_SU (q := 1) (σ := RingHom.id K) (fun a ↦ by simp) hJ hs ((hx g).map A)
      (by rw [hpow1]; exact hRJ x) (by rw [hpow1]; exact hRJ g) h
    simpa using this
  have hroot : ∀ c, JE f (toEnd F K N (A 1)) c 1 → c ∈ f.charpoly.roots := by
    rintro c ⟨w, hw, hw1, -⟩
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hw1, hw⟩
  have hJ1 : JE f (toEnd F K N (A 1)) a 1 := by
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.1 hv.1, by simp⟩
  have hr1 : ∀ i : ℕ, a ^ q ^ i ∈ f.charpoly.roots := fun i ↦ hroot _ (by
    simpa using H1 i 1 a 1 hJ1)
  have hr2 : ∀ i : ℕ, (a ^ q ^ i)⁻¹ ∈ f.charpoly.roots := fun i ↦ hroot _ (by
    simpa using H2 1 _ _ (H1 i 1 a 1 hJ1))
  have hz : ∀ i j : ℕ, a ^ q ^ i = a ^ q ^ j ↔ (q : ZMod u) ^ i = (q : ZMod u) ^ j := by
    intro i j
    have := zpow_eq_iff hu.ne_zero hau ((q ^ i : ℕ) : ℤ) ((q ^ j : ℕ) : ℤ)
    rw [zpow_natCast, zpow_natCast] at this
    simpa using this
  have hz2 : ∀ i j : ℕ, a ^ q ^ i = (a ^ q ^ j)⁻¹ ↔ (q : ZMod u) ^ i = -(q : ZMod u) ^ j := by
    intro i j
    have := zpow_eq_iff hu.ne_zero hau ((q ^ i : ℕ) : ℤ) (-((q ^ j : ℕ) : ℤ))
    rw [zpow_natCast, _root_.zpow_neg, zpow_natCast] at this
    simpa using this
  have hinj : Set.InjOn (fun i : ℕ ↦ a ^ q ^ i) (Finset.range e : Set ℕ) := by
    intro i hi j hj h
    exact pow_injOn_Iio_orderOf (x := (q : ZMod u)) (by simpa [he] using hi)
      (by simpa [he] using hj) ((hz i j).1 h)
  have hqe : (q : ZMod u) ^ e = 1 := he ▸ pow_orderOf_eq_one _
  have hneg : (-1 : ZMod u) ≠ 1 := by
    haveI : Fact (2 < u) := ⟨by have := hu.two_le; omega⟩
    exact ZMod.neg_one_ne_one
  set S1 : Finset K := (Finset.range e).image fun i ↦ a ^ q ^ i with hS1
  set S2 : Finset K := (Finset.range e).image fun i ↦ (a ^ q ^ i)⁻¹ with hS2
  have hc1 : S1.card = e := by rw [hS1, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hc2 : S2.card = e := by
    rw [hS2, Finset.card_image_of_injOn fun i hi j hj h ↦ hinj hi hj (inv_injective h),
      Finset.card_range]
  have hcard : N ≤ (S1 ∪ S2).card := by
    rw [hdim]
    rcases Nat.even_or_odd e with h | h
    · rw [Nat.lcm_eq_right h.two_dvd, ← hc1]
      exact Finset.card_le_card Finset.subset_union_left
    · have h1 : Nat.lcm 2 e = 2 * e := (Nat.coprime_two_left.2 h).lcm_eq_mul
      rw [Finset.card_union_of_disjoint, hc1, hc2, h1, two_mul]
      rw [Finset.disjoint_left]
      intro c h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j, -, h3⟩ := Finset.mem_image.1 h2
      have h4 := congrArg (· ^ e) ((hz2 i j).1 h3.symm)
      simp only [← pow_mul, h.neg_pow] at h4
      rw [mul_comm i, mul_comm j, pow_mul, pow_mul, hqe, one_pow, one_pow] at h4
      exact hneg h4.symm
  have hSle : (S1 ∪ S2).val ≤ f.charpoly.roots := by
    rw [Multiset.le_iff_subset (S1 ∪ S2).nodup]
    intro r hr
    rcases Finset.mem_union.1 (show r ∈ S1 ∪ S2 from hr) with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hr1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hr2 i
  have hR : (S1 ∪ S2).val = f.charpoly.roots := by
    refine Multiset.eq_of_le_of_card_le hSle ?_
    rw [← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      Module.finrank_fin_fun]
    exact hcard
  obtain ⟨χ, h1, -, h3⟩ := diag ((toEnd F K N).comp A) hs (fun g ↦ ((hx g).map A).map _)
    (hR ▸ (S1 ∪ S2).nodup) (by rw [Module.finrank_fin_fun]; exact hNpos)
  have haR : a ∈ f.charpoly.roots := by simpa using hr1 0
  have hχ : ∀ g, JE f (toEnd F K N (A g)) a (χ a g) := fun g ↦ (h1 a haR g _).2 rfl
  have hv1 : ∀ g i, ((χ (a ^ q ^ i) g : Kˣ) : K) = (χ a g : K) ^ q ^ i := fun g i ↦
    ((h1 _ (hr1 i) g _).1 (H1 i g _ _ (hχ g))).symm
  have hv2 : ∀ g i, ((χ (a ^ q ^ i)⁻¹ g : Kˣ) : K) = ((χ a g : K) ^ q ^ i)⁻¹ := fun g i ↦
    ((h1 _ (hr2 i) g _).1 (H2 g _ _ (H1 i g _ _ (hχ g)))).symm
  refine ⟨χ a, fun g hg ↦ hA1 g (toEnd_injective ((h3 g fun r hr ↦ ?_).trans (map_one _).symm)),
    fun g ↦ Units.ext ?_⟩
  · rw [← hR] at hr
    rcases Finset.mem_union.1 (show r ∈ S1 ∪ S2 from hr) with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Units.ext (by rw [hv1, hg]; simp)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Units.ext (by rw [hv2, hg]; simp)
  · rw [Units.val_pow_eq_pow_val, Units.val_one, cycOrder]
    have hc0 : (χ a g : K) ≠ 0 := (χ a g).ne_zero
    split_ifs with h
    · rw [Nat.lcm_eq_right h.two_dvd]
      obtain ⟨t, ht⟩ := h
      have ht2 : e / 2 = t := by omega
      have h4 : (q : ZMod u) ^ t = -1 := by
        have h5 : (q : ZMod u) ^ t * (q : ZMod u) ^ t = 1 := by rw [← pow_add, ← ht, hqe]
        rcases mul_self_eq_one_iff.1 h5 with h6 | h6
        · have := Nat.le_of_dvd (by omega) (he ▸ orderOf_dvd_of_pow_eq_one h6)
          omega
        · exact h6
      have h5 : a ^ q ^ t = (a ^ q ^ 0)⁻¹ := (hz2 t 0).2 (by rw [h4, pow_zero])
      have h6 := hv1 g t
      rw [h5, hv2, pow_zero, pow_one] at h6
      rw [ht2, pow_succ, ← h6, inv_mul_cancel₀ hc0]
    · have h' := Nat.not_even_iff_odd.1 h
      rw [(Nat.coprime_two_left.2 h').lcm_eq_mul, Nat.mul_div_cancel_left _ two_pos]
      have h5 : a ^ q ^ e = a ^ q ^ 0 := (hz e 0).2 (by rw [hqe, pow_zero])
      have h6 := hv1 g e
      rw [h5, hv1, pow_zero, pow_one] at h6
      have h7 : 0 < q ^ e := pow_pos Nat.card_pos _
      refine mul_right_cancel₀ hc0 ?_
      rw [← pow_succ, Nat.sub_add_cancel h7, ← h6, one_mul]

end Kourovka.Blueprint.Quad
