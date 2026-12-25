import KourovkaLean.Blueprint.PartIIIA
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Eigenvalues of an isometry of prime order over a finite field

`a` is a matrix over `F`, `|F| = q`, with `aᵀ J a = J` and `a^u = 1`. Over an algebraically closed
field `K ⊇ F` the multiplicities of its eigenvalues are invariant under `μ ↦ μ^q` and `μ ↦ μ⁻¹`.
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K] {ι : Type} [Fintype ι]
  [DecidableEq ι]

variable (K) in
/-- The matrix over the larger field. -/
def emb : Matrix ι ι F →+* Matrix ι ι K := (algebraMap F K).mapMatrix

omit [Finite F] in
theorem emb_inj : Function.Injective (emb K : Matrix ι ι F → Matrix ι ι K) :=
  Matrix.map_injective (algebraMap F K).injective

omit [Finite F] in
theorem emb_transpose (a : Matrix ι ι F) : emb K aᵀ = (emb K a)ᵀ := rfl

omit [Finite F] in
theorem emb_smul (c : F) (a : Matrix ι ι F) : emb K (c • a) = algebraMap F K c • emb K a := by
  ext i j; simp [emb]

/-- `x ↦ x^q`. -/
theorem exists_frob : ∃ σ : K →+* K, (∀ x, σ x = x ^ Nat.card F) ∧
    ∀ c : F, σ (algebraMap F K c) = algebraMap F K c := by
  haveI := Fintype.ofFinite F
  refine ⟨(FiniteField.frobeniusAlgHom F K : K →ₐ[F] K).toRingHom, fun x ↦ ?_, fun c ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · exact (FiniteField.frobeniusAlgHom F K).commutes c

/-- The multiplicity of the eigenvalue. -/
noncomputable def mlt (a : Matrix ι ι F) (μ : K) : ℕ := (emb K a).charpoly.rootMultiplicity μ

/-- The eigenspace. -/
def ES (a : Matrix ι ι F) (μ : K) : Submodule K (ι → K) := End.eigenspace (toLin' (emb K a)) μ

omit [Finite F] in
theorem mem_ES {a : Matrix ι ι F} {μ : K} {v : ι → K} : v ∈ ES a μ ↔ emb K a *ᵥ v = μ • v := by
  rw [ES, End.mem_eigenspace_iff, toLin'_apply]

theorem mlt_pow (a : Matrix ι ι F) (μ : K) : mlt a (μ ^ Nat.card F) = mlt a μ := by
  obtain ⟨σ, h1, h2⟩ := exists_frob (F := F) (K := K)
  rw [mlt, mlt, Polynomial.eq_rootMultiplicity_map σ.injective μ, h1, ← Matrix.charpoly_map]
  congr 2
  ext i j
  exact (h2 _).symm

omit [Finite F] in
/-- Different values have total multiplicity at most the degree. -/
theorem sum_mlt_le (a : Matrix ι ι F) {T : Type} [Fintype T] (g : T → K) (hg : Function.Injective g) :
    ∑ t, mlt a (g t) ≤ Fintype.card ι := by
  classical
  have h1 : ∑ t, mlt a (g t) = ∑ x ∈ Finset.univ.image g, (emb K a).charpoly.roots.count x := by
    rw [Finset.sum_image fun x _ y _ h ↦ hg h]
    exact Finset.sum_congr rfl fun t _ ↦ (Polynomial.count_roots _).symm
  have h2 : (emb K a).charpoly.roots.card ≤ Fintype.card ι := by
    refine (Polynomial.card_roots' _).trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim]
  rw [h1]
  refine le_trans ?_ h2
  rw [← Multiset.toFinset_sum_count_eq]
  refine (Finset.sum_le_sum_of_ne_zero fun x _ hx ↦ ?_)
  rw [Multiset.mem_toFinset]
  exact Multiset.count_ne_zero.1 hx

variable [IsAlgClosed K] {a : Matrix ι ι F} {u : ℕ}

omit [Finite F] in
theorem semisimple_of_pow_eq (hu : (u : F) ≠ 0) (ha : a ^ u = 1) :
    End.IsSemisimple (toLin' (emb K a)) := by
  have huK : (u : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact fun h ↦ hu ((algebraMap F K).injective (h.trans (map_zero _).symm))
  have hf : (toLin' (emb K a) : End K (ι → K)) ^ u = 1 := by
    rw [← Matrix.toLin'_pow, ← map_pow, ha, map_one, Matrix.toLin'_one]; rfl
  refine End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ u - Polynomial.C 1) ?_ (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hf, map_one, sub_self])
  exact ((Polynomial.separable_X_pow_sub_C (F := K) 1 huK one_ne_zero)).squarefree

omit [Finite F] in
theorem iSup_ES (hu : (u : F) ≠ 0) (ha : a ^ u = 1) : ⨆ μ : K, ES a μ = ⊤ :=
  (semisimple_of_pow_eq hu ha).iSup_eigenspace_eq_top

omit [Finite F] [IsAlgClosed K] in
theorem finrank_ES_of_ss (h : End.IsSemisimple (toLin' (emb K a))) (μ : K) :
    finrank K (ES a μ) = mlt a μ := by
  rw [ES, ← h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq]
  exact congrArg (Polynomial.rootMultiplicity μ) (Matrix.charpoly_mulVecLin (emb K a))

omit [Finite F] in
theorem finrank_ES (hu : (u : F) ≠ 0) (ha : a ^ u = 1) (μ : K) : finrank K (ES a μ) = mlt a μ :=
  finrank_ES_of_ss (semisimple_of_pow_eq hu ha) μ

omit [Finite F] [IsAlgClosed K] in
theorem finrank_ES_transpose (μ : K) : finrank K (ES aᵀ μ) = finrank K (ES a μ) := by
  have key : ∀ b : Matrix ι ι F, (emb K b - μ • 1).rank + finrank K (ES b μ) = Fintype.card ι := by
    intro b
    have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' (emb K b - μ • 1))
    have h2 := Matrix.rank_eq_finrank_range_toLin (emb K b - μ • 1) (Pi.basisFun K ι) (Pi.basisFun K ι)
    rw [Matrix.toLin_eq_toLin'] at h2
    rw [finrank_fintype_fun_eq_card, ← h2] at h1
    rw [← h1, ES, End.eigenspace_def, map_sub, map_smul, toLin'_one]
    rfl
  have h1 := key a
  have h2 := key aᵀ
  have h3 : emb K aᵀ - μ • 1 = (emb K a - μ • 1)ᵀ := by
    rw [transpose_sub, transpose_smul, transpose_one]; rfl
  rw [h3, rank_transpose] at h2
  omega

/-- The isometries of the form `J`. -/
def Iso (J b : Matrix ι ι F) : Prop := bᵀ * J * b = J

omit [Finite F] [IsAlgClosed K] in
theorem iso_pair {J b : Matrix ι ι F} (h : Iso J b) (v w : ι → K) :
    (emb K b *ᵥ v) ⬝ᵥ (emb K J *ᵥ (emb K b *ᵥ w)) = v ⬝ᵥ (emb K J *ᵥ w) := by
  have h1 := congrArg (emb K) h
  rw [map_mul, map_mul, emb_transpose] at h1
  conv_rhs => rw [← h1]
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, mul_assoc]

omit [Finite F] in
theorem mlt_inv {J : Matrix ι ι F} (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1)
    (hu0 : u ≠ 0) (hI : Iso J a) {μ : K} (hμ : μ ≠ 0) : mlt a μ⁻¹ = mlt a μ := by
  have key : ∀ ν : K, ν ≠ 0 → mlt a ν ≤ mlt a ν⁻¹ := by
    intro ν hν
    rw [← finrank_ES hu ha, ← finrank_ES hu ha, ← finrank_ES_transpose ν⁻¹]
    have hJ' : Function.Injective (toLin' (emb K J)) := by
      have h1 : IsUnit (emb K J).det := by
        have h2 : (emb K J).det = algebraMap F K J.det := (RingHom.map_det _ _).symm
        rw [h2]; exact hJ.map _
      exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 h1)
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hJ' (ES a ν))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    have h2 := congrArg (emb K) hI
    rw [map_mul, map_mul] at h2
    rw [mem_ES, toLin'_apply, mulVec_mulVec]
    have h3 : ((emb K aᵀ * emb K J) * emb K a) *ᵥ v = emb K J *ᵥ v := by rw [h2]
    rw [← mulVec_mulVec, mem_ES.1 hv, mulVec_smul] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ hν, one_smul]
  refine le_antisymm ?_ (key μ hμ)
  have := key μ⁻¹ (inv_ne_zero hμ)
  rwa [inv_inv] at this

/-! ## The group generated by `q` and `-1` modulo `u` -/

section Units

variable [hup : Fact u.Prime]

/-- `ζ^x`. -/
def zp (ζ : K) (x : ZMod u) : K := ζ ^ x.val

omit [IsAlgClosed K] hup in
theorem pow_mod {ζ : K} (hζ : ζ ^ u = 1) (n : ℕ) : ζ ^ (n % u) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n u, pow_add, pow_mul, hζ, one_pow, one_mul]

omit [IsAlgClosed K] in
theorem zp_mul {ζ : K} (hζ : ζ ^ u = 1) (x : ZMod u) (n : ℕ) : zp ζ ((n : ZMod u) * x) = zp ζ x ^ n := by
  rw [zp, zp, ← pow_mul, ← pow_mod hζ (x.val * n), ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod,
    mul_comm]

omit [IsAlgClosed K] in
theorem zp_neg {ζ : K} (hζ : ζ ^ u = 1) (x : ZMod u) : zp ζ (-x) = (zp ζ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [zp, zp, ← pow_add, ← pow_mod hζ, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]

omit [IsAlgClosed K] in
theorem zp_one (ζ : K) : zp ζ (1 : ZMod u) = ζ := by
  haveI := Fact.mk hup.out.one_lt
  rw [zp, ZMod.val_one, pow_one]

omit [IsAlgClosed K] in
theorem zp_inj {ζ : K} (hζ : ζ ^ u = 1) (h1 : ζ ≠ 1) : Function.Injective (zp (u := u) ζ) := by
  intro x y hxy
  have ho : orderOf ζ = u := orderOf_eq_prime hζ h1
  refine ZMod.val_injective u (pow_injOn_Iio_orderOf ?_ ?_ hxy)
  · rw [ho]; exact ZMod.val_lt x
  · rw [ho]; exact ZMod.val_lt y

omit [IsAlgClosed K] in
theorem exists_zp {ζ μ : K} (hζ : ζ ^ u = 1) (h1 : ζ ≠ 1) (hμ : μ ^ u = 1) : ∃ x : ZMod u, zp ζ x = μ := by
  have hp : IsPrimitiveRoot ζ u := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζ h1] at this
  obtain ⟨i, hi, rfl⟩ := hp.eq_pow_of_pow_eq_one hμ
  exact ⟨i, by rw [zp, ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

/-- `⟨q, -1⟩`. -/
def Hq (u : ℕ) [Fact u.Prime] (q : ℕ) (hq : (q : ZMod u) ≠ 0) : Subgroup (ZMod u)ˣ :=
  Subgroup.closure {Units.mk0 (q : ZMod u) hq, -1}

theorem lcm_dvd_card (hu2 : u ≠ 2) {q : ℕ} (hq : (q : ZMod u) ≠ 0) :
    Nat.lcm 2 (orderOf (q : ZMod u)) ∣ Nat.card (Hq u q hq) := by
  have h1 : Units.mk0 (q : ZMod u) hq ∈ Hq u q hq := Subgroup.subset_closure (by simp)
  have h2 : (-1 : (ZMod u)ˣ) ∈ Hq u q hq := Subgroup.subset_closure (by simp)
  refine Nat.lcm_dvd ?_ ?_
  · have h3 : orderOf (-1 : (ZMod u)ˣ) = 2 := by
      refine orderOf_eq_prime (by simp) fun h ↦ ?_
      haveI : Fact (2 < u) := ⟨lt_of_le_of_ne hup.out.two_le (Ne.symm hu2)⟩
      exact ZMod.neg_one_ne_one (congrArg Units.val h)
    rw [← h3]; exact Subgroup.orderOf_dvd_natCard _ h2
  · have h3 : orderOf (Units.mk0 (q : ZMod u) hq) = orderOf (q : ZMod u) := by
      rw [← orderOf_units]; rfl
    rw [← h3]; exact Subgroup.orderOf_dvd_natCard _ h1

theorem Hq_induction {q : ℕ} (hq : (q : ZMod u) ≠ 0) {P : (ZMod u)ˣ → Prop} (h1 : P 1)
    (h2 : ∀ x : (ZMod u)ˣ, P x → P (Units.mk0 (q : ZMod u) hq * x)) (h3 : ∀ x, P x → P (-x)) :
    ∀ x ∈ Hq u q hq, P x := by
  have hfin : ∀ x : (ZMod u)ˣ, x ∈ Submonoid.closure {Units.mk0 (q : ZMod u) hq, -1} → P x := by
    intro x hx
    induction hx using Submonoid.closure_induction_left with
    | one => exact h1
    | mul_left x hx y _ hy =>
      rcases hx with rfl | hx
      · exact h2 y hy
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [neg_one_mul]; exact h3 y hy
  intro x hx
  refine hfin x ?_
  rw [Hq, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hx
  exact hx

variable {J : Matrix ι ι F}

/-- The multiplicity is constant on the cosets. -/
theorem mlt_orbit (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1) (hI : Iso J a) {ζ : K}
    (hζ : ζ ^ u = 1) (hq : ((Nat.card F : ℕ) : ZMod u) ≠ 0) (k : (ZMod u)ˣ) :
    ∀ h ∈ Hq u (Nat.card F) hq, mlt a (zp ζ ((h * k : (ZMod u)ˣ) : ZMod u)) = mlt a (zp ζ (k : ZMod u)) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hup.out.ne_zero] at hζ; exact zero_ne_one hζ
  refine Hq_induction hq (by rw [one_mul]) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [mul_assoc, Units.val_mul, Units.val_mk0, zp_mul hζ, mlt_pow]; exact hx
  · rw [neg_mul, Units.val_neg, zp_neg hζ,
      mlt_inv (μ := zp ζ ((x * k : (ZMod u)ˣ) : ZMod u)) hJ hu ha hup.out.ne_zero hI (pow_ne_zero _ hζ0)]
    exact hx

/-- Two times the length of an orbit exceeds the dimension: then an eigenvalue `ζ ≠ 1` is simple,
and all eigenvalues `≠ 1` are in its orbit. -/
theorem simple_orbit (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1) (hI : Iso J a)
    (hu2 : u ≠ 2) {ζ : K} (hζ : ζ ^ u = 1) (h1 : ζ ≠ 1) (hm : mlt a ζ ≠ 0)
    (hq : ((Nat.card F : ℕ) : ZMod u) ≠ 0)
    (hD : Fintype.card ι < 2 * Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u))) :
    (∀ h ∈ Hq u (Nat.card F) hq, mlt a (zp ζ (h : ZMod u)) = 1) ∧
      ∀ μ : K, μ ^ u = 1 → μ ≠ 1 → mlt a μ ≠ 0 → ∃ h ∈ Hq u (Nat.card F) hq, μ = zp ζ (h : ZMod u) := by
  classical
  haveI : NeZero u := ⟨hup.out.ne_zero⟩
  set H := Hq u (Nat.card F) hq
  have hc : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos (lcm_dvd_card hu2 hq)
  have horb := fun k ↦ mlt_orbit hJ hu ha hI hζ hq k
  have hinj := zp_inj (u := u) hζ h1
  have h0 : ∀ h ∈ H, mlt a (zp ζ (h : ZMod u)) = mlt a ζ := by
    intro h hh
    have := horb 1 h hh
    rwa [mul_one, Units.val_one, zp_one] at this
  constructor
  · have h2 := sum_mlt_le (K := K) a (fun h : H ↦ zp ζ ((h : (ZMod u)ˣ) : ZMod u))
      fun x y h ↦ Subtype.ext (Units.ext (hinj h))
    rw [Finset.sum_congr rfl fun (h : H) _ ↦ h0 h h.2, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul] at h2
    intro h hh
    rw [h0 h hh]
    have h3 : Nat.card H * mlt a ζ < Nat.card H * 2 := by
      calc _ ≤ _ := h2
        _ < _ := hD
        _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hc
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  · intro μ hμ hμ1 hμm
    obtain ⟨x, rfl⟩ := exists_zp (u := u) hζ h1 hμ
    have hx : x ≠ 0 := by
      rintro rfl; apply hμ1; rw [zp, ZMod.val_zero, pow_zero]
    by_contra hcon
    push Not at hcon
    let k := Units.mk0 x hx
    have hk : k ∉ H := fun hk ↦ hcon k hk rfl
    have h2 := sum_mlt_le (K := K) a
      (fun t : H ⊕ H ↦ Sum.elim (fun h : H ↦ zp ζ ((h : (ZMod u)ˣ) : ZMod u))
        (fun h : H ↦ zp ζ (((h : (ZMod u)ˣ) * k : (ZMod u)ˣ) : ZMod u)) t) (by
        rintro (x | x) (y | y) h
        · exact congrArg Sum.inl (Subtype.ext (Units.ext (hinj h)))
        · exfalso; apply hk
          have h3 : (x : (ZMod u)ˣ) = y * k := Units.ext (hinj h)
          rw [← inv_mul_eq_iff_eq_mul.2 h3]
          exact H.mul_mem (H.inv_mem y.2) x.2
        · exfalso; apply hk
          have h3 : (y : (ZMod u)ˣ) = x * k := Units.ext (hinj h).symm
          rw [← inv_mul_eq_iff_eq_mul.2 h3]
          exact H.mul_mem (H.inv_mem x.2) y.2
        · have h3 : (x : (ZMod u)ˣ) * k = y * k := Units.ext (hinj h)
          exact congrArg Sum.inr (Subtype.ext (mul_right_cancel h3)))
    rw [Fintype.sum_sum_type] at h2
    simp only [Sum.elim_inl, Sum.elim_inr] at h2
    have h4 : Nat.card H ≤ ∑ h : H, mlt a (zp ζ ((h : (ZMod u)ˣ) : ZMod u)) := by
      rw [Finset.sum_congr rfl fun (h : H) _ ↦ h0 h h.2, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)
    have h5 : Nat.card H ≤ ∑ h : H, mlt a (zp ζ (((h : (ZMod u)ˣ) * k : (ZMod u)ˣ) : ZMod u)) := by
      rw [Finset.sum_congr rfl fun (h : H) _ ↦ horb k h h.2, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hμm)
    omega

end Units

end Kourovka.Blueprint.TrackE
