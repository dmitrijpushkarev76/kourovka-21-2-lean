import KourovkaLean.TrackD.Torus3
import KourovkaLean.TrackD.PSLGrp
import KourovkaLean.TrackD.QNum

/-!
# The cyclic subgroup of order `c` in `PSL_3(q)`, `PSU_3(q)` (for Part T1, Lemma 2)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix Polynomial
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- In a field, the three roots `a, a^q, a^{q²}` of a cubic. -/
theorem roots_three {F E : Type} [Field F] [Field E] [Algebra F E] {χ : F[X]} (hχ : χ.Monic)
    (hd : χ.natDegree = 3) {a : E} {t q k : ℕ} (ht : t.Prime) (ho : orderOf a = t)
    (hq : orderOf ((q : ℕ) : ZMod t) = 3) (r0 : eval₂ (algebraMap F E) a χ = 0)
    (r1 : eval₂ (algebraMap F E) (a ^ q) χ = 0) (r2 : eval₂ (algebraMap F E) (a ^ q ^ 2) χ = 0)
    (rk : eval₂ (algebraMap F E) (a ^ k) χ = 0) : ∃ i < 3, a ^ k = a ^ q ^ i := by
  classical
  haveI := Fact.mk ht
  have h0 : a ≠ 0 := by
    rintro rfl; rw [orderOf_zero] at ho; exact ht.ne_zero ho.symm
  have hinj : ∀ m n : ℕ, a ^ m = a ^ n → ((m : ℕ) : ZMod t) = n := fun m n h1 ↦ by
    have h2 : (Units.mk0 a h0) ^ m = (Units.mk0 a h0) ^ n := Units.ext (by simpa using h1)
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, Units.val_mk0, ho] at h2
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  set P := χ.map (algebraMap F E) with hP
  have hP0 : P ≠ 0 := (hχ.map _).ne_zero
  have hPd : P.natDegree = 3 := by rw [hP, natDegree_map, hd]
  have mem : ∀ b, eval₂ (algebraMap F E) b χ = 0 → b ∈ P.roots.toFinset := by
    intro b hb
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP, eval_map]; exact hb
  let R : Finset E := (Finset.range 3).image fun i ↦ a ^ q ^ i
  have hRc : R.card = 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have h1 := hinj _ _ hij
    push_cast at h1
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact pow_injOn_Iio_orderOf (by rw [hq]; exact hi) (by rw [hq]; exact hj) h1
  have hRs : R ⊆ P.roots.toFinset := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_range] at hi
    interval_cases i
    · simpa using mem _ r0
    · simpa using mem _ r1
    · exact mem _ r2
  have hRe : R = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hRs ?_
    rw [hRc, ← hPd]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)
  have h3 := mem _ rk
  rw [← hRe] at h3
  obtain ⟨i, hi, h4⟩ := Finset.mem_image.1 h3
  exact ⟨i, Finset.mem_range.1 hi, h4.symm⟩

theorem root_of_eigen {F E : Type} [Field F] [Field E] [Algebra F E] {N : Matrix (Fin 3) (Fin 3) F}
    {χ : F[X]} {b : E} {v : Fin 3 → E} (hv : v ≠ 0) (h1 : (N.map (algebraMap F E)) *ᵥ v = b • v)
    (h2 : N.charpoly = χ) : eval₂ (algebraMap F E) b χ = 0 := by
  rw [← h2, ← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h1, sub_eq_zero, Matrix.scalar_apply]
  ext i; simp [Matrix.mulVec_diagonal]

/-- The image in `S = H/Z(H)` of a group of units of `E`. -/
theorem cyc_sub {S H F E : Type} [Group S] [Group H] [Finite H] [Field F] [Finite F] [Field E]
    [Finite E] (U : Subgroup Eˣ) (Φ : E →* Matrix (Fin 3) (Fin 3) F) (hΦ : Function.Injective Φ)
    (j : H →* SpecialLinearGroup (Fin 3) F) (hj : Function.Injective j) (e : S ≃* H ⧸ center H)
    (hU : ∀ u ∈ U, ∃ h : H, (j h : Matrix (Fin 3) (Fin 3) F) = Φ (u : E)) {δ : ℕ} (hδ0 : 0 < δ)
    (hcen : ∀ z ∈ center H, ∃ a : F, (j z : Matrix (Fin 3) (Fin 3) F) = algebraMap F _ a ∧ a ^ δ = 1)
    {x : S} {y : H} (hy : QuotientGroup.mk' (center H) y = e x) {r : E}
    (hr : Φ r = (j y : Matrix (Fin 3) (Fin 3) F)) :
    ∃ W : Subgroup S, IsCyclic W ∧ W ≤ centralizer {x} ∧ Nat.card U ≤ Nat.card W * δ := by
  have coe_mul : ∀ a b : H, ((j (a * b) : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      (j a : Matrix (Fin 3) (Fin 3) F) * (j b : Matrix (Fin 3) (Fin 3) F) := fun a b ↦ by
    rw [map_mul]; rfl
  have coe_one : ((j 1 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [map_one]; rfl
  have coe_inj : ∀ a b : H, (j a : Matrix (Fin 3) (Fin 3) F) = j b → a = b := fun a b h ↦
    hj (Subtype.ext h)
  let π := QuotientGroup.mk' (center H)
  have hker : ∀ z : H, π z = 1 → z ∈ center H := fun z h ↦ (QuotientGroup.eq_one_iff z).1 h
  choose L hL using fun u : U ↦ hU u u.2
  let l : U →* H :=
    { toFun := L
      map_one' := coe_inj _ _ (by rw [hL, coe_one]; simp)
      map_mul' := fun a b ↦ coe_inj _ _ (by rw [hL, coe_mul, hL, hL]; simp) }
  have hl : Function.Injective l := by
    intro a b hab
    have h1 := congrArg (fun h : H ↦ (j h : Matrix (Fin 3) (Fin 3) F)) hab
    change (j (L a) : Matrix (Fin 3) (Fin 3) F) = j (L b) at h1
    rw [hL, hL] at h1
    exact Subtype.ext (Units.ext (hΦ h1))
  let w : U →* S := (e.symm : H ⧸ center H →* S).comp (π.comp l)
  refine ⟨w.range, isCyclic_of_surjective w.rangeRestrict w.rangeRestrict_surjective, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [mem_centralizer_singleton_iff]
    have h1 : l u * y = y * l u := coe_inj _ _ (by
      rw [coe_mul, coe_mul]
      change (j (L u) : Matrix (Fin 3) (Fin 3) F) * j y = j y * (j (L u) : Matrix (Fin 3) (Fin 3) F)
      rw [hL]
      rw [← hr, ← map_mul, ← map_mul, mul_comm])
    refine e.injective ?_
    change e (e.symm (π (l u)) * x) = e (x * e.symm (π (l u)))
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, ← hy, ← map_mul, ← map_mul, h1]
  · have h1 : Nat.card w.ker * Nat.card w.range = Nat.card U := by
      rw [← Subgroup.index_ker]; exact Subgroup.card_mul_index _
    rw [← h1, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    -- the kernel embeds in the scalars `a` with `a^δ = 1`
    have h2 : ∀ u : w.ker, l u.1 ∈ center H := fun u ↦ hker _ (by
      have := MonoidHom.mem_ker.1 u.2
      change e.symm (π (l u.1)) = 1 at this
      rwa [MulEquiv.map_eq_one_iff] at this)
    choose a ha1 ha2 using fun u : w.ker ↦ hcen _ (h2 u)
    have h3 : ∀ u, a u ≠ 0 := fun u h0 ↦ by
      have := ha2 u; rw [h0, zero_pow hδ0.ne'] at this; exact zero_ne_one this
    let b : w.ker → (powMonoidHom δ : Fˣ →* Fˣ).ker := fun u ↦
      ⟨Units.mk0 (a u) (h3 u), by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; exact Units.ext (by simpa using ha2 u)⟩
    have hb : Function.Injective b := by
      intro u v huv
      have h4 : a u = a v := congrArg (fun z : (powMonoidHom δ : Fˣ →* Fˣ).ker ↦ ((z : Fˣ) : F)) huv
      refine Subtype.ext (hl (coe_inj _ _ ?_))
      rw [ha1 u, ha1 v, h4]
    refine (Nat.card_le_card_of_injective b hb).trans ?_
    rw [IsCyclic.card_powMonoidHom_ker]
    exact Nat.gcd_le_right _ hδ0

section
variable {F : Type} [Field F] [Finite F]

theorem frob_root (M : Matrix (Fin 3) (Fin 3) F) [Fact (Irreducible M.charpoly)] {b : EE M}
    (h : eval₂ (algebraMap F (EE M)) b M.charpoly = 0) :
    eval₂ (algebraMap F (EE M)) (b ^ Nat.card F) M.charpoly = 0 := by
  haveI := Fintype.ofFinite F
  have h1 := Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F (EE M)) b M.charpoly
  rw [aeval_def, aeval_def, h, map_zero, FiniteField.coe_frobeniusAlgHom] at h1
  rw [Nat.card_eq_fintype_card]; exact h1

/-- The powers of `M` that are conjugate to `M` are `M^{Q^i}`, `i < 3`. -/
theorem conj_powers {M : Matrix (Fin 3) (Fin 3) F} [Fact (Irreducible M.charpoly)] {t k : ℕ}
    (ht : t.Prime) (hF : orderOf ((Nat.card F : ℕ) : ZMod t) = 3) (hM : M ^ t = 1) (hM1 : M ≠ 1)
    (N : (Matrix (Fin 3) (Fin 3) F)ˣ)
    (h : (N : Matrix (Fin 3) (Fin 3) F) * M * ((N⁻¹ : (Matrix (Fin 3) (Fin 3) F)ˣ) :
      Matrix (Fin 3) (Fin 3) F) = M ^ k) :
    ∃ i < 3, M ^ k = M ^ Nat.card F ^ i := by
  haveI := Fact.mk ht
  have ha0 : eval₂ (algebraMap F (EE M)) (AdjoinRoot.root M.charpoly) M.charpoly = 0 :=
    AdjoinRoot.eval₂_root _
  have hat : (AdjoinRoot.root M.charpoly : EE M) ^ t = 1 := root_pow_eq_one ha0 hM
  have ha1 : (AdjoinRoot.root M.charpoly : EE M) ≠ 1 := by
    intro h1; refine hM1 ?_
    rw [← Phi_root M, h1, map_one]
  have r1 := frob_root M ha0
  have r2 := frob_root M r1
  rw [← pow_mul, ← pow_two] at r2
  -- `a^k` is a root
  have rk : eval₂ (algebraMap F (EE M)) ((AdjoinRoot.root M.charpoly : EE M) ^ k) M.charpoly = 0 := by
    obtain ⟨v, hv, h1⟩ := root_pow ha0 k
    have h2 : (M ^ k).charpoly = M.charpoly := by 
      rw [← h, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact root_of_eigen hv h1 h2
  obtain ⟨i, hi, h4⟩ := roots_three M.charpoly_monic (by simp) ht (orderOf_eq_prime hat ha1) hF ha0 r1 r2
    rk
  refine ⟨i, hi, ?_⟩
  have h5 := congrArg (Phi M) h4
  rw [map_pow, map_pow, Phi_root] at h5
  exact h5

end

theorem torus_gen {S H F : Type} [Group S] [Group H] [Finite H] [Field F] [Finite F]
    (j : H →* SpecialLinearGroup (Fin 3) F) (hj : Function.Injective j) (e : S ≃* H ⧸ center H)
    {p f : ℕ} (hp : p.Prime) (hf : f ≠ 0) {Q : ℤ}
    (hcase : (Q = (p ^ f : ℕ) ∧ Nat.card F = p ^ f ∧ ∀ g, ∃ h, j h = g) ∨
      (Q = -((p ^ f : ℕ) : ℤ) ∧ Nat.card F = (p ^ f) ^ 2 ∧ ∃ J : Matrix (Fin 3) (Fin 3) F,
        IsUnit J.det ∧ ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, j h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ p ^ f)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J))
    (hab : ∃ a b : S, a * b ≠ b * a) {t : ℕ} (ht : t.Prime) (ht3 : t ≠ 3)
    (hQ : orderOf (Q : ZMod t) = 3) {x : S} (hx : orderOf x = t) :
    (∀ z ∈ center H, z ^ 3 = 1) ∧ ∃ F₀ : ℕ, x ^ F₀ ^ 3 = x ∧
      (∀ g : S, (∃ k : ℕ, g * x * g⁻¹ = x ^ k) → ∃ i < 3, g * x * g⁻¹ = x ^ F₀ ^ i) ∧
      ∃ W : Subgroup S, IsCyclic W ∧ W ≤ centralizer {x} ∧
        (Q ^ 2 + Q + 1).natAbs ≤ Nat.card W * Nat.gcd 3 (Q - 1).natAbs := by
  classical
  haveI := Fact.mk hp
  haveI := Fact.mk ht
  have hq1 : 1 < p ^ f := Nat.one_lt_pow hf hp.one_lt
  haveI : CharP F p := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact charP_of_card hp h
    · exact charP_of_card (k := f * 2) hp (by rw [h, pow_mul])
  have hF : orderOf ((Nat.card F : ℕ) : ZMod t) = 3 := by
    rcases hcase with ⟨h1, h, -⟩ | ⟨h1, h, -⟩
    · rw [h, ← hQ, h1]; push_cast; rfl
    · have h2 : ((Nat.card F : ℕ) : ZMod t) = (Q : ZMod t) ^ 2 := by
        rw [h, h1]; push_cast; ring
      rw [h2, orderOf_pow' _ two_ne_zero, hQ]; norm_num
  set δ := Nat.gcd 3 (Q - 1).natAbs with hδ
  have hδ3 : δ ∣ 3 := Nat.gcd_dvd_left _ _
  have hδ0 : 0 < δ := Nat.pos_of_dvd_of_pos hδ3 (by norm_num)
  let π := QuotientGroup.mk' (center H)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have coe_mul : ∀ a b : H, ((j (a * b) : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      (j a : Matrix (Fin 3) (Fin 3) F) * (j b : Matrix (Fin 3) (Fin 3) F) := fun a b ↦ by
    rw [map_mul]; rfl
  have coe_pow : ∀ (a : H) (n : ℕ), ((j (a ^ n) : SpecialLinearGroup (Fin 3) F) :
      Matrix (Fin 3) (Fin 3) F) = (j a : Matrix (Fin 3) (Fin 3) F) ^ n := fun a n ↦ by
    rw [map_pow]; exact Matrix.SpecialLinearGroup.coe_pow (j a) n
  have coe_one : ((j 1 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [map_one]; rfl
  have coe_inj : ∀ a b : H, (j a : Matrix (Fin 3) (Fin 3) F) = j b → a = b := fun a b h ↦
    hj (Subtype.ext h)
  -- a lift of `x`
  obtain ⟨y, i, hy, hyi⟩ := lift_pow π ht hπ (x := e x) (k := 1) (by
    rw [pow_one, ← map_pow, ← hx, pow_orderOf_eq_one, map_one])
  set M : Matrix (Fin 3) (Fin 3) F := (j y : Matrix (Fin 3) (Fin 3) F) with hM
  have hMi : M ^ t ^ i = 1 := by rw [hM, ← coe_pow, hyi, coe_one]
  have hM1 : M ≠ 1 := by
    intro h
    have h1 : y = 1 := coe_inj _ _ (by rw [coe_one]; exact h)
    rw [h1, map_one] at hy
    have h2 : x = 1 := e.injective (by rw [← hy, map_one])
    rw [h2, orderOf_one] at hx; exact ht.ne_one hx.symm
  haveI : Fact (Irreducible M.charpoly) := ⟨irr_of_order ht hF hMi hM1⟩
  -- the centre is scalar
  have hcen : ∀ z ∈ center H, ∃ a : F, (j z : Matrix (Fin 3) (Fin 3) F) = algebraMap F _ a ∧
      a ^ δ = 1 := by
    intro z hz
    have hzc : ∀ h : H, Commute (j h : Matrix (Fin 3) (Fin 3) F) (j z) := fun h ↦ by
      rw [Commute, SemiconjBy, ← coe_mul, ← coe_mul, mem_center_iff.1 hz h]
    obtain ⟨e0, he0⟩ := Phi_surj M (hzc y).symm
    by_cases hs : ∃ a : F, e0 = algebraMap F _ a
    · obtain ⟨a, rfl⟩ := hs
      rw [AlgHom.commutes] at he0
      refine ⟨a, he0.symm, ?_⟩
      have hs1 : (algebraMap F (Matrix (Fin 3) (Fin 3) F) a) = a • 1 := Algebra.algebraMap_eq_smul_one a
      have h1 : a ^ 3 = 1 := by
        have h2 := (j z).2
        rw [← he0, hs1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h2
        exact h2
      have ha0 : a ≠ 0 := by rintro rfl; norm_num at h1
      rw [hδ, pow_gcd_eq_one]
      refine ⟨h1, ?_⟩
      rcases hcase with ⟨h3, h4, -⟩ | ⟨h3, h4, J, hJ, h5⟩
      · have h6 : (Q - 1).natAbs = Nat.card F - 1 := by rw [h3, h4]; omega
        rw [h6]
        haveI := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one a ha0
      · have h6 : (Q - 1).natAbs = p ^ f + 1 := by rw [h3]; omega
        have h7 := (h5 (j z)).1 ⟨z, rfl⟩
        rw [← he0, hs1] at h7
        have h8 : ((a • (1 : Matrix (Fin 3) (Fin 3) F)).map (· ^ p ^ f)).transpose =
            a ^ p ^ f • (1 : Matrix (Fin 3) (Fin 3) F) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.smul_apply]
          · have h9 : (p ^ f) ≠ 0 := by omega
            simp [Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), hp.ne_zero]
        rw [h8, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul] at h7
        have h9 := congrArg Matrix.det h7
        have h10 : (a ^ p ^ f * a - 1) • J = 0 := by rw [sub_smul, one_smul, h7, sub_self]
        have hJ0 : J ≠ 0 := by
          rintro rfl; rw [Matrix.det_zero] at hJ; exact not_isUnit_zero hJ
        rw [h6, pow_succ]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h10).resolve_right hJ0)
    · exfalso
      push Not at hs
      have hall : ∀ h : H, ∃ e1, Phi M e1 = (j h : Matrix (Fin 3) (Fin 3) F) := fun h ↦
        Phi_surj M (commute_of_nonscalar M hs (he0 ▸ hzc h))
      obtain ⟨a, b, hne⟩ := hab
      obtain ⟨a', ha'⟩ := hπ (e a)
      obtain ⟨b', hb'⟩ := hπ (e b)
      obtain ⟨e1, h1⟩ := hall a'
      obtain ⟨e2, h2⟩ := hall b'
      have h3 : a' * b' = b' * a' := coe_inj _ _ (by
        rw [coe_mul, coe_mul, ← h1, ← h2, ← map_mul, ← map_mul, mul_comm])
      refine hne (e.injective ?_)
      rw [map_mul, map_mul, ← ha', ← hb', ← map_mul, ← map_mul, h3]
  have hcen3 : ∀ z ∈ center H, z ^ 3 = 1 := by
    intro z hz
    obtain ⟨a, h1, h2⟩ := hcen z hz
    refine coe_inj _ _ ?_
    rw [coe_pow, coe_one, h1, ← map_pow]
    obtain ⟨m, hm⟩ := hδ3
    rw [hm, pow_mul, h2, one_pow, map_one]
  have ht3c : Nat.Coprime 3 t := (Nat.coprime_primes Nat.prime_three ht).2 ht3.symm
  have hz1 : ∀ z ∈ center H, ∀ n, z ^ t ^ n = 1 → z = 1 := by
    intro z hz n h1
    have h2 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hcen3 z hz)) (orderOf_dvd_of_pow_eq_one h1)
    rwa [ht3c.pow_right n, Nat.dvd_one, orderOf_eq_one_iff] at h2
  have hker : ∀ z : H, π z = 1 → z ∈ center H := fun z h ↦ (QuotientGroup.eq_one_iff z).1 h
  have hyt : y ^ t = 1 := by
    refine hz1 _ (hker _ ?_) i ?_
    · rw [map_pow, hy, ← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    · rw [← pow_mul, mul_comm, pow_mul, hyi, one_pow]
  have hMt : M ^ t = 1 := by rw [hM, ← coe_pow, hyt, coe_one]
  refine ⟨hcen3, Nat.card F, ?_, ?_, ?_⟩
  · -- `x^{Q³} = x`
    conv_rhs => rw [← pow_one x]
    refine pow_eq_pow_iff_modEq.2 ?_
    rw [hx, ← ZMod.natCast_eq_natCast_iff]
    push_cast; rw [← hF, pow_orderOf_eq_one]
  · rintro g ⟨k, hk⟩
    obtain ⟨h, hh⟩ := hπ (e g)
    have h1 : h * y * h⁻¹ = y ^ k := by
      have h2 : (h * y * h⁻¹) * (y ^ k)⁻¹ ∈ center H := by
        refine hker _ ?_
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, hh, hy, ← map_pow, ← map_inv, ← map_inv,
          ← map_mul, ← map_mul, ← map_mul, hk, mul_inv_cancel, map_one]
      set z := (h * y * h⁻¹) * (y ^ k)⁻¹ with hz
      have h3 : h * y * h⁻¹ = z * y ^ k := by rw [hz, inv_mul_cancel_right]
      have h4 : z ^ t = 1 := by
        have h5 : (h * y * h⁻¹) ^ t = 1 := by rw [conj_pow, hyt, mul_one, mul_inv_cancel]
        rw [h3, (show Commute z (y ^ k) from (mem_center_iff.1 h2 (y ^ k)).symm).mul_pow, ← pow_mul,
          mul_comm k, pow_mul, hyt, one_pow, mul_one] at h5
        exact h5
      rw [h3, hz1 z h2 1 (by rwa [pow_one]), one_mul]
    let N : (Matrix (Fin 3) (Fin 3) F)ˣ :=
      ⟨j h, j h⁻¹, by rw [← coe_mul, mul_inv_cancel, coe_one], by rw [← coe_mul, inv_mul_cancel, coe_one]⟩
    obtain ⟨i, hi, h2⟩ := conj_powers ht hF hMt hM1 N (k := k) (by
      change (j h : Matrix (Fin 3) (Fin 3) F) * M * (j h⁻¹ : Matrix (Fin 3) (Fin 3) F) = M ^ k
      rw [hM, ← coe_mul, ← coe_mul, h1, coe_pow])
    refine ⟨i, hi, ?_⟩
    have h3 : y ^ k = y ^ Nat.card F ^ i := coe_inj _ _ (by rw [coe_pow, coe_pow]; exact h2)
    rw [hk]
    refine e.injective ?_
    rw [map_pow, map_pow, ← hy, ← map_pow, ← map_pow, h3]
  · -- the cyclic subgroup
    obtain ⟨U, hU, hUc⟩ : ∃ U : Subgroup (EE M)ˣ,
        (∀ u ∈ U, ∃ h : H, (j h : Matrix (Fin 3) (Fin 3) F) = Phi M (u : EE M)) ∧
          (Q ^ 2 + Q + 1).natAbs ≤ Nat.card U := by
      have hdet : ∀ u ∈ (detE M).ker, (Phi M (u : EE M)).det = 1 := fun u hu ↦ by
        rw [← detE_val, MonoidHom.mem_ker.1 hu, Units.val_one]
      rcases hcase with ⟨h3, h4, h5⟩ | ⟨h3, h4, J, hJ, h5⟩
      · refine ⟨(detE M).ker, fun u hu ↦ ?_, ?_⟩
        · obtain ⟨h, hh⟩ := h5 ⟨Phi M (u : EE M), hdet u hu⟩
          exact ⟨h, by rw [hh]⟩
        · have h6 := card_det_one M
          rw [h4] at h6
          have h7 : (Q ^ 2 + Q + 1).natAbs = (p ^ f) ^ 2 + p ^ f + 1 := by
            rw [h3]; exact_mod_cast Int.natAbs_natCast ((p ^ f) ^ 2 + p ^ f + 1)
          rw [h7]
          have h8 : (p ^ f) ^ 3 - 1 = ((p ^ f) ^ 2 + p ^ f + 1) * (p ^ f - 1) := by
            obtain ⟨m, hm⟩ : ∃ m, p ^ f = m + 1 := ⟨p ^ f - 1, by omega⟩
            rw [hm, Nat.add_sub_cancel]
            refine Nat.sub_eq_of_eq_add ?_; ring
          rw [h8] at h6
          exact Nat.le_of_mul_le_mul_right h6 (by omega)
      · have hu : (M.map (· ^ p ^ f)).transpose * J * M = J := (h5 (j y)).1 ⟨y, rfl⟩
        have hu1 : M ^ ((p ^ f) ^ 3 + 1) = 1 := by
          have h6 : t ∣ (p ^ f) ^ 3 + 1 := by
            refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
            have h7 : (Q : ZMod t) ^ 3 = 1 := by rw [← hQ, pow_orderOf_eq_one]
            rw [h3] at h7; push_cast at h7 ⊢
            linear_combination -h7
          obtain ⟨m, hm⟩ := h6
          rw [hm, pow_mul, hMt, one_pow]
        refine ⟨(detE M).ker ⊓ (powMonoidHom ((p ^ f) ^ 3 + 1) : (EE M)ˣ →* (EE M)ˣ).ker,
          fun u hu' ↦ ?_, ?_⟩
        · have h6 : ((u : EE M)) ^ ((p ^ f) ^ 3 + 1) = 1 := by
            have := congrArg (Units.val) (MonoidHom.mem_ker.1 hu'.2); simpa using this
          obtain ⟨h, hh⟩ := (h5 ⟨Phi M (u : EE M), hdet u hu'.1⟩).2 (by
            change ((Phi M (u : EE M)).map (· ^ p ^ f)).transpose * J * Phi M (u : EE M) = J
            rw [adjoint_Phi M h4 hJ hu hu1, mul_assoc, ← map_mul, ← pow_succ, h6, map_one, mul_one])
          exact ⟨h, by rw [hh]⟩
        · have h6 := card_unitary M hf h4 hJ hu hu1
          have h7 : (Q ^ 2 + Q + 1).natAbs * (p ^ f + 1) = (p ^ f) ^ 3 + 1 := by
            have h8 : (((Q ^ 2 + Q + 1).natAbs * (p ^ f + 1) : ℕ) : ℤ) = (((p ^ f) ^ 3 + 1 : ℕ) : ℤ) := by
              rw [Nat.cast_mul, trinom_cast, h3]; push_cast; ring
            exact_mod_cast h8
          exact Nat.le_of_mul_le_mul_right (h7.le.trans h6) (by omega)
    obtain ⟨W, h1, h2, h3⟩ := cyc_sub U (Phi M : EE M →* Matrix (Fin 3) (Fin 3) F) (Phi_injective M) j
      hj e hU hδ0 hcen hy (Phi_root M)
    exact ⟨W, h1, h2, hUc.trans h3⟩

/-- The same for the groups of Part T1. -/
theorem t1_torus {d : ValidLieTypeIndex} (hd : InT1 d.val) (hab : ∃ a b : d.Group, a * b ≠ b * a)
    {t : ℕ} {x : d.Group} (ht : IsU1 d.val t) (hx : orderOf x = t) :
    ∃ F₀ : ℕ, x ^ F₀ ^ 3 = x ∧
      (∀ g : d.Group, (∃ k : ℕ, g * x * g⁻¹ = x ^ k) → ∃ i < 3, g * x * g⁻¹ = x ^ F₀ ^ i) ∧
      ∃ W : Subgroup d.Group, IsCyclic W ∧ W ≤ centralizer {x} ∧ t1C d.val ≤ Nat.card W := by
  obtain ⟨q, hq, h⟩ := hd.typeA
  have ht1 := ((t1_1 d.val hd).2.2.1 t ht).1
  have hto := ((isU1_iff h t).1 ht).2
  have key : ∀ W : ℕ, (ordBase d.val ^ 2 + ordBase d.val + 1).natAbs ≤
      W * Nat.gcd 3 (ordBase d.val - 1).natAbs → t1C d.val ≤ W := by
    intro W h1
    rw [← qc_mul] at h1
    rw [t1C_eq h]
    exact Nat.le_of_mul_le_mul_right h1 (Nat.gcd_pos_of_pos_left _ (by norm_num))
  have main : ∃ (H F : Type) (_ : Group H) (_ : Finite H) (_ : Field F) (_ : Finite F)
      (j : H →* SpecialLinearGroup (Fin 3) F) (_ : Function.Injective j)
      (_ : d.Group ≃* H ⧸ center H),
      (ordBase d.val = (q.p ^ q.exponent : ℕ) ∧ Nat.card F = q.p ^ q.exponent ∧ ∀ g, ∃ h, j h = g) ∨
      (ordBase d.val = -((q.p ^ q.exponent : ℕ) : ℤ) ∧ Nat.card F = (q.p ^ q.exponent) ^ 2 ∧
        ∃ J : Matrix (Fin 3) (Fin 3) F,
        IsUnit J.det ∧ ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, j h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ q.p ^ q.exponent)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J) := by
    rcases h with h | h
    · obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A d 2 q h
      refine ⟨SpecialLinearGroup (Fin 3) F, F, inferInstance, inferInstance, i1, i2, MonoidHom.id _,
        Function.injective_id, e, .inl ⟨?_, by rw [hF, q.card_def], fun g ↦ ⟨g, rfl⟩⟩⟩
      rw [h, ← q.card_def]; rfl
    · obtain ⟨F, i1, i2, J, H, hF, hJ, hH, ⟨e⟩⟩ := iii_Link_twistedA d 2 q h
      refine ⟨H, F, inferInstance, inferInstance, i1, i2, H.subtype, H.subtype_injective, e,
        .inr ⟨?_, by rw [hF, q.card_def], J, hJ, fun g ↦ ?_⟩⟩
      · rw [h, ← q.card_def]; rfl
      · rw [← q.card_def, ← hH]
        exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun h ↦ ⟨⟨g, h⟩, rfl⟩⟩
  obtain ⟨H, F, _, _, _, _, j, hj, e, hcase⟩ := main
  obtain ⟨-, F₀, h1, h2, W, h3, h4, h5⟩ := torus_gen j hj e q.prime_p q.exponent_pos.ne' hcase hab ht.1
    (by have := ht.1.two_le; omega) hto hx
  exact ⟨F₀, h1, h2, W, h3, h4, key _ h5⟩

end Kourovka.Blueprint.TD
