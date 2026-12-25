import KourovkaLean.Blueprint.GapDegree
import KourovkaLean.Item2.Reps
import KourovkaLean.Item4.Weights
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Vol. II, Part VII, VII.3: the general bound (O)
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module

/-- Weight spaces with different characters are independent, so their dimensions add up. -/
theorem card_mul_le_finrank {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : κ → End K V) (hS : ∀ i j, Commute (S i) (S j)) (A : Set (κ → K))
    (hA : A.Finite) (g : ℕ) (h : ∀ χ ∈ A, g ≤ finrank K ↥(⨅ k, (S k).eigenspace (χ k))) :
    g * A.ncard ≤ finrank K V := by
  classical
  haveI := hA.fintype
  have h0 : iSupIndep fun χ : κ → K ↦ ⨅ k, (S k).maxGenEigenspace (χ k) :=
    End.independent_iInf_maxGenEigenspace_of_forall_mapsTo S fun i j φ ↦
      End.mapsTo_maxGenEigenspace_of_comm (hS j i) φ
  have h1 : iSupIndep fun χ : κ → K ↦ ⨅ k, (S k).eigenspace (χ k) :=
    h0.mono fun χ ↦ iInf_mono fun k ↦ ((S k).genEigenspace (χ k)).monotone le_top
  have h2 : iSupIndep fun χ : A ↦ ⨅ k, (S k).eigenspace ((χ : κ → K) k) :=
    h1.comp Subtype.val_injective
  let L : (Π₀ χ : A, ↥(⨅ k, (S k).eigenspace ((χ : κ → K) k))) →ₗ[K] V :=
    DFinsupp.lsum ℕ fun χ ↦ (⨅ k, (S k).eigenspace ((χ : κ → K) k)).subtype
  have h3 : Function.Injective L := h2.dfinsupp_lsum_injective
  have h4 := LinearMap.finrank_le_finrank_of_injective h3
  have h5 := Module.finrank_directSum (R := K)
    (fun χ : A ↦ ↥(⨅ k, (S k).eigenspace ((χ : κ → K) k)))
  refine le_trans ?_ (h5.symm.le.trans h4)
  calc g * A.ncard = ∑ _χ : A, g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq]
    _ ≤ _ := Finset.sum_le_sum fun χ _ ↦ h χ χ.2

/-- A nontrivial representation of an abelian group of order prime to the characteristic has a
nontrivial weight. -/
theorem exists_weight {K V Z : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group Z] [Finite Z] (hZ : ∀ a b : Z, a * b = b * a)
    (hc : ((Nat.card Z : ℕ) : K) ≠ 0) (τ : Z →* End K V) (hτ : τ ≠ 1) :
    ∃ lam : Z →* Kˣ, lam ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ ∀ z, τ z v = (lam z : K) • v := by
  classical
  have := Fintype.ofFinite Z
  let e : End K V := ∑ z, τ z
  have he : ∀ z, τ z * e = e := fun z ↦ by
    rw [Finset.mul_sum]
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft z) fun y ↦ τ y
  have he' : ∀ z, e * τ z = e := fun z ↦ by
    rw [Finset.sum_mul]
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight z) fun y ↦ τ y
  have hinv : ∀ z, ∀ x ∈ LinearMap.ker e, τ z x ∈ LinearMap.ker e := fun z x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, he', hx]
  have hne : Nontrivial (LinearMap.ker e) := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hb
    refine hτ (MonoidHom.ext fun z ↦ LinearMap.ext fun v ↦ ?_)
    have h1 : (Nat.card Z : K) • v - e v ∈ LinearMap.ker e := by
      rw [LinearMap.mem_ker, map_sub, map_smul, ← Module.End.mul_apply e e]
      have : e * e = (Nat.card Z : K) • e := by
        conv_lhs => rw [show e * e = ∑ z, τ z * e from Finset.sum_mul ..]
        rw [Finset.sum_congr rfl fun z _ ↦ he z, Finset.sum_const, Finset.card_univ,
          Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
      rw [this, LinearMap.smul_apply, sub_self]
    rw [hb, Submodule.mem_bot, sub_eq_zero] at h1
    have h2 : (Nat.card Z : K) • τ z v = (Nat.card Z : K) • v := by
      rw [← map_smul, h1, ← Module.End.mul_apply, he]
    exact smul_right_injective V hc h2
  let R := subRep τ (LinearMap.ker e) hinv
  obtain ⟨χ, v, hv, hχ⟩ := Item4.exists_common_eigenvector (fun z ↦ R z)
    fun a b ↦ by rw [← map_mul, ← map_mul, hZ]
  have hv' : (v : V) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hχ' : ∀ z, τ z (v : V) = χ z • (v : V) := fun z ↦ congrArg Subtype.val (hχ z)
  let lam : Z →* K :=
    { toFun := χ
      map_one' := smul_left_injective K hv' (by
        change χ 1 • (v : V) = (1 : K) • (v : V)
        rw [← hχ', map_one, one_smul]; rfl)
      map_mul' := fun a b ↦ smul_left_injective K hv' (by
        change χ (a * b) • (v : V) = (χ a * χ b) • (v : V)
        rw [← hχ', map_mul, Module.End.mul_apply, hχ', map_smul, hχ', smul_smul, mul_comm]) }
  refine ⟨lam.toHomUnits, fun h1 ↦ hv' ?_, v, hv', fun z ↦ hχ' z⟩
  have h2 : ∀ z, τ z (v : V) = v := fun z ↦ by
    have : χ z = 1 := congrArg Units.val (DFunLike.congr_fun h1 z)
    rw [hχ', this, one_smul]
  have h3 : e v = (Nat.card Z : K) • (v : V) := by
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun z _ ↦ h2 z, Finset.sum_const,
      Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have h4 : e v = 0 := v.2
  rw [h4] at h3
  exact (smul_eq_zero.1 h3.symm).resolve_left hc

/-- Two lifts of `s`-elements along a central extension by an `s'`-group agree. -/
theorem lift_unique {X T : Type*} [Group X] [Group T] (π : X →* T) (hcen : π.ker ≤ center X)
    {m : ℕ} (hco : Nat.Coprime (Nat.card π.ker) m) {a b : X} (h : π a = π b) (ha : a ^ m = 1)
    (hb : b ^ m = 1) : a = b := by
  have h1 : a⁻¹ * b ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have h2 : Commute a (a⁻¹ * b) := (mem_center_iff.1 (hcen h1) a)
  have h3 : (a⁻¹ * b) ^ m = 1 := by
    have h4 := h2.mul_pow m
    rwa [mul_inv_cancel_left, ha, hb, one_mul, eq_comm] at h4
  have h5 : (a⁻¹ * b) ^ Nat.card π.ker = 1 := by
    have := pow_card_eq_one' (x := (⟨_, h1⟩ : π.ker))
    exact congrArg Subtype.val this
  have h6 := Nat.eq_one_of_dvd_coprimes hco (orderOf_dvd_of_pow_eq_one h5)
    (orderOf_dvd_of_pow_eq_one h3)
  rw [orderOf_eq_one_iff] at h6
  exact inv_mul_eq_one.1 h6

/-- A central extension by an `s'`-group splits over an `s`-subgroup. -/
theorem exists_section {X T : Type*} [Group X] [Finite X] [Group T] (π : X →* T)
    (hπ : Function.Surjective π) (E : Subgroup T)
    (hco : Nat.Coprime (Nat.card π.ker) (Nat.card E)) : ∃ σ : E →* X, ∀ e, π (σ e) = e := by
  let p : E.comap π →* E := (π.comp (E.comap π).subtype).codRestrict E fun x ↦ x.2
  have hp : Function.Surjective p := fun e ↦ by
    obtain ⟨x, hx⟩ := hπ e
    exact ⟨⟨x, by rw [mem_comap, hx]; exact e.2⟩, Subtype.ext hx⟩
  have h1 : Nat.card p.ker ∣ Nat.card π.ker := by
    let j : p.ker →* π.ker := ((E.comap π).subtype.comp p.ker.subtype).codRestrict π.ker fun x ↦
      MonoidHom.mem_ker.2 (congrArg Subtype.val (MonoidHom.mem_ker.1 x.2))
    refine Subgroup.card_dvd_of_injective j fun a b hab ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun x : π.ker ↦ (x : X)) hab))
  have h2 : p.ker.index = Nat.card E := by
    rw [index_ker, MonoidHom.range_eq_top.2 hp, card_top]
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime (N := p.ker)
    (by rw [h2]; exact hco.coprime_dvd_left h1)
  have hb : Function.Bijective (p.comp H.subtype) := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have := hH.disjoint.le_bot ⟨(hx : (x : ↥(E.comap π)) ∈ p.ker), x.2⟩
      exact Subtype.ext this
    · intro e
      obtain ⟨x, rfl⟩ := hp e
      obtain ⟨⟨k, h⟩, hkh⟩ := hH.surjective x
      refine ⟨h, ?_⟩
      have hk : p k = 1 := k.2
      rw [← hkh]
      simp [hk]
  let e := MulEquiv.ofBijective _ hb
  refine ⟨((E.comap π).subtype.comp H.subtype).comp e.symm.toMonoidHom, fun x ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- The core of (O): a central extension `X` of `T` with a faithful representation `ρ`. -/
theorem orbit_core {X T V : Type} [Group X] [Finite X] [Group T] [AddCommGroup V] [Module F2bar V]
    [FiniteDimensional F2bar V] (π : X →* T) (hπ : Function.Surjective π) (hcen : π.ker ≤ center X)
    {s c : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hsk : ¬ s ∣ Nat.card π.ker) (ρ : X →* End F2bar V)
    (hρ : Function.Injective ρ) (hO : OrbitBound T s c) : c ≤ finrank F2bar V := by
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
  let τ : Z →* End F2bar V := (ρ.comp σ).comp i
  have hZab : ∀ a b : Z, a * b = b * a := fun a b ↦ Subtype.ext (hZc a a.2 b (hZE b.2))
  have hcZ : ((Nat.card Z : ℕ) : F2bar) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff F2bar 2] at h
    have h1 : 2 ∣ s ^ N := h.trans (hN ▸ card_dvd_of_le hZE)
    exact hs2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).1 (Nat.prime_two.dvd_of_dvd_pow h1)).symm
  have hτ : τ ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := ne_bot_iff_exists_ne_one.1 hZ1
    refine hz (Subtype.ext ?_)
    have h1 : σ (i z) = 1 := hρ ((DFunLike.congr_fun h z).trans (map_one ρ).symm)
    have h2 := hσ (i z)
    rw [h1, map_one] at h2
    exact h2.symm
  obtain ⟨lam, hl, v, hv, hlv⟩ := exists_weight hZab hcZ τ hτ
  let W : (Z → F2bar) → Submodule F2bar V := fun χ ↦ ⨅ z, (τ z).eigenspace (χ z)
  have memW : ∀ χ x, x ∈ W χ ↔ ∀ z, τ z x = χ z • x := fun χ x ↦ by
    simp only [W, Submodule.mem_iInf, End.mem_eigenspace_iff]
  let co : (Z →* F2barˣ) → Z → F2bar := fun mu z ↦ mu z
  have hco' : Function.Injective co := fun a b h ↦ MonoidHom.ext fun z ↦ Units.ext (congrFun h z)
  haveI : Finite (Z →* F2barˣ) := inferInstance
  have key : ∀ mu ∈ charOrbit Z E lam, g ≤ finrank F2bar ↥(W (co mu)) := by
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
      change ρ (σ (i z)) (ρ n v) = (mu z : F2bar) • ρ n v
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
    let b := finBasis F2bar (W (co mu))
    let M : E →* Matrix (Fin (finrank F2bar (W (co mu)))) (Fin (finrank F2bar (W (co mu)))) F2bar :=
      (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp R
    refine hdeg _ M.toHomUnits mu finrank_pos hmu1 fun z x hzx ↦ ?_
    obtain rfl : x = i z := Subtype.ext hzx
    have h1 : R (i z) = (mu z : F2bar) • LinearMap.id := by
      ext x
      exact (memW _ _).1 x.2 z
    change LinearMap.toMatrixAlgEquiv b (R (i z)) = _
    rw [h1, map_smul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    congr 1
    exact map_one (LinearMap.toMatrixAlgEquiv b)
  have h1 := card_mul_le_finrank (fun z ↦ τ z)
    (fun a b ↦ by rw [commute_iff_eq, ← map_mul, ← map_mul, hZab]) (co '' charOrbit Z E lam)
    (Set.toFinite _) g (by rintro _ ⟨mu, hmu, rfl⟩; exact key mu hmu)
  rw [Set.ncard_image_of_injective _ hco'] at h1
  exact (hc lam hl).trans h1

theorem lemma_VII3_O : Lemma_VII3_O := by
  classical
  intro T _ _ s c d hs hs2 hT hM hO hψ
  obtain ⟨ψ, hψ⟩ := hψ
  have hTn : Nontrivial T := by
    obtain ⟨Z, -, -, -, -, h, -⟩ := hO
    obtain ⟨z, hz⟩ := ne_bot_iff_exists_ne_one.1 h
    exact ⟨⟨z, 1, fun h ↦ hz (Subtype.ext h)⟩⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · obtain ⟨a, b, hab⟩ := hTn
      haveI : Subsingleton (Matrix.ProjGenLinGroup (Fin 0) F2bar) :=
        Matrix.ProjGenLinGroup.mk_surjective.subsingleton
      exact absurd (hψ (Subsingleton.elim _ _)) hab
    · exact h
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let SL := Matrix.SpecialLinearGroup (Fin d) F2bar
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
      (n := Fin d) (R := F2bar) (fun r ↦ by
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (r : F2bar) (Fintype.card_pos (α := Fin d))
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
  let ρ : X →* End F2bar (Fin d → F2bar) :=
    (((Matrix.toLinAlgEquiv' (R := F2bar) (n := Fin d)).toMulEquiv.toMonoidHom.comp
      ((Units.coeHom _).comp Matrix.SpecialLinearGroup.toGL)).comp ρ₀).comp X.subtype
  have hρ : Function.Injective ρ := by
    intro a b hab
    refine Subtype.ext (hρ₀ (Subtype.ext ?_))
    exact Matrix.toLinAlgEquiv'.injective hab
  have h1 := orbit_core π hπ hcen hs hs2 (hM X π hXp hπ hcen) ρ hρ hO
  simpa using h1

theorem orbitBound_mono : OrbitBound_mono := by
  classical
  intro X Y _ _ _ j s c hj hO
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
    · haveI : Finite (Z.map j →* F2barˣ) := inferInstance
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

end Kourovka.Blueprint
