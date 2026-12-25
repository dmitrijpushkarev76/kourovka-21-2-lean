import KourovkaLean.TrackD.AOne
import KourovkaLean.External.AlgGroup
import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.SpinAgreement
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# TEXT A, (E4): `A_unipotent`

The ambient group of the index `B 2 p^{2f}` is used for every `q = p^f`, with the map
`x ↦ x^q` on the matrix entries; so `q = 3` is not special.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower GLSymplecticFin TypeB2LieIndex)

section
variable {F K : Type} [Field F] [Finite F] [Field K] [IsAlgClosed K]

/-- `F ⊆ K` is the set of the roots of `x^q = x`. -/
theorem exists_emb {p : ℕ} [Fact p.Prime] [CharP F p] [CharP K p] :
    ∃ j : F →+* K, ∀ x : K, x ^ Nat.card F = x ↔ ∃ a, j a = x := by
  classical
  letI := ZMod.algebra F p
  letI := ZMod.algebra K p
  haveI := Fintype.ofFinite F
  haveI : Algebra.IsAlgebraic (ZMod p) F := inferInstance
  let j : F →ₐ[ZMod p] K := IsAlgClosed.lift
  refine ⟨j.toRingHom, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · set q := Nat.card F with hq
    have hq1 : 1 < q := Finite.one_lt_card
    set P : Polynomial K := Polynomial.X ^ q - Polynomial.X with hP
    have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero hq1
    have hPd : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq hq1
    have hmem : ∀ y : K, y ^ q = y → y ∈ P.roots.toFinset := fun y hy ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hP]
      simp [hy]
    have hsub : Finset.univ.image j ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      refine hmem _ ?_
      rw [← map_pow, hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hcard : (Finset.univ.image j).card = q := by
      rw [Finset.card_image_of_injective _ (show Function.Injective j from j.toRingHom.injective), Finset.card_univ, hq,
        Nat.card_eq_fintype_card]
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard, ← hPd]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    have := hmem x hx
    rw [← heq] at this
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 this
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- Extension of scalars. -/
noncomputable def spMap (j : F →+* K) : Sp4 F →* Sp4 K where
  toFun g := ⟨(g : M4 F).map j, SymplecticGroup.map_mem g.2 j⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero j) (map_one j))
  map_mul' a b := Subtype.ext (Matrix.map_mul (f := j))

theorem spMap_injective (j : F →+* K) : Function.Injective (spMap j) := by
  intro a b h
  refine Subtype.ext (Matrix.map_injective j.injective ?_)
  exact congrArg Subtype.val h

theorem spMap_range (j : F →+* K) {q : ℕ} (hj : ∀ x : K, x ^ q = x ↔ ∃ a, j a = x) (g : Sp4 K) :
    (∃ y, spMap j y = g) ↔ ∀ i k, (g : M4 K) i k ^ q = (g : M4 K) i k := by
  constructor
  · rintro ⟨y, rfl⟩ i k
    exact (hj _).2 ⟨(y : M4 F) i k, rfl⟩
  · intro h
    choose r hr using fun i k ↦ (hj _).1 (h i k)
    have h1 : (Matrix.of r : M4 F).map j = (g : M4 K) := by ext i k; exact hr i k
    refine ⟨⟨Matrix.of r, ?_⟩, Subtype.ext h1⟩
    rw [SymplecticGroup.mem_iff]
    refine Matrix.map_injective j.injective ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, h1, Matrix.map_J]
    exact SymplecticGroup.mem_iff.1 g.2

end

/-- `p`-elements of `Sp(4,q)` and of `PSp(4,q)`. -/
theorem card_p_psp {F : Type} [Field F] [Finite F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {x : PSp4 F // IsPiElt {p} x} = Nat.card {y : Sp4 F // ∃ k, y ^ p ^ k = 1} := by
  have ho : ∀ k, p ^ k % 2 = 1 := fun k ↦ by
    rw [Nat.pow_mod, (hp.eq_two_or_odd).resolve_left hp2]; simp
  symm
  let f : {y : Sp4 F // ∃ k, y ^ p ^ k = 1} → {x : PSp4 F // IsPiElt {p} x} := fun y ↦
    ⟨QuotientGroup.mk y.1, by
      obtain ⟨k, hk⟩ := y.2
      refine isPiElt_of_pow' hp (j := k) ?_
      rw [← QuotientGroup.mk_pow, hk]; rfl⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨y, k, hk⟩ ⟨y', k', hk'⟩ h
    refine Subtype.ext (lift_uniq (ho (k + k')) ?_ ?_ (congrArg Subtype.val h))
    · rw [pow_add, pow_mul, hk, one_pow]
    · rw [add_comm, pow_add, pow_mul, hk', one_pow]
  · rintro ⟨x, hx⟩
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr h2 ↦ hx r hr h2
    obtain ⟨y, i, hy, hyi⟩ := lift_pow (QuotientGroup.mk' (center (Sp4 F))) hp
      (QuotientGroup.mk'_surjective _) (x := x) (by rw [← h1, pow_orderOf_eq_one])
    exact ⟨⟨y, i, hyi⟩, Subtype.ext hy⟩
where
  isPiElt_of_pow' {X : Type} [Group X] {p j : ℕ} (hp : p.Prime) {x : X} (h : x ^ p ^ j = 1) :
      IsPiElt {p} x := fun _ hr h1 ↦
    (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow (h1.trans (orderOf_dvd_of_pow_eq_one h)))

theorem b2_frob (d : TypeB2LieIndex) (g : d.toTypeBLieIndex.AmbientGroup) :
    (d.spinEquivCarrier.trans d.val.carrierEquivSymplectic) (d.toTypeBLieIndex.primeFrobenius g) =
      GLSymplecticFin.map 2 d.val.val.Closure
        (iterateFrobenius d.val.val.Closure d.val.val.characteristic 1)
        ((d.spinEquivCarrier.trans d.val.carrierEquivSymplectic) g) := by
  rw [MulEquiv.trans_apply, TypeB2LieIndex.spinEquivCarrier_primeFrobenius,
    TauCeti.RankTwoBLieIndex.carrierEquivSymplectic_primeFrobenius]
  rfl

/-- The ambient group of `B 2 q'` is `Sp₄` over the closure; `Frob_p` acts on the entries. -/
theorem ambient_sp {q : PrimePower} (hv : (LieTypeIndex.B 2 q).Valid) :
    ∃ e : ValidLieTypeIndex.AmbientGroup ⟨.B 2 q, hv⟩ ≃*
        Sp4 (ValidLieTypeIndex.Closure ⟨.B 2 q, hv⟩),
      ∀ g i j, (e (ValidLieTypeIndex.primeFrobenius ⟨.B 2 q, hv⟩ g) :
          M4 (ValidLieTypeIndex.Closure ⟨.B 2 q, hv⟩)) i j =
        (e g : M4 (ValidLieTypeIndex.Closure ⟨.B 2 q, hv⟩)) i j ^ ValidLieTypeIndex.characteristic ⟨.B 2 q, hv⟩ := by
  let d' := TypeB2LieIndex.of q hv
  let e₁ : d'.toTypeBLieIndex.AmbientGroup ≃* GLSymplecticFin 2 d'.val.val.Closure :=
    d'.spinEquivCarrier.trans d'.val.carrierEquivSymplectic
  refine ⟨e₁.trans (spEquiv _), fun g i j ↦ ?_⟩
  have h1 : e₁ (d'.toTypeBLieIndex.primeFrobenius g) =
      GLSymplecticFin.map 2 d'.val.val.Closure
        (iterateFrobenius d'.val.val.Closure d'.val.val.characteristic 1) (e₁ g) := b2_frob d' g
  have h2 : ValidLieTypeIndex.primeFrobenius ⟨.B 2 q, hv⟩ g = d'.toTypeBLieIndex.primeFrobenius g :=
    DFunLike.congr_fun ((ValidLieTypeIndex.primeFrobenius_B hv).trans
      (TauCeti.GraphTwistedIndex.primeFrobenius_B hv)) g
  rw [h2]
  change (spEquiv _ (e₁ (d'.toTypeBLieIndex.primeFrobenius g)) : M4 d'.val.val.Closure) i j =
    (spEquiv _ (e₁ g) : M4 d'.val.val.Closure) i j ^ _
  rw [h1, coe_spEquiv, coe_spEquiv, Matrix.submatrix_apply, Matrix.submatrix_apply,
    GLSymplecticFin.coe_map]
  simp [iterateFrobenius_def]
  rfl

theorem a_unipotent : A_unipotent := by
  intro hU hCC F _ _ p _ hp hp2
  classical
  haveI := Fact.mk hp
  haveI := Fintype.ofFinite F
  obtain ⟨⟨f, hf⟩, -, hcF⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card, PNat.mk_coe] at hcF
  have hoF : Odd (Nat.card F) := by rw [hcF]; exact (hp.odd_of_ne_two hp2).pow
  -- the index
  let q : PrimePower := ⟨p, 2 * f, hp, by omega⟩
  have hq9 : 9 ≤ q.card := by
    rw [q.card_def]
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right hp.pos (by omega)
  have hv : (LieTypeIndex.B 2 q).Valid := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨⟨le_rfl, fun h ↦ by omega⟩, fun h ↦ by omega⟩
  let d : ValidLieTypeIndex := ⟨.B 2 q, hv⟩
  have hdp : d.characteristic = p := by
    change LieTypeIndex.characteristic (.B 2 q) = p; simp [q]
  haveI hdf : Fact d.characteristic.Prime := ⟨hdp ▸ hp⟩
  haveI : CharP d.Closure p := hdp ▸ (inferInstance : CharP d.Closure d.characteristic)
  obtain ⟨e, he₀⟩ := ambient_sp hv
  have he : ∀ g i j, (e (d.primeFrobenius g) : M4 d.Closure) i j = (e g : M4 d.Closure) i j ^ p :=
    fun g i j ↦ (he₀ g i j).trans (congrArg (fun n : ℕ ↦ (e g : M4 d.Closure) i j ^ n) hdp)
  obtain ⟨N, ι, hι, hfr, -, hss⟩ := hCC d
  set H := ι.range with hH
  -- `H` is connected reductive
  have hred : IsConnReductive H := by
    have h1 := (hss 1 H.one_mem ⟨1, fun t ht ↦ by
      rw [zpowers_one_eq_bot, mem_bot] at ht
      rw [ht]; simpa using Matrix.isDiag_one⟩).1
    have h2 : centralizer {(1 : Matrix.GeneralLinearGroup (Fin N) d.Closure)} ⊓ H = H := by
      refine inf_eq_right.2 fun x _ ↦ ?_
      exact mem_centralizer_singleton_iff.2 (Commute.one_right x)
    rwa [h2] at h1
  let E : d.AmbientGroup ≃* H := MonoidHom.ofInjective hι
  -- the map `x ↦ x^q` on the ambient group
  let ρ : d.AmbientGroup →* d.AmbientGroup :=
    HPow.hPow (α := Monoid.End d.AmbientGroup) d.primeFrobenius f
  have hρ : ∀ g, ρ g = (⇑d.primeFrobenius)^[f] g := fun g ↦
    congrFun (Monoid.End.coe_pow (M := d.AmbientGroup) d.primeFrobenius f) g
  have hρe : ∀ g i j, (e (ρ g) : M4 d.Closure) i j = (e g : M4 d.Closure) i j ^ Nat.card F := by
    intro g i j
    rw [hρ, hcF]
    have h1 : ∀ n : ℕ, (e ((⇑d.primeFrobenius)^[n] g) : M4 d.Closure) i j = (e g : M4 d.Closure) i j ^ p ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', he, ih, ← pow_mul, pow_succ]
    exact h1 f
  have hρι : ∀ g i j, (ι (ρ g) : Matrix (Fin N) (Fin N) d.Closure) i j =
      (ι g : Matrix (Fin N) (Fin N) d.Closure) i j ^ d.characteristic ^ f := by
    intro g i j
    rw [hρ]
    have h1 : ∀ n : ℕ, (ι ((⇑d.primeFrobenius)^[n] g) : Matrix (Fin N) (Fin N) d.Closure) i j =
        (ι g : Matrix (Fin N) (Fin N) d.Closure) i j ^ d.characteristic ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hfr, ih, ← pow_mul, pow_succ]
    exact h1 f
  let Fr : H →* H := E.toMonoidHom.comp (ρ.comp E.symm.toMonoidHom)
  have hE : ∀ x : H, ι (E.symm x) = x := fun x ↦ congrArg Subtype.val (E.apply_symm_apply x)
  have hFr : ∀ (x : H) i j, ((Fr x : H) : Matrix.GeneralLinearGroup (Fin N) d.Closure) i j =
      ((x : Matrix.GeneralLinearGroup (Fin N) d.Closure) : Matrix (Fin N) (Fin N) d.Closure) i j ^
        d.characteristic ^ f := by
    intro x i j
    have h1 := hρι (E.symm x) i j
    rw [hE] at h1
    exact h1
  have hSt : IsSteinberg d.characteristic Fr := by
    refine ⟨⟨fun i j ↦ MvPolynomial.X (.inl (i, j)) ^ d.characteristic ^ f, fun g i j ↦ ?_⟩,
      1, f, le_rfl, hf, fun g i j ↦ hFr g i j⟩
    rw [map_pow, MvPolynomial.eval_X]
    exact hFr g i j
  have hcount := hU d.characteristic N H Fr hred hSt
  -- the fixed points are `Sp(4,q)`
  obtain ⟨j, hj⟩ := exists_emb (F := F) (K := d.Closure) (p := p)
  let φ : Sp4 F →* H := E.toMonoidHom.comp (e.symm.toMonoidHom.comp (spMap j))
  have hφ : Function.Injective φ :=
    E.injective.comp (e.symm.injective.comp (spMap_injective j))
  have hrange : φ.range = fixedPts Fr := by
    ext x
    have h1 : x ∈ fixedPts Fr ↔ ρ (E.symm x) = E.symm x := by
      change E (ρ (E.symm x)) = x ↔ _
      rw [← MulEquiv.eq_symm_apply]
    rw [h1, ← e.injective.eq_iff]
    have h2 : e (ρ (E.symm x)) = e (E.symm x) ↔
        ∀ i k, (e (E.symm x) : M4 d.Closure) i k ^ Nat.card F = (e (E.symm x) : M4 d.Closure) i k := by
      constructor
      · intro h i k; rw [← hρe, h]
      · intro h; refine Subtype.ext ?_; ext i k; rw [hρe, h]
    rw [h2, ← spMap_range j hj]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by change _ = e (E.symm (E (e.symm (spMap j y)))); simp⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change E (e.symm (spMap j y)) = x
      rw [hy]; simp
  let Θ : Sp4 F ≃* fixedPts Fr := (MonoidHom.ofInjective hφ).trans (MulEquiv.subgroupCongr hrange)
  have hΘc : Nat.card (fixedPts Fr) = Nat.card (Sp4 F) := (Nat.card_congr Θ.toEquiv).symm
  -- unipotent elements are the `p`-elements
  have hunip : ∀ g : Matrix.GeneralLinearGroup (Fin N) d.Closure, IsUnip g ↔ ∃ k, g ^ p ^ k = 1 := by
    intro g
    have key : ∀ k : ℕ, ((g : Matrix (Fin N) (Fin N) d.Closure) - 1) ^ p ^ k = 0 ↔ g ^ p ^ k = 1 := by
      intro k
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        exact ⟨fun _ ↦ Units.ext (Subsingleton.elim _ _), fun _ ↦ Subsingleton.elim _ _⟩
      haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      haveI : CharP (Matrix (Fin N) (Fin N) d.Closure) p := inferInstance
      rw [sub_pow_char_pow_of_commute p k (Commute.one_right _), one_pow, sub_eq_zero,
        ← Units.val_pow_eq_pow_val, Units.val_eq_one]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (key n).1 (pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hn)⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, (key k).2 hk⟩
  have hbij : Nat.card {y : Sp4 F // ∃ k, y ^ p ^ k = 1} =
      Nat.card {g : fixedPts Fr // IsUnip ((g : H) : Matrix.GeneralLinearGroup (Fin N) d.Closure)} := by
    refine Nat.card_congr (Θ.toEquiv.subtypeEquiv fun y ↦ ?_)
    rw [hunip]
    refine exists_congr fun k ↦ ?_
    constructor
    · intro h
      have h1 : (Θ y) ^ p ^ k = 1 := by rw [← map_pow, h, map_one]
      exact congrArg (fun z : fixedPts Fr ↦ ((z : H) : Matrix.GeneralLinearGroup (Fin N) d.Closure)) h1
    · intro h
      refine Θ.injective ?_
      rw [map_pow, map_one]
      exact Subtype.ext (Subtype.ext h)
  rw [card_p_psp hp hp2, hbij, hcount, hΘc]
  -- the `p`-part of `|Sp(4,q)|`
  have h3 := three_le hoF
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center (Sp4 F))
  rw [card_center_sp (two_ne hoF)] at h1
  change _ = Nat.card (PSp4 F) * 2 at h1
  rw [card_psp hoF] at h1
  let q₀ : PrimePower := ⟨p, f, hp, hf⟩
  have hq₀ : q₀.card = Nat.card F := by rw [q₀.card_def, hcF]
  have h4 := aN_char (q := q₀) hp2
  rw [hq₀] at h4
  have h5 : rPart p (Nat.card (Sp4 F)) = Nat.card F ^ 4 := by
    rw [h1, rPart_mul (aN_pos (Nat.odd_iff.1 hoF) h3).ne' two_ne_zero, show rPart p (aN (Nat.card F)) =
      p ^ (4 * f) from h4, rPart_one_of (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)),
      mul_one, hcF, ← pow_mul, mul_comm]
  rw [hdp]
  change rPart p (Nat.card (Sp4 F)) ^ 2 = _
  rw [h5]; ring

end Kourovka.Blueprint.TD
