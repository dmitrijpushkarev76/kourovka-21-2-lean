import KourovkaLean.TrackE.ClEasy
import KourovkaLean.TrackE.Count

/-!
# Lemmas for `Cl_centralizer`, `Cl_two` (proved in `ClFinal.lean`)
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module Subgroup Allowed

section General

variable {S : Type} [Group S] [Finite S] {F : Type} [Field F] [Finite F] {ι : Type} [Fintype ι]
  [DecidableEq ι] (M : Mod S F ι) {u n : ℕ} [hup : Fact u.Prime]

/-- `|C_S(x)|` divides `|C_W| T`, if `T` is a multiple of the order of every group of isometries in `X`
that commute with `g` and are trivial on `[V,g]`. -/
theorem cent_dvd (hn : 2 ≤ n) (hlt : n < Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)))
    (hD : Fintype.card ι < 2 * Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u))) {x : S}
    (hx : orderOf x = u) (T : ℕ)
    (hN : ∀ g : M.X, g ^ u = 1 → M.ρ g ≠ 1 → ∀ N : Subgroup M.X,
      (∀ h ∈ N, h * g = g * h ∧ M.ρ h * (M.ρ g - 1) = M.ρ g - 1) → Nat.card N ∣ T) :
    Nat.card (centralizer {x}) ∣ cycOrder (Nat.card F) (orderOf ((Nat.card F : ℕ) : ZMod u)) * T := by
  classical
  have hq := q_ne (lcm_pos_order hlt)
  have hu2 := ne_two hn hlt
  have hou := hup.out.odd_of_ne_two hu2
  obtain ⟨g, rfl, hg1⟩ := M.lift hou (by rw [← hx, pow_orderOf_eq_one] : x ^ u = 1)
  have hgne : M.ρ g ≠ 1 := by
    intro h0
    have h1 : g = 1 := M.inj (by rw [h0, map_one])
    rw [h1, map_one, orderOf_one] at hx
    exact hup.out.one_lt.ne hx
  have hga : M.ρ g ^ u = 1 := by rw [← map_pow, hg1, map_one]
  let K := AlgebraicClosure F
  obtain ⟨χ, c1, c2, -, c3, c4⟩ := exists_chi (K := K) M.hJ (u_ne hq) hga hgne (M.iso g) hu2 hq hD
  have hC : ∀ h ∈ centralizer {g}, h * g = g * h := fun h hh ↦ mem_centralizer_singleton_iff.1 hh
  -- the centralizer of `g` maps onto the centralizer of `x`
  have h1 : Nat.card (centralizer {M.π g}) ∣ Nat.card (centralizer {g}) := by
    let f : centralizer {g} →* centralizer {M.π g} := (M.π.comp (centralizer {g}).subtype).codRestrict _
      fun h ↦ mem_centralizer_singleton_iff.2 (by
        change M.π h * M.π g = M.π g * M.π h
        rw [← map_mul, hC h h.2, map_mul])
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨h, rfl⟩ := M.surj y
      exact ⟨⟨h, mem_centralizer_singleton_iff.2
        (M.lift_comm hou hg1 (mem_centralizer_singleton_iff.1 hy))⟩, rfl⟩
    exact card_dvd_of_surjective hf
  refine h1.trans ?_
  let χ' : centralizer {g} →* K :=
    { toFun := fun h ↦ χ (M.ρ h)
      map_one' := by rw [OneMemClass.coe_one, map_one, c2]
      map_mul' := fun h k ↦ by
        rw [Subgroup.coe_mul, map_mul, c1 _ _ (M.cen (hC h h.2)) (M.cen (hC k k.2))] }
  let φ : centralizer {g} →* Kˣ := χ'.toHomUnits
  have hφ : ∀ h, ((φ h : Kˣ) : K) = χ (M.ρ h) := fun h ↦ rfl
  rw [← card_ker_mul_card_range φ, mul_comm]
  refine Nat.mul_dvd_mul ?_ ?_
  · haveI : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
    obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := φ.range)
    rw [← orderOf_eq_card_of_forall_mem_zpowers hr]
    refine orderOf_dvd_of_pow_eq_one ?_
    obtain ⟨_, h, rfl⟩ := r
    refine Subtype.ext (Units.ext ?_)
    change ((φ h : Kˣ) : K) ^ _ = 1
    rw [hφ]; exact c3 _ (M.cen (hC h h.2))
  · have h2 : Nat.card φ.ker = Nat.card (φ.ker.map (centralizer {g}).subtype) :=
      Nat.card_congr (φ.ker.equivMapOfInjective _ (Subtype.val_injective)).toEquiv
    rw [h2]
    refine hN g hg1 hgne _ ?_
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨hC h h.2, c4 _ (M.cen (hC h h.2)) ?_⟩
    exact (hφ h).symm.trans (by rw [MonoidHom.mem_ker.1 hh, Units.val_one])

/-- What an element of order `2u` gives. -/
theorem two_core (h2F : (2 : F) ≠ 0) (hn : 2 ≤ n) (hlt : n < Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)))
    (hD : Fintype.card ι < 2 * Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)))
    (hZ : center S = ⊥)
    (h4 : ¬ 4 ∣ cycOrder (Nat.card F) (orderOf ((Nat.card F : ℕ) : ZMod u))) {s : S}
    (hs : orderOf s = 2 * u) :
    ∃ g h : M.X, g ^ u = 1 ∧ M.ρ g ≠ 1 ∧ h * g = g * h ∧ h ^ 2 = 1 ∧ M.ρ h ≠ 1 ∧ M.ρ h ≠ -1 ∧
      (M.ρ h * (M.ρ g - 1) = M.ρ g - 1 ∨ -M.ρ h * (M.ρ g - 1) = M.ρ g - 1) := by
  have hq := q_ne (lcm_pos_order hlt)
  have hu2 := ne_two hn hlt
  have hou := hup.out.odd_of_ne_two hu2
  have hx1 : (s ^ 2) ^ u = 1 := by rw [← pow_mul, ← hs, pow_orderOf_eq_one]
  have hy1 : (s ^ u) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hs, pow_orderOf_eq_one]
  obtain ⟨g, hg, hg1⟩ := M.lift hou hx1
  obtain ⟨h, hh⟩ := M.surj (s ^ u)
  have hc : h * g = g * h := M.lift_comm hou hg1 (by
    rw [hg, hh]; exact ((Commute.refl s).pow_pow u 2).eq)
  have hu0 := hup.out.pos
  have hgne : M.ρ g ≠ 1 := by
    intro h0
    have h1 : g = 1 := M.inj (by rw [h0, map_one])
    rw [h1, map_one] at hg
    have h2 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hg.symm)
    rw [hs] at h2
    have := hup.out.two_le; omega
  have hhne : M.π h ≠ 1 := by
    intro h0
    rw [hh] at h0
    have h2 := Nat.le_of_dvd hu0 (orderOf_dvd_of_pow_eq_one h0)
    rw [hs] at h2; omega
  have hga : M.ρ g ^ u = 1 := by rw [← map_pow, hg1, map_one]
  let K := AlgebraicClosure F
  obtain ⟨χ, c1, c2, c5, c3, c4⟩ := exists_chi (K := K) M.hJ (u_ne hq) hga hgne (M.iso g) hu2 hq hD
  have hcen := M.cen hc
  have hsq : M.ρ (h ^ 2) = 1 ∨ M.ρ (h ^ 2) = -1 := M.ker _ (by rw [map_pow, hh, hy1])
  have hχ2 := (chi_pow c1 c2 hcen 2).2
  have hh2 : M.ρ (h ^ 2) = 1 := by
    refine hsq.resolve_right fun h0 ↦ ?_
    rw [← map_pow, h0, c5, c2] at hχ2
    apply h4
    have h5 := orderOf_dvd_of_pow_eq_one (c3 _ hcen)
    have h6 : orderOf (χ (M.ρ h)) = 2 ^ (1 + 1) := by
      refine orderOf_eq_prime_pow ?_ ?_
      · rw [pow_one, ← hχ2]
        intro h7
        have h8 : (2 : K) = 0 := by linear_combination -h7
        exact h2F ((algebraMap F K).injective (by rw [map_ofNat, h8, map_zero]))
      · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, ← hχ2]; ring
    rw [h6] at h5; exact h5
  have hh2' : h ^ 2 = 1 := M.inj (by rw [hh2, map_one])
  rw [← map_pow, hh2, c2] at hχ2
  refine ⟨g, h, hg1, hgne, hc, hh2', ?_, ?_, ?_⟩
  · intro h0
    have h1 : h = 1 := M.inj (by rw [h0, map_one])
    exact hhne (by rw [h1, map_one])
  · intro h0
    apply hhne
    rw [← Subgroup.mem_bot, ← hZ, mem_center_iff]
    intro y
    obtain ⟨k, rfl⟩ := M.surj y
    rw [← map_mul, ← map_mul]
    congr 1
    apply M.inj
    rw [map_mul, map_mul, h0]; simp
  · rw [pow_two] at hχ2
    rcases mul_self_eq_one_iff.1 hχ2.symm with h1 | h1
    · exact .inl (c4 _ hcen h1)
    · exact .inr (c4 _ hcen.neg (by rw [c5, h1, neg_neg]))

end General

/-! ## Orthogonal groups -/

section Orth

variable {F : Type} [Field F] {D : ℕ}

theorem conv (a h : (Fin D → F) ≃ₗ[F] (Fin D → F))
    (H : LinearMap.toMatrix' (h : (Fin D → F) →ₗ[F] (Fin D → F)) *
      (LinearMap.toMatrix' (a : (Fin D → F) →ₗ[F] (Fin D → F)) - 1) =
        LinearMap.toMatrix' (a : (Fin D → F) →ₗ[F] (Fin D → F)) - 1) : ∀ w ∈ Wsp a, h w = w := by
  rintro _ ⟨x, rfl⟩
  have h1 := congrArg (fun X ↦ X *ᵥ x) H
  change _ = _ at h1
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec] at h1
  exact h1

theorem usp_le [Finite F] {K : Type} [Field K] [Algebra F K] [IsAlgClosed K] {u : ℕ}
    (hu : (u : F) ≠ 0) (a : (Fin D → F) ≃ₗ[F] (Fin D → F))
    (ha : LinearMap.toMatrix' (a : (Fin D → F) →ₗ[F] (Fin D → F)) ^ u = 1) :
    finrank F (Usp a) ≤
      finrank K (ES (LinearMap.toMatrix' (a : (Fin D → F) →ₗ[F] (Fin D → F))) (1 : K)) := by
  rw [finrank_ES hu ha, mlt]
  set A := LinearMap.toMatrix' (a : (Fin D → F) →ₗ[F] (Fin D → F))
  have h1 : (emb K A).charpoly = A.charpoly.map (algebraMap F K) := Matrix.charpoly_map A _
  rw [h1, ← map_one (algebraMap F K), ← Polynomial.eq_rootMultiplicity_map (algebraMap F K).injective]
  have h2 : A.charpoly = LinearMap.charpoly (a : (Fin D → F) →ₗ[F] (Fin D → F)) := by
    have := Matrix.charpoly_mulVecLin A
    rw [← this]
    congr 1
    exact Matrix.toLin'_toMatrix' _
  rw [h2, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine Submodule.finrank_mono ?_
  intro x hx
  have h3 : x ∈ Module.End.eigenspace (a : (Fin D → F) →ₗ[F] (Fin D → F)) 1 :=
    Module.End.mem_eigenspace_iff.2 ((mem_Usp.1 hx).trans (one_smul F x).symm)
  exact (Module.End.genEigenspace_le_maximal _ _ _) h3

variable [Finite F] [Invertible (2 : F)] {Q : QuadraticForm F (Fin D → F)}

/-- The underlying linear map. -/
abbrev El {X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)} (h : X) :
    (Fin D → F) ≃ₗ[F] (Fin D → F) := (h : TauCeti.QuadraticMap.specialOrthogonalGroup Q)

variable {X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)}

omit [Finite F] [Invertible (2 : F)] in
theorem El_iso (h : X) (x : Fin D → F) : Q (El h x) = Q x :=
  (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.1 h.1.2).1 x

omit [Finite F] [Invertible (2 : F)] in
theorem El_det (h : X) : LinearEquiv.det (El h) = 1 :=
  (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.1 h.1.2).2

omit [Finite F] [Invertible (2 : F)] in
theorem El_mul (h k : X) : El (h * k) = El h * El k := rfl

omit [Finite F] [Invertible (2 : F)] in
theorem El_pow (h : X) (n : ℕ) : El (h ^ n) = El h ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, El_mul, ih]

omit [Finite F] [Invertible (2 : F)] in
theorem El_inj {h k : X} (H : El h = El k) : h = k := Subtype.ext (Subtype.ext H)

omit [Finite F] [Invertible (2 : F)] in
theorem El_comm_Usp {g h : X} (hc : h * g = g * h) {y : Fin D → F} (hy : y ∈ Usp (El g)) :
    El h y ∈ Usp (El g) := by
  rw [mem_Usp] at hy ⊢
  have h1 := congrArg (fun z : X ↦ El z y) hc
  change El h (El g y) = El g (El h y) at h1
  rw [hy] at h1; exact h1.symm

/-- The order of a group of isometries of determinant 1 that commute with `g` and are trivial on
`[V,g]`. -/
theorem N_card (hP : PND Q) {u : ℕ} (hu : (u : F) ≠ 0) {g : X} (hg : g ^ u = 1) (N : Subgroup X)
    (hN : ∀ h ∈ N, h * g = g * h ∧ ∀ w ∈ Wsp (El g), El h w = w) :
    (finrank F (Usp (El g)) ≤ 1 → Nat.card N = 1) ∧
      (finrank F (Usp (El g)) = 2 → Nat.card N ∣
        Nat.card {v : Usp (El g) // Q.restrict (Usp (El g)) v = 1}) := by
  have hgu : El g ^ u = 1 := by rw [← El_pow, hg]; rfl
  constructor
  · intro hd
    rw [Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    intro h hh
    exact El_inj (trivial_of_le_one hP (El_iso g) hu hgu (El_iso h) (El_det h) (hN h hh).2 hd)
  · intro hd
    haveI : Finite (Module.End F (Fin D → F)) :=
      Finite.of_equiv _ (LinearMap.toMatrix').symm.toEquiv
    haveI : Finite X := Finite.of_injective (fun h : X ↦ ((El h : (Fin D → F) ≃ₗ[F] (Fin D → F)) :
      Module.End F (Fin D → F))) fun a b h ↦ El_inj (LinearEquiv.toLinearMap_injective h)
    letI : MulAction N {v : Usp (El g) // Q.restrict (Usp (El g)) v = 1} :=
      { smul := fun h v ↦ ⟨⟨El h.1 v.1.1, El_comm_Usp (hN h h.2).1 v.1.2⟩,
          (El_iso h.1 v.1.1).trans v.2⟩
        one_smul := fun v ↦ Subtype.ext (Subtype.ext rfl)
        mul_smul := fun h k v ↦ Subtype.ext (Subtype.ext rfl) }
    refine card_dvd_of_free fun h v hv ↦ ?_
    have h1 : El h.1 v.1.1 = v.1.1 := congrArg (fun z ↦ z.1.1) hv
    have h2 : Q v.1.1 = 1 := v.2
    exact Subtype.ext (El_inj (trivial_of_fix hP (El_iso g) hu hgu (El_iso h.1) (El_det h.1)
      (hN h h.2).2 hd v.1.2 (by rw [h2]; exact one_ne_zero) h1))

omit [Finite F] in
/-- An involution of determinant 1 that commutes with `g`, trivial on `[V,g]`, is `-1` on a plane
`C_V(g)`. -/
theorem neg_on_U (hP : PND Q) {u : ℕ} (hu : (u : F) ≠ 0) {a h : (Fin D → F) ≃ₗ[F] (Fin D → F)}
    (ha : ∀ x, Q (a x) = Q x) (hau : a ^ u = 1) (hh : ∀ x, Q (h x) = Q x)
    (hdet : LinearEquiv.det h = 1) (hW : ∀ w ∈ Wsp a, h w = w) (hU : ∀ y ∈ Usp a, h y ∈ Usp a)
    (hh2 : ∀ x, h (h x) = x) (h1 : h ≠ 1) (hd : finrank F (Usp a) = 2) :
    ∀ y ∈ Usp a, h y = -y := by
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hfix : ∀ f ∈ Usp a, h f = f → Q f = 0 := by
    intro f hf hhf
    by_contra hq
    exact h1 (trivial_of_fix hP ha hu hau hh hdet hW hd hf hq hhf)
  have hzero : ∀ f ∈ Usp a, h f = f → f = 0 := by
    intro f hf hhf
    have h3 := pnd_U hP ha hu hau ⟨f, hf⟩ fun y ↦ ?_
    · exact congrArg Subtype.val h3
    change QuadraticMap.polar Q f (y : Fin D → F) = 0
    have hy' : h (y + h y) = y + h y := by rw [map_add, hh2, add_comm]
    have hyU : (y : Fin D → F) + h y ∈ Usp a := (Usp a).add_mem y.2 (hU _ y.2)
    have h4 := hfix (f + (y + h y)) ((Usp a).add_mem hf hyU) (by rw [map_add, hhf, hy'])
    rw [Q_add, hfix f hf hhf, hfix _ hyU hy', zero_add, zero_add, QuadraticMap.polar_add_right] at h4
    have h5 := iso_polar hh f y
    rw [hhf] at h5
    rw [h5, ← two_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left h2
  intro y hy
  have := hzero (y + h y) ((Usp a).add_mem hy (hU _ hy)) (by rw [map_add, hh2, add_comm])
  exact eq_neg_of_add_eq_zero_right this

/-- The plane: the number of its vectors with `Q v = 1`, and its type. -/
theorem sphere_U (hP : PND Q) {u : ℕ} (hu : (u : F) ≠ 0) {g : X} (hg : g ^ u = 1)
    (hd : finrank F (Usp (El g)) = 2) :
    (Plus (Q.restrict (Usp (El g))) 1 →
      Nat.card {v : Usp (El g) // Q.restrict (Usp (El g)) v = 1} = Nat.card F - 1) ∧
    (¬ Plus (Q.restrict (Usp (El g))) 1 →
      Nat.card {v : Usp (El g) // Q.restrict (Usp (El g)) v = 1} = Nat.card F + 1) := by
  have hgu : El g ^ u = 1 := by rw [← El_pow, hg]; rfl
  have hPU := pnd_U hP (El_iso g) hu hgu
  have h1 := card_sphere (Invertible.ne_zero 2) hPU hd
  obtain ⟨c1, c2⟩ := count_plane hPU hd
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 2 := ⟨Nat.card F - 2, by omega⟩
  rw [hr] at h1 c1 ⊢
  rw [show r + 2 - 1 = r + 1 by omega] at h1 ⊢
  constructor
  · intro h
    have h3 := c1 h
    refine Nat.eq_of_mul_eq_mul_left (show 0 < r + 1 by omega) ?_
    have : Nat.card {v : Usp (El g) // Q.restrict (Usp (El g)) v = 0} = 2 * r + 3 := by omega
    rw [this] at h1
    have h4 : (r + 2) ^ 2 = 2 * r + 3 + (r + 1) * (r + 1) := by ring
    omega
  · intro h
    rw [c2 h] at h1
    refine Nat.eq_of_mul_eq_mul_left (show 0 < r + 1 by omega) ?_
    have h4 : (r + 2) ^ 2 = 1 + (r + 1) * (r + 2 + 1) := by ring
    omega

end Orth

end Kourovka.Blueprint.TrackE
