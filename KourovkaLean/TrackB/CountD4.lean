import KourovkaLean.TrackB.CentBD2

/-!
# Vol. II, Part III: `III_count_D4`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Quad Module Eigen

/-- The powers of `x` conjugate to a given element: at most `N - k`, `k` the dimension of the space
of fixed vectors. -/
theorem card_powers {F : Type} [Field F] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra F K] {N k w : ℕ} (hw : w.Prime) (hwK : (w : K) ≠ 0) {T : (Fin N → F) ≃ₗ[F] (Fin N → F)}
    (hT : T ^ w = 1) (hT1 : T ≠ 1) (I : Finset ℕ) (hI : ∀ i ∈ I, i < w)
    {P : Polynomial F} (hP : ∀ i ∈ I, (T ^ i).toLinearMap.charpoly = P)
    (hdeg : P.natDegree = N) (hk : k ≤ P.rootMultiplicity 1) (hI0 : ∀ i ∈ I, i ≠ 0) :
    I.card ≤ N - k := by
  classical
  let A : Matrix (Fin N) (Fin N) F := LinearMap.toMatrix' T.toLinearMap
  let f : Module.End K (Fin N → K) := Matrix.toLin' (A.map (algebraMap F K))
  have hTi : ∀ i, (T ^ i).toLinearMap = T.toLinearMap ^ i := fun i ↦ by
    refine LinearMap.ext fun v ↦ ?_
    rw [Module.End.pow_apply, LinearEquiv.coe_coe, LinearEquiv.pow_apply]; rfl
  have hAi : ∀ i, A ^ i = LinearMap.toMatrix' (T ^ i).toLinearMap := fun i ↦ by
    rw [hTi]; exact (map_pow (LinearMap.toMatrixAlgEquiv' (R := F) (n := Fin N)) _ _).symm
  have hfi : ∀ i, f ^ i = Matrix.toLin' ((A ^ i).map (algebraMap F K)) := fun i ↦ by
    rw [Matrix.map_pow]
    exact (map_pow (Matrix.toLinAlgEquiv' (R := K) (n := Fin N)) _ _).symm
  have hf : f ^ w = 1 := by
    rw [hfi, hAi, hT]
    have : LinearMap.toMatrix' (1 : (Fin N → F) ≃ₗ[F] (Fin N → F)).toLinearMap = 1 :=
      LinearMap.toMatrix'_id
    rw [this, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]; rfl
  have hf1 : f ≠ 1 := by
    intro h
    refine hT1 (LinearEquiv.ext fun v ↦ ?_)
    have h1 : A.map (algebraMap F K) = (1 : Matrix (Fin N) (Fin N) F).map (algebraMap F K) := by
      refine Matrix.toLin'.injective ?_
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]; exact h
    have h2 : A = 1 := Matrix.map_injective (algebraMap F K).injective h1
    have h3 : T.toLinearMap = LinearMap.id := by
      refine LinearMap.toMatrix'.injective ?_
      rw [LinearMap.toMatrix'_id]; exact h2
    exact LinearMap.congr_fun h3 v
  obtain ⟨a, ha1, ha⟩ := exists_ne_one (semisimple hwK hf) hf1
  haveI := Fact.mk hw
  have hao : orderOf a = w := orderOf_eq_prime (Module.End.pow_eq_one_of_hasEigenvalue hf ha) ha1
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hP0 : P ≠ 0 := by rw [← hP i₀ hi₀]; exact (LinearMap.charpoly_monic _).ne_zero
  -- the powers of `a` are roots of `P`
  have hroot : ∀ i ∈ I, a ^ i ∈ ((P.map (algebraMap F K)).roots.filter (· ≠ 1)).toFinset := by
    intro i hi
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    constructor
    · rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP0), ← hP i hi]
      obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
      have h1 : (f ^ i).HasEigenvalue (a ^ i) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hv.pow_apply i), hv.2⟩
      have h2 := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1 h1
      have h3 : (f ^ i).charpoly = (T ^ i).toLinearMap.charpoly.map (algebraMap F K) := by
        have h4 : (LinearMap.toMatrix' (T ^ i).toLinearMap).charpoly = (T ^ i).toLinearMap.charpoly :=
          LinearMap.charpoly_toMatrix (T ^ i).toLinearMap (Pi.basisFun F (Fin N))
        rw [hfi, Matrix.charpoly_toLin', Matrix.charpoly_map, hAi, h4]
      rwa [h3] at h2
    · intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (hI0 i hi)) (hao ▸ orderOf_dvd_of_pow_eq_one h)
      have := hI i hi
      omega
  have h1 : I.card ≤ ((P.map (algebraMap F K)).roots.filter (· ≠ 1)).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ a ^ i) hroot ?_
    intro i hi j hj h
    exact pow_injOn_Iio_orderOf (x := a) (by rw [hao]; exact hI i hi) (by rw [hao]; exact hI j hj) h
  refine h1.trans ((Multiset.toFinset_card_le _).trans ?_)
  have h2 := Multiset.filter_add_not (· ≠ (1 : K)) (P.map (algebraMap F K)).roots
  have h3 := congrArg Multiset.card h2
  rw [Multiset.card_add] at h3
  have h4 : (P.map (algebraMap F K)).roots.card ≤ N := by
    refine (Polynomial.card_roots' _).trans ?_
    rw [Polynomial.natDegree_map, hdeg]
  have h5 : k ≤ ((P.map (algebraMap F K)).roots.filter fun x ↦ ¬ x ≠ 1).card := by
    refine hk.trans ?_
    rw [Polynomial.eq_rootMultiplicity_map (algebraMap F K).injective, map_one,
      ← Polynomial.count_roots, Multiset.count_eq_card_filter_eq]
    refine le_of_eq ?_
    congr 1
    refine Multiset.filter_congr fun x _ ↦ ?_
    rw [not_not, eq_comm]
  omega

theorem iii_count_D4 : III_count_D4 := by
  intro hO hS d q hd hq w hw ho
  classical
  haveI := finite_lie hO d
  haveI := Fact.mk hw
  obtain ⟨F, i1, i2, i3, Q, ρ, ψ, c, δ, hF, hnd, hρ, hQ, hT, hc, hgs, hδ, hiff⟩ :=
    orth_setup hO hS d 4 q (.inl hd) hq
  have hq2 := card_two_le q
  have hwF := unit_of_ord' (F := F) hq hw (by rw [ho]; norm_num)
  have hinv : ∀ g a b, pf Q (ρ g a) (ρ g b) = pf Q a b := fun s x y ↦ by
    simp only [pf_apply, QuadraticMap.polar, ← map_add, hQ]
  have hdim : finrank F (Fin (2 * 4) → F) = 2 * 4 := Module.finrank_fin_fun F
  have hoF : orderOf (Nat.card F : ZMod w) = 4 := by rw [hF]; exact ho
  have h1F : (Nat.card F : ZMod w) ≠ 0 := by
    intro h; rw [h, orderOf_zero] at hoF; omega
  -- a power with no fixed vectors bounds the Sylow subgroup
  have hq4 : 1 < q.card ^ 4 := Nat.one_lt_pow (by norm_num) (by omega)
  obtain ⟨x, hx, hxd⟩ : ∃ x : d.Group, orderOf x = w ∧ fixS (ρ x) ≠ ⊥ := by
    by_contra! hno
    have hw4 : w ∣ q.card ^ 4 - 1 := dvd_pow_sub_one_of_orderOf (by omega) ho
    set a := (q.card ^ 4 - 1).factorization w with ha
    have ha1 : 1 ≤ a := (hw.dvd_iff_one_le_factorization (by omega)).1 hw4
    have hdvd : w ^ (2 * a) ∣ Nat.card d.Group := by
      rw [hO d, hd, (lieOrder_D (n := 4) hq (by norm_num)).1, omegaOrder, if_neg (by norm_num),
        if_pos trivial]
      have h1 : q.card ^ (2 * 2) - 1 ∣ ∏ i ∈ Finset.Icc 1 (4 - 1), (q.card ^ (2 * i) - 1) :=
        Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1) (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
      rw [two_mul, pow_add]
      exact Nat.mul_dvd_mul ((Nat.ordProj_dvd _ _).mul_left _) ((Nat.ordProj_dvd _ _).trans h1)
    obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime w hdvd
    haveI : Finite (Fin (2 * 4) → F) := Module.finite_of_finite F
    letI : MulAction P {v : Fin (2 * 4) → F // v ≠ 0} :=
      { smul := fun g v ↦ ⟨ρ g v, fun h ↦ v.2 ((ρ g).map_eq_zero_iff.1 h)⟩
        one_smul := fun v ↦ Subtype.ext (by
          change ρ (1 : d.Group) v.1 = v.1; rw [map_one]; rfl)
        mul_smul := fun g h v ↦ Subtype.ext (by
          change ρ ((g : d.Group) * h) v.1 = ρ g (ρ h v.1); rw [map_mul]; rfl) }
    have h1 := card_dvd_of_free (Γ := P) (X := {v : Fin (2 * 4) → F // v ≠ 0}) (by
      intro g v hgv
      by_contra hg
      have h2 : ρ g v.1 = v.1 := congrArg Subtype.val hgv
      have h3 : ∀ m : ℕ, ρ ((g : d.Group) ^ m) v.1 = v.1 := by
        intro m
        induction m with
        | zero => rw [pow_zero, map_one]; rfl
        | succ m ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, h2, ih]
      have h4 : orderOf (g : d.Group) ∣ w ^ (2 * a) := by
        rw [Subgroup.orderOf_coe, ← hP]; exact orderOf_dvd_natCard g
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hw).1 h4
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact hg (Subtype.ext (orderOf_eq_one_iff.1 (by simpa using hb)))
      have h5 : orderOf ((g : d.Group) ^ w ^ (b - 1)) = w := by
        rw [orderOf_pow_of_dvd (pow_ne_zero _ hw.ne_zero) (by rw [hb]; exact pow_dvd_pow _ (by omega)), hb,
          Nat.pow_div (by omega) hw.pos, show b - (b - 1) = 1 by omega, pow_one]
      have h6 : v.1 ∈ fixS (ρ ((g : d.Group) ^ w ^ (b - 1))) := mem_fixS.2 (h3 _)
      rw [hno _ h5, Submodule.mem_bot] at h6
      exact v.2 h6)
    have h2 : Nat.card {v : Fin (2 * 4) → F // v ≠ 0} = q.card ^ 8 - 1 := by
      haveI := Fintype.ofFinite (Fin (2 * 4) → F)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hdim, hF]
    rw [hP, h2] at h1
    have e : q.card ^ 8 - 1 = (q.card ^ 4 + 1) * (q.card ^ 4 - 1) := by
      have e := Nat.sq_sub_sq (q.card ^ 4) 1
      rw [one_pow, ← pow_mul] at e; exact e
    rw [e] at h1
    have hco : Nat.Coprime (w ^ (2 * a)) (q.card ^ 4 + 1) := by
      refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hw).2 fun h ↦ ?_)
      have h3 := (Nat.dvd_sub h hw4)
      rw [show q.card ^ 4 + 1 - (q.card ^ 4 - 1) = 2 by omega] at h3
      have h4 := (Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).1 h3
      subst h4
      exact hwF (by exact_mod_cast CharTwo.two_eq_zero (R := F))
    have h3 := (hw.pow_dvd_iff_le_factorization (by omega)).1 (hco.dvd_of_dvd_mul_left h1)
    omega
  have hxw : x ^ w = 1 := hx ▸ pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact hw.one_lt.ne hx
  have hTT : ρ x ^ w = 1 := by rw [← map_pow, hxw, map_one]
  have hT1 : ρ x ≠ 1 := fun h ↦ hx1 (hρ (h.trans (map_one ρ).symm))
  have hcp := isCompl_fix_com hwF hTT
  have hsum := Submodule.finrank_add_eq_of_isCompl hcp
  have hdc : finrank F (comS (ρ x)) = 4 := by
    obtain ⟨⟨m, hm⟩, h2⟩ := lcm_dvd_dim (pf_alt Q) (pf_nd Q hnd) (hinv x) hw hwF hTT hT1
    rw [hoF, show Nat.lcm 2 4 = 4 by decide] at hm
    have h3 : 0 < finrank F (fixS (ρ x)) := by
      rw [Nat.pos_iff_ne_zero]; exact fun h ↦ hxd (Submodule.finrank_eq_zero.1 h)
    omega
  have hfix : finrank F (fixS (ρ x)) = 4 := by omega
  -- the centralizer
  have hcent : Nat.card (centralizer {x}) ∣
      (q.card ^ 2 + 1) * (q.card ^ 2 * (q.card ^ 4 - 1)) := by
    have := cent_orth Q hnd hc hdim hδ hgs (ρ.comp (centralizer {x}).subtype)
      (hρ.comp Subtype.val_injective) (fun g ↦ hQ g) (fun g ↦ hT g)
      ⟨x, mem_centralizer_singleton_iff.2 rfl⟩
      (centralizer_commute x) hw hwF (Subtype.ext hxw) hoF (by norm_num)
      (by rw [show Nat.lcm 2 4 = 4 by decide]; exact hdc)
    rw [hF, hiff.2 hd] at this
    have e1 : cycOrder q.card 4 = q.card ^ 2 + 1 := by
      rw [cycOrder, if_pos (by decide), show Nat.lcm 2 4 / 2 = 2 by decide]
    have e2 : omegaOrder ((1 : ℤ) * (if Even 4 then -1 else 1) = 1) q.card (4 - Nat.lcm 2 4 / 2) =
        q.card ^ 2 * (q.card ^ 4 - 1) := by
      rw [show 4 - Nat.lcm 2 4 / 2 = 2 by decide, omegaOrder, if_neg (by norm_num),
        if_neg (by rw [if_pos (by decide)]; decide)]
      rw [show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.prod_singleton]
      have e := Nat.sq_sub_sq (q.card ^ 2) 1
      rw [one_pow, ← pow_mul] at e
      rw [show 2 * (2 - 1) = 2 by rfl, mul_assoc, show q.card ^ 4 - 1 =
        (q.card ^ 2 + 1) * (q.card ^ 2 - 1) from e]
    rw [e1, e2] at this
    exact this
  -- the count
  set c₀ := (q.card ^ 2 + 1) * (q.card ^ 2 * (q.card ^ 4 - 1)) with hc₀
  have hc₀pos : 0 < c₀ := by
    have : 0 < q.card ^ 2 := pow_pos (by omega) _
    exact Nat.mul_pos (by omega) (Nat.mul_pos this (by omega))
  haveI : Finite {y : d.Group // orderOf y = w} := Subtype.finite
  haveI := Fintype.ofFinite {y : d.Group // orderOf y = w}
  haveI := Fintype.ofFinite (d.Group ⧸ centralizer {x})
  let I : Finset ℕ := (Finset.range w).erase 0
  have hIcard : I.card = w - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hw.pos), Finset.card_range]
  have hIo : ∀ i ∈ I, orderOf (x ^ i) = w := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    rw [Nat.Coprime.orderOf_pow, hx]
    rw [hx]
    exact (Nat.Prime.coprime_iff_not_dvd hw).2 fun h ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi.1) h; omega
  -- `x` is a power of `x ^ i`
  have hback : ∀ i ∈ I, ∃ j : ℕ, (x ^ i) ^ j = x := by
    intro i hi
    have h1 : zpowers (x ^ i) = zpowers x := by
      refine Subgroup.eq_of_le_of_card_ge (zpowers_le.2 (Subgroup.npow_mem_zpowers x i)) ?_
      rw [Nat.card_zpowers, Nat.card_zpowers, hIo i hi, hx]
    have h2 : x ∈ zpowers (x ^ i) := h1 ▸ mem_zpowers x
    exact mem_zpowers_iff_mem_range_orderOf.1 h2 |> Finset.mem_image.1 |>.imp fun j h ↦ h.2
  have hfixi : ∀ i ∈ I, fixS (ρ (x ^ i)) = fixS (ρ x) := by
    have hle : ∀ (y : d.Group) (j : ℕ), fixS (ρ y) ≤ fixS (ρ (y ^ j)) := by
      intro y j v hv
      rw [mem_fixS] at hv ⊢
      induction j with
      | zero => rw [pow_zero, map_one]; rfl
      | succ j ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hv, ih]
    intro i hi
    refine le_antisymm ?_ (hle x i)
    obtain ⟨j, hj⟩ := hback i hi
    have := hle (x ^ i) j
    rwa [hj] at this
  let Φ : (d.Group ⧸ centralizer {x}) × I → {y : d.Group // orderOf y = w} := fun p ↦
    ⟨p.1.out * x ^ (p.2 : ℕ) * p.1.out⁻¹, by
      have : p.1.out * x ^ (p.2 : ℕ) * p.1.out⁻¹ = MulAut.conj p.1.out (x ^ (p.2 : ℕ)) := rfl
      rw [this, MulEquiv.orderOf_eq]; exact hIo _ p.2.2⟩
  have hfib : ∀ y ∈ Finset.univ.image Φ, (Finset.univ.filter fun p ↦ Φ p = y).card ≤ 4 := by
    intro y hy
    obtain ⟨⟨g₀, i₀⟩, -, hy⟩ := Finset.mem_image.1 hy
    have hinj : Set.InjOn (fun p : (d.Group ⧸ centralizer {x}) × I ↦ (p.2 : ℕ))
        (Finset.univ.filter fun p ↦ Φ p = y : Finset _) := by
      rintro ⟨g, i⟩ hg ⟨g', i'⟩ hg' hii
      obtain rfl : i = i' := Subtype.ext hii
      have h1 : Φ (g, i) = Φ (g', i) :=
        ((Finset.mem_filter.1 hg).2).trans ((Finset.mem_filter.1 hg').2).symm
      have h2 : g.out * x ^ (i : ℕ) * g.out⁻¹ = g'.out * x ^ (i : ℕ) * g'.out⁻¹ := congrArg Subtype.val h1
      have h3 : Commute (g.out⁻¹ * g'.out) (x ^ (i : ℕ)) := by
        change g.out⁻¹ * g'.out * x ^ (i : ℕ) = x ^ (i : ℕ) * (g.out⁻¹ * g'.out)
        calc g.out⁻¹ * g'.out * x ^ (i : ℕ) = g.out⁻¹ * (g'.out * x ^ (i : ℕ) * g'.out⁻¹) * g'.out := by group
          _ = _ := by rw [← h2]; group
      obtain ⟨j, hj⟩ := hback i i.2
      have h4 : Commute (g.out⁻¹ * g'.out) x := by
        have h5 := h3.pow_right j
        generalize g.out⁻¹ * g'.out = z at h5 ⊢
        rwa [hj] at h5
      refine Prod.ext ?_ rfl
      change g = g'
      rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g']
      exact QuotientGroup.eq.2 (mem_centralizer_singleton_iff.2 h4)
    rw [← Finset.card_image_of_injOn hinj]
    have hchar : ∀ i ∈ I, ∀ g : d.Group, (ρ (g * x ^ i * g⁻¹)).toLinearMap.charpoly =
        (ρ x ^ i).toLinearMap.charpoly := by
      intro i _ g
      rw [← LinearEquiv.charpoly_conj (ρ g) (ρ x ^ i).toLinearMap]
      congr 1
      refine LinearMap.ext fun v ↦ ?_
      have h1 : ρ g⁻¹ v = (ρ g).symm v := by rw [map_inv]; rfl
      change ρ (g * x ^ i * g⁻¹) v = ρ g ((ρ x ^ i) ((ρ g).symm v))
      rw [map_mul, map_mul, map_pow, ← h1]; rfl
    have hwK : (w : AlgebraicClosure F) ≠ 0 := by
      rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
      exact fun h ↦ hwF ((map_eq_zero _).1 h)
    have hmulti : 4 ≤ (ρ x ^ (i₀ : ℕ)).toLinearMap.charpoly.rootMultiplicity 1 := by
      have h0 : finrank F (fixS (ρ x ^ (i₀ : ℕ))) = 4 := by rw [← map_pow, hfixi i₀ i₀.2, hfix]
      refine le_trans (le_of_eq h0.symm) (le_trans (le_of_eq ?_) (LinearMap.finrank_eigenspace_le _ 1))
      have : fixS (ρ x ^ (i₀ : ℕ)) = Module.End.eigenspace (ρ x ^ (i₀ : ℕ)).toLinearMap 1 := by
        ext v
        rw [mem_fixS, Module.End.mem_eigenspace_iff, one_smul]; rfl
      rw [this]
    refine (card_powers (AlgebraicClosure F) hw hwK hTT hT1 _ ?_
      (P := (ρ x ^ (i₀ : ℕ)).toLinearMap.charpoly) ?_ ?_ hmulti ?_).trans (by norm_num)
    · intro i hi
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.1 (Finset.mem_of_mem_erase p.2.2)
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
      have h1 : Φ p = Φ (g₀, i₀) := ((Finset.mem_filter.1 hp).2).trans hy.symm
      have h2 : p.1.out * x ^ (p.2 : ℕ) * p.1.out⁻¹ = g₀.out * x ^ (i₀ : ℕ) * g₀.out⁻¹ :=
        congrArg Subtype.val h1
      rw [← hchar p.2 p.2.2 p.1.out, h2, hchar i₀ i₀.2 g₀.out]
    · rw [LinearMap.charpoly_natDegree, hdim]
    · intro i hi
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.ne_of_mem_erase p.2.2
  have h1 := Finset.card_le_mul_card_image (f := Φ) Finset.univ 4 hfib
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, hIcard, ← Nat.card_eq_fintype_card] at h1
  have h2 : (Finset.univ.image Φ).card ≤ Nat.card {y : d.Group // orderOf y = w} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; exact Finset.card_le_univ _
  have h3 := Nat.le_of_dvd hc₀pos hcent
  rw [card_eq_card_quotient_mul_card_subgroup (centralizer {x})]
  calc Nat.card (d.Group ⧸ centralizer {x}) * Nat.card (centralizer {x}) * (w - 1)
      = Nat.card (d.Group ⧸ centralizer {x}) * (w - 1) * Nat.card (centralizer {x}) := by ring
    _ ≤ 4 * Nat.card {y : d.Group // orderOf y = w} * c₀ :=
        Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left _ h2)) h3
    _ = _ := by ring

end Kourovka.Blueprint
