import KourovkaLean.TrackA.AltOut
import Mathlib.NumberTheory.Bertrand

/-!
# Vol. II, Part II, section II.2: Lemma 2.2 for products, and Proposition 2.3
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

section Prod
variable {ι : Type} [Finite ι] {U : ι → Type} [∀ i, Group (U i)]

theorem center_nonabSimple {S : Type} [Group S] (hS : NonabSimple S) {a : S} (ha : a ≠ 1) :
    ∃ b, a * b ≠ b * a := by
  haveI := hS.2.1
  by_contra h
  push_neg at h
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h1 | h1
  · exact ha (by rw [← mem_bot, ← h1, mem_center_iff]; exact fun g ↦ (h g).symm)
  · obtain ⟨x, y, hxy⟩ := hS.2.2
    exact hxy ((mem_center_iff.1 (h1 ▸ mem_top x) y).symm)

/-- The `i`-th factor. -/
def factor [DecidableEq ι] (U : ι → Type) [∀ i, Group (U i)] (i : ι) : Subgroup (∀ i, U i) :=
  (MonoidHom.mulSingle U i).range

variable [DecidableEq ι]

theorem factor_normal (i : ι) : (factor U i).Normal := by
  constructor
  rintro _ ⟨u, rfl⟩ g
  refine ⟨g i * u * (g i)⁻¹, ?_⟩
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h]

theorem factor_simple (hU : ∀ i, NonabSimple (U i)) (i : ι) : IsSimpleGroup (factor U i) :=
  isSimpleGroup_congr
    (MonoidHom.ofInjective (f := MonoidHom.mulSingle U i) (Pi.mulSingle_injective i)).symm (hU i).2.1

/-- An automorphism of a product of nonabelian simple groups permutes the factors. -/
theorem map_factor (hU : ∀ i, NonabSimple (U i)) (f : MulAut (∀ i, U i)) (i : ι) :
    ∃ j, (factor U i).map f.toMonoidHom = factor U j := by
  set M := (factor U i).map f.toMonoidHom with hM
  haveI := factor_normal (U := U) i
  have hMn : M.Normal := Subgroup.Normal.map inferInstance _ f.surjective
  have hMs : IsSimpleGroup M := isSimpleGroup_congr
    ((factor U i).equivMapOfInjective f.toMonoidHom f.injective).symm (factor_simple hU i)
  haveI := hMs
  obtain ⟨⟨m, hm⟩, hm1⟩ := exists_ne (1 : M)
  have hm1' : m ≠ 1 := fun h ↦ hm1 (Subtype.ext h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm1'
  obtain ⟨u, hu⟩ := center_nonabSimple (hU j) hj
  refine ⟨j, ?_⟩
  have hFn : (factor U j).Normal := factor_normal j
  haveI := factor_simple hU j
  let s : ∀ i, U i := Pi.mulSingle j u
  have hs : s ∈ factor U j := ⟨u, rfl⟩
  let c := m * s * m⁻¹ * s⁻¹
  have hcM : c ∈ M := by
    have h1 := M.mul_mem hm (hMn.conj_mem _ (M.inv_mem hm) s)
    simpa [c, mul_assoc] using h1
  have hcF : c ∈ factor U j := (factor U j).mul_mem (hFn.conj_mem _ hs m) (inv_mem hs)
  have hc1 : c ≠ 1 := by
    intro h
    have h1 := congrFun h j
    have h2 : m j * u * (m j)⁻¹ * u⁻¹ = 1 := by simpa [c, s] using h1
    apply hu
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have key : ∀ A B : Subgroup (∀ i, U i), IsSimpleGroup A → B.Normal → c ∈ A → c ∈ B → A ≤ B := by
    intro A B hA hB h1 h2
    haveI := hB
    rcases (inferInstance : (B.subgroupOf A).Normal).eq_bot_or_eq_top with h | h
    · exfalso
      have : (⟨c, h1⟩ : A) ∈ B.subgroupOf A := mem_subgroupOf.2 h2
      rw [h, mem_bot] at this
      exact hc1 (congrArg Subtype.val this)
    · exact subgroupOf_eq_top.1 h
  exact le_antisymm (key _ _ hMs hFn hcM hcF) (key _ _ inferInstance hMn hcF hcM)

theorem factor_injective (hU : ∀ i, NonabSimple (U i)) : Function.Injective (factor U) := by
  intro i j h
  by_contra hne
  haveI := (hU i).2.1
  obtain ⟨u, hu⟩ := exists_ne (1 : U i)
  have h1 : (Pi.mulSingle i u : ∀ i, U i) ∈ factor U j := h ▸ ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := h1
  have h2 := congrFun hv i
  apply hu
  have h3 : (MonoidHom.mulSingle U j v) i = 1 := by
    simp [Pi.mulSingle_eq_of_ne hne]
  rw [h3] at h2
  simpa using h2.symm

/-- 2.2 for a product indexed by a finite type. -/
theorem prod_no_aut (hC : Ext_CFSG) (hO : Ext_Orders) (hOu : Ext_Out) {n p : ℕ} (hn : 7 ≤ n)
    (hp : p ∈ PSet n) (hU : ∀ i, NonabSimple (U i))
    (hdv : Nat.card (∀ i, U i) ∣ n.factorial / 2) (hpU : ¬ p ∣ Nat.card (∀ i, U i))
    (f : MulAut (∀ i, U i)) : orderOf f ≠ p := by
  intro hf
  haveI := Fintype.ofFinite ι
  haveI : ∀ i, Finite (U i) := fun i ↦ (hU i).1
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  haveI : Fact p.Prime := ⟨p1⟩
  have hcard : Nat.card (∀ i, U i) = ∏ i, Nat.card (U i) := Nat.card_pi
  have hdi : ∀ i, Nat.card (U i) ∣ Nat.card (∀ i, U i) := fun i ↦ by
    rw [hcard]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hfp : f ^ p = 1 := by rw [← hf]; exact pow_orderOf_eq_one f
  choose σ hσ using map_factor hU f
  have hσk : ∀ (k : ℕ) (i : ι), (factor U i).map (f ^ k).toMonoidHom = factor U (σ^[k] i) := by
    intro k
    induction k with
    | zero => intro i; ext x; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', ← hσ, ← ih, map_map]
      congr 1
      ext x : 1
      change (f ^ (k + 1)) x = f ((f ^ k) x)
      rw [pow_succ']; rfl
  have hσp : ∀ i, σ^[p] i = i := fun i ↦ factor_injective hU (by
    rw [← hσk, hfp]; ext x; simp)
  by_cases hfix : ∀ i, σ i = i
  · -- all factors are invariant
    have hinv : ∀ i u, f (Pi.mulSingle i u) = Pi.mulSingle i (f (Pi.mulSingle i u) i) := by
      intro i u
      have h1 : f (Pi.mulSingle i u) ∈ factor U i := by
        have h2 : f (Pi.mulSingle i u) ∈ (factor U i).map f.toMonoidHom := ⟨_, ⟨u, rfl⟩, rfl⟩
        rwa [hσ, hfix] at h2
      obtain ⟨v, hv⟩ := h1
      have h3 : (Pi.mulSingle i v : ∀ i, U i) = f (Pi.mulSingle i u) := hv
      rw [← h3, Pi.mulSingle_eq_same]
    obtain ⟨i, u, hu⟩ : ∃ i u, f (Pi.mulSingle i u) ≠ Pi.mulSingle i u := by
      by_contra h
      push_neg at h
      have h1 : f.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.pi_ext fun i u ↦ h i u
      have h2 : f = 1 := MulEquiv.ext fun x ↦ DFunLike.congr_fun h1 x
      rw [h2, orderOf_one] at hf
      exact p1.ne_one hf.symm
    let φ₀ : U i →* U i :=
      (Pi.evalMonoidHom U i).comp (f.toMonoidHom.comp (MonoidHom.mulSingle U i))
    have hφ₀ : ∀ v, Pi.mulSingle i (φ₀ v) = f (Pi.mulSingle i v) := fun v ↦ (hinv i v).symm
    have hinj : Function.Injective φ₀ := by
      intro a b hab
      have h1 := hφ₀ a
      rw [hab, hφ₀ b] at h1
      exact (Pi.mulSingle_injective i (f.injective h1)).symm
    let φ : MulAut (U i) := MulEquiv.ofBijective φ₀ (Finite.injective_iff_bijective.1 hinj)
    have hφ : ∀ v, Pi.mulSingle i (φ v) = f (Pi.mulSingle i v) := hφ₀
    have hφk : ∀ (k : ℕ) v, Pi.mulSingle i ((φ ^ k) v) = (f ^ k) (Pi.mulSingle i v) := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hφ, ih]
    refine simple_no_aut hC hO hOu hn hp (hU i) ((hdi i).trans hdv) (fun h ↦ hpU (h.trans (hdi i)))
      φ (orderOf_eq_prime ?_ ?_)
    · ext v
      refine Pi.mulSingle_injective i ?_
      rw [hφk, hfp]; rfl
    · intro h
      apply hu
      rw [← hφ, h]; rfl
  · -- a factor is moved
    push_neg at hfix
    obtain ⟨i, hi⟩ := hfix
    have hper : Function.minimalPeriod σ i = p :=
      Function.minimalPeriod_eq_prime (hσp i) hi
    have hinj : Set.InjOn (fun k ↦ σ^[k] i) (Finset.range p : Set ℕ) := by
      have := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := i)
      rw [hper] at this
      intro a ha b hb hab
      exact this (by simpa using ha) (by simpa using hb) hab
    have hcU : ∀ k, Nat.card (U (σ^[k] i)) = Nat.card (U i) := by
      have hcF : ∀ j, Nat.card (factor U j) = Nat.card (U j) := fun j ↦
        (Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.mulSingle U j)
          (Pi.mulSingle_injective j)).toEquiv).symm
      intro k
      rw [← hcF, ← hcF, ← hσk k i]
      exact card_map_of_injective (f ^ k).injective
    have hpow : Nat.card (U i) ^ p ∣ n.factorial / 2 := by
      refine Dvd.dvd.trans ?_ hdv
      classical
      rw [hcard]
      refine Dvd.dvd.trans (dvd_of_eq ?_) (Finset.prod_dvd_prod_of_subset
        ((Finset.range p).image fun k ↦ σ^[k] i) Finset.univ _ (Finset.subset_univ _))
      rw [Finset.prod_image hinj, Finset.prod_congr rfl fun k _ ↦ hcU k, Finset.prod_const,
        Finset.card_range]
    have h2 : ∀ {s : ℕ}, s.Prime → s ∣ Nat.card (U i) → s = 2 := by
      intro s hs hsd
      by_contra hs2
      haveI : Fact s.Prime := ⟨hs⟩
      have h3 : s ^ p ∣ n.factorial := ((pow_dvd_pow_of_dvd hsd p).trans hpow).trans
        (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
      have h4 : p ≤ padicValNat s n.factorial := by
        rw [Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le n.factorial_ne_zero).1 h3
      have h5 := (alt_val n (by omega)).1 s hs
      have h6 : 2 * p ≤ (s - 1) * padicValNat s n.factorial :=
        Nat.mul_le_mul (by have := hs.two_le; omega) h4
      omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hPG : IsPGroup 2 (U i) := IsPGroup.of_card
      (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' h2)
    haveI := hPG.isNilpotent
    haveI := (hU i).2.1
    obtain ⟨a, b, hab⟩ := (hU i).2.2
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 inferInstance a b)

end Prod

theorem alt_2_2 : Alt_2_2 := by
  classical
  rintro hC hO hOu n p hn hp W _ ⟨ι, _, U, _, hU, ⟨e⟩⟩ hdv hpW x hx
  have hc := Nat.card_congr e.toEquiv
  rw [hc] at hdv hpW
  refine prod_no_aut hC hO hOu hn hp hU hdv hpW (MulAut.congr e x) ?_
  rw [← hx]
  exact (MulAut.congr e).orderOf_eq x

theorem radical_quotient {G : Type} [Group G] [Finite G] :
    solvableRadical (G ⧸ solvableRadical G) = ⊥ := by
  obtain ⟨hKn, hKs, hK⟩ := solvableRadicalSpec G
  haveI := hKn
  haveI := hKs
  obtain ⟨hRn, hRs, -⟩ := solvableRadicalSpec (G ⧸ solvableRadical G)
  haveI := hRn
  haveI := hRs
  set π := QuotientGroup.mk' (solvableRadical G) with hπ
  set R := solvableRadical (G ⧸ solvableRadical G) with hR
  have hN : (R.comap π).Normal := inferInstance
  have hs : Group.IsSolvable (R.comap π) := by
    refine Group.isSolvable_of_ker_le_range
      (inclusion (show solvableRadical G ≤ R.comap π from ?_)) (π.subgroupComap R) ?_
    · intro x hx
      have h1 : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
      rw [mem_comap, h1]; exact one_mem _
    · intro x hx
      have h1 : π x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hx)
      exact ⟨⟨x, (QuotientGroup.eq_one_iff _).1 h1⟩, Subtype.ext rfl⟩
  have h1 := hK _ hN hs
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
  exact mem_bot.2 ((QuotientGroup.eq_one_iff x).2 (h1 hy))

/-- A minimal normal subgroup is a product of nonabelian simple groups if the radical is trivial. -/
theorem isProd_of_minimal {X : Type} [Group X] [Finite X] (hR : solvableRadical X = ⊥)
    {N : Subgroup X} (hN : N.IsMinimalNormal) : IsProdNonabSimple N := by
  obtain ⟨S, -, hS, k, ⟨e⟩⟩ := hN.exists_mulEquiv_pi
  refine ⟨Fin k, inferInstance, fun _ ↦ S, fun _ ↦ inferInstance, fun _ ↦ ⟨inferInstance, hS, ?_⟩,
    ⟨e⟩⟩
  by_contra h
  push_neg at h
  refine not_solvable_of_radical hR hN.normal hN.ne_bot (Group.isSolvable_of_comm fun a b ↦ ?_)
  exact e.injective (by rw [map_mul, map_mul]; exact funext fun i ↦ h _ _)

/-- An element of `Ḡ` has order dividing an order in `S`. -/
theorem InCl.exists_order_quot {S G : Type} [Group S] [Finite S] [Group G] (h : Item4.InCl G S)
    (K : Subgroup G) [K.Normal] (x : G ⧸ K) : ∃ y : S, orderOf y = orderOf x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact InCl.exists_order h g (orderOf_map_dvd (QuotientGroup.mk' K) g)

theorem alt_2_3 : Alt_2_3 := by
  intro hC hO hOu n hn G _ hG hPK
  haveI := InCl.finite hG
  obtain ⟨hKn, -, -⟩ := solvableRadicalSpec G
  haveI := hKn
  set X := G ⧸ solvableRadical G with hX
  have hR : solvableRadical X = ⊥ := radical_quotient
  have hcG : Nat.card G = n.factorial / 2 := by rw [hG.1, card_Alt n (by omega)]
  have hXG : Nat.card X ∣ Nat.card G := card_quotient_dvd_card _
  have hpX : ∀ p ∈ PSet n, p ∣ Nat.card X ∧ ¬ p ^ 2 ∣ Nat.card X := by
    intro p hp
    have h1 := PSet.dvd_card (by omega) hp hG
    refine ⟨?_, fun h ↦ h1.2 (h.trans hXG)⟩
    have h2 := h1.1
    rw [(solvableRadical G).card_eq_card_quotient_mul_card_subgroup,
      (mem_PSet.1 hp).1.dvd_mul] at h2
    exact h2.resolve_right (hPK p hp)
  -- each `p ∈ P` divides the order of a minimal normal subgroup
  have hmin : ∀ p ∈ PSet n, ∃ N : Subgroup X, N.IsMinimalNormal ∧ p ∣ Nat.card N := by
    intro p hp
    have p1 := (mem_PSet.1 hp).1
    haveI : Fact p.Prime := ⟨p1⟩
    by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := X) p (hpX p hp).1
    have hcent : ∀ N : Subgroup X, N.IsMinimalNormal → x ∈ centralizer (N : Set X) := by
      intro N hN
      haveI := hN.normal
      have h1 : orderOf (MulAut.conjNormal x : MulAut N) ∣ p := hx ▸ orderOf_map_dvd _ x
      rcases (Nat.dvd_prime p1).1 h1 with h | h
      · rw [mem_centralizer_iff]
        intro v hv
        have h2 : (MulAut.conjNormal x : MulAut N) ⟨v, hv⟩ = ⟨v, hv⟩ := by
          rw [orderOf_eq_one_iff.1 h]; rfl
        have h3 : x * v * x⁻¹ = v := by simpa using congrArg (Subtype.val : N → X) h2
        exact (mul_inv_eq_iff_eq_mul.1 h3).symm
      · exact absurd h (alt_2_2 hC hO hOu n p hn hp N (isProd_of_minimal hR hN)
          ((card_subgroup_dvd_card N).trans (hcG ▸ hXG)) (hno N hN) _)
    have hxs : x ∈ centralizer (socle X : Set X) := by
      have h1 : socle X ≤ centralizer {x} := socle_le_iff.2 fun N hN v hv ↦
        mem_centralizer_singleton_iff.2 (mem_centralizer_iff.1 (hcent N hN) v hv)
      exact mem_centralizer_iff.2 fun v hv ↦ mem_centralizer_singleton_iff.1 (h1 hv)
    have hC1 : centralizer (socle X : Set X) ≠ ⊥ := by
      intro h
      rw [h, mem_bot] at hxs
      rw [hxs, orderOf_one] at hx
      exact p1.ne_one hx.symm
    obtain ⟨M, hM, hMC⟩ := Subgroup.exists_isMinimalNormal_le hC1
    refine not_solvable_of_radical hR hM.normal hM.ne_bot (Group.isSolvable_of_comm fun a b ↦ ?_)
    exact Subtype.ext (mem_centralizer_iff.1 (hMC b.2) a (le_socle hM a.2))
  -- `P` is not empty
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ PSet n := by
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    exact ⟨p, mem_PSet.2 ⟨hp, by omega, by omega⟩⟩
  obtain ⟨T, hT, hpT⟩ := hmin p₀ hp₀
  have hTn := hT.normal
  have hTs : NonabSimple T := by
    refine ⟨inferInstance, isSimpleGroup_of_minimal (mem_PSet.1 hp₀).1 hT hpT
      (fun h ↦ (hpX p₀ hp₀).2 (h.trans (card_subgroup_dvd_card T))), ?_⟩
    by_contra h
    push_neg at h
    exact not_solvable_of_radical hR hTn hT.ne_bot (Group.isSolvable_of_comm h)
  have hall : ∀ p ∈ PSet n, p ∣ Nat.card T := by
    intro p hp
    by_cases hpp : p = p₀
    · rwa [hpp]
    obtain ⟨N, hN, hpN⟩ := hmin p hp
    by_cases hNT : N = T
    · rwa [← hNT]
    exfalso
    have p1 := (mem_PSet.1 hp).1
    have q1 := (mem_PSet.1 hp₀).1
    haveI : Fact p.Prime := ⟨p1⟩
    haveI : Fact p₀.Prime := ⟨q1⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpN
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := T) p₀ hpT
    have hxy : (x : X) * y = y * x :=
      mem_centralizer_iff.1 (hN.le_centralizer_of_ne hT hNT y.2) x x.2
    have ho : orderOf ((x : X) * y) = p * p₀ := orderOf_mul_primes p1 q1 hpp
      (by rw [Subgroup.orderOf_coe, hx]) (by rw [Subgroup.orderOf_coe, hy]) hxy
    obtain ⟨z, hz⟩ := InCl.exists_order_quot hG _ ((x : X) * (y : X))
    exact (alt_1_2 n p (by omega) hp).2.2.2.2.1 p₀ hp₀ (Ne.symm hpp) ⟨z, hz.trans ho⟩
  refine ⟨T, hTn, hTs, hall, fun U hU hUn hUs hne p hp hpU ↦ ?_⟩
  have p1 := (mem_PSet.1 hp).1
  haveI : Fact p.Prime := ⟨p1⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := U) p hpU
  have huT : (u : X) ∈ T := by
    have h2 : IsPGroup p (zpowers (u : X)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hu, pow_one])
    obtain ⟨Q, hQ⟩ := h2.exists_le_sylow
    exact sylow_le_of_dvd (hpX p hp).2 hTn (hall p hp) Q (hQ (mem_zpowers _))
  have hu1 : (u : X) ≠ 1 := by
    intro h
    have : u = 1 := Subtype.ext h
    rw [this, orderOf_one] at hu
    exact p1.ne_one hu.symm
  -- `U ≤ T`
  have hUT : U ≤ T := by
    haveI := hUs
    rcases (inferInstance : (T.subgroupOf U).Normal).eq_bot_or_eq_top with h | h
    · exfalso
      have : u ∈ T.subgroupOf U := mem_subgroupOf.2 huT
      rw [h, mem_bot] at this
      exact hu1 (congrArg Subtype.val this)
    · exact subgroupOf_eq_top.1 h
  -- `U` is normal in `T`, so `U = T`
  have hTsoc : T ≤ socle X := le_socle hT
  have hUTn : (U.subgroupOf T).Normal := by
    constructor
    intro v hv g
    rw [mem_subgroupOf] at hv ⊢
    have := hUn.conj_mem ⟨(v : X), hU hv⟩ (mem_subgroupOf.2 hv) ⟨(g : X), hTsoc g.2⟩
    exact mem_subgroupOf.1 this
  haveI := hTs.2.1
  rcases hUTn.eq_bot_or_eq_top with h | h
  · have : (⟨(u : X), huT⟩ : T) ∈ U.subgroupOf T := mem_subgroupOf.2 u.2
    rw [h, mem_bot] at this
    exact hu1 (congrArg Subtype.val this)
  · exact hne (le_antisymm hUT (subgroupOf_eq_top.1 h))

end Kourovka.Blueprint
