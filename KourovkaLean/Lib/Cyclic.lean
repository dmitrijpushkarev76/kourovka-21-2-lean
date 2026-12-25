import KourovkaLean.Item1.Lemma1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Int.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Fixed-point-free actions of `p`-groups, `p` odd

(E3) of TEXT I: a `p`-group, `p` odd, acting on a nontrivial `p'`-group so that nonidentity elements
have no nontrivial fixed points is cyclic. It is proved here, inside an ambient finite group.
-/

universe u

namespace Kourovka

/-- `(x u)^n = x^n u^n d^{n(n-1)/2}` when `u x = x u d` and `d` commutes with `x` and `u`. -/
theorem mul_pow_of_central {G : Type u} [Group G] {x u d : G} (h : u * x = x * u * d)
    (hx : Commute d x) (hu : Commute d u) (n : ℕ) :
    (x * u) ^ n = x ^ n * u ^ n * d ^ (n.choose 2) := by
  have h1 : ∀ n : ℕ, u ^ n * x = x * u ^ n * d ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc u ^ (n + 1) * x = u ^ n * (u * x) := by rw [pow_succ, mul_assoc]
        _ = (u ^ n * x) * (u * d) := by rw [h]; simp only [mul_assoc]
        _ = x * u ^ n * (d ^ n * u) * d := by rw [ih]; simp only [mul_assoc]
        _ = x * u ^ (n + 1) * d ^ (n + 1) := by
          rw [(hu.pow_left n).eq, pow_succ, pow_succ]; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    calc (x * u) ^ (n + 1) = x ^ n * u ^ n * (d ^ n.choose 2 * x) * u := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = x ^ n * (u ^ n * x) * (d ^ n.choose 2 * u) := by
          rw [(hx.pow_left _).eq]; simp only [mul_assoc]
      _ = x ^ n * (x * u ^ n * d ^ n) * (u * d ^ n.choose 2) := by
          rw [h1, (hu.pow_left _).eq]
      _ = x ^ (n + 1) * u ^ n * (d ^ n * u) * d ^ n.choose 2 := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = x ^ (n + 1) * u ^ (n + 1) * (d ^ n * d ^ n.choose 2) := by
          rw [(hu.pow_left n).eq, pow_succ u]; simp only [mul_assoc]
      _ = _ := by
          rw [← pow_add, Nat.choose_succ_succ' n 1, Nat.choose_one_right]

/-- In a finite `p`-group, `p`-th powers lie in every maximal subgroup. -/
theorem pow_mem_of_isCoatom {p : ℕ} [hp : Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) {M : Subgroup P} (hM : IsCoatom M) (x : P) : x ^ p ∈ M := by
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hsimple : ∀ y : P ⧸ M, y ^ p = 1 := by
    have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
    -- `P ⧸ M` has no proper nontrivial subgroups
    have hbt : ∀ R : Subgroup (P ⧸ M), R = ⊥ ∨ R = ⊤ := by
      intro R
      have h1 : M ≤ R.comap (QuotientGroup.mk' M) := by
        intro y hy
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]
        exact R.one_mem
      rcases eq_or_lt_of_le h1 with h2 | h2
      · left
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) R, ← h2,
          QuotientGroup.map_mk'_self]
      · right
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) R,
          hM.2 _ h2, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
    intro y
    by_contra hy
    rcases hbt (Subgroup.zpowers (y ^ p)) with h1 | h1
    · exact hy (Subgroup.zpowers_eq_bot.1 h1)
    · have h2 : y ∈ Subgroup.zpowers (y ^ p) := h1 ▸ Subgroup.mem_top y
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
      obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.1 hQ y
      have h3 : y ^ ((p : ℤ) * k - 1) = 1 := by
        rw [zpow_sub_one, zpow_mul, zpow_natCast, hk, mul_inv_cancel]
      have h4 := orderOf_dvd_iff_zpow_eq_one.2 h3
      have hj0 : j ≠ 0 := by
        rintro rfl
        rw [pow_zero, orderOf_eq_one_iff] at hj
        exact hy (by rw [hj, one_pow])
      have h5 : (p : ℤ) ∣ (p : ℤ) * k - 1 := by
        refine dvd_trans ?_ h4
        rw [hj]
        exact_mod_cast dvd_pow_self p hj0
      have h6 : (p : ℤ) ∣ 1 := by
        have := dvd_sub (dvd_mul_right (p : ℤ) k) h5
        simpa using this
      exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h6)
  have h1 := hsimple (QuotientGroup.mk x)
  rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1

/-- A `p`-group, `p` odd, in which commuting elements of order dividing `p` generate cyclic groups,
is cyclic. -/
theorem isCyclic_of_no_rank_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ∀ (P : Type u) [Group P] [Finite P], IsPGroup p P → Nat.card P = n →
      (∀ a b : P, a ^ p = 1 → b ^ p = 1 → a ≠ 1 → a * b = b * a → b ∈ Subgroup.zpowers a) →
      IsCyclic P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hP hn hyp
  rcases subsingleton_or_nontrivial P with hs | hs
  · infer_instance
  -- subgroups inherit the hypothesis
  have hsub : ∀ Q : Subgroup P, Q ≠ ⊤ → IsCyclic Q := by
    intro Q hQ
    refine ih _ ?_ Q (hP.to_subgroup Q) rfl fun a b ha hb ha1 hab ↦ ?_
    · rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group Q) fun h ↦
        hQ (Subgroup.eq_top_of_card_eq Q h)
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hyp a b (by simpa using congrArg Subtype.val ha)
        (by simpa using congrArg Subtype.val hb) (fun h ↦ ha1 (Subtype.ext h))
        (congrArg Subtype.val hab))
      exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  -- a central element `z` of order `p`; every element of order `p` is a power of it
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.center P, orderOf z = p := by
    have := hP.center_nontrivial
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hP.to_subgroup (Subgroup.center P))
    have h1 : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card
    refine exists_prime_orderOf_dvd_card' p (hk ▸ dvd_pow_self p ?_)
    rintro rfl
    rw [hk, pow_zero] at h1
    exact lt_irrefl _ h1
  have hz1 : (z : P) ≠ 1 := fun h ↦ by
    have : z = 1 := Subtype.ext h
    rw [this, orderOf_one] at hz
    exact hp.out.one_lt.ne hz
  have hzp : (z : P) ^ p = 1 := by
    rw [← hz, ← Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]
  have hord : ∀ u : P, u ^ p = 1 → u ∈ Subgroup.zpowers (z : P) := fun u hu ↦
    hyp z u hzp hu hz1 (Subgroup.mem_center_iff.1 z.property u).symm
  have hcen : ∀ u : P, u ^ p = 1 → ∀ y, Commute u y := fun u hu y ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hord u hu)
    exact (show Commute (z : P) y from (Subgroup.mem_center_iff.1 z.property y).symm).zpow_left k
  -- a maximal subgroup `M`, normal of index `p`, cyclic
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_ne_top
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  obtain ⟨⟨a, haM⟩, ha⟩ := (hsub M hM.1).exists_generator
  have hMa : ∀ y, y ∈ M ↔ y ∈ Subgroup.zpowers a := by
    intro y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨y, hy⟩)
      exact Subgroup.mem_zpowers_iff.2 ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact M.zpow_mem haM k
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra h
    push Not at h
    exact hM.1 ((Subgroup.eq_top_iff' M).2 h)
  -- a subgroup containing `M` and `x` is everything
  have htop : ∀ Q : Subgroup P, M ≤ Q → x ∈ Q → Q = ⊤ := fun Q h1 h2 ↦
    hM.2 Q (lt_of_le_of_ne h1 fun h ↦ hx (h ▸ h2))
  have hcyc : Subgroup.zpowers x = ⊤ → IsCyclic P := fun h ↦
    ⟨x, fun y ↦ by
      have : y ∈ Subgroup.zpowers x := by rw [h]; exact Subgroup.mem_top y
      exact this⟩
  by_cases hxM : M ≤ Subgroup.zpowers x
  · exact hcyc (htop _ hxM (Subgroup.mem_zpowers x))
  exfalso
  have hxp : x ^ p ∈ M := pow_mem_of_isCoatom hP hM x
  -- `x ^ p = a ^ (p i)`
  obtain ⟨i, hi⟩ : ∃ i : ℤ, x ^ p = a ^ ((p : ℤ) * i) := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 ((hMa _).1 hxp)
    by_cases hpj : (p : ℤ) ∣ j
    · obtain ⟨i, rfl⟩ := hpj
      exact ⟨i, hj.symm⟩
    exfalso
    refine hxM fun y hy ↦ ?_
    -- `a` is a power of `a ^ j = x ^ p`
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP a
    have hco : IsCoprime j (orderOf a : ℤ) := by
      rw [hk]; push_cast
      exact ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hpj).symm.pow_right
    obtain ⟨s, t, hst⟩ := hco
    have h1 : a = (x ^ p) ^ s := by
      calc a = a ^ (s * j + t * orderOf a) := by rw [hst, zpow_one]
        _ = (a ^ j) ^ s := by
          rw [zpow_add, mul_comm t, zpow_mul a (orderOf a : ℤ), zpow_natCast, pow_orderOf_eq_one,
            one_zpow, mul_one, mul_comm s, zpow_mul]
        _ = _ := by rw [hj]
    have h2 : a ∈ Subgroup.zpowers x := by
      rw [h1]
      exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) p) s
    exact (Subgroup.zpowers_le.2 h2) ((hMa y).1 hy)
  -- `x` commutes with `a ^ p`
  have hcomm : Commute x (a ^ p) := by
    let Q := Subgroup.zpowers x ⊔ Subgroup.zpowers (a ^ p)
    have hxQ : x ∈ Q := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
    have haQ : a ^ p ∈ Q := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    by_cases hQ : Q = ⊤
    · -- `a ^ p` lies in every maximal subgroup, so `⟨x⟩` is already everything
      exfalso
      have hxt : Subgroup.zpowers x ≠ ⊤ := fun h ↦ hxM (h ▸ le_top)
      obtain ⟨M', hM', hxM'⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left hxt
      refine hM'.1 (top_le_iff.1 (hQ ▸ sup_le hxM' ?_))
      exact Subgroup.zpowers_le.2 (pow_mem_of_isCoatom hP hM' a)
    · have := hsub Q hQ
      have h1 := (IsCyclic.commGroup (α := Q)).mul_comm ⟨x, hxQ⟩ ⟨a ^ p, haQ⟩
      exact congrArg Subtype.val h1
  -- `y = x a⁻ⁱ` has order dividing `p`, so it is a power of `z ∈ M`
  let u := a ^ (-i)
  have huM : u ∈ M := M.zpow_mem haM _
  have hMc : ∀ s ∈ M, ∀ t ∈ M, Commute s t := by
    intro s hs t ht
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((hMa s).1 hs)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((hMa t).1 ht)
    exact ((Commute.refl a).zpow_zpow k l)
  have hup : u ^ p = (a ^ p) ^ (-i) := by
    rw [← zpow_natCast u, ← zpow_mul, ← zpow_natCast a, ← zpow_mul, mul_comm]
  have hxu : Commute x (u ^ p) := by rw [hup]; exact hcomm.zpow_right _
  let e := u⁻¹ * (x⁻¹ * u * x)
  have hexM : x⁻¹ * u * x ∈ M := by simpa using hMn.conj_mem u huM x⁻¹
  have hep : e ^ p = 1 := by
    rw [(hMc _ (M.inv_mem huM) _ hexM).mul_pow]
    have h1 : (x⁻¹ * u * x) ^ p = u ^ p := by
      have h2 : (x⁻¹ * u * x) ^ p = x⁻¹ * u ^ p * x := by
        simpa using conj_pow (i := p) (a := x⁻¹) (b := u)
      rw [h2, mul_assoc, ← hxu.eq, inv_mul_cancel_left]
    rw [h1, inv_pow, inv_mul_cancel]
  have hy : (x * u) ^ p = 1 := by
    rw [mul_pow_of_central (d := e) (by simp only [e]; group) (hcen e hep x) (hcen e hep u) p]
    have h1 : p ∣ p.choose 2 := Nat.Prime.dvd_choose_self hp.out two_ne_zero
      (lt_of_le_of_ne hp.out.two_le hp2.symm)
    obtain ⟨q, hq⟩ := h1
    rw [hq, pow_mul, hep, one_pow, mul_one, hup, hi, zpow_mul, zpow_natCast, ← zpow_add,
      add_neg_cancel, zpow_zero]
  have hzM : (z : P) ∈ M := by
    have hMb : M ≠ ⊥ := fun h ↦ hxM (h ▸ bot_le)
    have hMnt : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).2 hMb
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hP.to_subgroup M)
    have h1 : 1 < Nat.card M := Finite.one_lt_card
    obtain ⟨m, hm⟩ : ∃ m : M, orderOf m = p := by
      refine exists_prime_orderOf_dvd_card' p (hk ▸ dvd_pow_self p ?_)
      rintro rfl
      rw [hk, pow_zero] at h1
      exact lt_irrefl _ h1
    have hm1 : (m : P) ≠ 1 := fun h ↦ by
      have : m = 1 := Subtype.ext h
      rw [this, orderOf_one] at hm
      exact hp.out.one_lt.ne hm
    have hmp : (m : P) ^ p = 1 := by
      rw [← hm, ← Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]
    exact (Subgroup.zpowers_le.2 m.property) (hyp m z hmp hzp hm1 (hcen m hmp z))
  have h1 : x * u ∈ M := (Subgroup.zpowers_le.2 hzM) (hord _ hy)
  exact hx (by simpa using M.mul_mem h1 (M.inv_mem huM))

/-- The partition argument for `C_p × C_p`: if `a`, `b` commute, have `p`-th power 1, and the
elements `a ^ j`, `0 < j < p`, and `a ^ t b` fix only `1` in the abelian group `M`, then `M` has
exponent dividing `p`. -/
theorem rank_two_sum {P M : Type*} [Group P] [CommGroup M] (φ : P →* MulAut M) {p : ℕ}
    (hp : 0 < p) {a b : P} (ha : a ^ p = 1) (hb : b ^ p = 1) (hab : Commute a b)
    (h1 : ∀ j, 0 < j → j < p → ∀ v, φ (a ^ j) v = v → v = 1)
    (h2 : ∀ t, ∀ v, φ (a ^ t * b) v = v → v = 1) (v : M) : v ^ p = 1 := by
  have key : ∀ y : P, y ^ p = 1 → (∀ v, φ y v = v → v = 1) →
      ∀ v, ∏ i ∈ Finset.range p, φ (y ^ i) v = 1 := by
    intro y hy hfix v
    apply hfix
    have h3 := Finset.prod_range_succ (fun i ↦ φ (y ^ i) v) p
    rw [Finset.prod_range_succ', hy, pow_zero] at h3
    rw [map_prod]
    simpa [pow_succ'] using mul_right_cancel h3
  have h3 : ∏ t ∈ Finset.range p, ∏ j ∈ Finset.range p, φ ((a ^ t * b) ^ j) v = 1 := by
    refine Finset.prod_eq_one fun t _ ↦ key _ ?_ (h2 t) v
    rw [(hab.pow_left t).mul_pow, hb, mul_one, ← pow_mul, mul_comm, pow_mul, ha, one_pow]
  rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.2 hp)] at h3
  · simpa using h3
  · intro j hj hj0
    have h4 := key (a ^ j) (by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow])
      (h1 j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj)) (φ (b ^ j) v)
    rw [← h4]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [(hab.pow_left t).mul_pow, ← pow_mul, mul_comm t j, pow_mul, map_mul]
    rfl

open scoped IsMulCommutative in
/-- (E3), inside a finite group: a `p`-subgroup `P`, `p` odd, normalizing a nontrivial subgroup `R`
of order prime to `p`, such that a nontrivial element of `P` commutes with no nontrivial element
of `R`, is cyclic. -/
theorem isCyclic_of_fixedPointFree {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (P R : Subgroup G) (hP : IsPGroup p P) (hR : R ≠ ⊥) (hpR : ¬ p ∣ Nat.card R)
    (hn : ∀ y ∈ P, ∀ r ∈ R, y * r * y⁻¹ ∈ R)
    (hfree : ∀ y ∈ P, y ≠ 1 → ∀ r ∈ R, y * r = r * y → r = 1) : IsCyclic P := by
  classical
  refine isCyclic_of_no_rank_two hp2 _ P hP rfl fun a b hap hbp ha1 hab ↦ ?_
  by_contra hba
  -- `P` acts on the Sylow `q`-subgroups of `R` and fixes one of them
  have hRc : Nat.card R ≠ 1 := fun h ↦ hR (Subgroup.card_eq_one.1 h)
  let q := (Nat.card R).minFac
  have hq : q.Prime := Nat.minFac_prime hRc
  have := Fact.mk hq
  let conj : P →* MulAut R :=
    { toFun := fun y ↦
        { toFun := fun r ↦ ⟨y * r * (y : G)⁻¹, hn y y.property r r.property⟩
          invFun := fun r ↦ ⟨(y : G)⁻¹ * r * y, by
            simpa using hn _ (P.inv_mem y.property) r r.property⟩
          left_inv := fun r ↦ Subtype.ext (by simp [mul_assoc])
          right_inv := fun r ↦ Subtype.ext (by simp [mul_assoc])
          map_mul' := fun r s ↦ Subtype.ext (by simp [mul_assoc]) }
      map_one' := by ext; simp
      map_mul' := fun y y' ↦ by ext; simp [mul_assoc] }
  have hconj : ∀ y r, ((conj y r : R) : G) = y * r * (y : G)⁻¹ := fun _ _ ↦ rfl
  let act : MulAction P (Sylow q R) := MulAction.compHom _ conj
  have hact : ∀ (y : P) (Q : Sylow q R), y • Q = conj y • Q := fun _ _ ↦ rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : Sylow q R, ∀ y : P, conj y • Q = Q := by
    have h1 := hP.card_modEq_card_fixedPoints (Sylow q R)
    have h2 : ¬ p ∣ Nat.card (Sylow q R) := by
      obtain ⟨Q⟩ : Nonempty (Sylow q R) := inferInstance
      exact fun h ↦ hpR (h.trans (Q.card_dvd_index.trans (Subgroup.index_dvd_card _)))
    have h3 : Nat.card (MulAction.fixedPoints P (Sylow q R)) ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact h2 (Nat.modEq_zero_iff_dvd.1 h1)
    obtain ⟨⟨Q, hQ⟩⟩ := (Nat.card_ne_zero.1 h3).1
    exact ⟨Q, hQ⟩
  -- the centre `V` of `Q`, a nontrivial abelian group with an action of `P`
  have hQnt : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot _).2
    (Q.ne_bot_of_dvd_card (Nat.minFac_dvd _))
  have hZnt : Nontrivial (Subgroup.center Q) := Q.isPGroup.center_nontrivial
  let V : Subgroup R := (Subgroup.center Q).map (Q : Subgroup R).subtype
  have hVcomm : IsMulCommutative V := inferInstance
  have hQm : ∀ (y : P) (r : R), r ∈ Q → conj y r ∈ Q := by
    intro y r hr
    have h1 : conj y • r ∈ ((conj y • Q : Sylow q R) : Subgroup R) :=
      Subgroup.smul_mem_pointwise_smul _ _ _ hr
    rw [hQ y] at h1
    exact h1
  have hVm : ∀ (y : P) (r : R), r ∈ V → conj y r ∈ V := by
    rintro y _ ⟨r, hr, rfl⟩
    refine ⟨⟨conj y r, hQm y r r.property⟩, Subgroup.mem_center_iff.2 fun s ↦ ?_, rfl⟩
    have h1 := Subgroup.mem_center_iff.1 hr ⟨conj y⁻¹ s, hQm y⁻¹ s s.property⟩
    refine Subtype.ext ?_
    have h2 := congrArg (conj y) (congrArg Subtype.val h1)
    simp only [Subgroup.coe_mul, map_mul] at h2
    have h3 : conj y (conj y⁻¹ s) = s := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    simpa [h3] using h2
  have hVnt : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).2 fun h ↦
    (Subgroup.nontrivial_iff_ne_bot _).1 hZnt
      ((Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)).1 h)
  let φ : P →* MulAut V :=
    { toFun := fun y ↦
        { toFun := fun r ↦ ⟨conj y r, hVm y r r.property⟩
          invFun := fun r ↦ ⟨conj y⁻¹ r, hVm y⁻¹ r r.property⟩
          left_inv := fun r ↦ Subtype.ext (Subtype.ext (by simp))
          right_inv := fun r ↦ Subtype.ext (Subtype.ext (by simp))
          map_mul' := fun r s ↦ Subtype.ext (map_mul (conj y) _ _) }
      map_one' := by ext; simp
      map_mul' := fun y y' ↦ by ext; simp }
  have hfix : ∀ y : P, y ≠ 1 → ∀ v : V, φ y v = v → v = 1 := by
    intro y hy v hv
    have h1 : (y : G) * ((v : R) : G) * (y : G)⁻¹ = ((v : R) : G) :=
      congrArg (fun v : V ↦ ((v : R) : G)) hv
    have h2 := hfree y y.property (fun h ↦ hy (Subtype.ext h)) _ (v : R).property
      (mul_inv_eq_iff_eq_mul.1 h1)
    exact Subtype.ext (Subtype.ext h2)
  have hoa : orderOf a = p := orderOf_eq_prime hap ha1
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  have h1 := rank_two_sum φ hp.out.pos hap hbp hab
    (fun j h0 hj ↦ hfix _ (pow_ne_one_of_lt_orderOf h0.ne' (hoa ▸ hj)))
    (fun t ↦ hfix _ fun h ↦ hba (by
      rw [show b = (a ^ t)⁻¹ from (inv_eq_of_mul_eq_one_right h).symm]
      exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) t))) v
  have h2 : orderOf v = p := orderOf_eq_prime h1 hv
  exact hpR ((h2 ▸ orderOf_dvd_natCard v).trans (Subgroup.card_subgroup_dvd_card V))

end Kourovka
