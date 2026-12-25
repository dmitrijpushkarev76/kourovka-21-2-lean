import KourovkaLean.TrackB.Adj2

/-!
# Vol. II, Part III: `III_adjacency_small`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Eigen

set_option maxRecDepth 100000

theorem selfCent_of {S : Type} [Group S] [Finite S] {u : ℕ} (hu : u.Prime)
    (h : ∀ x : S, orderOf x = u → Nat.card (centralizer {x}) ∣ u) : SelfCent S u := by
  intro x hx
  have h1 : zpowers x ≤ centralizer {x} := by
    rw [zpowers_le, mem_centralizer_singleton_iff]
  refine (Subgroup.eq_of_le_of_card_ge h1 ?_).symm
  rw [Nat.card_zpowers, hx]
  exact Nat.le_of_dvd hu.pos (h x hx)

/-- In `SL_N(2)`: elements of order `ab` need `N ≥ ord_a(2) + ord_b(2)` or `lcm`. -/
theorem no_ab_aux {F : Type} [Field F] [Finite F] (hF : Nat.card F = 2) (K : Type) [Field K]
    [IsAlgClosed K] [Algebra F K] [CharP K 2] {N a b oa ob : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hoa : orderOf (2 : ZMod a) = oa)
    (hob : orderOf (2 : ZMod b) = ob) (h2a : a ≠ 2) (h2b : b ≠ 2) (h1 : N < oa + ob)
    (h2 : N < Nat.lcm oa ob) (y : Matrix.SpecialLinearGroup (Fin N) F) : orderOf y ≠ a * b := by
  classical
  intro hy
  have hσ : ∀ c : K, iterateFrobenius K 2 1 c = c ^ 2 := fun c ↦ by rw [iterateFrobenius_def, pow_one]
  have hσF : ∀ c : F, iterateFrobenius K 2 1 (algebraMap F K c) = algebraMap F K c := by
    intro c
    haveI := Fintype.ofFinite F
    have h3 : c ^ 2 = c := by
      conv_lhs => rw [← hF, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card c
    rw [hσ, ← map_pow, h3]
  obtain ⟨f, hfd⟩ : ∃ f, f = toEnd F K N y := ⟨_, rfl⟩
  have hof : orderOf f = a * b := by
    rw [← hy, hfd]; exact orderOf_injective _ toEnd_injective y
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : K) ≠ 0 := by
    intro p hp hp2 h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 ((CharP.cast_eq_zero_iff K 2 p).1 h)).symm
  have hne : ((orderOf f : ℕ) : K) ≠ 0 := by
    rw [hof]; push_cast; exact mul_ne_zero (hodd a ha h2a) (hodd b hb h2b)
  have hclos : ∀ i : ℕ, ∀ c, f.HasEigenvalue c → f.HasEigenvalue (c ^ 2 ^ i) := by
    intro i
    induction i with
    | zero => intro c h; simpa using h
    | succ i ih =>
      intro c h
      obtain ⟨v, hv⟩ := (ih c h).exists_hasEigenvector
      rw [hfd] at hv
      have h3 := je_SL hσF y y ⟨v, hv.2, Module.End.mem_eigenspace_iff.1 hv.1,
        Module.End.mem_eigenspace_iff.1 hv.1⟩
      rw [hσ, ← pow_mul, ← pow_succ] at h3
      obtain ⟨w, hw, hw1, -⟩ := h3
      rw [hfd]
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hw1, hw⟩
  have hroots : ∀ T : Finset K, (∀ c ∈ T, f.HasEigenvalue c) → T.card ≤ N := by
    intro T hT
    have h3 : T.val ≤ f.charpoly.roots := by
      rw [Multiset.le_iff_subset T.nodup]
      intro c hc
      rw [Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero,
        ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact hT c hc
    have h4 := (Multiset.card_le_card h3).trans (Polynomial.card_roots' _)
    rwa [LinearMap.charpoly_natDegree, Module.finrank_fin_fun] at h4
  obtain ⟨μ, hμ, hμa⟩ := Module.End.exists_hasEigenvalue_pow_dvd_orderOf hne ha one_pos
    (by rw [hof, pow_one]; exact Dvd.intro b rfl)
  obtain ⟨ν, hν, hνb⟩ := Module.End.exists_hasEigenvalue_pow_dvd_orderOf hne hb one_pos
    (by rw [hof, pow_one]; exact Dvd.intro_left a rfl)
  rw [pow_one] at hμa hνb
  have hpow : ∀ c, f.HasEigenvalue c → orderOf c ∣ a * b := fun c hc ↦
    orderOf_dvd_of_pow_eq_one (Module.End.pow_eq_one_of_hasEigenvalue
      (by rw [← hof, pow_orderOf_eq_one]) hc)
  have hord : ∀ c (i : ℕ), f.HasEigenvalue c → orderOf (c ^ 2 ^ i) = orderOf c := by
    intro c i hc
    refine Nat.Coprime.orderOf_pow ?_
    refine Nat.Coprime.pow_right i (Nat.Coprime.coprime_dvd_left (hpow c hc) ?_)
    exact Nat.Coprime.mul_left ((Nat.coprime_primes ha Nat.prime_two).2 h2a)
      ((Nat.coprime_primes hb Nat.prime_two).2 h2b)
  have hinj : ∀ c (p : ℕ), p.Prime → p ≠ 2 → f.HasEigenvalue c → p ∣ orderOf c → ∀ i j : ℕ,
      c ^ 2 ^ i = c ^ 2 ^ j → i ≡ j [MOD orderOf (2 : ZMod p)] := by
    intro c p hp hp2 hc hpc i j h
    haveI := Fact.mk hp
    have h0 : orderOf c ≠ 0 := by
      intro h0
      have := hpow c hc
      rw [h0, zero_dvd_iff] at this
      exact (Nat.mul_pos ha.pos hb.pos).ne' this
    have h3 : 2 ^ i ≡ 2 ^ j [MOD p] := by
      have := (zpow_eq_iff h0 rfl ((2 ^ i : ℕ) : ℤ) ((2 ^ j : ℕ) : ℤ)).1 (by
        rw [zpow_natCast, zpow_natCast]; exact h)
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff] at this
      exact this.of_dvd hpc
    have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
    push_cast at h4
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
    have h5 : (Units.mk0 (2 : ZMod p) h20) ^ i = (Units.mk0 (2 : ZMod p) h20) ^ j :=
      Units.ext (by simpa using h4)
    have h6 := pow_eq_pow_iff_modEq.1 h5
    rwa [← orderOf_units, Units.val_mk0] at h6
  -- orbits
  have hcard : ∀ c m, f.HasEigenvalue c →
      (∀ i j : ℕ, i < m → j < m → c ^ 2 ^ i = c ^ 2 ^ j → i = j) →
      ((Finset.range m).image fun i ↦ c ^ 2 ^ i).card = m := by
    intro c m _ h
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact h i j (by simpa using hi) (by simpa using hj) hij
  have hA := hcard μ oa hμ fun i j hi hj h ↦
    Nat.ModEq.eq_of_lt_of_lt (hoa ▸ hinj μ a ha h2a hμ hμa i j h) hi hj
  have hB := hcard ν ob hν fun i j hi hj h ↦
    Nat.ModEq.eq_of_lt_of_lt (hob ▸ hinj ν b hb h2b hν hνb i j h) hi hj
  by_cases hdis : Disjoint ((Finset.range oa).image fun i ↦ μ ^ 2 ^ i)
      ((Finset.range ob).image fun i ↦ ν ^ 2 ^ i)
  · have h3 := hroots (((Finset.range oa).image fun i ↦ μ ^ 2 ^ i) ∪
      ((Finset.range ob).image fun i ↦ ν ^ 2 ^ i)) (by
        intro c hc
        rcases Finset.mem_union.1 hc with h | h
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hclos i _ hμ
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hclos i _ hν)
    rw [Finset.card_union_of_disjoint hdis, hA, hB] at h3
    omega
  · rw [Finset.not_disjoint_iff] at hdis
    obtain ⟨c, h3, h4⟩ := hdis
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h3
    obtain ⟨j, -, h5⟩ := Finset.mem_image.1 h4
    have h6 : b ∣ orderOf μ := by rw [← hord μ i hμ, ← h5, hord ν j hν]; exact hνb
    have h7 := hcard μ (Nat.lcm oa ob) hμ fun i j hi hj h ↦ by
      refine Nat.ModEq.eq_of_lt_of_lt (m := Nat.lcm oa ob) ?_ hi hj
      have k1 := hoa ▸ hinj μ a ha h2a hμ hμa i j h
      have k2 := hob ▸ hinj μ b hb h2b hμ h6 i j h
      rcases Nat.le_total i j with hle | hle
      · exact (Nat.modEq_iff_dvd' hle).2 (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hle).1 k1)
          ((Nat.modEq_iff_dvd' hle).1 k2))
      · exact ((Nat.modEq_iff_dvd' hle).2 (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hle).1 k1.symm)
          ((Nat.modEq_iff_dvd' hle).1 k2.symm))).symm
    have h8 := hroots ((Finset.range (Nat.lcm oa ob)).image fun i ↦ μ ^ 2 ^ i) (by
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      exact hclos i _ hμ)
    rw [h7] at h8
    omega

theorem no_ab {F : Type} [Field F] [Finite F] (hF : Nat.card F = 2) {N a b oa ob : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hoa : orderOf (2 : ZMod a) = oa)
    (hob : orderOf (2 : ZMod b) = ob) (h2a : a ≠ 2) (h2b : b ≠ 2) (h1 : N < oa + ob)
    (h2 : N < Nat.lcm oa ob) (y : Matrix.SpecialLinearGroup (Fin N) F) : orderOf y ≠ a * b := by
  haveI : CharP F 2 := charP_of_card (k := 1) Nat.prime_two (by rw [hF, pow_one])
  haveI : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  exact no_ab_aux hF (AlgebraicClosure F) ha hb hab hoa hob h2a h2b h1 h2 y

/-- The same in `PSL_N(2)`. -/
theorem no_ab_PSL {d : ValidLieTypeIndex} {n : ℕ} {q : PrimePower} (hd : d.val = .A n q)
    (hq : q.card = 2) {a b oa ob : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hoa : orderOf (2 : ZMod a) = oa)
    (hob : orderOf (2 : ZMod b) = ob) (h2a : a ≠ 2) (h2b : b ≠ 2) (h1 : n + 1 < oa + ob)
    (h2 : n + 1 < Nat.lcm oa ob) : Nonadjacent d.Group a b := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d n q hd
  rw [hq] at hF
  rintro ⟨z, hz⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e z)
  have hcen : ∀ c ∈ center (Matrix.SpecialLinearGroup (Fin (n + 1)) F), c = 1 := by
    intro c hc
    obtain ⟨r, hr, h3⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    haveI := Fintype.ofFinite F
    have hr1 : r = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one r hr0
      rwa [← Nat.card_eq_fintype_card, hF, show 2 - 1 = 1 from rfl, pow_one] at this
    rw [hr1, map_one] at h3
    exact Subtype.ext h3.symm
  refine no_ab hF ha hb hab hoa hob h2a h2b h1 h2 y ?_
  rw [← hz, ← MulEquiv.orderOf_eq e z, ← hy]
  refine orderOf_eq_orderOf_iff.2 fun k ↦ ?_
  constructor
  · intro h; rw [← QuotientGroup.mk_pow, h]; rfl
  · intro h; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h; exact hcen _ h

theorem ord31 : orderOf (2 : ZMod 31) = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact orderOf_eq_prime (by decide) (by decide)
theorem ord127 : orderOf (2 : ZMod 127) = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem ord17 : orderOf (2 : ZMod 17) = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
theorem ord5 : orderOf (2 : ZMod 5) = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

theorem iii_adjacency_small : III_adjacency_small := by
  intro hO hS d hd
  haveI := finite_lie hO d
  have hc := hO d
  have hp2 : ∀ q : PrimePower, q.card = 2 → q.p = 2 := fun q hq ↦ by
    have h1 : q.p ∣ 2 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  -- the centralizers for `B`, `D`, `²D`
  have cent : ∀ n q, (d.val = .B n q ∧ 3 ≤ n ∨ d.val = .D n q ∨ d.val = .twistedD n q) →
      q.card = 2 → ∀ u e, u.Prime → orderOf (2 : ZMod u) = e → n < Nat.lcm 2 e →
      2 * n ≤ Nat.lcm 2 e + 4 → ∀ x : d.Group, orderOf x = u →
        Nat.card (centralizer {x}) ∣ centOrder d.val e := by
    intro n q hdq hq u e hu he h1 h2 x hx
    have hfo : d.val.fieldOrder = 2 := by
      rcases hdq with ⟨h, -⟩ | h | h <;> rw [h] <;> simpa using hq
    have h3 : ((d.val.fieldOrder : ℕ) : ZMod u) = 2 := by rw [hfo]; norm_num
    have := iii_centralizers_BD hO hS d n ⟨q, hp2 q hq, hdq⟩ u x hu hx
    rw [h3, he] at this
    exact this h1 h2
  cases hdv : d.val with
  | A n q =>
    rw [hdv] at hc hd
    have hn : (n = 5 ∨ n = 6) ∧ q.card = 2 := by
      rcases hd with h | ⟨q', h, -⟩
      · exact h
      · cases h
    obtain ⟨hn, hq⟩ := hn
    have hb : ordBase (.A n q) = 2 := by simp only [ordBase, LieTypeIndex.fieldOrder_A, hq]; rfl
    have hdg : diagNumber (.A n q) = 1 := by simp only [diagNumber, hq]; simp
    simp only [lieOrder, inndiagOrder, diagNumber, hq] at hc
    rcases hn with rfl | rfl
    · refine ⟨by norm_num [smallU], ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hc]; simp only [smallU]; decide +kernel
      · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
        have h1 := (iii_centralizers_A d 5 q (.inl hdv) 31 x (by norm_num) hx).2 (by norm_num) (by
          rw [hdv, hb]; exact_mod_cast ord31)
        rw [hdv, hb, hdg, mul_one] at h1
        exact h1
      · rw [hc]; decide +kernel
      · rw [hc]; decide +kernel
      · exact no_ab_PSL hdv hq (by norm_num) (by norm_num) (by norm_num) ord5 ord_seven (by norm_num)
          (by norm_num) (by norm_num) (by decide)
      · rintro ⟨q', h⟩; cases h
    · refine ⟨by norm_num [smallU], ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [hc]; simp only [smallU]; decide +kernel
      · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
        have h1 := (iii_centralizers_A d 6 q (.inl hdv) 127 x (by norm_num) hx).1 (by
          rw [hdv, hb]; exact_mod_cast ord127)
        rw [hdv, hb, hdg, mul_one] at h1
        change _ ∣ 127
        simpa using h1
      · rintro ⟨q', h | h | h⟩ <;> cases h
      · rw [hc]; decide +kernel
      · rw [hc]; decide +kernel
      · exact no_ab_PSL hdv hq (by norm_num) (by norm_num) (by norm_num) ord31 ord_seven (by norm_num)
          (by norm_num) (by norm_num) (by decide)
  | twistedD n q =>
    rw [hdv] at hc hd
    obtain ⟨rfl, hq⟩ : n = 4 ∧ q.card = 2 := by
      rcases hd with h | ⟨q', h, -⟩
      · exact h
      · cases h
    simp only [lieOrder, inndiagOrder, diagNumber, hq] at hc
    refine ⟨by norm_num [smallU], ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hc]; simp only [smallU]; decide +kernel
    · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
      have h1 := cent 4 q (.inr (.inr hdv)) hq 17 8 (by norm_num) ord17 (by decide) (by decide) x hx
      rw [hdv, show centOrder (.twistedD 4 q) 8 = 17 by simp only [centOrder, hq]; decide +kernel] at h1
      exact h1
    · rw [hc]; decide +kernel
    · rw [hc]; decide +kernel
    · refine nonadj_of_cent (by norm_num) (by norm_num) fun x hx h ↦ ?_
      have h1 := cent 4 q (.inr (.inr hdv)) hq 7 3 (by norm_num) ord_seven (by decide) (by decide) x hx
      rw [hdv, show centOrder (.twistedD 4 q) 3 = 21 by simp only [centOrder, hq]; decide +kernel] at h1
      exact absurd (h.trans h1) (by norm_num)
    · rintro ⟨q', h⟩; cases h
  | D n q =>
    rw [hdv] at hc hd
    obtain ⟨rfl, hq⟩ : n = 4 ∧ q.card = 2 := by
      rcases hd with h | ⟨q', h, -⟩
      · exact h
      · cases h
    simp only [lieOrder, inndiagOrder, diagNumber, hq] at hc
    refine ⟨by norm_num [smallU], ?_, ?_, ?_, ?_⟩
    · rw [hc]; simp only [smallU]; decide +kernel
    · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
      have h1 := cent 4 q (.inr (.inl hdv)) hq 7 3 (by norm_num) ord_seven (by decide) (by decide) x hx
      rw [hdv, show centOrder (.D 4 q) 3 = 7 by simp only [centOrder, hq]; decide +kernel] at h1
      exact h1
    · rintro ⟨q', h | h | h⟩ <;> cases h
    · rintro ⟨q', h⟩; cases h
  | B n q =>
    rw [hdv] at hc hd
    have hn : (n = 3 ∨ n = 4) ∧ q.card = 2 := by
      rcases hd with h | ⟨q', h, h'⟩
      · exact ⟨.inl h.1, h.2⟩
      · injection h with h1 h2; subst h2; exact ⟨.inr h1, h'⟩
    obtain ⟨hn, hq⟩ := hn
    simp only [lieOrder, inndiagOrder, diagNumber, hq] at hc
    rcases hn with rfl | rfl
    · refine ⟨by norm_num [smallU], ?_, ?_, ?_, ?_⟩
      · rw [hc]; simp only [smallU]; decide +kernel
      · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
        have h1 := cent 3 q (.inl ⟨hdv, le_rfl⟩) hq 7 3 (by norm_num) ord_seven (by decide) (by decide) x hx
        rw [hdv, show centOrder (.B 3 q) 3 = 7 by simp only [centOrder, hq]; decide +kernel] at h1
        exact h1
      · rintro ⟨q', h | h | h⟩ <;> cases h
      · rintro ⟨q', h⟩; cases h
    · refine ⟨by norm_num [smallU], ?_, ?_, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hc]; simp only [smallU]; decide +kernel
      · refine selfCent_of (by norm_num [smallU]) fun x hx ↦ ?_
        have h1 := cent 4 q (.inl ⟨hdv, by norm_num⟩) hq 17 8 (by norm_num) ord17 (by decide) (by decide) x hx
        rw [hdv, show centOrder (.B 4 q) 8 = 17 by simp only [centOrder, hq]; decide +kernel] at h1
        exact h1
      · rw [hc]; decide +kernel
      · rw [hc]; decide +kernel
      · refine nonadj_of_cent (by norm_num) (by norm_num) fun x hx h ↦ ?_
        have h1 := cent 4 q (.inl ⟨hdv, by norm_num⟩) hq 7 3 (by norm_num) ord_seven (by decide) (by decide) x hx
        rw [hdv, show centOrder (.B 4 q) 3 = 42 by simp only [centOrder, hq]; decide +kernel] at h1
        exact absurd (h.trans h1) (by norm_num)
      · rintro ⟨q', h⟩; cases h
  | _ =>
    rw [hdv] at hd
    rcases hd with h | ⟨q', h, -⟩
    · exact h.elim
    · cases h

end Kourovka.Blueprint
