import KourovkaLean.TrackA.AltNormalizer
import KourovkaLean.TrackA.PSL2Main

/-!
# Vol. II, Part II, section II.3: Lemma 3.1 (an isolated prime)
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

section
variable {X : Type} [Group X] [Finite X] {p : ℕ}

/-- `C_X(P₀) = P₀` for an isolated prime `p` with `p ∥ |X|`. -/
theorem Isolated.centralizer_eq (hiso : Isolated X p) (hp : p.Prime) (P : Sylow p X)
    (hP : Nat.card P = p) : centralizer (P : Set X) = P := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := isCyclic_of_card_prime (U := (P : Subgroup X)) hp hP
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  have hg' : orderOf (g : X) = p := by rw [Subgroup.orderOf_coe, hg]
  apply le_antisymm
  · intro c hc
    have hcg : c * g = g * c := (mem_centralizer_iff.1 hc g g.2).symm
    have hpow : ∃ k, orderOf c = p ^ k := by
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos c).ne' fun {s} hs hsd ↦ ?_⟩
      by_contra hsp
      refine hiso s hs hsp ⟨g * c ^ (orderOf c / s), orderOf_mul_primes hp hs (Ne.symm hsp) hg'
        (orderOf_pow_orderOf_div (orderOf_pos c).ne' hsd) ?_⟩
      exact ((show Commute c g from hcg).pow_left _).symm.eq
    obtain ⟨k, hk⟩ := hpow
    have h1 : IsPGroup p (zpowers c) := IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
    have h2 : zpowers c ≤ normalizer (P : Set X) := by
      rw [zpowers_le]; exact centralizer_le_normalizer _ hc
    have h3 : IsPGroup p (zpowers c ⊔ P : Subgroup X) := h1.to_sup_of_normal_right' P.isPGroup h2
    have h4 : zpowers c ≤ zpowers c ⊔ P := le_sup_left
    exact (P.maximal_isPGroup.eq_of_ge h3 le_sup_right).le (h4 (mem_zpowers c))
  · intro x hx
    rw [mem_centralizer_iff]
    intro y hy
    have := (IsCyclic.commGroup (α := (P : Subgroup X))).mul_comm ⟨y, hy⟩ ⟨x, hx⟩
    exact congrArg Subtype.val this

/-- An element of order `p` in the Sylow subgroup, and what commutes with it. -/
theorem Isolated.eq_one_of_commute (hiso : Isolated X p) (hp : p.Prime) (hd : p ∣ Nat.card X)
    (hsq : ¬ p ^ 2 ∣ Nat.card X) {N : Subgroup X} (hN : ¬ p ∣ Nat.card N) {y : X}
    (hy : orderOf y = p) : ∀ v ∈ N, y * v = v * y → v = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro v hv hc
  by_contra hv1
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hv1)
  have hsN : s ∣ Nat.card N := by
    have := orderOf_dvd_natCard (⟨v, hv⟩ : N)
    rw [Subgroup.orderOf_mk] at this
    exact hsd.trans this
  have hsp : s ≠ p := by rintro rfl; exact hN hsN
  refine hiso s hs hsp ⟨y * v ^ (orderOf v / s), orderOf_mul_primes hp hs hsp.symm hy
    (orderOf_pow_orderOf_div (orderOf_pos v).ne' hsd) ?_⟩
  exact ((show Commute y v from hc).pow_right _).eq

theorem Isolated.card_modEq (hiso : Isolated X p) (hp : p.Prime) (hd : p ∣ Nat.card X)
    (hsq : ¬ p ^ 2 ∣ Nat.card X) (N : Subgroup X) (hNn : N.Normal) (hN : ¬ p ∣ Nat.card N) :
    Nat.card N ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := X) p hd
  exact card_modEq_one N hp y hy (hiso.eq_one_of_commute hp hd hsq hN hy)

theorem Isolated.isNilpotent (hT : Ext_Thompson) (hiso : Isolated X p) (hp : p.Prime)
    (hd : p ∣ Nat.card X) (hsq : ¬ p ^ 2 ∣ Nat.card X) (N : Subgroup X) (hNn : N.Normal)
    (hN : ¬ p ∣ Nat.card N) : Group.IsNilpotent N := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := X) p hd
  have hfix := hiso.eq_one_of_commute hp hd hsq hN hy
  have hfree : ∀ x : N, (MulAut.conjNormal y : MulAut N) x = x → x = 1 := by
    intro x hx
    have h1 : y * x * y⁻¹ = x := by simpa using congrArg (Subtype.val : N → X) hx
    exact Subtype.ext (hfix x x.2 (mul_inv_eq_iff_eq_mul.1 h1))
  have h1 : orderOf (MulAut.conjNormal y : MulAut N) ∣ p := hy ▸ orderOf_map_dvd _ y
  rcases (Nat.dvd_prime hp).1 h1 with h | h
  · have h2 : ∀ x : N, x = 1 := fun x ↦ hfree x (by rw [orderOf_eq_one_iff.1 h]; rfl)
    haveI : Subsingleton N := ⟨fun a b ↦ (h2 a).trans (h2 b).symm⟩
    infer_instance
  · exact hT N _ (h ▸ hp) hfree

theorem Isolated.sylow_modEq (hT : Ext_Thompson) (hiso : Isolated X p) (hp : p.Prime)
    (hd : p ∣ Nat.card X) (hsq : ¬ p ^ 2 ∣ Nat.card X) (N : Subgroup X) (hNn : N.Normal)
    (hN : ¬ p ∣ Nat.card N) {s : ℕ} (hs : s.Prime) (R : Sylow s N) :
    Nat.card R ≡ 1 [MOD p] := by
  haveI : Fact s.Prime := ⟨hs⟩
  haveI := hiso.isNilpotent hT hp hd hsq N hNn hN
  haveI : (R : Subgroup N).Characteristic := R.characteristic_of_normal inferInstance
  have hc : Nat.card ((R : Subgroup N).map N.subtype) = Nat.card R :=
    Subgroup.card_map_of_injective N.subtype_injective
  have := hiso.card_modEq hp hd hsq ((R : Subgroup N).map N.subtype) inferInstance (by
    rw [hc]; exact fun h ↦ hN (h.trans (card_subgroup_dvd_card _)))
  rwa [hc] at this

/-- `|N_X(P₀)| = p e` with `e ∣ p - 1`, if `C_X(P₀) = P₀` has order `p`. -/
theorem card_normalizer_of_centralizer (hp : p.Prime) (P : Subgroup X) (hP : Nat.card P = p)
    (hC : centralizer (P : Set X) = P) :
    ∃ e : ℕ, e ∣ p - 1 ∧ Nat.card (normalizer (P : Set X)) = p * e := by
  set N := normalizer (P : Set X)
  have h1 := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [card_mulAut_prime hp hP] at h1
  refine ⟨_, h1, ?_⟩
  rw [normalizerMonoidHom_ker, (centralizer _ |>.subgroupOf N).card_eq_card_quotient_mul_card_subgroup,
    mul_comm]
  congr 1
  rw [Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer _)).toEquiv, hC, hP]

theorem isCyclic_mulAut_prime {U : Type*} [Group U] (hp : p.Prime) (h : Nat.card U = p) :
    IsCyclic (MulAut U) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := isCyclic_of_card_prime hp h
  have e := IsCyclic.mulAutMulEquiv U
  rw [h] at e
  exact isCyclic_of_injective e.toMonoidHom e.injective

/-- A minimal normal subgroup whose order is divisible by `p` exactly once is simple. -/
theorem isSimpleGroup_of_minimal (hp : p.Prime) {M : Subgroup X} (hM : M.IsMinimalNormal)
    (h1 : p ∣ Nat.card M) (h2 : ¬ p ^ 2 ∣ Nat.card M) : IsSimpleGroup M := by
  obtain ⟨S, -, hS, k, ⟨e⟩⟩ := hM.exists_mulEquiv_pi
  have hc : Nat.card M = Nat.card S ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
  rw [hc] at h1 h2
  have h3 := hp.dvd_of_dvd_pow h1
  have hk : k = 1 := by
    rcases k with _ | _ | k
    · rw [pow_zero] at h1; exact absurd (Nat.dvd_one.1 h1) hp.ne_one
    · rfl
    · exact absurd ((pow_dvd_pow_of_dvd h3 2).trans (pow_dvd_pow _ (by omega))) h2
  subst hk
  exact isSimpleGroup_congr (e.trans (MulEquiv.funUnique (Fin 1) S)) hS

/-- A normal subgroup whose order is divisible by `p` contains all Sylow `p`-subgroups, if
`p² ∤ |X|`. -/
theorem sylow_le_of_dvd [Fact p.Prime] (hsq : ¬ p ^ 2 ∣ Nat.card X) {M : Subgroup X}
    (hM : M.Normal) (h1 : p ∣ Nat.card M) (Q : Sylow p X) : (Q : Subgroup X) ≤ M := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := M) p h1
  have hQ : Nat.card Q = p :=
    Sylow.card_eq_of_dvd_of_not_sq_dvd Q (h1.trans (card_subgroup_dvd_card M)) hsq
  have h2 : IsPGroup p (zpowers (g : X)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg, pow_one])
  obtain ⟨R, hR⟩ := h2.exists_le_sylow
  have hR' : Nat.card R = p :=
    Sylow.card_eq_of_dvd_of_not_sq_dvd R (h1.trans (card_subgroup_dvd_card M)) hsq
  have hRM : (R : Subgroup X) ≤ M := by
    have : zpowers (g : X) = R := eq_of_le_of_card_ge hR (by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg]; exact hR'.le)
    rw [← this, zpowers_le]; exact g.2
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq X R Q
  intro y hy
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
  have := hM.conj_mem _ (hRM hy) x
  simpa [MulAut.smul_def, mul_assoc] using this

/-- Burnside: a simple group in which a Sylow subgroup of order `p` is its own normalizer is
abelian. -/
theorem not_self_normalizing [Fact p.Prime] {T : Type} [Group T] [Finite T] [hs : IsSimpleGroup T]
    (hne : ∃ a b : T, a * b ≠ b * a) (P : Sylow p T) (hP : Nat.card P = p)
    (hN : normalizer (P : Set T) ≤ P) : False := by
  haveI := isCyclic_of_card_prime (U := (P : Subgroup T)) Fact.out hP
  have hPc : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := fun x hx y hy ↦
    congrArg Subtype.val ((IsCyclic.commGroup (α := (P : Subgroup T))).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hNC : normalizer (P : Set T) ≤ centralizer (P : Set T) := fun x hx ↦
    mem_centralizer_iff.2 fun y hy ↦ hPc y hy x (hN hx)
  have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
  rcases (inferInstance : (MonoidHom.transferSylow P hNC).ker.Normal).eq_bot_or_eq_top with h | h
  · rw [h] at hc
    have : (P : Subgroup T) = ⊤ := by simpa using isComplement'_bot_left.1 hc
    obtain ⟨a, b, hab⟩ := hne
    have hm : ∀ x : T, x ∈ P := fun x ↦ by
      change x ∈ (P : Subgroup T); rw [this]; exact mem_top x
    exact hab (hPc a (hm a) b (hm b))
  · rw [h] at hc
    have : (P : Subgroup T) = ⊥ := by simpa using isComplement'_top_left.1 hc
    rw [← Subgroup.card_eq_one, hP] at this
    exact (Fact.out : p.Prime).ne_one this

/-- The last part of 3.1, for any normal simple `T` whose order `p` divides. -/
theorem index_of_simple_normal [Fact p.Prime] (P : Sylow p X) (hP : Nat.card P = p)
    (hC : centralizer (P : Set X) = P) {T : Subgroup X} (hTn : T.Normal) (hT : NonabSimple T)
    (hPT : (P : Subgroup X) ≤ T) {e : ℕ} (he : Nat.card (normalizer (P : Set X)) = p * e) :
    IsCyclic (X ⧸ T) ∧ ∃ e' : ℕ, 1 < e' ∧ e' ∣ e ∧
      Nat.card ↥(T ⊓ normalizer (P : Set X)) = p * e' ∧ T.index = e / e' := by
  have hp : p.Prime := Fact.out
  set N := normalizer (P : Set X) with hN
  have hsup : N ⊔ T = ⊤ := P.normalizer_sup_eq_top' hPT
  have hPN : (P : Subgroup X) ≤ T ⊓ N := le_inf hPT le_normalizer
  refine ⟨?_, ?_⟩
  · haveI := isCyclic_mulAut_prime (U := (P : Subgroup X)) hp hP
    let φ := (P : Subgroup X).normalizerMonoidHom
    haveI : IsCyclic (N ⧸ φ.ker) :=
      isCyclic_of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
    have hker : φ.ker ≤ ((QuotientGroup.mk' T).comp N.subtype).ker := by
      intro x hx
      rw [normalizerMonoidHom_ker, mem_subgroupOf] at hx
      replace hx : (x : X) ∈ (P : Subgroup X) := (SetLike.ext_iff.1 hC (x : X)).1 hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact (QuotientGroup.eq_one_iff _).2 (hPT hx)
    refine isCyclic_of_surjective (QuotientGroup.lift φ.ker _ hker) ?_
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, t, ht, rfl⟩ := mem_sup_of_normal_right.1 (hsup ▸ mem_top x : x ∈ N ⊔ T)
    refine ⟨QuotientGroup.mk ⟨n, hn⟩, ?_⟩
    rw [QuotientGroup.lift_mk]
    exact (QuotientGroup.eq.2 (by simpa using ht))
  · obtain ⟨e', he'⟩ : p ∣ Nat.card ↥(T ⊓ N) := hP ▸ card_dvd_of_le hPN
    have hidx : T.index * (p * e') = p * e := by
      rw [← he', ← he, ← relIndex_top_right, ← hsup, relIndex_sup_right]
      exact relIndex_mul_card T N
    have hidx' : T.index * e' = e := by
      refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
      rw [← hidx]; ring
    have he0 : 0 < e' := by
      rcases Nat.eq_zero_or_pos e' with h | h
      · rw [h, mul_zero] at he'; exact absurd he' Nat.card_pos.ne'
      · exact h
    refine ⟨e', ?_, ⟨_, (by rw [← hidx']; ring)⟩, he', ?_⟩
    · by_contra h1
      obtain rfl : e' = 1 := by omega
      have hPN' : (P : Subgroup X) = T ⊓ N :=
        eq_of_le_of_card_ge hPN (by rw [he', mul_one]; exact hP.ge)
      haveI := hT.1
      haveI := hT.2.1
      refine not_self_normalizing hT.2.2 (P.subtype hPT) ?_ ?_
      · exact (Nat.card_congr (subgroupOfEquivOfLe hPT).toEquiv).trans hP
      · intro x hx
        change (x : X) ∈ (P : Subgroup X)
        rw [hPN']
        refine ⟨x.2, ?_⟩
        refine mem_normalizer_iff.2 ?_
        intro y
        replace hx := (mem_normalizer_iff (H := (P.subtype hPT : Subgroup T))).1 hx
        constructor
        · intro hy
          exact (hx ⟨y, hPT hy⟩).1 hy
        · intro hy
          have hyT : y ∈ T := by
            have := hTn.conj_mem _ (hPT hy) (x : X)⁻¹
            simpa [mul_assoc] using this
          exact (hx ⟨y, hyT⟩).2 hy
    · rw [← hidx', Nat.mul_div_cancel _ he0]

end

theorem alt_3_1 : Alt_3_1 := by
  intro hT X _ _ p hp hd hsq hiso P
  haveI : Fact p.Prime := ⟨hp⟩
  have hP : Nat.card P = p := Sylow.card_eq_of_dvd_of_not_sq_dvd P hd hsq
  have hC := hiso.centralizer_eq hp P hP
  refine ⟨hC, fun N hN hpN ↦ ⟨hiso.isNilpotent hT hp hd hsq N hN hpN,
    fun s hs R ↦ hiso.sylow_modEq hT hp hd hsq N hN hpN hs R⟩, ?_⟩
  obtain ⟨e, he, hNe⟩ := card_normalizer_of_centralizer hp (P : Subgroup X) hP hC
  refine ⟨e, he, hNe, fun hK ↦ ?_⟩
  haveI : Nontrivial X := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hd)
  have hpM : ∀ M : Subgroup X, M.IsMinimalNormal → p ∣ Nat.card M := by
    intro M hM
    by_contra h
    haveI := hiso.isNilpotent hT hp hd hsq M hM.normal h
    exact not_solvable_of_radical hK hM.normal hM.ne_bot inferInstance
  obtain ⟨T, hTm, -⟩ := Subgroup.exists_isMinimalNormal_le (M := (⊤ : Subgroup X)) top_ne_bot
  have hPne : (P : Subgroup X) ≠ ⊥ := by
    rw [Ne, ← Subgroup.card_eq_one, hP]; exact hp.ne_one
  have hsoc : socle X = T := hTm.socle_eq_of_forall_eq fun M hM ↦ by
    by_contra hne
    have := hM.disjoint_of_ne hTm hne
    exact hPne (le_bot_iff.1 (this (sylow_le_of_dvd hsq hM.normal (hpM M hM) P)
      (sylow_le_of_dvd hsq hTm.normal (hpM T hTm) P)))
  have hTs : NonabSimple T := by
    refine ⟨inferInstance, isSimpleGroup_of_minimal hp hTm (hpM T hTm)
      (fun h ↦ hsq (h.trans (card_subgroup_dvd_card T))), ?_⟩
    by_contra h
    push_neg at h
    exact not_solvable_of_radical hK hTm.normal hTm.ne_bot (Group.isSolvable_of_comm h)
  subst hsoc
  have := index_of_simple_normal P hP hC hTm.normal hTs
    (sylow_le_of_dvd hsq hTm.normal (hpM _ hTm) P) hNe
  exact ⟨hTs, sylow_le_of_dvd hsq hTm.normal (hpM _ hTm), this.1, this.2⟩

end Kourovka.Blueprint
