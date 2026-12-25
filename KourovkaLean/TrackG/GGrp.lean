import KourovkaLean.TrackG.GTorus
import KourovkaLean.TrackG.GLie
import KourovkaLean.TrackB.IV.Reduction
import KourovkaLean.TrackE.Unipotent
import KourovkaLean.TrackE.Final

/-!
# TEXT G, sections 3 to 6 for groups, and the Theorem

`ndvd_K`, `lie_char_p` of
`TrackE/ClGen.lean` are repeated for the exceptional groups.
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-! ### `G_02` -/

/-- TauCeti's representations: degrees 52, 27, 54, 56, 248. -/
theorem g_emb (d : ValidLieTypeIndex) (hd : InG d.val) : ∃ N, 1 ≤ N ∧ N ≤ 248 ∧
    ∃ j : d.AmbientGroup →* Matrix.GeneralLinearGroup (Fin N) d.Closure, Function.Injective j := by
  obtain ⟨dv, hv⟩ := d
  cases dv <;> simp only [InG] at hd
  case E6 q =>
    exact ⟨27, by norm_num, by norm_num, (TauCeti.E6Minuscule.points _).subtype, subtype_injective _⟩
  case E7 q =>
    exact ⟨56, by norm_num, by norm_num, (TauCeti.E7Minuscule.points _).subtype, subtype_injective _⟩
  case twistedE6 q =>
    exact ⟨54, by norm_num, by norm_num, (TauCeti.E6DoubledMinuscule.points _).subtype,
      subtype_injective _⟩
  case E8 q =>
    have h := TauCeti.DynkinType.geckDim_eq_rank_add_numRoots (t := .E8) (by trivial)
    refine ⟨_, ?_, ?_, (ValidLieTypeIndex.geckPoints ⟨.E8 q, hv⟩).subtype, subtype_injective _⟩
    · change 1 ≤ TauCeti.DynkinType.geckDim .E8 _; rw [h]; decide
    · change TauCeti.DynkinType.geckDim .E8 _ ≤ 248; rw [h]; decide
  case F4 q =>
    have h := TauCeti.DynkinType.geckDim_eq_rank_add_numRoots (t := .F4) (by trivial)
    refine ⟨_, ?_, ?_, (ValidLieTypeIndex.geckPoints ⟨.F4 q, hv⟩).subtype, subtype_injective _⟩
    · change 1 ≤ TauCeti.DynkinType.geckDim .F4 _; rw [h]; decide
    · change TauCeti.DynkinType.geckDim .F4 _ ≤ 248; rw [h]; decide

theorem g_02 : G_02 := by
  intro d hd
  have hp := d.val.characteristic_prime
  haveI := Fact.mk hp
  refine ⟨fun x hx ↦ ?_, Nat.pow_pred_clog_lt_self _ (by norm_num)⟩
  obtain ⟨N, hN, hN', j, hj⟩ := g_emb d hd
  let H := ↥(commutator d.FixedPoints)
  haveI : Finite H := by
    have : Finite d.FixedPoints := inferInstance
    infer_instance
  let x' : H ⧸ center H := x
  haveI : Finite d.Group := inferInstance
  have hk : orderOf x = d.val.characteristic ^ (orderOf x).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr h1 ↦ hx r hr h1
  obtain ⟨y, i, hy, hyi⟩ := lift_pow (QuotientGroup.mk' (center H)) hp
    (QuotientGroup.mk'_surjective _) (x := x') (k := (orderOf x).primeFactorsList.length)
    (by rw [← hk]; exact pow_orderOf_eq_one x)
  let ι : H →* Matrix.GeneralLinearGroup (Fin N) d.Closure :=
    j.comp ((fixedSubgroup d.steinberg).subtype.comp (commutator d.FixedPoints).subtype)
  have hι : Function.Injective ι := hj.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hval : ∀ m, y ^ m = 1 ↔ (ι y : Matrix (Fin N) (Fin N) d.Closure) ^ m = 1 := by
    intro m
    rw [← hι.eq_iff, map_pow, map_one, ← Units.val_pow_eq_pow_val]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Units.ext h⟩
  have h3 := (hval _).2 (pow_clog_matrix hN ((hval _).1 hyi))
  refine (orderOf_dvd_of_pow_eq_one (n := d.val.characteristic ^ Nat.clog d.val.characteristic N) ?_).trans
    (pow_dvd_pow _ (Nat.clog_mono_right _ hN'))
  change x' ^ _ = 1
  rw [← hy, ← map_pow, h3, map_one]

/-- `fM ≥ 24` against the orders of `p`-elements. -/
theorem g_clog {d : LieTypeIndex} (hd : InG d) : Nat.clog d.characteristic 248 ≤ 6 := by
  have hp3 : 3 ≤ d.characteristic := by
    have := d.characteristic_prime.two_le; have := (g_std hd).2.2.1; omega
  have h1 := Nat.pow_pred_clog_lt_self d.characteristic (x := 248) (by norm_num)
  by_contra h
  have h2 : 3 ^ 6 ≤ d.characteristic ^ (Nat.clog d.characteristic 248).pred :=
    (Nat.pow_le_pow_left hp3 6).trans (Nat.pow_le_pow_right (by omega) (by
      rw [Nat.pred_eq_sub_one]; omega))
  rw [Nat.pred_eq_sub_one] at h1 h2
  norm_num at h2; omega

theorem g_form {d : LieTypeIndex} (hd : InG d) :
    ∃ m, lieOrder d = d.characteristic ^ (d.fieldExponent * topM d) * m ∧ ¬ d.characteristic ∣ m := by
  rw [topM_eq _ (g_std hd).2.1]; exact order_form d (g_std hd).1

section
variable (hO : Ext_Orders) (hS : Ext_Simple) (hQ : Ext_Quasisimple)
  (hL : Ext_LangSteinberg) (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
  (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers)
include hO hS hQ hL hU hTC hTP hTO hCC

theorem g_31' (d : ValidLieTypeIndex) (hd : InG d.val) (G : Type) [Group G]
    (hG : Item4.InCl G d.Group) : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) := by
  intro hpK
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨n1, n2, -⟩ := g_B hO hS hQ hL hU hTC hTP hTO hCC d hd
  obtain ⟨p1, p2, p3⟩ := g_primes d.val hd
  obtain ⟨m, hm, hpm⟩ := g_form hd
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hp := d.val.characteristic_prime
  have hpG := hpK.trans (solvableRadical G).card_subgroup_dvd_card
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  -- no class prime divides `|K|`
  have hr : ∀ e r : ℕ, InClass d.val e r → ¬ r ∣ Nat.card (solvableRadical G) := by
    intro e r h hrK
    obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (gClass d.val).card) e
    obtain ⟨r', h', -⟩ := p2 e' he'
    obtain ⟨-, -, a1, a2⟩ := p3 e r h
    obtain ⟨-, -, b1, b2⟩ := p3 e' r' h'
    obtain ⟨c1, c2⟩ := n2 e e' r r' h h' (Ne.symm hne)
    exact (volI_textI_lemma2 G _ r r' hp h.2.1 h'.2.1 a1.symm b1.symm c1 hpG (hcG ▸ a2) (hcG ▸ b2)
      (InCl.nonadjacent hG (n1 e r h)) (InCl.nonadjacent hG (n1 e' r' h')) (InCl.nonadjacent hG c2)).1
      ⟨hpK, hrK⟩
  set K := solvableRadical G with hK
  have hK0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  set v := (Nat.card K).factorization d.val.characteristic with hv
  have hv1 : 1 ≤ v := (hp.dvd_iff_one_le_factorization hK0).1 hpK
  have hv2 : v ≤ d.val.fieldExponent * topM d.val := by
    refine (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 ?_
    refine ((hp.coprime_iff_not_dvd.2 hpm).pow_left _).dvd_of_dvd_mul_right ?_
    rw [← hm, ← hcG]
    exact (Nat.ordProj_dvd _ _).trans K.card_subgroup_dvd_card
  have f0 := d.val.fieldExponent_pos
  -- `f lcm(𝓒) ∣ v`
  have hed : ∀ e ∈ gClass d.val, e * d.val.fieldExponent ∣ v := by
    intro e he
    obtain ⟨r, h, ho⟩ := p2 e he
    obtain ⟨-, -, a1, a2⟩ := p3 e r h
    rw [← ho]
    exact ord_dvd' hp h.2.1 a1.symm (InCl.nonadjacent hG (n1 e r h)) (hcG ▸ a2) K hKn hKs (hr e r h)
  obtain ⟨e0, he0, -⟩ := Finset.exists_mem_ne (by omega : 1 < (gClass d.val).card) 0
  obtain ⟨w, hw⟩ := (dvd_mul_left _ _).trans (hed e0 he0)
  have hlcm : (gClass d.val).lcm id ∣ w := Finset.lcm_dvd fun e he ↦ by
    have := hed e he
    rw [hw, mul_comm d.val.fieldExponent w] at this
    exact Nat.dvd_of_mul_dvd_mul_right f0 this
  obtain ⟨q1, q2, q3⟩ := g_31_num d.val hd
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hw; omega
  have hle := Nat.le_of_dvd hw0 hlcm
  have hwM : w ≤ topM d.val := Nat.le_of_mul_le_mul_left (hw ▸ hv2) f0
  by_cases hE7 : ∃ q, d.val = .E7 q
  · have := q2 hE7; omega
  -- `|K|_p = |G|_p`
  have hwe : w = topM d.val := by omega
  have hidx : ¬ d.val.characteristic ∣ K.index := by
    intro h
    have h1 : d.val.characteristic ^ (v + 1) ∣ lieOrder d.val := by
      rw [← hcG, ← K.card_mul_index, pow_succ]
      exact mul_dvd_mul (Nat.ordProj_dvd _ _) h
    rw [hm, hw, hwe] at h1
    have h2 := ((hp.coprime_iff_not_dvd.2 hpm).pow_left _).dvd_of_dvd_mul_right h1
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2
    omega
  haveI := hKn
  have hcard : (d.val.fieldOrder ^ topM d.val) ^ 2 ≤ Nat.card K := by
    have h1 := lie_unipotent hU hCC hQ d (g_std hd).2.1
    rw [hO d, lie_charPart d.val (g_std hd).1 (g_std hd).2.1] at h1
    rw [← h1]
    refine ((iii_L1 d.Group G hG).2.2 {d.val.characteristic}).trans ?_
    refine Nat.card_le_card_of_injective (fun x : {x : G // IsPiElt {d.val.characteristic} x} ↦
      (⟨x.1, TB4.mem_of_coprime K (Nat.coprime_of_dvd fun r hr h2 h3 ↦ hidx ?_)⟩ : K)) fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : K → G) h)
    rwa [← Set.mem_singleton_iff.1 (x.2 r hr h2)]
  -- `|G/K| < q^L`
  have hsmall : K.index < d.val.fieldOrder ^ d.val.dynkinType.rank := by
    have h1 := (g_01 d.val hd).1
    rw [← hcG, ← K.card_mul_index, pow_add, mul_comm 2, pow_mul] at h1
    refine Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard) h1)
  refine absurd hsmall (not_lt.2 (q3 (fun q h ↦ hE7 ⟨q, h⟩) K.index
    (Nat.pos_of_ne_zero index_ne_zero_of_finite) fun e r h ↦ ?_).le)
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _
    (h.2.1.coprime_iff_not_dvd.2 (hr e r h))) (m := Nat.card K) ?_
  rw [K.card_mul_index, hcG]; exact Nat.ordProj_dvd _ _

theorem g_32' (d : ValidLieTypeIndex) (hd : InG d.val) (G : Type) [Group G]
    (hG : Item4.InCl G d.Group) (e u : ℕ) (hu : InClass d.val e u) :
    ¬ u ∣ Nat.card (solvableRadical G) := by
  intro huK
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hp := d.val.characteristic_prime
  haveI := Fact.mk hu.2.1
  haveI := Fact.mk hp
  have hpK := g_31' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG
  have hn := (g_B hO hS hQ hL hU hTC hTP hTO hCC d hd).1 e u hu
  obtain ⟨g, hg⟩ := Item4.lemmaF (g_std hd).2.2.1 (class_facts hd hu).2.2.1 (solvableRadical G) hpK huK
    (InCl.nonadjacent hG hn)
  obtain ⟨y, hy⟩ := III_L1_a hG g
  rw [← hy] at hg
  have h1 := (g_02 d hd).1 y fun r hr h2 ↦ by
    rw [hg] at h2; exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h2)
  rw [hg] at h1
  have h2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  obtain ⟨m, hm, -⟩ := g_form hd
  have h3 : d.val.fieldExponent * topM d.val ≤ (Nat.card G).factorization d.val.characteristic := by
    refine (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 ?_
    rw [hG.1, hO d, hm]; exact dvd_mul_right _ _
  have := g_clog hd
  have := (g_01 d.val hd).2.2
  omega

theorem g_41' (hFT : Ext_FeitThompson) (hCA : Ext_CA) (d : ValidLieTypeIndex) (hd : InG d.val)
    (G : Type) [Group G] (hG : Item4.InCl G d.Group) :
    TauCeti.IsAlmostSimple (Rbar G) ∧
      ∀ u : ℕ, InClass d.val (gStar d.val) u → u ∣ Nat.card (Soc G) := by
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hn := (g_B hO hS hQ hL hU hTC hTP hTO hCC d hd).2.2
  have main : ∀ u : ℕ, InClass d.val (gStar d.val) u →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := by
    intro u hu
    obtain ⟨c1, c2, -, c4⟩ := class_facts hd hu
    refine L4_aux hFT hCA (Rbar G) (solvableRadical_Rbar G) u hu.2.1 (by omega) ?_
      ((InCl.nonadjacent hG (hn u hu)).quotient _)
    refine (hu.2.1.dvd_mul.1 ?_).resolve_right (g_32' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG _ u hu)
    rw [card_Rbar, hG.1, hO d]; exact c4
  obtain ⟨u, hu, -⟩ := (g_primes d.val hd).2.1 _ (g_B_num d.val hd).1
  exact ⟨(main u hu).1, fun u hu ↦ (main u hu).2⟩

theorem g_pdvd (d : ValidLieTypeIndex) (hd : InG d.val) (G : Type) [Group G]
    (hG : Item4.InCl G d.Group) :
    d.val.characteristic ^ (d.val.fieldExponent * topM d.val) ∣ Nat.card (Rbar G) := by
  refine (Nat.Coprime.pow_left _ (d.val.characteristic_prime.coprime_iff_not_dvd.2
    (g_31' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG))).dvd_of_dvd_mul_right ?_
  obtain ⟨m, hm, -⟩ := g_form hd
  rw [card_Rbar, hG.1, hO d, hm]
  exact dvd_mul_right _ _
end

theorem g_pbound (hO : Ext_Orders) {d : ValidLieTypeIndex} (hd : InG d.val) {G : Type} [Group G]
    (hG : Item4.InCl G d.Group) (x : Rbar G) (hx : IsPiElt {d.val.characteristic} x) :
    orderOf x ∣ d.val.characteristic ^ Nat.clog d.val.characteristic 248 := by
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hp := d.val.characteristic_prime
  have hk : orderOf x = d.val.characteristic ^ (orderOf x).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr h1 ↦ hx r hr h1
  obtain ⟨y, j, hy, hyj⟩ := lift_pow (QuotientGroup.mk' (solvableRadical G)) hp
    (QuotientGroup.mk'_surjective _) (x := x) (k := _) (by rw [← hk, pow_orderOf_eq_one])
  obtain ⟨s, hs⟩ := III_L1_a hG y
  have h1 := (g_02 d hd).1 s fun r hr h2 ↦ by
    rw [hs] at h2
    exact (Nat.prime_dvd_prime_iff_eq hr hp).1
      (hr.dvd_of_dvd_pow (h2.trans (orderOf_dvd_of_pow_eq_one hyj)))
  rw [← hy]
  exact (orderOf_map_dvd _ y).trans (hs ▸ h1)

theorem g_24 {d : LieTypeIndex} (hd : InG d) :
    (lieOrder d : ℝ) < ((d.fieldOrder ^ topM d : ℕ) : ℝ) ^ (2.4 : ℝ) := by
  obtain ⟨h1, h2, -⟩ := g_01 d hd
  have hq : (1 : ℝ) ≤ d.fieldOrder := by exact_mod_cast (by have := (g_std hd).2.2.2.1; omega)
  calc (lieOrder d : ℝ) < ((d.fieldOrder ^ (2 * topM d + d.dynkinType.rank) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = (d.fieldOrder : ℝ) ^ ((2 * topM d + d.dynkinType.rank : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (d.fieldOrder : ℝ) ^ ((topM d : ℝ) * 2.4) := by
        refine Real.rpow_le_rpow_of_exponent_le hq ?_
        have : (6 : ℝ) * d.dynkinType.rank ≤ topM d := by exact_mod_cast h2
        push_cast; linarith
    _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; push_cast; ring

/-- Section 5, from `p ∤ |K|` and `T` simple. -/
theorem g_char (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hDi : Ext_Dickson) (hCT : Ext_CyclicTori) {d : ValidLieTypeIndex} (hd : InG d.val) {G : Type}
    [Group G] (hG : Item4.InCl G d.Group)
    (hdv : d.val.characteristic ^ (d.val.fieldExponent * topM d.val) ∣ Nat.card (Rbar G))
    (hAS : TauCeti.IsAlmostSimple (Rbar G)) :
    (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
      ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
        d'.val.characteristic = d.val.characteristic := by
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  haveI := hT.2.1
  have hq := (g_std hd).2.2.1
  have hb := g_24 hd
  have hcl := g_clog hd
  have hpb := g_pbound hO hd hG
  have he24 := (g_01 d.val hd).2.2
  set p := d.val.characteristic with hpd
  have hpr : p.Prime := d.val.characteristic_prime
  rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← hpd, ← pow_mul] at hb
  set e := d.val.fieldExponent * topM d.val
  have hTS : Nat.card (Soc G) ∣ lieOrder d.val :=
    (card_subgroup_dvd_card _).trans (by
      rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩)
  -- `|T| < |P|^{2.4}`
  have hlt : ((Nat.card (Soc G) : ℕ) : ℝ) < ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (order_pos d.val d.2.1) hTS) hb
  have hp2 : ∀ k, Nat.Coprime (p ^ e) (2 ^ k) := fun k ↦
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr Nat.prime_two).2 hq)
  have hlie : ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) → d'.val.characteristic = p := by
    rintro d' ⟨i⟩
    by_contra hne
    have hne' : p ≠ d'.val.characteristic := fun h1 ↦ hne h1.symm
    obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' i
    have h3 : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr i.toEquiv, hO d']
    by_cases hlow : IsCyclicCase d'.val ∨ IsRankTwoCase d'.val
    · have h4 := c_53_low_done hO hS hOut hDi hCT (Rbar G) hAS d' ⟨i⟩ p _ hpr hq hne' hpb
      have h5 : p ^ e ≤ rPart p (Nat.card (Rbar G)) :=
        Nat.pow_le_pow_right hpr.pos ((hpr.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdv)
      rcases hlow with hl | hl
      · have := (Nat.pow_le_pow_iff_right hpr.one_lt).1 (h5.trans (h4.1 hl)); omega
      · have := (Nat.pow_le_pow_iff_right hpr.one_lt).1 (h5.trans (h4.2 hl)); omega
    · push Not at hlow
      have h4 := c_53 d'.val d'.2.1 hlow.1 hlow.2 p e hpr hq hne' (by omega)
        (hdv.trans (h1 ▸ Nat.mul_dvd_mul_left _ h2))
      rw [h3] at hlt
      exact absurd h4 (not_le.2 hlt)
  refine ⟨?_, hlie⟩
  rcases hC (Soc G) with ⟨hcy, -⟩ | ⟨m, hm5, ⟨i⟩⟩ | h' | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exfalso
    have hN : NonabSimple (alternatingGroup (Fin m)) := by
      refine ⟨inferInstance, isSimpleGroup_congr i.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨i x, i y, fun h ↦ hxy (i.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h3⟩ := TD.index_gen hN i
    rw [hOut.2 m hm5] at h3
    have hcA : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := card_Alt m (by omega)
    have h4 : k ∣ 2 ^ 2 := by split_ifs at h3 <;> [exact h3; exact h3.trans (by norm_num)]
    have h6 : p ^ e ∣ m.factorial / 2 := by
      refine (hp2 2).dvd_of_dvd_mul_right ?_
      rw [← hcA]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c_51 p e m hpr hq (by omega) hm5
      (h6.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
    rw [Nat.card_congr i.toEquiv, hcA] at hlt
    exact absurd h7 (not_le.2 hlt)
  · exact h'
  · exfalso
    obtain ⟨k, h2, h3⟩ := TD.index_gen hT (MulEquiv.refl _)
    rw [hs.2.1] at h3
    have h4 : k ∣ 2 ^ 1 := h3.trans (by cases s <;> decide)
    have h6 : p ^ e ∣ sporadicOrder s := by
      refine (hp2 1).dvd_of_dvd_mul_right ?_
      rw [← hs.1]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c_52 p e s hpr hq (by omega) h6
    rw [hs.1] at hlt
    exact absurd h7 (not_le.2 hlt)

/-! ### The statements -/

theorem g_31 : G_31 := fun hO hS hQ hL hU hTC hTP hTO hCC d hd G _ hG ↦
  g_31' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG

theorem g_32 : G_32 := fun hO hS hQ hL hU hTC hTP hTO hCC d hd G _ hG e u hu ↦
  g_32' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG e u hu

theorem g_41 : G_41 := fun hO hS hQ hL hU hTC hTP hTO hCC hFT hCA d hd G _ hG ↦
  g_41' hO hS hQ hL hU hTC hTP hTO hCC hFT hCA d hd G hG

theorem g_5 : G_5 := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G _ hG
  exact g_char hC hO hS hOut hDi hCT hd hG (g_pdvd hO hS hQ hL hU hTC hTP hTO hCC d hd G hG)
    (g_41' hO hS hQ hL hU hTC hTP hTO hCC hFT hCA d hd G hG).1

theorem g_61 : G_61 := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G _ hG e v hv
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨c1, c2, -, c4⟩ := class_facts hd hv
  refine socle_dvd_done hCA hS hQ G (g_41' hO hS hQ hL hU hTC hTP hTO hCC hFT hCA d hd G hG).1
    d.val.characteristic
    (g_5 hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G hG).2 v hv.2.1 (by omega) ?_
    (InCl.nonadjacent hG ((g_B hO hS hQ hL hU hTC hTP hTO hCC d hd).1 e v hv))
  refine (hv.2.1.dvd_mul.1 ?_).resolve_right (g_32' hO hS hQ hL hU hTC hTP hTO hCC d hd G hG e v hv)
  rw [card_Rbar, hG.1, hO d]; exact c4

theorem theorem_G : Theorem_G := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨⟨d', ⟨e⟩⟩, hch⟩ := g_5 hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G hG
  obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
  have h6 : d'.val = d.val := by
    refine g_6 _ _ k ⟨hd, d'.2.1, hch d' ⟨e⟩, h2, ?_, ?_, fun e' v hv ↦ ?_⟩
    · rw [← h1, ← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩
    · have h3 := g_pdvd hO hS hQ hL hU hTC hTP hTO hCC d hd G hG
      rwa [h1, pow_mul, ← LieTypeIndex.fieldOrder_eq_characteristic_pow] at h3
    · have := g_61 hC hO hS hOut hFT hCA hDi hCT hQ hL hU hTC hTP hTO hCC d hd G hG e' v hv
      rwa [Nat.card_congr e.toEquiv, hO d'] at this
  obtain rfl : d' = d := Subtype.ext h6
  exact iso_of_soc hG.1 e

theorem g_Fam : G_Fam := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 d hd
  refine TD.good_of h3 fun G _ hG ↦
    theorem_G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 d ?_ G hG
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [part, InG] at hd ⊢ <;> (try split_ifs at hd) <;>
    first | exact absurd hd (by decide) | assumption

end Kourovka.Blueprint.TG
