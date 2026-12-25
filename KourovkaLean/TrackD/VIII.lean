import KourovkaLean.TrackD.Common
import KourovkaLean.TrackD.VIIINum
import KourovkaLean.TrackA.AltTen
import KourovkaLean.TrackB.Socle

/-!
# Part VIII: Theorem VIII

Everything is conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`), through `VIII_1`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ### A finite group with an isolated prime `u` -/

section
variable {G : Type} [Group G] [Finite G] {u : ℕ}

theorem _root_.Kourovka.Blueprint.Isolated.nonadj (h : Isolated G u) {r : ℕ} (hr : r.Prime) (hru : r ≠ u) :
    Nonadjacent G r u := fun ⟨x, hx⟩ ↦ h r hr hru ⟨x, by rw [hx, mul_comm]⟩

/-- Step (1), for the whole of a normal solvable subgroup `K`. -/
theorem ord_dvd (h : Isolated G u) (hu : u.Prime) (huG : u ∣ Nat.card G) (K : Subgroup G)
    (hK : K.Normal) (hs : Group.IsSolvable K) (huK : ¬ u ∣ Nat.card K) {r : ℕ} (hr : r.Prime)
    (hru : r ≠ u) : orderOf (r : ZMod u) ∣ (Nat.card K).factorization r :=
  dvd_factorization_card _ G K hK hs rfl r _ hr fun A B hA hB hBA hAK m hm ↦
    iii_L5 G r u hr hu hru huG (h.nonadj hr hru) A B hA hB hBA
      (fun hd ↦ huK (hd.trans (card_dvd_of_le (hBA.trans hAK)))) m hm

/-- Step (3): if `u ∥ |G|` divides `|K|`, `K` normal, then `G/K` is solvable. -/
theorem quotient_solvable (h : Isolated G u) (hu : u.Prime) (hsq : ¬ u ^ 2 ∣ Nat.card G)
    (K : Subgroup G) [hK : K.Normal] (huK : u ∣ Nat.card K) : Group.IsSolvable (G ⧸ K) := by
  haveI := Fact.mk hu
  obtain ⟨P⟩ : Nonempty (Sylow u G) := inferInstance
  have hP : Nat.card P = u :=
    Sylow.card_eq_of_dvd_of_not_sq_dvd P (huK.trans (card_subgroup_dvd_card K)) hsq
  have hPK := sylow_le_of_dvd hsq hK huK P
  have hC := h.centralizer_eq hu P hP
  have hsup : normalizer (P : Set G) ⊔ K = ⊤ := P.normalizer_sup_eq_top' hPK
  haveI := isCyclic_mulAut_prime (U := (P : Subgroup G)) hu hP
  let N := normalizer (P : Set G)
  let φ := (P : Subgroup G).normalizerMonoidHom
  haveI : IsCyclic (N ⧸ φ.ker) :=
    isCyclic_of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  have hker : φ.ker ≤ ((QuotientGroup.mk' K).comp N.subtype).ker := by
    intro x hx
    rw [normalizerMonoidHom_ker, mem_subgroupOf] at hx
    replace hx : (x : G) ∈ (P : Subgroup G) := (SetLike.ext_iff.1 hC (x : G)).1 hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact (QuotientGroup.eq_one_iff _).2 (hPK hx)
  have hsurj : Function.Surjective (QuotientGroup.lift φ.ker _ hker) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, t, ht, rfl⟩ := mem_sup_of_normal_right.1 (hsup ▸ mem_top x : x ∈ N ⊔ K)
    refine ⟨QuotientGroup.mk ⟨n, hn⟩, ?_⟩
    rw [QuotientGroup.lift_mk]
    exact (QuotientGroup.eq.2 (by simpa using ht))
  haveI : IsCyclic (G ⧸ K) := isCyclic_of_surjective _ hsurj
  letI : CommGroup (G ⧸ K) := IsCyclic.commGroup
  infer_instance

/-- Step (4): the socle, for a group `X` with trivial radical and `|X| ∣ 2^a 3^b u`. -/
theorem almostSimple_of_isolated {X : Type} [Group X] [Finite X] (hrad : solvableRadical X = ⊥)
    [Nontrivial X] (hu : u.Prime) {a b : ℕ} (hX : Nat.card X ∣ 2 ^ a * 3 ^ b * u)
    (hu6 : ¬ u ∣ 2 ^ a * 3 ^ b) :
    TauCeti.IsAlmostSimple X ∧ u ∣ Nat.card (Subgroup.socle X) := by
  have key : ∀ M : Subgroup X, M.Normal → M ≠ ⊥ → u ∣ Nat.card M := by
    intro M hM hne
    by_contra hd
    refine not_solvable_of_radical hrad hM hne ?_
    refine TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three
      (a := a) (b := b) ?_
    exact ((hu.coprime_iff_not_dvd.2 hd).symm.dvd_of_dvd_mul_right
      ((card_subgroup_dvd_card M).trans hX))
  have hsq : ¬ u ^ 2 ∣ Nat.card X := fun h ↦ hu6 (Nat.dvd_of_mul_dvd_mul_right hu.pos
    (by rw [← pow_two]; exact h.trans hX))
  have hbt : (⊤ : Subgroup X) ≠ ⊥ := top_ne_bot
  obtain ⟨M, hM, -⟩ := Subgroup.exists_isMinimalNormal_le hbt
  haveI := hM.normal
  have hMu := key M hM.normal hM.ne_bot
  have hC : centralizer (M : Set X) = ⊥ := by
    by_contra hne
    have h1 := key _ inferInstance hne
    haveI := Fact.mk hu
    obtain ⟨P⟩ : Nonempty (Sylow u X) := inferInstance
    have h2 := sylow_le_of_dvd hsq hM.normal hMu P
    have h3 := sylow_le_of_dvd hsq (inferInstance : (centralizer (M : Set X)).Normal) h1 P
    -- `M ∩ C(M)` is an abelian normal subgroup
    have h4 : M ⊓ centralizer (M : Set X) = ⊥ := by
      by_contra h5
      refine not_solvable_of_radical hrad inferInstance h5 ?_
      letI : CommGroup ↥(M ⊓ centralizer (M : Set X)) :=
        { (inferInstance : Group ↥(M ⊓ centralizer (M : Set X))) with
          mul_comm := fun x y ↦ Subtype.ext (mem_centralizer_iff.1 y.2.2 x x.2.1) }
      infer_instance
    have h5 : (P : Subgroup X) = ⊥ := le_bot_iff.1 (h4 ▸ le_inf h2 h3)
    have h6 : u ∣ Nat.card P := by
      have := Sylow.dvd_card_of_dvd_card P (hMu.trans (card_subgroup_dvd_card M))
      exact this
    rw [show Nat.card P = 1 from Subgroup.card_eq_one.2 h5, Nat.dvd_one] at h6
    exact hu.ne_one h6
  have hMs := isSimpleGroup_of_minimal hu hM hMu
    (fun h ↦ hsq (h.trans (card_subgroup_dvd_card M)))
  refine ⟨TauCeti.isAlmostSimple_def.2 ⟨M, hM.normal, hMs, fun h ↦ ?_, hC⟩, ?_⟩
  · refine not_solvable_of_radical hrad hM.normal hM.ne_bot ?_
    letI : CommGroup M := { (inferInstance : Group M) with mul_comm := h.is_comm.comm }
    infer_instance
  · rwa [Subgroup.socle_eq_of_centralizer_eq_bot hC]

end

theorem fact_two_three (a b : ℕ) :
    (2 ^ a * 3 ^ b).factorization 2 = a ∧ (2 ^ a * 3 ^ b).factorization 3 = b := by
  have h2 : (2 ^ a : ℕ) ≠ 0 := by positivity
  have h3 : (3 ^ b : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul h2 h3, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp

/-- A divisor of `2^A 3^B u` prime to `u`. -/
theorem two_three_form {m u A B : ℕ} (hu : u.Prime) (hm : m ∣ 2 ^ A * 3 ^ B * u) (h : ¬ u ∣ m) :
    ∃ a b, m = 2 ^ a * 3 ^ b ∧ a ≤ A ∧ b ≤ B := by
  have h1 := (hu.coprime_iff_not_dvd.2 h).symm.dvd_of_dvd_mul_right hm
  obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).1 h1
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hx
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hy
  exact ⟨a, b, rfl, ha, hb⟩

theorem ords : orderOf ((2 : ℕ) : ZMod 5) = 4 ∧ orderOf ((3 : ℕ) : ZMod 5) = 4 ∧
    orderOf ((2 : ℕ) : ZMod 7) = 3 ∧ orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact orderOf_eq_of_check (by norm_num) (by decide) (by decide)

/-- What the proof uses of `u` and `|S|`. -/
theorem viii_data {d : LieTypeIndex} (h : InVIII d) : ∃ A B : ℕ,
    lieOrder d = 2 ^ A * 3 ^ B * viiiU d ∧ (viiiU d).Prime ∧ ¬ viiiU d ∣ 2 ^ A * 3 ^ B ∧
      viiiU d ≠ 2 ∧ viiiU d ≠ 3 ∧ (viiiU d = 5 ∧ A = 6 ∧ B = 4 ∨ viiiU d = 7 ∧ A = 5 ∧ B = 3) := by
  rcases viii_cases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact ⟨6, 4, by rw [h1, h2]; norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num,
      by rw [h1]; norm_num, by rw [h1]; norm_num, .inl ⟨h1, rfl, rfl⟩⟩
  · exact ⟨5, 3, by rw [h1, h2]; norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num,
      by rw [h1]; norm_num, by rw [h1]; norm_num, .inr ⟨h1, rfl, rfl⟩⟩

theorem viii_isolated (h1 : VIII_1) (hO : Ext_Orders) {d : ValidLieTypeIndex} (hd : InVIII d.val)
    {G : Type} [Group G] (hG : Item4.InCl G d.Group) : Isolated G (viiiU d.val) := by
  haveI := finite_lie hO d
  rintro s hs hsu ⟨x, hx⟩
  obtain ⟨hu, -, h2⟩ := h1 hO d hd
  obtain ⟨y, hy⟩ := III_L1_a hG x
  rw [hx] at hy
  have h3 : orderOf (y ^ s) = viiiU d.val := by
    rw [orderOf_pow, hy, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hs.pos]
  have hm : y ∈ centralizer {y ^ s} := by
    rw [mem_centralizer_singleton_iff]; exact ((Commute.refl y).pow_right s).eq
  have h4 : s ∣ viiiU d.val := by
    rw [← h2 _ h3]
    refine (dvd_mul_left s (viiiU d.val)).trans ?_
    rw [← hy, ← Subgroup.orderOf_mk y hm]; exact orderOf_dvd_natCard _
  exact hsu ((Nat.prime_dvd_prime_iff_eq hs hu).1 h4)

/-- `card (GL_3(2))`, `card (GL_4(2))`. -/
theorem card_GL_small : Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [Matrix.card_GL_field, ZMod.card]
  constructor <;> decide +kernel

/-- Step (2). -/
theorem viii_notSolvable (h1 : VIII_1) (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex}
    (hd : InVIII d.val) {G : Type} [Group G] (hG : Item4.InCl G d.Group) :
    ¬ Group.IsSolvable G := by
  intro hsol
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hNS := nonabSimple_lie hO hS d
  have hiso := viii_isolated h1 hO hd hG
  obtain ⟨A, B, hord, hu, hu6, hu2, hu3, hAB⟩ := viii_data hd
  have hcG : Nat.card G = 2 ^ A * 3 ^ B * viiiU d.val := by rw [hG.1, hO d, hord]
  have huG : viiiU d.val ∣ Nat.card G := hcG ▸ dvd_mul_left _ _
  generalize viiiU d.val = u at *
  have hbt : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have h2 := Subgroup.card_top (G := G)
    rw [h, Subgroup.card_bot] at h2
    rw [← h2] at huG
    exact hu.ne_one (Nat.dvd_one.1 huG)
  obtain ⟨V, hV, -⟩ := Subgroup.exists_isMinimalNormal_le hbt
  haveI := hV.normal
  obtain ⟨r, hr, k, ⟨e⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hr
  have hc : Nat.card V = r ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk : k ≠ 0 := by
    rintro rfl
    exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hV.ne_bot
  have hpV : IsPGroup r V := IsPGroup.of_card hc
  have hidx : ¬ ¬ r ∣ V.index := fun h ↦ hV.ne_bot (no_normal_sylow hNS hG hr hV.normal hpV h)
  rw [not_not] at hidx
  have hVi : r ^ k * V.index = 2 ^ A * 3 ^ B * u := by rw [← hc, V.card_mul_index, hcG]
  have hrG : r ^ (k + 1) ∣ 2 ^ A * 3 ^ B * u := by
    rw [← hVi, pow_succ]; exact Nat.mul_dvd_mul_left _ hidx
  have hru : r ≠ u := by
    rintro rfl
    refine hu6 (Nat.dvd_of_mul_dvd_mul_right hr.pos ?_)
    rw [← pow_two]; exact (pow_dvd_pow r (by omega)).trans hrG
  have huV : ¬ u ∣ Nat.card V := by
    rw [hc]; exact fun h ↦ hru ((Nat.prime_dvd_prime_iff_eq hu hr).1 (hu.dvd_of_dvd_pow h)).symm
  have hrd : r ^ (k + 1) ∣ 2 ^ A * 3 ^ B :=
    (((Nat.coprime_primes hr hu).2 hru).pow_left _).dvd_of_dvd_mul_right hrG
  have hr23 : r = 2 ∨ r = 3 := by
    rcases hr.dvd_mul.1 ((dvd_pow_self r (by omega)).trans hrd) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h))
  have hkb := (hr.pow_dvd_iff_le_factorization (by positivity)).1 hrd
  have hko := ord_dvd hiso hu huG V hV.normal inferInstance huV hr hru
  rw [hc, hr.factorization_pow, Finsupp.single_eq_same] at hko
  have hr2 : r = 2 := by
    refine hr23.resolve_right ?_
    rintro rfl
    rw [(fact_two_three A B).2] at hkb
    rcases hAB with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ords.2.1] at hko; have := Nat.le_of_dvd (by omega) hko; omega
    · rw [ords.2.2.2] at hko; have := Nat.le_of_dvd (by omega) hko; omega
  subst hr2
  rw [(fact_two_three A B).1] at hkb
  -- the centralizer of `V`
  set C := centralizer (V : Set G) with hCdef
  have hVC : V ≤ C := by
    intro x hx
    rw [mem_centralizer_iff]
    intro y hy
    have : (e ⟨y, hy⟩) * (e ⟨x, hx⟩) = e ⟨x, hx⟩ * e ⟨y, hy⟩ := mul_comm _ _
    rw [← map_mul, ← map_mul] at this
    exact congrArg Subtype.val (e.injective this)
  have huC : ¬ u ∣ Nat.card C := by
    intro h
    haveI := Fact.mk hu
    obtain ⟨⟨y, hyC⟩, hy⟩ := exists_prime_orderOf_dvd_card' u h
    rw [Subgroup.orderOf_mk] at hy
    obtain ⟨⟨v, hv⟩, hv1⟩ := (V.ne_bot_iff_exists_ne_one).1 hV.ne_bot
    exact adj_of_commute hr hu hru hc hy hv (fun h ↦ hv1 (Subtype.ext h))
      (mem_centralizer_iff.1 hyC v hv).symm (hiso.nonadj hr hru)
  obtain ⟨a, b, hCab, haA, hbB⟩ := two_three_form hu (hcG ▸ C.card_subgroup_dvd_card) huC
  have hao := ord_dvd hiso hu huG C inferInstance inferInstance huC Nat.prime_two hu2.symm
  have hbo := ord_dvd hiso hu huG C inferInstance inferInstance huC Nat.prime_three hu3.symm
  rw [hCab, (fact_two_three a b).1] at hao
  rw [hCab, (fact_two_three a b).2] at hbo
  have hka : k ≤ a := by
    have h2 : 2 ^ k ∣ 2 ^ a * 3 ^ b := by rw [← hc, ← hCab]; exact card_dvd_of_le hVC
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 h2
    rwa [(fact_two_three a b).1] at this
  have hCi : C.index ∣ Nat.card (GL (Fin k) (ZMod 2)) := by
    obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
    rw [hCdef, ← hρ, Subgroup.index_ker]
    exact card_subgroup_dvd_card _
  have hCc : 2 ^ a * 3 ^ b * C.index = 2 ^ A * 3 ^ B * u := by rw [← hCab, C.card_mul_index, hcG]
  rcases hAB with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [ords.1] at hko hao
    rw [ords.2.1] at hbo
    obtain rfl : k = 4 := by omega
    obtain rfl : a = 4 := by omega
    rw [card_GL_small.2] at hCi
    have hb : b = 4 := by
      rcases (by omega : b = 0 ∨ b = 4) with rfl | h
      · have h2 : C.index = 1620 :=
          Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2 ^ 4 * 3 ^ 0) (hCc.trans (by norm_num))
        rw [h2] at hCi; exact absurd hCi (by norm_num)
      · exact h
    subst hb
    -- the Sylow 3-subgroup of `C` is normal
    haveI := Fact.mk Nat.prime_three
    obtain ⟨Q⟩ : Nonempty (Sylow 3 C) := inferInstance
    have hQ : Nat.card Q = 3 ^ 4 := by
      rw [Sylow.card_eq_multiplicity, hCab, (fact_two_three 4 4).2]
    have hVc : Nat.card (V.subgroupOf C) = 2 ^ 4 := by
      rw [Nat.card_congr (subgroupOfEquivOfLe hVC).toEquiv, hc]
    have hVn : V.subgroupOf C ≤ normalizer ((Q : Subgroup C) : Set C) := by
      refine le_trans ?_ (centralizer_le_normalizer _)
      intro v hv
      rw [mem_centralizer_iff]
      intro y _
      exact Subtype.ext (mem_centralizer_iff.1 y.2 v hv).symm
    have hsup : normalizer ((Q : Subgroup C) : Set C) = ⊤ := by
      refine Subgroup.eq_top_of_le_card _ (Nat.le_of_dvd Nat.card_pos ?_)
      rw [hCab]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) ?_ ?_
      · rw [← hVc]; exact card_dvd_of_le hVn
      · rw [← hQ]; exact card_dvd_of_le le_normalizer
    haveI hQn : (Q : Subgroup C).Normal := normalizer_eq_top_iff.1 hsup
    haveI : (Q : Subgroup C).Characteristic := Q.characteristic_of_normal hQn
    have hc' : Nat.card ((Q : Subgroup C).map C.subtype) = 3 ^ 4 :=
      (Subgroup.card_map_of_injective C.subtype_injective).trans hQ
    have h3 : ((Q : Subgroup C).map C.subtype) = ⊥ := by
      refine no_normal_sylow hNS hG Nat.prime_three inferInstance (IsPGroup.of_card hc') ?_
      have h4 := ((Q : Subgroup C).map C.subtype).card_mul_index
      rw [hc', hcG] at h4
      have : ((Q : Subgroup C).map C.subtype).index = 320 := by omega
      rw [this]; norm_num
    rw [h3, Subgroup.card_bot] at hc'
    norm_num at hc'
  · rw [ords.2.2.1] at hko hao
    rw [ords.2.2.2] at hbo
    obtain rfl : k = 3 := by omega
    obtain rfl : b = 0 := by omega
    rw [card_GL_small.1] at hCi
    obtain rfl : a = 3 := by omega
    have h2 : C.index = 756 := by have h9 := hCc; norm_num at h9; omega
    rw [h2] at hCi
    exact absurd hCi (by norm_num)

theorem viii_reduction (h1 : VIII_1) : VIII_reduction := by
  intro hO hS d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hns := viii_notSolvable h1 hO hS hd hG
  have hiso := viii_isolated h1 hO hd hG
  obtain ⟨A, B, hord, hu, hu6, hu2, hu3, hAB⟩ := viii_data hd
  have hcG : Nat.card G = 2 ^ A * 3 ^ B * viiiU d.val := by rw [hG.1, hO d, hord]
  have hsq : ¬ viiiU d.val ^ 2 ∣ Nat.card G := fun h ↦ hu6 (Nat.dvd_of_mul_dvd_mul_right hu.pos
    (by rw [← pow_two]; exact h.trans hcG.dvd))
  have huK : ¬ viiiU d.val ∣ Nat.card (solvableRadical G) := fun h ↦
    Rbar_not_solvable hns (quotient_solvable hiso hu hsq _ h)
  haveI : Nontrivial (Rbar G) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    haveI := h
    exact Rbar_not_solvable hns inferInstance
  have h2 := almostSimple_of_isolated (solvableRadical_Rbar G) hu (a := A) (b := B)
    ((Dvd.intro _ (card_Rbar G)).trans hcG.dvd) hu6
  exact ⟨hns, huK, h2.1, h2.2⟩

theorem viii_K (h1 : VIII_1) : VIII_K := by
  intro hO hS d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have hiso := viii_isolated h1 hO hd hG
  obtain ⟨-, huK, -, -⟩ := viii_reduction h1 hO hS d hd G hG
  obtain ⟨A, B, hord, hu, hu6, hu2, hu3, hAB⟩ := viii_data hd
  have hcG : Nat.card G = 2 ^ A * 3 ^ B * viiiU d.val := by rw [hG.1, hO d, hord]
  have huG : viiiU d.val ∣ Nat.card G := hcG ▸ dvd_mul_left _ _
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  obtain ⟨a, b, hK, -, -⟩ := two_three_form hu
    (hcG ▸ (solvableRadical G).card_subgroup_dvd_card) huK
  have hao := ord_dvd hiso hu huG _ hKn hKs huK Nat.prime_two hu2.symm
  have hbo := ord_dvd hiso hu huG _ hKn hKs huK Nat.prime_three hu3.symm
  rw [hK, (fact_two_three a b).1] at hao
  rw [hK, (fact_two_three a b).2] at hbo
  refine ⟨a, b, hK, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hao hbo
    rw [ords.1] at hao; rw [ords.2.1] at hbo
    exact ⟨hao, hbo⟩
  · rw [h] at hao hbo
    rw [ords.2.2.1] at hao; rw [ords.2.2.2] at hbo
    exact ⟨hao, hbo⟩

/-- The last computation of the proof, `S = PSU_4(2)`. -/
theorem viii_num4 : ∀ a < 8, ∀ b < 8, 4 ∣ a → 4 ∣ b → ∀ t ∈ [60, 360], ∀ k ∈ [1, 2, 4],
    t * k * (2 ^ a * 3 ^ b) ≠ 25920 := by decide +kernel

theorem viii_num3 : ∀ a < 8, ∀ b < 8, 3 ∣ a → 6 ∣ b → ∀ t ∈ [168, 504], ∀ k ∈ [1, 2, 3],
    t * k * (2 ^ a * 3 ^ b) ≠ 6048 := by decide +kernel

theorem exp_small {r a n : ℕ} (h : r ^ a ∣ n) (h8 : ¬ r ^ 8 ∣ n) : a < 8 := by
  by_contra h1
  exact h8 ((pow_dvd_pow r (by omega)).trans h)

def q7 : PrimePower := ⟨7, 1, by norm_num, by norm_num⟩
def q8 : PrimePower := ⟨2, 3, by norm_num, by norm_num⟩

theorem theorem_VIII (hA : III_centralizers_A) : Theorem_VIII := by
  intro hC hO hS hOut d hd G _ hG
  have h1 := viii_1 hA
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨-, huK, hsoc, huT⟩ := viii_reduction h1 hO hS d hd G hG
  obtain ⟨a, b, hK, k5, k7⟩ := viii_K h1 hO hS d hd G hG
  have hcG : Nat.card (Rbar G) * (2 ^ a * 3 ^ b) = lieOrder d.val := by
    rw [← hK, card_Rbar, hG.1, hO d]
  have hT := nonabSimple_soc hsoc
  have hTd : Nat.card (Soc G) ∣ lieOrder d.val :=
    (card_subgroup_dvd_card _).trans ⟨_, hcG.symm⟩
  obtain ⟨t1, t2⟩ := viii_2 hC hO (Soc G) hT
  -- the socle has order `t`, and `|G/K| = t k` with `k ∣ |Out|`
  have alt : ∀ n : ℕ, 5 ≤ n → Nonempty (Soc G ≃* alternatingGroup (Fin n)) →
      ∃ k, Nat.card (Rbar G) = n.factorial / 2 * k ∧ k ∣ if n = 6 then 4 else 2 := by
    rintro n hn ⟨e⟩
    have hN : NonabSimple (alternatingGroup (Fin n)) := by
      haveI := hT.2.1
      refine ⟨inferInstance, isSimpleGroup_congr e.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨e x, e y, fun h ↦ hxy (e.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h3⟩ := index_gen hN e
    refine ⟨k, ?_, hOut.2 n hn ▸ h3⟩
    rw [h2]; congr 1
    exact card_Alt n (by omega)
  rcases viii_cases hd with ⟨hu, hn, q, hdq, hq⟩ | ⟨hu, hn, q, hdq, hq⟩
  · obtain ⟨ha, hb⟩ := k5 hu
    rw [hn] at hTd hcG
    have a8 : a < 8 := exp_small ((dvd_mul_right _ _).trans ⟨_, (mul_comm _ _).trans hcG |>.symm⟩)
      (by norm_num)
    have b8 : b < 8 := exp_small ((dvd_mul_left _ _).trans ⟨_, (mul_comm _ _).trans hcG |>.symm⟩)
      (by norm_num)
    rcases t1 hTd with h | h | ⟨d', q', hd', hq', ⟨e⟩⟩
    · exfalso
      obtain ⟨k, h2, h3⟩ := alt 5 (by norm_num) h
      have h4 : k ∈ [1, 2, 4] := by
        rcases (Nat.dvd_prime Nat.prime_two).1 (by simpa using h3) with rfl | rfl <;> simp
      rw [h2, show Nat.factorial 5 / 2 = 60 by decide] at hcG
      exact viii_num4 a a8 b b8 ha hb 60 (by simp) k h4 hcG
    · exfalso
      obtain ⟨k, h2, h3⟩ := alt 6 (by norm_num) h
      have h4 : k ∈ [1, 2, 4] := by
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (by simpa using h3)
        interval_cases j <;> simp
      rw [h2, show Nat.factorial 6 / 2 = 360 by decide] at hcG
      exact viii_num4 a a8 b b8 ha hb 360 (by simp) k h4 hcG
    · have : d' = d := Subtype.ext (by rw [hd', hdq, pp_eq (hq'.trans hq.symm)])
      subst this
      exact iso_of_soc hG.1 e
  · obtain ⟨ha, hb⟩ := k7 hu
    rw [hn] at hTd hcG
    have a8 : a < 8 := exp_small ((dvd_mul_right _ _).trans ⟨_, (mul_comm _ _).trans hcG |>.symm⟩)
      (by norm_num)
    have b8 : b < 8 := exp_small ((dvd_mul_left _ _).trans ⟨_, (mul_comm _ _).trans hcG |>.symm⟩)
      (by norm_num)
    obtain ⟨d', q', ⟨hd', hq'⟩ | ⟨hd', hq'⟩, ⟨e⟩⟩ := t2 hTd
    · exfalso
      obtain ⟨k, h2, h3⟩ := index_lie hO hS hOut d' e
      rw [hd'] at h2 h3
      rcases hq' with hq' | hq'
      · obtain rfl : q' = q7 := pp_eq hq'
        rw [show lieOut (.A 1 q7) = 2 by decide +kernel] at h3
        rw [show lieOrder (.A 1 q7) = 168 by decide +kernel] at h2
        have h4 : k ∈ [1, 2, 3] := by
          rcases (Nat.dvd_prime Nat.prime_two).1 h3 with rfl | rfl <;> simp
        rw [h2] at hcG
        exact viii_num3 a a8 b b8 ha hb 168 (by simp) k h4 hcG
      · obtain rfl : q' = q8 := pp_eq hq'
        rw [show lieOut (.A 1 q8) = 3 by decide +kernel] at h3
        rw [show lieOrder (.A 1 q8) = 504 by decide +kernel] at h2
        have h4 : k ∈ [1, 2, 3] := by
          rcases (Nat.dvd_prime Nat.prime_three).1 h3 with rfl | rfl <;> simp
        rw [h2] at hcG
        exact viii_num3 a a8 b b8 ha hb 504 (by simp) k h4 hcG
    · have : d' = d := Subtype.ext (by rw [hd', hdq, pp_eq (hq'.trans hq.symm)])
      subst this
      exact iso_of_soc hG.1 e

theorem viii_Fam (hA : III_centralizers_A) : VIII_Fam := by
  intro h1 h2 h3 h4 d hd
  refine good_of h3 (theorem_VIII hA h1 h2 h3 h4 d ?_)
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [part] at hd <;> (try split_ifs at hd) <;> simp_all [InVIII]

end Kourovka.Blueprint.TD
