import KourovkaLean.Blueprint.PartIV
import KourovkaLean.TrackD.ClLemmas
import KourovkaLean.TrackD.Common
import KourovkaLean.TrackA.General
import KourovkaLean.TrackA.PSL2Main
import KourovkaLean.TrackB.General
import KourovkaLean.TrackA.AltBasics

/-!
# Part IV, section IV.1: 1.1 (b), 1.2 (`IV_11`, `IV_12`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup

theorem iv_11 : IV_11 := by
  intro S G _ _ _ hG D hD
  haveI := InCl.finite hG
  obtain ⟨-, f, hf⟩ := hG
  refine Nat.card_le_card_of_injective
    (fun s : {s : S // orderOf s ∈ D} ↦ (⟨f.symm s.1, hD _ s.2 _ (by simpa using hf (f.symm s.1))⟩ :
      {x : G // orderOf x ∈ D})) fun a b h ↦ ?_
  exact Subtype.ext (f.symm.injective (congrArg Subtype.val h))

/-- A group acting semiregularly on the nontrivial elements of a normal subgroup. -/
theorem card_modEq_of_free {G : Type*} [Group G] [Finite G] (U R : Subgroup G) [R.Normal]
    (h : ∀ u ∈ U, u ≠ 1 → ∀ r ∈ R, u * r = r * u → r = 1) : Nat.card R ≡ 1 [MOD Nat.card U] := by
  classical
  haveI := Fintype.ofFinite G
  let a : U →* MulAut R := (MulAut.conjNormal (H := R)).comp U.subtype
  letI : MulAction U R := MulAction.compHom R a
  have hs : ∀ (u : U) (r : R), ((u • r : R) : G) = u * r * (u : G)⁻¹ := fun u r ↦
    MulAut.conjNormal_apply (u : G) r
  -- the nontrivial elements
  let X := {r : R // r ≠ 1}
  letI : MulAction U X :=
    { smul := fun u r ↦ ⟨u • r.1, by
        intro h1; apply r.2
        have h2 := (hs u r.1).symm.trans (congrArg Subtype.val h1)
        simp only [OneMemClass.coe_one] at h2
        exact Subtype.ext (by simpa [mul_inv_eq_one] using h2)⟩
      one_smul := fun r ↦ Subtype.ext (one_smul _ r.1)
      mul_smul := fun u v r ↦ Subtype.ext (mul_smul u v r.1) }
  have hst : ∀ x : X, MulAction.stabilizer U x = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro u hu
    rw [mem_bot]
    by_contra hu1
    apply x.2
    have h1 : u • x.1 = x.1 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hu)
    have h2 := (hs u x.1).symm.trans (congrArg Subtype.val h1)
    exact Subtype.ext (h u u.2 (fun h3 ↦ hu1 (Subtype.ext h3)) x.1 x.1.2
      (mul_inv_eq_iff_eq_mul.1 h2))
  have h1 : Nat.card U ∣ Nat.card X := by
    have h2 := Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer U X)
    rw [h2, Nat.card_sigma]
    refine Finset.dvd_sum fun o _ ↦ ?_
    rw [hst]
    have := (⊥ : Subgroup U).card_eq_card_quotient_mul_card_subgroup
    rw [Subgroup.card_bot, mul_one] at this
    exact this ▸ dvd_rfl
  have h2 : Nat.card R = Nat.card X + 1 := by
    have : Nat.card (Option X) = Nat.card R := Nat.card_congr
      ((Equiv.optionSubtypeNe (1 : R)))
    rw [← this, Finite.card_option]
  rw [h2]
  have := (Nat.modEq_zero_iff_dvd.2 h1).add_right 1
  simpa using this

theorem rPart_two_le {r n : ℕ} (hn : n ≠ 0) : rPart r n ∣ n := Nat.ordProj_dvd n r

theorem iv_12 : IV_12 := by
  intro S G _ _ hS hG r k R hr hR hk
  haveI := hS.1
  haveI := InCl.finite hG
  haveI := hR
  have hc := hG.1
  have hn : Nat.card S ≠ 0 := Nat.card_pos.ne'
  -- the general part
  have key : ∀ u : ℕ, u.Prime → u ≠ r → Nonadjacent S r u → r ^ k ≡ 1 [MOD rPart u (Nat.card S)] := by
    intro u hu hur hna
    haveI := Fact.mk hu
    obtain ⟨U⟩ : Nonempty (Sylow u G) := inferInstance
    have hU : Nat.card U = rPart u (Nat.card S) := by rw [U.card_eq_multiplicity, hc]; rfl
    have h1 := card_modEq_of_free (U : Subgroup G) R (fun x hx hx1 v hv hxv ↦ ?_)
    · rw [hk] at h1; exact hU ▸ h1
    by_contra hv1
    obtain ⟨i, hi⟩ := (IsPGroup.iff_orderOf.1 U.isPGroup') ⟨x, hx⟩
    rw [orderOf_mk] at hi
    have hvr : orderOf v ∣ r ^ k := hk ▸ (orderOf_mk v hv ▸ orderOf_dvd_natCard _)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 hvr
    have hi0 : i ≠ 0 := by rintro rfl; exact hx1 (orderOf_eq_one_iff.1 (by simpa using hi))
    have hj0 : j ≠ 0 := by rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hj))
    have hcm : Commute v x := hxv.symm
    have h2 : orderOf (v * x) = r ^ j * u ^ i := by
      rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime, hi, hj]
      rw [hi, hj]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hu).2 (Ne.symm hur))
    obtain ⟨y, hy⟩ := InCl.exists_order hG (v * x) (k := r * u) (by
      rw [h2]; exact mul_dvd_mul (dvd_pow_self _ hj0) (dvd_pow_self _ hi0))
    exact hna ⟨y, hy⟩
  refine ⟨fun m hm hrm ↦ ?_, key⟩
  obtain ⟨h1m, hodd, hmd, hmc, hiso⟩ := hm
  have hm0 : m ≠ 0 := by omega
  have hmod : r ^ k ≡ 1 [MOD m] := by
    have hrk : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
    refine ((Nat.modEq_iff_dvd' hrk).2 ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p j hp hj ↦ ?_)).symm
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have hpm : p ∣ m := (dvd_pow_self p hj0.ne').trans hj
    have hpr : p ≠ r := by rintro rfl; exact hrm hpm
    have h1 := key p hp hpr (by
      rintro ⟨y, hy⟩
      exact hrm (hiso y ⟨p, hpm, hp, hy ▸ dvd_mul_left _ _⟩ r hr (hy ▸ dvd_mul_right _ _)))
    have h2 : p ^ j ∣ rPart p (Nat.card S) := pow_dvd_rPart hp hn (hj.trans hmd)
    exact h2.trans ((Nat.modEq_iff_dvd' hrk).1 h1.symm)
  refine ⟨hmod, fun hk0 ↦ ⟨?_, fun hr2 ↦ ?_⟩⟩
  · have h1 : r ^ k ∣ rPart r (Nat.card S) := pow_dvd_rPart hr hn (hc ▸ hk ▸ card_subgroup_dvd_card R)
    refine lt_of_le_of_ne (Nat.le_of_dvd (pow_pos hr.pos _) h1) fun h2 ↦ ?_
    have h3 : R = ⊥ := TD.no_normal_sylow hS hG hr hR (IsPGroup.of_card hk) (fun h4 ↦ by
      have h5 : r ^ k * r ∣ Nat.card S := by
        rw [← hc, ← R.card_mul_index, hk]; exact mul_dvd_mul_left _ h4
      have h6 := pow_dvd_rPart (k := k + 1) hr hn (by rwa [pow_succ])
      rw [← h2] at h6
      have := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).1 h6
      omega)
    rw [h3, Subgroup.card_bot] at hk
    have := Nat.one_lt_pow hk0 hr.one_lt
    omega
  · have h1 : Odd (r ^ k) := (hr.odd_of_ne_two hr2).pow
    have h2 := Nat.one_lt_pow hk0 hr.one_lt
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h2.le).1 hmod.symm
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := hodd
    have h3 : Even (m * t) := ⟨a, by omega⟩
    have h4 : Even t := (Nat.even_mul.1 h3).resolve_left (by rw [Nat.not_even_iff_odd]; exact ⟨b, hb⟩)
    obtain ⟨c, rfl⟩ := h4
    have : c ≠ 0 := by rintro rfl; simp at ht; omega
    have : m * 1 ≤ m * c := Nat.mul_le_mul_left _ (by omega)
    have : m * (c + c) = m * c + m * c := by ring
    omega

/-- A nontrivial finite solvable group has a normal subgroup of prime index. -/
theorem exists_prime_index {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q]
    (hQ : Group.IsSolvable Q) : ∃ P : Subgroup Q, P.Normal ∧ P.index.Prime := by
  haveI := hQ
  have h1 : commutator Q ≠ ⊤ := (IsSolvable.commutator_lt_top_of_nontrivial Q).ne
  haveI : Nontrivial (Q ⧸ commutator Q) := QuotientGroup.nontrivial_iff.2 h1
  obtain ⟨M, hM⟩ : ∃ M : Subgroup (Q ⧸ commutator Q), IsCoatom M := by
    obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom
      (⊥ : Subgroup (Q ⧸ commutator Q))).resolve_left bot_ne_top
    exact ⟨M, hM⟩
  let _ : CommGroup (Q ⧸ commutator Q) := { (inferInstance : Group (Q ⧸ commutator Q)) with
    mul_comm := by
      rintro ⟨x⟩ ⟨y⟩
      refine QuotientGroup.eq.2 ?_
      have h := commutator_mem_commutator (mem_top y⁻¹) (mem_top x⁻¹)
      rw [commutatorElement_def] at h
      have e : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y⁻¹⁻¹ * x⁻¹⁻¹ := by group
      rw [e]; exact h }
  have h2 : M.index.Prime := (Subgroup.isCoatom_iff_index_prime M).1 hM
  refine ⟨M.comap (QuotientGroup.mk' (commutator Q)), inferInstance, ?_⟩
  rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]

end Kourovka.Blueprint.TB4
