import KourovkaLean.Blueprint.LinksOdd
import KourovkaLean.TrackB.General
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# `Semiregular`
-/

namespace Kourovka.Blueprint

open Subgroup

namespace TrackE

/-- If a `v`-group `P` fixes the point `x₀` and no element of order `v` fixes another point, then
`|X| ≡ 1 mod |P|`. -/
theorem card_modEq_one {P X : Type*} [Group P] [Finite P] [MulAction P X] [Finite X] {v : ℕ}
    [Fact v.Prime] (hP : IsPGroup v P) (x₀ : X) (h0 : ∀ g : P, g • x₀ = x₀)
    (hf : ∀ g : P, orderOf g = v → ∀ x, g • x = x → x = x₀) :
    Nat.card X ≡ 1 [MOD Nat.card P] := by
  classical
  have hst : ∀ x : X, x ≠ x₀ → MulAction.stabilizer P x = ⊥ := by
    intro x hx
    by_contra hne
    haveI : Nontrivial (MulAction.stabilizer P x) := (nontrivial_iff_ne_bot _).2 hne
    have hdvd : v ∣ Nat.card (MulAction.stabilizer P x) := by
      obtain ⟨n, hn⟩ := (hP.to_subgroup (MulAction.stabilizer P x)).exists_card_eq
      rw [hn]
      refine dvd_pow_self v ?_
      rintro rfl
      have := Finite.one_lt_card (α := MulAction.stabilizer P x)
      rw [hn, pow_zero] at this
      omega
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' v hdvd
    exact hx (hf g ((orderOf_coe g).trans hg) x g.2)
  let Y := {x : X // x ≠ x₀}
  letI : MulAction P Y :=
    { smul := fun g x ↦ ⟨g • x.1, fun h ↦ x.2 (by
        have := congrArg (g⁻¹ • ·) h
        simpa [h0] using this)⟩
      one_smul := fun x ↦ Subtype.ext (one_smul P x.1)
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h x.1) }
  have hYst : ∀ y : Y, MulAction.stabilizer P y = ⊥ := by
    intro y
    rw [eq_bot_iff, ← hst y.1 y.2]
    intro g hg
    exact congrArg Subtype.val (show g • y = y from hg)
  have h1 : Nat.card P ∣ Nat.card Y := by
    haveI := Fintype.ofFinite Y
    haveI := Fintype.ofFinite (Quotient (MulAction.orbitRel P Y))
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer P Y), Nat.card_sigma]
    refine Finset.dvd_sum fun a _ ↦ ?_
    rw [hYst]
    exact dvd_of_eq (Nat.card_congr (QuotientGroup.quotientBot (G := P)).toEquiv).symm
  have h2 : Nat.card X = Nat.card Y + 1 := by
    haveI := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
    omega
  rw [h2]
  exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using h1) |>.symm

end TrackE

theorem semiregular : Semiregular := by
  intro G _ _ r v hr hv hrv hna A B hA hB hBA hvB m hm
  haveI := Fact.mk hr
  haveI := Fact.mk hv
  have key : ∀ y : G, orderOf y = v → ∀ a ∈ A, y * a * y⁻¹ * a⁻¹ ∈ B → a ∈ B := by
    intro y hy a ha hya
    by_contra haB
    let a' : G ⧸ B := QuotientGroup.mk a
    let y' : G ⧸ B := QuotientGroup.mk y
    have hc : Commute y' a' := by
      have h1 : (QuotientGroup.mk (y * a * y⁻¹ * a⁻¹) : G ⧸ B) = 1 := (QuotientGroup.eq_one_iff _).2 hya
      have h2 : y' * a' * y'⁻¹ * a'⁻¹ = 1 := h1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      exact h2
    have hy' : orderOf y' = v := orderOf_mk_eq hv B hvB hy
    have ha1 : a' ≠ 1 := fun h ↦ haB ((QuotientGroup.eq_one_iff a).1 h)
    have har : a' ^ r ^ m = 1 := by
      have : a ^ r ^ m ∈ B := by
        rw [← hm, relIndex]
        haveI : (B.subgroupOf A).Normal := inferInstance
        have := pow_index_mem (B.subgroupOf A) ⟨a, ha⟩
        exact this
      exact (QuotientGroup.eq_one_iff _).2 this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hr).1 (orderOf_dvd_of_pow_eq_one har)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact ha1 (orderOf_eq_one_iff.1 (by simpa using hk))
    let b := a' ^ r ^ (k - 1)
    have hb : orderOf b = r := by
      have h3 : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ]; congr 1; omega
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hr.ne_zero) (by rw [hk, h3]; exact dvd_mul_right _ _), hk, h3]
      exact Nat.mul_div_cancel_left _ (pow_pos hr.pos _)
    have hbc : Commute b y' := (hc.symm.pow_left _)
    have hcop : (orderOf b).Coprime (orderOf y') := by
      rw [hb, hy']; exact (Nat.coprime_primes hr hv).2 hrv
    have h4 := hbc.orderOf_mul_eq_mul_orderOf_of_coprime hcop
    rw [hb, hy'] at h4
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (s := B) (b * y')
    have h5 : r * v ∣ orderOf z := by
      rw [← h4, ← hz]
      exact orderOf_map_dvd (QuotientGroup.mk' B) z
    obtain ⟨c, hc'⟩ := h5
    have hz0 : 0 < orderOf z := orderOf_pos z
    refine hna ⟨z ^ c, ?_⟩
    have hc0 : c ≠ 0 := by rintro rfl; omega
    rw [orderOf_pow_of_dvd hc0 ⟨r * v, by rw [hc', mul_comm]⟩, hc']
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)
  refine ⟨key, ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow v G) := inferInstance
  haveI hBA' : (B.subgroupOf A).Normal := inferInstance
  let σ : G →* MulAut A := MulAut.conjNormal
  have hσ : ∀ g : G, (B.subgroupOf A).map (σ g).toMonoidHom = B.subgroupOf A := by
    intro g
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, mem_subgroupOf] at ha
      rw [mem_subgroupOf]
      change ((σ g a : A) : G) ∈ B
      rw [MulAut.conjNormal_apply]
      exact hB.conj_mem _ ha g
    · intro a ha
      refine ⟨σ g⁻¹ a, ?_, ?_⟩
      · rw [mem_subgroupOf] at ha
        rw [SetLike.mem_coe, mem_subgroupOf, MulAut.conjNormal_apply]
        exact hB.conj_mem _ ha g⁻¹
      · change σ g (σ g⁻¹ a) = a
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  letI : MulAction P (A ⧸ B.subgroupOf A) :=
    { smul := fun g x ↦ QuotientGroup.congr _ _ (σ g) (hσ g) x
      one_smul := fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H a =>
          change QuotientGroup.mk (σ (1 : P) a) = _
          rw [OneMemClass.coe_one, map_one]; rfl
      mul_smul := fun g h x ↦ by
        induction x using QuotientGroup.induction_on with
        | H a =>
          change QuotientGroup.mk (σ (g * h : P) a) = QuotientGroup.mk (σ g (σ h a))
          rw [Subgroup.coe_mul, map_mul]; rfl }
  have h1 := TrackE.card_modEq_one (P := P) (X := A ⧸ B.subgroupOf A) P.isPGroup' 1
    (fun g ↦ map_one (QuotientGroup.congr _ _ (σ g) (hσ g))) (fun g hg x hx ↦ by
      induction x using QuotientGroup.induction_on with
      | H a =>
        have h2 : (QuotientGroup.mk (σ g a) : A ⧸ B.subgroupOf A) = QuotientGroup.mk a := hx
        rw [eq_comm, QuotientGroup.eq, mem_subgroupOf] at h2
        have h3 : (a : G)⁻¹ * (g * a * (g : G)⁻¹) ∈ B := by
          have := h2
          rw [Subgroup.coe_mul, MulAut.conjNormal_apply] at this
          exact this
        refine (QuotientGroup.eq_one_iff a).2 (mem_subgroupOf.2 (key g ((orderOf_coe g).trans hg) a a.2 ?_))
        exact hB.mem_comm h3)
  rw [← index_eq_card, ← relIndex, hm, P.card_eq_multiplicity] at h1
  exact h1

end Kourovka.Blueprint
