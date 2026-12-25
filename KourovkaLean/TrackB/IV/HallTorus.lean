import KourovkaLean.TrackD.TTwo
import KourovkaLean.TrackA.TorusCount
import KourovkaLean.Blueprint.PartIV

/-!
# Self-centralizing tori: conjugacy, isolation and count, from the centralizers of the elements of
prime order
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup
open TD (cent_conj orderOf_conj')

/-- `count_conj` of `TrackD/TTwo.lean` with any index of the normalizer. -/
theorem count_conj_gen {S : Type} [Group S] [Finite S] {s : Set ℕ} {x : S} {c k : ℕ}
    (hc : Nat.card (centralizer {x}) = c)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) = k)
    (hpi : ∀ u ∈ centralizer {x}, IsPiElt s u)
    (hd : ∀ w : S, w ≠ 1 → IsPiElt s w →
      (∀ g, w ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
        (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {w}) ∧
      ∃ g : S, centralizer {w} = (centralizer {x}).map (MulAut.conj g).toMonoidHom) :
    piCount S s * (k) = Nat.card S * (c - 1) := by
  classical
  set C := centralizer {x} with hC
  let X := {w : S // w ≠ 1 ∧ IsPiElt s w}
  -- pairs `(g, u)` with `u ∈ C`
  let e : (S × {u : C // u ≠ 1}) ≃ (Σ w : X, {g : S // g⁻¹ * w.1 * g ∈ C}) :=
    { toFun := fun a ↦ ⟨⟨a.1 * a.2.1 * a.1⁻¹, fun h ↦ a.2.2 (Subtype.ext (by simpa using h)),
        fun r hr hsu ↦ hpi _ a.2.1.2 r hr (by rwa [orderOf_conj'] at hsu)⟩, ⟨a.1, by
          have : a.1⁻¹ * (a.1 * a.2.1 * a.1⁻¹) * a.1 = a.2.1 := by group
          rw [this]; exact a.2.1.2⟩⟩
      invFun := fun b ↦ ⟨b.2.1, ⟨⟨_, b.2.2⟩, fun h ↦ b.1.2.1 (by
        have h1 : (b.2.1 : S)⁻¹ * b.1.1 * b.2.1 = 1 := congrArg Subtype.val h
        have h2 := congrArg (fun y ↦ b.2.1 * y * (b.2.1 : S)⁻¹) h1
        simpa [mul_assoc] using h2)⟩⟩
      left_inv := fun a ↦ by
        refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
        change a.1⁻¹ * (a.1 * a.2.1 * a.1⁻¹) * a.1 = a.2.1
        group
      right_inv := fun b ↦ by
        obtain ⟨⟨w, hw⟩, ⟨g, hg⟩⟩ := b
        have h1 : g * (g⁻¹ * w * g) * g⁻¹ = w := by group
        simp only [Sigma.mk.injEq]
        refine ⟨Subtype.ext h1, ?_⟩
        congr 1
        · funext g'; rw [h1]
        · exact proof_irrel_heq _ _ }
  have hfib : ∀ w : X, Nat.card {g : S // g⁻¹ * w.1 * g ∈ C} = k := by
    rintro ⟨w, hw1, hw⟩
    obtain ⟨h1, g0, h2⟩ := hd w hw1 hw
    rw [← hN]
    have key : ∀ g : S, g⁻¹ * w * g ∈ C ↔ g0⁻¹ * g ∈ normalizer (C : Set S) := by
      intro g
      have h3 : g⁻¹ * w * g ∈ C ↔ w ∈ C.map (MulAut.conj g).toMonoidHom := by
        constructor
        · intro h
          exact ⟨_, h, by
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group⟩
        · rintro ⟨z, hz, rfl⟩
          simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
          have : g⁻¹ * (g * z * g⁻¹) * g = z := by group
          rw [this]; exact hz
      rw [h3]
      constructor
      · intro h
        have h4 := (h1 g h).trans h2
        rw [mem_normalizer_iff]
        have h5 : ∀ y, g * y * g⁻¹ ∈ C.map (MulAut.conj g).toMonoidHom ↔ y ∈ C := fun y ↦ by
          constructor
          · rintro ⟨z, hz, hzy⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
            exact (mul_left_cancel (mul_right_cancel hzy)) ▸ hz
          · intro hy; exact ⟨y, hy, rfl⟩
        have h6 : ∀ y, g0 * y * g0⁻¹ ∈ C.map (MulAut.conj g0).toMonoidHom ↔ y ∈ C := fun y ↦ by
          constructor
          · rintro ⟨z, hz, hzy⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
            exact (mul_left_cancel (mul_right_cancel hzy)) ▸ hz
          · intro hy; exact ⟨y, hy, rfl⟩
        intro y
        rw [← h5 y, h4, ← h6]
        have : g0 * (g0⁻¹ * g * y * (g0⁻¹ * g)⁻¹) * g0⁻¹ = g * y * g⁻¹ := by group
        rw [this]
      · intro h
        have h4 : w ∈ C.map (MulAut.conj g0).toMonoidHom := by
          rw [← h2]; exact mem_centralizer_singleton_iff.2 rfl
        obtain ⟨z, hz, hzw⟩ := h4
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzw
        have h5 := (mem_normalizer_iff.1 (inv_mem h) z).1 hz
        refine ⟨_, h5, ?_⟩
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
        rw [← hzw]; group
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g0⁻¹ * g.1, (key g.1).1 g.2⟩
        invFun := fun n ↦ ⟨g0 * n.1, (key _).2 (by rw [inv_mul_cancel_left]; exact n.2)⟩
        left_inv := fun g ↦ Subtype.ext (by simp)
        right_inv := fun n ↦ Subtype.ext (by simp) }
  have h1 := Nat.card_congr e
  haveI : Fintype X := Fintype.ofFinite _
  rw [Nat.card_prod, Nat.card_sigma, Finset.sum_congr rfl fun w _ ↦ hfib w, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card {u : C // u ≠ 1} = c - 1 := by
    haveI := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hc]
  rw [h2] at h1
  exact h1.symm

section
variable {S : Type} [Group S] [Finite S] {m : ℕ}
  (hC : ∀ (t : ℕ) (x : S), t.Prime → t ∣ m → orderOf x = t →
    IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = m)
include hC

theorem ht_free {t : ℕ} {x : S} (ht : t.Prime) (htm : t ∣ m) (hx : orderOf x = t) :
    ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x} := by
  intro u hu hu1
  obtain ⟨hcy, hc⟩ := hC t x ht htm hx
  obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hu1)
  have hrm : r ∣ m := hru.trans (by rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _)
  have hw : orderOf (u ^ (orderOf u / r)) = r := orderOf_pow_orderOf_div (orderOf_pos u).ne' hru
  obtain ⟨-, hc'⟩ := hC r _ hr hrm hw
  have h1 : centralizer {u} ≤ centralizer {u ^ (orderOf u / r)} := by
    intro y hy
    rw [mem_centralizer_singleton_iff] at hy ⊢
    exact (Commute.pow_right (show Commute y u from hy) _).eq
  have h2 : centralizer {x} ≤ centralizer {u} := by
    intro y hy
    rw [mem_centralizer_singleton_iff]
    letI := IsCyclic.commGroup (α := centralizer {x})
    exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : centralizer {x}) ⟨u, hu⟩)
  have h3 := Subgroup.eq_of_le_of_card_ge (h2.trans h1) (by rw [hc, hc'])
  exact le_antisymm (h3 ▸ h1) h2

theorem ht_iso : PiIsolated S (piOf m) := by
  rintro y ⟨t, htm, ht, hty⟩ r hr hry
  have hw : orderOf (y ^ (orderOf y / t)) = t := orderOf_pow_orderOf_div (orderOf_pos y).ne' hty
  obtain ⟨-, hc⟩ := hC t _ ht htm hw
  have h1 : y ∈ centralizer {y ^ (orderOf y / t)} := by
    rw [mem_centralizer_singleton_iff]
    exact (Commute.pow_right (Commute.refl y) _).eq
  have h2 := _root_.orderOf_dvd_natCard (⟨y, h1⟩ : centralizer {y ^ (orderOf y / t)})
  rw [Subgroup.orderOf_mk, hc] at h2
  exact hry.trans h2

variable (hm : m.Coprime (Nat.card S / m)) (hmS : m ∣ Nat.card S)
include hm hmS

theorem ht_sylow {t t' : ℕ} {x : S} (ht : t.Prime) (htm : t ∣ m) (hx : orderOf x = t)
    (ht' : t'.Prime) (htm' : t' ∣ m) :
    ∃ P : Sylow t' S, (P : Subgroup S) ≤ centralizer {x} := by
  haveI := Fact.mk ht'
  obtain ⟨-, hc⟩ := hC t x ht htm hx
  obtain ⟨P0⟩ : Nonempty (Sylow t' (centralizer {x})) := inferInstance
  set R := (P0 : Subgroup (centralizer {x})).map (centralizer {x}).subtype with hR
  have hcR : Nat.card R = t' ^ (Nat.card S).factorization t' := by
    rw [hR, Subgroup.card_map_of_injective (centralizer {x}).subtype_injective,
      P0.card_eq_multiplicity, hc]
    congr 1
    have h1 : ¬ t' ∣ Nat.card S / m := fun h ↦
      ht'.one_lt.not_ge (Nat.le_of_dvd one_pos (hm ▸ Nat.dvd_gcd htm' h))
    have h0 : Nat.card S ≠ 0 := Nat.card_pos.ne'
    have h2 : Nat.card S = m * (Nat.card S / m) := (Nat.mul_div_cancel' hmS).symm
    have h3 : m ≠ 0 := by rintro h; rw [h, zero_mul] at h2; exact h0 h2
    have h4 : Nat.card S / m ≠ 0 := by rintro h; rw [h, mul_zero] at h2; exact h0 h2
    conv_rhs => rw [h2]
    rw [Nat.factorization_mul h3 h4, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h1,
      add_zero]
  refine ⟨Sylow.ofCard R hcR, ?_⟩
  rintro y ⟨z, -, rfl⟩; exact z.2

theorem ht_conj {t t' : ℕ} {x x' : S} (ht : t.Prime) (htm : t ∣ m) (hx : orderOf x = t)
    (ht' : t'.Prime) (htm' : t' ∣ m) (hx' : orderOf x' = t') :
    ∃ g : S, centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
  haveI := Fact.mk ht'
  obtain ⟨P, hP⟩ := ht_sylow hC hm hmS ht htm hx ht' htm'
  have h1 : IsPGroup t' (zpowers x') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
  obtain ⟨P1, hP1⟩ := h1.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S P1 P
  have h2 : g * x' * g⁻¹ ∈ centralizer {x} := by
    refine hP ?_
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul x' (MulAut.conj g) _ (hP1 (mem_zpowers x'))
  have h3 : g * x' * g⁻¹ ≠ 1 := by
    intro h
    have h4 := orderOf_conj' g x'
    rw [h, orderOf_one, hx'] at h4
    exact ht'.ne_one h4.symm
  have h4 := ht_free hC ht htm hx _ h2 h3
  refine ⟨g⁻¹, ?_⟩
  rw [← h4, ← cent_conj]
  congr 2; group

/-- The number of nontrivial `π(m)`-elements. -/
theorem ht_count {t k : ℕ} {x : S} (ht : t.Prime) (htm : t ∣ m) (hx : orderOf x = t)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) = k) :
    piCount S (piOf m) * k = Nat.card S * (m - 1) := by
  obtain ⟨-, hc⟩ := hC t x ht htm hx
  refine count_conj_gen hc hN (fun u hu r hr hru ↦ ?_) fun w hw1 hw ↦ ?_
  · exact hru.trans (by rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _)
  have h1 : ∀ g, w ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
      (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {w} := by
    intro g hg
    rw [← cent_conj] at hg ⊢
    exact (ht_free hC ht htm ((orderOf_conj' g x).trans hx) w hg hw1).symm
  refine ⟨h1, ?_⟩
  obtain ⟨r, hr, hrw⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hw1)
  have hz : orderOf (w ^ (orderOf w / r)) = r := orderOf_pow_orderOf_div (orderOf_pos w).ne' hrw
  obtain ⟨g, hg⟩ := ht_conj hC hm hmS ht htm hx hr (hw r hr hrw) hz
  refine ⟨g, (h1 g ?_).symm⟩
  rw [← hg, mem_centralizer_singleton_iff]
  exact ((Commute.refl w).pow_right _).eq

/-- Sylow's theorem gives `|N : C|` modulo `t`. -/
theorem ht_index {t k : ℕ} {x : S} (ht : t.Prime) (htm : t ∣ m) (hx : orderOf x = t)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) = k * m) :
    Nat.card S / m ≡ k [MOD t] := by
  haveI := Fact.mk ht
  obtain ⟨P, hP⟩ := ht_sylow hC hm hmS ht htm hx ht htm
  obtain ⟨hcy, hc⟩ := hC t x ht htm hx
  have hfree := ht_free hC ht htm hx
  have hP1 : ∃ y ∈ (P : Subgroup S), y ≠ 1 := by
    have h1 : t ∣ Nat.card P := P.dvd_card_of_dvd_card (htm.trans hmS)
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t h1
    exact ⟨y, y.2, fun h ↦ by
      rw [← Subgroup.orderOf_coe, h, orderOf_one] at hy; exact ht.ne_one hy.symm⟩
  obtain ⟨y, hyP, hy1⟩ := hP1
  have hNN : normalizer ((P : Subgroup S) : Set S) = normalizer (centralizer {x} : Set S) := by
    ext n
    constructor
    · intro hn
      have h1 : n * y * n⁻¹ ∈ (P : Subgroup S) := (mem_normalizer_iff.1 hn y).1 hyP
      have h2 : centralizer {n * y * n⁻¹} = centralizer {x} := hfree _ (hP h1) (by
        intro h; exact hy1 (by simpa [mul_inv_eq_one] using h))
      rw [cent_conj, hfree y (hP hyP) hy1] at h2
      exact cj_eq_iff.1 h2
    · intro hn
      refine cj_eq_iff.1 ?_
      -- both are the Sylow subgroup of the abelian group `C`
      have h1 : ((P : Subgroup S).map (MulAut.conj n).toMonoidHom) ≤ centralizer {x} := by
        have := cj_eq_iff.2 hn
        rw [← this]; exact map_mono hP
      letI := IsCyclic.commGroup (α := centralizer {x})
      let Q := P.subtype hP
      let P' : Sylow t S := MulAut.conj n • P
      have hP' : (P' : Subgroup S) = (P : Subgroup S).map (MulAut.conj n).toMonoidHom := rfl
      let Q' := P'.subtype (hP' ▸ h1)
      haveI : (Q : Subgroup (centralizer {x})).Normal := inferInstance
      have h2 : Q' = Q := by
        haveI := Sylow.unique_of_normal Q inferInstance
        exact Subsingleton.elim _ _
      have h3 : (P' : Subgroup S).subgroupOf (centralizer {x}) =
          (P : Subgroup S).subgroupOf (centralizer {x}) := congrArg Sylow.toSubgroup h2
      rw [subgroupOf_inj, inf_eq_left.2 (hP' ▸ h1), inf_eq_left.2 hP] at h3
      exact h3
  have h4 : Nat.card (Sylow t S) ≡ 1 [MOD t] := card_sylow_modEq_one t S
  have h5 : Nat.card (Sylow t S) * (k * m) = Nat.card S := by
    have h6 : Nat.card (Sylow t S) = (normalizer ((P : Subgroup S) : Set S)).index :=
      Sylow.card_eq_index_normalizer P
    rw [h6, hNN, ← hN, mul_comm, Subgroup.card_mul_index]
  have h6 : Nat.card S / m = Nat.card (Sylow t S) * k := by
    have h0 : 0 < m := Nat.pos_of_ne_zero (by
      rintro rfl; rw [zero_dvd_iff] at hmS; exact Nat.card_pos.ne' hmS)
    rw [← h5, ← mul_assoc, Nat.mul_div_cancel _ h0]
  rw [h6]
  simpa using h4.mul_right k

end

end Kourovka.Blueprint.TB4
