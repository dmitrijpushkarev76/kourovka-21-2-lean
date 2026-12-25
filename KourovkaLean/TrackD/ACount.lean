import KourovkaLean.TrackD.TTwo
import KourovkaLean.TrackD.BZero

/-!
# TEXT A, 1.5: the count of the elements of an isolated cyclic torus, for abstract groups

The source shows `|N(C) : C| = 4` by an explicit element of the normalizer. Here only `≤ 4` comes
from the matrices; equality follows from Sylow's theorem, because the number of the conjugates of
`C` is `1 mod t` and `|S : C| = 4 mod t`, `t ≥ 5`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup

/-- The number of elements in the conjugates of `C`. -/
theorem count_conj_w {S : Type} [Group S] [Finite S] {s : Set ℕ} {x : S} {c w : ℕ}
    (hc : Nat.card (centralizer {x}) = c)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) = w * c)
    (hpi : ∀ u ∈ centralizer {x}, IsPiElt s u)
    (hd : ∀ y₀ : S, y₀ ≠ 1 → IsPiElt s y₀ →
      (∀ g, y₀ ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
        (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {y₀}) ∧
      ∃ g : S, centralizer {y₀} = (centralizer {x}).map (MulAut.conj g).toMonoidHom) :
    piCount S s * (w * c) = Nat.card S * (c - 1) := by
  classical
  set C := centralizer {x} with hC
  let X := {y₀ : S // y₀ ≠ 1 ∧ IsPiElt s y₀}
  -- pairs `(g, u)` with `u ∈ C`
  let e : (S × {u : C // u ≠ 1}) ≃ (Σ y₀ : X, {g : S // g⁻¹ * y₀.1 * g ∈ C}) :=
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
        obtain ⟨⟨y₀, hw⟩, ⟨g, hg⟩⟩ := b
        have h1 : g * (g⁻¹ * y₀ * g) * g⁻¹ = y₀ := by group
        simp only [Sigma.mk.injEq]
        refine ⟨Subtype.ext h1, ?_⟩
        congr 1
        · funext g'; rw [h1]
        · exact proof_irrel_heq _ _ }
  have hfib : ∀ y₀ : X, Nat.card {g : S // g⁻¹ * y₀.1 * g ∈ C} = w * c := by
    rintro ⟨y₀, hw1, hw⟩
    obtain ⟨h1, g0, h2⟩ := hd y₀ hw1 hw
    rw [← hN]
    have key : ∀ g : S, g⁻¹ * y₀ * g ∈ C ↔ g0⁻¹ * g ∈ normalizer (C : Set S) := by
      intro g
      have h3 : g⁻¹ * y₀ * g ∈ C ↔ y₀ ∈ C.map (MulAut.conj g).toMonoidHom := by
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
        have h4 : y₀ ∈ C.map (MulAut.conj g0).toMonoidHom := by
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
  rw [Nat.card_prod, Nat.card_sigma, Finset.sum_congr rfl fun y₀ _ ↦ hfib y₀, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card {u : C // u ≠ 1} = c - 1 := by
    haveI := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hc]
  rw [h2] at h1
  exact h1.symm


/-- `N(P) = N(C)` for a Sylow subgroup `P ≤ C`, `C` cyclic, the centralizer of each of its nontrivial
elements. -/
theorem norm_sylow_eq {S : Type} [Group S] [Finite S] {x : S} {t : ℕ} (ht : t.Prime)
    (hcy : IsCyclic (centralizer {x}))
    (hb : ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x})
    (P : Sylow t S) (hP : (P : Subgroup S) ≤ centralizer {x}) (hP1 : (P : Subgroup S) ≠ ⊥) :
    normalizer (P : Set S) = normalizer (centralizer {x} : Set S) := by
  haveI := Fact.mk ht
  set C := centralizer {x} with hC
  have hcomm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := fun a ha b hb ↦
    congrArg Subtype.val ((IsCyclic.commGroup (α := C)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
  -- `t`-elements of `C` lie in `P`
  have hmem : ∀ z ∈ C, (∃ k, z ^ t ^ k = 1) → z ∈ (P : Subgroup S) := by
    rintro z hz ⟨k, hk⟩
    have h1 : IsPGroup t (zpowers z) := by
      rw [IsPGroup.iff_card]
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow ht).1 (orderOf_dvd_of_pow_eq_one hk)
      exact ⟨j, by rw [Nat.card_zpowers, hj]⟩
    have h2 : zpowers z ≤ normalizer (P : Set S) := by
      rw [zpowers_le]
      refine mem_normalizer_iff.2 fun y ↦ ?_
      constructor
      · intro hy
        rw [hcomm z hz y (hP hy), mul_inv_cancel_right]; exact hy
      · intro hy
        have h3 : z * y * z⁻¹ ∈ C := hP hy
        have h4 : y ∈ C := by
          have := mul_mem (mul_mem (inv_mem hz) h3) hz
          rwa [show z⁻¹ * (z * y * z⁻¹) * z = y by group] at this
        rwa [hcomm z hz y h4, mul_inv_cancel_right] at hy
    have h3 := P.isPGroup'.to_sup_of_normal_left' h1 h2
    have h4 : (P : Subgroup S) ⊔ zpowers z ≤ P := P.is_maximal'.2 h3 le_sup_left
    exact h4 ((le_sup_right : zpowers z ≤ (P : Subgroup S) ⊔ zpowers z) (mem_zpowers z))
  apply le_antisymm
  · obtain ⟨⟨x0, hx0⟩, hx01⟩ := ((P : Subgroup S).ne_bot_iff_exists_ne_one).1 hP1
    replace hx01 : x0 ≠ 1 := fun h ↦ hx01 (Subtype.ext h)
    intro n hn
    have h1 : n * x0 * n⁻¹ ∈ P := ((mem_normalizer_iff.1 hn) x0).1 hx0
    have h2 : n * x0 * n⁻¹ ≠ 1 := by
      intro h; exact hx01 (by simpa using h)
    have h3 := hb _ (hP h1) h2
    rw [cent_conj, hb _ (hP hx0) hx01] at h3
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      change _ ∈ C
      rw [← h3]; exact ⟨y, hy, rfl⟩
    · intro hy
      change _ ∈ C at hy
      rw [← h3] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
      exact (mul_left_cancel (mul_right_cancel hzy)) ▸ hz
  · intro n hn
    have key : ∀ m ∈ normalizer (C : Set S), ∀ y ∈ (P : Subgroup S), m * y * m⁻¹ ∈ (P : Subgroup S) := by
      intro m hm y hy
      refine hmem _ ((mem_normalizer_iff.1 hm y).1 (hP hy)) ?_
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨y, hy⟩
      exact ⟨k, by rw [conj_pow, show y ^ t ^ k = 1 from congrArg Subtype.val hk]; group⟩
    refine mem_normalizer_iff.2 fun y ↦ ⟨fun hy ↦ key n hn y hy, fun hy ↦ ?_⟩
    have := key n⁻¹ (inv_mem hn) _ hy
    rwa [show n⁻¹ * (n * y * n⁻¹) * n⁻¹⁻¹ = y by group] at this

section
variable {S : Type} [Group S] [Finite S] {s : Set ℕ} {c A : ℕ}
  (hs : ∀ t ∈ s, t.Prime ∧ 5 ≤ t ∧ ¬ t ∣ A ∧ ((A : ℕ) : ZMod t) = 4)
  (hsc : ∀ t : ℕ, t.Prime → (t ∣ c ↔ t ∈ s)) (hc0 : 0 < c) (hcard : Nat.card S = A * c)
  (hcyc : ∀ t ∈ s, ∀ x : S, orderOf x = t → IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = c)
include hs hsc hc0 hcard hcyc

omit hs hsc hc0 hcard in
/-- Every nontrivial π-element. -/
theorem tor_all {u : S} (hu1 : u ≠ 1) (hu : IsPiElt s u) :
    IsCyclic (centralizer {u}) ∧ Nat.card (centralizer {u}) = c ∧
      ∃ t ∈ s, ∃ k, orderOf (u ^ k) = t ∧ centralizer {u} = centralizer {u ^ k} := by
  obtain ⟨t, ht, htu⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hu1)
  have hts := hu t ht htu
  have hk := orderOf_pow_orderOf_div (orderOf_pos u).ne' htu
  set k := orderOf u / t
  obtain ⟨h1, h2⟩ := hcyc t hts _ hk
  have hle : centralizer {u} ≤ centralizer {u ^ k} := by
    intro a ha
    rw [mem_centralizer_singleton_iff] at ha ⊢
    exact ((show Commute a u from ha).pow_right k).eq
  have hge : centralizer {u ^ k} ≤ centralizer {u} := by
    intro a ha
    have huC : u ∈ centralizer {u ^ k} := mem_centralizer_singleton_iff.2 ((Commute.refl u).pow_right k).eq
    rw [mem_centralizer_singleton_iff]
    exact congrArg Subtype.val
      ((IsCyclic.commGroup (α := centralizer {u ^ k})).mul_comm ⟨a, ha⟩ ⟨u, huC⟩)
  have he := le_antisymm hle hge
  exact ⟨he ▸ h1, by rw [he]; exact h2, t, hts, k, hk, he⟩

omit hs hc0 hcard in
theorem tor_iso : PiIsolated S s := by
  rintro x ⟨t, hts, ht, htx⟩ r hr hrx
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at htx; exact ht.one_lt.ne' (Nat.dvd_one.1 htx)
  have hk := orderOf_pow_orderOf_div (orderOf_pos x).ne' htx
  obtain ⟨-, h2⟩ := hcyc t hts _ hk
  have hxC : x ∈ centralizer {x ^ (orderOf x / t)} :=
    mem_centralizer_singleton_iff.2 ((Commute.refl x).pow_right _).eq
  have h3 := orderOf_dvd_natCard (⟨x, hxC⟩ : centralizer {x ^ (orderOf x / t)})
  rw [Subgroup.orderOf_mk, h2] at h3
  exact (hsc r hr).1 (hrx.trans h3)

omit hs hc0 hcard in
theorem tor_b {t : ℕ} (ht : t ∈ s) {x : S} (hx : orderOf x = t) :
    ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x} := by
  intro u hu hu1
  obtain ⟨hcy, hc⟩ := hcyc t ht x hx
  have hpi : IsPiElt s u := by
    intro r hr hru
    refine (hsc r hr).1 (hru.trans ?_)
    rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _
  obtain ⟨-, h2, -⟩ := tor_all hcyc hu1 hpi
  refine (Subgroup.eq_of_le_of_card_ge ?_ (by rw [hc, h2])).symm
  intro a ha
  rw [mem_centralizer_singleton_iff]
  exact congrArg Subtype.val ((IsCyclic.commGroup (α := centralizer {x})).mul_comm ⟨a, ha⟩ ⟨u, hu⟩)

omit hsc hcyc in
theorem tor_sylow {t : ℕ} (ht : t ∈ s) {x : S} (hc : Nat.card (centralizer {x}) = c) :
    ∃ P : Sylow t S, (P : Subgroup S) ≤ centralizer {x} := by
  obtain ⟨htp, -, htA, -⟩ := hs t ht
  haveI := Fact.mk htp
  obtain ⟨P0⟩ : Nonempty (Sylow t (centralizer {x})) := inferInstance
  set R := (P0 : Subgroup (centralizer {x})).map (centralizer {x}).subtype with hR
  have hcR : Nat.card R = t ^ (Nat.card S).factorization t := by
    rw [hR, Subgroup.card_map_of_injective (centralizer {x}).subtype_injective,
      P0.card_eq_multiplicity, hc, hcard]
    exact (rPart_mul_left htA hc0.ne').symm
  refine ⟨Sylow.ofCard R hcR, ?_⟩
  rintro y ⟨z, -, rfl⟩; exact z.2

theorem tor_conj {t t' : ℕ} (ht : t ∈ s) {x x' : S} (hx : orderOf x = t) (ht' : t' ∈ s)
    (hx' : orderOf x' = t') :
    ∃ g : S, centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
  haveI := Fact.mk (hs t' ht').1
  obtain ⟨P, hP⟩ := tor_sylow hs hc0 hcard ht' (hcyc t ht x hx).2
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
    exact (hs t' ht').1.ne_one h4.symm
  have h4 := tor_b hsc hcyc ht hx _ h2 h3
  refine ⟨g⁻¹, ?_⟩
  rw [← h4, ← cent_conj]
  congr 2; group

theorem tor_index {t : ℕ} (ht : t ∈ s) {x : S} (hx : orderOf x = t)
    (hw : ∃ w ≤ 4, Nat.card (normalizer (centralizer {x} : Set S)) = w * c) :
    Nat.card (normalizer (centralizer {x} : Set S)) = 4 * c := by
  obtain ⟨htp, ht5, htA, hA4⟩ := hs t ht
  haveI := Fact.mk htp
  obtain ⟨hcy, hc⟩ := hcyc t ht x hx
  obtain ⟨w, hw4, hwc⟩ := hw
  obtain ⟨P, hP⟩ := tor_sylow hs hc0 hcard ht hc
  have hP1 : (P : Subgroup S) ≠ ⊥ := by
    intro h
    have h1 := P.card_eq_multiplicity
    rw [show Nat.card P = 1 from Subgroup.card_eq_one.2 h] at h1
    have h2 : t ∣ Nat.card S := hx ▸ orderOf_dvd_natCard x
    have h3 := (htp.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h2
    exact htp.ne_one (Nat.dvd_one.1 (h1 ▸ dvd_pow_self t (by omega)))
  have h1 := norm_sylow_eq htp hcy (tor_b hsc hcyc ht hx) P hP hP1
  have h2 := (normalizer (P : Set S)).card_mul_index
  rw [← Sylow.card_eq_index_normalizer, h1, hwc, hcard] at h2
  have h3 : w * Nat.card (Sylow t S) = A := Nat.eq_of_mul_eq_mul_right hc0 (by rw [← h2]; ring)
  have h4 := card_sylow_modEq_one t S
  have h5 : ((w : ℕ) : ZMod t) = ((4 : ℕ) : ZMod t) := by
    have h6 := congrArg (Nat.cast : ℕ → ZMod t) h3
    rw [Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).2 h4, Nat.cast_one, mul_one, hA4] at h6
    rw [h6]; norm_num
  have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h5
  have h7 : w = 4 := Nat.ModEq.eq_of_lt_of_lt h6 (by omega) (by omega)
  rw [hwc, h7]

theorem tor_count (hne : ∃ t, t ∈ s) (hw : ∀ t ∈ s, ∀ x : S, orderOf x = t →
      ∃ w ≤ 4, Nat.card (normalizer (centralizer {x} : Set S)) = w * c) :
    piCount S s * (4 * c) = Nat.card S * (c - 1) := by
  obtain ⟨t, ht⟩ := hne
  haveI := Fact.mk (hs t ht).1
  have h1 : t ∣ Nat.card S := hcard ▸ ((hsc t (hs t ht).1).2 ht).mul_left _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' t h1
  obtain ⟨hcy, hc⟩ := hcyc t ht x hx
  refine count_conj_w hc (tor_index hs hsc hc0 hcard hcyc ht hx (hw t ht x hx)) (fun u hu r hr hru ↦ ?_)
    fun u hu1 hu ↦ ?_
  · refine (hsc r hr).1 (hru.trans ?_)
    rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _
  · obtain ⟨-, -, t', ht', k, hk, he⟩ := tor_all hcyc hu1 hu
    have h2 : ∀ g, u ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
        (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {u} := by
      intro g hg
      rw [← cent_conj] at hg ⊢
      exact (tor_b hsc hcyc ht ((orderOf_conj' g x).trans hx) u hg hu1).symm
    refine ⟨h2, ?_⟩
    obtain ⟨g, hg⟩ := tor_conj hs hsc hc0 hcard hcyc ht hx ht' hk
    exact ⟨g, he.trans hg⟩

end

end Kourovka.Blueprint.TD
