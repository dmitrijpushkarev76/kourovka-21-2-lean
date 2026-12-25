import KourovkaLean.TrackG.ETorus
import KourovkaLean.TrackB.IV.TorCent
import KourovkaLean.TrackB.IV.HallTorus

/-!
# TEXT E, Lemma 1: `E_1`
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup TB4
open TD (cent_conj orderOf_conj')
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-- The elements `g u g⁻¹`, `1 ≠ u ∈ C = C_S(x)`, if `C = C_S(u)` for all these `u`. -/
theorem count_ge {S : Type} [Group S] [Finite S] {s : Set ℕ} {x : S} {c k : ℕ}
    (hc : Nat.card (centralizer {x}) = c)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) ≤ k)
    (hpi : ∀ u ∈ centralizer {x}, IsPiElt s u)
    (hfree : ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x}) :
    Nat.card S * (c - 1) ≤ k * piCount S s := by
  classical
  haveI := Fintype.ofFinite S
  set C := centralizer {x} with hC
  let X := {w : S // w ≠ 1 ∧ IsPiElt s w}
  haveI : Fintype X := Fintype.ofFinite _
  let U := {u : C // u ≠ 1}
  haveI : Fintype U := Fintype.ofFinite _
  let f : S × U → X := fun a ↦ ⟨a.1 * a.2.1 * a.1⁻¹, fun h ↦ a.2.2 (Subtype.ext (by simpa using h)),
    fun r hr hsu ↦ hpi _ a.2.1.2 r hr (by rwa [orderOf_conj'] at hsu)⟩
  have hU : Nat.card U = c - 1 := by
    have h1 : Nat.card (Option U) = Nat.card C := Nat.card_congr (Equiv.optionSubtypeNe (1 : C))
    rw [Finite.card_option] at h1
    omega
  have key := Finset.card_le_mul_card_image_of_maps_to (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) k fun b _ ↦ ?_
  · rw [Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_prod, hU] at key
    exact key
  · rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun a ↦ f a = b) with h | ⟨a0, ha0⟩
    · rw [h]; exact Nat.zero_le _
    have h0 : f a0 = b := (Finset.mem_filter.1 ha0).2
    refine le_trans ?_ hN
    rw [← Nat.card_eq_finsetCard]
    have hin : ∀ a : {a // a ∈ Finset.univ.filter fun a ↦ f a = b},
        a0.1⁻¹ * a.1.1 ∈ normalizer (C : Set S) := by
      rintro ⟨a, ha⟩
      have h1 : f a = f a0 := (Finset.mem_filter.1 ha).2.trans h0.symm
      have h2 : a.1 * a.2.1 * a.1⁻¹ = a0.1 * a0.2.1 * a0.1⁻¹ := congrArg Subtype.val h1
      have h3 : (a0.1⁻¹ * a.1) * (a.2.1 : S) * (a0.1⁻¹ * a.1)⁻¹ = a0.2.1 := by
        calc _ = a0.1⁻¹ * (a.1 * a.2.1 * a.1⁻¹) * a0.1 := by group
          _ = _ := by rw [h2]; group
      refine cj_eq_iff.1 ?_
      have h4 := hfree _ a.2.1.2 (fun h ↦ a.2.2 (Subtype.ext h))
      have h5 := hfree _ a0.2.1.2 (fun h ↦ a0.2.2 (Subtype.ext h))
      rw [← h3, cent_conj, h4] at h5
      exact h5
    refine Nat.card_le_card_of_injective (fun a ↦ (⟨_, hin a⟩ : normalizer (C : Set S))) ?_
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have h1 : a.1 = a'.1 := mul_left_cancel (congrArg Subtype.val h)
    have h2 : f a = f a' := (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 ha').2.symm
    have h3 : a.1 * a.2.1 * a.1⁻¹ = a'.1 * a'.2.1 * a'.1⁻¹ := congrArg Subtype.val h2
    rw [h1] at h3
    exact Subtype.ext (Prod.ext h1 (Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h3)))))

theorem e_c_ge {d : LieTypeIndex} (hd : InE d) {c : ℕ} (hc : IsEC d c) : 5 ≤ c := by
  obtain ⟨-, -, -, h, -⟩ := (e_1_num d hd).2.2 c hc
  have : 4 ≤ eAut d := by cases d <;> simp [eAut]
  omega

theorem e_diag {d : LieTypeIndex} (hd : InE d) : diagNumber d = 1 := by
  cases d <;> simp only [InE] at hd <;> rfl

theorem conj_stable {d : ValidLieTypeIndex} {T : Subgroup d.AmbientGroup} (hT : StableTorus d T)
    {g : d.AmbientGroup} (hg : d.steinberg g = g) :
    StableTorus d (T.map (MulAut.conj g).toMonoidHom) := by
  have key : (T.map (MulAut.conj g).toMonoidHom).map d.steinberg =
      (T.map d.steinberg).map (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    simp [hg]
  refine ⟨?_, by rw [key, hT.2]⟩
  obtain ⟨h, h1⟩ := hT.1
  refine ⟨g * h, ?_⟩
  rw [h1, Subgroup.map_map]; congr 1
  ext x; simp [mul_assoc]

theorem torus_comm {d : ValidLieTypeIndex} {T : Subgroup d.AmbientGroup} (hT : IsAmbientTorus d T) :
    ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := by
  obtain ⟨g, rfl⟩ := hT
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]

section
variable (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
  (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
  (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers) (hTT : Ext_TorusTables)
include hO hQ hL hU hTC hTP hTO hCC hTT

/-- 1.2: exactly one stable torus contains `x`; it is `C_S(x)`. -/
theorem e_cent {d : ValidLieTypeIndex} (hd : InE d.val) {c : ℕ} (hc : IsEC d.val c)
    (e : d.Group ≃* d.FixedPoints) {s : ℕ} (hs : s.Prime) (hsc : s ∣ c) {x : d.Group}
    (hx : orderOf x = s) :
    (Nat.card (centralizer {x}) = c ∧ ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) ∧
    ∃ T : Subgroup d.AmbientGroup, StableTorus d T ∧ ((e x : d.FixedPoints) : d.AmbientGroup) ∈ T ∧
      (∀ T', StableTorus d T' → ((e x : d.FixedPoints) : d.AmbientGroup) ∈ T' → T' = T) ∧
      ∀ y : d.Group, y ∈ centralizer {x} ↔ ((e y : d.FixedPoints) : d.AmbientGroup) ∈ T := by
  obtain ⟨-, -, hnum⟩ := e_1_num d.val hd
  obtain ⟨n1, -, -, n4, -⟩ := hnum c hc
  have hp := d.val.characteristic_prime
  have hpc : ¬ d.val.characteristic ∣ c := fun h ↦ hp.one_lt.not_ge
    (Nat.le_of_dvd one_pos (n1 ▸ Nat.dvd_gcd h (dvd_mul_left _ _)))
  have hox : orderOf ((e x : d.FixedPoints) : d.AmbientGroup) = s := by
    rw [Subgroup.orderOf_coe, ← hx]; exact e.orderOf_eq x
  have hsum := e_sum hO hQ hL hU hTC hTP hTO hCC hd (e x).2 (by
    rw [hox]
    exact (Nat.coprime_primes hs hp).2 fun h ↦ hpc (h ▸ hsc))
  have hT : ∀ T, StableTorus d T → ((e x : d.FixedPoints) : d.AmbientGroup) ∈ T →
      Nat.card (ambientFixed d T) = c := fun T h1 h2 ↦ by
    refine (e_torus hTT d hd c hc T h1 s hs hsc ?_).1
    have h5 : ((e x : d.FixedPoints) : d.AmbientGroup) ∈ ambientFixed d T := ⟨h2, (e x).2⟩
    rw [← hox, ← Subgroup.orderOf_mk _ h5]
    exact _root_.orderOf_dvd_natCard _
  have hcf := cent_of_orders hsum hpc hT
  have hcg := cent_group e x hcf
  refine ⟨hcg, ?_⟩
  obtain ⟨t, t1, t2, -⟩ := hsum
  rw [hcf.1, rPart, Nat.factorization_eq_zero_of_not_dvd hpc] at t2
  obtain ⟨T, hTs⟩ := Finset.card_eq_one.1 (t2.trans (by norm_num))
  obtain ⟨hT1, hT2⟩ := (t1 T).1 (hTs ▸ Finset.mem_singleton_self T)
  refine ⟨T, hT1, hT2, fun T' h1 h2 ↦ ?_, ?_⟩
  · have := (t1 T').2 ⟨h1, h2⟩
    rw [hTs] at this; exact Finset.mem_singleton.1 this
  have hle : ambientFixed d T ≤ fixedSubgroup d.steinberg ⊓
      centralizer {((e x : d.FixedPoints) : d.AmbientGroup)} := fun a ha ↦
    ⟨ha.2, mem_centralizer_singleton_iff.2 (torus_comm hT1.1 a ha.1 _ hT2)⟩
  haveI : Finite ↥(fixedSubgroup d.steinberg ⊓
      centralizer {((e x : d.FixedPoints) : d.AmbientGroup)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcf.1]; omega)
  have h6 := Subgroup.eq_of_le_of_card_ge hle (by rw [hT T hT1 hT2, hcf.1])
  intro y
  have h7 : y ∈ centralizer {x} ↔ ((e y : d.FixedPoints) : d.AmbientGroup) ∈
      fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)} := by
    rw [mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    constructor
    · intro h1
      refine ⟨(e y).2, ?_⟩
      have := congrArg (fun z ↦ ((e z : d.FixedPoints) : d.AmbientGroup)) h1
      simp only [map_mul, Subgroup.coe_mul] at this
      exact this
    · rintro ⟨-, h1⟩
      apply e.injective
      rw [map_mul, map_mul]; exact Subtype.ext h1
  rw [h7, ← h6]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (e y).2⟩⟩

/-- `|N_S(C)| ≤ e c`: an element that normalizes `C` normalizes the torus. -/
theorem e_norm {d : ValidLieTypeIndex} (hd : InE d.val) {c : ℕ} (hc : IsEC d.val c)
    (e : d.Group ≃* d.FixedPoints) {s : ℕ} (hs : s.Prime) (hsc : s ∣ c) {x : d.Group}
    (hx : orderOf x = s) :
    Nat.card (normalizer (centralizer {x} : Set d.Group)) ≤ eAut d.val * c := by
  obtain ⟨-, T, hT1, hT2, hT3, hT4⟩ := e_cent hO hQ hL hU hTC hTP hTO hCC hTT hd hc e hs hsc hx
  have h5 : ((e x : d.FixedPoints) : d.AmbientGroup) ∈ ambientFixed d T := ⟨hT2, (e x).2⟩
  obtain ⟨k1, k2⟩ := e_torus hTT d hd c hc T hT1 s hs hsc (by
    have hox : orderOf ((e x : d.FixedPoints) : d.AmbientGroup) = s := by
      rw [Subgroup.orderOf_coe, ← hx]; exact e.orderOf_eq x
    rw [← hox, ← Subgroup.orderOf_mk _ h5]
    exact _root_.orderOf_dvd_natCard _)
  have hle : ambientFixed d T ≤ fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup) :=
    fun a ha ↦ ⟨ha.2, le_normalizer ha.1⟩
  have hN : Nat.card ↥(fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)) =
      eAut d.val * c := by
    rw [← Subgroup.relIndex_mul_card (ambientFixed d T), inf_eq_left.2 hle, k1, k2]
  rw [← hN]
  haveI : Finite ↥(fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)) := by
    haveI : Finite d.FixedPoints := by
      haveI := TD.finite_lie hO d
      exact Finite.of_equiv _ e.toEquiv
    exact Finite.of_injective (fun y : ↥(fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)) ↦
      (⟨y.1, y.2.1⟩ : d.FixedPoints)) fun a b h ↦
      Subtype.ext (congrArg (fun z : d.FixedPoints ↦ (z : d.AmbientGroup)) h)
  have hmem : ∀ n ∈ normalizer (centralizer {x} : Set d.Group),
      ((e n : d.FixedPoints) : d.AmbientGroup) ∈
        fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup) := by
    intro n hn
    refine ⟨(e n).2, ?_⟩
    have h1 : n * x * n⁻¹ ∈ centralizer {x} :=
      (mem_normalizer_iff.1 hn x).1 (mem_centralizer_singleton_iff.2 rfl)
    have h2 : (((e (n * x * n⁻¹)) : d.FixedPoints) : d.AmbientGroup) =
        (e n : d.AmbientGroup) * (e x : d.AmbientGroup) * (e n : d.AmbientGroup)⁻¹ := by
      rw [map_mul, map_mul, map_inv]; rfl
    obtain ⟨-, T2, -, -, g3, -⟩ := e_cent hO hQ hL hU hTC hTP hTO hCC hTT hd hc e hs hsc
      (x := n * x * n⁻¹) ((orderOf_conj' n x).trans hx)
    have h3 := g3 T hT1 ((hT4 _).1 h1)
    have h4 := g3 _ (conj_stable hT1 (e n).2) (h2 ▸ mem_map_of_mem _ hT2)
    refine cj_eq_iff.1 (h4.trans h3.symm)
  refine Nat.card_le_card_of_injective (fun n ↦ (⟨_, hmem n.1 n.2⟩ :
    ↥(fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)))) fun a b h ↦ ?_
  exact Subtype.ext (e.injective (Subtype.ext (congrArg
    (fun z : ↥(fixedSubgroup d.steinberg ⊓ normalizer (T : Set d.AmbientGroup)) ↦ (z : d.AmbientGroup)) h)))
end

theorem e_1 : E_1 := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c hc
  haveI := TD.finite_lie hO d
  obtain ⟨e⟩ := group_equiv hQ d (e_standard hd).2.1 (e_diag hd)
  obtain ⟨-, -, hnum⟩ := e_1_num d.val hd
  obtain ⟨n1, n2, -, n4, -⟩ := hnum c hc
  have h1 := @e_cent hO hQ hL hU hTC hTP hTO hCC hTT d hd c hc e
  have hC : ∀ (s : ℕ) (x : d.Group), s.Prime → s ∣ c → orderOf x = s →
      Nat.card (centralizer {x}) = c ∧
      (∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) := fun s x hs hsc hx ↦
    (h1 hs hsc hx).1
  have hpi : ∀ (s : ℕ) (x : d.Group), s.Prime → s ∣ c → orderOf x = s →
      ∀ u ∈ centralizer {x}, orderOf u ∣ c := fun s x hs hsc hx u hu ↦ by
    rw [← (hC s x hs hsc hx).1, ← Subgroup.orderOf_mk u hu]; exact _root_.orderOf_dvd_natCard _
  have hfree : ∀ (s : ℕ) (x : d.Group), s.Prime → s ∣ c → orderOf x = s →
      ∀ y ∈ centralizer {x}, y ≠ 1 → centralizer {y} = centralizer {x} := by
    intro s x hs hsc hx y hy hy1
    obtain ⟨c1, c2⟩ := hC s x hs hsc hx
    obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hy1)
    have hz : orderOf (y ^ (orderOf y / r)) = r := orderOf_pow_orderOf_div (orderOf_pos y).ne' hry
    have hrc : r ∣ c := hry.trans (hpi s x hs hsc hx y hy)
    obtain ⟨z1, -⟩ := hC r _ hr hrc hz
    have hyz : centralizer {y} ≤ centralizer {y ^ (orderOf y / r)} := fun w hw ↦ by
      rw [mem_centralizer_singleton_iff] at hw ⊢
      exact (Commute.pow_right hw _).eq
    have hxy : centralizer {x} ≤ centralizer {y} := fun w hw ↦
      mem_centralizer_singleton_iff.2 (c2 w hw y hy)
    have h2 := Subgroup.eq_of_le_of_card_ge (hxy.trans hyz) (by rw [z1, c1])
    exact le_antisymm (h2 ▸ hyz) hxy
  have hNN := @e_norm hO hQ hL hU hTC hTP hTO hCC hTT d hd c hc e
  refine ⟨fun s x hs hsc hx ↦ ⟨(hC s x hs hsc hx).1, (hC s x hs hsc hx).2, hfree s x hs hsc hx,
    hNN hs hsc hx⟩, ?_, ?_⟩
  · rintro y ⟨t, htm, ht, hty⟩ r hr hry
    have hw : orderOf (y ^ (orderOf y / t)) = t := orderOf_pow_orderOf_div (orderOf_pos y).ne' hty
    exact hry.trans (hpi t _ ht htm hw y (by
      rw [mem_centralizer_singleton_iff]
      exact (Commute.pow_right (Commute.refl y) _).eq))
  · obtain ⟨s, hs, hsc⟩ := Nat.exists_prime_and_dvd (by have := e_c_ge hd hc; omega : c ≠ 1)
    haveI := Fact.mk hs
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' s (hsc.trans (hO d ▸ n2))
    have h2 := count_ge (s := piOf c) (hC s x hs hsc hx).1 (hNN hs hsc hx)
      (fun u hu r hr hru ↦ hru.trans (hpi s x hs hsc hx u hu)) (hfree s x hs hsc hx)
    calc _ ≤ _ := h2
      _ = _ := by ring

end Kourovka.Blueprint.TG
