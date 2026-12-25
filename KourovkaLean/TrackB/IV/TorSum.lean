import KourovkaLean.TrackB.IV.TorMax

/-!
# `IV_torus_sum`: the count of the `F`-stable maximal tori that contain `x`
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex fixedSubgroup)

section
variable {d : ValidLieTypeIndex} {N : ℕ} {ι : d.AmbientGroup →* GL (Fin N) d.Closure}

theorem comap_map (h : Real d N ι) (T : Subgroup d.AmbientGroup) : (T.map ι).comap ι = T :=
  Subgroup.comap_map_eq_self_of_injective h.inj T

theorem map_comap {T' : Subgroup (GL (Fin N) d.Closure)} (hT : T' ≤ ι.range) :
    (T'.comap ι).map ι = T' := by
  rw [Subgroup.map_comap_eq, inf_eq_right]; exact hT

end

/-- The data of a restriction to `C(x)`. -/
theorem torus_sum_core (hL : Ext_LangSteinberg) (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization) {d : ValidLieTypeIndex} {N : ℕ}
    {ι : d.AmbientGroup →* GL (Fin N) d.Closure} (h : Real d N ι)
    (hlink : ∀ T : Subgroup d.AmbientGroup, IsMaxTorus (T.map ι) ι.range ↔ IsAmbientTorus d T)
    (x : d.AmbientGroup) (hx : d.steinberg x = x)
    (hxp : (orderOf x).Coprime d.val.characteristic) :
    ∃ s : Finset (Subgroup d.AmbientGroup), (∀ T, T ∈ s ↔ StableTorus d T ∧ x ∈ T) ∧
      s.card = rPart d.val.characteristic
        (Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) ^ 2 ∧
      ∑ T ∈ s, Nat.card (ambientFixed d T) =
        Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) := by
  classical
  have hp := d.val.characteristic_prime
  have hyH : ι x ∈ ι.range := ⟨x, rfl⟩
  have hpn : ¬ d.val.characteristic ∣ orderOf x := fun hd ↦
    hp.one_lt.not_ge (Nat.le_of_dvd one_pos (hxp ▸ Nat.dvd_gcd hd dvd_rfl))
  have hyss : IsSemisimpleElt (ι x) :=
    semisimple_of_pow hpn (ι x) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  obtain ⟨hC, hCT⟩ := h.cen _ hyH hyss
  set C := centralizer {ι x} ⊓ ι.range with hCd
  have hCH : C ≤ ι.range := inf_le_right
  have memC : ∀ g, ι g ∈ C ↔ g ∈ centralizer {x} := by
    intro g
    rw [hCd, mem_cen, mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
    exact ⟨fun h1 ↦ h.inj h1.1, fun h1 ↦ ⟨congrArg ι h1, g, rfl⟩⟩
  obtain ⟨F, hF, hFι⟩ := h.stein
  have hFC : ∀ c (hc : c ∈ C), (F ⟨c, hCH hc⟩ : GL (Fin N) d.Closure) ∈ C := by
    intro c hc
    obtain ⟨g, rfl⟩ := hCH hc
    have h1 : (F ⟨ι g, hCH hc⟩ : GL (Fin N) d.Closure) = ι (d.steinberg g) := hFι g
    rw [h1, memC, mem_centralizer_singleton_iff]
    have h2 : Commute g x := mem_centralizer_singleton_iff.1 ((memC g).1 hc)
    have h3 := h2.map d.steinberg
    rw [hx] at h3
    exact h3
  let F' := restr F hCH hFC
  have hF' : IsSteinberg d.val.characteristic F' := steinberg_restr hF hCH hFC
  have hFg : ∀ g (hg : ι g ∈ C), (F' ⟨ι g, hg⟩ : GL (Fin N) d.Closure) = ι (d.steinberg g) :=
    fun g hg ↦ hFι g
  obtain ⟨s, s1, s2, s3⟩ := torus_sum hL hTC hTP hC hF' fun T₀ h0 u hu hut ↦
    centralizer_torus hU hTC hTP h.cen h.fr (hCT T₀ h0).2 u (hCH hu) hut
  -- the order of `C^F`
  have hcard : Nat.card (fixedPts F') = Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun g : ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) ↦
        (⟨⟨ι g, (memC g).2 g.2.2⟩, Subtype.ext ((hFg g _).trans (congrArg ι g.2.1))⟩ :
          fixedPts F')) ⟨fun a b hab ↦ ?_, ?_⟩)).symm
    · exact Subtype.ext (h.inj (congrArg (fun z : fixedPts F' ↦ ((z : C) : GL (Fin N) d.Closure)) hab))
    · rintro ⟨⟨c, hc⟩, hfix⟩
      obtain ⟨g, rfl⟩ := hCH hc
      exact ⟨⟨g, h.inj ((hFg g hc).symm.trans (congrArg Subtype.val hfix)), (memC g).1 hc⟩, rfl⟩
  -- all stable maximal tori of `C`
  let 𝒯 : Set (Subgroup (GL (Fin N) d.Closure)) := {T | IsMaxTorus T C ∧ Allowed.IsStable F' T}
  have hTcard : Nat.card 𝒯 = s.card := by rw [s1]; exact hTC _ N C F' hC hF'
  have hs0 : s.card ≠ 0 := by rw [s1]; exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)
  haveI : Finite 𝒯 := Nat.finite_of_card_ne_zero (hTcard ▸ hs0)
  have hfin : 𝒯.Finite := Set.toFinite 𝒯
  have hinjC : Set.InjOn (fun T : Subgroup (GL (Fin N) d.Closure) ↦ T.subgroupOf C) 𝒯 := by
    intro A hA B hB hAB
    have h1 := subgroupOf_inj.1 hAB
    rwa [inf_eq_left.2 hA.1.2.1, inf_eq_left.2 hB.1.2.1] at h1
  have hsim : s = hfin.toFinset.image fun T ↦ T.subgroupOf C := by
    refine Finset.eq_of_subset_of_card_le (fun S hS ↦ ?_) ?_
    · obtain ⟨T, h1, h2, rfl⟩ := s2 S hS
      exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨h1, h2⟩)
    · refine Finset.card_image_le.trans ?_
      rw [← hTcard, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hinjA : Set.InjOn (fun T' : Subgroup (GL (Fin N) d.Closure) ↦ T'.comap ι) 𝒯 := by
    intro A hA B hB hAB
    rw [← map_comap (hA.1.2.1.trans hCH), ← map_comap (hB.1.2.1.trans hCH)]
    exact congrArg (Subgroup.map ι) hAB
  -- stability in `X` and in `C`
  have hstab : ∀ T' ≤ C, (Allowed.IsStable F' T' ↔ (T'.comap ι).map d.steinberg = T'.comap ι) := by
    intro T' hT'
    rw [stable_iff hT']
    constructor
    · rintro ⟨h1, h2⟩
      ext g
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h3 := h1 (ι u) hu
        rw [hFg u (hT' hu)] at h3; exact h3
      · intro hg
        obtain ⟨z, hz, h3⟩ := h2 (ι g) hg
        obtain ⟨u, rfl⟩ := hCH (hT' hz)
        rw [hFg u (hT' hz)] at h3
        exact ⟨u, hz, h.inj h3⟩
    · intro h1
      constructor
      · intro c hc
        obtain ⟨g, rfl⟩ := hCH (hT' hc)
        rw [hFg g (hT' hc)]
        have h2 : d.steinberg g ∈ (T'.comap ι).map d.steinberg :=
          mem_map_of_mem d.steinberg (mem_comap.2 hc)
        rw [h1] at h2
        exact h2
      · intro c hc
        obtain ⟨g, rfl⟩ := hCH (hT' hc)
        have h2 : g ∈ (T'.comap ι).map d.steinberg := by rw [h1]; exact mem_comap.2 hc
        obtain ⟨u, hu, rfl⟩ := h2
        exact ⟨ι u, hu, hFg u (hT' hu)⟩
  refine ⟨hfin.toFinset.image fun T' ↦ T'.comap ι, fun T ↦ ?_, ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨T', hT', rfl⟩
      obtain ⟨h1, h2⟩ := hfin.mem_toFinset.1 hT'
      obtain ⟨h3, h4⟩ := hCT T' h1
      refine ⟨⟨(hlink _).1 ?_, (hstab T' h1.2.1).1 h2⟩, h3⟩
      rw [map_comap (h1.2.1.trans hCH)]; exact h4
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := (hlink T).2 h1
      have h5 : T.map ι ≤ C := by
        rintro _ ⟨t, ht, rfl⟩
        rw [memC, mem_centralizer_singleton_iff]
        obtain ⟨P, hP⟩ := h4.1.2
        refine h.inj ?_
        rw [map_mul, map_mul]
        exact Blueprint.diag_comm hP ⟨t, ht, rfl⟩ ⟨x, h3, rfl⟩
      refine ⟨T.map ι, hfin.mem_toFinset.2 ⟨IsMaxTorus.mono h4 h5 hCH, (hstab _ h5).2 ?_⟩,
        comap_map h T⟩
      rw [comap_map h T]; exact h2
  · rw [Finset.card_image_of_injOn (by rw [hfin.coe_toFinset]; exact hinjA),
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq, hTcard, s1, hcard]
    rfl
  · rw [Finset.sum_image (fun a ha b hb hab ↦ hinjA (hfin.mem_toFinset.1 ha) (hfin.mem_toFinset.1 hb) hab),
      ← hcard, ← s3, hsim, Finset.sum_image (fun a ha b hb hab ↦
        hinjC (hfin.mem_toFinset.1 ha) (hfin.mem_toFinset.1 hb) hab)]
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    have hT'C := (hfin.mem_toFinset.1 hT').1.2.1
    refine Nat.card_congr (Equiv.ofBijective
      (fun g : ambientFixed d (T'.comap ι) ↦
        (⟨⟨ι g, hT'C g.2.1⟩, Subtype.ext ((hFg g _).trans (congrArg ι g.2.2)), g.2.1⟩ :
          ↥(fixedPts F' ⊓ T'.subgroupOf C))) ⟨fun a b hab ↦ ?_, ?_⟩)
    · exact Subtype.ext (h.inj (congrArg
        (fun z : ↥(fixedPts F' ⊓ T'.subgroupOf C) ↦ ((z : C) : GL (Fin N) d.Closure)) hab))
    · rintro ⟨⟨c, hc⟩, hfix, hcT⟩
      obtain ⟨g, rfl⟩ := hCH hc
      exact ⟨⟨g, hcT, h.inj ((hFg g hc).symm.trans (congrArg Subtype.val hfix))⟩, rfl⟩

theorem iv_torus_sum : IV_torus_sum := by
  intro hO hQ hL hU hTC hTP hTO hCC d hd x hx hxp
  obtain ⟨N, ι, hι⟩ := hCC d
  exact torus_sum_core hL hU hTC hTP (Real.of hι)
    (iv_torus_link hO hQ hL hU hTC hTP hTO d hd N ι hι) x hx hxp

end Kourovka.Blueprint.TB4
