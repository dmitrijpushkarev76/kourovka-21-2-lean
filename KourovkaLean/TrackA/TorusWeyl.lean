import KourovkaLean.TrackA.TorusFrob

/-!
# Maximal tori are self-centralizing, and the torus count for a connected reductive group
-/

namespace Kourovka.Blueprint

open Subgroup Allowed

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

theorem semisimple_of_mem {T : Subgroup (GL (Fin N) k)} (hT : IsDiagonalizable T) {s : GL (Fin N) k}
    (hs : s ∈ T) : IsSemisimpleElt s := by
  obtain ⟨P, hP⟩ := hT
  exact ⟨P, fun t ht ↦ hP t (zpowers_le.2 hs ht)⟩

theorem mem_cen {H : Subgroup (GL (Fin N) k)} {s x : GL (Fin N) k} :
    x ∈ centralizer {s} ⊓ H ↔ x * s = s * x ∧ x ∈ H := by
  rw [mem_inf, mem_centralizer_singleton_iff]; exact Iff.rfl

theorem frobGL_mem {H : Subgroup (GL (Fin N) k)} (h : ∀ g ∈ H, frobGL 1 g ∈ H) (m : ℕ) :
    ∀ g ∈ H, frobGL m g ∈ H := by
  induction m with
  | zero => intro g hg; rwa [frobGL_zero]
  | succ m ih => intro g hg; rw [frobGL_add]; exact ih _ (h g hg)

/-- `C_H(T₀) = T₀` for a maximal torus `T₀` of `H`. The hypothesis `hss` is the statement of
`Ext_ConnectedCentralizers` for `H`, and `H` is stable under the entrywise Frobenius map.
For a generic `s ∈ T₀` the group `C = C_H(s)` centralizes `T₀`, and `T₀` is its only maximal torus. So
by the two counts of Steinberg `C` has no unipotent elements besides 1. -/
theorem centralizer_torus (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization) {H : Subgroup (GL (Fin N) k)}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) {T₀ : Subgroup (GL (Fin N) k)} (h0 : IsMaxTorus T₀ H)
    (u : GL (Fin N) k) (huH : u ∈ H) (hu : ∀ t ∈ T₀, u * t = t * u) : u ∈ T₀ := by
  classical
  obtain ⟨s, hs, hgen⟩ := exists_generic h0.1
  have hsH := h0.2.1 hs
  obtain ⟨hC, hCT⟩ := hss s hsH (semisimple_of_mem h0.1.2 hs)
  set C := centralizer {s} ⊓ H with hCd
  have hCH : C ≤ H := inf_le_right
  -- `T₀` is the only maximal torus of `C`
  have uniq : ∀ T, IsMaxTorus T C → T = T₀ := by
    intro T hT
    obtain ⟨-, hTH⟩ := hCT T hT
    refine h0.2.2 T hT.1 hTH.2.1 fun t ht ↦ ?_
    refine ((hss t (h0.2.1 ht) (semisimple_of_mem h0.1.2 ht)).2 T
      (IsMaxTorus.mono hTH (fun x hx ↦ ?_) inf_le_right)).1
    have hx' := hT.2.1 hx
    exact mem_cen.2 ⟨hgen x (mem_cen.1 hx').1 t ht, hCH hx'⟩
  -- a Frobenius map that fixes `s` and `u`
  obtain ⟨m, hm, hfix⟩ := exists_frobGL_fix (p := p) {s, u}
  have hfs : frobGL m s = s := hfix s (by simp)
  have hfu : frobGL m u = u := hfix u (by simp)
  have hCm : ∀ x ∈ C, frobGL m x ∈ C := by
    intro x hx
    rw [hCd, mem_cen] at hx ⊢
    refine ⟨?_, frobGL_mem hfr m x hx.2⟩
    nth_rw 1 [← hfs]; nth_rw 2 [← hfs]
    rw [← map_mul, hx.1, map_mul]
  have hF := steinberg_frobSub C hm hCm
  set F := frobSub C m hCm with hFd
  have h1 : Nat.card {T : Subgroup (GL (Fin N) k) // IsMaxTorus T C ∧ IsStable F T} = 1 := by
    obtain ⟨T, hT, hTs⟩ := (hTP p N C F hC hF).1
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Subtype.ext ((uniq a a.2.1).trans (uniq b b.2.1).symm)⟩, ⟨⟨T, hT, hTs⟩⟩⟩
  have h2 := hU p N C F hC hF
  rw [← hTC p N C F hC hF, h1, Nat.card_eq_one_iff_unique] at h2
  haveI := h2.1
  have nounip : ∀ g ∈ C, frobGL m g = g → IsUnip g → g = 1 := by
    intro g hg h3 h4
    have e1 : (⟨g, hg⟩ : C) ∈ fixedPts F := Subtype.ext h3
    have h5 := Subsingleton.elim
      (⟨⟨⟨g, hg⟩, e1⟩, h4⟩ :
        {g : fixedPts F // IsUnip ((g : C) : GL (Fin N) (AlgebraicClosure (ZMod p)))})
      ⟨1, ⟨1, by simp⟩⟩
    exact congrArg (fun z ↦ ((z.1 : C) : GL (Fin N) k)) h5
  have huC : u ∈ C := mem_cen.2 ⟨hu s hs, huH⟩
  -- the order of `u` is prime to `p`
  obtain ⟨a, n', hn', hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (isOfFinOrder_GL u).orderOf_pos.ne' p hp.out.ne_one
  have h3 : u ^ n' = 1 := by
    refine nounip _ (C.pow_mem huC _) (by rw [map_pow, hfu]) (unip_of_pow (a := a) _ ?_)
    rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
  have h4 := semisimple_of_pow hn' u h3
  exact ((hss u huH h4).2 T₀ (IsMaxTorus.mono h0 (fun t ht ↦ mem_cen.2 ⟨(hu t ht).symm, h0.2.1 ht⟩)
    inf_le_right)).1

/-- The `F`-stable maximal tori `T` of `H`: their number is `(|H^F|_p)²`, and `∑ |T^F| = |H^F|`. -/
theorem torus_sum (hL : Ext_LangSteinberg) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    {H : Subgroup (GL (Fin N) k)} {F : H →* H} (hH : IsConnReductive H) (hF : IsSteinberg p F)
    (hcen : ∀ T₀, IsMaxTorus T₀ H → ∀ u ∈ H, (∀ t ∈ T₀, u * t = t * u) → u ∈ T₀) :
    ∃ s : Finset (Subgroup H), s.card = (p ^ (Nat.card (fixedPts F)).factorization p) ^ 2 ∧
      (∀ S ∈ s, ∃ T, IsMaxTorus T H ∧ IsStable F T ∧ S = T.subgroupOf H) ∧
      ∑ S ∈ s, Nat.card ↥(fixedPts F ⊓ S) = Nat.card (fixedPts F) := by
  obtain ⟨⟨T₀, h0, h0F⟩, hpar⟩ := hTP p N H F hH hF
  obtain ⟨p1, p2, p3⟩ := hpar T₀ h0 h0F
  haveI := finite_fixedPts hF
  haveI := finite_weyl h0.1.2 h0.2.1 (hcen T₀ h0)
  obtain ⟨hfin, hsum⟩ := sum_card_fixed F (T₀.subgroupOf H) h0F (fixedPts F) (fun x ↦ Iff.rfl)
    (hL p N H F hH.1 hF) p2 p3
  -- the two descriptions of the set of tori
  have desc : ∀ S : Subgroup H, ((∃ g, S = cj g (T₀.subgroupOf H)) ∧ S.map F = S) ↔
      ∃ T, (IsMaxTorus T H ∧ IsStable F T) ∧ T.subgroupOf H = S := by
    intro S
    constructor
    · rintro ⟨⟨g, rfl⟩, hS⟩
      have h1 : (cj (g : GL (Fin N) k) T₀).subgroupOf H = cj g (T₀.subgroupOf H) := by
        ext x
        rw [mem_subgroupOf, mem_cj, mem_cj, mem_subgroupOf]; rfl
      refine ⟨cj (g : GL (Fin N) k) T₀, ⟨maxTorus_cj h0 g.2, ?_⟩, h1⟩
      rw [Allowed.IsStable, h1]; exact hS
    · rintro ⟨T, ⟨h1, h2⟩, rfl⟩
      exact ⟨p1 T h1 h2, h2⟩
  refine ⟨hfin.toFinset, ?_, fun S hS ↦ ?_, hsum⟩
  · rw [← hTC p N H F hH hF, ← Set.ncard_eq_toFinset_card _ hfin]
    have himg : {S : Subgroup H | (∃ g, S = cj g (T₀.subgroupOf H)) ∧ S.map F = S} =
        (fun T : Subgroup (GL (Fin N) k) ↦ T.subgroupOf H) ''
          {T | IsMaxTorus T H ∧ IsStable F T} := by
      ext S; exact desc S
    rw [himg, Set.InjOn.ncard_image]
    · rfl
    · intro A hA B hB hAB
      have h1 := subgroupOf_inj.1 hAB
      rwa [inf_eq_left.2 hA.1.2.1, inf_eq_left.2 hB.1.2.1] at h1
  · obtain ⟨T, ⟨h1, h2⟩, h3⟩ := (desc S).1 ((Set.Finite.mem_toFinset hfin).1 hS)
    exact ⟨T, h1, h2, h3.symm⟩

/-- `T^F` as a subgroup of `H` and as the fixed points of the restriction of `F` to `T`. -/
theorem card_fixedIn {T H : Subgroup (GL (Fin N) k)} {F : H →* H} (hTH : T ≤ H)
    (hT : ∀ x (hx : x ∈ T), (F ⟨x, hTH hx⟩ : GL (Fin N) k) ∈ T) :
    Nat.card ↥(fixedPts F ⊓ T.subgroupOf H) = Nat.card (fixedPts (restr F hTH hT)) :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨⟨(x : H), x.2.2⟩, Subtype.ext (congrArg (Subtype.val : H → GL (Fin N) k) x.2.1)⟩
      invFun := fun x ↦ ⟨⟨(x : T), hTH x.1.2⟩,
        Subtype.ext (congrArg (Subtype.val : T → GL (Fin N) k) x.2), x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem IsStable.mem {T H : Subgroup (GL (Fin N) k)} {F : H →* H} (h : IsStable F T) (hTH : T ≤ H) :
    ∀ x (hx : x ∈ T), (F ⟨x, hTH hx⟩ : GL (Fin N) k) ∈ T := by
  intro x hx
  have h1 : F ⟨x, hTH hx⟩ ∈ (T.subgroupOf H).map F := mem_map_of_mem F (mem_subgroupOf.2 hx)
  rw [show (T.subgroupOf H).map F = T.subgroupOf H from h] at h1
  exact mem_subgroupOf.1 h1

end Kourovka.Blueprint
