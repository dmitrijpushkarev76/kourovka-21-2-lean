import KourovkaLean.Blueprint.Families

/-!
# cl(S): first properties
-/

namespace Kourovka.Blueprint

open Allowed TauCeti

/-- `cl(S)` depends on `S` only up to isomorphism. -/
theorem InCl.congr_right {S : Type*} {S' : Type*} {G : Type*} [Group S] [Group S'] [Group G] (e : S ≃* S')
    (h : Item4.InCl G S) : Item4.InCl G S' := by
  obtain ⟨h1, f, hf⟩ := h
  refine ⟨h1.trans (Nat.card_congr e.toEquiv), f.trans e.toEquiv, fun x ↦ ?_⟩
  have : orderOf (e (f x)) = orderOf (f x) := e.orderOf_eq _
  simpa [this] using hf x

/-- Membership in `cl(S)` passes to isomorphic groups. -/
theorem InCl.congr_left {S : Type*} {G' : Type*} {G : Type*} [Group S] [Group G'] [Group G] (e : G ≃* G')
    (h : Item4.InCl G S) : Item4.InCl G' S := by
  obtain ⟨h1, f, hf⟩ := h
  refine ⟨(Nat.card_congr e.toEquiv).symm.trans h1, e.symm.toEquiv.trans f, fun x ↦ ?_⟩
  have : orderOf (e.symm x) = orderOf x := e.symm.orderOf_eq _
  have h2 := hf (e.symm x)
  rw [this] at h2
  exact h2

theorem isSimpleGroup_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (h : IsSimpleGroup G') :
    IsSimpleGroup G := by
  haveI := h
  haveI := e.toEquiv.nontrivial
  exact IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective

theorem InCl.finite {S G : Type*} [Group S] [Group G] [Finite S] (h : Item4.InCl G S) : Finite G := by
  haveI : Nonempty G := ⟨1⟩
  exact Nat.finite_of_card_ne_zero (h.1 ▸ Nat.card_pos.ne')

end Kourovka.Blueprint
