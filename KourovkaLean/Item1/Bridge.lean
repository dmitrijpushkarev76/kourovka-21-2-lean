import KourovkaLean.Item1.Statements

/-!
# Nonadjacency: transfer between groups

Needed for item 4, where the source uses nonadjacency in `S` and the lemmas need it in `G`.
-/

universe u v

namespace Kourovka

/-- If every element order of `G` is an element order of `S`, nonadjacency passes from `S`
to `G`. -/
theorem Nonadjacent.of_orders {G : Type u} {S : Type v} [Group G] [Group S]
    (h : ∀ x : G, ∃ y : S, orderOf y = orderOf x) {a b : ℕ} (hS : Nonadjacent S a b) :
    Nonadjacent G a b := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := h x
  exact hS ⟨y, hy.trans hx⟩

/-- In a finite group, `Nonadjacent H a b` excludes every element order divisible by `a * b`. -/
theorem Nonadjacent.not_dvd_orderOf {H : Type u} [Group H] [Finite H] {a b : ℕ}
    (h : Nonadjacent H a b) (x : H) : ¬ a * b ∣ orderOf x := fun hd ↦
  h ⟨x ^ (orderOf x / (a * b)), orderOf_pow_orderOf_div (orderOf_pos x).ne' hd⟩

theorem Nonadjacent.symm {H : Type u} [Group H] {a b : ℕ} (h : Nonadjacent H a b) :
    Nonadjacent H b a := by
  rwa [Nonadjacent, mul_comm b a]

/-- Nonadjacency passes to subgroups. -/
theorem Nonadjacent.subgroup {H : Type u} [Group H] {a b : ℕ} (h : Nonadjacent H a b)
    (X : Subgroup H) : Nonadjacent X a b :=
  h.of_orders fun x : X ↦ ⟨(x : H), Subgroup.orderOf_coe x⟩

/-- Nonadjacency passes to quotients of finite groups. -/
theorem Nonadjacent.quotient {H : Type u} [Group H] [Finite H] {a b : ℕ}
    (h : Nonadjacent H a b) (N : Subgroup H) [N.Normal] : Nonadjacent (H ⧸ N) a b := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
  exact h.not_dvd_orderOf y (hx ▸ orderOf_map_dvd (QuotientGroup.mk' N) y)

end Kourovka
