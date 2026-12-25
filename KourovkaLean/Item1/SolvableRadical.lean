import KourovkaLean.Item1.Statements

/-!
# The solvable radical of a finite group is its largest solvable normal subgroup
-/

universe u

namespace Kourovka

/-- The preimage of a solvable subgroup of `G ⧸ K` is solvable when `K` is solvable. -/
theorem isSolvable_comap_mk {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) (Q : Subgroup (G ⧸ K)) (hQ : Group.IsSolvable Q) :
    Group.IsSolvable (Q.comap (QuotientGroup.mk' K)) := by
  have hle : K ≤ Q.comap (QuotientGroup.mk' K) := fun x hx ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact Q.one_mem
  refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle)
    ((QuotientGroup.mk' K).subgroupComap Q) fun x hx ↦ ?_
  have hx' : QuotientGroup.mk' K (x : G) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hx)
  exact ⟨⟨x, (QuotientGroup.eq_one_iff (x : G)).1 hx'⟩, rfl⟩

/-- The join of two solvable subgroups, the first one normal, is solvable. -/
theorem isSolvable_sup {G : Type u} [Group G] (M N : Subgroup G) [M.Normal]
    (hM : Group.IsSolvable M) (hN : Group.IsSolvable N) :
    Group.IsSolvable (M ⊔ N : Subgroup G) := by
  have h1 := isSolvable_comap_mk M hM (N.map (QuotientGroup.mk' M))
    (Group.isSolvable_of_surjective ((QuotientGroup.mk' M).subgroupMap_surjective N))
  have h2 : M ⊔ N ≤ (N.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h2)

/-- For finite `G`, `solvableRadical G` is normal and solvable, and contains every solvable
normal subgroup. -/
theorem solvableRadicalSpec : SolvableRadicalSpec.{u} := by
  intro G _ _
  have key : ∀ s : Set (Subgroup G), s.Finite → (∀ N ∈ s, N.Normal ∧ Group.IsSolvable N) →
      (sSup s).Normal ∧ Group.IsSolvable (sSup s : Subgroup G) := by
    intro s hs
    refine Set.Finite.induction_on s hs ?_ ?_
    · intro _
      rw [sSup_empty]
      exact ⟨inferInstance, inferInstance⟩
    · intro N t _ _ ih h
      obtain ⟨h1, h2⟩ := ih fun M hM ↦ h M (Set.mem_insert_of_mem _ hM)
      obtain ⟨h3, h4⟩ := h N (Set.mem_insert _ _)
      rw [sSup_insert]
      exact ⟨inferInstance, isSolvable_sup _ _ h4 h2⟩
  have : Finite (Subgroup G) := Finite.of_injective (fun H ↦ (H : Set G)) SetLike.coe_injective
  obtain ⟨h1, h2⟩ := key {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} (Set.toFinite _)
    fun _ h ↦ h
  exact ⟨h1, h2, fun N h h' ↦ le_sSup ⟨h, h'⟩⟩

end Kourovka
