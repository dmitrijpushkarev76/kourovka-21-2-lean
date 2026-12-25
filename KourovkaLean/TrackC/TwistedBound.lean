import KourovkaLean.TrackC.DatumBound
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Vol. II, Part VII, VII.3: the highest-root argument for graph-field endomorphisms

Source, line 1305: "For 3D4 and 2E6 one takes the fixed points of the Frobenius map". The
endomorphism `Φ` sends `x_γ(u)` to `x_{ργ}(± u^Q)`. The pairs `α, θ - α` are fixed by `ρ` (index type
`S₁`) or come in pairs exchanged by `ρ` (index type `S₂`).
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module DynkinType

section Relations

variable {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
  {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ}

namespace HighRoot

variable (h : HighRoot t ht S θ α β f) (D : t.ChevalleyDatum ht) (K : Type) [Field K]
include h

theorem comm_of (γ δ : Fin t.numRoots) (h1 : (t.simplyConnectedRootDatum ht).root γ +
    (t.simplyConnectedRootDatum ht).root δ ∉ Set.range (t.simplyConnectedRootDatum ht).root)
    (h2 : 0 < f ((t.simplyConnectedRootDatum ht).root γ + (t.simplyConnectedRootDatum ht).root δ))
    (u v : K) : Commute (D.rootSubgroupPoints γ K (.ofAdd u)) (D.rootSubgroupPoints δ K (.ofAdd v)) :=
  D.commute_rootSubgroup h1 (fun h0 ↦ by rw [h0, map_zero] at h2; exact lt_irrefl _ h2) K u v

theorem αβ_ne (s s' : S) : α s ≠ β s' := fun e ↦
  Sum.inl_ne_inr (h.inj (a₁ := .inl s) (a₂ := .inr s') e)

theorem comm_αα (s s' : S) (u v : K) : Commute (D.rootSubgroupPoints (α s) K (.ofAdd u))
    (D.rootSubgroupPoints (α s') K (.ofAdd v)) := by
  refine h.comm_of D K _ _ (h.notMem_add (h.hα s) (h.hα s') fun e ↦ ?_) (by
      rw [map_add, h.hα, h.hα]; norm_num) u v
  rw [h.add s] at e
  exact h.αβ_ne s' s ((t.simplyConnectedRootDatum ht).root.injective (add_left_cancel e)).symm

theorem comm_ββ (s s' : S) (u v : K) : Commute (D.rootSubgroupPoints (β s) K (.ofAdd u))
    (D.rootSubgroupPoints (β s') K (.ofAdd v)) := by
  refine h.comm_of D K _ _ (h.notMem_add (h.hβ s) (h.hβ s') fun e ↦ ?_) (by
      rw [map_add, h.hβ, h.hβ]; norm_num) u v
  rw [h.add s, add_comm] at e
  exact h.αβ_ne s s' ((t.simplyConnectedRootDatum ht).root.injective (add_left_cancel e))

theorem comm_αβ (s s' : S) (hss : s ≠ s') (u v : K) :
    Commute (D.rootSubgroupPoints (α s) K (.ofAdd u))
      (D.rootSubgroupPoints (β s') K (.ofAdd v)) := by
  refine h.comm_of D K _ _ (h.notMem_add (h.hα s) (h.hβ s') fun e ↦ ?_) (by
      rw [map_add, h.hα, h.hβ]; norm_num) u v
  rw [h.add s] at e
  exact hss (Sum.inr_injective (h.inj (a₁ := .inr s) (a₂ := .inr s')
    ((t.simplyConnectedRootDatum ht).root.injective (add_left_cancel e))))

theorem comm_θα (s : S) (u v : K) : Commute (D.rootSubgroupPoints θ K (.ofAdd u))
    (D.rootSubgroupPoints (α s) K (.ofAdd v)) :=
  h.comm_of D K _ _ (h.notMem_of s (by rw [map_add, h.fθ s, h.hα]; norm_num))
    (by rw [map_add, h.fθ s, h.hα]; norm_num) u v

theorem comm_θβ (s : S) (u v : K) : Commute (D.rootSubgroupPoints θ K (.ofAdd u))
    (D.rootSubgroupPoints (β s) K (.ofAdd v)) :=
  h.comm_of D K _ _ (h.notMem_of s (by rw [map_add, h.fθ s, h.hβ]; norm_num))
    (by rw [map_add, h.fθ s, h.hβ]; norm_num) u v

theorem rel (s : S) (u v : K) : D.rootSubgroupPoints (α s) K (.ofAdd u) *
      D.rootSubgroupPoints (β s) K (.ofAdd v) =
    D.rootSubgroupPoints θ K (.ofAdd ((t.structureConstant ht (α s) (β s) : K) * (u * v))) *
      (D.rootSubgroupPoints (β s) K (.ofAdd v) * D.rootSubgroupPoints (α s) K (.ofAdd u)) := by
  have h1 : 2 • (t.simplyConnectedRootDatum ht).root (α s) +
      (t.simplyConnectedRootDatum ht).root (β s) ∉ Set.range (t.simplyConnectedRootDatum ht).root :=
    h.notMem_of s (by rw [map_add, map_nsmul, h.hα, h.hβ]; norm_num)
  have h2 : (t.simplyConnectedRootDatum ht).root (α s) +
      2 • (t.simplyConnectedRootDatum ht).root (β s) ∉
        Set.range (t.simplyConnectedRootDatum ht).root :=
    h.notMem_of s (by rw [map_add, map_nsmul, h.hα, h.hβ]; norm_num)
  exact D.rootSubgroup_mul_rootSubgroup_of_root_eq_add (h.add s) h1 h2 K u v

end HighRoot

/-- Elements of opposite root subgroups commute only if one of them is trivial. -/
theorem eq_zero_of_commute_opposite (D : t.ChevalleyDatum ht) (K : Type) [Field K]
    (γ : Fin t.numRoots) {c v : K} (hv : v ≠ 0)
    (hc : Commute (D.rootSubgroupPoints γ K (.ofAdd c))
      (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) K (.ofAdd v))) :
    c = 0 := by
  let s : Kˣ := Units.mk0 (-v⁻¹) (neg_ne_zero.2 (inv_ne_zero hv))
  have hs : -((s⁻¹ : Kˣ) : K) = v := by simp [s]
  have hxx : ∀ u : K, Commute (D.rootSubgroupPoints γ K (.ofAdd c))
      (D.rootSubgroupPoints γ K (.ofAdd u)) := fun u ↦ (Commute.all _ _).map _
  have h1 : Commute (D.rootSubgroupPoints γ K (.ofAdd c)) (D.weylElement γ K s) := by
    rw [D.weylElement_def, hs]
    exact ((hxx _).mul_right hc).mul_right (hxx _)
  have h2 := D.weylElement_conj_rootSubgroupPoints_self γ K s c
  rw [← h1.eq, mul_inv_cancel_right] at h2
  have h3 : D.rootSubgroupPoints γ K (.ofAdd c) = 1 := by
    rw [← mem_bot, ← D.inf_range_rootSubgroupPoints_reflectionPerm_self_eq_bot K γ]
    exact ⟨⟨_, rfl⟩, h2 ▸ ⟨_, rfl⟩⟩
  exact Multiplicative.ofAdd.injective
    (D.rootSubgroupPoints_injective γ K (h3.trans (map_one _).symm))

end Relations

section Field

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The solutions of `e u^(p^k) = u`. -/
def solSet (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (e : K) :
    AddSubgroup K where
  carrier := {u | e * u ^ p ^ k = u}
  zero_mem' := by
    have : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [Set.mem_setOf_eq, zero_pow this, mul_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [add_pow_char_pow, mul_add, ha, hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at ha ⊢
    have h := map_neg (iterateFrobenius K p k) a
    simp only [iterateFrobenius_def] at h
    rw [h, mul_neg, ha]

theorem mem_solSet {k : ℕ} {e u : K} : u ∈ solSet K p k e ↔ e * u ^ p ^ k = u := Iff.rfl

theorem exists_ne_zero_mem_solSet [IsAlgClosed K] {k : ℕ} (hk : k ≠ 0) {e : K} (he : e ≠ 0) :
    ∃ u ∈ solSet K p k e, u ≠ 0 := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk hp.out.one_lt
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq e⁻¹ (n := p ^ k - 1) (by omega)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hu
    exact inv_ne_zero he hu.symm
  refine ⟨u, ?_, hu0⟩
  rw [mem_solSet]
  have h2 : u ^ p ^ k = u ^ (p ^ k - 1) * u := by rw [← pow_succ]; congr 1; omega
  rw [h2, hu, mul_inv_cancel_left₀ he]

theorem div_pow_eq {k : ℕ} {e a b : K} (ha : a ∈ solSet K p k e) (hb : b ∈ solSet K p k e)
    (hb0 : b ≠ 0) : (a / b) ^ p ^ k = a / b := by
  rw [mem_solSet] at ha hb
  have he : e ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hb0 hb.symm
  have hbp : b ^ p ^ k ≠ 0 := pow_ne_zero _ hb0
  rw [div_pow, div_eq_div_iff hbp hb0]
  apply mul_left_cancel₀ he
  calc e * (a ^ p ^ k * b) = (e * a ^ p ^ k) * b := by ring
    _ = a * (e * b ^ p ^ k) := by rw [ha, hb]
    _ = e * (a * b ^ p ^ k) := by ring

/-- `|{u : e u^Q = u}| = Q`. -/
theorem card_solSet [IsAlgClosed K] {k : ℕ} (hk : k ≠ 0) {e : K} (he : e ≠ 0) :
    Nat.card (solSet K p k e) = p ^ k := by
  obtain ⟨b, hb, hb0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk he
  rw [← card_frobeniusFixedSubfield K p k hk]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨a / b, mem_frobeniusFixedSubfield.2 (div_pow_eq a.2 hb hb0)⟩
      invFun := fun c ↦ ⟨c * b, ?_⟩
      left_inv := fun a ↦ Subtype.ext (div_mul_cancel₀ _ hb0)
      right_inv := fun c ↦ Subtype.ext (mul_div_cancel_right₀ _ hb0) }
  rw [mem_solSet, mul_pow, mem_frobeniusFixedSubfield.1 c.2, mul_left_comm, mem_solSet.1 hb]

theorem isPGroup_addSubgroup (A : AddSubgroup K) : IsPGroup p (Multiplicative A) := fun x ↦ ⟨1, by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [pow_one, toAdd_pow, AddSubgroup.coe_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rfl⟩

end Field

section Twisted

variable {t : DynkinType} {ht : t.Valid} {S₁ S₂ : Type} {θ : Fin t.numRoots}
  {α₁ β₁ : S₁ → Fin t.numRoots} {α₂ α₂' β₂ β₂' : S₂ → Fin t.numRoots}
  {f : (Fin t.rank → ℤ) →+ ℤ} {K : Type} [Field K]

/-- `x_γ` on `K`, and `x_γ(u) x_γ'(e u^Q)`. -/
noncomputable def twistHom {p : ℕ} [Fact p.Prime] [CharP K p] (D : t.ChevalleyDatum ht) (k : ℕ)
    (γ γ' : Fin t.numRoots) (e : K)
    (hc : ∀ u v : K, Commute (D.rootSubgroupPoints γ K (.ofAdd u))
      (D.rootSubgroupPoints γ' K (.ofAdd v))) : Multiplicative K →* D.points K where
  toFun u := D.rootSubgroupPoints γ K u * D.rootSubgroupPoints γ' K (.ofAdd (e * u.toAdd ^ p ^ k))
  map_one' := by
    have : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [map_one, toAdd_one, zero_pow this, mul_zero, ofAdd_zero, map_one, mul_one]
  map_mul' u v := by
    rw [map_mul, toAdd_mul, add_pow_char_pow, mul_add, ofAdd_add, map_mul]
    exact Commute.mul_mul_mul_comm (hc v.toAdd _) _ _

end Twisted

end Kourovka.Blueprint
