import KourovkaLean.TrackC.DatumBound
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Vol. II, Part VII, VII.3: the case `Z = E` abelian

"The characters are B -> psi(tr(BY))" (source, line 1299): the characters of a vector space over a
finite field are given by a nondegenerate pairing and one character of the field.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module

theorem card_monoidHom_F2bar {V : Type} [AddCommGroup V] [Finite V] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hV : IsPGroup p (Multiplicative V)) :
    Nat.card (Multiplicative V →* F2barˣ) = Nat.card V := by
  haveI := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hV
  haveI : NeZero ((Monoid.exponent (Multiplicative V) : ℕ) : F2bar) := ⟨fun h ↦ by
    rw [CharP.cast_eq_zero_iff F2bar 2] at h
    have h1 : 2 ∣ p ^ n := h.trans (hn ▸ Group.exponent_dvd_nat_card)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h1)).symm⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative V) F2bar

/-- **The case `Z = E`** of (O): `V` is a normal abelian subgroup, dual to `V'` through `B`, and
`act' i` are the operators induced on `V'` by elements `n i` of the normalizer. -/
theorem abelian_orbitBound {T F V V' ι : Type} [Group T] [Finite T] [Field F] [Finite F]
    [AddCommGroup V] [Finite V] [AddCommGroup V'] [Finite V'] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    [CharP F p] (B : V →+ V' →+ F) (hsurj : ∀ y, y ≠ 0 → Function.Surjective fun v ↦ B v y)
    (hcard : Nat.card V ≤ Nat.card V') (hV : IsPGroup p (Multiplicative V))
    (z : Multiplicative V →* T) (hz : Function.Injective z) (n : ι → T) (act : ι → V → V)
    (act' : ι → V' → V') (hact : ∀ i v, (n i)⁻¹ * z (.ofAdd v) * n i = z (.ofAdd (act i v)))
    (hadj : ∀ i v y, B (act i v) y = B v (act' i y)) (c : ℕ)
    (horb : ∀ y, y ≠ 0 → c ≤ (Set.range fun i ↦ act' i y).ncard) (hne : Nontrivial V) :
    OrbitBound T p c := by
  classical
  -- a nontrivial character of `F`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Multiplicative F →* F2barˣ, ψ ≠ 1 := by
    have h1 := card_monoidHom_F2bar hp hp2 (isPGroup_multiplicative F)
    by_contra hc
    push Not at hc
    have h2 : Nat.card (Multiplicative F →* F2barˣ) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b ↦ (hc a).trans (hc b).symm⟩, ⟨1⟩⟩
    rw [h1] at h2
    haveI := (Nat.card_eq_one_iff_unique.1 h2).1
    exact zero_ne_one (α := F) (Subsingleton.elim _ _)
  let χ : V' → (Multiplicative V →* F2barˣ) := fun y ↦
    ψ.comp (AddMonoidHom.toMultiplicative (B.flip y))
  have hχ : ∀ y v, χ y (.ofAdd v) = ψ (.ofAdd (B v y)) := fun _ _ ↦ rfl
  have hinj : Function.Injective χ := by
    intro y y' h
    by_contra hyy
    apply hψ
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨v, hv⟩ := hsurj (y - y') (sub_ne_zero.2 hyy) x.toAdd
    have h1 := DFunLike.congr_fun h (.ofAdd v)
    rw [hχ, hχ] at h1
    have h2 : x = .ofAdd (B v y) * (Multiplicative.ofAdd (B v y'))⁻¹ := by
      change B v (y - y') = _ at hv
      rw [map_sub] at hv
      rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hv]; rfl
    rw [h2, map_mul, map_inv, h1, mul_inv_cancel]; rfl
  haveI : Finite (Multiplicative V →* F2barˣ) := inferInstance
  have hsur : Function.Surjective χ := by
    have h1 : Nat.card V' = Nat.card (Multiplicative V →* F2barˣ) :=
      le_antisymm (Nat.card_le_card_of_injective χ hinj)
        (by rw [card_monoidHom_F2bar hp hp2 hV]; exact hcard)
    exact (hinj.bijective_of_nat_card_le h1.ge).2
  -- `n i` normalizes the image of `V`
  have hnorm : ∀ i, n i ∈ normalizer (z.range : Set T) := by
    intro i
    have h1 : ∀ x ∈ z.range, (n i)⁻¹ * x * n i ∈ z.range := by
      rintro _ ⟨v, rfl⟩
      exact ⟨.ofAdd (act i v.toAdd), (hact i v.toAdd).symm⟩
    have h2 : z.range.map (MulAut.conj (n i)⁻¹).toMonoidHom ≤ z.range := by
      rintro _ ⟨x, hx, rfl⟩
      change (n i)⁻¹ * x * (n i)⁻¹⁻¹ ∈ _
      rw [inv_inv]; exact h1 x hx
    have h3 : z.range.map (MulAut.conj (n i)⁻¹).toMonoidHom = z.range :=
      eq_of_le_of_card_ge h2 (Subgroup.card_map_of_injective
        (MulAut.conj (n i)⁻¹).injective).ge
    rw [mem_normalizer_iff'']
    refine fun x ↦ ⟨h1 x, fun hx ↦ ?_⟩
    have hx' : (n i)⁻¹ * x * n i ∈ (z.range : Set T) := hx
    rw [← h3] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have h4 : (n i)⁻¹ * y * (n i)⁻¹⁻¹ = (n i)⁻¹ * x * n i := hxy
    rw [inv_inv] at h4
    have h5 : y = x := mul_left_cancel (mul_right_cancel h4)
    exact h5 ▸ hy
  let e : Multiplicative V ≃* z.range := MonoidHom.ofInjective hz
  refine ⟨z.range, z.range, 1, hV.of_equiv e, le_rfl, ?_, ?_, fun e _ _ he _ _ ↦ he, ?_⟩
  · rw [ne_eq, MonoidHom.range_eq_bot_iff]
    rintro rfl
    obtain ⟨a, b, hab⟩ := hne
    exact hab (Multiplicative.ofAdd.injective (hz (rfl : (1 : Multiplicative V →* T) (.ofAdd a) =
      (1 : Multiplicative V →* T) (.ofAdd b))))
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · intro lam hl
    rw [one_mul]
    obtain ⟨y, hy⟩ := hsur (lam.comp e.toMonoidHom)
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply hl
      ext x
      obtain ⟨v, rfl⟩ := e.surjective x
      have h1 := DFunLike.congr_fun hy v
      have h2 : χ 0 v = 1 := by
        change ψ (.ofAdd (B v.toAdd 0)) = 1
        rw [map_zero, ofAdd_zero, map_one]
      rw [h2] at h1
      exact congrArg Units.val h1.symm
    refine (horb y hy0).trans ?_
    refine Set.ncard_le_ncard_of_injOn (fun y' ↦ (χ y').comp e.symm.toMonoidHom) ?_ ?_
      (Set.toFinite _)
    · rintro _ ⟨i, rfl⟩
      refine ⟨n i, mem_inf.2 ⟨hnorm i, hnorm i⟩, fun x x' hx ↦ ?_⟩
      obtain ⟨v, rfl⟩ := e.surjective x
      have h1 : x' = e (.ofAdd (act i v.toAdd)) := by
        apply Subtype.ext
        rw [hx]
        exact hact i v.toAdd
      rw [h1]
      have h2 := DFunLike.congr_fun hy (.ofAdd (act i v.toAdd))
      change _ = lam (e _) at h2
      rw [← h2]
      change χ (act' i y) (e.symm (e v)) = _
      rw [e.symm_apply_apply]
      change ψ (.ofAdd (B v.toAdd (act' i y))) = ψ (.ofAdd (B (act i v.toAdd) y))
      rw [hadj]
    · intro a _ b _ hab
      apply hinj
      refine MonoidHom.ext fun v ↦ ?_
      have h1 := DFunLike.congr_fun hab (e v)
      change χ a (e.symm (e v)) = χ b (e.symm (e v)) at h1
      rwa [e.symm_apply_apply] at h1

/-- A map with fibres of at most two elements. -/
theorem card_le_two_mul_range {α β : Type} [Finite α] (f : α → β)
    (h : ∀ x, ∃ x', ∀ y, f y = f x → y = x ∨ y = x') : Nat.card α ≤ 2 * (Set.range f).ncard := by
  classical
  have := Fintype.ofFinite α
  have h1 : (Finset.univ : Finset α).card ≤ 2 * (Finset.univ.image f).card := by
    refine Finset.card_le_mul_card_image _ 2 fun b hb ↦ ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨x', hx'⟩ := h x
    refine (Finset.card_le_card (t := {x, x'}) fun y hy ↦ ?_).trans Finset.card_le_two
    simpa using hx' y (Finset.mem_filter.1 hy).2
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine h1.trans (Nat.mul_le_mul_left 2 (le_of_eq ?_))
  rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

end Kourovka.Blueprint
