import KourovkaLean.TrackC.DatumBound

/-!
# Vol. II, Part VII, VII.3: the highest-root data of types `B` and `D`

`θ = e₀ + e₁`, and the pairs are `e₀ + v`, `e₁ - v` with `v = ± e_i`, `i ≥ 2`, and for type `B` also
`v = 0`. So there are `2n - 4`, resp. `2n - 3` pairs.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Module DynkinType
open scoped Matrix

theorem HighRoot.of_vectors {t : DynkinType} {ht : t.Valid} {S : Type}
    {f : (Fin t.rank → ℤ) →+ ℤ} (th : Fin t.rank → ℤ) (a b : S → Fin t.rank → ℤ)
    (hth : th ∈ Set.range (t.simplyConnectedRootDatum ht).root)
    (ha : ∀ s, a s ∈ Set.range (t.simplyConnectedRootDatum ht).root)
    (hb : ∀ s, b s ∈ Set.range (t.simplyConnectedRootDatum ht).root)
    (htop : ∀ x ∈ Set.range (t.simplyConnectedRootDatum ht).root, 2 ≤ f x → x = th)
    (hfa : ∀ s, f (a s) = 1) (hfb : ∀ s, f (b s) = 1) (hadd : ∀ s, th = a s + b s)
    (hinj : Function.Injective (Sum.elim a b)) :
    ∃ (θ : Fin t.numRoots) (α β : S → Fin t.numRoots), HighRoot t ht S θ α β f ∧
      (t.simplyConnectedRootDatum ht).root θ = th ∧
      (∀ s, (t.simplyConnectedRootDatum ht).root (α s) = a s) ∧
      ∀ s, (t.simplyConnectedRootDatum ht).root (β s) = b s := by
  obtain ⟨θ, hθ⟩ := hth
  choose α hα using ha
  choose β hβ using hb
  refine ⟨θ, α, β, ⟨fun γ hγ ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, ?_⟩, hθ, hα, hβ⟩
  · exact (t.simplyConnectedRootDatum ht).root.injective ((htop _ ⟨γ, rfl⟩ hγ).trans hθ.symm)
  · rw [hα, hfa]
  · rw [hβ, hfb]
  · rw [hθ, hα, hβ, hadd]
  · have h1 : Sum.elim a b = (t.simplyConnectedRootDatum ht).root ∘ Sum.elim α β := by
      funext s
      rcases s with s | s
      · exact (hα s).symm
      · exact (hβ s).symm
    rw [h1] at hinj
    exact hinj.of_comp

/-! ## Type `D` -/

/-- `± e_i`, `i ≥ 2`. -/
def dVec (n : ℕ) (s : Bool × Fin (n - 2)) : Fin n → ℤ :=
  (if s.1 then 1 else -1) • Pi.single (⟨s.2 + 2, by have := s.2.isLt; omega⟩ : Fin n) 1

theorem highRoot_D (n : ℕ) (hn : 4 ≤ n) :
    ∃ (θ : Fin (D n).numRoots) (α β : Bool × Fin (n - 2) → Fin (D n).numRoots)
      (f : (Fin (D n).rank → ℤ) →+ ℤ),
      HighRoot (D n) (valid_D.mpr hn) (Bool × Fin (n - 2)) θ α β f ∧
      (typeDRootEquiv n hn θ : Fin n → ℤ) =
        Pi.single (⟨0, by omega⟩ : Fin n) 1 + Pi.single (⟨1, by omega⟩ : Fin n) 1 ∧
      (∀ s, (typeDRootEquiv n hn (α s) : Fin n → ℤ) =
        Pi.single (⟨0, by omega⟩ : Fin n) 1 + dVec n s) ∧
      ∀ s, (typeDRootEquiv n hn (β s) : Fin n → ℤ) =
        Pi.single (⟨1, by omega⟩ : Fin n) 1 - dVec n s := by
  have hdat : (D n).simplyConnectedRootDatum (valid_D.mpr hn) =
    typeDSimplyConnectedRootDatum n hn := simplyConnectedRootDatum_D n _
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hs0 : ∀ s : Bool × Fin (n - 2), (⟨s.2 + 2, by have := s.2.isLt; omega⟩ : Fin n) ≠ i0 :=
    fun s ↦ by simp [i0]
  have hs1 : ∀ s : Bool × Fin (n - 2), (⟨s.2 + 2, by have := s.2.isLt; omega⟩ : Fin n) ≠ i1 :=
    fun s ↦ by simp [i1]
  have hd0 : ∀ s, dVec n s i0 = 0 := fun s ↦ by simp [dVec, (hs0 s).symm]
  have hd1 : ∀ s, dVec n s i1 = 0 := fun s ↦ by simp [dVec, (hs1 s).symm]
  have hdd : ∀ s, dVec n s ⬝ᵥ dVec n s = 2 - 1 := fun s ↦ by
    rcases s with ⟨_ | _, i⟩ <;> simp [dVec]
  have hsd : ∀ (i : Fin n) s, dVec n s i = 0 → Pi.single i 1 ⬝ᵥ dVec n s = 0 := fun i s h ↦ by
    rw [single_dotProduct, h, mul_zero]
  have hds : ∀ (i : Fin n) s, dVec n s i = 0 → dVec n s ⬝ᵥ Pi.single i 1 = 0 := fun i s h ↦ by
    rw [dotProduct_single, h, zero_mul]
  -- the roots
  let rθ : TypeDRoot n := typeDRootAdd h01
  let rα : Bool × Fin (n - 2) → TypeDRoot n := fun s ↦ ⟨Pi.single i0 1 + dVec n s, by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hdd, hsd _ _ (hd0 s), hds _ _ (hd0 s)]
    simp⟩
  let rβ : Bool × Fin (n - 2) → TypeDRoot n := fun s ↦ ⟨Pi.single i1 1 - dVec n s, by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hdd, hsd _ _ (hd1 s), hds _ _ (hd1 s)]
    simp⟩
  let e := typeDRootEquiv n hn
  have hev : Even (∑ a, (Pi.single i0 1 + Pi.single i1 1 : Fin n → ℤ) a) := by
    simp [Finset.sum_add_distrib]
  let c := typeDSimpleRootCoordinates n (by omega) (Pi.single i0 1 + Pi.single i1 1)
  let f : (Fin (D n).rank → ℤ) →+ ℤ :=
    { toFun := fun x ↦ x ⬝ᵥ c, map_zero' := zero_dotProduct c, map_add' := fun x y ↦ add_dotProduct x y c }
  have hf : ∀ k : Fin (2 * n * (n - 1)), f ((typeDSimplyConnectedRootDatum n hn).root k) =
      (e k).val i0 + (e k).val i1 := by
    intro k
    refine (root_dotProduct_typeDSimpleRootCoordinates hn k hev).trans ?_
    rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have hroot : ∀ k l m : Fin (2 * n * (n - 1)), (e k).val = (e l).val + (e m).val →
      (typeDSimplyConnectedRootDatum n hn).root k = (typeDSimplyConnectedRootDatum n hn).root l +
        (typeDSimplyConnectedRootDatum n hn).root m := by
    intro k l m h
    funext j
    rw [Pi.add_apply, root_typeDSimplyConnectedRootDatum, root_typeDSimplyConnectedRootDatum,
      root_typeDSimplyConnectedRootDatum, ← add_dotProduct]
    exact congrArg (· ⬝ᵥ _) h
  have hdinj : Function.Injective (dVec n) := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 := congrFun h ⟨i + 2, by have := i.isLt; omega⟩
    by_cases hi : i = i'
    · subst hi
      rcases b <;> rcases b' <;> simp [dVec] at h1 ⊢
    · have : (i : ℕ) ≠ i' := fun h ↦ hi (Fin.ext h)
      rcases b <;> rcases b' <;> simp [dVec, this] at h1
  refine ⟨e.symm rθ, fun s ↦ e.symm (rα s), fun s ↦ e.symm (rβ s), f, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [hdat]
      intro γ hγ
      have h1 : 2 ≤ (e γ).val i0 + (e γ).val i1 := by rw [← hf γ]; exact hγ
      have h2 := (e γ).property
      refine (Equiv.eq_symm_apply e).2 (Subtype.ext ?_)
      generalize hx : (e γ).val = x at h1 h2
      have h3 : ∑ i, x i * x i = 2 := h2
      have h4 : ∀ i, i ≠ i0 → i ≠ i1 → x i * x i + x i0 * x i0 + x i1 * x i1 ≤ 2 := by
        intro i h h'
        rw [← h3]
        have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, i0, i1}) (t := Finset.univ)
          (f := fun i ↦ x i * x i) (Finset.subset_univ _) fun i _ _ ↦ mul_self_nonneg _
        rw [Finset.sum_insert (by simp [h, h']), Finset.sum_pair h01] at this
        linarith
      have h5 : x i0 * x i0 + x i1 * x i1 ≤ 2 := by
        rw [← h3]
        have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i0, i1}) (t := Finset.univ)
          (f := fun i ↦ x i * x i) (Finset.subset_univ _) fun i _ _ ↦ mul_self_nonneg _
        rwa [Finset.sum_pair h01] at this
      have h6 : x i0 = 1 := by nlinarith [sq_nonneg (x i0 - 1), sq_nonneg (x i1 - 1)]
      have h7 : x i1 = 1 := by nlinarith [sq_nonneg (x i0 - 1), sq_nonneg (x i1 - 1)]
      funext i
      change x i = (Pi.single i0 1 + Pi.single i1 1 : Fin n → ℤ) i
      by_cases h : i = i0
      · subst h; simp [h6, h01]
      by_cases h' : i = i1
      · subst h'; simp [h7, h01.symm]
      have h8 := h4 i h h'
      rw [h6, h7] at h8
      have h9 : x i = 0 := by nlinarith [mul_self_nonneg (x i), mul_self_eq_zero (a := x i)]
      simp [h, h', h9]
    · intro s
      rw [hdat]
      refine (hf _).trans ?_
      rw [Equiv.apply_symm_apply]
      simp [rα, hd0, hd1, h01.symm]
    · intro s
      rw [hdat]
      refine (hf _).trans ?_
      rw [Equiv.apply_symm_apply]
      simp [rβ, hd0, hd1, h01]
    · intro s
      rw [hdat]
      refine hroot _ _ _ ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [rθ, rα, rβ, coe_typeDRootAdd]
      abel
    · have h1 : Function.Injective (Sum.elim rα rβ) := by
        rintro (s | s) (s' | s') h
        · have h2 : dVec n s = dVec n s' := add_left_cancel (congrArg Subtype.val h)
          rw [hdinj h2]
        · have h2 := congrFun (congrArg Subtype.val h) i0
          simp [rα, rβ, hd0, h01] at h2
        · have h2 := congrFun (congrArg Subtype.val h) i0
          simp [rα, rβ, hd0, h01] at h2
        · have h2 : dVec n s = dVec n s' := sub_right_injective (congrArg Subtype.val h)
          rw [hdinj h2]
      have h2 := e.symm.injective.comp h1
      rwa [Sum.comp_elim] at h2
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · exact fun s ↦ congrArg Subtype.val (e.apply_symm_apply _)
  · exact fun s ↦ congrArg Subtype.val (e.apply_symm_apply _)

/-! ## Type `B` -/

/-- `± e_i`, `i ≥ 2`, and `0`, in fundamental-weight coordinates. -/
def bVec (n : ℕ) : Option (Bool × Fin (n - 2)) → Fin n → ℤ
  | none => 0
  | some s => (if s.1 then 1 else -1) • TypeB.weight n (s.2 + 2)

theorem highRoot_B (n : ℕ) (hn : 3 ≤ n) (ht : (B n).Valid) :
    ∃ (θ : Fin (B n).numRoots) (α β : Option (Bool × Fin (n - 2)) → Fin (B n).numRoots)
      (f : (Fin (B n).rank → ℤ) →+ ℤ),
      HighRoot (B n) ht (Option (Bool × Fin (n - 2))) θ α β f := by
  have hdat : (B n).simplyConnectedRootDatum ht = typeBSimplyConnectedRootDatum n :=
    simplyConnectedRootDatum_B n _
  have hR : ∀ x : Fin n → ℤ, x ∈ Set.range ((B n).simplyConnectedRootDatum ht).root ↔
      ∃ u v : Fin (2 * n), TypeB.IsPair u v ∧ x = TypeB.rootOfPair u v := by
    intro x
    rw [hdat]; exact mem_range_root_typeBSimplyConnectedRootDatum_iff
  -- signed basis vectors
  have hpos : ∀ a, (h : a < n) → TypeB.signedWeight (⟨a, by omega⟩ : Fin (2 * n)) =
      TypeB.weight n a ∧ TypeB.axis (⟨a, by omega⟩ : Fin (2 * n)) = a := by
    intro a h
    have h1 : TypeB.axis (⟨a, by omega⟩ : Fin (2 * n)) = a := by simp [TypeB.axis_def, h]
    have h2 : TypeB.sgn (⟨a, by omega⟩ : Fin (2 * n)) = 1 := by simp [TypeB.sgn_def, h]
    exact ⟨by rw [TypeB.signedWeight_def, h1, h2, one_smul], h1⟩
  have hneg : ∀ a, (h : a < n) → TypeB.signedWeight (⟨a + n, by omega⟩ : Fin (2 * n)) =
      -TypeB.weight n a ∧ TypeB.axis (⟨a + n, by omega⟩ : Fin (2 * n)) = a := by
    intro a h
    have h1 : TypeB.axis (⟨a + n, by omega⟩ : Fin (2 * n)) = a := by simp [TypeB.axis_def]
    have h2 : TypeB.sgn (⟨a + n, by omega⟩ : Fin (2 * n)) = -1 := by simp [TypeB.sgn_def]
    exact ⟨by rw [TypeB.signedWeight_def, h1, h2, neg_one_smul], h1⟩
  have hsum : ∀ u v : Fin (2 * n), TypeB.axis u ≠ TypeB.axis v →
      TypeB.signedWeight u + TypeB.signedWeight v ∈
        Set.range ((B n).simplyConnectedRootDatum ht).root := by
    intro u v h
    rw [hR]
    exact ⟨u, v, (TypeB.isPair_iff u v).2 (.inr h),
      (TypeB.rootOfPair_of_ne (TypeB.ne_of_axis_ne h)).symm⟩
  have hone : ∀ u : Fin (2 * n), TypeB.signedWeight u ∈
      Set.range ((B n).simplyConnectedRootDatum ht).root := by
    intro u
    rw [hR]
    exact ⟨u, u, (TypeB.isPair_iff u u).2 (.inl rfl), (TypeB.rootOfPair_self u).symm⟩
  let c0 : Fin (2 * n) := ⟨0, by omega⟩
  let c1 : Fin (2 * n) := ⟨1, by omega⟩
  let c := TypeB.corootOfPair c0 c1
  let f : (Fin (B n).rank → ℤ) →+ ℤ :=
    { toFun := fun x ↦ x ⬝ᵥ c, map_zero' := zero_dotProduct c, map_add' := fun x y ↦ add_dotProduct x y c }
  have hf : ∀ x : Fin n → ℤ, 2 * f x =
      x ⬝ᵥ TypeB.signedCoweight c0 + x ⬝ᵥ TypeB.signedCoweight c1 :=
    fun x ↦ TypeB.two_mul_dotProduct_corootOfPair x c0 c1
  have hsc : ∀ a, (h : a < n) → TypeB.signedCoweight (⟨a, by omega⟩ : Fin (2 * n)) =
      TypeB.coweight n a := by
    intro a h
    have h2 : TypeB.sgn (⟨a, by omega⟩ : Fin (2 * n)) = 1 := by simp [TypeB.sgn_def, h]
    rw [TypeB.signedCoweight_def, (hpos a h).2, h2, one_smul]
  have hw : ∀ a b, a < n → TypeB.weight n a ⬝ᵥ TypeB.coweight n b = if a = b then 2 else 0 :=
    fun a b h ↦ TypeB.weight_dotProduct_coweight h
  have hf' : ∀ x : Fin n → ℤ, 2 * f x = x ⬝ᵥ TypeB.coweight n 0 + x ⬝ᵥ TypeB.coweight n 1 := by
    intro x
    rw [hf, hsc 0 (by omega), hsc 1 (by omega)]
  have hb : ∀ s b, b < 2 → bVec n s ⬝ᵥ TypeB.coweight n b = 0 := by
    intro s b h
    rcases s with _ | s
    · exact zero_dotProduct _
    · have := s.2.isLt
      rw [bVec, smul_dotProduct, hw _ _ (by omega), if_neg (show ¬ (s.2 : ℕ) + 2 = b by omega),
        smul_zero]
  have hbinj : Function.Injective (bVec n) := by
    have key : ∀ b i s', bVec n (some (b, i)) = bVec n s' → some (b, i) = s' := by
      intro b i s' h
      have hi := i.isLt
      have h1 := congrArg (· ⬝ᵥ TypeB.coweight n (i + 2)) h
      simp only [bVec, smul_dotProduct] at h1
      rw [hw _ _ (by omega), if_pos rfl] at h1
      rcases s' with _ | ⟨b', i'⟩
      · simp only [zero_dotProduct] at h1
        rcases b <;> simp at h1
      · have hi' := i'.isLt
        simp only [smul_dotProduct] at h1
        rw [hw _ _ (by omega)] at h1
        by_cases hii : i' = i
        · subst hii
          rcases b <;> rcases b' <;> simp at h1 ⊢
        · have : (i' : ℕ) ≠ i := fun h ↦ hii (Fin.ext h)
          rcases b <;> simp [this] at h1
    rintro (_ | ⟨b, i⟩) s' h
    · rcases s' with _ | ⟨b', i'⟩
      · rfl
      · exact (key b' i' none h.symm).symm
    · exact key b i s' h
  have hmem : ∀ a, a < 2 → ∀ s, ∀ e : ℤ, e = 1 ∨ e = -1 → TypeB.weight n a + e • bVec n s ∈
      Set.range ((B n).simplyConnectedRootDatum ht).root := by
    intro a ha s e he
    rcases s with _ | ⟨b, i⟩
    · rw [bVec, smul_zero, add_zero, ← (hpos a (by omega)).1]
      exact hone _
    · have hi := i.isLt
      have h1 : e • bVec n (some (b, i)) = TypeB.weight n (i + 2) ∨
          e • bVec n (some (b, i)) = -TypeB.weight n (i + 2) := by
        rcases he with rfl | rfl <;> rcases b <;> simp [bVec]
      rcases h1 with h1 | h1
      · rw [h1, ← (hpos a (by omega)).1, ← (hpos (i + 2) (by omega)).1]
        refine hsum _ _ ?_
        rw [(hpos a (by omega)).2, (hpos (i + 2) (by omega)).2]; omega
      · rw [h1, ← (hpos a (by omega)).1, ← (hneg (i + 2) (by omega)).1]
        refine hsum _ _ ?_
        rw [(hpos a (by omega)).2, (hneg (i + 2) (by omega)).2]; omega
  suffices H : ∃ (θ : Fin (B n).numRoots) (α β : Option (Bool × Fin (n - 2)) → Fin (B n).numRoots),
      HighRoot (B n) ht (Option (Bool × Fin (n - 2))) θ α β f ∧
      ((B n).simplyConnectedRootDatum ht).root θ = TypeB.weight n 0 + TypeB.weight n 1 ∧
      (∀ s, ((B n).simplyConnectedRootDatum ht).root (α s) = TypeB.weight n 0 + bVec n s) ∧
      ∀ s, ((B n).simplyConnectedRootDatum ht).root (β s) = TypeB.weight n 1 - bVec n s by
    obtain ⟨θ, α, β, h, -⟩ := H
    exact ⟨θ, α, β, f, h⟩
  refine HighRoot.of_vectors (t := B n) (ht := ht) (S := Option (Bool × Fin (n - 2))) (f := f)
    (TypeB.weight n 0 + TypeB.weight n 1) (fun s ↦ TypeB.weight n 0 + bVec n s)
    (fun s ↦ TypeB.weight n 1 - bVec n s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change TypeB.weight n 0 + TypeB.weight n 1 ∈ _
    rw [← (hpos 0 (by omega)).1, ← (hpos 1 (by omega)).1]
    refine hsum _ _ ?_
    rw [(hpos 0 (by omega)).2, (hpos 1 (by omega)).2]; omega
  · intro s
    have := hmem 0 (by omega) s 1 (.inl rfl)
    rwa [one_smul] at this
  · intro s
    have := hmem 1 (by omega) s (-1) (.inr rfl)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  · intro x hx h2
    obtain ⟨u, v, huv, rfl⟩ := (hR x).1 hx
    have h3 := hf (TypeB.rootOfPair u v)
    have h4 : ∀ w : Fin (2 * n), TypeB.signedWeight w ⬝ᵥ TypeB.signedCoweight c0 +
        TypeB.signedWeight w ⬝ᵥ TypeB.signedCoweight c1 ≤ 2 ∧ (w = c0 ∨ w = c1 ∨
        TypeB.signedWeight w ⬝ᵥ TypeB.signedCoweight c0 +
        TypeB.signedWeight w ⬝ᵥ TypeB.signedCoweight c1 ≤ 0) := by
      intro w
      have h01 : c0 ≠ c1 := by simp [c0, c1]
      rw [TypeB.signedWeight_dotProduct_signedCoweight, TypeB.signedWeight_dotProduct_signedCoweight]
      by_cases h : w = c0
      · subst h
        rw [if_pos rfl, if_neg h01]
        split_ifs <;> simp
      by_cases h' : w = c1
      · subst h'
        rw [if_pos rfl, if_neg h01.symm]
        split_ifs <;> simp
      rw [if_neg h, if_neg h']
      split_ifs <;> simp
    by_cases huv' : u = v
    · subst huv'
      rw [TypeB.rootOfPair_self] at h2 h3
      have := (h4 u).1
      omega
    · rw [TypeB.rootOfPair_of_ne huv'] at h2 h3 ⊢
      rw [add_dotProduct, add_dotProduct] at h3
      obtain ⟨a1, a2⟩ := h4 u
      obtain ⟨b1, b2⟩ := h4 v
      have e0 := (hpos 0 (by omega)).1
      have e1 := (hpos 1 (by omega)).1
      rcases a2 with rfl | rfl | a2
      · rcases b2 with rfl | rfl | b2
        · exact absurd rfl huv'
        · exact congrArg₂ (· + ·) e0 e1
        · omega
      · rcases b2 with rfl | rfl | b2
        · rw [add_comm]; exact congrArg₂ (· + ·) e0 e1
        · exact absurd rfl huv'
        · omega
      · omega
  · intro s
    have h1 := hf' (TypeB.weight n 0 + bVec n s)
    rw [add_dotProduct, add_dotProduct, hb s 0 (by omega), hb s 1 (by omega), hw 0 0 (by omega),
      hw 0 1 (by omega)] at h1
    norm_num at h1
    exact h1
  · intro s
    have h1 := hf' (TypeB.weight n 1 - bVec n s)
    rw [sub_dotProduct, sub_dotProduct, hb s 0 (by omega), hb s 1 (by omega), hw 1 0 (by omega),
      hw 1 1 (by omega)] at h1
    norm_num at h1
    exact h1
  · intro s
    abel
  · have hne : ∀ s s', TypeB.weight n 0 + bVec n s ≠ TypeB.weight n 1 - bVec n s' := by
      intro s s' h
      have h1 := congrArg (· ⬝ᵥ TypeB.coweight n 0) h
      simp only [add_dotProduct, sub_dotProduct] at h1
      rw [hb s 0 (by omega), hb s' 0 (by omega), hw 0 0 (by omega), hw 1 0 (by omega)] at h1
      norm_num at h1
    rintro (s | s) (s' | s') h
    · rw [hbinj (add_left_cancel h)]
    · exact absurd h (hne s s')
    · exact absurd h.symm (hne s' s)
    · rw [hbinj (sub_right_injective h)]

end Kourovka.Blueprint
